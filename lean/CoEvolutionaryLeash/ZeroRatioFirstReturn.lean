import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Zero-Ratio (`u = 0` / `W = 0`) First-Return Reduction

Standalone zero-`sorry` Lean 4 formalization of the `W = 0` first-return reduction:
1. `zero_ratio_first_return_id`: `16 * FR 0 C r s y + C = 16 * (3 / 2) ^ (3 * r + 4 * s) * y`.
2. `zero_ratio_v3_recovers_duration_and_pred`: `FR 0 C r s Y = FR 0 C r' s' Y'` with
   `¬ 3 ∣ Y`, `¬ 3 ∣ Y'`, `r, s, r', s' ≥ 1` forces `3 * r + 4 * s = 3 * r' + 4 * s'` and `Y = Y'`.
3. `zero_ratio_unique_rs_le_18`: `3 * r + 4 * s = 3 * r' + 4 * s' ≤ 18` with `r, s, r', s' ≥ 1`
   forces `r = r' ∧ s = s'`, while `swap19_witness` gives `3 * 5 + 4 * 1 = 19 = 3 * 1 + 4 * 4`.
4. `zero_ratio_return_state_duration_eventually_periodic`: on any finite bounded set of `(Y, L)`,
   every infinite `FR 0 C` chain has eventually periodic `(Y_m, L_m)` where `L_m = 3 * r_m + 4 * s_m`.
-/

namespace ZeroRatioFirstReturn

/-- Affine `h = 3` step at `W = 0` (`A3 y = 27 * y / 8`). -/
def A3_zero (y : ℚ) : ℚ := (27 * y) / 8

/-- Affine `h = 4` step at `W = 0` (`A4 z = 81 * z / 16`). -/
def A4_zero (z : ℚ) : ℚ := (81 * z) / 16

/-- Zero-ratio first-return map `FR 0 C r s y = A4_zero^s (A3_zero^r y) - C / 16`. -/
def FR_zero (C : ℤ) (r s : ℕ) (y : ℚ) : ℚ :=
  Nat.iterate A4_zero s (Nat.iterate A3_zero r y) - (C : ℚ) / 16

private lemma A3_zero_iter (r : ℕ) (y : ℚ) :
    Nat.iterate A3_zero r y = (3 / 2 : ℚ) ^ (3 * r) * y := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp [A3_zero]
    rw [show 3 * (r + 1) = 3 * r + 3 by omega, pow_add]
    norm_num
    ring

private lemma A4_zero_iter (s : ℕ) (z : ℚ) :
    Nat.iterate A4_zero s z = (3 / 2 : ℚ) ^ (4 * s) * z := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp [A4_zero]
    rw [show 4 * (s + 1) = 4 * s + 4 by omega, pow_add]
    norm_num
    ring

/-- 1. Exact zero-ratio first-return identity:
`16 * FR_zero C r s y + C = 16 * (3 / 2) ^ (3 * r + 4 * s) * y`. -/
theorem zero_ratio_first_return_id (C : ℤ) (r s : ℕ) (y : ℚ) :
    16 * FR_zero C r s y + (C : ℚ) = 16 * (3 / 2 : ℚ) ^ (3 * r + 4 * s) * y := by
  dsimp [FR_zero]
  rw [A4_zero_iter, A3_zero_iter]
  rw [add_comm (3 * r) (4 * s), pow_add]
  ring

private lemma three_pow_dvd_eq_mul {k m : ℕ} {x y : ℤ}
    (hx : (3 ^ k : ℤ) ∣ x) (hnx : ¬ ((3 ^ (k + 1) : ℤ) ∣ x))
    (hy : (3 ^ m : ℤ) ∣ y) (hny : ¬ ((3 ^ (m + 1) : ℤ) ∣ y))
    {c d : ℤ} (hc : ¬ (3 ∣ c)) (hd : ¬ (3 ∣ d))
    (heq : x * c = y * d) : k = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hm : k + 1 ≤ m := hlt
    have hdvd : (3 ^ (k + 1) : ℤ) ∣ x * c := by
      rw [heq]
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 hm) hy) d
    have hcop : IsCoprime ((3 ^ (k + 1) : ℤ)) c :=
      (Int.prime_three.coprime_iff_not_dvd.mpr hc).pow_left
    exact hnx (hcop.dvd_of_dvd_mul_right hdvd)
  · have hk : m + 1 ≤ k := hlt
    have hdvd : (3 ^ (m + 1) : ℤ) ∣ y * d := by
      rw [← heq]
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 hk) hx) c
    have hcop : IsCoprime ((3 ^ (m + 1) : ℤ)) d :=
      (Int.prime_three.coprime_iff_not_dvd.mpr hd).pow_left
    exact hny (hcop.dvd_of_dvd_mul_right hdvd)

private lemma pow_three_two_eq_recovers {L L' : ℕ} {Y Y' : ℤ}
    (hY : ¬ (3 ∣ Y)) (hY' : ¬ (3 ∣ Y'))
    (heq : (3 / 2 : ℚ) ^ L * (Y : ℚ) = (3 / 2 : ℚ) ^ L' * (Y' : ℚ)) :
    L = L' ∧ Y = Y' := by
  have hint : (3 ^ L : ℤ) * Y * (2 ^ L' : ℤ) = (3 ^ L' : ℤ) * Y' * (2 ^ L : ℤ) := by
    have hq : ((3 ^ L : ℤ) * Y * (2 ^ L' : ℤ) : ℚ) = ((3 ^ L' : ℤ) * Y' * (2 ^ L : ℤ) : ℚ) := by
      push_cast
      rw [div_pow, div_pow] at heq
      field_simp at heq
      linarith
    exact_mod_cast hq
  have hnd1 : ¬ ((3 ^ (L + 1) : ℤ) ∣ (3 ^ L : ℤ) * Y) := by
    intro ⟨m, hm⟩
    rw [pow_succ] at hm
    have hpow : (3 ^ L : ℤ) ≠ 0 := by positivity
    have hmul : (3 ^ L : ℤ) * Y = (3 ^ L : ℤ) * (3 * m) := by linarith
    exact hY ⟨m, mul_left_cancel₀ hpow hmul⟩
  have hnd2 : ¬ ((3 ^ (L' + 1) : ℤ) ∣ (3 ^ L' : ℤ) * Y') := by
    intro ⟨m, hm⟩
    rw [pow_succ] at hm
    have hpow : (3 ^ L' : ℤ) ≠ 0 := by positivity
    have hmul : (3 ^ L' : ℤ) * Y' = (3 ^ L' : ℤ) * (3 * m) := by linarith
    exact hY' ⟨m, mul_left_cancel₀ hpow hmul⟩
  have hnd_2L : ¬ (3 ∣ (2 ^ L : ℤ)) := fun h =>
    (by decide : ¬ (3 ∣ (2 : ℤ))) (Int.prime_three.dvd_of_dvd_pow h)
  have hnd_2L' : ¬ (3 ∣ (2 ^ L' : ℤ)) := fun h =>
    (by decide : ¬ (3 ∣ (2 : ℤ))) (Int.prime_three.dvd_of_dvd_pow h)
  have hL : L = L' :=
    three_pow_dvd_eq_mul (dvd_mul_right _ _) hnd1 (dvd_mul_right _ _) hnd2 hnd_2L' hnd_2L hint
  subst hL
  have hY_rat : (Y : ℚ) = (Y' : ℚ) := by
    have hpow : (3 / 2 : ℚ) ^ L ≠ 0 := by positivity
    exact mul_left_cancel₀ hpow heq
  exact ⟨rfl, by exact_mod_cast hY_rat⟩

/-- 2. `3`-adic valuation recovers total duration `3*r + 4*s` and predecessor `Y`. -/
theorem zero_ratio_v3_recovers_duration_and_pred {C : ℤ}
    {Y Y' : ℤ} (hY : ¬ (3 ∣ Y)) (hY' : ¬ (3 ∣ Y'))
    {r r' s s' : ℕ} (_hr : 1 ≤ r) (_hr' : 1 ≤ r') (_hs : 1 ≤ s) (_hs' : 1 ≤ s')
    (hFR : FR_zero C r s (Y : ℚ) = FR_zero C r' s' (Y' : ℚ)) :
    3 * r + 4 * s = 3 * r' + 4 * s' ∧ Y = Y' := by
  have hid1 := zero_ratio_first_return_id C r s (Y : ℚ)
  have hid2 := zero_ratio_first_return_id C r' s' (Y' : ℚ)
  have heq : (3 / 2 : ℚ) ^ (3 * r + 4 * s) * (Y : ℚ) =
      (3 / 2 : ℚ) ^ (3 * r' + 4 * s') * (Y' : ℚ) := by
    linarith
  exact pow_three_two_eq_recovers hY hY' heq

/-- 3. For total duration `≤ 18`, `(r, s)` is uniquely determined by `3 * r + 4 * s`. -/
theorem zero_ratio_unique_rs_le_18 {r r' s s' : ℕ}
    (hr : 1 ≤ r) (hr' : 1 ≤ r') (hs : 1 ≤ s) (hs' : 1 ≤ s')
    (hle : 3 * r + 4 * s ≤ 18)
    (heq : 3 * r + 4 * s = 3 * r' + 4 * s') :
    r = r' ∧ s = s' := by
  omega

/-- Minimal Frobenius coin-problem collision at duration `19` (`swap19`). -/
theorem swap19_witness : 3 * 5 + 4 * 1 = 19 ∧ 3 * 1 + 4 * 4 = 19 := by norm_num

/-! ## 4. Finite Graph Cycle Collapse and Eventual Periodicity of `(Y_m, L_m)` -/

private lemma exists_minimal_repeat {S : Type*} [Fintype S] (f : ℕ → S) (N₀ : ℕ) :
    ∃ i j, N₀ ≤ i ∧ i < j ∧ f i = f j ∧
      ∀ a b, i ≤ a → a < b → b < j → f a ≠ f b := by
  have hrep : ∃ j, N₀ < j ∧ ∃ i, N₀ ≤ i ∧ i < j ∧ f i = f j := by
    let g : Fin (Fintype.card S + 1) → S := fun k => f (N₀ + k.1)
    obtain ⟨k1, k2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨N₀ + k2.1, by omega, N₀ + k1.1, by omega, by omega, heq⟩
    · exact ⟨N₀ + k1.1, by omega, N₀ + k2.1, by omega, by omega, heq.symm⟩
  classical
  let j := Nat.find hrep
  have hj := Nat.find_spec hrep
  rcases hj with ⟨_, i, hi_ge, hi_lt, hij⟩
  refine ⟨i, j, hi_ge, hi_lt, hij, ?_⟩
  intro a b ha hab hb hab_eq
  have hspec : N₀ < b ∧ ∃ i', N₀ ≤ i' ∧ i' < b ∧ f i' = f b :=
    ⟨by omega, a, by omega, hab, hab_eq⟩
  exact absurd (Nat.find_min hrep hb) (not_not.mpr hspec)

private lemma periodic_mod_step {S : Type*} (f : ℕ → S) (i p : ℕ) (hp : 0 < p)
    (hper : ∀ u, u < d → f (i + u) = f (i + u + p)) :
    ∀ u, u < d → f (i + u) = f (i + u % p) := by
  intro u hu
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hup : u < p
    · rw [Nat.mod_eq_of_lt hup]
    · have hle : p ≤ u := le_of_not_gt hup
      have hsub : u - p < u := Nat.sub_lt_self hp hle
      have hmod : (u - p) % p = u % p := by
        have : u = (u - p) + p := (Nat.sub_add_cancel hle).symm
        conv_rhs => rw [this]
        rw [Nat.add_mod_right]
      have h1 : f (i + (u - p)) = f (i + (u - p) + p) := hper (u - p) (by omega)
      have h2 : i + (u - p) + p = i + u := by omega
      rw [h2] at h1
      rw [← h1, ih (u - p) hsub (by omega), hmod]

private lemma no_return_after_exit {S : Type*}
    (R : S → S → Prop) (huniq : ∀ a a' b, R a b → R a' b → a = a')
    (f : ℕ → S) (hf : ∀ n, R (f n) (f (n + 1)))
    {i j : ℕ} (hi_lt : i < j) (hij : f i = f j)
    (hinj : ∀ a b, i ≤ a → a < b → b < j → f a ≠ f b)
    {d₀ : ℕ} (hd₀_ne : f (i + d₀) ≠ f (i + d₀ + (j - i)))
    (hd₀_min : ∀ u, u < d₀ → f (i + u) = f (i + u + (j - i))) :
    ∀ m, i + d₀ + (j - i) ≤ m → ∀ t, t < j - i → f m ≠ f (i + t) := by
  let p := j - i
  have hp : 0 < p := by omega
  have hd₀_pos : 0 < d₀ := by
    by_contra h0
    have hd0 : d₀ = 0 := by omega
    subst hd0
    have : i + (j - i) = j := by omega
    rw [add_zero, this] at hd₀_ne
    exact hd₀_ne hij
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t ht heq
    by_cases hm0 : m = i + d₀ + p
    · have hprev_d : f (m - 1) = f (i + (d₀ - 1)) := by
        have h1 : m - 1 = i + (d₀ - 1) + p := by omega
        rw [h1]
        exact (hd₀_min (d₀ - 1) (by omega)).symm
      have hprev_cyc : f (i + (d₀ - 1)) = f (i + ((d₀ - 1) % p)) :=
        periodic_mod_step f i p hp hd₀_min (d₀ - 1) (by omega)
      have ht_pred_step : R (f (i + ((t + p - 1) % p))) (f (i + t)) := by
        by_cases ht0 : t = 0
        · subst ht0
          have hmod : (0 + p - 1) % p = p - 1 := by
            rw [zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hp one_pos)]
          rw [hmod, add_zero, hij]
          have hjp : i + (p - 1) + 1 = j := by omega
          have hstep := hf (i + (p - 1))
          rwa [hjp] at hstep
        · have hmod : (t + p - 1) % p = t - 1 := by
            have : t + p - 1 = (t - 1) + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hstep := hf (i + (t - 1))
          have htp : i + (t - 1) + 1 = i + t := by omega
          rwa [htp] at hstep
      have hm_step : R (f (m - 1)) (f m) := by
        have hstep := hf (m - 1)
        have hm1 : m - 1 + 1 = m := by omega
        rwa [hm1] at hstep
      rw [heq] at hm_step
      have hpred_eq := huniq _ _ _ hm_step ht_pred_step
      rw [hprev_d, hprev_cyc] at hpred_eq
      have h1_lt : (d₀ - 1) % p < p := Nat.mod_lt _ hp
      have h2_lt : (t + p - 1) % p < p := Nat.mod_lt _ hp
      have hidx_eq : (d₀ - 1) % p = (t + p - 1) % p := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hinj _ _ (by omega) (by omega) (by omega) hpred_eq
        · exact hinj _ _ (by omega) (by omega) (by omega) hpred_eq.symm
      have hd_mod : d₀ % p = t := by
        have hd1 : d₀ = (d₀ - 1) + 1 := by omega
        have ht1 : t + p = (t + p - 1) + 1 := by omega
        calc d₀ % p = ((d₀ - 1) + 1) % p := by rw [← hd1]
          _ = ((d₀ - 1) % p + 1 % p) % p := Nat.add_mod _ _ _
          _ = ((t + p - 1) % p + 1 % p) % p := by rw [hidx_eq]
          _ = ((t + p - 1) + 1) % p := (Nat.add_mod _ _ _).symm
          _ = (t + p) % p := by rw [← ht1]
          _ = t % p := Nat.add_mod_right t p
          _ = t := Nat.mod_eq_of_lt ht
      have hmod_eq : f (i + d₀) = f (i + (d₀ % p)) := by
        by_cases hdp : d₀ < p
        · rw [Nat.mod_eq_of_lt hdp]
        · have hle : p ≤ d₀ := le_of_not_gt hdp
          have h1 : f (i + (d₀ - p)) = f (i + (d₀ - p) + p) := hd₀_min (d₀ - p) (by omega)
          have h2 : i + (d₀ - p) + p = i + d₀ := by omega
          rw [h2] at h1
          have h3 : f (i + (d₀ - p)) = f (i + (d₀ - p) % p) :=
            periodic_mod_step f i p hp hd₀_min (d₀ - p) (by omega)
          have h4 : (d₀ - p) % p = d₀ % p := by
            have : d₀ = (d₀ - p) + p := (Nat.sub_add_cancel hle).symm
            conv_rhs => rw [this]
            rw [Nat.add_mod_right]
          rw [← h1, h3, h4]
      rw [hm0] at heq
      rw [← hd_mod, ← hmod_eq] at heq
      exact hd₀_ne heq.symm
    · have hm_gt : i + d₀ + p < m := by omega
      have hm_step : R (f (m - 1)) (f m) := by
        have hstep := hf (m - 1)
        have hm1 : m - 1 + 1 = m := by omega
        rwa [hm1] at hstep
      have ht_pred_step : R (f (i + ((t + p - 1) % p))) (f (i + t)) := by
        by_cases ht0 : t = 0
        · subst ht0
          have hmod : (0 + p - 1) % p = p - 1 := by
            rw [zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hp one_pos)]
          rw [hmod, add_zero, hij]
          have hjp : i + (p - 1) + 1 = j := by omega
          have hstep := hf (i + (p - 1))
          rwa [hjp] at hstep
        · have hmod : (t + p - 1) % p = t - 1 := by
            have : t + p - 1 = (t - 1) + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hstep := hf (i + (t - 1))
          have htp : i + (t - 1) + 1 = i + t := by omega
          rwa [htp] at hstep
      rw [heq] at hm_step
      have hpred_eq := huniq _ _ _ hm_step ht_pred_step
      exact ih (m - 1) (by omega) (by omega) ((t + p - 1) % p) (Nat.mod_lt _ hp) hpred_eq

theorem m602_finite_indegree_le_one_cycle {S : Type*} [Finite S]
    (R : S → S → Prop)
    (huniq : ∀ a a' b, R a b → R a' b → a = a')
    (f : ℕ → S)
    (hf : ∀ n, R (f n) (f (n + 1))) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → f (n + p) = f n := by
  classical
  let _inst : Fintype S := Fintype.ofFinite S
  let tailSet : ℕ → Finset S := fun N₀ => Finset.univ.filter (fun x => ∃ n, N₀ ≤ n ∧ f n = x)
  suffices h : ∀ k N₀, (tailSet N₀).card ≤ k → ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → f (n + p) = f n by
    exact h (tailSet 0).card 0 le_rfl
  intro k
  induction k with
  | zero =>
    intro N₀ hk
    have hmem : f N₀ ∈ tailSet N₀ := by
      simp [tailSet]
      exact ⟨N₀, le_rfl, rfl⟩
    have hpos : 0 < (tailSet N₀).card := Finset.card_pos.mpr ⟨f N₀, hmem⟩
    omega
  | succ k ih =>
    intro N₀ hk
    obtain ⟨i, j, hi_ge, hi_lt, hij, hinj⟩ := exists_minimal_repeat f N₀
    let p := j - i
    have hp : 0 < p := by omega
    by_cases hper : ∀ d, f (i + d) = f (i + d + p)
    · refine ⟨i, p, hp, fun n hn => ?_⟩
      have hn_eq : n = i + (n - i) := (Nat.add_sub_cancel' hn).symm
      rw [hn_eq]
      exact (hper (n - i)).symm
    · push Not at hper
      let d₀ := Nat.find hper
      have hd₀_ne : f (i + d₀) ≠ f (i + d₀ + p) := Nat.find_spec hper
      have hd₀_min : ∀ u, u < d₀ → f (i + u) = f (i + u + p) := fun u hu => by
        by_contra hne
        exact Nat.find_min hper hu hne
      let N₁ := i + d₀ + p
      have hno_ret := no_return_after_exit R huniq f hf hi_lt hij hinj hd₀_ne hd₀_min
      have hsub : tailSet N₁ ⊂ tailSet N₀ := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨f i, ?_, ?_⟩
          · simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨i, hi_ge, rfl⟩
          · simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
            intro m hm heq
            have := hno_ret m hm 0 hp
            rw [add_zero] at this
            exact this heq
        · intro x hx
          simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ⟨m, hm, rfl⟩
          exact ⟨m, by omega, rfl⟩
      have hcard_lt : (tailSet N₁).card < (tailSet N₀).card := Finset.card_lt_card hsub
      exact ih N₁ (by omega)

/-- 4. On any finite bounded set of `(Y, L)`, every infinite `FR_zero C` chain has
eventually periodic `(Y_m, L_m)` where `L_m = 3 * r_m + 4 * s_m`. -/
theorem zero_ratio_return_state_duration_eventually_periodic {C B : ℤ} {L_max : ℕ}
    (Yseq : ℕ → ℤ) (rseq sseq : ℕ → ℕ)
    (hunit : ∀ n, ¬ (3 ∣ Yseq n))
    (hbound : ∀ n, -B ≤ Yseq n ∧ Yseq n ≤ B)
    (hL : ∀ n, 3 * rseq n + 4 * sseq n ≤ L_max)
    (hstep : ∀ n, (Yseq (n + 1) : ℚ) = FR_zero C (rseq n) (sseq n) (Yseq n : ℚ)) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n →
      (Yseq (n + p), 3 * rseq (n + p) + 4 * sseq (n + p)) =
        (Yseq n, 3 * rseq n + 4 * sseq n) := by
  let S_sub := { q : ℤ × ℕ // (-B ≤ q.1 ∧ q.1 ≤ B) ∧ q.2 ≤ L_max ∧ ¬ (3 ∣ q.1) }
  have hfin_Icc : Set.Finite (Set.Icc (-B) B) := Set.finite_Icc (-B) B
  have hfin_nat : Set.Finite (Set.Iic L_max) := Set.finite_Iic L_max
  have hfin_prod : Set.Finite (Set.Icc (-B) B ×ˢ Set.Iic L_max) := hfin_Icc.prod hfin_nat
  have hsub : { q : ℤ × ℕ | (-B ≤ q.1 ∧ q.1 ≤ B) ∧ q.2 ≤ L_max ∧ ¬ (3 ∣ q.1) } ⊆
      Set.Icc (-B) B ×ˢ Set.Iic L_max := fun _ h => ⟨h.1, h.2.1⟩
  have hfin : Finite S_sub := (hfin_prod.subset hsub).to_subtype
  let R_pair : S_sub → S_sub → Prop := fun a b =>
    (b.1.1 : ℚ) = (3 / 2 : ℚ) ^ a.1.2 * (a.1.1 : ℚ) - (C : ℚ) / 16
  have huniq : ∀ a a' b : S_sub, R_pair a b → R_pair a' b → a = a' := by
    intro a a' b ha ha'
    apply Subtype.ext
    have heq : (3 / 2 : ℚ) ^ a.1.2 * (a.1.1 : ℚ) = (3 / 2 : ℚ) ^ a'.1.2 * (a'.1.1 : ℚ) := by
      dsimp [R_pair] at ha ha'
      linarith
    have ⟨hL_eq, hY_eq⟩ := pow_three_two_eq_recovers a.2.2.2 a'.2.2.2 heq
    exact Prod.ext hY_eq hL_eq
  let f : ℕ → S_sub := fun n =>
    ⟨(Yseq n, 3 * rseq n + 4 * sseq n), hbound n, hL n, hunit n⟩
  have hf : ∀ n, R_pair (f n) (f (n + 1)) := fun n => by
    dsimp [R_pair, f]
    have hs := hstep n
    have hid := zero_ratio_first_return_id C (rseq n) (sseq n) (Yseq n : ℚ)
    linarith
  obtain ⟨N, p, hp, hper⟩ := m602_finite_indegree_le_one_cycle R_pair huniq f hf
  exact ⟨N, p, hp, fun n hn => congrArg Subtype.val (hper n hn)⟩

end ZeroRatioFirstReturn
