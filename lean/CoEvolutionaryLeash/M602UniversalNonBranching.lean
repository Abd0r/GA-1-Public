import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Universal M602 (`3 ∤ u`) Non-Branching (`C3-L1`)

Standalone zero-`sorry` Lean 4 formalization of `C3-L1`:
For every `u, q, v : ℤ` with `¬ (3 ∣ u)`, the `M602` transition relation on `ℤ × Gap`
satisfies:
1. `m602_dest_nonzero`: `D_{i+1} ≠ 0` (so `D = 0` has in-degree `0`);
2. `m602_v3_recovery`: `9 ∣ D_{i+1}` and `27 ∣ D_{i+1} ↔ h_i = Gap.h4`;
3. `m602_reverse_uniqueness`: every state has in-degree `≤ 1`;
4. `m602_finite_indegree_le_one_cycle`: on any finite state space, any infinite path
   under a relation with in-degree `≤ 1` is eventually periodic.

Note: `3 ∣ u` (e.g. `u = 171, v = 8` in `K_{B,no44}`) and irrational `η_P / ξ` remain
outside the scope of `C3-L1`.
-/

namespace M602UniversalNonBranching

/-- Gap value in `{3, 4}`. -/
inductive Gap : Type
  | h3 : Gap
  | h4 : Gap
  deriving DecidableEq, Repr

instance : Fintype Gap where
  elems := {.h3, .h4}
  complete x := by cases x <;> simp

/-- `M602` state `(D_i, h_i)`. -/
abbrev State : Type := ℤ × Gap

/-- Numeric value of `Gap`. -/
def gapVal : Gap → ℕ
  | .h3 => 3
  | .h4 => 4

/-- Carry bit `e_i ∈ {0, 1}` determined by `(h_i, h_{i+1})`:
`e(h3, _) = 0`, `e(h4, h4) = 0`, `e(h4, h3) = 1`. -/
def eVal : Gap → Gap → ℤ
  | .h3, _ => 0
  | .h4, .h4 => 0
  | .h4, .h3 => 1

/-- Exact `M602` transition relation:
`2 ^ h_i * D_{i+1} = 3 ^ (h_i - 1) * (3 * D_i - u - 3 * q * v * e_i)`. -/
def Step (u q v : ℤ) (s1 s2 : State) : Prop :=
  (2 ^ gapVal s1.2 : ℤ) * s2.1 =
    (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2)

private lemma not_dvd_three_rhs {u q v D1 : ℤ} {g1 g2 : Gap} (hu : ¬ (3 ∣ u)) :
    ¬ (3 ∣ (3 * D1 - u - 3 * q * v * eVal g1 g2)) := by
  intro h
  apply hu
  rcases h with ⟨k, hk⟩
  refine ⟨D1 - q * v * eVal g1 g2 - k, ?_⟩
  linarith

/-- 1. `D_{i+1} = 0` is unreachable (in-degree `0`) whenever `3 ∤ u`. -/
theorem m602_dest_nonzero {u q v : ℤ} {s1 s2 : State}
    (hu : ¬ (3 ∣ u)) (hstep : Step u q v s1 s2) : s2.1 ≠ 0 := by
  intro h0
  rw [Step, h0, mul_zero] at hstep
  have hpow : (3 ^ (gapVal s1.2 - 1) : ℤ) ≠ 0 := by
    cases s1.2 <;> norm_num [gapVal]
  have hrhs : 3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2 = 0 := by
    rcases mul_eq_zero.mp hstep.symm with h | h
    · exact absurd h hpow
    · exact h
  have h3 : 3 ∣ (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2) := by
    rw [hrhs]
    exact dvd_zero 3
  exact not_dvd_three_rhs hu h3

/-- 2. Exact `3`-adic valuation recovery: `9 ∣ D_{i+1}` and `27 ∣ D_{i+1} ↔ h_i = 4`. -/
theorem m602_v3_recovery {u q v : ℤ} {s1 s2 : State}
    (hu : ¬ (3 ∣ u)) (hstep : Step u q v s1 s2) :
    (9 ∣ s2.1) ∧ (27 ∣ s2.1 ↔ s1.2 = Gap.h4) := by
  have hm : ¬ (3 ∣ (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2)) :=
    not_dvd_three_rhs hu
  cases hg : s1.2
  · have hstep' := hstep
    rw [Step, hg, gapVal] at hstep'
    norm_num at hstep'
    have h89 : 9 ∣ (8 : ℤ) * s2.1 := by
      refine ⟨3 * s1.1 - u - 3 * q * v * eVal .h3 s2.2, ?_⟩
      linarith
    have hcop : IsCoprime (9 : ℤ) 8 := by
      refine ⟨1, -1, ?_⟩
      norm_num
    have h9 : 9 ∣ s2.1 := hcop.dvd_of_dvd_mul_left h89
    refine ⟨h9, ?_⟩
    constructor
    · intro h27
      rcases h27 with ⟨k, hk⟩
      exfalso
      apply hm
      refine ⟨8 * k, ?_⟩
      rw [hg]
      linarith
    · intro h4
      cases h4
  · have hstep' := hstep
    rw [Step, hg, gapVal] at hstep'
    norm_num at hstep'
    have h16_27 : 27 ∣ (16 : ℤ) * s2.1 := by
      refine ⟨3 * s1.1 - u - 3 * q * v * eVal .h4 s2.2, ?_⟩
      linarith
    have hcop : IsCoprime (27 : ℤ) 16 := by
      refine ⟨3, -5, ?_⟩
      norm_num
    have h27 : 27 ∣ s2.1 := hcop.dvd_of_dvd_mul_left h16_27
    have h9 : 9 ∣ s2.1 := dvd_trans (by norm_num) h27
    exact ⟨h9, ⟨fun _ => rfl, fun _ => h27⟩⟩

/-- 3. Reverse uniqueness (in-degree `≤ 1`): every state `s2` has at most one predecessor. -/
theorem m602_reverse_uniqueness {u q v : ℤ} {s1 s1' s2 : State}
    (hu : ¬ (3 ∣ u)) (hstep : Step u q v s1 s2) (hstep' : Step u q v s1' s2) :
    s1 = s1' := by
  have hrec := (m602_v3_recovery hu hstep).2
  have hrec' := (m602_v3_recovery hu hstep').2
  have hg : s1.2 = s1'.2 := by
    cases hg1 : s1.2 <;> cases hg2 : s1'.2
    · rfl
    · exfalso
      have h27 : 27 ∣ s2.1 := hrec'.mpr hg2
      have := hrec.mp h27
      rw [hg1] at this
      cases this
    · exfalso
      have h27 : 27 ∣ s2.1 := hrec.mpr hg1
      have := hrec'.mp h27
      rw [hg2] at this
      cases this
    · rfl
  have hD : s1.1 = s1'.1 := by
    have hs := hstep
    have hs' := hstep'
    rw [Step] at hs hs'
    rw [← hg] at hs'
    have hpow : (3 ^ (gapVal s1.2 - 1) : ℤ) ≠ 0 := by
      cases s1.2 <;> norm_num [gapVal]
    have heq : (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2) =
        (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1'.1 - u - 3 * q * v * eVal s1.2 s2.2) := by
      linarith
    have hcancel := mul_left_cancel₀ hpow heq
    linarith
  exact Prod.ext hD hg

/-! ## 4. Finite Graph Cycle Collapse (`in-degree ≤ 1` ⇒ Eventually Periodic) -/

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
  rcases hj with ⟨hj_gt, i, hi_ge, hi_lt, hij⟩
  refine ⟨i, j, hi_ge, hi_lt, hij, ?_⟩
  intro a b ha hab hb hab_eq
  have hlt_j : b < j := hb
  have hspec : N₀ < b ∧ ∃ i', N₀ ≤ i' ∧ i' < b ∧ f i' = f b :=
    ⟨by omega, a, by omega, hab, hab_eq⟩
  exact absurd (Nat.find_min hrep hlt_j) (not_not.mpr hspec)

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
    · -- At m = i + d₀ + p, f (i + d₀ + p) = f (i + t) forces d₀ % p = t, contradicting hd₀_ne
      have hprev_d : f (m - 1) = f (i + (d₀ - 1)) := by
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
    · -- At m > i + d₀ + p, step back one step using huniq
      have hm_gt : i + d₀ + p < m := by omega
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

/-- 4. Finite graph cycle collapse: on any finite state space `S`, any infinite path under
a transition relation `R` with in-degree `≤ 1` is eventually periodic. -/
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
      have hadd : i + (n - i) + p = i + ((n - i) + p) := by omega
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

end M602UniversalNonBranching
