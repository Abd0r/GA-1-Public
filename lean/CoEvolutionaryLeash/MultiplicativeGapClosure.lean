import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# Multiplicative Gap Closure

Standalone zero-`sorry` Lean 4 formalization of:
1. `shiftX`, `step_h3_shiftX`, `step_h4_shiftX`, `shiftX_bounds`.
2. `orbit_hits_every_band` and `unbounded_empty_bands_contradicts_survivor`.
3. `interval_residue_count`: exact cardinality of `{ G ∈ [L, U] | G ≡ a [ZMOD m] }`.
4. `counting_lt_bands_implies_empty_band` and `sublinear_counting_implies_empty_band`.
-/

namespace MultiplicativeGapClosure

/-- Shifted coordinate `X(G) = G + 9 / 19`. -/
def shiftX (G : ℚ) : ℚ := G + 9 / 19

/-- Exact `h = 3` step in `shiftX` coordinates. -/
theorem step_h3_shiftX (G G' : ℚ) (h : G' = (27 * G + 9) / 8) :
    shiftX G' = (27 / 8 : ℚ) * shiftX G := by
  rw [h]
  dsimp [shiftX]
  ring

/-- Exact `h = 4` step in `shiftX` coordinates. -/
theorem step_h4_shiftX (G G' : ℚ) (h : G' = (81 * G + 27) / 16) :
    shiftX G' = (81 / 16 : ℚ) * shiftX G - 9 / 38 := by
  rw [h]
  dsimp [shiftX]
  ring

/-- For `G ≥ 1`, both `h = 3` and `h = 4` satisfy `shiftX G < shiftX G' ≤ (81 / 16) * shiftX G`. -/
theorem shiftX_bounds (G G' : ℚ) (hG : 1 ≤ G)
    (hstep : G' = (27 * G + 9) / 8 ∨ G' = (81 * G + 27) / 16) :
    shiftX G < shiftX G' ∧ shiftX G' ≤ (81 / 16 : ℚ) * shiftX G := by
  have hX_ge : (28 / 19 : ℚ) ≤ shiftX G := by dsimp [shiftX]; linarith
  rcases hstep with h3 | h4
  · rw [step_h3_shiftX G G' h3]
    constructor <;> linarith
  · rw [step_h4_shiftX G G' h4]
    constructor <;> linarith

/-- Any unbounded strictly increasing sequence `X : ℕ → ℝ` with `X (n+1) ≤ (81/16) * X n`
hits every band `[T, (81/16) * T)` for `T > X 0`. -/
theorem orbit_hits_every_band (X : ℕ → ℝ)
    (_hinc : ∀ n, X n < X (n + 1))
    (hup : ∀ n, X (n + 1) ≤ (81 / 16 : ℝ) * X n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B ≤ X n)
    {T : ℝ} (hT : X 0 < T) :
    ∃ n : ℕ, T ≤ X n ∧ X n < (81 / 16 : ℝ) * T := by
  classical
  let n := Nat.find (hunb T)
  have hn : T ≤ X n := Nat.find_spec (hunb T)
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn
    linarith
  have hm_lt : X (n - 1) < T := by
    by_contra hge
    push Not at hge
    exact Nat.find_min (hunb T) (by omega : n - 1 < n) hge
  have hstep : X n ≤ (81 / 16 : ℝ) * X (n - 1) := by
    have := hup (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this
  refine ⟨n, hn, ?_⟩
  have hmul : (81 / 16 : ℝ) * X (n - 1) < (81 / 16 : ℝ) * T := by linarith
  exact lt_of_le_of_lt hstep hmul

/-- Unbounded empty bands contradict the existence of an infinite survivor. -/
theorem unbounded_empty_bands_contradicts_survivor (X : ℕ → ℝ)
    (hinc : ∀ n, X n < X (n + 1))
    (hup : ∀ n, X (n + 1) ≤ (81 / 16 : ℝ) * X n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B ≤ X n)
    (Survives : ℝ → ℕ → Prop)
    (hsurv : ∀ n k, Survives (X n) k)
    (Tseq : ℕ → ℝ) (kseq : ℕ → ℕ)
    (hT_unb : ∀ M : ℝ, ∃ j : ℕ, M < Tseq j)
    (hempty : ∀ j : ℕ, ¬ ∃ x : ℝ, Tseq j ≤ x ∧ x < (81 / 16 : ℝ) * Tseq j ∧ Survives x (kseq j)) :
    False := by
  obtain ⟨j, hj⟩ := hT_unb (X 0)
  obtain ⟨n, hn1, hn2⟩ := orbit_hits_every_band X hinc hup hunb hj
  exact hempty j ⟨X n, hn1, hn2, hsurv n (kseq j)⟩

/-- Exact count of integers in `[L, U]` congruent to `a` mod `m` (`1 ≤ m`). -/
theorem interval_residue_count (L U a m : ℤ) (_hLU : L ≤ U) (hm : 1 ≤ m) :
    ((Finset.Icc L U).filter (fun G => G ≡ a [ZMOD m])).card =
      Int.toNat ((U - a) / m - (L - 1 - a) / m) := by
  let A : ℤ := (L - 1 - a) / m + 1
  let B : ℤ := (U - a) / m
  have hm_pos : 0 < m := by omega
  have hbij : (Finset.Icc L U).filter (fun G => G ≡ a [ZMOD m]) =
      (Finset.Icc A B).image (fun k => a + m * k) := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hLG, hGU⟩, hmod⟩
      have hdvd : m ∣ G - a := Int.modEq_iff_dvd.mp hmod.symm
      rcases hdvd with ⟨k, hk⟩
      have hG_eq : G = a + m * k := by linarith
      refine ⟨k, ⟨?_, ?_⟩, hG_eq.symm⟩
      · have hlt : L - 1 - a < m * k := by linarith
        have hdiv : (L - 1 - a) / m < k := (Int.ediv_lt_iff_lt_mul hm_pos).mpr (by linarith)
        omega
      · have hle : m * k ≤ U - a := by linarith
        exact (Int.le_ediv_iff_mul_le hm_pos).mpr (by linarith)
    · rintro ⟨k, ⟨hkA, hkB⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hdiv : (L - 1 - a) / m < k := by omega
        have hlt : L - 1 - a < m * k := by
          have := (Int.ediv_lt_iff_lt_mul hm_pos).mp hdiv
          linarith
        linarith
      · have hmul : k * m ≤ U - a := (Int.le_ediv_iff_mul_le hm_pos).mp hkB
        linarith
      · rw [Int.modEq_iff_dvd]
        exact ⟨-k, by ring⟩
  rw [hbij, Finset.card_image_of_injective _ (fun k1 k2 h => by
    have : m * k1 = m * k2 := by linarith
    exact mul_left_cancel₀ (by omega : m ≠ 0) this)]
  rw [Int.card_Icc]
  congr 1
  dsimp [A, B]
  ring

/-- If a finite set `S` of survivors has `S.card < J - j₀` and `j₀ ≤ J`, then at least one
band `[(81/16)^j, (81/16)^(j+1))` with `j ∈ Finset.Ico j₀ J` contains no element of `S`. -/
theorem counting_lt_bands_implies_empty_band (S : Finset ℝ) (j₀ J : ℕ)
    (_hle : j₀ ≤ J) (hcard : S.card < J - j₀) :
    ∃ j ∈ Finset.Ico j₀ J,
      ∀ x ∈ S, ¬ ((81 / 16 : ℝ) ^ j ≤ x ∧ x < (81 / 16 : ℝ) ^ (j + 1)) := by
  by_contra h_all
  push Not at h_all
  let pick : ∀ j ∈ Finset.Ico j₀ J, ℝ := fun j hj => Classical.choose (h_all j hj)
  have hpick_mem : ∀ j (hj : j ∈ Finset.Ico j₀ J), pick j hj ∈ S := fun j hj =>
    (Classical.choose_spec (h_all j hj)).1
  have hpick_band : ∀ j (hj : j ∈ Finset.Ico j₀ J),
      (81 / 16 : ℝ) ^ j ≤ pick j hj ∧ pick j hj < (81 / 16 : ℝ) ^ (j + 1) := fun j hj =>
    (Classical.choose_spec (h_all j hj)).2
  have hinj : ∀ j1 (hj1 : j1 ∈ Finset.Ico j₀ J) j2 (hj2 : j2 ∈ Finset.Ico j₀ J),
      pick j1 hj1 = pick j2 hj2 → j1 = j2 := by
    intro j1 hj1 j2 hj2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := (hpick_band j1 hj1).2
      have h2 := (hpick_band j2 hj2).1
      have hpow : (81 / 16 : ℝ) ^ (j1 + 1) ≤ (81 / 16 : ℝ) ^ j2 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have h1 := (hpick_band j2 hj2).2
      have h2 := (hpick_band j1 hj1).1
      have hpow : (81 / 16 : ℝ) ^ (j2 + 1) ≤ (81 / 16 : ℝ) ^ j1 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  let f : ℕ → ℝ := fun j => if hj : j ∈ Finset.Ico j₀ J then pick j hj else 0
  have hle_card : (Finset.Ico j₀ J).card ≤ S.card :=
    Finset.card_le_card_of_injOn f
      (fun j hj => by
        have hj' : j ∈ Finset.Ico j₀ J := Finset.mem_coe.mp hj
        dsimp [f]
        split_ifs
        exact hpick_mem j hj')
      (fun j1 hj1 j2 hj2 heq => by
        have hj1' : j1 ∈ Finset.Ico j₀ J := Finset.mem_coe.mp hj1
        have hj2' : j2 ∈ Finset.Ico j₀ J := Finset.mem_coe.mp hj2
        dsimp [f] at heq
        split_ifs at heq
        exact hinj j1 hj1' j2 hj2' heq)
  rw [Nat.card_Ico] at hle_card
  omega

/-- Sublinear counting implies arbitrarily large empty bands `[(81/16)^j, (81/16)^(j+1))`
containing no precision-`k` survivor in `[1, 2^(β*k)]`. -/
theorem sublinear_counting_implies_empty_band {β : ℝ} (hβ : 0 < β)
    (S_k : ℕ → Finset ℝ)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ((S_k k).card : ℝ) < ε * (k : ℝ)) :
    ∀ M : ℝ, ∃ k : ℕ, ∃ T : ℝ, M < T ∧ (81 / 16 : ℝ) * T ≤ (2 : ℝ) ^ (β * (k : ℝ)) ∧
      ∀ x ∈ S_k k, ¬ (T ≤ x ∧ x < (81 / 16 : ℝ) * T) := by
  intro M
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog81_pos : 0 < Real.log (81 / 16) := Real.log_pos (by norm_num)
  set c := β * Real.log 2 / Real.log (81 / 16)
  have hc_pos : 0 < c := by positivity
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 81 / 16)
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * ((j₀ : ℝ) + 2)) / c)
  obtain ⟨k, hkK, hk_lt⟩ := hsub (c / 2) (by linarith) K
  have hk_real : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
  have hk_gt : 2 * ((j₀ : ℝ) + 2) / c < (k : ℝ) := lt_of_lt_of_le hK hk_real
  have hck_gt : 2 * ((j₀ : ℝ) + 2) < c * (k : ℝ) := by
    have := (div_lt_iff₀ hc_pos).mp hk_gt
    linarith
  let J := Nat.floor (c * (k : ℝ))
  have hJ_gt : (j₀ : ℝ) + 1 < (J : ℝ) := by
    have hfl := Nat.lt_floor_add_one (c * (k : ℝ))
    linarith
  have hJ_ge : j₀ + 1 ≤ J := by
    have : (j₀ + 1 : ℝ) < (J : ℝ) := by linarith
    exact_mod_cast this.le
  have hcard_lt : ((S_k k).card : ℝ) < (J : ℝ) - (j₀ : ℝ) := by
    have h1 : (c / 2) * (k : ℝ) < c * (k : ℝ) - 1 - (j₀ : ℝ) := by linarith
    have hfl : c * (k : ℝ) - 1 < (J : ℝ) := by
      have := Nat.lt_floor_add_one (c * (k : ℝ))
      linarith
    linarith
  have hcard_nat : (S_k k).card < J - j₀ := by
    have h1 : ((S_k k).card : ℝ) < ((J - j₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : j₀ ≤ J)]
      exact hcard_lt
    exact_mod_cast h1
  obtain ⟨j, hj_mem, hj_empty⟩ := counting_lt_bands_implies_empty_band (S_k k) j₀ J (by omega) hcard_nat
  have hj_ge : j₀ ≤ j := (Finset.mem_Ico.mp hj_mem).1
  have hj_lt : j < J := (Finset.mem_Ico.mp hj_mem).2
  refine ⟨k, (81 / 16 : ℝ) ^ j, ?_, ?_, ?_⟩
  · have hpow : (81 / 16 : ℝ) ^ j₀ ≤ (81 / 16 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) hj_ge
    linarith
  · have hpow1 : (81 / 16 : ℝ) * (81 / 16 : ℝ) ^ j = (81 / 16 : ℝ) ^ (j + 1) := by
      rw [pow_succ']
    have hpow2 : (81 / 16 : ℝ) ^ (j + 1) ≤ (81 / 16 : ℝ) ^ J :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hJ_le : (J : ℝ) ≤ c * (k : ℝ) := Nat.floor_le (by positivity)
    have hlog_le : (J : ℝ) * Real.log (81 / 16) ≤ (β * (k : ℝ)) * Real.log 2 := by
      have h1 := mul_le_mul_of_nonneg_right hJ_le hlog81_pos.le
      have h2 : c * (k : ℝ) * Real.log (81 / 16) = (β * (k : ℝ)) * Real.log 2 := by
        dsimp [c]
        field_simp
      linarith
    have hrpow_le : (81 / 16 : ℝ) ^ J ≤ (2 : ℝ) ^ (β * (k : ℝ)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (81 / 16 : ℝ) ^ J),
        ← Real.exp_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (β * (k : ℝ)))]
      rw [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr hlog_le
    linarith
  · intro x hx
    have h1 := hj_empty x hx
    rwa [pow_succ'] at h1

end MultiplicativeGapClosure
