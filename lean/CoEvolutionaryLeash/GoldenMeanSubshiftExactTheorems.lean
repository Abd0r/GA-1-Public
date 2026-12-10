import Mathlib

/-!
# GA-1 Golden-Mean Subshift Exact Fractional-Part Diameter, Ultrametric Capacity,
# Morphism Embedding, & Compressed IFS Theorems (Module #66)

100% elementary, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4 formalization of
the four theorem families from Round 36 / Section 40:

1. **Section 1 — Exact Golden-Mean Real Fractional-Part Diameter (`> 1/3` for all `K ≥ 1`):**
   - `rMaxGM`, `rMinGM`.
   - `goldenMean_diam_exact`: for all `K ≥ 1`,
     `rMaxGM K - rMinGM K = 1 / 3 + (1 / 9) * (2 / 3 : ℚ) ^ (3 * K) / ((1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (2 * K + 1)))`.
   - `goldenMean_diam_gt_one_third`: for all `K ≥ 1`, `1 / 3 < rMaxGM K - rMinGM K`.
   - `goldenMean_diam_lt_full_diam`: for all `K ≥ 1`,
     `rMaxGM K - rMinGM K < 1 / 3 + (1 / 9) * (2 / 3 : ℚ) ^ (2 * K) / ((1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (K + 1)))`.

2. **Section 2 — Exact Golden-Mean Ultrametric Capacity Equilibrium Identities (all `K ≥ 1`):**
   - For any real `K ≥ 1`, with `U := K + Real.sqrt (K * (2 * K + 1))` and
     `p := Real.sqrt (2 * K + 1) / (Real.sqrt K + Real.sqrt (2 * K + 1))`:
   - `gm_equilibrium_weight_bounds`: `0 < p ∧ p < 1`.
   - `gm_equilibrium_branch0_eq`: `p * (U + K) + (1 - p) * K = U`.
   - `gm_equilibrium_branch1_eq`: `p * K + (1 - p) * (U + 2 * K + 1) = U`.
   - `gm_capacity_quadratic`: `U ^ 2 - 2 * K * U - K * (K + 1) = 0 ∧ 2 * K < U`.
   - `gm_capacity_K4_exact`: `(4 : ℝ) + Real.sqrt (4 * (2 * 4 + 1)) = 10`.

3. **Section 3 — Exact Golden-Mean 2-Branch IFS Composition & `K = 1` Negative Witness:**
   - `phi0`, `phi1`, `psi1`.
   - `psi1_closed_form`:
     `psi1 K x = (2 / 3 : ℚ) ^ (2 * K + 1) * x - ((2 : ℚ) ^ (K + 1) + (3 : ℚ) ^ (K + 1)) / (3 : ℚ) ^ (2 * K + 1)`.
   - `gm_K1_negative_fixed_point`: `phi0 1 (-1) = -1`.

4. **Section 4 — Morphism Embedding `0 ↦ 00, 1 ↦ 10` into the Golden-Mean Subshift:**
   - `IsGoldenMeanWord`, `embedGM`.
   - `embedGM_isGoldenMean`: for any binary word `w`, `IsGoldenMeanWord (embedGM w)`.
   - `embedGM_injective`: `embedGM w₁ = embedGM w₂ → w₁ = w₂`.
-/

namespace GoldenMeanSubshiftExact

/-! ## Section 1: Exact Golden-Mean Real Fractional-Part Diameter (`> 1/3` for all `K ≥ 1`) -/

/-- Exact upper endpoint of the golden-mean fractional-part interval at threshold `K`. -/
def rMaxGM (K : ℕ) : ℚ :=
  1 / (3 * (1 - (2 / 3 : ℚ) ^ K))

/-- Exact lower endpoint of the golden-mean fractional-part interval at threshold `K`. -/
def rMinGM (K : ℕ) : ℚ :=
  (2 / 3 : ℚ) ^ K * (1 + (2 / 3 : ℚ) ^ K) / (3 * (1 - (2 / 3 : ℚ) ^ (2 * K + 1)))

private lemma two_thirds_pow_lt_one {n : ℕ} (hn : 1 ≤ n) : (2 / 3 : ℚ) ^ n < 1 := by
  have h0 : (0 : ℚ) ≤ 2 / 3 := by norm_num
  have h1 : (2 / 3 : ℚ) < 1 := by norm_num
  exact pow_lt_one₀ h0 h1 (by omega)

private lemma one_sub_two_thirds_pow_pos {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℚ) < 1 - (2 / 3 : ℚ) ^ n :=
  sub_pos.mpr (two_thirds_pow_lt_one hn)

/-- Exact closed-form golden-mean fractional-part diameter for all `K ≥ 1`. -/
theorem goldenMean_diam_exact {K : ℕ} (hK : 1 ≤ K) :
    rMaxGM K - rMinGM K =
      1 / 3 +
        (1 / 9) * (2 / 3 : ℚ) ^ (3 * K) /
          ((1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (2 * K + 1))) := by
  unfold rMaxGM rMinGM
  have hd1 : 1 - (2 / 3 : ℚ) ^ K ≠ 0 := ne_of_gt (one_sub_two_thirds_pow_pos hK)
  have hd2 : 1 - (2 / 3 : ℚ) ^ (2 * K + 1) ≠ 0 :=
    ne_of_gt (one_sub_two_thirds_pow_pos (by omega : 1 ≤ 2 * K + 1))
  have hpow2 : (2 / 3 : ℚ) ^ (2 * K + 1) = (2 / 3 : ℚ) * ((2 / 3 : ℚ) ^ K) ^ 2 := by
    rw [pow_succ, show 2 * K = K + K by omega, pow_add]
    ring
  have hpow3 : (2 / 3 : ℚ) ^ (3 * K) = ((2 / 3 : ℚ) ^ K) ^ 3 := by
    rw [show 3 * K = K * 3 by omega, pow_mul]
  rw [hpow2, hpow3]
  set t : ℚ := (2 / 3 : ℚ) ^ K
  have hd2' : 1 - (2 / 3 : ℚ) * t ^ 2 ≠ 0 := by rwa [← hpow2]
  have hden1 : 3 * (1 - t) ≠ 0 := mul_ne_zero (by norm_num) hd1
  have hden2 : 3 * (1 - (2 / 3 : ℚ) * t ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hd2'
  have hden12 : (1 - t) * (1 - (2 / 3 : ℚ) * t ^ 2) ≠ 0 := mul_ne_zero hd1 hd2'
  apply mul_right_cancel₀ (mul_ne_zero hden1 hden2)
  have e1 : 1 / (3 * (1 - t)) * (3 * (1 - t) * (3 * (1 - (2 / 3 : ℚ) * t ^ 2))) =
      3 * (1 - (2 / 3 : ℚ) * t ^ 2) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hden1, one_mul]
  have e2 : t * (1 + t) / (3 * (1 - (2 / 3 : ℚ) * t ^ 2)) *
      (3 * (1 - t) * (3 * (1 - (2 / 3 : ℚ) * t ^ 2))) =
      t * (1 + t) * (3 * (1 - t)) := by
    rw [mul_comm (3 * (1 - t)), ← mul_assoc, div_mul_cancel₀ _ hden2]
  have e3 : (1 / 9) * t ^ 3 / ((1 - t) * (1 - (2 / 3 : ℚ) * t ^ 2)) *
      (3 * (1 - t) * (3 * (1 - (2 / 3 : ℚ) * t ^ 2))) = t ^ 3 := by
    have h9 : 3 * (1 - t) * (3 * (1 - (2 / 3 : ℚ) * t ^ 2)) =
        9 * ((1 - t) * (1 - (2 / 3 : ℚ) * t ^ 2)) := by ring
    rw [h9, mul_comm (9 : ℚ), ← mul_assoc, div_mul_cancel₀ _ hden12]
    ring
  rw [sub_mul, add_mul, e1, e2, e3]
  ring

/-- The golden-mean fractional-part diameter strictly exceeds `1 / 3` for all `K ≥ 1`. -/
theorem goldenMean_diam_gt_one_third {K : ℕ} (hK : 1 ≤ K) :
    (1 / 3 : ℚ) < rMaxGM K - rMinGM K := by
  rw [goldenMean_diam_exact hK]
  have hnum : (0 : ℚ) < (1 / 9) * (2 / 3 : ℚ) ^ (3 * K) := by positivity
  have hden : (0 : ℚ) < (1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (2 * K + 1)) :=
    mul_pos (one_sub_two_thirds_pow_pos hK)
      (one_sub_two_thirds_pow_pos (by omega : 1 ≤ 2 * K + 1))
  have hexcess :
      (0 : ℚ) <
        (1 / 9) * (2 / 3 : ℚ) ^ (3 * K) /
          ((1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (2 * K + 1))) :=
    div_pos hnum hden
  linarith

/-- Forbidding `11` strictly shrinks the FLP excess compared to the full 2-shift diameter,
while keeping the diameter strictly above `1 / 3` for all `K ≥ 1`. -/
theorem goldenMean_diam_lt_full_diam {K : ℕ} (hK : 1 ≤ K) :
    rMaxGM K - rMinGM K <
      1 / 3 +
        (1 / 9) * (2 / 3 : ℚ) ^ (2 * K) /
          ((1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (K + 1))) := by
  rw [goldenMean_diam_exact hK]
  have hdK : (0 : ℚ) < 1 - (2 / 3 : ℚ) ^ K := one_sub_two_thirds_pow_pos hK
  have hdK1 : (0 : ℚ) < 1 - (2 / 3 : ℚ) ^ (K + 1) :=
    one_sub_two_thirds_pow_pos (by omega : 1 ≤ K + 1)
  have hd2K1 : (0 : ℚ) < 1 - (2 / 3 : ℚ) ^ (2 * K + 1) :=
    one_sub_two_thirds_pow_pos (by omega : 1 ≤ 2 * K + 1)
  have hpow_lt : (2 / 3 : ℚ) ^ (2 * K + 1) < (2 / 3 : ℚ) ^ (K + 1) := by
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hden_lt : 1 - (2 / 3 : ℚ) ^ (K + 1) < 1 - (2 / 3 : ℚ) ^ (2 * K + 1) := by linarith
  have ht_lt : (2 / 3 : ℚ) ^ K < 1 := two_thirds_pow_lt_one hK
  have ht2K_pos : (0 : ℚ) < (2 / 3 : ℚ) ^ (2 * K) := by positivity
  have hpow3 : (2 / 3 : ℚ) ^ (3 * K) = (2 / 3 : ℚ) ^ (2 * K) * (2 / 3 : ℚ) ^ K := by
    rw [← pow_add, show 2 * K + K = 3 * K by omega]
  have hnum_lt :
      (1 / 9) * (2 / 3 : ℚ) ^ (3 * K) < (1 / 9) * (2 / 3 : ℚ) ^ (2 * K) := by
    rw [hpow3]
    have hmul : (2 / 3 : ℚ) ^ (2 * K) * (2 / 3 : ℚ) ^ K < (2 / 3 : ℚ) ^ (2 * K) * 1 :=
      mul_lt_mul_of_pos_left ht_lt ht2K_pos
    linarith
  have hden_mul_lt :
      (1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (K + 1)) <
        (1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (2 * K + 1)) :=
    mul_lt_mul_of_pos_left hden_lt hdK
  have hfrac :
      (1 / 9) * (2 / 3 : ℚ) ^ (3 * K) /
          ((1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (2 * K + 1))) <
        (1 / 9) * (2 / 3 : ℚ) ^ (2 * K) /
          ((1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (K + 1))) := by
    have hstep1 :
        (1 / 9) * (2 / 3 : ℚ) ^ (3 * K) /
            ((1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (2 * K + 1))) <
          (1 / 9) * (2 / 3 : ℚ) ^ (2 * K) /
            ((1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (2 * K + 1))) :=
      div_lt_div_of_pos_right hnum_lt (mul_pos hdK hd2K1)
    have hstep2 :
        (1 / 9) * (2 / 3 : ℚ) ^ (2 * K) /
            ((1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (2 * K + 1))) <
          (1 / 9) * (2 / 3 : ℚ) ^ (2 * K) /
            ((1 - (2 / 3 : ℚ) ^ K) * (1 - (2 / 3 : ℚ) ^ (K + 1))) :=
      div_lt_div_of_pos_left (by positivity) (mul_pos hdK hdK1) hden_mul_lt
    exact lt_trans hstep1 hstep2
  linarith

/-! ## Section 2: Exact Golden-Mean Ultrametric Capacity Equilibrium Identities (all `K ≥ 1`) -/

/-- Strictly interior equilibrium weights `0 < p < 1` for the golden-mean ultrametric capacity
potential at any real `K ≥ 1`. -/
theorem gm_equilibrium_weight_bounds {K : ℝ} (hK : 1 ≤ K) :
    let p := Real.sqrt (2 * K + 1) / (Real.sqrt K + Real.sqrt (2 * K + 1))
    0 < p ∧ p < 1 := by
  dsimp only
  have hK_pos : 0 < K := by linarith
  have h2K1_pos : 0 < 2 * K + 1 := by linarith
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hs2 : 0 < Real.sqrt (2 * K + 1) := Real.sqrt_pos.mpr h2K1_pos
  have hden : 0 < Real.sqrt K + Real.sqrt (2 * K + 1) := by linarith
  refine ⟨div_pos hs2 hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- Branch-0 equilibrium identity for the golden-mean ultrametric capacity potential:
`p * (U + K) + (1 - p) * K = U`. -/
theorem gm_equilibrium_branch0_eq {K : ℝ} (hK : 1 ≤ K) :
    let U := K + Real.sqrt (K * (2 * K + 1))
    let p := Real.sqrt (2 * K + 1) / (Real.sqrt K + Real.sqrt (2 * K + 1))
    p * (U + K) + (1 - p) * K = U := by
  dsimp only
  have hK_nonneg : 0 ≤ K := by linarith
  have hK_pos : 0 < K := by linarith
  have h2K1_pos : 0 < 2 * K + 1 := by linarith
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hs2 : 0 < Real.sqrt (2 * K + 1) := Real.sqrt_pos.mpr h2K1_pos
  have hden : Real.sqrt K + Real.sqrt (2 * K + 1) ≠ 0 := by linarith
  have hmul : Real.sqrt (K * (2 * K + 1)) = Real.sqrt K * Real.sqrt (2 * K + 1) :=
    Real.sqrt_mul hK_nonneg (2 * K + 1)
  have hsK2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_nonneg
  rw [hmul]
  field_simp [hden]
  linear_combination -Real.sqrt (2 * K + 1) * hsK2

/-- Branch-1 equilibrium identity for the golden-mean ultrametric capacity potential:
`p * K + (1 - p) * (U + 2 * K + 1) = U`. -/
theorem gm_equilibrium_branch1_eq {K : ℝ} (hK : 1 ≤ K) :
    let U := K + Real.sqrt (K * (2 * K + 1))
    let p := Real.sqrt (2 * K + 1) / (Real.sqrt K + Real.sqrt (2 * K + 1))
    p * K + (1 - p) * (U + 2 * K + 1) = U := by
  dsimp only
  have hK_nonneg : 0 ≤ K := by linarith
  have hK_pos : 0 < K := by linarith
  have h2K1_nonneg : 0 ≤ 2 * K + 1 := by linarith
  have h2K1_pos : 0 < 2 * K + 1 := by linarith
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hs2 : 0 < Real.sqrt (2 * K + 1) := Real.sqrt_pos.mpr h2K1_pos
  have hden : Real.sqrt K + Real.sqrt (2 * K + 1) ≠ 0 := by linarith
  have hmul : Real.sqrt (K * (2 * K + 1)) = Real.sqrt K * Real.sqrt (2 * K + 1) :=
    Real.sqrt_mul hK_nonneg (2 * K + 1)
  have hs2_sq : Real.sqrt (2 * K + 1) ^ 2 = 2 * K + 1 := Real.sq_sqrt h2K1_nonneg
  rw [hmul]
  field_simp [hden]
  linear_combination -Real.sqrt K * hs2_sq

/-- Exact quadratic equation and lower bound for the golden-mean ultrametric capacity
potential `U = K + √(K (2 K + 1))`: `U ^ 2 - 2 * K * U - K * (K + 1) = 0` and `2 * K < U`. -/
theorem gm_capacity_quadratic {K : ℝ} (hK : 1 ≤ K) :
    let U := K + Real.sqrt (K * (2 * K + 1))
    U ^ 2 - 2 * K * U - K * (K + 1) = 0 ∧ 2 * K < U := by
  dsimp only
  have hprod : 0 ≤ K * (2 * K + 1) := by nlinarith
  have hs2 : Real.sqrt (K * (2 * K + 1)) ^ 2 = K * (2 * K + 1) := Real.sq_sqrt hprod
  have hgt : K < Real.sqrt (K * (2 * K + 1)) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  refine ⟨?_, by linarith⟩
  linear_combination hs2

/-- Exact integer capacity witness at `K = 4`: `U(4) = 4 + √(4 * 9) = 10`. -/
theorem gm_capacity_K4_exact :
    (4 : ℝ) + Real.sqrt (4 * (2 * 4 + 1)) = 10 := by
  have h36 : (4 : ℝ) * (2 * 4 + 1) = 6 ^ 2 := by norm_num
  rw [h36, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

/-! ## Section 3: Exact Golden-Mean 2-Branch IFS Composition & `K = 1` Negative Witness -/

/-- Branch-0 affine map `φ₀(x) = (2/3)^K * x - 1 / 3^K`. -/
def phi0 (K : ℕ) (x : ℚ) : ℚ :=
  (2 / 3 : ℚ) ^ K * x - 1 / (3 : ℚ) ^ K

/-- Branch-1 affine map `φ₁(x) = (2/3)^(K+1) * x - 1 / 3^K`. -/
def phi1 (K : ℕ) (x : ℚ) : ℚ :=
  (2 / 3 : ℚ) ^ (K + 1) * x - 1 / (3 : ℚ) ^ K

/-- Compressed golden-mean branch `ψ₁ = φ₁ ∘ φ₀` (eliminating forbidden `11`). -/
def psi1 (K : ℕ) (x : ℚ) : ℚ :=
  phi1 K (phi0 K x)

/-- Exact closed form of the compressed golden-mean branch `ψ₁ = φ₁ ∘ φ₀`. -/
theorem psi1_closed_form (K : ℕ) (x : ℚ) :
    psi1 K x =
      (2 / 3 : ℚ) ^ (2 * K + 1) * x -
        ((2 : ℚ) ^ (K + 1) + (3 : ℚ) ^ (K + 1)) / (3 : ℚ) ^ (2 * K + 1) := by
  unfold psi1 phi1 phi0
  have h3K_ne : (3 : ℚ) ^ K ≠ 0 := by positivity
  have h3K1_ne : (3 : ℚ) ^ (K + 1) ≠ 0 := by positivity
  have hexp : (2 / 3 : ℚ) ^ (K + 1) * (2 / 3 : ℚ) ^ K = (2 / 3 : ℚ) ^ (2 * K + 1) := by
    rw [← pow_add, show K + 1 + K = 2 * K + 1 by omega]
  have hdiv : (2 / 3 : ℚ) ^ (K + 1) = (2 : ℚ) ^ (K + 1) / (3 : ℚ) ^ (K + 1) := div_pow 2 3 (K + 1)
  have h3pow : (3 : ℚ) ^ (K + 1) * (3 : ℚ) ^ K = (3 : ℚ) ^ (2 * K + 1) := by
    rw [← pow_add, show K + 1 + K = 2 * K + 1 by omega]
  calc
    (2 / 3 : ℚ) ^ (K + 1) * ((2 / 3 : ℚ) ^ K * x - 1 / (3 : ℚ) ^ K) - 1 / (3 : ℚ) ^ K
        = ((2 / 3 : ℚ) ^ (K + 1) * (2 / 3 : ℚ) ^ K) * x -
            ((2 / 3 : ℚ) ^ (K + 1) * (1 / (3 : ℚ) ^ K) + 1 / (3 : ℚ) ^ K) := by ring
    _ = (2 / 3 : ℚ) ^ (2 * K + 1) * x -
            ((2 : ℚ) ^ (K + 1) / (3 : ℚ) ^ (K + 1) * (1 / (3 : ℚ) ^ K) + 1 / (3 : ℚ) ^ K) := by
          rw [hexp, hdiv]
    _ = (2 / 3 : ℚ) ^ (2 * K + 1) * x -
            ((2 : ℚ) ^ (K + 1) + (3 : ℚ) ^ (K + 1)) / (3 : ℚ) ^ (2 * K + 1) := by
          congr 1
          rw [← h3pow]
          field_simp [h3K_ne, h3K1_ne]

/-- At `K = 1`, `-1` is an exact fixed point of `φ₀`, so `-1 ∈ E₁^(GM) ∩ ℤ_{<0}` survives
even with `11` forbidden. -/
theorem gm_K1_negative_fixed_point : phi0 1 (-1) = -1 := by
  unfold phi0
  norm_num

/-! ## Section 4: Morphism Embedding `0 ↦ 00, 1 ↦ 10` into the Golden-Mean Subshift -/

/-- Golden-mean subshift predicate: binary word with no consecutive `1`s (`11` forbidden). -/
def IsGoldenMeanWord (δ : ℕ → ℕ) : Prop :=
  (∀ n, δ n = 0 ∨ δ n = 1) ∧ ∀ n, δ n = 1 → δ (n + 1) = 0

/-- Morphism embedding `0 ↦ 00, 1 ↦ 10` of any binary word `w : ℕ → ℕ` into the
golden-mean subshift `Σ_GM`. -/
def embedGM (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then w (n / 2) else 0

/-- Every binary word `w` maps under `embedGM` into a valid golden-mean word. -/
theorem embedGM_isGoldenMean (w : ℕ → ℕ) (hw : ∀ n, w n = 0 ∨ w n = 1) :
    IsGoldenMeanWord (embedGM w) := by
  refine ⟨?_, ?_⟩
  · intro n
    unfold embedGM
    split_ifs
    · exact hw (n / 2)
    · exact Or.inl rfl
  · intro n hn
    unfold embedGM at hn ⊢
    by_cases hmod : n % 2 = 0
    · have hnext : (n + 1) % 2 ≠ 0 := by omega
      simp [hnext]
    · simp [hmod] at hn

/-- The morphism embedding `embedGM` is injective, embedding an exact copy of the full
2-shift `{0, 1}^ℕ` inside the golden-mean subshift `Σ_GM`. -/
theorem embedGM_injective {w₁ w₂ : ℕ → ℕ} (h : embedGM w₁ = embedGM w₂) : w₁ = w₂ := by
  funext k
  have hk := congrFun h (2 * k)
  unfold embedGM at hk
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp [hmod, hdiv] at hk
  exact hk

end GoldenMeanSubshiftExact
