import Mathlib

/-!
# CV-27 & CV-28: Cross-Cut Arithmetic Constraints & Terminal Congruence Redundancy

Formalizes:
- `CV-27`: Gap-4 cut transport `2^{p_j} B_{j+1} = 3^{p_j} (B_j - 1)`,
  `2^{p_j} W_{j+1} = 3^{p_j} (W_j - b_j)`, ratio identity `R_{j+1} = R_j + (R_j - b_j)/(B_j - 1)`,
  trajectory difference amplification `Δ_{j+1} = (B_j / (B_j - 1)) Δ_j` (non-contraction for `B_j > 1`),
  and reduced compensator congruence `v ≡ -2^{-T} (A_{43}(T) / 3^p) (mod 3^{T - p + 1})`
  with invariant modulus-to-parent-height ratio `3^{T - p + 1} / u = 3^{T + 1} / C_4`.
- `CV-28`: Terminal congruence dominance `U_m ∈ ℤ → U_i ∈ ℤ` (`i ≤ m`),
  and finite-horizon gauge perturbation `U' = U + 3 * 2^T * j`, `V' = V - 3 * 2^T * j`
  preserving conservation, all `U_i ∈ ℤ`, and `3 ∣ U`.
-/

namespace CrossCutArithmeticConstraints

theorem gap4_cut_ratio_transport (B_j B_next W_j W_next b_j : ℚ) (p_j : ℕ)
    (hB_ne : B_j - 1 ≠ 0) (hBj_ne : B_j ≠ 0)
    (hB : (2 : ℚ) ^ p_j * B_next = (3 : ℚ) ^ p_j * (B_j - 1))
    (hW : (2 : ℚ) ^ p_j * W_next = (3 : ℚ) ^ p_j * (W_j - b_j)) :
    W_next / B_next = W_j / B_j + (W_j / B_j - b_j) / (B_j - 1) := by
  have h2p : (2 : ℚ) ^ p_j ≠ 0 := by positivity
  have h3p : (3 : ℚ) ^ p_j ≠ 0 := by positivity
  have hB_eq : B_next = (3 / 2 : ℚ) ^ p_j * (B_j - 1) := by
    rw [div_pow]; field_simp; linarith
  have hW_eq : W_next = (3 / 2 : ℚ) ^ p_j * (W_j - b_j) := by
    rw [div_pow]; field_simp; linarith
  rw [hW_eq, hB_eq]
  have h32 : (3 / 2 : ℚ) ^ p_j ≠ 0 := by positivity
  field_simp
  ring

theorem gap4_trajectory_noncontraction (B_j W_j W_j' b_j : ℚ) (hB : 1 < B_j) :
    let R := W_j / B_j
    let R' := W_j' / B_j
    let R_next := R + (R - b_j) / (B_j - 1)
    let R_next' := R' + (R' - b_j) / (B_j - 1)
    R_next - R_next' = (B_j / (B_j - 1)) * (R - R') ∧
      |R - R'| < |R_next - R_next'| ∨ R = R' := by
  dsimp only
  have hB1 : B_j - 1 ≠ 0 := by linarith
  have h_id : (W_j / B_j + (W_j / B_j - b_j) / (B_j - 1)) -
      (W_j' / B_j + (W_j' / B_j - b_j) / (B_j - 1)) =
      (B_j / (B_j - 1)) * (W_j / B_j - W_j' / B_j) := by
    field_simp
    ring
  by_cases hEq : W_j / B_j = W_j' / B_j
  · right; exact hEq
  · left
    refine ⟨h_id, ?_⟩
    rw [h_id, abs_mul, abs_of_pos (div_pos (show 0 < B_j by linarith) (show 0 < B_j - 1 by linarith))]
    have hgt1 : 1 < B_j / (B_j - 1) := by
      rw [one_lt_div (by linarith)]
      linarith
    have hpos : 0 < |W_j / B_j - W_j' / B_j| := abs_pos.mpr (sub_ne_zero.mpr hEq)
    nlinarith

theorem reduced_compensator_congruence (T p : ℕ) (hpT : p ≤ T)
    (C4 C43 u v A43 P43 : ℤ)
    (_hu : C4 = 3 ^ p * u) (hv : C43 = 3 ^ p * v)
    (hA3p : (3 : ℤ) ^ p ∣ A43)
    (hrep : 3 ^ T * P43 = A43 + 2 ^ T * C43)
    (h3P : (3 : ℤ) ∣ P43) :
    (3 : ℤ) ^ (T - p + 1) ∣ 2 ^ T * v + A43 / 3 ^ p := by
  rcases hA3p with ⟨A_red, rfl⟩
  rcases h3P with ⟨k, rfl⟩
  have hAdiv : ((3 : ℤ) ^ p * A_red) / (3 : ℤ) ^ p = A_red :=
    Int.mul_ediv_cancel_left _ (by positivity)
  rw [hAdiv]
  have hpow : (3 : ℤ) ^ T = (3 : ℤ) ^ p * (3 : ℤ) ^ (T - p) := by
    rw [← pow_add, show p + (T - p) = T by omega]
  have heq : (3 : ℤ) ^ p * ((3 : ℤ) ^ (T - p + 1) * k) =
      (3 : ℤ) ^ p * (2 ^ T * v + A_red) := by
    have h1 : (3 : ℤ) ^ T * (3 * k) = (3 : ℤ) ^ p * A_red + 2 ^ T * ((3 : ℤ) ^ p * v) := by
      rw [← hv]; exact hrep
    rw [hpow] at h1
    rw [pow_succ']
    linarith
  have h3p_ne : (3 : ℤ) ^ p ≠ 0 := by positivity
  exact ⟨k, mul_left_cancel₀ h3p_ne heq |>.symm⟩

theorem reduced_modulus_height_ratio_invariant (T p : ℕ) (hpT : p ≤ T) (C4 u : ℝ)
    (hC4 : C4 = (3 : ℝ) ^ p * u) (hu : u ≠ 0) :
    (3 : ℝ) ^ (T - p + 1) / u = (3 : ℝ) ^ (T + 1) / C4 := by
  rw [hC4]
  have hpow : (3 : ℝ) ^ (T + 1) = (3 : ℝ) ^ p * (3 : ℝ) ^ (T - p + 1) := by
    rw [← pow_add, show p + (T - p + 1) = T + 1 by omega]
  rw [hpow]
  have h3p : (3 : ℝ) ^ p ≠ 0 := by positivity
  field_simp

theorem terminal_congruence_implies_prefix (t_i T : ℕ) (hit : t_i ≤ T)
    (A_i A_m U : ℤ)
    (hA : (2 : ℤ) ^ t_i ∣ A_m - 3 ^ (T - t_i) * A_i)
    (hUm : (2 : ℤ) ^ T ∣ 3 ^ T * U - A_m) :
    (2 : ℤ) ^ t_i ∣ 3 ^ t_i * U - A_i := by
  have h2_le : (2 : ℤ) ^ t_i ∣ 3 ^ T * U - A_m :=
    dvd_trans (pow_dvd_pow 2 hit) hUm
  have h_sum : (2 : ℤ) ^ t_i ∣ (3 ^ T * U - A_m) + (A_m - 3 ^ (T - t_i) * A_i) :=
    dvd_add h2_le hA
  have hid : (3 : ℤ) ^ T * U - A_m + (A_m - 3 ^ (T - t_i) * A_i) =
      3 ^ (T - t_i) * (3 ^ t_i * U - A_i) := by
    have hpow : (3 : ℤ) ^ T = 3 ^ (T - t_i) * 3 ^ t_i := by
      rw [← pow_add, show T - t_i + t_i = T by omega]
    rw [hpow]
    ring
  rw [hid] at h_sum
  have hcop : IsCoprime ((2 : ℤ) ^ t_i) ((3 : ℤ) ^ (T - t_i)) :=
    (by decide : IsCoprime (2 : ℤ) 3).pow_left.pow_right
  exact hcop.dvd_of_dvd_mul_left h_sum

theorem finite_horizon_gauge_freedom (T : ℕ) (A B D U V X Y j : ℤ)
    (hX : 3 * X = 3 * D - 2 * U) (hY : X + Y = A) (hV : U + V = B) (h3U : (3 : ℤ) ∣ U) :
    let U' := U + 3 * 2 ^ T * j
    let V' := V - 3 * 2 ^ T * j
    let X' := X - 2 ^ (T + 1) * j
    let Y' := Y + 2 ^ (T + 1) * j
    3 * X' = 3 * D - 2 * U' ∧
    X' + Y' = A ∧
    U' + V' = B ∧
    (3 : ℤ) ∣ U' ∧
    (2 : ℤ) ^ T ∣ U' - U := by
  dsimp only
  refine ⟨?_, by linarith, by linarith, ?_, ⟨3 * j, by ring⟩⟩
  · rw [show (2 : ℤ) ^ (T + 1) = 2 * 2 ^ T by rw [pow_succ']]
    linarith
  · exact dvd_add h3U ⟨2 ^ T * j, by ring⟩

end CrossCutArithmeticConstraints
