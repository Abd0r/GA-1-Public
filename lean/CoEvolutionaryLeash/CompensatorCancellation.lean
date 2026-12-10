import Mathlib

/-!
# CV-26: Compensator Conservation and Cancellation

Formalizes:
- Law 66 sum identities: `A_43 + A_44 = A_4` and `C_43 + C_44 = C_4`.
- `16 * C_43 + 81 = 3^T * j` when `A_43(T) = 81 * 2^(T - 4)` and `3^T * P_43 = A_43 + 2^T * C_43`.
- Under `3 ∣ P_43`, `3 ∣ j`, `j ≠ 0`, and `|C_43| ≥ (3 * 3^T - 81) / 16`.
- Ratio amplification `|C_43| / C_4 ≥ (16^(ℓ - 1) / 891) * (3 - 81 / 3^T)` and the
  strict inequality `|C_43| / C_4 > 1792 / 297` for `ℓ = 3, T ≥ 5`.
-/

namespace CompensatorCancellation

theorem compensator_sum_conservation (T : ℕ)
    (A43 A44 A4 C43 C44 C4 P43 P44 P4 : ℤ)
    (hA : A43 + A44 = A4)
    (hP : P43 + P44 = P4)
    (h43 : 3 ^ T * P43 = A43 + 2 ^ T * C43)
    (h44 : 3 ^ T * P44 = A44 + 2 ^ T * C44)
    (h4 : 3 ^ T * P4 = A4 + 2 ^ T * C4) :
    C43 + C44 = C4 := by
  have h1 : (2 : ℤ) ^ T * (C43 + C44) = (2 : ℤ) ^ T * C4 := by
    have : (3 : ℤ) ^ T * (P43 + P44) = (A43 + A44) + (2 : ℤ) ^ T * (C43 + C44) := by linarith
    rw [hP, hA, h4] at this
    linarith
  have h2T : (2 : ℤ) ^ T ≠ 0 := by positivity
  exact mul_left_cancel₀ h2T h1

theorem compensator_43_ternary_equation (T : ℕ) (hT : 4 ≤ T)
    (C43 P43 : ℤ)
    (h43 : 3 ^ T * P43 = 81 * 2 ^ (T - 4) + 2 ^ T * C43) :
    ∃ j : ℤ, P43 = 2 ^ (T - 4) * j ∧ 16 * C43 + 81 = 3 ^ T * j := by
  have h2pow : (2 : ℤ) ^ T = 16 * (2 : ℤ) ^ (T - 4) := by
    have : T = 4 + (T - 4) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  have hdvd : (2 : ℤ) ^ (T - 4) ∣ 3 ^ T * P43 := by
    rw [h43, h2pow]
    exact ⟨81 + 16 * C43, by ring⟩
  have hcop : IsCoprime ((2 : ℤ) ^ (T - 4)) ((3 : ℤ) ^ T) :=
    (by decide : IsCoprime (2 : ℤ) 3).pow_left.pow_right
  rcases hcop.dvd_of_dvd_mul_left hdvd with ⟨j, hj⟩
  refine ⟨j, hj, ?_⟩
  have h2pos : (2 : ℤ) ^ (T - 4) ≠ 0 := by positivity
  have heq : (2 : ℤ) ^ (T - 4) * (16 * C43 + 81) = (2 : ℤ) ^ (T - 4) * (3 ^ T * j) := by
    calc (2 : ℤ) ^ (T - 4) * (16 * C43 + 81)
        = 81 * (2 : ℤ) ^ (T - 4) + (2 : ℤ) ^ T * C43 := by rw [h2pow]; ring
      _ = (3 : ℤ) ^ T * P43 := h43.symm
      _ = (2 : ℤ) ^ (T - 4) * (3 ^ T * j) := by rw [hj]; ring
  exact mul_left_cancel₀ h2pos heq

theorem compensator_43_abs_lb (T : ℕ) (_hT : 4 ≤ T) (C43 P43 j : ℤ)
    (hP_eq : P43 = 2 ^ (T - 4) * j)
    (h3P : (3 : ℤ) ∣ P43)
    (h16 : 16 * C43 + 81 = 3 ^ T * j)
    (hj0 : j ≠ 0) :
    ((3 : ℝ) * (3 : ℝ) ^ T - 81) / 16 ≤ |(C43 : ℝ)| := by
  have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ (T - 4)) :=
    (by decide : IsCoprime (3 : ℤ) 2).pow_right
  have h3j : (3 : ℤ) ∣ j := hcop.dvd_of_dvd_mul_left (by rw [← hP_eq]; exact h3P)
  have hj_abs : (3 : ℤ) ≤ |j| := by
    rcases h3j with ⟨k, rfl⟩
    have hk : k ≠ 0 := by intro h; rw [h, mul_zero] at hj0; exact hj0 rfl
    have h1 : 1 ≤ |k| := Int.one_le_abs hk
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)]
    linarith
  have hj_absR : (3 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hj_abs
  have h16R : (16 : ℝ) * (C43 : ℝ) + 81 = (3 : ℝ) ^ T * (j : ℝ) := by exact_mod_cast h16
  have htri : (3 : ℝ) ^ T * |(j : ℝ)| ≤ 16 * |(C43 : ℝ)| + 81 := by
    calc (3 : ℝ) ^ T * |(j : ℝ)|
        = |(3 : ℝ) ^ T * (j : ℝ)| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ T)]
      _ = |16 * (C43 : ℝ) + 81| := by rw [h16R]
      _ ≤ |16 * (C43 : ℝ)| + |(81 : ℝ)| := abs_add_le _ _
      _ = 16 * |(C43 : ℝ)| + 81 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_pos (by norm_num : (0 : ℝ) < 81)]
  have h3T_lb : 3 * (3 : ℝ) ^ T ≤ 16 * |(C43 : ℝ)| + 81 := by
    have : 3 * (3 : ℝ) ^ T ≤ (3 : ℝ) ^ T * |(j : ℝ)| := by
      nlinarith [show (0 : ℝ) < (3 : ℝ) ^ T by positivity]
    linarith
  linarith

theorem compensator_cancellation_ratio_lb (T ell : ℕ) (C4 C43 : ℝ)
    (hC4_pos : 0 < C4)
    (hC4_ub : C4 ≤ (891 : ℝ) / (16 : ℝ) ^ ell * (3 : ℝ) ^ T)
    (hC43_lb : ((3 : ℝ) * (3 : ℝ) ^ T - 81) / 16 ≤ |C43|)
    (_hnum_nn : 0 ≤ (3 : ℝ) - 81 / (3 : ℝ) ^ T) :
    (16 : ℝ) ^ (ell - 1 : ℤ) / 891 * (3 - 81 / (3 : ℝ) ^ T) ≤ |C43| / C4 := by
  have h3T_pos : (0 : ℝ) < (3 : ℝ) ^ T := by positivity
  have hC43_rewrite : (3 : ℝ) ^ T / 16 * (3 - 81 / (3 : ℝ) ^ T) ≤ |C43| := by
    have heq : (3 : ℝ) ^ T / 16 * (3 - 81 / (3 : ℝ) ^ T) = ((3 : ℝ) * (3 : ℝ) ^ T - 81) / 16 := by
      field_simp
    linarith
  have hinv : (16 : ℝ) ^ ell / (891 * (3 : ℝ) ^ T) ≤ 1 / C4 := by
    rw [div_le_div_iff₀ (by positivity) hC4_pos]
    have heq : 1 * (891 * (3 : ℝ) ^ T) = (891 / (16 : ℝ) ^ ell * (3 : ℝ) ^ T) * (16 : ℝ) ^ ell := by
      field_simp
    nlinarith [show (0 : ℝ) ≤ (16 : ℝ) ^ ell by positivity]
  have hpow : (16 : ℝ) ^ (ell - 1 : ℤ) = (16 : ℝ) ^ ell / 16 := by
    have h16 : (16 : ℝ) ≠ 0 := by norm_num
    rw [sub_eq_add_neg, zpow_add₀ h16, zpow_natCast, zpow_neg, zpow_one, div_eq_mul_inv]
  calc (16 : ℝ) ^ (ell - 1 : ℤ) / 891 * (3 - 81 / (3 : ℝ) ^ T)
      = ((3 : ℝ) ^ T / 16 * (3 - 81 / (3 : ℝ) ^ T)) * ((16 : ℝ) ^ ell / (891 * (3 : ℝ) ^ T)) := by
          rw [hpow]; field_simp
    _ ≤ |C43| * (1 / C4) := by
          gcongr
    _ = |C43| / C4 := by ring

theorem compensator_ell3_strict_ratio (T : ℕ) (C4 C43 : ℝ)
    (hC4_pos : 0 < C4)
    (hC4_ub : C4 ≤ (891 : ℝ) / (16 : ℝ) ^ 3 * (3 : ℝ) ^ T)
    (hC43_lb : ((21 : ℝ) * (3 : ℝ) ^ T + 81) / 16 ≤ |C43|) :
    (1792 : ℝ) / 297 < |C43| / C4 := by
  have h3T_pos : (0 : ℝ) < (3 : ℝ) ^ T := by positivity
  have hC4_lt : 0 < (81 : ℝ) / 16 := by norm_num
  have h_num : (21 : ℝ) * (3 : ℝ) ^ T / 16 < |C43| := by linarith
  have h_inv : (16 : ℝ) ^ 3 / (891 * (3 : ℝ) ^ T) ≤ 1 / C4 := by
    rw [div_le_div_iff₀ (by positivity) hC4_pos]
    have heq : 1 * (891 * (3 : ℝ) ^ T) = (891 / (16 : ℝ) ^ 3 * (3 : ℝ) ^ T) * (16 : ℝ) ^ 3 := by
      field_simp
    nlinarith [show (0 : ℝ) ≤ (16 : ℝ) ^ 3 by positivity]
  calc (1792 : ℝ) / 297
      = ((21 : ℝ) * (3 : ℝ) ^ T / 16) * ((16 : ℝ) ^ 3 / (891 * (3 : ℝ) ^ T)) := by
          field_simp; norm_num
    _ < |C43| * ((16 : ℝ) ^ 3 / (891 * (3 : ℝ) ^ T)) := by
          exact mul_lt_mul_of_pos_right h_num (by positivity)
    _ ≤ |C43| * (1 / C4) := by
          exact mul_le_mul_of_nonneg_left h_inv (abs_nonneg _)
    _ = |C43| / C4 := by ring

end CompensatorCancellation
