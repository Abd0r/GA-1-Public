import Mathlib

/-!
# CV-34 & CV-37: Centered-Residue Arithmetic Translation & Intrinsic-Residue Obstruction

Formalizes:
- `CV-34`: Centered-residue lower bound `|c_w| ≤ |P_w|` for `P_w = c_w + Q_d * z_w` (`|c_w| ≤ Q_d / 2`),
  exact integer row-carry equation `z_{av3} + z_{av4} = 8 * z_{av} + (c_{av} - c_{av3} - c_{av4}) / Q`,
  and exact weighted-column carry equation `3 * z_{3vb} + 2 * z_{4vb} = 81 * z_{vb} + defect / Q`.
- `CV-37`: Single-occurrence centered residue `c_{43} = -2^{18065}` and exact normalized
  intrinsic-height contribution `a^{3010} * |c_{43}| / 2^{9036} = (1/2) * (121/5)^{3010}`.
-/

namespace CenteredResidueArithmetic

theorem centered_rep_lb (c P Q z : ℤ) (hQ : 0 < Q)
    (hc_lo : -Q ≤ 2 * c) (hc_hi : 2 * c ≤ Q)
    (hP : P = c + Q * z) :
    |c| ≤ |P| := by
  by_cases hz : z = 0
  · rw [hP, hz, mul_zero, add_zero]
  · have hz1 : 1 ≤ |z| := Int.one_le_abs hz
    have hQz : Q ≤ Q * |z| := by nlinarith
    have htri : Q * |z| - |c| ≤ |P| := by
      have h1 : |Q * z| ≤ |P| + |c| := by
        have : Q * z = P - c := by linarith
        rw [this]
        exact abs_sub _ _
      rw [abs_mul, abs_of_pos hQ] at h1
      linarith
    have hc_abs : 2 * |c| ≤ Q := by
      have h2 : (0 : ℤ) < 2 := by norm_num
      rw [← abs_of_pos h2, ← abs_mul, abs_le]
      exact ⟨hc_lo, hc_hi⟩
    linarith

theorem row_carry_equation (P_av P_av3 P_av4 c_av c_av3 c_av4 z_av z_av3 z_av4 Q : ℤ)
    (hQ : Q ≠ 0)
    (hrow : P_av3 + P_av4 = P_av)
    (hP : P_av = c_av + 8 * Q * z_av)
    (hP3 : P_av3 = c_av3 + Q * z_av3)
    (hP4 : P_av4 = c_av4 + Q * z_av4) :
    Q * (z_av3 + z_av4 - 8 * z_av) = c_av - c_av3 - c_av4 ∧
      (z_av3 + z_av4 : ℚ) = 8 * z_av + (c_av - c_av3 - c_av4 : ℚ) / Q := by
  have h1 : Q * (z_av3 + z_av4 - 8 * z_av) = c_av - c_av3 - c_av4 := by linarith
  refine ⟨h1, ?_⟩
  have hQ_q : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ
  have h1_q : (Q : ℚ) * (z_av3 + z_av4 - 8 * z_av : ℚ) = (c_av - c_av3 - c_av4 : ℚ) := by
    exact_mod_cast h1
  field_simp
  linarith

theorem weighted_column_carry_equation
    (P_vb P_3vb P_4vb I_vb c_vb c_3vb c_4vb z_vb z_3vb z_4vb Q : ℤ)
    (hQ : Q ≠ 0)
    (hcol : 24 * P_3vb + 16 * P_4vb = 81 * (P_vb - I_vb))
    (hP : P_vb = c_vb + 8 * Q * z_vb)
    (hP3 : P_3vb = c_3vb + Q * z_3vb)
    (hP4 : P_4vb = c_4vb + Q * z_4vb) :
    8 * Q * (3 * z_3vb + 2 * z_4vb - 81 * z_vb) =
      81 * (c_vb - I_vb) - 24 * c_3vb - 16 * c_4vb ∧
      (3 * z_3vb + 2 * z_4vb : ℚ) =
        81 * z_vb + ((81 / 8 : ℚ) * (c_vb - I_vb) - 3 * c_3vb - 2 * c_4vb) / Q := by
  have h1 : 8 * Q * (3 * z_3vb + 2 * z_4vb - 81 * z_vb) =
      81 * (c_vb - I_vb) - 24 * c_3vb - 16 * c_4vb := by linarith
  refine ⟨h1, ?_⟩
  have hQ_q : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ
  have h1_q : 8 * (Q : ℚ) * (3 * z_3vb + 2 * z_4vb - 81 * z_vb : ℚ) =
      (81 * (c_vb - I_vb) - 24 * c_3vb - 16 * c_4vb : ℚ) := by exact_mod_cast h1
  field_simp
  linarith

theorem cv37_intrinsic_43_obstruction :
    (121 / 40 : ℚ) ^ 3010 * (2 : ℚ) ^ 18065 / (2 : ℚ) ^ 9036 =
      (1 / 2 : ℚ) * (121 / 5 : ℚ) ^ 3010 := by
  have h1 : (2 : ℚ) ^ 18065 / (2 : ℚ) ^ 9036 = (2 : ℚ) ^ 9029 := by
    rw [div_eq_iff (by positivity), ← pow_add]
  have h2 : (8 : ℚ) ^ 3010 = (2 : ℚ) ^ 9030 := by
    rw [show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_mul]
  calc (121 / 40 : ℚ) ^ 3010 * (2 : ℚ) ^ 18065 / (2 : ℚ) ^ 9036
      = (121 / 40 : ℚ) ^ 3010 * ((2 : ℚ) ^ 18065 / (2 : ℚ) ^ 9036) := by
          rw [mul_div_assoc]
    _ = (121 / 40 : ℚ) ^ 3010 * (2 : ℚ) ^ 9029 := by rw [h1]
    _ = (1 / 2 : ℚ) * ((121 / 40 : ℚ) ^ 3010 * (2 : ℚ) ^ 9030) := by
          rw [show (9030 : ℕ) = 1 + 9029 by omega, pow_add, pow_one, mul_left_comm,
            ← mul_assoc (1 / 2 : ℚ) 2 _, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_mul]
    _ = (1 / 2 : ℚ) * ((121 / 40 : ℚ) ^ 3010 * (8 : ℚ) ^ 3010) := by rw [h2]
    _ = (1 / 2 : ℚ) * (121 / 5 : ℚ) ^ 3010 := by
          rw [← mul_pow]
          congr 2
          norm_num

end CenteredResidueArithmetic
