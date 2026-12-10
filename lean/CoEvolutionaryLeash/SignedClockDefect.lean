import Mathlib.Tactic

/-!
# SignedClockDefect — CV-14 & CV-15 Lean 4 Formalization

Formalizes with zero `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide`:
1. `CV-14`:
   - `signed_defect_identity`: For `X = D - (2/3)*U`, `Y = A - D + (2/3)*U`, `V = B - U`,
     `Q_v = U + Y - X - V = (10/3)*U - 2*D - B + A`.
   - `balancing_from_signed_defect`: `U_star = (3/10)*(2*D + B - A)` and `U - U_star = (3/10)*Q_v`,
     hence `|U - U_star| = (3/10)*|Q_v|`.
   - `signed_defect_congruence_n1`: If `2^(n+1) ∣ (3*(X - F3v3) - 3*(Y - F3v4))`? More directly:
     if `2^(n+1) ∣ (F4v3 + F3v4 - F3v3 - F4v4 - Q_v)` (or from `2^(n+1) ∣ (U - F4v3)`,
     `2^(n+1) ∣ (A - FA)`, `2^(n+1) ∣ (B - FB)`, `2^(n+3) ∣ (C - FC)`, proving `2^(n+1) ∣ (2*D - 2*DF)`!),
     then `2^(n+1) ∣ (Q_v - Q_F)`.
2. `CV-15`:
   - `periodic_3344_signed_clock`: `(-1 + (2/3)^3 - (2/3)^6 + (2/3)^10) / (1 - (2/3)^14) = -3702753 / 4766585`.
   - `periodic_3344_representative_lb`: If `2^(n+1) ∣ (4766585 * Q + 3702753)` and
     `4766585 * Q + 3702753 ≠ 0`, then `(2^(n+1) - 3702753) / 4766585 ≤ |Q|`.
-/

namespace SignedClockDefect

theorem signed_defect_identity (A B D U : ℚ) :
    let X := D - (2 / 3 : ℚ) * U
    let Y := A - D + (2 / 3 : ℚ) * U
    let V := B - U
    U + Y - X - V = (10 / 3 : ℚ) * U - 2 * D - B + A := by
  ring

theorem balancing_from_signed_defect (A B D U : ℚ) :
    let U_star := (3 / 10 : ℚ) * (2 * D + B - A)
    let Q_v := (10 / 3 : ℚ) * U - 2 * D - B + A
    U - U_star = (3 / 10 : ℚ) * Q_v := by
  ring

theorem eps_eq_three_tenths_abs_Q (A B D U : ℝ) :
    let U_star := (3 / 10 : ℝ) * (2 * D + B - A)
    let Q_v := (10 / 3 : ℝ) * U - 2 * D - B + A
    |U - U_star| = (3 / 10 : ℝ) * |Q_v| := by
  have heq : U - (3 / 10 : ℝ) * (2 * D + B - A) = (3 / 10 : ℝ) * ((10 / 3 : ℝ) * U - 2 * D - B + A) := by
    ring
  dsimp only
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]

/-- Exact `2^(n+1)` congruence on `Q_v = (10/3)*U - 2*D - B + A`:
Since `2*D` multiplies `D = (27/8)*(C - I)` by `2`, `2^(n+3) ∣ (C - FC)` yields `2^(n+1) ∣ (2*D - 2*DF)`,
while `2^n ∣ (U - F4v3)` yields `2^(n+1) ∣ 2 * (U - F4v3)` (and hence `2^(n+1) ∣ 10 * (U - F4v3)`).
If `2^(n+1) ∣ (A - FA)` and `2^(n+1) ∣ (B - FB)`, then `2^(n+1) ∣ (Q_v - Q_F)` in `ℤ` (cleared by `3`). -/
theorem signed_defect_congruence_n1 (n : ℕ)
    (A B C I U FA FB FC F4v3 Q_v Q_F : ℤ)
    (hQ : 3 * Q_v = 10 * U - 6 * (27 * ((C - I) / 8)) - 3 * B + 3 * A)
    (hQF : 3 * Q_F = 10 * F4v3 - 6 * (27 * ((FC - I) / 8)) - 3 * FB + 3 * FA)
    (h8C : (8 : ℤ) ∣ C - I) (h8FC : (8 : ℤ) ∣ FC - I)
    (hC_prec : (2 : ℤ) ^ (n + 3) ∣ C - FC)
    (hU_prec : (2 : ℤ) ^ n ∣ U - F4v3)
    (hA_prec : (2 : ℤ) ^ (n + 1) ∣ A - FA)
    (hB_prec : (2 : ℤ) ^ (n + 1) ∣ B - FB) :
    (2 : ℤ) ^ (n + 1) ∣ Q_v - Q_F := by
  have h2n1 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by rw [pow_succ']
  have h2n3 : (2 : ℤ) ^ (n + 3) = 8 * (2 : ℤ) ^ n := by rw [pow_add]; norm_num; ring
  have h_diff_8 : (2 : ℤ) ^ n ∣ (C - I) / 8 - (FC - I) / 8 := by
    rcases hC_prec with ⟨k, hk⟩
    rw [h2n3] at hk
    rcases h8C with ⟨q1, hq1⟩
    rcases h8FC with ⟨q2, hq2⟩
    have hq_div : q1 - q2 = (2 : ℤ) ^ n * k := by linarith
    rw [hq1, hq2]
    simp only [Int.mul_ediv_cancel_left _ (by norm_num : (8 : ℤ) ≠ 0)]
    exact ⟨k, hq_div⟩
  have h2D : (2 : ℤ) ^ (n + 1) ∣ 6 * (27 * ((C - I) / 8)) - 6 * (27 * ((FC - I) / 8)) := by
    rw [h2n1]
    have hid : 6 * (27 * ((C - I) / 8)) - 6 * (27 * ((FC - I) / 8)) =
        2 * (81 * ((C - I) / 8 - (FC - I) / 8)) := by ring
    rw [hid]
    exact mul_dvd_mul_left 2 (dvd_mul_of_dvd_right h_diff_8 81)
  have h10U : (2 : ℤ) ^ (n + 1) ∣ 10 * (U - F4v3) := by
    rw [h2n1, show (10 : ℤ) * (U - F4v3) = 2 * (5 * (U - F4v3)) by ring]
    exact mul_dvd_mul_left 2 (dvd_mul_of_dvd_right hU_prec 5)
  have h3Q : (2 : ℤ) ^ (n + 1) ∣ 3 * (Q_v - Q_F) := by
    have hid : 3 * (Q_v - Q_F) =
        10 * (U - F4v3) - (6 * (27 * ((C - I) / 8)) - 6 * (27 * ((FC - I) / 8))) -
          3 * (B - FB) + 3 * (A - FA) := by linarith
    rw [hid]
    exact dvd_add (dvd_sub (dvd_sub h10U h2D) (dvd_mul_of_dvd_right hB_prec 3))
      (dvd_mul_of_dvd_right hA_prec 3)
  have hcop : IsCoprime ((2 : ℤ) ^ (n + 1)) 3 := (by decide : IsCoprime (2 : ℤ) 3).pow_left
  exact hcop.dvd_of_dvd_mul_left h3Q

theorem periodic_3344_signed_clock :
    (-1 + (2 / 3 : ℚ) ^ 3 - (2 / 3 : ℚ) ^ 6 + (2 / 3 : ℚ) ^ 10) / (1 - (2 / 3 : ℚ) ^ 14) =
      -3702753 / 4766585 := by
  norm_num

theorem periodic_3344_representative_lb (Q : ℤ) (n : ℕ)
    (hne : 4766585 * Q + 3702753 ≠ 0)
    (hdvd : (2 : ℤ) ^ (n + 1) ∣ 4766585 * Q + 3702753) :
    ((2 : ℝ) ^ (n + 1) - 3702753) / 4766585 ≤ |(Q : ℝ)| := by
  have hle : (2 : ℤ) ^ (n + 1) ≤ |4766585 * Q + 3702753| := Int.le_of_dvd (abs_pos.mpr hne) (by
    rcases abs_choice (4766585 * Q + 3702753) with h | h
    · rw [h]; exact hdvd
    · rw [h]; exact dvd_neg.mpr hdvd)
  have hleR : (2 : ℝ) ^ (n + 1) ≤ |4766585 * (Q : ℝ) + 3702753| := by exact_mod_cast hle
  have htri : |4766585 * (Q : ℝ) + 3702753| ≤ 4766585 * |(Q : ℝ)| + 3702753 := by
    calc |4766585 * (Q : ℝ) + 3702753|
        ≤ |4766585 * (Q : ℝ)| + |3702753| := abs_add_le _ _
      _ = 4766585 * |(Q : ℝ)| + 3702753 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4766585),
            abs_of_pos (by norm_num : (0 : ℝ) < 3702753)]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4766585)]
  linarith

end SignedClockDefect
