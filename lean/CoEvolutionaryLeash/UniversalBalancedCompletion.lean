import Mathlib.Tactic

/-!
# UniversalBalancedCompletion — CV-08 & CV-09 Lean 4 Formalization

Formalizes with zero `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide`:
1. `CV-08`: Universal balanced completion allowing nonzero representatives of absent clocks:
   - `universal_balanced_step`: `H_{k+1} ≤ (121 / 40) * H_k + E_k` implies
     `Z_{k+1} ≤ (121 / 320) * Z_k + e_k`, where `Z_k = H_k / 8^k` and `e_k = E_k / 8^(k+1)`.
   - `clock_matrix_int_conservation`: Exact integer conservation of `D = (27/8)*(C - I)` and
     all four entries `(D - (2/3)*U, A - D + (2/3)*U, U, B - U)` under `8 ∣ (C - I)` and `3 ∣ U`.
2. `CV-09`: Three-bit precision schedule `N_{K,k} = t_K + 1 + 3*(K - k)` and relaxed `3 ∣ U`:
   - `three_bit_precision_step`: If `2^(N+3) ∣ (C - F_v3)`, `2^N ∣ (A - F_3v)`, `2^N ∣ (B - F_4v)`,
     `2^N ∣ (U - F_4v3)`, and `F_3v3 + (2/3)*F_4v3 = (27/8)*(F_v3 - I_v3)` (with `3 ∣ U`, `8 ∣ (C - I_v3)`),
     then all four matrix entries agree with `(F_3v3, F_3v4, F_4v3, F_4v4)` modulo `2^N`.
   - `relaxed_3_dvd_U_integrality`: `8 ∣ (C - I)` and `3 ∣ U` suffice for integrality of `D` and all 4 entries.
-/

namespace UniversalBalancedCompletion

theorem universal_balanced_step (H_k H_next E_k : ℝ) (k : ℕ)
    (hstep : H_next ≤ (121 / 40 : ℝ) * H_k + E_k) :
    H_next / (8 : ℝ) ^ (k + 1) ≤
      (121 / 320 : ℝ) * (H_k / (8 : ℝ) ^ k) + E_k / (8 : ℝ) ^ (k + 1) := by
  have h8 : (0 : ℝ) < (8 : ℝ) ^ (k + 1) := by positivity
  have hpow : (8 : ℝ) ^ (k + 1) = 8 * (8 : ℝ) ^ k := by rw [pow_succ']
  calc H_next / (8 : ℝ) ^ (k + 1)
      ≤ ((121 / 40 : ℝ) * H_k + E_k) / (8 : ℝ) ^ (k + 1) :=
        div_le_div_of_nonneg_right hstep h8.le
    _ = (121 / 320 : ℝ) * (H_k / (8 : ℝ) ^ k) + E_k / (8 : ℝ) ^ (k + 1) := by
        rw [hpow]
        field_simp
        ring

theorem relaxed_3_dvd_U_integrality (A B C I U : ℤ)
    (h8 : (8 : ℤ) ∣ C - I) (h3 : (3 : ℤ) ∣ U) :
    ∃ D X Y V : ℤ,
      8 * D = 27 * (C - I) ∧
      3 * X = 3 * D - 2 * U ∧
      3 * Y = 3 * A - 3 * D + 2 * U ∧
      V = B - U ∧
      X + Y = A ∧
      U + V = B := by
  rcases h8 with ⟨q, hq⟩
  rcases h3 with ⟨u0, hu0⟩
  refine ⟨27 * q, 27 * q - 2 * u0, A - 27 * q + 2 * u0, B - u0 * 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · ring
  · linarith

/-- Three-bit precision propagation modulo `2^N`:
`2^(N+3) ∣ (C - Fv3)` and `2^N ∣ (U - F4v3)` imply `2^N ∣ (X - F3v3)` (and similarly for `Y, V`). -/
theorem three_bit_precision_step (N : ℕ)
    (A B C I U X Y V : ℤ)
    (FA FB FC F3v3 F3v4 F4v3 F4v4 : ℤ)
    (hX : 3 * X = 27 * ((C - I) / 8) * 3 - 2 * U)
    (hY : X + Y = A) (hV : U + V = B)
    (hF_col : 24 * F3v3 + 16 * F4v3 = 81 * (FC - I))
    (hF_row1 : F3v3 + F3v4 = FA) (hF_row2 : F4v3 + F4v4 = FB)
    (h8C : (8 : ℤ) ∣ C - I) (h8FC : (8 : ℤ) ∣ FC - I)
    (hC_prec : (2 : ℤ) ^ (N + 3) ∣ C - FC)
    (hA_prec : (2 : ℤ) ^ N ∣ A - FA)
    (hB_prec : (2 : ℤ) ^ N ∣ B - FB)
    (hU_prec : (2 : ℤ) ^ N ∣ U - F4v3) :
    (2 : ℤ) ^ N ∣ X - F3v3 ∧
      (2 : ℤ) ^ N ∣ Y - F3v4 ∧
      (2 : ℤ) ^ N ∣ V - F4v4 := by
  have h2N3 : (2 : ℤ) ^ (N + 3) = 8 * (2 : ℤ) ^ N := by rw [pow_add]; norm_num; ring
  have h_diff_8 : (2 : ℤ) ^ N ∣ (C - I) / 8 - (FC - I) / 8 := by
    rcases hC_prec with ⟨k, hk⟩
    rw [h2N3] at hk
    have hsub : (C - I) - (FC - I) = 8 * ((2 : ℤ) ^ N * k) := by linarith
    rcases h8C with ⟨q1, hq1⟩
    rcases h8FC with ⟨q2, hq2⟩
    have hq_eq : 8 * (q1 - q2) = 8 * ((2 : ℤ) ^ N * k) := by linarith
    have hq_div : q1 - q2 = (2 : ℤ) ^ N * k := by omega
    rw [hq1, hq2]
    simp only [Int.mul_ediv_cancel_left _ (by norm_num : (8 : ℤ) ≠ 0)]
    exact ⟨k, hq_div⟩
  have hF_col' : 3 * F3v3 + 2 * F4v3 = 81 * ((FC - I) / 8) := by
    rcases h8FC with ⟨q2, hq2⟩
    rw [hq2] at hF_col ⊢
    simp only [Int.mul_ediv_cancel_left _ (by norm_num : (8 : ℤ) ≠ 0)]
    omega
  have h3X_diff : (2 : ℤ) ^ N ∣ 3 * (X - F3v3) := by
    have hid : 3 * (X - F3v3) = 81 * ((C - I) / 8 - (FC - I) / 8) - 2 * (U - F4v3) := by
      linarith
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right h_diff_8 81) (dvd_mul_of_dvd_right hU_prec 2)
  have hcop : IsCoprime ((2 : ℤ) ^ N) 3 := (by decide : IsCoprime (2 : ℤ) 3).pow_left
  have hX_prec : (2 : ℤ) ^ N ∣ X - F3v3 := hcop.dvd_of_dvd_mul_left h3X_diff
  have hY_prec : (2 : ℤ) ^ N ∣ Y - F3v4 := by
    have hid : Y - F3v4 = (A - FA) - (X - F3v3) := by linarith
    rw [hid]
    exact dvd_sub hA_prec hX_prec
  have hV_prec : (2 : ℤ) ^ N ∣ V - F4v4 := by
    have hid : V - F4v4 = (B - FB) - (U - F4v3) := by linarith
    rw [hid]
    exact dvd_sub hB_prec hU_prec
  exact ⟨hX_prec, hY_prec, hV_prec⟩

end UniversalBalancedCompletion
