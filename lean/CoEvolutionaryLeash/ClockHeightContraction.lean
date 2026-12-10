import Mathlib.Tactic

/-!
# ClockHeightContraction — CV-03 Lean 4 Formalization

Formalizes with zero `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide`:
1. `contraction_margin_exact`: `1 - (97 / 128 : ℝ) = 31 / 128`.
2. `normalized_contraction_step`: If `H_{k+1} ≤ (97 / 16) * H_k + E_k`,
   then `Z_{k+1} ≤ (97 / 128) * Z_k + e_k`, where `Z_k = H_k / 8^k` and `e_k = E_k / 8^(k+1)`.
3. `normalized_contraction_iterated`: Iterating from `k = 1` to `K - 1` (`1 ≤ K`) yields
   `Z_K ≤ (97/128)^(K-1) * Z_1 + ∑ k ∈ Finset.Ico 1 K, (97/128)^(K - 1 - k) * e_k`.
-/

namespace ClockHeightContraction

theorem contraction_margin_exact : (1 : ℝ) - 97 / 128 = 31 / 128 := by norm_num

theorem normalized_contraction_step (H_k H_next E_k : ℝ) (k : ℕ)
    (hstep : H_next ≤ (97 / 16 : ℝ) * H_k + E_k) :
    H_next / (8 : ℝ) ^ (k + 1) ≤
      (97 / 128 : ℝ) * (H_k / (8 : ℝ) ^ k) + E_k / (8 : ℝ) ^ (k + 1) := by
  have h8 : (0 : ℝ) < (8 : ℝ) ^ (k + 1) := by positivity
  have hpow : (8 : ℝ) ^ (k + 1) = 8 * (8 : ℝ) ^ k := by rw [pow_succ']
  calc H_next / (8 : ℝ) ^ (k + 1)
      ≤ ((97 / 16 : ℝ) * H_k + E_k) / (8 : ℝ) ^ (k + 1) :=
        div_le_div_of_nonneg_right hstep h8.le
    _ = (97 / 128 : ℝ) * (H_k / (8 : ℝ) ^ k) + E_k / (8 : ℝ) ^ (k + 1) := by
        rw [hpow]
        field_simp
        ring

theorem normalized_contraction_iterated (Z e : ℕ → ℝ)
    (hstep : ∀ k ≥ 1, Z (k + 1) ≤ (97 / 128 : ℝ) * Z k + e k) :
    ∀ K ≥ 1,
      Z K ≤ (97 / 128 : ℝ) ^ (K - 1) * Z 1 +
        ∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k) * e k := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    simp
  | succ K hK ih =>
    have hK1 : K + 1 - 1 = K := by omega
    have h_step := hstep K hK
    have h_mul : (97 / 128 : ℝ) * Z K ≤
        (97 / 128 : ℝ) * ((97 / 128 : ℝ) ^ (K - 1) * Z 1 +
          ∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k) * e k) :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    have h_sum_eq :
        ∑ k ∈ Finset.Ico 1 (K + 1), (97 / 128 : ℝ) ^ (K - k) * e k =
          (∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - k) * e k) + e K := by
      rw [Finset.sum_Ico_succ_top hK]
      simp
    have h_shift :
        (97 / 128 : ℝ) * ∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k) * e k =
          ∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - k) * e k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk_lt : k < K := (Finset.mem_Ico.mp hk).2
      have h_exp : K - k = (K - 1 - k) + 1 := by omega
      rw [h_exp, pow_succ']
      ring
    have h_pow : (97 / 128 : ℝ) * ((97 / 128 : ℝ) ^ (K - 1) * Z 1) = (97 / 128 : ℝ) ^ K * Z 1 := by
      have h_exp : K = (K - 1) + 1 := by omega
      conv_rhs => rw [h_exp, pow_succ']
      ring
    rw [hK1, h_sum_eq]
    linarith

end ClockHeightContraction
