import Mathlib

/-!
# CV-18: Intermediate-Level Survivor Error Amplification

Formalizes the lower bound on the last shock index below `N_{K,d} = t_K + 1 + 3*(K - d)`,
the intermediate height lower bound `H_{K,d} ≥ 2^(t_K + 3*(K - d) - 3)`, and the
resulting survivor error amplification inequality with `a = 121 / 40` and `121 / 5 = 24.2`.
-/

namespace IntermediateClockAmplification

theorem last_shock_below_N_lb (t_j t_next t_K : ℤ) (K d : ℕ)
    (_h_below : t_j < t_K + 1 + 3 * (K - d : ℤ))
    (h_above : t_K + 1 + 3 * (K - d : ℤ) ≤ t_next)
    (h_gap : t_next - t_j ≤ 4) :
    t_K + 3 * (K - d : ℤ) - 3 ≤ t_j := by
  omega

theorem distinct_factors_pow8_criterion (G t_j : ℝ) (d : ℕ)
    (h_crit : (G + 9 / 19) * (3 / 2 : ℝ) ^ t_j < (8 : ℝ) ^ d) :
    (G + 9 / 19) * (3 / 2 : ℝ) ^ t_j < (2 : ℝ) ^ (3 * d) := by
  have h8 : (8 : ℝ) ^ d = (2 : ℝ) ^ (3 * d) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
  linarith

theorem intermediate_error_amplification (K d : ℕ) (t_K : ℤ)
    (H : ℕ → ℝ) (E : ℕ → ℝ)
    (hd1 : 1 ≤ d) (hdK : d ≤ K)
    (hE_nonneg : ∀ k, 0 ≤ E k)
    (hH_lb : (2 : ℝ) ^ (t_K + 3 * (K - d : ℤ) - 3) ≤ H d)
    (hiter : H d ≤ (121 / 40 : ℝ) ^ (d - 1) * H 1 +
      ∑ k ∈ Finset.Ico 1 d, (121 / 40 : ℝ) ^ (d - 1 - k) * E k) :
    (1 / 8 : ℝ) * (121 / 5 : ℝ) ^ (K - d) ≤
      (2 : ℝ) ^ (-t_K) * ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E k +
        (121 / 40 : ℝ) ^ (K - 1) * H 1 / (2 : ℝ) ^ t_K := by
  have ha_nonneg : 0 ≤ (121 / 40 : ℝ) ^ (K - d) := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ t_K := by positivity
  have h_mul := mul_le_mul_of_nonneg_left (le_trans hH_lb hiter) ha_nonneg
  have h_exp_pow : (121 / 40 : ℝ) ^ (K - d) * (2 : ℝ) ^ (t_K + 3 * (K - d : ℤ) - 3) =
      (2 : ℝ) ^ t_K * ((1 / 8 : ℝ) * (121 / 5 : ℝ) ^ (K - d)) := by
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have h_split : (2 : ℝ) ^ (t_K + 3 * (K - d : ℤ) - 3) =
        (2 : ℝ) ^ t_K * (2 : ℝ) ^ (3 * (K - d : ℤ)) * (2 : ℝ) ^ (-3 : ℤ) := by
      have hexp : t_K + 3 * (K - d : ℤ) - 3 = t_K + 3 * (K - d : ℤ) + (-3 : ℤ) := by ring
      rw [hexp, zpow_add₀ h2ne, zpow_add₀ h2ne]
    rw [h_split]
    have h2_3 : (2 : ℝ) ^ (3 * (K - d : ℤ)) = (8 : ℝ) ^ (K - d) := by
      have : 3 * (K - d : ℤ) = ((3 * (K - d) : ℕ) : ℤ) := by omega
      rw [this, zpow_natCast, pow_mul]
      norm_num
    have h2_neg3 : (2 : ℝ) ^ (-3 : ℤ) = (1 / 8 : ℝ) := by norm_num
    rw [h2_3, h2_neg3]
    calc (121 / 40 : ℝ) ^ (K - d) * ((2 : ℝ) ^ t_K * (8 : ℝ) ^ (K - d) * (1 / 8))
        = (2 : ℝ) ^ t_K * ((1 / 8 : ℝ) * ((121 / 40 : ℝ) ^ (K - d) * (8 : ℝ) ^ (K - d))) := by ring
      _ = (2 : ℝ) ^ t_K * ((1 / 8 : ℝ) * (121 / 5 : ℝ) ^ (K - d)) := by
          rw [← mul_pow]; norm_num
  have h_rhs1 : (121 / 40 : ℝ) ^ (K - d) * ((121 / 40 : ℝ) ^ (d - 1) * H 1) =
      (121 / 40 : ℝ) ^ (K - 1) * H 1 := by
    rw [← mul_assoc, ← pow_add, show K - d + (d - 1) = K - 1 by omega]
  have h_rhs2 : (121 / 40 : ℝ) ^ (K - d) * ∑ k ∈ Finset.Ico 1 d, (121 / 40 : ℝ) ^ (d - 1 - k) * E k =
      ∑ k ∈ Finset.Ico 1 d, (121 / 40 : ℝ) ^ (K - 1 - k) * E k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk2 : k < d := (Finset.mem_Ico.mp hk).2
    rw [← mul_assoc, ← pow_add, show K - d + (d - 1 - k) = K - 1 - k by omega]
  have h_sum_le : ∑ k ∈ Finset.Ico 1 d, (121 / 40 : ℝ) ^ (K - 1 - k) * E k ≤
      ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hdK)
    intro k _ _
    exact mul_nonneg (by positivity) (hE_nonneg k)
  rw [mul_add, h_exp_pow, h_rhs1, h_rhs2] at h_mul
  have h_comb : (2 : ℝ) ^ t_K * ((1 / 8 : ℝ) * (121 / 5 : ℝ) ^ (K - d)) ≤
      (121 / 40 : ℝ) ^ (K - 1) * H 1 +
        ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E k := by linarith
  have h_div := mul_le_mul_of_nonneg_left h_comb (inv_nonneg.mpr h2_pos.le)
  have h2_inv : ((2 : ℝ) ^ t_K)⁻¹ = (2 : ℝ) ^ (-t_K) := by rw [zpow_neg]
  rw [← mul_assoc, inv_mul_cancel₀ h2_pos.ne', one_mul] at h_div
  calc (1 / 8 : ℝ) * (121 / 5 : ℝ) ^ (K - d)
      ≤ ((2 : ℝ) ^ t_K)⁻¹ * ((121 / 40 : ℝ) ^ (K - 1) * H 1 +
          ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E k) := h_div
    _ = (2 : ℝ) ^ (-t_K) * ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E k +
          (121 / 40 : ℝ) ^ (K - 1) * H 1 / (2 : ℝ) ^ t_K := by
        rw [h2_inv, div_eq_mul_inv, zpow_neg]; ring

end IntermediateClockAmplification
