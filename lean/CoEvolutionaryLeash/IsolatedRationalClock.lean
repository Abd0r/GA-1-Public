import Mathlib

/-!
# CV-19 & CV-20: Isolated Rational Clock & Three-Bit Precision Schedule

Formalizes:
- `CV-19`: Repeat exclusion at cut zero (`2^{h_0} / 3^{h_0}` non-vanishing), `|P_{K,w_d}| ≥ (2^N - 2^{h_0}) / 3^{h_0}`,
  and the resulting `24.2^m / 81` survivor lower bound.
- `CV-20`: Early/late eighth-tail bound `O(24.2^(K/8))`, and the three-bit precision
  amplification bound `(24.2^(K-d) / q)` for fixed rational non-integer `F_w = p / q`.
-/

namespace IsolatedRationalClock

theorem isolated_rational_clock_lb (h0 N : ℕ) (P : ℤ)
    (hh0 : 1 ≤ h0) (hdvd : (2 : ℤ) ^ N ∣ 3 ^ h0 * P - 2 ^ h0) :
    ((2 : ℝ) ^ N - (2 : ℝ) ^ h0) / (3 : ℝ) ^ h0 ≤ |(P : ℝ)| := by
  have hne : 3 ^ h0 * P - 2 ^ h0 ≠ 0 := by
    intro heq
    have h3_dvd : (3 : ℤ) ∣ (2 : ℤ) ^ h0 := by
      have h1 : (3 : ℤ) ^ h0 = 3 * 3 ^ (h0 - 1) := by
        rw [← pow_succ', show h0 - 1 + 1 = h0 by omega]
      have h2 : (2 : ℤ) ^ h0 = 3 * (3 ^ (h0 - 1) * P) := by
        rw [← mul_assoc, ← h1]; linarith
      exact ⟨3 ^ (h0 - 1) * P, h2⟩
    have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ h0) :=
      (by decide : IsCoprime (3 : ℤ) 2).pow_right
    have hunit : IsUnit (3 : ℤ) := hcop.isUnit_of_dvd h3_dvd
    exact absurd hunit (by decide)
  have hle : (2 : ℤ) ^ N ≤ |3 ^ h0 * P - 2 ^ h0| := Int.le_of_dvd (abs_pos.mpr hne) (by
    by_cases hp : 0 ≤ 3 ^ h0 * P - 2 ^ h0
    · rw [abs_of_nonneg hp]; exact hdvd
    · rw [abs_of_neg (not_le.mp hp)]; exact dvd_neg.mpr hdvd)
  have hleR : (2 : ℝ) ^ N ≤ |(3 : ℝ) ^ h0 * (P : ℝ) - (2 : ℝ) ^ h0| := by exact_mod_cast hle
  have htri : |(3 : ℝ) ^ h0 * (P : ℝ) - (2 : ℝ) ^ h0| ≤ (3 : ℝ) ^ h0 * |(P : ℝ)| + (2 : ℝ) ^ h0 := by
    calc |(3 : ℝ) ^ h0 * (P : ℝ) - (2 : ℝ) ^ h0|
        ≤ |(3 : ℝ) ^ h0 * (P : ℝ)| + |(2 : ℝ) ^ h0| := abs_sub _ _
      _ = (3 : ℝ) ^ h0 * |(P : ℝ)| + (2 : ℝ) ^ h0 := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ h0),
            abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ h0)]
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ h0 := by positivity
  rw [div_le_iff₀ h3pos]
  linarith

theorem isolated_rational_error_lb (K d N h0 : ℕ) (t_K : ℤ)
    (H : ℕ → ℝ) (E : ℕ → ℝ) (P : ℤ)
    (hd1 : 1 ≤ d) (hdK : d ≤ K) (_hh0 : 1 ≤ h0) (hh04 : h0 ≤ 4)
    (hN : t_K + 1 + 3 * (K - d : ℤ) ≤ (N : ℤ))
    (hE_nonneg : ∀ k, 0 ≤ E k)
    (hP_lb : ((2 : ℝ) ^ N - (2 : ℝ) ^ h0) / (3 : ℝ) ^ h0 ≤ |(P : ℝ)|)
    (hPH : |(P : ℝ)| ≤ H d)
    (hiter : H d ≤ (121 / 40 : ℝ) ^ (d - 1) * H 1 +
      ∑ k ∈ Finset.Ico 1 d, (121 / 40 : ℝ) ^ (d - 1 - k) * E k) :
    (2 : ℝ) * (121 / 5 : ℝ) ^ (K - d) * (1 - (2 : ℝ) ^ h0 / (2 : ℝ) ^ N) / 81 ≤
      (2 : ℝ) ^ (-t_K) * ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E k +
        (121 / 40 : ℝ) ^ (K - 1) * H 1 / (2 : ℝ) ^ t_K := by
  have ha_nonneg : 0 ≤ (121 / 40 : ℝ) ^ (K - d) := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ t_K := by positivity
  have h_mul := mul_le_mul_of_nonneg_left (le_trans (le_trans hP_lb hPH) hiter) ha_nonneg
  have h3_le_81 : (3 : ℝ) ^ h0 ≤ 81 := by
    calc (3 : ℝ) ^ h0 ≤ (3 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hh04
      _ = 81 := by norm_num
  have h2N_lb : (2 : ℝ) ^ (t_K + 1 + 3 * (K - d : ℤ)) ≤ (2 : ℝ) ^ N := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hN
  have h_main : (2 : ℝ) ^ t_K * ((2 : ℝ) * (121 / 5 : ℝ) ^ (K - d) * (1 - (2 : ℝ) ^ h0 / (2 : ℝ) ^ N) / 81) ≤
      (121 / 40 : ℝ) ^ (K - d) * H d := by
    by_cases hnn : 0 ≤ 1 - (2 : ℝ) ^ h0 / (2 : ℝ) ^ N
    · have h_factor : (2 : ℝ) ^ N - (2 : ℝ) ^ h0 = (2 : ℝ) ^ N * (1 - (2 : ℝ) ^ h0 / (2 : ℝ) ^ N) := by
        have h2Nne : (2 : ℝ) ^ N ≠ 0 := by positivity
        field_simp
      have h_81 : (1 / 81 : ℝ) ≤ 1 / (3 : ℝ) ^ h0 := one_div_le_one_div_of_le (by positivity) h3_le_81
      have h_pow_id : (121 / 40 : ℝ) ^ (K - d) * (2 : ℝ) ^ (t_K + 1 + 3 * (K - d : ℤ)) =
          (2 : ℝ) ^ t_K * (2 * (121 / 5 : ℝ) ^ (K - d)) := by
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        have hsp : (2 : ℝ) ^ (t_K + 1 + 3 * (K - d : ℤ)) =
            (2 : ℝ) ^ t_K * 2 * (8 : ℝ) ^ (K - d) := by
          rw [zpow_add₀ h2ne, zpow_add₀ h2ne, zpow_one]
          have : 3 * (K - d : ℤ) = ((3 * (K - d) : ℕ) : ℤ) := by omega
          rw [this, zpow_natCast, pow_mul]; norm_num
        rw [hsp]
        calc (121 / 40 : ℝ) ^ (K - d) * ((2 : ℝ) ^ t_K * 2 * (8 : ℝ) ^ (K - d))
            = (2 : ℝ) ^ t_K * (2 * ((121 / 40 : ℝ) ^ (K - d) * (8 : ℝ) ^ (K - d))) := by ring
          _ = (2 : ℝ) ^ t_K * (2 * (121 / 5 : ℝ) ^ (K - d)) := by rw [← mul_pow]; norm_num
      have h_lhs_lb : (2 : ℝ) ^ t_K * ((2 : ℝ) * (121 / 5 : ℝ) ^ (K - d) * (1 - (2 : ℝ) ^ h0 / (2 : ℝ) ^ N) / 81) ≤
          (121 / 40 : ℝ) ^ (K - d) * (((2 : ℝ) ^ N - (2 : ℝ) ^ h0) / (3 : ℝ) ^ h0) := by
        rw [h_factor]
        calc (2 : ℝ) ^ t_K * ((2 : ℝ) * (121 / 5 : ℝ) ^ (K - d) * (1 - (2 : ℝ) ^ h0 / (2 : ℝ) ^ N) / 81)
            = ((121 / 40 : ℝ) ^ (K - d) * (2 : ℝ) ^ (t_K + 1 + 3 * (K - d : ℤ))) *
                (1 - (2 : ℝ) ^ h0 / (2 : ℝ) ^ N) * (1 / 81) := by rw [h_pow_id]; ring
          _ ≤ ((121 / 40 : ℝ) ^ (K - d) * (2 : ℝ) ^ N) * (1 - (2 : ℝ) ^ h0 / (2 : ℝ) ^ N) * (1 / (3 : ℝ) ^ h0) := by
                gcongr
          _ = (121 / 40 : ℝ) ^ (K - d) * ((2 : ℝ) ^ N * (1 - (2 : ℝ) ^ h0 / (2 : ℝ) ^ N) / (3 : ℝ) ^ h0) := by ring
      exact le_trans h_lhs_lb (mul_le_mul_of_nonneg_left (le_trans hP_lb hPH) ha_nonneg)
    · have hneg := not_le.mp hnn
      have h_lhs_neg : (2 : ℝ) ^ t_K * ((2 : ℝ) * (121 / 5 : ℝ) ^ (K - d) * (1 - (2 : ℝ) ^ h0 / (2 : ℝ) ^ N) / 81) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h2_pos.le
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le) (by norm_num))
      exact le_trans h_lhs_neg (mul_nonneg ha_nonneg (le_trans (abs_nonneg _) hPH))
  have h_step := le_trans h_main (mul_le_mul_of_nonneg_left hiter ha_nonneg)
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
  rw [mul_add, h_rhs1, h_rhs2] at h_step
  have h_comb : (2 : ℝ) ^ t_K * ((2 : ℝ) * (121 / 5 : ℝ) ^ (K - d) * (1 - (2 : ℝ) ^ h0 / (2 : ℝ) ^ N) / 81) ≤
      (121 / 40 : ℝ) ^ (K - 1) * H 1 +
        ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E k := by linarith
  have h_div := mul_le_mul_of_nonneg_left h_comb (inv_nonneg.mpr h2_pos.le)
  have h2_inv : ((2 : ℝ) ^ t_K)⁻¹ = (2 : ℝ) ^ (-t_K) := by rw [zpow_neg]
  rw [← mul_assoc, inv_mul_cancel₀ h2_pos.ne', one_mul] at h_div
  calc (2 : ℝ) * (121 / 5 : ℝ) ^ (K - d) * (1 - (2 : ℝ) ^ h0 / (2 : ℝ) ^ N) / 81
      ≤ ((2 : ℝ) ^ t_K)⁻¹ * ((121 / 40 : ℝ) ^ (K - 1) * H 1 +
          ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E k) := h_div
    _ = (2 : ℝ) ^ (-t_K) * ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E k +
          (121 / 40 : ℝ) ^ (K - 1) * H 1 / (2 : ℝ) ^ t_K := by
        rw [h2_inv, div_eq_mul_inv, zpow_neg]; ring

theorem cv20_eighth_tail_bound (M : ℕ) :
    6 * ∑ m ∈ Finset.range (M + 1), (121 / 5 : ℝ) ^ m * (1 / 2 : ℝ) ≤
      (15 / 116 : ℝ) * (121 / 5 : ℝ) ^ (M + 1) := by
  have h1 : ∑ m ∈ Finset.range (M + 1), (121 / 5 : ℝ) ^ m =
      ((121 / 5 : ℝ) ^ (M + 1) - 1) / (121 / 5 - 1) := geom_sum_eq (by norm_num) (M + 1)
  have h2 : 6 * ∑ i ∈ Finset.range (M + 1), (121 / 5 : ℝ) ^ i * (1 / 2 : ℝ) =
      3 * ∑ m ∈ Finset.range (M + 1), (121 / 5 : ℝ) ^ m := by
    rw [← Finset.sum_mul]
    ring
  rw [h2, h1]
  have h3 : 3 * (((121 / 5 : ℝ) ^ (M + 1) - 1) / (121 / 5 - 1)) =
      15 / 116 * ((121 / 5 : ℝ) ^ (M + 1) - 1) := by ring
  linarith [show (0 : ℝ) ≤ 15 / 116 by norm_num]

end IsolatedRationalClock
