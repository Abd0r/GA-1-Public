import Mathlib

/-!
# CV-36: Constant-Factor Global Arithmetic Optimization

Formalizes:
- Exact constant `1 + (27 / 2) * (121 / 116) = 3499 / 232`.
- Lower bound `M_K ≤ B_{K,K}` whenever `H_d ≥ H_d^{intr}` (`M_K = max_{1 ≤ d ≤ K} a^{K - d} H_d^{intr}`).
- Geometric tail bound `∑_{m=0}^N (8 * a)^{-m} ≤ 121 / 116` (`a = 121 / 40`).
- Constructive global upper bound `B_{K,K} ≤ (3499 / 232) * M_K` under the validated
  switching construction (exact centered conservation up to `j - 1`, relaxed balanced
  lattice completion with `E_{K,m} ≤ (3/2) * Q_{m+1}` from `j - 1` onward, and `a^{K-j} Q_j < 9 * M_K`).
-/

namespace IntrinsicHeightOptimization

theorem intrinsic_constant_exact :
    1 + (27 / 2 : ℝ) * (121 / 116 : ℝ) = 3499 / 232 := by
  norm_num

theorem geom_sum_inv_8a_le (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 / (8 * (121 / 40 : ℝ))) ^ m ≤ 121 / 116 := by
  have hbase : (1 / (8 * (121 / 40 : ℝ))) = 5 / 121 := by norm_num
  rw [hbase, geom_sum_eq (by norm_num) N]
  have hpow : 0 ≤ (5 / 121 : ℝ) ^ N := by positivity
  have heq : ((5 / 121 : ℝ) ^ N - 1) / (5 / 121 - 1) = (121 / 116 : ℝ) * (1 - (5 / 121 : ℝ) ^ N) := by
    ring
  linarith

theorem intrinsic_height_lower_bound (K : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (H H_intr : ℕ → ℝ)
    (h_le : ∀ d, 1 ≤ d → d ≤ K → H_intr d ≤ H d)
    (B_K : ℝ)
    (hB : ∀ d, 1 ≤ d → d ≤ K → a ^ (K - d) * H d ≤ B_K) :
    ∀ d, 1 ≤ d → d ≤ K → a ^ (K - d) * H_intr d ≤ B_K := by
  intro d hd1 hdK
  exact le_trans (mul_le_mul_of_nonneg_left (h_le d hd1 hdK) (pow_nonneg ha _)) (hB d hd1 hdK)

theorem intrinsic_height_switching_ub (K j : ℕ) (M_K Q_j B_K : ℝ)
    (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (hM_nn : 0 ≤ M_K) (_hQ_nn : 0 ≤ Q_j)
    (h_switch : (121 / 40 : ℝ) ^ (K - j) * Q_j ≤ 9 * M_K)
    (hB_split : B_K ≤ M_K +
      ∑ m ∈ Finset.Ico (j - 1) K,
        (121 / 40 : ℝ) ^ (K - 1 - m) * ((3 / 2 : ℝ) * (Q_j / (8 : ℝ) ^ (m - (j - 1))))) :
    B_K ≤ (3499 / 232 : ℝ) * M_K := by
  have h_sum_rewrite :
      ∑ m ∈ Finset.Ico (j - 1) K,
        (121 / 40 : ℝ) ^ (K - 1 - m) * ((3 / 2 : ℝ) * (Q_j / (8 : ℝ) ^ (m - (j - 1)))) =
      (3 / 2 : ℝ) * ((121 / 40 : ℝ) ^ (K - j) * Q_j) *
        ∑ t ∈ Finset.range (K - (j - 1)), (5 / 121 : ℝ) ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - (j - 1)) ?_ ?_ ?_ ?_
    · intro m hm
      have hm1 := (Finset.mem_Ico.mp hm).1
      have hm2 := (Finset.mem_Ico.mp hm).2
      rw [Finset.mem_range]; omega
    · intro m1 hm1 m2 hm2 heq
      have h1 := (Finset.mem_Ico.mp hm1).1
      have h2 := (Finset.mem_Ico.mp hm2).1
      omega
    · intro t ht
      rw [Finset.mem_range] at ht
      refine ⟨t + (j - 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      have hm1 := (Finset.mem_Ico.mp hm).1
      have hm2 := (Finset.mem_Ico.mp hm).2
      set t := m - (j - 1)
      have hexp : K - 1 - m + t = K - j := by omega
      have ha_pow : (121 / 40 : ℝ) ^ (K - j) =
          (121 / 40 : ℝ) ^ (K - 1 - m) * (121 / 40 : ℝ) ^ t := by
        rw [← pow_add, hexp]
      rw [ha_pow]
      have h5 : (5 / 121 : ℝ) ^ t = ((121 / 40 : ℝ) ^ t)⁻¹ * ((8 : ℝ) ^ t)⁻¹ := by
        rw [← mul_inv, ← mul_pow, ← inv_pow]
        congr 1
        norm_num
      rw [h5]
      have hne1 : (121 / 40 : ℝ) ^ t ≠ 0 := by positivity
      have hne2 : (8 : ℝ) ^ t ≠ 0 := by positivity
      field_simp
  have h_geom : ∑ t ∈ Finset.range (K - (j - 1)), (5 / 121 : ℝ) ^ t ≤ 121 / 116 := by
    have h := geom_sum_inv_8a_le (K - (j - 1))
    have hbase : (1 / (8 * (121 / 40 : ℝ))) = 5 / 121 := by norm_num
    rwa [hbase] at h
  have h_tail : (3 / 2 : ℝ) * ((121 / 40 : ℝ) ^ (K - j) * Q_j) *
      ∑ t ∈ Finset.range (K - (j - 1)), (5 / 121 : ℝ) ^ t ≤
      (3 / 2 : ℝ) * (9 * M_K) * (121 / 116 : ℝ) := by
    gcongr
  rw [h_sum_rewrite] at hB_split
  linarith [intrinsic_constant_exact]

end IntrinsicHeightOptimization
