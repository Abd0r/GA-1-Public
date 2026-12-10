import Mathlib.Tactic

/-!
# GlobalClockErrorBound — CV-13 Lean 4 Formalization

Formalizes with zero `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide`:
1. `global_error_original_ub`: For `a = 121 / 40`, `K ≥ 1`, if
   `E_{K, k} ≤ (81 / 2) * 2 ^ (t_K + 1 + 3 * (K - 1 - k))` for `1 ≤ k < K`, then
   `2 ^ (-t_K) * ∑ k ∈ Finset.Ico 1 K, a ^ (K - 1 - k) * E_{K, k} ≤ (405 / 116) * ((121 / 5) ^ (K - 1) - 1)`.
2. `global_error_relaxed_ub`: With `E_{K, k} ≤ (3 / 2) * 2 ^ (t_K + 1 + 3 * (K - 1 - k))`,
   the bound improves by 27x to `(15 / 116) * ((121 / 5) ^ (K - 1) - 1)`.
3. `global_error_normalized_rep`: Exact normalized rounding-error representation
   `2 ^ (-t_K) * ∑ k ∈ Finset.Ico 1 K, (121/40)^(K-1-k) * (M * 2^(t_K + 1 + 3*(K-1-k)) * delta K k) = (2 * M) * ∑ m ∈ Finset.range (K - 1), (121/5)^m * delta K (K - 1 - m)`
   (giving prefactor `162` for `M = 81`, and `6` for `M = 3`).
-/

namespace GlobalClockErrorBound

theorem geom_121_5_sum (K : ℕ) :
    ∑ m ∈ Finset.range (K - 1), (121 / 5 : ℝ) ^ m =
      (5 / 116 : ℝ) * ((121 / 5 : ℝ) ^ (K - 1) - 1) := by
  rw [geom_sum_eq (x := (121 / 5 : ℝ)) (by norm_num) (K - 1)]
  ring

theorem global_error_normalized_rep (K t_K : ℕ) (M : ℝ) (delta : ℕ → ℕ → ℝ) (hK : 1 ≤ K) :
    (2 : ℝ) ^ (-(t_K : ℤ)) *
      ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) *
        (M * (2 : ℝ) ^ (t_K + 1 + 3 * (K - 1 - k)) * delta K k) =
      (2 * M) * ∑ m ∈ Finset.range (K - 1), (121 / 5 : ℝ) ^ m * delta K (K - 1 - m) := by
  rw [Finset.mul_sum]
  have h1 :
      ∑ k ∈ Finset.Ico 1 K, (2 : ℝ) ^ (-(t_K : ℤ)) *
        ((121 / 40 : ℝ) ^ (K - 1 - k) * (M * (2 : ℝ) ^ (t_K + 1 + 3 * (K - 1 - k)) * delta K k)) =
      ∑ k ∈ Finset.Ico 1 K, (2 * M) * ((121 / 5 : ℝ) ^ (K - 1 - k) * delta K k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hpow : (2 : ℝ) ^ (t_K + 1 + 3 * (K - 1 - k)) =
        (2 : ℝ) ^ t_K * 2 * (8 : ℝ) ^ (K - 1 - k) := by
      rw [pow_add, pow_add, pow_one, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
    rw [hpow, zpow_neg, zpow_natCast]
    have h2ne : (2 : ℝ) ^ t_K ≠ 0 := by positivity
    calc ((2 : ℝ) ^ t_K)⁻¹ * ((121 / 40 : ℝ) ^ (K - 1 - k) * (M * ((2 : ℝ) ^ t_K * 2 * (8 : ℝ) ^ (K - 1 - k)) * delta K k))
        = (2 * M) * (((121 / 40 : ℝ) ^ (K - 1 - k) * (8 : ℝ) ^ (K - 1 - k)) * delta K k) := by
            field_simp
      _ = (2 * M) * ((121 / 5 : ℝ) ^ (K - 1 - k) * delta K k) := by
            rw [← mul_pow]; norm_num
  rw [h1, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun k _ => K - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    have hk1 := (Finset.mem_Ico.mp hk).1
    have hk2 := (Finset.mem_Ico.mp hk).2
    rw [Finset.mem_range]; omega
  · intro k1 hk1 k2 hk2 heq
    have h1 := (Finset.mem_Ico.mp hk1).2
    have h2 := (Finset.mem_Ico.mp hk2).2
    omega
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨K - 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    have hk2 := (Finset.mem_Ico.mp hk).2
    rw [show K - 1 - (K - 1 - k) = k by omega]

theorem global_error_lattice_ub (K t_K : ℕ) (M : ℝ) (E : ℕ → ℕ → ℝ)
    (hK : 1 ≤ K) (_hM : 0 ≤ M)
    (hE : ∀ k ∈ Finset.Ico 1 K, E K k ≤ (M / 2) * (2 : ℝ) ^ (t_K + 1 + 3 * (K - 1 - k))) :
    (2 : ℝ) ^ (-(t_K : ℤ)) *
      ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E K k ≤
      (5 * M / 116 : ℝ) * ((121 / 5 : ℝ) ^ (K - 1) - 1) := by
  have hsum_le :
      (2 : ℝ) ^ (-(t_K : ℤ)) * ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E K k ≤
        (2 : ℝ) ^ (-(t_K : ℤ)) * ∑ k ∈ Finset.Ico 1 K,
          (121 / 40 : ℝ) ^ (K - 1 - k) * ((M / 2) * (2 : ℝ) ^ (t_K + 1 + 3 * (K - 1 - k)) * 1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using hE k hk
  have hrep := global_error_normalized_rep K t_K (M / 2) (fun _ _ => 1) hK
  simp only [mul_one] at hrep hsum_le
  rw [hrep, geom_121_5_sum K] at hsum_le
  have hcoef : 2 * (M / 2) * (5 / 116 : ℝ) * ((121 / 5 : ℝ) ^ (K - 1) - 1) =
      (5 * M / 116 : ℝ) * ((121 / 5 : ℝ) ^ (K - 1) - 1) := by ring
  linarith

theorem global_error_original_ub (K t_K : ℕ) (E : ℕ → ℕ → ℝ) (hK : 1 ≤ K)
    (hE : ∀ k ∈ Finset.Ico 1 K, E K k ≤ (81 / 2 : ℝ) * (2 : ℝ) ^ (t_K + 1 + 3 * (K - 1 - k))) :
    (2 : ℝ) ^ (-(t_K : ℤ)) * ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E K k ≤
      (405 / 116 : ℝ) * ((121 / 5 : ℝ) ^ (K - 1) - 1) := by
  have h := global_error_lattice_ub K t_K 81 E hK (by norm_num) hE
  calc (2 : ℝ) ^ (-(t_K : ℤ)) * ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E K k
      ≤ (5 * 81 / 116 : ℝ) * ((121 / 5 : ℝ) ^ (K - 1) - 1) := h
    _ = (405 / 116 : ℝ) * ((121 / 5 : ℝ) ^ (K - 1) - 1) := by norm_num

theorem global_error_relaxed_ub (K t_K : ℕ) (E : ℕ → ℕ → ℝ) (hK : 1 ≤ K)
    (hE : ∀ k ∈ Finset.Ico 1 K, E K k ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (t_K + 1 + 3 * (K - 1 - k))) :
    (2 : ℝ) ^ (-(t_K : ℤ)) * ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E K k ≤
      (15 / 116 : ℝ) * ((121 / 5 : ℝ) ^ (K - 1) - 1) := by
  have h := global_error_lattice_ub K t_K 3 E hK (by norm_num) hE
  calc (2 : ℝ) ^ (-(t_K : ℤ)) * ∑ k ∈ Finset.Ico 1 K, (121 / 40 : ℝ) ^ (K - 1 - k) * E K k
      ≤ (5 * 3 / 116 : ℝ) * ((121 / 5 : ℝ) ^ (K - 1) - 1) := h
    _ = (15 / 116 : ℝ) * ((121 / 5 : ℝ) ^ (K - 1) - 1) := by norm_num

end GlobalClockErrorBound
