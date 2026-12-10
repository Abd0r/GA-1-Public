import Mathlib

/-!
# CV-33: Persistent-Budget Optimization

Formalizes:
- Persistent budget recurrence `B_{k+1} = max(H_{k+1}, a * B_k)` with `B_1 = H_1` (`a = 121/40`).
- `B_k ≥ H_k` and `E^*_k = max 0 (H_{k+1} - a * B_k) ≤ max 0 (H_{k+1} - a * H_k)`.
- Exact terminal expansion `B_K = max_{1 ≤ d ≤ K} a^{K - d} H_d` (via `Finset.sup'`).
- Minimum-budget property among all nonnegative error-charge sequences covering `H_1..H_K`.
- Exact weighted conservation identity `r^3 * A + r^4 * B = F_v - I_v` (`r = 2/3`).
-/

namespace PersistentClockBudget

noncomputable def B_seq (a : ℝ) (H : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => H 1
  | k + 2 => max (H (k + 2)) (a * B_seq a H (k + 1))

theorem B_seq_ge_H (a : ℝ) (H : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    H k ≤ B_seq a H k := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp [B_seq]
    | succ m' => simp [B_seq]

theorem E_star_le_E_std (a : ℝ) (H : ℕ → ℝ) (k : ℕ) (ha : 0 ≤ a) (hk : 1 ≤ k) :
    max 0 (H (k + 1) - a * B_seq a H k) ≤ max 0 (H (k + 1) - a * H k) := by
  have hB := B_seq_ge_H a H k hk
  have hmul : a * H k ≤ a * B_seq a H k := mul_le_mul_of_nonneg_left hB ha
  exact max_le_max_left 0 (by linarith)

theorem B_seq_eq_max_history (a : ℝ) (H : ℕ → ℝ) (ha : 0 ≤ a) :
    ∀ K : ℕ, 1 ≤ K →
      (∀ d, 1 ≤ d → d ≤ K → a ^ (K - d) * H d ≤ B_seq a H K) ∧
      ∃ d, 1 ≤ d ∧ d ≤ K ∧ B_seq a H K = a ^ (K - d) * H d := by
  intro K hK
  induction K with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨fun d hd1 hd2 => ?_, ⟨1, le_rfl, le_rfl, by simp [B_seq]⟩⟩
      have hd : d = 1 := by omega
      subst hd
      simp [B_seq]
    | succ m' =>
      have hm : 1 ≤ m' + 1 := by omega
      obtain ⟨ih_le, d0, hd0_1, hd0_le, hd0_eq⟩ := ih hm
      have hB_def : B_seq a H (m' + 2) = max (H (m' + 2)) (a * B_seq a H (m' + 1)) := rfl
      constructor
      · intro d hd1 hd2
        rw [hB_def]
        by_cases htop : d = m' + 2
        · subst htop; simp
        · have hdm : d ≤ m' + 1 := by omega
          have h1 := ih_le d hd1 hdm
          have h2 : a * (a ^ (m' + 1 - d) * H d) ≤ a * B_seq a H (m' + 1) :=
            mul_le_mul_of_nonneg_left h1 ha
          have hexp : a ^ (m' + 2 - d) * H d = a * (a ^ (m' + 1 - d) * H d) := by
            rw [← mul_assoc, ← pow_succ', show m' + 1 - d + 1 = m' + 2 - d by omega]
          rw [hexp]
          exact le_trans h2 (le_max_right _ _)
      · rw [hB_def]
        rcases le_total (H (m' + 2)) (a * B_seq a H (m' + 1)) with hle | hge
        · refine ⟨d0, hd0_1, by omega, ?_⟩
          rw [max_eq_right hle, hd0_eq, ← mul_assoc, ← pow_succ',
            show m' + 1 - d0 + 1 = m' + 2 - d0 by omega]
        · refine ⟨m' + 2, by omega, le_rfl, ?_⟩
          rw [max_eq_left hge, Nat.sub_self, pow_zero, one_mul]

theorem B_seq_minimum_budget (a : ℝ) (H E : ℕ → ℝ) (ha : 0 ≤ a)
    (hE : ∀ k, 0 ≤ E k)
    (hcover : ∀ K : ℕ, 1 ≤ K → H K ≤ a ^ (K - 1) * H 1 +
      ∑ k ∈ Finset.Ico 1 K, a ^ (K - 1 - k) * E k) :
    ∀ K : ℕ, 1 ≤ K →
      B_seq a H K ≤ a ^ (K - 1) * H 1 + ∑ k ∈ Finset.Ico 1 K, a ^ (K - 1 - k) * E k := by
  intro K hK
  obtain ⟨_, d, hd1, hdK, hd_eq⟩ := B_seq_eq_max_history a H ha K hK
  rw [hd_eq]
  have hHd := hcover d hd1
  have ha_pow : 0 ≤ a ^ (K - d) := pow_nonneg ha _
  have h1 := mul_le_mul_of_nonneg_left hHd ha_pow
  rw [mul_add, ← mul_assoc, ← pow_add, show K - d + (d - 1) = K - 1 by omega] at h1
  rw [Finset.mul_sum] at h1
  have hsum : ∑ k ∈ Finset.Ico 1 d, a ^ (K - d) * (a ^ (d - 1 - k) * E k) =
      ∑ k ∈ Finset.Ico 1 d, a ^ (K - 1 - k) * E k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk2 : k < d := (Finset.mem_Ico.mp hk).2
    rw [← mul_assoc, ← pow_add, show K - d + (d - 1 - k) = K - 1 - k by omega]
  rw [hsum] at h1
  have hsub : ∑ k ∈ Finset.Ico 1 d, a ^ (K - 1 - k) * E k ≤
      ∑ k ∈ Finset.Ico 1 K, a ^ (K - 1 - k) * E k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hdK)
    intro k _ _
    exact mul_nonneg (pow_nonneg ha _) (hE k)
  linarith

theorem weighted_conservation_identity (A B F_v I_v : ℚ)
    (h_exact : 24 * A + 16 * B = 81 * (F_v - I_v)) :
    (2 / 3 : ℚ) ^ 3 * A + (2 / 3 : ℚ) ^ 4 * B = F_v - I_v := by
  norm_num
  linarith

end PersistentClockBudget
