import GA1.Core
import GA1.RootEquivalence
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

/-!
# Grounding Algebra 1 — Adelic Carry & Mahler-3/2 Density Ceiling (Law 56A–B)

This module formalizes:
- **Law 56A** (`digitSum`, `law56A_binary_step`, `law56A_shock_binary`):
  Base-`2` digit-sum conservation `s_2(3 N_{k+1}) = s_2(N_k) + s_k` along
  `3 N_{k+1} = 4 N_k + s_k` (`s_k ≤ 1`), and at shocks `s_2(3^{a_{r+1}} G_{r+1}) = s_2(G_r) + 1`.
- **Law 56B** (`law56B_ternary_step`, `law56B_forbidden_10100001`, `law56B_density_ceiling_clean`):
  Base-`3` digit-sum conservation `s_3(2 g_{n+1}) = s_3(g_n) + δ_n` along Mahler's `3/2`
  recurrence `2 g_{n+1} = 3 g_n + δ_n` (`δ_n ∈ {0, 1}`), the `1/2 < (1 + (2/3)^2 + (2/3)^7)/3`
  forbidden-pattern lock (forbidding `11` and forcing 5 zeros `10100000` after `101`), and the
  clean left-to-right shift strong-induction proof of the sharp `1/3` density ceiling:
  `3 * ∑ n ∈ Finset.range T, δ n ≤ T + 3` for all `T ≥ 0`.
-/

namespace GA1.AdelicCarry

/-- Sum of base-`b` digits of `n`. -/
def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- Base-`b` digit-sum shift: for `b ≥ 2` and `d < b`, `digitSum b (b * n + d) = digitSum b n + d`. -/
theorem digitSum_shift {b n d : ℕ} (hb : 2 ≤ b) (hd : d < b) :
    digitSum b (b * n + d) = digitSum b n + d := by
  unfold digitSum
  by_cases hn : n = 0
  · subst hn
    simp only [mul_zero, zero_add, Nat.digits_zero, List.sum_nil, zero_add]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · rw [Nat.digits_of_lt b d hd0 hd]
      simp
  · rw [add_comm (b * n) d, Nat.digits_add b hb d n hd (Or.inr hn)]
    simp [add_comm]

/-! ## Law 56A: GA-1 Binary Digit-Sum Conservation -/

/-- **Law 56A (GA-1 Binary Step Conservation):**
Along `3 * N_{k+1} = 4 * N_k + s_k` with `s_k ≤ 1`,
`digitSum 2 (3 * N_{k+1}) = digitSum 2 N_k + s_k`. -/
theorem law56A_binary_step {Nk Nk1 sk : ℕ} (hs : sk ≤ 1)
    (hstep : 3 * Nk1 = 4 * Nk + sk) :
    digitSum 2 (3 * Nk1) = digitSum 2 Nk + sk := by
  rw [hstep]
  have h1 : 4 * Nk + sk = 2 * (2 * Nk) + sk := by ring
  rw [h1, digitSum_shift (b := 2) (by decide) (by omega)]
  have h2 : digitSum 2 (2 * Nk) = digitSum 2 Nk := by
    simpa using digitSum_shift (b := 2) (n := Nk) (d := 0) (by decide) (by decide)
  rw [h2]

/-- **Law 56A (GA-1 Shock Binary Conservation):**
At a Shock step `3^{a_{r+1}} G_{r+1} = 4^{a_r} G_r + 1` with `a_r ≥ 1`,
`digitSum 2 (3^{a_{r+1}} G_{r+1}) = digitSum 2 G_r + 1`. -/
theorem law56A_shock_binary {ar ar1 Gr Gr1 : ℕ} (har : 1 ≤ ar)
    (hshock : 3 ^ ar1 * Gr1 = 4 ^ ar * Gr + 1) :
    digitSum 2 (3 ^ ar1 * Gr1) = digitSum 2 Gr + 1 := by
  rw [hshock]
  have hpow : ∀ m : ℕ, digitSum 2 (4 ^ m * Gr) = digitSum 2 Gr := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc]
      have h4 : 4 * (4 ^ m * Gr) = 2 * (2 * (4 ^ m * Gr)) := by ring
      rw [h4]
      have ha : digitSum 2 (2 * (2 * (4 ^ m * Gr))) = digitSum 2 (2 * (4 ^ m * Gr)) := by
        simpa using digitSum_shift (b := 2) (n := 2 * (4 ^ m * Gr)) (d := 0) (by decide) (by decide)
      have hb : digitSum 2 (2 * (4 ^ m * Gr)) = digitSum 2 (4 ^ m * Gr) := by
        simpa using digitSum_shift (b := 2) (n := 4 ^ m * Gr) (d := 0) (by decide) (by decide)
      rw [ha, hb, ih]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' har
  have h4mul : 4 ^ (m + 1) * Gr = 2 * (2 * (4 ^ m * Gr)) := by
    rw [pow_succ']; ring
  rw [h4mul, digitSum_shift (b := 2) (by decide) (by decide)]
  have ha : digitSum 2 (2 * (4 ^ m * Gr)) = digitSum 2 (4 ^ m * Gr) := by
    simpa using digitSum_shift (b := 2) (n := 4 ^ m * Gr) (d := 0) (by decide) (by decide)
  rw [ha, hpow m]

/-! ## Law 56B: Mahler-3/2 Ternary Conservation & Sharp 1/3 Density Ceiling -/

/-- **Law 56B (Mahler-`3/2` Ternary Step Conservation):**
Along `2 * g_{n+1} = 3 * g_n + δ_n` with `δ_n ≤ 1`,
`digitSum 3 (2 * g_{n+1}) = digitSum 3 g_n + δ_n`. -/
theorem law56B_ternary_step {gn gn1 dn : ℕ} (hd : dn ≤ 1)
    (hstep : 2 * gn1 = 3 * gn + dn) :
    digitSum 3 (2 * gn1) = digitSum 3 gn + dn := by
  rw [hstep]
  exact digitSum_shift (b := 3) (by decide) (by omega)

/-- **Law 56B (Forbidden `10100001` & No-`11` Arithmetic Lock):**
`(1 / 3) * (1 + (2 / 3)^2 + (2 / 3)^7) = 3287 / 6561 > 1 / 2`.
Consequently, for any `Z_{3/2}` tail sequence `r n = (1/3) ∑' j, δ (n + j) * (2/3)^j < 1/2`
with `δ n ∈ {0, 1}`, `11` is forbidden (`δ n = 1 → δ (n + 1) = 0`) and `101` forces
5 consecutive zeros (`δ n = 1 → δ (n + 2) = 1 → ∀ k ∈ {3,4,5,6,7}, δ (n + k) = 0`). -/
theorem law56B_forbidden_10100001 :
    (1 / 2 : ℚ) < (1 / 3 : ℚ) * (1 + (2 / 3 : ℚ) ^ 2 + (2 / 3 : ℚ) ^ 7) ∧
    (1 / 3 : ℚ) * (1 + (2 / 3 : ℚ) ^ 2 + (2 / 3 : ℚ) ^ 7) = 3287 / 6561 := by
  norm_num

theorem law56B_z32_pattern_locks {δ : ℕ → ℕ} (hδ : ∀ n, δ n ≤ 1)
    (hr : ∀ n, (1 / 3 : ℝ) * (∑' j : ℕ, (δ (n + j) : ℝ) * (2 / 3 : ℝ) ^ j) < 1 / 2) :
    (∀ n, δ n = 1 → δ (n + 1) = 0) ∧
    (∀ n, δ n = 1 → δ (n + 2) = 1 →
      δ (n + 3) = 0 ∧ δ (n + 4) = 0 ∧ δ (n + 5) = 0 ∧ δ (n + 6) = 0 ∧ δ (n + 7) = 0) := by
  have hsumm : ∀ n, Summable (fun j : ℕ => (δ (n + j) : ℝ) * (2 / 3 : ℝ) ^ j) := by
    intro n
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1))
    have := hδ (n + j)
    have hj : (δ (n + j) : ℝ) ≤ 1 := by exact_mod_cast this
    exact mul_le_of_le_one_left (by positivity) hj
  have hterm_le : ∀ n m : ℕ,
      (δ (n + m) : ℝ) * (2 / 3 : ℝ) ^ m ≤
        ∑' j : ℕ, (δ (n + j) : ℝ) * (2 / 3 : ℝ) ^ j := by
    intro n m
    exact (hsumm n).le_tsum m (fun j _ => by positivity)
  have htwo_le : ∀ n a b : ℕ, a ≠ b →
      (δ (n + a) : ℝ) * (2 / 3 : ℝ) ^ a + (δ (n + b) : ℝ) * (2 / 3 : ℝ) ^ b ≤
        ∑' j : ℕ, (δ (n + j) : ℝ) * (2 / 3 : ℝ) ^ j := by
    intro n a b hab
    have := (hsumm n).sum_le_tsum ({a, b} : Finset ℕ) (fun j _ => by positivity)
    simpa [Finset.sum_pair hab] using this
  have hthree_le : ∀ n a b c : ℕ, a ≠ b → a ≠ c → b ≠ c →
      (δ (n + a) : ℝ) * (2 / 3 : ℝ) ^ a +
      (δ (n + b) : ℝ) * (2 / 3 : ℝ) ^ b +
      (δ (n + c) : ℝ) * (2 / 3 : ℝ) ^ c ≤
        ∑' j : ℕ, (δ (n + j) : ℝ) * (2 / 3 : ℝ) ^ j := by
    intro n a b c hab hac hbc
    have := (hsumm n).sum_le_tsum ({a, b, c} : Finset ℕ) (fun j _ => by positivity)
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ← add_assoc] at this
    exact this
  constructor
  · intro n hn
    by_contra h1
    have hδ1 : δ (n + 1) = 1 := by have := hδ (n + 1); omega
    have hle := htwo_le n 0 1 (by decide)
    rw [Nat.add_zero, hn, hδ1] at hle
    have hlt := hr n
    norm_num at hle
    linarith
  · intro n hn0 hn2
    have hforbid : ∀ k ∈ ({3, 4, 5, 6, 7} : Finset ℕ), δ (n + k) = 0 := by
      intro k hk
      by_contra h1
      have hδk : δ (n + k) = 1 := by have := hδ (n + k); omega
      have hne02 : (0 : ℕ) ≠ 2 := by decide
      have hne0k : (0 : ℕ) ≠ k := by fin_cases hk <;> decide
      have hne2k : (2 : ℕ) ≠ k := by fin_cases hk <;> decide
      have hle := hthree_le n 0 2 k hne02 hne0k hne2k
      rw [Nat.add_zero, hn0, hn2, hδk] at hle
      have hpow_le : (2 / 3 : ℝ) ^ 7 ≤ (2 / 3 : ℝ) ^ k := by
        have hk_le : k ≤ 7 := by fin_cases hk <;> decide
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
      have hlt := hr n
      norm_num at hle
      linarith
    exact ⟨hforbid 3 (by simp), hforbid 4 (by simp), hforbid 5 (by simp),
      hforbid 6 (by simp), hforbid 7 (by simp)⟩

/-- **Law 56B (Sharp `1/3` Density Ceiling via Left-to-Right Shift Strong Induction):**
If `δ : ℕ → ℕ` satisfies `δ n ≤ 1`, no `11` (`δ n = 1 → δ (n + 1) = 0`), and `101` forces
5 consecutive zeros (`δ n = 1 → δ (n + 2) = 1 → ∀ k ∈ [3..7], δ (n + k) = 0`), then
`3 * ∑ n ∈ Finset.range T, δ n ≤ T + 3` for every `T : ℕ`. -/
theorem law56B_density_ceiling_clean {δ : ℕ → ℕ}
    (hδ : ∀ n, δ n ≤ 1)
    (hno11 : ∀ n, δ n = 1 → δ (n + 1) = 0)
    (h101 : ∀ n, δ n = 1 → δ (n + 2) = 1 →
      δ (n + 3) = 0 ∧ δ (n + 4) = 0 ∧ δ (n + 5) = 0 ∧ δ (n + 6) = 0 ∧ δ (n + 7) = 0) :
    ∀ T : ℕ, 3 * ∑ n ∈ Finset.range T, δ n ≤ T + 3 := by
  intro T
  induction T using Nat.strong_induction_on generalizing δ with
  | ind T ih =>
    rcases le_or_gt T 2 with hT2 | hT2
    · -- T ≤ 2: at most one `1` since `11` is forbidden
      interval_cases T
      · simp
      · have := hδ 0; simp; omega
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h0 := hδ 0
        have h1 := hδ 1
        by_cases hδ0 : δ 0 = 1
        · have := hno11 0 hδ0; rw [hδ0, this]; omega
        · omega
    · -- T ≥ 3: case split on δ 0
      by_cases hδ0 : δ 0 = 0
      · have hsplit : ∑ n ∈ Finset.range T, δ n =
            δ 0 + ∑ n ∈ Finset.range (T - 1), δ (n + 1) := by
          rw [show T = (T - 1) + 1 by omega, Finset.sum_range_succ']
          simp [add_comm]
        have ih' := ih (T - 1) (by omega) (δ := fun n => δ (n + 1))
          (fun n => hδ (n + 1)) (fun n => hno11 (n + 1)) (fun n => h101 (n + 1))
        rw [hsplit, hδ0, zero_add]
        omega
      · have hδ0_one : δ 0 = 1 := by have := hδ 0; omega
        have hδ1_zero : δ 1 = 0 := hno11 0 hδ0_one
        by_cases hδ2 : δ 2 = 0
        · -- Prefix `100` of length 3: sum ≤ 1 + tail(T - 3)
          have hsplit : ∑ n ∈ Finset.range T, δ n =
              (δ 0 + δ 1 + δ 2) + ∑ n ∈ Finset.range (T - 3), δ (n + 3) := by
            have hT3 : T = 3 + (T - 3) := by omega
            conv_lhs => rw [hT3]
            rw [Finset.sum_range_add]
            have h3 : ∑ n ∈ Finset.range 3, δ n = δ 0 + δ 1 + δ 2 := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
            rw [h3]
            congr 1
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [add_comm 3 n]
          have ih' := ih (T - 3) (by omega) (δ := fun n => δ (n + 3))
            (fun n => hδ (n + 3)) (fun n => hno11 (n + 3)) (fun n => h101 (n + 3))
          rw [hsplit, hδ0_one, hδ1_zero, hδ2]
          omega
        · have hδ2_one : δ 2 = 1 := by have := hδ 2; omega
          have ⟨h3, h4, h5, h6, h7⟩ := h101 0 hδ0_one hδ2_one
          rcases le_or_gt T 8 with hT8 | hT8
          · -- 3 ≤ T ≤ 8: all terms in [0, T) except 0 and 2 are 0, so sum = 2, 3*2 = 6 ≤ T + 3
            have hle8 : ∑ n ∈ Finset.range T, δ n ≤ ∑ n ∈ Finset.range 8, δ n :=
              Finset.sum_le_sum_of_subset (Finset.range_mono hT8)
            have hsum8 : ∑ n ∈ Finset.range 8, δ n = 2 := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                Finset.sum_range_succ, Finset.sum_range_one,
                hδ0_one, hδ1_zero, hδ2_one, h3, h4, h5, h6, h7]
            omega
          · -- T > 8: prefix `10100000` of length 8 has sum 2, shift by 8!
            have hsplit : ∑ n ∈ Finset.range T, δ n =
                (∑ n ∈ Finset.range 8, δ n) + ∑ n ∈ Finset.range (T - 8), δ (n + 8) := by
              have hT8' : T = 8 + (T - 8) := by omega
              conv_lhs => rw [hT8']
              rw [Finset.sum_range_add]
              congr 1
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [add_comm 8 n]
            have hsum8 : ∑ n ∈ Finset.range 8, δ n = 2 := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                Finset.sum_range_succ, Finset.sum_range_one,
                hδ0_one, hδ1_zero, hδ2_one, h3, h4, h5, h6, h7]
            have ih' := ih (T - 8) (by omega) (δ := fun n => δ (n + 8))
              (fun n => hδ (n + 8)) (fun n => hno11 (n + 8)) (fun n => h101 (n + 8))
            rw [hsplit, hsum8]
            omega

end GA1.AdelicCarry
