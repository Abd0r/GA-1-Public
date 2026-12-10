import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Counting Closure (`prefixCount` Lower Bound vs `liminf = 0` Contradiction)

Standalone zero-`sorry` Lean 4 formalization of:
1. `orbit_growth_upper_bound`: If `∀ n, (G (n + 1) : ℝ) ≤ 6 * (G n : ℝ)`, then
   `∀ n, (G n : ℝ) ≤ 6 ^ n * (G 0 : ℝ)`.
2. `orbit_prefix_count_lower_bound`: For `5 ≤ G 0`, `G` strictly increasing, `G (n+1) ≤ 6 * G n`,
   and `0 < β`, the prefix count `N_beta = prefixCount G β k` (number of initial indices `n`
   with `(G n : ℝ) ≤ 2 ^ (β * k)`) satisfies:
   `(β * Real.log 2 / Real.log 6) * (k : ℝ) - Real.log (G 0 : ℝ) / Real.log 6 < (N_beta : ℝ)`.
3. `liminf_zero_contradicts_survivor`: If `∀ ε > 0, ∀ K, ∃ k ≥ K, (prefixCount G β k : ℝ) < ε * (k : ℝ)`,
   then no such infinite orbit `G` can exist (`False`).
-/

namespace CountingClosure

/-- Linear lower bound on strictly increasing `G : ℕ → ℕ`. -/
lemma orbit_ge_add (G : ℕ → ℕ) (hinc : ∀ n, G n < G (n + 1)) (n : ℕ) :
    G 0 + n ≤ G n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := hinc n
    omega

/-- Existence of a first index `n` where `(2 : ℝ) ^ (β * k) < (G n : ℝ)`. -/
lemma exists_exceeding_index (G : ℕ → ℕ) (hinc : ∀ n, G n < G (n + 1)) (β : ℝ) (k : ℕ) :
    ∃ n : ℕ, (2 : ℝ) ^ (β * (k : ℝ)) < (G n : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 : ℝ) ^ (β * (k : ℝ)))
  refine ⟨m, ?_⟩
  have hge : m ≤ G m := le_trans (Nat.le_add_left m (G 0)) (orbit_ge_add G hinc m)
  have hge_real : (m : ℝ) ≤ (G m : ℝ) := by exact_mod_cast hge
  linarith

/-- Prefix count `N_β(k)`: the first index `n` with `(2 : ℝ) ^ (β * k) < (G n : ℝ)`,
so `{ n | (G n : ℝ) ≤ (2 : ℝ) ^ (β * k) } = { 0, ..., prefixCount G β k - 1 }`. -/
noncomputable def prefixCount (G : ℕ → ℕ) (hinc : ∀ n, G n < G (n + 1)) (β : ℝ) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_exceeding_index G hinc β k)

lemma prefixCount_spec (G : ℕ → ℕ) (hinc : ∀ n, G n < G (n + 1)) (β : ℝ) (k : ℕ) :
    (2 : ℝ) ^ (β * (k : ℝ)) < (G (prefixCount G hinc β k) : ℝ) ∧
      ∀ n < prefixCount G hinc β k, (G n : ℝ) ≤ (2 : ℝ) ^ (β * (k : ℝ)) := by
  classical
  refine ⟨Nat.find_spec (exists_exceeding_index G hinc β k), fun n hn => ?_⟩
  by_contra hlt
  push Not at hlt
  exact Nat.find_min (exists_exceeding_index G hinc β k) hn hlt

/-- 1. Exponential upper bound `(G n : ℝ) ≤ 6 ^ n * (G 0 : ℝ)`. -/
theorem orbit_growth_upper_bound (G : ℕ → ℕ)
    (hstep : ∀ n, (G (n + 1) : ℝ) ≤ 6 * (G n : ℝ)) (n : ℕ) :
    (G n : ℝ) ≤ (6 : ℝ) ^ n * (G 0 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (G (n + 1) : ℝ) ≤ 6 * (G n : ℝ) := hstep n
      _ ≤ 6 * ((6 : ℝ) ^ n * (G 0 : ℝ)) := by linarith
      _ = (6 : ℝ) ^ (n + 1) * (G 0 : ℝ) := by rw [pow_succ']; ring

/-- 2. Prefix count lower bound:
`c_β * k - C_G0 < prefixCount G hinc β k` where `c_β = β * log 2 / log 6 > 0`
and `C_G0 = log (G 0) / log 6`. -/
theorem orbit_prefix_count_lower_bound (G : ℕ → ℕ) (hG0 : 5 ≤ G 0)
    (hinc : ∀ n, G n < G (n + 1))
    (hstep : ∀ n, (G (n + 1) : ℝ) ≤ 6 * (G n : ℝ))
    {β : ℝ} (_hβ : 0 < β) (k : ℕ) :
    (β * Real.log 2 / Real.log 6) * (k : ℝ) - Real.log (G 0 : ℝ) / Real.log 6 <
      (prefixCount G hinc β k : ℝ) := by
  set N := prefixCount G hinc β k
  have hlt := (prefixCount_spec G hinc β k).1
  have hup := orbit_growth_upper_bound G hstep N
  have hcomb : (2 : ℝ) ^ (β * (k : ℝ)) < (6 : ℝ) ^ N * (G 0 : ℝ) := lt_of_lt_of_le hlt hup
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (β * (k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog_lt := Real.log_lt_log h2pos hcomb
  have hG0_pos : (0 : ℝ) < (G 0 : ℝ) := by exact_mod_cast (by omega : 0 < G 0)
  have h6N_pos : (0 : ℝ) < (6 : ℝ) ^ N := by positivity
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_mul h6N_pos.ne' hG0_pos.ne',
    Real.log_pow] at hlog_lt
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hdiv : (β * (k : ℝ) * Real.log 2 - Real.log (G 0 : ℝ)) / Real.log 6 < (N : ℝ) := by
    rw [div_lt_iff₀ hlog6_pos]
    linarith
  have heq : (β * (k : ℝ) * Real.log 2 - Real.log (G 0 : ℝ)) / Real.log 6 =
      (β * Real.log 2 / Real.log 6) * (k : ℝ) - Real.log (G 0 : ℝ) / Real.log 6 := by
    ring
  linarith

/-- 3. Contradiction from `liminf (prefixCount G hinc β k / k) = 0`. -/
theorem liminf_zero_contradicts_survivor (G : ℕ → ℕ) (hG0 : 5 ≤ G 0)
    (hinc : ∀ n, G n < G (n + 1))
    (hstep : ∀ n, (G (n + 1) : ℝ) ≤ 6 * (G n : ℝ))
    {β : ℝ} (hβ : 0 < β)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ (prefixCount G hinc β k : ℝ) < ε * (k : ℝ)) :
    False := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  set c := β * Real.log 2 / Real.log 6
  have hc_pos : 0 < c := by positivity
  set C0 := Real.log (G 0 : ℝ) / Real.log 6
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (|C0| + 1) / c)
  obtain ⟨k, hkK, hk_lt⟩ := hlim (c / 2) (by linarith) K
  have hlow := orbit_prefix_count_lower_bound G hG0 hinc hstep hβ k
  have hK_real : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
  have hk_gt : 2 * (|C0| + 1) / c < (k : ℝ) := lt_of_lt_of_le hK hK_real
  have hk_mul : 2 * (|C0| + 1) < c * (k : ℝ) := by
    have := (div_lt_iff₀ hc_pos).mp hk_gt
    linarith
  have hC0_le : C0 ≤ |C0| := le_abs_self C0
  linarith

/-- 4. Sharpened exponential upper bound `X n ≤ (81 / 16) ^ n * X 0`. -/
theorem orbit_growth_upper_bound_81_16 (X : ℕ → ℝ)
    (hstep : ∀ n, X (n + 1) ≤ (81 / 16 : ℝ) * X n) (n : ℕ) :
    X n ≤ (81 / 16 : ℝ) ^ n * X 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc X (n + 1) ≤ (81 / 16 : ℝ) * X n := hstep n
      _ ≤ (81 / 16 : ℝ) * ((81 / 16 : ℝ) ^ n * X 0) := by linarith
      _ = (81 / 16 : ℝ) ^ (n + 1) * X 0 := by rw [pow_succ']; ring

/-- 5. Sharpened prefix count lower bound using `(81 / 16)`:
`(β * Real.log 2 / Real.log (81 / 16)) * k - Real.log (X 0) / Real.log (81 / 16) < N`. -/
theorem orbit_prefix_count_lower_bound_81_16 (X : ℕ → ℝ) (hX0 : 1 ≤ X 0)
    (hstep : ∀ n, X (n + 1) ≤ (81 / 16 : ℝ) * X n)
    {β : ℝ} (_hβ : 0 < β) (k N : ℕ)
    (hgt : (2 : ℝ) ^ (β * (k : ℝ)) < X N) :
    (β * Real.log 2 / Real.log (81 / 16)) * (k : ℝ) - Real.log (X 0) / Real.log (81 / 16) <
      (N : ℝ) := by
  have hup := orbit_growth_upper_bound_81_16 X hstep N
  have hcomb : (2 : ℝ) ^ (β * (k : ℝ)) < (81 / 16 : ℝ) ^ N * X 0 := lt_of_lt_of_le hgt hup
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (β * (k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog_lt := Real.log_lt_log h2pos hcomb
  have hX0_pos : (0 : ℝ) < X 0 := by linarith
  have hpow_pos : (0 : ℝ) < (81 / 16 : ℝ) ^ N := by positivity
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_mul hpow_pos.ne' hX0_pos.ne',
    Real.log_pow] at hlog_lt
  have hlog81_pos : 0 < Real.log (81 / 16) := Real.log_pos (by norm_num)
  have hdiv : (β * (k : ℝ) * Real.log 2 - Real.log (X 0)) / Real.log (81 / 16) < (N : ℝ) := by
    rw [div_lt_iff₀ hlog81_pos]
    linarith
  have heq : (β * (k : ℝ) * Real.log 2 - Real.log (X 0)) / Real.log (81 / 16) =
      (β * Real.log 2 / Real.log (81 / 16)) * (k : ℝ) - Real.log (X 0) / Real.log (81 / 16) := by
    ring
  linarith

end CountingClosure
