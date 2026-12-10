import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Anchored Bilateral Closure (`FA-01`)

Standalone zero-`sorry` Lean 4 formalization of:
1. `backward_depth_lower_bound` (and `c3_17_10_lt`):
   For `X : ℕ → ℝ` with `X 0 > 0`, `X (n+1) ≤ (3/2)^(h n) * X n`, and
   `c3 < Real.log 2 / Real.log (3 / 2)` (e.g. `c3 = 17 / 10`), there exists `J0`
   such that for all `j ≥ J0`, `2 ^ j ≤ X n → Nat.floor (c3 * j) ≤ t n`.
2. `anchored_cesaro_lt_one_contradicts_survivor`:
   If `B j ≥ 1` for all `j ≥ J0`, then `liminf (∑_{j < J} B j / J) < 1` is impossible.
3. `band_bounded_multiplicity_two`:
   If `0 < X 0` and `(27 / 8 : ℝ) * X n ≤ X (n + 1)` for all `n`, then for any `T > 0`,
   at most `2` indices `n` satisfy `T ≤ X n < (81 / 16 : ℝ) * T`.
-/

namespace AnchoredBilateralClosure

private lemma orbit_le_three_halves_pow (X : ℕ → ℝ) (h : ℕ → ℕ)
    (hstep : ∀ n, X (n + 1) ≤ (3 / 2 : ℝ) ^ (h n) * X n) (n : ℕ) :
    X n ≤ (3 / 2 : ℝ) ^ (∑ i ∈ Finset.range n, h i) * X 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_add, mul_comm ((3 / 2 : ℝ) ^ _)]
    calc X (n + 1) ≤ (3 / 2 : ℝ) ^ (h n) * X n := hstep n
      _ ≤ (3 / 2 : ℝ) ^ (h n) * ((3 / 2 : ℝ) ^ (∑ i ∈ Finset.range n, h i) * X 0) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((3 / 2 : ℝ) ^ (h n) * (3 / 2 : ℝ) ^ (∑ i ∈ Finset.range n, h i)) * X 0 := by ring

/-- Concrete constant check: `17 / 10 < log 2 / log (3 / 2)` (since `3^17 < 2^27`). -/
theorem c3_17_10_lt : (17 / 10 : ℝ) < Real.log 2 / Real.log (3 / 2) := by
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog32]
  have hpow : (3 / 2 : ℝ) ^ 17 < (2 : ℝ) ^ 10 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- 1. Backward depth lower bound:
For `c3 < log 2 / log (3 / 2)`, there exists `J0 : ℕ` such that for all `j ≥ J0`
and all `n`, `2 ^ j ≤ X n → Nat.floor (c3 * j) ≤ ∑ i ∈ Finset.range n, h i`. -/
theorem backward_depth_lower_bound (X : ℕ → ℝ) (h : ℕ → ℕ)
    (hX0 : 0 < X 0)
    (hstep : ∀ n, X (n + 1) ≤ (3 / 2 : ℝ) ^ (h n) * X n)
    {c3 : ℝ} (hc3 : c3 < Real.log 2 / Real.log (3 / 2)) :
    ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j → ∀ n : ℕ, (2 : ℝ) ^ j ≤ X n →
      Nat.floor (c3 * (j : ℝ)) ≤ ∑ i ∈ Finset.range n, h i := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set gap := Real.log 2 / Real.log (3 / 2) - c3
  have hgap : 0 < gap := by linarith
  obtain ⟨J0, hJ0⟩ := exists_nat_ge (Real.log (X 0) / Real.log (3 / 2) / gap)
  refine ⟨J0, fun j hj n h2n => ?_⟩
  have hup := orbit_le_three_halves_pow X h hstep n
  have hcomb : (2 : ℝ) ^ j ≤ (3 / 2 : ℝ) ^ (∑ i ∈ Finset.range n, h i) * X 0 :=
    le_trans h2n hup
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hlog_le := Real.log_le_log h2pos hcomb
  have hpow_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ (∑ i ∈ Finset.range n, h i) := by positivity
  rw [Real.log_mul hpow_pos.ne' hX0.ne', Real.log_pow, Real.log_pow] at hlog_le
  have hJ0_mul : Real.log (X 0) / Real.log (3 / 2) ≤ gap * (J0 : ℝ) := by
    have := (div_le_iff₀ hgap).mp hJ0
    linarith
  have hj_real : (J0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hgap_j : Real.log (X 0) / Real.log (3 / 2) ≤ gap * (j : ℝ) :=
    le_trans hJ0_mul (mul_le_mul_of_nonneg_left hj_real hgap.le)
  have ht_ge : c3 * (j : ℝ) ≤ ((∑ i ∈ Finset.range n, h i : ℕ) : ℝ) := by
    have hdiv : ((j : ℝ) * Real.log 2 - Real.log (X 0)) / Real.log (3 / 2) ≤
        ((∑ i ∈ Finset.range n, h i : ℕ) : ℝ) := by
      rw [div_le_iff₀ hlog32]
      linarith
    have heq : ((j : ℝ) * Real.log 2 - Real.log (X 0)) / Real.log (3 / 2) =
        (Real.log 2 / Real.log (3 / 2)) * (j : ℝ) - Real.log (X 0) / Real.log (3 / 2) := by
      ring
    linarith
  by_cases hc0 : c3 * (j : ℝ) < 0
  · rw [Nat.floor_of_nonpos hc0.le]
    exact Nat.zero_le _
  · push Not at hc0
    exact Nat.cast_le.mp (le_trans (Nat.floor_le hc0) ht_ge)

/-- 2. Anchored Cesàro contradiction:
If `B j ≥ 1` for all `j ≥ J0`, then `(∑ j < J, B j) / J < 1 - δ` for arbitrarily
large `J` (`δ > 0`) is impossible (`False`). -/
theorem anchored_cesaro_lt_one_contradicts_survivor (B : ℕ → ℕ) (J0 : ℕ)
    (hB : ∀ j, J0 ≤ j → 1 ≤ B j)
    {δ : ℝ} (hδ : 0 < δ)
    (hces : ∀ K : ℕ, ∃ J : ℕ, K ≤ J ∧ 0 < J ∧
      (∑ j ∈ Finset.range J, (B j : ℝ)) / (J : ℝ) < 1 - δ) :
    False := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((J0 : ℝ) / δ + (J0 : ℝ))
  obtain ⟨J, hKJ, hJpos, hlt⟩ := hces K
  have hJ_ge_J0 : J0 ≤ J := by
    have hK_real : (J0 : ℝ) < (K : ℝ) := by
      have : 0 ≤ (J0 : ℝ) / δ := by positivity
      linarith
    have hKJ_real : (K : ℝ) ≤ (J : ℝ) := by exact_mod_cast hKJ
    exact_mod_cast (le_of_lt (lt_of_lt_of_le hK_real hKJ_real))
  have hsum_ge : (J : ℝ) - (J0 : ℝ) ≤ ∑ j ∈ Finset.range J, (B j : ℝ) := by
    have hsub : Finset.Ico J0 J ⊆ Finset.range J := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      exact Finset.mem_range.mpr hx.2
    have h1 : ∑ j ∈ Finset.Ico J0 J, (1 : ℝ) ≤ ∑ j ∈ Finset.Ico J0 J, (B j : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact_mod_cast hB j (Finset.mem_Ico.mp hj).1
    have h2 : ∑ j ∈ Finset.Ico J0 J, (B j : ℝ) ≤ ∑ j ∈ Finset.range J, (B j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hJ_ge_J0] at h1
    linarith
  have hJ_real_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJpos
  have hmul : ∑ j ∈ Finset.range J, (B j : ℝ) < (1 - δ) * (J : ℝ) :=
    (div_lt_iff₀ hJ_real_pos).mp hlt
  have hKJ_real : (K : ℝ) ≤ (J : ℝ) := by exact_mod_cast hKJ
  have hJ_gt : (J0 : ℝ) / δ < (J : ℝ) := by
    have : 0 ≤ (J0 : ℝ) := Nat.cast_nonneg J0
    linarith
  have hδJ : (J0 : ℝ) < δ * (J : ℝ) := by
    have := (div_lt_iff₀ hδ).mp hJ_gt
    linarith
  linarith

/-- 3. Bounded multiplicity 2 in every `[T, (81/16) * T)` band:
If `0 < X 0` and `(27 / 8 : ℝ) * X n ≤ X (n + 1)` for all `n`, then for any `T > 0`,
any finite set `S` of indices `n` with `T ≤ X n < (81 / 16 : ℝ) * T` has `S.card ≤ 2`. -/
theorem band_bounded_multiplicity_two (X : ℕ → ℝ) (hX0 : 0 < X 0)
    (hlow : ∀ n, (27 / 8 : ℝ) * X n ≤ X (n + 1))
    {T : ℝ} (hT : 0 < T)
    (S : Finset ℕ) (hS : ∀ n ∈ S, T ≤ X n ∧ X n < (81 / 16 : ℝ) * T) :
    S.card ≤ 2 := by
  have hX_pos : ∀ n, 0 < X n := by
    intro n
    induction n with
    | zero => exact hX0
    | succ n ih =>
      have := hlow n
      linarith
  have hX_mono : StrictMono X := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have := hlow n
    have := hX_pos n
    linarith
  by_contra hgt
  have hcard : 3 ≤ S.card := by omega
  obtain ⟨n1, hn1, S1, hS1_sub, hS1_card⟩ :
      ∃ n1 ∈ S, ∃ S1 ⊆ S, S1.card = S.card - 1 ∧ ∀ x ∈ S1, n1 < x := by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨S.min' hne, Finset.min'_mem S hne, S.erase (S.min' hne),
      Finset.erase_subset _ _, Finset.card_erase_of_mem (Finset.min'_mem S hne), ?_⟩
    intro x hx
    have hx_mem := (Finset.mem_erase.mp hx).2
    have hx_ne := (Finset.mem_erase.mp hx).1
    exact lt_of_le_of_ne (Finset.min'_le S x hx_mem) hx_ne.symm
  have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  let n2 := S1.min' hS1_ne
  let S2 := S1.erase n2
  have hS2_card : S2.card = S1.card - 1 := Finset.card_erase_of_mem (Finset.min'_mem S1 hS1_ne)
  have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
  let n3 := S2.min' hS2_ne
  have hn2_mem : n2 ∈ S := hS1_sub (Finset.min'_mem S1 hS1_ne)
  have hn3_mem : n3 ∈ S := hS1_sub (Finset.erase_subset _ _ (Finset.min'_mem S2 hS2_ne))
  have hn12 : n1 < n2 := hS1_card.2 n2 (Finset.min'_mem S1 hS1_ne)
  have hn23 : n2 < n3 := by
    have hmem := Finset.min'_mem S2 hS2_ne
    have hne := (Finset.mem_erase.mp hmem).1
    have hmem1 := (Finset.mem_erase.mp hmem).2
    exact lt_of_le_of_ne (Finset.min'_le S1 n3 hmem1) hne.symm
  have hn1_2_le_n3 : n1 + 2 ≤ n3 := by omega
  have hX_n1_2 : (27 / 8 : ℝ) ^ 2 * X n1 ≤ X (n1 + 2) := by
    have h1 := hlow n1
    have h2 := hlow (n1 + 1)
    nlinarith
  have hX_le_n3 : X (n1 + 2) ≤ X n3 := hX_mono.monotone hn1_2_le_n3
  have h1 := (hS n1 hn1).1
  have h3 := (hS n3 hn3_mem).2
  have h729 : (81 / 16 : ℝ) * T < (27 / 8 : ℝ) ^ 2 * T := by nlinarith
  nlinarith

end AnchoredBilateralClosure
