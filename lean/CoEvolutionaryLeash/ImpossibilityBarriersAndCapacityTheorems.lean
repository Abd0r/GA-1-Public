import Mathlib

/-!
# GA-1 Impossibility Barriers, Exact Ultrametric Capacity Algebra,
# Critical-Slope Stopping Time, & Multi-Step Carry-Cascade Identity (Module #64)

100% elementary, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4 formalization of
the four theorem families from Rounds 24, 28, 29, and 30:

1. **Section 1 — Factor-of-2 Parseval Square-Root Barrier (Round 24):**
   - `parseval_l2_lower_bound_on_support`: for any nonempty `S : Finset α` and `μ : α → ℝ`
     with `∑ x ∈ S, μ x = 1`, `1 ≤ (S.card : ℝ) * ∑ x ∈ S, (μ x) ^ 2`.
   - `parseval_square_root_strict_gap`: for `S.card ≥ 2`,
     `1 / (S.card : ℝ) < 1 / Real.sqrt (S.card : ℝ)`.

2. **Section 2 — 3-Line Unconditional Critical-Slope Stopping-Time Bound & Exact Bijection (Round 28):**
   - `IsZeroTritContinuation m d B ω`: backward zero-trit continuation predicate.
   - `zero_trit_continuation_critical_slope_bound`: `IsZeroTritContinuation m d B ω → 3 ^ d < 2 ^ (m + d)`.
   - `zero_trit_continuation_forward_orbit_bijection`: exact `↔` bijection between zero-trit
     continuations and forward `3/2`-orbits `2 * y (k + 1) = 3 * y k + ε k` (`y 0 ≥ 1`, `y d < 2 ^ m`).

3. **Section 3 — Exact Ultrametric Equilibrium-Potential Capacity Identity (Round 29):**
   - For any real `K ≥ 1`, with `V := K + Real.sqrt (K * (K + 1))` and
     `p := (K + 1) - Real.sqrt (K * (K + 1))`:
   - `ultrametric_equilibrium_weights_bounds`: `0 < p ∧ p < 1`.
   - `ultrametric_equilibrium_branch0_eq`: `p * (V + K) + (1 - p) * K = V`.
   - `ultrametric_equilibrium_branch1_eq`: `p * K + (1 - p) * (V + K + 1) = V`.
   - `ultrametric_capacity_quadratic`: `V ^ 2 - 2 * K * V - K = 0 ∧ 2 * K < V ∧ V < 2 * K + 1`.

4. **Section 4 — Exact Multi-Step Carry-Cascade Polynomial Telescoping Identity (Round 30):**
   - `A_sum`, `B_sum`, `A_tail`, `B_pref`.
   - `multistep_carry_cascade_polynomial_identity`: exact telescoping identity in `Polynomial ℤ`
     for all `d : ℕ`.
   - `multistep_carry_cascade_eval_two`: evaluation at `X = 2` recovering the exact scalar orbit equation.
   - `multistep_carry_cascade_eval_one`: evaluation at `X = 1` recovering exact multi-step
     popcount-carry conservation.
-/

namespace ImpossibilityBarriersAndCapacity

open scoped BigOperators

/-! ## Section 1: Factor-of-2 Parseval Square-Root Barrier (Round 24) -/

/-- Exact Cauchy-Schwarz `L²` lower bound on any nonempty finite support `S`:
if `∑ x ∈ S, μ x = 1`, then `1 ≤ |S| * ∑ x ∈ S, (μ x) ^ 2`.
Equivalently, `∑ x ∈ S, (μ x) ^ 2 ≥ |S|⁻¹`, capping uniform Fourier decay on a support of size
`|S| = 2^{s_K M}` at `|S|^{-1/2} = 2^{-(s_K / 2) M}`. -/
theorem parseval_l2_lower_bound_on_support {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (μ : α → ℝ) (hsum : ∑ x ∈ S, μ x = 1) :
    1 ≤ (S.card : ℝ) * ∑ x ∈ S, (μ x) ^ 2 := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast hS.card_pos
  have hnonneg : 0 ≤ ∑ x ∈ S, ((S.card : ℝ) * μ x - 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      ∑ x ∈ S, ((S.card : ℝ) * μ x - 1) ^ 2 =
        (S.card : ℝ) * ((S.card : ℝ) * (∑ x ∈ S, (μ x) ^ 2) - 1) := by
    have h1 :
        ∑ x ∈ S, ((S.card : ℝ) * μ x - 1) ^ 2 =
          ∑ x ∈ S, ((S.card : ℝ) ^ 2 * (μ x) ^ 2 - 2 * (S.card : ℝ) * μ x + 1) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, mul_one, hsum]
    ring
  rw [hexpand] at hnonneg
  have hsub : 0 ≤ (S.card : ℝ) * (∑ x ∈ S, (μ x) ^ 2) - 1 :=
    nonneg_of_mul_nonneg_right hnonneg hcard_pos
  linarith

/-- Strict factor-of-2 Parseval square-root gap: for any finite support `S` with `|S| ≥ 2`,
`1 / |S| < 1 / √|S|`, quantifying the strict gap `s_K / 2 < s_K`. -/
theorem parseval_square_root_strict_gap {α : Type*} (S : Finset α) (hS : 2 ≤ S.card) :
    1 / (S.card : ℝ) < 1 / Real.sqrt (S.card : ℝ) := by
  have hcard_gt_one : (1 : ℝ) < (S.card : ℝ) := by
    have : (1 : ℕ) < S.card := by omega
    exact_mod_cast this
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (S.card : ℝ) := Real.sqrt_pos.mpr hcard_pos
  have hsqrt_lt : Real.sqrt (S.card : ℝ) < (S.card : ℝ) := by
    rw [Real.sqrt_lt' hcard_pos]
    nlinarith
  exact one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt

/-! ## Section 2: Unconditional Critical-Slope Stopping-Time Bound & Exact Bijection (Round 28) -/

/-- Backward zero-trit continuation predicate for a sequence `B : ℕ → ℕ` and binary carry bits
`ω : ℕ → ℕ` over `[m, m + d]`. -/
def IsZeroTritContinuation (m d : ℕ) (B : ℕ → ℕ) (ω : ℕ → ℕ) : Prop :=
  (∀ j < d,
    ω (m + j) ≤ 1 ∧
      3 * B (m + j + 1) = 2 * B (m + j) - ω (m + j) ∧
      ω (m + j) ≤ 2 * B (m + j)) ∧
    1 ≤ B (m + d) ∧ B m < 2 ^ m

/-- Unconditional critical-slope stopping-time bound: any zero-trit continuation of length `d`
starting from `B m < 2 ^ m` satisfies `3 ^ d < 2 ^ (m + d)` (the exact integer form of
`d < (log 2 / log(3/2)) * m`). -/
theorem zero_trit_continuation_critical_slope_bound {m d : ℕ} {B ω : ℕ → ℕ}
    (h : IsZeroTritContinuation m d B ω) :
    3 ^ d < 2 ^ (m + d) := by
  rcases h with ⟨hstep, hBd, hBm⟩
  have hmono : ∀ k ≤ d, 3 ^ k * B (m + k) ≤ 2 ^ k * B m := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < d := by omega
      have hrec := (hstep k hk_lt).2.1
      have hle : 3 * B (m + k + 1) ≤ 2 * B (m + k) := by omega
      have ih' : 3 ^ k * B (m + k) ≤ 2 ^ k * B m := ih (by omega)
      calc
        3 ^ (k + 1) * B (m + (k + 1))
            = 3 ^ k * (3 * B (m + k + 1)) := by rw [← Nat.add_assoc]; ring
        _ ≤ 3 ^ k * (2 * B (m + k)) := Nat.mul_le_mul_left _ hle
        _ = 2 * (3 ^ k * B (m + k)) := by ring
        _ ≤ 2 * (2 ^ k * B m) := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ (k + 1) * B m := by ring
  have h1 : 3 ^ d ≤ 3 ^ d * B (m + d) := Nat.le_mul_of_pos_right (3 ^ d) (by omega)
  have h2 : 3 ^ d * B (m + d) ≤ 2 ^ d * B m := hmono d le_rfl
  have h3 : 2 ^ d * B m < 2 ^ d * 2 ^ m :=
    Nat.mul_lt_mul_of_pos_left hBm (pow_pos (by decide : 0 < 2) d)
  calc
    3 ^ d ≤ 3 ^ d * B (m + d) := h1
    _ ≤ 2 ^ d * B m := h2
    _ < 2 ^ d * 2 ^ m := h3
    _ = 2 ^ (m + d) := by rw [← pow_add, add_comm]

/-- Exact bijection between backward zero-trit continuations `(B, ω)` on `[m, m + d]` and
forward `3/2`-orbits `y k := B (m + d - k)` (`0 ≤ k ≤ d`) with binary inputs
`ε k := ω (m + d - 1 - k)` (`k < d`) satisfying `2 * y (k + 1) = 3 * y k + ε k`,
`ε k ≤ 1`, `1 ≤ y 0`, and `y d < 2 ^ m`. -/
theorem zero_trit_continuation_forward_orbit_bijection (m d : ℕ) (B ω : ℕ → ℕ) :
    IsZeroTritContinuation m d B ω ↔
      (∀ k < d,
        2 * B (m + d - (k + 1)) = 3 * B (m + d - k) + ω (m + d - 1 - k) ∧
          ω (m + d - 1 - k) ≤ 1) ∧
        1 ≤ B (m + d - 0) ∧ B (m + d - d) < 2 ^ m := by
  unfold IsZeroTritContinuation
  have hsub0 : m + d - 0 = m + d := Nat.sub_zero (m + d)
  have hsubd : m + d - d = m := Nat.add_sub_cancel m d
  rw [hsub0, hsubd]
  constructor
  · rintro ⟨hstep, hBd, hBm⟩
    refine ⟨?_, hBd, hBm⟩
    intro k hk
    have hj_lt : d - 1 - k < d := by omega
    have hidx1 : m + (d - 1 - k) = m + d - 1 - k := by omega
    have hidx2 : m + (d - 1 - k) + 1 = m + d - k := by omega
    have hidx3 : m + (d - 1 - k) = m + d - (k + 1) := by omega
    have hj := hstep (d - 1 - k) hj_lt
    rw [hidx2] at hj
    have hω_le : ω (m + d - 1 - k) ≤ 1 := by rw [← hidx1]; exact hj.1
    have hB_eq : 2 * B (m + d - (k + 1)) = 3 * B (m + d - k) + ω (m + d - 1 - k) := by
      have h1 := hj.2.1
      have h2 := hj.2.2
      rw [hidx1] at h1 h2
      rw [← hidx3, hidx1]
      omega
    exact ⟨hB_eq, hω_le⟩
  · rintro ⟨hfwd, hBd, hBm⟩
    refine ⟨?_, hBd, hBm⟩
    intro j hj
    have hk_lt : d - 1 - j < d := by omega
    have hidx1 : m + d - 1 - (d - 1 - j) = m + j := by omega
    have hidx2 : m + d - (d - 1 - j) = m + j + 1 := by omega
    have hidx3 : m + d - (d - 1 - j + 1) = m + j := by omega
    have hk := hfwd (d - 1 - j) hk_lt
    rw [hidx1, hidx2, hidx3] at hk
    refine ⟨hk.2, ?_, ?_⟩ <;> omega

/-! ## Section 3: Exact Ultrametric Equilibrium-Potential Capacity Identity (Round 29) -/

private lemma sqrt_K_mul_K_add_one_bounds {K : ℝ} (hK : 1 ≤ K) :
    K < Real.sqrt (K * (K + 1)) ∧ Real.sqrt (K * (K + 1)) < K + 1 := by
  have hK_nonneg : 0 ≤ K := by linarith
  have hK1_pos : 0 < K + 1 := by linarith
  constructor
  · rw [Real.lt_sqrt hK_nonneg]
    nlinarith
  · rw [Real.sqrt_lt' hK1_pos]
    nlinarith

/-- For every real `K ≥ 1`, the equilibrium weight `p = (K + 1) - √(K (K + 1))` lies strictly
in `(0, 1)`. -/
theorem ultrametric_equilibrium_weights_bounds {K : ℝ} (hK : 1 ≤ K) :
    let p := (K + 1) - Real.sqrt (K * (K + 1))
    0 < p ∧ p < 1 := by
  dsimp only
  have ⟨h1, h2⟩ := sqrt_K_mul_K_add_one_bounds hK
  constructor <;> linarith

/-- Branch-0 equilibrium identity: `p * (V + K) + (1 - p) * K = V`. -/
theorem ultrametric_equilibrium_branch0_eq {K : ℝ} (hK : 1 ≤ K) :
    let V := K + Real.sqrt (K * (K + 1))
    let p := (K + 1) - Real.sqrt (K * (K + 1))
    p * (V + K) + (1 - p) * K = V := by
  dsimp only
  have hprod : 0 ≤ K * (K + 1) := by nlinarith
  have hs2 : Real.sqrt (K * (K + 1)) ^ 2 = K * (K + 1) := Real.sq_sqrt hprod
  linear_combination -hs2

/-- Branch-1 equilibrium identity: `p * K + (1 - p) * (V + K + 1) = V`. -/
theorem ultrametric_equilibrium_branch1_eq {K : ℝ} (hK : 1 ≤ K) :
    let V := K + Real.sqrt (K * (K + 1))
    let p := (K + 1) - Real.sqrt (K * (K + 1))
    p * K + (1 - p) * (V + K + 1) = V := by
  dsimp only
  have hprod : 0 ≤ K * (K + 1) := by nlinarith
  have hs2 : Real.sqrt (K * (K + 1)) ^ 2 = K * (K + 1) := Real.sq_sqrt hprod
  linear_combination hs2

/-- Exact quadratic equation and sharp unit-interval confinement for the ultrametric capacity
potential `V = K + √(K (K + 1))`: `V ^ 2 - 2 * K * V - K = 0` and `2 * K < V < 2 * K + 1`. -/
theorem ultrametric_capacity_quadratic {K : ℝ} (hK : 1 ≤ K) :
    let V := K + Real.sqrt (K * (K + 1))
    V ^ 2 - 2 * K * V - K = 0 ∧ 2 * K < V ∧ V < 2 * K + 1 := by
  dsimp only
  have hprod : 0 ≤ K * (K + 1) := by nlinarith
  have hs2 : Real.sqrt (K * (K + 1)) ^ 2 = K * (K + 1) := Real.sq_sqrt hprod
  have ⟨h1, h2⟩ := sqrt_K_mul_K_add_one_bounds hK
  refine ⟨?_, by linarith, by linarith⟩
  linear_combination hs2

/-! ## Section 4: Exact Multi-Step Carry-Cascade Polynomial Telescoping Identity (Round 30) -/

/-- Prefix sum of the `a`-exponents over `[0, d)`. -/
def A_sum (a : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range d, a j

/-- Prefix sum of the shifted `b`-exponents `b (j + 1)` over `[0, d)`. -/
def B_sum (b : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range d, b (j + 1)

/-- Tail sum of the `a`-exponents over `[n + 1, d)`. -/
def A_tail (a : ℕ → ℕ) (n d : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico (n + 1) d, a j

/-- Prefix sum of the shifted `b`-exponents `b (j + 1)` over `[0, n)`. -/
def B_pref (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, b (j + 1)

private lemma A_tail_succ_of_lt (a : ℕ → ℕ) {n d : ℕ} (h : n < d) :
    A_tail a n (d + 1) = A_tail a n d + a d := by
  unfold A_tail
  rw [Finset.sum_Ico_succ_top (by omega : n + 1 ≤ d)]

private lemma A_tail_self_succ (a : ℕ → ℕ) (d : ℕ) :
    A_tail a d (d + 1) = 0 := by
  unfold A_tail
  simp

/-- Exact multi-step carry-cascade polynomial telescoping identity in `Polynomial ℤ`:
iterating the single-step carry-cascade identity
`(1 + X) ^ (a n) * v n + 1 = X ^ (b (n + 1)) * v (n + 1) + (2 - X) * c n`
for `d` steps yields the exact closed-form telescoping relation for all `d : ℕ`. -/
theorem multistep_carry_cascade_polynomial_identity
    (a b : ℕ → ℕ) (v c : ℕ → Polynomial ℤ)
    (hstep : ∀ n,
      (1 + Polynomial.X) ^ (a n) * v n + 1 =
        Polynomial.X ^ (b (n + 1)) * v (n + 1) + (2 - Polynomial.X) * c n)
    (d : ℕ) :
    (1 + Polynomial.X) ^ (A_sum a d) * v 0 +
        ∑ n ∈ Finset.range d,
          Polynomial.X ^ (B_pref b n) * (1 + Polynomial.X) ^ (A_tail a n d) =
      Polynomial.X ^ (B_sum b d) * v d +
        (2 - Polynomial.X) *
          ∑ n ∈ Finset.range d,
            Polynomial.X ^ (B_pref b n) * (1 + Polynomial.X) ^ (A_tail a n d) * c n := by
  induction d with
  | zero =>
    simp [A_sum, B_sum]
  | succ d ih =>
    have hA_succ : A_sum a (d + 1) = A_sum a d + a d := by
      unfold A_sum
      rw [Finset.sum_range_succ]
    have hB_succ : B_sum b (d + 1) = B_sum b d + b (d + 1) := by
      unfold B_sum
      rw [Finset.sum_range_succ]
    have hB_pref_eq : B_pref b d = B_sum b d := rfl
    have hsum1 :
        ∑ n ∈ Finset.range (d + 1),
            (Polynomial.X : Polynomial ℤ) ^ (B_pref b n) *
              (1 + (Polynomial.X : Polynomial ℤ)) ^ (A_tail a n (d + 1)) =
          (1 + (Polynomial.X : Polynomial ℤ)) ^ (a d) *
              (∑ n ∈ Finset.range d,
                (Polynomial.X : Polynomial ℤ) ^ (B_pref b n) *
                  (1 + (Polynomial.X : Polynomial ℤ)) ^ (A_tail a n d)) +
            (Polynomial.X : Polynomial ℤ) ^ (B_sum b d) := by
      rw [Finset.sum_range_succ, A_tail_self_succ, pow_zero, mul_one, hB_pref_eq, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [A_tail_succ_of_lt a (Finset.mem_range.mp hn), pow_add]
      ring
    have hsum2 :
        ∑ n ∈ Finset.range (d + 1),
            Polynomial.X ^ (B_pref b n) * (1 + Polynomial.X) ^ (A_tail a n (d + 1)) * c n =
          (1 + Polynomial.X) ^ (a d) *
              (∑ n ∈ Finset.range d,
                Polynomial.X ^ (B_pref b n) * (1 + Polynomial.X) ^ (A_tail a n d) * c n) +
            Polynomial.X ^ (B_sum b d) * c d := by
      rw [Finset.sum_range_succ, A_tail_self_succ, pow_zero, mul_one, hB_pref_eq, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [A_tail_succ_of_lt a (Finset.mem_range.mp hn), pow_add]
      ring
    rw [hA_succ, hB_succ, hsum1, hsum2, pow_add, pow_add]
    have hstep_d := hstep d
    calc
      (1 + Polynomial.X) ^ A_sum a d * (1 + Polynomial.X) ^ a d * v 0 +
          ((1 + Polynomial.X) ^ a d *
              (∑ n ∈ Finset.range d,
                Polynomial.X ^ B_pref b n * (1 + Polynomial.X) ^ A_tail a n d) +
            Polynomial.X ^ B_sum b d)
          = (1 + Polynomial.X) ^ a d *
              ((1 + Polynomial.X) ^ A_sum a d * v 0 +
                ∑ n ∈ Finset.range d,
                  Polynomial.X ^ B_pref b n * (1 + Polynomial.X) ^ A_tail a n d) +
            Polynomial.X ^ B_sum b d := by ring
      _ = (1 + Polynomial.X) ^ a d *
              (Polynomial.X ^ B_sum b d * v d +
                (2 - Polynomial.X) *
                  ∑ n ∈ Finset.range d,
                    Polynomial.X ^ B_pref b n * (1 + Polynomial.X) ^ A_tail a n d * c n) +
            Polynomial.X ^ B_sum b d := by rw [ih]
      _ = Polynomial.X ^ B_sum b d * ((1 + Polynomial.X) ^ a d * v d + 1) +
            (2 - Polynomial.X) *
              ((1 + Polynomial.X) ^ a d *
                ∑ n ∈ Finset.range d,
                  Polynomial.X ^ B_pref b n * (1 + Polynomial.X) ^ A_tail a n d * c n) := by ring
      _ = Polynomial.X ^ B_sum b d *
              (Polynomial.X ^ b (d + 1) * v (d + 1) + (2 - Polynomial.X) * c d) +
            (2 - Polynomial.X) *
              ((1 + Polynomial.X) ^ a d *
                ∑ n ∈ Finset.range d,
                  Polynomial.X ^ B_pref b n * (1 + Polynomial.X) ^ A_tail a n d * c n) := by
          rw [hstep_d]
      _ = Polynomial.X ^ B_sum b d * Polynomial.X ^ b (d + 1) * v (d + 1) +
            (2 - Polynomial.X) *
              ((1 + Polynomial.X) ^ a d *
                  (∑ n ∈ Finset.range d,
                    Polynomial.X ^ B_pref b n * (1 + Polynomial.X) ^ A_tail a n d * c n) +
                Polynomial.X ^ B_sum b d * c d) := by ring

/-- Evaluation of the multi-step carry-cascade polynomial identity at `X = 2`:
the carry term `(2 - X) * (...)` vanishes identically, recovering the exact scalar orbit
equation `3 ^ (A_sum a d) * (v 0).eval 2 + ∑ 2 ^ (B_pref b n) * 3 ^ (A_tail a n d) =
2 ^ (B_sum b d) * (v d).eval 2`. -/
theorem multistep_carry_cascade_eval_two
    (a b : ℕ → ℕ) (v c : ℕ → Polynomial ℤ)
    (hstep : ∀ n,
      (1 + Polynomial.X) ^ (a n) * v n + 1 =
        Polynomial.X ^ (b (n + 1)) * v (n + 1) + (2 - Polynomial.X) * c n)
    (d : ℕ) :
    (3 : ℤ) ^ (A_sum a d) * (v 0).eval 2 +
        ∑ n ∈ Finset.range d,
          (2 : ℤ) ^ (B_pref b n) * (3 : ℤ) ^ (A_tail a n d) =
      (2 : ℤ) ^ (B_sum b d) * (v d).eval 2 := by
  have hid := congrArg (Polynomial.evalRingHom (2 : ℤ))
    (multistep_carry_cascade_polynomial_identity a b v c hstep d)
  simp only [map_add, map_mul, map_pow, map_sub, map_sum, map_one, map_ofNat,
    Polynomial.coe_evalRingHom, Polynomial.eval_X] at hid
  norm_num at hid
  exact hid

/-- Evaluation of the multi-step carry-cascade polynomial identity at `X = 1`:
exact multi-step popcount-carry conservation
`2 ^ (A_sum a d) * (v 0).eval 1 + ∑ 2 ^ (A_tail a n d) =
(v d).eval 1 + ∑ 2 ^ (A_tail a n d) * (c n).eval 1`. -/
theorem multistep_carry_cascade_eval_one
    (a b : ℕ → ℕ) (v c : ℕ → Polynomial ℤ)
    (hstep : ∀ n,
      (1 + Polynomial.X) ^ (a n) * v n + 1 =
        Polynomial.X ^ (b (n + 1)) * v (n + 1) + (2 - Polynomial.X) * c n)
    (d : ℕ) :
    (2 : ℤ) ^ (A_sum a d) * (v 0).eval 1 +
        ∑ n ∈ Finset.range d, (2 : ℤ) ^ (A_tail a n d) =
      (v d).eval 1 +
        ∑ n ∈ Finset.range d, (2 : ℤ) ^ (A_tail a n d) * (c n).eval 1 := by
  have hid := congrArg (Polynomial.evalRingHom (1 : ℤ))
    (multistep_carry_cascade_polynomial_identity a b v c hstep d)
  simp only [map_add, map_mul, map_pow, map_sub, map_sum, map_one, map_ofNat,
    Polynomial.coe_evalRingHom, Polynomial.eval_X] at hid
  norm_num at hid
  exact hid

end ImpossibilityBarriersAndCapacity
