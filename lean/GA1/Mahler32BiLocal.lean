import GA1.AdelicSubspace
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# GA1.Mahler32BiLocal — Base-3/2 Root Equivalence, Bi-Local Cantor Reduction,
  Eventually-Periodic Kill, and Integer / v₂(u) ≥ k Exclusion (GA-1 v4.0)

Formalizes Lemmas 3.1 and 3.2 (with the repaired exponent condition v₂(u) ≥ k in Lemma 3.2(3)):
- Exact passage from `{ξ (3/2)^n} ∈ [0, 1/2)` to `2 g_{n+1} = 3 g_n + δ_n` (`δ_n = g_n % 2`).
- Exact real tail representation `r_n = (1/3) ∑' j, δ_{n+j} (2/3)^j` and infinitely many shocks.
- Index shift to positive seed `g_0 ≥ 1`.
- Sign-convention bijection `M_n = g_n + 1, δ̄_n = 1 - δ_n` between `2 g_{n+1} = 3 g_n + δ_n`
  and `2 M_{n+1} + δ̄_n = 3 M_n`.
- Bi-local unrolling and 2-adic Cantor reduction `g_0 + (1/3) ∑' j, δ_j (2/3)^j = 0` in `ℚ_[2]`.
- Unconditional eventually-periodic kill (via `ℚ ↪ ℝ` and `ℚ ↪ ℚ_[2]`).
- Unconditional exclusion of all `ξ = u / 3^k` with `u ≥ 1` and `2^k ∣ u` (in particular all `ξ ∈ ℤ_{>0}`).
-/

namespace GA1.Mahler32BiLocal

open Finset BigOperators

/-- A positive real `ξ` is a Mahler `Z`-number if `{ξ (3/2)^n} < 1/2` for all `n : ℕ`. -/
def IsMahlerZ (ξ : ℝ) : Prop :=
  0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2

/-- Integer floor orbit `g_n = ⌊ξ (3/2)^n⌋₊`. -/
noncomputable def gOrbit (ξ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (ξ * (3 / 2 : ℝ) ^ n)

/-- Fractional-part orbit `r_n = {ξ (3/2)^n}`. -/
noncomputable def rOrbit (ξ : ℝ) (n : ℕ) : ℝ :=
  Int.fract (ξ * (3 / 2 : ℝ) ^ n)

/-- Parity digit `δ_n = g_n % 2`. -/
noncomputable def dOrbit (ξ : ℝ) (n : ℕ) : ℕ :=
  gOrbit ξ n % 2

lemma gOrbit_add_rOrbit {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    (gOrbit ξ n : ℝ) + rOrbit ξ n = ξ * (3 / 2 : ℝ) ^ n := by
  have hnn : 0 ≤ ξ * (3 / 2 : ℝ) ^ n := by positivity
  simp only [gOrbit, rOrbit, Int.fract]
  have hfloor : (⌊ξ * (3 / 2 : ℝ) ^ n⌋ : ℝ) = (Nat.floor (ξ * (3 / 2 : ℝ) ^ n) : ℝ) := by
    have : ⌊ξ * (3 / 2 : ℝ) ^ n⌋ = (Nat.floor (ξ * (3 / 2 : ℝ) ^ n) : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast Nat.floor_le hnn, by exact_mod_cast Nat.lt_floor_add_one _⟩
    rw [this]; push_cast; rfl
  linarith

/-- **Lemma 3.1(1) (Exact Passage to Base-3/2 Recurrence):**
If `ξ` is a Mahler `Z`-number, then `2 g_{n+1} = 3 g_n + δ_n` with `δ_n = g_n % 2 ≤ 1`. -/
theorem mahler32_step_of_frac {ξ : ℝ} (hZ : IsMahlerZ ξ) (n : ℕ) :
    2 * gOrbit ξ (n + 1) = 3 * gOrbit ξ n + dOrbit ξ n ∧ dOrbit ξ n ≤ 1 := by
  have h1 := gOrbit_add_rOrbit hZ.1 n
  have h2 := gOrbit_add_rOrbit hZ.1 (n + 1)
  have hr1_nn : 0 ≤ rOrbit ξ n := Int.fract_nonneg _
  have hr2_nn : 0 ≤ rOrbit ξ (n + 1) := Int.fract_nonneg _
  have hr1_lt : rOrbit ξ n < 1 / 2 := hZ.2 n
  have hr2_lt : rOrbit ξ (n + 1) < 1 / 2 := hZ.2 (n + 1)
  have hrel : (2 * (gOrbit ξ (n + 1) : ℝ) - 3 * (gOrbit ξ n : ℝ)) =
      3 * rOrbit ξ n - 2 * rOrbit ξ (n + 1) := by
    have hpow : ξ * (3 / 2 : ℝ) ^ (n + 1) = (3 / 2 : ℝ) * (ξ * (3 / 2 : ℝ) ^ n) := by ring
    linarith
  have hgt : (-1 : ℝ) < (2 * (gOrbit ξ (n + 1) : ℤ) - 3 * (gOrbit ξ n : ℤ) : ℤ) := by
    push_cast; linarith
  have hlt : ((2 * (gOrbit ξ (n + 1) : ℤ) - 3 * (gOrbit ξ n : ℤ) : ℤ) : ℝ) < 3 / 2 := by
    push_cast; linarith
  have hgt_int : (-1 : ℤ) < 2 * (gOrbit ξ (n + 1) : ℤ) - 3 * (gOrbit ξ n : ℤ) := by
    exact_mod_cast hgt
  have hlt_int : 2 * (gOrbit ξ (n + 1) : ℤ) - 3 * (gOrbit ξ n : ℤ) < 2 := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ≤ ((2 * (gOrbit ξ (n + 1) : ℤ) - 3 * (gOrbit ξ n : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h
    linarith
  have hcases : 2 * (gOrbit ξ (n + 1) : ℤ) - 3 * (gOrbit ξ n : ℤ) = 0 ∨
      2 * (gOrbit ξ (n + 1) : ℤ) - 3 * (gOrbit ξ n : ℤ) = 1 := by omega
  have hd_le : dOrbit ξ n ≤ 1 := by
    unfold dOrbit; omega
  refine ⟨?_, hd_le⟩
  unfold dOrbit
  omega

/-- **Lemma 3.1(2a) (Exact Real-Tail Partial Sum):** -/
theorem mahler32_real_tail_partial {ξ : ℝ} (hZ : IsMahlerZ ξ) (n L : ℕ) :
    rOrbit ξ n = (1 / 3 : ℝ) * (∑ j ∈ range L, (dOrbit ξ (n + j) : ℝ) * (2 / 3 : ℝ) ^ j) +
      (2 / 3 : ℝ) ^ L * rOrbit ξ (n + L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [ih, Finset.sum_range_succ, mul_add]
    have hstep := (mahler32_step_of_frac hZ (n + L)).1
    have h1 := gOrbit_add_rOrbit hZ.1 (n + L)
    have h2 := gOrbit_add_rOrbit hZ.1 (n + L + 1)
    have hrec : 3 * rOrbit ξ (n + L) - 2 * rOrbit ξ (n + L + 1) = (dOrbit ξ (n + L) : ℝ) := by
      have hpow : ξ * (3 / 2 : ℝ) ^ (n + L + 1) = (3 / 2 : ℝ) * (ξ * (3 / 2 : ℝ) ^ (n + L)) := by
        ring
      have hstep_r : (2 : ℝ) * (gOrbit ξ (n + L + 1) : ℝ) =
          3 * (gOrbit ξ (n + L) : ℝ) + (dOrbit ξ (n + L) : ℝ) := by exact_mod_cast hstep
      linarith
    have hr_step : rOrbit ξ (n + L) =
        (1 / 3 : ℝ) * (dOrbit ξ (n + L) : ℝ) + (2 / 3 : ℝ) * rOrbit ξ (n + L + 1) := by linarith
    have hidx : n + (L + 1) = n + L + 1 := by omega
    rw [hidx, hr_step]
    ring

/-- **Lemma 3.1(2b) (Exact Infinite Real-Tail Representation):** -/
theorem mahler32_real_tail {ξ : ℝ} (hZ : IsMahlerZ ξ) (n : ℕ) :
    HasSum (fun j : ℕ => (1 / 3 : ℝ) * ((dOrbit ξ (n + j) : ℝ) * (2 / 3 : ℝ) ^ j))
      (rOrbit ξ n) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have h_eq : (fun L : ℕ => ∑ j ∈ range L, (1 / 3 : ℝ) * ((dOrbit ξ (n + j) : ℝ) * (2 / 3 : ℝ) ^ j)) =
        (fun L : ℕ => rOrbit ξ n - (2 / 3 : ℝ) ^ L * rOrbit ξ (n + L)) := by
      ext L
      have h := mahler32_real_tail_partial hZ n L
      rw [Finset.mul_sum] at h
      linarith
    rw [h_eq]
    have hzero : Filter.Tendsto (fun L : ℕ => (2 / 3 : ℝ) ^ L * rOrbit ξ (n + L))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun L => mul_nonneg (by positivity) (Int.fract_nonneg _))
        (fun L => ?_) (by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
            (by norm_num : (2 / 3 : ℝ) < 1)).mul_const (1 / 2 : ℝ))
      have hlt : rOrbit ξ (n + L) ≤ 1 / 2 := le_of_lt (hZ.2 (n + L))
      calc (2 / 3 : ℝ) ^ L * rOrbit ξ (n + L)
          ≤ (2 / 3 : ℝ) ^ L * (1 / 2) := mul_le_mul_of_nonneg_left hlt (by positivity)
        _ = (2 / 3 : ℝ) ^ L * 2⁻¹ := by ring
    simpa using tendsto_const_nhds.sub hzero
  · intro j
    positivity

/-- **Lemma 3.1(3) (Index Shift to Positive Seed `g_0 ≥ 1`):** -/
theorem mahler32_shift_pos_seed {ξ : ℝ} (hZ : IsMahlerZ ξ) :
    ∃ n0 : ℕ, IsMahlerZ (ξ * (3 / 2 : ℝ) ^ n0) ∧ 1 ≤ gOrbit (ξ * (3 / 2 : ℝ) ^ n0) 0 := by
  have hgt : (1 : ℝ) < 3 / 2 := by norm_num
  have htend : Filter.Tendsto (fun n : ℕ => ξ * (3 / 2 : ℝ) ^ n) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hZ.1 (tendsto_pow_atTop_atTop_of_one_lt hgt)
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_ge_atTop 1))
  refine ⟨n0, ⟨mul_pos hZ.1 (by positivity), fun n => ?_⟩, ?_⟩
  · have : ξ * (3 / 2 : ℝ) ^ n0 * (3 / 2 : ℝ) ^ n = ξ * (3 / 2 : ℝ) ^ (n0 + n) := by
      rw [mul_assoc, ← pow_add]
    rw [this]
    exact hZ.2 (n0 + n)
  · simp only [gOrbit, pow_zero, mul_one]
    exact Nat.le_floor (hn0 n0 le_rfl)

/-- **Lemma 3.1(4) (Exact Sign-Convention Bijection):**
Connects Law 56B's `2 g_{n+1} = 3 g_n + δ_n` with Theorem 0B / Law 53A / Law 55A's
`2 M_{n+1} + δ̄_n = 3 M_n` via `M_n = g_n + 1`, `δ̄_n = 1 - δ_n`. -/
theorem mahler32_sign_bijection {g δ : ℕ → ℕ} (hδ : ∀ n, δ n ≤ 1) :
    (∀ n, 2 * g (n + 1) = 3 * g n + δ n) ↔
      (∀ n, 2 * (g (n + 1) + 1) + (1 - δ n) = 3 * (g n + 1)) := by
  constructor
  · intro h n
    have hn := h n
    have hd := hδ n
    omega
  · intro h n
    have hn := h n
    have hd := hδ n
    omega

/-- **Lemma 3.2(1a) (Exact Unrolling Identity):** -/
theorem mahler32_unroll_exact {g δ : ℕ → ℕ}
    (hstep : ∀ n, 2 * g (n + 1) = 3 * g n + δ n) (T : ℕ) :
    2 ^ T * g T = 3 ^ T * g 0 + ∑ j ∈ range T, 2 ^ j * 3 ^ (T - 1 - j) * δ j := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hstepT := hstep T
    have hmul : 2 ^ (T + 1) * g (T + 1) = 2 ^ T * (2 * g (T + 1)) := by ring
    rw [hmul, hstepT, mul_add]
    have h1 : 2 ^ T * (3 * g T) = 3 * (2 ^ T * g T) := by ring
    rw [h1, ih, mul_add, Finset.mul_sum]
    have hsum : ∑ x ∈ range T, 3 * (2 ^ x * 3 ^ (T - 1 - x) * δ x) =
        ∑ x ∈ range T, 2 ^ x * 3 ^ (T - x) * δ x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxlt : x < T := Finset.mem_range.mp hx
      have hpow : 3 * 3 ^ (T - 1 - x) = 3 ^ (T - x) := by
        rw [← pow_succ']; congr 1; omega
      calc 3 * (2 ^ x * 3 ^ (T - 1 - x) * δ x)
          = 2 ^ x * (3 * 3 ^ (T - 1 - x)) * δ x := by ring
        _ = 2 ^ x * 3 ^ (T - x) * δ x := by rw [hpow]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [hsum]
    ring

/-- **Lemma 3.2(1b) (Rational Partial-Sum Identity):** -/
theorem mahler32_rat_partial_sum {g δ : ℕ → ℕ}
    (hstep : ∀ n, 2 * g (n + 1) = 3 * g n + δ n) (T : ℕ) :
    (2 / 3 : ℚ) ^ T * (g T : ℚ) =
      (g 0 : ℚ) + (1 / 3 : ℚ) * ∑ j ∈ range T, (δ j : ℚ) * (2 / 3 : ℚ) ^ j := by
  have h := mahler32_unroll_exact hstep T
  have hq : ((2 ^ T * g T : ℕ) : ℚ) =
      ((3 ^ T * g 0 + ∑ j ∈ range T, 2 ^ j * 3 ^ (T - 1 - j) * δ j : ℕ) : ℚ) := by
    exact_mod_cast h
  have h3pos : (3 : ℚ) ^ T ≠ 0 := by positivity
  apply mul_left_cancel₀ h3pos
  calc (3 : ℚ) ^ T * ((2 / 3 : ℚ) ^ T * (g T : ℚ))
      = (2 : ℚ) ^ T * (g T : ℚ) := by
        rw [div_pow]; field_simp
    _ = (3 : ℚ) ^ T * (g 0 : ℚ) +
        ∑ j ∈ range T, (2 : ℚ) ^ j * (3 : ℚ) ^ (T - 1 - j) * (δ j : ℚ) := by
        push_cast at hq; exact hq
    _ = (3 : ℚ) ^ T * ((g 0 : ℚ) + (1 / 3 : ℚ) * ∑ j ∈ range T, (δ j : ℚ) * (2 / 3 : ℚ) ^ j) := by
        rw [mul_add, ← mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < T := Finset.mem_range.mp hj
        have hpow : (3 : ℚ) ^ T = (3 : ℚ) ^ (T - 1 - j) * (3 : ℚ) ^ j * 3 := by
          have : T = (T - 1 - j) + j + 1 := by omega
          conv_lhs => rw [this, pow_add, pow_add, pow_one]
        rw [div_pow, hpow]
        field_simp

/-- **Lemma 3.2(1c) (2-Adic Cantor Convergence):**
In `ℚ_[2]`, `g 0 + (1/3) ∑' j, δ j * (2/3)^j = 0`. -/
theorem mahler32_padic_cantor {g δ : ℕ → ℕ}
    (hstep : ∀ n, 2 * g (n + 1) = 3 * g n + δ n) :
    HasSum (fun j : ℕ => (1 / 3 : ℚ_[2]) * ((δ j : ℚ_[2]) * (2 / 3 : ℚ_[2]) ^ j))
      (-(g 0 : ℚ_[2])) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have h_eq : (fun T : ℕ => ∑ j ∈ range T,
        (1 / 3 : ℚ_[2]) * ((δ j : ℚ_[2]) * (2 / 3 : ℚ_[2]) ^ j)) =
        (fun T : ℕ => (2 / 3 : ℚ_[2]) ^ T * (g T : ℚ_[2]) - (g 0 : ℚ_[2])) := by
      ext T
      have hq := mahler32_rat_partial_sum hstep T
      have h2 : ((2 / 3 : ℚ) ^ T * (g T : ℚ) : ℚ_[2]) =
          (((g 0 : ℚ) + (1 / 3 : ℚ) * ∑ j ∈ range T, (δ j : ℚ) * (2 / 3 : ℚ) ^ j : ℚ) : ℚ_[2]) :=
        congrArg (Rat.cast : ℚ → ℚ_[2]) hq
      push_cast at h2
      rw [← Finset.mul_sum]
      linear_combination -h2
    rw [h_eq]
    have hzero : Filter.Tendsto (fun T : ℕ => (2 / 3 : ℚ_[2]) ^ T * (g T : ℚ_[2]))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun T => norm_nonneg _) (fun T => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      rw [norm_mul, norm_pow, norm_div]
      have h2norm : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
        rw [GA1.AdelicSubspace.norm_two_padic2]; norm_num
      have h3norm : ‖(3 : ℚ_[2])‖ = 1 := GA1.AdelicSubspace.norm_three_padic2
      have hgnorm : ‖(g T : ℚ_[2])‖ ≤ 1 := GA1.AdelicSubspace.norm_natCast_le_one 2 (g T)
      rw [h2norm, h3norm, div_one]
      calc (1 / 2 : ℝ) ^ T * ‖(g T : ℚ_[2])‖
          ≤ (1 / 2 : ℝ) ^ T * 1 := mul_le_mul_of_nonneg_left hgnorm (by positivity)
        _ = (1 / 2 : ℝ) ^ T := mul_one _
    simpa using hzero.sub tendsto_const_nhds
  · -- Summability of norms in ℚ_[2]
    have hbound : ∀ j : ℕ, ‖(1 / 3 : ℚ_[2]) * ((δ j : ℚ_[2]) * (2 / 3 : ℚ_[2]) ^ j)‖ ≤
        (1 / 2 : ℝ) ^ j := by
      intro j
      rw [norm_mul, norm_mul, norm_div, norm_one, norm_pow, norm_div]
      have h2norm : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
        rw [GA1.AdelicSubspace.norm_two_padic2]; norm_num
      have h3norm : ‖(3 : ℚ_[2])‖ = 1 := GA1.AdelicSubspace.norm_three_padic2
      have hdnorm : ‖(δ j : ℚ_[2])‖ ≤ 1 := GA1.AdelicSubspace.norm_natCast_le_one 2 (δ j)
      rw [h2norm, h3norm, div_one, div_one, one_mul]
      calc ‖(δ j : ℚ_[2])‖ * (1 / 2 : ℝ) ^ j
          ≤ 1 * (1 / 2 : ℝ) ^ j := mul_le_mul_of_nonneg_right hdnorm (by positivity)
        _ = (1 / 2 : ℝ) ^ j := one_mul _
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- **Lemma 3.2(2) (Unconditional Eventually-Periodic Kill for Mahler-3/2):**
If `g 0 ≥ 1`, `2 g_{n+1} = 3 g_n + δ_n`, and `δ` is eventually periodic (`δ (n + p) = δ n`
for `n ≥ N`, `p ≥ 1`), then the real tail `r_0` cannot lie in `[0, 1/2)` — in fact `g_0`
cannot equal the rational geometric sum. -/
theorem mahler32_eventually_periodic_kill {ξ : ℝ} (hZ : IsMahlerZ ξ)
    (hg0 : 1 ≤ gOrbit ξ 0) {N p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ n ≥ N, dOrbit ξ (n + p) = dOrbit ξ n) : False := by
  have hstep : ∀ n, 2 * gOrbit ξ (n + 1) = 3 * gOrbit ξ n + dOrbit ξ n :=
    fun n => (mahler32_step_of_frac hZ n).1
  -- Evaluate the geometric series in ℚ
  let A : ℚ := (1 / 3 : ℚ) * ∑ j ∈ range N, (dOrbit ξ j : ℚ) * (2 / 3 : ℚ) ^ j
  let B : ℚ := (1 / 3 : ℚ) * ∑ j ∈ range p, (dOrbit ξ (N + j) : ℚ) * (2 / 3 : ℚ) ^ j
  let q : ℚ := A + (2 / 3 : ℚ) ^ N * B / (1 - (2 / 3 : ℚ) ^ p)
  have hden_ne : (1 : ℚ) - (2 / 3 : ℚ) ^ p ≠ 0 := by
    have hlt : (2 / 3 : ℚ) ^ p < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have hd_eq : ∀ k j, dOrbit ξ (N + k * p + j) = dOrbit ξ (N + j) := by
    intro k j
    induction k with
    | zero => simp
    | succ k' ihk =>
      have : N + (k' + 1) * p + j = (N + k' * p + j) + p := by ring
      rw [this, hper _ (by omega), ihk]
  -- Step 1: Show that for every k, the partial sum at N + k * p in ℚ is
  -- A + (2/3)^N * B * (1 - (2/3)^(k*p)) / (1 - (2/3)^p).
  have hblock : ∀ k : ℕ,
      (1 / 3 : ℚ) * ∑ j ∈ range (N + k * p), (dOrbit ξ j : ℚ) * (2 / 3 : ℚ) ^ j =
        A + (2 / 3 : ℚ) ^ N * B * (1 - (2 / 3 : ℚ) ^ (k * p)) / (1 - (2 / 3 : ℚ) ^ p) := by
    intro k
    induction k with
    | zero =>
      simp [A]
    | succ k ih =>
      have hidx : N + (k + 1) * p = (N + k * p) + p := by ring
      rw [hidx, Finset.sum_range_add, mul_add, ih]
      have hshift : (1 / 3 : ℚ) * ∑ j ∈ range p,
          (dOrbit ξ (N + k * p + j) : ℚ) * (2 / 3 : ℚ) ^ (N + k * p + j) =
          (2 / 3 : ℚ) ^ N * (2 / 3 : ℚ) ^ (k * p) * B := by
        simp only [B, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hd_eq k j, pow_add, pow_add]
        ring
      rw [hshift]
      have hkp : (k + 1) * p = k * p + p := by ring
      rw [hkp, pow_add]
      field_simp [hden_ne]
      ring
  -- Step 2: Take limit k → ∞ in ℝ to get rOrbit ξ 0 = (q : ℝ)
  have hreal_lim : (q : ℝ) = rOrbit ξ 0 := by
    have hsum := mahler32_real_tail hZ 0
    have htend : Filter.Tendsto (fun L : ℕ =>
        ∑ j ∈ range L, (1 / 3 : ℝ) * ((dOrbit ξ (0 + j) : ℝ) * (2 / 3 : ℝ) ^ j))
        Filter.atTop (nhds (rOrbit ξ 0)) :=
      hsum.tendsto_sum_nat
    have hsub : Filter.Tendsto (fun k : ℕ => N + k * p) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => ?_⟩
      have : b ≤ k * p := le_trans hk (Nat.le_mul_of_pos_right k (by omega))
      omega
    have htend1 : Filter.Tendsto (fun k : ℕ => ∑ j ∈ range (N + k * p),
        (1 / 3 : ℝ) * ((dOrbit ξ (0 + j) : ℝ) * (2 / 3 : ℝ) ^ j))
        Filter.atTop (nhds (rOrbit ξ 0)) := htend.comp hsub
    have hrew : (fun k : ℕ => ∑ j ∈ range (N + k * p),
        (1 / 3 : ℝ) * ((dOrbit ξ (0 + j) : ℝ) * (2 / 3 : ℝ) ^ j)) =
        (fun k : ℕ => (A : ℝ) + (2 / 3 : ℝ) ^ N * (B : ℝ) *
          (1 - (2 / 3 : ℝ) ^ (k * p)) / (1 - (2 / 3 : ℝ) ^ p)) := by
      ext k
      have hb := congrArg (Rat.cast : ℚ → ℝ) (hblock k)
      push_cast at hb
      simpa [← Finset.mul_sum] using hb
    rw [hrew] at htend1
    have hpow0 : Filter.Tendsto (fun k : ℕ => (2 / 3 : ℝ) ^ (k * p)) Filter.atTop (nhds 0) := by
      have : (fun k : ℕ => (2 / 3 : ℝ) ^ (k * p)) = (fun k : ℕ => ((2 / 3 : ℝ) ^ p) ^ k) := by
        ext k; rw [← pow_mul, mul_comm]
      rw [this]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    have htend2 : Filter.Tendsto (fun k : ℕ => (A : ℝ) + (2 / 3 : ℝ) ^ N * (B : ℝ) *
        (1 - (2 / 3 : ℝ) ^ (k * p)) / (1 - (2 / 3 : ℝ) ^ p))
        Filter.atTop (nhds (q : ℝ)) := by
      have hq_cast : (q : ℝ) = (A : ℝ) + (2 / 3 : ℝ) ^ N * (B : ℝ) *
          (1 - 0) / (1 - (2 / 3 : ℝ) ^ p) := by
        simp only [q]; push_cast; ring
      rw [hq_cast]
      exact tendsto_const_nhds.add
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow0)).div_const _)
    exact tendsto_nhds_unique htend2 htend1
  -- Step 3: Take limit k → ∞ in ℚ_[2] to get (q : ℚ_[2]) = -(gOrbit ξ 0 : ℚ_[2])
  have hpadic_lim : (q : ℚ_[2]) = -(gOrbit ξ 0 : ℚ_[2]) := by
    have hsum := mahler32_padic_cantor hstep
    have htend : Filter.Tendsto (fun L : ℕ =>
        ∑ j ∈ range L, (1 / 3 : ℚ_[2]) * ((dOrbit ξ j : ℚ_[2]) * (2 / 3 : ℚ_[2]) ^ j))
        Filter.atTop (nhds (-(gOrbit ξ 0 : ℚ_[2]))) :=
      hsum.tendsto_sum_nat
    have hsub : Filter.Tendsto (fun k : ℕ => N + k * p) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => ?_⟩
      have : b ≤ k * p := le_trans hk (Nat.le_mul_of_pos_right k (by omega))
      omega
    have htend1 : Filter.Tendsto (fun k : ℕ => ∑ j ∈ range (N + k * p),
        (1 / 3 : ℚ_[2]) * ((dOrbit ξ j : ℚ_[2]) * (2 / 3 : ℚ_[2]) ^ j))
        Filter.atTop (nhds (-(gOrbit ξ 0 : ℚ_[2]))) := htend.comp hsub
    have hrew : (fun k : ℕ => ∑ j ∈ range (N + k * p),
        (1 / 3 : ℚ_[2]) * ((dOrbit ξ j : ℚ_[2]) * (2 / 3 : ℚ_[2]) ^ j)) =
        (fun k : ℕ => (A : ℚ_[2]) + (2 / 3 : ℚ_[2]) ^ N * (B : ℚ_[2]) *
          (1 - (2 / 3 : ℚ_[2]) ^ (k * p)) / (1 - (2 / 3 : ℚ_[2]) ^ p)) := by
      ext k
      have hb := congrArg (Rat.cast : ℚ → ℚ_[2]) (hblock k)
      push_cast at hb
      simpa [← Finset.mul_sum] using hb
    rw [hrew] at htend1
    have hpow0 : Filter.Tendsto (fun k : ℕ => (2 / 3 : ℚ_[2]) ^ (k * p)) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ k : ℕ, ‖(2 / 3 : ℚ_[2]) ^ (k * p)‖ = ((1 / 2 : ℝ) ^ p) ^ k := by
        intro k
        rw [norm_pow, norm_div]
        have h2n : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
          rw [GA1.AdelicSubspace.norm_two_padic2]; norm_num
        have h3n : ‖(3 : ℚ_[2])‖ = 1 := GA1.AdelicSubspace.norm_three_padic2
        rw [h2n, h3n, div_one, ← pow_mul, mul_comm]
      simp_rw [hnorm]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    have htend2 : Filter.Tendsto (fun k : ℕ => (A : ℚ_[2]) + (2 / 3 : ℚ_[2]) ^ N * (B : ℚ_[2]) *
        (1 - (2 / 3 : ℚ_[2]) ^ (k * p)) / (1 - (2 / 3 : ℚ_[2]) ^ p))
        Filter.atTop (nhds (q : ℚ_[2])) := by
      have hq_cast : (q : ℚ_[2]) = (A : ℚ_[2]) + (2 / 3 : ℚ_[2]) ^ N * (B : ℚ_[2]) *
          (1 - 0) / (1 - (2 / 3 : ℚ_[2]) ^ p) := by
        simp only [q]; push_cast; ring
      rw [hq_cast]
      exact tendsto_const_nhds.add
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow0)).div_const _)
    exact tendsto_nhds_unique htend2 htend1
  -- Step 4: Injectivity of ℚ ↪ ℚ_[2] forces q = -(gOrbit ξ 0 : ℚ), contradicting q = rOrbit ξ 0 ≥ 0
  have hq_eq : q = -(gOrbit ξ 0 : ℚ) := by
    have : (q : ℚ_[2]) = ((-(gOrbit ξ 0 : ℚ) : ℚ) : ℚ_[2]) := by
      push_cast; exact hpadic_lim
    exact Rat.cast_injective this
  have hq_real : (q : ℝ) = -(gOrbit ξ 0 : ℝ) := by
    rw [hq_eq]; push_cast; rfl
  have hr_nn : 0 ≤ rOrbit ξ 0 := Int.fract_nonneg _
  have hg0_pos : (1 : ℝ) ≤ (gOrbit ξ 0 : ℝ) := by exact_mod_cast hg0
  linarith

/-- **Repaired Lemma 3.2(3) (Unconditional Exclusion of `ξ = u / 3^k` with `2^k ∣ u`,
including all positive integers `ξ ∈ ℤ_{>0}`):**
If `u = 2^j * m` with `m` odd and `k ≤ j`, then at `n = j + 1`,
`(u / 3^k) * (3/2)^(j+1) = m * 3^(j+1-k) / 2` has fractional part `1/2`, so `ξ` is not a `Z`-number. -/
theorem mahler32_int_and_dyadic_pow3_kill {u k j m : ℕ}
    (hm_odd : m % 2 = 1) (hu : u = 2 ^ j * m) (hkj : k ≤ j) :
    ¬ IsMahlerZ ((u : ℝ) / (3 : ℝ) ^ k) := by
  intro hZ
  have hval := hZ.2 (j + 1)
  have hexpr : ((u : ℝ) / (3 : ℝ) ^ k) * (3 / 2 : ℝ) ^ (j + 1) =
      ((m * 3 ^ (j + 1 - k) : ℕ) : ℝ) / 2 := by
    rw [hu, Nat.cast_mul, Nat.cast_pow, div_pow]
    have hpow3 : (3 : ℝ) ^ (j + 1) = (3 : ℝ) ^ k * (3 : ℝ) ^ (j + 1 - k) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := by ring
    rw [hpow3, hpow2]
    push_cast
    have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
    have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  rw [hexpr] at hval
  have hodd : (m * 3 ^ (j + 1 - k)) % 2 = 1 := by
    rw [Nat.mul_mod, hm_odd, one_mul]
    have h3odd : ∀ t, 3 ^ t % 2 = 1 := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [h3odd]
  let q : ℕ := (m * 3 ^ (j + 1 - k)) / 2
  have hdiv : m * 3 ^ (j + 1 - k) = 2 * q + 1 := by omega
  have hhalf : ((m * 3 ^ (j + 1 - k) : ℕ) : ℝ) / 2 = (q : ℝ) + 1 / 2 := by
    rw [hdiv]; push_cast; ring
  rw [hhalf] at hval
  have hfr : Int.fract ((q : ℝ) + 1 / 2) = 1 / 2 := by
    rw [Int.fract_eq_iff]
    refine ⟨by norm_num, by norm_num, ⟨(q : ℤ), by push_cast; ring⟩⟩
  linarith

/-- Corollary: No positive integer `u ≥ 1` is a Mahler `Z`-number. -/
theorem mahler32_pos_int_kill {u : ℕ} (hu : 1 ≤ u) : ¬ IsMahlerZ (u : ℝ) := by
  let j := u.factorization 2
  have hdvd : 2 ^ j ∣ u := Nat.ordProj_dvd u 2
  obtain ⟨m, hm⟩ := hdvd
  have hm_odd : m % 2 = 1 := by
    by_contra h
    have h2m : 2 ∣ m := by omega
    obtain ⟨m', rfl⟩ := h2m
    have h2j1 : 2 ^ (j + 1) ∣ u := ⟨m', by rw [hm]; ring⟩
    have hle : j + 1 ≤ u.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : u ≠ 0)).mp h2j1
    omega
  have hkill := mahler32_int_and_dyadic_pow3_kill (k := 0) hm_odd hm (Nat.zero_le j)
  simpa using hkill

end GA1.Mahler32BiLocal
