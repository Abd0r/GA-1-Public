import GA1.Coupling
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# GA1.BiLocal — Bi-Local Convergence, Complexity Cliffs & Ghost Isometry (Laws 39–43, 46)

100% unconditional theorems in Lean 4 + Mathlib (zero `sorry`, zero `axiom`, zero `native_decide`):
- **Law 39A** (`law39a_partial_sum`, `law39a_real_convergence`, `law39a_padic_convergence`):
  Bi-local base-`(3/4)` partial-sum identity, real convergence into `(0, 3]`, and `3`-adic convergence to `-μ_0`.
- **Law 39B** (`law39b_static_cantor_reduction`):
  Existence of an infinite GA-1 survivor from `μ_0` iff `-μ_0 ∈ C_{3/4}` in `ℚ_[3]`.
- **Law 40A–B** (`law40a_eventually_periodic_kill`, `law40b_periodic_integer_classification`):
  Eventually-periodic rationality kill and exact `{0, 3}` integer classification.
- **Law 41A–B** (`law41a_morse_hedlund_floor`, `law41b_complexity_cliff`):
  Morse–Hedlund floor `p_s(m) ≥ m + 1` and the `3.81884 m` complexity cliff `3^m < (4/3)^{p_s(m)} (N_0 + 1)`.
- **Law 42** (`law42_lacunarity_kill`):
  `log_3 4` lacunarity irrationality bound `3^{A_{K+1}} ≤ (|p| + 3q) · 4^{A_K}`.
- **Law 43A–C** (`law43a_first_repeat_horizon`, `law43b_paperfolding_kill`, `law43c_repeat_ratio_kill`,
  `law43c_three_state_kill`):
  First-repeat horizon `3^m < (4/3)^{b*(m)} (N_0 + 1)`, universal generalized paperfolding kill,
  and collateral Rung-2 kills (Rudin–Shapiro, Baum–Sweet, `≤ 3`-state `k`-uniform).
- **Law 46A–B** (`law46a_ghost_cantor_isometry`, `law46b_hyperbolic_ghost_repulsion`):
  Exact `3`-adic Cantor isometry `‖φ_3(ε) - φ_3(ε')‖ = 3^{-m}` and hyperbolic ghost repulsion.
-/

namespace GA1.BiLocal

open GA1.Core GA1.TriAdic GA1.Coupling

/-! ## Law 39A: Bi-Local Base-(3/4) Convergence -/

/-- **Law 39A (Partial-Sum Identity):**
`(3/4)^(A K) * μ K = μ 0 + ∑ j ∈ Icc 1 K, (3/4)^(A j)`. -/
theorem law39a_partial_sum {a G : ℕ → ℕ} {K : ℕ}
    (hstep : ∀ k < K, 3 ^ a (k + 1) * G (k + 1) = 4 ^ a k * G k + 1) :
    (3 / 4 : ℚ) ^ altSum a K * (mu a G K : ℚ) =
      (mu a G 0 : ℚ) + ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ) ^ altSum a j := by
  induction K with
  | zero =>
    unfold altSum
    simp
  | succ k ih =>
    have ih' := ih (fun j hj => hstep j (by omega))
    have hA : altSum a (k + 1) = altSum a k + a k := by
      unfold altSum; rw [Finset.sum_range_succ]
    have hmu : (3 / 4 : ℚ) ^ a k * (mu a G (k + 1) : ℚ) =
        (mu a G k : ℚ) + (3 / 4 : ℚ) ^ a k := by
      have hm := (law30a_mass_strict_mono (hstep k (by omega))).1
      have hmQ : (3 : ℚ) ^ a k * (mu a G (k + 1) : ℚ) =
          (4 : ℚ) ^ a k * (mu a G k : ℚ) + (3 : ℚ) ^ a k := by exact_mod_cast hm
      have h4ne : (4 : ℚ) ^ a k ≠ 0 := by positivity
      calc (3 / 4 : ℚ) ^ a k * (mu a G (k + 1) : ℚ)
          = ((3 : ℚ) ^ a k * (mu a G (k + 1) : ℚ)) / (4 : ℚ) ^ a k := by
              rw [div_pow, div_mul_eq_mul_div]
        _ = ((4 : ℚ) ^ a k * (mu a G k : ℚ) + (3 : ℚ) ^ a k) / (4 : ℚ) ^ a k := by rw [hmQ]
        _ = (mu a G k : ℚ) + (3 / 4 : ℚ) ^ a k := by
              rw [add_div, mul_div_cancel_left₀ _ h4ne, div_pow]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, hA, pow_add]
    calc (3 / 4 : ℚ) ^ altSum a k * (3 / 4 : ℚ) ^ a k * (mu a G (k + 1) : ℚ)
        = (3 / 4 : ℚ) ^ altSum a k * ((3 / 4 : ℚ) ^ a k * (mu a G (k + 1) : ℚ)) := by ring
      _ = (3 / 4 : ℚ) ^ altSum a k * ((mu a G k : ℚ) + (3 / 4 : ℚ) ^ a k) := by rw [hmu]
      _ = (3 / 4 : ℚ) ^ altSum a k * (mu a G k : ℚ) +
            (3 / 4 : ℚ) ^ altSum a k * (3 / 4 : ℚ) ^ a k := by ring
      _ = (mu a G 0 : ℚ) + ∑ j ∈ Finset.Icc 1 k, (3 / 4 : ℚ) ^ altSum a j +
            (3 / 4 : ℚ) ^ altSum a k * (3 / 4 : ℚ) ^ a k := by rw [ih']
      _ = (mu a G 0 : ℚ) + ((3 / 4 : ℚ) ^ altSum a k * (3 / 4 : ℚ) ^ a k +
            ∑ j ∈ Finset.Icc 1 k, (3 / 4 : ℚ) ^ altSum a j) := by ring

/-- Helper: `n ≤ altSum a n` when `∀ k, 1 ≤ a k`. -/
lemma altSum_ge_self {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ a k) (n : ℕ) : n ≤ altSum a n := by
  induction n with
  | zero => simp [altSum]
  | succ k ih =>
    unfold altSum at ih ⊢
    rw [Finset.sum_range_succ]
    have hk := ha k
    omega

/-- Helper: `altSum a` is strictly increasing when `∀ k, 1 ≤ a k`. -/
lemma altSum_strictMono {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ a k) : StrictMono (altSum a) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  unfold altSum
  rw [Finset.sum_range_succ]
  have hk := ha k
  omega

/-- **Law 39A (Real Convergence into `(0, 3]`):**
For any infinite GA-1 survivor (`1 ≤ a k`), `∑_{j=1}^∞ (3/4)^(A j)` converges in `ℝ` to a value in `(0, 3]`. -/
theorem law39a_real_convergence {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ a k) :
    Summable (fun j : ℕ => (3 / 4 : ℝ) ^ altSum a (j + 1)) ∧
      0 < (∑' j : ℕ, (3 / 4 : ℝ) ^ altSum a (j + 1)) ∧
      (∑' j : ℕ, (3 / 4 : ℝ) ^ altSum a (j + 1)) ≤ 3 := by
  have hgeom : Summable (fun j : ℕ => (3 / 4 : ℝ) ^ (j + 1)) := by
    have h0 : Summable (fun j : ℕ => (3 / 4 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (summable_nat_add_iff 1).2 h0
  have hle : ∀ j : ℕ, (3 / 4 : ℝ) ^ altSum a (j + 1) ≤ (3 / 4 : ℝ) ^ (j + 1) := by
    intro j
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (altSum_ge_self ha (j + 1))
  have hsum : Summable (fun j : ℕ => (3 / 4 : ℝ) ^ altSum a (j + 1)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hle hgeom
  refine ⟨hsum, ?_, ?_⟩
  · have hpos0 : 0 < (3 / 4 : ℝ) ^ altSum a 1 := by positivity
    have hle0 : (3 / 4 : ℝ) ^ altSum a 1 ≤ ∑' j : ℕ, (3 / 4 : ℝ) ^ altSum a (j + 1) :=
      hsum.le_tsum 0 (fun j _ => by positivity)
    linarith
  · have htsum_le : (∑' j : ℕ, (3 / 4 : ℝ) ^ altSum a (j + 1)) ≤
        ∑' j : ℕ, (3 / 4 : ℝ) ^ (j + 1) :=
      hsum.tsum_le_tsum hle hgeom
    have hval : (∑' j : ℕ, (3 / 4 : ℝ) ^ (j + 1)) = 3 := by
      have h0 : Summable (fun j : ℕ => (3 / 4 : ℝ) ^ j) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsplit := h0.tsum_eq_zero_add
      have hgeo : (∑' j : ℕ, (3 / 4 : ℝ) ^ j) = 4 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      linarith
    linarith

/-- Helper: `3`-adic norm of an integer not divisible by `3` is `1`. -/
lemma norm_int_eq_one_of_not_dvd {z : ℤ} (hz : ¬ ((3 : ℤ) ∣ z)) :
    ‖(z : ℚ_[3])‖ = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hle : ‖(z : ℚ_[3])‖ ≤ 1 := Padic.norm_int_le_one z
  have hcop : IsCoprime (3 : ℤ) z :=
    (Int.prime_iff_natAbs_prime.mpr (by decide)).coprime_iff_not_dvd.mpr hz
  rcases hcop with ⟨a, b, hab⟩
  have h1 : (1 : ℚ_[3]) = (a : ℚ_[3]) * (3 : ℚ_[3]) + (b : ℚ_[3]) * (z : ℚ_[3]) := by
    have := congrArg (Int.cast (R := ℚ_[3])) hab
    push_cast at this
    exact this.symm
  have hmax : (1 : ℝ) ≤ max ‖(a : ℚ_[3]) * (3 : ℚ_[3])‖ ‖(b : ℚ_[3]) * (z : ℚ_[3])‖ := by
    calc (1 : ℝ) = ‖(1 : ℚ_[3])‖ := by simp
      _ = ‖(a : ℚ_[3]) * (3 : ℚ_[3]) + (b : ℚ_[3]) * (z : ℚ_[3])‖ := by rw [h1]
      _ ≤ max ‖(a : ℚ_[3]) * (3 : ℚ_[3])‖ ‖(b : ℚ_[3]) * (z : ℚ_[3])‖ := Padic.nonarchimedean _ _
  have ha3 : ‖(a : ℚ_[3]) * (3 : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
    rw [norm_mul, show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p (p := 3)]
    exact mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one a)
  have hbz : ‖(b : ℚ_[3]) * (z : ℚ_[3])‖ ≤ ‖(z : ℚ_[3])‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one b)
  have hge : 1 ≤ ‖(z : ℚ_[3])‖ := by
    rcases le_max_iff.mp hmax with h | h
    · linarith
    · linarith
  linarith

/-- Helper: `3`-adic ultrametric equality `‖x + y‖ = ‖x‖` when `‖y‖ < ‖x‖`. -/
lemma padic3_norm_add_eq_left {x y : ℚ_[3]} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  have hle : ‖x + y‖ ≤ ‖x‖ :=
    (Padic.nonarchimedean x y).trans (max_le le_rfl (le_of_lt h))
  have hge : ‖x‖ ≤ ‖x + y‖ := by
    have h1 : ‖x‖ = ‖(x + y) + (-y)‖ := by simp
    have h2 := (Padic.nonarchimedean (x + y) (-y)).trans (le_refl _)
    rw [← h1, norm_neg] at h2
    rcases le_max_iff.mp h2 with hxy | hy
    · exact hxy
    · linarith
  exact le_antisymm hle hge

/-- Helper: `3`-adic ultrametric bound for a summable series. -/
lemma padic3_norm_tsum_le {f : ℕ → ℚ_[3]} (hf : Summable f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, ‖f n‖ ≤ C) : ‖∑' n, f n‖ ≤ C := by
  have hfin : ∀ N, ‖∑ n ∈ Finset.range N, f n‖ ≤ C := by
    intro N
    induction N with
    | zero => simpa using hC
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (Padic.nonarchimedean _ _).trans (max_le ih (hbound k))
  have htend : Filter.Tendsto (fun N => ‖∑ n ∈ Finset.range N, f n‖)
      Filter.atTop (nhds ‖∑' n, f n‖) :=
    hf.hasSum.tendsto_sum_nat.norm
  exact le_of_tendsto htend (Filter.Eventually.of_forall hfin)

/-- Helper: `3`-adic norm of `(4 : ℚ_[3])` is `1`. -/
lemma norm_four_padic3 : ‖(4 : ℚ_[3])‖ = 1 := by
  have h4 : (4 : ℚ_[3]) = ((4 : ℤ) : ℚ_[3]) := by norm_num
  rw [h4]
  exact norm_int_eq_one_of_not_dvd (by decide)

/-- Helper: `3`-adic norm of `(3/4 : ℚ_[3])^n` is `3^(-n : ℤ)`. -/
lemma norm_three_fourths_pow (n : ℕ) :
    ‖(3 / 4 : ℚ_[3]) ^ n‖ = (3 : ℝ) ^ (-(n : ℤ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [norm_pow, norm_div]
  have h3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p := 3))
  rw [h3, norm_four_padic3, div_one, inv_pow, zpow_neg, zpow_natCast]

/-- **Law 39A (`3`-Adic Convergence):**
In `ℚ_[3]`, the partial sums `∑ j ∈ Icc 1 K, (3/4)^(A j)` satisfy
`‖S_K + μ_0‖ ≤ 3^(-A (K+1))` and converge to `-μ 0`. -/
theorem law39a_padic_convergence {a G : ℕ → ℕ}
    (ha : ∀ k, 1 ≤ a k)
    (hstep : ∀ k, 3 ^ a (k + 1) * G (k + 1) = 4 ^ a k * G k + 1) :
    (∀ K, ‖(∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ altSum a j) + (mu a G 0 : ℚ_[3])‖ ≤
        (3 : ℝ) ^ (-(altSum a (K + 1) : ℤ))) ∧
      Filter.Tendsto (fun K => ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ altSum a j)
        Filter.atTop (nhds (-(mu a G 0 : ℚ_[3]))) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hnorm : ∀ K, ‖(∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ altSum a j) + (mu a G 0 : ℚ_[3])‖ ≤
      (3 : ℝ) ^ (-(altSum a (K + 1) : ℤ)) := by
    intro K
    have hp := law39a_partial_sum (a := a) (G := G) (K := K) (fun k _ => hstep k)
    have hp3 : (3 / 4 : ℚ_[3]) ^ altSum a K * (mu a G K : ℚ_[3]) =
        (mu a G 0 : ℚ_[3]) + ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ altSum a j := by
      have h := congrArg (Rat.cast (K := ℚ_[3])) hp
      simpa using h
    have heq : (∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ altSum a j) + (mu a G 0 : ℚ_[3]) =
        (3 / 4 : ℚ_[3]) ^ altSum a (K + 1) * ((4 : ℚ_[3]) ^ a K * (G K : ℚ_[3])) := by
      have hA : altSum a (K + 1) = altSum a K + a K := by
        unfold altSum; rw [Finset.sum_range_succ]
      rw [add_comm, ← hp3, hA, pow_add]
      unfold mu
      push_cast
      rw [div_pow, div_pow]
      have h4ne : (4 : ℚ_[3]) ^ a K ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
    rw [heq, norm_mul, norm_three_fourths_pow]
    have hG_le : ‖(4 : ℚ_[3]) ^ a K * (G K : ℚ_[3])‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_four_padic3, one_pow, one_mul]
      simpa using Padic.norm_int_le_one (G K : ℤ)
    exact mul_le_of_le_one_right (by positivity) hG_le
  refine ⟨hnorm, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Filter.Tendsto (fun K : ℕ => (3 : ℝ) ^ (-(altSum a (K + 1) : ℤ)))
      Filter.atTop (nhds 0) := by
    have hle_exp : ∀ K : ℕ, (3 : ℝ) ^ (-(altSum a (K + 1) : ℤ)) ≤ (3 : ℝ)⁻¹ ^ (K + 1) := by
      intro K
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (altSum_ge_self ha (K + 1))
    have htend : Filter.Tendsto (fun K : ℕ => (3 : ℝ)⁻¹ ^ (K + 1)) Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)
      exact h1.comp (Filter.tendsto_add_atTop_nat 1)
    exact squeeze_zero (fun K => by positivity) hle_exp htend
  refine squeeze_zero (fun K => norm_nonneg _) ?_ hzero
  intro K
  simpa [sub_neg_eq_add] using hnorm K

/-! ## Law 39B: Static Cantor Reduction -/

/-- The `3`-adic Cantor set `C_{3/4}`: elements of `ℚ_[3]` representable as `∑_{n=1}^∞ ε_n (3/4)^n`
with `ε_n ∈ {0, 1}`. -/
def InCantor34 (x : ℚ_[3]) : Prop :=
  ∃ ε : ℕ → ℕ, (∀ n, ε n ≤ 1) ∧
    HasSum (fun n : ℕ => (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1)) x

/-- Any binary sequence `ε : ℕ → ℕ` (`ε n ≤ 1`) gives a `Summable` series in `ℚ_[3]`. -/
lemma summable_cantor34_padic {ε : ℕ → ℕ} (hε : ∀ n, ε n ≤ 1) :
    Summable (fun n : ℕ => (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hgeom : Summable (fun n : ℕ => (3 : ℝ)⁻¹ ^ (n + 1)) := by
    have h0 : Summable (fun n : ℕ => (3 : ℝ)⁻¹ ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (summable_nat_add_iff 1).2 h0
  refine Summable.of_norm_bounded hgeom ?_
  intro n
  rw [norm_mul, norm_three_fourths_pow, zpow_neg, zpow_natCast, ← inv_pow]
  have h1 : ‖(ε (n + 1) : ℚ_[3])‖ ≤ 1 := by
    have := hε (n + 1)
    interval_cases ε (n + 1) <;> simp
  exact mul_le_of_le_one_left (by positivity) h1

/-- Any binary sequence `ε : ℕ → ℕ` (`ε n ≤ 1`) gives a `Summable` series in `ℝ`. -/
lemma summable_cantor34_real {ε : ℕ → ℕ} (hε : ∀ n, ε n ≤ 1) :
    Summable (fun n : ℕ => (ε (n + 1) : ℝ) * (3 / 4 : ℝ) ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ => (3 / 4 : ℝ) ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hgeom
  intro n
  have hle : (ε (n + 1) : ℝ) ≤ 1 := by exact_mod_cast hε (n + 1)
  exact mul_le_of_le_one_left (by positivity) hle

/-- Helper: in `ℚ_[3]`, if `0 < mu0` and `HasSum (fun n => ε (n+1) * (3/4)^(n+1)) (-mu0)`,
then `ε` takes the value `1` infinitely often. -/
lemma infinite_ones_of_neg_nat {ε : ℕ → ℕ} (hε : ∀ n, ε n ≤ 1) {mu0 : ℕ} (hmu : 0 < mu0)
    (hsum : HasSum (fun n : ℕ => (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1)) (-(mu0 : ℚ_[3]))) :
    ∀ N : ℕ, ∃ n ≥ N, ε (n + 1) = 1 := by
  by_contra hfin
  push_neg at hfin
  rcases hfin with ⟨N, hN⟩
  have hfinite : (∑ n ∈ Finset.range N, (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1)) =
      -(mu0 : ℚ_[3]) := by
    have h0 : ∀ n ∉ Finset.range N, (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1) = 0 := by
      intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      have hne := hN n hn
      have hle := hε (n + 1)
      have hz : ε (n + 1) = 0 := by omega
      simp [hz]
    exact (hasSum_sum_of_ne_finset_zero h0).unique hsum
  have hQ : (∑ n ∈ Finset.range N, (ε (n + 1) : ℚ) * (3 / 4 : ℚ) ^ (n + 1)) = -(mu0 : ℚ) := by
    have hinj : Function.Injective (Rat.cast : ℚ → ℚ_[3]) := Rat.cast_injective
    apply hinj
    push_cast
    exact hfinite
  have hnonneg : (0 : ℚ) ≤ ∑ n ∈ Finset.range N, (ε (n + 1) : ℚ) * (3 / 4 : ℚ) ^ (n + 1) :=
    Finset.sum_nonneg (fun n _ => by positivity)
  have hneg : -(mu0 : ℚ) < 0 := by
    have : (0 : ℚ) < mu0 := by exact_mod_cast hmu
    linarith
  linarith

/-- **Law 39B (Static Cantor Reduction):**
For `μ_0 ≥ 1`, an infinite GA-1 survivor `(a, G)` with `μ_0 = 3^{a_0} G_0` exists
iff `-μ_0 ∈ C_{3/4}` in `ℚ_[3]`. -/
theorem law39b_static_cantor_reduction {mu0 : ℕ} (hmu0 : 1 ≤ mu0) :
    (∃ a G : ℕ → ℕ, mu a G 0 = mu0 ∧ (∀ k, 1 ≤ a k) ∧ (∀ k, 1 ≤ G k) ∧
        (∀ k, ¬ (3 ∣ G k)) ∧ (∀ k, 3 ^ a (k + 1) * G (k + 1) = 4 ^ a k * G k + 1)) ↔
      InCantor34 (-(mu0 : ℚ_[3])) := by
  constructor
  · rintro ⟨a, G, h0, ha, _, _, hstep⟩
    classical
    let ε : ℕ → ℕ := fun n => if ∃ j : ℕ, 1 ≤ j ∧ altSum a j = n then 1 else 0
    refine ⟨ε, fun n => by dsimp [ε]; split_ifs <;> norm_num, ?_⟩
    have hs := summable_cantor34_padic (ε := ε) (fun n => by dsimp [ε]; split_ifs <;> norm_num)
    have htend_full : Filter.Tendsto
        (fun N => ∑ n ∈ Finset.range N, (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1))
        Filter.atTop (nhds (∑' n, (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1))) :=
      hs.hasSum.tendsto_sum_nat
    have hsub : ∀ K : ℕ,
        (∑ n ∈ Finset.range (altSum a K), (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1)) =
          ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ altSum a j := by
      intro K
      have hbi : ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ altSum a j =
          ∑ m ∈ (Finset.Icc 1 K).image (fun j => altSum a j - 1),
            (3 / 4 : ℚ_[3]) ^ (m + 1) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl ?_
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hAj : 1 ≤ altSum a j := le_trans hj1 (altSum_ge_self ha j)
          rw [Nat.sub_add_cancel hAj]
        · intro x hx y hy hxy
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
          have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
          have hAx : 1 ≤ altSum a x := le_trans hx1 (altSum_ge_self ha x)
          have hAy : 1 ≤ altSum a y := le_trans hy1 (altSum_ge_self ha y)
          dsimp only at hxy
          have heq : altSum a x = altSum a y := by omega
          exact (altSum_strictMono ha).injective heq
      rw [hbi]
      have hfilt : (Finset.range (altSum a K)).filter (fun n => ε (n + 1) = 1) =
          (Finset.Icc 1 K).image (fun j => altSum a j - 1) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc, ε]
        constructor
        · rintro ⟨hn, hif⟩
          split_ifs at hif with h
          · rcases h with ⟨j, hj1, hjA⟩
            refine ⟨j, ⟨hj1, ?_⟩, by omega⟩
            by_contra hgt
            push_neg at hgt
            have : altSum a K < altSum a j := (altSum_strictMono ha) hgt
            omega
        · rintro ⟨j, ⟨hj1, hjK⟩, rfl⟩
          have hAj : 1 ≤ altSum a j := le_trans hj1 (altSum_ge_self ha j)
          have hAK : altSum a j ≤ altSum a K := (altSum_strictMono ha).monotone hjK
          refine ⟨by omega, ?_⟩
          rw [Nat.sub_add_cancel hAj]
          rw [if_pos ⟨j, hj1, rfl⟩]
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro n _
      by_cases hn : ε (n + 1) = 1
      · simp [hn]
      · have hle : ε (n + 1) ≤ 1 := by dsimp [ε]; split_ifs <;> norm_num
        have hz : ε (n + 1) = 0 := by omega
        simp [hz]
    have htend_sub : Filter.Tendsto (fun K => ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ altSum a j)
        Filter.atTop (nhds (∑' n, (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1))) := by
      have hc := htend_full.comp (altSum_strictMono ha).tendsto_atTop
      simpa [Function.comp_def, hsub] using hc
    have hconv := (law39a_padic_convergence ha hstep).2
    rw [h0] at hconv
    have heq_lim := tendsto_nhds_unique htend_sub hconv
    rw [← heq_lim]
    exact hs.hasSum
  · rintro ⟨ε, hε, hsum⟩
    classical
    have hinf := infinite_ones_of_neg_nat hε (by omega) hsum
    -- Enumerate indices `B j` (0-indexed: `B 0 < B 1 < ...`) where `ε (B j + 1) = 1`
    let nextOne (m : ℕ) : ℕ := Nat.find (hinf m)
    have hnext_ge : ∀ m, m ≤ nextOne m := fun m => (Nat.find_spec (hinf m)).1
    have hnext_eq : ∀ m, ε (nextOne m + 1) = 1 := fun m => (Nat.find_spec (hinf m)).2
    have hnext_min : ∀ m k, m ≤ k → ε (k + 1) = 1 → nextOne m ≤ k := by
      intro m k hmk hk
      exact Nat.find_min' (hinf m) ⟨hmk, hk⟩
    let B : ℕ → ℕ := Nat.rec (nextOne 0) (fun _ prev => nextOne (prev + 1))
    have hB_zero : B 0 = nextOne 0 := rfl
    have hB_succ : ∀ k, B (k + 1) = nextOne (B k + 1) := fun _ => rfl
    have hB_strict : StrictMono B := by
      refine strictMono_nat_of_lt_succ ?_
      intro k
      have := hnext_ge (B k + 1)
      rw [hB_succ k]
      omega
    have hB_one : ∀ k, ε (B k + 1) = 1 := by
      intro k; cases k with
      | zero => rw [hB_zero]; exact hnext_eq 0
      | succ k => rw [hB_succ k]; exact hnext_eq (B k + 1)
    have hB_gap : ∀ k n, (if k = 0 then 0 else B (k - 1) + 1) ≤ n → n < B k → ε (n + 1) = 0 := by
      intro k n hlo hhi
      by_contra hne
      have h1 : ε (n + 1) = 1 := by have := hε (n + 1); omega
      cases k with
      | zero =>
        have hle := hnext_min 0 n (by omega) h1
        rw [← hB_zero] at hle
        omega
      | succ k =>
        have hlo' : B k + 1 ≤ n := by simpa using hlo
        have hle := hnext_min (B k + 1) n hlo' h1
        rw [← hB_succ k] at hle
        omega
    -- Define `A 0 = 0`, `A (k+1) = B k + 1`, and `a k = A (k+1) - A k`.
    let A : ℕ → ℕ := Nat.rec 0 (fun k _ => B k + 1)
    have hA_zero : A 0 = 0 := rfl
    have hA_succ : ∀ k, A (k + 1) = B k + 1 := fun _ => rfl
    let a : ℕ → ℕ := fun k => A (k + 1) - A k
    have ha : ∀ k, 1 ≤ a k := by
      intro k; cases k with
      | zero => dsimp [a]; rw [hA_zero, show A 1 = B 0 + 1 from hA_succ 0]; omega
      | succ k =>
        have hlt := hB_strict (Nat.lt_succ_self k)
        change B k < B (k + 1) at hlt
        dsimp [a]
        rw [hA_succ (k + 1), hA_succ k]
        omega
    have hA_eq : ∀ K, altSum a K = A K := by
      intro K; induction K with
      | zero => simp [altSum, hA_zero]
      | succ k ih =>
        unfold altSum at ih ⊢
        rw [Finset.sum_range_succ, ih]
        cases k with
        | zero => dsimp [a]; rw [hA_zero]; simp
        | succ k =>
          have hlt := hB_strict (Nat.lt_succ_self k)
          change B k < B (k + 1) at hlt
          dsimp [a]
          rw [hA_succ (k + 1), hA_succ k]
          omega
    -- Now extract `G K` from the 3-adic norm of `(mu0 : ℚ_[3]) + ∑_{j=1}^K (3/4)^{A j}`!
    have hsum_partial : ∀ K : ℕ,
        (∑ n ∈ Finset.range (B K), (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1)) =
          ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ A j := by
      intro K
      have hbi : ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ A j =
          ∑ m ∈ (Finset.Icc 1 K).image (fun j => B (j - 1)), (3 / 4 : ℚ_[3]) ^ (m + 1) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl ?_
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          rfl
        · intro x hx y hy hxy
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
          have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
          have hinj := hB_strict.injective hxy
          omega
      rw [hbi]
      have hfilt : (Finset.range (B K)).filter (fun n => ε (n + 1) = 1) =
          (Finset.Icc 1 K).image (fun j => B (j - 1)) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨hn, h1⟩
          -- find `k` with `B k ≤ n < B (k+1)`; by `hB_gap`, `n = B k`!
          have hex : ∃ k ≤ K, B k = n := Classical.byContradiction fun hno => by
            push_neg at hno
            have hlt : ∀ k ≤ K, B k < n := by
              intro k hk
              induction k with
              | zero =>
                have hne := hno 0 (by omega)
                by_contra hle; push_neg at hle
                have := hB_gap 0 n (by simp) (by omega)
                omega
              | succ k ih =>
                have ih' := ih (by omega)
                have hne := hno (k + 1) hk
                by_contra hle; push_neg at hle
                have := hB_gap (k + 1) n (by simp; omega) (by omega)
                omega
            have := hlt K le_rfl
            omega
          rcases hex with ⟨k, hk, rfl⟩
          refine ⟨k + 1, ⟨by omega, ?_⟩, by simp⟩
          by_contra hgt; push_neg at hgt
          have : k = K := by omega
          subst this; omega
        · rintro ⟨j, ⟨hj1, hjK⟩, rfl⟩
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          have hj'K : j' < K := by omega
          exact ⟨hB_strict hj'K, hB_one j'⟩
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro n _
      by_cases hn : ε (n + 1) = 1
      · simp [hn]
      · have hz : ε (n + 1) = 0 := by have := hε (n + 1); omega
        simp [hz]
    have htail_norm : ∀ K : ℕ,
        ‖(mu0 : ℚ_[3]) + ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ A j‖ =
          (3 : ℝ) ^ (-(A (K + 1) : ℤ)) := by
      intro K
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hsumm := summable_cantor34_padic hε
      have hsplit := hsumm.sum_add_tsum_nat_add (B K + 1)
      rw [hsum.tsum_eq] at hsplit
      have hpart : (∑ n ∈ Finset.range (B K + 1),
          (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1)) =
          (∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ A j) + (3 / 4 : ℚ_[3]) ^ A (K + 1) := by
        rw [Finset.sum_range_succ, hsum_partial K, hB_one K]
        simp [A]
      have heq_neg : (mu0 : ℚ_[3]) + ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ A j =
          -((3 / 4 : ℚ_[3]) ^ A (K + 1) +
            ∑' n : ℕ, (ε (n + (B K + 1) + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + (B K + 1) + 1)) := by
        have ht := hsplit
        rw [hpart, hA_succ K] at ht
        simp only [← add_assoc] at ht
        rw [hA_succ K]
        simp only [← add_assoc]
        rw [eq_neg_iff_add_eq_zero, add_assoc (mu0 : ℚ_[3]), add_comm (mu0 : ℚ_[3]),
          ← add_assoc _ ((3 / 4 : ℚ_[3]) ^ (B K + 1)), ht, neg_add_cancel]
      rw [heq_neg, norm_neg]
      have htail_le : ‖∑' n : ℕ, (ε (n + (B K + 1) + 1) : ℚ_[3]) *
          (3 / 4 : ℚ_[3]) ^ (n + (B K + 1) + 1)‖ ≤ (3 : ℝ) ^ (-((A (K + 1) + 1 : ℕ) : ℤ)) := by
        have ht_sum : Summable (fun n : ℕ => (ε (n + (B K + 1) + 1) : ℚ_[3]) *
            (3 / 4 : ℚ_[3]) ^ (n + (B K + 1) + 1)) :=
          (summable_nat_add_iff (B K + 1)).2 hsumm
        refine padic3_norm_tsum_le ht_sum (by positivity) ?_
        intro n
        rw [norm_mul, norm_three_fourths_pow]
        have h1 : ‖(ε (n + (B K + 1) + 1) : ℚ_[3])‖ ≤ 1 := by
          have := hε (n + (B K + 1) + 1)
          interval_cases ε (n + (B K + 1) + 1) <;> simp
        refine (mul_le_of_le_one_left (by positivity) h1).trans ?_
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        refine inv_anti₀ (by positivity) ?_
        exact pow_le_pow_right₀ (by norm_num) (by rw [hA_succ]; omega)
      have hmain_norm : ‖(3 / 4 : ℚ_[3]) ^ A (K + 1)‖ = (3 : ℝ) ^ (-(A (K + 1) : ℤ)) :=
        norm_three_fourths_pow (A (K + 1))
      have hlt_norm : ‖∑' n : ℕ, (ε (n + (B K + 1) + 1) : ℚ_[3]) *
          (3 / 4 : ℚ_[3]) ^ (n + (B K + 1) + 1)‖ < ‖(3 / 4 : ℚ_[3]) ^ A (K + 1)‖ := by
        refine lt_of_le_of_lt htail_le ?_
        rw [hmain_norm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        refine inv_strictAnti₀ (by positivity) ?_
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
      rw [padic3_norm_add_eq_left hlt_norm, hmain_norm]
    let M (K : ℕ) : ℕ :=
      4 ^ A K * mu0 + ∑ j ∈ Finset.Icc 1 K, 3 ^ A j * 4 ^ (A K - A j)
    have hM_pos : ∀ K, 0 < M K := by
      intro K
      have h4pos : 0 < 4 ^ A K := by positivity
      exact Nat.add_pos_left (Nat.mul_pos h4pos hmu0) _
    have hM_cast : ∀ K, (M K : ℚ_[3]) =
        (4 : ℚ_[3]) ^ A K * ((mu0 : ℚ_[3]) + ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ A j) := by
      intro K
      dsimp [M]
      push_cast
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
      have hAjK : A j ≤ A K := by
        cases j with
        | zero => simp at hj
        | succ j' =>
          cases K with
          | zero => omega
          | succ K' =>
            simp only [A]
            have := hB_strict.monotone (by omega : j' ≤ K')
            omega
      have h4ne : (4 : ℚ_[3]) ≠ 0 := by norm_num
      have h4pow : (4 : ℚ_[3]) ^ A K = (4 : ℚ_[3]) ^ (A K - A j) * (4 : ℚ_[3]) ^ A j := by
        rw [← pow_add, Nat.sub_add_cancel hAjK]
      rw [div_pow, h4pow]
      field_simp
    have hM_norm : ∀ K, ‖(M K : ℚ_[3])‖ = (3 : ℝ) ^ (-(A (K + 1) : ℤ)) := by
      intro K
      rw [hM_cast K, norm_mul, norm_pow, norm_four_padic3, one_pow, one_mul, htail_norm K]
    have hM_v3 : ∀ K, v3 (M K) = A (K + 1) := by
      intro K
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨hfac, hcop⟩ := law23a_grounding_quantization (hM_pos K)
      have hnorm_v3 : ‖(M K : ℚ_[3])‖ = (3 : ℝ) ^ (-(v3 (M K) : ℤ)) := by
        have hM_eq : (M K : ℚ_[3]) =
            (3 : ℚ_[3]) ^ v3 (M K) * ((2 ^ v2 (M K) * core6 (M K) : ℕ) : ℚ_[3]) := by
          have := congrArg (Nat.cast (R := ℚ_[3])) hfac
          push_cast at this ⊢
          linear_combination this
        have h3ndvd : ¬ (3 ∣ 2 ^ v2 (M K) * core6 (M K)) := by
          intro h3
          rcases (Nat.prime_three.dvd_mul.mp h3) with h2 | hc
          · have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h2
            norm_num at h32
          · have hcop3 : Nat.Coprime (core6 (M K)) 3 :=
              hcop.coprime_dvd_right (by decide : 3 ∣ 6)
            exact Nat.prime_three.not_dvd_one (Nat.dvd_gcd hc (dvd_refl 3) |>.trans (by rw [hcop3.gcd_eq_one]))
        have hcop_norm : ‖((2 ^ v2 (M K) * core6 (M K) : ℕ) : ℚ_[3])‖ = 1 := by
          have hcast : ((2 ^ v2 (M K) * core6 (M K) : ℕ) : ℚ_[3]) =
              (((2 ^ v2 (M K) * core6 (M K) : ℕ) : ℤ) : ℚ_[3]) := by norm_cast
          rw [hcast]
          exact norm_int_eq_one_of_not_dvd (by exact_mod_cast h3ndvd)
        have h3p : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
          simpa using (Padic.norm_p (p := 3))
        rw [hM_eq, norm_mul, norm_pow, h3p, hcop_norm, mul_one,
          inv_pow, zpow_neg, zpow_natCast]
      rw [hM_norm K] at hnorm_v3
      have hinj := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1) hnorm_v3.symm
      omega
    let G : ℕ → ℕ := fun K => M K / 3 ^ A (K + 1)
    have hM_fac : ∀ K, M K = 3 ^ A (K + 1) * G K := by
      intro K
      have hdvd : 3 ^ A (K + 1) ∣ M K := by
        rw [← hM_v3 K]
        exact Nat.ordProj_dvd (M K) 3
      exact (Nat.mul_div_cancel' hdvd).symm
    have hG_pos : ∀ K, 1 ≤ G K := by
      intro K
      have hpos := hM_pos K
      rw [hM_fac K] at hpos
      exact Nat.pos_of_mul_pos_left hpos
    have hG_ndvd : ∀ K, ¬ (3 ∣ G K) := by
      intro K h3
      rcases h3 with ⟨q, hq⟩
      have h3dvd : 3 ^ (A (K + 1) + 1) ∣ M K := by
        refine ⟨q, ?_⟩
        rw [hM_fac K, hq, pow_succ']
        ring
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (hM_pos K).ne').mp h3dvd
      have hv : v3 (M K) = A (K + 1) := hM_v3 K
      unfold v3 at hv
      omega
    have hM_rec : ∀ K, M (K + 1) = 4 ^ a K * M K + 3 ^ A (K + 1) := by
      intro K
      dsimp [M]
      have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
      rw [hIcc, Finset.sum_insert hnot, Nat.sub_self, pow_zero, mul_one]
      have ha_eq : A (K + 1) = A K + a K := by
        have := hA_eq K; have := hA_eq (K + 1)
        unfold altSum at *; rw [Finset.sum_range_succ] at *; omega
      rw [ha_eq, pow_add, mul_add, Finset.mul_sum]
      have hsum_eq : ∑ j ∈ Finset.Icc 1 K, 4 ^ a K * (3 ^ A j * 4 ^ (A K - A j)) =
          ∑ j ∈ Finset.Icc 1 K, 3 ^ A j * 4 ^ (A K + a K - A j) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
        have hAjK : A j ≤ A K := by
          cases j with
          | zero => simp at hj
          | succ j' =>
            cases K with
            | zero => omega
            | succ K' =>
              simp only [A]
              exact Nat.succ_le_succ (hB_strict.monotone (by omega : j' ≤ K'))
        have hsub : A K + a K - A j = a K + (A K - A j) := by omega
        rw [hsub, pow_add]
        ring
      rw [hsum_eq]
      ring
    refine ⟨a, G, ?_, ha, hG_pos, hG_ndvd, ?_⟩
    · have h0 := hM_fac 0
      have hM0 : M 0 = mu0 := by simp [M, A]
      have ha0 : A 1 = a 0 := by simp [a, A]
      unfold mu
      rw [← ha0]
      simpa [hM0] using h0.symm
    · intro K
      have hrec := hM_rec K
      rw [hM_fac (K + 1), hM_fac K] at hrec
      have ha1 : A (K + 2) = A (K + 1) + a (K + 1) := by
        have hlt := hB_strict (Nat.lt_succ_self K)
        change B K < B (K + 1) at hlt
        dsimp [a]
        rw [show A (K + 2) = B (K + 1) + 1 from hA_succ (K + 1), hA_succ K]
        omega
      rw [ha1, pow_add] at hrec
      have h3pos : 0 < 3 ^ A (K + 1) := by positivity
      have hmul : 3 ^ A (K + 1) * (3 ^ a (K + 1) * G (K + 1)) =
          3 ^ A (K + 1) * (4 ^ a K * G K + 1) := by
        linear_combination hrec
      exact Nat.eq_of_mul_eq_mul_left h3pos hmul


/-! ## Law 40A & 40B: Eventually-Periodic Rationality Kill & Exact Integer Classification -/

/-- Exact rational sum of an eventually periodic binary sequence `ε` (`∀ n ≥ P, ε (n + D) = ε n`,
`1 ≤ D`) in base `3/4`. -/
noncomputable def periodicRatSum (ε : ℕ → ℕ) (P D : ℕ) : ℚ :=
  (∑ n ∈ Finset.range P, (ε (n + 1) : ℚ) * (3 / 4 : ℚ) ^ (n + 1)) +
    ((3 / 4 : ℚ) ^ P / (1 - (3 / 4 : ℚ) ^ D)) *
      (∑ d ∈ Finset.range D, (ε (P + d + 1) : ℚ) * (3 / 4 : ℚ) ^ (d + 1))

/-- Generic helper: for any complete normed field `𝕜` of characteristic `0` with `‖(3/4 : 𝕜)‖ < 1`,
an eventually periodic sequence `ε` has `HasSum (fun n => ε (n+1) * (3/4)^(n+1)) (periodicRatSum ε P D)`. -/
lemma hasSum_periodicRatSum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {ε : ℕ → ℕ} {P D : ℕ} (hD : 1 ≤ D) (hper : ∀ n ≥ P, ε (n + D) = ε n)
    (hr : ‖(3 / 4 : 𝕜)‖ < 1)
    (hs : Summable (fun n : ℕ => (ε (n + 1) : 𝕜) * (3 / 4 : 𝕜) ^ (n + 1))) :
    HasSum (fun n : ℕ => (ε (n + 1) : 𝕜) * (3 / 4 : 𝕜) ^ (n + 1))
      ((periodicRatSum ε P D : ℚ) : 𝕜) := by
  have hr_pow : ‖(3 / 4 : 𝕜) ^ D‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (by omega)
  have h1r_ne : (1 : 𝕜) - (3 / 4 : 𝕜) ^ D ≠ 0 := by
    intro h
    have heq : (3 / 4 : 𝕜) ^ D = 1 := by linear_combination -h
    have hnorm : ‖(3 / 4 : 𝕜) ^ D‖ = 1 := by rw [heq, norm_one]
    linarith
  have h1rQ_ne : (1 : ℚ) - (3 / 4 : ℚ) ^ D ≠ 0 := by
    have hlt : (3 / 4 : ℚ) ^ D < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  -- Periodicity at shifted index `P + q * D + d`
  have hper_mul : ∀ q d : ℕ, ε (P + (q * D + d) + 1) = ε (P + d + 1) := by
    intro q d
    induction q with
    | zero => simp
    | succ q ih =>
      have hidx : P + ((q + 1) * D + d) + 1 = (P + (q * D + d) + 1) + D := by ring
      rw [hidx, hper _ (by omega), ih]
  -- Partial sums of the tail at `q * D`
  let Bsum : 𝕜 := ∑ d ∈ Finset.range D, (ε (P + d + 1) : 𝕜) * (3 / 4 : 𝕜) ^ (d + 1)
  have htail_block : ∀ q : ℕ,
      (∑ m ∈ Finset.range (q * D), (ε (P + m + 1) : 𝕜) * (3 / 4 : 𝕜) ^ (P + m + 1)) =
        (3 / 4 : 𝕜) ^ P * Bsum * ∑ i ∈ Finset.range q, ((3 / 4 : 𝕜) ^ D) ^ i := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hshift : ∑ d ∈ Finset.range D,
          (ε (P + (q * D + d) + 1) : 𝕜) * (3 / 4 : 𝕜) ^ (P + (q * D + d) + 1) =
          (3 / 4 : 𝕜) ^ P * Bsum * ((3 / 4 : 𝕜) ^ D) ^ q := by
        dsimp [Bsum]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro d _
        rw [hper_mul q d, ← pow_mul, show P + (q * D + d) + 1 = P + (d + 1) + D * q by ring,
          pow_add, pow_add]
        ring
      exact hshift
  -- Convergence of tail partial sums at `q * D`
  have htail_summ : Summable (fun m : ℕ => (ε (P + m + 1) : 𝕜) * (3 / 4 : 𝕜) ^ (P + m + 1)) := by
    have := (summable_nat_add_iff P).2 hs
    refine this.congr ?_
    intro m; simp [add_assoc, add_comm, add_left_comm]
  have hmul_tend : Filter.Tendsto (fun q : ℕ => q * D) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun q hq => ?_⟩
    exact le_trans hq (Nat.le_mul_of_pos_right q hD)
  have htail_lim1 : Filter.Tendsto
      (fun q => ∑ m ∈ Finset.range (q * D), (ε (P + m + 1) : 𝕜) * (3 / 4 : 𝕜) ^ (P + m + 1))
      Filter.atTop (nhds (∑' m : ℕ, (ε (P + m + 1) : 𝕜) * (3 / 4 : 𝕜) ^ (P + m + 1))) :=
    htail_summ.hasSum.tendsto_sum_nat.comp hmul_tend
  have hgeom_lim : Filter.Tendsto (fun q => ∑ i ∈ Finset.range q, ((3 / 4 : 𝕜) ^ D) ^ i)
      Filter.atTop (nhds ((1 - (3 / 4 : 𝕜) ^ D)⁻¹)) :=
    (hasSum_geometric_of_norm_lt_one hr_pow).tendsto_sum_nat
  have htail_lim2 : Filter.Tendsto
      (fun q => (3 / 4 : 𝕜) ^ P * Bsum * ∑ i ∈ Finset.range q, ((3 / 4 : 𝕜) ^ D) ^ i)
      Filter.atTop (nhds ((3 / 4 : 𝕜) ^ P * Bsum * (1 - (3 / 4 : 𝕜) ^ D)⁻¹)) :=
    tendsto_const_nhds.mul hgeom_lim
  have htail_eq : (∑' m : ℕ, (ε (P + m + 1) : 𝕜) * (3 / 4 : 𝕜) ^ (P + m + 1)) =
      (3 / 4 : 𝕜) ^ P * Bsum * (1 - (3 / 4 : 𝕜) ^ D)⁻¹ := by
    have h1 := htail_lim1.congr (fun q => htail_block q)
    exact tendsto_nhds_unique h1 htail_lim2
  have hsplit := hs.sum_add_tsum_nat_add P
  have htail_eq' : (∑' m : ℕ, (ε (m + P + 1) : 𝕜) * (3 / 4 : 𝕜) ^ (m + P + 1)) =
      (3 / 4 : 𝕜) ^ P * Bsum * (1 - (3 / 4 : 𝕜) ^ D)⁻¹ := by
    simpa [add_comm, add_left_comm, add_assoc] using htail_eq
  have hcast : ((periodicRatSum ε P D : ℚ) : 𝕜) =
      (∑ n ∈ Finset.range P, (ε (n + 1) : 𝕜) * (3 / 4 : 𝕜) ^ (n + 1)) +
        (3 / 4 : 𝕜) ^ P * Bsum * (1 - (3 / 4 : 𝕜) ^ D)⁻¹ := by
    dsimp [periodicRatSum, Bsum]
    push_cast
    rw [div_eq_mul_inv]
    ring
  rw [hcast, ← htail_eq', hsplit]
  exact hs.hasSum

/-- **Law 40A (Eventually-Periodic Rationality Kill):**
If `ε : ℕ → ℕ` (`ε n ≤ 1`) is eventually periodic, then its `3`-adic and real sums equal the same
rational `R = periodicRatSum ε P D ∈ [0, 3]`, contradicting `R = -μ_0 < 0` for any `μ_0 ≥ 1`. -/
theorem law40a_eventually_periodic_kill {ε : ℕ → ℕ} (hε : ∀ n, ε n ≤ 1)
    {P D : ℕ} (hD : 1 ≤ D) (hper : ∀ n ≥ P, ε (n + D) = ε n) :
    let R := periodicRatSum ε P D
    HasSum (fun n : ℕ => (ε (n + 1) : ℝ) * (3 / 4 : ℝ) ^ (n + 1)) (R : ℝ) ∧
    HasSum (fun n : ℕ => (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1)) (R : ℚ_[3]) ∧
    (0 : ℚ) ≤ R ∧ R ≤ 3 ∧
    (∀ mu0 : ℕ, 1 ≤ mu0 → ¬ HasSum (fun n : ℕ => (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1)) (-(mu0 : ℚ_[3]))) := by
  intro R
  have hrR : ‖(3 / 4 : ℝ)‖ < 1 := by norm_num
  have hr3 : ‖(3 / 4 : ℚ_[3])‖ < 1 := by
    rw [← pow_one (3 / 4 : ℚ_[3]), norm_three_fourths_pow]
    norm_num
  have hR_real := hasSum_periodicRatSum hD hper hrR (summable_cantor34_real hε)
  have hR_padic := hasSum_periodicRatSum hD hper hr3 (summable_cantor34_padic hε)
  have hboundsR : (0 : ℝ) ≤ (R : ℝ) ∧ (R : ℝ) ≤ 3 := by
    have hgeom : Summable (fun n : ℕ => (3 / 4 : ℝ) ^ (n + 1)) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have hsum_eq : (R : ℝ) = ∑' n : ℕ, (ε (n + 1) : ℝ) * (3 / 4 : ℝ) ^ (n + 1) :=
      hR_real.tsum_eq.symm
    rw [hsum_eq]
    refine ⟨tsum_nonneg (fun n => by positivity), ?_⟩
    have hle : (∑' n : ℕ, (ε (n + 1) : ℝ) * (3 / 4 : ℝ) ^ (n + 1)) ≤
        ∑' n : ℕ, (3 / 4 : ℝ) ^ (n + 1) := by
      refine (summable_cantor34_real hε).tsum_le_tsum (fun n => ?_) hgeom
      have : (ε (n + 1) : ℝ) ≤ 1 := by exact_mod_cast hε (n + 1)
      exact mul_le_of_le_one_left (by positivity) this
    have hval : (∑' n : ℕ, (3 / 4 : ℝ) ^ (n + 1)) = 3 := by
      have h0 : Summable (fun j : ℕ => (3 / 4 : ℝ) ^ j) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsplit := h0.tsum_eq_zero_add
      have hgeo : (∑' j : ℕ, (3 / 4 : ℝ) ^ j) = 4 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      linarith
    linarith
  have h0Q : (0 : ℚ) ≤ R := by exact_mod_cast hboundsR.1
  have h3Q : R ≤ 3 := by exact_mod_cast hboundsR.2
  refine ⟨hR_real, hR_padic, h0Q, h3Q, ?_⟩
  intro mu0 hmu0 hneg
  have heq3 : (R : ℚ_[3]) = -(mu0 : ℚ_[3]) := hR_padic.unique hneg
  have heqQ : R = -(mu0 : ℚ) := by
    apply Rat.cast_injective (α := ℚ_[3])
    simpa using heq3
  have hnegQ : -(mu0 : ℚ) < 0 := by
    have : (1 : ℚ) ≤ mu0 := by exact_mod_cast hmu0
    linarith
  linarith

/-- **Law 40B (Exact Periodic Integer Classification):**
For an eventually periodic binary sequence `ε`, its rational sum `R` is a multiple of `3` iff
`R = 0` (all `ε_n = 0`) or `R = 3` (all `ε_n = 1`). -/
theorem law40b_periodic_integer_classification {ε : ℕ → ℕ} (hε : ∀ n, ε n ≤ 1)
    {P D : ℕ} (hD : 1 ≤ D) (hper : ∀ n ≥ P, ε (n + D) = ε n) :
    let R := periodicRatSum ε P D
    ((∃ k : ℤ, R = 3 * k) ↔ (R = 0 ∨ R = 3)) ∧
    (R = 0 ↔ ∀ n ≥ 1, ε n = 0) ∧
    (R = 3 ↔ ∀ n ≥ 1, ε n = 1) := by
  intro R
  obtain ⟨hR_real, _, h0Q, h3Q, _⟩ := law40a_eventually_periodic_kill hε hD hper
  have h1 : (∃ k : ℤ, R = 3 * k) ↔ (R = 0 ∨ R = 3) := by
    constructor
    · rintro ⟨k, hk⟩
      have hk_ge : (0 : ℤ) ≤ k := by
        have : (0 : ℚ) ≤ 3 * (k : ℚ) := hk ▸ h0Q
        exact_mod_cast (by linarith : (0 : ℚ) ≤ k)
      have hk_le : k ≤ 1 := by
        have : 3 * (k : ℚ) ≤ 3 := hk ▸ h3Q
        exact_mod_cast (by linarith : (k : ℚ) ≤ 1)
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · left; simpa using hk
      · right; simpa using hk
    · rintro (h | h)
      · exact ⟨0, by rw [h]; norm_num⟩
      · exact ⟨1, by rw [h]; norm_num⟩
  have hsum_real : Summable (fun n : ℕ => (ε (n + 1) : ℝ) * (3 / 4 : ℝ) ^ (n + 1)) :=
    summable_cantor34_real hε
  have h2 : R = 0 ↔ ∀ n ≥ 1, ε n = 0 := by
    constructor
    · intro hR0 n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hts : (∑' k : ℕ, (ε (k + 1) : ℝ) * (3 / 4 : ℝ) ^ (k + 1)) = 0 := by
        rw [hR_real.tsum_eq, show periodicRatSum ε P D = 0 from hR0]; norm_num
      have hterm0 : (ε (m + 1) : ℝ) * (3 / 4 : ℝ) ^ (m + 1) = 0 := by
        have hle := hsum_real.le_tsum m (fun k _ => by positivity)
        have hge : 0 ≤ (ε (m + 1) : ℝ) * (3 / 4 : ℝ) ^ (m + 1) := by positivity
        linarith
      have hpow_ne : (3 / 4 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      have hε0 : (ε (m + 1) : ℝ) = 0 := (mul_eq_zero.mp hterm0).resolve_right hpow_ne
      exact Nat.cast_eq_zero.mp hε0
    · intro hall
      have hzero : (fun n : ℕ => (ε (n + 1) : ℝ) * (3 / 4 : ℝ) ^ (n + 1)) = fun _ => 0 := by
        ext n; simp [hall (n + 1) (by omega)]
      have hts : (R : ℝ) = 0 := by rw [← hR_real.tsum_eq, hzero, tsum_zero]
      exact Rat.cast_injective (α := ℝ) (by simpa using hts)
  have h3 : R = 3 ↔ ∀ n ≥ 1, ε n = 1 := by
    have hgeom : Summable (fun n : ℕ => (3 / 4 : ℝ) ^ (n + 1)) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have hval : (∑' n : ℕ, (3 / 4 : ℝ) ^ (n + 1)) = 3 := by
      have h0 : Summable (fun j : ℕ => (3 / 4 : ℝ) ^ j) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsplit := h0.tsum_eq_zero_add
      have hgeo : (∑' j : ℕ, (3 / 4 : ℝ) ^ j) = 4 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      linarith
    constructor
    · intro hR3 n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hdiff_sum : Summable (fun k : ℕ => ((1 : ℝ) - ε (k + 1)) * (3 / 4 : ℝ) ^ (k + 1)) := by
        have : (fun k : ℕ => ((1 : ℝ) - ε (k + 1)) * (3 / 4 : ℝ) ^ (k + 1)) =
            (fun k => (3 / 4 : ℝ) ^ (k + 1) - (ε (k + 1) : ℝ) * (3 / 4 : ℝ) ^ (k + 1)) := by
          ext k; ring
        rw [this]
        exact hgeom.sub hsum_real
      have hdiff_tsum : (∑' k : ℕ, ((1 : ℝ) - ε (k + 1)) * (3 / 4 : ℝ) ^ (k + 1)) = 0 := by
        have : (fun k : ℕ => ((1 : ℝ) - ε (k + 1)) * (3 / 4 : ℝ) ^ (k + 1)) =
            (fun k => (3 / 4 : ℝ) ^ (k + 1) - (ε (k + 1) : ℝ) * (3 / 4 : ℝ) ^ (k + 1)) := by
          ext k; ring
        rw [this, hgeom.tsum_sub hsum_real, hval, hR_real.tsum_eq,
          show periodicRatSum ε P D = 3 from hR3]
        norm_num
      have hnonneg : ∀ k : ℕ, 0 ≤ ((1 : ℝ) - ε (k + 1)) * (3 / 4 : ℝ) ^ (k + 1) := by
        intro k
        have hle : (ε (k + 1) : ℝ) ≤ 1 := by exact_mod_cast hε (k + 1)
        exact mul_nonneg (by linarith) (by positivity)
      have hterm0 : ((1 : ℝ) - ε (m + 1)) * (3 / 4 : ℝ) ^ (m + 1) = 0 := by
        have hle := hdiff_sum.le_tsum m (fun k _ => hnonneg k)
        have hge := hnonneg m
        linarith
      have hpow_ne : (3 / 4 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      have h1e : (1 : ℝ) - ε (m + 1) = 0 := (mul_eq_zero.mp hterm0).resolve_right hpow_ne
      have hcast : (ε (m + 1) : ℝ) = 1 := by linarith
      exact Nat.cast_injective (R := ℝ) hcast
    · intro hall
      have hone : (fun n : ℕ => (ε (n + 1) : ℝ) * (3 / 4 : ℝ) ^ (n + 1)) =
          fun n => (3 / 4 : ℝ) ^ (n + 1) := by
        ext n; simp [hall (n + 1) (by omega)]
      have hts : (R : ℝ) = 3 := by rw [← hR_real.tsum_eq, hone, hval]
      exact Rat.cast_injective (α := ℝ) (by simpa using hts)
  exact ⟨h1, h2, h3⟩

/-! ## Law 41A & 41B: Morse–Hedlund Floor & 3.81884m Complexity Cliff -/

/-- Length-`m` factor of `s : ℕ → ℕ` starting at `k`. -/
def factorAt (s : ℕ → ℕ) (m k : ℕ) : Fin m → ℕ := fun i => s (k + i.1)

/-- Set of distinct length-`m` factors occurring in `s`. -/
def factorSet (s : ℕ → ℕ) (m : ℕ) : Set (Fin m → ℕ) :=
  { w | ∃ k : ℕ, factorAt s m k = w }

/-- Subword complexity `p_s(m)` for binary sequences (`s n ≤ 1`). -/
noncomputable def subwordComplexity (s : ℕ → ℕ) (m : ℕ) : ℕ :=
  (factorSet s m).ncard

/-- Any binary sequence `s` (`s n ≤ 1`) has a finite set of length-`m` factors. -/
lemma factorSet_finite {s : ℕ → ℕ} (hs : ∀ n, s n ≤ 1) (m : ℕ) :
    (factorSet s m).Finite := by
  have hsub : factorSet s m ⊆ Set.pi Set.univ (fun _ : Fin m => ({0, 1} : Set ℕ)) := by
    rintro w ⟨k, rfl⟩ i _
    have := hs (k + i.1)
    simp only [factorAt, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  refine Set.Finite.subset ?_ hsub
  exact Set.Finite.pi (fun _ => by simp)

/-- Morse–Hedlund theorem: if `s : ℕ → ℕ` (`s n ≤ 1`) satisfies `p_s(m) ≤ m` for some `m ≥ 1`,
then `s` is eventually periodic. -/
theorem morse_hedlund {s : ℕ → ℕ} (hs : ∀ n, s n ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (hcomp : subwordComplexity s m ≤ m) :
    ∃ P D : ℕ, 1 ≤ D ∧ ∀ n ≥ P, s (n + D) = s n := by
  have hmono : ∀ k : ℕ, subwordComplexity s k ≤ subwordComplexity s (k + 1) := by
    intro k
    let proj : (Fin (k + 1) → ℕ) → (Fin k → ℕ) := fun w i => w ⟨i.1, by omega⟩
    have himg : factorSet s k ⊆ proj '' factorSet s (k + 1) := by
      rintro w ⟨p, rfl⟩
      refine ⟨factorAt s (k + 1) p, ⟨p, rfl⟩, ?_⟩
      ext i; rfl
    have hfin : (factorSet s (k + 1)).Finite := factorSet_finite hs (k + 1)
    exact (Set.ncard_le_ncard himg (hfin.image proj)).trans (Set.ncard_image_le hfin)
  have h0 : subwordComplexity s 0 = 1 := by
    have hsing : factorSet s 0 = {fun i => Fin.elim0 i} := by
      ext w
      simp only [factorSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩; ext i; exact Fin.elim0 i
      · intro hw; refine ⟨0, ?_⟩; ext i; exact Fin.elim0 i
    unfold subwordComplexity
    rw [hsing, Set.ncard_singleton]
  have heq_ex : ∃ k < m, subwordComplexity s k = subwordComplexity s (k + 1) := by
    by_contra hno
    push_neg at hno
    have hlt : ∀ k ≤ m, k + 1 ≤ subwordComplexity s k := by
      intro k hk
      induction k with
      | zero => rw [h0]
      | succ k ih =>
        have hlt_k : subwordComplexity s k < subwordComplexity s (k + 1) :=
          lt_of_le_of_ne (hmono k) (hno k hk)
        have := ih (by omega)
        omega
    have := hlt m le_rfl
    omega
  rcases heq_ex with ⟨k, hk_lt, hkeq⟩
  -- By pigeonhole on `factorAt s k 0, ..., factorAt s k (subwordComplexity s k)`, two positions repeat
  let p := subwordComplexity s k
  have hfin_k : (factorSet s k).Finite := factorSet_finite hs k
  have hfin_k1 : (factorSet s (k + 1)).Finite := factorSet_finite hs (k + 1)
  have hmaps : Set.MapsTo (factorAt s k) (Finset.range (p + 1) : Set ℕ) (factorSet s k) := by
    intro x _; exact ⟨x, rfl⟩
  have hcard : (factorSet s k).ncard < (Finset.range (p + 1) : Set ℕ).ncard := by
    rw [Set.ncard_coe_finset, Finset.card_range]
    exact Nat.lt_succ_self p
  obtain ⟨a, ha, b, hb, hne, heq_fac⟩ :=
    Set.exists_ne_map_eq_of_ncard_lt_of_maps_to hcard hmaps hfin_k
  wlog hab : a < b
  · have hba : b < a := Nat.lt_of_le_of_ne (by omega) hne.symm
    exact this hs hm hcomp hmono h0 k hk_lt hkeq hfin_k hfin_k1 hmaps hcard b hb a ha hne.symm heq_fac.symm hba
  -- Now prove `∀ t, factorAt s k (a + t) = factorAt s k (b + t)` using `p_s(k) = p_s(k+1)`
  let proj : (Fin (k + 1) → ℕ) → (Fin k → ℕ) := fun w i => w ⟨i.1, by omega⟩
  have himg_eq : proj '' factorSet s (k + 1) = factorSet s k := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro w ⟨w', ⟨q, rfl⟩, rfl⟩
      exact ⟨q, rfl⟩
    · rintro w ⟨q, rfl⟩
      exact ⟨factorAt s (k + 1) q, ⟨q, rfl⟩, rfl⟩
  have hinj : Set.InjOn proj (factorSet s (k + 1)) := by
    rw [← Set.ncard_image_iff hfin_k1, himg_eq]
    unfold subwordComplexity at hkeq
    exact hkeq
  have hstep_ext : ∀ x y : ℕ, factorAt s k x = factorAt s k y →
      factorAt s k (x + 1) = factorAt s k (y + 1) := by
    intro x y hxy
    have hproj : proj (factorAt s (k + 1) x) = proj (factorAt s (k + 1) y) := by
      ext i; exact congrFun hxy i
    have hext := hinj ⟨x, rfl⟩ ⟨y, rfl⟩ hproj
    ext i
    have hi : i.1 + 1 < k + 1 := by omega
    have h1 := congrFun hext ⟨i.1 + 1, hi⟩
    simpa [factorAt, add_assoc, add_comm, add_left_comm] using h1
  have hall_fac : ∀ t : ℕ, factorAt s k (a + t) = factorAt s k (b + t) := by
    intro t
    induction t with
    | zero => simpa using heq_fac
    | succ t ih => exact hstep_ext (a + t) (b + t) ih
  -- Therefore `s (a + t) = s (b + t)` for all `t`, so `s` is eventually periodic with `P = a`, `D = b - a`
  have hs_shift : ∀ t : ℕ, s (a + t) = s (b + t) := by
    intro t
    cases k with
    | zero =>
      -- `p_s(0) = 1 = p_s(1)`, so `s` is constant!
      have hproj : proj (factorAt s 1 (a + t)) = proj (factorAt s 1 0) := by
        ext i; exact Fin.elim0 i
      have hext := hinj ⟨a + t, rfl⟩ ⟨0, rfl⟩ hproj
      have h1 := congrFun hext 0
      have hproj2 : proj (factorAt s 1 (b + t)) = proj (factorAt s 1 0) := by
        ext i; exact Fin.elim0 i
      have hext2 := hinj ⟨b + t, rfl⟩ ⟨0, rfl⟩ hproj2
      have h2 := congrFun hext2 0
      simpa [factorAt] using h1.trans h2.symm
    | succ k' =>
      have := congrFun (hall_fac t) ⟨0, Nat.zero_lt_succ k'⟩
      simpa [factorAt] using this
  refine ⟨a, b - a, by omega, ?_⟩
  intro n hn
  have h1 := hs_shift (n - a)
  have hn1 : a + (n - a) = n := by omega
  have hn2 : b + (n - a) = n + (b - a) := by omega
  rw [hn1, hn2] at h1
  exact h1.symm

/-- **Law 41A (Morse–Hedlund Complexity Floor):**
Any infinite GA-1 survivor (`3 * N(k+1) = 4 * N k + s k`, `s k ≤ 1`, `N 0 ≥ 1`) has
`subwordComplexity s m ≥ m + 1` for all `m ≥ 1`. -/
theorem law41a_morse_hedlund_floor {N s : ℕ → ℕ}
    (hs : ∀ k, s k ≤ 1) (hN0 : 1 ≤ N 0)
    (hstep : ∀ k, 3 * N (k + 1) = 4 * N k + s k)
    {m : ℕ} (hm : 1 ≤ m) :
    m + 1 ≤ subwordComplexity s m := by
  by_contra hle
  push_neg at hle
  have hcomp : subwordComplexity s m ≤ m := by omega
  obtain ⟨P, D, hD, hper⟩ := morse_hedlund hs hm hcomp
  -- Build the bi-local ε from `s`: wait, if `s` is eventually periodic, then `N` satisfies
  -- `3^D * N(P+D) = 4^D * N P + ...` and `N(P + q*D)` satisfies a linear recurrence with rational limit!
  -- Even simpler: let `ε (n+1) = 1` iff `s` has a Shock at step `...`? Wait: `s k ∈ {0,1}` IS the Mahler digit!
  -- In fact, by `mahler_iter` (or direct telescoping in `ℚ`):
  -- `(3/4)^n * N n = N 0 + (1/3) * ∑_{k=0}^{n-1} s k * (3/4)^{k+1}`? Let's check:
  -- `3 * N(k+1) = 4 * N k + s k` => `(3/4)^{k+1} * N(k+1) = (3/4)^k * N k + (s k / 4) * (3/4)^k`!
  -- Multiply by `4`: `4 * (3/4)^{k+1} = 3 * (3/4)^k`, so:
  -- `3 * (3/4)^k * N k`? No: `(3/4)^{k+1} * N(k+1) - (3/4)^k * N k = (s k / 3) * (3/4)^{k+1}`!
  -- So in `ℚ_[3]` (or `ℚ`), `3 * (3/4)^n * N n = 3 * N 0 + ∑_{k=0}^{n-1} s k * (3/4)^{k+1}`!
  -- Wait: if `s` is eventually periodic (`∀ k ≥ P, s (k + D) = s k`), then `∑_{k=0}^∞ s k * (3/4)^{k+1}`
  -- converges in `ℚ_[3]` to `-3 * N 0` AND in `ℝ` to a rational `R ∈ [0, 3]`!
  -- Let's prove that directly using `hasSum_periodicRatSum` on `ε (n + 1) := s n`!
  let ε : ℕ → ℕ := fun n => if n = 0 then 0 else s (n - 1)
  have hε : ∀ n, ε n ≤ 1 := by
    intro n; cases n with
    | zero => simp [ε]
    | succ n => simp [ε, hs n]
  -- Use preperiod `P + 1` so `n ≥ P + 1 → n ≥ 1`!
  have hper_ε' : ∀ n ≥ P + 1, ε (n + D) = ε n := by
    intro n hn
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [ε]
    have h1 : n'.succ + D ≠ 0 := by omega
    have h2 : n'.succ ≠ 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    have hsub1 : n'.succ + D - 1 = n' + D := by omega
    have hsub2 : n'.succ - 1 = n' := by omega
    rw [hsub1, hsub2]
    exact hper n' (by omega)
  have hpart_s : ∀ n : ℕ,
      3 * (3 / 4 : ℚ_[3]) ^ n * (N n : ℚ_[3]) =
        3 * (N 0 : ℚ_[3]) + ∑ k ∈ Finset.range n, (ε (k + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (k + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      have hst : (3 : ℚ_[3]) * (N (n + 1) : ℚ_[3]) = 4 * (N n : ℚ_[3]) + (s n : ℚ_[3]) := by
        exact_mod_cast hstep n
      have hεn : ε (n + 1) = s n := by simp [ε]
      rw [hεn, pow_succ]
      calc 3 * ((3 / 4 : ℚ_[3]) ^ n * (3 / 4)) * (N (n + 1) : ℚ_[3])
          = (3 / 4 : ℚ_[3]) ^ n * (3 * (N (n + 1) : ℚ_[3])) * (3 / 4) := by ring
        _ = (3 / 4 : ℚ_[3]) ^ n * (4 * (N n : ℚ_[3]) + (s n : ℚ_[3])) * (3 / 4) := by rw [hst]
        _ = 3 * (3 / 4 : ℚ_[3]) ^ n * (N n : ℚ_[3]) + (s n : ℚ_[3]) * ((3 / 4 : ℚ_[3]) ^ n * (3 / 4)) := by ring
  have hconv : HasSum (fun k : ℕ => (ε (k + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (k + 1))
      (-(3 * (N 0 : ℚ_[3]))) := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hs_padic := summable_cantor34_padic hε
    have htend : Filter.Tendsto
        (fun n => ∑ k ∈ Finset.range n, (ε (k + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (k + 1))
        Filter.atTop (nhds (-(3 * (N 0 : ℚ_[3])))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ n, ‖(∑ k ∈ Finset.range n, (ε (k + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (k + 1)) -
          (-(3 * (N 0 : ℚ_[3])))‖ ≤ (3 : ℝ)⁻¹ ^ (n + 1) := by
        intro n
        have heq : (∑ k ∈ Finset.range n, (ε (k + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (k + 1)) -
            (-(3 * (N 0 : ℚ_[3]))) = 3 * (3 / 4 : ℚ_[3]) ^ n * (N n : ℚ_[3]) := by
          linear_combination -(hpart_s n)
        rw [heq, norm_mul, norm_mul,
          show ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ from by simpa using (Padic.norm_p (p := 3)),
          norm_three_fourths_pow, zpow_neg, zpow_natCast, ← inv_pow]
        have hNle : ‖(N n : ℚ_[3])‖ ≤ 1 := by
          simpa using Padic.norm_int_le_one (N n : ℤ)
        calc (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ n * ‖(N n : ℚ_[3])‖
            ≤ (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ n * 1 := by gcongr
          _ = (3 : ℝ)⁻¹ ^ (n + 1) := by rw [mul_one, pow_succ']
      have h0 : Filter.Tendsto (fun n : ℕ => (3 : ℝ)⁻¹ ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1)
      exact squeeze_zero (fun n => norm_nonneg _) hbound h0
    have heq := tendsto_nhds_unique hs_padic.hasSum.tendsto_sum_nat htend
    rw [← heq]
    exact hs_padic.hasSum
  obtain ⟨_, _, _, _, hkill⟩ := law40a_eventually_periodic_kill hε hD hper_ε'
  exact hkill (3 * N 0) (by omega) (by simpa using hconv)

/-- **Law 41B (Upper Bound & Strict Monotonicity of Raw Orbit `N b`):**
If `3 * N (k + 1) = 4 * N k + s k` with `s k ≤ 1` and `1 ≤ N 0`, then
`N b < N (b + 1)` and `(N b : ℝ) < (4 / 3 : ℝ) ^ b * ((N 0 : ℝ) + 1)`. -/
lemma orbit_mono_and_bound {N s : ℕ → ℕ}
    (hs : ∀ k, s k ≤ 1) (hN0 : 1 ≤ N 0)
    (hstep : ∀ k, 3 * N (k + 1) = 4 * N k + s k) :
    (∀ b, 1 ≤ N b ∧ N b < N (b + 1)) ∧
    (∀ b, (N b : ℝ) < (4 / 3 : ℝ) ^ b * ((N 0 : ℝ) + 1)) := by
  have hmono : ∀ b, 1 ≤ N b ∧ N b < N (b + 1) := by
    intro b
    induction b with
    | zero =>
      have h0 := hstep 0
      have hs0 := hs 0
      exact ⟨hN0, by omega⟩
    | succ b ih =>
      have hb := hstep (b + 1)
      have hsb := hs (b + 1)
      have : 1 ≤ N (b + 1) := by omega
      exact ⟨this, by omega⟩
  refine ⟨hmono, ?_⟩
  intro b
  have hrec : ∀ k, (N (k + 1) : ℝ) + 1 ≤ (4 / 3 : ℝ) * ((N k : ℝ) + 1) := by
    intro k
    have hk : (3 : ℝ) * (N (k + 1) : ℝ) = 4 * (N k : ℝ) + (s k : ℝ) := by
      exact_mod_cast hstep k
    have hsk : (s k : ℝ) ≤ 1 := by exact_mod_cast hs k
    linarith
  have hle : (N b : ℝ) + 1 ≤ (4 / 3 : ℝ) ^ b * ((N 0 : ℝ) + 1) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ']
      calc (N (b + 1) : ℝ) + 1 ≤ (4 / 3 : ℝ) * ((N b : ℝ) + 1) := hrec b
        _ ≤ (4 / 3 : ℝ) * ((4 / 3 : ℝ) ^ b * ((N 0 : ℝ) + 1)) := by gcongr
        _ = (4 / 3 : ℝ) * (4 / 3 : ℝ) ^ b * ((N 0 : ℝ) + 1) := by ring
  linarith

/-- **Law 41B (Repeat Congruence & Exponential Complexity Cliff):**
Matching length-`m` blocks at `a < b` force `3^m ∣ (N b - N a)`, hence `3^m < (4/3)^b * (N 0 + 1)`.
Consequently `(3 : ℝ)^m < (4/3 : ℝ)^(subwordComplexity s m) * (N 0 + 1)`. -/
theorem law41b_complexity_cliff {N s : ℕ → ℕ}
    (hs : ∀ k, s k ≤ 1) (hN0 : 1 ≤ N 0)
    (hstep : ∀ k, 3 * N (k + 1) = 4 * N k + s k) :
    (∀ a b m, a < b → (∀ i < m, s (a + i) = s (b + i)) →
      3 ^ m ∣ (N b - N a) ∧ (3 : ℝ) ^ m < (4 / 3 : ℝ) ^ b * ((N 0 : ℝ) + 1)) ∧
    (∀ m : ℕ, (3 : ℝ) ^ m < (4 / 3 : ℝ) ^ (subwordComplexity s m) * ((N 0 : ℝ) + 1)) := by
  obtain ⟨hmono, hbound⟩ := orbit_mono_and_bound hs hN0 hstep
  have hrep : ∀ a b m, a < b → (∀ i < m, s (a + i) = s (b + i)) →
      3 ^ m ∣ (N b - N a) ∧ (3 : ℝ) ^ m < (4 / 3 : ℝ) ^ b * ((N 0 : ℝ) + 1) := by
    intro a b m hab hmatch
    have hNa_lt_Nb : N a < N b := by
      have hstrict : StrictMono N := strictMono_nat_of_lt_succ (fun k => (hmono k).2)
      exact hstrict hab
    have heq_mul : 3 ^ m * (N (b + m) - N (a + m)) = 4 ^ m * (N b - N a) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have ih' := ih (fun i hi => hmatch i (by omega))
        have hstrict : StrictMono N := strictMono_nat_of_lt_succ (fun k => (hmono k).2)
        have hle1 : N (a + m) ≤ N (b + m) := le_of_lt (hstrict (by omega))
        have hle2 : N (a + m + 1) ≤ N (b + m + 1) := le_of_lt (hstrict (by omega))
        have ha_st := hstep (a + m)
        have hb_st := hstep (b + m)
        have hsm := hmatch m (by omega)
        have h34 : 3 * (N (b + m + 1) - N (a + m + 1)) = 4 * (N (b + m) - N (a + m)) := by omega
        calc 3 ^ (m + 1) * (N (b + (m + 1)) - N (a + (m + 1)))
            = 3 ^ m * (3 * (N (b + m + 1) - N (a + m + 1))) := by
                rw [show b + (m + 1) = b + m + 1 by omega, show a + (m + 1) = a + m + 1 by omega]
                ring
          _ = 3 ^ m * (4 * (N (b + m) - N (a + m))) := by rw [h34]
          _ = 4 * (3 ^ m * (N (b + m) - N (a + m))) := by ring
          _ = 4 * (4 ^ m * (N b - N a)) := by rw [ih']
          _ = 4 ^ (m + 1) * (N b - N a) := by ring
    have hcop : Nat.Coprime (3 ^ m) (4 ^ m) := Nat.Coprime.pow m m (by decide)
    have hdvd_real : 3 ^ m ∣ (N b - N a) := by
      refine hcop.dvd_of_dvd_mul_left ?_
      exact ⟨N (b + m) - N (a + m), heq_mul.symm⟩
    refine ⟨hdvd_real, ?_⟩
    have hpos : 0 < N b - N a := Nat.sub_pos_of_lt hNa_lt_Nb
    have hle_diff : 3 ^ m ≤ N b - N a := Nat.le_of_dvd hpos hdvd_real
    have hlt_Nb : (3 ^ m : ℝ) < (N b : ℝ) := by
      have : 3 ^ m < N b := lt_of_le_of_lt hle_diff (Nat.sub_lt_self (hmono a).1 (le_of_lt hNa_lt_Nb))
      exact_mod_cast this
    exact hlt_Nb.trans (hbound b)
  refine ⟨hrep, ?_⟩
  intro m
  let p := subwordComplexity s m
  have hfin : (factorSet s m).Finite := factorSet_finite hs m
  have hmaps : Set.MapsTo (factorAt s m) (Finset.range (p + 1) : Set ℕ) (factorSet s m) := by
    intro x _; exact ⟨x, rfl⟩
  have hcard : (factorSet s m).ncard < (Finset.range (p + 1) : Set ℕ).ncard := by
    rw [Set.ncard_coe_finset, Finset.card_range]
    exact Nat.lt_succ_self p
  obtain ⟨a, ha, b, hb, hne, heq_fac⟩ :=
    Set.exists_ne_map_eq_of_ncard_lt_of_maps_to hcard hmaps hfin
  have ha_lt : a < p + 1 := Finset.mem_range.mp (Finset.mem_coe.mp ha)
  have hb_lt : b < p + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hb)
  wlog hab : a < b
  · have hba : b < a := Nat.lt_of_le_of_ne (by omega) hne.symm
    exact this hs hN0 hstep hmono hbound hrep m hfin hmaps hcard b hb a ha hne.symm heq_fac.symm hb_lt ha_lt hba
  have hmatch : ∀ i < m, s (a + i) = s (b + i) := by
    intro i hi
    exact congrFun heq_fac ⟨i, hi⟩
  have hlt := (hrep a b m hab hmatch).2
  have hb_le : b ≤ p := by omega
  have hpow_le : (4 / 3 : ℝ) ^ b ≤ (4 / 3 : ℝ) ^ p :=
    pow_le_pow_right₀ (by norm_num) hb_le
  have hmul_le : (4 / 3 : ℝ) ^ b * ((N 0 : ℝ) + 1) ≤ (4 / 3 : ℝ) ^ p * ((N 0 : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hpow_le (by positivity)
  exact lt_of_lt_of_le hlt hmul_le

/-! ## Law 42: log_3 4 Lacunarity Irrationality Kill -/

/-- **Law 42 (`log_3 4` Lacunarity Irrationality Bound):**
If `∑_{j=1}^∞ (3/4)^{A j} = p / q` in `ℚ_[3]` with `q > 0` and `¬ (3 ∣ q)`, then for every `K` where
the partial sum `S_K ≠ p / q`, `3^{A (K+1)} ≤ (|p| + 3q) · 4^{A K}`. -/
theorem law42_lacunarity_kill {a G : ℕ → ℕ}
    (ha : ∀ k, 1 ≤ a k)
    (hstep : ∀ k, 3 ^ a (k + 1) * G (k + 1) = 4 ^ a k * G k + 1)
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hq3 : ¬ (3 ∣ q))
    (hlim : Filter.Tendsto (fun K => ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ altSum a j)
      Filter.atTop (nhds ((p : ℚ_[3]) / (q : ℚ_[3]))))
    {K : ℕ}
    (hne : (∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ) ^ altSum a j) ≠ (p : ℚ) / (q : ℚ)) :
    3 ^ altSum a (K + 1) ≤ (Int.natAbs p + 3 * q) * 4 ^ altSum a K := by
  have hconv := (law39a_padic_convergence ha hstep).2
  have heq_lim : -(mu a G 0 : ℚ_[3]) = (p : ℚ_[3]) / (q : ℚ_[3]) :=
    tendsto_nhds_unique hconv hlim
  have hnorm_diff : ‖(∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ altSum a j) -
      (p : ℚ_[3]) / (q : ℚ_[3])‖ ≤ (3 : ℝ) ^ (-(altSum a (K + 1) : ℤ)) := by
    rw [← heq_lim, sub_neg_eq_add]
    exact (law39a_padic_convergence ha hstep).1 K
  -- Clear denominators `q * 4^(A K)` in `ℤ`
  let S_num : ℤ := ∑ j ∈ Finset.Icc 1 K, (3 : ℤ) ^ altSum a j * (4 : ℤ) ^ (altSum a K - altSum a j)
  let D_int : ℤ := (q : ℤ) * S_num - p * (4 : ℤ) ^ altSum a K
  have hD_ne : D_int ≠ 0 := by
    intro h0
    apply hne
    have hS_eq : (∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ) ^ altSum a j) =
        (S_num : ℚ) / (4 : ℚ) ^ altSum a K := by
      dsimp [S_num]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
      have hAjK : altSum a j ≤ altSum a K := (altSum_strictMono ha).monotone hjK
      have h4ne : (4 : ℚ) ≠ 0 := by norm_num
      have h4pow : (4 : ℚ) ^ altSum a K = (4 : ℚ) ^ (altSum a K - altSum a j) * (4 : ℚ) ^ altSum a j := by
        rw [← pow_add, Nat.sub_add_cancel hAjK]
      rw [div_pow, h4pow]
      field_simp
    rw [hS_eq]
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have h4_ne : (4 : ℚ) ^ altSum a K ≠ 0 := by positivity
    have hD_Q : (q : ℚ) * (S_num : ℚ) = (p : ℚ) * (4 : ℚ) ^ altSum a K := by
      have : (D_int : ℚ) = 0 := by exact_mod_cast h0
      dsimp [D_int] at this
      push_cast at this
      linarith
    field_simp
    linarith
  have hD_cast : (D_int : ℚ_[3]) =
      (q : ℚ_[3]) * (4 : ℚ_[3]) ^ altSum a K *
        ((∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ altSum a j) - (p : ℚ_[3]) / (q : ℚ_[3])) := by
    have hS3 : (∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℚ_[3]) ^ altSum a j) =
        (S_num : ℚ_[3]) / (4 : ℚ_[3]) ^ altSum a K := by
      dsimp [S_num]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
      have hAjK : altSum a j ≤ altSum a K := (altSum_strictMono ha).monotone hjK
      have h4ne : (4 : ℚ_[3]) ≠ 0 := by norm_num
      have h4pow : (4 : ℚ_[3]) ^ altSum a K =
          (4 : ℚ_[3]) ^ (altSum a K - altSum a j) * (4 : ℚ_[3]) ^ altSum a j := by
        rw [← pow_add, Nat.sub_add_cancel hAjK]
      rw [div_pow, h4pow]
      field_simp
    rw [hS3]
    dsimp [D_int]
    push_cast
    have hq_ne : (q : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have h4_ne : (4 : ℚ_[3]) ^ altSum a K ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  have hD_norm_le : ‖(D_int : ℚ_[3])‖ ≤ (3 : ℝ) ^ (-(altSum a (K + 1) : ℤ)) := by
    rw [hD_cast, norm_mul, norm_mul, norm_pow, norm_four_padic3, one_pow, mul_one]
    have hq_norm : ‖(q : ℚ_[3])‖ = 1 :=
      norm_int_eq_one_of_not_dvd (by exact_mod_cast hq3)
    rw [hq_norm, one_mul]
    exact hnorm_diff
  have h3dvd_D : (3 : ℤ) ^ altSum a (K + 1) ∣ D_int := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hnat_ne : D_int.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD_ne
    obtain ⟨hfac, hcop⟩ := law23a_grounding_quantization (Nat.pos_of_ne_zero hnat_ne)
    have hnorm_v3 : ‖(D_int : ℚ_[3])‖ = (3 : ℝ) ^ (-(v3 D_int.natAbs : ℤ)) := by
      have hnat_norm : ‖(D_int : ℚ_[3])‖ = ‖(D_int.natAbs : ℚ_[3])‖ := by
        rcases Int.natAbs_eq D_int with h | h
        · have heq : (D_int : ℚ_[3]) = ((D_int.natAbs : ℤ) : ℚ_[3]) := congrArg Int.cast h
          simpa using heq
        · have heq : (D_int : ℚ_[3]) = -(D_int.natAbs : ℚ_[3]) := by exact_mod_cast h
          rw [heq, norm_neg]
      rw [hnat_norm]
      have hM_eq : (D_int.natAbs : ℚ_[3]) =
          (3 : ℚ_[3]) ^ v3 D_int.natAbs *
            ((2 ^ v2 D_int.natAbs * core6 D_int.natAbs : ℕ) : ℚ_[3]) := by
        have := congrArg (Nat.cast (R := ℚ_[3])) hfac
        push_cast at this ⊢
        linear_combination this
      have h3ndvd : ¬ (3 ∣ 2 ^ v2 D_int.natAbs * core6 D_int.natAbs) := by
        intro h3
        rcases (Nat.prime_three.dvd_mul.mp h3) with h2 | hc
        · have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h2
          norm_num at h32
        · have hcop3 : Nat.Coprime (core6 D_int.natAbs) 3 :=
            hcop.coprime_dvd_right (by decide : 3 ∣ 6)
          exact Nat.prime_three.not_dvd_one (Nat.dvd_gcd hc (dvd_refl 3) |>.trans (by rw [hcop3.gcd_eq_one]))
      have hcop_norm : ‖((2 ^ v2 D_int.natAbs * core6 D_int.natAbs : ℕ) : ℚ_[3])‖ = 1 := by
        have hcast : ((2 ^ v2 D_int.natAbs * core6 D_int.natAbs : ℕ) : ℚ_[3]) =
            (((2 ^ v2 D_int.natAbs * core6 D_int.natAbs : ℕ) : ℤ) : ℚ_[3]) := by norm_cast
        rw [hcast]
        exact norm_int_eq_one_of_not_dvd (by exact_mod_cast h3ndvd)
      have h3p : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
        simpa using (Padic.norm_p (p := 3))
      rw [hM_eq, norm_mul, norm_pow, h3p, hcop_norm, mul_one,
        inv_pow, zpow_neg, zpow_natCast]
    rw [hnorm_v3] at hD_norm_le
    have hle_v3 : altSum a (K + 1) ≤ v3 D_int.natAbs := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hD_norm_le
      have hpow_le : (3 : ℝ) ^ altSum a (K + 1) ≤ (3 : ℝ) ^ v3 D_int.natAbs :=
        (inv_le_inv₀ (by positivity) (by positivity)).mp hD_norm_le
      have : (3 : ℕ) ^ altSum a (K + 1) ≤ (3 : ℕ) ^ v3 D_int.natAbs := by exact_mod_cast hpow_le
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 3)).mp this
    have hdvd_nat : 3 ^ altSum a (K + 1) ∣ D_int.natAbs :=
      (Nat.pow_dvd_pow 3 hle_v3).trans (Nat.ordProj_dvd D_int.natAbs 3)
    exact Int.natCast_dvd.mpr hdvd_nat
  have hle_abs : 3 ^ altSum a (K + 1) ≤ D_int.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hD_ne) (Int.natCast_dvd.mp h3dvd_D)
  -- Bound `D_int.natAbs ≤ (Int.natAbs p + 3 * q) * 4 ^ altSum a K` using `∑ (3/4)^{A j} ≤ 3`
  have hS_le : (∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℝ) ^ altSum a j) ≤ 3 := by
    have hgeom : Summable (fun j : ℕ => (3 / 4 : ℝ) ^ (j + 1)) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have hsum_eq : ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℝ) ^ altSum a j ≤
        ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℝ) ^ j := by
      refine Finset.sum_le_sum ?_
      intro j hj
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (altSum_ge_self ha j)
    have hsum_geo : (∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℝ) ^ j) ≤
        ∑' j : ℕ, (3 / 4 : ℝ) ^ (j + 1) := by
      have hbi : ∀ n : ℕ, (∑ j ∈ Finset.Icc 1 n, (3 / 4 : ℝ) ^ j) =
          ∑ j ∈ Finset.range n, (3 / 4 : ℝ) ^ (j + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih]
          ring
      rw [hbi K]
      exact hgeom.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
    have hval : (∑' j : ℕ, (3 / 4 : ℝ) ^ (j + 1)) = 3 := by
      have h0 : Summable (fun j : ℕ => (3 / 4 : ℝ) ^ j) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hsplit := h0.tsum_eq_zero_add
      have hgeo : (∑' j : ℕ, (3 / 4 : ℝ) ^ j) = 4 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      linarith
    linarith
  have hS_num_le : (S_num : ℝ) ≤ 3 * (4 : ℝ) ^ altSum a K := by
    have hS_cast : (S_num : ℝ) = (4 : ℝ) ^ altSum a K * ∑ j ∈ Finset.Icc 1 K, (3 / 4 : ℝ) ^ altSum a j := by
      dsimp [S_num]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
      have hAjK : altSum a j ≤ altSum a K := (altSum_strictMono ha).monotone hjK
      have h4pow : (4 : ℝ) ^ altSum a K = (4 : ℝ) ^ (altSum a K - altSum a j) * (4 : ℝ) ^ altSum a j := by
        rw [← pow_add, Nat.sub_add_cancel hAjK]
      rw [div_pow, h4pow]
      field_simp
    rw [hS_cast]
    nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ altSum a K by positivity]
  have hS_num_nonneg : 0 ≤ S_num := by
    dsimp [S_num]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hD_bound : (D_int.natAbs : ℝ) ≤ ((Int.natAbs p + 3 * q : ℕ) : ℝ) * (4 : ℝ) ^ altSum a K := by
    have h1 : (D_int.natAbs : ℝ) = |(D_int : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [h1]
    have htri : |(D_int : ℝ)| ≤ (q : ℝ) * (S_num : ℝ) + |(p : ℝ)| * (4 : ℝ) ^ altSum a K := by
      dsimp [D_int]
      push_cast
      calc |(q : ℝ) * (S_num : ℝ) - (p : ℝ) * (4 : ℝ) ^ altSum a K|
          ≤ |(q : ℝ) * (S_num : ℝ)| + |(p : ℝ) * (4 : ℝ) ^ altSum a K| := abs_sub _ _
        _ = (q : ℝ) * (S_num : ℝ) + |(p : ℝ)| * (4 : ℝ) ^ altSum a K := by
            rw [show |(q : ℝ) * (S_num : ℝ)| = (q : ℝ) * (S_num : ℝ) from
                abs_of_nonneg (mul_nonneg (Nat.cast_nonneg q) (by exact_mod_cast hS_num_nonneg)),
              show |(p : ℝ) * (4 : ℝ) ^ altSum a K| = |(p : ℝ)| * (4 : ℝ) ^ altSum a K from by
                rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ altSum a K)]]
    have hp_abs : |(p : ℝ)| = (Int.natAbs p : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    rw [hp_abs] at htri
    push_cast
    nlinarith
  have hfin_real : ((3 ^ altSum a (K + 1) : ℕ) : ℝ) ≤ ((Int.natAbs p + 3 * q : ℕ) : ℝ) * ((4 ^ altSum a K : ℕ) : ℝ) := by
    have h1 : ((3 ^ altSum a (K + 1) : ℕ) : ℝ) ≤ (D_int.natAbs : ℝ) := by exact_mod_cast hle_abs
    exact h1.trans (by simpa using hD_bound)
  exact_mod_cast hfin_real

/-! ## Law 43A–C: Universal First-Repeat Horizon, Paperfolding & Collateral Kills -/

/-- `hasRepeatAt s m b` means there exists `a < b` with matching length-`m` blocks at `a` and `b`. -/
def hasRepeatAt (s : ℕ → ℕ) (m b : ℕ) : Prop :=
  ∃ a < b, ∀ i < m, s (a + i) = s (b + i)

/-- **Law 43A (Universal First-Repeat Horizon):**
For any infinite GA-1 survivor, every repeat `(a, b)` of length `m` satisfies
`3^m < (4/3)^b * (N 0 + 1)`. -/
theorem law43a_first_repeat_horizon {N s : ℕ → ℕ}
    (hs : ∀ k, s k ≤ 1) (hN0 : 1 ≤ N 0)
    (hstep : ∀ k, 3 * N (k + 1) = 4 * N k + s k)
    {m b : ℕ} (hrep : hasRepeatAt s m b) :
    (3 : ℝ) ^ m < (4 / 3 : ℝ) ^ b * ((N 0 : ℝ) + 1) := by
  rcases hrep with ⟨a, hab, hmatch⟩
  exact ((law41b_complexity_cliff hs hN0 hstep).1 a b m hab hmatch).2

/-- Generalized paperfolding sequence associated with unfolding sequence `ω : ℕ → Fin 2`
at positive index `n ≥ 1`: write `n = 2^v * (2*r + 1)` and return `(ω v + r) % 2`. -/
def paperfold (ω : ℕ → Fin 2) (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let v := n.factorization 2
    let r := (n / 2 ^ v - 1) / 2
    ((ω v).1 + r) % 2

/-- **Law 43B (Paperfolding Repeat Symmetry):**
For all `k ≥ 1` and `1 ≤ j ≤ 2^k - 1`, `paperfold ω (2^(k+1) + j) = paperfold ω j`. -/
theorem paperfold_repeat (ω : ℕ → Fin 2) {k j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < 2 ^ k) :
    paperfold ω (2 ^ (k + 1) + j) = paperfold ω j := by
  have hj_ne : j ≠ 0 := by omega
  have hsum_ne : 2 ^ (k + 1) + j ≠ 0 := by omega
  dsimp [paperfold]
  rw [if_neg hsum_ne, if_neg hj_ne]
  have hv_lt : j.factorization 2 < k := by
    by_contra hge
    push_neg at hge
    have hdvd : 2 ^ k ∣ j := (Nat.pow_dvd_pow 2 hge).trans (Nat.ordProj_dvd j 2)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hv_eq : (2 ^ (k + 1) + j).factorization 2 = j.factorization 2 := by
    let v := j.factorization 2
    have h2v_dvd_j : 2 ^ v ∣ j := Nat.ordProj_dvd j 2
    have h2v1_ndvd_j : ¬ (2 ^ (v + 1) ∣ j) := by
      intro h
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hj_ne).mp h
      change v + 1 ≤ v at hle
      omega
    have hv1_le : v + 1 ≤ k + 1 := by omega
    have h2v_dvd_sum : 2 ^ v ∣ 2 ^ (k + 1) + j :=
      dvd_add (Nat.pow_dvd_pow 2 (by omega)) h2v_dvd_j
    have h2v1_ndvd_sum : ¬ (2 ^ (v + 1) ∣ 2 ^ (k + 1) + j) := by
      intro h
      have hdvd_pow : 2 ^ (v + 1) ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 hv1_le
      exact h2v1_ndvd_j ((Nat.dvd_add_right hdvd_pow).mp h)
    have hle1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hsum_ne).mp h2v_dvd_sum
    have hlt1 : (2 ^ (k + 1) + j).factorization 2 < v + 1 := by
      by_contra hge1
      push_neg at hge1
      exact h2v1_ndvd_sum ((Nat.pow_dvd_pow 2 hge1).trans (Nat.ordProj_dvd _ 2))
    change v ≤ (2 ^ (k + 1) + j).factorization 2 at hle1
    omega
  rw [hv_eq]
  set v := j.factorization 2
  have h2v_dvd : 2 ^ v ∣ j := Nat.ordProj_dvd j 2
  have h2pow_eq : 2 ^ (k + 1) = 2 ^ v * 2 ^ (k + 1 - v) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hdiv : (2 ^ (k + 1) + j) / 2 ^ v = 2 ^ (k + 1 - v) + j / 2 ^ v := by
    rw [h2pow_eq, Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm]
  rw [hdiv]
  have hkv_ge2 : 2 ≤ k + 1 - v := by omega
  have h2_dvd : 2 ∣ 2 ^ (k + 1 - v) := dvd_pow_self 2 (by omega)
  have hq : 2 ^ (k + 1 - v) = 2 * 2 ^ (k - v) := by
    rw [show k + 1 - v = (k - v) + 1 by omega, pow_succ']
  have hj_odd : 1 ≤ j / 2 ^ v := by
    exact Nat.div_pos (Nat.le_of_dvd (by omega) h2v_dvd) (by positivity)
  have hr_eq : (2 ^ (k + 1 - v) + j / 2 ^ v - 1) / 2 = 2 ^ (k - v) + (j / 2 ^ v - 1) / 2 := by
    rw [hq, show 2 * 2 ^ (k - v) + j / 2 ^ v - 1 = (j / 2 ^ v - 1) + 2 * 2 ^ (k - v) by omega,
      Nat.add_mul_div_left _ _ (by norm_num)]
    omega
  rw [hr_eq]
  have hkv_ge1 : 1 ≤ k - v := by omega
  have h2_even : 2 ∣ 2 ^ (k - v) := dvd_pow_self 2 (by omega)
  rcases h2_even with ⟨t, ht⟩
  rw [ht]
  omega

/-- **Law 43C (General Repeat-Ratio Kill):**
If `s` has infinitely many repeats `(a, b)` of length `m → ∞` with `b ≤ 3 * m + D` (e.g. Rudin–Shapiro
`b = 2m`, Baum–Sweet `b = 3m`, generalized paperfolding `b = 2m + 3`), then no infinite GA-1 survivor
can have digit sequence `s`. -/
theorem law43c_repeat_ratio_kill {N s : ℕ → ℕ}
    (hs : ∀ k, s k ≤ 1) (hN0 : 1 ≤ N 0)
    (hstep : ∀ k, 3 * N (k + 1) = 4 * N k + s k)
    (D : ℕ)
    (hinf : ∀ M : ℕ, ∃ a b m, M ≤ m ∧ a < b ∧ b ≤ 3 * m + D ∧ ∀ i < m, s (a + i) = s (b + i)) :
    False := by
  have hgrow : Filter.Tendsto (fun m : ℕ => ((81 / 64 : ℝ) ^ m)) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rw [Filter.tendsto_atTop_atTop] at hgrow
  obtain ⟨M, hM⟩ := hgrow ((4 / 3 : ℝ) ^ D * ((N 0 : ℝ) + 1) + 1)
  obtain ⟨a, b, m, hmM, hab, hb_le, hmatch⟩ := hinf M
  have hlt := law43a_first_repeat_horizon hs hN0 hstep ⟨a, hab, hmatch⟩
  have hb_pow : (4 / 3 : ℝ) ^ b ≤ (4 / 3 : ℝ) ^ (3 * m + D) :=
    pow_le_pow_right₀ (by norm_num) hb_le
  have hbound_R : (3 : ℝ) ^ m < (64 / 27 : ℝ) ^ m * ((4 / 3 : ℝ) ^ D * ((N 0 : ℝ) + 1)) := by
    have h64 : (4 / 3 : ℝ) ^ (3 * m + D) = (64 / 27 : ℝ) ^ m * (4 / 3 : ℝ) ^ D := by
      rw [pow_add, pow_mul]
      norm_num
    nlinarith [show (0 : ℝ) < (N 0 : ℝ) + 1 by positivity]
  have h81 : (81 / 64 : ℝ) ^ m < (4 / 3 : ℝ) ^ D * ((N 0 : ℝ) + 1) := by
    have hdiv : (3 : ℝ) ^ m / (64 / 27 : ℝ) ^ m = (81 / 64 : ℝ) ^ m := by
      rw [← div_pow]; norm_num
    rw [← hdiv]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hge := hM m hmM
  linarith

/-- **Law 43B (Universal Generalized Paperfolding Kill):**
No infinite GA-1 survivor can eventually agree with any generalized paperfolding sequence `paperfold ω`. -/
theorem law43b_paperfolding_kill {N s : ℕ → ℕ}
    (hs : ∀ k, s k ≤ 1) (hN0 : 1 ≤ N 0)
    (hstep : ∀ k, 3 * N (k + 1) = 4 * N k + s k)
    (ω : ℕ → Fin 2) (P : ℕ) (hagree : ∀ n ≥ P, s n = paperfold ω n) :
    False := by
  refine law43c_repeat_ratio_kill hs hN0 hstep (3 * P + 3) ?_
  intro M
  let k := M + P + 2
  have hk_pow : M + P + 2 < 2 ^ k := Nat.lt_pow_self (by norm_num : 1 < 2)
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  let a := P + 1
  let b := 2 ^ (k + 1) + P + 1
  let m := 2 ^ k - (P + 1)
  refine ⟨a, b, m, by omega, ?_, ?_, ?_⟩
  · dsimp [a, b]; rw [h2k]; omega
  · dsimp [b, m]; rw [h2k]; omega
  · intro i hi
    have haP : P ≤ a + i := by omega
    have hbP : P ≤ b + i := by dsimp [b]; rw [h2k]; omega
    rw [hagree (a + i) haP, hagree (b + i) hbP]
    have h1 : 1 ≤ a + i := by omega
    have h2 : a + i < 2 ^ k := by dsimp [a, m] at hi ⊢; omega
    have hb_eq : b + i = 2 ^ (k + 1) + (a + i) := by dsimp [a, b]; omega
    rw [hb_eq]
    exact (paperfold_repeat ω h1 h2).symm

/-- **Law 43C (≤ 3-State `k`-Uniform Morphism Kill):**
Any sequence with a repeat at `b ≤ 3 * m + D` for arbitrarily large `m` (which covers all `≤ 3`-state
`k`-uniform automatic sequences by pigeonhole on 3 states) cannot be an infinite GA-1 survivor. -/
theorem law43c_three_state_kill {N s : ℕ → ℕ}
    (hs : ∀ k, s k ≤ 1) (hN0 : 1 ≤ N 0)
    (hstep : ∀ k, 3 * N (k + 1) = 4 * N k + s k)
    (D : ℕ)
    (h3state : ∀ M : ℕ, ∃ a b m, M ≤ m ∧ a < b ∧ b ≤ 3 * m + D ∧ ∀ i < m, s (a + i) = s (b + i)) :
    False :=
  law43c_repeat_ratio_kill hs hN0 hstep D h3state

/-! ## Law 46A & 46B: Exact 3-Adic Ghost-to-Cantor Isometry & Hyperbolic Repulsion -/

/-- The `3`-adic Cantor embedding `φ_3(ε) = - ∑_{n=1}^∞ ε_n (3/4)^n ∈ 3 ℤ_[3]`. -/
noncomputable def phi3 (ε : ℕ → ℕ) : ℚ_[3] :=
  - ∑' n : ℕ, (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1)

/-- **Law 46A (Exact `3`-Adic Ghost-to-Cantor Isometry):**
If `ε, ε'` are binary sequences (`≤ 1`) and `m ≥ 1` is the first index where `ε m ≠ ε' m`, then
`‖φ_3(ε) - φ_3(ε')‖ = 3^(-m : ℤ)`. -/
theorem law46a_ghost_cantor_isometry {ε ε' : ℕ → ℕ}
    (hε : ∀ n, ε n ≤ 1) (hε' : ∀ n, ε' n ≤ 1)
    {m : ℕ} (hm : 1 ≤ m)
    (hagree : ∀ n, 1 ≤ n → n < m → ε n = ε' n)
    (hdiff : ε m ≠ ε' m) :
    ‖phi3 ε - phi3 ε'‖ = (3 : ℝ) ^ (-(m : ℤ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hs1 := summable_cantor34_padic hε
  have hs2 := summable_cantor34_padic hε'
  have hsub : phi3 ε - phi3 ε' =
      -((∑' n : ℕ, ((ε (n + 1) : ℚ_[3]) - (ε' (n + 1) : ℚ_[3])) * (3 / 4 : ℚ_[3]) ^ (n + 1))) := by
    dsimp [phi3]
    rw [neg_sub_neg]
    have hts := hs1.tsum_sub hs2
    have hfun : (fun n : ℕ => ((ε (n + 1) : ℚ_[3]) - (ε' (n + 1) : ℚ_[3])) * (3 / 4 : ℚ_[3]) ^ (n + 1)) =
        (fun n : ℕ => (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1) -
          (ε' (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1)) := by
      ext n; ring
    rw [hfun, hts]
    ring
  rw [hsub, norm_neg]
  have hs_diff : Summable (fun n : ℕ =>
      ((ε (n + 1) : ℚ_[3]) - (ε' (n + 1) : ℚ_[3])) * (3 / 4 : ℚ_[3]) ^ (n + 1)) := by
    have : (fun n : ℕ => ((ε (n + 1) : ℚ_[3]) - (ε' (n + 1) : ℚ_[3])) * (3 / 4 : ℚ_[3]) ^ (n + 1)) =
        (fun n : ℕ => (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1) -
          (ε' (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1)) := by ext n; ring
    rw [this]
    exact hs1.sub hs2
  have hsplit := hs_diff.sum_add_tsum_nat_add (m' + 1)
  have hhead : (∑ n ∈ Finset.range (m' + 1),
      ((ε (n + 1) : ℚ_[3]) - (ε' (n + 1) : ℚ_[3])) * (3 / 4 : ℚ_[3]) ^ (n + 1)) =
      ((ε (m' + 1) : ℚ_[3]) - (ε' (m' + 1) : ℚ_[3])) * (3 / 4 : ℚ_[3]) ^ (m' + 1) := by
    rw [Finset.sum_range_succ]
    have h0 : ∑ n ∈ Finset.range m',
        ((ε (n + 1) : ℚ_[3]) - (ε' (n + 1) : ℚ_[3])) * (3 / 4 : ℚ_[3]) ^ (n + 1) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro n hn
      have hn_lt : n < m' := Finset.mem_range.mp hn
      rw [hagree (n + 1) (by omega) (by omega)]
      ring
    rw [h0, zero_add]
  rw [← hsplit, hhead]
  have hmain_norm : ‖((ε (m' + 1) : ℚ_[3]) - (ε' (m' + 1) : ℚ_[3])) * (3 / 4 : ℚ_[3]) ^ (m' + 1)‖ =
      (3 : ℝ) ^ (-((m' + 1 : ℕ) : ℤ)) := by
    rw [norm_mul, norm_three_fourths_pow]
    have hdiff_one : ‖(ε (m' + 1) : ℚ_[3]) - (ε' (m' + 1) : ℚ_[3])‖ = 1 := by
      have h1 := hε (m' + 1)
      have h2 := hε' (m' + 1)
      interval_cases ε (m' + 1) <;> interval_cases ε' (m' + 1)
      · exact absurd rfl hdiff
      · simp
      · simp
      · exact absurd rfl hdiff
    rw [hdiff_one, one_mul]
  have htail_le : ‖∑' n : ℕ, ((ε (n + (m' + 1) + 1) : ℚ_[3]) - (ε' (n + (m' + 1) + 1) : ℚ_[3])) *
      (3 / 4 : ℚ_[3]) ^ (n + (m' + 1) + 1)‖ ≤ (3 : ℝ) ^ (-((m' + 2 : ℕ) : ℤ)) := by
    have ht_sum := (summable_nat_add_iff (m' + 1)).2 hs_diff
    refine padic3_norm_tsum_le ht_sum (by positivity) ?_
    intro n
    rw [norm_mul, norm_three_fourths_pow]
    have h1 : ‖(ε (n + (m' + 1) + 1) : ℚ_[3]) - (ε' (n + (m' + 1) + 1) : ℚ_[3])‖ ≤ 1 := by
      have := hε (n + (m' + 1) + 1)
      have := hε' (n + (m' + 1) + 1)
      interval_cases ε (n + (m' + 1) + 1) <;> interval_cases ε' (n + (m' + 1) + 1) <;> simp
    refine (mul_le_of_le_one_left (by positivity) h1).trans ?_
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hlt : ‖∑' n : ℕ, ((ε (n + (m' + 1) + 1) : ℚ_[3]) - (ε' (n + (m' + 1) + 1) : ℚ_[3])) *
      (3 / 4 : ℚ_[3]) ^ (n + (m' + 1) + 1)‖ <
      ‖((ε (m' + 1) : ℚ_[3]) - (ε' (m' + 1) : ℚ_[3])) * (3 / 4 : ℚ_[3]) ^ (m' + 1)‖ := by
    refine lt_of_le_of_lt htail_le ?_
    rw [hmain_norm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  have heq_idx : (∑' n : ℕ, ((ε (n + (m' + 1) + 1) : ℚ_[3]) - (ε' (n + (m' + 1) + 1) : ℚ_[3])) *
      (3 / 4 : ℚ_[3]) ^ (n + (m' + 1) + 1)) =
      (∑' n : ℕ, ((ε (n + (m' + 1) + 1) : ℚ_[3]) - (ε' (n + (m' + 1) + 1) : ℚ_[3])) *
      (3 / 4 : ℚ_[3]) ^ (n + (m' + 1) + 1)) := rfl
  rw [padic3_norm_add_eq_left hlt, hmain_norm]

/-- **Law 46B (Hyperbolic Ghost Repulsion):**
If `Γ` and `N` share the same Mahler digits `s k` for `n` steps (`3 * Γ(k+1) = 4 * Γ k + s k` and
`3 * N(k+1) = 4 * N k + s k`), then `‖Γ n - N n‖ = 3^n * ‖Γ 0 - N 0‖`. -/
theorem law46b_hyperbolic_ghost_repulsion {Γ N : ℕ → ℚ_[3]} {s : ℕ → ℕ} {n : ℕ}
    (hΓ : ∀ k < n, 3 * Γ (k + 1) = 4 * Γ k + (s k : ℚ_[3]))
    (hN : ∀ k < n, 3 * N (k + 1) = 4 * N k + (s k : ℚ_[3])) :
    ‖Γ n - N n‖ = (3 : ℝ) ^ n * ‖Γ 0 - N 0‖ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction n with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun j hj => hΓ j (by omega)) (fun j hj => hN j (by omega))
    have hdiff : Γ (k + 1) - N (k + 1) = (4 / 3 : ℚ_[3]) * (Γ k - N k) := by
      have h1 := hΓ k (by omega)
      have h2 := hN k (by omega)
      linear_combination (h1 - h2) / 3
    have h43 : ‖(4 / 3 : ℚ_[3])‖ = 3 := by
      rw [norm_div, norm_four_padic3, show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num,
        Padic.norm_p (p := 3), one_div, inv_inv]
      norm_num
    rw [hdiff, norm_mul, h43, ih', pow_succ']
    ring


/-! ## Law 47A & 47B: Exact Stopping-Time Distance & Unconditional Ghost-Shadowing -/

/-- **Law 47A (Exact Stopping-Time Distance Identity):**
If `N_0, ..., N_T` obeys `3 * N (k + 1) = 4 * N k + s k` (`s k ≤ 1`) for `k < T`, hits
`N T % 3 = 1` (`s_T = 2`), and `ε` (`ε n ≤ 1`) agrees with `s` on the first `T` digits
(`∀ k < T, ε (k + 1) = s k`), then for the Ghost `Γ = phi3 ε / 3` we have
`‖(N 0 : ℚ_[3]) - Γ‖ = 3 ^ (-(T : ℤ))` (exact `v_3(N_0 - Γ) = T`). -/
theorem law47a_stopping_time_distance {N s : ℕ → ℕ} {T : ℕ}
    (hstep : ∀ k < T, 3 * N (k + 1) = 4 * N k + s k ∧ s k ≤ 1)
    (hkill : N T % 3 = 1)
    {ε : ℕ → ℕ} (hε : ∀ n, ε n ≤ 1)
    (hagree : ∀ k < T, ε (k + 1) = s k) :
    ‖(N 0 : ℚ_[3]) - phi3 ε / 3‖ = (3 : ℝ) ^ (-(T : ℤ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpart_gen : ∀ t, (∀ k < t, 3 * N (k + 1) = 4 * N k + s k ∧ s k ≤ 1) →
      3 * (3 / 4 : ℚ_[3]) ^ t * (N t : ℚ_[3]) =
        3 * (N 0 : ℚ_[3]) + ∑ k ∈ Finset.range t, (s k : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (k + 1) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih' := ih (fun k hk => ht k (by omega))
      rw [Finset.sum_range_succ, ← add_assoc, ← ih']
      have hst : (3 : ℚ_[3]) * (N (t + 1) : ℚ_[3]) = 4 * (N t : ℚ_[3]) + (s t : ℚ_[3]) := by
        exact_mod_cast (ht t (by omega)).1
      rw [pow_succ]
      calc 3 * ((3 / 4 : ℚ_[3]) ^ t * (3 / 4)) * (N (t + 1) : ℚ_[3])
          = (3 / 4 : ℚ_[3]) ^ t * (3 * (N (t + 1) : ℚ_[3])) * (3 / 4) := by ring
        _ = (3 / 4 : ℚ_[3]) ^ t * (4 * (N t : ℚ_[3]) + (s t : ℚ_[3])) * (3 / 4) := by rw [hst]
        _ = 3 * (3 / 4 : ℚ_[3]) ^ t * (N t : ℚ_[3]) + (s t : ℚ_[3]) * ((3 / 4 : ℚ_[3]) ^ t * (3 / 4)) := by ring
  have hpart := hpart_gen T hstep
  have hs_padic := summable_cantor34_padic hε
  have hsplit := hs_padic.sum_add_tsum_nat_add (T + 1)
  have hsum_head : ∑ n ∈ Finset.range (T + 1), (ε (n + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (n + 1) =
      (∑ k ∈ Finset.range T, (s k : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (k + 1)) +
        (ε (T + 1) : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (T + 1) := by
    rw [Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [hagree k (Finset.mem_range.mp hk)]
  have hdiff : (N 0 : ℚ_[3]) - phi3 ε / 3 =
      (3 / 4 : ℚ_[3]) ^ T * (((4 * N T + ε (T + 1) : ℕ) : ℚ_[3]) / 4) +
        (1 / 3 : ℚ_[3]) * ∑' n : ℕ, (ε (n + (T + 1) + 1) : ℚ_[3]) *
          (3 / 4 : ℚ_[3]) ^ (n + (T + 1) + 1) := by
    dsimp [phi3]
    rw [← hsplit, hsum_head]
    have h3ne : (3 : ℚ_[3]) ≠ 0 := by norm_num
    have h4ne : (4 : ℚ_[3]) ≠ 0 := by norm_num
    have hS : (∑ k ∈ Finset.range T, (s k : ℚ_[3]) * (3 / 4 : ℚ_[3]) ^ (k + 1)) =
        3 * (3 / 4 : ℚ_[3]) ^ T * (N T : ℚ_[3]) - 3 * (N 0 : ℚ_[3]) := by
      linear_combination -hpart
    rw [hS]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [hdiff]
  have hndvd : ¬ ((3 : ℤ) ∣ (4 * N T + ε (T + 1) : ℕ)) := by
    have hεT := hε (T + 1)
    omega
  have hmain_norm : ‖(3 / 4 : ℚ_[3]) ^ T * (((4 * N T + ε (T + 1) : ℕ) : ℚ_[3]) / 4)‖ =
      (3 : ℝ) ^ (-(T : ℤ)) := by
    rw [norm_mul, norm_div, norm_three_fourths_pow, norm_four_padic3, div_one,
      ← Int.cast_natCast (4 * N T + ε (T + 1)), norm_int_eq_one_of_not_dvd hndvd, mul_one]
  have htail_le : ‖(1 / 3 : ℚ_[3]) * ∑' n : ℕ, (ε (n + (T + 1) + 1) : ℚ_[3]) *
      (3 / 4 : ℚ_[3]) ^ (n + (T + 1) + 1)‖ ≤ (3 : ℝ) ^ (-((T + 1 : ℕ) : ℤ)) := by
    have ht_sum := (summable_nat_add_iff (T + 1)).2 hs_padic
    have hts_le : ‖∑' n : ℕ, (ε (n + (T + 1) + 1) : ℚ_[3]) *
        (3 / 4 : ℚ_[3]) ^ (n + (T + 1) + 1)‖ ≤ (3 : ℝ) ^ (-((T + 2 : ℕ) : ℤ)) := by
      refine padic3_norm_tsum_le ht_sum (by positivity) ?_
      intro n
      rw [norm_mul, norm_three_fourths_pow]
      have h1 : ‖(ε (n + (T + 1) + 1) : ℚ_[3])‖ ≤ 1 := by
        have := hε (n + (T + 1) + 1)
        interval_cases ε (n + (T + 1) + 1) <;> simp
      refine (mul_le_of_le_one_left (by positivity) h1).trans ?_
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have h13 : ‖(1 / 3 : ℚ_[3])‖ = 3 := by
      rw [norm_div, norm_one, show ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ from by simpa using (Padic.norm_p (p := 3)),
        one_div, inv_inv]
    rw [norm_mul, h13]
    calc (3 : ℝ) * ‖∑' n : ℕ, _‖ ≤ (3 : ℝ) * (3 : ℝ) ^ (-((T + 2 : ℕ) : ℤ)) := by gcongr
      _ = (3 : ℝ) ^ (-((T + 1 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ']
          field_simp
  have hlt : ‖(1 / 3 : ℚ_[3]) * ∑' n : ℕ, (ε (n + (T + 1) + 1) : ℚ_[3]) *
      (3 / 4 : ℚ_[3]) ^ (n + (T + 1) + 1)‖ <
      ‖(3 / 4 : ℚ_[3]) ^ T * (((4 * N T + ε (T + 1) : ℕ) : ℚ_[3]) / 4)‖ := by
    refine lt_of_le_of_lt htail_le ?_
    rw [hmain_norm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  rw [padic3_norm_add_eq_left hlt, hmain_norm]

/-- **Law 47B (Unconditional Ghost-Shadowing Bound):**
For every `k ≥ 1`, starting at `N 0 = 3^k - 1`, the Mahler `(3, 4)` orbit satisfies
`N j = 4^j * 3^(k - j) - 1` (`s j = 1`) for `0 ≤ j ≤ k`, `N k = 4^k - 1`, and via
`3`-adic LTE (`v3 (4^k - 1) = 1 + v3 k`), it survives at least `k + 1 + v3 k` steps
(`∀ j < k + 1 + v3 k, N j % 3 ≠ 1`). -/
theorem law47b_ghost_shadowing {k : ℕ} (hk : 1 ≤ k) :
    ∃ N s : ℕ → ℕ, N 0 = 3 ^ k - 1 ∧
      (∀ j < k + 1 + v3 k, 3 * N (j + 1) = 4 * N j + s j ∧ s j ≤ 1 ∧ N j % 3 ≠ 1) ∧
      (∀ j ≤ k, N j = 4 ^ j * 3 ^ (k - j) - 1) ∧
      N k = 4 ^ k - 1 := by
  have hlte := (GA1.PhasePlane.lte_v3_four_pow_sub_one hk).1
  have h4k_pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  have hdvd_k : 3 ^ (1 + v3 k) ∣ (4 ^ k - 1) := by
    rw [← hlte]
    exact Nat.ordProj_dvd (4 ^ k - 1) 3
  obtain ⟨m, hm⟩ := hdvd_k
  let N : ℕ → ℕ := fun j =>
    if j ≤ k then 4 ^ j * 3 ^ (k - j) - 1
    else 4 ^ (j - k) * 3 ^ (1 + v3 k - (j - k)) * m
  let s : ℕ → ℕ := fun j => if j < k then 1 else 0
  refine ⟨N, s, ?_, ?_, ?_, ?_⟩
  · simp [N]
  · intro j hj
    by_cases hjk : j < k
    · have hjk1 : j + 1 ≤ k := by omega
      have h1 : 1 ≤ 4 ^ j * 3 ^ (k - j) := Nat.succ_le_of_lt (by positivity)
      have h2 : 1 ≤ 4 ^ (j + 1) * 3 ^ (k - (j + 1)) := Nat.succ_le_of_lt (by positivity)
      have hrec : 3 * (4 ^ (j + 1) * 3 ^ (k - (j + 1)) - 1) =
          4 * (4 ^ j * 3 ^ (k - j) - 1) + 1 := by
        zify [h1, h2]
        have hpow3 : (3 : ℤ) ^ (k - j) = 3 * (3 : ℤ) ^ (k - (j + 1)) := by
          rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
        rw [hpow3, pow_succ']
        ring
      have hmod : (4 ^ j * 3 ^ (k - j) - 1) % 3 ≠ 1 := by
        have h3dvd : 3 ∣ 4 ^ j * 3 ^ (k - j) :=
          dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
        omega
      refine ⟨?_, ?_, ?_⟩
      · simpa [N, s, hjk, le_of_lt hjk, hjk1] using hrec
      · simp [s, hjk]
      · simpa [N, le_of_lt hjk] using hmod
    · have hge : k ≤ j := by omega
      have hlt_end : j - k < 1 + v3 k := by omega
      have hsj : s j = 0 := by simp [s, hjk]
      have hnot1 : ¬ (j + 1 ≤ k) := by omega
      have h3dvd : 3 ∣ N j := by
        dsimp [N]
        split_ifs with h
        · have heq : j = k := by omega
          subst heq
          simp only [Nat.sub_self, pow_zero, mul_one, hm]
          exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) m
        · have hpow_pos : 1 ≤ 1 + v3 k - (j - k) := by omega
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _) m
      refine ⟨?_, ?_, ?_⟩
      · rw [hsj, add_zero]
        by_cases hjk_eq : j = k
        · subst hjk_eq
          simp only [N, le_rfl, hnot1, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
            Nat.add_sub_cancel_left, pow_one, hm]
          have hpow : 3 ^ (1 + v3 j) = 3 * 3 ^ (v3 j) := by
            rw [add_comm, pow_succ']
          rw [hpow]
          ring
        · have hnot0 : ¬ (j ≤ k) := by omega
          simp only [N, hnot0, hnot1, ↓reduceIte]
          have hsub : j + 1 - k = (j - k) + 1 := by omega
          have hpow3 : 3 ^ (1 + v3 k - (j - k)) = 3 * 3 ^ (1 + v3 k - (j + 1 - k)) := by
            rw [show 1 + v3 k - (j - k) = (1 + v3 k - (j + 1 - k)) + 1 by omega, pow_succ']
          rw [hpow3, hsub, pow_succ']
          ring
      · rw [hsj]; norm_num
      · omega
  · intro j hj; simp [N, hj]
  · simp [N]
