import Mathlib

/-!
# GA-1 Universal Clustered Dominance & Arbitrary `{K, K+1}` Gap Word Seed Bounds (Module #50)

Kernel-verified Lean 4 formalization of the Round 5 universal clustered dominance theorem
for Benchmark B (`2 y_{t+1} = 3 y_t + ε_t`, `ε_t ≤ 1`, `1 ≤ y_0`), proving **100% universal
unconditional `2^{Ω(K^2)}` seed lower bounds for ALL arbitrary `{K, K+1}` gap words** with
**zero `IsQBandGapWord` assumption**, zero `(ND_q)`, and zero non-constructive `Q_0`:

1. **Section 0 (`IsArbitraryGapWordUpTo`, `clustered_base_three_halves_K_dominance_descent`):**
   General `(L, M)` clustered base-`(3/2)^K` dominance + `(2 S - 3 I)` cluster descent theorem
   operating on arbitrary strictly `K`-spaced cluster anchors `t : Fin C → ℕ`.

2. **Section 1 (`beattyAnchor`, `beattyAnchor_K_spaced`, `beattyAnchor_cluster_fit`,
   `beattyAnchor_horizon_lt`, `arbitrary_gap_word_universal_span`):**
   Pure-integer Beatty anchors `t(c) = ⌊c * p / N₀⌋` (`p = T N₀`, `N₀ = P + C`) and the
   4-line universal discrepancy oscillation bound `4 * (δ(b) - δ(a)) ≤ N₀^2`, yielding
   universal span `D = (N₀ + 3) / 4` for every `{K, K+1}` gap word.

3. **Section 2 (`beatty_clustered_row_count_bound`, `beatty_clustered_row_sum_le_C`,
   `pigeonhole_short_kernel_vector_row_sum`):**
   Sharp `S_nz.card ≤ P * (m + D)` row-count bound (zero `+ 1` penalty!) via the exact
   wrap-around covering map `Fin P × Fin (m + D) → ℤ`, row-sum `≤ C` bound across `m < K`
   clusters, and row-sum Pigeonhole/Siegel kernel lemma.

4. **Section 3 (`universal_discrepancy_clustered_seed_bound`):**
   Master parametrized discrepancy seed bound unifying Sturmian (`D = 1`), `q`-band,
   Rudin–Shapiro (`D = O(√N₀)`), and worst-case arbitrary `{K, K+1}` gap words (`D = (N₀ + 3)/4`).

5. **Section 4 (`universal_arbitrary_gap_clustered_seed_bound`,
   `universal_arbitrary_gap_seed_bound_nonvacuous`,
   `universal_arbitrary_gap_K200_y0_ge_2_pow_493`,
   `universal_arbitrary_gap_K400_y0_ge_2_pow_2070`):**
   100% universal unconditional `2^{Ω(K^2)}` seed lower bounds for ALL `P₀ ≥ 4`, `K ≥ 50 * P₀`
   (hence ALL `K ≥ 200`), with concrete witnesses `K = 200 ⇒ y₀ ≥ 2^493` and
   `K = 400 ⇒ y₀ ≥ 2^2070`.
-/

namespace UniversalClusteredDominanceTheorems

/-! ## Section 0: Shared Core & General `(L, M)` Clustered Dominance Descent -/

/-- An arbitrary `{K, K+1}` gap word up to `N₀` steps: `T 0 = 0`, consecutive `1`-positions
satisfy `T(n+1) - T(n) ∈ {K, K+1}` for all `n < N₀`, and on `[0, T N₀)` the binary sequence `ε`
equals `1` precisely at `{T n : n < N₀}`. -/
def IsArbitraryGapWordUpTo (K N₀ : ℕ) (T : ℕ → ℕ) (ε : ℕ → ℕ) : Prop :=
  T 0 = 0 ∧
  (∀ n < N₀, T n + K ≤ T (n + 1) ∧ T (n + 1) ≤ T n + K + 1) ∧
  (∀ i < T N₀, ε i ≤ 1) ∧
  (∀ i < T N₀, ε i = 1 ↔ ∃ n < N₀, T n = i)

/-- Exact `2^L` divisibility and shift identity for any integer kernel vector of `W_{L, idx}`. -/
theorem hankel_kernel_divisibility (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L r : ℕ) (idx : Fin r → ℕ) (c : Fin r → ℤ)
    (hker : ∀ j < L, ∑ i : Fin r, c i * (ε (idx i + j) : ℤ) = 0) :
    (2 : ℤ) ^ L * (∑ i : Fin r, c i * (y (idx i + L) : ℤ)) =
      (3 : ℤ) ^ L * (∑ i : Fin r, c i * (y (idx i) : ℤ)) ∧
    (2 : ℤ) ^ L ∣ (∑ i : Fin r, c i * (y (idx i) : ℤ)) := by
  have hmain : ∀ k ≤ L,
      (2 : ℤ) ^ k * (∑ i : Fin r, c i * (y (idx i + k) : ℤ)) =
        (3 : ℤ) ^ k * (∑ i : Fin r, c i * (y (idx i) : ℤ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < L := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hm)
      have hstep : 2 * (∑ i : Fin r, c i * (y (idx i + (m + 1)) : ℤ)) =
          3 * (∑ i : Fin r, c i * (y (idx i + m) : ℤ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hsum : ∑ i : Fin r, (2 : ℤ) * (c i * (y (idx i + (m + 1)) : ℤ)) =
            ∑ i : Fin r, (3 * (c i * (y (idx i + m) : ℤ)) + c i * (ε (idx i + m) : ℤ)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hr : (2 : ℤ) * y (idx i + m + 1) = 3 * y (idx i + m) + ε (idx i + m) := by
            exact_mod_cast hrec (idx i + m)
          have hadd : idx i + (m + 1) = idx i + m + 1 := by omega
          rw [hadd]
          calc (2 : ℤ) * (c i * y (idx i + m + 1)) = c i * (2 * y (idx i + m + 1)) := by ring
            _ = c i * (3 * y (idx i + m) + ε (idx i + m)) := by rw [hr]
            _ = 3 * (c i * y (idx i + m)) + c i * ε (idx i + m) := by ring
        rw [hsum, Finset.sum_add_distrib, hker m hm, add_zero]
      calc (2 : ℤ) ^ (m + 1) * (∑ i : Fin r, c i * (y (idx i + (m + 1)) : ℤ))
          = 2 ^ m * (2 * (∑ i : Fin r, c i * (y (idx i + (m + 1)) : ℤ))) := by
            rw [pow_succ]; ring
        _ = 2 ^ m * (3 * (∑ i : Fin r, c i * (y (idx i + m) : ℤ))) := by rw [hstep]
        _ = 3 * (2 ^ m * (∑ i : Fin r, c i * (y (idx i + m) : ℤ))) := by ring
        _ = 3 * (3 ^ m * (∑ i : Fin r, c i * (y (idx i) : ℤ))) := by rw [ih']
        _ = 3 ^ (m + 1) * (∑ i : Fin r, c i * (y (idx i) : ℤ)) := by rw [pow_succ]; ring
  have hL := hmain L le_rfl
  refine ⟨hL, ?_⟩
  have hdvd : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ L * (∑ i : Fin r, c i * (y (idx i) : ℤ)) := ⟨_, hL.symm⟩
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  have hcop : IsCoprime ((2 : ℤ) ^ L) ((3 : ℤ) ^ L) :=
    (h23.pow_left (m := L)).pow_right (n := L)
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Mahler tail representation `y_t = (3/2)^t * α - R_t` (`1 ≤ α`, `0 ≤ R_t ≤ 1`)
directly from the bare recurrence `2 * y (t + 1) = 3 * y t + ε t` (`ε t ≤ 1`, `1 ≤ y 0`). -/
theorem mahler_tail_exists (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0) :
    ∃ (α : ℝ) (R : ℕ → ℝ),
      1 ≤ α ∧
      (∀ t, 0 ≤ R t ∧ R t ≤ 1) ∧
      (∀ t, (y t : ℝ) = (3 / 2 : ℝ) ^ t * α - R t) := by
  have hgeom_summable : Summable (fun m : ℕ => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3 : ℝ)
  have hterm_summable : ∀ t : ℕ, Summable (fun m : ℕ => (ε (t + m) : ℝ) / 3 * (2 / 3 : ℝ) ^ m) := by
    intro t
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hgeom_summable
    have he : (ε (t + m) : ℝ) ≤ 1 := by exact_mod_cast heps (t + m)
    have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ m := by positivity
    nlinarith
  let R : ℕ → ℝ := fun t => ∑' m : ℕ, (ε (t + m) : ℝ) / 3 * (2 / 3 : ℝ) ^ m
  let α : ℝ := (y 0 : ℝ) + R 0
  have hR_bounds : ∀ t, 0 ≤ R t ∧ R t ≤ 1 := by
    intro t
    constructor
    · exact tsum_nonneg (fun m => by positivity)
    · calc R t ≤ ∑' m : ℕ, (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ m := by
            refine (hterm_summable t).tsum_le_tsum (fun m => ?_) hgeom_summable
            have he : (ε (t + m) : ℝ) ≤ 1 := by exact_mod_cast heps (t + m)
            have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ m := by positivity
            nlinarith
        _ = (1 / 3 : ℝ) * ∑' m : ℕ, (2 / 3 : ℝ) ^ m := tsum_mul_left
        _ = (1 / 3 : ℝ) * (1 - (2 / 3 : ℝ))⁻¹ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 1 := by norm_num
  have hα : 1 ≤ α := by
    have hy0' : (1 : ℝ) ≤ (y 0 : ℝ) := by exact_mod_cast hy0
    linarith [(hR_bounds 0).1]
  have hR_step : ∀ t, R t = (ε t : ℝ) / 3 + (2 / 3 : ℝ) * R (t + 1) := by
    intro t
    dsimp only [R]
    rw [(hterm_summable t).tsum_eq_zero_add]
    simp only [add_zero, pow_zero, mul_one]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    have hidx : t + (m + 1) = t + 1 + m := by omega
    rw [hidx, pow_succ]
    ring
  have htail : ∀ t, (y t : ℝ) = (3 / 2 : ℝ) ^ t * α - R t := by
    intro t
    induction t with
    | zero =>
      dsimp only [α]
      simp
    | succ k ih =>
      have hr : (2 : ℝ) * y (k + 1) = 3 * y k + ε k := by exact_mod_cast hrec k
      have hRs := hR_step k
      rw [pow_succ]
      linarith
  exact ⟨α, R, hα, hR_bounds, htail⟩

/-- Immediate Archimedean upper bound `y_t ≤ (3/2)^t * (y_0 + 1)` from `mahler_tail_exists`. -/
private lemma orbit_upper_bound (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0) :
    ∀ t, (y t : ℝ) ≤ (3 / 2 : ℝ) ^ t * ((y 0 : ℝ) + 1) := by
  obtain ⟨α, R, _, hR, htail⟩ := mahler_tail_exists y ε heps hrec hy0
  have hα_le : α ≤ (y 0 : ℝ) + 1 := by
    have h0 := htail 0
    simp only [pow_zero, one_mul] at h0
    linarith [(hR 0).2]
  intro t
  have ht := htail t
  have hpow : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ t := by positivity
  nlinarith [(hR t).1]

/-- `ℓ_∞`-contraction under division by `(2 X - 3)` in `ℤ[X]`. -/
theorem div_two_X_sub_three_linf_contraction (P : Polynomial ℤ) (B : ℕ)
    (hQ : ∀ j, |((2 * Polynomial.X - Polynomial.C 3) * P).coeff j| ≤ (B : ℤ)) :
    ∀ j, |P.coeff j| ≤ (B : ℤ) := by
  have hcoeff0 : ((2 * Polynomial.X - Polynomial.C 3) * P).coeff 0 = -3 * P.coeff 0 := by
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, mul_zero, zero_sub, Polynomial.coeff_C_mul]
    ring
  have hcoeff_succ : ∀ k, ((2 * Polynomial.X - Polynomial.C 3) * P).coeff (k + 1) =
      2 * P.coeff k - 3 * P.coeff (k + 1) := by
    intro k
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  intro j
  induction j with
  | zero =>
    have h0 := hQ 0
    rw [hcoeff0, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)] at h0
    have hnonneg : (0 : ℤ) ≤ |P.coeff 0| := abs_nonneg _
    omega
  | succ k ih =>
    have hk := hQ (k + 1)
    rw [hcoeff_succ k] at hk
    have h3 : 3 * |P.coeff (k + 1)| = |2 * P.coeff k - (2 * P.coeff k - 3 * P.coeff (k + 1))| := by
      have hring : 2 * P.coeff k - (2 * P.coeff k - 3 * P.coeff (k + 1)) = 3 * P.coeff (k + 1) := by
        ring
      rw [hring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)]
    have htri : |2 * P.coeff k - (2 * P.coeff k - 3 * P.coeff (k + 1))| ≤
        |2 * P.coeff k| + |2 * P.coeff k - 3 * P.coeff (k + 1)| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at htri
    omega

/-- The `(2 S - 3 I)` operator on finite coefficient vectors `q : Fin s → ℤ`, producing
`Fin (s + 1) → ℤ`. -/
private def shiftDiffOp {s : ℕ} (q : Fin s → ℤ) : Fin (s + 1) → ℤ := fun i =>
  (if h1 : 0 < i.val then 2 * q ⟨i.val - 1, by omega⟩ else 0) -
  (if h2 : i.val < s then 3 * q ⟨i.val, h2⟩ else 0)

/-- Gauss's lemma factorization: if `∑_{i ≤ s} c_i (3/2)^i = 0`, then `c = shiftDiffOp q`
for some `q : Fin s → ℤ`. -/
private lemma shiftDiffOp_exists_of_eval_three_halves_eq_zero {s : ℕ} (c : Fin (s + 1) → ℤ)
    (hP : ∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val = 0) :
    ∃ q : Fin s → ℤ, shiftDiffOp q = c := by
  let A : Fin s → ℤ := fun k =>
    -(∑ j ∈ Finset.range (k.val + 1),
      (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 2 ^ (k.val - j) * 3 ^ j)
  let B : Fin s → ℤ := fun k =>
    ∑ j ∈ Finset.Ico (k.val + 1) (s + 1),
      (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 3 ^ (j - (k.val + 1)) * 2 ^ (s - j)
  have hAB : ∀ k : Fin s, (2 : ℤ) ^ (s - k.val) * A k = (3 : ℤ) ^ (k.val + 1) * B k := by
    intro k
    have hreal : ((2 : ℤ) ^ (s - k.val) * A k : ℝ) = ((3 : ℤ) ^ (k.val + 1) * B k : ℝ) := by
      have hscale : (2 : ℝ) ^ s * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) = 0 := by
        rw [hP, mul_zero]
      have hsum_eq : (2 : ℝ) ^ s * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) =
          ∑ j ∈ Finset.range (s + 1),
            (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j) := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [i.isLt, ↓reduceDIte, Fin.eta]
        have hi : i.val ≤ s := Nat.le_of_lt_succ i.isLt
        have hpow : (2 : ℝ) ^ s = 2 ^ (s - i.val) * 2 ^ i.val := by
          rw [← pow_add, Nat.sub_add_cancel hi]
        rw [div_pow, hpow]
        have h2i : (2 : ℝ) ^ i.val ≠ 0 := by positivity
        field_simp [h2i]
      rw [hsum_eq] at hscale
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun j => (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j))
        (show k.val + 1 ≤ s + 1 by omega)
      rw [hscale] at hsplit
      have hA_real : ((2 : ℤ) ^ (s - k.val) * A k : ℝ) =
          -(∑ j ∈ Finset.range (k.val + 1),
            (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j)) := by
        dsimp only [A]
        push_cast
        rw [mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        have hexp : s - k.val + (k.val - j) = s - j := by omega
        split_ifs
        · calc (2 : ℝ) ^ (s - k.val) * ((c ⟨j, _⟩ : ℝ) * 2 ^ (k.val - j) * 3 ^ j)
              = (c ⟨j, _⟩ : ℝ) * 3 ^ j * (2 ^ (s - k.val) * 2 ^ (k.val - j)) := by ring
            _ = (c ⟨j, _⟩ : ℝ) * 3 ^ j * 2 ^ (s - j) := by rw [← pow_add, hexp]
        · ring
      have hB_real : ((3 : ℤ) ^ (k.val + 1) * B k : ℝ) =
          ∑ j ∈ Finset.Ico (k.val + 1) (s + 1),
            (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j) := by
        dsimp only [B]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_Ico] at hj
        have hexp : k.val + 1 + (j - (k.val + 1)) = j := by omega
        split_ifs
        · calc (3 : ℝ) ^ (k.val + 1) * ((c ⟨j, _⟩ : ℝ) * 3 ^ (j - (k.val + 1)) * 2 ^ (s - j))
              = (c ⟨j, _⟩ : ℝ) * (3 ^ (k.val + 1) * 3 ^ (j - (k.val + 1))) * 2 ^ (s - j) := by ring
            _ = (c ⟨j, _⟩ : ℝ) * 3 ^ j * 2 ^ (s - j) := by rw [← pow_add, hexp]
        · ring
      linarith
    exact_mod_cast hreal
  have hdvd : ∀ k : Fin s, (3 : ℤ) ^ (k.val + 1) ∣ A k := by
    intro k
    have h32 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
    have hcop : IsCoprime ((3 : ℤ) ^ (k.val + 1)) ((2 : ℤ) ^ (s - k.val)) :=
      (h32.pow_left (m := k.val + 1)).pow_right (n := s - k.val)
    exact hcop.dvd_of_dvd_mul_left ⟨B k, hAB k⟩
  let q : Fin s → ℤ := fun k => A k / (3 : ℤ) ^ (k.val + 1)
  have hq_mul : ∀ k : Fin s, (3 : ℤ) ^ (k.val + 1) * q k = A k := fun k =>
    Int.mul_ediv_cancel' (hdvd k)
  refine ⟨q, ?_⟩
  ext i
  dsimp only [shiftDiffOp]
  by_cases hi0 : i.val = 0
  · by_cases his : i.val < s
    · have hs0 : 0 < s := by omega
      simp only [hi0, lt_self_iff_false, hs0, ↓reduceDIte, zero_sub]
      have h0 : (3 : ℤ) ^ 1 * q ⟨0, hs0⟩ = A ⟨0, hs0⟩ := hq_mul ⟨0, hs0⟩
      have hA0 : A ⟨0, hs0⟩ = -c ⟨0, by omega⟩ := by dsimp only [A]; simp
      have hidx : (⟨0, by omega⟩ : Fin (s + 1)) = i := Fin.ext hi0.symm
      rw [hidx] at hA0
      simp only [pow_one] at h0
      linarith
    · have hs0 : s = 0 := by omega
      simp only [hi0, hs0, lt_self_iff_false, ↓reduceDIte, sub_self]
      have hP0 : (c ⟨0, by omega⟩ : ℝ) = 0 := by subst hs0; simpa using hP
      have hidx : (⟨0, by omega⟩ : Fin (s + 1)) = i := Fin.ext hi0.symm
      rw [hidx] at hP0
      have hc0 : c i = 0 := by exact_mod_cast hP0
      exact hc0.symm
  · have hpos : 0 < i.val := by omega
    by_cases his : i.val < s
    · simp only [hpos, his, ↓reduceDIte]
      have hcur := hq_mul ⟨i.val, his⟩
      have hprev := hq_mul ⟨i.val - 1, by omega⟩
      have hA_step : A ⟨i.val, his⟩ = 2 * A ⟨i.val - 1, by omega⟩ - c i * 3 ^ i.val := by
        dsimp only [A]
        have hsucc : i.val + 1 = (i.val - 1 + 1) + 1 := by omega
        rw [hsucc, Finset.sum_range_succ]
        have hlt : i.val - 1 + 1 < s + 1 := by omega
        have hsub : i.val - (i.val - 1 + 1) = 0 := by omega
        have hidx : (⟨i.val - 1 + 1, hlt⟩ : Fin (s + 1)) = i :=
          Fin.ext (show i.val - 1 + 1 = i.val by omega)
        simp only [hlt, ↓reduceDIte, hsub, pow_zero, mul_one, hidx]
        have hsum_eq : ∑ j ∈ Finset.range (i.val - 1 + 1),
            (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 2 ^ (i.val - j) * 3 ^ j =
            2 * ∑ j ∈ Finset.range (i.val - 1 + 1),
            (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 2 ^ (i.val - 1 - j) * 3 ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [Finset.mem_range] at hj
          have hexp : i.val - j = (i.val - 1 - j) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [hsum_eq]
        have heq1 : i.val - 1 + 1 = i.val := by omega
        rw [heq1]
        ring
      have hprev_exp : i.val - 1 + 1 = i.val := by omega
      rw [hprev_exp] at hprev
      have h3i_ne : (3 : ℤ) ^ i.val ≠ 0 := by positivity
      have hmul : (3 : ℤ) ^ i.val * (2 * q ⟨i.val - 1, by omega⟩ - 3 * q ⟨i.val, his⟩) =
          (3 : ℤ) ^ i.val * c i := by
        have h3succ : (3 : ℤ) ^ (i.val + 1) = 3 * 3 ^ i.val := by rw [pow_succ]; ring
        rw [h3succ] at hcur
        linarith
      exact mul_left_cancel₀ h3i_ne hmul
    · have his_eq : i.val = s := by omega
      simp only [hpos, his, ↓reduceDIte, sub_zero]
      have hprev := hq_mul ⟨i.val - 1, by omega⟩
      have hAB_last := hAB ⟨i.val - 1, by omega⟩
      have hprev_exp : i.val - 1 + 1 = s := by omega
      have hsub_exp : s - (i.val - 1) = 1 := by omega
      rw [hprev_exp, hsub_exp, pow_one] at hAB_last
      rw [hprev_exp] at hprev
      have hB_last : B ⟨i.val - 1, by omega⟩ = c i := by
        dsimp only [B]
        rw [hprev_exp, show Finset.Ico s (s + 1) = {s} by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega]
        simp only [Finset.sum_singleton, lt_add_one, ↓reduceDIte, Nat.sub_self, pow_zero, mul_one]
        congr 1
        exact Fin.ext his_eq.symm
      rw [hB_last] at hAB_last
      have h3s_ne : (3 : ℤ) ^ s ≠ 0 := by positivity
      have hmul : (3 : ℤ) ^ s * (2 * q ⟨i.val - 1, by omega⟩) = (3 : ℤ) ^ s * c i := by
        linarith
      exact mul_left_cancel₀ h3s_ne hmul

/-- `ℓ_∞`-contraction for `shiftDiffOp`. -/
private lemma shiftDiffOp_linf_contraction {s : ℕ} (q : Fin s → ℤ) (B : ℕ)
    (hc : ∀ i : Fin (s + 1), |shiftDiffOp q i| ≤ (B : ℤ)) :
    ∀ k : Fin s, |q k| ≤ (B : ℤ) := by
  let P : Polynomial ℤ := ∑ k : Fin s, Polynomial.C (q k) * Polynomial.X ^ k.val
  have hPcoeff : ∀ j : ℕ, P.coeff j = if h : j < s then q ⟨j, h⟩ else 0 := by
    intro j
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hj : j < s
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro k _ hne
        have hne' : j ≠ k.val := fun h => hne (Fin.ext h.symm)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hne' : j ≠ k.val := fun h => hj (h ▸ k.isLt)
      simp [hne']
  have hQcoeff : ∀ j : ℕ, |((2 * Polynomial.X - Polynomial.C 3) * P).coeff j| ≤ (B : ℤ) := by
    intro j
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    cases j with
    | zero =>
      rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, zero_sub, Polynomial.coeff_C_mul, hPcoeff 0]
      have h0 := hc ⟨0, Nat.zero_lt_succ s⟩
      dsimp only [shiftDiffOp] at h0
      simp only [lt_self_iff_false, ↓reduceDIte, zero_sub] at h0
      split_ifs with hs
      · simp only [hs, ↓reduceDIte] at h0
        simpa only [neg_mul] using h0
      · simp
    | succ m =>
      rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hPcoeff m, hPcoeff (m + 1)]
      by_cases hm : m + 1 < s + 1
      · have hstep := hc ⟨m + 1, hm⟩
        dsimp only [shiftDiffOp] at hstep
        simp only [Nat.succ_pos, Nat.add_sub_cancel, ↓reduceDIte] at hstep
        have hm' : m < s := by omega
        simp only [hm', ↓reduceDIte]
        split_ifs at hstep ⊢ <;> simpa using hstep
      · have hm1 : ¬ (m < s) := by omega
        have hm2 : ¬ (m + 1 < s) := by omega
        simp only [hm1, hm2, ↓reduceDIte]
        simp
  have hbound := div_two_X_sub_three_linf_contraction P B hQcoeff
  intro k
  have hk := hbound k.val
  rw [hPcoeff k.val] at hk
  simpa only [k.isLt, ↓reduceDIte, Fin.eta] using hk

/-- Telescoping identity for `shiftDiffOp` on any shifted orbit window `t + ·`. -/
private lemma shiftDiffOp_orbit_sum (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    {s : ℕ} (q : Fin s → ℤ) (t : ℕ) :
    ∑ r : Fin (s + 1), shiftDiffOp q r * (y (t + r.val) : ℤ) =
      ∑ r : Fin s, q r * (ε (t + r.val) : ℤ) := by
  have hsplit : ∑ r : Fin (s + 1), shiftDiffOp q r * (y (t + r.val) : ℤ) =
      (∑ r : Fin (s + 1), (if h1 : 0 < r.val then 2 * q ⟨r.val - 1, by omega⟩ else 0) * (y (t + r.val) : ℤ)) -
      (∑ r : Fin (s + 1), (if h2 : r.val < s then 3 * q ⟨r.val, h2⟩ else 0) * (y (t + r.val) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    dsimp only [shiftDiffOp]
    ring
  rw [hsplit]
  have hsum1 : ∑ r : Fin (s + 1),
      (if h1 : 0 < r.val then 2 * q ⟨r.val - 1, by omega⟩ else 0) * (y (t + r.val) : ℤ) =
      ∑ r : Fin s, 2 * q r * (y (t + r.val + 1) : ℤ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    have hidx : t + (r.val + 1) = t + r.val + 1 := by omega
    rw [hidx]
  have hsum2 : ∑ r : Fin (s + 1),
      (if h2 : r.val < s then 3 * q ⟨r.val, h2⟩ else 0) * (y (t + r.val) : ℤ) =
      ∑ r : Fin s, 3 * q r * (y (t + r.val) : ℤ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [Fin.val_castSucc, r.isLt, ↓reduceDIte, Fin.eta]
  rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hr : (2 : ℤ) * y (t + r.val + 1) = 3 * y (t + r.val) + ε (t + r.val) := by
    exact_mod_cast hrec (t + r.val)
  calc 2 * q r * (y (t + r.val + 1) : ℤ) - 3 * q r * (y (t + r.val) : ℤ)
      = q r * (2 * (y (t + r.val + 1) : ℤ) - 3 * (y (t + r.val) : ℤ)) := by ring
    _ = q r * (ε (t + r.val) : ℤ) := by rw [hr]; ring

/-- Helper: if `a ∣ b` and `b ≠ 0` in `ℤ`, then `a ≤ |b|`. -/
private lemma int_le_abs_of_dvd {a b : ℤ} (hb : b ≠ 0) (hd : a ∣ b) : a ≤ |b| := by
  rcases abs_cases b with ⟨h, h0⟩ | ⟨h, h0⟩
  · rw [h]; exact Int.le_of_dvd (by omega) hd
  · rw [h]; exact Int.le_of_dvd (by omega) (dvd_neg.mpr hd)

/-- Support predicate: `v : Fin M → ℤ` is supported on `⋃_{c : Fin C} [t c, t c + m)`. -/
def SupportedOnClusters {M C : ℕ} (t : Fin C → ℕ) (m : ℕ) (v : Fin M → ℤ) : Prop :=
  ∀ i : Fin M, (∀ c : Fin C, ¬ (t c ≤ i.val ∧ i.val < t c + m)) → v i = 0

/-- Helper: strict `K`-spacing of `t : Fin C → ℕ` yields `t c₁ + (c₂ - c₁) * K ≤ t c₂`. -/
private lemma cluster_spacing_mul {C K : ℕ} (t : Fin C → ℕ)
    (hspace : ∀ c₁ c₂ : Fin C, c₁ < c₂ → t c₁ + K ≤ t c₂) :
    ∀ c₁ c₂ : Fin C, c₁ ≤ c₂ → t c₁ + (c₂.val - c₁.val) * K ≤ t c₂ := by
  intro c₁ c₂ hle
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hdiff : c₂.val - c₁.val = d := by omega
  rw [hdiff]
  induction d generalizing c₂ with
  | zero =>
    have heq : c₁ = c₂ := Fin.ext (by omega)
    subst heq; simp
  | succ d' ih =>
    have hprev_lt : c₁.val + d' < C := by omega
    let c_prev : Fin C := ⟨c₁.val + d', hprev_lt⟩
    have h1 := ih c_prev (by exact Nat.le_add_right c₁.val d') rfl (by dsimp [c_prev]; omega)
    have h2 := hspace c_prev c₂ (show c_prev.val < c₂.val by dsimp [c_prev]; omega)
    calc t c₁ + (d' + 1) * K = (t c₁ + d' * K) + K := by ring
      _ ≤ t c_prev + K := Nat.add_le_add_right h1 K
      _ ≤ t c₂ := h2

/-- Decomposition of a sum over `Fin M` for a vector supported on disjoint `m`-clusters
`[t c, t c + m)` into a double sum over `c : Fin C` and `r : Fin m`. -/
private lemma sum_over_clusters_clean {M C K m : ℕ} {α : Type*} [AddCommMonoid α]
    (t : Fin C → ℕ) (hmK : m < K)
    (hspace : ∀ c₁ c₂ : Fin C, c₁ < c₂ → t c₁ + K ≤ t c₂)
    (hfit : ∀ c : Fin C, t c + m ≤ M)
    (f : Fin M → α)
    (hsupp : ∀ i : Fin M, (∀ c : Fin C, ¬ (t c ≤ i.val ∧ i.val < t c + m)) → f i = 0) :
    ∑ i : Fin M, f i =
      ∑ c : Fin C, ∑ r : Fin m,
        f ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩ := by
  let S : Finset (Fin M) := Finset.univ.filter (fun i => ∃ c : Fin C, t c ≤ i.val ∧ i.val < t c + m)
  have hfilter : ∑ i : Fin M, f i = ∑ i ∈ S, f i := by
    refine (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)).symm
    rw [Finset.mem_filter] at hi
    exact hsupp i (fun c hc => hi ⟨Finset.mem_univ i, c, hc⟩)
  rw [hfilter, ← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun p : Fin C × Fin m => fun _ =>
      (⟨t p.1 + p.2.val, lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt (t p.1)) (hfit p.1)⟩ : Fin M))
    ?_ ?_ ?_ ?_
  · intro p _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, p.1, Nat.le_add_right _ _, Nat.add_lt_add_left p.2.isLt _⟩
  · rintro ⟨c₁, r₁⟩ _ ⟨c₂, r₂⟩ _ heq
    have hval : t c₁ + r₁.val = t c₂ + r₂.val := congrArg Fin.val heq
    have hc_eq : c₁ = c₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hs := hspace c₁ c₂ hlt
        have := r₁.isLt
        omega
      · have hs := hspace c₂ c₁ hgt
        have := r₂.isLt
        omega
    subst hc_eq
    have hr_eq : r₁ = r₂ := Fin.ext (by omega)
    exact Prod.ext rfl hr_eq
  · intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨_, c, hlo, hhi⟩ := hi
    refine ⟨(c, ⟨i.val - t c, by omega⟩), Finset.mem_univ _, ?_⟩
    exact Fin.ext (by dsimp only; omega)
  · intro p _; rfl

/-- **General `(L, M)` Clustered Base-`(3/2)^K` Dominance & `(2 S - 3 I)` Cluster Descent:**
For arbitrary `(L, M)`, any `1 ≤ m < K`, strictly `K`-spaced cluster anchors `t : Fin C → ℕ`
with `t c + m ≤ M`, and any nonzero `v ∈ ker(W_{L, M})` supported on `⋃_c [t c, t c + m)` with
`‖v‖_∞ ≤ B`, `B ≤ ((3/2)^K - 1) / (2^{m + 1} * ((3/2)^m - 1))`, and
`2^m * C * m * B < (3/2)^L`, induction on `m` produces `s < m` and a nonzero
`k ∈ ker(W_{L + s, M})` supported on `(m - s)`-clusters at `{t c}` with `‖k‖_∞ ≤ B`,
`Z_0(k) ≠ 0`, and `(2 : ℤ) ^ (L + s) ∣ Z_0(k)`. -/
theorem clustered_base_three_halves_K_dominance_descent (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (K M C B : ℕ) (t : Fin C → ℕ)
    (hspace : ∀ c₁ c₂ : Fin C, c₁ < c₂ → t c₁ + K ≤ t c₂) :
    ∀ m L : ℕ, 1 ≤ m → m < K →
      (∀ c : Fin C, t c + m ≤ M) →
      ∀ v : Fin M → ℤ, v ≠ 0 →
      SupportedOnClusters t m v →
      (∀ j < L, ∑ i : Fin M, v i * (ε (i.val + j) : ℤ) = 0) →
      (∀ i : Fin M, |v i| ≤ (B : ℤ)) →
      (B : ℝ) ≤ ((3 / 2 : ℝ) ^ K - 1) / ((2 : ℝ) ^ (m + 1) * ((3 / 2 : ℝ) ^ m - 1)) →
      (2 : ℝ) ^ m * (C : ℝ) * (m : ℝ) * (B : ℝ) < (3 / 2 : ℝ) ^ L →
      ∃ s < m, ∃ k : Fin M → ℤ,
        k ≠ 0 ∧
        SupportedOnClusters t (m - s) k ∧
        (∀ j < L + s, ∑ i : Fin M, k i * (ε (i.val + j) : ℤ) = 0) ∧
        (∀ i : Fin M, |k i| ≤ (B : ℤ)) ∧
        (∑ i : Fin M, k i * (y i.val : ℤ)) ≠ 0 ∧
        (2 : ℤ) ^ (L + s) ∣ (∑ i : Fin M, k i * (y i.val : ℤ)) := by
  intro m
  induction m with
  | zero => intro _ hm1; omega
  | succ m' ih =>
    intro L hm1 hmK hfit v hv_ne hsupp hker hB hB_dom hL_dom
    have hdiv := hankel_kernel_divisibility y ε hrec L M (fun i => i.val) v hker
    by_cases hZ0 : ∑ i : Fin M, v i * (y i.val : ℤ) ≠ 0
    · exact ⟨0, Nat.succ_pos m', v, hv_ne, by simpa using hsupp, by simpa using hker,
        hB, hZ0, by simpa using hdiv.2⟩
    · push Not at hZ0
      let Qc : Fin C → ℝ := fun c =>
        ∑ r : Fin (m' + 1),
          (v ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩ : ℝ) *
            (3 / 2 : ℝ) ^ r.val
      by_cases hQc_ex : ∃ c : Fin C, Qc c ≠ 0
      · exfalso
        have hZL : ∑ i : Fin M, v i * (y (i.val + L) : ℤ) = 0 := by
          have h1 := hdiv.1
          rw [hZ0, mul_zero] at h1
          have h2ne : (2 : ℤ) ^ L ≠ 0 := by positivity
          exact (mul_eq_zero.mp h1).resolve_left h2ne
        obtain ⟨α, R, hα, hR, htail⟩ := mahler_tail_exists y ε heps hrec hy0
        let S_nz : Finset (Fin C) := Finset.univ.filter (fun c => Qc c ≠ 0)
        have hS_ne : S_nz.Nonempty := by
          obtain ⟨c₀, hc₀⟩ := hQc_ex
          exact ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀⟩⟩
        let c_max : Fin C := S_nz.max' hS_ne
        have hc_max_ne : Qc c_max ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hS_ne)).2
        have hc_gt_zero : ∀ c : Fin C, c_max < c → Qc c = 0 := by
          intro c hgt
          by_contra hne
          exact not_lt_of_ge (Finset.le_max' S_nz c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩)) hgt
        have hQc_lb : 1 / (2 : ℝ) ^ m' ≤ |Qc c_max| := by
          let N_int : ℤ := ∑ r : Fin (m' + 1),
            v ⟨t c_max + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c_max)) (hfit c_max)⟩ *
              (3 : ℤ) ^ r.val * (2 : ℤ) ^ (m' - r.val)
          have hN_eq : (N_int : ℝ) = (2 : ℝ) ^ m' * Qc c_max := by
            dsimp only [N_int, Qc]
            push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            have hr : r.val ≤ m' := Nat.le_of_lt_succ r.isLt
            have hpow : (2 : ℝ) ^ m' = 2 ^ (m' - r.val) * 2 ^ r.val := by
              rw [← pow_add, Nat.sub_add_cancel hr]
            rw [div_pow, hpow]
            have h2r : (2 : ℝ) ^ r.val ≠ 0 := by positivity
            field_simp [h2r]
          have hN_ne : N_int ≠ 0 := by
            intro h0
            have : (2 : ℝ) ^ m' * Qc c_max = 0 := by rw [← hN_eq, h0]; simp
            have h2pos : (2 : ℝ) ^ m' ≠ 0 := by positivity
            exact hc_max_ne ((mul_eq_zero.mp this).resolve_left h2pos)
          have hN_abs : (1 : ℝ) ≤ |(N_int : ℝ)| := by
            have : (1 : ℤ) ≤ |N_int| := Int.one_le_abs hN_ne
            exact_mod_cast this
          rw [hN_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m')] at hN_abs
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m')]
          linarith
        have hQc_ub : ∀ c : Fin C, |Qc c| ≤ 2 * (B : ℝ) * ((3 / 2 : ℝ) ^ (m' + 1) - 1) := by
          intro c
          calc |Qc c|
              ≤ ∑ r : Fin (m' + 1),
                  |(v ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩ : ℝ) *
                    (3 / 2 : ℝ) ^ r.val| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r : Fin (m' + 1), (B : ℝ) * (3 / 2 : ℝ) ^ r.val := by
                refine Finset.sum_le_sum (fun r _ => ?_)
                rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ r.val)]
                have hBr : |(v ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩ : ℝ)| ≤ (B : ℝ) := by
                  exact_mod_cast hB ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩
                exact mul_le_mul_of_nonneg_right hBr (by positivity)
            _ = (B : ℝ) * ∑ r ∈ Finset.range (m' + 1), (3 / 2 : ℝ) ^ r := by
                rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
            _ = 2 * (B : ℝ) * ((3 / 2 : ℝ) ^ (m' + 1) - 1) := by
                have hgeom : ∑ r ∈ Finset.range (m' + 1), (3 / 2 : ℝ) ^ r =
                    ((3 / 2 : ℝ) ^ (m' + 1) - 1) / (3 / 2 - 1) := by
                  rw [eq_div_iff (by norm_num : (3 / 2 : ℝ) - 1 ≠ 0)]
                  exact geom_sum_mul (3 / 2 : ℝ) (m' + 1)
                rw [hgeom]
                ring
        have hPv_eq : ∑ i : Fin M, (v i : ℝ) * (3 / 2 : ℝ) ^ i.val =
            ∑ c : Fin C, (3 / 2 : ℝ) ^ (t c) * Qc c := by
          rw [sum_over_clusters_clean t hmK hspace hfit
            (fun i => (v i : ℝ) * (3 / 2 : ℝ) ^ i.val)
            (fun i hi => by rw [hsupp i hi]; simp)]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          dsimp only [Qc]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [pow_add]
          ring
        have hPv_split : ∑ c : Fin C, (3 / 2 : ℝ) ^ (t c) * Qc c =
            (3 / 2 : ℝ) ^ (t c_max) * Qc c_max +
              ∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
                (3 / 2 : ℝ) ^ (t c) * Qc c := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin C => c < c_max)]
          rw [add_comm]
          congr 1
          rw [Finset.sum_eq_single c_max]
          · intro c hmem hne
            rw [Finset.mem_filter] at hmem
            have hgt : c_max < c := lt_of_le_of_ne (not_lt.mp hmem.2) (Ne.symm hne)
            simp [hc_gt_zero c hgt]
          · intro hnot
            exfalso
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ c_max, lt_irrefl c_max⟩)
        have h32K_gt_one : (1 : ℝ) < (3 / 2 : ℝ) ^ K := one_lt_pow₀ (by norm_num) (by omega)
        have h32K_sub_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ K - 1 := by linarith
        have htail_pow : ∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
            (3 / 2 : ℝ) ^ (t c) ≤
            (3 / 2 : ℝ) ^ (t c_max) / ((3 / 2 : ℝ) ^ K - 1) := by
          have h1 : ∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
              (3 / 2 : ℝ) ^ (t c) ≤
              ∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
                (3 / 2 : ℝ) ^ (t c_max) * ((2 / 3 : ℝ) ^ K) ^ (c_max.val - c.val) := by
            refine Finset.sum_le_sum (fun c hc => ?_)
            rw [Finset.mem_filter] at hc
            have hsp := cluster_spacing_mul t hspace c c_max (le_of_lt hc.2)
            have hpow_le : (3 / 2 : ℝ) ^ (t c + (c_max.val - c.val) * K) ≤
                (3 / 2 : ℝ) ^ (t c_max) :=
              pow_le_pow_right₀ (by norm_num) hsp
            rw [pow_add, mul_comm (c_max.val - c.val) K, pow_mul] at hpow_le
            have hmul_inv : ((3 / 2 : ℝ) ^ K) ^ (c_max.val - c.val) *
                ((2 / 3 : ℝ) ^ K) ^ (c_max.val - c.val) = 1 := by
              rw [← mul_pow, ← mul_pow]
              norm_num
            have hnn : (0 : ℝ) ≤ ((2 / 3 : ℝ) ^ K) ^ (c_max.val - c.val) := by positivity
            calc (3 / 2 : ℝ) ^ (t c)
                = (3 / 2 : ℝ) ^ (t c) *
                    (((3 / 2 : ℝ) ^ K) ^ (c_max.val - c.val) *
                      ((2 / 3 : ℝ) ^ K) ^ (c_max.val - c.val)) := by rw [hmul_inv, mul_one]
              _ = ((3 / 2 : ℝ) ^ (t c) * ((3 / 2 : ℝ) ^ K) ^ (c_max.val - c.val)) *
                    ((2 / 3 : ℝ) ^ K) ^ (c_max.val - c.val) := by ring
              _ ≤ (3 / 2 : ℝ) ^ (t c_max) * ((2 / 3 : ℝ) ^ K) ^ (c_max.val - c.val) :=
                mul_le_mul_of_nonneg_right hpow_le hnn
          have h2 : ∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
              ((2 / 3 : ℝ) ^ K) ^ (c_max.val - c.val) =
              ∑ j ∈ Finset.range c_max.val, ((2 / 3 : ℝ) ^ K) ^ (j + 1) := by
            refine Finset.sum_bij (fun c _ => c_max.val - c.val - 1) ?_ ?_ ?_ ?_
            · intro c hc
              rw [Finset.mem_filter] at hc
              rw [Finset.mem_range]
              have : c.val < c_max.val := hc.2
              omega
            · intro c₁ hc₁ c₂ hc₂ heq
              rw [Finset.mem_filter] at hc₁ hc₂
              have h1' : c₁.val < c_max.val := hc₁.2
              have h2' : c₂.val < c_max.val := hc₂.2
              exact Fin.ext (by omega)
            · intro j hj
              rw [Finset.mem_range] at hj
              refine ⟨⟨c_max.val - 1 - j, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show c_max.val - 1 - j < c_max.val; omega⟩,
                by dsimp; omega⟩
            · intro c hc
              rw [Finset.mem_filter] at hc
              have : c.val < c_max.val := hc.2
              congr 1; omega
          have h3 : ∑ j ∈ Finset.range c_max.val, ((2 / 3 : ℝ) ^ K) ^ (j + 1) ≤
              1 / ((3 / 2 : ℝ) ^ K - 1) := by
            set ρ : ℝ := (2 / 3 : ℝ) ^ K
            have hρ_lt : ρ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
            have h1mρ : 0 < 1 - ρ := by linarith
            have hsum_eq : ∑ j ∈ Finset.range c_max.val, ρ ^ (j + 1) =
                ρ * (1 - ρ ^ c_max.val) / (1 - ρ) := by
              have : ∑ j ∈ Finset.range c_max.val, ρ ^ (j + 1) =
                  ρ * ∑ j ∈ Finset.range c_max.val, ρ ^ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
              rw [this, mul_div_assoc]
              congr 1
              rw [eq_div_iff (ne_of_gt h1mρ)]
              have := geom_sum_mul ρ c_max.val
              linarith
            have hρ_ident : ρ / (1 - ρ) = 1 / ((3 / 2 : ℝ) ^ K - 1) := by
              rw [div_eq_div_iff (ne_of_gt h1mρ) (ne_of_gt h32K_sub_pos)]
              dsimp only [ρ]
              have hmul : (2 / 3 : ℝ) ^ K * (3 / 2 : ℝ) ^ K = 1 := by rw [← mul_pow]; norm_num
              linarith
            rw [hsum_eq, ← hρ_ident]
            have hρ_nn : 0 ≤ ρ := by positivity
            have hpow_nn : 0 ≤ ρ ^ c_max.val := by positivity
            rw [div_le_div_iff_of_pos_right h1mρ]
            nlinarith
          calc ∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max), (3 / 2 : ℝ) ^ (t c)
              ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
                  (3 / 2 : ℝ) ^ (t c_max) * ((2 / 3 : ℝ) ^ K) ^ (c_max.val - c.val) := h1
            _ = (3 / 2 : ℝ) ^ (t c_max) *
                  ∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
                    ((2 / 3 : ℝ) ^ K) ^ (c_max.val - c.val) := by rw [← Finset.mul_sum]
            _ = (3 / 2 : ℝ) ^ (t c_max) *
                  ∑ j ∈ Finset.range c_max.val, ((2 / 3 : ℝ) ^ K) ^ (j + 1) := by rw [h2]
            _ ≤ (3 / 2 : ℝ) ^ (t c_max) * (1 / ((3 / 2 : ℝ) ^ K - 1)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = (3 / 2 : ℝ) ^ (t c_max) / ((3 / 2 : ℝ) ^ K - 1) := by ring
        have htail_ub : |∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
            (3 / 2 : ℝ) ^ (t c) * Qc c| ≤ (3 / 2 : ℝ) ^ (t c_max) / (2 : ℝ) ^ (m' + 1) := by
          have hm_sub_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ (m' + 1) - 1 := by
            have : (1 : ℝ) < (3 / 2 : ℝ) ^ (m' + 1) := one_lt_pow₀ (by norm_num) (by omega)
            linarith
          have hdenom_pos : (0 : ℝ) < (2 : ℝ) ^ (m' + 1 + 1) * ((3 / 2 : ℝ) ^ (m' + 1) - 1) := by
            positivity
          have hB_mul : 2 * (B : ℝ) * ((3 / 2 : ℝ) ^ (m' + 1) - 1) / ((3 / 2 : ℝ) ^ K - 1) ≤
              1 / (2 : ℝ) ^ (m' + 1) := by
            rw [div_le_iff₀ h32K_sub_pos]
            have hB' := (le_div_iff₀ hdenom_pos).mp hB_dom
            have h2pow : (2 : ℝ) ^ (m' + 1 + 1) = 2 * (2 : ℝ) ^ (m' + 1) := by rw [pow_succ]; ring
            rw [h2pow] at hB'
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m' + 1) := by positivity
            rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
            nlinarith
          calc |∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
                  (3 / 2 : ℝ) ^ (t c) * Qc c|
              ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
                  |(3 / 2 : ℝ) ^ (t c) * Qc c| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
                  (3 / 2 : ℝ) ^ (t c) * (2 * (B : ℝ) * ((3 / 2 : ℝ) ^ (m' + 1) - 1)) := by
                refine Finset.sum_le_sum (fun c _ => ?_)
                rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (t c))]
                exact mul_le_mul_of_nonneg_left (hQc_ub c) (by positivity)
            _ = (2 * (B : ℝ) * ((3 / 2 : ℝ) ^ (m' + 1) - 1)) *
                  ∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max), (3 / 2 : ℝ) ^ (t c) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun c _ => by ring)
            _ ≤ (2 * (B : ℝ) * ((3 / 2 : ℝ) ^ (m' + 1) - 1)) *
                  ((3 / 2 : ℝ) ^ (t c_max) / ((3 / 2 : ℝ) ^ K - 1)) :=
              mul_le_mul_of_nonneg_left htail_pow (by positivity)
            _ = (3 / 2 : ℝ) ^ (t c_max) *
                  (2 * (B : ℝ) * ((3 / 2 : ℝ) ^ (m' + 1) - 1) / ((3 / 2 : ℝ) ^ K - 1)) := by ring
            _ ≤ (3 / 2 : ℝ) ^ (t c_max) * (1 / (2 : ℝ) ^ (m' + 1)) :=
              mul_le_mul_of_nonneg_left hB_mul (by positivity)
            _ = (3 / 2 : ℝ) ^ (t c_max) / (2 : ℝ) ^ (m' + 1) := by ring
        have hPv_lb : 1 / (2 : ℝ) ^ (m' + 1) ≤ |∑ i : Fin M, (v i : ℝ) * (3 / 2 : ℝ) ^ i.val| := by
          rw [hPv_eq, hPv_split]
          have htri : |(3 / 2 : ℝ) ^ (t c_max) * Qc c_max| -
              |∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
                (3 / 2 : ℝ) ^ (t c) * Qc c| ≤
              |(3 / 2 : ℝ) ^ (t c_max) * Qc c_max +
                ∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
                  (3 / 2 : ℝ) ^ (t c) * Qc c| := by
            linarith [abs_sub_abs_le_abs_add ((3 / 2 : ℝ) ^ (t c_max) * Qc c_max)
              (∑ c ∈ Finset.univ.filter (fun c : Fin C => c < c_max),
                (3 / 2 : ℝ) ^ (t c) * Qc c)]
          have hlead : (3 / 2 : ℝ) ^ (t c_max) / (2 : ℝ) ^ m' ≤
              |(3 / 2 : ℝ) ^ (t c_max) * Qc c_max| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (t c_max))]
            calc (3 / 2 : ℝ) ^ (t c_max) / (2 : ℝ) ^ m'
                = (3 / 2 : ℝ) ^ (t c_max) * (1 / (2 : ℝ) ^ m') := by ring
              _ ≤ (3 / 2 : ℝ) ^ (t c_max) * |Qc c_max| :=
                mul_le_mul_of_nonneg_left hQc_lb (by positivity)
          have hhalf : (3 / 2 : ℝ) ^ (t c_max) / (2 : ℝ) ^ m' -
              (3 / 2 : ℝ) ^ (t c_max) / (2 : ℝ) ^ (m' + 1) =
              (3 / 2 : ℝ) ^ (t c_max) / (2 : ℝ) ^ (m' + 1) := by
            rw [pow_succ]; ring
          have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (t c_max) := one_le_pow₀ (by norm_num)
          have hdiv_le : 1 / (2 : ℝ) ^ (m' + 1) ≤ (3 / 2 : ℝ) ^ (t c_max) / (2 : ℝ) ^ (m' + 1) :=
            div_le_div_of_nonneg_right hge1 (by positivity)
          linarith
        have hZL_real : ∑ i : Fin M, (v i : ℝ) * (y (i.val + L) : ℝ) = 0 := by exact_mod_cast hZL
        have hmahler_eq : (3 / 2 : ℝ) ^ L * α * (∑ i : Fin M, (v i : ℝ) * (3 / 2 : ℝ) ^ i.val) =
            ∑ i : Fin M, (v i : ℝ) * R (i.val + L) := by
          have hsub : ∑ i : Fin M, (v i : ℝ) * ((3 / 2 : ℝ) ^ (i.val + L) * α - R (i.val + L)) = 0 := by
            rw [← hZL_real]
            refine Finset.sum_congr rfl (fun i _ => by rw [htail (i.val + L)])
          simp only [mul_sub, Finset.sum_sub_distrib] at hsub
          have hlhs : ∑ i : Fin M, (v i : ℝ) * ((3 / 2 : ℝ) ^ (i.val + L) * α) =
              (3 / 2 : ℝ) ^ L * α * ∑ i : Fin M, (v i : ℝ) * (3 / 2 : ℝ) ^ i.val := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => by rw [pow_add]; ring)
          linarith
        have hR_ub : |∑ i : Fin M, (v i : ℝ) * R (i.val + L)| ≤
            (C : ℝ) * ((m' + 1 : ℕ) : ℝ) * (B : ℝ) := by
          rw [sum_over_clusters_clean t hmK hspace hfit
            (fun i => (v i : ℝ) * R (i.val + L))
            (fun i hi => by rw [hsupp i hi]; simp)]
          calc |∑ c : Fin C, ∑ r : Fin (m' + 1),
                  (v ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩ : ℝ) *
                    R (t c + r.val + L)|
              ≤ ∑ c : Fin C, |∑ r : Fin (m' + 1),
                  (v ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩ : ℝ) *
                    R (t c + r.val + L)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ c : Fin C, ∑ r : Fin (m' + 1),
                  |(v ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩ : ℝ) *
                    R (t c + r.val + L)| :=
                Finset.sum_le_sum (fun c _ => Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ _c : Fin C, ∑ _r : Fin (m' + 1), (B : ℝ) := by
                refine Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun r _ => ?_))
                rw [abs_mul, abs_of_nonneg (hR _).1]
                let idx_cr : Fin M := ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩
                have hBv : |(v idx_cr : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB idx_cr
                nlinarith [(hR (t c + r.val + L)).2, abs_nonneg (v idx_cr : ℝ)]
            _ = (C : ℝ) * ((m' + 1 : ℕ) : ℝ) * (B : ℝ) := by simp [mul_assoc]
        have hcontra : (3 / 2 : ℝ) ^ L / (2 : ℝ) ^ (m' + 1) ≤
            (C : ℝ) * ((m' + 1 : ℕ) : ℝ) * (B : ℝ) := by
          calc (3 / 2 : ℝ) ^ L / (2 : ℝ) ^ (m' + 1)
              = (3 / 2 : ℝ) ^ L * (1 * (1 / (2 : ℝ) ^ (m' + 1))) := by ring
            _ ≤ (3 / 2 : ℝ) ^ L * (α * |∑ i : Fin M, (v i : ℝ) * (3 / 2 : ℝ) ^ i.val|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hα hPv_lb (by positivity) (by linarith)) (by positivity)
            _ = |(3 / 2 : ℝ) ^ L * α * (∑ i : Fin M, (v i : ℝ) * (3 / 2 : ℝ) ^ i.val)| := by
                rw [← mul_assoc, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ L * α)]
            _ = |∑ i : Fin M, (v i : ℝ) * R (i.val + L)| := by rw [hmahler_eq]
            _ ≤ (C : ℝ) * ((m' + 1 : ℕ) : ℝ) * (B : ℝ) := hR_ub
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m' + 1) := by positivity
        have := (div_le_iff₀ h2pos).mp hcontra
        nlinarith
      · push Not at hQc_ex
        cases m' with
        | zero =>
          exfalso
          apply hv_ne
          ext i
          by_cases hi : ∃ c : Fin C, t c ≤ i.val ∧ i.val < t c + 1
          · obtain ⟨c, hlo, hhi⟩ := hi
            have hQc0 := hQc_ex c
            dsimp only [Qc] at hQc0
            rw [Fin.sum_univ_one] at hQc0
            simp only [Fin.val_zero, add_zero, pow_zero, mul_one] at hQc0
            have hidx : (⟨t c, lt_of_lt_of_le (Nat.add_lt_add_left (by omega : 0 < 1) (t c)) (hfit c)⟩ : Fin M) = i :=
              Fin.ext (by dsimp only; omega)
            rw [hidx] at hQc0
            exact_mod_cast hQc0
          · exact hsupp i (fun c hc => hi ⟨c, hc⟩)
        | succ m'' =>
          have hfac : ∀ c : Fin C, ∃ kc : Fin (m'' + 1) → ℤ,
              shiftDiffOp kc = fun r : Fin (m'' + 2) =>
                v ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩ :=
            fun c => shiftDiffOp_exists_of_eval_three_halves_eq_zero _ (hQc_ex c)
          choose kc hkc using hfac
          have hkc_B : ∀ (c : Fin C) (r : Fin (m'' + 1)), |kc c r| ≤ (B : ℤ) := by
            intro c
            refine shiftDiffOp_linf_contraction (kc c) B (fun r => ?_)
            rw [hkc c]
            exact hB _
          let k : Fin M → ℤ := fun i =>
            if h : ∃ c : Fin C, t c ≤ i.val ∧ i.val < t c + (m'' + 1) then
              kc (Classical.choose h) ⟨i.val - t (Classical.choose h), by
                have hc := Classical.choose_spec h; omega⟩
            else 0
          have hk_at : ∀ (c : Fin C) (r : Fin (m'' + 1)),
              k ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left (by omega : r.val < m'' + 2) (t c)) (hfit c)⟩ =
                kc c r := by
            intro c r
            have hex : ∃ c' : Fin C, t c' ≤ t c + r.val ∧ t c + r.val < t c' + (m'' + 1) :=
              ⟨c, Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩
            dsimp only [k]
            simp only [hex, ↓reduceDIte]
            have hspec := Classical.choose_spec hex
            have hc_eq : Classical.choose hex = c := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := hspace (Classical.choose hex) c hlt; omega
              · have := hspace c (Classical.choose hex) hgt; have := r.isLt; omega
            have hcongr : ∀ (c' : Fin C) (h' : t c + r.val - t c' < m'' + 1),
                c' = c → kc c' ⟨t c + r.val - t c', h'⟩ = kc c r := by
              rintro c' h' rfl
              congr 1
              exact Fin.ext (by dsimp only; omega)
            exact hcongr _ _ hc_eq
          have hk_supp : SupportedOnClusters t (m'' + 1) k := by
            intro i hi
            have hnot : ¬ (∃ c : Fin C, t c ≤ i.val ∧ i.val < t c + (m'' + 1)) := by
              rintro ⟨c, hlo, hhi⟩; exact hi c ⟨hlo, hhi⟩
            dsimp only [k]
            simp only [hnot, ↓reduceDIte]
          have hk_B : ∀ i : Fin M, |k i| ≤ (B : ℤ) := by
            intro i
            dsimp only [k]
            split_ifs with h
            · exact hkc_B _ _
            · simp
          have hk_ne : k ≠ 0 := by
            intro hk0
            apply hv_ne
            ext i
            by_cases hi : ∃ c : Fin C, t c ≤ i.val ∧ i.val < t c + (m'' + 2)
            · obtain ⟨c, hlo, hhi⟩ := hi
              have hkc0 : kc c = 0 := by
                ext r
                have := hk_at c r
                rw [hk0] at this
                exact this.symm
              have hv_eq := congr_fun (hkc c) ⟨i.val - t c, by omega⟩
              have hidx : (⟨t c + (i.val - t c), lt_of_lt_of_le (Nat.add_lt_add_left (by omega : i.val - t c < m'' + 2) (t c)) (hfit c)⟩ : Fin M) = i :=
                Fin.ext (by dsimp only; omega)
              rw [hidx] at hv_eq
              rw [← hv_eq, hkc0]
              dsimp only [shiftDiffOp]
              simp
            · exact hsupp i (fun c hc => hi ⟨c, hc⟩)
          have hk_ker : ∀ j < L + 1, ∑ i : Fin M, k i * (ε (i.val + j) : ℤ) = 0 := by
            intro j hj
            have hZj0 : ∑ i : Fin M, v i * (y (i.val + j) : ℤ) = 0 := by
              have hdiv_j := (hankel_kernel_divisibility y ε hrec j M (fun i => i.val) v
                (fun m' hm' => hker m' (by omega))).1
              rw [hZ0, mul_zero] at hdiv_j
              have h2j : (2 : ℤ) ^ j ≠ 0 := by positivity
              exact (mul_eq_zero.mp hdiv_j).resolve_left h2j
            have hfit' : ∀ c : Fin C, t c + (m'' + 1) ≤ M := fun c => le_trans (by omega) (hfit c)
            have hsum_k : ∑ i : Fin M, k i * (ε (i.val + j) : ℤ) =
                ∑ c : Fin C, ∑ r : Fin (m'' + 1), kc c r * (ε (t c + j + r.val) : ℤ) := by
              rw [sum_over_clusters_clean t (by omega : m'' + 1 < K) hspace hfit'
                (fun i => k i * (ε (i.val + j) : ℤ))
                (fun i hi => by rw [hk_supp i hi]; simp)]
              refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun r _ => ?_))
              have h1 := hk_at c r
              have hidx : t c + r.val + j = t c + j + r.val := by omega
              rw [hidx]
              congr 1
            have hsum_v : ∑ i : Fin M, v i * (y (i.val + j) : ℤ) =
                ∑ c : Fin C, ∑ r : Fin (m'' + 2),
                  shiftDiffOp (kc c) r * (y (t c + j + r.val) : ℤ) := by
              rw [sum_over_clusters_clean t hmK hspace hfit
                (fun i => v i * (y (i.val + j) : ℤ))
                (fun i hi => by rw [hsupp i hi]; simp)]
              refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun r _ => ?_))
              have h1 := congr_fun (hkc c) r
              have hidx : t c + r.val + j = t c + j + r.val := by omega
              rw [hidx, ← h1]
            rw [hsum_k]
            have heq : ∑ c : Fin C, ∑ r : Fin (m'' + 1), kc c r * (ε (t c + j + r.val) : ℤ) =
                ∑ c : Fin C, ∑ r : Fin (m'' + 2),
                  shiftDiffOp (kc c) r * (y (t c + j + r.val) : ℤ) :=
              Finset.sum_congr rfl (fun c _ => (shiftDiffOp_orbit_sum y ε hrec (kc c) (t c + j)).symm)
            rw [heq, ← hsum_v, hZj0]
          have hB_dom' : (B : ℝ) ≤
              ((3 / 2 : ℝ) ^ K - 1) / ((2 : ℝ) ^ (m'' + 1 + 1) * ((3 / 2 : ℝ) ^ (m'' + 1) - 1)) := by
            refine le_trans hB_dom ?_
            have hnum_nn : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ K - 1 := by
              have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
              linarith
            have hd1_pos : (0 : ℝ) < (2 : ℝ) ^ (m'' + 1 + 1) * ((3 / 2 : ℝ) ^ (m'' + 1) - 1) := by
              have : (1 : ℝ) < (3 / 2 : ℝ) ^ (m'' + 1) := one_lt_pow₀ (by norm_num) (by omega)
              positivity
            have hd_le : (2 : ℝ) ^ (m'' + 1 + 1) * ((3 / 2 : ℝ) ^ (m'' + 1) - 1) ≤
                (2 : ℝ) ^ (m'' + 2 + 1) * ((3 / 2 : ℝ) ^ (m'' + 2) - 1) := by
              have h2le : (2 : ℝ) ^ (m'' + 1 + 1) ≤ (2 : ℝ) ^ (m'' + 2 + 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have h3le : (3 / 2 : ℝ) ^ (m'' + 1) - 1 ≤ (3 / 2 : ℝ) ^ (m'' + 2) - 1 := by
                have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega : m'' + 1 ≤ m'' + 2)
                linarith
              have h3nn : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (m'' + 1) - 1 := by
                have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (m'' + 1) := one_le_pow₀ (by norm_num)
                linarith
              exact mul_le_mul h2le h3le h3nn (by positivity)
            exact div_le_div_of_nonneg_left hnum_nn hd1_pos hd_le
          have hL_dom' : (2 : ℝ) ^ (m'' + 1) * (C : ℝ) * ((m'' + 1 : ℕ) : ℝ) * (B : ℝ) <
              (3 / 2 : ℝ) ^ (L + 1) := by
            have h1 : (2 : ℝ) ^ (m'' + 1) * (C : ℝ) * ((m'' + 1 : ℕ) : ℝ) * (B : ℝ) ≤
                (2 : ℝ) ^ (m'' + 2) * (C : ℝ) * ((m'' + 2 : ℕ) : ℝ) * (B : ℝ) := by
              have h2le : (2 : ℝ) ^ (m'' + 1) ≤ (2 : ℝ) ^ (m'' + 2) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hmle : ((m'' + 1 : ℕ) : ℝ) ≤ ((m'' + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m'' + 1 ≤ m'' + 2)
              have h3 := mul_le_mul h2le hmle (by positivity) (by positivity)
              have hCB : (0 : ℝ) ≤ (C : ℝ) * (B : ℝ) := by positivity
              nlinarith
            have h2 : (3 / 2 : ℝ) ^ L ≤ (3 / 2 : ℝ) ^ (L + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          obtain ⟨s', hs', k', hk'_ne, hk'_supp, hk'_ker, hk'_B, hk'_Z0, hk'_dvd⟩ :=
            ih (L + 1) (by omega) (by omega) (fun c => le_trans (by omega) (hfit c))
              k hk_ne hk_supp hk_ker hk_B hB_dom' hL_dom'
          refine ⟨s' + 1, by omega, k', hk'_ne, ?_, ?_, hk'_B, hk'_Z0, ?_⟩
          · have hsub : m'' + 1 + 1 - (s' + 1) = m'' + 1 - s' := by omega
            rwa [hsub]
          · have hadd : L + (s' + 1) = L + 1 + s' := by omega
            rwa [hadd]
          · have hadd : L + (s' + 1) = L + 1 + s' := by omega
            rwa [hadd]

/-! ## Section 1: Pure-Integer Beatty Anchors & Universal Discrepancy Span -/

/-- Pure-integer Beatty anchor `t(c) = ⌊c * p / N₀⌋`. -/
def beattyAnchor (p N₀ c : ℕ) : ℕ := (c * p) / N₀

/-- Integer-scaled discrepancy `δ(n) = N₀ * T(n) - n * p` (where `p = T N₀`). -/
def gapDiscrepancy (p N₀ : ℕ) (T : ℕ → ℕ) (n : ℕ) : ℤ :=
  (N₀ : ℤ) * (T n : ℤ) - (n : ℤ) * (p : ℤ)

/-- Helper: for an arbitrary `{K, K+1}` gap word up to `N₀`, `T` grows by at least `K` and at
most `K + 1` per step on `[0, N₀]`. -/
private lemma gap_word_step_bounds {K N₀ : ℕ} {T ε : ℕ → ℕ}
    (hgap : IsArbitraryGapWordUpTo K N₀ T ε) :
    ∀ a b, a ≤ b → b ≤ N₀ →
      T a + (b - a) * K ≤ T b ∧ T b ≤ T a + (b - a) * (K + 1) := by
  intro a b hab hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hsub : a + d - a = d := by omega
  rw [hsub]
  have haux : ∀ d', a + d' ≤ N₀ →
      T a + d' * K ≤ T (a + d') ∧ T (a + d') ≤ T a + d' * (K + 1) := by
    intro d'
    induction d' with
    | zero => intro _; simp
    | succ d'' ih =>
      intro hd
      have hlt : a + d'' < N₀ := by omega
      have ih' := ih (by omega)
      have hstep := hgap.2.1 (a + d'') hlt
      have hidx : a + (d'' + 1) = (a + d'') + 1 := by omega
      rw [hidx]
      constructor
      · calc T a + (d'' + 1) * K = (T a + d'' * K) + K := by ring
          _ ≤ T (a + d'') + K := Nat.add_le_add_right ih'.1 K
          _ ≤ T (a + d'' + 1) := hstep.1
      · calc T (a + d'' + 1) ≤ T (a + d'') + K + 1 := hstep.2
          _ ≤ (T a + d'' * (K + 1)) + K + 1 := by omega
          _ = T a + (d'' + 1) * (K + 1) := by ring
  exact haux d hb

/-- Helper: `K * n ≤ T n ≤ (K + 1) * n` for all `n ≤ N₀`. -/
private lemma gap_word_linear_bounds {K N₀ : ℕ} {T ε : ℕ → ℕ}
    (hgap : IsArbitraryGapWordUpTo K N₀ T ε) :
    ∀ n ≤ N₀, K * n ≤ T n ∧ T n ≤ (K + 1) * n := by
  intro n hn
  have h := gap_word_step_bounds hgap 0 n (Nat.zero_le n) hn
  rw [hgap.1] at h
  simp only [Nat.sub_zero, zero_add] at h
  exact ⟨by simpa [mul_comm] using h.1, by simpa [mul_comm] using h.2⟩

/-- **Beatty Anchor `K`-Spacing:** if `0 < N₀` and `K * N₀ ≤ p`, then for all `c₁ < c₂`,
`beattyAnchor p N₀ c₁ + K ≤ beattyAnchor p N₀ c₂`. -/
theorem beattyAnchor_K_spaced (K p N₀ c₁ c₂ : ℕ)
    (hN₀ : 0 < N₀) (hp : K * N₀ ≤ p) (hlt : c₁ < c₂) :
    beattyAnchor p N₀ c₁ + K ≤ beattyAnchor p N₀ c₂ := by
  dsimp only [beattyAnchor]
  have h1 : c₁ * p + K * N₀ ≤ (c₁ + 1) * p := by
    have : (c₁ + 1) * p = c₁ * p + p := by ring
    omega
  have h2 : (c₁ + 1) * p ≤ c₂ * p := Nat.mul_le_mul_right p hlt
  have h3 : c₁ * p + K * N₀ ≤ c₂ * p := le_trans h1 h2
  have hdiv := Nat.div_le_div_right (c := N₀) h3
  rwa [Nat.add_mul_div_right _ _ hN₀] at hdiv

/-- **Beatty Anchor Cluster Fit:** for `c < C`, `m ≤ K`, `0 < N₀`, `K * N₀ ≤ p`,
`beattyAnchor p N₀ c + m ≤ (C * p) / N₀`. -/
theorem beattyAnchor_cluster_fit (K p N₀ C m c : ℕ)
    (hN₀ : 0 < N₀) (hp : K * N₀ ≤ p) (hmK : m ≤ K) (hc : c < C) :
    beattyAnchor p N₀ c + m ≤ (C * p) / N₀ := by
  have hsp := beattyAnchor_K_spaced K p N₀ c C hN₀ hp hc
  dsimp only [beattyAnchor] at hsp ⊢
  omega

/-- **Beatty Anchor Horizon Bound:** for `N₀ = P + C`, `0 < N₀`, `K * N₀ ≤ p`, `m ≤ K`,
`c < C`, `s < m`, and `r < (P * p) / N₀`, we have `beattyAnchor p N₀ c + s + r < p`. -/
theorem beattyAnchor_horizon_lt (K p P C m c s r : ℕ)
    (hN₀ : 0 < P + C) (hp : K * (P + C) ≤ p) (hmK : m ≤ K)
    (hc : c < C) (hs : s < m) (hr : r < (P * p) / (P + C)) :
    beattyAnchor p (P + C) c + s + r < p := by
  have hfit := beattyAnchor_cluster_fit K p (P + C) C m c hN₀ hp hmK hc
  have hsum_le : (C * p) / (P + C) + (P * p) / (P + C) ≤ p := by
    have hmul : (P + C) * ((C * p) / (P + C) + (P * p) / (P + C)) ≤ (P + C) * p := by
      rw [mul_add]
      have h1 : (P + C) * ((C * p) / (P + C)) ≤ C * p := Nat.mul_div_le (C * p) (P + C)
      have h2 : (P + C) * ((P * p) / (P + C)) ≤ P * p := Nat.mul_div_le (P * p) (P + C)
      calc (P + C) * ((C * p) / (P + C)) + (P + C) * ((P * p) / (P + C))
          ≤ C * p + P * p := Nat.add_le_add h1 h2
        _ = (P + C) * p := by ring
    exact Nat.le_of_mul_le_mul_left hmul hN₀
  omega

/-- **Universal Discrepancy Span (`arbitrary_gap_word_universal_span`):**
For ANY `{K, K+1}` gap word up to `N₀` (`p = T N₀`), the integer discrepancy
`δ(n) = N₀ * T(n) - n * p` satisfies `4 * (δ(b) - δ(a)) ≤ N₀^2` for all `a, b ≤ N₀`,
and hence `δ(b) - δ(a) ≤ ((N₀ + 3) / 4 : ℕ) * N₀` with universal span `D = (N₀ + 3) / 4`. -/
theorem arbitrary_gap_word_universal_span (K N₀ : ℕ) (T ε : ℕ → ℕ)
    (hgap : IsArbitraryGapWordUpTo K N₀ T ε) :
    ∀ a ≤ N₀, ∀ b ≤ N₀,
      4 * (gapDiscrepancy (T N₀) N₀ T b - gapDiscrepancy (T N₀) N₀ T a) ≤ (N₀ : ℤ) ^ 2 ∧
      gapDiscrepancy (T N₀) N₀ T b - gapDiscrepancy (T N₀) N₀ T a ≤
        (((N₀ + 3) / 4 : ℕ) : ℤ) * (N₀ : ℤ) := by
  intro a ha b hb
  let S : ℕ → ℤ := fun n => (T n : ℤ) - (K : ℤ) * (n : ℤ)
  have hS_step : ∀ x y, x ≤ y → y ≤ N₀ → 0 ≤ S y - S x ∧ S y - S x ≤ (y : ℤ) - (x : ℤ) := by
    intro x y hxy hy
    have h := gap_word_step_bounds hgap x y hxy hy
    dsimp only [S]
    have h1 : (T x : ℤ) + ((y : ℤ) - (x : ℤ)) * (K : ℤ) ≤ (T y : ℤ) := by
      have : ((y - x : ℕ) : ℤ) = (y : ℤ) - (x : ℤ) := Nat.cast_sub hxy
      have h' : (T x : ℤ) + ((y - x : ℕ) : ℤ) * (K : ℤ) ≤ (T y : ℤ) := by exact_mod_cast h.1
      rwa [this] at h'
    have h2 : (T y : ℤ) ≤ (T x : ℤ) + ((y : ℤ) - (x : ℤ)) * ((K : ℤ) + 1) := by
      have : ((y - x : ℕ) : ℤ) = (y : ℤ) - (x : ℤ) := Nat.cast_sub hxy
      have h' : (T y : ℤ) ≤ (T x : ℤ) + ((y - x : ℕ) : ℤ) * ((K + 1 : ℕ) : ℤ) := by
        exact_mod_cast h.2
      push_cast at h'
      rwa [this] at h'
    constructor <;> linarith
  have hδ_eq : ∀ n, gapDiscrepancy (T N₀) N₀ T n = (N₀ : ℤ) * S n - (n : ℤ) * S N₀ := by
    intro n
    dsimp only [gapDiscrepancy, S]
    ring
  have h4 : 4 * (gapDiscrepancy (T N₀) N₀ T b - gapDiscrepancy (T N₀) N₀ T a) ≤ (N₀ : ℤ) ^ 2 := by
    rw [hδ_eq b, hδ_eq a]
    rcases le_total a b with hab | hba
    · set Δ : ℤ := S b - S a
      set u : ℤ := (b : ℤ) - (a : ℤ)
      have hΔ := hS_step a b hab hb
      have hSa_nn : 0 ≤ S a := by
        have := (hS_step 0 a (Nat.zero_le a) ha).1
        have hS0 : S 0 = 0 := by dsimp only [S]; rw [hgap.1]; simp
        linarith
      have hSb_le : S b ≤ S N₀ := by
        have := (hS_step b N₀ hb le_rfl).1
        linarith
      have hΔ_le_SN : Δ ≤ S N₀ := by dsimp only [Δ]; linarith
      have hu_nn : 0 ≤ u := by dsimp only [u]; omega
      have hid : ((N₀ : ℤ) * S b - (b : ℤ) * S N₀) - ((N₀ : ℤ) * S a - (a : ℤ) * S N₀) =
          ((N₀ : ℤ) - u) * Δ - u * (S N₀ - Δ) := by
        dsimp only [Δ, u]; ring
      rw [hid]
      have hle1 : ((N₀ : ℤ) - u) * Δ - u * (S N₀ - Δ) ≤ ((N₀ : ℤ) - Δ) * Δ := by
        nlinarith [hΔ.1, hΔ.2, hΔ_le_SN, hu_nn]
      nlinarith [sq_nonneg ((N₀ : ℤ) - 2 * Δ)]
    · set Δ : ℤ := S a - S b
      set u : ℤ := (a : ℤ) - (b : ℤ)
      set w : ℤ := S N₀ - Δ
      have hΔ := hS_step b a hba ha
      have hSb_le_b : S b ≤ (b : ℤ) := by
        have := (hS_step 0 b (Nat.zero_le b) hb).2
        have hS0 : S 0 = 0 := by dsimp only [S]; rw [hgap.1]; simp
        linarith
      have hSN_sub_Sa : S N₀ - S a ≤ (N₀ : ℤ) - (a : ℤ) := (hS_step a N₀ ha le_rfl).2
      have hSb_nn : 0 ≤ S b := by
        have := (hS_step 0 b (Nat.zero_le b) hb).1
        have hS0 : S 0 = 0 := by dsimp only [S]; rw [hgap.1]; simp
        linarith
      have hSa_le_SN : S a ≤ S N₀ := by
        have := (hS_step a N₀ ha le_rfl).1
        linarith
      have hw_nn : 0 ≤ w := by dsimp only [w, Δ]; linarith
      have hw_le : w ≤ (N₀ : ℤ) - u := by dsimp only [w, Δ, u]; linarith
      have hNu_nn : 0 ≤ (N₀ : ℤ) - u := by dsimp only [u]; omega
      have hid : ((N₀ : ℤ) * S b - (b : ℤ) * S N₀) - ((N₀ : ℤ) * S a - (a : ℤ) * S N₀) =
          u * w - ((N₀ : ℤ) - u) * Δ := by
        dsimp only [w, Δ, u]; ring
      rw [hid]
      have hle1 : u * w - ((N₀ : ℤ) - u) * Δ ≤ ((N₀ : ℤ) - w) * w := by
        nlinarith [hΔ.1, hw_nn, hw_le, hNu_nn]
      nlinarith [sq_nonneg ((N₀ : ℤ) - 2 * w)]
  refine ⟨h4, ?_⟩
  have hN4 : (N₀ : ℤ) ≤ 4 * (((N₀ + 3) / 4 : ℕ) : ℤ) := by
    have : N₀ ≤ 4 * ((N₀ + 3) / 4) := by omega
    exact_mod_cast this
  have hNsq : (N₀ : ℤ) ^ 2 ≤ 4 * (((N₀ + 3) / 4 : ℕ) : ℤ) * (N₀ : ℤ) := by
    have hN0_nn : (0 : ℤ) ≤ (N₀ : ℤ) := Nat.cast_nonneg N₀
    nlinarith
  linarith

/-! ## Section 2: Sharp `P * (m + D)` Row-Count Bound & Row-Sum `≤ C` Pigeonhole -/

/-- **Sharp Wrap-Around Row-Count Bound (`beatty_clustered_row_count_bound`):**
For ANY `{K, K+1}` gap word up to `N₀ = P + C` with discrepancy span `≤ D * N₀`, `1 ≤ P`,
`1 ≤ C`, `1 ≤ m`, `m + D ≤ K`, and Beatty anchors `t(c) = ⌊c * p / N₀⌋`, the set of active
rows `S_nz ⊆ Fin L` (`L = ⌊P * p / N₀⌋`) satisfies the **sharp** bound `S_nz.card ≤ P * (m + D)`
with zero `+ 1` penalty! -/
theorem beatty_clustered_row_count_bound (K P C m D : ℕ)
    (hP : 1 ≤ P) (hC : 1 ≤ C) (hm1 : 1 ≤ m) (hmD : m + D ≤ K)
    (T ε : ℕ → ℕ) (hgap : IsArbitraryGapWordUpTo K (P + C) T ε)
    (hspan : ∀ a ≤ P + C, ∀ b ≤ P + C,
      gapDiscrepancy (T (P + C)) (P + C) T b - gapDiscrepancy (T (P + C)) (P + C) T a ≤
        (D : ℤ) * ((P + C : ℕ) : ℤ)) :
    (Finset.univ.filter (fun r : Fin ((P * T (P + C)) / (P + C)) =>
      ∃ (c : Fin C) (s : Fin m),
        ε (beattyAnchor (T (P + C)) (P + C) c.val + s.val + r.val) ≠ 0)).card ≤
      P * (m + D) := by
  set N₀ : ℕ := P + C
  set p : ℕ := T N₀
  set L : ℕ := (P * p) / N₀
  have hN₀_pos : 0 < N₀ := by dsimp only [N₀]; omega
  have hp_ge : K * N₀ ≤ p := (gap_word_linear_bounds hgap N₀ le_rfl).1
  have hK_pos : 1 ≤ K := by omega
  have hp_pos : 0 < p := by
    have : 1 * 1 ≤ K * N₀ := Nat.mul_le_mul hK_pos hN₀_pos
    omega
  have hNL_le : (N₀ : ℤ) * (L : ℤ) ≤ (P : ℤ) * (p : ℤ) := by
    have : N₀ * L ≤ P * p := Nat.mul_div_le (P * p) N₀
    exact_mod_cast this
  -- Extract exact min and max of `δ(n)` on `0 ≤ n ≤ N₀`.
  let δ : ℕ → ℤ := gapDiscrepancy p N₀ T
  let S_δ : Finset ℤ := (Finset.range (N₀ + 1)).image δ
  have hS_δ_ne : S_δ.Nonempty := ⟨δ 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  let δ_min : ℤ := S_δ.min' hS_δ_ne
  let δ_max : ℤ := S_δ.max' hS_δ_ne
  have hδ_bounds : ∀ n ≤ N₀, δ_min ≤ δ n ∧ δ n ≤ δ_max := by
    intro n hn
    have hmem : δ n ∈ S_δ := Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
    exact ⟨Finset.min'_le S_δ _ hmem, Finset.le_max' S_δ _ hmem⟩
  have hδ_span : δ_max - δ_min ≤ (D : ℤ) * (N₀ : ℤ) := by
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S_δ hS_δ_ne)
    obtain ⟨b, hb, hb_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S_δ hS_δ_ne)
    rw [Finset.mem_range] at ha hb
    dsimp only [δ_min, δ_max]
    rw [← ha_eq, ← hb_eq]
    exact hspan a (by omega) b (by omega)
  -- Interval bounds `lo d`, `hi d`, and ceiling starting point `j₀ d`.
  let lo : ℤ → ℤ := fun d => d * (p : ℤ) + δ_min - ((m : ℤ) - 1) * (N₀ : ℤ)
  let hi : ℤ → ℤ := fun d => d * (p : ℤ) + δ_max + ((N₀ : ℤ) - 1)
  let j₀ : ℤ → ℤ := fun d => (lo d + (N₀ : ℤ) - 1) / (N₀ : ℤ)
  have hj₀_spec : ∀ d : ℤ, lo d ≤ (N₀ : ℤ) * j₀ d ∧ (N₀ : ℤ) * j₀ d ≤ lo d + (N₀ : ℤ) - 1 := by
    intro d
    dsimp only [j₀]
    have hN₀z : (0 : ℤ) < (N₀ : ℤ) := by exact_mod_cast hN₀_pos
    have hdiv := Int.emod_add_mul_ediv (lo d + (N₀ : ℤ) - 1) (N₀ : ℤ)
    have hmod_nn := Int.emod_nonneg (lo d + (N₀ : ℤ) - 1) (ne_of_gt hN₀z)
    have hmod_lt := Int.emod_lt_of_pos (lo d + (N₀ : ℤ) - 1) hN₀z
    constructor <;> linarith
  have hj₀_le : ∀ (d r : ℤ), lo d ≤ (N₀ : ℤ) * r → j₀ d ≤ r := by
    intro d r hlo
    have h2 := (hj₀_spec d).2
    have hN₀z : (0 : ℤ) < (N₀ : ℤ) := by exact_mod_cast hN₀_pos
    have hlt : (N₀ : ℤ) * j₀ d < (N₀ : ℤ) * (r + 1) := by linarith
    have : j₀ d < r + 1 := lt_of_mul_lt_mul_left hlt (le_of_lt hN₀z)
    omega
  have hj₀_lt : ∀ (d r : ℤ), (N₀ : ℤ) * r ≤ hi d → r < j₀ d + ((m + D : ℕ) : ℤ) := by
    intro d r hhi
    have h1 := (hj₀_spec d).1
    have hN₀z : (0 : ℤ) < (N₀ : ℤ) := by exact_mod_cast hN₀_pos
    have hmul : (N₀ : ℤ) * r < (N₀ : ℤ) * (j₀ d + ((m + D : ℕ) : ℤ)) := by
      push_cast
      dsimp only [lo, hi] at h1 hhi
      nlinarith [hδ_span]
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hN₀z)
  -- Smallest integer `d₀` with `hi d₀ ≥ 0`.
  let d₀ : ℤ := (-(δ_max + ((N₀ : ℤ) - 1)) + (p : ℤ) - 1) / (p : ℤ)
  have hd₀_ge0 : 0 ≤ hi d₀ := by
    dsimp only [hi, d₀]
    have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
    set A : ℤ := -(δ_max + ((N₀ : ℤ) - 1))
    have hdiv := Int.emod_add_mul_ediv (A + (p : ℤ) - 1) (p : ℤ)
    have hmod_lt := Int.emod_lt_of_pos (A + (p : ℤ) - 1) hpz
    have : A ≤ (p : ℤ) * ((A + (p : ℤ) - 1) / (p : ℤ)) := by linarith
    dsimp only [A] at this
    linarith
  have hd₀_min : ∀ d : ℤ, 0 ≤ hi d → d₀ ≤ d := by
    intro d hd
    dsimp only [hi] at hd
    dsimp only [d₀]
    have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
    set A : ℤ := -(δ_max + ((N₀ : ℤ) - 1))
    have hdiv := Int.emod_add_mul_ediv (A + (p : ℤ) - 1) (p : ℤ)
    have hmod_nn := Int.emod_nonneg (A + (p : ℤ) - 1) (ne_of_gt hpz)
    have hlt : (p : ℤ) * ((A + (p : ℤ) - 1) / (p : ℤ)) < (p : ℤ) * (d + 1) := by
      dsimp only [A] at hdiv ⊢
      linarith
    have : (A + (p : ℤ) - 1) / (p : ℤ) < d + 1 := lt_of_mul_lt_mul_left hlt (le_of_lt hpz)
    omega
  -- Exact wrap-around covering map `Fin P × Fin (m + D) → ℤ`.
  let f : Fin P × Fin (m + D) → ℤ := fun q =>
    if q.1.val = 0 then
      if j₀ (d₀ + (P : ℤ)) < (L : ℤ) then
        let x : ℤ := j₀ (d₀ + (P : ℤ)) + (q.2.val : ℤ)
        if x < (L : ℤ) then x else x - (L : ℤ)
      else
        j₀ d₀ + (q.2.val : ℤ)
    else
      j₀ (d₀ + (q.1.val : ℤ)) + (q.2.val : ℤ)
  let S_nz := Finset.univ.filter (fun r : Fin L =>
    ∃ (c : Fin C) (s : Fin m), ε (beattyAnchor p N₀ c.val + s.val + r.val) ≠ 0)
  have hsub : S_nz.image (fun r : Fin L => (r.val : ℤ)) ⊆ Finset.univ.image f := by
    intro rz hrz
    rw [Finset.mem_image] at hrz
    obtain ⟨r, hr, rfl⟩ := hrz
    rw [Finset.mem_filter] at hr
    obtain ⟨_, c, s, heps_ne⟩ := hr
    have hidx_lt : beattyAnchor p N₀ c.val + s.val + r.val < p :=
      beattyAnchor_horizon_lt K p P C m c.val s.val r.val hN₀_pos hp_ge (by omega) c.isLt s.isLt r.isLt
    have heps_eq1 : ε (beattyAnchor p N₀ c.val + s.val + r.val) = 1 := by
      have hle := hgap.2.2.1 _ hidx_lt
      omega
    obtain ⟨n, hn_lt, hTn⟩ := (hgap.2.2.2 _ hidx_lt).mp heps_eq1
    -- Express `N₀ * r` via `d = n - c` and `δ n`.
    let d : ℤ := (n : ℤ) - (c.val : ℤ)
    have hrem_c : (c.val : ℤ) * (p : ℤ) - ((N₀ : ℤ) - 1) ≤
        (N₀ : ℤ) * (beattyAnchor p N₀ c.val : ℤ) ∧
        (N₀ : ℤ) * (beattyAnchor p N₀ c.val : ℤ) ≤ (c.val : ℤ) * (p : ℤ) := by
      dsimp only [beattyAnchor]
      have hdiv := Nat.div_add_mod (c.val * p) N₀
      have hmod := Nat.mod_lt (c.val * p) hN₀_pos
      have hdiv_z : (N₀ : ℤ) * (((c.val * p) / N₀ : ℕ) : ℤ) + (((c.val * p) % N₀ : ℕ) : ℤ) =
          (c.val : ℤ) * (p : ℤ) := by exact_mod_cast hdiv
      have hmod_z : (((c.val * p) % N₀ : ℕ) : ℤ) ≤ (N₀ : ℤ) - 1 := by omega
      have hmod_nn : (0 : ℤ) ≤ (((c.val * p) % N₀ : ℕ) : ℤ) := Nat.cast_nonneg _
      constructor <;> linarith
    have hδn := hδ_bounds n (by omega)
    have hNr_eq : (N₀ : ℤ) * (r.val : ℤ) =
        (N₀ : ℤ) * (T n : ℤ) - (N₀ : ℤ) * (beattyAnchor p N₀ c.val : ℤ) - (N₀ : ℤ) * (s.val : ℤ) := by
      have hTn_z : (T n : ℤ) = (beattyAnchor p N₀ c.val : ℤ) + (s.val : ℤ) + (r.val : ℤ) := by
        exact_mod_cast hTn
      rw [hTn_z]; ring
    have hs_ub : (s.val : ℤ) ≤ (m : ℤ) - 1 := by have := s.isLt; omega
    have hs_nn : (0 : ℤ) ≤ (s.val : ℤ) := Nat.cast_nonneg _
    have hN₀_nn : (0 : ℤ) ≤ (N₀ : ℤ) := Nat.cast_nonneg _
    have hNr_lo : lo d ≤ (N₀ : ℤ) * (r.val : ℤ) := by
      dsimp only [lo, d]
      have hδ_def : (N₀ : ℤ) * (T n : ℤ) = (n : ℤ) * (p : ℤ) + δ n := by
        dsimp only [δ, gapDiscrepancy]; ring
      nlinarith [hrem_c.2, hδn.1, hs_ub, hN₀_nn]
    have hNr_hi : (N₀ : ℤ) * (r.val : ℤ) ≤ hi d := by
      dsimp only [hi, d]
      have hδ_def : (N₀ : ℤ) * (T n : ℤ) = (n : ℤ) * (p : ℤ) + δ n := by
        dsimp only [δ, gapDiscrepancy]; ring
      nlinarith [hrem_c.1, hδn.2, hs_nn, hN₀_nn]
    -- Deduce `d₀ ≤ d ≤ d₀ + P`.
    have hd_ge : d₀ ≤ d := by
      refine hd₀_min d ?_
      have : (0 : ℤ) ≤ (N₀ : ℤ) * (r.val : ℤ) := by positivity
      linarith
    have hd_le : d ≤ d₀ + (P : ℤ) := by
      by_contra hgt
      have hge1 : d₀ + (P : ℤ) + 1 ≤ d := by omega
      have hNr_lt : (N₀ : ℤ) * (r.val : ℤ) < (N₀ : ℤ) * (L : ℤ) := by
        have hN₀z : (0 : ℤ) < (N₀ : ℤ) := by exact_mod_cast hN₀_pos
        have hr_lt : (r.val : ℤ) < (L : ℤ) := by exact_mod_cast r.isLt
        exact mul_lt_mul_of_pos_left hr_lt hN₀z
      have hKN_le_p : (K : ℤ) * (N₀ : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_ge
      have hmD_le_K : ((m : ℤ) + (D : ℤ)) * (N₀ : ℤ) ≤ (K : ℤ) * (N₀ : ℤ) := by
        have : (m : ℤ) + (D : ℤ) ≤ (K : ℤ) := by exact_mod_cast hmD
        exact mul_le_mul_of_nonneg_right this hN₀_nn
      have hlo_ge : (N₀ : ℤ) * (L : ℤ) < lo d := by
        dsimp only [lo]
        dsimp only [hi] at hd₀_ge0
        have hdp : (d₀ + (P : ℤ) + 1) * (p : ℤ) ≤ d * (p : ℤ) :=
          mul_le_mul_of_nonneg_right hge1 (by positivity)
        nlinarith [hδ_span, hNL_le, hKN_le_p, hmD_le_K, hd₀_ge0]
      linarith
    -- Map `r` into `Finset.univ.image f`.
    rw [Finset.mem_image]
    have hr_lo := hj₀_le d (r.val : ℤ) hNr_lo
    have hr_hi := hj₀_lt d (r.val : ℤ) hNr_hi
    by_cases hd_eq0 : d = d₀
    · -- Boundary case `d = d₀` covered by `q.1 = 0`.
      rw [hd_eq0] at hNr_lo hNr_hi hr_lo hr_hi
      by_cases hwrap : j₀ (d₀ + (P : ℤ)) < (L : ℤ)
      · -- Wrap-around: `u = (r + L) - j₀ (d₀ + P) ∈ [0, m + D)`.
        have hrL_ge : j₀ (d₀ + (P : ℤ)) ≤ (r.val : ℤ) + (L : ℤ) := by
          have : (0 : ℤ) ≤ (r.val : ℤ) := Nat.cast_nonneg _
          linarith
        have hrL_lt : (r.val : ℤ) + (L : ℤ) < j₀ (d₀ + (P : ℤ)) + ((m + D : ℕ) : ℤ) := by
          have hN₀z : (0 : ℤ) < (N₀ : ℤ) := by exact_mod_cast hN₀_pos
          have h1 := (hj₀_spec (d₀ + (P : ℤ))).1
          dsimp only [lo] at h1
          dsimp only [hi] at hNr_hi
          have h1' : d₀ * (p : ℤ) + (P : ℤ) * (p : ℤ) + δ_min - (m : ℤ) * (N₀ : ℤ) + (N₀ : ℤ) ≤
              (N₀ : ℤ) * j₀ (d₀ + (P : ℤ)) := by
            have heq : (d₀ + (P : ℤ)) * (p : ℤ) + δ_min - ((m : ℤ) - 1) * (N₀ : ℤ) =
                d₀ * (p : ℤ) + (P : ℤ) * (p : ℤ) + δ_min - (m : ℤ) * (N₀ : ℤ) + (N₀ : ℤ) := by ring
            linarith
          have hmul : (N₀ : ℤ) * ((r.val : ℤ) + (L : ℤ)) <
              (N₀ : ℤ) * (j₀ (d₀ + (P : ℤ)) + ((m + D : ℕ) : ℤ)) := by
            push_cast
            have hl : (N₀ : ℤ) * ((r.val : ℤ) + (L : ℤ)) =
                (N₀ : ℤ) * (r.val : ℤ) + (N₀ : ℤ) * (L : ℤ) := by ring
            have hr' : (N₀ : ℤ) * (j₀ (d₀ + (P : ℤ)) + ((m : ℤ) + (D : ℤ))) =
                (N₀ : ℤ) * j₀ (d₀ + (P : ℤ)) + (m : ℤ) * (N₀ : ℤ) + (D : ℤ) * (N₀ : ℤ) := by ring
            rw [hl, hr']
            linarith [h1', hNr_hi, hNL_le, hδ_span]
          exact lt_of_mul_lt_mul_left hmul (le_of_lt hN₀z)
        let u_nat : ℕ := Int.toNat ((r.val : ℤ) + (L : ℤ) - j₀ (d₀ + (P : ℤ)))
        have hu_eq : (u_nat : ℤ) = (r.val : ℤ) + (L : ℤ) - j₀ (d₀ + (P : ℤ)) :=
          Int.toNat_of_nonneg (by omega)
        have hu_lt : u_nat < m + D := by omega
        refine ⟨(⟨0, by omega⟩, ⟨u_nat, hu_lt⟩), Finset.mem_univ _, ?_⟩
        dsimp only [f]
        simp only [↓reduceIte, hwrap]
        have hx_eq : j₀ (d₀ + (P : ℤ)) + (u_nat : ℤ) = (r.val : ℤ) + (L : ℤ) := by omega
        have hx_ge : ¬ ((r.val : ℤ) + (L : ℤ) < (L : ℤ)) := by omega
        rw [hx_eq]
        simp only [hx_ge, ↓reduceIte]
        ring
      · -- No wrap-around needed: `j₀ (d₀ + P) ≥ L`, so `q.1 = 0` directly covers `I(d₀)`.
        let u_nat : ℕ := Int.toNat ((r.val : ℤ) - j₀ d₀)
        have hu_eq : (u_nat : ℤ) = (r.val : ℤ) - j₀ d₀ := Int.toNat_of_nonneg (by omega)
        have hu_lt : u_nat < m + D := by omega
        refine ⟨(⟨0, by omega⟩, ⟨u_nat, hu_lt⟩), Finset.mem_univ _, ?_⟩
        dsimp only [f]
        simp only [↓reduceIte, hwrap]
        omega
    · by_cases hd_eqP : d = d₀ + (P : ℤ)
      · -- Boundary case `d = d₀ + P` covered by `q.1 = 0` (forces `j₀ (d₀ + P) ≤ r < L`).
        rw [hd_eqP] at hNr_lo hNr_hi hr_lo hr_hi
        have hwrap : j₀ (d₀ + (P : ℤ)) < (L : ℤ) := by
          have hr_lt : (r.val : ℤ) < (L : ℤ) := by exact_mod_cast r.isLt
          omega
        let u_nat : ℕ := Int.toNat ((r.val : ℤ) - j₀ (d₀ + (P : ℤ)))
        have hu_eq : (u_nat : ℤ) = (r.val : ℤ) - j₀ (d₀ + (P : ℤ)) :=
          Int.toNat_of_nonneg (by omega)
        have hu_lt : u_nat < m + D := by omega
        refine ⟨(⟨0, by omega⟩, ⟨u_nat, hu_lt⟩), Finset.mem_univ _, ?_⟩
        dsimp only [f]
        simp only [↓reduceIte, hwrap]
        have hx_eq : j₀ (d₀ + (P : ℤ)) + (u_nat : ℤ) = (r.val : ℤ) := by omega
        have hr_lt : (r.val : ℤ) < (L : ℤ) := by exact_mod_cast r.isLt
        rw [hx_eq]
        simp only [hr_lt, ↓reduceIte]
      · -- Interior case `d₀ < d < d₀ + P`: covered by `k = d - d₀ ∈ {1, ..., P - 1}`.
        let k_nat : ℕ := Int.toNat (d - d₀)
        have hk_eq : (k_nat : ℤ) = d - d₀ := Int.toNat_of_nonneg (by omega)
        have hk_pos : k_nat ≠ 0 := by omega
        have hk_lt : k_nat < P := by omega
        let u_nat : ℕ := Int.toNat ((r.val : ℤ) - j₀ d)
        have hu_eq : (u_nat : ℤ) = (r.val : ℤ) - j₀ d := Int.toNat_of_nonneg (by omega)
        have hu_lt : u_nat < m + D := by omega
        refine ⟨(⟨k_nat, hk_lt⟩, ⟨u_nat, hu_lt⟩), Finset.mem_univ _, ?_⟩
        dsimp only [f]
        simp only [hk_pos, ↓reduceIte]
        have hd_rw : d₀ + (k_nat : ℤ) = d := by omega
        rw [hd_rw]
        omega
  have hinj : Function.Injective (fun r : Fin L => (r.val : ℤ)) := by
    intro r₁ r₂ heq
    exact Fin.ext (Int.ofNat.inj heq)
  calc S_nz.card
      = (S_nz.image (fun r : Fin L => (r.val : ℤ))).card :=
        (Finset.card_image_of_injective S_nz hinj).symm
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin P × Fin (m + D))).card := Finset.card_image_le
    _ = P * (m + D) := by simp [Finset.card_univ, Fintype.card_prod]

/-- **Clustered Row-Sum `≤ C` Bound (`beatty_clustered_row_sum_le_C`):**
For any `{K, K+1}` gap word up to `N₀ = P + C` and `m ≤ K`, each `m`-cluster
`[t(c) + r, t(c) + r + m)` contains at most one `1` of `ε`, so the total row sum across
all `C * m` clustered columns is `≤ C`. -/
theorem beatty_clustered_row_sum_le_C (K P C m : ℕ)
    (hP : 1 ≤ P) (hC : 1 ≤ C) (hmK : m ≤ K)
    (T ε : ℕ → ℕ) (hgap : IsArbitraryGapWordUpTo K (P + C) T ε)
    (r : Fin ((P * T (P + C)) / (P + C))) :
    ∑ c : Fin C, ∑ s : Fin m, ε (beattyAnchor (T (P + C)) (P + C) c.val + s.val + r.val) ≤ C := by
  have hN₀_pos : 0 < P + C := by omega
  have hp_ge : K * (P + C) ≤ T (P + C) := (gap_word_linear_bounds hgap (P + C) le_rfl).1
  have hcluster : ∀ c : Fin C,
      ∑ s : Fin m, ε (beattyAnchor (T (P + C)) (P + C) c.val + s.val + r.val) ≤ 1 := by
    intro c
    by_cases hex : ∃ s₀ : Fin m, ε (beattyAnchor (T (P + C)) (P + C) c.val + s₀.val + r.val) ≠ 0
    · obtain ⟨s₀, hs₀⟩ := hex
      have huniq : ∀ s : Fin m, s ≠ s₀ →
          ε (beattyAnchor (T (P + C)) (P + C) c.val + s.val + r.val) = 0 := by
        intro s hne
        by_contra hs_ne
        have hlt₀ := beattyAnchor_horizon_lt K (T (P + C)) P C m c.val s₀.val r.val
          hN₀_pos hp_ge hmK c.isLt s₀.isLt r.isLt
        have hlt := beattyAnchor_horizon_lt K (T (P + C)) P C m c.val s.val r.val
          hN₀_pos hp_ge hmK c.isLt s.isLt r.isLt
        have h1₀ : ε (beattyAnchor (T (P + C)) (P + C) c.val + s₀.val + r.val) = 1 := by
          have := hgap.2.2.1 _ hlt₀; omega
        have h1 : ε (beattyAnchor (T (P + C)) (P + C) c.val + s.val + r.val) = 1 := by
          have := hgap.2.2.1 _ hlt; omega
        obtain ⟨n₀, hn₀, hTn₀⟩ := (hgap.2.2.2 _ hlt₀).mp h1₀
        obtain ⟨n, hn, hTn⟩ := (hgap.2.2.2 _ hlt).mp h1
        have hns : n ≠ n₀ := by
          intro heq
          subst heq
          apply hne
          exact Fin.ext (by omega)
        rcases lt_or_gt_of_ne hns with hlt_n | hgt_n
        · have hsp := (gap_word_step_bounds hgap n n₀ (le_of_lt hlt_n) (by omega)).1
          have h1le : 1 * K ≤ (n₀ - n) * K := Nat.mul_le_mul_right K (by omega)
          have := s₀.isLt
          omega
        · have hsp := (gap_word_step_bounds hgap n₀ n (le_of_lt hgt_n) (by omega)).1
          have h1le : 1 * K ≤ (n - n₀) * K := Nat.mul_le_mul_right K (by omega)
          have := s.isLt
          omega
      rw [Finset.sum_eq_single s₀ (fun s _ hne => huniq s hne) (fun h => absurd (Finset.mem_univ s₀) h)]
      exact hgap.2.2.1 _ (beattyAnchor_horizon_lt K (T (P + C)) P C m c.val s₀.val r.val
        hN₀_pos hp_ge hmK c.isLt s₀.isLt r.isLt)
    · push Not at hex
      simp [hex]
  calc ∑ c : Fin C, ∑ s : Fin m, ε (beattyAnchor (T (P + C)) (P + C) c.val + s.val + r.val)
      ≤ ∑ _c : Fin C, 1 := Finset.sum_le_sum (fun c _ => hcluster c)
    _ = C := by simp

/-- **Row-Sum Pigeonhole / Siegel Kernel Lemma (`pigeonhole_short_kernel_vector_row_sum`):**
If `W : Fin R → Fin N → ℕ` has every row sum `≤ S` and `(S * B + 1) ^ R < (B + 1) ^ N`,
then there exists a nonzero `v : Fin N → ℤ` in `ker(W)` with `‖v‖_∞ ≤ B`. -/
theorem pigeonhole_short_kernel_vector_row_sum {R N B S : ℕ}
    (W : Fin R → Fin N → ℕ) (hW_sum : ∀ r : Fin R, ∑ i : Fin N, W r i ≤ S)
    (hpig : (S * B + 1) ^ R < (B + 1) ^ N) :
    ∃ v : Fin N → ℤ,
      v ≠ 0 ∧
      (∀ i : Fin N, |v i| ≤ (B : ℤ)) ∧
      (∀ r : Fin R, ∑ i : Fin N, v i * (W r i : ℤ) = 0) := by
  let F : (Fin N → Fin (B + 1)) → (Fin R → Fin (S * B + 1)) := fun x r =>
    ⟨∑ i : Fin N, (x i).val * W r i, by
      have hle : ∑ i : Fin N, (x i).val * W r i ≤ S * B := by
        calc ∑ i : Fin N, (x i).val * W r i
            ≤ ∑ i : Fin N, B * W r i :=
              Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right (W r i) (Nat.le_of_lt_succ (x i).isLt))
          _ = B * ∑ i : Fin N, W r i := (Finset.mul_sum _ _ _).symm
          _ ≤ B * S := Nat.mul_le_mul_left B (hW_sum r)
          _ = S * B := mul_comm B S
      omega⟩
  have hcard : (Finset.univ : Finset (Fin R → Fin (S * B + 1))).card <
      (Finset.univ : Finset (Fin N → Fin (B + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact hpig
  obtain ⟨x₁, _, x₂, _, hne, hFeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun _ _ => Finset.mem_univ _)
  let v : Fin N → ℤ := fun i => ((x₁ i).val : ℤ) - ((x₂ i).val : ℤ)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hv0
    apply hne
    ext i
    have hi := congr_fun hv0 i
    dsimp only [v, Pi.zero_apply] at hi
    omega
  · intro i
    dsimp only [v]
    have h1 := (x₁ i).isLt
    have h2 := (x₂ i).isLt
    rw [abs_le]
    omega
  · intro r
    have hFr : (F x₁ r).val = (F x₂ r).val := congrArg Fin.val (congr_fun hFeq r)
    dsimp only [F] at hFr
    have hFr_int : (∑ i : Fin N, ((x₁ i).val : ℤ) * (W r i : ℤ)) =
        (∑ i : Fin N, ((x₂ i).val : ℤ) * (W r i : ℤ)) := by
      exact_mod_cast hFr
    calc ∑ i : Fin N, v i * (W r i : ℤ)
        = ∑ i : Fin N, (((x₁ i).val : ℤ) * (W r i : ℤ) - ((x₂ i).val : ℤ) * (W r i : ℤ)) := by
          refine Finset.sum_congr rfl (fun i _ => by dsimp only [v]; ring)
      _ = (∑ i : Fin N, ((x₁ i).val : ℤ) * (W r i : ℤ)) -
            (∑ i : Fin N, ((x₂ i).val : ℤ) * (W r i : ℤ)) := Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hFr_int

/-! ## Section 3: Master Parametrized Discrepancy Seed Bound -/

/-- **Master Parametrized Discrepancy Seed Bound (`universal_discrepancy_clustered_seed_bound`):**
For ANY `{K, K+1}` gap word up to `N₀ = P + C` with discrepancy span `≤ D * N₀`
(unifying Sturmian `D = 1`, `q`-band, Rudin–Shapiro `D = O(√N₀)`, and worst-case `D = (N₀+3)/4`),
any `(P, C, m, B)` satisfying `1 ≤ P`, `1 ≤ C`, `1 ≤ m < K`, `m + D ≤ K`,
`(C * B + 1) ^ (P * (m + D)) < (B + 1) ^ (C * m)`, `hB_dom`, and `hL_dom` produces
a nonzero kernel vector `k ∈ ker(W_{L + s, M})` (`L = ⌊P * p / N₀⌋`, `M = ⌊C * p / N₀⌋`)
with `Z_0(k) ≠ 0`, `2^{L + s} ∣ Z_0(k)`, and the explicit seed lower bound
`(2 : ℝ) ^ L ≤ (C * m) * B * (y 0 + 1) * (3 / 2) ^ M`. -/
theorem universal_discrepancy_clustered_seed_bound (y ε T : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (K P C m B D : ℕ)
    (hP : 1 ≤ P) (hC : 1 ≤ C) (hm1 : 1 ≤ m) (hmK : m < K) (hmD : m + D ≤ K)
    (hgap : IsArbitraryGapWordUpTo K (P + C) T ε)
    (hspan : ∀ a ≤ P + C, ∀ b ≤ P + C,
      gapDiscrepancy (T (P + C)) (P + C) T b - gapDiscrepancy (T (P + C)) (P + C) T a ≤
        (D : ℤ) * ((P + C : ℕ) : ℤ))
    (hpig : (C * B + 1) ^ (P * (m + D)) < (B + 1) ^ (C * m))
    (hB_dom : (B : ℝ) ≤ ((3 / 2 : ℝ) ^ K - 1) / ((2 : ℝ) ^ (m + 1) * ((3 / 2 : ℝ) ^ m - 1)))
    (hL_dom : (2 : ℝ) ^ m * (C : ℝ) * (m : ℝ) * (B : ℝ) <
      (3 / 2 : ℝ) ^ ((P * T (P + C)) / (P + C))) :
    ∃ s < m, ∃ k : Fin ((C * T (P + C)) / (P + C)) → ℤ,
      k ≠ 0 ∧
      (∀ j < (P * T (P + C)) / (P + C) + s,
        ∑ i : Fin ((C * T (P + C)) / (P + C)), k i * (ε (i.val + j) : ℤ) = 0) ∧
      (∀ i : Fin ((C * T (P + C)) / (P + C)), |k i| ≤ (B : ℤ)) ∧
      (∑ i : Fin ((C * T (P + C)) / (P + C)), k i * (y i.val : ℤ)) ≠ 0 ∧
      (2 : ℤ) ^ ((P * T (P + C)) / (P + C) + s) ∣
        (∑ i : Fin ((C * T (P + C)) / (P + C)), k i * (y i.val : ℤ)) ∧
      (2 : ℝ) ^ ((P * T (P + C)) / (P + C)) ≤
        ((C * m : ℕ) : ℝ) * (B : ℝ) * ((y 0 : ℝ) + 1) *
          (3 / 2 : ℝ) ^ ((C * T (P + C)) / (P + C)) := by
  set N₀ : ℕ := P + C
  set p : ℕ := T N₀
  set L : ℕ := (P * p) / N₀
  set M : ℕ := (C * p) / N₀
  have hN₀_pos : 0 < N₀ := by dsimp only [N₀]; omega
  have hp_ge : K * N₀ ≤ p := (gap_word_linear_bounds hgap N₀ le_rfl).1
  let t : Fin C → ℕ := fun c => beattyAnchor p N₀ c.val
  have hspace : ∀ c₁ c₂ : Fin C, c₁ < c₂ → t c₁ + K ≤ t c₂ := fun c₁ c₂ hlt =>
    beattyAnchor_K_spaced K p N₀ c₁.val c₂.val hN₀_pos hp_ge hlt
  have hfit : ∀ c : Fin C, t c + m ≤ M := fun c =>
    beattyAnchor_cluster_fit K p N₀ C m c.val hN₀_pos hp_ge (le_of_lt hmK) c.isLt
  -- Active rows `S_nz ⊆ Fin L`.
  let S_nz := Finset.univ.filter (fun r : Fin L =>
    ∃ (c : Fin C) (s : Fin m), ε (t c + s.val + r.val) ≠ 0)
  have hR_le : S_nz.card ≤ P * (m + D) :=
    beatty_clustered_row_count_bound K P C m D hP hC hm1 hmD T ε hgap hspan
  -- Enumerate active rows and clustered variables.
  let eR : Fin S_nz.card ≃ S_nz := (Fintype.equivFinOfCardEq (Fintype.card_coe S_nz)).symm
  let eN : Fin (C * m) ≃ Fin C × Fin m :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])).symm
  let W_sub : Fin S_nz.card → Fin (C * m) → ℕ := fun r_idx n_idx =>
    let q := eN n_idx
    ε (t q.1 + q.2.val + (eR r_idx).val.val)
  have hW_sum : ∀ r_idx : Fin S_nz.card, ∑ n_idx : Fin (C * m), W_sub r_idx n_idx ≤ C := by
    intro r_idx
    have heq : ∑ n_idx : Fin (C * m), W_sub r_idx n_idx =
        ∑ c : Fin C, ∑ s : Fin m, ε (t c + s.val + (eR r_idx).val.val) := by
      rw [← Finset.sum_product']
      exact Finset.sum_equiv eN (fun _ => by simp) (fun _ _ => rfl)
    rw [heq]
    exact beatty_clustered_row_sum_le_C K P C m hP hC (le_of_lt hmK) T ε hgap (eR r_idx).val
  have hpig_sub : (C * B + 1) ^ S_nz.card < (B + 1) ^ (C * m) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (Nat.succ_pos _) hR_le) hpig
  obtain ⟨u, hu_ne, hu_B, hu_ker⟩ :=
    pigeonhole_short_kernel_vector_row_sum W_sub hW_sum hpig_sub
  -- Embed `u : Fin (C * m) → ℤ` into `v : Fin M → ℤ` supported on `⋃_c [t c, t c + m)`.
  let v : Fin M → ℤ := fun i =>
    if h : ∃ c : Fin C, t c ≤ i.val ∧ i.val < t c + m then
      u (eN.symm (Classical.choose h, ⟨i.val - t (Classical.choose h), by
        have hc := Classical.choose_spec h; omega⟩))
    else 0
  have hv_at : ∀ (c : Fin C) (r : Fin m),
      v ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩ =
        u (eN.symm (c, r)) := by
    intro c r
    have hex : ∃ c' : Fin C, t c' ≤ t c + r.val ∧ t c + r.val < t c' + m :=
      ⟨c, Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩
    dsimp only [v]
    simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have hc_eq : Classical.choose hex = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hspace (Classical.choose hex) c hlt; omega
      · have := hspace c (Classical.choose hex) hgt; have := r.isLt; omega
    have hcongr : ∀ (c' : Fin C) (h' : t c + r.val - t c' < m),
        c' = c → u (eN.symm (c', ⟨t c + r.val - t c', h'⟩)) = u (eN.symm (c, r)) := by
      rintro c' h' rfl
      congr 2
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    exact hcongr _ _ hc_eq
  have hv_supp : SupportedOnClusters t m v := by
    intro i hi
    have hnot : ¬ (∃ c : Fin C, t c ≤ i.val ∧ i.val < t c + m) := by
      rintro ⟨c, hlo, hhi⟩; exact hi c ⟨hlo, hhi⟩
    dsimp only [v]
    simp only [hnot, ↓reduceDIte]
  have hv_B : ∀ i : Fin M, |v i| ≤ (B : ℤ) := by
    intro i
    dsimp only [v]
    split_ifs with h
    · exact hu_B _
    · simp
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hu_ne
    ext n_idx
    let q := eN n_idx
    have h1 := hv_at q.1 q.2
    rw [hv0] at h1
    have h2 : eN.symm q = n_idx := eN.symm_apply_apply n_idx
    rw [h2] at h1
    exact h1.symm
  have hv_ker : ∀ j < L, ∑ i : Fin M, v i * (ε (i.val + j) : ℤ) = 0 := by
    intro j hj
    rw [sum_over_clusters_clean t hmK hspace hfit
      (fun i => v i * (ε (i.val + j) : ℤ))
      (fun i hi => by rw [hv_supp i hi]; simp)]
    by_cases hj_mem : (⟨j, hj⟩ : Fin L) ∈ S_nz
    · let r_idx : Fin S_nz.card := eR.symm ⟨⟨j, hj⟩, hj_mem⟩
      have hr_eq : (eR r_idx).val.val = j := by
        have : eR r_idx = ⟨⟨j, hj⟩, hj_mem⟩ := eR.apply_symm_apply _
        rw [this]
      have hker_r := hu_ker r_idx
      rw [← hker_r, ← Finset.sum_product']
      symm
      refine Finset.sum_equiv eN (fun _ => by simp) (fun n_idx _ => ?_)
      have h1 := hv_at (eN n_idx).1 (eN n_idx).2
      rw [eN.symm_apply_apply] at h1
      dsimp only [W_sub]
      rw [h1, hr_eq]
    · refine Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun r _ => ?_))
      have hzero : ε (t c + r.val + j) = 0 := by
        by_contra hne
        exact hj_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, r, hne⟩)
      simp [hzero]
  -- Apply clustered dominance descent.
  obtain ⟨s, hs, k, hk_ne, hk_supp, hk_ker, hk_B, hk_Z0, hk_dvd⟩ :=
    clustered_base_three_halves_K_dominance_descent y ε heps hrec hy0 K M C B t hspace
      m L hm1 hmK hfit v hv_ne hv_supp hv_ker hv_B hB_dom hL_dom
  refine ⟨s, hs, k, hk_ne, hk_ker, hk_B, hk_Z0, hk_dvd, ?_⟩
  have h2_le_Z0 : (2 : ℝ) ^ L ≤ |∑ i : Fin M, (k i : ℝ) * (y i.val : ℝ)| := by
    have hZ_int : (2 : ℤ) ^ (L + s) ≤ |∑ i : Fin M, k i * (y i.val : ℤ)| :=
      int_le_abs_of_dvd hk_Z0 hk_dvd
    have hpow : (2 : ℤ) ^ L ≤ (2 : ℤ) ^ (L + s) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
    have hZ_real : (2 : ℝ) ^ L ≤ |((∑ i : Fin M, k i * (y i.val : ℤ) : ℤ) : ℝ)| := by
      exact_mod_cast le_trans hpow hZ_int
    have hcast : ((∑ i : Fin M, k i * (y i.val : ℤ) : ℤ) : ℝ) =
        ∑ i : Fin M, (k i : ℝ) * (y i.val : ℝ) := by push_cast; rfl
    rwa [hcast] at hZ_real
  have hy_ub := orbit_upper_bound y ε heps hrec hy0
  have hZ0_ub : |∑ i : Fin M, (k i : ℝ) * (y i.val : ℝ)| ≤
      ((C * m : ℕ) : ℝ) * (B : ℝ) * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ M := by
    have hk_supp_m : SupportedOnClusters t m k := by
      intro i hi
      refine hk_supp i (fun c hc => hi c ⟨hc.1, lt_of_lt_of_le hc.2 (by omega)⟩)
    rw [sum_over_clusters_clean t hmK hspace hfit
      (fun i => (k i : ℝ) * (y i.val : ℝ))
      (fun i hi => by rw [hk_supp_m i hi]; simp)]
    calc |∑ c : Fin C, ∑ r : Fin m,
            (k ⟨t c + r.val, _⟩ : ℝ) * (y (t c + r.val) : ℝ)|
        ≤ ∑ c : Fin C, |∑ r : Fin m,
            (k ⟨t c + r.val, _⟩ : ℝ) * (y (t c + r.val) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : Fin C, ∑ r : Fin m,
            |(k ⟨t c + r.val, _⟩ : ℝ) * (y (t c + r.val) : ℝ)| :=
          Finset.sum_le_sum (fun c _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _c : Fin C, ∑ _r : Fin m,
            (B : ℝ) * (((3 / 2 : ℝ) ^ M) * ((y 0 : ℝ) + 1)) := by
          refine Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun r _ => ?_))
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (y (t c + r.val) : ℝ))]
          let idx_cr : Fin M :=
            ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩
          have hBk : |(k idx_cr : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hk_B idx_cr
          have hy_le : (y (t c + r.val) : ℝ) ≤ (3 / 2 : ℝ) ^ M * ((y 0 : ℝ) + 1) := by
            refine le_trans (hy_ub (t c + r.val)) ?_
            have hlt : t c + r.val ≤ M :=
              le_trans (Nat.add_le_add_left (le_of_lt r.isLt) _) (hfit c)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt) (by positivity)
          exact mul_le_mul hBk hy_le (Nat.cast_nonneg _) (by positivity)
      _ = ((C * m : ℕ) : ℝ) * (B : ℝ) * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul]
          ring
  exact le_trans h2_le_Z0 hZ0_ub

/-! ## Section 4: 100% Universal Unconditional `2^{Ω(K^2)}` Corollaries (Zero Real Logs!) -/

/-- **100% Universal Arbitrary `{K, K+1}` Gap Word Seed Bound (Zero Discrepancy Assumption):**
Plugs the universal span `D = (P + C + 3) / 4` from `arbitrary_gap_word_universal_span` into
`universal_discrepancy_clustered_seed_bound`. Works for ALL arbitrary `{K, K+1}` gap words! -/
theorem universal_arbitrary_gap_clustered_seed_bound (y ε T : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (K P C m B : ℕ)
    (hP : 1 ≤ P) (hC : 1 ≤ C) (hm1 : 1 ≤ m) (hmK : m < K)
    (hmD : m + (P + C + 3) / 4 ≤ K)
    (hgap : IsArbitraryGapWordUpTo K (P + C) T ε)
    (hpig : (C * B + 1) ^ (P * (m + (P + C + 3) / 4)) < (B + 1) ^ (C * m))
    (hB_dom : (B : ℝ) ≤ ((3 / 2 : ℝ) ^ K - 1) / ((2 : ℝ) ^ (m + 1) * ((3 / 2 : ℝ) ^ m - 1)))
    (hL_dom : (2 : ℝ) ^ m * (C : ℝ) * (m : ℝ) * (B : ℝ) <
      (3 / 2 : ℝ) ^ ((P * T (P + C)) / (P + C))) :
    ∃ s < m, ∃ k : Fin ((C * T (P + C)) / (P + C)) → ℤ,
      k ≠ 0 ∧
      (∀ j < (P * T (P + C)) / (P + C) + s,
        ∑ i : Fin ((C * T (P + C)) / (P + C)), k i * (ε (i.val + j) : ℤ) = 0) ∧
      (∀ i : Fin ((C * T (P + C)) / (P + C)), |k i| ≤ (B : ℤ)) ∧
      (∑ i : Fin ((C * T (P + C)) / (P + C)), k i * (y i.val : ℤ)) ≠ 0 ∧
      (2 : ℤ) ^ ((P * T (P + C)) / (P + C) + s) ∣
        (∑ i : Fin ((C * T (P + C)) / (P + C)), k i * (y i.val : ℤ)) ∧
      (2 : ℝ) ^ ((P * T (P + C)) / (P + C)) ≤
        ((C * m : ℕ) : ℝ) * (B : ℝ) * ((y 0 : ℝ) + 1) *
          (3 / 2 : ℝ) ^ ((C * T (P + C)) / (P + C)) :=
  universal_discrepancy_clustered_seed_bound y ε T heps hrec hy0 K P C m B ((P + C + 3) / 4)
    hP hC hm1 hmK hmD hgap
    (fun a ha b hb => (arbitrary_gap_word_universal_span K (P + C) T ε hgap a ha b hb).2)
    hpig hB_dom hL_dom

/-- Helper: elementary induction `2 * (4 * P₀)^6 + 1 ≤ 133 ^ P₀` for all `P₀ ≥ 4`. -/
private lemma two_mul_four_pow_six_le_133_pow (P₀ : ℕ) (hP₀ : 4 ≤ P₀) :
    2 * (4 * P₀) ^ 6 + 1 ≤ 133 ^ P₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hP₀
  clear hP₀
  induction k with
  | zero => norm_num
  | succ k' ih =>
    set n : ℕ := 4 + k'
    have hn4 : 4 ≤ n := by omega
    have hstep_n : (n + 1) ^ 6 ≤ 4 * n ^ 6 := by
      have h1 : 4 * (n + 1) ≤ 5 * n := by omega
      have h2 : (4 * (n + 1)) ^ 6 ≤ (5 * n) ^ 6 := Nat.pow_le_pow_left h1 6
      rw [mul_pow, mul_pow] at h2
      have h5 : 5 ^ 6 ≤ 4 * 4 ^ 6 := by norm_num
      have h3 : 4 ^ 6 * (n + 1) ^ 6 ≤ 4 ^ 6 * (4 * n ^ 6) := by
        calc 4 ^ 6 * (n + 1) ^ 6 ≤ 5 ^ 6 * n ^ 6 := h2
          _ ≤ (4 * 4 ^ 6) * n ^ 6 := Nat.mul_le_mul_right (n ^ 6) h5
          _ = 4 ^ 6 * (4 * n ^ 6) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by norm_num)
    have h4step : (4 * (n + 1)) ^ 6 ≤ 4 * (4 * n) ^ 6 := by
      rw [mul_pow, mul_pow]
      calc 4 ^ 6 * (n + 1) ^ 6 ≤ 4 ^ 6 * (4 * n ^ 6) := Nat.mul_le_mul_left (4 ^ 6) hstep_n
        _ = 4 * (4 ^ 6 * n ^ 6) := by ring
    have hidx : 4 + (k' + 1) = n + 1 := by dsimp only [n]; omega
    rw [hidx, pow_succ]
    calc 2 * (4 * (n + 1)) ^ 6 + 1
        ≤ 2 * (4 * (4 * n) ^ 6) + 1 := by omega
      _ ≤ (2 * (4 * n) ^ 6 + 1) * 133 := by omega
      _ ≤ 133 ^ n * 133 := Nat.mul_le_mul_right 133 ih

/-- Helper: exact 7-case `p % 7` ratio bound
`(2 / 3) * (128 / 81) ^ (p / 7) ≤ 2 ^ ((3 * p) / 7) / (3 / 2) ^ ((4 * p) / 7)`. -/
private lemma seven_case_ratio_bound (p : ℕ) :
    (2 / 3 : ℝ) * (128 / 81 : ℝ) ^ (p / 7) ≤
      (2 : ℝ) ^ ((3 * p) / 7) / (3 / 2 : ℝ) ^ ((4 * p) / 7) := by
  set q : ℕ := p / 7
  set r : ℕ := p % 7
  have hp_eq : p = 7 * q + r := by
    have := Nat.div_add_mod p 7
    dsimp only [q, r]; omega
  have hr_lt : r < 7 := Nat.mod_lt p (by norm_num)
  have hbase : (2 : ℝ) ^ (3 * q) / (3 / 2 : ℝ) ^ (4 * q) = (128 / 81 : ℝ) ^ q := by
    have h2 : (2 : ℝ) ^ (3 * q) = ((2 : ℝ) ^ 3) ^ q := by rw [← pow_mul]
    have h3 : (3 / 2 : ℝ) ^ (4 * q) = ((3 / 2 : ℝ) ^ 4) ^ q := by rw [← pow_mul]
    rw [h2, h3, ← div_pow]
    congr 1; norm_num
  have hL_eq : (3 * p) / 7 = 3 * q + (3 * r) / 7 := by
    have : 3 * p = 3 * r + 3 * q * 7 := by rw [hp_eq]; ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 7), add_comm]
  have hM_eq : (4 * p) / 7 = 4 * q + (4 * r) / 7 := by
    have : 4 * p = 4 * r + 4 * q * 7 := by rw [hp_eq]; ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 7), add_comm]
  rw [hL_eq, hM_eq, pow_add, pow_add, mul_div_mul_comm, hbase]
  have hq_nn : (0 : ℝ) ≤ (128 / 81 : ℝ) ^ q := by positivity
  have hconst : (2 / 3 : ℝ) ≤ (2 : ℝ) ^ ((3 * r) / 7) / (3 / 2 : ℝ) ^ ((4 * r) / 7) := by
    interval_cases r <;> norm_num
  calc (2 / 3 : ℝ) * (128 / 81 : ℝ) ^ q
      = (128 / 81 : ℝ) ^ q * (2 / 3 : ℝ) := by ring
    _ ≤ (128 / 81 : ℝ) ^ q * ((2 : ℝ) ^ ((3 * r) / 7) / (3 / 2 : ℝ) ^ ((4 * r) / 7)) :=
      mul_le_mul_of_nonneg_left hconst hq_nn

/-- **100% Universal Unconditional `2^{Ω(K^2)}` Seed Lower Bound (Closed-Form Family):**
For ALL `P₀ ≥ 4`, ALL `K ≥ 50 * P₀` (hence ALL `K ≥ 200`), and EVERY arbitrary `{K, K+1}` gap
word up to `7 * P₀` steps (ZERO `IsQBandGapWord` assumption!), setting `P = 3 * P₀`,
`C = 4 * P₀`, `m = 14 * P₀`, `B = (4 * P₀)^6` gives the unconditional seed lower bound
`(2 / 3) * (128 / 81) ^ (P₀ * K) ≤ (56 * P₀^2) * (4 * P₀)^6 * (y 0 + 1)`.
Choosing `P₀ = ⌊K / 50⌋` yields `y 0 ≥ 2^{Ω(K^2)}` universally for all `K ≥ 200`! -/
theorem universal_arbitrary_gap_seed_bound_nonvacuous (y ε T : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (K P₀ : ℕ) (hP₀ : 4 ≤ P₀) (hK : 50 * P₀ ≤ K)
    (hgap : IsArbitraryGapWordUpTo K (7 * P₀) T ε) :
    (2 / 3 : ℝ) * (128 / 81 : ℝ) ^ (P₀ * K) ≤
      ((56 * P₀ ^ 2 : ℕ) : ℝ) * ((4 * P₀ : ℕ) : ℝ) ^ 6 * ((y 0 : ℝ) + 1) := by
  set P : ℕ := 3 * P₀
  set C : ℕ := 4 * P₀
  set m : ℕ := 14 * P₀
  set B : ℕ := C ^ 6
  set D : ℕ := (P + C + 3) / 4
  have hPC : P + C = 7 * P₀ := by dsimp only [P, C]; ring
  have hgap' : IsArbitraryGapWordUpTo K (P + C) T ε := hPC.symm ▸ hgap
  have hD_le : D ≤ 2 * P₀ := by dsimp only [D, P, C]; omega
  have hmD : m + D ≤ K := by dsimp only [m]; omega
  -- 1. Pigeonhole hypothesis `(C * B + 1)^(P * (m + D)) < (B + 1)^(C * m)`.
  have hpig : (C * B + 1) ^ (P * (m + D)) < (B + 1) ^ (C * m) := by
    have hR_le : P * (m + D) ≤ 6 * (8 * P₀ ^ 2) := by
      calc P * (m + D) ≤ 3 * P₀ * (14 * P₀ + 2 * P₀) :=
            Nat.mul_le_mul_left P (Nat.add_le_add_left hD_le m)
        _ = 6 * (8 * P₀ ^ 2) := by ring
    have hN_eq : C * m = 7 * (8 * P₀ ^ 2) := by dsimp only [C, m]; ring
    have hC_pos : 1 ≤ C := by dsimp only [C]; omega
    have hstep : (C * B + 1) ^ 6 < (B + 1) ^ 7 := by
      have h1 : C * B + 1 ≤ C * (B + 1) := by
        rw [mul_add, mul_one]; exact Nat.add_le_add_left hC_pos (C * B)
      have h2 : (C * B + 1) ^ 6 ≤ B * (B + 1) ^ 6 := by
        calc (C * B + 1) ^ 6 ≤ (C * (B + 1)) ^ 6 := Nat.pow_le_pow_left h1 6
          _ = C ^ 6 * (B + 1) ^ 6 := mul_pow C (B + 1) 6
      have h3 : B * (B + 1) ^ 6 < (B + 1) * (B + 1) ^ 6 :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self B) (Nat.pow_pos (Nat.succ_pos B))
      have h4 : (B + 1) * (B + 1) ^ 6 = (B + 1) ^ 7 := by ring
      exact lt_of_le_of_lt h2 (h4 ▸ h3)
    have hM_pos : 0 < 8 * P₀ ^ 2 := by positivity
    calc (C * B + 1) ^ (P * (m + D))
        ≤ (C * B + 1) ^ (6 * (8 * P₀ ^ 2)) := Nat.pow_le_pow_right (Nat.succ_pos _) hR_le
      _ = ((C * B + 1) ^ 6) ^ (8 * P₀ ^ 2) := pow_mul _ _ _
      _ < ((B + 1) ^ 7) ^ (8 * P₀ ^ 2) := Nat.pow_lt_pow_left hstep (Nat.ne_of_gt hM_pos)
      _ = (B + 1) ^ (7 * (8 * P₀ ^ 2)) := (pow_mul _ _ _).symm
      _ = (B + 1) ^ (C * m) := by rw [hN_eq]
  -- 2. Dominance bound `2 * 3^m * B + 1 ≤ (3/2)^K` via `133 * 3^14 ≤ (3/2)^50`.
  have hdom_core : 2 * (3 : ℝ) ^ m * (B : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ K := by
    have h133 : (133 : ℝ) * (3 : ℝ) ^ 14 ≤ (3 / 2 : ℝ) ^ 50 := by norm_num
    have hpow_133 : ((133 : ℝ) * (3 : ℝ) ^ 14) ^ P₀ ≤ ((3 / 2 : ℝ) ^ 50) ^ P₀ :=
      pow_le_pow_left₀ (by positivity) h133 P₀
    have h50 : ((3 / 2 : ℝ) ^ 50) ^ P₀ ≤ (3 / 2 : ℝ) ^ K := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hK
    have hLHS : ((133 : ℝ) * (3 : ℝ) ^ 14) ^ P₀ = (133 : ℝ) ^ P₀ * (3 : ℝ) ^ m := by
      rw [mul_pow, ← pow_mul]
    have hnat : (2 * (B : ℝ) + 1) ≤ (133 : ℝ) ^ P₀ := by
      have := two_mul_four_pow_six_le_133_pow P₀ hP₀
      exact_mod_cast this
    have h3m_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hmul : (2 * (B : ℝ) + 1) * (3 : ℝ) ^ m ≤ (133 : ℝ) ^ P₀ * (3 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hnat (by positivity)
    have hstep : 2 * (3 : ℝ) ^ m * (B : ℝ) + 1 ≤ (2 * (B : ℝ) + 1) * (3 : ℝ) ^ m := by
      have : (2 * (B : ℝ) + 1) * (3 : ℝ) ^ m = 2 * (3 : ℝ) ^ m * (B : ℝ) + (3 : ℝ) ^ m := by ring
      linarith
    exact le_trans hstep (le_trans hmul (hLHS ▸ le_trans hpow_133 h50))
  have hB_dom : (B : ℝ) ≤ ((3 / 2 : ℝ) ^ K - 1) / ((2 : ℝ) ^ (m + 1) * ((3 / 2 : ℝ) ^ m - 1)) := by
    have hm1 : 1 ≤ m := by dsimp only [m]; omega
    have hm_gt : (1 : ℝ) < (3 / 2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
    have hdenom_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) * ((3 / 2 : ℝ) ^ m - 1) := by
      have : (0 : ℝ) < (3 / 2 : ℝ) ^ m - 1 := by linarith
      positivity
    rw [le_div_iff₀ hdenom_pos]
    have h23 : (2 : ℝ) ^ (m + 1) * (3 / 2 : ℝ) ^ m = 2 * (3 : ℝ) ^ m := by
      rw [pow_succ, div_pow]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    have hle1 : (B : ℝ) * ((2 : ℝ) ^ (m + 1) * ((3 / 2 : ℝ) ^ m - 1)) ≤
        (2 : ℝ) ^ (m + 1) * (3 / 2 : ℝ) ^ m * (B : ℝ) := by
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) * (B : ℝ) := by positivity
      nlinarith
    rw [h23] at hle1
    linarith [hdom_core]
  -- 3. Horizon dominance `2^m * C * m * B < (3/2)^L`.
  set p : ℕ := T (P + C)
  have hp_ge : K * (P + C) ≤ p := (gap_word_linear_bounds hgap' (P + C) le_rfl).1
  have hL_ge : 3 * P₀ * K ≤ (P * p) / (P + C) := by
    have hN₀_pos : 0 < P + C := by omega
    have h1 : (3 * P₀ * K) * (P + C) ≤ P * p := by
      calc (3 * P₀ * K) * (P + C) = P * (K * (P + C)) := by dsimp only [P]; ring
        _ ≤ P * p := Nat.mul_le_mul_left P hp_ge
    exact (Nat.le_div_iff_mul_le hN₀_pos).mpr h1
  have hL_dom : (2 : ℝ) ^ m * (C : ℝ) * (m : ℝ) * (B : ℝ) <
      (3 / 2 : ℝ) ^ ((P * p) / (P + C)) := by
    have h2m_le : (2 : ℝ) ^ m ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h2mB : (2 : ℝ) ^ m * (B : ℝ) < (3 / 2 : ℝ) ^ K := by
      have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      have h3m_nn : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
      nlinarith [hdom_core, h2m_le]
    have hCm_le_B : C * m ≤ B := by
      dsimp only [C, m, B]
      have h1 : 56 * P₀ ^ 2 ≤ 4096 * P₀ ^ 6 := by
        have hP2 : P₀ ^ 2 ≤ P₀ ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      calc 4 * P₀ * (14 * P₀) = 56 * P₀ ^ 2 := by ring
        _ ≤ 4096 * P₀ ^ 6 := h1
        _ = (4 * P₀) ^ 6 := by ring
    have hCm_lt : (C : ℝ) * (m : ℝ) < (3 / 2 : ℝ) ^ K := by
      have h1 : (C : ℝ) * (m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hCm_le_B
      have h3m_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      nlinarith [hdom_core]
    have hprod : (2 : ℝ) ^ m * (C : ℝ) * (m : ℝ) * (B : ℝ) < (3 / 2 : ℝ) ^ (2 * K) := by
      have hsq : (3 / 2 : ℝ) ^ (2 * K) = (3 / 2 : ℝ) ^ K * (3 / 2 : ℝ) ^ K := by
        rw [← pow_add]; congr 1; omega
      rw [hsq]
      have hlhs : (2 : ℝ) ^ m * (C : ℝ) * (m : ℝ) * (B : ℝ) =
          ((2 : ℝ) ^ m * (B : ℝ)) * ((C : ℝ) * (m : ℝ)) := by ring
      rw [hlhs]
      exact mul_lt_mul'' h2mB hCm_lt (by positivity) (by positivity)
    have h2K_le_L : 2 * K ≤ (P * p) / (P + C) := by
      have : 2 * K ≤ 3 * P₀ * K := Nat.mul_le_mul_right K (by omega)
      omega
    exact lt_of_lt_of_le hprod (pow_le_pow_right₀ (by norm_num) h2K_le_L)
  -- 4. Invoke `universal_arbitrary_gap_clustered_seed_bound` and apply the 7-case ratio bound.
  obtain ⟨_, _, _, _, _, _, _, _, hseed⟩ :=
    universal_arbitrary_gap_clustered_seed_bound y ε T heps hrec hy0 K P C m B
      (by omega) (by omega) (by dsimp only [m]; omega) (by dsimp only [m]; omega) hmD
      hgap' hpig hB_dom hL_dom
  have hL_simp : (P * p) / (P + C) = (3 * p) / 7 := by
    rw [hPC]
    have h1 : P * p = P₀ * (3 * p) := by dsimp only [P]; ring
    have h2 : 7 * P₀ = P₀ * 7 := by ring
    rw [h1, h2, Nat.mul_div_mul_left _ _ (by omega : 0 < P₀)]
  have hM_simp : (C * p) / (P + C) = (4 * p) / 7 := by
    rw [hPC]
    have h1 : C * p = P₀ * (4 * p) := by dsimp only [C]; ring
    have h2 : 7 * P₀ = P₀ * 7 := by ring
    rw [h1, h2, Nat.mul_div_mul_left _ _ (by omega : 0 < P₀)]
  rw [hL_simp, hM_simp] at hseed
  have hq_ge : P₀ * K ≤ p / 7 := by
    have h1 : (P₀ * K) * 7 ≤ p := by
      have : (P₀ * K) * 7 = K * (P + C) := by rw [hPC]; ring
      omega
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 7)).mpr h1
  have hratio : (2 / 3 : ℝ) * (128 / 81 : ℝ) ^ (P₀ * K) ≤
      (2 : ℝ) ^ ((3 * p) / 7) / (3 / 2 : ℝ) ^ ((4 * p) / 7) := by
    refine le_trans ?_ (seven_case_ratio_bound p)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hq_ge) (by norm_num)
  have hM_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ ((4 * p) / 7) := by positivity
  have hdiv_le : (2 : ℝ) ^ ((3 * p) / 7) / (3 / 2 : ℝ) ^ ((4 * p) / 7) ≤
      ((C * m : ℕ) : ℝ) * (B : ℝ) * ((y 0 : ℝ) + 1) := by
    rw [div_le_iff₀ hM_pos]
    exact hseed
  have hCm_eq : C * m = 56 * P₀ ^ 2 := by dsimp only [C, m]; ring
  have hB_cast : (B : ℝ) = ((4 * P₀ : ℕ) : ℝ) ^ 6 := by dsimp only [B, C]; push_cast; rfl
  rw [hCm_eq, hB_cast] at hdiv_le
  exact le_trans hratio hdiv_le

/-- Helper: pure-`ℕ` inequality `21 * 2 ^ 23 * 3 ^ 3200 < 2 ^ 5100`. -/
private lemma nat_ineq_k200 : 21 * 2 ^ 23 * (3 ^ 32) ^ 100 < (2 ^ 51) ^ 100 := by
  have h1 : 243 * 3 ^ 32 ≤ 200 * 2 ^ 51 := by norm_num
  have h2 : 264 * (3 ^ 32) ^ 5 ≤ 100 * (2 ^ 51) ^ 5 := by
    have hp := Nat.pow_le_pow_left h1 5
    rw [mul_pow, mul_pow] at hp
    have hc : 264 * 200 ^ 5 ≤ 100 * 243 ^ 5 := by norm_num
    have hmul : 264 * (200 ^ 5 * (3 ^ 32) ^ 5) ≤ 100 * (200 ^ 5 * (2 ^ 51) ^ 5) := by
      calc 264 * (200 ^ 5 * (3 ^ 32) ^ 5)
          = (264 * 200 ^ 5) * (3 ^ 32) ^ 5 := by ring
        _ ≤ (100 * 243 ^ 5) * (3 ^ 32) ^ 5 := Nat.mul_le_mul_right _ hc
        _ = 100 * (243 ^ 5 * (3 ^ 32) ^ 5) := by ring
        _ ≤ 100 * (200 ^ 5 * (2 ^ 51) ^ 5) := Nat.mul_le_mul_left 100 hp
    have hmul' : 200 ^ 5 * (264 * (3 ^ 32) ^ 5) ≤ 200 ^ 5 * (100 * (2 ^ 51) ^ 5) := by
      calc 200 ^ 5 * (264 * (3 ^ 32) ^ 5) = 264 * (200 ^ 5 * (3 ^ 32) ^ 5) := by ring
        _ ≤ 100 * (200 ^ 5 * (2 ^ 51) ^ 5) := hmul
        _ = 200 ^ 5 * (100 * (2 ^ 51) ^ 5) := by ring
    exact Nat.le_of_mul_le_mul_left hmul' (by norm_num)
  have h3 : 128 * ((3 ^ 32) ^ 5) ^ 5 ≤ ((2 ^ 51) ^ 5) ^ 5 := by
    have hp := Nat.pow_le_pow_left h2 5
    rw [mul_pow, mul_pow] at hp
    have hc : 128 * 100 ^ 5 ≤ 264 ^ 5 := by norm_num
    have hmul : 100 ^ 5 * (128 * ((3 ^ 32) ^ 5) ^ 5) ≤ 100 ^ 5 * ((2 ^ 51) ^ 5) ^ 5 := by
      calc 100 ^ 5 * (128 * ((3 ^ 32) ^ 5) ^ 5)
          = (128 * 100 ^ 5) * ((3 ^ 32) ^ 5) ^ 5 := by ring
        _ ≤ 264 ^ 5 * ((3 ^ 32) ^ 5) ^ 5 := Nat.mul_le_mul_right _ hc
        _ ≤ 100 ^ 5 * ((2 ^ 51) ^ 5) ^ 5 := hp
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
  have h4 : 128 ^ 4 * (((3 ^ 32) ^ 5) ^ 5) ^ 4 ≤ (((2 ^ 51) ^ 5) ^ 5) ^ 4 := by
    have hp := Nat.pow_le_pow_left h3 4
    rwa [mul_pow] at hp
  have h5 : 21 * 2 ^ 23 < 128 ^ 4 := by norm_num
  have hpos : 0 < (((3 ^ 32) ^ 5) ^ 5) ^ 4 := by positivity
  have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h5 hpos) h4
  have hl : (((3 ^ 32) ^ 5) ^ 5) ^ 4 = (3 ^ 32) ^ 100 := by rw [← pow_mul, ← pow_mul]
  have hr : (((2 ^ 51) ^ 5) ^ 5) ^ 4 = (2 ^ 51) ^ 100 := by rw [← pow_mul, ← pow_mul]
  rwa [hl, hr] at hlt

/-- Helper: pure-`ℕ` inequality `21 * 2 ^ 108 * (3 ^ 32) ^ 400 < (2 ^ 51) ^ 400`. -/
private lemma nat_ineq_k400 : 21 * 2 ^ 108 * (3 ^ 32) ^ 400 < (2 ^ 51) ^ 400 := by
  have h1 : 3038013 * 3 ^ 32 ≤ 2500000 * 2 ^ 51 := by norm_num
  have h2 : 2650013 * (3 ^ 32) ^ 5 ≤ 1000000 * (2 ^ 51) ^ 5 := by
    have hp := Nat.pow_le_pow_left h1 5
    rw [mul_pow, mul_pow] at hp
    have hc : 2650013 * 2500000 ^ 5 ≤ 1000000 * 3038013 ^ 5 := by norm_num
    have hmul : 2500000 ^ 5 * (2650013 * (3 ^ 32) ^ 5) ≤ 2500000 ^ 5 * (1000000 * (2 ^ 51) ^ 5) := by
      calc 2500000 ^ 5 * (2650013 * (3 ^ 32) ^ 5)
          = (2650013 * 2500000 ^ 5) * (3 ^ 32) ^ 5 := by ring
        _ ≤ (1000000 * 3038013 ^ 5) * (3 ^ 32) ^ 5 := Nat.mul_le_mul_right _ hc
        _ = 1000000 * (3038013 ^ 5 * (3 ^ 32) ^ 5) := by ring
        _ ≤ 1000000 * (2500000 ^ 5 * (2 ^ 51) ^ 5) := Nat.mul_le_mul_left 1000000 hp
        _ = 2500000 ^ 5 * (1000000 * (2 ^ 51) ^ 5) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
  have h3 : 130689 * ((3 ^ 32) ^ 5) ^ 5 ≤ 1000 * ((2 ^ 51) ^ 5) ^ 5 := by
    have hp := Nat.pow_le_pow_left h2 5
    rw [mul_pow, mul_pow] at hp
    have hc : 130689 * 1000000 ^ 5 ≤ 1000 * 2650013 ^ 5 := by norm_num
    have hmul : 1000000 ^ 5 * (130689 * ((3 ^ 32) ^ 5) ^ 5) ≤
        1000000 ^ 5 * (1000 * ((2 ^ 51) ^ 5) ^ 5) := by
      calc 1000000 ^ 5 * (130689 * ((3 ^ 32) ^ 5) ^ 5)
          = (130689 * 1000000 ^ 5) * ((3 ^ 32) ^ 5) ^ 5 := by ring
        _ ≤ (1000 * 2650013 ^ 5) * ((3 ^ 32) ^ 5) ^ 5 := Nat.mul_le_mul_right _ hc
        _ = 1000 * (2650013 ^ 5 * ((3 ^ 32) ^ 5) ^ 5) := by ring
        _ ≤ 1000 * (1000000 ^ 5 * ((2 ^ 51) ^ 5) ^ 5) := Nat.mul_le_mul_left 1000 hp
        _ = 1000000 ^ 5 * (1000 * ((2 ^ 51) ^ 5) ^ 5) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
  have h4 : 291700000 * (((3 ^ 32) ^ 5) ^ 5) ^ 4 ≤ (((2 ^ 51) ^ 5) ^ 5) ^ 4 := by
    have hp := Nat.pow_le_pow_left h3 4
    rw [mul_pow, mul_pow] at hp
    have hc : 291700000 * 1000 ^ 4 ≤ 130689 ^ 4 := by norm_num
    have hmul : 1000 ^ 4 * (291700000 * (((3 ^ 32) ^ 5) ^ 5) ^ 4) ≤
        1000 ^ 4 * (((2 ^ 51) ^ 5) ^ 5) ^ 4 := by
      calc 1000 ^ 4 * (291700000 * (((3 ^ 32) ^ 5) ^ 5) ^ 4)
          = (291700000 * 1000 ^ 4) * (((3 ^ 32) ^ 5) ^ 5) ^ 4 := by ring
        _ ≤ 130689 ^ 4 * (((3 ^ 32) ^ 5) ^ 5) ^ 4 := Nat.mul_le_mul_right _ hc
        _ ≤ 1000 ^ 4 * (((2 ^ 51) ^ 5) ^ 5) ^ 4 := hp
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
  have h5 : 291700000 ^ 4 * ((((3 ^ 32) ^ 5) ^ 5) ^ 4) ^ 4 ≤ ((((2 ^ 51) ^ 5) ^ 5) ^ 4) ^ 4 := by
    have hp := Nat.pow_le_pow_left h4 4
    rwa [mul_pow] at hp
  have h6 : 21 * 2 ^ 108 < 291700000 ^ 4 := by
    have ha : 21 * 100 ^ 4 < 215 ^ 4 := by norm_num
    have hb : 215 * 2 ^ 27 ≤ 100 * 291700000 := by norm_num
    have hbp := Nat.pow_le_pow_left hb 4
    rw [mul_pow, mul_pow] at hbp
    have h108 : (2 ^ 27) ^ 4 = 2 ^ 108 := by rw [← pow_mul]
    rw [h108] at hbp
    have hlt : 100 ^ 4 * (21 * 2 ^ 108) < 100 ^ 4 * 291700000 ^ 4 := by
      calc 100 ^ 4 * (21 * 2 ^ 108) = (21 * 100 ^ 4) * 2 ^ 108 := by ring
        _ < 215 ^ 4 * 2 ^ 108 := Nat.mul_lt_mul_of_pos_right ha (by positivity)
        _ ≤ 100 ^ 4 * 291700000 ^ 4 := hbp
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hpos : 0 < ((((3 ^ 32) ^ 5) ^ 5) ^ 4) ^ 4 := by positivity
  have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h6 hpos) h5
  have hl : ((((3 ^ 32) ^ 5) ^ 5) ^ 4) ^ 4 = (3 ^ 32) ^ 400 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
  have hr : ((((2 ^ 51) ^ 5) ^ 5) ^ 4) ^ 4 = (2 ^ 51) ^ 400 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
  rwa [hl, hr] at hlt

/-- Helper: deduce `2 ^ E ≤ y 0` from `universal_arbitrary_gap_seed_bound_nonvacuous` and a
pure-`ℕ` cleared-denominator inequality `3 * (56 * P₀^2) * (4 * P₀)^6 * 2^E * 81^(P₀*K) < 2 * 128^(P₀*K)`. -/
private lemma witness_from_nat_ineq (y ε T : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (K P₀ E : ℕ) (hP₀ : 4 ≤ P₀) (hK : 50 * P₀ ≤ K)
    (hgap : IsArbitraryGapWordUpTo K (7 * P₀) T ε)
    (hnat : 3 * (56 * P₀ ^ 2) * (4 * P₀) ^ 6 * 2 ^ E * 81 ^ (P₀ * K) < 2 * 128 ^ (P₀ * K)) :
    2 ^ E ≤ y 0 := by
  have hbound := universal_arbitrary_gap_seed_bound_nonvacuous y ε T heps hrec hy0 K P₀ hP₀ hK hgap
  by_contra hlt
  have hy_le : (y 0 : ℝ) + 1 ≤ (2 : ℝ) ^ E := by
    have : y 0 + 1 ≤ 2 ^ E := Nat.succ_le_of_lt (not_le.mp hlt)
    exact_mod_cast this
  have hcoeff_nn : (0 : ℝ) ≤ ((56 * P₀ ^ 2 : ℕ) : ℝ) * ((4 * P₀ : ℕ) : ℝ) ^ 6 := by positivity
  have hcap : (2 / 3 : ℝ) * (128 / 81 : ℝ) ^ (P₀ * K) ≤
      ((56 * P₀ ^ 2 : ℕ) : ℝ) * ((4 * P₀ : ℕ) : ℝ) ^ 6 * (2 : ℝ) ^ E :=
    le_trans hbound (mul_le_mul_of_nonneg_left hy_le hcoeff_nn)
  have h3pos : (0 : ℝ) < 3 * (81 : ℝ) ^ (P₀ * K) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcap (le_of_lt h3pos)
  have hlhs : (2 / 3 : ℝ) * (128 / 81 : ℝ) ^ (P₀ * K) * (3 * (81 : ℝ) ^ (P₀ * K)) =
      2 * (128 : ℝ) ^ (P₀ * K) := by
    rw [div_pow]
    have h81 : (81 : ℝ) ^ (P₀ * K) ≠ 0 := by positivity
    field_simp [h81]
  rw [hlhs] at hmul
  have hnat_r : (3 : ℝ) * ((56 * P₀ ^ 2 : ℕ) : ℝ) * ((4 * P₀ : ℕ) : ℝ) ^ 6 *
      (2 : ℝ) ^ E * (81 : ℝ) ^ (P₀ * K) < 2 * (128 : ℝ) ^ (P₀ * K) := by
    exact_mod_cast hnat
  have hrhs : ((56 * P₀ ^ 2 : ℕ) : ℝ) * ((4 * P₀ : ℕ) : ℝ) ^ 6 * (2 : ℝ) ^ E *
      (3 * (81 : ℝ) ^ (P₀ * K)) =
      3 * ((56 * P₀ ^ 2 : ℕ) : ℝ) * ((4 * P₀ : ℕ) : ℝ) ^ 6 * (2 : ℝ) ^ E *
      (81 : ℝ) ^ (P₀ * K) := by ring
  rw [hrhs] at hmul
  exact not_lt_of_ge hmul hnat_r

/-- **Concrete Unconditional Witness (`K = 200`, `P₀ = 4`):**
For EVERY arbitrary `{200, 201}` gap word up to `28` steps (zero `IsQBandGapWord` assumption!),
any positive `3/2`-orbit forces `2 ^ 493 ≤ y 0`. -/
theorem universal_arbitrary_gap_K200_y0_ge_2_pow_493 (y ε T : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (hgap : IsArbitraryGapWordUpTo 200 28 T ε) :
    2 ^ 493 ≤ y 0 := by
  refine witness_from_nat_ineq y ε T heps hrec hy0 200 4 493 (by norm_num) (by norm_num) hgap ?_
  have hcore := nat_ineq_k200
  have h81 : 81 ^ (4 * 200) = (3 ^ 32) ^ 100 := by
    rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_mul, ← pow_mul]
  have h128 : 2 * 128 ^ (4 * 200) = 2 ^ 501 * (2 ^ 51) ^ 100 := by
    rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
  have hcoeff : 3 * (56 * 4 ^ 2) * (4 * 4) ^ 6 * 2 ^ 493 = 2 ^ 501 * (21 * 2 ^ 23) := by
    have h1 : 3 * (56 * 4 ^ 2) * (4 * 4) ^ 6 = 21 * 2 ^ 31 := by norm_num
    rw [h1, mul_assoc]
    have h2 : 2 ^ 31 * 2 ^ 493 = 2 ^ 501 * 2 ^ 23 := by
      rw [← pow_add, ← pow_add]
    rw [h2, mul_left_comm]
  rw [h81, h128, hcoeff, mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hcore (by positivity)

/-- **Concrete Unconditional Witness (`K = 400`, `P₀ = 8`):**
For EVERY arbitrary `{400, 401}` gap word up to `56` steps (zero `IsQBandGapWord` assumption!),
any positive `3/2`-orbit forces `2 ^ 2070 ≤ y 0`. -/
theorem universal_arbitrary_gap_K400_y0_ge_2_pow_2070 (y ε T : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (hgap : IsArbitraryGapWordUpTo 400 56 T ε) :
    2 ^ 2070 ≤ y 0 := by
  refine witness_from_nat_ineq y ε T heps hrec hy0 400 8 2070 (by norm_num) (by norm_num) hgap ?_
  have hcore := nat_ineq_k400
  have h81 : 81 ^ (8 * 400) = (3 ^ 32) ^ 400 := by
    rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_mul, ← pow_mul]
  have h128 : 2 * 128 ^ (8 * 400) = 2 ^ 2001 * (2 ^ 51) ^ 400 := by
    rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
  have hcoeff : 3 * (56 * 8 ^ 2) * (4 * 8) ^ 6 * 2 ^ 2070 = 2 ^ 2001 * (21 * 2 ^ 108) := by
    have h1 : 3 * (56 * 8 ^ 2) * (4 * 8) ^ 6 = 21 * 2 ^ 39 := by norm_num
    rw [h1, mul_assoc]
    have h2 : 2 ^ 39 * 2 ^ 2070 = 2 ^ 2001 * 2 ^ 108 := by
      rw [← pow_add, ← pow_add]
    rw [h2, mul_left_comm]
  rw [h81, h128, hcoeff, mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hcore (by positivity)

/-! ## Section 5: Axiom Audit -/

#print axioms hankel_kernel_divisibility
#print axioms mahler_tail_exists
#print axioms div_two_X_sub_three_linf_contraction
#print axioms clustered_base_three_halves_K_dominance_descent
#print axioms beattyAnchor_K_spaced
#print axioms beattyAnchor_cluster_fit
#print axioms beattyAnchor_horizon_lt
#print axioms arbitrary_gap_word_universal_span
#print axioms beatty_clustered_row_count_bound
#print axioms beatty_clustered_row_sum_le_C
#print axioms pigeonhole_short_kernel_vector_row_sum
#print axioms universal_discrepancy_clustered_seed_bound
#print axioms universal_arbitrary_gap_clustered_seed_bound
#print axioms universal_arbitrary_gap_seed_bound_nonvacuous
#print axioms universal_arbitrary_gap_K200_y0_ge_2_pow_493
#print axioms universal_arbitrary_gap_K400_y0_ge_2_pow_2070

end UniversalClusteredDominanceTheorems
