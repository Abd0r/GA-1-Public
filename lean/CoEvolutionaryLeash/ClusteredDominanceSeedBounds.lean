import Mathlib

/-!
# GA-1 Clustered Dominance & Unconditional General-`q` Seed Lower Bounds (Module #49)

Kernel-verified Lean 4 formalization of the Round 8 dominance and clustered descent theorems
for Benchmark B (`2 y_{t+1} = 3 y_t + ε_t`, `ε_t ≤ 1`, `1 ≤ y_0`), yielding 100% unconditional
double-exponential seed lower bounds for all `q`-band gap words (`q ≥ 2`, `1 ≤ d < q`) with
zero `(ND_q)` and zero non-constructive `Q_0`:

1. **Section 1 (`base_three_halves_a_dominance_seed_bound`, `base_three_halves_a_dominance_K2_a5`,
   `base_three_halves_a_dominance_K3_a7`):**
   Sharpened `q = 2` base-`(3/2)^a` dominance theorem (`B < (3/2)^a - 1`) proving `Z_0(u) ≠ 0`,
   `2^{P a} ∣ Z_0(u)`, and the geometric-sum seed lower bound
   `2^{P a} ≤ B * (y_0 + 1) * (3/2)^{(Q - 1) a} / (1 - (2/3)^a)`, with concrete corollaries for
   `K = 2, a = 5 (B ≤ 6)` and `K = 3, a = 7 (B ≤ 16)`.

2. **Section 2 (`clustered_base_three_halves_K_dominance_descent`):**
   Master clustered base-`(3/2)^K` dominance + `(2 S - 3 I)` cluster descent theorem: for any
   `1 ≤ m < K`, strictly `K`-spaced cluster anchors `t : Fin C → ℕ`, and any nonzero
   `v ∈ ker(W_{P a, Q a})` supported on `⋃_c [t c, t c + m)` with
   `B ≤ ((3/2)^K - 1) / (2^{m + 1} * ((3/2)^m - 1))` and `2^m * C * m * B < (3/2)^{P a}`,
   induction on `m` produces `s < m` and a nonzero `k ∈ ker(W_{P a + s, Q a})` supported on
   `(m - s)`-clusters at `{t c}` with `‖k‖_∞ ≤ B`, `Z_0(k) ≠ 0`, and `2^{P a + s} ∣ Z_0(k)`.

3. **Section 3 (`qband_clustered_row_count_bound`):**
   For any `IsQBandGapWord K d q ε` (`2 ≤ q`, `1 ≤ d < q`, `D = min d (q - d)`, `1 ≤ m < K`),
   the set of nonzero rows of `W_{P a, Q a}` restricted to
   `⋃_{q_b < Q} (q_b * a + {qBandLo K d q j + s : j < q, s < m})` has cardinality
   `≤ q * (m + 2 * D) * P`.

4. **Section 4 (`pigeonhole_short_kernel_vector` & `unconditional_qband_clustered_seed_bound`):**
   Elementary Siegel/Pigeonhole lemma producing a nonzero short kernel vector `‖v‖_∞ ≤ B`
   whenever `(N * B + 1)^R < (B + 1)^N`, combined with Sections 2 and 3 into the 100%
   unconditional general-`q` clustered seed lower bound.
-/

namespace ClusteredDominanceSeedBounds

/-! ## Section 0: Core Definitions & Shared Helpers -/

/-- Lower endpoint of the `j`-th band (`0 ≤ j < q`) in a `q`-band gap word with `a = q * K + d`. -/
def qBandLo (K d q j : ℕ) : ℕ := j * K + (j + d - q)

/-- Upper endpoint of the `j`-th band (`0 ≤ j < q`) in a `q`-band gap word with `a = q * K + d`. -/
def qBandHi (K d _q j : ℕ) : ℕ := j * K + min j d

/-- A `q`-band gap word `ε : ℕ → ℕ` with block length `a = q * K + d` (`q ≥ 2`, `1 ≤ d < q`):
in every block `m`, `ε(m * a) = 1`, each band `j ∈ {1, ..., q - 1}` contains exactly one `1` in
`[qBandLo K d q j, qBandHi K d q j]`, and `ε` is `0` at all other offsets `< a`. -/
def IsQBandGapWord (K d q : ℕ) (ε : ℕ → ℕ) : Prop :=
  (∀ n, ε n ≤ 1) ∧
  (∀ m, ε (m * (q * K + d)) = 1) ∧
  (∀ m j, 1 ≤ j → j < q →
    ∑ r ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j), ε (m * (q * K + d) + r) = 1) ∧
  (∀ m r, r < q * K + d → r ≠ 0 →
    (∀ j, 1 ≤ j → j < q → ¬ (qBandLo K d q j ≤ r ∧ r ≤ qBandHi K d q j)) →
    ε (m * (q * K + d) + r) = 0)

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

/-- Telescoping identity for `shiftDiffOp` on any shifted orbit window `t + ·`:
`∑_{r < s + 1} (shiftDiffOp q) r * y (t + r) = ∑_{r < s} q r * ε (t + r)`. -/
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

/-! ## Section 1: Target 1 — Sharpened `q = 2` Base-`(3/2)^a` Dominance Theorem -/

/-- Helper: if `a ∣ b` and `b ≠ 0` in `ℤ`, then `a ≤ |b|`. -/
private lemma int_le_abs_of_dvd {a b : ℤ} (hb : b ≠ 0) (hd : a ∣ b) : a ≤ |b| := by
  rcases abs_cases b with ⟨h, h0⟩ | ⟨h, h0⟩
  · rw [h]; exact Int.le_of_dvd (by omega) hd
  · rw [h]; exact Int.le_of_dvd (by omega) (dvd_neg.mpr hd)

/-- **Target 1 (`base_three_halves_a_dominance_seed_bound`):**
Given a positive `3/2`-orbit `2 y_{t+1} = 3 y_t + ε_t` (`ε_t ≤ 1`, `1 ≤ y_0`), `a ≥ 2`, and a
nonzero integer vector `u : Fin Q → ℤ` supported at multiples of `a` with `u ∈ ker(W_{P a, Q a})`,
`‖u‖_∞ ≤ B`, `B < (3/2)^a - 1`, and `Q * B < (3/2)^{P a} * (1 - B / ((3/2)^a - 1))`:
1. `Z_0(u) = ∑_{q_b < Q} u q_b * y (q_b * a) ≠ 0`,
2. `(2 : ℤ) ^ (P * a) ∣ Z_0(u)`, and
3. `(2 : ℝ) ^ (P * a) ≤ B * (y 0 + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * a) / (1 - (2 / 3 : ℝ) ^ a)`. -/
theorem base_three_halves_a_dominance_seed_bound (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (a P Q B : ℕ) (ha : 2 ≤ a)
    (u : Fin Q → ℤ) (hu_ne : u ≠ 0)
    (hker : ∀ j < P * a, ∑ q_b : Fin Q, u q_b * (ε (q_b.val * a + j) : ℤ) = 0)
    (hB : ∀ q_b : Fin Q, |u q_b| ≤ (B : ℤ))
    (hB_dom : (B : ℝ) < (3 / 2 : ℝ) ^ a - 1)
    (hQB : (Q : ℝ) * (B : ℝ) <
      (3 / 2 : ℝ) ^ (P * a) * (1 - (B : ℝ) / ((3 / 2 : ℝ) ^ a - 1))) :
    (∑ q_b : Fin Q, u q_b * (y (q_b.val * a) : ℤ)) ≠ 0 ∧
    (2 : ℤ) ^ (P * a) ∣ (∑ q_b : Fin Q, u q_b * (y (q_b.val * a) : ℤ)) ∧
    (2 : ℝ) ^ (P * a) ≤
      (B : ℝ) * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * a) / (1 - (2 / 3 : ℝ) ^ a) := by
  have hdiv_all := hankel_kernel_divisibility y ε hrec (P * a) Q (fun q_b => q_b.val * a) u hker
  have hdvd : (2 : ℤ) ^ (P * a) ∣ ∑ q_b : Fin Q, u q_b * (y (q_b.val * a) : ℤ) := hdiv_all.2
  -- Step 1: Non-vanishing of `Z_0(u)` via base-`(3/2)^a` leading-term dominance.
  have hZ0_ne : ∑ q_b : Fin Q, u q_b * (y (q_b.val * a) : ℤ) ≠ 0 := by
    intro hZ0
    have hZPa : ∑ q_b : Fin Q, u q_b * (y (q_b.val * a + P * a) : ℤ) = 0 := by
      have h1 := hdiv_all.1
      rw [hZ0, mul_zero] at h1
      have h2ne : (2 : ℤ) ^ (P * a) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1).resolve_left h2ne
    obtain ⟨α, R, hα, hR, htail⟩ := mahler_tail_exists y ε heps hrec hy0
    set X : ℝ := (3 / 2 : ℝ) ^ a
    have hX_gt_one : 1 < X := by
      dsimp only [X]
      exact one_lt_pow₀ (by norm_num) (by omega)
    have hXm1_pos : 0 < X - 1 := by linarith
    -- Find the largest index `q_max : Fin Q` with `u q_max ≠ 0`.
    have hne_exists : ∃ q_b : Fin Q, u q_b ≠ 0 := by
      by_contra h
      push Not at h
      exact hu_ne (funext h)
    let S_nz : Finset (Fin Q) := Finset.univ.filter (fun q_b => u q_b ≠ 0)
    have hS_ne : S_nz.Nonempty := by
      obtain ⟨q₀, hq₀⟩ := hne_exists
      exact ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
    let q_max : Fin Q := S_nz.max' hS_ne
    have hq_max_ne : u q_max ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hS_ne)).2
    have hq_gt_zero : ∀ q_b : Fin Q, q_max < q_b → u q_b = 0 := by
      intro q_b hgt
      by_contra hne
      have hmem : q_b ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ q_b, hne⟩
      have hle := Finset.le_max' S_nz q_b hmem
      exact not_lt_of_ge hle hgt
    -- Evaluate `P_u(X) = ∑ q_b, u q_b * X^q_b` and isolate the leading term `q_max`.
    have hPu_split : ∑ q_b : Fin Q, (u q_b : ℝ) * X ^ q_b.val =
        (u q_max : ℝ) * X ^ q_max.val +
          ∑ q_b ∈ Finset.univ.filter (fun q_b : Fin Q => q_b < q_max),
            (u q_b : ℝ) * X ^ q_b.val := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q_b : Fin Q => q_b < q_max)]
      rw [add_comm]
      congr 1
      rw [Finset.sum_eq_single q_max]
      · intro q_b hmem hne
        rw [Finset.mem_filter] at hmem
        have hgt : q_max < q_b := lt_of_le_of_ne (not_lt.mp hmem.2) (Ne.symm hne)
        simp [hq_gt_zero q_b hgt]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ q_max, lt_irrefl q_max⟩)
    -- Bound the tail sum by `B * (X^{q_max} - 1) / (X - 1)`.
    have htail_le : |∑ q_b ∈ Finset.univ.filter (fun q_b : Fin Q => q_b < q_max),
        (u q_b : ℝ) * X ^ q_b.val| ≤ (B : ℝ) * (X ^ q_max.val - 1) / (X - 1) := by
      have h1 : |∑ q_b ∈ Finset.univ.filter (fun q_b : Fin Q => q_b < q_max),
          (u q_b : ℝ) * X ^ q_b.val| ≤
          ∑ q_b ∈ Finset.univ.filter (fun q_b : Fin Q => q_b < q_max),
            (B : ℝ) * X ^ q_b.val := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine Finset.sum_le_sum (fun q_b _ => ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ X ^ q_b.val)]
        have hBq : |(u q_b : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB q_b
        exact mul_le_mul_of_nonneg_right hBq (by positivity)
      have h2 : ∑ q_b ∈ Finset.univ.filter (fun q_b : Fin Q => q_b < q_max),
          (B : ℝ) * X ^ q_b.val =
          ∑ k ∈ Finset.range q_max.val, (B : ℝ) * X ^ k := by
        refine Finset.sum_bij (fun q_b _ => q_b.val) ?_ ?_ ?_ ?_
        · intro q_b hmem
          rw [Finset.mem_filter] at hmem
          exact Finset.mem_range.mpr hmem.2
        · intro a₁ _ a₂ _ h; exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨⟨k, lt_trans hk q_max.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
        · intro q_b _; rfl
      have hgeom : ∑ k ∈ Finset.range q_max.val, X ^ k = (X ^ q_max.val - 1) / (X - 1) := by
        have hne : X - 1 ≠ 0 := ne_of_gt hXm1_pos
        rw [eq_div_iff hne]
        exact geom_sum_mul X q_max.val
      calc |∑ q_b ∈ Finset.univ.filter (fun q_b : Fin Q => q_b < q_max),
              (u q_b : ℝ) * X ^ q_b.val|
          ≤ ∑ q_b ∈ Finset.univ.filter (fun q_b : Fin Q => q_b < q_max),
              (B : ℝ) * X ^ q_b.val := h1
        _ = ∑ k ∈ Finset.range q_max.val, (B : ℝ) * X ^ k := h2
        _ = (B : ℝ) * ∑ k ∈ Finset.range q_max.val, X ^ k := by rw [Finset.mul_sum]
        _ = (B : ℝ) * ((X ^ q_max.val - 1) / (X - 1)) := by rw [hgeom]
        _ = (B : ℝ) * (X ^ q_max.val - 1) / (X - 1) := by ring
    -- Lower bound `|P_u(X)| ≥ 1 - B / (X - 1)`.
    have hlead : X ^ q_max.val ≤ |(u q_max : ℝ) * X ^ q_max.val| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ X ^ q_max.val)]
      have hu1 : (1 : ℝ) ≤ |(u q_max : ℝ)| := by
        have : (1 : ℤ) ≤ |u q_max| := Int.one_le_abs hq_max_ne
        exact_mod_cast this
      nlinarith [pow_pos (by linarith : (0 : ℝ) < X) q_max.val]
    have hPu_lb : 1 - (B : ℝ) / (X - 1) ≤ |∑ q_b : Fin Q, (u q_b : ℝ) * X ^ q_b.val| := by
      have htri : |(u q_max : ℝ) * X ^ q_max.val| -
          |∑ q_b ∈ Finset.univ.filter (fun q_b : Fin Q => q_b < q_max),
            (u q_b : ℝ) * X ^ q_b.val| ≤
          |∑ q_b : Fin Q, (u q_b : ℝ) * X ^ q_b.val| := by
        rw [hPu_split]
        linarith [abs_sub_abs_le_abs_add ((u q_max : ℝ) * X ^ q_max.val)
          (∑ q_b ∈ Finset.univ.filter (fun q_b : Fin Q => q_b < q_max),
            (u q_b : ℝ) * X ^ q_b.val)]
      have hXpow : (1 : ℝ) ≤ X ^ q_max.val := one_le_pow₀ (le_of_lt hX_gt_one)
      have hcoef : 0 < 1 - (B : ℝ) / (X - 1) := by
        rw [sub_pos, div_lt_one hXm1_pos]
        exact hB_dom
      have hident : X ^ q_max.val - (B : ℝ) * (X ^ q_max.val - 1) / (X - 1) =
          X ^ q_max.val * (1 - (B : ℝ) / (X - 1)) + (B : ℝ) / (X - 1) := by
        field_simp [ne_of_gt hXm1_pos]
        ring
      have hB_div_nn : 0 ≤ (B : ℝ) / (X - 1) := by positivity
      nlinarith
    -- Substitute Mahler tail into `Z_{P a}(u) = 0`.
    have hZPa_real : ∑ q_b : Fin Q, (u q_b : ℝ) * (y (q_b.val * a + P * a) : ℝ) = 0 := by
      exact_mod_cast hZPa
    have hmahler_eq : (3 / 2 : ℝ) ^ (P * a) * α * (∑ q_b : Fin Q, (u q_b : ℝ) * X ^ q_b.val) =
        ∑ q_b : Fin Q, (u q_b : ℝ) * R (q_b.val * a + P * a) := by
      have hsub : ∑ q_b : Fin Q, (u q_b : ℝ) *
          ((3 / 2 : ℝ) ^ (q_b.val * a + P * a) * α - R (q_b.val * a + P * a)) = 0 := by
        rw [← hZPa_real]
        refine Finset.sum_congr rfl (fun q_b _ => ?_)
        rw [htail (q_b.val * a + P * a)]
      simp only [mul_sub, Finset.sum_sub_distrib] at hsub
      have hlhs : ∑ q_b : Fin Q, (u q_b : ℝ) * ((3 / 2 : ℝ) ^ (q_b.val * a + P * a) * α) =
          (3 / 2 : ℝ) ^ (P * a) * α * ∑ q_b : Fin Q, (u q_b : ℝ) * X ^ q_b.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q_b _ => ?_)
        dsimp only [X]
        rw [pow_add, ← pow_mul, mul_comm a q_b.val]
        ring
      linarith
    have hR_ub : |∑ q_b : Fin Q, (u q_b : ℝ) * R (q_b.val * a + P * a)| ≤ (Q : ℝ) * (B : ℝ) := by
      calc |∑ q_b : Fin Q, (u q_b : ℝ) * R (q_b.val * a + P * a)|
          ≤ ∑ q_b : Fin Q, |(u q_b : ℝ) * R (q_b.val * a + P * a)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q_b : Fin Q, (B : ℝ) := by
            refine Finset.sum_le_sum (fun q_b _ => ?_)
            rw [abs_mul, abs_of_nonneg (hR (q_b.val * a + P * a)).1]
            have hBq : |(u q_b : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB q_b
            have hR1 := (hR (q_b.val * a + P * a)).2
            nlinarith [abs_nonneg (u q_b : ℝ)]
        _ = (Q : ℝ) * (B : ℝ) := by simp
    have hpow_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ (P * a) := by positivity
    have hcoef_nn : 0 ≤ 1 - (B : ℝ) / (X - 1) := by
      have : (B : ℝ) / (X - 1) < 1 := (div_lt_one hXm1_pos).mpr hB_dom
      linarith
    have hcontra : (3 / 2 : ℝ) ^ (P * a) * (1 - (B : ℝ) / (X - 1)) ≤ (Q : ℝ) * (B : ℝ) := by
      calc (3 / 2 : ℝ) ^ (P * a) * (1 - (B : ℝ) / (X - 1))
          ≤ (3 / 2 : ℝ) ^ (P * a) * α * |∑ q_b : Fin Q, (u q_b : ℝ) * X ^ q_b.val| := by
            have h1 : 1 * (1 - (B : ℝ) / (X - 1)) ≤
                α * |∑ q_b : Fin Q, (u q_b : ℝ) * X ^ q_b.val| :=
              mul_le_mul hα hPu_lb hcoef_nn (by linarith)
            nlinarith
        _ = |(3 / 2 : ℝ) ^ (P * a) * α * (∑ q_b : Fin Q, (u q_b : ℝ) * X ^ q_b.val)| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (P * a) * α)]
        _ = |∑ q_b : Fin Q, (u q_b : ℝ) * R (q_b.val * a + P * a)| := by rw [hmahler_eq]
        _ ≤ (Q : ℝ) * (B : ℝ) := hR_ub
    linarith
  -- Step 2: Sharpened geometric-sum seed lower bound.
  refine ⟨hZ0_ne, hdvd, ?_⟩
  have hQ_pos : 1 ≤ Q := by
    by_contra hQ0
    have hQeq : Q = 0 := by omega
    subst hQeq
    exact hu_ne (Subsingleton.elim _ _)
  have h2Pa_le_Z0 : (2 : ℝ) ^ (P * a) ≤
      |∑ q_b : Fin Q, (u q_b : ℝ) * (y (q_b.val * a) : ℝ)| := by
    have hZ_int : (2 : ℤ) ^ (P * a) ≤ |∑ q_b : Fin Q, u q_b * (y (q_b.val * a) : ℤ)| :=
      int_le_abs_of_dvd hZ0_ne hdvd
    have hZ_real : (2 : ℝ) ^ (P * a) ≤
        |((∑ q_b : Fin Q, u q_b * (y (q_b.val * a) : ℤ) : ℤ) : ℝ)| := by
      exact_mod_cast hZ_int
    have hcast : ((∑ q_b : Fin Q, u q_b * (y (q_b.val * a) : ℤ) : ℤ) : ℝ) =
        ∑ q_b : Fin Q, (u q_b : ℝ) * (y (q_b.val * a) : ℝ) := by push_cast; rfl
    rwa [hcast] at hZ_real
  have hy_ub := orbit_upper_bound y ε heps hrec hy0
  have hZ0_ub : |∑ q_b : Fin Q, (u q_b : ℝ) * (y (q_b.val * a) : ℝ)| ≤
      (B : ℝ) * ((y 0 : ℝ) + 1) * ∑ k ∈ Finset.range Q, ((3 / 2 : ℝ) ^ a) ^ k := by
    calc |∑ q_b : Fin Q, (u q_b : ℝ) * (y (q_b.val * a) : ℝ)|
        ≤ ∑ q_b : Fin Q, |(u q_b : ℝ) * (y (q_b.val * a) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q_b : Fin Q, (B : ℝ) * ((3 / 2 : ℝ) ^ (q_b.val * a) * ((y 0 : ℝ) + 1)) := by
          refine Finset.sum_le_sum (fun q_b _ => ?_)
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (y (q_b.val * a) : ℝ))]
          have hBq : |(u q_b : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB q_b
          exact mul_le_mul hBq (hy_ub (q_b.val * a)) (Nat.cast_nonneg _) (by positivity)
      _ = (B : ℝ) * ((y 0 : ℝ) + 1) * ∑ q_b : Fin Q, ((3 / 2 : ℝ) ^ a) ^ q_b.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q_b _ => ?_)
          rw [← pow_mul, mul_comm a q_b.val]
          ring
      _ = (B : ℝ) * ((y 0 : ℝ) + 1) * ∑ k ∈ Finset.range Q, ((3 / 2 : ℝ) ^ a) ^ k := by
          rw [Fin.sum_univ_eq_sum_range]
  have hgeom_ub : ∑ k ∈ Finset.range Q, ((3 / 2 : ℝ) ^ a) ^ k ≤
      (3 / 2 : ℝ) ^ ((Q - 1) * a) / (1 - (2 / 3 : ℝ) ^ a) := by
    set X : ℝ := (3 / 2 : ℝ) ^ a
    have hX_gt_one : 1 < X := one_lt_pow₀ (by norm_num) (by omega)
    have hXm1_pos : 0 < X - 1 := by linarith
    have h1m_pos : 0 < 1 - (2 / 3 : ℝ) ^ a := by
      have : (2 / 3 : ℝ) ^ a < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    have hsum : ∑ k ∈ Finset.range Q, X ^ k = (X ^ Q - 1) / (X - 1) := by
      rw [eq_div_iff (ne_of_gt hXm1_pos)]
      exact geom_sum_mul X Q
    have hX_inv : X * (1 - (2 / 3 : ℝ) ^ a) = X - 1 := by
      dsimp only [X]
      rw [mul_sub, mul_one, ← mul_pow]
      norm_num
    have hXQ : X ^ Q = X * (3 / 2 : ℝ) ^ ((Q - 1) * a) := by
      dsimp only [X]
      rw [← pow_mul, ← pow_add]
      congr 1
      have hQ1 : 1 + (Q - 1) = Q := by omega
      calc a * Q = a * (1 + (Q - 1)) := by rw [hQ1]
        _ = a + (Q - 1) * a := by ring
    rw [hsum, div_le_div_iff₀ hXm1_pos h1m_pos]
    have h1 : (X ^ Q - 1) * (1 - (2 / 3 : ℝ) ^ a) ≤ X ^ Q * (1 - (2 / 3 : ℝ) ^ a) := by
      nlinarith
    have h2 : X ^ Q * (1 - (2 / 3 : ℝ) ^ a) = (3 / 2 : ℝ) ^ ((Q - 1) * a) * (X - 1) := by
      rw [hXQ, mul_assoc, mul_comm ((3 / 2 : ℝ) ^ ((Q - 1) * a)), ← mul_assoc, hX_inv]
      ring
    linarith
  have hBy0_nn : 0 ≤ (B : ℝ) * ((y 0 : ℝ) + 1) := by positivity
  calc (2 : ℝ) ^ (P * a)
      ≤ |∑ q_b : Fin Q, (u q_b : ℝ) * (y (q_b.val * a) : ℝ)| := h2Pa_le_Z0
    _ ≤ (B : ℝ) * ((y 0 : ℝ) + 1) * ∑ k ∈ Finset.range Q, ((3 / 2 : ℝ) ^ a) ^ k := hZ0_ub
    _ ≤ (B : ℝ) * ((y 0 : ℝ) + 1) *
        ((3 / 2 : ℝ) ^ ((Q - 1) * a) / (1 - (2 / 3 : ℝ) ^ a)) :=
      mul_le_mul_of_nonneg_left hgeom_ub hBy0_nn
    _ = (B : ℝ) * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * a) / (1 - (2 / 3 : ℝ) ^ a) := by
      ring

/-- Concrete `K = 2, a = 5` corollary of Target 1 with sharp integer threshold `B ≤ 6`
(`(3/2)^5 - 1 = 211/32 = 6.59375`). -/
theorem base_three_halves_a_dominance_K2_a5 (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (P Q B : ℕ) (hB6 : B ≤ 6)
    (u : Fin Q → ℤ) (hu_ne : u ≠ 0)
    (hker : ∀ j < P * 5, ∑ q_b : Fin Q, u q_b * (ε (q_b.val * 5 + j) : ℤ) = 0)
    (hB : ∀ q_b : Fin Q, |u q_b| ≤ (B : ℤ))
    (hQB : (Q : ℝ) * (B : ℝ) <
      (3 / 2 : ℝ) ^ (P * 5) * (1 - (B : ℝ) / ((3 / 2 : ℝ) ^ 5 - 1))) :
    (∑ q_b : Fin Q, u q_b * (y (q_b.val * 5) : ℤ)) ≠ 0 ∧
    (2 : ℤ) ^ (P * 5) ∣ (∑ q_b : Fin Q, u q_b * (y (q_b.val * 5) : ℤ)) ∧
    (2 : ℝ) ^ (P * 5) ≤
      (B : ℝ) * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 5) / (1 - (2 / 3 : ℝ) ^ 5) := by
  have hB_dom : (B : ℝ) < (3 / 2 : ℝ) ^ 5 - 1 := by
    have hB6' : (B : ℝ) ≤ 6 := by exact_mod_cast hB6
    have hval : (3 / 2 : ℝ) ^ 5 - 1 = 211 / 32 := by norm_num
    linarith
  exact base_three_halves_a_dominance_seed_bound y ε heps hrec hy0 5 P Q B (by omega)
    u hu_ne hker hB hB_dom hQB

/-- Concrete `K = 3, a = 7` corollary of Target 1 with sharp integer threshold `B ≤ 16`
(`(3/2)^7 - 1 = 2059/128 = 16.0859375`). -/
theorem base_three_halves_a_dominance_K3_a7 (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (P Q B : ℕ) (hB16 : B ≤ 16)
    (u : Fin Q → ℤ) (hu_ne : u ≠ 0)
    (hker : ∀ j < P * 7, ∑ q_b : Fin Q, u q_b * (ε (q_b.val * 7 + j) : ℤ) = 0)
    (hB : ∀ q_b : Fin Q, |u q_b| ≤ (B : ℤ))
    (hQB : (Q : ℝ) * (B : ℝ) <
      (3 / 2 : ℝ) ^ (P * 7) * (1 - (B : ℝ) / ((3 / 2 : ℝ) ^ 7 - 1))) :
    (∑ q_b : Fin Q, u q_b * (y (q_b.val * 7) : ℤ)) ≠ 0 ∧
    (2 : ℤ) ^ (P * 7) ∣ (∑ q_b : Fin Q, u q_b * (y (q_b.val * 7) : ℤ)) ∧
    (2 : ℝ) ^ (P * 7) ≤
      (B : ℝ) * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 7) / (1 - (2 / 3 : ℝ) ^ 7) := by
  have hB_dom : (B : ℝ) < (3 / 2 : ℝ) ^ 7 - 1 := by
    have hB16' : (B : ℝ) ≤ 16 := by exact_mod_cast hB16
    have hval : (3 / 2 : ℝ) ^ 7 - 1 = 2059 / 128 := by norm_num
    linarith
  exact base_three_halves_a_dominance_seed_bound y ε heps hrec hy0 7 P Q B (by omega)
    u hu_ne hker hB hB_dom hQB

/-- Concrete `K = 2, a = 5` numerical witness (`P = 14, Q = 22, B = 6`): any nonzero kernel
vector `u : Fin 22 → ℤ` of `W_{70, 110}` supported at multiples of `5` with `‖u‖_∞ ≤ 6`
forces `55 ≤ y 0`. -/
theorem base_three_halves_a_dominance_K2_a5_y0_ge_55 (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (u : Fin 22 → ℤ) (hu_ne : u ≠ 0)
    (hker : ∀ j < 14 * 5, ∑ q_b : Fin 22, u q_b * (ε (q_b.val * 5 + j) : ℤ) = 0)
    (hB : ∀ q_b : Fin 22, |u q_b| ≤ 6) :
    55 ≤ y 0 := by
  have hmain : ∀ (P Q B : ℕ), P = 14 → Q = 22 → B = 6 →
      ∀ (u' : Fin Q → ℤ), u' ≠ 0 →
      (∀ j < P * 5, ∑ q_b : Fin Q, u' q_b * (ε (q_b.val * 5 + j) : ℤ) = 0) →
      (∀ q_b : Fin Q, |u' q_b| ≤ (B : ℤ)) → 55 ≤ y 0 := by
    intro P Q B hP hQ hB_eq u' hu'_ne hker' hB'
    have hQB : (Q : ℝ) * (B : ℝ) <
        (3 / 2 : ℝ) ^ (P * 5) * (1 - (B : ℝ) / ((3 / 2 : ℝ) ^ 5 - 1)) := by
      have hpow : (3 / 2 : ℝ) ^ 20 ≤ (3 / 2 : ℝ) ^ (P * 5) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : (5 : ℝ) ^ 5 ≤ (3 / 2 : ℝ) ^ 20 := by
        have : ((3 / 2 : ℝ) ^ 4) ^ 5 = (3 / 2 : ℝ) ^ 20 := by ring
        rw [← this]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num : (5 : ℝ) ≤ (3 / 2 : ℝ) ^ 4) 5
      have h4 : (1 : ℝ) - (B : ℝ) / ((3 / 2 : ℝ) ^ 5 - 1) = 19 / 211 := by subst hB_eq; norm_num
      rw [h4]
      have h5 : (Q : ℝ) * (B : ℝ) < (5 : ℝ) ^ 5 * (19 / 211) := by subst hQ hB_eq; norm_num
      have h6 : (5 : ℝ) ^ 5 * (19 / 211) ≤ (3 / 2 : ℝ) ^ (P * 5) * (19 / 211) :=
        mul_le_mul_of_nonneg_right (le_trans h1 hpow) (by norm_num)
      exact h5.trans_le h6
    have hbound := (base_three_halves_a_dominance_K2_a5 y ε heps hrec hy0 P Q B (by omega)
      u' hu'_ne hker' hB' hQB).2.2
    by_contra hlt
    have hy_le : (y 0 : ℝ) ≤ 54 := by exact_mod_cast (show y 0 ≤ 54 by omega)
    have hB_val : (B : ℝ) = 6 := by subst hB_eq; norm_num
    have hcoeff_nn : (0 : ℝ) ≤
        (B : ℝ) * (3 / 2 : ℝ) ^ ((Q - 1) * 5) / (1 - (2 / 3 : ℝ) ^ 5) := by positivity
    have h54 : (B : ℝ) * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 5) / (1 - (2 / 3 : ℝ) ^ 5) ≤
        (B : ℝ) * (54 + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 5) / (1 - (2 / 3 : ℝ) ^ 5) := by
      have h1 : (B : ℝ) * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 5) / (1 - (2 / 3 : ℝ) ^ 5) =
          ((y 0 : ℝ) + 1) * ((B : ℝ) * (3 / 2 : ℝ) ^ ((Q - 1) * 5) / (1 - (2 / 3 : ℝ) ^ 5)) := by
        ring
      have h2 : (B : ℝ) * (54 + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 5) / (1 - (2 / 3 : ℝ) ^ 5) =
          (54 + 1) * ((B : ℝ) * (3 / 2 : ℝ) ^ ((Q - 1) * 5) / (1 - (2 / 3 : ℝ) ^ 5)) := by
        ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (by linarith) hcoeff_nn
    have hnum : (B : ℝ) * (54 + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 5) / (1 - (2 / 3 : ℝ) ^ 5) <
        (2 : ℝ) ^ (P * 5) := by
      have hratio : (2 : ℝ) ^ (P * 5) / (3 / 2 : ℝ) ^ ((Q - 1) * 5) = ((32 / 27 : ℝ) ^ 7) ^ 5 := by
        have h1 : (2 : ℝ) ^ (P * 5) = ((2 : ℝ) ^ 2) ^ 35 := by
          rw [← pow_mul]; congr 1; omega
        have h2 : (3 / 2 : ℝ) ^ ((Q - 1) * 5) = ((3 / 2 : ℝ) ^ 3) ^ 35 := by
          rw [← pow_mul]; congr 1; omega
        rw [h1, h2, ← div_pow, show (35 : ℕ) = 7 * 5 by rfl, pow_mul]
        congr 2
        norm_num
      have h7 : (3284 / 1000 : ℝ) ≤ (32 / 27 : ℝ) ^ 7 := by norm_num
      have h35 : (3284 / 1000 : ℝ) ^ 5 ≤ ((32 / 27 : ℝ) ^ 7) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) h7 5
      have hconst : (B : ℝ) * (54 + 1) / (1 - (2 / 3 : ℝ) ^ 5) < (3284 / 1000 : ℝ) ^ 5 := by
        rw [hB_val]; norm_num
      have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ ((Q - 1) * 5) := by positivity
      have hlt_div : (B : ℝ) * (54 + 1) / (1 - (2 / 3 : ℝ) ^ 5) <
          (2 : ℝ) ^ (P * 5) / (3 / 2 : ℝ) ^ ((Q - 1) * 5) := by
        rw [hratio]; linarith
      have hmul := (lt_div_iff₀ hpos).mp hlt_div
      calc (B : ℝ) * (54 + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 5) / (1 - (2 / 3 : ℝ) ^ 5)
          = (B : ℝ) * (54 + 1) / (1 - (2 / 3 : ℝ) ^ 5) * (3 / 2 : ℝ) ^ ((Q - 1) * 5) := by ring
        _ < (2 : ℝ) ^ (P * 5) := hmul
    linarith
  exact hmain 14 22 6 rfl rfl rfl u hu_ne hker (fun q_b => by exact_mod_cast hB q_b)

/-- Concrete `K = 3, a = 7` numerical witness (`P = 50, Q = 78, B = 16`): any nonzero kernel
vector `u : Fin 78 → ℤ` of `W_{350, 546}` supported at multiples of `7` with `‖u‖_∞ ≤ 16`
forces `1648000000 ≤ y 0` (`≈ 1.65 × 10^9`). -/
theorem base_three_halves_a_dominance_K3_a7_y0_ge_1648M (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (u : Fin 78 → ℤ) (hu_ne : u ≠ 0)
    (hker : ∀ j < 50 * 7, ∑ q_b : Fin 78, u q_b * (ε (q_b.val * 7 + j) : ℤ) = 0)
    (hB : ∀ q_b : Fin 78, |u q_b| ≤ 16) :
    1648000000 ≤ y 0 := by
  have hmain : ∀ (P Q B : ℕ), P = 50 → Q = 78 → B = 16 →
      ∀ (u' : Fin Q → ℤ), u' ≠ 0 →
      (∀ j < P * 7, ∑ q_b : Fin Q, u' q_b * (ε (q_b.val * 7 + j) : ℤ) = 0) →
      (∀ q_b : Fin Q, |u' q_b| ≤ (B : ℤ)) → 1648000000 ≤ y 0 := by
    intro P Q B hP hQ hB_eq u' hu'_ne hker' hB'
    have hQB : (Q : ℝ) * (B : ℝ) <
        (3 / 2 : ℝ) ^ (P * 7) * (1 - (B : ℝ) / ((3 / 2 : ℝ) ^ 7 - 1)) := by
      have hpow : (3 / 2 : ℝ) ^ 36 ≤ (3 / 2 : ℝ) ^ (P * 7) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (5 : ℝ) ^ 9 ≤ (3 / 2 : ℝ) ^ 36 := by
        have : ((3 / 2 : ℝ) ^ 4) ^ 9 = (3 / 2 : ℝ) ^ 36 := by ring
        rw [← this]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num : (5 : ℝ) ≤ (3 / 2 : ℝ) ^ 4) 9
      have h4 : (1 : ℝ) - (B : ℝ) / ((3 / 2 : ℝ) ^ 7 - 1) = 11 / 2059 := by subst hB_eq; norm_num
      rw [h4]
      have h5 : (Q : ℝ) * (B : ℝ) < (5 : ℝ) ^ 9 * (11 / 2059) := by subst hQ hB_eq; norm_num
      have h6 : (5 : ℝ) ^ 9 * (11 / 2059) ≤ (3 / 2 : ℝ) ^ (P * 7) * (11 / 2059) :=
        mul_le_mul_of_nonneg_right (le_trans h2 hpow) (by norm_num)
      exact h5.trans_le h6
    have hbound := (base_three_halves_a_dominance_K3_a7 y ε heps hrec hy0 P Q B (by omega)
      u' hu'_ne hker' hB' hQB).2.2
    by_contra hlt
    have hy_le : (y 0 : ℝ) ≤ 1647999999 := by exact_mod_cast (show y 0 ≤ 1647999999 by omega)
    have hB_val : (B : ℝ) = 16 := by subst hB_eq; norm_num
    have hcoeff_nn : (0 : ℝ) ≤
        (B : ℝ) * (3 / 2 : ℝ) ^ ((Q - 1) * 7) / (1 - (2 / 3 : ℝ) ^ 7) := by positivity
    have hcap : (B : ℝ) * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 7) / (1 - (2 / 3 : ℝ) ^ 7) ≤
        (B : ℝ) * (1647999999 + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 7) / (1 - (2 / 3 : ℝ) ^ 7) := by
      have h1 : (B : ℝ) * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 7) / (1 - (2 / 3 : ℝ) ^ 7) =
          ((y 0 : ℝ) + 1) * ((B : ℝ) * (3 / 2 : ℝ) ^ ((Q - 1) * 7) / (1 - (2 / 3 : ℝ) ^ 7)) := by
        ring
      have h2 : (B : ℝ) * (1647999999 + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 7) / (1 - (2 / 3 : ℝ) ^ 7) =
          (1647999999 + 1) * ((B : ℝ) * (3 / 2 : ℝ) ^ ((Q - 1) * 7) / (1 - (2 / 3 : ℝ) ^ 7)) := by
        ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (by linarith) hcoeff_nn
    have hnum : (B : ℝ) * (1647999999 + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 7) / (1 - (2 / 3 : ℝ) ^ 7) <
        (2 : ℝ) ^ (P * 7) := by
      have hratio : (2 : ℝ) ^ (P * 7) / (3 / 2 : ℝ) ^ ((Q - 1) * 7) =
          32 * 243 * (((8192 / 6561 : ℝ) ^ 4) ^ 4) ^ 4 * (8192 / 6561 : ℝ) ^ 4 := by
        have h1 : (2 : ℝ) ^ (P * 7) / (3 / 2 : ℝ) ^ ((Q - 1) * 7) =
            (2 : ℝ) ^ (P * 7 + (Q - 1) * 7) / (3 : ℝ) ^ ((Q - 1) * 7) := by
          rw [div_pow, div_div_eq_mul_div, ← pow_add]
        have h2 : (8192 / 6561 : ℝ) = (2 : ℝ) ^ 13 / (3 : ℝ) ^ 8 := by norm_num
        have h3 : (32 : ℝ) * 243 = (2 : ℝ) ^ 5 * (3 : ℝ) ^ 5 := by norm_num
        rw [h1, h2, h3]
        have hexp2 : P * 7 + (Q - 1) * 7 = 5 + 13 * 68 := by omega
        have hexp3 : (Q - 1) * 7 + 5 = 8 * 68 := by omega
        have hpow_r : (((((2 : ℝ) ^ 13 / (3 : ℝ) ^ 8) ^ 4) ^ 4) ^ 4) *
            ((2 : ℝ) ^ 13 / (3 : ℝ) ^ 8) ^ 4 = (2 : ℝ) ^ (13 * 68) / (3 : ℝ) ^ (8 * 68) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, div_pow, ← pow_mul, ← pow_mul]
        rw [mul_assoc, hpow_r, hexp2, pow_add]
        have h3pos : (3 : ℝ) ^ ((Q - 1) * 7) ≠ 0 := by positivity
        have h3pos' : (3 : ℝ) ^ (8 * 68) ≠ 0 := by positivity
        rw [div_eq_iff h3pos, mul_div_assoc', div_mul_eq_mul_div, eq_div_iff h3pos']
        have h3add : (3 : ℝ) ^ (8 * 68) = (3 : ℝ) ^ ((Q - 1) * 7) * (3 : ℝ) ^ 5 := by
          rw [← pow_add, hexp3]
        rw [h3add]
        generalize (2 : ℝ) ^ (13 * 68) = A
        ring
      have ha1 : (243041 / 100000 : ℝ) ≤ (8192 / 6561 : ℝ) ^ 4 := by norm_num
      have ha2 : (348913 / 10000 : ℝ) ≤ ((8192 / 6561 : ℝ) ^ 4) ^ 4 := by
        refine le_trans (by norm_num : (348913 / 10000 : ℝ) ≤ (243041 / 100000 : ℝ) ^ 4) ?_
        exact pow_le_pow_left₀ (by norm_num) ha1 4
      have ha3 : (1482060 : ℝ) ≤ (((8192 / 6561 : ℝ) ^ 4) ^ 4) ^ 4 := by
        refine le_trans (by norm_num : (1482060 : ℝ) ≤ (348913 / 10000 : ℝ) ^ 4) ?_
        exact pow_le_pow_left₀ (by norm_num) ha2 4
      have hprod : (32 : ℝ) * 243 * 1482060 * (243041 / 100000 : ℝ) ≤
          (2 : ℝ) ^ (P * 7) / (3 / 2 : ℝ) ^ ((Q - 1) * 7) := by
        rw [hratio]
        have h32 : (0 : ℝ) ≤ (32 : ℝ) * 243 := by norm_num
        have hmul1 : (32 : ℝ) * 243 * 1482060 ≤
            (32 : ℝ) * 243 * (((8192 / 6561 : ℝ) ^ 4) ^ 4) ^ 4 :=
          mul_le_mul_of_nonneg_left ha3 h32
        exact mul_le_mul hmul1 ha1 (by norm_num) (by positivity)
      have hconst : (B : ℝ) * (1647999999 + 1) / (1 - (2 / 3 : ℝ) ^ 7) <
          (32 : ℝ) * 243 * 1482060 * (243041 / 100000 : ℝ) := by
        rw [hB_val]; norm_num
      have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ ((Q - 1) * 7) := by positivity
      have hlt_div : (B : ℝ) * (1647999999 + 1) / (1 - (2 / 3 : ℝ) ^ 7) <
          (2 : ℝ) ^ (P * 7) / (3 / 2 : ℝ) ^ ((Q - 1) * 7) := lt_of_lt_of_le hconst hprod
      have hmul := (lt_div_iff₀ hpos).mp hlt_div
      calc (B : ℝ) * (1647999999 + 1) * (3 / 2 : ℝ) ^ ((Q - 1) * 7) / (1 - (2 / 3 : ℝ) ^ 7)
          = (B : ℝ) * (1647999999 + 1) / (1 - (2 / 3 : ℝ) ^ 7) *
              (3 / 2 : ℝ) ^ ((Q - 1) * 7) := by ring
        _ < (2 : ℝ) ^ (P * 7) := hmul
    linarith
  exact hmain 50 78 16 rfl rfl rfl u hu_ne hker (fun q_b => by exact_mod_cast hB q_b)

/-! ## Section 2: Target 2 — Clustered Base-`(3/2)^K` Dominance & `(2 S - 3 I)` Cluster Descent -/

/-- Support predicate: `v : Fin M → ℤ` is supported on `⋃_{c : Fin C} [t c, t c + m)`. -/
def SupportedOnClusters {M C : ℕ} (t : Fin C → ℕ) (m : ℕ) (v : Fin M → ℤ) : Prop :=
  ∀ i : Fin M, (∀ c : Fin C, ¬ (t c ≤ i.val ∧ i.val < t c + m)) → v i = 0

/-- Helper: strict `K`-spacing of `t : Fin C → ℕ` yields the linear lower bound
`t c₁ + (c₂ - c₁) * K ≤ t c₂` for all `c₁ ≤ c₂`. -/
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

/-- Auxiliary general-`L` version of Target 2 proved by elementary induction on `m`. -/
private lemma clustered_base_three_halves_K_dominance_descent_aux (y ε : ℕ → ℕ)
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
      -- Define the cluster polynomial value `Qc c = ∑_{r < m' + 1} v(t c + r) * (3/2)^r`.
      let Qc : Fin C → ℝ := fun c =>
        ∑ r : Fin (m' + 1),
          (v ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩ : ℝ) *
            (3 / 2 : ℝ) ^ r.val
      by_cases hQc_ex : ∃ c : Fin C, Qc c ≠ 0
      · -- Case 1: `∃ c, Q_c(3/2) ≠ 0` gives `|P_v(3/2)| ≥ 2^{-(m'+1)}`, contradicting `Z_L(v) = 0`.
        exfalso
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
        -- Lower bound `|Qc c_max| ≥ 1 / 2^{m'}` via clearing denominators.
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
        -- Upper bound `|Qc c| ≤ 2 * B * ((3/2)^{m'+1} - 1)` for every `c`.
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
        -- Express `P_v(3/2)` as `∑ c, (3/2)^{t c} * Qc c`.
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
        -- Split at `c_max` and bound the tail over `c < c_max`.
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
        have hK_pos : 1 ≤ K := by omega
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
            have hρ_nn : 0 ≤ ρ := by positivity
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
        -- Combine leading term and tail to get `|P_v(3/2)| ≥ 1 / 2^{m' + 1}`.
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
        -- Substitute Mahler tail into `Z_L(v) = 0` and reach contradiction with `hL_dom`.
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
      · -- Case 2: `∀ c, Q_c(3/2) = 0`. Factor each cluster via `(2 S - 3 I)` and descend!
        push Not at hQc_ex
        cases m' with
        | zero =>
          -- `m = 1`: `Qc c = v(t c) = 0` for all `c`, contradicting `v ≠ 0`.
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
          -- `m = m'' + 2 ≥ 2`: factor `v_c = shiftDiffOp k_c` on every cluster `c : Fin C`.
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
          -- Assemble global vector `k : Fin M → ℤ` supported on `(m'' + 1)`-clusters at `{t c}`.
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
          -- Prove `k ∈ ker(W_{L + 1, M})` via `Z_j(v) = ∑ k_i ε_{i+j}` and `Z_0(v) = 0`.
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
          -- Verify monotone hypotheses for the inductive call on `(m'' + 1, L + 1, k)`.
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

/-- **Target 2 (`clustered_base_three_halves_K_dominance_descent`):**
Master Round 8 theorem: for any `1 ≤ m < K`, strictly `K`-spaced cluster anchors `t : Fin C → ℕ`
with `t c + m ≤ Q * a`, and any nonzero `v ∈ ker(W_{P a, Q a})` supported on
`⋃_c [t c, t c + m)` with `‖v‖_∞ ≤ B`,
`B ≤ ((3/2)^K - 1) / (2^{m + 1} * ((3/2)^m - 1))`, and `2^m * C * m * B < (3/2)^{P a}`,
there exist `s < m` and a nonzero `k ∈ ker(W_{P a + s, Q a})` supported on `(m - s)`-clusters at
`{t c}` with `‖k‖_∞ ≤ B`, `Z_0(k) ≠ 0`, and `(2 : ℤ) ^ (P * a + s) ∣ Z_0(k)`. -/
theorem clustered_base_three_halves_K_dominance_descent (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (K P Q a C m B : ℕ) (hm1 : 1 ≤ m) (hmK : m < K)
    (t : Fin C → ℕ)
    (hspace : ∀ c₁ c₂ : Fin C, c₁ < c₂ → t c₁ + K ≤ t c₂)
    (hfit : ∀ c : Fin C, t c + m ≤ Q * a)
    (v : Fin (Q * a) → ℤ) (hv_ne : v ≠ 0)
    (hsupp : SupportedOnClusters t m v)
    (hker : ∀ j < P * a, ∑ i : Fin (Q * a), v i * (ε (i.val + j) : ℤ) = 0)
    (hB : ∀ i : Fin (Q * a), |v i| ≤ (B : ℤ))
    (hB_dom : (B : ℝ) ≤ ((3 / 2 : ℝ) ^ K - 1) / ((2 : ℝ) ^ (m + 1) * ((3 / 2 : ℝ) ^ m - 1)))
    (hPa_dom : (2 : ℝ) ^ m * (C : ℝ) * (m : ℝ) * (B : ℝ) < (3 / 2 : ℝ) ^ (P * a)) :
    ∃ s < m, ∃ k : Fin (Q * a) → ℤ,
      k ≠ 0 ∧
      SupportedOnClusters t (m - s) k ∧
      (∀ j < P * a + s, ∑ i : Fin (Q * a), k i * (ε (i.val + j) : ℤ) = 0) ∧
      (∀ i : Fin (Q * a), |k i| ≤ (B : ℤ)) ∧
      (∑ i : Fin (Q * a), k i * (y i.val : ℤ)) ≠ 0 ∧
      (2 : ℤ) ^ (P * a + s) ∣ (∑ i : Fin (Q * a), k i * (y i.val : ℤ)) :=
  clustered_base_three_halves_K_dominance_descent_aux y ε heps hrec hy0 K (Q * a) C B t hspace
    m (P * a) hm1 hmK hfit v hv_ne hsupp hker hB hB_dom hPa_dom

/-! ## Section 3: Target 3 — `q`-Band Clustered Row-Count Bound -/

/-- **Target 3 (`qband_clustered_row_count_bound`):**
For any `IsQBandGapWord K d q ε` (`2 ≤ q`, `1 ≤ d < q`, `D = min d (q - d)`, `1 ≤ m < K`,
`a = q * K + d`), the set of nonzero rows of `W_{P a, Q a}` restricted to
`⋃_{q_b < Q} (q_b * a + {qBandLo K d q j + s : j < q, s < m})` has cardinality
`≤ q * (m + 2 * D) * P`. -/
theorem qband_clustered_row_count_bound (K d q P Q m : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hm1 : 1 ≤ m) (hmK : m < K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε) :
    (Finset.univ.filter (fun r : Fin (P * (q * K + d)) =>
      ∃ (q_b : Fin Q) (j : Fin q) (s : Fin m),
        ε (q_b.val * (q * K + d) + qBandLo K d q j.val + s.val + r.val) ≠ 0)).card ≤
      q * (m + 2 * min d (q - d)) * P := by
  set a : ℕ := q * K + d
  set D : ℕ := min d (q - d)
  have ha_pos : 0 < a := by
    have : 2 * 1 ≤ q * K := Nat.mul_le_mul hq (by omega)
    dsimp only [a]; omega
  have hm_le_a : m - 1 ≤ a := by
    have : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
    dsimp only [a]; omega
  -- Define the covering map `Fin P × Fin q × Fin (m + 2 * D) → ℕ`.
  let f : Fin P × Fin q × Fin (m + 2 * D) → ℕ := fun p =>
    p.1.val * a + (qBandLo K d q p.2.1.val + a - (m - 1) + p.2.2.val) % a
  let S_nz := Finset.univ.filter (fun r : Fin (P * a) =>
    ∃ (q_b : Fin Q) (j : Fin q) (s : Fin m),
      ε (q_b.val * a + qBandLo K d q j.val + s.val + r.val) ≠ 0)
  have hsub : S_nz.image Fin.val ⊆ Finset.univ.image f := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨r, hr, rfl⟩ := hn
    rw [Finset.mem_filter] at hr
    obtain ⟨_, q_b, j, s, heps_ne⟩ := hr
    -- Decompose `idx := q_b * a + lo_j + s + r` modulo `a`.
    set idx : ℕ := q_b.val * a + qBandLo K d q j.val + s.val + r.val
    set blk : ℕ := idx / a
    set u : ℕ := idx % a
    have hidx_eq : idx = blk * a + u := by
      dsimp only [blk, u]
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod idx a).symm
    have hu_lt : u < a := Nat.mod_lt idx ha_pos
    -- Since `ε(blk * a + u) ≠ 0`, `u` lies in `[qBandLo K d q i, qBandHi K d q i]` for some `i < q`.
    have hu_band : ∃ i : Fin q, qBandLo K d q i.val ≤ u ∧ u ≤ qBandHi K d q i.val := by
      by_cases hu0 : u = 0
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · simp only [qBandLo, zero_mul, zero_add]; omega
        · simp only [qBandHi, zero_mul, zero_add, Nat.zero_min]; omega
      · by_contra hno
        push Not at hno
        have hzero := hqb.2.2.2 blk u hu_lt hu0 (fun i hi1 hiq hmem => by
          have h1 := hno ⟨i, hiq⟩ hmem.1
          dsimp only at h1
          omega)
        rw [← hidx_eq] at hzero
        exact heps_ne hzero
    obtain ⟨i, hu_lo, hu_hi⟩ := hu_band
    -- Define `k = (i - j) mod q`, `Δ = u - lo_j` (or `+ a` if `i < j`), and `p = r / a < P`.
    have hp_lt : r.val / a < P := by
      have hrl : r.val < a * P := calc
        r.val < P * a := r.isLt
        _ = a * P := mul_comm P a
      exact Nat.div_lt_of_lt_mul hrl
    let p : Fin P := ⟨r.val / a, hp_lt⟩
    set ρ : ℕ := r.val % a
    have hr_decomp : r.val = p.val * a + ρ := by
      have := Nat.div_add_mod r.val a
      dsimp only [p, ρ]
      linarith [mul_comm a (r.val / a)]
    have hρ_lt : ρ < a := Nat.mod_lt r.val ha_pos
    -- Split into `j ≤ i` and `i < j`.
    by_cases hji : j.val ≤ i.val
    · let k : Fin q := ⟨i.val - j.val, by omega⟩
      have hlo_le : qBandLo K d q j.val + qBandLo K d q k.val ≤ u := by
        dsimp only [qBandLo, k] at hu_lo ⊢
        have hmul : i.val * K = j.val * K + (i.val - j.val) * K := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hji]
        omega
      have hhi_le : u ≤ qBandLo K d q j.val + qBandLo K d q k.val + 2 * D := by
        dsimp only [qBandLo, qBandHi, k, D] at hu_hi ⊢
        have hmul : i.val * K = j.val * K + (i.val - j.val) * K := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hji]
        omega
      let t_val : ℕ := (u - qBandLo K d q j.val - qBandLo K d q k.val) + (m - 1 - s.val)
      have ht_lt : t_val < m + 2 * D := by
        dsimp only [t_val]
        have := s.isLt
        omega
      refine Finset.mem_image.mpr ⟨(p, k, ⟨t_val, ht_lt⟩), Finset.mem_univ _, ?_⟩
      dsimp only [f]
      rw [hr_decomp]
      congr 1
      have harg : qBandLo K d q k.val + a - (m - 1) + t_val = a + u - qBandLo K d q j.val - s.val := by
        dsimp only [t_val]
        have := s.isLt
        omega
      rw [harg]
      have hle_sum : qBandLo K d q j.val + s.val ≤ a + u := by
        have := s.isLt
        omega
      have hmod_eq : (a + u - qBandLo K d q j.val - s.val) % a = ρ := by
        have h1 : (qBandLo K d q j.val + s.val + ρ) % a = u % a := by
          have h2 : idx = (q_b.val + p.val) * a + (qBandLo K d q j.val + s.val + ρ) := by
            dsimp only [idx]
            rw [hr_decomp]
            ring
          calc (qBandLo K d q j.val + s.val + ρ) % a
              = ((q_b.val + p.val) * a + (qBandLo K d q j.val + s.val + ρ)) % a := by
                rw [Nat.mul_add_mod_self_right]
            _ = idx % a := by rw [← h2]
            _ = u % a := by rw [Nat.mod_mod]
        have h3 : (qBandLo K d q j.val + s.val + (a + u - qBandLo K d q j.val - s.val)) % a = u % a := by
          have h4 : qBandLo K d q j.val + s.val + (a + u - qBandLo K d q j.val - s.val) = a + u := by
            omega
          rw [h4, Nat.add_mod_left]
        have hcong : (a + u - qBandLo K d q j.val - s.val) ≡ ρ [MOD a] := by
          exact Nat.ModEq.add_left_cancel' (qBandLo K d q j.val + s.val) (h3.trans h1.symm)
        rw [Nat.ModEq] at hcong
        rwa [Nat.mod_eq_of_lt hρ_lt] at hcong
      exact hmod_eq
    · -- Case `i < j`: `k = q + i - j < q` and `Δ = a + u - lo_j`.
      have hij : i.val < j.val := by omega
      let k : Fin q := ⟨q + i.val - j.val, by omega⟩
      have hlo_le : qBandLo K d q j.val + qBandLo K d q k.val ≤ a + u := by
        dsimp only [qBandLo, k, a] at hu_lo ⊢
        have hmul : (q + i.val - j.val) * K + j.val * K = q * K + i.val * K := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : j.val ≤ q + i.val), Nat.add_mul]
        omega
      have hhi_le : a + u ≤ qBandLo K d q j.val + qBandLo K d q k.val + 2 * D := by
        dsimp only [qBandLo, qBandHi, k, a, D] at hu_hi ⊢
        have hmul : (q + i.val - j.val) * K + j.val * K = q * K + i.val * K := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : j.val ≤ q + i.val), Nat.add_mul]
        omega
      let t_val : ℕ := (a + u - qBandLo K d q j.val - qBandLo K d q k.val) + (m - 1 - s.val)
      have ht_lt : t_val < m + 2 * D := by
        dsimp only [t_val]
        have := s.isLt
        omega
      refine Finset.mem_image.mpr ⟨(p, k, ⟨t_val, ht_lt⟩), Finset.mem_univ _, ?_⟩
      dsimp only [f]
      rw [hr_decomp]
      congr 1
      have harg : qBandLo K d q k.val + a - (m - 1) + t_val =
          2 * a + u - qBandLo K d q j.val - s.val := by
        dsimp only [t_val]
        have := s.isLt
        omega
      rw [harg]
      have hmod_eq : (2 * a + u - qBandLo K d q j.val - s.val) % a = ρ := by
        have h1 : (qBandLo K d q j.val + s.val + ρ) % a = u % a := by
          have h2 : idx = (q_b.val + p.val) * a + (qBandLo K d q j.val + s.val + ρ) := by
            dsimp only [idx]
            rw [hr_decomp]
            ring
          calc (qBandLo K d q j.val + s.val + ρ) % a
              = ((q_b.val + p.val) * a + (qBandLo K d q j.val + s.val + ρ)) % a := by
                rw [Nat.mul_add_mod_self_right]
            _ = idx % a := by rw [← h2]
            _ = u % a := by rw [Nat.mod_mod]
        have h3 : (qBandLo K d q j.val + s.val + (2 * a + u - qBandLo K d q j.val - s.val)) % a =
            u % a := by
          have h4 : qBandLo K d q j.val + s.val + (2 * a + u - qBandLo K d q j.val - s.val) =
              2 * a + u := by
            have := s.isLt
            omega
          rw [h4, Nat.mul_add_mod_self_right]
        have hcong : (2 * a + u - qBandLo K d q j.val - s.val) ≡ ρ [MOD a] :=
          Nat.ModEq.add_left_cancel' (qBandLo K d q j.val + s.val) (h3.trans h1.symm)
        rw [Nat.ModEq] at hcong
        rwa [Nat.mod_eq_of_lt hρ_lt] at hcong
      exact hmod_eq
  calc S_nz.card
      = (S_nz.image Fin.val).card := (Finset.card_image_of_injective S_nz Fin.val_injective).symm
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin P × Fin q × Fin (m + 2 * D))).card := Finset.card_image_le
    _ = P * (q * (m + 2 * D)) := by simp [Finset.card_univ, Fintype.card_prod]
    _ = q * (m + 2 * D) * P := by ring

/-! ## Section 4: Target 4 — Siegel/Pigeonhole Kernel Existence & Unconditional General-`q` Seed Bound -/

/-- **Target 4a (`pigeonhole_short_kernel_vector`):**
Elementary Siegel/Pigeonhole lemma for `{0, 1}` matrices: if `W : Fin R → Fin N → ℕ` has entries
`≤ 1` and `(N * B + 1) ^ R < (B + 1) ^ N`, then there exists a nonzero integer vector
`v : Fin N → ℤ` in `ker(W)` with `‖v‖_∞ ≤ B`. -/
theorem pigeonhole_short_kernel_vector {R N B : ℕ}
    (W : Fin R → Fin N → ℕ) (hW : ∀ r i, W r i ≤ 1)
    (hpig : (N * B + 1) ^ R < (B + 1) ^ N) :
    ∃ v : Fin N → ℤ,
      v ≠ 0 ∧
      (∀ i : Fin N, |v i| ≤ (B : ℤ)) ∧
      (∀ r : Fin R, ∑ i : Fin N, v i * (W r i : ℤ) = 0) := by
  let F : (Fin N → Fin (B + 1)) → (Fin R → Fin (N * B + 1)) := fun x r =>
    ⟨∑ i : Fin N, (x i).val * W r i, by
      have hle : ∑ i : Fin N, (x i).val * W r i ≤ ∑ _i : Fin N, B := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hx : (x i).val ≤ B := Nat.le_of_lt_succ (x i).isLt
        have hw : W r i ≤ 1 := hW r i
        calc (x i).val * W r i ≤ B * 1 := Nat.mul_le_mul hx hw
          _ = B := mul_one B
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega⟩
  have hcard : (Finset.univ : Finset (Fin R → Fin (N * B + 1))).card <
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

/-- **Target 4b (`unconditional_qband_clustered_seed_bound`):**
100% unconditional general-`q` clustered seed lower bound (zero `(ND_q)`, zero non-constructive
`Q_0`, works for all `q ≥ 2`, `1 ≤ d < q`, `1 ≤ m < K`, `IsQBandGapWord K d q ε`):
for any `(P, Q, B)` satisfying the elementary Pigeonhole and clustered dominance inequalities,
there exist `s < m` and a nonzero `k ∈ ker(W_{P a + s, Q a})` supported on `(m - s)`-clusters at
`{q_b * a + qBandLo K d q j}` with `‖k‖_∞ ≤ B`, `Z_0(k) ≠ 0`, `2^{P a + s} ∣ Z_0(k)`, and
`(2 : ℝ) ^ (P * a) ≤ (Q * q * m : ℝ) * B * (y 0 + 1) * (3 / 2 : ℝ) ^ (Q * a)`. -/
theorem unconditional_qband_clustered_seed_bound (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (K d q P Q m B : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hm1 : 1 ≤ m) (hmK : m < K)
    (hqb : IsQBandGapWord K d q ε)
    (hpig : (Q * q * m * B + 1) ^ (q * (m + 2 * min d (q - d)) * P) < (B + 1) ^ (Q * q * m))
    (hB_dom : (B : ℝ) ≤ ((3 / 2 : ℝ) ^ K - 1) / ((2 : ℝ) ^ (m + 1) * ((3 / 2 : ℝ) ^ m - 1)))
    (hPa_dom : (2 : ℝ) ^ m * ((Q * q : ℕ) : ℝ) * (m : ℝ) * (B : ℝ) <
      (3 / 2 : ℝ) ^ (P * (q * K + d))) :
    ∃ s < m, ∃ k : Fin (Q * (q * K + d)) → ℤ,
      k ≠ 0 ∧
      (∀ j < P * (q * K + d) + s, ∑ i : Fin (Q * (q * K + d)), k i * (ε (i.val + j) : ℤ) = 0) ∧
      (∀ i : Fin (Q * (q * K + d)), |k i| ≤ (B : ℤ)) ∧
      (∑ i : Fin (Q * (q * K + d)), k i * (y i.val : ℤ)) ≠ 0 ∧
      (2 : ℤ) ^ (P * (q * K + d) + s) ∣ (∑ i : Fin (Q * (q * K + d)), k i * (y i.val : ℤ)) ∧
      (2 : ℝ) ^ (P * (q * K + d)) ≤
        ((Q * q * m : ℕ) : ℝ) * (B : ℝ) * ((y 0 : ℝ) + 1) *
          (3 / 2 : ℝ) ^ (Q * (q * K + d)) := by
  set a : ℕ := q * K + d
  set D : ℕ := min d (q - d)
  -- Cluster anchors `t c = (c / q) * a + qBandLo K d q (c % q)` for `c : Fin (Q * q)`.
  let t : Fin (Q * q) → ℕ := fun c => (c.val / q) * a + qBandLo K d q (c.val % q)
  have hspace : ∀ c₁ c₂ : Fin (Q * q), c₁ < c₂ → t c₁ + K ≤ t c₂ := by
    intro c₁ c₂ hlt
    have hstep : ∀ (c : Fin (Q * q)) (hc1 : c.val + 1 < Q * q),
        t c + K ≤ t ⟨c.val + 1, hc1⟩ := by
      intro c hc1
      dsimp only [t]
      by_cases hmod : c.val % q + 1 < q
      · have hq_eq : c.val + 1 = q * (c.val / q) + (c.val % q + 1) := by
          have := Nat.div_add_mod c.val q
          omega
        have hdiv : (c.val + 1) / q = c.val / q := by
          rw [hq_eq, Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt hmod, add_zero]
        have hrem : (c.val + 1) % q = c.val % q + 1 := by
          rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
        rw [hdiv, hrem]
        dsimp only [qBandLo]
        have hmul : (c.val % q + 1) * K = (c.val % q) * K + K := by ring
        omega
      · have hrem_eq : c.val % q = q - 1 := by
          have := Nat.mod_lt c.val (by omega : 0 < q)
          omega
        have hc_eq : c.val + 1 = q * (c.val / q + 1) := by
          rw [mul_add, mul_one]
          have := Nat.div_add_mod c.val q
          omega
        have hdiv : (c.val + 1) / q = c.val / q + 1 := by
          rw [hc_eq, Nat.mul_div_right _ (by omega : 0 < q)]
        have hrem : (c.val + 1) % q = 0 := by
          rw [hc_eq, Nat.mul_mod_right]
        rw [hdiv, hrem, hrem_eq]
        dsimp only [qBandLo, a]
        have hmul1 : (c.val / q + 1) * (q * K + d) = (c.val / q) * (q * K + d) + (q * K + d) := by
          ring
        have hmul2 : (q - 1) * K + K = q * K := by
          calc (q - 1) * K + K = (q - 1 + 1) * K := by ring
            _ = q * K := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
        omega
    -- Iterate `hstep` from `c₁` to `c₂`.
    obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_lt hlt
    induction δ generalizing c₂ with
    | zero =>
      have heq : c₂ = ⟨c₁.val + 1, by omega⟩ := Fin.ext (by omega)
      rw [heq]
      exact hstep c₁ (by omega)
    | succ δ' ih =>
      let c_prev : Fin (Q * q) := ⟨c₁.val + δ' + 1, by omega⟩
      have hlt_prev : c₁ < c_prev := by show c₁.val < c₁.val + δ' + 1; omega
      have h1 : t c₁ + K ≤ t c_prev := ih c_prev hlt_prev (by simp only [c_prev])
      have h2 : t c_prev + K ≤ t c₂ := by
        have heq : c₂ = ⟨c_prev.val + 1, by dsimp [c_prev]; omega⟩ := Fin.ext (by dsimp [c_prev]; omega)
        rw [heq]
        exact hstep c_prev (by dsimp [c_prev]; omega)
      omega
  have hfit : ∀ c : Fin (Q * q), t c + m ≤ Q * a := by
    intro c
    dsimp only [t, qBandLo, a]
    have hc_lt : c.val < q * Q := calc
      c.val < Q * q := c.isLt
      _ = q * Q := mul_comm Q q
    have hdiv_lt : c.val / q < Q := Nat.div_lt_of_lt_mul hc_lt
    have hrem_lt : c.val % q < q := Nat.mod_lt c.val (by omega)
    have hblock : (c.val / q + 1) * (q * K + d) ≤ Q * (q * K + d) :=
      Nat.mul_le_mul_right _ hdiv_lt
    have hmul_b : (c.val / q + 1) * (q * K + d) = (c.val / q) * (q * K + d) + (q * K + d) := by
      ring
    have hmul_r : (c.val % q + 1) * K ≤ q * K := Nat.mul_le_mul_right K hrem_lt
    have hmul_r' : (c.val % q + 1) * K = (c.val % q) * K + K := by ring
    omega
  -- Apply Target 3 to bound the number of nonzero rows of `W_{P a, Q a}` on the clustered support.
  let S_nz := Finset.univ.filter (fun r : Fin (P * a) =>
    ∃ (q_b : Fin Q) (j : Fin q) (s : Fin m),
      ε (q_b.val * a + qBandLo K d q j.val + s.val + r.val) ≠ 0)
  have hR_le : S_nz.card ≤ q * (m + 2 * D) * P :=
    qband_clustered_row_count_bound K d q P Q m hq hd_lo hd_hi hm1 hmK ε hqb
  -- Enumerate nonzero rows via `eR : Fin S_nz.card ≃ S_nz` and variables via `eN : Fin (Q * q * m) ≃ Fin (Q * q) × Fin m`.
  let eR : Fin S_nz.card ≃ S_nz := (Fintype.equivFinOfCardEq (Fintype.card_coe S_nz)).symm
  let eN : Fin (Q * q * m) ≃ Fin (Q * q) × Fin m :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])).symm
  let W_sub : Fin S_nz.card → Fin (Q * q * m) → ℕ := fun r_idx n_idx =>
    let p := eN n_idx
    ε (t p.1 + p.2.val + (eR r_idx).val.val)
  have hpig_sub : (Q * q * m * B + 1) ^ S_nz.card < (B + 1) ^ (Q * q * m) := by
    refine lt_of_le_of_lt ?_ hpig
    exact Nat.pow_le_pow_right (Nat.succ_pos _) hR_le
  obtain ⟨u, hu_ne, hu_B, hu_ker⟩ :=
    pigeonhole_short_kernel_vector W_sub (fun r_idx n_idx => heps _) hpig_sub
  -- Embed `u : Fin (Q * q * m) → ℤ` into `v : Fin (Q * a) → ℤ` supported on `⋃_c [t c, t c + m)`.
  let v : Fin (Q * a) → ℤ := fun i =>
    if h : ∃ c : Fin (Q * q), t c ≤ i.val ∧ i.val < t c + m then
      u (eN.symm (Classical.choose h, ⟨i.val - t (Classical.choose h), by
        have hc := Classical.choose_spec h; omega⟩))
    else 0
  have hv_at : ∀ (c : Fin (Q * q)) (r : Fin m),
      v ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩ =
        u (eN.symm (c, r)) := by
    intro c r
    have hex : ∃ c' : Fin (Q * q), t c' ≤ t c + r.val ∧ t c + r.val < t c' + m :=
      ⟨c, Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩
    dsimp only [v]
    simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have hc_eq : Classical.choose hex = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hspace (Classical.choose hex) c hlt; omega
      · have := hspace c (Classical.choose hex) hgt; have := r.isLt; omega
    have hcongr : ∀ (c' : Fin (Q * q)) (h' : t c + r.val - t c' < m),
        c' = c → u (eN.symm (c', ⟨t c + r.val - t c', h'⟩)) = u (eN.symm (c, r)) := by
      rintro c' h' rfl
      congr 2
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    exact hcongr _ _ hc_eq
  have hv_supp : SupportedOnClusters t m v := by
    intro i hi
    have hnot : ¬ (∃ c : Fin (Q * q), t c ≤ i.val ∧ i.val < t c + m) := by
      rintro ⟨c, hlo, hhi⟩; exact hi c ⟨hlo, hhi⟩
    dsimp only [v]
    simp only [hnot, ↓reduceDIte]
  have hv_B : ∀ i : Fin (Q * a), |v i| ≤ (B : ℤ) := by
    intro i
    dsimp only [v]
    split_ifs with h
    · exact hu_B _
    · simp
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hu_ne
    ext n_idx
    let p := eN n_idx
    have h1 := hv_at p.1 p.2
    rw [hv0] at h1
    have h2 : eN.symm p = n_idx := eN.symm_apply_apply n_idx
    rw [h2] at h1
    exact h1.symm
  have hv_ker : ∀ j < P * a, ∑ i : Fin (Q * a), v i * (ε (i.val + j) : ℤ) = 0 := by
    intro j hj
    rw [sum_over_clusters_clean t hmK hspace hfit
      (fun i => v i * (ε (i.val + j) : ℤ))
      (fun i hi => by rw [hv_supp i hi]; simp)]
    by_cases hj_mem : (⟨j, hj⟩ : Fin (P * a)) ∈ S_nz
    · let r_idx : Fin S_nz.card := eR.symm ⟨⟨j, hj⟩, hj_mem⟩
      have hr_eq : (eR r_idx).val.val = j := by
        have : eR r_idx = ⟨⟨j, hj⟩, hj_mem⟩ := eR.apply_symm_apply _
        rw [this]
      have hker_r := hu_ker r_idx
      rw [← hker_r]
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_equiv eN (fun _ => by simp) (fun n_idx _ => ?_)
      have h1 := hv_at (eN n_idx).1 (eN n_idx).2
      rw [eN.symm_apply_apply] at h1
      dsimp only [W_sub]
      rw [h1, hr_eq]
    · -- Row `j` is identically zero on the clustered support!
      refine Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun r _ => ?_))
      have hzero : ε (t c + r.val + j) = 0 := by
        by_contra hne
        apply hj_mem
        rw [Finset.mem_filter]
        have hc_lt : c.val < q * Q := calc
          c.val < Q * q := c.isLt
          _ = q * Q := mul_comm Q q
        refine ⟨Finset.mem_univ _, ⟨c.val / q, Nat.div_lt_of_lt_mul hc_lt⟩,
          ⟨c.val % q, Nat.mod_lt c.val (by omega)⟩, r, ?_⟩
        exact hne
      simp [hzero]
  -- Apply Target 2 (`clustered_base_three_halves_K_dominance_descent`).
  obtain ⟨s, hs, k, hk_ne, hk_supp, hk_ker, hk_B, hk_Z0, hk_dvd⟩ :=
    clustered_base_three_halves_K_dominance_descent y ε heps hrec hy0 K P Q a (Q * q) m B
      hm1 hmK t hspace hfit v hv_ne hv_supp hv_ker hv_B hB_dom hPa_dom
  refine ⟨s, hs, k, hk_ne, hk_ker, hk_B, hk_Z0, hk_dvd, ?_⟩
  -- Deduce the explicit seed lower bound `2^{P a} ≤ (Q * q * m) * B * (y_0 + 1) * (3/2)^{Q a}`.
  have h2_le_Z0 : (2 : ℝ) ^ (P * a) ≤ |∑ i : Fin (Q * a), (k i : ℝ) * (y i.val : ℝ)| := by
    have hZ_int : (2 : ℤ) ^ (P * a + s) ≤ |∑ i : Fin (Q * a), k i * (y i.val : ℤ)| :=
      int_le_abs_of_dvd hk_Z0 hk_dvd
    have hpow : (2 : ℤ) ^ (P * a) ≤ (2 : ℤ) ^ (P * a + s) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
    have hZ_real : (2 : ℝ) ^ (P * a) ≤
        |((∑ i : Fin (Q * a), k i * (y i.val : ℤ) : ℤ) : ℝ)| := by
      exact_mod_cast le_trans hpow hZ_int
    have hcast : ((∑ i : Fin (Q * a), k i * (y i.val : ℤ) : ℤ) : ℝ) =
        ∑ i : Fin (Q * a), (k i : ℝ) * (y i.val : ℝ) := by push_cast; rfl
    rwa [hcast] at hZ_real
  have hy_ub := orbit_upper_bound y ε heps hrec hy0
  have hZ0_ub : |∑ i : Fin (Q * a), (k i : ℝ) * (y i.val : ℝ)| ≤
      ((Q * q * m : ℕ) : ℝ) * (B : ℝ) * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (Q * a) := by
    have hk_supp_m : SupportedOnClusters t m k := by
      intro i hi
      refine hk_supp i (fun c hc => hi c ⟨hc.1, lt_of_lt_of_le hc.2 (by omega)⟩)
    rw [sum_over_clusters_clean t hmK hspace hfit
      (fun i => (k i : ℝ) * (y i.val : ℝ))
      (fun i hi => by rw [hk_supp_m i hi]; simp)]
    calc |∑ c : Fin (Q * q), ∑ r : Fin m,
            (k ⟨t c + r.val, _⟩ : ℝ) * (y (t c + r.val) : ℝ)|
        ≤ ∑ c : Fin (Q * q), |∑ r : Fin m,
            (k ⟨t c + r.val, _⟩ : ℝ) * (y (t c + r.val) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : Fin (Q * q), ∑ r : Fin m,
            |(k ⟨t c + r.val, _⟩ : ℝ) * (y (t c + r.val) : ℝ)| :=
          Finset.sum_le_sum (fun c _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _c : Fin (Q * q), ∑ _r : Fin m,
            (B : ℝ) * (((3 / 2 : ℝ) ^ (Q * a)) * ((y 0 : ℝ) + 1)) := by
          refine Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun r _ => ?_))
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (y (t c + r.val) : ℝ))]
          let idx_cr : Fin (Q * a) :=
            ⟨t c + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (t c)) (hfit c)⟩
          have hBk : |(k idx_cr : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hk_B idx_cr
          have hy_le : (y (t c + r.val) : ℝ) ≤ (3 / 2 : ℝ) ^ (Q * a) * ((y 0 : ℝ) + 1) := by
            refine le_trans (hy_ub (t c + r.val)) ?_
            have hlt : t c + r.val ≤ Q * a :=
              le_trans (Nat.add_le_add_left (le_of_lt r.isLt) _) (hfit c)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt) (by positivity)
          exact mul_le_mul hBk hy_le (Nat.cast_nonneg _) (by positivity)
      _ = ((Q * q * m : ℕ) : ℝ) * (B : ℝ) * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (Q * a) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul]
          ring
  exact le_trans h2_le_Z0 hZ0_ub

/-- **Target 4c (`unconditional_qband_clustered_seed_bound_nonvacuous`):**
Explicit non-vacuity and effective exponential seed lower bound for all `q ≥ 2`, `1 ≤ d < q`,
`P₀ ≥ 1`: setting `P = 3 * P₀`, `Q = 5 * P₀`, `m = 6 * D`, and `B = (30 * q * D * P₀) ^ 4`
(where `D = min d (q - d)`), all three hypotheses `(hpig, hB_dom, hPa_dom)` of
`unconditional_qband_clustered_seed_bound` hold simultaneously whenever `6 * D < K` and
`2 ^ (6 * D + 1) * (3 / 2) ^ (6 * D) * (30 * q * D * P₀) ^ 4 + 1 ≤ (3 / 2) ^ K`, yielding
`(256 / 243 : ℝ) ^ (P₀ * (q * K + d)) ≤ (30 * q * D * P₀) ^ 5 * (y 0 + 1)`. -/
theorem unconditional_qband_clustered_seed_bound_nonvacuous (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (K d q P₀ : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q) (hP₀ : 1 ≤ P₀)
    (hqb : IsQBandGapWord K d q ε)
    (hK_gt : 6 * min d (q - d) < K)
    (hK_dom : (2 : ℝ) ^ (6 * min d (q - d) + 1) * (3 / 2 : ℝ) ^ (6 * min d (q - d)) *
      ((30 * q * min d (q - d) * P₀ : ℕ) : ℝ) ^ 4 + 1 ≤ (3 / 2 : ℝ) ^ K) :
    (256 / 243 : ℝ) ^ (P₀ * (q * K + d)) ≤
      ((30 * q * min d (q - d) * P₀ : ℕ) : ℝ) ^ 5 * ((y 0 : ℝ) + 1) := by
  set D : ℕ := min d (q - d)
  have hD_pos : 1 ≤ D := Nat.le_min.mpr ⟨hd_lo, by omega⟩
  set P : ℕ := 3 * P₀
  set Q : ℕ := 5 * P₀
  set m : ℕ := 6 * D
  set N : ℕ := 30 * q * D * P₀
  set B : ℕ := N ^ 4
  have hN_pos : 1 ≤ N := by
    have h1 : 1 ≤ 30 * q := by omega
    have h2 : 1 ≤ 30 * q * D := Nat.mul_le_mul h1 hD_pos
    exact Nat.mul_le_mul h2 hP₀
  have hN_eq : Q * q * m = N := by dsimp only [Q, m, N]; ring
  have hR_eq : q * (m + 2 * D) * P = 4 * (6 * q * D * P₀) := by dsimp only [m, P]; ring
  have hN_fac : N = 5 * (6 * q * D * P₀) := by dsimp only [N]; ring
  have hM_pos : 0 < 6 * q * D * P₀ := by
    have h1 : 0 < 6 * q := by omega
    have h2 : 0 < 6 * q * D := Nat.mul_pos h1 (by omega)
    exact Nat.mul_pos h2 (by omega)
  -- 1. Verify `hpig`: `(N * B + 1)^R < (B + 1)^N`.
  have hpig : (Q * q * m * B + 1) ^ (q * (m + 2 * D) * P) < (B + 1) ^ (Q * q * m) := by
    have hstep : (N * B + 1) ^ 4 < (B + 1) ^ 5 := by
      have h1 : N * B + 1 ≤ N * (B + 1) := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_left hN_pos (N * B)
      have h2 : (N * B + 1) ^ 4 ≤ N ^ 4 * (B + 1) ^ 4 := by
        calc (N * B + 1) ^ 4 ≤ (N * (B + 1)) ^ 4 := Nat.pow_le_pow_left h1 4
          _ = N ^ 4 * (B + 1) ^ 4 := mul_pow N (B + 1) 4
      have h3 : B * (B + 1) ^ 4 < (B + 1) * (B + 1) ^ 4 :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self B) (Nat.pow_pos (Nat.succ_pos B))
      have h4 : (B + 1) * (B + 1) ^ 4 = (B + 1) ^ 5 := by ring
      exact lt_of_le_of_lt h2 (h4 ▸ h3)
    calc (Q * q * m * B + 1) ^ (q * (m + 2 * D) * P)
        = (N * B + 1) ^ (4 * (6 * q * D * P₀)) := by rw [hN_eq, hR_eq]
      _ = ((N * B + 1) ^ 4) ^ (6 * q * D * P₀) := pow_mul _ _ _
      _ < ((B + 1) ^ 5) ^ (6 * q * D * P₀) := Nat.pow_lt_pow_left hstep (Nat.ne_of_gt hM_pos)
      _ = (B + 1) ^ (5 * (6 * q * D * P₀)) := (pow_mul _ _ _).symm
      _ = (B + 1) ^ (Q * q * m) := by rw [← hN_fac, ← hN_eq]
  -- 2. Verify `hB_dom`.
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hB_dom : (B : ℝ) ≤ ((3 / 2 : ℝ) ^ K - 1) / ((2 : ℝ) ^ (m + 1) * ((3 / 2 : ℝ) ^ m - 1)) := by
    have hm_gt : (1 : ℝ) < (3 / 2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
    have hdenom_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) * ((3 / 2 : ℝ) ^ m - 1) := by
      have : (0 : ℝ) < (3 / 2 : ℝ) ^ m - 1 := by linarith
      positivity
    rw [le_div_iff₀ hdenom_pos]
    have hB_cast : (B : ℝ) = (N : ℝ) ^ 4 := by dsimp only [B]; push_cast; rfl
    rw [hB_cast]
    have hle1 : (N : ℝ) ^ 4 * ((2 : ℝ) ^ (m + 1) * ((3 / 2 : ℝ) ^ m - 1)) ≤
        (2 : ℝ) ^ (m + 1) * (3 / 2 : ℝ) ^ m * (N : ℝ) ^ 4 := by
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) * (N : ℝ) ^ 4 := by positivity
      nlinarith
    linarith [hK_dom]
  -- 3. Verify `hPa_dom`.
  have hPa_dom : (2 : ℝ) ^ m * ((Q * q : ℕ) : ℝ) * (m : ℝ) * (B : ℝ) <
      (3 / 2 : ℝ) ^ (P * (q * K + d)) := by
    have hB_cast : (B : ℝ) = (N : ℝ) ^ 4 := by dsimp only [B]; push_cast; rfl
    have hQm_cast : ((Q * q : ℕ) : ℝ) * (m : ℝ) = (N : ℝ) := by
      have : (Q * q) * m = N := hN_eq
      exact_mod_cast this
    have h1 : (2 : ℝ) ^ m * ((Q * q : ℕ) : ℝ) * (m : ℝ) * (B : ℝ) =
        (2 : ℝ) ^ m * (N : ℝ) ^ 4 * (N : ℝ) := by
      rw [hB_cast, mul_assoc ((2 : ℝ) ^ m), hQm_cast]
      ring
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    have h32m_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h2_le_K : (2 : ℝ) ^ m * (N : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ K := by
      have h2succ : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ m * (N : ℝ) ^ 4 := by positivity
      have hmul : (2 : ℝ) ^ m * (N : ℝ) ^ 4 ≤
          (2 : ℝ) ^ (m + 1) * (3 / 2 : ℝ) ^ m * (N : ℝ) ^ 4 := by
        rw [h2succ]
        have hstep : (2 : ℝ) ^ m * (N : ℝ) ^ 4 * 1 ≤ (2 : ℝ) ^ m * (N : ℝ) ^ 4 * (2 * (3 / 2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
        linarith
      linarith [hK_dom]
    have hN_le_K : (N : ℝ) ≤ (3 / 2 : ℝ) ^ K := by
      have hN_le_N4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
        calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN_ge1 (by omega)
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      nlinarith [h2_le_K]
    have hprod_le : (2 : ℝ) ^ m * (N : ℝ) ^ 4 * (N : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * K) := by
      have hsq : (3 / 2 : ℝ) ^ (2 * K) = (3 / 2 : ℝ) ^ K * (3 / 2 : ℝ) ^ K := by
        rw [← pow_add]; congr 1; omega
      rw [hsq]
      exact mul_le_mul h2_le_K hN_le_K (by positivity) (by positivity)
    have hexp_lt : 2 * K < P * (q * K + d) := by
      have h1' : 2 * K + 1 ≤ q * K + d := by
        have := Nat.mul_le_mul_right K hq
        omega
      have h2' : 3 * (2 * K + 1) ≤ P * (q * K + d) := by
        dsimp only [P]
        have hP3 : 3 ≤ 3 * P₀ := by omega
        exact Nat.mul_le_mul hP3 h1'
      omega
    have hpow_lt : (3 / 2 : ℝ) ^ (2 * K) < (3 / 2 : ℝ) ^ (P * (q * K + d)) :=
      pow_lt_pow_right₀ (by norm_num) hexp_lt
    rw [h1]
    exact lt_of_le_of_lt hprod_le hpow_lt
  -- 4. Apply `unconditional_qband_clustered_seed_bound` and simplify `(2^3 / (3/2)^5) = 256 / 243`.
  obtain ⟨_, _, _, _, _, _, _, _, hseed⟩ :=
    unconditional_qband_clustered_seed_bound y ε heps hrec hy0 K d q P Q m B
      hq hd_lo hd_hi hm1 hK_gt hqb hpig hB_dom hPa_dom
  set a : ℕ := q * K + d
  have hNB : ((Q * q * m : ℕ) : ℝ) * (B : ℝ) = (N : ℝ) ^ 5 := by
    rw [hN_eq]
    dsimp only [B]
    push_cast
    ring
  rw [hNB] at hseed
  have hpow_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ (Q * a) := by positivity
  have hratio : (2 : ℝ) ^ (P * a) / (3 / 2 : ℝ) ^ (Q * a) = (256 / 243 : ℝ) ^ (P₀ * a) := by
    have hP_pow : (2 : ℝ) ^ (P * a) = ((2 : ℝ) ^ 3) ^ (P₀ * a) := by
      rw [← pow_mul]; congr 1; dsimp only [P]; ring
    have hQ_pow : (3 / 2 : ℝ) ^ (Q * a) = ((3 / 2 : ℝ) ^ 5) ^ (P₀ * a) := by
      rw [← pow_mul]; congr 1; dsimp only [Q]; ring
    rw [hP_pow, hQ_pow, ← div_pow]
    congr 1
    norm_num
  rw [← hratio, div_le_iff₀ hpow_pos]
  linarith

/-! ## Section 5: Axiom Audit -/

#print axioms hankel_kernel_divisibility
#print axioms mahler_tail_exists
#print axioms div_two_X_sub_three_linf_contraction
#print axioms base_three_halves_a_dominance_seed_bound
#print axioms base_three_halves_a_dominance_K2_a5
#print axioms base_three_halves_a_dominance_K3_a7
#print axioms base_three_halves_a_dominance_K2_a5_y0_ge_55
#print axioms base_three_halves_a_dominance_K3_a7_y0_ge_1648M
#print axioms clustered_base_three_halves_K_dominance_descent
#print axioms qband_clustered_row_count_bound
#print axioms pigeonhole_short_kernel_vector
#print axioms unconditional_qband_clustered_seed_bound
#print axioms unconditional_qband_clustered_seed_bound_nonvacuous

end ClusteredDominanceSeedBounds
