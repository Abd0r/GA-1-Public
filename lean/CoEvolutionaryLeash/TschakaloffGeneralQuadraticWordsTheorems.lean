import Mathlib

/-!
# GA-1 General-Argument Golden-Ratio Tschakaloff Padé & Eventually-Quadratic `{g₁, g₂}` Gap-Word Exclusion (Module #60)

100% elementary, zero-`sorry`, zero-Subspace-Theorem, zero-real-logarithms Lean 4 proof extending
Module #59's `(3k, 5k)` Golden-Ratio Tschakaloff Padé to general arguments `z = σ * (2 / 3) ^ L`
(`M ≥ 1, L ≥ 1, σ ∈ {-1, 1}`) and proving **100% unconditional exclusion of EVERY
eventually-quadratic alternating `{g₁, g₂}` (`g₁ ≠ g₂`) gap word** from ALL `ℤ_{(2)}`-rational
orbits and ALL positive `3/2`-orbits:

1. **Section 1 — General-Argument `(3k, 5k)` Golden-Ratio Padé (`M ≥ 1, L ≥ 1, σ ∈ {-1, 1}`):**
   - Division-free `qBinom` with `qBinom_thm`, `qBinom_denom_bound`, and `qBinom_real_upper_bound`.
   - `tschakaloffGenPartialSum`, `padeGenP`, `padeGenQ`, `padeGenTailCrossTerms`, and
     `tschakaloff_gen_pade_vanishing_and_remainder`.
   - Exact exponents:
     - `S_exp M L N = M * (N * (N - 1) / 2) + L * N`
     - `D_exp M L k = M * (17 * k ^ 2 - k) + 5 * L * k`
     - `V_exp M L k = M * ((55 * k ^ 2 + 5 * k) / 2) + L * (8 * k + 1)`
   - Zero-log inequalities `2 * 3 ^ 34 ≤ 2 ^ 55` and `3 ^ 10 ≤ 2 ^ 16`.
   - `tschakaloff_gen_pade_det_ne_zero`: Determinant non-vanishing for consecutive approximants.
   - `tschakaloff_general_z_2adic_irrational`: Tail-robust 2-adic irrationality of
     `T_q(σ * (2 / 3) ^ L)` for all `M ≥ 1, L ≥ 1, σ ∈ {-1, 1}, N₀ : ℕ`.
   - `tschakaloff_general_z_effective_height_bound`: Effective finite-scale height lower bound.

2. **Section 2 — General Eventually-Quadratic `{g₁, g₂}` Gap-Word Exclusion:**
   - `general_two_gap_telescoping_identity`: Exact finite rational telescoping identity for any
     alternating `{g₁, g₂}` (`1 ≤ g₁, 1 ≤ g₂, g₁ ≠ g₂`) gap word.
   - `eventually_quadratic_gap_word_no_rational_orbit`: Unconditional exclusion of EVERY
     eventually-quadratic alternating `{g₁, g₂}` gap word with
     `(T (x k) : ℤ) = (M : ℤ) * (k * (k + 1) / 2 : ℕ) + c * k + d` (`k ≥ k₀`, arbitrary finite
     prefix `k < k₀`) from ALL `ℤ_{(2)}`-rational orbits (`Odd q`).
   - `eventually_quadratic_gap_word_no_positive_orbit`: Immediate corollary (`q = 1`).

3. **Section 3 — Concrete Parametrized Corollaries (Minimal Half-Rate `{K, K + 1}` Family):**
   - Concrete `{K, K + 1}` gap word `halfRateBalancedT a K`, `halfRateBalancedEps a K` realizing
     `M = a * (K * (K + 1) / 2)` for every `a ≥ 1, K ≥ 1` (strictly doubling the run-transition
     density of Module #59's `V_sqrt_balanced` at `a = 1`).
   - `half_rate_balanced_quadratic_no_rational_orbit` & `_no_positive_orbit`.
-/

namespace TschakaloffGeneralQuadraticWords

open scoped BigOperators

/-! ## Section 1: General-Argument `(3k, 5k)` Golden-Ratio Padé (`M ≥ 1, L ≥ 1, σ ∈ {-1, 1}`) -/

/-- Division-free `q`-binomial coefficient defined recursively by the `q`-Pascal identity. -/
def qBinom (q : ℚ) : ℕ → ℕ → ℚ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => q ^ (j + 1) * qBinom q n (j + 1) + qBinom q n j

lemma qBinom_nonneg {q : ℚ} (hq : 0 ≤ q) : ∀ n j, 0 ≤ qBinom q n j := by
  intro n
  induction n with
  | zero =>
    intro j
    cases j <;> simp [qBinom]
  | succ n ih =>
    intro j
    cases j with
    | zero => simp [qBinom]
    | succ j =>
      simp only [qBinom]
      exact add_nonneg (mul_nonneg (pow_nonneg hq _) (ih (j + 1))) (ih j)

lemma qBinom_eq_zero_of_gt (q : ℚ) : ∀ {n j : ℕ}, n < j → qBinom q n j = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ j => rfl
  | succ n ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      simp only [qBinom]
      rw [ih (by omega), ih (by omega)]
      ring

/-- `q`-Binomial theorem:
`∏_{i=0}^{n-1} (1 + X * q^i) = ∑_{j=0}^n q^(j*(j-1)/2) * qBinom q n j * X^j`. -/
theorem qBinom_thm (q X : ℚ) :
    ∀ n : ℕ, ∏ i ∈ Finset.range n, (1 + X * q ^ i) =
      ∑ j ∈ Finset.range (n + 1), q ^ (j * (j - 1) / 2) * qBinom q n j * X ^ j := by
  intro n
  induction n generalizing X with
  | zero =>
    simp [qBinom]
  | succ n ih =>
    have hprod : ∏ i ∈ Finset.range (n + 1), (1 + X * q ^ i) =
        (1 + X) * ∏ i ∈ Finset.range n, (1 + (X * q) * q ^ i) := by
      rw [Finset.prod_range_succ']
      simp only [pow_zero, mul_one, mul_comm (∏ _ ∈ _, _)]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro i _
      rw [pow_succ']
      ring
    rw [hprod, ih (X * q)]
    have h1 : (1 + X) * ∑ j ∈ Finset.range (n + 1),
        q ^ (j * (j - 1) / 2) * qBinom q n j * (X * q) ^ j =
        (∑ j ∈ Finset.range (n + 1),
          q ^ (j * (j - 1) / 2 + j) * qBinom q n j * X ^ j) +
        (∑ j ∈ Finset.range (n + 1),
          q ^ (j * (j - 1) / 2 + j) * qBinom q n j * X ^ (j + 1)) := by
      rw [add_mul, one_mul, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro j _
        rw [mul_pow, pow_add]
        ring
      · refine Finset.sum_congr rfl ?_
        intro j _
        rw [mul_pow, pow_add, pow_succ]
        ring
    rw [h1]
    have hfirst : ∑ j ∈ Finset.range (n + 1),
        q ^ (j * (j - 1) / 2 + j) * qBinom q n j * X ^ j =
        1 + ∑ j ∈ Finset.range n,
          q ^ ((j + 1) * j / 2 + (j + 1)) * qBinom q n (j + 1) * X ^ (j + 1) := by
      rw [Finset.sum_range_succ']
      simp [qBinom, add_comm]
    have hsecond : ∑ j ∈ Finset.range (n + 1),
        q ^ (j * (j - 1) / 2 + j) * qBinom q n j * X ^ (j + 1) =
        (∑ j ∈ Finset.range n,
          q ^ ((j + 1) * j / 2) * qBinom q n j * X ^ (j + 1)) +
        q ^ ((n + 1) * n / 2) * qBinom q n n * X ^ (n + 1) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro j _
        have hexp : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
          cases j with
          | zero => simp
          | succ r =>
            have heven : 2 ∣ (r + 1) * r := by
              rw [mul_comm]
              exact (Nat.even_mul_succ_self r).two_dvd
            obtain ⟨t, ht⟩ := heven
            have h2 : (r + 2) * (r + 1) = 2 * (t + (r + 1)) := by nlinarith
            simp only [Nat.add_sub_cancel]
            rw [ht, h2]
            omega
        rw [hexp]
      · have hexp : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
          cases n with
          | zero => simp
          | succ r =>
            have heven : 2 ∣ (r + 1) * r := by
              rw [mul_comm]
              exact (Nat.even_mul_succ_self r).two_dvd
            obtain ⟨t, ht⟩ := heven
            have h2 : (r + 2) * (r + 1) = 2 * (t + (r + 1)) := by nlinarith
            simp only [Nat.add_sub_cancel]
            rw [ht, h2]
            omega
        rw [hexp]
    rw [hfirst, hsecond]
    have hrhs : ∑ j ∈ Finset.range (n + 2),
        q ^ (j * (j - 1) / 2) * qBinom q (n + 1) j * X ^ j =
        1 + (∑ j ∈ Finset.range n,
          q ^ ((j + 1) * j / 2) * qBinom q (n + 1) (j + 1) * X ^ (j + 1)) +
        q ^ ((n + 1) * n / 2) * qBinom q (n + 1) (n + 1) * X ^ (n + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp [qBinom]
      ring
    rw [hrhs]
    have htop : qBinom q (n + 1) (n + 1) = qBinom q n n := by
      simp only [qBinom, qBinom_eq_zero_of_gt q (Nat.lt_succ_self n), mul_zero, zero_add]
    rw [htop]
    have hmid :
        (∑ j ∈ Finset.range n,
          q ^ ((j + 1) * j / 2 + (j + 1)) * qBinom q n (j + 1) * X ^ (j + 1)) +
        (∑ j ∈ Finset.range n,
          q ^ ((j + 1) * j / 2) * qBinom q n j * X ^ (j + 1)) =
        ∑ j ∈ Finset.range n,
          q ^ ((j + 1) * j / 2) * qBinom q (n + 1) (j + 1) * X ^ (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [qBinom, pow_add]
      ring
    linear_combination hmid

/-- Exact `3`-power denominator bound for `qBinom ((2 / 3) ^ M) n j`:
`3 ^ (M * (j * (n - j))) * qBinom ((2 / 3) ^ M) n j` is a nonnegative integer. -/
theorem qBinom_denom_bound (M : ℕ) :
    ∀ n j : ℕ, ∃ c : ℤ, 0 ≤ c ∧
      (c : ℚ) = (3 : ℚ) ^ (M * (j * (n - j))) * qBinom ((2 / 3 : ℚ) ^ M) n j := by
  intro n
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => exact ⟨1, by omega, by simp [qBinom]⟩
    | succ j => exact ⟨0, le_rfl, by simp [qBinom]⟩
  | succ n ih =>
    intro j
    cases j with
    | zero => exact ⟨1, by omega, by simp [qBinom]⟩
    | succ j =>
      by_cases hgt : n < j
      · refine ⟨0, le_rfl, ?_⟩
        rw [qBinom_eq_zero_of_gt _ (by omega)]
        simp
      · push Not at hgt
        obtain ⟨c₂, hc₂_nn, hc₂⟩ := ih j
        by_cases heq : j = n
        · subst heq
          refine ⟨c₂, hc₂_nn, ?_⟩
          simp only [qBinom, qBinom_eq_zero_of_gt _ (Nat.lt_succ_self j), mul_zero, zero_add]
          simpa using hc₂
        · have hlt : j + 1 ≤ n := by omega
          obtain ⟨c₁, hc₁_nn, hc₁⟩ := ih (j + 1)
          refine ⟨(2 : ℤ) ^ (M * (j + 1)) * c₁ + (3 : ℤ) ^ (M * (n - j)) * c₂, ?_, ?_⟩
          · exact add_nonneg (mul_nonneg (pow_nonneg (by omega) _) hc₁_nn)
              (mul_nonneg (pow_nonneg (by omega) _) hc₂_nn)
          · push_cast
            rw [hc₁, hc₂]
            simp only [qBinom]
            have hexp1 : M * ((j + 1) * (n - j)) =
                M * (j + 1) + M * ((j + 1) * (n - (j + 1))) := by
              have h1 : (j + 1) * (n - j) = (j + 1) + (j + 1) * (n - (j + 1)) := by
                have : n - j = 1 + (n - (j + 1)) := by omega
                rw [this, mul_add, mul_one]
              rw [h1, mul_add]
            have hexp2 : M * ((j + 1) * (n - j)) =
                M * (n - j) + M * (j * (n - j)) := by
              have h2 : (j + 1) * (n - j) = (n - j) + j * (n - j) := by ring
              rw [h2, mul_add]
            have hqpow : ((2 / 3 : ℚ) ^ M) ^ (j + 1) =
                (2 : ℚ) ^ (M * (j + 1)) / (3 : ℚ) ^ (M * (j + 1)) := by
              rw [← pow_mul, div_pow]
            have h3ne : (3 : ℚ) ^ (M * (j + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
            have ht1 : (3 : ℚ) ^ (M * ((j + 1) * (n - j))) *
                ((2 : ℚ) ^ (M * (j + 1)) / (3 : ℚ) ^ (M * (j + 1)) *
                  qBinom ((2 / 3 : ℚ) ^ M) n (j + 1)) =
                (2 : ℚ) ^ (M * (j + 1)) *
                  ((3 : ℚ) ^ (M * ((j + 1) * (n - (j + 1)))) *
                    qBinom ((2 / 3 : ℚ) ^ M) n (j + 1)) := by
              rw [hexp1, pow_add]
              field_simp [h3ne]
            have ht2 : (3 : ℚ) ^ (M * ((j + 1) * (n - j))) *
                qBinom ((2 / 3 : ℚ) ^ M) n j =
                (3 : ℚ) ^ (M * (n - j)) *
                  ((3 : ℚ) ^ (M * (j * (n - j))) * qBinom ((2 / 3 : ℚ) ^ M) n j) := by
              rw [hexp2, pow_add, mul_assoc]
            rw [hqpow, mul_add ((3 : ℚ) ^ (M * ((j + 1) * (n - j)))), ht1, ht2]

private lemma prod_one_sub_mul_qBinom_le_one {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ n j : ℕ, (∏ i ∈ Finset.range j, (1 - q ^ (i + 1))) * qBinom q n j ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => simp [qBinom]
    | succ j => simp [qBinom]
  | succ n ih =>
    intro j
    cases j with
    | zero => simp [qBinom]
    | succ j =>
      simp only [qBinom]
      have hprod : ∏ i ∈ Finset.range (j + 1), (1 - q ^ (i + 1)) =
          (∏ i ∈ Finset.range j, (1 - q ^ (i + 1))) * (1 - q ^ (j + 1)) :=
        Finset.prod_range_succ _ j
      have hqpow0 : 0 ≤ q ^ (j + 1) := pow_nonneg hq0 _
      have hqpow1 : q ^ (j + 1) ≤ 1 := pow_le_one₀ hq0 hq1
      have h1 : (∏ i ∈ Finset.range (j + 1), (1 - q ^ (i + 1))) *
          (q ^ (j + 1) * qBinom q n (j + 1) + qBinom q n j) =
          q ^ (j + 1) * ((∏ i ∈ Finset.range (j + 1), (1 - q ^ (i + 1))) * qBinom q n (j + 1)) +
          (1 - q ^ (j + 1)) * ((∏ i ∈ Finset.range j, (1 - q ^ (i + 1))) * qBinom q n j) := by
        rw [mul_add]
        congr 1
        · ring
        · rw [hprod]
          ring
      rw [h1]
      have hih1 := ih (j + 1)
      have hih2 := ih j
      nlinarith

private lemma weierstrass_prod_ge_one_sub_sum {f : ℕ → ℚ}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    ∀ m : ℕ, 1 - ∑ i ∈ Finset.range m, f i ≤ ∏ i ∈ Finset.range m, (1 - f i) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hfm0 : 0 ≤ f m := hf0 m
    have hfm1 : f m ≤ 1 := hf1 m
    have hS0 : 0 ≤ ∑ i ∈ Finset.range m, f i := Finset.sum_nonneg (fun i _ => hf0 i)
    nlinarith

private lemma prod_one_sub_two_thirds_ge (j : ℕ) :
    (1 / 20 : ℚ) ≤ ∏ i ∈ Finset.range j, (1 - (2 / 3 : ℚ) ^ (i + 1)) := by
  match j with
  | 0 => norm_num
  | 1 => norm_num [Finset.prod_range_succ]
  | 2 => norm_num [Finset.prod_range_succ]
  | 3 => norm_num [Finset.prod_range_succ]
  | m + 4 =>
    have hsplit : ∏ i ∈ Finset.range (m + 4), (1 - (2 / 3 : ℚ) ^ (i + 1)) =
        (∏ i ∈ Finset.range 3, (1 - (2 / 3 : ℚ) ^ (i + 1))) *
          ∏ i ∈ Finset.range (m + 1), (1 - (2 / 3 : ℚ) ^ (i + 4)) := by
      have h := Finset.prod_range_add (fun i => 1 - (2 / 3 : ℚ) ^ (i + 1)) 3 (m + 1)
      rw [show 3 + (m + 1) = m + 4 by omega] at h
      rw [h]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro i _
      ring_nf
    rw [hsplit]
    have hhead : ∏ i ∈ Finset.range 3, (1 - (2 / 3 : ℚ) ^ (i + 1)) = 95 / 729 := by
      norm_num [Finset.prod_range_succ]
    have htail : (11 / 27 : ℚ) ≤ ∏ i ∈ Finset.range (m + 1), (1 - (2 / 3 : ℚ) ^ (i + 4)) := by
      have hw := weierstrass_prod_ge_one_sub_sum (f := fun i => (2 / 3 : ℚ) ^ (i + 4))
        (fun i => by positivity)
        (fun i => pow_le_one₀ (by norm_num) (by norm_num))
        (m + 1)
      have hsum : ∑ i ∈ Finset.range (m + 1), (2 / 3 : ℚ) ^ (i + 4) ≤ 16 / 27 := by
        have hfac : ∑ i ∈ Finset.range (m + 1), (2 / 3 : ℚ) ^ (i + 4) =
            (2 / 3 : ℚ) ^ 4 * ∑ i ∈ Finset.range (m + 1), (2 / 3 : ℚ) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [pow_add]
          ring
        rw [hfac, geom_sum_eq (by norm_num : (2 / 3 : ℚ) ≠ 1)]
        have hnn : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ m := by positivity
        ring_nf
        linarith
      linarith
    rw [hhead]
    linarith

/-- Uniform elementary upper bound on `q`-binomial coefficients for all `0 ≤ q ≤ 2 / 3`
(zero `exp`/`log`). -/
theorem qBinom_real_upper_bound {q : ℚ} (hq0 : 0 ≤ q) (hq : q ≤ 2 / 3) (n j : ℕ) :
    qBinom q n j ≤ 20 := by
  have hprod_ge : (1 / 20 : ℚ) ≤ ∏ i ∈ Finset.range j, (1 - q ^ (i + 1)) := by
    calc (1 / 20 : ℚ)
        ≤ ∏ i ∈ Finset.range j, (1 - (2 / 3 : ℚ) ^ (i + 1)) := prod_one_sub_two_thirds_ge j
      _ ≤ ∏ i ∈ Finset.range j, (1 - q ^ (i + 1)) := by
          induction j with
          | zero => simp
          | succ r ih =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            have h1 : (2 / 3 : ℚ) ^ (r + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have h2 : q ^ (r + 1) ≤ (2 / 3 : ℚ) ^ (r + 1) := pow_le_pow_left₀ hq0 hq _
            have hnn1 : 0 ≤ ∏ i ∈ Finset.range r, (1 - (2 / 3 : ℚ) ^ (i + 1)) := by
              have := prod_one_sub_two_thirds_ge r
              linarith
            exact mul_le_mul ih (by linarith) (by linarith) (by linarith)
  have hle1 := prod_one_sub_mul_qBinom_le_one hq0 (by linarith) n j
  have hnn := qBinom_nonneg hq0 n j
  nlinarith

/-- Finite partial sum `∑_{m=0}^N q^(m*(m-1)/2) * z^m` of the Tschakaloff series `T_q(z)`
at `q = (2 / 3) ^ M` and `z = σ * (2 / 3) ^ L`. -/
def tschakaloffGenPartialSum (M L : ℕ) (σ : ℤ) (N : ℕ) : ℚ :=
  let q : ℚ := (2 / 3 : ℚ) ^ M
  let z : ℚ := (σ : ℚ) * (2 / 3 : ℚ) ^ L
  ∑ m ∈ Finset.range (N + 1), q ^ (m * (m - 1) / 2) * z ^ m

/-- Numerator-like Padé polynomial evaluated at `z = σ * (2 / 3) ^ L` (`q = (2 / 3) ^ M`). -/
def padeGenP (M L : ℕ) (σ : ℤ) (d₁ d₂ : ℕ) : ℚ :=
  let q : ℚ := (2 / 3 : ℚ) ^ M
  let z : ℚ := (σ : ℚ) * (2 / 3 : ℚ) ^ L
  ∑ j ∈ Finset.range (d₁ + 1), ((-1 : ℚ) ^ j * q ^ (j * d₂) * qBinom q d₁ j) * z ^ j

/-- Denominator-like Padé polynomial evaluated at `z = σ * (2 / 3) ^ L` (`q = (2 / 3) ^ M`). -/
def padeGenQ (M L : ℕ) (σ : ℤ) (d₁ d₂ : ℕ) : ℚ :=
  let q : ℚ := (2 / 3 : ℚ) ^ M
  let z : ℚ := (σ : ℚ) * (2 / 3 : ℚ) ^ L
  ∑ m ∈ Finset.range (d₂ + 1),
    (∑ j ∈ Finset.range (min (d₁ + 1) (m + 1)),
      (-1 : ℚ) ^ j * q ^ (j * d₂) * qBinom q d₁ j * q ^ ((m - j) * (m - j - 1) / 2)) * z ^ m

/-- Truncation cross-terms of `padeGenP M L σ d₁ d₂ * tschakaloffGenPartialSum M L σ N` of total
degree `m ∈ [N + 1, N + d₁]`. -/
def padeGenTailCrossTerms (M L : ℕ) (σ : ℤ) (d₁ d₂ N : ℕ) : ℚ :=
  let q : ℚ := (2 / 3 : ℚ) ^ M
  let z : ℚ := (σ : ℚ) * (2 / 3 : ℚ) ^ L
  ∑ m ∈ Finset.Icc (N + 1) (N + d₁),
    (∑ j ∈ Finset.Icc (m - N) d₁,
      (-1 : ℚ) ^ j * q ^ (j * d₂) * qBinom q d₁ j * q ^ ((m - j) * (m - j - 1) / 2)) * z ^ m

private lemma nat_tri_sub_id {m j : ℕ} (hjm : j ≤ m) :
    (((m - j) * (m - j - 1) / 2 : ℕ) : ℤ) =
      ((m * (m - 1) / 2 : ℕ) : ℤ) + ((j * (j - 1) / 2 : ℕ) : ℤ) + (j : ℤ) -
        (m : ℤ) * (j : ℤ) := by
  have hm_even : 2 ∣ m * (m - 1) := by
    cases m with
    | zero => simp
    | succ r =>
      rw [Nat.add_sub_cancel, mul_comm]
      exact (Nat.even_mul_succ_self r).two_dvd
  have hj_even : 2 ∣ j * (j - 1) := by
    cases j with
    | zero => simp
    | succ r =>
      rw [Nat.add_sub_cancel, mul_comm]
      exact (Nat.even_mul_succ_self r).two_dvd
  have hmj_even : 2 ∣ (m - j) * (m - j - 1) := by
    cases h : m - j with
    | zero => simp
    | succ r =>
      rw [Nat.add_sub_cancel, mul_comm]
      exact (Nat.even_mul_succ_self r).two_dvd
  obtain ⟨am, ham⟩ := hm_even
  obtain ⟨aj, haj⟩ := hj_even
  obtain ⟨amj, hamj⟩ := hmj_even
  have hm_eq : m * (m - 1) / 2 = am := by rw [ham]; omega
  have hj_eq : j * (j - 1) / 2 = aj := by rw [haj]; omega
  have hmj_eq : (m - j) * (m - j - 1) / 2 = amj := by rw [hamj]; omega
  rw [hm_eq, hj_eq, hmj_eq]
  have hcast_m : (2 : ℤ) * am = (m : ℤ) * ((m : ℤ) - 1) := by
    cases m with
    | zero => simp at ham; omega
    | succ r =>
      have : ((r + 1) * r : ℕ) = 2 * am := by simpa using ham
      zify at this
      push_cast
      linarith
  have hcast_j : (2 : ℤ) * aj = (j : ℤ) * ((j : ℤ) - 1) := by
    cases j with
    | zero => simp at haj; omega
    | succ r =>
      have : ((r + 1) * r : ℕ) = 2 * aj := by simpa using haj
      zify at this
      push_cast
      linarith
  have hcast_mj : (2 : ℤ) * amj = ((m : ℤ) - (j : ℤ)) * ((m : ℤ) - (j : ℤ) - 1) := by
    cases h : m - j with
    | zero =>
      have hje : m = j := by omega
      rw [h] at hamj
      simp at hamj
      subst hje
      simp [hamj]
    | succ r =>
      have : ((r + 1) * r : ℕ) = 2 * amj := by
        rw [h] at hamj
        simpa using hamj
      have hmz : (m : ℤ) - (j : ℤ) = (r : ℤ) + 1 := by omega
      zify at this
      rw [hmz]
      linarith
  linarith

private lemma pade_coeff_eq_prod {q : ℚ} (hq : q ≠ 0) {d₁ d₂ m : ℕ} (hmd : d₁ ≤ m) :
    (∑ j ∈ Finset.range (d₁ + 1),
      (-1 : ℚ) ^ j * q ^ (j * d₂) * qBinom q d₁ j * q ^ ((m - j) * (m - j - 1) / 2)) =
      q ^ (m * (m - 1) / 2) *
        ∏ k ∈ Finset.range d₁, (1 - q ^ ((d₂ + 1 + k : ℤ) - (m : ℤ))) := by
  have hqthm := qBinom_thm q (-(q ^ ((d₂ + 1 : ℤ) - (m : ℤ)))) d₁
  have hprod_eq : ∏ k ∈ Finset.range d₁, (1 + (-(q ^ ((d₂ + 1 : ℤ) - (m : ℤ)))) * q ^ k) =
      ∏ k ∈ Finset.range d₁, (1 - q ^ ((d₂ + 1 + k : ℤ) - (m : ℤ))) := by
    refine Finset.prod_congr rfl ?_
    intro k _
    rw [neg_mul, ← sub_eq_add_neg, ← zpow_natCast q k, ← zpow_add₀ hq]
    congr 2
    ring
  rw [← hprod_eq, hqthm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [Finset.mem_range] at hj
  have hjm : j ≤ m := by omega
  rw [neg_pow (q ^ ((d₂ + 1 : ℤ) - (m : ℤ))) j,
      ← zpow_natCast q (j * d₂), ← zpow_natCast q ((m - j) * (m - j - 1) / 2),
      ← zpow_natCast q (m * (m - 1) / 2), ← zpow_natCast q (j * (j - 1) / 2),
      ← zpow_natCast (q ^ ((d₂ + 1 : ℤ) - (m : ℤ))) j, ← zpow_mul]
  have hexp : ((j * d₂ : ℕ) : ℤ) + (((m - j) * (m - j - 1) / 2 : ℕ) : ℤ) =
      ((m * (m - 1) / 2 : ℕ) : ℤ) + ((j * (j - 1) / 2 : ℕ) : ℤ) +
        ((d₂ + 1 : ℤ) - (m : ℤ)) * (j : ℤ) := by
    have htri := nat_tri_sub_id hjm
    rw [Nat.cast_mul, htri]
    ring
  have hzpow : q ^ ((j * d₂ : ℕ) : ℤ) * q ^ (((m - j) * (m - j - 1) / 2 : ℕ) : ℤ) =
      q ^ ((m * (m - 1) / 2 : ℕ) : ℤ) * q ^ ((j * (j - 1) / 2 : ℕ) : ℤ) *
        q ^ (((d₂ + 1 : ℤ) - (m : ℤ)) * (j : ℤ)) := by
    rw [← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq, hexp]
  have hlhs : (-1 : ℚ) ^ j * q ^ ((j * d₂ : ℕ) : ℤ) * qBinom q d₁ j *
      q ^ (((m - j) * (m - j - 1) / 2 : ℕ) : ℤ) =
      (-1 : ℚ) ^ j * qBinom q d₁ j *
        (q ^ ((j * d₂ : ℕ) : ℤ) * q ^ (((m - j) * (m - j - 1) / 2 : ℕ) : ℤ)) := by ring
  rw [hlhs, hzpow]
  ring

private lemma pade_coeff_vanish {q : ℚ} (hq : q ≠ 0) {d₁ d₂ m : ℕ}
    (hlo : d₂ + 1 ≤ m) (hhi : m ≤ d₁ + d₂) (hmd : d₁ ≤ m) :
    (∑ j ∈ Finset.range (d₁ + 1),
      (-1 : ℚ) ^ j * q ^ (j * d₂) * qBinom q d₁ j * q ^ ((m - j) * (m - j - 1) / 2)) = 0 := by
  rw [pade_coeff_eq_prod hq hmd]
  have hprod0 : ∏ k ∈ Finset.range d₁, (1 - q ^ ((d₂ + 1 + k : ℤ) - (m : ℤ))) = 0 := by
    refine Finset.prod_eq_zero (i := m - (d₂ + 1)) ?_ ?_
    · simp only [Finset.mem_range]
      omega
    · have : (d₂ + 1 + ((m - (d₂ + 1) : ℕ) : ℤ) - (m : ℤ)) = 0 := by omega
      rw [this, zpow_zero, sub_self]
  rw [hprod0, mul_zero]

private lemma pade_coeff_remainder {q : ℚ} (hq : q ≠ 0) {d₁ d₂ m : ℕ}
    (hm : d₁ + d₂ + 1 ≤ m) :
    (∑ j ∈ Finset.range (d₁ + 1),
      (-1 : ℚ) ^ j * q ^ (j * d₂) * qBinom q d₁ j * q ^ ((m - j) * (m - j - 1) / 2)) =
      (-1 : ℚ) ^ d₁ * q ^ ((m - d₁) * (m - d₁ - 1) / 2 + d₁ * d₂) *
        ∏ k ∈ Finset.range d₁, (1 - q ^ (m - d₂ - 1 - k)) := by
  rw [pade_coeff_eq_prod hq (by omega)]
  have hflip : ∏ k ∈ Finset.range d₁, (1 - q ^ ((d₂ + 1 + k : ℤ) - (m : ℤ))) =
      (∏ k ∈ Finset.range d₁, (-q ^ ((d₂ + 1 + k : ℤ) - (m : ℤ)))) *
        ∏ k ∈ Finset.range d₁, (1 - q ^ (m - d₂ - 1 - k)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro k hk
    simp only [Finset.mem_range] at hk
    have hpos : (m - d₂ - 1 - k : ℕ) = (m : ℤ) - (d₂ + 1 + k : ℤ) := by omega
    rw [mul_sub, mul_one, neg_mul, ← zpow_natCast q (m - d₂ - 1 - k),
        ← zpow_add₀ hq, hpos]
    have hsum0 : (d₂ + 1 + (k : ℤ) - (m : ℤ)) + ((m : ℤ) - (d₂ + 1 + (k : ℤ))) = 0 := by ring
    rw [hsum0, zpow_zero]
    ring
  rw [hflip]
  have hpre : ∏ k ∈ Finset.range d₁, (-q ^ ((d₂ + 1 + k : ℤ) - (m : ℤ))) =
      (-1 : ℚ) ^ d₁ *
        q ^ ((d₁ : ℤ) * ((d₂ + 1 : ℤ) - (m : ℤ)) + ((d₁ * (d₁ - 1) / 2 : ℕ) : ℤ)) := by
    have h1 : ∀ k, (-q ^ ((d₂ + 1 + k : ℤ) - (m : ℤ))) =
        (-1 : ℚ) * q ^ ((d₂ + 1 : ℤ) - (m : ℤ)) * q ^ (k : ℤ) := by
      intro k
      rw [mul_assoc, ← zpow_add₀ hq]
      have : (d₂ + 1 : ℤ) - (m : ℤ) + (k : ℤ) = (d₂ + 1 + (k : ℤ) - (m : ℤ)) := by ring
      rw [this]
      ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hqprod : ∏ k ∈ Finset.range d₁, q ^ (k : ℤ) = q ^ ((d₁ * (d₁ - 1) / 2 : ℕ) : ℤ) := by
      have hnat : ∏ k ∈ Finset.range d₁, q ^ k = q ^ (∑ k ∈ Finset.range d₁, k) :=
        Finset.prod_pow_eq_pow_sum _ _ _
      simp_rw [zpow_natCast]
      rw [hnat, Finset.sum_range_id]
    rw [hqprod, ← zpow_natCast (q ^ ((d₂ + 1 : ℤ) - (m : ℤ))) d₁, ← zpow_mul,
        mul_assoc, ← zpow_add₀ hq]
    congr 2
    ring
  rw [hpre]
  have hexp : ((m * (m - 1) / 2 : ℕ) : ℤ) +
      ((d₁ : ℤ) * ((d₂ + 1 : ℤ) - (m : ℤ)) + ((d₁ * (d₁ - 1) / 2 : ℕ) : ℤ)) =
      (((m - d₁) * (m - d₁ - 1) / 2 + d₁ * d₂ : ℕ) : ℤ) := by
    have htri := nat_tri_sub_id (show d₁ ≤ m by omega)
    rw [Nat.cast_add, Nat.cast_mul, htri]
    ring
  have hzpow : q ^ (m * (m - 1) / 2) *
      q ^ ((d₁ : ℤ) * ((d₂ + 1 : ℤ) - (m : ℤ)) + ((d₁ * (d₁ - 1) / 2 : ℕ) : ℤ)) =
      q ^ ((m - d₁) * (m - d₁ - 1) / 2 + d₁ * d₂) := by
    rw [← zpow_natCast q (m * (m - 1) / 2), ← zpow_add₀ hq, hexp, zpow_natCast]
  linear_combination (∏ k ∈ Finset.range d₁, (1 - q ^ (m - d₂ - 1 - k))) * (-1 : ℚ) ^ d₁ * hzpow

/-- **General-Argument Asymmetric Tschakaloff Padé Vanishing & Exact Remainder Identity**:
For `q = (2 / 3) ^ M`, `z = σ * (2 / 3) ^ L`, `d₁ ≤ d₂`, and `N ≥ d₁ + d₂ + 1`, the coefficients
of `z^m` in `padeGenP M L σ d₁ d₂ * tschakaloffGenPartialSum M L σ N - padeGenQ M L σ d₁ d₂`
vanish identically for `0 ≤ m ≤ d₁ + d₂`. -/
theorem tschakaloff_gen_pade_vanishing_and_remainder (M L : ℕ) (σ : ℤ) (d₁ d₂ N : ℕ)
    (hd₁₂ : d₁ ≤ d₂) (hN : d₁ + d₂ + 1 ≤ N) :
    let q : ℚ := (2 / 3 : ℚ) ^ M
    let z : ℚ := (σ : ℚ) * (2 / 3 : ℚ) ^ L
    padeGenP M L σ d₁ d₂ * tschakaloffGenPartialSum M L σ N - padeGenQ M L σ d₁ d₂ =
      (∑ m ∈ Finset.Icc (d₁ + d₂ + 1) N,
        (-1 : ℚ) ^ d₁ * q ^ ((m - d₁) * (m - d₁ - 1) / 2 + d₁ * d₂) *
          (∏ k ∈ Finset.range d₁, (1 - q ^ (m - d₂ - 1 - k))) * z ^ m) +
      padeGenTailCrossTerms M L σ d₁ d₂ N := by
  intro q z
  have hq : q ≠ 0 := pow_ne_zero M (by norm_num)
  let p : ℕ → ℚ := fun j => (-1 : ℚ) ^ j * q ^ (j * d₂) * qBinom q d₁ j
  let t : ℕ → ℚ := fun r => q ^ (r * (r - 1) / 2)
  have hmul : padeGenP M L σ d₁ d₂ * tschakaloffGenPartialSum M L σ N =
      ∑ m ∈ Finset.range (N + d₁ + 1),
        (∑ j ∈ (Finset.range (d₁ + 1)).filter (fun j => j ≤ m ∧ m - j ≤ N),
          p j * t (m - j)) * z ^ m := by
    rw [padeGenP, tschakaloffGenPartialSum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hmap : ∑ x ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (N + 1),
        p x.1 * z ^ x.1 * (t x.2 * z ^ x.2) =
        ∑ m ∈ Finset.range (N + d₁ + 1),
          ∑ x ∈ (Finset.range (d₁ + 1) ×ˢ Finset.range (N + 1)).filter (fun x => x.1 + x.2 = m),
            p x.1 * z ^ x.1 * (t x.2 * z ^ x.2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2)]
      intro x hx
      simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
      omega
    rw [hmap]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [Finset.sum_mul]
    refine Finset.sum_nbij (fun x => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx₁ hx₂
      dsimp only at h
      ext <;> omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨(j, m - j), ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      have hx2 : m - x.1 = x.2 := by omega
      rw [hx2, ← hx.2, pow_add]
      ring
  let F : ℕ → ℚ := fun m =>
    (∑ j ∈ (Finset.range (d₁ + 1)).filter (fun j => j ≤ m ∧ m - j ≤ N),
      p j * t (m - j)) * z ^ m
  have hsplit : ∑ m ∈ Finset.range (N + d₁ + 1), F m =
      (∑ m ∈ Finset.range (d₂ + 1), F m) +
      (∑ m ∈ Finset.Icc (d₂ + 1) (d₁ + d₂), F m) +
      (∑ m ∈ Finset.Icc (d₁ + d₂ + 1) N, F m) +
      (∑ m ∈ Finset.Icc (N + 1) (N + d₁), F m) := by
    have h1 : ∑ m ∈ Finset.range (N + d₁ + 1), F m =
        (∑ m ∈ Finset.Ico 0 (d₂ + 1), F m) +
        (∑ m ∈ Finset.Ico (d₂ + 1) (d₁ + d₂ + 1), F m) +
        (∑ m ∈ Finset.Ico (d₁ + d₂ + 1) (N + 1), F m) +
        (∑ m ∈ Finset.Ico (N + 1) (N + d₁ + 1), F m) := by
      rw [← Nat.Ico_zero_eq_range]
      rw [Finset.sum_Ico_consecutive F (by omega) (show d₂ + 1 ≤ d₁ + d₂ + 1 by omega)]
      rw [Finset.sum_Ico_consecutive F (by omega) (show d₁ + d₂ + 1 ≤ N + 1 by omega)]
      rw [Finset.sum_Ico_consecutive F (by omega) (show N + 1 ≤ N + d₁ + 1 by omega)]
    rw [h1, Nat.Ico_zero_eq_range]
    rfl
  rw [hmul, hsplit]
  have hpart1 : ∑ m ∈ Finset.range (d₂ + 1), F m = padeGenQ M L σ d₁ d₂ := by
    unfold padeGenQ
    refine Finset.sum_congr rfl ?_
    intro m hm
    simp only [Finset.mem_range] at hm
    dsimp only [F]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hpart2 : ∑ m ∈ Finset.Icc (d₂ + 1) (d₁ + d₂), F m = 0 := by
    refine Finset.sum_eq_zero ?_
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hfil : (Finset.range (d₁ + 1)).filter (fun j => j ≤ m ∧ m - j ≤ N) =
        Finset.range (d₁ + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    dsimp only [F]
    rw [hfil, pade_coeff_vanish hq hm.1 hm.2 (by omega), zero_mul]
  have hpart3 : ∑ m ∈ Finset.Icc (d₁ + d₂ + 1) N, F m =
      ∑ m ∈ Finset.Icc (d₁ + d₂ + 1) N,
        (-1 : ℚ) ^ d₁ * q ^ ((m - d₁) * (m - d₁ - 1) / 2 + d₁ * d₂) *
          (∏ k ∈ Finset.range d₁, (1 - q ^ (m - d₂ - 1 - k))) * z ^ m := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hfil : (Finset.range (d₁ + 1)).filter (fun j => j ≤ m ∧ m - j ≤ N) =
        Finset.range (d₁ + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    dsimp only [F]
    rw [hfil, pade_coeff_remainder hq hm.1]
  have hpart4 : ∑ m ∈ Finset.Icc (N + 1) (N + d₁), F m = padeGenTailCrossTerms M L σ d₁ d₂ N := by
    unfold padeGenTailCrossTerms
    refine Finset.sum_congr rfl ?_
    intro m hm
    simp only [Finset.mem_Icc] at hm
    dsimp only [F]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hpart1, hpart2, hpart3, hpart4]
  ring

/-! ### Cleared Denominators, Archimedean Bounds, & Exact 2-Adic Valuation -/

/-- Exact `3`-power clearing exponent for the general-argument `(3k, 5k)` Padé approximants:
`D_exp M L k = M * (17 * k ^ 2 - k) + 5 * L * k`. -/
def D_exp (M L k : ℕ) : ℕ :=
  M * (17 * k ^ 2 - k) + 5 * L * k

/-- Exact leading 2-adic valuation of the general-argument `(3k, 5k)` Padé remainder at
`m = 8 * k + 1`: `V_exp M L k = M * ((55 * k ^ 2 + 5 * k) / 2) + L * (8 * k + 1)`. -/
def V_exp (M L k : ℕ) : ℕ :=
  M * ((55 * k ^ 2 + 5 * k) / 2) + L * (8 * k + 1)

/-- Exact `3`-power clearing exponent for the `N`-th partial sum `tschakaloffGenPartialSum M L σ N`:
`S_exp M L N = M * (N * (N - 1) / 2) + L * N`. -/
def S_exp (M L N : ℕ) : ℕ :=
  M * (N * (N - 1) / 2) + L * N

/-- Cleared integer partial sum
`S_int M L σ N = 3 ^ (S_exp M L N) * tschakaloffGenPartialSum M L σ N`. -/
def S_int (M L : ℕ) (σ : ℤ) (N : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (N + 1),
    σ ^ m * (2 : ℤ) ^ (S_exp M L m) * (3 : ℤ) ^ (S_exp M L N - S_exp M L m)

private lemma two_dvd_55k2_add_5k (k : ℕ) : 2 ∣ 55 * k ^ 2 + 5 * k := by
  have heven : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  obtain ⟨t, ht⟩ := heven
  refine ⟨27 * k ^ 2 + 2 * k + t, ?_⟩
  nlinarith

lemma two_mul_V_exp (M L k : ℕ) :
    2 * V_exp M L k = M * (55 * k ^ 2 + 5 * k) + 2 * L * (8 * k + 1) := by
  unfold V_exp
  obtain ⟨t, ht⟩ := two_dvd_55k2_add_5k k
  rw [ht]
  have hdiv : 2 * t / 2 = t := by omega
  rw [hdiv]
  ring

lemma V_exp_strictMono {M L : ℕ} (hM : 1 ≤ M) : StrictMono (V_exp M L) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  have h1 := two_mul_V_exp M L k
  have h2 := two_mul_V_exp M L (k + 1)
  nlinarith

lemma D_exp_mono (M L : ℕ) : Monotone (D_exp M L) := by
  intro a b hab
  unfold D_exp
  have h1 : 17 * a ^ 2 - a ≤ 17 * b ^ 2 - b := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have ha : a ≤ 17 * a ^ 2 := by nlinarith
    have hb : a + d ≤ 17 * (a + d) ^ 2 := by nlinarith
    have hd : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
    have hlin : 17 * a ^ 2 + (a + d) ≤ 17 * (a + d) ^ 2 + a := by nlinarith
    omega
  exact add_le_add (Nat.mul_le_mul_left M h1) (by nlinarith)

lemma S_exp_mono (M L : ℕ) : Monotone (S_exp M L) := by
  intro a b hab
  unfold S_exp
  exact add_le_add
    (Nat.mul_le_mul_left M (Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))))
    (Nat.mul_le_mul_left L hab)

lemma S_exp_succ (M L N : ℕ) : S_exp M L (N + 1) = S_exp M L N + M * N + L := by
  unfold S_exp
  have htri : (N + 1) * N / 2 = N * (N - 1) / 2 + N := by
    cases N with
    | zero => simp
    | succ r =>
      have heven : 2 ∣ (r + 1) * r := by
        rw [mul_comm]
        exact (Nat.even_mul_succ_self r).two_dvd
      obtain ⟨t, ht⟩ := heven
      have h1 : (r + 2) * (r + 1) = 2 * (t + (r + 1)) := by nlinarith
      simp only [Nat.add_sub_cancel]
      rw [ht, h1]
      omega
  simp only [Nat.add_sub_cancel]
  rw [htri]
  ring

/-- `S_int M L σ N` is the exact cleared integer partial sum:
`(S_int M L σ N : ℚ) = 3 ^ (S_exp M L N) * tschakaloffGenPartialSum M L σ N`. -/
theorem S_int_spec (M L : ℕ) (σ : ℤ) (N : ℕ) :
    (S_int M L σ N : ℚ) = (3 : ℚ) ^ (S_exp M L N) * tschakaloffGenPartialSum M L σ N := by
  unfold S_int tschakaloffGenPartialSum
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro m hm
  simp only [Finset.mem_range] at hm
  have hle : S_exp M L m ≤ S_exp M L N := S_exp_mono M L (by omega)
  have hqpow : ((2 / 3 : ℚ) ^ M) ^ (m * (m - 1) / 2) * ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ m =
      (σ : ℚ) ^ m * (2 : ℚ) ^ (S_exp M L m) / (3 : ℚ) ^ (S_exp M L m) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have hmul : (2 / 3 : ℚ) ^ (M * (m * (m - 1) / 2)) * (2 / 3 : ℚ) ^ (L * m) =
        (2 / 3 : ℚ) ^ (S_exp M L m) := by
      rw [← pow_add]
      rfl
    calc (2 / 3 : ℚ) ^ (M * (m * (m - 1) / 2)) * ((σ : ℚ) ^ m * (2 / 3 : ℚ) ^ (L * m))
        = (σ : ℚ) ^ m * ((2 / 3 : ℚ) ^ (M * (m * (m - 1) / 2)) * (2 / 3 : ℚ) ^ (L * m)) := by ring
      _ = (σ : ℚ) ^ m * (2 / 3 : ℚ) ^ (S_exp M L m) := by rw [hmul]
      _ = (σ : ℚ) ^ m * ((2 : ℚ) ^ (S_exp M L m) / (3 : ℚ) ^ (S_exp M L m)) := by rw [div_pow]
      _ = (σ : ℚ) ^ m * (2 : ℚ) ^ (S_exp M L m) / (3 : ℚ) ^ (S_exp M L m) := by ring
  rw [hqpow]
  have h3ne : (3 : ℚ) ^ (S_exp M L m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsplit : (3 : ℚ) ^ (S_exp M L N) =
      (3 : ℚ) ^ (S_exp M L N - S_exp M L m) * (3 : ℚ) ^ (S_exp M L m) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hsplit]
  field_simp [h3ne]

private lemma padeGenP_exp_le {M L k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ 3 * k) :
    M * (j * (5 * k)) + M * (j * (3 * k - j)) + L * j ≤ D_exp M L k := by
  unfold D_exp
  have hMpart : j * (5 * k) + j * (3 * k - j) ≤ 17 * k ^ 2 - k := by
    have hsub : j * (3 * k - j) + j ^ 2 = 3 * k * j := by
      have : 3 * k - j + j = 3 * k := Nat.sub_add_cancel hj
      nlinarith
    have hk2 : k ≤ 17 * k ^ 2 := by nlinarith
    have h1 : j * (5 * k) + j * (3 * k - j) + k ≤ 17 * k ^ 2 := by nlinarith
    omega
  have hLpart : L * j ≤ 5 * L * k := by nlinarith
  have h1 : M * (j * (5 * k)) + M * (j * (3 * k - j)) ≤ M * (17 * k ^ 2 - k) := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left M hMpart
  omega

private lemma padeGenQ_exp_le {M L k m j : ℕ} (hk : 1 ≤ k) (hm : m ≤ 5 * k)
    (hj1 : j ≤ 3 * k) (hj2 : j ≤ m) :
    M * (j * (5 * k)) + M * (j * (3 * k - j)) + M * ((m - j) * (m - j - 1) / 2) + L * m ≤
      D_exp M L k := by
  unfold D_exp
  have hMpart : j * (5 * k) + j * (3 * k - j) + (m - j) * (m - j - 1) / 2 ≤ 17 * k ^ 2 - k := by
    have hsub : j * (3 * k - j) + j ^ 2 = 3 * k * j := by
      have : 3 * k - j + j = 3 * k := Nat.sub_add_cancel hj1
      nlinarith
    have hdiv : 2 * ((m - j) * (m - j - 1) / 2) ≤ (5 * k - j) * (5 * k - j - 1) := by
      calc 2 * ((m - j) * (m - j - 1) / 2)
          ≤ (m - j) * (m - j - 1) := Nat.mul_div_le _ 2
        _ ≤ (5 * k - j) * (5 * k - j - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h5kj : (5 * k - j) + j = 5 * k := Nat.sub_add_cancel (by omega)
    have hge1 : 1 ≤ 5 * k - j := by omega
    have h1 : (5 * k - j - 1) + 1 = 5 * k - j := Nat.sub_add_cancel hge1
    have hsq : 2 * (j * (5 * k) + j * (3 * k - j) + (m - j) * (m - j - 1) / 2) + 2 * k ≤
        2 * (17 * k ^ 2) := by
      nlinarith
    omega
  have hLpart : L * m ≤ 5 * L * k := by nlinarith
  have h1 : M * (j * (5 * k)) + M * (j * (3 * k - j)) + M * ((m - j) * (m - j - 1) / 2) ≤
      M * (17 * k ^ 2 - k) := by
    rw [← mul_add, ← mul_add]
    exact Nat.mul_le_mul_left M hMpart
  omega

private lemma padeGenP_cleared_exists {M L k : ℕ} (σ : ℤ) (hL : 1 ≤ L) (hk : 1 ≤ k) :
    ∃ p : ℤ, Odd p ∧ (p : ℚ) = (3 : ℚ) ^ (D_exp M L k) * padeGenP M L σ (3 * k) (5 * k) := by
  have hterm : ∀ j ∈ Finset.range (3 * k + 1),
      ∃ c : ℤ, (j ≠ 0 → Even c) ∧
        (c : ℚ) = (3 : ℚ) ^ (D_exp M L k) *
          (((-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
            qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j) * ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ j) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    obtain ⟨cb, _, hcb⟩ := qBinom_denom_bound M (3 * k) j
    have hle := padeGenP_exp_le (M := M) (L := L) hk (by omega : j ≤ 3 * k)
    let E_tot := M * (j * (5 * k)) + M * (j * (3 * k - j)) + L * j
    refine ⟨(-1 : ℤ) ^ j * σ ^ j * (2 : ℤ) ^ (M * (j * (5 * k)) + L * j) * cb *
        (3 : ℤ) ^ (D_exp M L k - E_tot), ?_, ?_⟩
    · intro hj0
      have hj1 : 1 ≤ j := by omega
      have hexp_pos : 1 ≤ M * (j * (5 * k)) + L * j := by
        have : 1 ≤ L * j := Nat.mul_pos hL hj1
        omega
      have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (M * (j * (5 * k)) + L * j) :=
        dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := h2dvd
      refine ⟨(-1 : ℤ) ^ j * σ ^ j * t * cb * (3 : ℤ) ^ (D_exp M L k - E_tot), ?_⟩
      rw [ht]
      ring
    · push_cast
      rw [hcb]
      have hq1 : ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) =
          (2 : ℚ) ^ (M * (j * (5 * k))) / (3 : ℚ) ^ (M * (j * (5 * k))) := by
        rw [← pow_mul, div_pow]
      have hq2 : ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ j =
          (σ : ℚ) ^ j * ((2 : ℚ) ^ (L * j) / (3 : ℚ) ^ (L * j)) := by
        rw [mul_pow, ← pow_mul, div_pow]
      rw [hq1, hq2]
      have h3ne1 : (3 : ℚ) ^ (M * (j * (5 * k))) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h3ne2 : (3 : ℚ) ^ (L * j) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hsplit : (3 : ℚ) ^ (D_exp M L k) =
          (3 : ℚ) ^ (D_exp M L k - E_tot) *
          (3 : ℚ) ^ (M * (j * (5 * k))) *
          (3 : ℚ) ^ (M * (j * (3 * k - j))) *
          (3 : ℚ) ^ (L * j) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        dsimp only [E_tot]
        omega
      rw [hsplit, pow_add (2 : ℚ)]
      field_simp [h3ne1, h3ne2]
  choose c hc_even hc_eq using hterm
  refine ⟨∑ j ∈ (Finset.range (3 * k + 1)).attach, c j.1 j.2, ?_, ?_⟩
  · have hsplit : ∑ j ∈ (Finset.range (3 * k + 1)).attach, c j.1 j.2 =
        c 0 (Finset.mem_range.mpr (by omega)) +
        ∑ j ∈ ((Finset.range (3 * k + 1)).attach).erase ⟨0, Finset.mem_range.mpr (by omega)⟩,
          c j.1 j.2 := by
      let f : {x // x ∈ Finset.range (3 * k + 1)} → ℤ := fun j => c j.1 j.2
      exact (Finset.add_sum_erase _ f (Finset.mem_attach _ ⟨0, Finset.mem_range.mpr (by omega)⟩)).symm
    rw [hsplit]
    have hc0 : c 0 (Finset.mem_range.mpr (by omega)) = (3 : ℤ) ^ (D_exp M L k) := by
      have hq := hc_eq 0 (Finset.mem_range.mpr (by omega))
      simp [qBinom] at hq
      exact_mod_cast hq
    have hodd0 : Odd (c 0 (Finset.mem_range.mpr (by omega))) := by
      rw [hc0]
      exact Odd.pow (by decide : Odd (3 : ℤ))
    have heven_rest : Even (∑ j ∈ ((Finset.range (3 * k + 1)).attach).erase
        ⟨0, Finset.mem_range.mpr (by omega)⟩, c j.1 j.2) := by
      have hsum_even : ∀ (s : Finset {x // x ∈ Finset.range (3 * k + 1)}),
          (∀ j ∈ s, Even (c j.1 j.2)) → Even (∑ j ∈ s, c j.1 j.2) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => exact ⟨0, rfl⟩
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact Even.add (hs a (Finset.mem_insert_self a s))
            (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)))
      refine hsum_even _ ?_
      intro j hj
      have hne : j.1 ≠ 0 := by
        intro h0
        have hmem := Finset.mem_erase.mp hj
        apply hmem.1
        ext
        exact h0
      exact hc_even j.1 j.2 hne
    exact Odd.add_even hodd0 heven_rest
  · unfold padeGenP
    rw [Finset.mul_sum]
    push_cast
    rw [← Finset.sum_attach (Finset.range (3 * k + 1))]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact hc_eq j.1 j.2

private lemma padeGenQ_cleared_exists {M L k : ℕ} (σ : ℤ) (hk : 1 ≤ k) :
    ∃ q_int : ℤ, (q_int : ℚ) = (3 : ℚ) ^ (D_exp M L k) * padeGenQ M L σ (3 * k) (5 * k) := by
  have hterm : ∀ m ∈ Finset.range (5 * k + 1), ∀ j ∈ Finset.range (min (3 * k + 1) (m + 1)),
      ∃ c : ℤ, (c : ℚ) = (3 : ℚ) ^ (D_exp M L k) *
        (((-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
          qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
          ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2)) *
          ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ m) := by
    intro m hm j hj
    simp only [Finset.mem_range] at hm hj
    obtain ⟨cb, _, hcb⟩ := qBinom_denom_bound M (3 * k) j
    have hle := padeGenQ_exp_le (M := M) (L := L) (m := m) (j := j) hk (by omega) (by omega) (by omega)
    let E_tot := M * (j * (5 * k)) + M * (j * (3 * k - j)) +
        M * ((m - j) * (m - j - 1) / 2) + L * m
    refine ⟨(-1 : ℤ) ^ j * σ ^ m *
        (2 : ℤ) ^ (M * (j * (5 * k)) + M * ((m - j) * (m - j - 1) / 2) + L * m) * cb *
        (3 : ℤ) ^ (D_exp M L k - E_tot), ?_⟩
    push_cast
    rw [hcb]
    have hq1 : ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) =
        (2 : ℚ) ^ (M * (j * (5 * k))) / (3 : ℚ) ^ (M * (j * (5 * k))) := by
      rw [← pow_mul, div_pow]
    have hq2 : ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2) =
        (2 : ℚ) ^ (M * ((m - j) * (m - j - 1) / 2)) /
          (3 : ℚ) ^ (M * ((m - j) * (m - j - 1) / 2)) := by
      rw [← pow_mul, div_pow]
    have hq3 : ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ m =
        (σ : ℚ) ^ m * ((2 : ℚ) ^ (L * m) / (3 : ℚ) ^ (L * m)) := by
      rw [mul_pow, ← pow_mul, div_pow]
    rw [hq1, hq2, hq3]
    have h3ne1 : (3 : ℚ) ^ (M * (j * (5 * k))) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3ne2 : (3 : ℚ) ^ (M * ((m - j) * (m - j - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3ne3 : (3 : ℚ) ^ (L * m) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsplit : (3 : ℚ) ^ (D_exp M L k) =
        (3 : ℚ) ^ (D_exp M L k - E_tot) *
        (3 : ℚ) ^ (M * (j * (5 * k))) *
        (3 : ℚ) ^ (M * (j * (3 * k - j))) *
        (3 : ℚ) ^ (M * ((m - j) * (m - j - 1) / 2)) *
        (3 : ℚ) ^ (L * m) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      dsimp only [E_tot]
      omega
    rw [hsplit, pow_add (2 : ℚ), pow_add (2 : ℚ)]
    field_simp [h3ne1, h3ne2, h3ne3]
  have houter : ∀ m ∈ Finset.range (5 * k + 1),
      ∃ cm : ℤ, (cm : ℚ) = (3 : ℚ) ^ (D_exp M L k) *
        ((∑ j ∈ Finset.range (min (3 * k + 1) (m + 1)),
          (-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
            qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
            ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2)) *
            ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ m) := by
    intro m hm
    choose c hc using hterm m hm
    refine ⟨∑ j ∈ (Finset.range (min (3 * k + 1) (m + 1))).attach, c j.1 j.2, ?_⟩
    rw [Finset.sum_mul, Finset.mul_sum]
    push_cast
    rw [← Finset.sum_attach (Finset.range (min (3 * k + 1) (m + 1)))]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact hc j.1 j.2
  choose cm hcm using houter
  refine ⟨∑ m ∈ (Finset.range (5 * k + 1)).attach, cm m.1 m.2, ?_⟩
  unfold padeGenQ
  rw [Finset.mul_sum]
  push_cast
  rw [← Finset.sum_attach (Finset.range (5 * k + 1))]
  refine Finset.sum_congr rfl ?_
  intro m _
  exact hcm m.1 m.2

/-- Cleared integer numerator-like golden-ratio Padé approximant
`P_int M L σ k = 3 ^ (D_exp M L k) * padeGenP M L σ (3 * k) (5 * k)`. -/
noncomputable def P_int (M L : ℕ) (σ : ℤ) (k : ℕ) : ℤ :=
  if h : 1 ≤ L ∧ 1 ≤ k then (padeGenP_cleared_exists (M := M) σ h.1 h.2).choose else 0

/-- Cleared integer denominator-like golden-ratio Padé approximant
`Q_int M L σ k = 3 ^ (D_exp M L k) * padeGenQ M L σ (3 * k) (5 * k)`. -/
noncomputable def Q_int (M L : ℕ) (σ : ℤ) (k : ℕ) : ℤ :=
  if h : 1 ≤ k then (padeGenQ_cleared_exists (M := M) (L := L) σ h).choose else 0

lemma P_int_spec {M L k : ℕ} (σ : ℤ) (hL : 1 ≤ L) (hk : 1 ≤ k) :
    (P_int M L σ k : ℚ) = (3 : ℚ) ^ (D_exp M L k) * padeGenP M L σ (3 * k) (5 * k) := by
  simp only [P_int, hL, hk, and_self, ↓reduceDIte]
  exact (padeGenP_cleared_exists (M := M) σ hL hk).choose_spec.2

lemma P_int_odd {M L k : ℕ} (σ : ℤ) (hL : 1 ≤ L) (hk : 1 ≤ k) : Odd (P_int M L σ k) := by
  simp only [P_int, hL, hk, and_self, ↓reduceDIte]
  exact (padeGenP_cleared_exists (M := M) σ hL hk).choose_spec.1

lemma Q_int_spec {M L k : ℕ} (σ : ℤ) (hk : 1 ≤ k) :
    (Q_int M L σ k : ℚ) = (3 : ℚ) ^ (D_exp M L k) * padeGenQ M L σ (3 * k) (5 * k) := by
  simp only [Q_int, hk, ↓reduceDIte]
  exact (padeGenQ_cleared_exists (M := M) (L := L) σ hk).choose_spec

private lemma geom_two_thirds_sum_le_three (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 / 3 : ℚ) ^ j ≤ 3 := by
  rw [geom_sum_eq (by norm_num : (2 / 3 : ℚ) ≠ 1)]
  have hnn : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ n := by positivity
  ring_nf
  linarith

private lemma two_thirds_pow_le {n : ℕ} (hn : 1 ≤ n) :
    (2 / 3 : ℚ) ^ n ≤ 2 / 3 := by
  calc (2 / 3 : ℚ) ^ n ≤ (2 / 3 : ℚ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ = 2 / 3 := pow_one _

private lemma abs_sigma_eq_one {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : |(σ : ℚ)| = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

private lemma odd_of_pm_one {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : Odd σ := by
  rcases hσ with rfl | rfl
  · exact odd_one
  · exact ⟨-1, by norm_num⟩

/-- Uniform Archimedean upper bound on `|padeGenP M L σ (3 * k) (5 * k)|`. -/
lemma padeGenP_abs_le {M L k : ℕ} {σ : ℤ} (hM : 1 ≤ M) (hL : 1 ≤ L) (hσ : σ = 1 ∨ σ = -1) :
    |padeGenP M L σ (3 * k) (5 * k)| ≤ 60 := by
  unfold padeGenP
  have hq0 : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ M := by positivity
  have hq : (2 / 3 : ℚ) ^ M ≤ 2 / 3 := two_thirds_pow_le hM
  have hz_abs : |(σ : ℚ) * (2 / 3 : ℚ) ^ L| ≤ 2 / 3 := by
    rw [abs_mul, abs_sigma_eq_one hσ, one_mul, abs_of_nonneg (by positivity)]
    exact two_thirds_pow_le hL
  calc |∑ j ∈ Finset.range (3 * k + 1),
        ((-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
          qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j) * ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ j|
      ≤ ∑ j ∈ Finset.range (3 * k + 1),
        |((-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
          qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j) * ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (3 * k + 1), (2 / 3 : ℚ) ^ j * 20 := by
        refine Finset.sum_le_sum ?_
        intro j _
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (pow_nonneg hq0 _), abs_of_nonneg (qBinom_nonneg hq0 _ _), abs_pow]
        have h1 : ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) ≤ 1 := pow_le_one₀ hq0 (by linarith)
        have h2 : qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j ≤ 20 :=
          qBinom_real_upper_bound hq0 hq (3 * k) j
        have h3 : |(σ : ℚ) * (2 / 3 : ℚ) ^ L| ^ j ≤ (2 / 3 : ℚ) ^ j :=
          pow_le_pow_left₀ (abs_nonneg _) hz_abs j
        have h12 : ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) * qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j ≤ 20 := by
          calc ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) * qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j
              ≤ 1 * 20 := mul_le_mul h1 h2 (qBinom_nonneg hq0 _ _) (by norm_num)
            _ = 20 := one_mul _
        calc ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) * qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
              |(σ : ℚ) * (2 / 3 : ℚ) ^ L| ^ j
            ≤ 20 * (2 / 3 : ℚ) ^ j := mul_le_mul h12 h3 (by positivity) (by norm_num)
          _ = (2 / 3 : ℚ) ^ j * 20 := mul_comm _ _
    _ = (∑ j ∈ Finset.range (3 * k + 1), (2 / 3 : ℚ) ^ j) * 20 := (Finset.sum_mul _ _ _).symm
    _ ≤ 3 * 20 := by
        have := geom_two_thirds_sum_le_three (3 * k + 1)
        linarith
    _ = 60 := by norm_num

/-- Uniform Archimedean upper bound on `|padeGenQ M L σ (3 * k) (5 * k)|`. -/
lemma padeGenQ_abs_le {M L k : ℕ} {σ : ℤ} (hM : 1 ≤ M) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (hσ : σ = 1 ∨ σ = -1) :
    |padeGenQ M L σ (3 * k) (5 * k)| ≤ 180 := by
  unfold padeGenQ
  have hq0 : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ M := by positivity
  have hq : (2 / 3 : ℚ) ^ M ≤ 2 / 3 := two_thirds_pow_le hM
  have hz_abs : |(σ : ℚ) * (2 / 3 : ℚ) ^ L| ≤ 2 / 3 := by
    rw [abs_mul, abs_sigma_eq_one hσ, one_mul, abs_of_nonneg (by positivity)]
    exact two_thirds_pow_le hL
  calc |∑ m ∈ Finset.range (5 * k + 1),
        (∑ j ∈ Finset.range (min (3 * k + 1) (m + 1)),
          (-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
            qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
            ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2)) *
          ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ m|
      ≤ ∑ m ∈ Finset.range (5 * k + 1),
        |(∑ j ∈ Finset.range (min (3 * k + 1) (m + 1)),
          (-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
            qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
            ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2)) *
          ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (5 * k + 1), 60 * (2 / 3 : ℚ) ^ m := by
        refine Finset.sum_le_sum ?_
        intro m _
        rw [abs_mul, abs_pow]
        have hm_pow : |(σ : ℚ) * (2 / 3 : ℚ) ^ L| ^ m ≤ (2 / 3 : ℚ) ^ m :=
          pow_le_pow_left₀ (abs_nonneg _) hz_abs m
        have hinner : |∑ j ∈ Finset.range (min (3 * k + 1) (m + 1)),
            (-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
              qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
              ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2)| ≤ 60 := by
          calc |∑ j ∈ Finset.range (min (3 * k + 1) (m + 1)),
                (-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
                  qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
                  ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2)|
              ≤ ∑ j ∈ Finset.range (min (3 * k + 1) (m + 1)),
                |(-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
                  qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
                  ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range (min (3 * k + 1) (m + 1)), (2 / 3 : ℚ) ^ j * 20 := by
                refine Finset.sum_le_sum ?_
                intro j _
                rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                    abs_of_nonneg (pow_nonneg hq0 _), abs_of_nonneg (qBinom_nonneg hq0 _ _),
                    abs_of_nonneg (pow_nonneg hq0 _)]
                have h1 : ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) ≤ (2 / 3 : ℚ) ^ j := by
                  calc ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k))
                      ≤ ((2 / 3 : ℚ) ^ M) ^ j :=
                        pow_le_pow_of_le_one hq0 (by linarith) (by nlinarith)
                    _ ≤ (2 / 3 : ℚ) ^ j := pow_le_pow_left₀ hq0 hq j
                have h2 : qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j ≤ 20 :=
                  qBinom_real_upper_bound hq0 hq (3 * k) j
                have h3 : ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2) ≤ 1 :=
                  pow_le_one₀ hq0 (by linarith)
                have h12 : ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
                    qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j ≤ (2 / 3 : ℚ) ^ j * 20 :=
                  mul_le_mul h1 h2 (qBinom_nonneg hq0 _ _) (by positivity)
                calc ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
                      qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
                      ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2)
                    ≤ ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
                      qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j * 1 :=
                      mul_le_mul_of_nonneg_left h3
                        (mul_nonneg (pow_nonneg hq0 _) (qBinom_nonneg hq0 _ _))
                  _ = ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) * qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j :=
                      mul_one _
                  _ ≤ (2 / 3 : ℚ) ^ j * 20 := h12
            _ = (∑ j ∈ Finset.range (min (3 * k + 1) (m + 1)), (2 / 3 : ℚ) ^ j) * 20 :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ 3 * 20 := by
                have := geom_two_thirds_sum_le_three (min (3 * k + 1) (m + 1))
                linarith
            _ = 60 := by norm_num
        exact mul_le_mul hinner hm_pow (by positivity) (by norm_num)
    _ = 60 * ∑ m ∈ Finset.range (5 * k + 1), (2 / 3 : ℚ) ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ 60 * 3 := by
        have := geom_two_thirds_sum_le_three (5 * k + 1)
        linarith
    _ = 180 := by norm_num

lemma P_int_abs_le {M L k : ℕ} {σ : ℤ} (hM : 1 ≤ M) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (hσ : σ = 1 ∨ σ = -1) :
    |P_int M L σ k| ≤ 60 * (3 : ℤ) ^ (D_exp M L k) := by
  have hq : ((|P_int M L σ k| : ℤ) : ℚ) ≤ ((60 * (3 : ℤ) ^ (D_exp M L k) : ℤ) : ℚ) := by
    rw [Int.cast_abs, P_int_spec σ hL hk, abs_mul, abs_of_nonneg (by positivity)]
    push_cast
    have hle := padeGenP_abs_le (k := k) hM hL hσ
    have h3 : (0 : ℚ) ≤ (3 : ℚ) ^ (D_exp M L k) := by positivity
    nlinarith
  exact_mod_cast hq

lemma Q_int_abs_le {M L k : ℕ} {σ : ℤ} (hM : 1 ≤ M) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (hσ : σ = 1 ∨ σ = -1) :
    |Q_int M L σ k| ≤ 180 * (3 : ℤ) ^ (D_exp M L k) := by
  have hq : ((|Q_int M L σ k| : ℤ) : ℚ) ≤ ((180 * (3 : ℤ) ^ (D_exp M L k) : ℤ) : ℚ) := by
    rw [Int.cast_abs, Q_int_spec σ hk, abs_mul, abs_of_nonneg (by positivity)]
    push_cast
    have hle := padeGenQ_abs_le hM hL hk hσ
    have h3 : (0 : ℚ) ≤ (3 : ℚ) ^ (D_exp M L k) := by positivity
    nlinarith
  exact_mod_cast hq

/-! ### Exact 2-Adic Valuation of the General-Argument Padé Remainder -/

private def DivByTwoOverThree (x : ℚ) (v : ℕ) : Prop :=
  ∃ (E : ℕ) (u : ℤ), (3 : ℚ) ^ E * x = (2 : ℚ) ^ v * (u : ℚ)

private def HasTwoValOverThree (x : ℚ) (v : ℕ) : Prop :=
  ∃ (E : ℕ) (u : ℤ), Odd u ∧ (3 : ℚ) ^ E * x = (2 : ℚ) ^ v * (u : ℚ)

private lemma divByTwoOverThree_zero (v : ℕ) : DivByTwoOverThree 0 v :=
  ⟨0, 0, by simp⟩

private lemma divByTwoOverThree_mono {x : ℚ} {v₁ v₂ : ℕ} (hle : v₁ ≤ v₂)
    (hx : DivByTwoOverThree x v₂) : DivByTwoOverThree x v₁ := by
  obtain ⟨E, u, h⟩ := hx
  refine ⟨E, (2 : ℤ) ^ (v₂ - v₁) * u, ?_⟩
  rw [h]
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]

private lemma divByTwoOverThree_add {x y : ℚ} {v : ℕ}
    (hx : DivByTwoOverThree x v) (hy : DivByTwoOverThree y v) :
    DivByTwoOverThree (x + y) v := by
  obtain ⟨Ex, ux, hux⟩ := hx
  obtain ⟨Ey, uy, huy⟩ := hy
  refine ⟨Ex + Ey, (3 : ℤ) ^ Ey * ux + (3 : ℤ) ^ Ex * uy, ?_⟩
  push_cast
  rw [pow_add, mul_add]
  have h1 : (3 : ℚ) ^ Ex * (3 : ℚ) ^ Ey * x = (3 : ℚ) ^ Ey * ((3 : ℚ) ^ Ex * x) := by ring
  have h2 : (3 : ℚ) ^ Ex * (3 : ℚ) ^ Ey * y = (3 : ℚ) ^ Ex * ((3 : ℚ) ^ Ey * y) := by ring
  rw [h1, h2, hux, huy]
  ring

private lemma divByTwoOverThree_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (v : ℕ)
    (hf : ∀ i ∈ s, DivByTwoOverThree (f i) v) :
    DivByTwoOverThree (∑ i ∈ s, f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using divByTwoOverThree_zero v
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact divByTwoOverThree_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma hasTwoValOverThree_add_div {x y : ℚ} {v : ℕ}
    (hx : HasTwoValOverThree x v) (hy : DivByTwoOverThree y (v + 1)) :
    HasTwoValOverThree (x + y) v := by
  obtain ⟨Ex, ux, hux_odd, hux⟩ := hx
  obtain ⟨Ey, uy, huy⟩ := hy
  refine ⟨Ex + Ey, (3 : ℤ) ^ Ey * ux + 2 * ((3 : ℤ) ^ Ex * uy), ?_, ?_⟩
  · have h3odd : Odd ((3 : ℤ) ^ Ey) := Odd.pow (by decide : Odd (3 : ℤ))
    exact Odd.add_even (Odd.mul h3odd hux_odd) (even_two_mul _)
  · push_cast
    rw [pow_add, mul_add]
    have h1 : (3 : ℚ) ^ Ex * (3 : ℚ) ^ Ey * x = (3 : ℚ) ^ Ey * ((3 : ℚ) ^ Ex * x) := by ring
    have h2 : (3 : ℚ) ^ Ex * (3 : ℚ) ^ Ey * y = (3 : ℚ) ^ Ex * ((3 : ℚ) ^ Ey * y) := by ring
    rw [h1, h2, hux, huy, pow_succ]
    ring

private lemma odd_three_pow_sub_two_pow {n : ℕ} (hn : 1 ≤ n) :
    Odd ((3 : ℤ) ^ n - (2 : ℤ) ^ n) := by
  have h3 : Odd ((3 : ℤ) ^ n) := Odd.pow (by decide : Odd (3 : ℤ))
  have h2 : Even ((2 : ℤ) ^ n) := by
    obtain ⟨t, ht⟩ : (2 : ℤ) ∣ (2 : ℤ) ^ n := dvd_pow_self 2 (by omega)
    exact ⟨t, by linarith⟩
  rw [sub_eq_add_neg]
  exact Odd.add_even h3 (Even.neg h2)

private lemma prod_one_sub_q_pow_odd {M d₁ : ℕ} (hM : 1 ≤ M) (f : ℕ → ℕ)
    (hf : ∀ r ∈ Finset.range d₁, 1 ≤ f r) :
    ∃ (E : ℕ) (u : ℤ), Odd u ∧
      (3 : ℚ) ^ E * (∏ r ∈ Finset.range d₁, (1 - ((2 / 3 : ℚ) ^ M) ^ (f r))) = (u : ℚ) := by
  induction d₁ with
  | zero =>
    exact ⟨0, 1, odd_one, by simp⟩
  | succ d ih =>
    have hf' : ∀ r ∈ Finset.range d, 1 ≤ f r := fun r hr =>
      hf r (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr)))
    obtain ⟨E₁, u₁, hu₁_odd, hu₁⟩ := ih hf'
    have hfd : 1 ≤ f d := hf d (Finset.mem_range.mpr (Nat.lt_succ_self d))
    have hMd : 1 ≤ M * f d := by nlinarith
    refine ⟨E₁ + M * f d, u₁ * ((3 : ℤ) ^ (M * f d) - (2 : ℤ) ^ (M * f d)),
      Odd.mul hu₁_odd (odd_three_pow_sub_two_pow hMd), ?_⟩
    rw [Finset.prod_range_succ, pow_add]
    have hfac : (3 : ℚ) ^ (M * f d) * (1 - ((2 / 3 : ℚ) ^ M) ^ (f d)) =
        ((3 : ℤ) ^ (M * f d) - (2 : ℤ) ^ (M * f d) : ℤ) := by
      rw [← pow_mul, div_pow]
      have h3ne : (3 : ℚ) ^ (M * f d) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      field_simp [h3ne]
    calc (3 : ℚ) ^ E₁ * (3 : ℚ) ^ (M * f d) *
          ((∏ r ∈ Finset.range d, (1 - ((2 / 3 : ℚ) ^ M) ^ (f r))) *
            (1 - ((2 / 3 : ℚ) ^ M) ^ (f d)))
        = ((3 : ℚ) ^ E₁ * ∏ r ∈ Finset.range d, (1 - ((2 / 3 : ℚ) ^ M) ^ (f r))) *
          ((3 : ℚ) ^ (M * f d) * (1 - ((2 / 3 : ℚ) ^ M) ^ (f d))) := by ring
      _ = (u₁ : ℚ) * ((3 : ℤ) ^ (M * f d) - (2 : ℤ) ^ (M * f d) : ℤ) := by rw [hu₁, hfac]
      _ = ((u₁ * ((3 : ℤ) ^ (M * f d) - (2 : ℤ) ^ (M * f d)) : ℤ) : ℚ) := by push_cast; ring

private lemma lead_rem_q_exp_eq (k : ℕ) :
    ((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 + (3 * k) * (5 * k) =
      (55 * k ^ 2 + 5 * k) / 2 := by
  have h1 : (8 * k + 1) - 3 * k = 5 * k + 1 := by omega
  have h2 : 5 * k + 1 - 1 = 5 * k := by omega
  rw [h1, h2]
  have heven : 2 ∣ (5 * k + 1) * (5 * k) := by
    rw [mul_comm]
    exact (Nat.even_mul_succ_self (5 * k)).two_dvd
  obtain ⟨t, ht⟩ := heven
  have hdiv1 : (5 * k + 1) * (5 * k) / 2 = t := by rw [ht]; omega
  have hsum : 55 * k ^ 2 + 5 * k = 2 * (t + 3 * k * (5 * k)) := by nlinarith
  rw [hdiv1, hsum]
  omega

private lemma rem_q_exp_ge_lead {k m : ℕ} (hm : 8 * k + 2 ≤ m) :
    (55 * k ^ 2 + 5 * k) / 2 ≤
      (m - 3 * k) * (m - 3 * k - 1) / 2 + (3 * k) * (5 * k) := by
  rw [← lead_rem_q_exp_eq k]
  have hmono : ((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 ≤
      (m - 3 * k) * (m - 3 * k - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  omega

private lemma cross_q_exp_ge_lead {k m j : ℕ} (hm : 8 * k + 2 ≤ m) (hj : j ≤ 3 * k) :
    (55 * k ^ 2 + 5 * k) / 2 ≤
      j * (5 * k) + (m - j) * (m - j - 1) / 2 := by
  have hrem := rem_q_exp_ge_lead hm
  have hge : (m - 3 * k) * (m - 3 * k - 1) / 2 + (3 * k) * (5 * k) ≤
      j * (5 * k) + (m - j) * (m - j - 1) / 2 := by
    have htri1 : 2 ∣ (m - j) * (m - j - 1) := by
      cases h : m - j with
      | zero => simp
      | succ r =>
        rw [Nat.add_sub_cancel, mul_comm]
        exact (Nat.even_mul_succ_self r).two_dvd
    have htri2 : 2 ∣ (m - 3 * k) * (m - 3 * k - 1) := by
      cases h : m - 3 * k with
      | zero => simp
      | succ r =>
        rw [Nat.add_sub_cancel, mul_comm]
        exact (Nat.even_mul_succ_self r).two_dvd
    obtain ⟨t1, ht1⟩ := htri1
    obtain ⟨t2, ht2⟩ := htri2
    have hd1 : (m - j) * (m - j - 1) / 2 = t1 := by rw [ht1]; omega
    have hd2 : (m - 3 * k) * (m - 3 * k - 1) / 2 = t2 := by rw [ht2]; omega
    rw [hd1, hd2]
    have hm1 : 1 ≤ m - 3 * k := by omega
    have hm2 : 1 ≤ m - j := by omega
    have h1 : (m - 3 * k - 1) + 1 = m - 3 * k := Nat.sub_add_cancel hm1
    have h2 : (m - j - 1) + 1 = m - j := Nat.sub_add_cancel hm2
    have h3 : (m - 3 * k) + 3 * k = m := Nat.sub_add_cancel (by omega)
    have h4 : (m - j) + j = m := Nat.sub_add_cancel (by omega)
    nlinarith
  omega

/-- **Exact 2-Adic Valuation of the General-Argument Golden-Ratio Padé Remainder**:
For `1 ≤ M`, `1 ≤ L`, `σ ∈ {-1, 1}`, `1 ≤ k`, and `8 * k + 1 ≤ N`, the rational remainder
`padeGenP M L σ (3*k) (5*k) * tschakaloffGenPartialSum M L σ N - padeGenQ M L σ (3*k) (5*k)`
has exact 2-adic valuation `V_exp M L k` (over a power of `3`). -/
theorem tschakaloff_gen_pade_remainder_exact_val {M L k N : ℕ} {σ : ℤ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hσ : σ = 1 ∨ σ = -1) (hk : 1 ≤ k) (hN : 8 * k + 1 ≤ N) :
    ∃ (E : ℕ) (u : ℤ), Odd u ∧
      (3 : ℚ) ^ E *
        (padeGenP M L σ (3 * k) (5 * k) * tschakaloffGenPartialSum M L σ N -
          padeGenQ M L σ (3 * k) (5 * k)) =
        (2 : ℚ) ^ (V_exp M L k) * (u : ℚ) := by
  rw [tschakaloff_gen_pade_vanishing_and_remainder M L σ (3 * k) (5 * k) N (by omega) (by omega)]
  let q : ℚ := (2 / 3 : ℚ) ^ M
  let z : ℚ := (σ : ℚ) * (2 / 3 : ℚ) ^ L
  let remTerm : ℕ → ℚ := fun m =>
    (-1 : ℚ) ^ (3 * k) * q ^ ((m - 3 * k) * (m - 3 * k - 1) / 2 + (3 * k) * (5 * k)) *
      (∏ r ∈ Finset.range (3 * k), (1 - q ^ (m - 5 * k - 1 - r))) * z ^ m
  have hsplit : ∑ m ∈ Finset.Icc (3 * k + 5 * k + 1) N, remTerm m =
      remTerm (8 * k + 1) + ∑ m ∈ Finset.Icc (8 * k + 2) N, remTerm m := by
    have hIcc : Finset.Icc (3 * k + 5 * k + 1) N =
        insert (8 * k + 1) (Finset.Icc (8 * k + 2) N) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : 8 * k + 1 ∉ Finset.Icc (8 * k + 2) N := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
  change HasTwoValOverThree
    ((∑ m ∈ Finset.Icc (3 * k + 5 * k + 1) N, remTerm m) +
      padeGenTailCrossTerms M L σ (3 * k) (5 * k) N) (V_exp M L k)
  rw [hsplit, add_assoc]
  refine hasTwoValOverThree_add_div ?_ (divByTwoOverThree_add ?_ ?_)
  · -- Leading term m = 8 * k + 1 has exact 2-adic valuation V_exp M L k
    dsimp only [remTerm, q, z]
    obtain ⟨Ep, up, hup_odd, hup⟩ := prod_one_sub_q_pow_odd (d₁ := 3 * k) hM
      (fun r => (8 * k + 1) - 5 * k - 1 - r) (by
        intro r hr
        simp only [Finset.mem_range] at hr
        omega)
    refine ⟨Ep + V_exp M L k, (-1 : ℤ) ^ (3 * k) * σ ^ (8 * k + 1) * up,
      Odd.mul (Odd.mul (Odd.pow (by decide : Odd (-1 : ℤ))) (Odd.pow (odd_of_pm_one hσ))) hup_odd, ?_⟩
    have hqpow : ((2 / 3 : ℚ) ^ M) ^ (((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 +
          3 * k * (5 * k)) * ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ (8 * k + 1) =
        (σ : ℚ) ^ (8 * k + 1) * ((2 : ℚ) ^ (V_exp M L k) / (3 : ℚ) ^ (V_exp M L k)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have hmul : (2 / 3 : ℚ) ^ (M * (((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 +
            3 * k * (5 * k))) * (2 / 3 : ℚ) ^ (L * (8 * k + 1)) =
          (2 / 3 : ℚ) ^ (V_exp M L k) := by
        rw [← pow_add, lead_rem_q_exp_eq k]
        rfl
      calc (2 / 3 : ℚ) ^ (M * (((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 +
              3 * k * (5 * k))) * ((σ : ℚ) ^ (8 * k + 1) * (2 / 3 : ℚ) ^ (L * (8 * k + 1)))
          = (σ : ℚ) ^ (8 * k + 1) *
            ((2 / 3 : ℚ) ^ (M * (((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 +
              3 * k * (5 * k))) * (2 / 3 : ℚ) ^ (L * (8 * k + 1))) := by ring
        _ = (σ : ℚ) ^ (8 * k + 1) * (2 / 3 : ℚ) ^ (V_exp M L k) := by rw [hmul]
        _ = (σ : ℚ) ^ (8 * k + 1) * ((2 : ℚ) ^ (V_exp M L k) / (3 : ℚ) ^ (V_exp M L k)) := by
            rw [div_pow]
    have h3ne : (3 : ℚ) ^ (V_exp M L k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrearr : (-1 : ℚ) ^ (3 * k) *
        ((2 / 3 : ℚ) ^ M) ^ (((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 +
          3 * k * (5 * k)) *
        (∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (8 * k + 1 - 5 * k - 1 - r))) *
        ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ (8 * k + 1) =
        (-1 : ℚ) ^ (3 * k) *
        (((2 / 3 : ℚ) ^ M) ^ (((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 +
          3 * k * (5 * k)) * ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ (8 * k + 1)) *
        (∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (8 * k + 1 - 5 * k - 1 - r))) := by
      ring
    rw [hrearr, hqpow, pow_add (3 : ℚ)]
    push_cast
    calc (3 : ℚ) ^ Ep * (3 : ℚ) ^ (V_exp M L k) *
          ((-1 : ℚ) ^ (3 * k) *
            ((σ : ℚ) ^ (8 * k + 1) * ((2 : ℚ) ^ (V_exp M L k) / (3 : ℚ) ^ (V_exp M L k))) *
            ∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (8 * k + 1 - 5 * k - 1 - r)))
        = (2 : ℚ) ^ (V_exp M L k) * ((-1 : ℚ) ^ (3 * k) * (σ : ℚ) ^ (8 * k + 1)) *
          ((3 : ℚ) ^ Ep *
            ∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (8 * k + 1 - 5 * k - 1 - r))) *
          ((3 : ℚ) ^ (V_exp M L k) / (3 : ℚ) ^ (V_exp M L k)) := by ring
      _ = (2 : ℚ) ^ (V_exp M L k) * ((-1 : ℚ) ^ (3 * k) * (σ : ℚ) ^ (8 * k + 1) * (up : ℚ)) := by
          rw [hup, div_self h3ne]
          ring
  · -- Remaining remainder terms m ∈ [8 * k + 2, N] have 2-adic valuation ≥ V_exp M L k + 1
    refine divByTwoOverThree_sum _ _ _ ?_
    intro m hm
    simp only [Finset.mem_Icc] at hm
    dsimp only [remTerm, q, z]
    obtain ⟨Ep, up, _, hup⟩ := prod_one_sub_q_pow_odd (d₁ := 3 * k) hM
      (fun r => m - 5 * k - 1 - r) (by
        intro r hr
        simp only [Finset.mem_range] at hr
        omega)
    let em := M * ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k)) + L * m
    have hem : V_exp M L k + 1 ≤ em := by
      have hge := rem_q_exp_ge_lead hm.1
      unfold V_exp
      dsimp only [em]
      have h1 : M * ((55 * k ^ 2 + 5 * k) / 2) ≤
          M * ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k)) :=
        Nat.mul_le_mul_left M hge
      have h2 : L * (8 * k + 1) + 1 ≤ L * m := by nlinarith
      omega
    refine divByTwoOverThree_mono hem ?_
    refine ⟨Ep + em, (-1 : ℤ) ^ (3 * k) * σ ^ m * up, ?_⟩
    have hqpow : ((2 / 3 : ℚ) ^ M) ^ ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k)) *
        ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ m =
        (σ : ℚ) ^ m * ((2 : ℚ) ^ em / (3 : ℚ) ^ em) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have hmul : (2 / 3 : ℚ) ^ (M * ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k))) *
            (2 / 3 : ℚ) ^ (L * m) = (2 / 3 : ℚ) ^ em := by
        rw [← pow_add]
      calc (2 / 3 : ℚ) ^ (M * ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k))) *
              ((σ : ℚ) ^ m * (2 / 3 : ℚ) ^ (L * m))
          = (σ : ℚ) ^ m *
            ((2 / 3 : ℚ) ^ (M * ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k))) *
              (2 / 3 : ℚ) ^ (L * m)) := by ring
        _ = (σ : ℚ) ^ m * (2 / 3 : ℚ) ^ em := by rw [hmul]
        _ = (σ : ℚ) ^ m * ((2 : ℚ) ^ em / (3 : ℚ) ^ em) := by rw [div_pow]
    have h3ne : (3 : ℚ) ^ em ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrearr : (-1 : ℚ) ^ (3 * k) *
        ((2 / 3 : ℚ) ^ M) ^ ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k)) *
        (∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (m - 5 * k - 1 - r))) *
        ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ m =
        (-1 : ℚ) ^ (3 * k) *
        (((2 / 3 : ℚ) ^ M) ^ ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k)) *
          ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ m) *
        (∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (m - 5 * k - 1 - r))) := by ring
    rw [hrearr, hqpow, pow_add (3 : ℚ)]
    push_cast
    calc (3 : ℚ) ^ Ep * (3 : ℚ) ^ em *
          ((-1 : ℚ) ^ (3 * k) * ((σ : ℚ) ^ m * ((2 : ℚ) ^ em / (3 : ℚ) ^ em)) *
            ∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (m - 5 * k - 1 - r)))
        = (2 : ℚ) ^ em * ((-1 : ℚ) ^ (3 * k) * (σ : ℚ) ^ m) *
          ((3 : ℚ) ^ Ep *
            ∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (m - 5 * k - 1 - r))) *
          ((3 : ℚ) ^ em / (3 : ℚ) ^ em) := by ring
      _ = (2 : ℚ) ^ em * ((-1 : ℚ) ^ (3 * k) * (σ : ℚ) ^ m * (up : ℚ)) := by
          rw [hup, div_self h3ne]
          ring
  · -- Truncation cross-terms m ∈ [N + 1, N + 3 * k] have 2-adic valuation ≥ V_exp M L k + 1
    unfold padeGenTailCrossTerms
    refine divByTwoOverThree_sum _ _ _ ?_
    intro m hm
    simp only [Finset.mem_Icc] at hm
    rw [Finset.sum_mul]
    refine divByTwoOverThree_sum _ _ _ ?_
    intro j hj
    simp only [Finset.mem_Icc] at hj
    obtain ⟨cb, _, hcb⟩ := qBinom_denom_bound M (3 * k) j
    let emj := M * (j * (5 * k) + (m - j) * (m - j - 1) / 2) + L * m
    have hemj : V_exp M L k + 1 ≤ emj := by
      have hge := cross_q_exp_ge_lead (show 8 * k + 2 ≤ m by omega) hj.2
      unfold V_exp
      dsimp only [emj]
      have h1 : M * ((55 * k ^ 2 + 5 * k) / 2) ≤
          M * (j * (5 * k) + (m - j) * (m - j - 1) / 2) :=
        Nat.mul_le_mul_left M hge
      have h2 : L * (8 * k + 1) + 1 ≤ L * m := by nlinarith
      omega
    refine divByTwoOverThree_mono hemj ?_
    refine ⟨emj + M * (j * (3 * k - j)), (-1 : ℤ) ^ j * σ ^ m * cb, ?_⟩
    have hqpow : ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
        ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2) * ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ m =
        (σ : ℚ) ^ m * ((2 : ℚ) ^ emj / (3 : ℚ) ^ emj) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have hmul : (2 / 3 : ℚ) ^ (M * (j * (5 * k))) *
            (2 / 3 : ℚ) ^ (M * ((m - j) * (m - j - 1) / 2)) * (2 / 3 : ℚ) ^ (L * m) =
          (2 / 3 : ℚ) ^ emj := by
        rw [← pow_add, ← pow_add, ← mul_add]
      calc (2 / 3 : ℚ) ^ (M * (j * (5 * k))) *
              (2 / 3 : ℚ) ^ (M * ((m - j) * (m - j - 1) / 2)) *
              ((σ : ℚ) ^ m * (2 / 3 : ℚ) ^ (L * m))
          = (σ : ℚ) ^ m *
            ((2 / 3 : ℚ) ^ (M * (j * (5 * k))) *
              (2 / 3 : ℚ) ^ (M * ((m - j) * (m - j - 1) / 2)) * (2 / 3 : ℚ) ^ (L * m)) := by ring
        _ = (σ : ℚ) ^ m * (2 / 3 : ℚ) ^ emj := by rw [hmul]
        _ = (σ : ℚ) ^ m * ((2 : ℚ) ^ emj / (3 : ℚ) ^ emj) := by rw [div_pow]
    have h3ne : (3 : ℚ) ^ emj ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrearr : (-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
        qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
        ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2) * ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ m =
        (-1 : ℚ) ^ j *
        (((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
          ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2) * ((σ : ℚ) * (2 / 3 : ℚ) ^ L) ^ m) *
        qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j := by ring
    rw [hrearr, hqpow, pow_add (3 : ℚ)]
    push_cast
    calc (3 : ℚ) ^ emj * (3 : ℚ) ^ (M * (j * (3 * k - j))) *
          ((-1 : ℚ) ^ j * ((σ : ℚ) ^ m * ((2 : ℚ) ^ emj / (3 : ℚ) ^ emj)) *
            qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j)
        = (2 : ℚ) ^ emj * ((-1 : ℚ) ^ j * (σ : ℚ) ^ m) *
          ((3 : ℚ) ^ (M * (j * (3 * k - j))) * qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j) *
          ((3 : ℚ) ^ emj / (3 : ℚ) ^ emj) := by ring
      _ = (2 : ℚ) ^ emj * ((-1 : ℚ) ^ j * (σ : ℚ) ^ m * (cb : ℚ)) := by
          rw [← hcb, div_self h3ne]
          ring

private lemma int_isCoprime_two_pow_three_pow (a b : ℕ) :
    IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) := by
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  exact (h23.pow_left).pow_right

private lemma int_exact_two_val_cancel_three_pow {E v : ℕ} {X u : ℤ} (hu : Odd u)
    (heq : (3 : ℤ) ^ E * X = (2 : ℤ) ^ v * u) :
    ∃ u' : ℤ, Odd u' ∧ X = (2 : ℤ) ^ v * u' := by
  have hdvd : (2 : ℤ) ^ v ∣ (3 : ℤ) ^ E * X := ⟨u, heq⟩
  have hdvdX : (2 : ℤ) ^ v ∣ X := (int_isCoprime_two_pow_three_pow v E).dvd_of_dvd_mul_left hdvd
  obtain ⟨u', hu'⟩ := hdvdX
  refine ⟨u', ?_, hu'⟩
  have hmul : (2 : ℤ) ^ v * ((3 : ℤ) ^ E * u') = (2 : ℤ) ^ v * u := by
    rw [← heq, hu']
    ring
  have h2ne : (2 : ℤ) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
  have hu_eq : (3 : ℤ) ^ E * u' = u := mul_left_cancel₀ h2ne hmul
  rcases Int.even_or_odd u' with ⟨t, ht⟩ | hodd
  · exfalso
    have hev : Even u := by
      refine ⟨(3 : ℤ) ^ E * t, ?_⟩
      rw [← hu_eq, ht]
      ring
    exact (Int.not_even_iff_odd.mpr hu) hev
  · exact hodd

/-- Exact integer 2-adic valuation of the cleared general-argument golden-ratio Padé remainder:
`P_int M L σ k * S_int M L σ N - Q_int M L σ k * 3 ^ (S_exp M L N) = 2 ^ (V_exp M L k) * u`
with `Odd u`. -/
theorem tschakaloff_gen_pade_int_remainder_exact_val {M L k N : ℕ} {σ : ℤ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hσ : σ = 1 ∨ σ = -1) (hk : 1 ≤ k) (hN : 8 * k + 1 ≤ N) :
    ∃ u : ℤ, Odd u ∧
      P_int M L σ k * S_int M L σ N - Q_int M L σ k * (3 : ℤ) ^ (S_exp M L N) =
        (2 : ℤ) ^ (V_exp M L k) * u := by
  obtain ⟨E, u, hu_odd, hu⟩ := tschakaloff_gen_pade_remainder_exact_val hM hL hσ hk hN
  have hq : ((3 : ℤ) ^ E *
      (P_int M L σ k * S_int M L σ N - Q_int M L σ k * (3 : ℤ) ^ (S_exp M L N)) : ℚ) =
      ((2 : ℤ) ^ (V_exp M L k) * ((3 : ℤ) ^ (D_exp M L k + S_exp M L N) * u) : ℚ) := by
    push_cast
    rw [P_int_spec σ hL hk, Q_int_spec σ hk, S_int_spec M L σ N]
    calc (3 : ℚ) ^ E *
          ((3 : ℚ) ^ (D_exp M L k) * padeGenP M L σ (3 * k) (5 * k) *
            ((3 : ℚ) ^ (S_exp M L N) * tschakaloffGenPartialSum M L σ N) -
            (3 : ℚ) ^ (D_exp M L k) * padeGenQ M L σ (3 * k) (5 * k) * (3 : ℚ) ^ (S_exp M L N))
        = (3 : ℚ) ^ (D_exp M L k + S_exp M L N) *
          ((3 : ℚ) ^ E *
            (padeGenP M L σ (3 * k) (5 * k) * tschakaloffGenPartialSum M L σ N -
              padeGenQ M L σ (3 * k) (5 * k))) := by
          rw [pow_add]
          ring
      _ = (3 : ℚ) ^ (D_exp M L k + S_exp M L N) * ((2 : ℚ) ^ (V_exp M L k) * (u : ℚ)) := by rw [hu]
      _ = (2 : ℚ) ^ (V_exp M L k) * ((3 : ℚ) ^ (D_exp M L k + S_exp M L N) * (u : ℚ)) := by ring
  have hint : (3 : ℤ) ^ E *
      (P_int M L σ k * S_int M L σ N - Q_int M L σ k * (3 : ℤ) ^ (S_exp M L N)) =
      (2 : ℤ) ^ (V_exp M L k) * ((3 : ℤ) ^ (D_exp M L k + S_exp M L N) * u) := by
    exact_mod_cast hq
  exact int_exact_two_val_cancel_three_pow
    (Odd.mul (Odd.pow (by decide : Odd (3 : ℤ))) hu_odd) hint

/-- **General-Argument Golden-Ratio Padé Determinant Non-Vanishing**:
For every `1 ≤ M`, `1 ≤ L`, `σ ∈ {-1, 1}`, and `1 ≤ k`, the consecutive Padé approximants are
linearly independent:
`P_int M L σ k * Q_int M L σ (k + 1) - P_int M L σ (k + 1) * Q_int M L σ k ≠ 0`. -/
theorem tschakaloff_gen_pade_det_ne_zero {M L k : ℕ} {σ : ℤ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hσ : σ = 1 ∨ σ = -1) (hk : 1 ≤ k) :
    P_int M L σ k * Q_int M L σ (k + 1) - P_int M L σ (k + 1) * Q_int M L σ k ≠ 0 := by
  let N := 8 * (k + 1) + 1
  obtain ⟨u₁, hu₁_odd, hu₁⟩ :=
    tschakaloff_gen_pade_int_remainder_exact_val hM hL hσ hk (by omega : 8 * k + 1 ≤ N)
  obtain ⟨u₂, _, hu₂⟩ :=
    tschakaloff_gen_pade_int_remainder_exact_val hM hL hσ (by omega : 1 ≤ k + 1) (le_refl N)
  have hdet : (3 : ℤ) ^ (S_exp M L N) *
      (P_int M L σ k * Q_int M L σ (k + 1) - P_int M L σ (k + 1) * Q_int M L σ k) =
      P_int M L σ (k + 1) * (P_int M L σ k * S_int M L σ N - Q_int M L σ k * (3 : ℤ) ^ (S_exp M L N)) -
      P_int M L σ k * (P_int M L σ (k + 1) * S_int M L σ N - Q_int M L σ (k + 1) * (3 : ℤ) ^ (S_exp M L N)) := by
    ring
  rw [hu₁, hu₂] at hdet
  have hv_lt : V_exp M L k < V_exp M L (k + 1) := V_exp_strictMono hM (Nat.lt_succ_self k)
  have hv_split : (2 : ℤ) ^ (V_exp M L (k + 1)) =
      (2 : ℤ) ^ (V_exp M L k) * (2 : ℤ) ^ (V_exp M L (k + 1) - V_exp M L k) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hv_lt)]
  rw [hv_split] at hdet
  have hfac : (3 : ℤ) ^ (S_exp M L N) *
      (P_int M L σ k * Q_int M L σ (k + 1) - P_int M L σ (k + 1) * Q_int M L σ k) =
      (2 : ℤ) ^ (V_exp M L k) *
        (P_int M L σ (k + 1) * u₁ -
          P_int M L σ k * (2 : ℤ) ^ (V_exp M L (k + 1) - V_exp M L k) * u₂) := by
    linarith
  have hodd_rhs : Odd (P_int M L σ (k + 1) * u₁ -
      P_int M L σ k * (2 : ℤ) ^ (V_exp M L (k + 1) - V_exp M L k) * u₂) := by
    have h1 : Odd (P_int M L σ (k + 1) * u₁) := Odd.mul (P_int_odd σ hL (by omega)) hu₁_odd
    have h2 : Even (P_int M L σ k * (2 : ℤ) ^ (V_exp M L (k + 1) - V_exp M L k) * u₂) := by
      have hdvd : (2 : ℤ) ∣ (2 : ℤ) ^ (V_exp M L (k + 1) - V_exp M L k) :=
        dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨P_int M L σ k * t * u₂, ?_⟩
      rw [ht]
      ring
    rw [sub_eq_add_neg]
    exact Odd.add_even h1 (Even.neg h2)
  intro hzero
  rw [hzero, mul_zero] at hfac
  have h2ne : (2 : ℤ) ^ (V_exp M L k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hinner0 : P_int M L σ (k + 1) * u₁ -
      P_int M L σ k * (2 : ℤ) ^ (V_exp M L (k + 1) - V_exp M L k) * u₂ = 0 := by
    rcases mul_eq_zero.mp hfac.symm with h | h
    · exact absurd h h2ne
    · exact h
  rw [hinner0] at hodd_rhs
  exact (Int.not_even_iff_odd.mpr hodd_rhs) ⟨0, rfl⟩

private lemma linear_form_exact_val_of_cong {M L k N : ℕ} {σ : ℤ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hσ : σ = 1 ∨ σ = -1) (hk : 1 ≤ k) (hN : 8 * k + 1 ≤ N)
    {A : ℤ} {B : ℕ} (hB : Odd B)
    (hcong : (2 : ℤ) ^ (V_exp M L k + 1) ∣
      ((B : ℤ) * S_int M L σ N - A * (3 : ℤ) ^ (S_exp M L N))) :
    P_int M L σ k * A - Q_int M L σ k * (B : ℤ) ≠ 0 ∧
      (2 : ℤ) ^ (V_exp M L k) ∣ (P_int M L σ k * A - Q_int M L σ k * (B : ℤ)) := by
  obtain ⟨u, hu_odd, hu⟩ := tschakaloff_gen_pade_int_remainder_exact_val hM hL hσ hk hN
  obtain ⟨w, hw⟩ := hcong
  have hid : (3 : ℤ) ^ (S_exp M L N) * (P_int M L σ k * A - Q_int M L σ k * (B : ℤ)) =
      (B : ℤ) * (P_int M L σ k * S_int M L σ N - Q_int M L σ k * (3 : ℤ) ^ (S_exp M L N)) -
      P_int M L σ k * ((B : ℤ) * S_int M L σ N - A * (3 : ℤ) ^ (S_exp M L N)) := by
    ring
  rw [hu, hw, pow_succ] at hid
  have hfac : (3 : ℤ) ^ (S_exp M L N) * (P_int M L σ k * A - Q_int M L σ k * (B : ℤ)) =
      (2 : ℤ) ^ (V_exp M L k) * ((B : ℤ) * u - 2 * (P_int M L σ k * w)) := by
    linarith
  have hB_int : Odd (B : ℤ) := by
    obtain ⟨r, hr⟩ := hB
    exact ⟨(r : ℤ), by omega⟩
  have hodd : Odd ((B : ℤ) * u - 2 * (P_int M L σ k * w)) := by
    rw [sub_eq_add_neg]
    exact Odd.add_even (Odd.mul hB_int hu_odd) (Even.neg (even_two_mul _))
  obtain ⟨u', hu'_odd, hu'⟩ := int_exact_two_val_cancel_three_pow hodd hfac
  refine ⟨?_, ⟨u', hu'⟩⟩
  intro h0
  rw [h0] at hu'
  have h2ne : (2 : ℤ) ^ (V_exp M L k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hu'0 : u' = 0 := by
    rcases mul_eq_zero.mp hu'.symm with h | h
    · exact absurd h h2ne
    · exact h
  rw [hu'0] at hu'_odd
  exact (Int.not_even_iff_odd.mpr hu'_odd) ⟨0, rfl⟩

private lemma linear_form_abs_le {M L k : ℕ} {σ : ℤ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hk : 1 ≤ k) (hσ : σ = 1 ∨ σ = -1) (A : ℤ) (B : ℕ) :
    |P_int M L σ k * A - Q_int M L σ k * (B : ℤ)| ≤
      180 * (|A| + (B : ℤ)) * (3 : ℤ) ^ (D_exp M L k) := by
  have hP := P_int_abs_le hM hL hk hσ
  have hQ := Q_int_abs_le hM hL hk hσ
  have h3 : (0 : ℤ) ≤ (3 : ℤ) ^ (D_exp M L k) := pow_nonneg (by omega) _
  have hB : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg B
  have hA : (0 : ℤ) ≤ |A| := abs_nonneg A
  calc |P_int M L σ k * A - Q_int M L σ k * (B : ℤ)|
      ≤ |P_int M L σ k * A| + |Q_int M L σ k * (B : ℤ)| := abs_sub _ _
    _ = |P_int M L σ k| * |A| + |Q_int M L σ k| * (B : ℤ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hB]
    _ ≤ (60 * (3 : ℤ) ^ (D_exp M L k)) * |A| + (180 * (3 : ℤ) ^ (D_exp M L k)) * (B : ℤ) :=
        add_le_add (mul_le_mul_of_nonneg_right hP hA) (mul_le_mul_of_nonneg_right hQ hB)
    _ ≤ 180 * (|A| + (B : ℤ)) * (3 : ℤ) ^ (D_exp M L k) := by nlinarith

/-- **General-Argument Golden-Ratio Tschakaloff Padé 2-Adic Irrationality Theorem (Zero Logs, Tail-Robust)**:
For EVERY `M ≥ 1`, `L ≥ 1`, `σ ∈ {-1, 1}`, `A : ℤ`, odd `B : ℕ`, and tail threshold `N₀ : ℕ`,
it is impossible that `2 ^ (S_exp M L N) ∣ (B * S_int M L σ N - A * 3 ^ (S_exp M L N))` for all
`N ≥ N₀`. -/
theorem tschakaloff_general_z_2adic_irrational {M L : ℕ} {σ : ℤ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hσ : σ = 1 ∨ σ = -1)
    (A : ℤ) (B : ℕ) (hB : Odd B) (N₀ : ℕ)
    (hall : ∀ N ≥ N₀, (2 : ℤ) ^ (S_exp M L N) ∣
      ((B : ℤ) * S_int M L σ N - A * (3 : ℤ) ^ (S_exp M L N))) :
    False := by
  let H : ℕ := (180 * (A.natAbs + B)) ^ 2 + 1
  let k : ℕ := H + N₀ + 1
  have hk : 1 ≤ k := by omega
  let N : ℕ := 8 * k + 1
  have hN_ge : N₀ ≤ N := by omega
  have hS_ge : V_exp M L k + 1 ≤ S_exp M L N := by
    have htri : N * (N - 1) / 2 = 32 * k ^ 2 + 4 * k := by
      have : N * (N - 1) = 2 * (32 * k ^ 2 + 4 * k) := by
        dsimp only [N]
        simp only [Nat.add_sub_cancel]
        ring
      rw [this]
      omega
    have hV2 := two_mul_V_exp M L k
    have hS2 : 2 * S_exp M L N = M * (64 * k ^ 2 + 8 * k) + 2 * L * (8 * k + 1) := by
      unfold S_exp
      rw [htri]
      dsimp only [N]
      ring
    nlinarith
  have hcong : (2 : ℤ) ^ (V_exp M L k + 1) ∣
      ((B : ℤ) * S_int M L σ N - A * (3 : ℤ) ^ (S_exp M L N)) :=
    dvd_trans (pow_dvd_pow 2 hS_ge) (hall N hN_ge)
  obtain ⟨hL_ne, hL_dvd⟩ := linear_form_exact_val_of_cong hM hL hσ hk (le_refl N) hB hcong
  have hL_ge : (2 : ℤ) ^ (V_exp M L k) ≤ |P_int M L σ k * A - Q_int M L σ k * (B : ℤ)| := by
    obtain ⟨t, ht⟩ := hL_dvd
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0, mul_zero] at ht
      exact hL_ne ht
    have ht1 : (1 : ℤ) ≤ |t| := Int.one_le_abs ht_ne
    rw [ht, abs_mul, abs_of_nonneg (pow_nonneg (by omega) _)]
    calc (2 : ℤ) ^ (V_exp M L k) = (2 : ℤ) ^ (V_exp M L k) * 1 := (mul_one _).symm
      _ ≤ (2 : ℤ) ^ (V_exp M L k) * |t| :=
          mul_le_mul_of_nonneg_left ht1 (pow_nonneg (by omega) _)
  have hL_le := linear_form_abs_le hM hL hk hσ A B
  have hineq_int : (2 : ℤ) ^ (V_exp M L k) ≤
      180 * (|A| + (B : ℤ)) * (3 : ℤ) ^ (D_exp M L k) := le_trans hL_ge hL_le
  have hineq_nat : 2 ^ (V_exp M L k) ≤ (180 * (A.natAbs + B)) * 3 ^ (D_exp M L k) := by
    have hA_eq : |A| = (A.natAbs : ℤ) := Int.abs_eq_natAbs A
    rw [hA_eq] at hineq_int
    exact_mod_cast hineq_int
  have hsq : 2 ^ (2 * V_exp M L k) ≤ H * 3 ^ (2 * D_exp M L k) := by
    have h1 : (2 ^ (V_exp M L k)) ^ 2 ≤ ((180 * (A.natAbs + B)) * 3 ^ (D_exp M L k)) ^ 2 :=
      Nat.pow_le_pow_left hineq_nat 2
    rw [← pow_mul, mul_comm (V_exp M L k) 2, mul_pow, ← pow_mul, mul_comm (D_exp M L k) 2] at h1
    have hH : (180 * (A.natAbs + B)) ^ 2 ≤ H := by omega
    exact le_trans h1 (Nat.mul_le_mul_right _ hH)
  -- Zero-log numerical inequalities: 2 * 3^34 ≤ 2^55 and 3^10 ≤ 2^16
  have h55 : 2 * 3 ^ 34 ≤ 2 ^ 55 := by norm_num
  have h310 : 3 ^ 10 ≤ 2 ^ 16 := by norm_num
  have hV_lb : 55 * (M * k ^ 2) + 16 * (L * k) ≤ 2 * V_exp M L k := by
    rw [two_mul_V_exp M L k]
    nlinarith
  have hD_ub : 2 * D_exp M L k ≤ 34 * (M * k ^ 2) + 10 * (L * k) := by
    unfold D_exp
    have hk2 : k ≤ 17 * k ^ 2 := by nlinarith
    have hsub : 2 * (M * (17 * k ^ 2 - k)) ≤ 34 * (M * k ^ 2) := by
      have : 17 * k ^ 2 - k ≤ 17 * k ^ 2 := Nat.sub_le _ _
      nlinarith
    nlinarith
  have hlhs : 2 ^ (M * k ^ 2) * (3 ^ (34 * (M * k ^ 2) + 10 * (L * k))) ≤ 2 ^ (2 * V_exp M L k) := by
    rw [pow_add 3, pow_mul 3 34, pow_mul 3 10]
    calc 2 ^ (M * k ^ 2) * ((3 ^ 34) ^ (M * k ^ 2) * (3 ^ 10) ^ (L * k))
        = (2 * 3 ^ 34) ^ (M * k ^ 2) * (3 ^ 10) ^ (L * k) := by rw [← mul_assoc, ← mul_pow]
      _ ≤ (2 ^ 55) ^ (M * k ^ 2) * (2 ^ 16) ^ (L * k) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h55 _) (Nat.pow_le_pow_left h310 _)
      _ = 2 ^ (55 * (M * k ^ 2) + 16 * (L * k)) := by rw [← pow_mul, ← pow_mul, ← pow_add]
      _ ≤ 2 ^ (2 * V_exp M L k) := Nat.pow_le_pow_right (by omega) hV_lb
  have hrhs : 3 ^ (2 * D_exp M L k) ≤ 3 ^ (34 * (M * k ^ 2) + 10 * (L * k)) :=
    Nat.pow_le_pow_right (by omega) hD_ub
  have hcomb : 2 ^ (M * k ^ 2) * 3 ^ (34 * (M * k ^ 2) + 10 * (L * k)) ≤
      H * 3 ^ (34 * (M * k ^ 2) + 10 * (L * k)) :=
    le_trans hlhs (le_trans hsq (Nat.mul_le_mul_left H hrhs))
  have hcancel : 2 ^ (M * k ^ 2) ≤ H :=
    Nat.le_of_mul_le_mul_right hcomb (by positivity)
  have hgt : H < 2 ^ (M * k ^ 2) := by
    have hk_le : k ≤ M * k ^ 2 := by nlinarith
    have hH_lt : H < 2 ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    exact lt_of_lt_of_le hH_lt (Nat.pow_le_pow_right (by omega) hk_le)
  omega

/-- **General-Argument Golden-Ratio Tschakaloff Padé Effective Finite-Scale Height Lower Bound**:
For EVERY `M ≥ 1`, `L ≥ 1`, `σ ∈ {-1, 1}`, `k ≥ 1`, `N ≥ 8 * k + 1`, `A : ℤ`, and odd `B : ℕ`
agreeing with `T_q(σ * (2 / 3) ^ L)` modulo `2 ^ (V_exp M L k + 1)`, we have the sharp same-scale
effective lower bound
`(2 : ℝ) ^ (V_exp M L k) ≤ ((|A| + (B : ℤ) : ℤ) : ℝ) * 180 * (3 : ℝ) ^ (D_exp M L k)`. -/
theorem tschakaloff_general_z_effective_height_bound {M L k N : ℕ} {σ : ℤ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hσ : σ = 1 ∨ σ = -1) (hk : 1 ≤ k)
    (hN : 8 * k + 1 ≤ N)
    (A : ℤ) (B : ℕ) (hB : Odd B)
    (hcong : (2 : ℤ) ^ (V_exp M L k + 1) ∣
      ((B : ℤ) * S_int M L σ N - A * (3 : ℤ) ^ (S_exp M L N))) :
    (2 : ℝ) ^ (V_exp M L k) ≤
      ((|A| + (B : ℤ) : ℤ) : ℝ) * 180 * (3 : ℝ) ^ (D_exp M L k) := by
  obtain ⟨hL_ne, hL_dvd⟩ :=
    linear_form_exact_val_of_cong hM hL hσ hk hN hB hcong
  have hL_ge : (2 : ℤ) ^ (V_exp M L k) ≤ |P_int M L σ k * A - Q_int M L σ k * (B : ℤ)| := by
    obtain ⟨t, ht⟩ := hL_dvd
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0, mul_zero] at ht
      exact hL_ne ht
    have ht1 : (1 : ℤ) ≤ |t| := Int.one_le_abs ht_ne
    rw [ht, abs_mul, abs_of_nonneg (pow_nonneg (by omega) _)]
    calc (2 : ℤ) ^ (V_exp M L k) = (2 : ℤ) ^ (V_exp M L k) * 1 := (mul_one _).symm
      _ ≤ (2 : ℤ) ^ (V_exp M L k) * |t| :=
          mul_le_mul_of_nonneg_left ht1 (pow_nonneg (by omega) _)
  have hL_le := linear_form_abs_le hM hL hk hσ A B
  have hint : (2 : ℤ) ^ (V_exp M L k) ≤ (|A| + (B : ℤ)) * 180 * (3 : ℤ) ^ (D_exp M L k) := by
    linarith
  exact_mod_cast hint

/-! ## Section 2: General Eventually-Quadratic `{g₁, g₂}` Gap-Word Exclusion -/

/-- Exact rational geometric-series constant for a constant-gap `g` block:
`alphaGap g = -3^(g - 1) / (3^g - 2^g)`. -/
def alphaGap (g : ℕ) : ℚ :=
  -((3 : ℚ) ^ (g - 1)) / ((3 : ℚ) ^ g - (2 : ℚ) ^ g)

private lemma three_pow_sub_two_pow_pos {g : ℕ} (hg : 1 ≤ g) :
    (0 : ℚ) < (3 : ℚ) ^ g - (2 : ℚ) ^ g := by
  have hlt : (2 : ℚ) ^ g < (3 : ℚ) ^ g :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  linarith

private lemma three_pow_sub_two_pow_ne_zero {g : ℕ} (hg : 1 ≤ g) :
    ((3 : ℚ) ^ g - (2 : ℚ) ^ g) ≠ 0 :=
  ne_of_gt (three_pow_sub_two_pow_pos hg)

private lemma geom_block_sum {g L : ℕ} (hg : 1 ≤ g) :
    -(1 / 3 : ℚ) * (∑ i ∈ Finset.range L, ((2 / 3 : ℚ) ^ g) ^ i) =
      alphaGap g * (1 - ((2 / 3 : ℚ) ^ g) ^ L) := by
  have hr : (2 / 3 : ℚ) ^ g ≠ 1 := by
    have hlt : (2 / 3 : ℚ) ^ g < 1 := by
      have h1 : (2 / 3 : ℚ) ^ g < 1 ^ g :=
        pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
      simpa using h1
    exact ne_of_lt hlt
  have hgeom : ∑ i ∈ Finset.range L, ((2 / 3 : ℚ) ^ g) ^ i =
      (1 - ((2 / 3 : ℚ) ^ g) ^ L) / (1 - (2 / 3 : ℚ) ^ g) := by
    have h := geom_sum_eq hr L
    rw [h]
    have hne : (2 / 3 : ℚ) ^ g - 1 ≠ 0 := sub_ne_zero.mpr hr
    have hne' : 1 - (2 / 3 : ℚ) ^ g ≠ 0 := sub_ne_zero.mpr hr.symm
    field_simp [hne, hne']
    ring
  rw [hgeom]
  unfold alphaGap
  have hden1 : 1 - (2 / 3 : ℚ) ^ g ≠ 0 := sub_ne_zero.mpr hr.symm
  have hden2 : (3 : ℚ) ^ g - (2 : ℚ) ^ g ≠ 0 := three_pow_sub_two_pow_ne_zero hg
  have h3g : (3 : ℚ) ^ g = (3 : ℚ) ^ (g - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel hg]
  have h3ne : (3 : ℚ) ^ g ≠ 0 := pow_ne_zero g (by norm_num)
  have h1g : 1 - (2 / 3 : ℚ) ^ g = ((3 : ℚ) ^ g - (2 : ℚ) ^ g) / (3 : ℚ) ^ g := by
    rw [div_pow]
    field_simp [h3ne]
  rw [h1g]
  field_simp [hden2, h3ne]
  rw [h3g]
  ring

private lemma block_T_formula {T : ℕ → ℕ} {a b g : ℕ} (hg : 1 ≤ g)
    (hstep : ∀ n, a ≤ n → n < b → T (n + 1) - T n = g) :
    ∀ i, i ≤ b - a → T (a + i) = T a + i * g := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hlt : a + r < b := by omega
    have hge : a ≤ a + r := by omega
    have hdiff := hstep (a + r) hge hlt
    have hTle : T (a + r) ≤ T (a + r + 1) := by omega
    have hprev := ih (by omega)
    rw [show a + (r + 1) = a + r + 1 by omega, add_mul, one_mul]
    omega

private lemma block_sum_identity {T : ℕ → ℕ} {a b g : ℕ} (hab : a ≤ b) (hg : 1 ≤ g)
    (hstep : ∀ n, a ≤ n → n < b → T (n + 1) - T n = g) :
    -(1 / 3 : ℚ) * (∑ n ∈ Finset.Ico a b, (2 / 3 : ℚ) ^ (T n)) =
      alphaGap g * ((2 / 3 : ℚ) ^ (T a) - (2 / 3 : ℚ) ^ (T b)) := by
  have hT := block_T_formula hg hstep
  have hsum : ∑ n ∈ Finset.Ico a b, (2 / 3 : ℚ) ^ (T n) =
      (2 / 3 : ℚ) ^ (T a) * ∑ i ∈ Finset.range (b - a), ((2 / 3 : ℚ) ^ g) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun n => n - a) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
      dsimp only at h
      omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range] at hi
      refine ⟨a + i, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Ico]
      omega
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      have hTi := hT (n - a) (by omega)
      rw [Nat.add_sub_cancel' hn.1] at hTi
      rw [hTi, pow_add, ← pow_mul, mul_comm (n - a) g]
  rw [hsum]
  have hTb : T b = T a + (b - a) * g := by
    have := hT (b - a) le_rfl
    rwa [Nat.add_sub_cancel' hab] at this
  have hgeom := geom_block_sum (L := b - a) hg
  calc -(1 / 3 : ℚ) * ((2 / 3 : ℚ) ^ (T a) * ∑ i ∈ Finset.range (b - a), ((2 / 3 : ℚ) ^ g) ^ i)
      = (2 / 3 : ℚ) ^ (T a) *
          (-(1 / 3 : ℚ) * ∑ i ∈ Finset.range (b - a), ((2 / 3 : ℚ) ^ g) ^ i) := by ring
    _ = (2 / 3 : ℚ) ^ (T a) * (alphaGap g * (1 - ((2 / 3 : ℚ) ^ g) ^ (b - a))) := by rw [hgeom]
    _ = alphaGap g * ((2 / 3 : ℚ) ^ (T a) - (2 / 3 : ℚ) ^ (T a) * ((2 / 3 : ℚ) ^ g) ^ (b - a)) := by
        ring
    _ = alphaGap g * ((2 / 3 : ℚ) ^ (T a) - (2 / 3 : ℚ) ^ (T b)) := by
        rw [← pow_mul, mul_comm g (b - a), ← pow_add, ← hTb]

private lemma alternating_gap_parity {g₁ g₂ : ℕ} {g : ℕ → ℕ}
    (hg : ∀ k, g k = g₁ ∨ g k = g₂) (halt : ∀ k, g (k + 1) ≠ g k) :
    ∀ k, g k = if k % 2 = 0 then g 0 else g 1 := by
  intro k
  induction k with
  | zero => simp
  | succ r ih =>
    have hne := halt r
    have h0 := hg 0
    have h1 := hg 1
    have h01 : g 1 ≠ g 0 := halt 0
    have hr1 := hg (r + 1)
    by_cases hmod : r % 2 = 0
    · have hmod1 : (r + 1) % 2 = 1 := by omega
      simp only [hmod, ↓reduceIte] at ih
      simp only [hmod1, one_ne_zero, ↓reduceIte]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases hr1 with hr1 | hr1 <;> omega
    · have hmod1 : (r + 1) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte] at ih
      simp only [hmod1, ↓reduceIte]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases hr1 with hr1 | hr1 <;> omega

private lemma alternating_alpha_diff_general {g₁ g₂ : ℕ} {g : ℕ → ℕ}
    (hg : ∀ k, g k = g₁ ∨ g k = g₂) (halt : ∀ k, g (k + 1) ≠ g k) (k : ℕ) :
    alphaGap (g (k + 1)) - alphaGap (g k) =
      -((-1 : ℚ) ^ (k + 1) * (alphaGap (g 1) - alphaGap (g 0))) := by
  have h1 := alternating_gap_parity hg halt k
  have h2 := alternating_gap_parity hg halt (k + 1)
  by_cases hmod : k % 2 = 0
  · have hmod1 : (k + 1) % 2 = 1 := by omega
    have hpow : (-1 : ℚ) ^ (k + 1) = -1 := by
      obtain ⟨r, hr⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
      rw [hr, pow_succ, pow_mul]
      norm_num
    simp only [hmod, ↓reduceIte, hmod1, one_ne_zero] at h1 h2
    rw [h1, h2, hpow]
    ring
  · have hmod1 : (k + 1) % 2 = 0 := by omega
    have hpow : (-1 : ℚ) ^ (k + 1) = 1 := by
      obtain ⟨r, hr⟩ : ∃ r, k + 1 = 2 * r := ⟨(k + 1) / 2, by omega⟩
      rw [hr, pow_mul]
      norm_num
    simp only [hmod, ↓reduceIte, hmod1] at h1 h2
    rw [h1, h2, hpow]
    ring

/-- **General `{g₁, g₂}` Exact 2-Adic Telescoping Identity**:
For ANY distinct `1 ≤ g₁`, `1 ≤ g₂` (`g₁ ≠ g₂`) and any alternating `{g₁, g₂}` gap word with
strictly increasing run-transition indices `x : ℕ → ℕ` (`x 0 = 0`, `T 0 = 0`). -/
theorem general_two_gap_telescoping_identity {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    {T x g : ℕ → ℕ} (hT0 : T 0 = 0) (hx0 : x 0 = 0)
    (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k) :
    ∀ m : ℕ,
      -(1 / 3 : ℚ) * (∑ n ∈ Finset.range (x m), ((2 / 3 : ℚ) ^ (T n))) =
        alphaGap (g 0) -
          (alphaGap (g 1) - alphaGap (g 0)) *
            (∑ k ∈ Finset.Ico 1 m, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k))) -
          alphaGap (g (m - 1)) * (2 / 3 : ℚ) ^ (T (x m)) := by
  intro m
  induction m with
  | zero =>
    simp [hx0, hT0]
  | succ m ih =>
    have hxle : x m ≤ x (m + 1) := le_of_lt (hx_mono (Nat.lt_succ_self m))
    have hsplit : ∑ n ∈ Finset.range (x (m + 1)), (2 / 3 : ℚ) ^ (T n) =
        (∑ n ∈ Finset.range (x m), (2 / 3 : ℚ) ^ (T n)) +
          ∑ n ∈ Finset.Ico (x m) (x (m + 1)), (2 / 3 : ℚ) ^ (T n) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) hxle).symm
    have hgm : 1 ≤ g m := by
      rcases hg m with h | h <;> omega
    have hblk := block_sum_identity hxle hgm (hstep m)
    rw [hsplit, mul_add, ih, hblk]
    cases m with
    | zero =>
      simp [hx0, hT0]
      ring
    | succ j =>
      have hIco : Finset.Ico 1 (j + 2) = insert (j + 1) (Finset.Ico 1 (j + 1)) := by
        ext r
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem : j + 1 ∉ Finset.Ico 1 (j + 1) := by simp
      rw [hIco, Finset.sum_insert hnotmem]
      have hdiff := alternating_alpha_diff_general hg halt j
      simp only [Nat.add_sub_cancel]
      linear_combination (2 / 3 : ℚ) ^ (T (x (j + 1))) * hdiff

private lemma alphaGap_diff_exact_two_val {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    (hne : g₁ ≠ g₂) :
    ∃ (s : ℤ) (u : ℕ), (s = 1 ∨ s = -1) ∧ Odd u ∧
      (((3 : ℤ) ^ g₁ - (2 : ℤ) ^ g₁ : ℤ) : ℚ) * (((3 : ℤ) ^ g₂ - (2 : ℤ) ^ g₂ : ℤ) : ℚ) *
        (alphaGap g₂ - alphaGap g₁) =
        (s : ℚ) * (2 : ℚ) ^ (min g₁ g₂) * (u : ℚ) := by
  have h1 : ((3 : ℚ) ^ g₁ - (2 : ℚ) ^ g₁) ≠ 0 := three_pow_sub_two_pow_ne_zero hg₁
  have h2 : ((3 : ℚ) ^ g₂ - (2 : ℚ) ^ g₂) ≠ 0 := three_pow_sub_two_pow_ne_zero hg₂
  have hnum : (((3 : ℤ) ^ g₁ - (2 : ℤ) ^ g₁ : ℤ) : ℚ) * (((3 : ℤ) ^ g₂ - (2 : ℤ) ^ g₂ : ℤ) : ℚ) *
      (alphaGap g₂ - alphaGap g₁) =
      (3 : ℚ) ^ (g₂ - 1) * (2 : ℚ) ^ g₁ - (3 : ℚ) ^ (g₁ - 1) * (2 : ℚ) ^ g₂ := by
    unfold alphaGap
    push_cast
    have hp1 : (3 : ℚ) ^ g₁ = (3 : ℚ) ^ (g₁ - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel hg₁]
    have hp2 : (3 : ℚ) ^ g₂ = (3 : ℚ) ^ (g₂ - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel hg₂]
    field_simp [h1, h2]
    rw [hp1, hp2]
    ring
  rw [hnum]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- g₁ < g₂
    have hmin : min g₁ g₂ = g₁ := min_eq_left (le_of_lt hlt)
    have hΔ : 1 ≤ g₂ - g₁ := by omega
    have h32 : 2 ^ (g₂ - g₁) ≤ 3 ^ (g₂ - g₁) := Nat.pow_le_pow_left (by omega) _
    refine ⟨1, 3 ^ (g₁ - 1) * (3 ^ (g₂ - g₁) - 2 ^ (g₂ - g₁)), Or.inl rfl, ?_, ?_⟩
    · have hodd_diff : Odd (3 ^ (g₂ - g₁) - 2 ^ (g₂ - g₁)) := by
        have h3 : Odd (3 ^ (g₂ - g₁)) := Odd.pow (by decide : Odd 3)
        have h2 : Even (2 ^ (g₂ - g₁)) := by
          obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (g₂ - g₁) := dvd_pow_self 2 (by omega)
          exact ⟨t, by omega⟩
        obtain ⟨a, ha⟩ := h3
        obtain ⟨b, hb⟩ := h2
        refine ⟨a - b, ?_⟩
        omega
      exact Odd.mul (Odd.pow (by decide : Odd 3)) hodd_diff
    · rw [hmin]
      push_cast [Nat.cast_sub h32]
      have hg2_3 : (3 : ℚ) ^ (g₂ - 1) = (3 : ℚ) ^ (g₁ - 1) * (3 : ℚ) ^ (g₂ - g₁) := by
        rw [← pow_add]
        congr 1
        omega
      have hg2_2 : (2 : ℚ) ^ g₂ = (2 : ℚ) ^ g₁ * (2 : ℚ) ^ (g₂ - g₁) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hg2_3, hg2_2]
      ring
  · -- g₂ < g₁
    have hmin : min g₁ g₂ = g₂ := min_eq_right (le_of_lt hgt)
    have hΔ : 1 ≤ g₁ - g₂ := by omega
    have h32 : 2 ^ (g₁ - g₂) ≤ 3 ^ (g₁ - g₂) := Nat.pow_le_pow_left (by omega) _
    refine ⟨-1, 3 ^ (g₂ - 1) * (3 ^ (g₁ - g₂) - 2 ^ (g₁ - g₂)), Or.inr rfl, ?_, ?_⟩
    · have hodd_diff : Odd (3 ^ (g₁ - g₂) - 2 ^ (g₁ - g₂)) := by
        have h3 : Odd (3 ^ (g₁ - g₂)) := Odd.pow (by decide : Odd 3)
        have h2 : Even (2 ^ (g₁ - g₂)) := by
          obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (g₁ - g₂) := dvd_pow_self 2 (by omega)
          exact ⟨t, by omega⟩
        obtain ⟨a, ha⟩ := h3
        obtain ⟨b, hb⟩ := h2
        refine ⟨a - b, ?_⟩
        omega
      exact Odd.mul (Odd.pow (by decide : Odd 3)) hodd_diff
    · rw [hmin]
      push_cast [Nat.cast_sub h32]
      have hg1_3 : (3 : ℚ) ^ (g₁ - 1) = (3 : ℚ) ^ (g₂ - 1) * (3 : ℚ) ^ (g₁ - g₂) := by
        rw [← pow_add]
        congr 1
        omega
      have hg1_2 : (2 : ℚ) ^ g₁ = (2 : ℚ) ^ g₂ * (2 : ℚ) ^ (g₁ - g₂) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hg1_3, hg1_2]
      ring

private lemma orbit_rat_sum_identity {q : ℕ} {ε : ℕ → ℕ} {a : ℕ → ℤ}
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    ∀ L : ℕ,
      (2 / 3 : ℚ) ^ L * (a L : ℚ) - (a 0 : ℚ) =
        ((q : ℚ) / 3) * ∑ t ∈ Finset.range L, (2 / 3 : ℚ) ^ t * (ε t : ℚ) := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have hstep : (2 : ℚ) * (a (L + 1) : ℚ) = 3 * (a L : ℚ) + (q : ℚ) * (ε L : ℚ) := by
      exact_mod_cast horb L
    rw [pow_succ]
    linear_combination (1 / 3 : ℚ) * (2 / 3 : ℚ) ^ L * hstep

private lemma strictMono_T_of_blocks {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    {T x g : ℕ → ℕ} (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k) :
    StrictMono T := by
  have hx_unbounded : ∀ n, ∃ k, n < x k := by
    intro n
    refine ⟨n + 1, ?_⟩
    have hge : ∀ k, k ≤ x k := by
      intro k
      induction k with
      | zero => omega
      | succ r ih =>
        have hlt : x r < x (r + 1) := hx_mono (Nat.lt_succ_self r)
        omega
    have := hge (n + 1)
    omega
  refine strictMono_nat_of_lt_succ ?_
  intro n
  have hfind : ∃ k, x k ≤ n ∧ n < x (k + 1) := by
    obtain ⟨K, hK⟩ := hx_unbounded n
    induction K with
    | zero => omega
    | succ r ih =>
      by_cases hle : x r ≤ n
      · exact ⟨r, hle, hK⟩
      · exact ih (by omega)
  obtain ⟨k, hlo, hhi⟩ := hfind
  have hd := hstep k n hlo hhi
  have hgk : 1 ≤ g k := by rcases hg k with h | h <;> omega
  omega

private lemma indicator_sum_eq {T ε : ℕ → ℕ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1) (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t) :
    ∀ M : ℕ,
      ∑ t ∈ Finset.range (T M), (2 / 3 : ℚ) ^ t * (ε t : ℚ) =
        ∑ n ∈ Finset.range M, (2 / 3 : ℚ) ^ (T n) := by
  intro M
  induction M with
  | zero => simp [hT0]
  | succ n ih =>
    have hle : T n ≤ T (n + 1) := le_of_lt (hT_mono (Nat.lt_succ_self n))
    have hsplit : ∑ t ∈ Finset.range (T (n + 1)), (2 / 3 : ℚ) ^ t * (ε t : ℚ) =
        (∑ t ∈ Finset.range (T n), (2 / 3 : ℚ) ^ t * (ε t : ℚ)) +
        ∑ t ∈ Finset.Ico (T n) (T (n + 1)), (2 / 3 : ℚ) ^ t * (ε t : ℚ) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) hle).symm
    rw [hsplit, ih, Finset.sum_range_succ]
    congr 1
    have hIco : Finset.Ico (T n) (T (n + 1)) =
        insert (T n) (Finset.Ico (T n + 1) (T (n + 1))) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      have hlt : T n < T (n + 1) := hT_mono (Nat.lt_succ_self n)
      omega
    have hnotmem : T n ∉ Finset.Ico (T n + 1) (T (n + 1)) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIco, Finset.sum_insert hnotmem]
    have hε1 : ε (T n) = 1 := (hε_iff (T n)).mpr ⟨n, rfl⟩
    have hrest0 : ∑ t ∈ Finset.Ico (T n + 1) (T (n + 1)), (2 / 3 : ℚ) ^ t * (ε t : ℚ) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro t ht
      simp only [Finset.mem_Ico] at ht
      have hno : ¬ ∃ r, T r = t := by
        rintro ⟨r, hr⟩
        by_cases hrn : r ≤ n
        · have : T r ≤ T n := hT_mono.monotone hrn
          omega
        · have : n + 1 ≤ r := by omega
          have : T (n + 1) ≤ T r := hT_mono.monotone this
          omega
      have hε0 : ε t = 0 := by
        rcases hε01 t with h | h
        · exact h
        · exact absurd ((hε_iff t).mp h) hno
      simp [hε0]
    rw [hε1, hrest0]
    simp

private lemma tri_shift_id (k₁ n : ℕ) :
    (k₁ + n) * (k₁ + n + 1) / 2 = k₁ * (k₁ + 1) / 2 + n * (n - 1) / 2 + n * (k₁ + 1) := by
  have he1 : 2 ∣ (k₁ + n) * (k₁ + n + 1) := (Nat.even_mul_succ_self (k₁ + n)).two_dvd
  have he2 : 2 ∣ k₁ * (k₁ + 1) := (Nat.even_mul_succ_self k₁).two_dvd
  have he3 : 2 ∣ n * (n - 1) := by
    cases n with
    | zero => simp
    | succ r =>
      rw [Nat.add_sub_cancel, mul_comm]
      exact (Nat.even_mul_succ_self r).two_dvd
  obtain ⟨a1, ha1⟩ := he1
  obtain ⟨a2, ha2⟩ := he2
  obtain ⟨a3, ha3⟩ := he3
  have hd1 : (k₁ + n) * (k₁ + n + 1) / 2 = a1 := by rw [ha1]; omega
  have hd2 : k₁ * (k₁ + 1) / 2 = a2 := by rw [ha2]; omega
  have hd3 : n * (n - 1) / 2 = a3 := by rw [ha3]; omega
  rw [hd1, hd2, hd3]
  cases n with
  | zero =>
    simp at ha3
    nlinarith
  | succ r =>
    simp only [Nat.add_sub_cancel] at ha3
    nlinarith

/-- **Unconditional Exclusion of EVERY Eventually-Quadratic Alternating `{g₁, g₂}` Gap Word
from ALL `ℤ_{(2)}`-Rational Orbits**:
For ANY distinct `1 ≤ g₁`, `1 ≤ g₂` (`g₁ ≠ g₂`), `1 ≤ M`, `c d : ℤ`, `k₀ : ℕ`, any alternating
`{g₁, g₂}` gap word `(T, x, g, ε)` satisfying the tail quadratic law
`∀ k ≥ k₀, (T (x k) : ℤ) = (M : ℤ) * (k * (k + 1) / 2 : ℕ) + c * k + d`,
EVERY odd `q ≥ 1`, and EVERY integer sequence `a : ℕ → ℤ` with
`∀ t, 2 * a (t + 1) = 3 * a t + q * ε t`, we derive **`False`**. -/
theorem eventually_quadratic_gap_word_no_rational_orbit
    {g₁ g₂ M q k₀ : ℕ} {c d : ℤ}
    (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂)
    (hM : 1 ≤ M) (hq : Odd q)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hquad : ∀ k ≥ k₀, (T (x k) : ℤ) = (M : ℤ) * (k * (k + 1) / 2 : ℕ) + c * (k : ℤ) + d)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    False := by
  have hT_mono : StrictMono T := strictMono_T_of_blocks hg₁ hg₂ hx0 hx_mono hg hstep
  have hTx_mono : StrictMono (fun k => T (x k)) := hT_mono.comp hx_mono
  have hq_pos : 1 ≤ q := by
    obtain ⟨r, hr⟩ := hq
    omega
  have hq_ne : (q : ℚ) ≠ 0 := by positivity
  -- Shift threshold to k₁ = max k₀ 1 ≥ 1 so Finset.Ico 1 (k₁ + N + 1) always splits cleanly
  let k₁ : ℕ := max k₀ 1
  have hk₁_ge1 : 1 ≤ k₁ := le_max_right k₀ 1
  have hk₁_ge0 : k₀ ≤ k₁ := le_max_left k₀ 1
  let d' : ℕ := T (x k₁)
  let L' : ℕ := T (x (k₁ + 1)) - T (x k₁)
  have hL'_pos : 1 ≤ L' := by
    have hlt : T (x k₁) < T (x (k₁ + 1)) := hTx_mono (Nat.lt_succ_self k₁)
    omega
  have hL'_eq : (L' : ℤ) = (M : ℤ) * ((k₁ + 1 : ℕ) : ℤ) + c := by
    have h0 := hquad k₁ hk₁_ge0
    have h1 := hquad (k₁ + 1) (by omega)
    have hlt : T (x k₁) ≤ T (x (k₁ + 1)) := le_of_lt (hTx_mono (Nat.lt_succ_self k₁))
    have htri := tri_shift_id k₁ 1
    simp only [Nat.sub_self, mul_zero, Nat.zero_div, add_zero, one_mul] at htri
    have hcast : (L' : ℤ) = (T (x (k₁ + 1)) : ℤ) - (T (x k₁) : ℤ) := by
      dsimp only [L']
      omega
    rw [hcast, h1, h0, htri]
    push_cast
    ring
  have hTx_tail : ∀ n : ℕ, T (x (k₁ + n)) = S_exp M L' n + d' := by
    intro n
    have hn := hquad (k₁ + n) (by omega)
    have h0 := hquad k₁ hk₁_ge0
    have htri := tri_shift_id k₁ n
    have hint : (T (x (k₁ + n)) : ℤ) = ((S_exp M L' n + d' : ℕ) : ℤ) := by
      unfold S_exp
      dsimp only [d']
      push_cast
      rw [hL'_eq, hn, h0, htri]
      push_cast
      ring
    exact_mod_cast hint
  -- Exact telescoping identity
  have htel := general_two_gap_telescoping_identity hg₁ hg₂ hT0 hx0 hx_mono hg halt hstep
  -- Exact 2-adic valuation of alphaGap (g 1) - alphaGap (g 0)
  let D₁ : ℤ := (3 : ℤ) ^ g₁ - (2 : ℤ) ^ g₁
  let D₂ : ℤ := (3 : ℤ) ^ g₂ - (2 : ℤ) ^ g₂
  have hD₁_qne : ((3 : ℚ) ^ g₁ - (2 : ℚ) ^ g₁) ≠ 0 := three_pow_sub_two_pow_ne_zero hg₁
  have hD₂_qne : ((3 : ℚ) ^ g₂ - (2 : ℚ) ^ g₂) ≠ 0 := three_pow_sub_two_pow_ne_zero hg₂
  have hjump_exists : ∃ (s_jump : ℤ) (u_gap : ℕ),
      (s_jump = 1 ∨ s_jump = -1) ∧ Odd u_gap ∧
        (D₁ : ℚ) * (D₂ : ℚ) * (alphaGap (g 1) - alphaGap (g 0)) =
          (s_jump : ℚ) * (2 : ℚ) ^ (min g₁ g₂) * (u_gap : ℚ) := by
    obtain ⟨s0, u0, hs0, hu0, heq0⟩ := alphaGap_diff_exact_two_val hg₁ hg₂ hgne
    have hg0 := hg 0
    have hg1 := hg 1
    have h01 : g 1 ≠ g 0 := halt 0
    rcases hg0 with hg0 | hg0 <;> rcases hg1 with hg1 | hg1
    · exact absurd (hg1.trans hg0.symm) h01
    · refine ⟨s0, u0, hs0, hu0, ?_⟩
      rw [hg0, hg1]
      exact heq0
    · refine ⟨-s0, u0, ?_, hu0, ?_⟩
      · rcases hs0 with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rw [hg0, hg1]
        have hneg : alphaGap g₁ - alphaGap g₂ = -(alphaGap g₂ - alphaGap g₁) := by ring
        rw [hneg, mul_neg, heq0]
        push_cast
        ring
    · exact absurd (hg1.trans hg0.symm) h01
  obtain ⟨s_jump, u_gap, hs_jump, hu_gap, hjump⟩ := hjump_exists
  -- Helper: D₁ * D₂ * alphaGap (g k) is an integer for every k
  have halpha_int : ∀ k : ℕ, ∃ Z : ℤ, (Z : ℚ) = (D₁ : ℚ) * (D₂ : ℚ) * alphaGap (g k) := by
    intro k
    rcases hg k with hgk | hgk
    · refine ⟨-(3 : ℤ) ^ (g₁ - 1) * D₂, ?_⟩
      rw [hgk]
      unfold alphaGap
      push_cast [D₁, D₂]
      field_simp [hD₁_qne]
    · refine ⟨-(3 : ℤ) ^ (g₂ - 1) * D₁, ?_⟩
      rw [hgk]
      unfold alphaGap
      push_cast [D₁, D₂]
      field_simp [hD₂_qne]
  obtain ⟨Z₀, hZ₀⟩ := halpha_int 0
  -- Finite prefix sum P_pref = ∑ k ∈ Ico 1 k₁, (-1)^k * (2/3)^(T (x k)) cleared by 3^d'
  let P_pref_int : ℤ :=
    ∑ k ∈ Finset.Ico 1 k₁, (-1 : ℤ) ^ k * (2 : ℤ) ^ (T (x k)) * (3 : ℤ) ^ (d' - T (x k))
  have hP_pref_spec : (P_pref_int : ℚ) =
      (3 : ℚ) ^ d' * ∑ k ∈ Finset.Ico 1 k₁, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k)) := by
    unfold P_pref_int
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hle : T (x k) ≤ d' := hTx_mono.monotone (le_of_lt hk.2)
    have h3ne : (3 : ℚ) ^ (T (x k)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsplit : (3 : ℚ) ^ d' = (3 : ℚ) ^ (d' - T (x k)) * (3 : ℚ) ^ (T (x k)) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit, div_pow]
    field_simp [h3ne]
  -- Combine signs and constants
  let s_tot : ℤ := s_jump * (-1 : ℤ) ^ k₁
  have hs_tot : s_tot = 1 ∨ s_tot = -1 := by
    have hpow : (-1 : ℤ) ^ k₁ = 1 ∨ (-1 : ℤ) ^ k₁ = -1 := neg_one_pow_eq_or ℤ k₁
    rcases hs_jump with h1 | h1 <;> rcases hpow with h2 | h2 <;> simp [s_tot, h1, h2]
  have hs_tot_sq : s_tot * s_tot = 1 := by rcases hs_tot with h | h <;> simp [h]
  let B : ℕ := q * u_gap
  have hB_odd : Odd B := Odd.mul hq hu_gap
  let g_min : ℕ := min g₁ g₂
  let A_raw : ℤ := s_tot * ((q : ℤ) * Z₀ * (3 : ℤ) ^ d' -
      (q : ℤ) * (s_jump * (2 : ℤ) ^ g_min * (u_gap : ℤ)) * P_pref_int -
      D₁ * D₂ * a 0 * (3 : ℤ) ^ d')
  -- Main integer congruence for every N : ℕ
  have hcong_raw : ∀ N : ℕ, ∃ R : ℤ,
      (B : ℤ) * (2 : ℤ) ^ (g_min + d') * (3 : ℤ) ^ (S_exp M L' (N + 1) - S_exp M L' N) *
          S_int M L' (-1) N -
        A_raw * (3 : ℤ) ^ (S_exp M L' (N + 1)) =
      (2 : ℤ) ^ (S_exp M L' (N + 1) + d') * R := by
    intro N
    let m : ℕ := k₁ + N + 1
    let E_N : ℕ := S_exp M L' (N + 1) + d'
    have hTm : T (x m) = E_N := by
      have : m = k₁ + (N + 1) := by omega
      rw [this]
      exact hTx_tail (N + 1)
    have horb_m := orbit_rat_sum_identity horb (T (x m))
    rw [indicator_sum_eq hT0 hT_mono hε01 hε_iff (x m), hTm] at horb_m
    have htel_m := htel m
    rw [hTm] at htel_m
    -- Split ∑ k ∈ Ico 1 m into prefix Ico 1 k₁ and tail Ico k₁ (k₁ + N + 1)
    have hsum_split : ∑ k ∈ Finset.Ico 1 m, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k)) =
        (∑ k ∈ Finset.Ico 1 k₁, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k))) +
        (-1 : ℚ) ^ k₁ * (2 / 3 : ℚ) ^ d' * tschakaloffGenPartialSum M L' (-1) N := by
      have hIco : ∑ k ∈ Finset.Ico 1 m, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k)) =
          (∑ k ∈ Finset.Ico 1 k₁, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k))) +
          ∑ k ∈ Finset.Ico k₁ m, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k)) :=
        (Finset.sum_Ico_consecutive _ hk₁_ge1 (by omega : k₁ ≤ m)).symm
      rw [hIco]
      congr 1
      unfold tschakaloffGenPartialSum
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k => k - k₁) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
        omega
      · intro k₁' hk₁' k₂' hk₂' h
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁' hk₂'
        dsimp only at h
        omega
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_range] at hn
        refine ⟨k₁ + n, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Ico]
        omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        have hk_eq : k = k₁ + (k - k₁) := by omega
        have hTk : T (x k) = S_exp M L' (k - k₁) + d' := by
          conv_lhs => rw [hk_eq]
          exact hTx_tail (k - k₁)
        rw [hTk, pow_add (2 / 3 : ℚ) (S_exp M L' (k - k₁)) d']
        have hpow_neg : (-1 : ℚ) ^ k = (-1 : ℚ) ^ k₁ * (-1 : ℚ) ^ (k - k₁) := by
          conv_lhs => rw [hk_eq]
          rw [pow_add]
        rw [hpow_neg]
        unfold S_exp
        rw [pow_add, pow_mul, pow_mul, mul_pow]
        push_cast
        ring
    rw [hsum_split] at htel_m
    obtain ⟨Zm, hZm⟩ := halpha_int (m - 1)
    refine ⟨s_tot * (D₁ * D₂ * a E_N - (q : ℤ) * Zm), ?_⟩
    have hcomb : ((a 0 : ℚ) - (2 / 3 : ℚ) ^ E_N * (a E_N : ℚ)) / (q : ℚ) =
        alphaGap (g 0) -
          (alphaGap (g 1) - alphaGap (g 0)) *
            ((∑ k ∈ Finset.Ico 1 k₁, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k))) +
              (-1 : ℚ) ^ k₁ * (2 / 3 : ℚ) ^ d' * tschakaloffGenPartialSum M L' (-1) N) -
          alphaGap (g (m - 1)) * (2 / 3 : ℚ) ^ E_N := by
      have h1 : -(1 / 3 : ℚ) * (∑ n ∈ Finset.range (x m), (2 / 3 : ℚ) ^ (T n)) =
          ((a 0 : ℚ) - (2 / 3 : ℚ) ^ E_N * (a E_N : ℚ)) / (q : ℚ) := by
        field_simp [hq_ne]
        linarith
      linarith
    have hS_le : S_exp M L' N ≤ S_exp M L' (N + 1) := S_exp_mono M L' (Nat.le_succ N)
    have hrat_eq :
        ((B : ℤ) * (2 : ℤ) ^ (g_min + d') * (3 : ℤ) ^ (S_exp M L' (N + 1) - S_exp M L' N) *
            S_int M L' (-1) N -
          A_raw * (3 : ℤ) ^ (S_exp M L' (N + 1)) : ℚ) =
        ((2 : ℤ) ^ E_N * (s_tot * (D₁ * D₂ * a E_N - (q : ℤ) * Zm)) : ℚ) := by
      push_cast
      rw [S_int_spec M L' (-1) N]
      have h3E_ne : (3 : ℚ) ^ E_N ≠ 0 := pow_ne_zero _ (by norm_num)
      have h23 : (2 / 3 : ℚ) ^ E_N = (2 : ℚ) ^ E_N / (3 : ℚ) ^ E_N := div_pow 2 3 E_N
      have h23d : (2 / 3 : ℚ) ^ d' = (2 : ℚ) ^ d' / (3 : ℚ) ^ d' := div_pow 2 3 d'
      have h3d_ne : (3 : ℚ) ^ d' ≠ 0 := pow_ne_zero _ (by norm_num)
      have h3E_split : (3 : ℚ) ^ E_N = (3 : ℚ) ^ (S_exp M L' (N + 1)) * (3 : ℚ) ^ d' := by
        dsimp only [E_N]
        rw [pow_add]
      have h3S_split : (3 : ℚ) ^ (S_exp M L' (N + 1) - S_exp M L' N) * (3 : ℚ) ^ (S_exp M L' N) =
          (3 : ℚ) ^ (S_exp M L' (N + 1)) := by
        rw [← pow_add, Nat.sub_add_cancel hS_le]
      -- Multiply hcomb by q * D₁ * D₂ * 3^E_N
      have hmul_comb := congrArg (fun v => (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N * v) hcomb
      have hlhs_m : (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N *
          (((a 0 : ℚ) - (2 / 3 : ℚ) ^ E_N * (a E_N : ℚ)) / (q : ℚ)) =
          (D₁ : ℚ) * (D₂ : ℚ) * (a 0 : ℚ) * (3 : ℚ) ^ d' * (3 : ℚ) ^ (S_exp M L' (N + 1)) -
          (2 : ℚ) ^ E_N * (D₁ : ℚ) * (D₂ : ℚ) * (a E_N : ℚ) := by
        rw [h23]
        field_simp [hq_ne, h3E_ne]
        rw [h3E_split]
        ring
      have hrhs_m : (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N *
          (alphaGap (g 0) -
            (alphaGap (g 1) - alphaGap (g 0)) *
              ((∑ k ∈ Finset.Ico 1 k₁, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k))) +
                (-1 : ℚ) ^ k₁ * (2 / 3 : ℚ) ^ d' * tschakaloffGenPartialSum M L' (-1) N) -
            alphaGap (g (m - 1)) * (2 / 3 : ℚ) ^ E_N) =
          (q : ℚ) * (Z₀ : ℚ) * (3 : ℚ) ^ d' * (3 : ℚ) ^ (S_exp M L' (N + 1)) -
          (q : ℚ) * ((s_jump : ℚ) * (2 : ℚ) ^ g_min * (u_gap : ℚ)) * (P_pref_int : ℚ) *
            (3 : ℚ) ^ (S_exp M L' (N + 1)) -
          (s_tot : ℚ) * (B : ℚ) * (2 : ℚ) ^ (g_min + d') * (3 : ℚ) ^ (S_exp M L' (N + 1)) *
            tschakaloffGenPartialSum M L' (-1) N -
          (q : ℚ) * (Zm : ℚ) * (2 : ℚ) ^ E_N := by
        have ht1 : (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N * alphaGap (g 0) =
            (q : ℚ) * (Z₀ : ℚ) * (3 : ℚ) ^ d' * (3 : ℚ) ^ (S_exp M L' (N + 1)) := by
          calc (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N * alphaGap (g 0)
              = (q : ℚ) * ((D₁ : ℚ) * (D₂ : ℚ) * alphaGap (g 0)) * (3 : ℚ) ^ E_N := by ring
            _ = (q : ℚ) * (Z₀ : ℚ) * ((3 : ℚ) ^ (S_exp M L' (N + 1)) * (3 : ℚ) ^ d') := by
                rw [← hZ₀, h3E_split]
            _ = _ := by ring
        have ht2 : (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N *
            ((alphaGap (g 1) - alphaGap (g 0)) *
              (∑ k ∈ Finset.Ico 1 k₁, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k)))) =
            (q : ℚ) * ((s_jump : ℚ) * (2 : ℚ) ^ g_min * (u_gap : ℚ)) * (P_pref_int : ℚ) *
              (3 : ℚ) ^ (S_exp M L' (N + 1)) := by
          calc (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N *
                ((alphaGap (g 1) - alphaGap (g 0)) *
                  (∑ k ∈ Finset.Ico 1 k₁, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k))))
              = (q : ℚ) * ((D₁ : ℚ) * (D₂ : ℚ) * (alphaGap (g 1) - alphaGap (g 0))) *
                ((3 : ℚ) ^ d' * ∑ k ∈ Finset.Ico 1 k₁, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k))) *
                (3 : ℚ) ^ (S_exp M L' (N + 1)) := by
                  rw [h3E_split]
                  ring
            _ = _ := by rw [hjump, ← hP_pref_spec]
        have ht3 : (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N *
            ((alphaGap (g 1) - alphaGap (g 0)) *
              ((-1 : ℚ) ^ k₁ * (2 / 3 : ℚ) ^ d' * tschakaloffGenPartialSum M L' (-1) N)) =
            (s_tot : ℚ) * (B : ℚ) * (2 : ℚ) ^ (g_min + d') * (3 : ℚ) ^ (S_exp M L' (N + 1)) *
              tschakaloffGenPartialSum M L' (-1) N := by
          have h3cancel : (3 : ℚ) ^ E_N * (2 / 3 : ℚ) ^ d' =
              (2 : ℚ) ^ d' * (3 : ℚ) ^ (S_exp M L' (N + 1)) := by
            rw [h3E_split, h23d]
            field_simp [h3d_ne]
          calc (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N *
                ((alphaGap (g 1) - alphaGap (g 0)) *
                  ((-1 : ℚ) ^ k₁ * (2 / 3 : ℚ) ^ d' * tschakaloffGenPartialSum M L' (-1) N))
              = (q : ℚ) * ((D₁ : ℚ) * (D₂ : ℚ) * (alphaGap (g 1) - alphaGap (g 0))) *
                (-1 : ℚ) ^ k₁ * ((3 : ℚ) ^ E_N * (2 / 3 : ℚ) ^ d') *
                tschakaloffGenPartialSum M L' (-1) N := by ring
            _ = (q : ℚ) * ((s_jump : ℚ) * (2 : ℚ) ^ g_min * (u_gap : ℚ)) *
                (-1 : ℚ) ^ k₁ * ((2 : ℚ) ^ d' * (3 : ℚ) ^ (S_exp M L' (N + 1))) *
                tschakaloffGenPartialSum M L' (-1) N := by rw [hjump, h3cancel]
            _ = (s_tot : ℚ) * (B : ℚ) * (2 : ℚ) ^ (g_min + d') * (3 : ℚ) ^ (S_exp M L' (N + 1)) *
                tschakaloffGenPartialSum M L' (-1) N := by
                  dsimp only [s_tot, B]
                  push_cast
                  rw [pow_add]
                  ring
        have ht4 : (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N *
            (alphaGap (g (m - 1)) * (2 / 3 : ℚ) ^ E_N) =
            (q : ℚ) * (Zm : ℚ) * (2 : ℚ) ^ E_N := by
          rw [h23]
          calc (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N *
                (alphaGap (g (m - 1)) * ((2 : ℚ) ^ E_N / (3 : ℚ) ^ E_N))
              = (q : ℚ) * ((D₁ : ℚ) * (D₂ : ℚ) * alphaGap (g (m - 1))) * (2 : ℚ) ^ E_N *
                ((3 : ℚ) ^ E_N / (3 : ℚ) ^ E_N) := by ring
            _ = (q : ℚ) * (Zm : ℚ) * (2 : ℚ) ^ E_N := by rw [← hZm, div_self h3E_ne, mul_one]
        calc (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N *
              (alphaGap (g 0) -
                (alphaGap (g 1) - alphaGap (g 0)) *
                  ((∑ k ∈ Finset.Ico 1 k₁, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k))) +
                    (-1 : ℚ) ^ k₁ * (2 / 3 : ℚ) ^ d' * tschakaloffGenPartialSum M L' (-1) N) -
                alphaGap (g (m - 1)) * (2 / 3 : ℚ) ^ E_N)
            = (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N * alphaGap (g 0) -
              (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N *
                ((alphaGap (g 1) - alphaGap (g 0)) *
                  (∑ k ∈ Finset.Ico 1 k₁, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k)))) -
              (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N *
                ((alphaGap (g 1) - alphaGap (g 0)) *
                  ((-1 : ℚ) ^ k₁ * (2 / 3 : ℚ) ^ d' * tschakaloffGenPartialSum M L' (-1) N)) -
              (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ E_N *
                (alphaGap (g (m - 1)) * (2 / 3 : ℚ) ^ E_N) := by ring
          _ = _ := by rw [ht1, ht2, ht3, ht4]
      rw [hlhs_m, hrhs_m] at hmul_comb
      have hterm1 : (B : ℚ) * (2 : ℚ) ^ (g_min + d') *
          (3 : ℚ) ^ (S_exp M L' (N + 1) - S_exp M L' N) *
          ((3 : ℚ) ^ (S_exp M L' N) * tschakaloffGenPartialSum M L' (-1) N) =
          (B : ℚ) * (2 : ℚ) ^ (g_min + d') * (3 : ℚ) ^ (S_exp M L' (N + 1)) *
            tschakaloffGenPartialSum M L' (-1) N := by
        calc (B : ℚ) * (2 : ℚ) ^ (g_min + d') *
              (3 : ℚ) ^ (S_exp M L' (N + 1) - S_exp M L' N) *
              ((3 : ℚ) ^ (S_exp M L' N) * tschakaloffGenPartialSum M L' (-1) N)
            = (B : ℚ) * (2 : ℚ) ^ (g_min + d') *
              ((3 : ℚ) ^ (S_exp M L' (N + 1) - S_exp M L' N) * (3 : ℚ) ^ (S_exp M L' N)) *
              tschakaloffGenPartialSum M L' (-1) N := by ring
          _ = _ := by rw [h3S_split]
      rw [hterm1]
      have hs_tot_q : (s_tot : ℚ) * (s_tot : ℚ) = 1 := by exact_mod_cast hs_tot_sq
      have hA_cast : (A_raw : ℚ) = (s_tot : ℚ) *
          ((q : ℚ) * (Z₀ : ℚ) * (3 : ℚ) ^ d' -
            (q : ℚ) * ((s_jump : ℚ) * (2 : ℚ) ^ g_min * (u_gap : ℚ)) * (P_pref_int : ℚ) -
            (D₁ : ℚ) * (D₂ : ℚ) * (a 0 : ℚ) * (3 : ℚ) ^ d') := by
        dsimp only [A_raw]
        push_cast
        rfl
      rw [hA_cast]
      linear_combination (s_tot : ℚ) * hmul_comb -
        (B : ℚ) * (2 : ℚ) ^ (g_min + d') * (3 : ℚ) ^ (S_exp M L' (N + 1)) *
          tschakaloffGenPartialSum M L' (-1) N * hs_tot_q
    exact_mod_cast hrat_eq
  -- Step 1: Plug in N = g_min to prove 2^(g_min + d') ∣ A_raw
  obtain ⟨R₀, hR₀⟩ := hcong_raw g_min
  have hgmin_le : g_min + d' ≤ S_exp M L' (g_min + 1) + d' := by
    have hstep1 := S_exp_succ M L' g_min
    have : g_min ≤ M * g_min + L' := by nlinarith
    omega
  have h2dvd_A3 : (2 : ℤ) ^ (g_min + d') ∣ A_raw * (3 : ℤ) ^ (S_exp M L' (g_min + 1)) := by
    have h1 : (2 : ℤ) ^ (g_min + d') ∣
        (B : ℤ) * (2 : ℤ) ^ (g_min + d') *
          (3 : ℤ) ^ (S_exp M L' (g_min + 1) - S_exp M L' g_min) * S_int M L' (-1) g_min :=
      ⟨(B : ℤ) * (3 : ℤ) ^ (S_exp M L' (g_min + 1) - S_exp M L' g_min) * S_int M L' (-1) g_min,
        by ring⟩
    have h2 : (2 : ℤ) ^ (g_min + d') ∣ (2 : ℤ) ^ (S_exp M L' (g_min + 1) + d') * R₀ :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 hgmin_le) R₀
    have hsub : A_raw * (3 : ℤ) ^ (S_exp M L' (g_min + 1)) =
        (B : ℤ) * (2 : ℤ) ^ (g_min + d') *
          (3 : ℤ) ^ (S_exp M L' (g_min + 1) - S_exp M L' g_min) * S_int M L' (-1) g_min -
        (2 : ℤ) ^ (S_exp M L' (g_min + 1) + d') * R₀ := by linarith
    rw [hsub]
    exact dvd_sub h1 h2
  have h2dvd_A : (2 : ℤ) ^ (g_min + d') ∣ A_raw :=
    (int_isCoprime_two_pow_three_pow (g_min + d') (S_exp M L' (g_min + 1))).dvd_of_dvd_mul_right h2dvd_A3
  obtain ⟨A, hA⟩ := h2dvd_A
  -- Step 2: For every N ≥ g_min, divide out 2^(g_min + d') and 3^(S_exp (N+1) - S_exp N)
  have hall : ∀ N ≥ g_min, (2 : ℤ) ^ (S_exp M L' N) ∣
      ((B : ℤ) * S_int M L' (-1) N - A * (3 : ℤ) ^ (S_exp M L' N)) := by
    intro N hN
    obtain ⟨RN, hRN⟩ := hcong_raw N
    have hS_le : S_exp M L' N ≤ S_exp M L' (N + 1) := S_exp_mono M L' (Nat.le_succ N)
    have hgap : S_exp M L' N + (g_min + d') ≤ S_exp M L' (N + 1) + d' := by
      have hsucc := S_exp_succ M L' N
      have : g_min ≤ M * N + L' := by nlinarith
      omega
    have h3split : (3 : ℤ) ^ (S_exp M L' (N + 1)) =
        (3 : ℤ) ^ (S_exp M L' (N + 1) - S_exp M L' N) * (3 : ℤ) ^ (S_exp M L' N) := by
      rw [← pow_add, Nat.sub_add_cancel hS_le]
    have h2split : (2 : ℤ) ^ (S_exp M L' (N + 1) + d') =
        (2 : ℤ) ^ (g_min + d') *
          ((2 : ℤ) ^ (S_exp M L' N) *
            (2 : ℤ) ^ (S_exp M L' (N + 1) + d' - S_exp M L' N - (g_min + d'))) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hA, h3split, h2split] at hRN
    have hfac : (2 : ℤ) ^ (g_min + d') *
          ((3 : ℤ) ^ (S_exp M L' (N + 1) - S_exp M L' N) *
            ((B : ℤ) * S_int M L' (-1) N - A * (3 : ℤ) ^ (S_exp M L' N))) =
        (2 : ℤ) ^ (g_min + d') *
          ((2 : ℤ) ^ (S_exp M L' N) *
            ((2 : ℤ) ^ (S_exp M L' (N + 1) + d' - S_exp M L' N - (g_min + d')) * RN)) := by
      linarith
    have h2ne : (2 : ℤ) ^ (g_min + d') ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcancel := mul_left_cancel₀ h2ne hfac
    have hdvd : (2 : ℤ) ^ (S_exp M L' N) ∣
        (3 : ℤ) ^ (S_exp M L' (N + 1) - S_exp M L' N) *
          ((B : ℤ) * S_int M L' (-1) N - A * (3 : ℤ) ^ (S_exp M L' N)) :=
      ⟨(2 : ℤ) ^ (S_exp M L' (N + 1) + d' - S_exp M L' N - (g_min + d')) * RN, hcancel⟩
    exact (int_isCoprime_two_pow_three_pow (S_exp M L' N)
      (S_exp M L' (N + 1) - S_exp M L' N)).dvd_of_dvd_mul_left hdvd
  -- Step 3: Contradict general-argument Golden-Ratio Tschakaloff Padé 2-adic irrationality!
  exact tschakaloff_general_z_2adic_irrational hM hL'_pos (Or.inr rfl) A B hB_odd g_min hall

/-- **Unconditional Exclusion of EVERY Eventually-Quadratic Alternating `{g₁, g₂}` Gap Word
from ALL Positive `3/2`-Orbits**: immediate corollary at `q = 1`. -/
theorem eventually_quadratic_gap_word_no_positive_orbit
    {g₁ g₂ M k₀ : ℕ} {c d : ℤ}
    (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂) (hM : 1 ≤ M)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hquad : ∀ k ≥ k₀, (T (x k) : ℤ) = (M : ℤ) * (k * (k + 1) / 2 : ℕ) + c * (k : ℤ) + d)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (ε t : ℤ)) :
    False :=
  eventually_quadratic_gap_word_no_rational_orbit hg₁ hg₂ hgne hM odd_one
    hT0 hx0 hx_mono hg halt hstep hε01 hε_iff hquad a (fun t => by simpa using horb t)

/-! ## Section 3: Concrete Parametrized Corollaries (Minimal Half-Rate `{K, K + 1}` Family) -/

/-- Alternating block gap of the minimal half-rate `{K, K + 1}` quadratic family:
starts on `K + 1` if `K` is even, and on `K` if `K` is odd, so every run length is an integer. -/
def halfRateBalancedGap (K k : ℕ) : ℕ :=
  if K % 2 = 0 then
    (if k % 2 = 0 then K + 1 else K)
  else
    (if k % 2 = 0 then K else K + 1)

/-- Run lengths of the minimal half-rate `{K, K + 1}` quadratic family with multiplier `a ≥ 1`,
realizing `M = a * (K * (K + 1) / 2)`. -/
def halfRateBalancedRunLen (a K k : ℕ) : ℕ :=
  if K % 2 = 0 then
    (if k % 2 = 0 then a * (K / 2) * (k + 1) else a * (K + 1) * ((k + 1) / 2))
  else
    (if k % 2 = 0 then a * ((K + 1) / 2) * (k + 1) else a * K * ((k + 1) / 2))

/-- Run-transition indices `x k` of the minimal half-rate `{K, K + 1}` quadratic family. -/
def halfRateBalancedX (a K : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => halfRateBalancedX a K k + halfRateBalancedRunLen a K k

/-- Unique block index containing step `n`. -/
def halfRateBalancedBlock (a K n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k => halfRateBalancedX a K (k + 1) ≤ n)).card

/-- `1`-positions `T n` of the minimal half-rate `{K, K + 1}` quadratic family. -/
def halfRateBalancedT (a K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => halfRateBalancedT a K n + halfRateBalancedGap K (halfRateBalancedBlock a K n)

/-- Binary itinerary `ε t ∈ {0, 1}` of the minimal half-rate `{K, K + 1}` quadratic family. -/
def halfRateBalancedEps (a K t : ℕ) : ℕ :=
  if ∃ n ≤ t, halfRateBalancedT a K n = t then 1 else 0

lemma halfRateBalancedX_strictMono {a K : ℕ} (ha : 1 ≤ a) (hK : 1 ≤ K) :
    StrictMono (halfRateBalancedX a K) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  simp only [halfRateBalancedX, halfRateBalancedRunLen]
  split_ifs with hKe hke hke'
  · have hK2 : 1 ≤ K / 2 := by omega
    have hpos : 0 < a * (K / 2) * (k + 1) := Nat.mul_pos (Nat.mul_pos ha hK2) (Nat.succ_pos k)
    omega
  · have hk2 : 1 ≤ (k + 1) / 2 := by omega
    have hpos : 0 < a * (K + 1) * ((k + 1) / 2) := Nat.mul_pos (Nat.mul_pos ha (Nat.succ_pos K)) hk2
    omega
  · have hK2 : 1 ≤ (K + 1) / 2 := by omega
    have hpos : 0 < a * ((K + 1) / 2) * (k + 1) := Nat.mul_pos (Nat.mul_pos ha hK2) (Nat.succ_pos k)
    omega
  · have hk2 : 1 ≤ (k + 1) / 2 := by omega
    have hpos : 0 < a * K * ((k + 1) / 2) := Nat.mul_pos (Nat.mul_pos ha hK) hk2
    omega

private lemma halfRateBalancedX_ge_id {a K : ℕ} (ha : 1 ≤ a) (hK : 1 ≤ K) :
    ∀ k, k ≤ halfRateBalancedX a K k := by
  intro k
  induction k with
  | zero => simp [halfRateBalancedX]
  | succ j ih =>
    have hlt : halfRateBalancedX a K j < halfRateBalancedX a K (j + 1) :=
      halfRateBalancedX_strictMono ha hK (Nat.lt_succ_self j)
    omega

lemma halfRateBalancedBlock_eq {a K k n : ℕ} (ha : 1 ≤ a) (hK : 1 ≤ K)
    (hlo : halfRateBalancedX a K k ≤ n) (hhi : n < halfRateBalancedX a K (k + 1)) :
    halfRateBalancedBlock a K n = k := by
  unfold halfRateBalancedBlock
  have hmono := halfRateBalancedX_strictMono ha hK
  have hge := halfRateBalancedX_ge_id ha hK
  have hset : (Finset.range (n + 1)).filter (fun j => halfRateBalancedX a K (j + 1) ≤ n) =
      Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨_, hle⟩
      by_contra hnot
      push Not at hnot
      have : k + 1 ≤ j + 1 := by omega
      have h1 : halfRateBalancedX a K (k + 1) ≤ halfRateBalancedX a K (j + 1) := hmono.monotone this
      omega
    · intro hj
      have h1 : j + 1 ≤ k := by omega
      have h2 : halfRateBalancedX a K (j + 1) ≤ halfRateBalancedX a K k := hmono.monotone h1
      have h3 : k ≤ halfRateBalancedX a K k := hge k
      exact ⟨by omega, by omega⟩
  rw [hset, Finset.card_range]

/-- `halfRateBalancedT a K` is a valid `{K, K + 1}` gap word with `T 0 = 0`. -/
theorem halfRateBalanced_is_gap_word {a K : ℕ} :
    halfRateBalancedT a K 0 = 0 ∧
      ∀ n, halfRateBalancedT a K (n + 1) - halfRateBalancedT a K n = K ∨
           halfRateBalancedT a K (n + 1) - halfRateBalancedT a K n = K + 1 := by
  refine ⟨rfl, ?_⟩
  intro n
  simp only [halfRateBalancedT, Nat.add_sub_cancel_left, halfRateBalancedGap]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact transition times of the minimal half-rate `{K, K + 1}` quadratic family:
`halfRateBalancedT a K (halfRateBalancedX a K k) = a * (K * (K + 1) / 2) * (k * (k + 1) / 2)`. -/
theorem halfRateBalanced_transition_times {a K : ℕ} (ha : 1 ≤ a) (hK : 1 ≤ K) :
    ∀ k, halfRateBalancedT a K (halfRateBalancedX a K k) =
      a * (K * (K + 1) / 2) * (k * (k + 1) / 2) := by
  intro k
  induction k with
  | zero =>
    simp [halfRateBalancedX, halfRateBalancedT]
  | succ j ih =>
    have hstep : ∀ n, halfRateBalancedX a K j ≤ n → n < halfRateBalancedX a K (j + 1) →
        halfRateBalancedT a K (n + 1) - halfRateBalancedT a K n = halfRateBalancedGap K j := by
      intro n hlo hhi
      simp only [halfRateBalancedT, Nat.add_sub_cancel_left]
      rw [halfRateBalancedBlock_eq ha hK hlo hhi]
    have hg : 1 ≤ halfRateBalancedGap K j := by
      unfold halfRateBalancedGap
      split_ifs <;> omega
    have hT := block_T_formula hg hstep
    have hle : halfRateBalancedX a K j ≤ halfRateBalancedX a K (j + 1) :=
      le_of_lt (halfRateBalancedX_strictMono ha hK (Nat.lt_succ_self j))
    have hval := hT (halfRateBalancedX a K (j + 1) - halfRateBalancedX a K j) le_rfl
    rw [Nat.add_sub_cancel' hle] at hval
    have hdiff : halfRateBalancedX a K (j + 1) - halfRateBalancedX a K j =
        halfRateBalancedRunLen a K j := by
      simp [halfRateBalancedX]
    rw [hval, ih, hdiff]
    have hprod : halfRateBalancedRunLen a K j * halfRateBalancedGap K j =
        a * (K * (K + 1) / 2) * (j + 1) := by
      unfold halfRateBalancedRunLen halfRateBalancedGap
      split_ifs with hKe hje hje'
      · have hK2 : 2 * (K / 2) = K := by omega
        have hKK : K * (K + 1) / 2 = (K / 2) * (K + 1) := by
          have : K * (K + 1) = 2 * ((K / 2) * (K + 1)) := by nlinarith
          rw [this]
          omega
        rw [hKK]
        ring
      · have hj2 : 2 * ((j + 1) / 2) = j + 1 := by omega
        have hKK : K * (K + 1) / 2 = (K / 2) * (K + 1) := by
          have hK2 : 2 * (K / 2) = K := by omega
          have : K * (K + 1) = 2 * ((K / 2) * (K + 1)) := by nlinarith
          rw [this]
          omega
        have hK2 : 2 * (K / 2) = K := by omega
        rw [hKK]
        calc a * (K + 1) * ((j + 1) / 2) * K
            = a * (K + 1) * ((j + 1) / 2) * (2 * (K / 2)) := by rw [hK2]
          _ = a * ((K / 2) * (K + 1)) * (2 * ((j + 1) / 2)) := by ring
          _ = a * ((K / 2) * (K + 1)) * (j + 1) := by rw [hj2]
      · have hK2 : 2 * ((K + 1) / 2) = K + 1 := by omega
        have hKK : K * (K + 1) / 2 = K * ((K + 1) / 2) := by
          have : K * (K + 1) = 2 * (K * ((K + 1) / 2)) := by nlinarith
          rw [this]
          omega
        rw [hKK]
        ring
      · have hj2 : 2 * ((j + 1) / 2) = j + 1 := by omega
        have hK2 : 2 * ((K + 1) / 2) = K + 1 := by omega
        have hKK : K * (K + 1) / 2 = K * ((K + 1) / 2) := by
          have : K * (K + 1) = 2 * (K * ((K + 1) / 2)) := by nlinarith
          rw [this]
          omega
        rw [hKK]
        calc a * K * ((j + 1) / 2) * (K + 1)
            = a * K * ((j + 1) / 2) * (2 * ((K + 1) / 2)) := by rw [hK2]
          _ = a * (K * ((K + 1) / 2)) * (2 * ((j + 1) / 2)) := by ring
          _ = a * (K * ((K + 1) / 2)) * (j + 1) := by rw [hj2]
    rw [hprod, ← mul_add]
    congr 1
    have htri : (j + 1) * (j + 2) / 2 = j * (j + 1) / 2 + (j + 1) := by
      have heven : 2 ∣ j * (j + 1) := (Nat.even_mul_succ_self j).two_dvd
      obtain ⟨t, ht⟩ := heven
      have h1 : (j + 1) * (j + 2) = 2 * (t + (j + 1)) := by nlinarith
      rw [ht, h1]
      omega
    exact htri.symm

/-- **Unconditional Exclusion of the Minimal Half-Rate `{K, K + 1}` Quadratic Family
(`M = a * (K * (K + 1) / 2)`) from ALL `ℤ_{(2)}`-Rational Orbits**:
Strictly doubles the run-transition density of Module #59's `V_sqrt_balanced` (at `a = 1`). -/
theorem half_rate_balanced_quadratic_no_rational_orbit {a K q : ℕ}
    (ha : 1 ≤ a) (hK : 1 ≤ K) (hq : Odd q)
    (orb : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * orb (t + 1) = 3 * orb t + (q : ℤ) * (halfRateBalancedEps a K t : ℤ)) :
    False := by
  let M : ℕ := a * (K * (K + 1) / 2)
  have hKK_pos : 1 ≤ K * (K + 1) / 2 := by
    have : 2 ≤ K * (K + 1) := by nlinarith
    omega
  have hM : 1 ≤ M := Nat.mul_pos ha hKK_pos
  have hT_mono : StrictMono (halfRateBalancedT a K) := by
    refine strictMono_nat_of_lt_succ ?_
    intro n
    simp only [halfRateBalancedT, halfRateBalancedGap]
    split_ifs <;> omega
  have hT_ge_id : ∀ n, n ≤ halfRateBalancedT a K n := by
    intro n
    induction n with
    | zero => simp [halfRateBalancedT]
    | succ r ih =>
      have hlt : halfRateBalancedT a K r < halfRateBalancedT a K (r + 1) :=
        hT_mono (Nat.lt_succ_self r)
      omega
  refine eventually_quadratic_gap_word_no_rational_orbit (g₁ := K) (g₂ := K + 1) (M := M)
    (q := q) (k₀ := 0) (c := 0) (d := 0) hK (by omega) (by omega) hM hq
    (T := halfRateBalancedT a K) (x := halfRateBalancedX a K)
    (g := halfRateBalancedGap K) (ε := halfRateBalancedEps a K)
    rfl rfl (halfRateBalancedX_strictMono ha hK)
    (fun k => by unfold halfRateBalancedGap; split_ifs <;> simp)
    (fun k => by
      unfold halfRateBalancedGap
      by_cases hKe : K % 2 = 0 <;> by_cases hke : k % 2 = 0
      · have h1 : (k + 1) % 2 = 1 := by omega
        simp [hKe, hke, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp [hKe, hke, h1]
      · have h1 : (k + 1) % 2 = 1 := by omega
        simp [hKe, hke, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp [hKe, hke, h1])
    (fun k n hlo hhi => by
      simp only [halfRateBalancedT, Nat.add_sub_cancel_left]
      rw [halfRateBalancedBlock_eq ha hK hlo hhi])
    (fun t => by unfold halfRateBalancedEps; split_ifs <;> simp)
    (fun t => by
      unfold halfRateBalancedEps
      constructor
      · intro h
        split_ifs at h with hex
        obtain ⟨n, _, hn⟩ := hex
        exact ⟨n, hn⟩
      · rintro ⟨n, hn⟩
        have hex : ∃ n ≤ t, halfRateBalancedT a K n = t := ⟨n, by have := hT_ge_id n; omega, hn⟩
        simp [hex])
    (fun k _ => by
      rw [halfRateBalanced_transition_times ha hK k]
      dsimp only [M]
      push_cast
      ring)
    orb horb

/-- **Unconditional Exclusion of the Minimal Half-Rate `{K, K + 1}` Quadratic Family
from ALL Positive `3/2`-Orbits**: immediate corollary at `q = 1`. -/
theorem half_rate_balanced_quadratic_no_positive_orbit {a K : ℕ}
    (ha : 1 ≤ a) (hK : 1 ≤ K)
    (orb : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * orb (t + 1) = 3 * orb t + (halfRateBalancedEps a K t : ℤ)) :
    False :=
  half_rate_balanced_quadratic_no_rational_orbit ha hK odd_one orb (fun t => by simpa using horb t)

end TschakaloffGeneralQuadraticWords
