import Mathlib

/-!
# GA-1 Sparse Height-1 Binomial Annihilator Exclusion (`r > 1.3727`) & Full-Entropy Staircase Class `Ω_{staircase, 2}` (Module #67)

100% elementary, zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-logarithm, zero-`Padic`
Lean 4 formalization of Round 37 / Section 42:

1. **Section 1 — Master 2-Term Height-1 Sparse Binomial Irrationality Theorem (Pure `ℤ`/`ℚ`, Zero Logs):**
   - For any strictly increasing sequence `e : ℕ → ℕ` (`StrictMono e`):
     - `d_gap e k := e (k + 1) - e k`
     - `D_deg e k := max (e k) (e (k - 1) + d_gap e k)`
     - `V_val e k := min (e (k + 2)) (2 * e (k + 1) - e k)`
     - `A_binom e k w := 1 + w ^ (d_gap e k)`
     - `B_trunc e k w := (∑ j ∈ Finset.range (k + 1), (-1)^j * w^(e j)) + (∑ j ∈ Finset.range k, (-1)^j * w^(e j + d_gap e k))`
   - `IsTwoAdicAltSeriesValue e p q`: pure-`ℤ` finite-truncation 2-adic alternating series predicate.
   - `sparse_binomial_exact_v2_nonzero`: for `k ≥ 1`, `StrictMono e`, `Odd q`, and
     `e (k + 2) ≠ 2 * e (k + 1) - e k`, the cleared integer `N_int e p q k` satisfies
     `(2 : ℤ) ^ (V_val e k) ∣ N_int e p q k`, `¬ ((2 : ℤ) ^ (V_val e k + 1) ∣ N_int e p q k)`,
     `N_int e p q k ≠ 0`, `(2 : ℤ) ^ (V_val e k) ≤ |N_int e p q k|`, and the uniform Archimedean
     bound `|N_int e p q k| ≤ (2 * |p| + 6 * q) * 3 ^ (D_deg e k)`.
   - `sparse_binomial_no_rational_value`: if `∀ C, ∃ k ≥ 1, e (k + 2) ≠ 2 * e (k + 1) - e k ∧ C * 3 ^ (D_deg e k) < 2 ^ (V_val e k)`,
     then for all `p : ℤ` and odd `q : ℕ`, `¬ IsTwoAdicAltSeriesValue e p q`.

2. **Section 2 — Exact Bridge to `{g₁, g₂}` / `{K, K + 1}` Gap-Word `ℤ_{(2)}`-Rational & Positive `3/2`-Orbits:**
   - Exact rational telescoping identity (`two_gap_telescoping_identity`) and pure-`ℤ` reduction
     `two_gap_orbit_to_alt_series` mapping any `{g₁, g₂}` (`1 ≤ g₁, g₂`, `g₁ ≠ g₂`) alternating
     gap-word `ℤ_{(2)}`-rational orbit to `IsTwoAdicAltSeriesValue (fun j => T (x (j + 1))) p' q'`
     with `Odd q'`.
   - `sparse_binomial_gap_word_no_rational_orbit` and `sparse_binomial_gap_word_no_positive_orbit`.

3. **Section 3 — Explicit Zero-Log `geom r` Corollary (`r ≥ 1.38`, Unconditional):**
   - Using `3 ^ 17 < 2 ^ 27` (`129140163 < 134217728`), proves:
     - `local_staircase_zero_log_growth`: any 4 consecutive switches `e (k - 1), e k, e (k + 1), e (k + 2)`
       with `138 * e (k - 1) ≤ 100 * e k`, `138 * e k ≤ 100 * e (k + 1) ≤ 160 * e k`, and
       `138 * e (k + 1) ≤ 100 * e (k + 2)` automatically satisfy `e (k + 2) ≠ 2 * e (k + 1) - e k`
       and `C * 3 ^ (D_deg e k) < 2 ^ (V_val e k)` whenever `8 * (C ^ 17 + 1) ≤ e (k - 1)`.
     - `geom_ratio_ge_138_no_rational_value`, `geom_ratio_ge_138_gap_word_no_rational_orbit`, and
       `geom_ratio_ge_138_gap_word_no_positive_orbit`: 100% unconditional exclusion for EVERY
       `StrictMono e` with `∀ k, 138 * e k ≤ 100 * e (k + 1)` (unifying `1.38 ≤ r ≤ 1.60` via the
       2-term sparse binomial annihilator and `r > 1.60` via the 1-term truncator).

4. **Section 4 — Full-Entropy Excluded Class `Ω_{staircase, 2}` Strictly Disjoint from `Ω_sparse`:**
   - Sparse 4-switch local staircases of ratio `∈ [1.38, 1.39]` inside `[stairStart m, stairEnd m)`
     (`stairStart m = 10000 * 1000 ^ m`, `stairEnd m = 29600 * 1000 ^ m`), with exact free-index
     density `N ≤ 3 * (stairFreeIndices N).card` for all `N` and
     `400 * (stairBlockedIndices (stairStart m)).card ≤ stairStart m` (full upper density `→ 1`,
     hence `> N / 2` along `N = stairStart m`).
   - `omegaStaircase2_no_rational_orbit` and `omegaStaircase2_no_positive_orbit` for all `K ≥ 2`.
   - `omegaStaircase2_exponential_prefixes`: explicit injection from
     `({n // n ∈ stairFreeIndices N} → Bool)` into length-`N` prefixes of `InOmegaStaircase2 K`.
   - `omegaStaircase2_disjoint_from_omegaSparse`: universal set-theoretic disjointness
     `∀ g, InOmegaStaircase2 K g → ¬ InOmegaSparse K g` (`Ω_{staircase, 2}(K) ∩ Ω_sparse(K) = ∅`).
-/

namespace SparseBinomialStaircaseExclusion

open scoped BigOperators

/-! ## Section 1: Master 2-Term Height-1 Sparse Binomial Irrationality Theorem (Pure `ℤ`/`ℚ`, Zero Logs) -/

/-- Gap between consecutive exponents `e k` and `e (k + 1)`. -/
def d_gap (e : ℕ → ℕ) (k : ℕ) : ℕ :=
  e (k + 1) - e k

/-- Clearing degree `D_k = max(e_k, e_{k-1} + d_k)` for the 2-term sparse binomial annihilator. -/
def D_deg (e : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (e k) (e (k - 1) + d_gap e k)

/-- Exact 2-adic valuation exponent `V_k = min(e_{k+2}, 2 e_{k+1} - e_k)`. -/
def V_val (e : ℕ → ℕ) (k : ℕ) : ℕ :=
  min (e (k + 2)) (2 * e (k + 1) - e k)

/-- Height-1 2-term sparse binomial multiplier `A_k(w) = 1 + w^(d_k)`. -/
def A_binom (e : ℕ → ℕ) (k : ℕ) (w : ℚ) : ℚ :=
  1 + w ^ (d_gap e k)

/-- Truncated approximant `B_k(w)` cancelling the `j = k + 1` and `j = k` cross-terms. -/
def B_trunc (e : ℕ → ℕ) (k : ℕ) (w : ℚ) : ℚ :=
  (∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * w ^ (e j)) +
    (∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * w ^ (e j + d_gap e k))

/-- Pure-`ℤ` 2-adic alternating-series value predicate: `p / q` agrees with
`∑_{j ≥ 0} (-1)^j (2/3)^(e j)` modulo `2^(e N)` for every `N : ℕ`. -/
def IsTwoAdicAltSeriesValue (e : ℕ → ℕ) (p : ℤ) (q : ℕ) : Prop :=
  ∀ N : ℕ, (2 : ℤ) ^ (e N) ∣
    ((3 : ℤ) ^ (e N) * p -
      (q : ℤ) * ∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j))

/-- Cleared integer `N_k` corresponding to
`3^(D_deg e k) * (A_binom e k (2/3) * p - q * B_trunc e k (2/3))`. -/
def N_int (e : ℕ → ℕ) (p : ℤ) (q k : ℕ) : ℤ :=
  ((3 : ℤ) ^ (D_deg e k) +
      (2 : ℤ) ^ (d_gap e k) * (3 : ℤ) ^ (D_deg e k - d_gap e k)) * p -
    (q : ℤ) *
      ((∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (D_deg e k - e j)) +
       (∑ j ∈ Finset.range k,
          (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j + d_gap e k) *
            (3 : ℤ) ^ (D_deg e k - (e j + d_gap e k))))

private lemma strictMono_id_le {e : ℕ → ℕ} (he : StrictMono e) (n : ℕ) : n ≤ e n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : e m < e (m + 1) := he (Nat.lt_succ_self m)
    omega

private lemma coprime_two_pow_three_pow (a b : ℕ) : IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) := by
  have h : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  exact (h.pow_left).pow_right

private lemma not_two_dvd_of_odd_nat {n : ℕ} (hn : Odd n) : ¬ ((2 : ℤ) ∣ (n : ℤ)) := by
  obtain ⟨r, hr⟩ := hn
  rintro ⟨t, ht⟩
  omega

private lemma not_two_dvd_three_pow (m : ℕ) : ¬ ((2 : ℤ) ∣ (3 : ℤ) ^ m) := by
  have hodd : Odd (3 ^ m) := Odd.pow (by decide : Odd 3)
  exact_mod_cast not_two_dvd_of_odd_nat hodd

private lemma not_two_pow_succ_dvd_odd_mul {V : ℕ} {z : ℤ} (hz : ¬ ((2 : ℤ) ∣ z)) :
    ¬ ((2 : ℤ) ^ (V + 1) ∣ (2 : ℤ) ^ V * z) := by
  rintro ⟨t, ht⟩
  have hpow : (2 : ℤ) ^ (V + 1) = (2 : ℤ) ^ V * 2 := by rw [pow_succ]
  rw [hpow, mul_assoc] at ht
  have hne : (2 : ℤ) ^ V ≠ 0 := by positivity
  have hzeq : z = 2 * t := mul_left_cancel₀ hne ht
  exact hz ⟨t, hzeq⟩

private lemma two_pow_dvd_and_not_succ_add {V : ℕ} {A B : ℤ}
    (hA1 : (2 : ℤ) ^ V ∣ A) (hA2 : ¬ ((2 : ℤ) ^ (V + 1) ∣ A))
    (hB : (2 : ℤ) ^ (V + 1) ∣ B) :
    (2 : ℤ) ^ V ∣ A + B ∧ ¬ ((2 : ℤ) ^ (V + 1) ∣ A + B) := by
  constructor
  · have hBV : (2 : ℤ) ^ V ∣ B := dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_succ V)) hB
    exact dvd_add hA1 hBV
  · intro hAB
    have hA : (2 : ℤ) ^ (V + 1) ∣ (A + B) - B := dvd_sub hAB hB
    rw [add_sub_cancel_right] at hA
    exact hA2 hA

private lemma two_pow_dvd_of_mul_three_pow_iff {V r : ℕ} {z : ℤ} :
    (2 : ℤ) ^ V ∣ (3 : ℤ) ^ r * z ↔ (2 : ℤ) ^ V ∣ z := by
  constructor
  · intro h
    exact (coprime_two_pow_three_pow V r).dvd_of_dvd_mul_left h
  · intro h
    exact dvd_mul_of_dvd_right h _

private lemma clear_three_pow_rat {D m : ℕ} (hm : m ≤ D) :
    (3 : ℚ) ^ D * (2 / 3 : ℚ) ^ m = (2 : ℚ) ^ m * (3 : ℚ) ^ (D - m) := by
  rw [div_pow]
  have h3ne : (3 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hsplit : (3 : ℚ) ^ D = (3 : ℚ) ^ m * (3 : ℚ) ^ (D - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [hsplit]
  field_simp [h3ne]

private lemma N_int_cast_rat {e : ℕ → ℕ} (he : StrictMono e) {k : ℕ} (hk : 1 ≤ k)
    (p : ℤ) (q : ℕ) :
    (N_int e p q k : ℚ) =
      (3 : ℚ) ^ (D_deg e k) *
        (A_binom e k (2 / 3) * (p : ℚ) - (q : ℚ) * B_trunc e k (2 / 3)) := by
  have hd_le : d_gap e k ≤ D_deg e k := by
    unfold D_deg
    exact le_trans (Nat.le_add_left _ _) (le_max_right _ _)
  unfold N_int A_binom B_trunc
  push_cast
  conv_rhs => rw [mul_sub, ← mul_assoc, mul_add, mul_one, clear_three_pow_rat hd_le]
  congr 1
  rw [show (3 : ℚ) ^ D_deg e k * ((q : ℚ) *
      (∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ e j +
       ∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j + d_gap e k))) =
      (q : ℚ) * ((3 : ℚ) ^ D_deg e k *
        (∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ e j +
         ∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j + d_gap e k))) by ring]
  congr 1
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [Finset.mem_range] at hj
    have hje : e j ≤ D_deg e k := by
      have h1 : e j ≤ e k := he.monotone (by omega)
      exact le_trans h1 (le_max_left _ _)
    rw [show (3 : ℚ) ^ D_deg e k * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ e j) =
        (-1 : ℚ) ^ j * ((3 : ℚ) ^ D_deg e k * (2 / 3 : ℚ) ^ e j) by ring]
    rw [clear_three_pow_rat hje]
    ring
  · refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [Finset.mem_range] at hj
    have hje : e j + d_gap e k ≤ D_deg e k := by
      have h1 : e j ≤ e (k - 1) := he.monotone (by omega)
      exact le_trans (Nat.add_le_add_right h1 _) (le_max_right _ _)
    rw [show (3 : ℚ) ^ D_deg e k * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j + d_gap e k)) =
        (-1 : ℚ) ^ j * ((3 : ℚ) ^ D_deg e k * (2 / 3 : ℚ) ^ (e j + d_gap e k)) by ring]
    rw [clear_three_pow_rat hje]
    ring

private lemma sparse_binomial_cancel_rat {e : ℕ → ℕ} (he : StrictMono e) {k N : ℕ}
    (hN : k + 3 ≤ N) (w : ℚ) :
    A_binom e k w * (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j)) - B_trunc e k w =
      (-1 : ℚ) ^ (k + 2) * w ^ (e (k + 2)) +
      (-1 : ℚ) ^ (k + 1) * w ^ (2 * e (k + 1) - e k) +
      (∑ j ∈ Finset.Ico (k + 3) N, (-1 : ℚ) ^ j * w ^ (e j)) +
      (∑ j ∈ Finset.Ico (k + 2) N, (-1 : ℚ) ^ j * w ^ (e j + d_gap e k)) := by
  have he_le : e k ≤ e (k + 1) := le_of_lt (he (Nat.lt_succ_self k))
  have hed1 : e k + d_gap e k = e (k + 1) := by
    unfold d_gap; omega
  have hed2 : e (k + 1) + d_gap e k = 2 * e (k + 1) - e k := by
    unfold d_gap; omega
  have hS1 : ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j) =
      (∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * w ^ (e j)) +
      (-1 : ℚ) ^ (k + 1) * w ^ (e (k + 1)) +
      (-1 : ℚ) ^ (k + 2) * w ^ (e (k + 2)) +
      ∑ j ∈ Finset.Ico (k + 3) N, (-1 : ℚ) ^ j * w ^ (e j) := by
    have hsplit : ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j) =
        (∑ j ∈ Finset.range (k + 3), (-1 : ℚ) ^ j * w ^ (e j)) +
        ∑ j ∈ Finset.Ico (k + 3) N, (-1 : ℚ) ^ j * w ^ (e j) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) hN).symm
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
  have hS2 : w ^ (d_gap e k) * (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j)) =
      (∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * w ^ (e j + d_gap e k)) +
      (-1 : ℚ) ^ k * w ^ (e k + d_gap e k) +
      (-1 : ℚ) ^ (k + 1) * w ^ (e (k + 1) + d_gap e k) +
      ∑ j ∈ Finset.Ico (k + 2) N, (-1 : ℚ) ^ j * w ^ (e j + d_gap e k) := by
    rw [Finset.mul_sum]
    have hcongr : ∑ j ∈ Finset.range N, w ^ (d_gap e k) * ((-1 : ℚ) ^ j * w ^ (e j)) =
        ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j + d_gap e k) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [pow_add]
      ring
    rw [hcongr]
    have hsplit : ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j + d_gap e k) =
        (∑ j ∈ Finset.range (k + 2), (-1 : ℚ) ^ j * w ^ (e j + d_gap e k)) +
        ∑ j ∈ Finset.Ico (k + 2) N, (-1 : ℚ) ^ j * w ^ (e j + d_gap e k) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)).symm
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
  unfold A_binom B_trunc
  rw [add_mul, one_mul, hS2, hS1, hed1, hed2]
  have hsign : (-1 : ℚ) ^ (k + 1) = -((-1 : ℚ) ^ k) := by rw [pow_succ]; ring
  rw [hsign]
  ring

private lemma geom_two_thirds_sum_le_three (m : ℕ) :
    ∑ j ∈ Finset.range m, (2 / 3 : ℚ) ^ j ≤ 3 := by
  have hr : (2 / 3 : ℚ) ≠ 1 := by norm_num
  rw [geom_sum_eq hr m]
  have hnn : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ m := by positivity
  have heq : ((2 / 3 : ℚ) ^ m - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℚ) ^ m) := by ring
  linarith

private lemma two_thirds_pow_anti {a b : ℕ} (hab : a ≤ b) :
    (2 / 3 : ℚ) ^ b ≤ (2 / 3 : ℚ) ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

/-- **Master 2-Term Height-1 Sparse Binomial Exact Valuation & Archimedean Bound Theorem**:
For any `StrictMono e`, `k ≥ 1`, `p : ℤ`, `Odd q`, `IsTwoAdicAltSeriesValue e p q`, and
`e (k + 2) ≠ 2 * e (k + 1) - e k`, the cleared integer `N_int e p q k` satisfies:
1. `(2 : ℤ) ^ (V_val e k) ∣ N_int e p q k` and `¬ ((2 : ℤ) ^ (V_val e k + 1) ∣ N_int e p q k)`,
2. `N_int e p q k ≠ 0` and `(2 : ℤ) ^ (V_val e k) ≤ |N_int e p q k|`,
3. `|N_int e p q k| ≤ (2 * |p| + 6 * (q : ℤ)) * (3 : ℤ) ^ (D_deg e k)`. -/
theorem sparse_binomial_exact_v2_nonzero {e : ℕ → ℕ} (he : StrictMono e)
    {p : ℤ} {q k : ℕ} (hk : 1 ≤ k) (hq : Odd q)
    (hval : IsTwoAdicAltSeriesValue e p q)
    (hne : e (k + 2) ≠ 2 * e (k + 1) - e k) :
    (2 : ℤ) ^ (V_val e k) ∣ N_int e p q k ∧
    ¬ ((2 : ℤ) ^ (V_val e k + 1) ∣ N_int e p q k) ∧
    N_int e p q k ≠ 0 ∧
    (2 : ℤ) ^ (V_val e k) ≤ |N_int e p q k| ∧
    |N_int e p q k| ≤ (2 * |p| + 6 * (q : ℤ)) * (3 : ℤ) ^ (D_deg e k) := by
  -- Choose truncation horizon N large enough that k + 3 ≤ N and V_val e k + 1 ≤ e N
  let N : ℕ := max (k + 3) (V_val e k + 1)
  have hN_k3 : k + 3 ≤ N := le_max_left _ _
  have hN_V : V_val e k + 1 ≤ e N :=
    le_trans (le_max_right _ _) (strictMono_id_le he N)
  let E : ℕ := e N + d_gap e k
  have hD_le_E : D_deg e k ≤ E := by
    unfold D_deg
    have h1 : e k ≤ e N := he.monotone (by omega)
    have h2 : e (k - 1) ≤ e N := he.monotone (by omega)
    dsimp only [E]
    exact max_le (le_trans h1 (Nat.le_add_right _ _)) (Nat.add_le_add_right h2 _)
  have he_le1 : e k ≤ e (k + 1) := le_of_lt (he (Nat.lt_succ_self k))
  have he_k2_le_E : e (k + 2) ≤ E := by
    have : e (k + 2) ≤ e N := he.monotone (by omega)
    dsimp only [E]; omega
  have he_2k1_le_E : 2 * e (k + 1) - e k ≤ E := by
    have : e (k + 1) ≤ e N := he.monotone (by omega)
    dsimp only [E, d_gap]; omega
  -- Pure-ℤ identity relating 3^(E - D_deg e k) * N_int to the 2-adic series tail
  let T_series : ℤ :=
    ((3 : ℤ) ^ (d_gap e k) + (2 : ℤ) ^ (d_gap e k)) *
      ((3 : ℤ) ^ (e N) * p -
        (q : ℤ) * ∑ j ∈ Finset.range N,
          (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j))
  let T_lead1 : ℤ :=
    (q : ℤ) * ((-1 : ℤ) ^ (k + 2) * (2 : ℤ) ^ (e (k + 2)) * (3 : ℤ) ^ (E - e (k + 2)))
  let T_lead2 : ℤ :=
    (q : ℤ) * ((-1 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (2 * e (k + 1) - e k) *
      (3 : ℤ) ^ (E - (2 * e (k + 1) - e k)))
  let T_tail1 : ℤ :=
    (q : ℤ) * ∑ j ∈ Finset.Ico (k + 3) N,
      (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (E - e j)
  let T_tail2 : ℤ :=
    (q : ℤ) * ∑ j ∈ Finset.Ico (k + 2) N,
      (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j + d_gap e k) * (3 : ℤ) ^ (E - (e j + d_gap e k))
  have hZ_eq : (3 : ℤ) ^ (E - D_deg e k) * N_int e p q k =
      T_series + (T_lead1 + T_lead2 + T_tail1 + T_tail2) := by
    have hQ : ((3 : ℤ) ^ (E - D_deg e k) * N_int e p q k : ℚ) =
        ((T_series + (T_lead1 + T_lead2 + T_tail1 + T_tail2) : ℤ) : ℚ) := by
      push_cast
      rw [N_int_cast_rat he hk p q]
      have h3E : (3 : ℚ) ^ (E - D_deg e k) * (3 : ℚ) ^ (D_deg e k) = (3 : ℚ) ^ E := by
        rw [← pow_add, Nat.sub_add_cancel hD_le_E]
      rw [← mul_assoc, h3E]
      let SN : ℚ := ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)
      have hdecomp :
          (3 : ℚ) ^ E * (A_binom e k (2 / 3) * (p : ℚ) - (q : ℚ) * B_trunc e k (2 / 3)) =
            (3 : ℚ) ^ E * A_binom e k (2 / 3) * ((p : ℚ) - (q : ℚ) * SN) +
            (q : ℚ) * ((3 : ℚ) ^ E * (A_binom e k (2 / 3) * SN - B_trunc e k (2 / 3))) := by
        ring
      rw [hdecomp]
      have hT_ser_q : (T_series : ℚ) =
          (3 : ℚ) ^ E * A_binom e k (2 / 3) * ((p : ℚ) - (q : ℚ) * SN) := by
        dsimp only [T_series, SN]
        push_cast
        unfold A_binom
        have hEsplit : (3 : ℚ) ^ E = (3 : ℚ) ^ (d_gap e k) * (3 : ℚ) ^ (e N) := by
          dsimp only [E]; rw [pow_add, mul_comm]
        have hA3 : (3 : ℚ) ^ (d_gap e k) * (1 + (2 / 3 : ℚ) ^ (d_gap e k)) =
            (3 : ℚ) ^ (d_gap e k) + (2 : ℚ) ^ (d_gap e k) := by
          rw [mul_add, mul_one, clear_three_pow_rat le_rfl, Nat.sub_self, pow_zero, mul_one]
        have hSN3 : (3 : ℚ) ^ (e N) * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j) =
            ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 : ℚ) ^ (e j) * (3 : ℚ) ^ (e N - e j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [Finset.mem_range] at hj
          have hje : e j ≤ e N := he.monotone (le_of_lt hj)
          rw [show (3 : ℚ) ^ (e N) * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
              (-1 : ℚ) ^ j * ((3 : ℚ) ^ (e N) * (2 / 3 : ℚ) ^ (e j)) by ring]
          rw [clear_three_pow_rat hje]
          ring
        rw [hEsplit, show (3 : ℚ) ^ (d_gap e k) * (3 : ℚ) ^ (e N) *
            (1 + (2 / 3 : ℚ) ^ (d_gap e k)) *
            ((p : ℚ) - (q : ℚ) * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
            ((3 : ℚ) ^ (d_gap e k) * (1 + (2 / 3 : ℚ) ^ (d_gap e k))) *
              ((3 : ℚ) ^ (e N) * (p : ℚ) -
                (q : ℚ) * ((3 : ℚ) ^ (e N) *
                  ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j))) by ring]
        rw [hA3, hSN3]
      have hT_rem_q : (T_lead1 : ℚ) + (T_lead2 : ℚ) + (T_tail1 : ℚ) + (T_tail2 : ℚ) =
          (q : ℚ) * ((3 : ℚ) ^ E * (A_binom e k (2 / 3) * SN - B_trunc e k (2 / 3))) := by
        rw [sparse_binomial_cancel_rat he hN_k3 (2 / 3)]
        dsimp only [T_lead1, T_lead2, T_tail1, T_tail2]
        push_cast
        rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
        congr 1
        · congr 1
          · congr 1
            · rw [show (3 : ℚ) ^ E * ((-1 : ℚ) ^ (k + 2) * (2 / 3 : ℚ) ^ (e (k + 2))) =
                  (-1 : ℚ) ^ (k + 2) * ((3 : ℚ) ^ E * (2 / 3 : ℚ) ^ (e (k + 2))) by ring]
              rw [clear_three_pow_rat he_k2_le_E]
              ring
            · rw [show (3 : ℚ) ^ E * ((-1 : ℚ) ^ (k + 1) * (2 / 3 : ℚ) ^ (2 * e (k + 1) - e k)) =
                  (-1 : ℚ) ^ (k + 1) * ((3 : ℚ) ^ E * (2 / 3 : ℚ) ^ (2 * e (k + 1) - e k)) by ring]
              rw [clear_three_pow_rat he_2k1_le_E]
              ring
          · congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp only [Finset.mem_Ico] at hj
            have hje : e j ≤ E := by
              have : e j ≤ e N := he.monotone (le_of_lt hj.2)
              dsimp only [E]; omega
            rw [show (3 : ℚ) ^ E * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
                (-1 : ℚ) ^ j * ((3 : ℚ) ^ E * (2 / 3 : ℚ) ^ (e j)) by ring]
            rw [clear_three_pow_rat hje]
            ring
        · congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [Finset.mem_Ico] at hj
          have hje : e j + d_gap e k ≤ E := by
            have : e j ≤ e N := he.monotone (le_of_lt hj.2)
            dsimp only [E]; omega
          rw [show (3 : ℚ) ^ E * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j + d_gap e k)) =
              (-1 : ℚ) ^ j * ((3 : ℚ) ^ E * (2 / 3 : ℚ) ^ (e j + d_gap e k)) by ring]
          rw [clear_three_pow_rat hje]
          ring
      rw [hT_ser_q, hT_rem_q]
    exact_mod_cast hQ
  -- Divisibility of T_series, T_tail1, T_tail2 by 2^(V_val e k + 1)
  have hT_ser_dvd : (2 : ℤ) ^ (V_val e k + 1) ∣ T_series := by
    have h1 := hval N
    have h2 : (2 : ℤ) ^ (V_val e k + 1) ∣ (2 : ℤ) ^ (e N) := pow_dvd_pow (2 : ℤ) hN_V
    exact dvd_mul_of_dvd_right (dvd_trans h2 h1) _
  have hT_tail1_dvd : (2 : ℤ) ^ (V_val e k + 1) ∣ T_tail1 := by
    refine dvd_mul_of_dvd_right ?_ _
    refine Finset.dvd_sum ?_
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hlt : e (k + 2) < e j := he (by omega)
    have hVle : V_val e k + 1 ≤ e j := by
      unfold V_val
      have : min (e (k + 2)) (2 * e (k + 1) - e k) ≤ e (k + 2) := min_le_left _ _
      omega
    have hpow : (2 : ℤ) ^ (V_val e k + 1) ∣ (2 : ℤ) ^ (e j) := pow_dvd_pow (2 : ℤ) hVle
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  have hT_tail2_dvd : (2 : ℤ) ^ (V_val e k + 1) ∣ T_tail2 := by
    refine dvd_mul_of_dvd_right ?_ _
    refine Finset.dvd_sum ?_
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hlt : e (k + 1) < e j := he (by omega)
    have hVle : V_val e k + 1 ≤ e j + d_gap e k := by
      unfold V_val d_gap
      have : min (e (k + 2)) (2 * e (k + 1) - e k) ≤ 2 * e (k + 1) - e k := min_le_right _ _
      omega
    have hpow : (2 : ℤ) ^ (V_val e k + 1) ∣ (2 : ℤ) ^ (e j + d_gap e k) := pow_dvd_pow (2 : ℤ) hVle
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  -- Exact valuation of T_lead1 + T_lead2 using e (k + 2) ≠ 2 * e (k + 1) - e k
  have hodd_q : ¬ ((2 : ℤ) ∣ (q : ℤ)) := not_two_dvd_of_odd_nat hq
  have hlead_val :
      (2 : ℤ) ^ (V_val e k) ∣ (T_lead1 + T_lead2) ∧
      ¬ ((2 : ℤ) ^ (V_val e k + 1) ∣ (T_lead1 + T_lead2)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hVeq : V_val e k = e (k + 2) := min_eq_left (le_of_lt hlt)
      have h1 : (2 : ℤ) ^ (V_val e k) ∣ T_lead1 := by
        rw [hVeq]
        dsimp only [T_lead1]
        exact ⟨(q : ℤ) * ((-1 : ℤ) ^ (k + 2) * (3 : ℤ) ^ (E - e (k + 2))), by ring⟩
      have h1not : ¬ ((2 : ℤ) ^ (V_val e k + 1) ∣ T_lead1) := by
        rw [hVeq]
        have hrew : T_lead1 = (2 : ℤ) ^ (e (k + 2)) *
            ((q : ℤ) * ((-1 : ℤ) ^ (k + 2) * (3 : ℤ) ^ (E - e (k + 2)))) := by
          dsimp only [T_lead1]; ring
        rw [hrew]
        refine not_two_pow_succ_dvd_odd_mul ?_
        have hodd_prod : ¬ ((2 : ℤ) ∣ (q : ℤ) * (3 : ℤ) ^ (E - e (k + 2))) := by
          intro hd
          rcases Int.prime_two.dvd_or_dvd hd with hq2 | h32
          · exact hodd_q hq2
          · exact not_two_dvd_three_pow _ h32
        intro hd
        apply hodd_prod
        have hsign_sq : (-1 : ℤ) ^ (k + 2) * (-1 : ℤ) ^ (k + 2) = 1 := by
          rw [← mul_pow]; norm_num
        obtain ⟨t, ht⟩ := hd
        refine ⟨(-1 : ℤ) ^ (k + 2) * t, ?_⟩
        calc (q : ℤ) * (3 : ℤ) ^ (E - e (k + 2))
            = (-1 : ℤ) ^ (k + 2) * ((q : ℤ) * ((-1 : ℤ) ^ (k + 2) * (3 : ℤ) ^ (E - e (k + 2)))) := by
              linear_combination (q : ℤ) * (3 : ℤ) ^ (E - e (k + 2)) * hsign_sq.symm
          _ = (-1 : ℤ) ^ (k + 2) * (2 * t) := by rw [ht]
          _ = 2 * ((-1 : ℤ) ^ (k + 2) * t) := by ring
      have h2 : (2 : ℤ) ^ (V_val e k + 1) ∣ T_lead2 := by
        rw [hVeq]
        dsimp only [T_lead2]
        have hpow : (2 : ℤ) ^ (e (k + 2) + 1) ∣ (2 : ℤ) ^ (2 * e (k + 1) - e k) :=
          pow_dvd_pow (2 : ℤ) (by omega)
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _) _
      exact two_pow_dvd_and_not_succ_add h1 h1not h2
    · have hVeq : V_val e k = 2 * e (k + 1) - e k := min_eq_right (le_of_lt hgt)
      have h2 : (2 : ℤ) ^ (V_val e k) ∣ T_lead2 := by
        rw [hVeq]
        dsimp only [T_lead2]
        exact ⟨(q : ℤ) * ((-1 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (E - (2 * e (k + 1) - e k))), by ring⟩
      have h2not : ¬ ((2 : ℤ) ^ (V_val e k + 1) ∣ T_lead2) := by
        rw [hVeq]
        have hrew : T_lead2 = (2 : ℤ) ^ (2 * e (k + 1) - e k) *
            ((q : ℤ) * ((-1 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (E - (2 * e (k + 1) - e k)))) := by
          dsimp only [T_lead2]; ring
        rw [hrew]
        refine not_two_pow_succ_dvd_odd_mul ?_
        have hodd_prod : ¬ ((2 : ℤ) ∣ (q : ℤ) * (3 : ℤ) ^ (E - (2 * e (k + 1) - e k))) := by
          intro hd
          rcases Int.prime_two.dvd_or_dvd hd with hq2 | h32
          · exact hodd_q hq2
          · exact not_two_dvd_three_pow _ h32
        intro hd
        apply hodd_prod
        have hsign_sq : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1) = 1 := by
          rw [← mul_pow]; norm_num
        obtain ⟨t, ht⟩ := hd
        refine ⟨(-1 : ℤ) ^ (k + 1) * t, ?_⟩
        calc (q : ℤ) * (3 : ℤ) ^ (E - (2 * e (k + 1) - e k))
            = (-1 : ℤ) ^ (k + 1) *
                ((q : ℤ) * ((-1 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (E - (2 * e (k + 1) - e k)))) := by
              linear_combination (q : ℤ) * (3 : ℤ) ^ (E - (2 * e (k + 1) - e k)) * hsign_sq.symm
          _ = (-1 : ℤ) ^ (k + 1) * (2 * t) := by rw [ht]
          _ = 2 * ((-1 : ℤ) ^ (k + 1) * t) := by ring
      have h1 : (2 : ℤ) ^ (V_val e k + 1) ∣ T_lead1 := by
        rw [hVeq]
        dsimp only [T_lead1]
        have hpow : (2 : ℤ) ^ (2 * e (k + 1) - e k + 1) ∣ (2 : ℤ) ^ (e (k + 2)) :=
          pow_dvd_pow (2 : ℤ) (by omega)
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _) _
      rw [add_comm]
      exact two_pow_dvd_and_not_succ_add h2 h2not h1
  -- Combine with T_series + T_tail1 + T_tail2
  have hrest_dvd : (2 : ℤ) ^ (V_val e k + 1) ∣ (T_series + T_tail1 + T_tail2) :=
    dvd_add (dvd_add hT_ser_dvd hT_tail1_dvd) hT_tail2_dvd
  have htotal_val := two_pow_dvd_and_not_succ_add hlead_val.1 hlead_val.2 hrest_dvd
  have hZ_rew : (3 : ℤ) ^ (E - D_deg e k) * N_int e p q k =
      (T_lead1 + T_lead2) + (T_series + T_tail1 + T_tail2) := by
    rw [hZ_eq]; ring
  have hdvd : (2 : ℤ) ^ (V_val e k) ∣ N_int e p q k := by
    rw [← two_pow_dvd_of_mul_three_pow_iff (r := E - D_deg e k), hZ_rew]
    exact htotal_val.1
  have hndvd : ¬ ((2 : ℤ) ^ (V_val e k + 1) ∣ N_int e p q k) := by
    rw [← two_pow_dvd_of_mul_three_pow_iff (r := E - D_deg e k), hZ_rew]
    exact htotal_val.2
  have hne0 : N_int e p q k ≠ 0 := by
    intro h0
    apply hndvd
    rw [h0]
    exact dvd_zero _
  have hlb : (2 : ℤ) ^ (V_val e k) ≤ |N_int e p q k| := by
    have hpos : (0 : ℤ) < |N_int e p q k| := abs_pos.mpr hne0
    have hdvd_abs : (2 : ℤ) ^ (V_val e k) ∣ |N_int e p q k| := by
      rw [dvd_abs]; exact hdvd
    exact Int.le_of_dvd hpos hdvd_abs
  -- Uniform Archimedean upper bound via ℚ
  have hub : |N_int e p q k| ≤ (2 * |p| + 6 * (q : ℤ)) * (3 : ℤ) ^ (D_deg e k) := by
    have hub_q : ((|N_int e p q k| : ℤ) : ℚ) ≤
        (((2 * |p| + 6 * (q : ℤ)) * (3 : ℤ) ^ (D_deg e k) : ℤ) : ℚ) := by
      rw [Int.cast_abs, N_int_cast_rat he hk p q, abs_mul]
      have h3pos : (0 : ℚ) ≤ (3 : ℚ) ^ (D_deg e k) := by positivity
      rw [abs_of_nonneg h3pos]
      have hA_bound : |A_binom e k (2 / 3)| ≤ 2 := by
        unfold A_binom
        have hpow_le : (2 / 3 : ℚ) ^ (d_gap e k) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        have hpow_nn : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ (d_gap e k) := by positivity
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hB_bound : |B_trunc e k (2 / 3)| ≤ 6 := by
        unfold B_trunc
        have h1 : |∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)| ≤ 3 := by
          calc |∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)|
              ≤ ∑ j ∈ Finset.range (k + 1), |(-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range (k + 1), (2 / 3 : ℚ) ^ j := by
                refine Finset.sum_le_sum ?_
                intro j _
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                    abs_of_nonneg (by positivity)]
                exact two_thirds_pow_anti (strictMono_id_le he j)
            _ ≤ 3 := geom_two_thirds_sum_le_three (k + 1)
        have h2 : |∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j + d_gap e k)| ≤ 3 := by
          calc |∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j + d_gap e k)|
              ≤ ∑ j ∈ Finset.range k, |(-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j + d_gap e k)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range k, (2 / 3 : ℚ) ^ j := by
                refine Finset.sum_le_sum ?_
                intro j _
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                    abs_of_nonneg (by positivity)]
                exact two_thirds_pow_anti (le_trans (strictMono_id_le he j) (Nat.le_add_right _ _))
            _ ≤ 3 := geom_two_thirds_sum_le_three k
        exact le_trans (abs_add_le _ _) (by linarith)
      have hdiff_bound : |A_binom e k (2 / 3) * (p : ℚ) - (q : ℚ) * B_trunc e k (2 / 3)| ≤
          2 * |(p : ℚ)| + 6 * (q : ℚ) := by
        calc |A_binom e k (2 / 3) * (p : ℚ) - (q : ℚ) * B_trunc e k (2 / 3)|
            ≤ |A_binom e k (2 / 3) * (p : ℚ)| + |(q : ℚ) * B_trunc e k (2 / 3)| :=
              abs_sub _ _
          _ = |A_binom e k (2 / 3)| * |(p : ℚ)| + (q : ℚ) * |B_trunc e k (2 / 3)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q)]
          _ ≤ 2 * |(p : ℚ)| + (q : ℚ) * 6 := by
              have h1 := mul_le_mul_of_nonneg_right hA_bound (abs_nonneg (p : ℚ))
              have h2 := mul_le_mul_of_nonneg_left hB_bound (Nat.cast_nonneg q)
              linarith
          _ = 2 * |(p : ℚ)| + 6 * (q : ℚ) := by ring
      have hmul := mul_le_mul_of_nonneg_left hdiff_bound h3pos
      push_cast
      linarith
    exact_mod_cast hub_q
  exact ⟨hdvd, hndvd, hne0, hlb, hub⟩

/-- **Master 2-Term Height-1 Sparse Binomial Irrationality Theorem**:
If `StrictMono e` and for every `C : ℕ` there exists `k ≥ 1` with
`e (k + 2) ≠ 2 * e (k + 1) - e k` and `C * 3 ^ (D_deg e k) < 2 ^ (V_val e k)`,
then for ALL `p : ℤ` and odd `q : ℕ`, `¬ IsTwoAdicAltSeriesValue e p q`. -/
theorem sparse_binomial_no_rational_value {e : ℕ → ℕ} (he : StrictMono e)
    (hgrow : ∀ C : ℕ, ∃ k ≥ 1,
      e (k + 2) ≠ 2 * e (k + 1) - e k ∧ C * 3 ^ (D_deg e k) < 2 ^ (V_val e k)) :
    ∀ (p : ℤ) (q : ℕ), Odd q → ¬ IsTwoAdicAltSeriesValue e p q := by
  intro p q hq hval
  let C : ℕ := 2 * p.natAbs + 6 * q
  obtain ⟨k, hk, hne, hlt⟩ := hgrow C
  have ⟨_, _, _, hlb, hub⟩ := sparse_binomial_exact_v2_nonzero he hk hq hval hne
  have hle_int : (2 : ℤ) ^ (V_val e k) ≤ (C : ℤ) * (3 : ℤ) ^ (D_deg e k) := by
    have hCeq : (C : ℤ) = 2 * |p| + 6 * (q : ℤ) := by
      dsimp only [C]
      push_cast
      rfl
    rw [hCeq]
    exact le_trans hlb hub
  have hlt_int : (C : ℤ) * (3 : ℤ) ^ (D_deg e k) < (2 : ℤ) ^ (V_val e k) := by
    exact_mod_cast hlt
  omega

/-! ## Section 2: Exact Bridge to `{g₁, g₂}` / `{K, K + 1}` Gap-Word `ℤ_{(2)}`-Rational & Positive `3/2`-Orbits -/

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

private lemma alternating_alpha_diff {g₁ g₂ : ℕ} {g : ℕ → ℕ}
    (hg : ∀ k, g k = g₁ ∨ g k = g₂) (halt : ∀ k, g (k + 1) ≠ g k) (k : ℕ) :
    alphaGap (g (k + 1)) - alphaGap (g k) =
      -((-1 : ℚ) ^ (k + 1) * (alphaGap (g 1) - alphaGap (g 0))) := by
  have h1 := alternating_gap_parity hg halt k
  have h2 := alternating_gap_parity hg halt (k + 1)
  by_cases hmod : k % 2 = 0
  · have hmod1 : (k + 1) % 2 = 1 := by omega
    have hpow : (-1 : ℚ) ^ (k + 1) = -1 := by
      obtain ⟨r, hr⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
      rw [hr, pow_succ, pow_mul]; norm_num
    simp only [hmod, ↓reduceIte, hmod1, one_ne_zero] at h1 h2
    rw [h1, h2, hpow]; ring
  · have hmod1 : (k + 1) % 2 = 0 := by omega
    have hpow : (-1 : ℚ) ^ (k + 1) = 1 := by
      obtain ⟨r, hr⟩ : ∃ r, k + 1 = 2 * r := ⟨(k + 1) / 2, by omega⟩
      rw [hr, pow_mul]; norm_num
    simp only [hmod, ↓reduceIte, hmod1] at h1 h2
    rw [h1, h2, hpow]; ring

/-- Exact finite rational telescoping identity for any alternating `{g₁, g₂}` gap word. -/
theorem two_gap_telescoping_identity {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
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
    have hgm : 1 ≤ g m := by rcases hg m with h | h <;> omega
    have hblk := block_sum_identity hxle hgm (hstep m)
    rw [hsplit, mul_add, ih, hblk]
    cases m with
    | zero =>
      simp [hx0, hT0]; ring
    | succ j =>
      have hIco : Finset.Ico 1 (j + 2) = insert (j + 1) (Finset.Ico 1 (j + 1)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : j + 1 ∉ Finset.Ico 1 (j + 1) := by simp
      rw [hIco, Finset.sum_insert hnotmem]
      have hdiff := alternating_alpha_diff hg halt j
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
  · have hmin : min g₁ g₂ = g₁ := min_eq_left (le_of_lt hlt)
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
        exact ⟨a - b, by omega⟩
      exact Odd.mul (Odd.pow (by decide : Odd 3)) hodd_diff
    · rw [hmin]
      push_cast [Nat.cast_sub h32]
      have hg2_3 : (3 : ℚ) ^ (g₂ - 1) = (3 : ℚ) ^ (g₁ - 1) * (3 : ℚ) ^ (g₂ - g₁) := by
        rw [← pow_add]; congr 1; omega
      have hg2_2 : (2 : ℚ) ^ g₂ = (2 : ℚ) ^ g₁ * (2 : ℚ) ^ (g₂ - g₁) := by
        rw [← pow_add]; congr 1; omega
      rw [hg2_3, hg2_2]; ring
  · have hmin : min g₁ g₂ = g₂ := min_eq_right (le_of_lt hgt)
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
        exact ⟨a - b, by omega⟩
      exact Odd.mul (Odd.pow (by decide : Odd 3)) hodd_diff
    · rw [hmin]
      push_cast [Nat.cast_sub h32]
      have hg1_3 : (3 : ℚ) ^ (g₁ - 1) = (3 : ℚ) ^ (g₂ - 1) * (3 : ℚ) ^ (g₁ - g₂) := by
        rw [← pow_add]; congr 1; omega
      have hg1_2 : (2 : ℚ) ^ g₁ = (2 : ℚ) ^ g₂ * (2 : ℚ) ^ (g₁ - g₂) := by
        rw [← pow_add]; congr 1; omega
      rw [hg1_3, hg1_2]; ring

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
    exact ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (strictMono_id_le hx_mono (n + 1))⟩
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
      simp only [Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert hnotmem]
    have hε1 : ε (T n) = 1 := (hε_iff (T n)).mpr ⟨n, rfl⟩
    have hrest0 : ∑ t ∈ Finset.Ico (T n + 1) (T (n + 1)), (2 / 3 : ℚ) ^ t * (ε t : ℚ) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro t ht
      simp only [Finset.mem_Ico] at ht
      have hno : ¬ ∃ r, T r = t := by
        rintro ⟨r, hr⟩
        by_cases hrn : r ≤ n
        · have : T r ≤ T n := hT_mono.monotone hrn; omega
        · have : T (n + 1) ≤ T r := hT_mono.monotone (by omega); omega
      have hε0 : ε t = 0 := by
        rcases hε01 t with h | h
        · exact h
        · exact absurd ((hε_iff t).mp h) hno
      simp [hε0]
    rw [hε1, hrest0]
    simp

private lemma cleared_alphaGap_int {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    {v : ℕ} (hv : v = g₁ ∨ v = g₂) :
    ∃ z : ℤ,
      (((3 : ℤ) ^ g₁ - (2 : ℤ) ^ g₁ : ℤ) : ℚ) *
        (((3 : ℤ) ^ g₂ - (2 : ℤ) ^ g₂ : ℤ) : ℚ) * alphaGap v = (z : ℚ) := by
  have h1 : ((3 : ℚ) ^ g₁ - (2 : ℚ) ^ g₁) ≠ 0 := three_pow_sub_two_pow_ne_zero hg₁
  have h2 : ((3 : ℚ) ^ g₂ - (2 : ℚ) ^ g₂) ≠ 0 := three_pow_sub_two_pow_ne_zero hg₂
  rcases hv with h | h
  · rw [h]
    refine ⟨-(((3 : ℤ) ^ g₂ - (2 : ℤ) ^ g₂) * (3 : ℤ) ^ (g₁ - 1)), ?_⟩
    unfold alphaGap; push_cast; field_simp [h1]
  · rw [h]
    refine ⟨-(((3 : ℤ) ^ g₁ - (2 : ℤ) ^ g₁) * (3 : ℤ) ^ (g₂ - 1)), ?_⟩
    unfold alphaGap; push_cast; field_simp [h2]

/-- **Exact Bridge from `{g₁, g₂}` Gap-Word `ℤ_{(2)}`-Rational Orbits to `IsTwoAdicAltSeriesValue`**:
Any alternating `{g₁, g₂}` (`g₁ ≠ g₂`) gap-word `ℤ_{(2)}`-rational orbit produces `p' : ℤ` and
`Odd q'` such that `IsTwoAdicAltSeriesValue (fun j => T (x (j + 1))) p' q'`. -/
theorem two_gap_orbit_to_alt_series {g₁ g₂ q : ℕ}
    (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂) (hq : Odd q)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    ∃ (p' : ℤ) (q' : ℕ), Odd q' ∧
      IsTwoAdicAltSeriesValue (fun j => T (x (j + 1))) p' q' := by
  have hT_mono : StrictMono T := strictMono_T_of_blocks hg₁ hg₂ hx0 hx_mono hg hstep
  let e : ℕ → ℕ := fun j => T (x (j + 1))
  have he_mono : StrictMono e := fun i j hij => hT_mono (hx_mono (Nat.add_lt_add_right hij 1))
  let μ : ℕ := min g₁ g₂
  have he0_ge : μ ≤ e 0 := by
    have hx1 : 1 ≤ x 1 := by
      have := hx_mono (Nat.zero_lt_one); omega
    have hTblk := block_T_formula (a := x 0) (b := x 1) (g := g 0)
      (by rcases hg 0 with h | h <;> omega) (hstep 0) (x 1 - x 0) le_rfl
    rw [hx0, Nat.sub_zero, Nat.zero_add, hT0, zero_add] at hTblk
    have hgm : μ ≤ g 0 := by
      dsimp only [μ]; rcases hg 0 with h | h
      · rw [h]; exact min_le_left _ _
      · rw [h]; exact min_le_right _ _
    have hle : g 0 ≤ x 1 * g 0 := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [e]
    simp only [zero_add]
    omega
  have he_step_ge : ∀ N : ℕ, μ ≤ e (N + 1) - e N := by
    intro N
    have hxlt : x (N + 1) < x (N + 2) := hx_mono (Nat.lt_succ_self (N + 1))
    have hgm1 : 1 ≤ g (N + 1) := by rcases hg (N + 1) with h | h <;> omega
    have hTblk := block_T_formula (a := x (N + 1)) (b := x (N + 2)) (g := g (N + 1))
      hgm1 (hstep (N + 1)) (x (N + 2) - x (N + 1)) le_rfl
    rw [Nat.add_sub_cancel' (le_of_lt hxlt)] at hTblk
    have hgm : μ ≤ g (N + 1) := by
      dsimp only [μ]; rcases hg (N + 1) with h | h
      · rw [h]; exact min_le_left _ _
      · rw [h]; exact min_le_right _ _
    have hle : g (N + 1) ≤ (x (N + 2) - x (N + 1)) * g (N + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [e]
    have hN2 : N + 1 + 1 = N + 2 := by omega
    rw [hN2]
    omega
  let D₁ : ℤ := (3 : ℤ) ^ g₁ - (2 : ℤ) ^ g₁
  let D₂ : ℤ := (3 : ℤ) ^ g₂ - (2 : ℤ) ^ g₂
  obtain ⟨s_jump, u_gap, hs_jump, hu_gap, hjump_eq⟩ :
      ∃ (s_jump : ℤ) (u_gap : ℕ),
        (s_jump = 1 ∨ s_jump = -1) ∧ Odd u_gap ∧
          (D₁ : ℚ) * (D₂ : ℚ) * (alphaGap (g 1) - alphaGap (g 0)) =
            (s_jump : ℚ) * (2 : ℚ) ^ μ * (u_gap : ℚ) := by
    obtain ⟨s0, u0, hs0, hu0, heq0⟩ := alphaGap_diff_exact_two_val hg₁ hg₂ hgne
    have h01 : g 1 ≠ g 0 := halt 0
    rcases hg 0 with hg0 | hg0 <;> rcases hg 1 with hg1 | hg1
    · exact absurd (hg1.trans hg0.symm) h01
    · refine ⟨s0, u0, hs0, hu0, ?_⟩
      rw [hg0, hg1]; exact heq0
    · refine ⟨-s0, u0, ?_, hu0, ?_⟩
      · rcases hs0 with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rw [hg0, hg1]
        have hneg : alphaGap g₁ - alphaGap g₂ = -(alphaGap g₂ - alphaGap g₁) := by ring
        rw [hneg, mul_neg, heq0]; push_cast; ring
    · exact absurd (hg1.trans hg0.symm) h01
  obtain ⟨α₀_int, hα₀⟩ := cleared_alphaGap_int hg₁ hg₂ (hg 0)
  let P₀ : ℤ := D₁ * D₂ * a 0 - (q : ℤ) * α₀_int
  have htel := two_gap_telescoping_identity hg₁ hg₂ hT0 hx0 hx_mono hg halt hstep
  have horb_sum := orbit_rat_sum_identity horb
  have hind := indicator_sum_eq hT0 hT_mono hε01 hε_iff
  -- For every N, obtain integer R_N satisfying the cleared telescoping identity
  have hR_exists : ∀ N : ℕ, ∃ R_N : ℤ,
      (3 : ℤ) ^ (e N) * P₀ -
        (q : ℤ) * s_jump * (2 : ℤ) ^ μ * (u_gap : ℤ) *
          (∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j)) =
        (2 : ℤ) ^ (e N) * R_N := by
    intro N
    obtain ⟨αN_int, hαN⟩ := cleared_alphaGap_int hg₁ hg₂ (hg N)
    refine ⟨D₁ * D₂ * a (e N) - (q : ℤ) * αN_int, ?_⟩
    have hQ : (((3 : ℤ) ^ (e N) * P₀ -
        (q : ℤ) * s_jump * (2 : ℤ) ^ μ * (u_gap : ℤ) *
          (∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j)) : ℤ) : ℚ) =
        (((2 : ℤ) ^ (e N) * (D₁ * D₂ * a (e N) - (q : ℤ) * αN_int) : ℤ) : ℚ) := by
      have horb_m := horb_sum (T (x (N + 1)))
      rw [hind (x (N + 1))] at horb_m
      have htel_m := htel (N + 1)
      simp only [Nat.add_sub_cancel] at htel_m
      -- Reindex Finset.Ico 1 (N + 1) to Finset.range N
      have hreindex :
          ∑ k ∈ Finset.Ico 1 (N + 1), (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k)) =
            -(∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; dsimp only at h; omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_range] at hj
          refine ⟨j + 1, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Ico]; omega
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          have hk1 : k - 1 + 1 = k := by omega
          have hpow : (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k - 1)) := by
            conv_lhs => rw [← hk1, pow_succ]
            ring
          dsimp only [e]
          rw [hk1, hpow]
          ring
      rw [hreindex] at htel_m
      have hrat_eq :
          (a 0 : ℚ) - (q : ℚ) * alphaGap (g 0) -
            (q : ℚ) * (alphaGap (g 1) - alphaGap (g 0)) *
              (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
            (2 / 3 : ℚ) ^ (e N) * ((a (e N) : ℚ) - (q : ℚ) * alphaGap (g N)) := by
        dsimp only [e]
        linear_combination (q : ℚ) * htel_m - horb_m
      have hmul := congrArg (fun z : ℚ => (3 : ℚ) ^ (e N) * ((D₁ : ℚ) * (D₂ : ℚ) * z)) hrat_eq
      have hsum_clear :
          (3 : ℚ) ^ (e N) * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j) =
            ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 : ℚ) ^ (e j) * (3 : ℚ) ^ (e N - e j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp only [Finset.mem_range] at hj
        have hje : e j ≤ e N := he_mono.monotone (le_of_lt hj)
        rw [show (3 : ℚ) ^ (e N) * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
            (-1 : ℚ) ^ j * ((3 : ℚ) ^ (e N) * (2 / 3 : ℚ) ^ (e j)) by ring]
        rw [clear_three_pow_rat hje]; ring
      have h23_clear : (3 : ℚ) ^ (e N) * (2 / 3 : ℚ) ^ (e N) = (2 : ℚ) ^ (e N) := by
        rw [clear_three_pow_rat le_rfl, Nat.sub_self, pow_zero, mul_one]
      dsimp only [P₀]
      push_cast
      have hα₀' : (D₁ : ℚ) * (D₂ : ℚ) * alphaGap (g 0) = (α₀_int : ℚ) := by
        dsimp only [D₁, D₂]; exact hα₀
      have hαN' : (D₁ : ℚ) * (D₂ : ℚ) * alphaGap (g N) = (αN_int : ℚ) := by
        dsimp only [D₁, D₂]; exact hαN
      calc (3 : ℚ) ^ (e N) * ((D₁ : ℚ) * (D₂ : ℚ) * (a 0 : ℚ) - (q : ℚ) * (α₀_int : ℚ)) -
            (q : ℚ) * (s_jump : ℚ) * (2 : ℚ) ^ μ * (u_gap : ℚ) *
              ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 : ℚ) ^ (e j) * (3 : ℚ) ^ (e N - e j)
          = (3 : ℚ) ^ (e N) * ((D₁ : ℚ) * (D₂ : ℚ) * (a 0 : ℚ) -
              (q : ℚ) * ((D₁ : ℚ) * (D₂ : ℚ) * alphaGap (g 0))) -
            (q : ℚ) * ((D₁ : ℚ) * (D₂ : ℚ) * (alphaGap (g 1) - alphaGap (g 0))) *
              ((3 : ℚ) ^ (e N) * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) := by
            rw [hα₀', hjump_eq, hsum_clear]; ring
        _ = (3 : ℚ) ^ (e N) * ((D₁ : ℚ) * (D₂ : ℚ) *
              ((a 0 : ℚ) - (q : ℚ) * alphaGap (g 0) -
                (q : ℚ) * (alphaGap (g 1) - alphaGap (g 0)) *
                  ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j))) := by ring
        _ = (3 : ℚ) ^ (e N) * ((D₁ : ℚ) * (D₂ : ℚ) *
              ((2 / 3 : ℚ) ^ (e N) * ((a (e N) : ℚ) - (q : ℚ) * alphaGap (g N)))) := hmul
        _ = ((3 : ℚ) ^ (e N) * (2 / 3 : ℚ) ^ (e N)) *
              ((D₁ : ℚ) * (D₂ : ℚ) * (a (e N) : ℚ) -
                (q : ℚ) * ((D₁ : ℚ) * (D₂ : ℚ) * alphaGap (g N))) := by ring
        _ = (2 : ℚ) ^ (e N) * ((D₁ : ℚ) * (D₂ : ℚ) * (a (e N) : ℚ) - (q : ℚ) * (αN_int : ℚ)) := by
            rw [h23_clear, hαN']
    exact_mod_cast hQ
  -- Extract 2^μ ∣ P₀ from N = 0
  have hP₀_dvd : (2 : ℤ) ^ μ ∣ P₀ := by
    obtain ⟨R₀, hR₀⟩ := hR_exists 0
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero] at hR₀
    have hd1 : (2 : ℤ) ^ μ ∣ (3 : ℤ) ^ (e 0) * P₀ := by
      rw [hR₀]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) he0_ge) _
    exact two_pow_dvd_of_mul_three_pow_iff.mp hd1
  obtain ⟨P₁, hP₁⟩ := hP₀_dvd
  -- Show IsTwoAdicAltSeriesValue e (s_jump * P₁) (q * u_gap)
  refine ⟨s_jump * P₁, q * u_gap, Odd.mul hq hu_gap, ?_⟩
  intro N
  obtain ⟨R_N, hR_N⟩ := hR_exists N
  obtain ⟨R_N1, hR_N1⟩ := hR_exists (N + 1)
  have hμ_le_N : μ ≤ e N := le_trans he0_ge (he_mono.monotone (Nat.zero_le N))
  have hμ_le_N1 : μ ≤ e (N + 1) := le_trans he0_ge (he_mono.monotone (Nat.zero_le (N + 1)))
  have hN_le_N1 : e N ≤ e (N + 1) := le_of_lt (he_mono (Nat.lt_succ_self N))
  have h2μ_ne : (2 : ℤ) ^ μ ≠ 0 := by positivity
  -- Cancel 2^μ from hR_N and hR_N1
  have hred_N :
      (3 : ℤ) ^ (e N) * P₁ -
        (q : ℤ) * s_jump * (u_gap : ℤ) *
          (∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j)) =
        (2 : ℤ) ^ (e N - μ) * R_N := by
    apply mul_left_cancel₀ h2μ_ne
    have hpow : (2 : ℤ) ^ μ * (2 : ℤ) ^ (e N - μ) = (2 : ℤ) ^ (e N) := by
      rw [← pow_add, Nat.add_sub_of_le hμ_le_N]
    rw [← mul_assoc, hpow, ← hR_N, hP₁]
    ring
  have hred_N1 :
      (3 : ℤ) ^ (e (N + 1)) * P₁ -
        (q : ℤ) * s_jump * (u_gap : ℤ) *
          (∑ j ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e (N + 1) - e j)) =
        (2 : ℤ) ^ (e (N + 1) - μ) * R_N1 := by
    apply mul_left_cancel₀ h2μ_ne
    have hpow : (2 : ℤ) ^ μ * (2 : ℤ) ^ (e (N + 1) - μ) = (2 : ℤ) ^ (e (N + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hμ_le_N1]
    rw [← mul_assoc, hpow, ← hR_N1, hP₁]
    ring
  -- Show 2^μ ∣ R_N using e N ≤ e (N + 1) - μ
  have hR_N_dvd : (2 : ℤ) ^ μ ∣ R_N := by
    have hsum_step :
        ∑ j ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e (N + 1) - e j) =
          (3 : ℤ) ^ (e (N + 1) - e N) *
            (∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j)) +
          (-1 : ℤ) ^ N * (2 : ℤ) ^ (e N) * (3 : ℤ) ^ (e (N + 1) - e N) := by
      rw [Finset.sum_range_succ]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp only [Finset.mem_range] at hj
      have hje : e j ≤ e N := he_mono.monotone (le_of_lt hj)
      have h3eq : (3 : ℤ) ^ (e (N + 1) - e j) =
          (3 : ℤ) ^ (e (N + 1) - e N) * (3 : ℤ) ^ (e N - e j) := by
        rw [← pow_add]; congr 1; omega
      rw [h3eq]; ring
    have h3split : (3 : ℤ) ^ (e (N + 1)) = (3 : ℤ) ^ (e (N + 1) - e N) * (3 : ℤ) ^ (e N) := by
      rw [← pow_add, Nat.sub_add_cancel hN_le_N1]
    have hdiff_eq :
        (2 : ℤ) ^ (e N - μ) * ((3 : ℤ) ^ (e (N + 1) - e N) * R_N) =
          (2 : ℤ) ^ (e (N + 1) - μ) * R_N1 +
          (q : ℤ) * s_jump * (u_gap : ℤ) *
            ((-1 : ℤ) ^ N * (2 : ℤ) ^ (e N) * (3 : ℤ) ^ (e (N + 1) - e N)) := by
      have hmul := congrArg (fun z : ℤ => (3 : ℤ) ^ (e (N + 1) - e N) * z) hred_N
      rw [hsum_step, h3split] at hred_N1
      linear_combination hred_N1 - hmul
    have hstep_le : e N ≤ e (N + 1) - μ := by
      have := he_step_ge N; omega
    have h2eN_dvd_rhs : (2 : ℤ) ^ (e N) ∣
        (2 : ℤ) ^ (e N - μ) * ((3 : ℤ) ^ (e (N + 1) - e N) * R_N) := by
      rw [hdiff_eq]
      refine dvd_add ?_ ?_
      · exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) hstep_le) _
      · exact ⟨(q : ℤ) * s_jump * (u_gap : ℤ) * ((-1 : ℤ) ^ N * (3 : ℤ) ^ (e (N + 1) - e N)),
          by ring⟩
    have h2μ_dvd : (2 : ℤ) ^ μ ∣ (3 : ℤ) ^ (e (N + 1) - e N) * R_N := by
      obtain ⟨t, ht⟩ := h2eN_dvd_rhs
      have hpow : (2 : ℤ) ^ (e N) = (2 : ℤ) ^ (e N - μ) * (2 : ℤ) ^ μ := by
        rw [← pow_add, Nat.sub_add_cancel hμ_le_N]
      rw [hpow, mul_assoc] at ht
      have hne0 : (2 : ℤ) ^ (e N - μ) ≠ 0 := by positivity
      exact ⟨t, mul_left_cancel₀ hne0 ht⟩
    exact two_pow_dvd_of_mul_three_pow_iff.mp h2μ_dvd
  -- Multiply hred_N by s_jump (using s_jump^2 = 1)
  have hs_sq : s_jump * s_jump = 1 := by
    rcases hs_jump with rfl | rfl <;> norm_num
  have hfinal_eq :
      (3 : ℤ) ^ (e N) * (s_jump * P₁) -
        ((q * u_gap : ℕ) : ℤ) *
          ∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j) =
        s_jump * ((2 : ℤ) ^ (e N - μ) * R_N) := by
    push_cast
    linear_combination s_jump * hred_N +
      (q : ℤ) * (u_gap : ℤ) *
        (∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j)) * hs_sq
  rw [hfinal_eq]
  obtain ⟨r, hr⟩ := hR_N_dvd
  rw [hr]
  refine ⟨s_jump * r, ?_⟩
  have hpow : (2 : ℤ) ^ (e N) = (2 : ℤ) ^ (e N - μ) * (2 : ℤ) ^ μ := by
    rw [← pow_add, Nat.sub_add_cancel hμ_le_N]
  rw [hpow]
  ring

/-- **Sparse Binomial Gap-Word `ℤ_{(2)}`-Rational Orbit Exclusion**:
NO `{g₁, g₂}` (`g₁ ≠ g₂`) alternating gap word whose switch sequence `e j = T (x (j + 1))`
satisfies the zero-log sparse-binomial condition admits a `ℤ_{(2)}`-rational `3/2`-orbit. -/
theorem sparse_binomial_gap_word_no_rational_orbit
    {g₁ g₂ q : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂) (hq : Odd q)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hgrow : ∀ C : ℕ, ∃ k ≥ 1,
      T (x (k + 3)) ≠ 2 * T (x (k + 2)) - T (x (k + 1)) ∧
      C * 3 ^ (D_deg (fun j => T (x (j + 1))) k) < 2 ^ (V_val (fun j => T (x (j + 1))) k))
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    False := by
  have hT_mono : StrictMono T := strictMono_T_of_blocks hg₁ hg₂ hx0 hx_mono hg hstep
  have he_mono : StrictMono (fun j => T (x (j + 1))) :=
    fun i j hij => hT_mono (hx_mono (Nat.add_lt_add_right hij 1))
  obtain ⟨p', q', hq', hval⟩ :=
    two_gap_orbit_to_alt_series hg₁ hg₂ hgne hq hT0 hx0 hx_mono hg halt hstep hε01 hε_iff a horb
  exact sparse_binomial_no_rational_value he_mono hgrow p' q' hq' hval

/-- **Sparse Binomial Gap-Word Positive `3/2`-Orbit Exclusion** (`q = 1` specialization). -/
theorem sparse_binomial_gap_word_no_positive_orbit
    {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hgrow : ∀ C : ℕ, ∃ k ≥ 1,
      T (x (k + 3)) ≠ 2 * T (x (k + 2)) - T (x (k + 1)) ∧
      C * 3 ^ (D_deg (fun j => T (x (j + 1))) k) < 2 ^ (V_val (fun j => T (x (j + 1))) k))
    (y : ℕ → ℕ)
    (horb : ∀ t : ℕ, 2 * y (t + 1) = 3 * y t + ε t) :
    False := by
  refine sparse_binomial_gap_word_no_rational_orbit hg₁ hg₂ hgne odd_one
    hT0 hx0 hx_mono hg halt hstep hε01 hε_iff hgrow (fun t => (y t : ℤ)) ?_
  intro t
  have := horb t
  omega

/-! ## Section 3: Explicit Zero-Log `geom r` Corollary (`r ≥ 1.38`, Unconditional) -/

private lemma three_pow_17_lt_two_pow_27 : 3 ^ 17 < 2 ^ 27 := by norm_num

private lemma pow_17_growth_from_linear_margin {C D V m : ℕ}
    (hmargin : 27 * D + m ≤ 17 * V) (hm : C ^ 17 < 2 ^ m) :
    C * 3 ^ D < 2 ^ V := by
  have h3_le : (3 ^ D) ^ 17 ≤ 2 ^ (27 * D) := by
    calc (3 ^ D) ^ 17 = (3 ^ 17) ^ D := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 ^ 27) ^ D := Nat.pow_le_pow_left (le_of_lt three_pow_17_lt_two_pow_27) D
      _ = 2 ^ (27 * D) := by rw [← pow_mul]
  have hpow_lt : (C * 3 ^ D) ^ 17 < (2 ^ V) ^ 17 := by
    calc (C * 3 ^ D) ^ 17
        = C ^ 17 * (3 ^ D) ^ 17 := mul_pow C (3 ^ D) 17
      _ ≤ C ^ 17 * 2 ^ (27 * D) := Nat.mul_le_mul_left _ h3_le
      _ < 2 ^ m * 2 ^ (27 * D) := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2 ^ (27 * D + m) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (17 * V) := Nat.pow_le_pow_right (by norm_num) hmargin
      _ = (2 ^ V) ^ 17 := by rw [← pow_mul, mul_comm]
  by_contra hge
  push Not at hge
  have : (2 ^ V) ^ 17 ≤ (C * 3 ^ D) ^ 17 := Nat.pow_le_pow_left hge 17
  omega

/-- **Local 4-Switch Zero-Log Growth Lemma**:
Whenever 4 consecutive switches `e (k - 1), e k, e (k + 1), e (k + 2)` (`k ≥ 1`) satisfy
`138 * e (k - 1) ≤ 100 * e k`, `138 * e k ≤ 100 * e (k + 1) ≤ 160 * e k`,
`138 * e (k + 1) ≤ 100 * e (k + 2)`, and `8 * (C ^ 17 + 1) ≤ e (k - 1)`, we AUTOMATICALLY get
`e (k + 2) ≠ 2 * e (k + 1) - e k` and `C * 3 ^ (D_deg e k) < 2 ^ (V_val e k)`! -/
theorem local_staircase_zero_log_growth {e : ℕ → ℕ} {k C : ℕ}
    (hr1 : 138 * e (k - 1) ≤ 100 * e k)
    (hr2_lo : 138 * e k ≤ 100 * e (k + 1))
    (hr2_hi : 100 * e (k + 1) ≤ 160 * e k)
    (hr3 : 138 * e (k + 1) ≤ 100 * e (k + 2))
    (he_pos : 1 ≤ e (k + 1))
    (hsize : 8 * (C ^ 17 + 1) ≤ e (k - 1)) :
    e (k + 2) ≠ 2 * e (k + 1) - e k ∧ C * 3 ^ (D_deg e k) < 2 ^ (V_val e k) := by
  have hlt_V : 2 * e (k + 1) - e k < e (k + 2) := by omega
  have hne : e (k + 2) ≠ 2 * e (k + 1) - e k := ne_of_gt hlt_V
  have hVeq : V_val e k = 2 * e (k + 1) - e k := min_eq_right (le_of_lt hlt_V)
  have hmargin : 27 * D_deg e k + (C ^ 17 + 1) ≤ 17 * V_val e k := by
    rw [hVeq]
    unfold D_deg d_gap
    rcases le_total (e k) (e (k - 1) + (e (k + 1) - e k)) with hmax | hmax
    · rw [max_eq_right hmax]; omega
    · rw [max_eq_left hmax]; omega
  have hm : C ^ 17 < 2 ^ (C ^ 17 + 1) :=
    lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self)
  exact ⟨hne, pow_17_growth_from_linear_margin hmargin hm⟩

/-- 1-term truncator exact valuation & Archimedean bound (handles the `r > 1.60` branch cleanly). -/
private lemma one_term_trunc_bound {e : ℕ → ℕ} (he : StrictMono e)
    {p : ℤ} {q : ℕ} (hq : Odd q) (hval : IsTwoAdicAltSeriesValue e p q) (k : ℕ) :
    (2 : ℤ) ^ (e (k + 1)) ≤ (|p| + 3 * (q : ℤ)) * (3 : ℤ) ^ (e k) := by
  let M_k : ℤ :=
    (3 : ℤ) ^ (e k) * p -
      (q : ℤ) * ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e k - e j)
  have hlt1 : e k < e (k + 1) := he (Nat.lt_succ_self k)
  have hlt2 : e (k + 1) < e (k + 2) := he (Nat.lt_succ_self (k + 1))
  have hstep_eq :
      (3 : ℤ) ^ (e (k + 2)) * p -
        (q : ℤ) * ∑ j ∈ Finset.range (k + 2),
          (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e (k + 2) - e j) =
        (3 : ℤ) ^ (e (k + 2) - e k) * M_k -
        (q : ℤ) * ((-1 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (e (k + 1)) *
          (3 : ℤ) ^ (e (k + 2) - e (k + 1))) := by
    rw [Finset.sum_range_succ]
    have h3 : (3 : ℤ) ^ (e (k + 2)) = (3 : ℤ) ^ (e (k + 2) - e k) * (3 : ℤ) ^ (e k) := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt (lt_trans hlt1 hlt2))]
    have hsum :
        ∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e (k + 2) - e j) =
          (3 : ℤ) ^ (e (k + 2) - e k) *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e k - e j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp only [Finset.mem_range] at hj
      have hje : e j ≤ e k := he.monotone (by omega)
      have h3j : (3 : ℤ) ^ (e (k + 2) - e j) =
          (3 : ℤ) ^ (e (k + 2) - e k) * (3 : ℤ) ^ (e k - e j) := by
        rw [← pow_add]; congr 1; omega
      rw [h3j]; ring
    dsimp only [M_k]
    rw [h3, hsum]; ring
  have h2_k2 : (2 : ℤ) ^ (e (k + 1) + 1) ∣
      ((3 : ℤ) ^ (e (k + 2)) * p -
        (q : ℤ) * ∑ j ∈ Finset.range (k + 2),
          (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e (k + 2) - e j)) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hval (k + 2))
  let L_term : ℤ :=
    (q : ℤ) * ((-1 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (e (k + 1)) * (3 : ℤ) ^ (e (k + 2) - e (k + 1)))
  have hL_dvd : (2 : ℤ) ^ (e (k + 1)) ∣ L_term := by
    dsimp only [L_term]
    exact ⟨(q : ℤ) * ((-1 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (e (k + 2) - e (k + 1))), by ring⟩
  have hL_ndvd : ¬ ((2 : ℤ) ^ (e (k + 1) + 1) ∣ L_term) := by
    have hrew : L_term = (2 : ℤ) ^ (e (k + 1)) *
        ((q : ℤ) * ((-1 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (e (k + 2) - e (k + 1)))) := by
      dsimp only [L_term]; ring
    rw [hrew]
    refine not_two_pow_succ_dvd_odd_mul ?_
    have hodd_q : ¬ ((2 : ℤ) ∣ (q : ℤ)) := not_two_dvd_of_odd_nat hq
    have hodd_prod : ¬ ((2 : ℤ) ∣ (q : ℤ) * (3 : ℤ) ^ (e (k + 2) - e (k + 1))) := by
      intro hd
      rcases Int.prime_two.dvd_or_dvd hd with hq2 | h32
      · exact hodd_q hq2
      · exact not_two_dvd_three_pow _ h32
    intro hd
    apply hodd_prod
    have hsign_sq : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1) = 1 := by
      rw [← mul_pow]; norm_num
    obtain ⟨t, ht⟩ := hd
    refine ⟨(-1 : ℤ) ^ (k + 1) * t, ?_⟩
    calc (q : ℤ) * (3 : ℤ) ^ (e (k + 2) - e (k + 1))
        = (-1 : ℤ) ^ (k + 1) *
            ((q : ℤ) * ((-1 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (e (k + 2) - e (k + 1)))) := by
          linear_combination (q : ℤ) * (3 : ℤ) ^ (e (k + 2) - e (k + 1)) * hsign_sq.symm
      _ = (-1 : ℤ) ^ (k + 1) * (2 * t) := by rw [ht]
      _ = 2 * ((-1 : ℤ) ^ (k + 1) * t) := by ring
  have h3M_eq : (3 : ℤ) ^ (e (k + 2) - e k) * M_k =
      L_term +
        ((3 : ℤ) ^ (e (k + 2)) * p -
          (q : ℤ) * ∑ j ∈ Finset.range (k + 2),
            (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e (k + 2) - e j)) := by
    dsimp only [L_term]; linarith [hstep_eq]
  have hval_M := two_pow_dvd_and_not_succ_add hL_dvd hL_ndvd h2_k2
  rw [← h3M_eq] at hval_M
  have hM_dvd : (2 : ℤ) ^ (e (k + 1)) ∣ M_k := two_pow_dvd_of_mul_three_pow_iff.mp hval_M.1
  have hM_ndvd : ¬ ((2 : ℤ) ^ (e (k + 1) + 1) ∣ M_k) := by
    intro h; exact hval_M.2 (two_pow_dvd_of_mul_three_pow_iff.mpr h)
  have hM_ne : M_k ≠ 0 := by intro h0; apply hM_ndvd; rw [h0]; exact dvd_zero _
  have hM_lb : (2 : ℤ) ^ (e (k + 1)) ≤ |M_k| :=
    Int.le_of_dvd (abs_pos.mpr hM_ne) (by rw [dvd_abs]; exact hM_dvd)
  have hM_ub : |M_k| ≤ (|p| + 3 * (q : ℤ)) * (3 : ℤ) ^ (e k) := by
    have hub_q : ((|M_k| : ℤ) : ℚ) ≤ (((|p| + 3 * (q : ℤ)) * (3 : ℤ) ^ (e k) : ℤ) : ℚ) := by
      have hM_rat : (M_k : ℚ) = (3 : ℚ) ^ (e k) *
          ((p : ℚ) - (q : ℚ) * ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) := by
        dsimp only [M_k]
        push_cast
        rw [mul_sub, show (3 : ℚ) ^ (e k) * ((q : ℚ) *
            ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
            (q : ℚ) * ((3 : ℚ) ^ (e k) *
              ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) by ring]
        congr 2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp only [Finset.mem_range] at hj
        have hje : e j ≤ e k := he.monotone (by omega)
        rw [show (3 : ℚ) ^ (e k) * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
            (-1 : ℚ) ^ j * ((3 : ℚ) ^ (e k) * (2 / 3 : ℚ) ^ (e j)) by ring]
        rw [clear_three_pow_rat hje]; ring
      rw [Int.cast_abs, hM_rat, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ (e k))]
      have hS_le : |∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)| ≤ 3 := by
        calc |∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)|
            ≤ ∑ j ∈ Finset.range (k + 1), |(-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (k + 1), (2 / 3 : ℚ) ^ j := by
              refine Finset.sum_le_sum ?_
              intro j _
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (by positivity)]
              exact two_thirds_pow_anti (strictMono_id_le he j)
          _ ≤ 3 := geom_two_thirds_sum_le_three (k + 1)
      have hd_le : |(p : ℚ) - (q : ℚ) * ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)| ≤
          |(p : ℚ)| + 3 * (q : ℚ) := by
        calc |(p : ℚ) - (q : ℚ) * ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)|
            ≤ |(p : ℚ)| + |(q : ℚ) * ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)| :=
              abs_sub _ _
          _ = |(p : ℚ)| + (q : ℚ) * |∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q)]
          _ ≤ |(p : ℚ)| + (q : ℚ) * 3 := by
              have := mul_le_mul_of_nonneg_left hS_le (Nat.cast_nonneg q); linarith
          _ = |(p : ℚ)| + 3 * (q : ℚ) := by ring
      have hmul := mul_le_mul_of_nonneg_left hd_le (by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ (e k))
      push_cast; linarith
    exact_mod_cast hub_q
  exact le_trans hM_lb hM_ub

/-- **Explicit Zero-Log `geom r` Irrationality Corollary (`r ≥ 1.38`, 100% Unconditional)**:
For ANY `StrictMono e` satisfying `∀ k, 138 * e k ≤ 100 * e (k + 1)` (NO upper bound on
`e (k + 1) / e k`, NO non-resonance assumption!), NO `p : ℤ` and odd `q : ℕ` satisfy
`IsTwoAdicAltSeriesValue e p q`. -/
theorem geom_ratio_ge_138_no_rational_value {e : ℕ → ℕ} (he : StrictMono e)
    (hratio : ∀ k, 138 * e k ≤ 100 * e (k + 1)) :
    ∀ (p : ℤ) (q : ℕ), Odd q → ¬ IsTwoAdicAltSeriesValue e p q := by
  intro p q hq hval
  let C : ℕ := 2 * p.natAbs + 6 * q
  let k : ℕ := 8 * (C ^ 17 + 1) + 1
  have hk : 1 ≤ k := by omega
  have he_km1 : 8 * (C ^ 17 + 1) ≤ e (k - 1) := by
    have := strictMono_id_le he (k - 1); omega
  have he_pos : 1 ≤ e (k + 1) := by
    have := strictMono_id_le he (k + 1); omega
  by_cases hhi : 100 * e (k + 1) ≤ 160 * e k
  · -- Branch 1: 1.38 ≤ e(k+1)/e(k) ≤ 1.60 → 2-term sparse binomial annihilator
    have ⟨hne, hlt⟩ := local_staircase_zero_log_growth
      (hr1 := by simpa [Nat.sub_add_cancel hk] using hratio (k - 1))
      (hr2_lo := hratio k) (hr2_hi := hhi) (hr3 := hratio (k + 1))
      he_pos he_km1
    have ⟨_, _, _, hlb, hub⟩ := sparse_binomial_exact_v2_nonzero he hk hq hval hne
    have hCeq : (C : ℤ) = 2 * |p| + 6 * (q : ℤ) := by
      dsimp only [C]; push_cast; rfl
    have hle_int : (2 : ℤ) ^ (V_val e k) ≤ (C : ℤ) * (3 : ℤ) ^ (D_deg e k) := by
      rw [hCeq]; exact le_trans hlb hub
    have hlt_int : (C : ℤ) * (3 : ℤ) ^ (D_deg e k) < (2 : ℤ) ^ (V_val e k) := by
      exact_mod_cast hlt
    omega
  · -- Branch 2: e(k+1)/e(k) > 1.60 → 1-term truncator
    push Not at hhi
    have he_k_ge : 5 * (C ^ 17 + 1) ≤ e k := by
      have := strictMono_id_le he k; omega
    have hmargin : 27 * e k + (C ^ 17 + 1) ≤ 17 * e (k + 1) := by omega
    have hm : C ^ 17 < 2 ^ (C ^ 17 + 1) :=
      lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    have hlt : C * 3 ^ (e k) < 2 ^ (e (k + 1)) :=
      pow_17_growth_from_linear_margin hmargin hm
    have h1 := one_term_trunc_bound he hq hval k
    have hC_ge : |p| + 3 * (q : ℤ) ≤ (C : ℤ) := by
      dsimp only [C]; push_cast
      have : (0 : ℤ) ≤ |p| := abs_nonneg p
      omega
    have hle_int : (2 : ℤ) ^ (e (k + 1)) ≤ (C : ℤ) * (3 : ℤ) ^ (e k) :=
      le_trans h1 (mul_le_mul_of_nonneg_right hC_ge (by positivity))
    have hlt_int : (C : ℤ) * (3 : ℤ) ^ (e k) < (2 : ℤ) ^ (e (k + 1)) := by
      exact_mod_cast hlt
    omega

/-- **Unconditional `geom r` (`r ≥ 1.38`) Gap-Word `ℤ_{(2)}`-Rational Orbit Exclusion**. -/
theorem geom_ratio_ge_138_gap_word_no_rational_orbit
    {g₁ g₂ q : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂) (hq : Odd q)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hratio : ∀ k, 138 * T (x (k + 1)) ≤ 100 * T (x (k + 2)))
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    False := by
  have hT_mono : StrictMono T := strictMono_T_of_blocks hg₁ hg₂ hx0 hx_mono hg hstep
  have he_mono : StrictMono (fun j => T (x (j + 1))) :=
    fun i j hij => hT_mono (hx_mono (Nat.add_lt_add_right hij 1))
  obtain ⟨p', q', hq', hval⟩ :=
    two_gap_orbit_to_alt_series hg₁ hg₂ hgne hq hT0 hx0 hx_mono hg halt hstep hε01 hε_iff a horb
  exact geom_ratio_ge_138_no_rational_value he_mono hratio p' q' hq' hval

/-- **Unconditional `geom r` (`r ≥ 1.38`) Gap-Word Positive `3/2`-Orbit Exclusion**. -/
theorem geom_ratio_ge_138_gap_word_no_positive_orbit
    {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hratio : ∀ k, 138 * T (x (k + 1)) ≤ 100 * T (x (k + 2)))
    (y : ℕ → ℕ)
    (horb : ∀ t : ℕ, 2 * y (t + 1) = 3 * y t + ε t) :
    False := by
  refine geom_ratio_ge_138_gap_word_no_rational_orbit hg₁ hg₂ hgne odd_one
    hT0 hx0 hx_mono hg halt hstep hε01 hε_iff hratio (fun t => (y t : ℤ)) ?_
  intro t
  have := horb t
  omega

/-! ## Section 4: Full-Entropy Excluded Class `Ω_{staircase, 2}` Strictly Disjoint from `Ω_sparse` -/

/-- Super-sparse staircase start scales `S_m = 10000 * 1000 ^ m`. -/
def stairStart (m : ℕ) : ℕ := 10000 * 1000 ^ m

/-- Staircase reserved block upper endpoints `E_m = 29600 * 1000 ^ m`. -/
def stairEnd (m : ℕ) : ℕ := 29600 * 1000 ^ m

private lemma lt_stairStart (m : ℕ) : m < stairStart m := by
  unfold stairStart
  induction m with
  | zero => norm_num
  | succ r ih =>
    have hpow : 1000 ^ (r + 1) = 1000 * 1000 ^ r := by ring
    omega

/-- An index `n` is reserved for a local 4-switch staircase if it lies in `[stairStart m, stairEnd m)`. -/
def isStairBlocked (n : ℕ) : Prop :=
  ∃ m : ℕ, stairStart m ≤ n ∧ n < stairEnd m

instance decidableIsStairBlocked (n : ℕ) : Decidable (isStairBlocked n) :=
  decidable_of_iff (∃ m ∈ Finset.range n, stairStart m ≤ n ∧ n < stairEnd m) <| by
    constructor
    · rintro ⟨m, _, h1, h2⟩; exact ⟨m, h1, h2⟩
    · rintro ⟨m, h1, h2⟩
      exact ⟨m, Finset.mem_range.mpr (lt_of_lt_of_le (lt_stairStart m) h1), h1, h2⟩

/-- Free (unconstrained 50/50) indices below `N` in `Ω_{staircase, 2}`. -/
def stairFreeIndices (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => ¬ isStairBlocked n)

/-- Reserved staircase indices below `N` in `Ω_{staircase, 2}`. -/
def stairBlockedIndices (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter isStairBlocked

private lemma not_isStairBlocked_of_lt_start0 {n : ℕ} (hn : n < stairStart 0) :
    ¬ isStairBlocked n := by
  rintro ⟨m, h1, _⟩
  have hge : stairStart 0 ≤ stairStart m := by
    unfold stairStart
    exact Nat.mul_le_mul_left 10000 (Nat.one_le_pow m 1000 (by norm_num))
  omega

private lemma not_isStairBlocked_between {m n : ℕ}
    (hlo : stairEnd m ≤ n) (hhi : n < stairStart (m + 1)) : ¬ isStairBlocked n := by
  rintro ⟨j, hj1, hj2⟩
  rcases le_or_gt j m with hjm | hjm
  · have hpow : stairEnd j ≤ stairEnd m := by
      unfold stairEnd
      exact Nat.mul_le_mul_left 29600 (Nat.pow_le_pow_right (by norm_num) hjm)
    omega
  · have hpow : stairStart (m + 1) ≤ stairStart j := by
      unfold stairStart
      exact Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_right (by norm_num) hjm)
    omega

private lemma stairBlockedIndices_card_split {a b : ℕ} :
    (stairBlockedIndices b).card ≤ (stairBlockedIndices a).card + (b - a) := by
  have hsub : stairBlockedIndices b ⊆ stairBlockedIndices a ∪ Finset.Ico a b := by
    intro m hm
    simp only [stairBlockedIndices, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Finset.mem_union, stairBlockedIndices, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ico]
    by_cases hma : m < a
    · exact Or.inl ⟨hma, hm.2⟩
    · exact Or.inr ⟨Nat.le_of_not_lt hma, hm.1⟩
  calc (stairBlockedIndices b).card
      ≤ (stairBlockedIndices a ∪ Finset.Ico a b).card := Finset.card_le_card hsub
    _ ≤ (stairBlockedIndices a).card + (Finset.Ico a b).card := Finset.card_union_le _ _
    _ = (stairBlockedIndices a).card + (b - a) := by rw [Nat.card_Ico]

private lemma stairBlockedIndices_eq_of_gap {a b : ℕ} (hab : a ≤ b)
    (hgap : ∀ n, a ≤ n → n < b → ¬ isStairBlocked n) :
    stairBlockedIndices b = stairBlockedIndices a := by
  ext n
  simp only [stairBlockedIndices, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hnb, hbl⟩
    refine ⟨?_, hbl⟩
    by_contra hna
    exact hgap n (Nat.le_of_not_lt hna) hnb hbl
  · rintro ⟨hna, hbl⟩
    exact ⟨lt_of_lt_of_le hna hab, hbl⟩

/-- At every scale `stairStart m`, at most `1/400` of indices are blocked (upper free density `≥ 399/400`). -/
theorem stairBlockedIndices_scale_bound (m : ℕ) :
    400 * (stairBlockedIndices (stairStart m)).card ≤ stairStart m := by
  induction m with
  | zero =>
    have hempty : stairBlockedIndices (stairStart 0) = ∅ := by
      ext n
      simp only [stairBlockedIndices, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
        iff_false, not_and]
      intro hn
      exact not_isStairBlocked_of_lt_start0 hn
    simp [hempty]
  | succ m ih =>
    have hle : stairEnd m ≤ stairStart (m + 1) := by
      unfold stairEnd stairStart
      have hpow : 1000 ^ (m + 1) = 1000 * 1000 ^ m := by ring
      omega
    have heq : stairBlockedIndices (stairStart (m + 1)) = stairBlockedIndices (stairEnd m) :=
      stairBlockedIndices_eq_of_gap hle (fun n h1 h2 => not_isStairBlocked_between h1 h2)
    have hsplit : (stairBlockedIndices (stairEnd m)).card ≤
        (stairBlockedIndices (stairStart m)).card + (stairEnd m - stairStart m) :=
      stairBlockedIndices_card_split
    have hS1 : stairStart (m + 1) = 1000 * stairStart m := by
      unfold stairStart; ring
    have hdiff : stairEnd m - stairStart m = 19600 * 1000 ^ m := by
      unfold stairEnd stairStart; omega
    have hS0 : stairStart m = 10000 * 1000 ^ m := rfl
    rw [heq]
    omega

/-- At every horizon `N`, at most `2/3` of the indices below `N` are blocked. -/
theorem stairBlockedIndices_card_bound (N : ℕ) :
    3 * (stairBlockedIndices N).card ≤ 2 * N := by
  suffices ∀ m M, M ≤ stairStart m → 3 * (stairBlockedIndices M).card ≤ 2 * M by
    exact this N N (le_of_lt (lt_stairStart N))
  intro m
  induction m with
  | zero =>
    intro M hM
    have hempty : stairBlockedIndices M = ∅ := by
      ext n
      simp only [stairBlockedIndices, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
        iff_false, not_and]
      intro hn
      exact not_isStairBlocked_of_lt_start0 (lt_of_lt_of_le hn hM)
    simp [hempty]
  | succ m ih =>
    intro M hM
    by_cases hle : M ≤ stairStart m
    · exact ih M hle
    · push Not at hle
      have hsc := stairBlockedIndices_scale_bound m
      have hS0 : stairStart m = 10000 * 1000 ^ m := rfl
      have hE0 : stairEnd m = 29600 * 1000 ^ m := rfl
      by_cases hmid : M ≤ stairEnd m
      · have hsplit := stairBlockedIndices_card_split (a := stairStart m) (b := M)
        omega
      · push Not at hmid
        have hgap : ∀ n, stairEnd m ≤ n → n < M → ¬ isStairBlocked n := by
          intro n h1 h2
          exact not_isStairBlocked_between h1 (lt_of_lt_of_le h2 hM)
        have heq := stairBlockedIndices_eq_of_gap (le_of_lt hmid) hgap
        have hsplit := stairBlockedIndices_card_split (a := stairStart m) (b := stairEnd m)
        rw [heq]
        omega

/-- At every horizon `N`, at least `1/3` of the indices below `N` are free (`N ≤ 3 * freeCount`). -/
theorem stairFreeIndices_card_ge (N : ℕ) : N ≤ 3 * (stairFreeIndices N).card := by
  have hsum : (stairBlockedIndices N).card + (stairFreeIndices N).card = N := by
    unfold stairBlockedIndices stairFreeIndices
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hbl := stairBlockedIndices_card_bound N
  omega

/-- Along the scale sequence `N = stairStart m`, at least `399/400 > 1/2` of indices are free. -/
theorem stairFreeIndices_card_at_scale (m : ℕ) :
    399 * stairStart m ≤ 400 * (stairFreeIndices (stairStart m)).card := by
  have hsum : (stairBlockedIndices (stairStart m)).card + (stairFreeIndices (stairStart m)).card =
      stairStart m := by
    unfold stairBlockedIndices stairFreeIndices
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hbl := stairBlockedIndices_scale_bound m
  omega

/-- Cumulative gap positions `T(n) = ∑_{j < n} g(j)`. -/
def gapPos (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, g j

/-- Binary indicator `ε(t) ∈ {0, 1}` of the gap-word positions `T(n)`. -/
def gapEps (g : ℕ → ℕ) (t : ℕ) : ℕ :=
  if ∃ n < t + 1, gapPos g n = t then 1 else 0

private lemma gapPos_succ (g : ℕ → ℕ) (n : ℕ) : gapPos g (n + 1) = gapPos g n + g n := by
  simp [gapPos, Finset.sum_range_succ]

private lemma gapPos_ge_mul {K : ℕ} {g : ℕ → ℕ} (hg : ∀ n, K ≤ g n) (n : ℕ) :
    K * n ≤ gapPos g n := by
  induction n with
  | zero => simp [gapPos]
  | succ m ih => rw [gapPos_succ, Nat.mul_succ]; have := hg m; omega

private lemma gapPos_le_mul {M : ℕ} {g : ℕ → ℕ} (hg : ∀ n, g n ≤ M) (n : ℕ) :
    gapPos g n ≤ M * n := by
  induction n with
  | zero => simp [gapPos]
  | succ m ih => rw [gapPos_succ, Nat.mul_succ]; have := hg m; omega

/-- Local 4-switch staircase lengths `(d₁, d₂, d₃)` determined purely by `K` and `T₀ = gapPos g (stairStart m + 1)`. -/
def stairD1 (K T₀ : ℕ) : ℕ := (39 * T₀) / (100 * (K + 1))
def stairD2 (K T₀ : ℕ) : ℕ := (39 * (T₀ + (K + 1) * stairD1 K T₀)) / (100 * K)
def stairD3 (K T₀ : ℕ) : ℕ :=
  (39 * (T₀ + (K + 1) * stairD1 K T₀ + K * stairD2 K T₀)) / (100 * (K + 1))

/-- The 4-switch staircase gap-word class `Ω_{staircase, 2}(K)`:
every gap lies in `{K, K + 1}`, and inside every reserved window `[stairStart m, stairEnd m)`
the word performs a 4-switch local staircase of ratio `≈ 1.39 ∈ [1.38, 1.39]` (completely escaping
`Ω_sparse`'s `r = 2 > log_2 3` constant runs!). Outside `[stairStart m, stairEnd m)`, `g` is
100% unconstrained 50/50. -/
def InOmegaStaircase2 (K : ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ n, g n = K ∨ g n = K + 1) ∧
  (∀ m : ℕ,
    let S := stairStart m
    let n₀ := S + 1
    let T₀ := gapPos g n₀
    let n₁ := n₀ + stairD1 K T₀
    let n₂ := n₁ + stairD2 K T₀
    let n₃ := n₂ + stairD3 K T₀
    g S = K ∧
    (∀ n, n₀ ≤ n → n < n₁ → g n = K + 1) ∧
    (∀ n, n₁ ≤ n → n < n₂ → g n = K) ∧
    (∀ n, n₂ ≤ n → n < n₃ → g n = K + 1) ∧
    g n₃ = K)

private lemma stair_geom_bounds {K m T₀ : ℕ} (hK : 2 ≤ K)
    (hT_lo : K * (stairStart m + 1) ≤ T₀)
    (hT_hi : T₀ ≤ (K + 1) * (stairStart m + 1)) :
    let n₀ := stairStart m + 1
    let d₁ := stairD1 K T₀
    let d₂ := stairD2 K T₀
    let d₃ := stairD3 K T₀
    let T₁ := T₀ + (K + 1) * d₁
    let T₂ := T₁ + K * d₂
    let T₃ := T₂ + (K + 1) * d₃
    1 ≤ d₁ ∧ 1 ≤ d₂ ∧ 1 ≤ d₃ ∧
    n₀ + d₁ + d₂ + d₃ < stairEnd m ∧
    138 * T₀ ≤ 100 * T₁ ∧ 100 * T₁ ≤ 160 * T₀ ∧
    138 * T₁ ≤ 100 * T₂ ∧ 100 * T₂ ≤ 160 * T₁ ∧
    138 * T₂ ≤ 100 * T₃ := by
  dsimp only
  set S := stairStart m
  set d₁ := stairD1 K T₀
  set d₂ := stairD2 K T₀
  set d₃ := stairD3 K T₀
  set T₁ := T₀ + (K + 1) * d₁
  set T₂ := T₁ + K * d₂
  set T₃ := T₂ + (K + 1) * d₃
  have hS_ge : 10000 ≤ S := by
    dsimp only [S, stairStart]
    exact le_trans (by norm_num : 10000 ≤ 10000 * 1)
      (Nat.mul_le_mul_left 10000 (Nat.one_le_pow m 1000 (by norm_num)))
  have hE_eq : 100 * stairEnd m = 296 * S := by
    dsimp only [S, stairStart, stairEnd]; ring
  have hT0_big : 100 * (K + 1) ≤ T₀ := by nlinarith
  -- Bounds on d₁ and T₁
  have hd1_le : 100 * (K + 1) * d₁ ≤ 39 * T₀ := Nat.mul_div_le (39 * T₀) (100 * (K + 1))
  have hd1_gt : 39 * T₀ < 100 * (K + 1) * (d₁ + 1) := by
    have hpos : 0 < 100 * (K + 1) := by omega
    have hlt := Nat.lt_div_mul_add (a := 39 * T₀) hpos
    change 39 * T₀ < d₁ * (100 * (K + 1)) + 100 * (K + 1) at hlt
    linarith
  have hd1_ge1 : 1 ≤ d₁ := by
    by_contra h0
    have hd0 : d₁ = 0 := by omega
    rw [hd0] at hd1_gt; nlinarith
  have hT1_lo : 138 * T₀ ≤ 100 * T₁ := by dsimp only [T₁]; nlinarith
  have hT1_hi : 100 * T₁ ≤ 139 * T₀ := by dsimp only [T₁]; nlinarith
  have hT1_hi160 : 100 * T₁ ≤ 160 * T₀ := by omega
  -- Bounds on d₂ and T₂
  have hd2_le : 100 * K * d₂ ≤ 39 * T₁ := Nat.mul_div_le (39 * T₁) (100 * K)
  have hd2_gt : 39 * T₁ < 100 * K * (d₂ + 1) := by
    have hpos : 0 < 100 * K := by omega
    have hlt := Nat.lt_div_mul_add (a := 39 * T₁) hpos
    change 39 * T₁ < d₂ * (100 * K) + 100 * K at hlt
    linarith
  have hd2_ge1 : 1 ≤ d₂ := by
    by_contra h0
    have hd0 : d₂ = 0 := by omega
    rw [hd0] at hd2_gt; nlinarith
  have hT2_lo : 138 * T₁ ≤ 100 * T₂ := by dsimp only [T₂]; nlinarith
  have hT2_hi : 100 * T₂ ≤ 139 * T₁ := by dsimp only [T₂]; nlinarith
  have hT2_hi160 : 100 * T₂ ≤ 160 * T₁ := by omega
  -- Bounds on d₃ and T₃
  have hd3_le : 100 * (K + 1) * d₃ ≤ 39 * T₂ := Nat.mul_div_le (39 * T₂) (100 * (K + 1))
  have hd3_gt : 39 * T₂ < 100 * (K + 1) * (d₃ + 1) := by
    have hpos : 0 < 100 * (K + 1) := by omega
    have hlt := Nat.lt_div_mul_add (a := 39 * T₂) hpos
    change 39 * T₂ < d₃ * (100 * (K + 1)) + 100 * (K + 1) at hlt
    linarith
  have hd3_ge1 : 1 ≤ d₃ := by
    by_contra h0
    have hd0 : d₃ = 0 := by omega
    rw [hd0] at hd3_gt; nlinarith
  have hT3_lo : 138 * T₂ ≤ 100 * T₃ := by dsimp only [T₃]; nlinarith
  -- Upper bound n₀ + d₁ + d₂ + d₃ < stairEnd m
  have hd1_S : 100 * d₁ ≤ 39 * (S + 1) := by nlinarith
  have hT1_S : 100 * T₁ ≤ 139 * (K + 1) * (S + 1) := by nlinarith
  have hd2_S : 20000 * d₂ ≤ 16263 * (S + 1) := by
    have h1 : 10000 * K * d₂ ≤ 5421 * (K + 1) * (S + 1) := by nlinarith
    have h2 : 2 * (K + 1) ≤ 3 * K := by omega
    nlinarith
  have hT2_S : 10000 * T₂ ≤ 19321 * (K + 1) * (S + 1) := by nlinarith
  have hd3_S : 1000000 * d₃ ≤ 753519 * (S + 1) := by nlinarith
  have hn3_lt : S + 1 + d₁ + d₂ + d₃ < stairEnd m := by omega
  exact ⟨hd1_ge1, hd2_ge1, hd3_ge1, hn3_lt, hT1_lo, hT1_hi160, hT2_lo, hT2_hi160, hT3_lo⟩

/-- Enumerate the run-switch indices `x : ℕ → ℕ` of any non-eventually-constant sequence `g : ℕ → ℕ`. -/
private lemma exists_switch_enumeration {K : ℕ} {g : ℕ → ℕ}
    (hg01 : ∀ n, g n = K ∨ g n = K + 1)
    (hinf : ∀ M, ∃ n ≥ M, g (n + 1) ≠ g n) :
    ∃ (x g_run : ℕ → ℕ),
      x 0 = 0 ∧ StrictMono x ∧
      (∀ k, g_run k = K ∨ g_run k = K + 1) ∧
      (∀ k, g_run (k + 1) ≠ g_run k) ∧
      (∀ k n, x k ≤ n → n < x (k + 1) → g n = g_run k) := by
  have hnext : ∀ a : ℕ, ∃ b > a, g b ≠ g a := by
    intro a
    obtain ⟨n, hn, hne⟩ := hinf a
    by_cases h1 : g n ≠ g a
    · have hna : a < n := by
        by_contra hle
        have heq : n = a := by omega
        rw [heq] at h1; exact h1 rfl
      exact ⟨n, hna, h1⟩
    · push Not at h1
      exact ⟨n + 1, by omega, by rw [← h1]; exact hne⟩
  let nextSwitch : ℕ → ℕ := fun a => Nat.find (hnext a)
  have hns_gt : ∀ a, a < nextSwitch a := fun a => (Nat.find_spec (hnext a)).1
  have hns_ne : ∀ a, g (nextSwitch a) ≠ g a := fun a => (Nat.find_spec (hnext a)).2
  have hns_const : ∀ a n, a ≤ n → n < nextSwitch a → g n = g a := by
    intro a n hlo hhi
    by_cases hna : n = a
    · rw [hna]
    · have hgt : a < n := by omega
      have hnot := Nat.find_min (hnext a) hhi
      push Not at hnot
      exact hnot hgt
  let x : ℕ → ℕ := Nat.rec 0 (fun _ prev => nextSwitch prev)
  have hx0 : x 0 = 0 := rfl
  have hx_succ : ∀ k, x (k + 1) = nextSwitch (x k) := fun _ => rfl
  have hx_mono : StrictMono x :=
    strictMono_nat_of_lt_succ (fun k => by rw [hx_succ]; exact hns_gt (x k))
  let g_run : ℕ → ℕ := fun k => g (x k)
  refine ⟨x, g_run, hx0, hx_mono, fun k => hg01 (x k), ?_, ?_⟩
  · intro k; dsimp only [g_run]; rw [hx_succ]; exact hns_ne (x k)
  · intro k n hlo hhi; dsimp only [g_run]; rw [hx_succ] at hhi; exact hns_const (x k) n hlo hhi

/-- **Unconditional `Ω_{staircase, 2}` `ℤ_{(2)}`-Rational Orbit Exclusion**:
For every `K ≥ 2` and every `g` in `InOmegaStaircase2 K`, NO `ℤ_{(2)}`-rational `3/2`-orbit
(`Odd q`, `2 * a (t + 1) = 3 * a t + q * gapEps g t`) exists. -/
theorem omegaStaircase2_no_rational_orbit {K q : ℕ} (hK : 2 ≤ K) (hq : Odd q)
    {g : ℕ → ℕ} (hg : InOmegaStaircase2 K g)
    (a : ℕ → ℤ) (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (gapEps g t : ℤ)) :
    False := by
  have hg_pos : ∀ n, 1 ≤ g n := fun n => by rcases hg.1 n with h | h <;> omega
  have hg_geK : ∀ n, K ≤ g n := fun n => by rcases hg.1 n with h | h <;> omega
  have hg_leK1 : ∀ n, g n ≤ K + 1 := fun n => by rcases hg.1 n with h | h <;> omega
  -- Infinitely many switches from the staircases
  have hinf : ∀ M, ∃ n ≥ M, g (n + 1) ≠ g n := by
    intro M
    have hM_lt : M < stairStart M := lt_stairStart M
    have hst := hg.2 M
    dsimp only at hst
    have hgb := stair_geom_bounds (K := K) (m := M) (T₀ := gapPos g (stairStart M + 1)) hK
      (gapPos_ge_mul hg_geK (stairStart M + 1)) (gapPos_le_mul hg_leK1 (stairStart M + 1))
    dsimp only at hgb
    have hg1 : g (stairStart M + 1) = K + 1 := hst.2.1 (stairStart M + 1) le_rfl (by omega)
    refine ⟨stairStart M, by omega, ?_⟩
    rw [hg1, hst.1]; omega
  obtain ⟨x, g_run, hx0, hx_mono, hgrun_val, hgrun_alt, hgrun_const⟩ :=
    exists_switch_enumeration hg.1 hinf
  have hT_step : ∀ k n, x k ≤ n → n < x (k + 1) → gapPos g (n + 1) - gapPos g n = g_run k := by
    intro k n hlo hhi
    rw [gapPos_succ, Nat.add_sub_cancel_left]
    exact hgrun_const k n hlo hhi
  have hT0 : gapPos g 0 = 0 := rfl
  have hT_mono : StrictMono (gapPos g) := strictMono_nat_of_lt_succ (fun n => by
    rw [gapPos_succ]; have := hg_pos n; omega)
  have hε01 : ∀ t, gapEps g t = 0 ∨ gapEps g t = 1 := by
    intro t; unfold gapEps; split_ifs <;> simp
  have hε_iff : ∀ t, gapEps g t = 1 ↔ ∃ n, gapPos g n = t := by
    intro t; unfold gapEps
    constructor
    · intro h
      split_ifs at h with hex
      obtain ⟨n, _, hn⟩ := hex
      exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      have hlt : n < t + 1 := by
        have hge : n ≤ gapPos g n := strictMono_id_le hT_mono n
        omega
      have hex : ∃ n < t + 1, gapPos g n = t := ⟨n, hlt, hn⟩
      simp only [hex, ↓reduceIte]
  -- Apply sparse_binomial_gap_word_no_rational_orbit
  refine sparse_binomial_gap_word_no_rational_orbit (g₁ := K) (g₂ := K + 1)
    (by omega) (by omega) (by omega) hq hT0 hx0 hx_mono hgrun_val hgrun_alt hT_step
    hε01 hε_iff ?_ a horb
  intro C
  -- Pick scale m large enough that K * (stairStart m + 1) ≥ 8 * (C^17 + 1)
  let m : ℕ := 8 * (C ^ 17 + 1)
  have hst := hg.2 m
  dsimp only at hst
  set S := stairStart m
  set n₀ := S + 1
  set T₀ := gapPos g n₀
  set d₁ := stairD1 K T₀
  set d₂ := stairD2 K T₀
  set d₃ := stairD3 K T₀
  set n₁ := n₀ + d₁
  set n₂ := n₁ + d₂
  set n₃ := n₂ + d₃
  have hgb := stair_geom_bounds (K := K) (m := m) (T₀ := T₀) hK
    (gapPos_ge_mul hg_geK n₀) (gapPos_le_mul hg_leK1 n₀)
  dsimp only at hgb
  -- Find the unique switch index j ≥ 1 with x j = n₀
  have hfind_j : ∃ j ≥ 1, x j = n₀ := by
    -- Find largest j with x j ≤ n₀ (since x is StrictMono and x 0 = 0 < n₀)
    have hex_gt : ∃ j, n₀ < x j := ⟨n₀ + 1, lt_of_lt_of_le (Nat.lt_succ_self n₀) (strictMono_id_le hx_mono _)⟩
    let j₁ := Nat.find hex_gt
    have hj1_gt : n₀ < x j₁ := Nat.find_spec hex_gt
    have hj1_pos : 1 ≤ j₁ := by
      by_contra h0
      have : j₁ = 0 := by omega
      rw [this, hx0] at hj1_gt; omega
    let j := j₁ - 1
    have hj_le : x j ≤ n₀ := by
      have hnot := Nat.find_min hex_gt (show j < j₁ by omega)
      omega
    have hj_next : n₀ < x (j + 1) := by rwa [Nat.sub_add_cancel hj1_pos]
    have hxj_eq : x j = n₀ := by
      by_contra hne
      have hlt : x j < n₀ := by omega
      have hS_ge : x j ≤ S := by omega
      have hS_lt : S < x (j + 1) := by omega
      have h1 := hgrun_const j S hS_ge hS_lt
      have h2 := hgrun_const j n₀ hj_le hj_next
      have hg_n0 : g n₀ = K + 1 := hst.2.1 n₀ le_rfl (by omega)
      rw [hst.1] at h1
      rw [hg_n0] at h2
      omega
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have : j = 0 := by omega
      rw [this, hx0] at hxj_eq; omega
    exact ⟨j, hj_pos, hxj_eq⟩
  obtain ⟨j, hj_pos, hxj⟩ := hfind_j
  -- Prove x (j + 1) = n₁, x (j + 2) = n₂, x (j + 3) = n₃
  have hxj1 : x (j + 1) = n₁ := by
    have hgr_j : g_run j = K + 1 := by
      have := hgrun_const j n₀ (by omega) (by rw [← hxj]; exact hx_mono (Nat.lt_succ_self j))
      have hg_n0 : g n₀ = K + 1 := hst.2.1 n₀ le_rfl (by omega)
      omega
    have hle : x (j + 1) ≤ n₁ := by
      by_contra hgt; push Not at hgt
      have h1 := hgrun_const j n₁ (by omega) hgt
      have h2 : g n₁ = K := hst.2.2.1 n₁ le_rfl (by omega)
      omega
    have hge : n₁ ≤ x (j + 1) := by
      by_contra hlt; push Not at hlt
      have h1 : g (x (j + 1)) = K + 1 :=
        hst.2.1 (x (j + 1)) (by rw [← hxj]; exact le_of_lt (hx_mono (Nat.lt_succ_self j))) hlt
      have h2 := hgrun_const (j + 1) (x (j + 1)) le_rfl (hx_mono (Nat.lt_succ_self (j + 1)))
      have h3 := hgrun_alt j
      omega
    omega
  have hxj2 : x (j + 2) = n₂ := by
    have hgr_j1 : g_run (j + 1) = K := by
      have := hgrun_const (j + 1) n₁ (by omega) (by rw [← hxj1]; exact hx_mono (Nat.lt_succ_self (j + 1)))
      have hg_n1 : g n₁ = K := hst.2.2.1 n₁ le_rfl (by omega)
      omega
    have hle : x (j + 2) ≤ n₂ := by
      by_contra hgt; push Not at hgt
      have h1 := hgrun_const (j + 1) n₂ (by omega) hgt
      have h2 : g n₂ = K + 1 := hst.2.2.2.1 n₂ le_rfl (by omega)
      omega
    have hge : n₂ ≤ x (j + 2) := by
      by_contra hlt; push Not at hlt
      have h1 : g (x (j + 2)) = K :=
        hst.2.2.1 (x (j + 2)) (by rw [← hxj1]; exact le_of_lt (hx_mono (Nat.lt_succ_self (j + 1)))) hlt
      have h2 := hgrun_const (j + 2) (x (j + 2)) le_rfl (hx_mono (Nat.lt_succ_self (j + 2)))
      have h3 : g_run (j + 2) ≠ g_run (j + 1) := hgrun_alt (j + 1)
      omega
    omega
  have hxj3 : x (j + 3) = n₃ := by
    have hgr_j2 : g_run (j + 2) = K + 1 := by
      have := hgrun_const (j + 2) n₂ (by omega) (by rw [← hxj2]; exact hx_mono (Nat.lt_succ_self (j + 2)))
      have hg_n2 : g n₂ = K + 1 := hst.2.2.2.1 n₂ le_rfl (by omega)
      omega
    have hle : x (j + 3) ≤ n₃ := by
      by_contra hgt; push Not at hgt
      have h1 := hgrun_const (j + 2) n₃ (by omega) hgt
      omega
    have hge : n₃ ≤ x (j + 3) := by
      by_contra hlt; push Not at hlt
      have h1 : g (x (j + 3)) = K + 1 :=
        hst.2.2.2.1 (x (j + 3)) (by rw [← hxj2]; exact le_of_lt (hx_mono (Nat.lt_succ_self (j + 2)))) hlt
      have h2 := hgrun_const (j + 3) (x (j + 3)) le_rfl (hx_mono (Nat.lt_succ_self (j + 3)))
      have h3 : g_run (j + 3) ≠ g_run (j + 2) := hgrun_alt (j + 2)
      omega
    omega
  -- Compute gapPos g at n₁, n₂, n₃
  have hTn1 : gapPos g n₁ = T₀ + (K + 1) * d₁ := by
    have hblk := block_T_formula (T := gapPos g) (a := n₀) (b := n₁) (g := K + 1) (by omega)
      (fun n h1 h2 => by rw [gapPos_succ, Nat.add_sub_cancel_left]; exact hst.2.1 n h1 h2)
      d₁ (by omega)
    simpa [n₁, T₀, mul_comm] using hblk
  have hTn2 : gapPos g n₂ = T₀ + (K + 1) * d₁ + K * d₂ := by
    have hblk := block_T_formula (T := gapPos g) (a := n₁) (b := n₂) (g := K) (by omega)
      (fun n h1 h2 => by rw [gapPos_succ, Nat.add_sub_cancel_left]; exact hst.2.2.1 n h1 h2)
      d₂ (by omega)
    rw [hTn1] at hblk
    simpa [n₂, mul_comm] using hblk
  have hTn3 : gapPos g n₃ = T₀ + (K + 1) * d₁ + K * d₂ + (K + 1) * d₃ := by
    have hblk := block_T_formula (T := gapPos g) (a := n₂) (b := n₃) (g := K + 1) (by omega)
      (fun n h1 h2 => by rw [gapPos_succ, Nat.add_sub_cancel_left]; exact hst.2.2.2.1 n h1 h2)
      d₃ (by omega)
    rw [hTn2] at hblk
    simpa [n₃, mul_comm] using hblk
  -- Apply local_staircase_zero_log_growth at k = j (so e(k-1) = T(x j) = T₀, e k = T(x(j+1)) = T₁, ...)
  refine ⟨j, hj_pos, ?_⟩
  have hT0_size : 8 * (C ^ 17 + 1) ≤ T₀ := by
    have h1 := gapPos_ge_mul hg_geK n₀
    have h2 := lt_stairStart m
    dsimp only [T₀, n₀, S, m] at h1 h2 ⊢
    nlinarith
  have hloc := local_staircase_zero_log_growth
    (e := fun r => gapPos g (x (r + 1))) (k := j) (C := C)
    (hr1 := by
      have : j - 1 + 1 = j := by omega
      simp only [this, hxj, hxj1, hTn1]
      exact hgb.2.2.2.2.1)
    (hr2_lo := by
      simp only [hxj1, hxj2, hTn1, hTn2]
      exact hgb.2.2.2.2.2.2.1)
    (hr2_hi := by
      simp only [hxj1, hxj2, hTn1, hTn2]
      exact hgb.2.2.2.2.2.2.2.1)
    (hr3 := by
      simp only [hxj2, hxj3, hTn2, hTn3]
      exact hgb.2.2.2.2.2.2.2.2)
    (he_pos := by
      simp only [hxj2, hTn2]
      omega)
    (hsize := by
      have : j - 1 + 1 = j := by omega
      simp only [this, hxj]
      exact hT0_size)
  exact hloc

/-- **Unconditional `Ω_{staircase, 2}` Positive `3/2`-Orbit Exclusion** (`q = 1`). -/
theorem omegaStaircase2_no_positive_orbit {K : ℕ} (hK : 2 ≤ K)
    {g : ℕ → ℕ} (hg : InOmegaStaircase2 K g)
    (y : ℕ → ℕ) (horb : ∀ t : ℕ, 2 * y (t + 1) = 3 * y t + gapEps g t) :
    False := by
  refine omegaStaircase2_no_rational_orbit hK odd_one hg (fun t => (y t : ℤ)) ?_
  intro t
  have := horb t
  omega

/-- Helper sum of a prefix `g : ∀ j < n, ℕ` up to `m ≤ n`. -/
private def sumBelow {n : ℕ} (g : ∀ j < n, ℕ) : ∀ m, m ≤ n → ℕ
  | 0, _ => 0
  | m + 1, hm => sumBelow g m (Nat.le_of_succ_le hm) + g m hm

private lemma sumBelow_eq_gapPos {F : ℕ → ℕ} {n : ℕ} {g : ∀ j < n, ℕ}
    (hg : ∀ j hj, g j hj = F j) : ∀ m (hm : m ≤ n), sumBelow g m hm = gapPos F m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ r ih =>
    intro hm
    simp only [sumBelow, gapPos_succ, ih (Nat.le_of_succ_le hm), hg r hm]

private lemma find_unique_stair_scale {n m₁ m₂ : ℕ}
    (h1 : stairStart m₁ ≤ n ∧ n < stairEnd m₁)
    (h2 : stairStart m₂ ≤ n ∧ n < stairEnd m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · have hE : stairEnd m₁ < stairStart m₂ := by
      have hle : stairStart (m₁ + 1) ≤ stairStart m₂ := by
        unfold stairStart
        exact Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_right (by norm_num) hlt)
      have hlt' : stairEnd m₁ < stairStart (m₁ + 1) := by
        unfold stairEnd stairStart
        have hpow : 1000 ^ (m₁ + 1) = 1000 * 1000 ^ m₁ := by ring
        have hpos : 1 ≤ 1000 ^ m₁ := Nat.one_le_pow _ _ (by norm_num)
        omega
      omega
    omega
  · exact heq
  · have hE : stairEnd m₂ < stairStart m₁ := by
      have hle : stairStart (m₂ + 1) ≤ stairStart m₁ := by
        unfold stairStart
        exact Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_right (by norm_num) hgt)
      have hlt' : stairEnd m₂ < stairStart (m₂ + 1) := by
        unfold stairEnd stairStart
        have hpow : 1000 ^ (m₂ + 1) = 1000 * 1000 ^ m₂ := by ring
        have hpos : 1 ≤ 1000 ^ m₂ := Nat.one_le_pow _ _ (by norm_num)
        omega
      omega
    omega

private noncomputable def stairScaleOf {n : ℕ} (h : isStairBlocked n) : ℕ :=
  Classical.choose h

private lemma stairScaleOf_spec {n : ℕ} (h : isStairBlocked n) :
    stairStart (stairScaleOf h) ≤ n ∧ n < stairEnd (stairScaleOf h) :=
  Classical.choose_spec h

private def stairBranch (K n S T₀ : ℕ) : ℕ :=
  let n₀ := S + 1
  let n₁ := n₀ + stairD1 K T₀
  let n₂ := n₁ + stairD2 K T₀
  let n₃ := n₂ + stairD3 K T₀
  if n < n₁ then K + 1
  else if n < n₂ then K
  else if n < n₃ then K + 1
  else if (n - n₃) % 2 = 0 then K else K + 1

/-- Explicit recursive builder constructing a word in `InOmegaStaircase2 K` realizing any
arbitrary choice of `Bool` bits on `stairFreeIndices N`. -/
noncomputable def buildStaircaseWord (K N : ℕ)
    (f : {n // n ∈ stairFreeIndices N} → Bool) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    if hbl : isStairBlocked n then
      if hEq : n = stairStart (stairScaleOf hbl) then
        K
      else
        have hlt : stairStart (stairScaleOf hbl) + 1 ≤ n := by
          have hm := stairScaleOf_spec hbl
          omega
        stairBranch K n (stairStart (stairScaleOf hbl))
          (sumBelow rec (stairStart (stairScaleOf hbl) + 1) hlt)
    else
      if hfree : n ∈ stairFreeIndices N then
        if f ⟨n, hfree⟩ then K + 1 else K
      else
        K

private lemma buildStaircaseWord_eq (K N : ℕ)
    (f : {n // n ∈ stairFreeIndices N} → Bool) (n : ℕ) :
    buildStaircaseWord K N f n =
      if hbl : isStairBlocked n then
        let m := stairScaleOf hbl
        if n = stairStart m then
          K
        else
          stairBranch K n (stairStart m)
            (gapPos (buildStaircaseWord K N f) (stairStart m + 1))
      else
        if hfree : n ∈ stairFreeIndices N then
          if f ⟨n, hfree⟩ then K + 1 else K
        else
          K := by
  unfold buildStaircaseWord
  rw [WellFounded.fix_eq]
  dsimp only
  by_cases hbl : isStairBlocked n
  · simp only [hbl, ↓reduceDIte]
    by_cases hEq : n = stairStart (stairScaleOf hbl)
    · rw [dite_eq_left_of_eq_true (eq_true hEq), ite_eq_left_iff.mpr (fun h => absurd hEq h)]
    · rw [dite_eq_right_of_eq_false (eq_false hEq), ite_eq_right_iff.mpr (fun h => absurd h hEq)]
      congr 1
      exact sumBelow_eq_gapPos (F := buildStaircaseWord K N f) (fun _ _ => rfl) _ _
  · simp only [hbl, ↓reduceDIte]

private lemma stairBranch_mem (K n S T₀ : ℕ) :
    stairBranch K n S T₀ = K ∨ stairBranch K n S T₀ = K + 1 := by
  unfold stairBranch
  dsimp only
  split_ifs <;> simp

private lemma buildStaircaseWord_in_omegaStaircase2 {K N : ℕ} (hK : 2 ≤ K)
    (f : {n // n ∈ stairFreeIndices N} → Bool) :
    InOmegaStaircase2 K (buildStaircaseWord K N f) := by
  have h01 : ∀ n, buildStaircaseWord K N f n = K ∨ buildStaircaseWord K N f n = K + 1 := by
    intro n
    rw [buildStaircaseWord_eq]
    by_cases hbl : isStairBlocked n
    · simp only [hbl, ↓reduceDIte]
      split_ifs
      · exact Or.inl rfl
      · exact stairBranch_mem _ _ _ _
    · simp only [hbl, ↓reduceDIte]
      split_ifs <;> simp
  refine ⟨h01, ?_⟩
  intro m
  set S := stairStart m
  set n₀ := S + 1
  set T₀ := gapPos (buildStaircaseWord K N f) n₀
  set n₁ := n₀ + stairD1 K T₀
  set n₂ := n₁ + stairD2 K T₀
  set n₃ := n₂ + stairD3 K T₀
  have hgeK : ∀ n, K ≤ buildStaircaseWord K N f n := fun n => by
    rcases h01 n with h | h <;> omega
  have hleK1 : ∀ n, buildStaircaseWord K N f n ≤ K + 1 := fun n => by
    rcases h01 n with h | h <;> omega
  have hgb := stair_geom_bounds (K := K) (m := m) (T₀ := T₀) hK
    (gapPos_ge_mul hgeK n₀) (gapPos_le_mul hleK1 n₀)
  dsimp only at hgb
  have hS_lt_E : S < stairEnd m := by
    dsimp only [S, stairStart, stairEnd]
    have hpos : 1 ≤ 1000 ^ m := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hbl_of : ∀ n, S ≤ n → n < stairEnd m → isStairBlocked n := fun n h1 h2 => ⟨m, h1, h2⟩
  have hchoose_eq : ∀ (n : ℕ) (h1 : S ≤ n) (h2 : n < stairEnd m),
      stairScaleOf (hbl_of n h1 h2) = m := fun n h1 h2 =>
    find_unique_stair_scale (stairScaleOf_spec (hbl_of n h1 h2)) ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- g S = K
    have hblS : isStairBlocked S := hbl_of S le_rfl hS_lt_E
    rw [buildStaircaseWord_eq]
    simp only [hblS, ↓reduceDIte, hchoose_eq S le_rfl hS_lt_E]
    simp only [S, ↓reduceIte]
  · -- ∀ n ∈ [n₀, n₁), g n = K + 1
    intro n h1 h2
    have hE : n < stairEnd m := by dsimp only [S, n₀, T₀, n₁, n₂, n₃] at *; omega
    have hbln : isStairBlocked n := hbl_of n (by dsimp only [S, n₀] at *; omega) hE
    rw [buildStaircaseWord_eq]
    simp only [hbln, ↓reduceDIte, hchoose_eq n (by dsimp only [S, n₀] at *; omega) hE]
    have hneq : n ≠ stairStart m := by dsimp only [S, n₀] at *; omega
    simp only [hneq, ↓reduceIte, stairBranch]
    have hlt1 : n < stairStart m + 1 + stairD1 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1)) := h2
    simp only [hlt1, ↓reduceIte]
  · -- ∀ n ∈ [n₁, n₂), g n = K
    intro n h1 h2
    have hE : n < stairEnd m := by dsimp only [S, n₀, T₀, n₁, n₂, n₃] at *; omega
    have hbln : isStairBlocked n := hbl_of n (by dsimp only [S, n₀, T₀, n₁] at *; omega) hE
    rw [buildStaircaseWord_eq]
    simp only [hbln, ↓reduceDIte, hchoose_eq n (by dsimp only [S, n₀, T₀, n₁] at *; omega) hE]
    have hneq : n ≠ stairStart m := by dsimp only [S, n₀, T₀, n₁] at *; omega
    simp only [hneq, ↓reduceIte, stairBranch]
    have hnlt1 : ¬ (n < stairStart m + 1 + stairD1 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1))) := by
      dsimp only [S, n₀, T₀, n₁] at *; omega
    have hlt2 : n < stairStart m + 1 + stairD1 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1)) +
        stairD2 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1)) := h2
    simp only [hnlt1, hlt2, ↓reduceIte]
  · -- ∀ n ∈ [n₂, n₃), g n = K + 1
    intro n h1 h2
    have hE : n < stairEnd m := by dsimp only [S, n₀, T₀, n₁, n₂, n₃] at *; omega
    have hbln : isStairBlocked n := hbl_of n (by dsimp only [S, n₀, T₀, n₁, n₂] at *; omega) hE
    rw [buildStaircaseWord_eq]
    simp only [hbln, ↓reduceDIte, hchoose_eq n (by dsimp only [S, n₀, T₀, n₁, n₂] at *; omega) hE]
    have hneq : n ≠ stairStart m := by dsimp only [S, n₀, T₀, n₁, n₂] at *; omega
    simp only [hneq, ↓reduceIte, stairBranch]
    have hnlt1 : ¬ (n < stairStart m + 1 + stairD1 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1))) := by
      dsimp only [S, n₀, T₀, n₁, n₂] at *; omega
    have hnlt2 : ¬ (n < stairStart m + 1 + stairD1 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1)) +
        stairD2 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1))) := by
      dsimp only [S, n₀, T₀, n₁, n₂] at *; omega
    have hlt3 : n < stairStart m + 1 + stairD1 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1)) +
        stairD2 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1)) +
        stairD3 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1)) := h2
    simp only [hnlt1, hnlt2, hlt3, ↓reduceIte]
  · -- g n₃ = K
    have hE : n₃ < stairEnd m := hgb.2.2.2.1
    have hbln : isStairBlocked n₃ := hbl_of n₃ (by dsimp only [S, n₀, T₀, n₁, n₂, n₃] at *; omega) hE
    rw [buildStaircaseWord_eq K N f n₃]
    simp only [hbln, ↓reduceDIte, hchoose_eq n₃ (by dsimp only [S, n₀, T₀, n₁, n₂, n₃] at *; omega) hE]
    have hneq : n₃ ≠ stairStart m := by dsimp only [S, n₀, T₀, n₁, n₂, n₃] at *; omega
    simp only [hneq, ↓reduceIte, stairBranch]
    have hnlt1 : ¬ (n₃ < stairStart m + 1 + stairD1 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1))) := by
      dsimp only [S, n₀, T₀, n₁, n₂, n₃] at *; omega
    have hnlt2 : ¬ (n₃ < stairStart m + 1 + stairD1 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1)) +
        stairD2 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1))) := by
      dsimp only [S, n₀, T₀, n₁, n₂, n₃] at *; omega
    have hnlt3 : ¬ (n₃ < stairStart m + 1 + stairD1 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1)) +
        stairD2 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1)) +
        stairD3 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1))) := by
      dsimp only [S, n₀, T₀, n₁, n₂, n₃] at *; omega
    simp only [hnlt1, hnlt2, hnlt3, ↓reduceIte]
    have hsub : n₃ - (stairStart m + 1 +
        stairD1 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1)) +
        stairD2 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1)) +
        stairD3 K (gapPos (buildStaircaseWord K N f) (stairStart m + 1))) = 0 := by
      dsimp only [n₃, n₂, n₁, n₀, T₀, S]; omega
    rw [hsub]
    simp

/-- **Exponential Prefix Lower Bound for `Ω_{staircase, 2}(K)`**:
For every `K ≥ 2` and every horizon `N`, there is an explicit injection from
`({n // n ∈ stairFreeIndices N} → Bool)` into length-`N` prefixes of words in
`InOmegaStaircase2 K`, where `N ≤ 3 * (stairFreeIndices N).card` for all `N` and
`399 * stairStart m ≤ 400 * (stairFreeIndices (stairStart m)).card` along scales `stairStart m`. -/
theorem omegaStaircase2_exponential_prefixes {K : ℕ} (hK : 2 ≤ K) (N : ℕ) :
    ∃ Φ : ({n // n ∈ stairFreeIndices N} → Bool) →
        {w : Fin N → ℕ // ∃ g, InOmegaStaircase2 K g ∧ ∀ i : Fin N, w i = g i.1},
      Function.Injective Φ := by
  refine ⟨fun f =>
      ⟨fun i => buildStaircaseWord K N f i.1,
       ⟨buildStaircaseWord K N f, buildStaircaseWord_in_omegaStaircase2 hK f, fun _ => rfl⟩⟩, ?_⟩
  intro f₁ f₂ hEq
  funext ⟨n, hn⟩
  have hn_lt : n < N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
  have hnotbl : ¬ isStairBlocked n := (Finset.mem_filter.mp hn).2
  have hval : buildStaircaseWord K N f₁ n = buildStaircaseWord K N f₂ n := by
    have := congrArg (fun x => x.1 ⟨n, hn_lt⟩) hEq
    exact this
  rw [buildStaircaseWord_eq, buildStaircaseWord_eq] at hval
  simp only [hnotbl, hn, ↓reduceDIte] at hval
  cases hf1 : f₁ ⟨n, hn⟩ <;> cases hf2 : f₂ ⟨n, hn⟩ <;> simp_all

/-- **Strict Set-Theoretic Disjointness from Module #63's `Ω_sparse`**:
For every `K ≥ 2`, EVERY word `g` in `InOmegaStaircase2 K` lies strictly outside Module #63's
`Ω_sparse` (`Ω_{staircase, 2}(K) ∩ Ω_sparse(K) = ∅`): already at scale `m = 0`, the staircase
index `n₂ = 10001 + d₁ + d₂` lies inside `[4 ^ 7, 2 * 4 ^ 7) = [16384, 32768)` and satisfies
`g n₂ = K + 1 ≠ K`. -/
theorem omegaStaircase2_disjoint_from_omegaSparse {K : ℕ} (hK : 2 ≤ K)
    {g : ℕ → ℕ} (hg : InOmegaStaircase2 K g) :
    ¬ (∀ k n, 4 ^ (k + 1) ≤ n → n < 2 * 4 ^ (k + 1) → g n = K) := by
  intro hsp
  have hg_geK : ∀ n, K ≤ g n := fun n => by rcases hg.1 n with h | h <;> omega
  have hg_leK1 : ∀ n, g n ≤ K + 1 := fun n => by rcases hg.1 n with h | h <;> omega
  have hst := hg.2 0
  dsimp only at hst
  set S := stairStart 0
  set n₀ := S + 1
  set T₀ := gapPos g n₀
  set d₁ := stairD1 K T₀
  set d₂ := stairD2 K T₀
  set d₃ := stairD3 K T₀
  set n₁ := n₀ + d₁
  set n₂ := n₁ + d₂
  set n₃ := n₂ + d₃
  have hT_lo : K * n₀ ≤ T₀ := gapPos_ge_mul hg_geK n₀
  have hT_hi : T₀ ≤ (K + 1) * n₀ := gapPos_le_mul hg_leK1 n₀
  have hgb := stair_geom_bounds (K := K) (m := 0) (T₀ := T₀) hK hT_lo hT_hi
  dsimp only at hgb
  have hS0 : S = 10000 := rfl
  have hE0 : stairEnd 0 = 29600 := rfl
  have hd1_gt : 39 * T₀ < 100 * (K + 1) * (d₁ + 1) := by
    have hpos : 0 < 100 * (K + 1) := by omega
    have hlt := Nat.lt_div_mul_add (a := 39 * T₀) hpos
    change 39 * T₀ < d₁ * (100 * (K + 1)) + 100 * (K + 1) at hlt
    linarith
  have hd1_ge : 2600 ≤ d₁ := by
    have hK_ratio : 2 * (K + 1) ≤ 3 * K := by omega
    have h1 : 78 * (K + 1) * n₀ < 300 * (K + 1) * (d₁ + 1) := by nlinarith
    have h2 : 78 * n₀ < 300 * (d₁ + 1) := by nlinarith
    omega
  have hT1_lo : 138 * T₀ ≤ 100 * (T₀ + (K + 1) * d₁) := hgb.2.2.2.2.1
  have hd2_gt : 39 * (T₀ + (K + 1) * d₁) < 100 * K * (d₂ + 1) := by
    have hpos : 0 < 100 * K := by omega
    have hlt := Nat.lt_div_mul_add (a := 39 * (T₀ + (K + 1) * d₁)) hpos
    change 39 * (T₀ + (K + 1) * d₁) < d₂ * (100 * K) + 100 * K at hlt
    linarith
  have hd2_ge : 5382 ≤ d₂ := by
    have h1 : 39 * 138 * T₀ < 10000 * K * (d₂ + 1) := by nlinarith
    have h2 : 5382 * K * n₀ < 10000 * K * (d₂ + 1) := by nlinarith
    have h3 : 5382 * n₀ < 10000 * (d₂ + 1) := by nlinarith
    omega
  have hn2_lo : 4 ^ (6 + 1) ≤ n₂ := by omega
  have hn2_hi : n₂ < 2 * 4 ^ (6 + 1) := by omega
  have hgn2_K1 : g n₂ = K + 1 := hst.2.2.2.1 n₂ le_rfl (by omega)
  have hgn2_K : g n₂ = K := hsp 6 n₂ hn2_lo hn2_hi
  omega

end SparseBinomialStaircaseExclusion
