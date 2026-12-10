import Mathlib

/-!
# GA-1 34-Term Height-3 Sparse Annihilator `family_129_m34`, Unconditional `geom 1.30` Exclusion & Full-Entropy Class `Ω_{staircase, 34}` (Module #69)

100% elementary, zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-logarithm, zero-`Padic`
Lean 4 formalization of Round 38's 34-term height-3 sparse annihilator `family_129_m34`
(`m = 34`, `‖c‖_∞ = 3`, `‖c‖_1 = 42`, clearing degree `D_k = e_{k+1} - e_{k-2} + e_{k-4}`,
leading tail exponent `V_k = e_{k+2}` with ODD leading coefficient `±1`, 38 exact symbolic
interior cancellations):

1. **Section 1 — Exact 38-Cancellation Symbolic Identity & Odd-Leading-Term Bound (Pure `ℤ`/`ℚ`, Zero Logs):**
   - `c_fam : Fin 34 → ℤ` with `∑ i, (c_fam i).natAbs = 42` (`c_fam_l1_norm`) and
     `∀ i, (c_fam i).natAbs ≤ 3` (`c_fam_linf_norm`).
   - `s_fam e k : Fin 34 → ℕ`, `D_fam e k = e (k + 1) + e (k - 4) - e (k - 2)`,
     `Family129Admissible e k`.
   - `family129_interior_sum_zero` & `family129_cancel_rat`: exact 38-group symbolic cancellation
     of all 80 interior terms in `(D_fam e k, e (k + 2))`.
   - `family129_exact_v2_nonzero`: exact 2-adic valuation
     `(2 : ℤ) ^ (e (k + 2)) ∣ N_fam e p q k`, `¬ ((2 : ℤ) ^ (e (k + 2) + 1) ∣ N_fam e p q k)`,
     `N_fam e p q k ≠ 0`, and
     `(2 : ℤ) ^ (e (k + 2)) ≤ (42 * |p| + 126 * (q : ℤ)) * (3 : ℤ) ^ (D_fam e k)`.
   - `family129_no_rational_value`: excludes all rational values `p / q` (`Odd q`).

2. **Section 2 — Exact Bridge to `{g₁, g₂}` / `{K, K + 1}` Gap-Word `ℤ_{(2)}`-Rational & Positive `3/2`-Orbits:**
   - Standalone pure-`ℤ` telescoping bridge `two_gap_telescoping_identity` and
     `two_gap_orbit_to_alt_series`.
   - `family129_gap_word_no_rational_orbit`, `family129_gap_word_no_positive_orbit`,
     `family129_KK1_no_rational_orbit`, `family129_KK1_no_positive_orbit`.

3. **Section 3 — Explicit Zero-Log `geom 1.30` Exclusion (`1.299 ≤ e_{j+1}/e_j ≤ 1.301`):**
   - Using `3 ^ 17 < 2 ^ 27` (`129140163 < 134217728`), proves `local_geom130_admissible` and
     `local_geom130_zero_log_growth`: any local 7-step window `LocalGeom130Window e k` satisfies
     all 34 shift-positivity, clearing-degree, and strict-tail-minimum inequalities and
     `C * 3 ^ (D_fam e k) < 2 ^ (e (k + 2))` whenever `4 * (C ^ 17 + 1) ≤ e (k - 4)`.
   - `geom_130_no_rational_value`, `geom_130_no_rational_orbit`, `geom_130_no_positive_orbit`:
     100% unconditional elementary exclusion of `geom 1.30` with zero Subspace Theorem!

4. **Section 4 — Full-Entropy (`h = log 2`) Excluded Staircase Class `Ω_{staircase, 34}` Strictly Disjoint from BOTH Module #63's `Ω_sparse` AND Module #67's `Ω_{staircase, 2}`:**
   - Sparse 7-step local `1.30`-staircases inside `[stair34Start m, stair34End m)`
     (`stair34Start m = 10000 * 10000 ^ m`, `stair34End m = 120000 * 10000 ^ m`), with free density
     `≥ 499/500` at every scale `stair34Start m` and `N ≤ 13 * (stair34FreeIndices N).card` at
     every horizon `N`.
   - `omegaStaircase34_no_rational_orbit`, `omegaStaircase34_no_positive_orbit`,
     `omegaStaircase34_exponential_prefixes`, `omegaStaircase34_disjoint_from_omegaSparse`, and
     `omegaStaircase34_disjoint_from_omegaStaircase2`.
-/

namespace SparseFamily129Geom130Exclusion

open scoped BigOperators

/-! ## Section 1: Exact 34-Term Height-3 Sparse Annihilator `family_129_m34` & 38-Cancellation Bound -/

/-- Exact 34 integer coefficients of `family_129_m34` (`‖c‖_∞ = 3`, `‖c‖_1 = 42`, `c_fam 0 = 1`). -/
def c_fam (i : Fin 34) : ℤ :=
  match i.val with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => -1
  | 4 => -1
  | 5 => -2
  | 6 => -1
  | 7 => -1
  | 8 => -1
  | 9 => 1
  | 10 => 1
  | 11 => 2
  | 12 => -1
  | 13 => -1
  | 14 => 1
  | 15 => 1
  | 16 => 2
  | 17 => -1
  | 18 => -1
  | 19 => -1
  | 20 => -1
  | 21 => 1
  | 22 => 3
  | 23 => 2
  | 24 => -1
  | 25 => 1
  | 26 => 1
  | 27 => -1
  | 28 => 1
  | 29 => 2
  | 30 => 1
  | 31 => 1
  | 32 => -1
  | 33 => -2
  | _ => 0

/-- Exact `ℓ₁`-norm `∑ i : Fin 34, |c_fam i| = 42`. -/
theorem c_fam_l1_norm : ∑ i : Fin 34, (c_fam i).natAbs = 42 := by
  decide

/-- Exact `ℓ_∞`-height `∀ i : Fin 34, |c_fam i| ≤ 3`. -/
theorem c_fam_linf_norm : ∀ i : Fin 34, (c_fam i).natAbs ≤ 3 := by
  decide

/-- Exact integer shift formulas for the 34 terms of `family_129_m34` at index `k ≥ 4`. -/
def s_fam_Z (e : ℕ → ℕ) (k : ℕ) (i : Fin 34) : ℤ :=
  let em4 : ℤ := (e (k - 4) : ℤ)
  let em3 : ℤ := (e (k - 3) : ℤ)
  let em2 : ℤ := (e (k - 2) : ℤ)
  let em1 : ℤ := (e (k - 1) : ℤ)
  let e0 : ℤ := (e k : ℤ)
  let ep1 : ℤ := (e (k + 1) : ℤ)
  if i.val < 17 then
    if i.val < 8 then
      if i.val < 4 then
        if i.val < 2 then
          if i.val < 1 then 0 else 2 * ep1 - 3 * e0 - em1 + 2 * em2
        else
          if i.val < 3 then e0 - 2 * em1 + em2 else 2 * ep1 - 3 * e0 + em3
      else
        if i.val < 6 then
          if i.val < 5 then ep1 - e0 - em2 + em4 else ep1 - 2 * e0 + em1
        else
          if i.val < 7 then 2 * ep1 - 2 * e0 - 2 * em1 + em2 + em3 else ep1 - 2 * em1 + em4
    else
      if i.val < 12 then
        if i.val < 10 then
          if i.val < 9 then ep1 - e0 - em1 + em2 else 2 * ep1 - 3 * e0 + em1 - em2 + em4
        else
          if i.val < 11 then 2 * ep1 - 2 * e0 - em1 - em2 + 2 * em3 else ep1 - e0 - em2 + em3
      else
        if i.val < 15 then
          if i.val < 13 then 2 * ep1 - 2 * e0 - em1 + em4
          else if i.val < 14 then 2 * ep1 - 3 * e0 + em2
          else ep1 - 2 * em1 + em3
        else
          if i.val < 16 then 2 * ep1 - 3 * e0 + em1 - em2 + em3 else ep1 - 2 * e0 + 2 * em1 - em2
  else
    if i.val < 25 then
      if i.val < 21 then
        if i.val < 19 then
          if i.val < 18 then 2 * ep1 - 2 * e0 - em2 + em4
          else 3 * ep1 - 3 * e0 - 2 * em1 + em2 + em3
        else
          if i.val < 20 then 2 * ep1 - e0 - 2 * em1 + em4 else 2 * ep1 - 2 * e0 - em1 + em2
      else
        if i.val < 23 then
          if i.val < 22 then 3 * ep1 - 3 * e0 - em1 - em2 + 2 * em3
          else 2 * ep1 - 2 * e0 - em2 + em3
        else
          if i.val < 24 then ep1 - e0 + em1 - em2 else 3 * ep1 - 3 * e0 - em1 + em4
    else
      if i.val < 29 then
        if i.val < 27 then
          if i.val < 26 then 2 * ep1 - e0 - 2 * em1 + em3 else ep1 - em1
        else
          if i.val < 28 then 3 * ep1 - 3 * e0 - em2 + em4
          else 2 * ep1 - e0 - em1 - em2 + em3
      else
        if i.val < 32 then
          if i.val < 30 then ep1 - em2
          else if i.val < 31 then 3 * ep1 - 3 * e0 - em1 + em2
          else ep1 + e0 - 2 * em1
        else
          if i.val < 33 then 3 * ep1 - 3 * e0 - em2 + em3 else 2 * ep1 - 2 * e0 + em1 - em2

/-- Natural-number shift exponents `s_fam e k i = (s_fam_Z e k i).toNat`. -/
def s_fam (e : ℕ → ℕ) (k : ℕ) (i : Fin 34) : ℕ :=
  (s_fam_Z e k i).toNat

/-- Clearing degree `D_k = e_{k+1} - e_{k-2} + e_{k-4}`. -/
def D_fam (e : ℕ → ℕ) (k : ℕ) : ℕ :=
  e (k + 1) + e (k - 4) - e (k - 2)

/-- Truncation cutoff `cut_fam k i`: terms `j < cut_fam k i` enter `B_fam e k`. -/
def cut_fam (k : ℕ) (i : Fin 34) : ℕ :=
  if i.val < 5 then k + 1
  else if i.val < 17 then k
  else if i.val < 23 then k - 1
  else if i.val < 27 then k - 2
  else if i.val < 30 then k - 3
  else k - 4

/-- Tail start `tail_fam k i`: terms `j ≥ tail_fam k i` satisfy `s_fam e k i + e j ≥ e (k + 2)`. -/
def tail_fam (k : ℕ) (i : Fin 34) : ℕ :=
  if i.val < 18 then k + 2
  else if i.val < 28 then k + 1
  else k

/-- Strict tail start `tail_strict_fam k i`: removes the unique minimum tail term `(i = 0, j = k + 2)`. -/
def tail_strict_fam (k : ℕ) (i : Fin 34) : ℕ :=
  if i.val = 0 then k + 3 else tail_fam k i

/-- Local admissibility predicate for `family_129_m34` at switch index `k`:
all 34 shifts are non-negative and `≤ D_fam e k`, all truncated terms lie `≤ D_fam e k`,
and all tail terms other than `(0, k + 2)` lie strictly above `e (k + 2)`. -/
structure Family129Admissible (e : ℕ → ℕ) (k : ℕ) : Prop where
  hk : 4 ≤ k
  hs_nonneg : ∀ i : Fin 34, 0 ≤ s_fam_Z e k i
  hs_le_D : ∀ i : Fin 34, s_fam e k i ≤ D_fam e k
  hcut_le_D : ∀ i : Fin 34, ∀ j < cut_fam k i, s_fam e k i + e j ≤ D_fam e k
  htail_gt_V : ∀ i : Fin 34, i ≠ 0 → e (k + 2) < s_fam e k i + e (tail_fam k i)

/-- Pure-`ℤ` 2-adic alternating-series value predicate: `p / q` agrees with
`∑_{j ≥ 0} (-1)^j (2/3)^(e j)` modulo `2^(e N)` for every `N : ℕ`. -/
def IsTwoAdicAltSeriesValue (e : ℕ → ℕ) (p : ℤ) (q : ℕ) : Prop :=
  ∀ N : ℕ, (2 : ℤ) ^ (e N) ∣
    ((3 : ℤ) ^ (e N) * p -
      (q : ℤ) * ∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j))

/-- 34-term height-3 sparse annihilator polynomial `A_fam e k w = ∑_{i=0}^{33} c_i w^{s_i}`. -/
def A_fam (e : ℕ → ℕ) (k : ℕ) (w : ℚ) : ℚ :=
  ∑ i : Fin 34, (c_fam i : ℚ) * w ^ (s_fam e k i)

/-- Truncated approximant polynomial `B_fam e k w`. -/
def B_fam (e : ℕ → ℕ) (k : ℕ) (w : ℚ) : ℚ :=
  ∑ i : Fin 34, (c_fam i : ℚ) *
    ∑ j ∈ Finset.range (cut_fam k i), (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j)

/-- Cleared integer `N_fam e p q k` corresponding to
`3^(D_fam e k) * (A_fam e k (2/3) * p - q * B_fam e k (2/3))`. -/
def N_fam (e : ℕ → ℕ) (p : ℤ) (q k : ℕ) : ℤ :=
  (∑ i : Fin 34, c_fam i * (2 : ℤ) ^ (s_fam e k i) * (3 : ℤ) ^ (D_fam e k - s_fam e k i)) * p -
    (q : ℤ) * ∑ i : Fin 34, c_fam i *
      ∑ j ∈ Finset.range (cut_fam k i),
        (-1 : ℤ) ^ j * (2 : ℤ) ^ (s_fam e k i + e j) *
          (3 : ℤ) ^ (D_fam e k - (s_fam e k i + e j))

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

private lemma N_fam_cast_rat {e : ℕ → ℕ} {k : ℕ} (hadm : Family129Admissible e k)
    (p : ℤ) (q : ℕ) :
    (N_fam e p q k : ℚ) =
      (3 : ℚ) ^ (D_fam e k) * (A_fam e k (2 / 3) * (p : ℚ) - (q : ℚ) * B_fam e k (2 / 3)) := by
  unfold N_fam A_fam B_fam
  push_cast
  rw [mul_sub]
  congr 1
  · rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    have hle : s_fam e k i ≤ D_fam e k := hadm.hs_le_D i
    rw [show (3 : ℚ) ^ (D_fam e k) * ((c_fam i : ℚ) * (2 / 3 : ℚ) ^ (s_fam e k i)) =
        (c_fam i : ℚ) * ((3 : ℚ) ^ (D_fam e k) * (2 / 3 : ℚ) ^ (s_fam e k i)) by ring]
    rw [clear_three_pow_rat hle]; ring
  · rw [show (3 : ℚ) ^ (D_fam e k) * ((q : ℚ) * ∑ i : Fin 34, (c_fam i : ℚ) *
        ∑ j ∈ Finset.range (cut_fam k i), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s_fam e k i + e j)) =
      (q : ℚ) * ((3 : ℚ) ^ (D_fam e k) * ∑ i : Fin 34, (c_fam i : ℚ) *
        ∑ j ∈ Finset.range (cut_fam k i), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s_fam e k i + e j)) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [show (3 : ℚ) ^ (D_fam e k) * ((c_fam i : ℚ) *
        ∑ j ∈ Finset.range (cut_fam k i), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s_fam e k i + e j)) =
      (c_fam i : ℚ) * ((3 : ℚ) ^ (D_fam e k) *
        ∑ j ∈ Finset.range (cut_fam k i), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s_fam e k i + e j)) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [Finset.mem_range] at hj
    have hle : s_fam e k i + e j ≤ D_fam e k := hadm.hcut_le_D i j hj
    rw [show (3 : ℚ) ^ (D_fam e k) * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s_fam e k i + e j)) =
        (-1 : ℚ) ^ j * ((3 : ℚ) ^ (D_fam e k) * (2 / 3 : ℚ) ^ (s_fam e k i + e j)) by ring]
    rw [clear_three_pow_rat hle]; ring

private lemma sum_Ico_len1 {f : ℕ → ℚ} {a b : ℕ} (h : b = a + 1) :
    ∑ j ∈ Finset.Ico a b, f j = f a := by
  subst h; simp

private lemma sum_Ico_len2 {f : ℕ → ℚ} {a b : ℕ} (h : b = a + 2) :
    ∑ j ∈ Finset.Ico a b, f j = f a + f (a + 1) := by
  subst h
  rw [Finset.sum_Ico_succ_top (by omega), sum_Ico_len1 rfl]

private lemma sum_Ico_len3 {f : ℕ → ℚ} {a b : ℕ} (h : b = a + 3) :
    ∑ j ∈ Finset.Ico a b, f j = f a + f (a + 1) + f (a + 2) := by
  subst h
  rw [Finset.sum_Ico_succ_top (by omega), sum_Ico_len2 rfl]

private lemma sum_Ico_len4 {f : ℕ → ℚ} {a b : ℕ} (h : b = a + 4) :
    ∑ j ∈ Finset.Ico a b, f j = f a + f (a + 1) + f (a + 2) + f (a + 3) := by
  subst h
  rw [Finset.sum_Ico_succ_top (by omega), sum_Ico_len3 rfl]

private lemma cancel_pair_rat {c₁ c₂ : ℤ} {j₁ j₂ d E₁ E₂ : ℕ} {w : ℚ}
    (hj : j₂ = j₁ + d) (hc : c₁ + c₂ * (-1 : ℤ) ^ d = 0) (hE : E₁ = E₂) :
    (c₁ : ℚ) * ((-1 : ℚ) ^ j₁ * w ^ E₁) + (c₂ : ℚ) * ((-1 : ℚ) ^ j₂ * w ^ E₂) = 0 := by
  rw [hj, hE, pow_add]
  have hcq : (c₁ : ℚ) + (c₂ : ℚ) * (-1 : ℚ) ^ d = 0 := by exact_mod_cast hc
  linear_combination (-1 : ℚ) ^ j₁ * w ^ E₂ * hcq

private lemma cancel_triple_rat {c₁ c₂ c₃ : ℤ} {j₁ j₂ j₃ d₂ d₃ E₁ E₂ E₃ : ℕ} {w : ℚ}
    (hj₂ : j₂ = j₁ + d₂) (hj₃ : j₃ = j₁ + d₃)
    (hc : c₁ + c₂ * (-1 : ℤ) ^ d₂ + c₃ * (-1 : ℤ) ^ d₃ = 0)
    (hE₂ : E₁ = E₂) (hE₃ : E₁ = E₃) :
    (c₁ : ℚ) * ((-1 : ℚ) ^ j₁ * w ^ E₁) +
    (c₂ : ℚ) * ((-1 : ℚ) ^ j₂ * w ^ E₂) +
    (c₃ : ℚ) * ((-1 : ℚ) ^ j₃ * w ^ E₃) = 0 := by
  rw [hj₂, hj₃, ← hE₂, ← hE₃, pow_add, pow_add]
  have hcq : (c₁ : ℚ) + (c₂ : ℚ) * (-1 : ℚ) ^ d₂ + (c₃ : ℚ) * (-1 : ℚ) ^ d₃ = 0 := by
    exact_mod_cast hc
  linear_combination (-1 : ℚ) ^ j₁ * w ^ E₁ * hcq

/-- **Exact 38-Group Symbolic Interior Cancellation Identity for `family_129_m34`**:
Whenever `4 ≤ k` and all 34 shifts `s_fam_Z e k i ≥ 0`, the 80 interior terms across all 34 shifts
partition into 38 exact cancelling groups and sum identically to `0` for every `w : ℚ`. -/
theorem family129_interior_sum_zero {e : ℕ → ℕ} {k : ℕ}
    (hk : 4 ≤ k) (hs_nonneg : ∀ i : Fin 34, 0 ≤ s_fam_Z e k i) (w : ℚ) :
    ∑ i : Fin 34, (c_fam i : ℚ) *
      ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j) = 0 := by
  let T : Fin 34 → ℕ → ℚ := fun i j => (c_fam i : ℚ) * ((-1 : ℚ) ^ j * w ^ (s_fam e k i + e j))
  have hexp : ∀ (i₁ i₂ : Fin 34) (j₁ j₂ : ℕ),
      s_fam_Z e k i₁ + (e j₁ : ℤ) = s_fam_Z e k i₂ + (e j₂ : ℤ) →
      s_fam e k i₁ + e j₁ = s_fam e k i₂ + e j₂ := by
    intro i₁ i₂ j₁ j₂ hZ
    have h1 : (s_fam e k i₁ : ℤ) = s_fam_Z e k i₁ := Int.toNat_of_nonneg (hs_nonneg i₁)
    have h2 : (s_fam e k i₂ : ℤ) = s_fam_Z e k i₂ := Int.toNat_of_nonneg (hs_nonneg i₂)
    omega
  -- The 38 exact symbolic cancellations
  have hG00 : T 23 (k - 2) + T 5 k = 0 :=
    cancel_pair_rat (d := 2) (by omega) (by decide)
      (hexp 23 5 (k - 2) k (by dsimp [s_fam_Z]; omega))
  have hG01 : T 30 (k - 4) + T 24 (k - 2) = 0 :=
    cancel_pair_rat (d := 2) (by omega) (by decide)
      (hexp 30 24 (k - 4) (k - 2) (by dsimp [s_fam_Z]; omega))
  have hG02 : T 25 (k - 2) + T 6 k = 0 :=
    cancel_pair_rat (d := 2) (by omega) (by decide)
      (hexp 25 6 (k - 2) k (by dsimp [s_fam_Z]; omega))
  have hG03 : T 31 (k - 4) + T 7 k = 0 :=
    cancel_pair_rat (d := 4) (by omega) (by decide)
      (hexp 31 7 (k - 4) k (by dsimp [s_fam_Z]; omega))
  have hG04 : T 32 (k - 4) + T 27 (k - 3) = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 32 27 (k - 4) (k - 3) (by dsimp [s_fam_Z]; omega))
  have hG05 : T 26 (k - 2) + T 8 k = 0 :=
    cancel_pair_rat (d := 2) (by omega) (by decide)
      (hexp 26 8 (k - 2) k (by dsimp [s_fam_Z]; omega))
  have hG06 : T 33 (k - 4) + T 17 (k - 1) + T 9 k = 0 :=
    cancel_triple_rat (d₂ := 3) (d₃ := 4) (by omega) (by omega) (by decide)
      (hexp 33 17 (k - 4) (k - 1) (by dsimp [s_fam_Z]; omega))
      (hexp 33 9 (k - 4) k (by dsimp [s_fam_Z]; omega))
  have hG07 : T 28 (k - 3) + T 10 k = 0 :=
    cancel_pair_rat (d := 3) (by omega) (by decide)
      (hexp 28 10 (k - 3) k (by dsimp [s_fam_Z]; omega))
  have hG08 : T 29 (k - 3) + T 11 k = 0 :=
    cancel_pair_rat (d := 3) (by omega) (by decide)
      (hexp 29 11 (k - 3) k (by dsimp [s_fam_Z]; omega))
  have hG09 : T 30 (k - 3) + T 18 (k - 1) = 0 :=
    cancel_pair_rat (d := 2) (by omega) (by decide)
      (hexp 30 18 (k - 3) (k - 1) (by dsimp [s_fam_Z]; omega))
  have hG10 : T 19 (k - 1) + T 12 k = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 19 12 (k - 1) k (by dsimp [s_fam_Z]; omega))
  have hG11 : T 20 (k - 1) + T 13 k = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 20 13 (k - 1) k (by dsimp [s_fam_Z]; omega))
  have hG12 : T 31 (k - 3) + T 14 k = 0 :=
    cancel_pair_rat (d := 3) (by omega) (by decide)
      (hexp 31 14 (k - 3) k (by dsimp [s_fam_Z]; omega))
  have hG13 : T 32 (k - 3) + T 21 (k - 1) = 0 :=
    cancel_pair_rat (d := 2) (by omega) (by decide)
      (hexp 32 21 (k - 3) (k - 1) (by dsimp [s_fam_Z]; omega))
  have hG14 : T 33 (k - 3) + T 22 (k - 1) + T 15 k = 0 :=
    cancel_triple_rat (d₂ := 2) (d₃ := 3) (by omega) (by omega) (by decide)
      (hexp 33 22 (k - 3) (k - 1) (by dsimp [s_fam_Z]; omega))
      (hexp 33 15 (k - 3) k (by dsimp [s_fam_Z]; omega))
  have hG15 : T 23 (k - 1) + T 16 k = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 23 16 (k - 1) k (by dsimp [s_fam_Z]; omega))
  have hG16 : T 27 (k - 2) + T 24 (k - 1) = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 27 24 (k - 2) (k - 1) (by dsimp [s_fam_Z]; omega))
  have hG17 : T 28 (k - 2) + T 25 (k - 1) = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 28 25 (k - 2) (k - 1) (by dsimp [s_fam_Z]; omega))
  have hG18 : T 29 (k - 2) + T 26 (k - 1) + T 0 (k + 1) = 0 :=
    cancel_triple_rat (d₂ := 1) (d₃ := 3) (by omega) (by omega) (by decide)
      (hexp 29 26 (k - 2) (k - 1) (by dsimp [s_fam_Z]; omega))
      (hexp 29 0 (k - 2) (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG19 : T 30 (k - 2) + T 1 (k + 1) = 0 :=
    cancel_pair_rat (d := 3) (by omega) (by decide)
      (hexp 30 1 (k - 2) (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG20 : T 31 (k - 2) + T 2 (k + 1) = 0 :=
    cancel_pair_rat (d := 3) (by omega) (by decide)
      (hexp 31 2 (k - 2) (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG21 : T 32 (k - 2) + T 3 (k + 1) = 0 :=
    cancel_pair_rat (d := 3) (by omega) (by decide)
      (hexp 32 3 (k - 2) (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG22 : T 17 k + T 4 (k + 1) = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 17 4 k (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG23 : T 33 (k - 2) + T 5 (k + 1) = 0 :=
    cancel_pair_rat (d := 3) (by omega) (by decide)
      (hexp 33 5 (k - 2) (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG24 : T 18 k + T 6 (k + 1) = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 18 6 k (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG25 : T 19 k + T 7 (k + 1) = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 19 7 k (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG26 : T 20 k + T 8 (k + 1) = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 20 8 k (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG27 : T 27 (k - 1) + T 9 (k + 1) = 0 :=
    cancel_pair_rat (d := 2) (by omega) (by decide)
      (hexp 27 9 (k - 1) (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG28 : T 21 k + T 10 (k + 1) = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 21 10 k (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG29 : T 28 (k - 1) + T 22 k + T 11 (k + 1) = 0 :=
    cancel_triple_rat (d₂ := 1) (d₃ := 2) (by omega) (by omega) (by decide)
      (hexp 28 22 (k - 1) k (by dsimp [s_fam_Z]; omega))
      (hexp 28 11 (k - 1) (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG30 : T 29 (k - 1) + T 23 k = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 29 23 (k - 1) k (by dsimp [s_fam_Z]; omega))
  have hG31 : T 24 k + T 12 (k + 1) = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 24 12 k (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG32 : T 30 (k - 1) + T 13 (k + 1) = 0 :=
    cancel_pair_rat (d := 2) (by omega) (by decide)
      (hexp 30 13 (k - 1) (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG33 : T 25 k + T 14 (k + 1) = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 25 14 k (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG34 : T 31 (k - 1) + T 26 k = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 31 26 (k - 1) k (by dsimp [s_fam_Z]; omega))
  have hG35 : T 32 (k - 1) + T 15 (k + 1) = 0 :=
    cancel_pair_rat (d := 2) (by omega) (by decide)
      (hexp 32 15 (k - 1) (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG36 : T 33 (k - 1) + T 16 (k + 1) = 0 :=
    cancel_pair_rat (d := 2) (by omega) (by decide)
      (hexp 33 16 (k - 1) (k + 1) (by dsimp [s_fam_Z]; omega))
  have hG37 : T 27 k + T 17 (k + 1) = 0 :=
    cancel_pair_rat (d := 1) (by omega) (by decide)
      (hexp 27 17 k (k + 1) (by dsimp [s_fam_Z]; omega))
  -- Expand each shift's interior sum into T i j atoms
  have hmul : ∀ i : Fin 34,
      (c_fam i : ℚ) * ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i),
        (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j) =
      ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), T i j := by
    intro i; rw [Finset.mul_sum]
  have hsum_eq :
      (∑ i : Fin 34, (c_fam i : ℚ) *
        ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j)) =
      ∑ i : Fin 34, ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), T i j :=
    Finset.sum_congr rfl (fun i _ => hmul i)
  rw [hsum_eq]
  have hrow1 : ∀ i : Fin 34, cut_fam k i = k + 1 → tail_fam k i = k + 2 →
      ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), T i j = T i (k + 1) := by
    intro i hc ht; rw [hc, ht, sum_Ico_len1 (by omega)]
  have hrow2a : ∀ i : Fin 34, cut_fam k i = k → tail_fam k i = k + 2 →
      ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), T i j = T i k + T i (k + 1) := by
    intro i hc ht; rw [hc, ht, sum_Ico_len2 (by omega)]
  have hrow3a : ∀ i : Fin 34, cut_fam k i = k - 1 → tail_fam k i = k + 2 →
      ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), T i j =
        T i (k - 1) + T i k + T i (k + 1) := by
    intro i hc ht
    rw [hc, ht, sum_Ico_len3 (by omega), show k - 1 + 1 = k by omega,
        show k - 1 + 2 = k + 1 by omega]
  have hrow2b : ∀ i : Fin 34, cut_fam k i = k - 1 → tail_fam k i = k + 1 →
      ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), T i j = T i (k - 1) + T i k := by
    intro i hc ht
    rw [hc, ht, sum_Ico_len2 (by omega), show k - 1 + 1 = k by omega]
  have hrow3b : ∀ i : Fin 34, cut_fam k i = k - 2 → tail_fam k i = k + 1 →
      ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), T i j =
        T i (k - 2) + T i (k - 1) + T i k := by
    intro i hc ht
    rw [hc, ht, sum_Ico_len3 (by omega), show k - 2 + 1 = k - 1 by omega,
        show k - 2 + 2 = k by omega]
  have hrow4a : ∀ i : Fin 34, cut_fam k i = k - 3 → tail_fam k i = k + 1 →
      ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), T i j =
        T i (k - 3) + T i (k - 2) + T i (k - 1) + T i k := by
    intro i hc ht
    rw [hc, ht, sum_Ico_len4 (by omega), show k - 3 + 1 = k - 2 by omega,
        show k - 3 + 2 = k - 1 by omega, show k - 3 + 3 = k by omega]
  have hrow3c : ∀ i : Fin 34, cut_fam k i = k - 3 → tail_fam k i = k →
      ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), T i j =
        T i (k - 3) + T i (k - 2) + T i (k - 1) := by
    intro i hc ht
    rw [hc, ht, sum_Ico_len3 (by omega), show k - 3 + 1 = k - 2 by omega,
        show k - 3 + 2 = k - 1 by omega]
  have hrow4b : ∀ i : Fin 34, cut_fam k i = k - 4 → tail_fam k i = k →
      ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), T i j =
        T i (k - 4) + T i (k - 3) + T i (k - 2) + T i (k - 1) := by
    intro i hc ht
    rw [hc, ht, sum_Ico_len4 (by omega), show k - 4 + 1 = k - 3 by omega,
        show k - 4 + 2 = k - 2 by omega, show k - 4 + 3 = k - 1 by omega]
  have hsum34 : ∀ f : Fin 34 → ℚ, ∑ i : Fin 34, f i =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
      (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 +
      (f 20 + (f 21 + (f 22 + (f 23 + (f 24 + (f 25 + (f 26 + (f 27 + (f 28 + (f 29 +
      (f 30 + (f 31 + (f 32 + f 33)))))))))))))))))))))))))))))))) := by
    intro f
    rw [Fin.sum_univ_def]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rfl
  rw [hsum34]
  -- Simplify each of the 34 rows using hrow*
  rw [hrow1 0 rfl rfl, hrow1 1 rfl rfl, hrow1 2 rfl rfl, hrow1 3 rfl rfl, hrow1 4 rfl rfl,
      hrow2a 5 rfl rfl, hrow2a 6 rfl rfl, hrow2a 7 rfl rfl, hrow2a 8 rfl rfl, hrow2a 9 rfl rfl,
      hrow2a 10 rfl rfl, hrow2a 11 rfl rfl, hrow2a 12 rfl rfl, hrow2a 13 rfl rfl,
      hrow2a 14 rfl rfl, hrow2a 15 rfl rfl, hrow2a 16 rfl rfl,
      hrow3a 17 rfl rfl,
      hrow2b 18 rfl rfl, hrow2b 19 rfl rfl, hrow2b 20 rfl rfl, hrow2b 21 rfl rfl,
      hrow2b 22 rfl rfl,
      hrow3b 23 rfl rfl, hrow3b 24 rfl rfl, hrow3b 25 rfl rfl, hrow3b 26 rfl rfl,
      hrow4a 27 rfl rfl,
      hrow3c 28 rfl rfl, hrow3c 29 rfl rfl,
      hrow4b 30 rfl rfl, hrow4b 31 rfl rfl, hrow4b 32 rfl rfl, hrow4b 33 rfl rfl]
  linear_combination
    hG00 + hG01 + hG02 + hG03 + hG04 + hG05 + hG06 + hG07 + hG08 + hG09 +
    hG10 + hG11 + hG12 + hG13 + hG14 + hG15 + hG16 + hG17 + hG18 + hG19 +
    hG20 + hG21 + hG22 + hG23 + hG24 + hG25 + hG26 + hG27 + hG28 + hG29 +
    hG30 + hG31 + hG32 + hG33 + hG34 + hG35 + hG36 + hG37

/-- **Exact Rational Cancellation Identity for `family_129_m34`**:
For any `N ≥ k + 3`, `A_fam e k w * S_N(w) - B_fam e k w` equals the unique leading term
`(-1)^(k+2) * w^(e (k + 2))` plus strictly higher-order tail terms `j ≥ tail_strict_fam k i`. -/
theorem family129_cancel_rat {e : ℕ → ℕ} {k N : ℕ}
    (hk : 4 ≤ k) (hN : k + 3 ≤ N) (hs_nonneg : ∀ i : Fin 34, 0 ≤ s_fam_Z e k i) (w : ℚ) :
    A_fam e k w * (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j)) - B_fam e k w =
      (-1 : ℚ) ^ (k + 2) * w ^ (e (k + 2)) +
      ∑ i : Fin 34, (c_fam i : ℚ) *
        ∑ j ∈ Finset.Ico (tail_strict_fam k i) N, (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j) := by
  have hcut_le_tail : ∀ i : Fin 34, cut_fam k i ≤ tail_fam k i := by
    intro i; unfold cut_fam tail_fam; split_ifs <;> omega
  have htail_le_N : ∀ i : Fin 34, tail_fam k i ≤ N := by
    intro i; unfold tail_fam; split_ifs <;> omega
  have hstep1 :
      A_fam e k w * (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j)) - B_fam e k w =
      (∑ i : Fin 34, (c_fam i : ℚ) *
        ∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j)) +
      (∑ i : Fin 34, (c_fam i : ℚ) *
        ∑ j ∈ Finset.Ico (tail_fam k i) N, (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j)) := by
    unfold A_fam B_fam
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hmul : (c_fam i : ℚ) * w ^ (s_fam e k i) *
        ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j) =
        (c_fam i : ℚ) * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j) := by
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _; rw [pow_add]; ring
    rw [hmul, ← mul_sub, ← mul_add]
    congr 1
    have hsplit1 : ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j) =
        (∑ j ∈ Finset.range (cut_fam k i), (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j)) +
        ∑ j ∈ Finset.Ico (cut_fam k i) N, (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _)
        (le_trans (hcut_le_tail i) (htail_le_N i))).symm
    have hsplit2 : ∑ j ∈ Finset.Ico (cut_fam k i) N, (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j) =
        (∑ j ∈ Finset.Ico (cut_fam k i) (tail_fam k i), (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j)) +
        ∑ j ∈ Finset.Ico (tail_fam k i) N, (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j) :=
      (Finset.sum_Ico_consecutive _ (hcut_le_tail i) (htail_le_N i)).symm
    linarith
  rw [hstep1, family129_interior_sum_zero hk hs_nonneg w, zero_add]
  -- Split off the leading term (i = 0, j = k + 2) from the tail sum
  have h0_split :
      (c_fam 0 : ℚ) * ∑ j ∈ Finset.Ico (tail_fam k 0) N, (-1 : ℚ) ^ j * w ^ (s_fam e k 0 + e j) =
      (-1 : ℚ) ^ (k + 2) * w ^ (e (k + 2)) +
      (c_fam 0 : ℚ) * ∑ j ∈ Finset.Ico (tail_strict_fam k 0) N,
        (-1 : ℚ) ^ j * w ^ (s_fam e k 0 + e j) := by
    have hc0 : c_fam 0 = 1 := rfl
    have hs0 : s_fam e k 0 = 0 := rfl
    have ht0 : tail_fam k 0 = k + 2 := rfl
    have hts0 : tail_strict_fam k 0 = k + 3 := rfl
    rw [hc0, hs0, ht0, hts0]
    simp only [Int.cast_one, one_mul, zero_add]
    have hIco : Finset.Ico (k + 2) N = insert (k + 2) (Finset.Ico (k + 3) N) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : k + 2 ∉ Finset.Ico (k + 3) N := by simp
    rw [hIco, Finset.sum_insert hnot]
  calc ∑ i : Fin 34, (c_fam i : ℚ) *
        ∑ j ∈ Finset.Ico (tail_fam k i) N, (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j)
      = (c_fam 0 : ℚ) * ∑ j ∈ Finset.Ico (tail_fam k 0) N, (-1 : ℚ) ^ j * w ^ (s_fam e k 0 + e j) +
        ∑ i ∈ Finset.univ.erase (0 : Fin 34), (c_fam i : ℚ) *
          ∑ j ∈ Finset.Ico (tail_fam k i) N, (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 34))).symm
    _ = (-1 : ℚ) ^ (k + 2) * w ^ (e (k + 2)) +
        ((c_fam 0 : ℚ) * ∑ j ∈ Finset.Ico (tail_strict_fam k 0) N,
            (-1 : ℚ) ^ j * w ^ (s_fam e k 0 + e j) +
          ∑ i ∈ Finset.univ.erase (0 : Fin 34), (c_fam i : ℚ) *
            ∑ j ∈ Finset.Ico (tail_strict_fam k i) N, (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j)) := by
        rw [h0_split, add_assoc]
        apply congrArg (fun x => (-1 : ℚ) ^ (k + 2) * w ^ (e (k + 2)) +
          ((c_fam 0 : ℚ) * ∑ j ∈ Finset.Ico (tail_strict_fam k 0) N,
            (-1 : ℚ) ^ j * w ^ (s_fam e k 0 + e j) + x))
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi0 : i.val ≠ 0 := fun hval => (Finset.mem_erase.mp hi).1 (Fin.ext hval)
        have hts : tail_strict_fam k i = tail_fam k i := by unfold tail_strict_fam; simp [hi0]
        rw [hts]
    _ = (-1 : ℚ) ^ (k + 2) * w ^ (e (k + 2)) +
        ∑ i : Fin 34, (c_fam i : ℚ) *
          ∑ j ∈ Finset.Ico (tail_strict_fam k i) N, (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j) :=
        congrArg (fun x => (-1 : ℚ) ^ (k + 2) * w ^ (e (k + 2)) + x)
          (Finset.add_sum_erase Finset.univ
            (fun i : Fin 34 => (c_fam i : ℚ) *
              ∑ j ∈ Finset.Ico (tail_strict_fam k i) N, (-1 : ℚ) ^ j * w ^ (s_fam e k i + e j))
            (Finset.mem_univ (0 : Fin 34)))

/-- **Master 34-Term Height-3 Exact Valuation & Archimedean Bound Theorem (`family_129_m34`)**:
For any `StrictMono e`, any admissible `k` (`Family129Admissible e k`), any `p : ℤ`, and any
`Odd q` satisfying `IsTwoAdicAltSeriesValue e p q`:
1. `(2 : ℤ) ^ (e (k + 2)) ∣ N_fam e p q k` and `¬ ((2 : ℤ) ^ (e (k + 2) + 1) ∣ N_fam e p q k)`,
2. `N_fam e p q k ≠ 0` and `(2 : ℤ) ^ (e (k + 2)) ≤ |N_fam e p q k|`,
3. `|N_fam e p q k| ≤ (42 * |p| + 126 * (q : ℤ)) * (3 : ℤ) ^ (D_fam e k)`. -/
theorem family129_exact_v2_nonzero {e : ℕ → ℕ} (he : StrictMono e)
    {p : ℤ} {q k : ℕ} (hq : Odd q) (hadm : Family129Admissible e k)
    (hval : IsTwoAdicAltSeriesValue e p q) :
    (2 : ℤ) ^ (e (k + 2)) ∣ N_fam e p q k ∧
    ¬ ((2 : ℤ) ^ (e (k + 2) + 1) ∣ N_fam e p q k) ∧
    N_fam e p q k ≠ 0 ∧
    (2 : ℤ) ^ (e (k + 2)) ≤ |N_fam e p q k| ∧
    |N_fam e p q k| ≤ (42 * |p| + 126 * (q : ℤ)) * (3 : ℤ) ^ (D_fam e k) := by
  let N : ℕ := max (k + 3) (e (k + 2) + 1)
  have hN_k3 : k + 3 ≤ N := le_max_left _ _
  have hN_V : e (k + 2) + 1 ≤ e N :=
    le_trans (le_max_right _ _) (strictMono_id_le he N)
  let E : ℕ := e N + D_fam e k
  have hD_le_E : D_fam e k ≤ E := Nat.le_add_left _ _
  have he_k2_le_E : e (k + 2) ≤ E := by dsimp only [E]; omega
  let T_series : ℤ :=
    (∑ i : Fin 34, c_fam i * (2 : ℤ) ^ (s_fam e k i) * (3 : ℤ) ^ (D_fam e k - s_fam e k i)) *
      ((3 : ℤ) ^ (e N) * p -
        (q : ℤ) * ∑ j ∈ Finset.range N,
          (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j))
  let T_lead : ℤ :=
    (q : ℤ) * ((-1 : ℤ) ^ (k + 2) * (2 : ℤ) ^ (e (k + 2)) * (3 : ℤ) ^ (E - e (k + 2)))
  let T_rest : ℤ :=
    (q : ℤ) * ∑ i : Fin 34, c_fam i *
      ∑ j ∈ Finset.Ico (tail_strict_fam k i) N,
        (-1 : ℤ) ^ j * (2 : ℤ) ^ (s_fam e k i + e j) * (3 : ℤ) ^ (E - (s_fam e k i + e j))
  have hZ_eq : (3 : ℤ) ^ (E - D_fam e k) * N_fam e p q k = T_series + (T_lead + T_rest) := by
    have hQ : (((3 : ℤ) ^ (E - D_fam e k) * N_fam e p q k : ℤ) : ℚ) =
        (((T_series + (T_lead + T_rest) : ℤ) : ℚ)) := by
      push_cast
      rw [N_fam_cast_rat hadm p q]
      have h3E : (3 : ℚ) ^ (E - D_fam e k) * (3 : ℚ) ^ (D_fam e k) = (3 : ℚ) ^ E := by
        rw [← pow_add, Nat.sub_add_cancel hD_le_E]
      rw [← mul_assoc, h3E]
      let SN : ℚ := ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)
      have hdecomp :
          (3 : ℚ) ^ E * (A_fam e k (2 / 3) * (p : ℚ) - (q : ℚ) * B_fam e k (2 / 3)) =
            (3 : ℚ) ^ E * A_fam e k (2 / 3) * ((p : ℚ) - (q : ℚ) * SN) +
            (q : ℚ) * ((3 : ℚ) ^ E * (A_fam e k (2 / 3) * SN - B_fam e k (2 / 3))) := by ring
      rw [hdecomp]
      have hT_ser_q : (T_series : ℚ) =
          (3 : ℚ) ^ E * A_fam e k (2 / 3) * ((p : ℚ) - (q : ℚ) * SN) := by
        dsimp only [T_series, SN]
        push_cast
        unfold A_fam
        have hEsplit : (3 : ℚ) ^ E = (3 : ℚ) ^ (D_fam e k) * (3 : ℚ) ^ (e N) := by
          dsimp only [E]; rw [pow_add, mul_comm]
        have hA3 : (3 : ℚ) ^ (D_fam e k) * ∑ i : Fin 34, (c_fam i : ℚ) * (2 / 3 : ℚ) ^ (s_fam e k i) =
            ∑ i : Fin 34, (c_fam i : ℚ) * (2 : ℚ) ^ (s_fam e k i) *
              (3 : ℚ) ^ (D_fam e k - s_fam e k i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [show (3 : ℚ) ^ (D_fam e k) * ((c_fam i : ℚ) * (2 / 3 : ℚ) ^ (s_fam e k i)) =
              (c_fam i : ℚ) * ((3 : ℚ) ^ (D_fam e k) * (2 / 3 : ℚ) ^ (s_fam e k i)) by ring]
          rw [clear_three_pow_rat (hadm.hs_le_D i)]; ring
        have hSN3 : (3 : ℚ) ^ (e N) * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j) =
            ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 : ℚ) ^ (e j) * (3 : ℚ) ^ (e N - e j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [Finset.mem_range] at hj
          have hje : e j ≤ e N := he.monotone (le_of_lt hj)
          rw [show (3 : ℚ) ^ (e N) * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
              (-1 : ℚ) ^ j * ((3 : ℚ) ^ (e N) * (2 / 3 : ℚ) ^ (e j)) by ring]
          rw [clear_three_pow_rat hje]; ring
        rw [hEsplit, show (3 : ℚ) ^ (D_fam e k) * (3 : ℚ) ^ (e N) *
            (∑ i : Fin 34, (c_fam i : ℚ) * (2 / 3 : ℚ) ^ (s_fam e k i)) *
            ((p : ℚ) - (q : ℚ) * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
            ((3 : ℚ) ^ (D_fam e k) * ∑ i : Fin 34, (c_fam i : ℚ) * (2 / 3 : ℚ) ^ (s_fam e k i)) *
              ((3 : ℚ) ^ (e N) * (p : ℚ) -
                (q : ℚ) * ((3 : ℚ) ^ (e N) *
                  ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j))) by ring]
        rw [hA3, hSN3]
      have hT_tail_q : ((T_lead + T_rest : ℤ) : ℚ) =
          (q : ℚ) * ((3 : ℚ) ^ E * (A_fam e k (2 / 3) * SN - B_fam e k (2 / 3))) := by
        rw [family129_cancel_rat hadm.hk hN_k3 hadm.hs_nonneg (2 / 3)]
        dsimp only [T_lead, T_rest]
        push_cast
        rw [mul_add, mul_add]
        congr 1
        · congr 1
          rw [show (3 : ℚ) ^ E * ((-1 : ℚ) ^ (k + 2) * (2 / 3 : ℚ) ^ (e (k + 2))) =
              (-1 : ℚ) ^ (k + 2) * ((3 : ℚ) ^ E * (2 / 3 : ℚ) ^ (e (k + 2))) by ring]
          rw [clear_three_pow_rat he_k2_le_E]; ring
        · congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [show (3 : ℚ) ^ E * ((c_fam i : ℚ) *
              ∑ j ∈ Finset.Ico (tail_strict_fam k i) N,
                (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s_fam e k i + e j)) =
            (c_fam i : ℚ) * ((3 : ℚ) ^ E *
              ∑ j ∈ Finset.Ico (tail_strict_fam k i) N,
                (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s_fam e k i + e j)) by ring]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [Finset.mem_Ico] at hj
          have hle : s_fam e k i + e j ≤ E := by
            have hs_le := hadm.hs_le_D i
            have hj_le : e j ≤ e N := he.monotone (le_of_lt hj.2)
            dsimp only [E]; omega
          rw [show (3 : ℚ) ^ E * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s_fam e k i + e j)) =
              (-1 : ℚ) ^ j * ((3 : ℚ) ^ E * (2 / 3 : ℚ) ^ (s_fam e k i + e j)) by ring]
          rw [clear_three_pow_rat hle]; ring
      rw [hT_ser_q, ← hT_tail_q]
      push_cast; ring
    exact_mod_cast hQ
  -- Divisibility of T_series and T_rest by 2^(e (k + 2) + 1)
  have hT_ser_dvd : (2 : ℤ) ^ (e (k + 2) + 1) ∣ T_series := by
    have h1 := hval N
    have h2 : (2 : ℤ) ^ (e (k + 2) + 1) ∣ (2 : ℤ) ^ (e N) := pow_dvd_pow (2 : ℤ) hN_V
    exact dvd_mul_of_dvd_right (dvd_trans h2 h1) _
  have hT_rest_dvd : (2 : ℤ) ^ (e (k + 2) + 1) ∣ T_rest := by
    refine dvd_mul_of_dvd_right ?_ _
    refine Finset.dvd_sum ?_
    intro i _
    refine dvd_mul_of_dvd_right ?_ _
    refine Finset.dvd_sum ?_
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hge : e (k + 2) + 1 ≤ s_fam e k i + e j := by
      by_cases hi0 : i = 0
      · subst hi0
        have hts0 : tail_strict_fam k 0 = k + 3 := rfl
        have hs0 : s_fam e k 0 = 0 := rfl
        rw [hts0] at hj
        rw [hs0, zero_add]
        have hlt : e (k + 2) < e j := he (by omega)
        omega
      · have hts : tail_strict_fam k i = tail_fam k i := by
          unfold tail_strict_fam
          have hval0 : i.val ≠ 0 := fun hv => hi0 (Fin.ext hv)
          simp [hval0]
        rw [hts] at hj
        have h1 : e (k + 2) < s_fam e k i + e (tail_fam k i) := hadm.htail_gt_V i hi0
        have h2 : e (tail_fam k i) ≤ e j := he.monotone hj.1
        omega
    have hpow : (2 : ℤ) ^ (e (k + 2) + 1) ∣ (2 : ℤ) ^ (s_fam e k i + e j) :=
      pow_dvd_pow (2 : ℤ) hge
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  -- Exact valuation of T_lead (ODD leading coefficient ±1)
  have hT_lead_dvd : (2 : ℤ) ^ (e (k + 2)) ∣ T_lead := by
    dsimp only [T_lead]
    exact ⟨(q : ℤ) * ((-1 : ℤ) ^ (k + 2) * (3 : ℤ) ^ (E - e (k + 2))), by ring⟩
  have hT_lead_ndvd : ¬ ((2 : ℤ) ^ (e (k + 2) + 1) ∣ T_lead) := by
    have hrew : T_lead =
        (2 : ℤ) ^ (e (k + 2)) * ((q : ℤ) * ((-1 : ℤ) ^ (k + 2) * (3 : ℤ) ^ (E - e (k + 2)))) := by
      dsimp only [T_lead]; ring
    rw [hrew]
    refine not_two_pow_succ_dvd_odd_mul ?_
    intro h2
    have h2' : (2 : ℤ) ∣ (q : ℤ) * (3 : ℤ) ^ (E - e (k + 2)) := by
      have hsign_sq : (-1 : ℤ) ^ (k + 2) * (-1 : ℤ) ^ (k + 2) = 1 := by
        rw [← mul_pow]; norm_num
      have hmul := dvd_mul_of_dvd_right h2 ((-1 : ℤ) ^ (k + 2))
      have heq : (-1 : ℤ) ^ (k + 2) * ((q : ℤ) * ((-1 : ℤ) ^ (k + 2) * (3 : ℤ) ^ (E - e (k + 2)))) =
          (q : ℤ) * (3 : ℤ) ^ (E - e (k + 2)) := by
        linear_combination (q : ℤ) * (3 : ℤ) ^ (E - e (k + 2)) * hsign_sq
      rwa [heq] at hmul
    have hprime : Prime (2 : ℤ) := Int.prime_two
    rcases hprime.dvd_or_dvd h2' with hq2 | h32
    · exact not_two_dvd_of_odd_nat hq hq2
    · exact not_two_dvd_three_pow _ h32
  have hZ_rew : (3 : ℤ) ^ (E - D_fam e k) * N_fam e p q k = T_lead + (T_series + T_rest) := by
    rw [hZ_eq]; ring
  have hSR_dvd : (2 : ℤ) ^ (e (k + 2) + 1) ∣ T_series + T_rest := dvd_add hT_ser_dvd hT_rest_dvd
  have hdvd : (2 : ℤ) ^ (e (k + 2)) ∣ N_fam e p q k := by
    rw [← two_pow_dvd_of_mul_three_pow_iff (r := E - D_fam e k), hZ_rew]
    exact dvd_add hT_lead_dvd (dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_succ _)) hSR_dvd)
  have hndvd : ¬ ((2 : ℤ) ^ (e (k + 2) + 1) ∣ N_fam e p q k) := by
    intro h
    have h3 : (2 : ℤ) ^ (e (k + 2) + 1) ∣ T_lead + (T_series + T_rest) := by
      rw [← hZ_rew]; exact dvd_mul_of_dvd_right h _
    have hlead : (2 : ℤ) ^ (e (k + 2) + 1) ∣ (T_lead + (T_series + T_rest)) - (T_series + T_rest) :=
      dvd_sub h3 hSR_dvd
    rw [add_sub_cancel_right] at hlead
    exact hT_lead_ndvd hlead
  have hne0 : N_fam e p q k ≠ 0 := by
    intro h0; apply hndvd; rw [h0]; exact dvd_zero _
  have hlb : (2 : ℤ) ^ (e (k + 2)) ≤ |N_fam e p q k| := by
    have hpos : (0 : ℤ) < |N_fam e p q k| := abs_pos.mpr hne0
    have hdvd_abs : (2 : ℤ) ^ (e (k + 2)) ∣ |N_fam e p q k| := by rw [dvd_abs]; exact hdvd
    exact Int.le_of_dvd hpos hdvd_abs
  -- Archimedean upper bound via ℚ: |A_fam(2/3)| ≤ 42, |B_fam(2/3)| ≤ 126
  have hub : |N_fam e p q k| ≤ (42 * |p| + 126 * (q : ℤ)) * (3 : ℤ) ^ (D_fam e k) := by
    have hub_q : ((|N_fam e p q k| : ℤ) : ℚ) ≤
        (((42 * |p| + 126 * (q : ℤ)) * (3 : ℤ) ^ (D_fam e k) : ℤ) : ℚ) := by
      rw [Int.cast_abs, N_fam_cast_rat hadm p q, abs_mul]
      have h3pos : (0 : ℚ) ≤ (3 : ℚ) ^ (D_fam e k) := by positivity
      rw [abs_of_nonneg h3pos]
      have hL1_q : (∑ i : Fin 34, ((c_fam i).natAbs : ℚ)) = 42 := by
        exact_mod_cast c_fam_l1_norm
      have hA_bound : |A_fam e k (2 / 3)| ≤ 42 := by
        unfold A_fam
        calc |∑ i : Fin 34, (c_fam i : ℚ) * (2 / 3 : ℚ) ^ (s_fam e k i)|
            ≤ ∑ i : Fin 34, |(c_fam i : ℚ) * (2 / 3 : ℚ) ^ (s_fam e k i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 34, ((c_fam i).natAbs : ℚ) := by
              refine Finset.sum_le_sum ?_
              intro i _
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ (s_fam e k i))]
              have hpow_le : (2 / 3 : ℚ) ^ (s_fam e k i) ≤ 1 :=
                pow_le_one₀ (by norm_num) (by norm_num)
              have habs : |(c_fam i : ℚ)| = ((c_fam i).natAbs : ℚ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
              rw [habs]
              exact mul_le_of_le_one_right (Nat.cast_nonneg _) hpow_le
          _ = 42 := hL1_q
      have hB_bound : |B_fam e k (2 / 3)| ≤ 126 := by
        unfold B_fam
        calc |∑ i : Fin 34, (c_fam i : ℚ) *
                ∑ j ∈ Finset.range (cut_fam k i), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s_fam e k i + e j)|
            ≤ ∑ i : Fin 34, |(c_fam i : ℚ) *
                ∑ j ∈ Finset.range (cut_fam k i), (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s_fam e k i + e j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 34, ((c_fam i).natAbs : ℚ) * 3 := by
              refine Finset.sum_le_sum ?_
              intro i _
              rw [abs_mul]
              have habs : |(c_fam i : ℚ)| = ((c_fam i).natAbs : ℚ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
              rw [habs]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              calc |∑ j ∈ Finset.range (cut_fam k i),
                      (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s_fam e k i + e j)|
                  ≤ ∑ j ∈ Finset.range (cut_fam k i),
                      |(-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s_fam e k i + e j)| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j ∈ Finset.range (cut_fam k i), (2 / 3 : ℚ) ^ j := by
                    refine Finset.sum_le_sum ?_
                    intro j _
                    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                        abs_of_nonneg (by positivity)]
                    exact two_thirds_pow_anti (le_trans (strictMono_id_le he j) (Nat.le_add_left _ _))
                _ ≤ 3 := geom_two_thirds_sum_le_three (cut_fam k i)
          _ = 3 * ∑ i : Fin 34, ((c_fam i).natAbs : ℚ) := by rw [← Finset.sum_mul]; ring
          _ = 126 := by rw [hL1_q]; norm_num
      have hdiff_bound :
          |A_fam e k (2 / 3) * (p : ℚ) - (q : ℚ) * B_fam e k (2 / 3)| ≤
            42 * |(p : ℚ)| + 126 * (q : ℚ) := by
        calc |A_fam e k (2 / 3) * (p : ℚ) - (q : ℚ) * B_fam e k (2 / 3)|
            ≤ |A_fam e k (2 / 3) * (p : ℚ)| + |(q : ℚ) * B_fam e k (2 / 3)| := abs_sub _ _
          _ = |A_fam e k (2 / 3)| * |(p : ℚ)| + (q : ℚ) * |B_fam e k (2 / 3)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q)]
          _ ≤ 42 * |(p : ℚ)| + (q : ℚ) * 126 := by
              have h1 := mul_le_mul_of_nonneg_right hA_bound (abs_nonneg (p : ℚ))
              have h2 := mul_le_mul_of_nonneg_left hB_bound (Nat.cast_nonneg q)
              linarith
          _ = 42 * |(p : ℚ)| + 126 * (q : ℚ) := by ring
      have hmul := mul_le_mul_of_nonneg_left hdiff_bound h3pos
      have hrhs_cast :
          (((42 * |p| + 126 * (q : ℤ)) * (3 : ℤ) ^ (D_fam e k) : ℤ) : ℚ) =
            (3 : ℚ) ^ (D_fam e k) * (42 * |(p : ℚ)| + 126 * (q : ℚ)) := by
        rw [Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_abs,
            Int.cast_ofNat, Int.cast_ofNat, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
        ring
      rw [hrhs_cast]
      exact hmul
    exact_mod_cast hub_q
  exact ⟨hdvd, hndvd, hne0, hlb, hub⟩

/-- **Master 34-Term Height-3 Irrationality Theorem (`family_129_m34`)**:
If `StrictMono e` and for every `C : ℕ` there exists `k` such that `Family129Admissible e k` and
`C * 3 ^ (D_fam e k) < 2 ^ (e (k + 2))`, then NO rational `p / q` (`Odd q`) satisfies
`IsTwoAdicAltSeriesValue e p q`. -/
theorem family129_no_rational_value {e : ℕ → ℕ} (he : StrictMono e)
    (hgrow : ∀ C : ℕ, ∃ k, Family129Admissible e k ∧ C * 3 ^ (D_fam e k) < 2 ^ (e (k + 2))) :
    ∀ (p : ℤ) (q : ℕ), Odd q → ¬ IsTwoAdicAltSeriesValue e p q := by
  intro p q hq hval
  let C : ℕ := 42 * p.natAbs + 126 * q
  obtain ⟨k, hadm, hlt⟩ := hgrow C
  have ⟨_, _, _, hlb, hub⟩ := family129_exact_v2_nonzero he hq hadm hval
  have hCeq : (C : ℤ) = 42 * |p| + 126 * (q : ℤ) := by
    dsimp only [C]; push_cast; rw [Int.abs_eq_natAbs]
  have hle_int : (2 : ℤ) ^ (e (k + 2)) ≤ (C : ℤ) * (3 : ℤ) ^ (D_fam e k) := by
    rw [hCeq]; exact le_trans hlb hub
  have hlt_int : (C : ℤ) * (3 : ℤ) ^ (D_fam e k) < (2 : ℤ) ^ (e (k + 2)) := by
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
    rw [div_pow]; field_simp [h3ne]
  rw [h1g]
  field_simp [hden2, h3ne]
  rw [h3g]; ring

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
    · intro n hn; simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂; dsimp only at h; omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range] at hi
      refine ⟨a + i, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Ico]; omega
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
  | zero => simp [hx0, hT0]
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
    | zero => simp [hx0, hT0]; ring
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
    unfold alphaGap; push_cast
    have hp1 : (3 : ℚ) ^ g₁ = (3 : ℚ) ^ (g₁ - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel hg₁]
    have hp2 : (3 : ℚ) ^ g₂ = (3 : ℚ) ^ (g₂ - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel hg₂]
    field_simp [h1, h2]
    rw [hp1, hp2]; ring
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
        obtain ⟨a, ha⟩ := h3; obtain ⟨b, hb⟩ := h2; exact ⟨a - b, by omega⟩
      exact Odd.mul (Odd.pow (by decide : Odd 3)) hodd_diff
    · rw [hmin]; push_cast [Nat.cast_sub h32]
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
        obtain ⟨a, ha⟩ := h3; obtain ⟨b, hb⟩ := h2; exact ⟨a - b, by omega⟩
      exact Odd.mul (Odd.pow (by decide : Odd 3)) hodd_diff
    · rw [hmin]; push_cast [Nat.cast_sub h32]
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
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]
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
    rw [hε1, hrest0]; simp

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

/-- **Exact Bridge from `{g₁, g₂}` Gap-Word `ℤ_{(2)}`-Rational Orbits to `IsTwoAdicAltSeriesValue`**. -/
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
    have hx1 : 1 ≤ x 1 := by have := hx_mono (Nat.zero_lt_one); omega
    have hTblk := block_T_formula (a := x 0) (b := x 1) (g := g 0)
      (by rcases hg 0 with h | h <;> omega) (hstep 0) (x 1 - x 0) le_rfl
    rw [hx0, Nat.sub_zero, Nat.zero_add, hT0, zero_add] at hTblk
    have hgm : μ ≤ g 0 := by
      dsimp only [μ]; rcases hg 0 with h | h
      · rw [h]; exact min_le_left _ _
      · rw [h]; exact min_le_right _ _
    have hle : g 0 ≤ x 1 * g 0 := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [e]; simp only [zero_add]; omega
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
    rw [hN2]; omega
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
    · refine ⟨s0, u0, hs0, hu0, ?_⟩; rw [hg0, hg1]; exact heq0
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
          dsimp only [e]; rw [hk1, hpow]; ring
      rw [hreindex] at htel_m
      have hrat_eq :
          (a 0 : ℚ) - (q : ℚ) * alphaGap (g 0) -
            (q : ℚ) * (alphaGap (g 1) - alphaGap (g 0)) *
              (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
            (2 / 3 : ℚ) ^ (e N) * ((a (e N) : ℚ) - (q : ℚ) * alphaGap (g N)) := by
        dsimp only [e]; linear_combination (q : ℚ) * htel_m - horb_m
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
      dsimp only [P₀]; push_cast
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
  have hP₀_dvd : (2 : ℤ) ^ μ ∣ P₀ := by
    obtain ⟨R₀, hR₀⟩ := hR_exists 0
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero] at hR₀
    have hd1 : (2 : ℤ) ^ μ ∣ (3 : ℤ) ^ (e 0) * P₀ := by
      rw [hR₀]; exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) he0_ge) _
    exact two_pow_dvd_of_mul_three_pow_iff.mp hd1
  obtain ⟨P₁, hP₁⟩ := hP₀_dvd
  refine ⟨s_jump * P₁, q * u_gap, Odd.mul hq hu_gap, ?_⟩
  intro N
  obtain ⟨R_N, hR_N⟩ := hR_exists N
  obtain ⟨R_N1, hR_N1⟩ := hR_exists (N + 1)
  have hμ_le_N : μ ≤ e N := le_trans he0_ge (he_mono.monotone (Nat.zero_le N))
  have hμ_le_N1 : μ ≤ e (N + 1) := le_trans he0_ge (he_mono.monotone (Nat.zero_le (N + 1)))
  have hN_le_N1 : e N ≤ e (N + 1) := le_of_lt (he_mono (Nat.lt_succ_self N))
  have h2μ_ne : (2 : ℤ) ^ μ ≠ 0 := by positivity
  have hred_N :
      (3 : ℤ) ^ (e N) * P₁ -
        (q : ℤ) * s_jump * (u_gap : ℤ) *
          (∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j)) =
        (2 : ℤ) ^ (e N - μ) * R_N := by
    apply mul_left_cancel₀ h2μ_ne
    have hpow : (2 : ℤ) ^ μ * (2 : ℤ) ^ (e N - μ) = (2 : ℤ) ^ (e N) := by
      rw [← pow_add, Nat.add_sub_of_le hμ_le_N]
    rw [← mul_assoc, hpow, ← hR_N, hP₁]; ring
  have hred_N1 :
      (3 : ℤ) ^ (e (N + 1)) * P₁ -
        (q : ℤ) * s_jump * (u_gap : ℤ) *
          (∑ j ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e (N + 1) - e j)) =
        (2 : ℤ) ^ (e (N + 1) - μ) * R_N1 := by
    apply mul_left_cancel₀ h2μ_ne
    have hpow : (2 : ℤ) ^ μ * (2 : ℤ) ^ (e (N + 1) - μ) = (2 : ℤ) ^ (e (N + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hμ_le_N1]
    rw [← mul_assoc, hpow, ← hR_N1, hP₁]; ring
  have hR_N_dvd : (2 : ℤ) ^ μ ∣ R_N := by
    have hsum_step :
        ∑ j ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e (N + 1) - e j) =
          (3 : ℤ) ^ (e (N + 1) - e N) *
            (∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j)) +
          (-1 : ℤ) ^ N * (2 : ℤ) ^ (e N) * (3 : ℤ) ^ (e (N + 1) - e N) := by
      rw [Finset.sum_range_succ]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj; simp only [Finset.mem_range] at hj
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
    have hstep_le : e N ≤ e (N + 1) - μ := by have := he_step_ge N; omega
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
  have hs_sq : s_jump * s_jump = 1 := by rcases hs_jump with rfl | rfl <;> norm_num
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
  rw [hpow]; ring

/-- **34-Term Height-3 Gap-Word `ℤ_{(2)}`-Rational Orbit Exclusion**. -/
theorem family129_gap_word_no_rational_orbit
    {g₁ g₂ q : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂) (hq : Odd q)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hgrow : ∀ C : ℕ, ∃ k,
      Family129Admissible (fun j => T (x (j + 1))) k ∧
      C * 3 ^ (D_fam (fun j => T (x (j + 1))) k) < 2 ^ (T (x (k + 3))))
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    False := by
  have hT_mono : StrictMono T := strictMono_T_of_blocks hg₁ hg₂ hx0 hx_mono hg hstep
  have he_mono : StrictMono (fun j => T (x (j + 1))) :=
    fun i j hij => hT_mono (hx_mono (Nat.add_lt_add_right hij 1))
  obtain ⟨p', q', hq', hval⟩ :=
    two_gap_orbit_to_alt_series hg₁ hg₂ hgne hq hT0 hx0 hx_mono hg halt hstep hε01 hε_iff a horb
  exact family129_no_rational_value he_mono hgrow p' q' hq' hval

/-- **34-Term Height-3 Gap-Word Positive `3/2`-Orbit Exclusion** (`q = 1`). -/
theorem family129_gap_word_no_positive_orbit
    {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hgrow : ∀ C : ℕ, ∃ k,
      Family129Admissible (fun j => T (x (j + 1))) k ∧
      C * 3 ^ (D_fam (fun j => T (x (j + 1))) k) < 2 ^ (T (x (k + 3))))
    (y : ℕ → ℕ)
    (horb : ∀ t : ℕ, 2 * y (t + 1) = 3 * y t + ε t) :
    False := by
  refine family129_gap_word_no_rational_orbit hg₁ hg₂ hgne odd_one
    hT0 hx0 hx_mono hg halt hstep hε01 hε_iff hgrow (fun t => (y t : ℤ)) ?_
  intro t; have := horb t; omega

/-- **34-Term Height-3 `{K, K + 1}` Gap-Word `ℤ_{(2)}`-Rational Orbit Exclusion** (`K ≥ 1`). -/
theorem family129_KK1_no_rational_orbit
    {K q : ℕ} (hK : 1 ≤ K) (hq : Odd q)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = K ∨ g k = K + 1)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hgrow : ∀ C : ℕ, ∃ k,
      Family129Admissible (fun j => T (x (j + 1))) k ∧
      C * 3 ^ (D_fam (fun j => T (x (j + 1))) k) < 2 ^ (T (x (k + 3))))
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    False :=
  family129_gap_word_no_rational_orbit hK (by omega) (by omega) hq
    hT0 hx0 hx_mono hg halt hstep hε01 hε_iff hgrow a horb

/-- **34-Term Height-3 `{K, K + 1}` Gap-Word Positive `3/2`-Orbit Exclusion** (`K ≥ 1`, `q = 1`). -/
theorem family129_KK1_no_positive_orbit
    {K : ℕ} (hK : 1 ≤ K)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = K ∨ g k = K + 1)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hgrow : ∀ C : ℕ, ∃ k,
      Family129Admissible (fun j => T (x (j + 1))) k ∧
      C * 3 ^ (D_fam (fun j => T (x (j + 1))) k) < 2 ^ (T (x (k + 3))))
    (y : ℕ → ℕ)
    (horb : ∀ t : ℕ, 2 * y (t + 1) = 3 * y t + ε t) :
    False :=
  family129_gap_word_no_positive_orbit hK (by omega) (by omega)
    hT0 hx0 hx_mono hg halt hstep hε01 hε_iff hgrow y horb

/-! ## Section 3: Explicit Zero-Log `geom 1.30` Exclusion (`1.299 ≤ e_{j+1}/e_j ≤ 1.301`) -/

/-- Local 7-step `1.30`-geometric window around switch index `k`:
`e(k-5) ≤ e(k-4) / 1.299`, `1 ≤ e(k-4)`, and `1.299 ≤ e(j+1) / e(j) ≤ 1.301` for `j ∈ [k-4, k+1]`. -/
structure LocalGeom130Window (e : ℕ → ℕ) (k : ℕ) : Prop where
  hk : 5 ≤ k
  hem4_pos : 1 ≤ e (k - 4)
  hr_m5 : 1299 * e (k - 5) ≤ 1000 * e (k - 4)
  hr_m4_lo : 1299 * e (k - 4) ≤ 1000 * e (k - 3)
  hr_m4_hi : 1000 * e (k - 3) ≤ 1301 * e (k - 4)
  hr_m3_lo : 1299 * e (k - 3) ≤ 1000 * e (k - 2)
  hr_m3_hi : 1000 * e (k - 2) ≤ 1301 * e (k - 3)
  hr_m2_lo : 1299 * e (k - 2) ≤ 1000 * e (k - 1)
  hr_m2_hi : 1000 * e (k - 1) ≤ 1301 * e (k - 2)
  hr_m1_lo : 1299 * e (k - 1) ≤ 1000 * e k
  hr_m1_hi : 1000 * e k ≤ 1301 * e (k - 1)
  hr_0_lo : 1299 * e k ≤ 1000 * e (k + 1)
  hr_0_hi : 1000 * e (k + 1) ≤ 1301 * e k
  hr_p1_lo : 1299 * e (k + 1) ≤ 1000 * e (k + 2)
  hr_p1_hi : 1000 * e (k + 2) ≤ 1301 * e (k + 1)

/-- Any local `[1.299, 1.301]` geometric window automatically satisfies ALL 34 shift-positivity,
clearing-degree, and strict-tail-minimum conditions of `Family129Admissible e k`. -/
theorem local_geom130_admissible {e : ℕ → ℕ} (he : StrictMono e) {k : ℕ}
    (hw : LocalGeom130Window e k) : Family129Admissible e k := by
  have hk := hw.hk
  have hem4_pos : (1 : ℤ) ≤ (e (k - 4) : ℤ) := by exact_mod_cast hw.hem4_pos
  have hr_m5 : (1299 : ℤ) * (e (k - 5) : ℤ) ≤ 1000 * (e (k - 4) : ℤ) := by exact_mod_cast hw.hr_m5
  have hr_m4_lo : (1299 : ℤ) * (e (k - 4) : ℤ) ≤ 1000 * (e (k - 3) : ℤ) := by exact_mod_cast hw.hr_m4_lo
  have hr_m4_hi : (1000 : ℤ) * (e (k - 3) : ℤ) ≤ 1301 * (e (k - 4) : ℤ) := by exact_mod_cast hw.hr_m4_hi
  have hr_m3_lo : (1299 : ℤ) * (e (k - 3) : ℤ) ≤ 1000 * (e (k - 2) : ℤ) := by exact_mod_cast hw.hr_m3_lo
  have hr_m3_hi : (1000 : ℤ) * (e (k - 2) : ℤ) ≤ 1301 * (e (k - 3) : ℤ) := by exact_mod_cast hw.hr_m3_hi
  have hr_m2_lo : (1299 : ℤ) * (e (k - 2) : ℤ) ≤ 1000 * (e (k - 1) : ℤ) := by exact_mod_cast hw.hr_m2_lo
  have hr_m2_hi : (1000 : ℤ) * (e (k - 1) : ℤ) ≤ 1301 * (e (k - 2) : ℤ) := by exact_mod_cast hw.hr_m2_hi
  have hr_m1_lo : (1299 : ℤ) * (e (k - 1) : ℤ) ≤ 1000 * (e k : ℤ) := by exact_mod_cast hw.hr_m1_lo
  have hr_m1_hi : (1000 : ℤ) * (e k : ℤ) ≤ 1301 * (e (k - 1) : ℤ) := by exact_mod_cast hw.hr_m1_hi
  have hr_0_lo : (1299 : ℤ) * (e k : ℤ) ≤ 1000 * (e (k + 1) : ℤ) := by exact_mod_cast hw.hr_0_lo
  have hr_0_hi : (1000 : ℤ) * (e (k + 1) : ℤ) ≤ 1301 * (e k : ℤ) := by exact_mod_cast hw.hr_0_hi
  have hr_p1_lo : (1299 : ℤ) * (e (k + 1) : ℤ) ≤ 1000 * (e (k + 2) : ℤ) := by exact_mod_cast hw.hr_p1_lo
  have hr_p1_hi : (1000 : ℤ) * (e (k + 2) : ℤ) ≤ 1301 * (e (k + 1) : ℤ) := by exact_mod_cast hw.hr_p1_hi
  have hD_cast : (D_fam e k : ℤ) = (e (k + 1) : ℤ) + (e (k - 4) : ℤ) - (e (k - 2) : ℤ) := by
    unfold D_fam
    have hle : e (k - 2) ≤ e (k + 1) + e (k - 4) := by
      have : e (k - 2) ≤ e (k + 1) := he.monotone (by omega)
      omega
    omega
  have hs_nn : ∀ i : Fin 34, 0 ≤ s_fam_Z e k i := by
    intro i; fin_cases i <;> (dsimp [s_fam_Z]; linarith)
  have hs_cast : ∀ i : Fin 34, (s_fam e k i : ℤ) = s_fam_Z e k i :=
    fun i => Int.toNat_of_nonneg (hs_nn i)
  have hs_le : ∀ i : Fin 34, s_fam e k i ≤ D_fam e k := by
    intro i
    suffices h : s_fam_Z e k i ≤ (e (k + 1) : ℤ) + (e (k - 4) : ℤ) - (e (k - 2) : ℤ) by
      have := hs_cast i; omega
    fin_cases i <;> (dsimp [s_fam_Z]; linarith)
  have hcut_le : ∀ i : Fin 34, ∀ j < cut_fam k i, s_fam e k i + e j ≤ D_fam e k := by
    intro i j hj
    have hjm : e j ≤ e (cut_fam k i - 1) := he.monotone (by omega)
    suffices h : s_fam_Z e k i + (e (cut_fam k i - 1) : ℤ) ≤
        (e (k + 1) : ℤ) + (e (k - 4) : ℤ) - (e (k - 2) : ℤ) by
      have := hs_cast i; omega
    fin_cases i
    all_goals
      dsimp [cut_fam, s_fam_Z]
      first
      | (rw [show k - 1 - 1 = k - 2 by omega]; linarith)
      | (rw [show k - 2 - 1 = k - 3 by omega]; linarith)
      | (rw [show k - 3 - 1 = k - 4 by omega]; linarith)
      | (rw [show k - 4 - 1 = k - 5 by omega]; linarith)
      | linarith
  have htail_gt : ∀ i : Fin 34, i ≠ 0 → e (k + 2) < s_fam e k i + e (tail_fam k i) := by
    intro i hi0
    suffices h : (e (k + 2) : ℤ) < s_fam_Z e k i + (e (tail_fam k i) : ℤ) by
      have := hs_cast i; omega
    fin_cases i
    · exact absurd rfl hi0
    all_goals
      dsimp [tail_fam, s_fam_Z]
      linarith
  exact ⟨by omega, hs_nn, hs_le, hcut_le, htail_gt⟩

/-- **Zero-Log Local `geom 1.30` Growth Lemma (using `3 ^ 17 < 2 ^ 27`)**:
Any `LocalGeom130Window e k` with `4 * (C ^ 17 + 1) ≤ e (k - 4)` satisfies
`C * 3 ^ (D_fam e k) < 2 ^ (e (k + 2))`. -/
theorem local_geom130_zero_log_growth {e : ℕ → ℕ} {k C : ℕ}
    (hw : LocalGeom130Window e k) (hsize : 4 * (C ^ 17 + 1) ≤ e (k - 4)) :
    C * 3 ^ (D_fam e k) < 2 ^ (e (k + 2)) := by
  have hk := hw.hk
  have hr_m4_lo : (1299 : ℤ) * (e (k - 4) : ℤ) ≤ 1000 * (e (k - 3) : ℤ) := by exact_mod_cast hw.hr_m4_lo
  have hr_m4_hi : (1000 : ℤ) * (e (k - 3) : ℤ) ≤ 1301 * (e (k - 4) : ℤ) := by exact_mod_cast hw.hr_m4_hi
  have hr_m3_lo : (1299 : ℤ) * (e (k - 3) : ℤ) ≤ 1000 * (e (k - 2) : ℤ) := by exact_mod_cast hw.hr_m3_lo
  have hr_m3_hi : (1000 : ℤ) * (e (k - 2) : ℤ) ≤ 1301 * (e (k - 3) : ℤ) := by exact_mod_cast hw.hr_m3_hi
  have hr_m2_lo : (1299 : ℤ) * (e (k - 2) : ℤ) ≤ 1000 * (e (k - 1) : ℤ) := by exact_mod_cast hw.hr_m2_lo
  have hr_m2_hi : (1000 : ℤ) * (e (k - 1) : ℤ) ≤ 1301 * (e (k - 2) : ℤ) := by exact_mod_cast hw.hr_m2_hi
  have hr_m1_lo : (1299 : ℤ) * (e (k - 1) : ℤ) ≤ 1000 * (e k : ℤ) := by exact_mod_cast hw.hr_m1_lo
  have hr_m1_hi : (1000 : ℤ) * (e k : ℤ) ≤ 1301 * (e (k - 1) : ℤ) := by exact_mod_cast hw.hr_m1_hi
  have hr_0_lo : (1299 : ℤ) * (e k : ℤ) ≤ 1000 * (e (k + 1) : ℤ) := by exact_mod_cast hw.hr_0_lo
  have hr_0_hi : (1000 : ℤ) * (e (k + 1) : ℤ) ≤ 1301 * (e k : ℤ) := by exact_mod_cast hw.hr_0_hi
  have hr_p1_lo : (1299 : ℤ) * (e (k + 1) : ℤ) ≤ 1000 * (e (k + 2) : ℤ) := by exact_mod_cast hw.hr_p1_lo
  have hD_cast : (D_fam e k : ℤ) = (e (k + 1) : ℤ) + (e (k - 4) : ℤ) - (e (k - 2) : ℤ) := by
    unfold D_fam
    have hle : (e (k - 2) : ℤ) ≤ (e (k + 1) : ℤ) + (e (k - 4) : ℤ) := by linarith
    omega
  -- Key linear inequality: 4 * (17 * e(k+2) - 27 * D_k) ≥ e(k-4)
  have hlin_Z : (e (k - 4) : ℤ) ≤ 4 * (17 * (e (k + 2) : ℤ) - 27 * (D_fam e k : ℤ)) := by
    rw [hD_cast]; linarith
  have hlin : 27 * D_fam e k + (C ^ 17 + 1) ≤ 17 * e (k + 2) := by
    have : (e (k - 4) : ℤ) ≥ 4 * ((C ^ 17 + 1 : ℕ) : ℤ) := by exact_mod_cast hsize
    omega
  have h317 : 3 ^ 17 ≤ 2 ^ 27 := by norm_num
  have hC_lt : C ^ 17 < 2 ^ (C ^ 17 + 1) := by
    have h1 : C ^ 17 < 2 ^ (C ^ 17) := Nat.lt_two_pow_self
    have h2 : 2 ^ (C ^ 17) ≤ 2 ^ (C ^ 17 + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    omega
  have hpow17 : (C * 3 ^ (D_fam e k)) ^ 17 < (2 ^ (e (k + 2))) ^ 17 := by
    calc (C * 3 ^ (D_fam e k)) ^ 17
        = C ^ 17 * (3 ^ 17) ^ (D_fam e k) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (D_fam e k) 17]
      _ ≤ C ^ 17 * (2 ^ 27) ^ (D_fam e k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h317 _)
      _ = C ^ 17 * 2 ^ (27 * D_fam e k) := by rw [← pow_mul]
      _ < 2 ^ (C ^ 17 + 1) * 2 ^ (27 * D_fam e k) :=
          Nat.mul_lt_mul_of_pos_right hC_lt (by positivity)
      _ = 2 ^ (27 * D_fam e k + (C ^ 17 + 1)) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (17 * e (k + 2)) := Nat.pow_le_pow_right (by omega) hlin
      _ = (2 ^ (e (k + 2))) ^ 17 := by rw [← pow_mul, mul_comm]
  by_contra hge
  push Not at hge
  have hge17 : (2 ^ (e (k + 2))) ^ 17 ≤ (C * 3 ^ (D_fam e k)) ^ 17 := Nat.pow_le_pow_left hge 17
  omega

/-- **Unconditional `geom 1.30` Irrationality Theorem (Zero Logs, Zero Subspace Theorem)**:
For ANY `StrictMono e` with eventual local ratio `1299 * e j ≤ 1000 * e (j + 1) ≤ 1301 * e j`
for all `j ≥ J₀`, NO rational `p / q` (`Odd q`) satisfies `IsTwoAdicAltSeriesValue e p q`. -/
theorem geom_130_no_rational_value {e : ℕ → ℕ} (he : StrictMono e)
    (hratio : ∃ J₀, ∀ j ≥ J₀, 1299 * e j ≤ 1000 * e (j + 1) ∧ 1000 * e (j + 1) ≤ 1301 * e j) :
    ∀ (p : ℤ) (q : ℕ), Odd q → ¬ IsTwoAdicAltSeriesValue e p q := by
  obtain ⟨J₀, hratio⟩ := hratio
  refine family129_no_rational_value he ?_
  intro C
  let k : ℕ := max (J₀ + 5) (4 * (C ^ 17 + 1) + 5)
  have hk5 : 5 ≤ k := by dsimp only [k]; omega
  have hem4_ge : 4 * (C ^ 17 + 1) ≤ e (k - 4) := by
    have := strictMono_id_le he (k - 4)
    dsimp only [k] at this ⊢; omega
  have hw : LocalGeom130Window e k :=
    { hk := hk5
      hem4_pos := by omega
      hr_m5 := by
        have := (hratio (k - 5) (by dsimp only [k]; omega)).1
        rw [show k - 5 + 1 = k - 4 by omega] at this; exact this
      hr_m4_lo := by
        have := (hratio (k - 4) (by dsimp only [k]; omega)).1
        rw [show k - 4 + 1 = k - 3 by omega] at this; exact this
      hr_m4_hi := by
        have := (hratio (k - 4) (by dsimp only [k]; omega)).2
        rw [show k - 4 + 1 = k - 3 by omega] at this; exact this
      hr_m3_lo := by
        have := (hratio (k - 3) (by dsimp only [k]; omega)).1
        rw [show k - 3 + 1 = k - 2 by omega] at this; exact this
      hr_m3_hi := by
        have := (hratio (k - 3) (by dsimp only [k]; omega)).2
        rw [show k - 3 + 1 = k - 2 by omega] at this; exact this
      hr_m2_lo := by
        have := (hratio (k - 2) (by dsimp only [k]; omega)).1
        rw [show k - 2 + 1 = k - 1 by omega] at this; exact this
      hr_m2_hi := by
        have := (hratio (k - 2) (by dsimp only [k]; omega)).2
        rw [show k - 2 + 1 = k - 1 by omega] at this; exact this
      hr_m1_lo := by
        have := (hratio (k - 1) (by dsimp only [k]; omega)).1
        rw [show k - 1 + 1 = k by omega] at this; exact this
      hr_m1_hi := by
        have := (hratio (k - 1) (by dsimp only [k]; omega)).2
        rw [show k - 1 + 1 = k by omega] at this; exact this
      hr_0_lo := (hratio k (by dsimp only [k]; omega)).1
      hr_0_hi := (hratio k (by dsimp only [k]; omega)).2
      hr_p1_lo := (hratio (k + 1) (by dsimp only [k]; omega)).1
      hr_p1_hi := (hratio (k + 1) (by dsimp only [k]; omega)).2 }
  exact ⟨k, local_geom130_admissible he hw, local_geom130_zero_log_growth hw hem4_ge⟩

/-- Canonical concrete integer `geom 1.30` sequence (`e 0 = 1000`, `e (j + 1) = ⌊1.30 * e j⌋`)
witnessing non-vacuity of `LocalGeom130Window` and `geom_130_no_rational_value`. -/
def geom130_canonical_seq : ℕ → ℕ
  | 0 => 1000
  | j + 1 => (1300 * geom130_canonical_seq j) / 1000

/-- Non-vacuity witness: `geom130_canonical_seq` is strictly increasing, satisfies the `[1.299, 1.301]`
ratio window at every index `j`, and has NO rational 2-adic alternating-series value. -/
theorem geom130_canonical_no_rational_value :
    StrictMono geom130_canonical_seq ∧
    (∀ j, 1299 * geom130_canonical_seq j ≤ 1000 * geom130_canonical_seq (j + 1) ∧
      1000 * geom130_canonical_seq (j + 1) ≤ 1301 * geom130_canonical_seq j) ∧
    (∀ (p : ℤ) (q : ℕ), Odd q → ¬ IsTwoAdicAltSeriesValue geom130_canonical_seq p q) := by
  have hge : ∀ j, 1000 ≤ geom130_canonical_seq j := by
    intro j
    induction j with
    | zero => simp [geom130_canonical_seq]
    | succ r ih =>
      simp only [geom130_canonical_seq]
      omega
  have hratio : ∀ j, 1299 * geom130_canonical_seq j ≤ 1000 * geom130_canonical_seq (j + 1) ∧
      1000 * geom130_canonical_seq (j + 1) ≤ 1301 * geom130_canonical_seq j := by
    intro j
    have hj := hge j
    simp only [geom130_canonical_seq]
    omega
  have hmono : StrictMono geom130_canonical_seq :=
    strictMono_nat_of_lt_succ (fun j => by have := (hratio j).1; have := hge j; omega)
  exact ⟨hmono, hratio, geom_130_no_rational_value hmono ⟨0, fun j _ => hratio j⟩⟩

/-- **Unconditional `geom 1.30` Gap-Word `ℤ_{(2)}`-Rational Orbit Exclusion**. -/
theorem geom_130_no_rational_orbit
    {g₁ g₂ q : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂) (hq : Odd q)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hratio : ∃ J₀, ∀ j ≥ J₀, 1299 * T (x (j + 1)) ≤ 1000 * T (x (j + 2)) ∧
      1000 * T (x (j + 2)) ≤ 1301 * T (x (j + 1)))
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    False := by
  have hT_mono : StrictMono T := strictMono_T_of_blocks hg₁ hg₂ hx0 hx_mono hg hstep
  have he_mono : StrictMono (fun j => T (x (j + 1))) :=
    fun i j hij => hT_mono (hx_mono (Nat.add_lt_add_right hij 1))
  obtain ⟨p', q', hq', hval⟩ :=
    two_gap_orbit_to_alt_series hg₁ hg₂ hgne hq hT0 hx0 hx_mono hg halt hstep hε01 hε_iff a horb
  exact geom_130_no_rational_value he_mono hratio p' q' hq' hval

/-- **Unconditional `geom 1.30` Gap-Word Positive `3/2`-Orbit Exclusion** (`q = 1`). -/
theorem geom_130_no_positive_orbit
    {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hratio : ∃ J₀, ∀ j ≥ J₀, 1299 * T (x (j + 1)) ≤ 1000 * T (x (j + 2)) ∧
      1000 * T (x (j + 2)) ≤ 1301 * T (x (j + 1)))
    (y : ℕ → ℕ)
    (horb : ∀ t : ℕ, 2 * y (t + 1) = 3 * y t + ε t) :
    False := by
  refine geom_130_no_rational_orbit hg₁ hg₂ hgne odd_one
    hT0 hx0 hx_mono hg halt hstep hε01 hε_iff hratio (fun t => (y t : ℤ)) ?_
  intro t; have := horb t; omega

/-! ## Section 4: Brand-New Full-Entropy (`h = log 2`) Excluded Staircase Class `Ω_{staircase, 34}` -/

/-- Super-sparse staircase start scales `S_m = 10000 * 10000 ^ m`. -/
def stair34Start (m : ℕ) : ℕ := 10000 * 10000 ^ m

/-- Staircase reserved block upper endpoints `E_m = 120000 * 10000 ^ m`. -/
def stair34End (m : ℕ) : ℕ := 120000 * 10000 ^ m

private lemma lt_stair34Start (m : ℕ) : m < stair34Start m := by
  unfold stair34Start
  induction m with
  | zero => norm_num
  | succ r ih =>
    have hpow : 10000 ^ (r + 1) = 10000 * 10000 ^ r := by ring
    omega

/-- An index `n` is reserved for a local 7-step `1.30`-staircase if it lies in `[stair34Start m, stair34End m)`. -/
def isStair34Blocked (n : ℕ) : Prop :=
  ∃ m : ℕ, stair34Start m ≤ n ∧ n < stair34End m

instance decidableIsStair34Blocked (n : ℕ) : Decidable (isStair34Blocked n) :=
  decidable_of_iff (∃ m ∈ Finset.range n, stair34Start m ≤ n ∧ n < stair34End m) <| by
    constructor
    · rintro ⟨m, _, h1, h2⟩; exact ⟨m, h1, h2⟩
    · rintro ⟨m, h1, h2⟩
      exact ⟨m, Finset.mem_range.mpr (lt_of_lt_of_le (lt_stair34Start m) h1), h1, h2⟩

/-- Free (unconstrained 50/50) indices below `N` in `Ω_{staircase, 34}`. -/
def stair34FreeIndices (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => ¬ isStair34Blocked n)

/-- Reserved staircase indices below `N` in `Ω_{staircase, 34}`. -/
def stair34BlockedIndices (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter isStair34Blocked

private lemma not_isStair34Blocked_of_lt_start0 {n : ℕ} (hn : n < stair34Start 0) :
    ¬ isStair34Blocked n := by
  rintro ⟨m, h1, _⟩
  have hge : stair34Start 0 ≤ stair34Start m := by
    unfold stair34Start
    exact Nat.mul_le_mul_left 10000 (Nat.one_le_pow m 10000 (by norm_num))
  omega

private lemma not_isStair34Blocked_between {m n : ℕ}
    (hlo : stair34End m ≤ n) (hhi : n < stair34Start (m + 1)) : ¬ isStair34Blocked n := by
  rintro ⟨j, hj1, hj2⟩
  rcases le_or_gt j m with hjm | hjm
  · have hpow : stair34End j ≤ stair34End m := by
      unfold stair34End
      exact Nat.mul_le_mul_left 120000 (Nat.pow_le_pow_right (by norm_num) hjm)
    omega
  · have hpow : stair34Start (m + 1) ≤ stair34Start j := by
      unfold stair34Start
      exact Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_right (by norm_num) hjm)
    omega

private lemma stair34BlockedIndices_card_split {a b : ℕ} :
    (stair34BlockedIndices b).card ≤ (stair34BlockedIndices a).card + (b - a) := by
  have hsub : stair34BlockedIndices b ⊆ stair34BlockedIndices a ∪ Finset.Ico a b := by
    intro m hm
    simp only [stair34BlockedIndices, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Finset.mem_union, stair34BlockedIndices, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ico]
    by_cases hma : m < a
    · exact Or.inl ⟨hma, hm.2⟩
    · exact Or.inr ⟨Nat.le_of_not_lt hma, hm.1⟩
  calc (stair34BlockedIndices b).card
      ≤ (stair34BlockedIndices a ∪ Finset.Ico a b).card := Finset.card_le_card hsub
    _ ≤ (stair34BlockedIndices a).card + (Finset.Ico a b).card := Finset.card_union_le _ _
    _ = (stair34BlockedIndices a).card + (b - a) := by rw [Nat.card_Ico]

private lemma stair34BlockedIndices_eq_of_gap {a b : ℕ} (hab : a ≤ b)
    (hgap : ∀ n, a ≤ n → n < b → ¬ isStair34Blocked n) :
    stair34BlockedIndices b = stair34BlockedIndices a := by
  ext n
  simp only [stair34BlockedIndices, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hnb, hbl⟩
    refine ⟨?_, hbl⟩
    by_contra hna
    exact hgap n (Nat.le_of_not_lt hna) hnb hbl
  · rintro ⟨hna, hbl⟩
    exact ⟨lt_of_lt_of_le hna hab, hbl⟩

/-- At every scale `stair34Start m`, at most `1/500` of indices are blocked (upper free density `≥ 499/500`). -/
theorem stair34BlockedIndices_scale_bound (m : ℕ) :
    500 * (stair34BlockedIndices (stair34Start m)).card ≤ stair34Start m := by
  induction m with
  | zero =>
    have hempty : stair34BlockedIndices (stair34Start 0) = ∅ := by
      ext n
      simp only [stair34BlockedIndices, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
        iff_false, not_and]
      intro hn
      exact not_isStair34Blocked_of_lt_start0 hn
    simp [hempty]
  | succ m ih =>
    have hle : stair34End m ≤ stair34Start (m + 1) := by
      unfold stair34End stair34Start
      have hpow : 10000 ^ (m + 1) = 10000 * 10000 ^ m := by ring
      omega
    have heq : stair34BlockedIndices (stair34Start (m + 1)) = stair34BlockedIndices (stair34End m) :=
      stair34BlockedIndices_eq_of_gap hle (fun n h1 h2 => not_isStair34Blocked_between h1 h2)
    have hsplit : (stair34BlockedIndices (stair34End m)).card ≤
        (stair34BlockedIndices (stair34Start m)).card + (stair34End m - stair34Start m) :=
      stair34BlockedIndices_card_split
    have hS1 : stair34Start (m + 1) = 10000 * stair34Start m := by unfold stair34Start; ring
    have hdiff : stair34End m - stair34Start m = 11 * stair34Start m := by
      unfold stair34End stair34Start; omega
    rw [heq]; omega

/-- At every horizon `N`, at most `12/13` of the indices below `N` are blocked. -/
theorem stair34BlockedIndices_card_bound (N : ℕ) :
    13 * (stair34BlockedIndices N).card ≤ 12 * N := by
  suffices ∀ m M, M ≤ stair34Start m → 13 * (stair34BlockedIndices M).card ≤ 12 * M by
    exact this N N (le_of_lt (lt_stair34Start N))
  intro m
  induction m with
  | zero =>
    intro M hM
    have hempty : stair34BlockedIndices M = ∅ := by
      ext n
      simp only [stair34BlockedIndices, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
        iff_false, not_and]
      intro hn
      exact not_isStair34Blocked_of_lt_start0 (lt_of_lt_of_le hn hM)
    simp [hempty]
  | succ m ih =>
    intro M hM
    by_cases hle : M ≤ stair34Start m
    · exact ih M hle
    · push Not at hle
      have hsc := stair34BlockedIndices_scale_bound m
      have hE0 : stair34End m = 12 * stair34Start m := by unfold stair34End stair34Start; omega
      by_cases hmid : M ≤ stair34End m
      · have hsplit := stair34BlockedIndices_card_split (a := stair34Start m) (b := M)
        omega
      · push Not at hmid
        have hgap : ∀ n, stair34End m ≤ n → n < M → ¬ isStair34Blocked n := by
          intro n h1 h2
          exact not_isStair34Blocked_between h1 (lt_of_lt_of_le h2 hM)
        have heq := stair34BlockedIndices_eq_of_gap (le_of_lt hmid) hgap
        have hsplit := stair34BlockedIndices_card_split (a := stair34Start m) (b := stair34End m)
        rw [heq]; omega

/-- At every horizon `N`, at least `1/13` of the indices below `N` are free (`N ≤ 13 * freeCount`). -/
theorem stair34FreeIndices_card_ge (N : ℕ) : N ≤ 13 * (stair34FreeIndices N).card := by
  have hsum : (stair34BlockedIndices N).card + (stair34FreeIndices N).card = N := by
    unfold stair34BlockedIndices stair34FreeIndices
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hbl := stair34BlockedIndices_card_bound N
  omega

/-- Along the scale sequence `N = stair34Start m`, at least `499/500` of indices are free. -/
theorem stair34FreeIndices_card_at_scale (m : ℕ) :
    499 * stair34Start m ≤ 500 * (stair34FreeIndices (stair34Start m)).card := by
  have hsum : (stair34BlockedIndices (stair34Start m)).card + (stair34FreeIndices (stair34Start m)).card =
      stair34Start m := by
    unfold stair34BlockedIndices stair34FreeIndices
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hbl := stair34BlockedIndices_scale_bound m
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

/-- Local 7-step `1.30`-staircase run lengths `(d₁, ..., d₇)` determined purely by `K` and
`T₀ = gapPos g (stair34Start m + 1)`. -/
def stair34D1 (K T₀ : ℕ) : ℕ := (300 * T₀) / (1000 * K)
def stair34T1 (K T₀ : ℕ) : ℕ := T₀ + K * stair34D1 K T₀
def stair34D2 (K T₀ : ℕ) : ℕ := (300 * stair34T1 K T₀) / (1000 * (K + 1))
def stair34T2 (K T₀ : ℕ) : ℕ := stair34T1 K T₀ + (K + 1) * stair34D2 K T₀
def stair34D3 (K T₀ : ℕ) : ℕ := (300 * stair34T2 K T₀) / (1000 * K)
def stair34T3 (K T₀ : ℕ) : ℕ := stair34T2 K T₀ + K * stair34D3 K T₀
def stair34D4 (K T₀ : ℕ) : ℕ := (300 * stair34T3 K T₀) / (1000 * (K + 1))
def stair34T4 (K T₀ : ℕ) : ℕ := stair34T3 K T₀ + (K + 1) * stair34D4 K T₀
def stair34D5 (K T₀ : ℕ) : ℕ := (300 * stair34T4 K T₀) / (1000 * K)
def stair34T5 (K T₀ : ℕ) : ℕ := stair34T4 K T₀ + K * stair34D5 K T₀
def stair34D6 (K T₀ : ℕ) : ℕ := (300 * stair34T5 K T₀) / (1000 * (K + 1))
def stair34T6 (K T₀ : ℕ) : ℕ := stair34T5 K T₀ + (K + 1) * stair34D6 K T₀
def stair34D7 (K T₀ : ℕ) : ℕ := (300 * stair34T6 K T₀) / (1000 * K)
def stair34T7 (K T₀ : ℕ) : ℕ := stair34T6 K T₀ + K * stair34D7 K T₀

/-- **Full-Entropy Excluded Staircase Class `Ω_{staircase, 34}(K)`**:
Every gap lies in `{K, K + 1}`, and inside every reserved window `[stair34Start m, stair34End m)`
the word performs a 7-step local `1.30`-staircase (`g S = K + 1`, then 7 alternating runs of
ratio `∈ [1.299, 1.300]`, terminated by `g n₇ = K + 1`). Outside `[stair34Start m, stair34End m)`,
`g` is 100% unconstrained 50/50. -/
def InOmegaStaircase34 (K : ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ n, g n = K ∨ g n = K + 1) ∧
  (∀ m : ℕ,
    let S := stair34Start m
    let n₀ := S + 1
    let T₀ := gapPos g n₀
    let n₁ := n₀ + stair34D1 K T₀
    let n₂ := n₁ + stair34D2 K T₀
    let n₃ := n₂ + stair34D3 K T₀
    let n₄ := n₃ + stair34D4 K T₀
    let n₅ := n₄ + stair34D5 K T₀
    let n₆ := n₅ + stair34D6 K T₀
    let n₇ := n₆ + stair34D7 K T₀
    g S = K + 1 ∧
    (∀ n, n₀ ≤ n → n < n₁ → g n = K) ∧
    (∀ n, n₁ ≤ n → n < n₂ → g n = K + 1) ∧
    (∀ n, n₂ ≤ n → n < n₃ → g n = K) ∧
    (∀ n, n₃ ≤ n → n < n₄ → g n = K + 1) ∧
    (∀ n, n₄ ≤ n → n < n₅ → g n = K) ∧
    (∀ n, n₅ ≤ n → n < n₆ → g n = K + 1) ∧
    (∀ n, n₆ ≤ n → n < n₇ → g n = K) ∧
    g n₇ = K + 1)

private lemma step_130_bounds {step T : ℕ} (hstep : 1 ≤ step) (hbig : 1000 * step ≤ T) :
    let d := (300 * T) / (1000 * step)
    let T' := T + step * d
    1 ≤ d ∧ 1299 * T ≤ 1000 * T' ∧ 1000 * T' ≤ 1300 * T := by
  dsimp only
  set d := (300 * T) / (1000 * step)
  have hd_le : 1000 * step * d ≤ 300 * T := Nat.mul_div_le (300 * T) (1000 * step)
  have hd_gt : 300 * T < 1000 * step * (d + 1) := by
    have hpos : 0 < 1000 * step := by omega
    have hlt := Nat.lt_div_mul_add (a := 300 * T) hpos
    change 300 * T < d * (1000 * step) + 1000 * step at hlt
    linarith
  have hd_ge1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos (by omega)
    rw [hd0] at hd_gt; nlinarith
  refine ⟨hd_ge1, ?_, ?_⟩ <;> nlinarith

private lemma stair34_geom_bounds {K m T₀ : ℕ} (hK : 2 ≤ K)
    (hT_lo : K * (stair34Start m + 1) ≤ T₀)
    (hT_hi : T₀ ≤ (K + 1) * (stair34Start m + 1)) :
    let n₀ := stair34Start m + 1
    let d₁ := stair34D1 K T₀
    let d₂ := stair34D2 K T₀
    let d₃ := stair34D3 K T₀
    let d₄ := stair34D4 K T₀
    let d₅ := stair34D5 K T₀
    let d₆ := stair34D6 K T₀
    let d₇ := stair34D7 K T₀
    let T₁ := stair34T1 K T₀
    let T₂ := stair34T2 K T₀
    let T₃ := stair34T3 K T₀
    let T₄ := stair34T4 K T₀
    let T₅ := stair34T5 K T₀
    let T₆ := stair34T6 K T₀
    let T₇ := stair34T7 K T₀
    (1 ≤ d₁ ∧ 1 ≤ d₂ ∧ 1 ≤ d₃ ∧ 1 ≤ d₄ ∧ 1 ≤ d₅ ∧ 1 ≤ d₆ ∧ 1 ≤ d₇) ∧
    n₀ + d₁ + d₂ + d₃ + d₄ + d₅ + d₆ + d₇ < stair34End m ∧
    (1299 * T₀ ≤ 1000 * T₁ ∧ 1000 * T₁ ≤ 1301 * T₀) ∧
    (1299 * T₁ ≤ 1000 * T₂ ∧ 1000 * T₂ ≤ 1301 * T₁) ∧
    (1299 * T₂ ≤ 1000 * T₃ ∧ 1000 * T₃ ≤ 1301 * T₂) ∧
    (1299 * T₃ ≤ 1000 * T₄ ∧ 1000 * T₄ ≤ 1301 * T₃) ∧
    (1299 * T₄ ≤ 1000 * T₅ ∧ 1000 * T₅ ≤ 1301 * T₄) ∧
    (1299 * T₅ ≤ 1000 * T₆ ∧ 1000 * T₆ ≤ 1301 * T₅) ∧
    (1299 * T₆ ≤ 1000 * T₇ ∧ 1000 * T₇ ≤ 1301 * T₆) := by
  dsimp only
  set S := stair34Start m
  have hS_ge : 10000 ≤ S := by
    dsimp only [S, stair34Start]
    exact le_trans (by norm_num : 10000 ≤ 10000 * 1)
      (Nat.mul_le_mul_left 10000 (Nat.one_le_pow m 10000 (by norm_num)))
  have hE_eq : stair34End m = 12 * S := by dsimp only [S, stair34Start, stair34End]; omega
  have hK1_le : 2 * (K + 1) ≤ 3 * K := by omega
  have hT0_big : 1000 * (K + 1) ≤ T₀ := by nlinarith
  have h1 := step_130_bounds (step := K) (T := T₀) (by omega) (by omega)
  have h2 := step_130_bounds (step := K + 1) (T := stair34T1 K T₀) (by omega) (by
    change 1000 * (K + 1) ≤ T₀ + K * stair34D1 K T₀; omega)
  have h3 := step_130_bounds (step := K) (T := stair34T2 K T₀) (by omega) (by
    change 1000 * K ≤ stair34T1 K T₀ + (K + 1) * stair34D2 K T₀
    have : T₀ ≤ stair34T1 K T₀ := Nat.le_add_right _ _; omega)
  have h4 := step_130_bounds (step := K + 1) (T := stair34T3 K T₀) (by omega) (by
    have : T₀ ≤ stair34T1 K T₀ := Nat.le_add_right _ _
    have : stair34T1 K T₀ ≤ stair34T2 K T₀ := Nat.le_add_right _ _
    have : stair34T2 K T₀ ≤ stair34T3 K T₀ := Nat.le_add_right _ _; omega)
  have h5 := step_130_bounds (step := K) (T := stair34T4 K T₀) (by omega) (by
    have : T₀ ≤ stair34T1 K T₀ := Nat.le_add_right _ _
    have : stair34T1 K T₀ ≤ stair34T2 K T₀ := Nat.le_add_right _ _
    have : stair34T2 K T₀ ≤ stair34T3 K T₀ := Nat.le_add_right _ _
    have : stair34T3 K T₀ ≤ stair34T4 K T₀ := Nat.le_add_right _ _; omega)
  have h6 := step_130_bounds (step := K + 1) (T := stair34T5 K T₀) (by omega) (by
    have : T₀ ≤ stair34T1 K T₀ := Nat.le_add_right _ _
    have : stair34T1 K T₀ ≤ stair34T2 K T₀ := Nat.le_add_right _ _
    have : stair34T2 K T₀ ≤ stair34T3 K T₀ := Nat.le_add_right _ _
    have : stair34T3 K T₀ ≤ stair34T4 K T₀ := Nat.le_add_right _ _
    have : stair34T4 K T₀ ≤ stair34T5 K T₀ := Nat.le_add_right _ _; omega)
  have h7 := step_130_bounds (step := K) (T := stair34T6 K T₀) (by omega) (by
    have : T₀ ≤ stair34T1 K T₀ := Nat.le_add_right _ _
    have : stair34T1 K T₀ ≤ stair34T2 K T₀ := Nat.le_add_right _ _
    have : stair34T2 K T₀ ≤ stair34T3 K T₀ := Nat.le_add_right _ _
    have : stair34T3 K T₀ ≤ stair34T4 K T₀ := Nat.le_add_right _ _
    have : stair34T4 K T₀ ≤ stair34T5 K T₀ := Nat.le_add_right _ _
    have : stair34T5 K T₀ ≤ stair34T6 K T₀ := Nat.le_add_right _ _; omega)
  -- Bound n₀ + d₁ + ... + d₇ < stair34End m via K * ∑ d_i ≤ T₇ - T₀ ≤ 6 * T₀
  have hT7_le : 10 * stair34T7 K T₀ ≤ 63 * T₀ := by
    have ha : 10 * stair34T1 K T₀ ≤ 13 * T₀ := by
      have h1' : 1000 * stair34T1 K T₀ ≤ 1300 * T₀ := h1.2.2; omega
    have hb : 10 * stair34T2 K T₀ ≤ 13 * stair34T1 K T₀ := by
      have h2' : 1000 * stair34T2 K T₀ ≤ 1300 * stair34T1 K T₀ := h2.2.2; omega
    have hc : 10 * stair34T3 K T₀ ≤ 13 * stair34T2 K T₀ := by
      have h3' : 1000 * stair34T3 K T₀ ≤ 1300 * stair34T2 K T₀ := h3.2.2; omega
    have hd : 10 * stair34T4 K T₀ ≤ 13 * stair34T3 K T₀ := by
      have h4' : 1000 * stair34T4 K T₀ ≤ 1300 * stair34T3 K T₀ := h4.2.2; omega
    have he : 10 * stair34T5 K T₀ ≤ 13 * stair34T4 K T₀ := by
      have h5' : 1000 * stair34T5 K T₀ ≤ 1300 * stair34T4 K T₀ := h5.2.2; omega
    have hf : 10 * stair34T6 K T₀ ≤ 13 * stair34T5 K T₀ := by
      have h6' : 1000 * stair34T6 K T₀ ≤ 1300 * stair34T5 K T₀ := h6.2.2; omega
    have hg : 10 * stair34T7 K T₀ ≤ 13 * stair34T6 K T₀ := by
      have h7' : 1000 * stair34T7 K T₀ ≤ 1300 * stair34T6 K T₀ := h7.2.2; omega
    have h7pow : 10 ^ 7 * stair34T7 K T₀ ≤ 13 ^ 7 * T₀ := by nlinarith
    omega
  have hKd_le : K * (stair34D1 K T₀ + stair34D2 K T₀ + stair34D3 K T₀ + stair34D4 K T₀ +
      stair34D5 K T₀ + stair34D6 K T₀ + stair34D7 K T₀) ≤ stair34T7 K T₀ := by
    unfold stair34T7 stair34T6 stair34T5 stair34T4 stair34T3 stair34T2 stair34T1
    nlinarith
  have hd_sum_le : 20 * (stair34D1 K T₀ + stair34D2 K T₀ + stair34D3 K T₀ + stair34D4 K T₀ +
      stair34D5 K T₀ + stair34D6 K T₀ + stair34D7 K T₀) ≤ 189 * (S + 1) := by
    have hmul1 : K * (20 * (stair34D1 K T₀ + stair34D2 K T₀ + stair34D3 K T₀ + stair34D4 K T₀ +
        stair34D5 K T₀ + stair34D6 K T₀ + stair34D7 K T₀)) ≤ K * (189 * (S + 1)) := by nlinarith
    exact Nat.le_of_mul_le_mul_left hmul1 (by omega)
  have hn7_lt : S + 1 + stair34D1 K T₀ + stair34D2 K T₀ + stair34D3 K T₀ + stair34D4 K T₀ +
      stair34D5 K T₀ + stair34D6 K T₀ + stair34D7 K T₀ < stair34End m := by omega
  refine ⟨⟨h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1⟩, hn7_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨h1.2.1, by have h1' : 1000 * stair34T1 K T₀ ≤ 1300 * T₀ := h1.2.2; omega⟩
  · exact ⟨h2.2.1, by have h2' : 1000 * stair34T2 K T₀ ≤ 1300 * stair34T1 K T₀ := h2.2.2; omega⟩
  · exact ⟨h3.2.1, by have h3' : 1000 * stair34T3 K T₀ ≤ 1300 * stair34T2 K T₀ := h3.2.2; omega⟩
  · exact ⟨h4.2.1, by have h4' : 1000 * stair34T4 K T₀ ≤ 1300 * stair34T3 K T₀ := h4.2.2; omega⟩
  · exact ⟨h5.2.1, by have h5' : 1000 * stair34T5 K T₀ ≤ 1300 * stair34T4 K T₀ := h5.2.2; omega⟩
  · exact ⟨h6.2.1, by have h6' : 1000 * stair34T6 K T₀ ≤ 1300 * stair34T5 K T₀ := h6.2.2; omega⟩
  · exact ⟨h7.2.1, by have h7' : 1000 * stair34T7 K T₀ ≤ 1300 * stair34T6 K T₀ := h7.2.2; omega⟩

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
        rw [heq] at h1
        exact h1 rfl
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

private lemma switch_step_eq {g x g_run : ℕ → ℕ}
    (hx_mono : StrictMono x) (hgrun_alt : ∀ k, g_run (k + 1) ≠ g_run k)
    (hgrun_const : ∀ k n, x k ≤ n → n < x (k + 1) → g n = g_run k)
    {j a b val : ℕ} (hxa : x j = a) (hab : a < b)
    (hconst : ∀ n, a ≤ n → n < b → g n = val) (hnext : g b ≠ val) :
    x (j + 1) = b := by
  have hgr : g_run j = val := by
    have h1 := hgrun_const j a (by omega) (by rw [← hxa]; exact hx_mono (Nat.lt_succ_self j))
    have h2 : g a = val := hconst a le_rfl hab
    omega
  have hle : x (j + 1) ≤ b := by
    by_contra hgt; push Not at hgt
    have h1 := hgrun_const j b (by omega) hgt
    omega
  have hge : b ≤ x (j + 1) := by
    by_contra hlt; push Not at hlt
    have h1 : g (x (j + 1)) = val :=
      hconst (x (j + 1)) (by rw [← hxa]; exact le_of_lt (hx_mono (Nat.lt_succ_self j))) hlt
    have h2 := hgrun_const (j + 1) (x (j + 1)) le_rfl (hx_mono (Nat.lt_succ_self (j + 1)))
    have h3 : g_run (j + 1) ≠ g_run j := hgrun_alt j
    omega
  omega

/-- **Unconditional `Ω_{staircase, 34}` `ℤ_{(2)}`-Rational Orbit Exclusion**:
For every `K ≥ 2` and every `g` in `InOmegaStaircase34 K`, NO `ℤ_{(2)}`-rational `3/2`-orbit
(`Odd q`, `2 * a (t + 1) = 3 * a t + q * gapEps g t`) exists. -/
theorem omegaStaircase34_no_rational_orbit {K q : ℕ} (hK : 2 ≤ K) (hq : Odd q)
    {g : ℕ → ℕ} (hg : InOmegaStaircase34 K g)
    (a : ℕ → ℤ) (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (gapEps g t : ℤ)) :
    False := by
  have hg_pos : ∀ n, 1 ≤ g n := fun n => by rcases hg.1 n with h | h <;> omega
  have hg_geK : ∀ n, K ≤ g n := fun n => by rcases hg.1 n with h | h <;> omega
  have hg_leK1 : ∀ n, g n ≤ K + 1 := fun n => by rcases hg.1 n with h | h <;> omega
  have hinf : ∀ M, ∃ n ≥ M, g (n + 1) ≠ g n := by
    intro M
    have hM_lt : M < stair34Start M := lt_stair34Start M
    have hst := hg.2 M
    dsimp only at hst
    have hgb := stair34_geom_bounds (K := K) (m := M) (T₀ := gapPos g (stair34Start M + 1)) hK
      (gapPos_ge_mul hg_geK _) (gapPos_le_mul hg_leK1 _)
    dsimp only at hgb
    have hg0 : g (stair34Start M) = K + 1 := hst.1
    have hg1 : g (stair34Start M + 1) = K := hst.2.1 (stair34Start M + 1) le_rfl (by omega)
    exact ⟨stair34Start M, le_of_lt hM_lt, by omega⟩
  obtain ⟨x, g_run, hx0, hx_mono, hgrun01, hgrun_alt, hgrun_const⟩ :=
    exists_switch_enumeration hg.1 hinf
  have hT_step : ∀ k n, x k ≤ n → n < x (k + 1) → gapPos g (n + 1) - gapPos g n = g_run k := by
    intro k n hlo hhi
    rw [gapPos_succ, Nat.add_sub_cancel_left]
    exact hgrun_const k n hlo hhi
  have hT_mono : StrictMono (gapPos g) :=
    strictMono_T_of_blocks (g₁ := K) (g₂ := K + 1) (by omega) (by omega) hx0 hx_mono hgrun01 hT_step
  have he_mono : StrictMono (fun r => gapPos g (x (r + 1))) :=
    fun i j hij => hT_mono (hx_mono (Nat.add_lt_add_right hij 1))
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
      have hnt : n < t + 1 := by have := strictMono_id_le hT_mono n; omega
      have hex : ∃ n < t + 1, gapPos g n = t := ⟨n, hnt, hn⟩
      simp only [hex, ↓reduceIte]
  refine family129_KK1_no_rational_orbit (K := K) (by omega) hq (T := gapPos g) (x := x)
    (g := g_run) (ε := gapEps g) rfl hx0 hx_mono hgrun01 hgrun_alt hT_step hε01 hε_iff ?_ a horb
  intro C
  let m : ℕ := 4 * (C ^ 17 + 1)
  have hst := hg.2 m
  dsimp only at hst
  set S := stair34Start m
  set n₀ := S + 1
  set T₀ := gapPos g n₀
  set d₁ := stair34D1 K T₀
  set d₂ := stair34D2 K T₀
  set d₃ := stair34D3 K T₀
  set d₄ := stair34D4 K T₀
  set d₅ := stair34D5 K T₀
  set d₆ := stair34D6 K T₀
  set d₇ := stair34D7 K T₀
  set n₁ := n₀ + d₁
  set n₂ := n₁ + d₂
  set n₃ := n₂ + d₃
  set n₄ := n₃ + d₄
  set n₅ := n₄ + d₅
  set n₆ := n₅ + d₆
  set n₇ := n₆ + d₇
  have hgb := stair34_geom_bounds (K := K) (m := m) (T₀ := T₀) hK
    (gapPos_ge_mul hg_geK n₀) (gapPos_le_mul hg_leK1 n₀)
  dsimp only at hgb
  -- Find j ≥ 1 with x j = n₀
  have hfind_j : ∃ j, 1 ≤ j ∧ x j = n₀ := by
    have hltN : n₀ < x (n₀ + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self n₀) (strictMono_id_le hx_mono (n₀ + 1))
    have hex : ∃ j, x j ≤ n₀ ∧ n₀ < x (j + 1) := by
      suffices ∀ M, n₀ < x M → ∃ j, x j ≤ n₀ ∧ n₀ < x (j + 1) from this (n₀ + 1) hltN
      intro M
      induction M with
      | zero => omega
      | succ r ih =>
        intro hM
        by_cases hle : x r ≤ n₀
        · exact ⟨r, hle, hM⟩
        · exact ih (by omega)
    obtain ⟨j, hlo, hhi⟩ := hex
    have hxj_eq : x j = n₀ := by
      by_contra hne
      have hlt : x j < n₀ := by omega
      have hS_ge : x j ≤ S := by omega
      have h1 := hgrun_const j S hS_ge (by omega)
      have h2 := hgrun_const j n₀ hlo hhi
      have h3 : g S = K + 1 := hst.1
      have h4 : g n₀ = K := hst.2.1 n₀ le_rfl (by omega)
      omega
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, hx0] at hxj_eq
      omega
    exact ⟨j, hj_pos, hxj_eq⟩
  obtain ⟨j, hj_pos, hxj⟩ := hfind_j
  have hxj1 : x (j + 1) = n₁ :=
    switch_step_eq hx_mono hgrun_alt hgrun_const hxj (by omega) hst.2.1
      (by have := hst.2.2.1 n₁ le_rfl (by omega); omega)
  have hxj2 : x (j + 2) = n₂ :=
    switch_step_eq hx_mono hgrun_alt hgrun_const hxj1 (by omega) hst.2.2.1
      (by have := hst.2.2.2.1 n₂ le_rfl (by omega); omega)
  have hxj3 : x (j + 3) = n₃ :=
    switch_step_eq hx_mono hgrun_alt hgrun_const hxj2 (by omega) hst.2.2.2.1
      (by have := hst.2.2.2.2.1 n₃ le_rfl (by omega); omega)
  have hxj4 : x (j + 4) = n₄ :=
    switch_step_eq hx_mono hgrun_alt hgrun_const hxj3 (by omega) hst.2.2.2.2.1
      (by have := hst.2.2.2.2.2.1 n₄ le_rfl (by omega); omega)
  have hxj5 : x (j + 5) = n₅ :=
    switch_step_eq hx_mono hgrun_alt hgrun_const hxj4 (by omega) hst.2.2.2.2.2.1
      (by have := hst.2.2.2.2.2.2.1 n₅ le_rfl (by omega); omega)
  have hxj6 : x (j + 6) = n₆ :=
    switch_step_eq hx_mono hgrun_alt hgrun_const hxj5 (by omega) hst.2.2.2.2.2.2.1
      (by have := hst.2.2.2.2.2.2.2.1 n₆ le_rfl (by omega); omega)
  have hxj7 : x (j + 7) = n₇ :=
    switch_step_eq hx_mono hgrun_alt hgrun_const hxj6 (by omega) hst.2.2.2.2.2.2.2.1
      (by have := hst.2.2.2.2.2.2.2.2; omega)
  -- Compute gapPos g at n₁ .. n₇
  have hTn1 : gapPos g n₁ = stair34T1 K T₀ := by
    have hblk := block_T_formula (T := gapPos g) (a := n₀) (b := n₁) (g := K) (by omega)
      (fun n h1 h2 => by rw [gapPos_succ, Nat.add_sub_cancel_left]; exact hst.2.1 n h1 h2)
      d₁ (by omega)
    simpa [n₁, T₀, stair34T1, mul_comm] using hblk
  have hTn2 : gapPos g n₂ = stair34T2 K T₀ := by
    have hblk := block_T_formula (T := gapPos g) (a := n₁) (b := n₂) (g := K + 1) (by omega)
      (fun n h1 h2 => by rw [gapPos_succ, Nat.add_sub_cancel_left]; exact hst.2.2.1 n h1 h2)
      d₂ (by omega)
    rw [hTn1] at hblk; simpa [n₂, stair34T2, mul_comm] using hblk
  have hTn3 : gapPos g n₃ = stair34T3 K T₀ := by
    have hblk := block_T_formula (T := gapPos g) (a := n₂) (b := n₃) (g := K) (by omega)
      (fun n h1 h2 => by rw [gapPos_succ, Nat.add_sub_cancel_left]; exact hst.2.2.2.1 n h1 h2)
      d₃ (by omega)
    rw [hTn2] at hblk; simpa [n₃, stair34T3, mul_comm] using hblk
  have hTn4 : gapPos g n₄ = stair34T4 K T₀ := by
    have hblk := block_T_formula (T := gapPos g) (a := n₃) (b := n₄) (g := K + 1) (by omega)
      (fun n h1 h2 => by rw [gapPos_succ, Nat.add_sub_cancel_left]; exact hst.2.2.2.2.1 n h1 h2)
      d₄ (by omega)
    rw [hTn3] at hblk; simpa [n₄, stair34T4, mul_comm] using hblk
  have hTn5 : gapPos g n₅ = stair34T5 K T₀ := by
    have hblk := block_T_formula (T := gapPos g) (a := n₄) (b := n₅) (g := K) (by omega)
      (fun n h1 h2 => by rw [gapPos_succ, Nat.add_sub_cancel_left]; exact hst.2.2.2.2.2.1 n h1 h2)
      d₅ (by omega)
    rw [hTn4] at hblk; simpa [n₅, stair34T5, mul_comm] using hblk
  have hTn6 : gapPos g n₆ = stair34T6 K T₀ := by
    have hblk := block_T_formula (T := gapPos g) (a := n₅) (b := n₆) (g := K + 1) (by omega)
      (fun n h1 h2 => by rw [gapPos_succ, Nat.add_sub_cancel_left]; exact hst.2.2.2.2.2.2.1 n h1 h2)
      d₆ (by omega)
    rw [hTn5] at hblk; simpa [n₆, stair34T6, mul_comm] using hblk
  have hTn7 : gapPos g n₇ = stair34T7 K T₀ := by
    have hblk := block_T_formula (T := gapPos g) (a := n₆) (b := n₇) (g := K) (by omega)
      (fun n h1 h2 => by rw [gapPos_succ, Nat.add_sub_cancel_left]; exact hst.2.2.2.2.2.2.2.1 n h1 h2)
      d₇ (by omega)
    rw [hTn6] at hblk; simpa [n₇, stair34T7, mul_comm] using hblk
  -- Apply local_geom130_admissible & local_geom130_zero_log_growth at k = j + 4
  let k : ℕ := j + 4
  let e_seq : ℕ → ℕ := fun r => gapPos g (x (r + 1))
  have he_m5 : e_seq (k - 5) = T₀ := by
    dsimp only [e_seq, k]; rw [show j + 4 - 5 + 1 = j by omega, hxj]
  have he_m4 : e_seq (k - 4) = stair34T1 K T₀ := by
    dsimp only [e_seq, k]; rw [show j + 4 - 4 + 1 = j + 1 by omega, hxj1, hTn1]
  have he_m3 : e_seq (k - 3) = stair34T2 K T₀ := by
    dsimp only [e_seq, k]; rw [show j + 4 - 3 + 1 = j + 2 by omega, hxj2, hTn2]
  have he_m2 : e_seq (k - 2) = stair34T3 K T₀ := by
    dsimp only [e_seq, k]; rw [show j + 4 - 2 + 1 = j + 3 by omega, hxj3, hTn3]
  have he_m1 : e_seq (k - 1) = stair34T4 K T₀ := by
    dsimp only [e_seq, k]; rw [show j + 4 - 1 + 1 = j + 4 by omega, hxj4, hTn4]
  have he_0 : e_seq k = stair34T5 K T₀ := by
    dsimp only [e_seq, k]; rw [show j + 4 + 1 = j + 5 by omega, hxj5, hTn5]
  have he_p1 : e_seq (k + 1) = stair34T6 K T₀ := by
    dsimp only [e_seq, k]; rw [show j + 4 + 1 + 1 = j + 6 by omega, hxj6, hTn6]
  have he_p2 : e_seq (k + 2) = stair34T7 K T₀ := by
    dsimp only [e_seq, k]; rw [show j + 4 + 2 + 1 = j + 7 by omega, hxj7, hTn7]
  have hT1_size : 4 * (C ^ 17 + 1) ≤ stair34T1 K T₀ := by
    have h1 : K * n₀ ≤ T₀ := gapPos_ge_mul hg_geK n₀
    have h2 : m < S := lt_stair34Start m
    have h3 : T₀ ≤ stair34T1 K T₀ := Nat.le_add_right _ _
    have h4 : n₀ ≤ K * n₀ := Nat.le_mul_of_pos_left n₀ (by omega)
    dsimp only [n₀, m] at h1 h2 h4 ⊢
    omega
  have hw : LocalGeom130Window e_seq k :=
    { hk := by dsimp only [k]; omega
      hem4_pos := by rw [he_m4]; omega
      hr_m5 := by rw [he_m5, he_m4]; exact hgb.2.2.1.1
      hr_m4_lo := by rw [he_m4, he_m3]; exact hgb.2.2.2.1.1
      hr_m4_hi := by rw [he_m4, he_m3]; exact hgb.2.2.2.1.2
      hr_m3_lo := by rw [he_m3, he_m2]; exact hgb.2.2.2.2.1.1
      hr_m3_hi := by rw [he_m3, he_m2]; exact hgb.2.2.2.2.1.2
      hr_m2_lo := by rw [he_m2, he_m1]; exact hgb.2.2.2.2.2.1.1
      hr_m2_hi := by rw [he_m2, he_m1]; exact hgb.2.2.2.2.2.1.2
      hr_m1_lo := by rw [he_m1, he_0]; exact hgb.2.2.2.2.2.2.1.1
      hr_m1_hi := by rw [he_m1, he_0]; exact hgb.2.2.2.2.2.2.1.2
      hr_0_lo := by rw [he_0, he_p1]; exact hgb.2.2.2.2.2.2.2.1.1
      hr_0_hi := by rw [he_0, he_p1]; exact hgb.2.2.2.2.2.2.2.1.2
      hr_p1_lo := by rw [he_p1, he_p2]; exact hgb.2.2.2.2.2.2.2.2.1
      hr_p1_hi := by rw [he_p1, he_p2]; exact hgb.2.2.2.2.2.2.2.2.2 }
  refine ⟨k, local_geom130_admissible he_mono hw, ?_⟩
  have hgr := local_geom130_zero_log_growth hw (C := C) (by rw [he_m4]; exact hT1_size)
  simpa [e_seq, show k + 2 + 1 = k + 3 by omega] using hgr

/-- **Unconditional `Ω_{staircase, 34}` Positive `3/2`-Orbit Exclusion** (`q = 1`). -/
theorem omegaStaircase34_no_positive_orbit {K : ℕ} (hK : 2 ≤ K)
    {g : ℕ → ℕ} (hg : InOmegaStaircase34 K g)
    (y : ℕ → ℕ) (horb : ∀ t : ℕ, 2 * y (t + 1) = 3 * y t + gapEps g t) :
    False := by
  refine omegaStaircase34_no_rational_orbit hK odd_one hg (fun t => (y t : ℤ)) ?_
  intro t; have := horb t; omega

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

private lemma find_unique_stair34_scale {n m₁ m₂ : ℕ}
    (h1 : stair34Start m₁ ≤ n ∧ n < stair34End m₁)
    (h2 : stair34Start m₂ ≤ n ∧ n < stair34End m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · have hE : stair34End m₁ < stair34Start m₂ := by
      have hle : stair34Start (m₁ + 1) ≤ stair34Start m₂ := by
        unfold stair34Start
        exact Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_right (by norm_num) hlt)
      have hlt' : stair34End m₁ < stair34Start (m₁ + 1) := by
        unfold stair34End stair34Start
        have hpow : 10000 ^ (m₁ + 1) = 10000 * 10000 ^ m₁ := by ring
        have hpos : 1 ≤ 10000 ^ m₁ := Nat.one_le_pow _ _ (by norm_num)
        omega
      omega
    omega
  · exact heq
  · have hE : stair34End m₂ < stair34Start m₁ := by
      have hle : stair34Start (m₂ + 1) ≤ stair34Start m₁ := by
        unfold stair34Start
        exact Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_right (by norm_num) hgt)
      have hlt' : stair34End m₂ < stair34Start (m₂ + 1) := by
        unfold stair34End stair34Start
        have hpow : 10000 ^ (m₂ + 1) = 10000 * 10000 ^ m₂ := by ring
        have hpos : 1 ≤ 10000 ^ m₂ := Nat.one_le_pow _ _ (by norm_num)
        omega
      omega
    omega

private noncomputable def stair34ScaleOf {n : ℕ} (h : isStair34Blocked n) : ℕ :=
  Classical.choose h

private lemma stair34ScaleOf_spec {n : ℕ} (h : isStair34Blocked n) :
    stair34Start (stair34ScaleOf h) ≤ n ∧ n < stair34End (stair34ScaleOf h) :=
  Classical.choose_spec h

private def stair34Branch (K n S T₀ : ℕ) : ℕ :=
  let n₀ := S + 1
  let n₁ := n₀ + stair34D1 K T₀
  let n₂ := n₁ + stair34D2 K T₀
  let n₃ := n₂ + stair34D3 K T₀
  let n₄ := n₃ + stair34D4 K T₀
  let n₅ := n₄ + stair34D5 K T₀
  let n₆ := n₅ + stair34D6 K T₀
  let n₇ := n₆ + stair34D7 K T₀
  if n < n₁ then K
  else if n < n₂ then K + 1
  else if n < n₃ then K
  else if n < n₄ then K + 1
  else if n < n₅ then K
  else if n < n₆ then K + 1
  else if n < n₇ then K
  else if (n - n₇) % 2 = 0 then K + 1 else K

/-- Explicit recursive builder constructing a word in `InOmegaStaircase34 K` realizing any
arbitrary choice of `Bool` bits on `stair34FreeIndices N`. -/
noncomputable def buildStaircase34Word (K N : ℕ)
    (f : {n // n ∈ stair34FreeIndices N} → Bool) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    if hbl : isStair34Blocked n then
      if hEq : n = stair34Start (stair34ScaleOf hbl) then
        K + 1
      else
        have hlt : stair34Start (stair34ScaleOf hbl) + 1 ≤ n := by
          have hm := stair34ScaleOf_spec hbl; omega
        stair34Branch K n (stair34Start (stair34ScaleOf hbl))
          (sumBelow rec (stair34Start (stair34ScaleOf hbl) + 1) hlt)
    else
      if hfree : n ∈ stair34FreeIndices N then
        if f ⟨n, hfree⟩ then K + 1 else K
      else
        K

private lemma buildStaircase34Word_eq (K N : ℕ)
    (f : {n // n ∈ stair34FreeIndices N} → Bool) (n : ℕ) :
    buildStaircase34Word K N f n =
      if hbl : isStair34Blocked n then
        let m := stair34ScaleOf hbl
        if n = stair34Start m then
          K + 1
        else
          stair34Branch K n (stair34Start m)
            (gapPos (buildStaircase34Word K N f) (stair34Start m + 1))
      else
        if hfree : n ∈ stair34FreeIndices N then
          if f ⟨n, hfree⟩ then K + 1 else K
        else
          K := by
  unfold buildStaircase34Word
  rw [WellFounded.fix_eq]
  dsimp only
  by_cases hbl : isStair34Blocked n
  · simp only [hbl, ↓reduceDIte]
    by_cases hEq : n = stair34Start (stair34ScaleOf hbl)
    · rw [dite_eq_left_of_eq_true (eq_true hEq), ite_eq_left_iff.mpr (fun h => absurd hEq h)]
    · rw [dite_eq_right_of_eq_false (eq_false hEq), ite_eq_right_iff.mpr (fun h => absurd h hEq)]
      congr 1
      exact sumBelow_eq_gapPos (F := buildStaircase34Word K N f) (fun _ _ => rfl) _ _
  · simp only [hbl, ↓reduceDIte]

private lemma stair34Branch_mem (K n S T₀ : ℕ) :
    stair34Branch K n S T₀ = K ∨ stair34Branch K n S T₀ = K + 1 := by
  unfold stair34Branch; dsimp only; split_ifs <;> simp

private lemma buildStaircase34Word_in_omegaStaircase34 {K N : ℕ} (hK : 2 ≤ K)
    (f : {n // n ∈ stair34FreeIndices N} → Bool) :
    InOmegaStaircase34 K (buildStaircase34Word K N f) := by
  have h01 : ∀ n, buildStaircase34Word K N f n = K ∨ buildStaircase34Word K N f n = K + 1 := by
    intro n
    rw [buildStaircase34Word_eq]
    by_cases hbl : isStair34Blocked n
    · simp only [hbl, ↓reduceDIte]
      split_ifs
      · exact Or.inr rfl
      · exact stair34Branch_mem _ _ _ _
    · simp only [hbl, ↓reduceDIte]; split_ifs <;> simp
  refine ⟨h01, ?_⟩
  intro m
  dsimp only
  set S := stair34Start m
  set T₀ := gapPos (buildStaircase34Word K N f) (S + 1)
  set n₀ := S + 1
  set n₁ := n₀ + stair34D1 K T₀
  set n₂ := n₁ + stair34D2 K T₀
  set n₃ := n₂ + stair34D3 K T₀
  set n₄ := n₃ + stair34D4 K T₀
  set n₅ := n₄ + stair34D5 K T₀
  set n₆ := n₅ + stair34D6 K T₀
  set n₇ := n₆ + stair34D7 K T₀
  have hgeK : ∀ n, K ≤ buildStaircase34Word K N f n := fun n => by rcases h01 n with h | h <;> omega
  have hleK1 : ∀ n, buildStaircase34Word K N f n ≤ K + 1 := fun n => by rcases h01 n with h | h <;> omega
  have hgb := stair34_geom_bounds (K := K) (m := m) (T₀ := T₀) hK
    (gapPos_ge_mul hgeK n₀) (gapPos_le_mul hleK1 n₀)
  dsimp only at hgb
  have hS_lt_E : S < stair34End m := by
    dsimp only [S, stair34Start, stair34End]
    have hpos : 1 ≤ 10000 ^ m := Nat.one_le_pow _ _ (by norm_num); omega
  have hbl_of : ∀ n, S ≤ n → n < stair34End m → isStair34Blocked n := fun n h1 h2 => ⟨m, h1, h2⟩
  have hchoose_eq : ∀ (n : ℕ) (h1 : S ≤ n) (h2 : n < stair34End m),
      stair34ScaleOf (hbl_of n h1 h2) = m := fun n h1 h2 =>
    find_unique_stair34_scale (stair34ScaleOf_spec (hbl_of n h1 h2)) ⟨h1, h2⟩
  have hbranch_at : ∀ n, n₀ ≤ n → n < stair34End m →
      buildStaircase34Word K N f n = stair34Branch K n S T₀ := by
    intro n h1 h2
    have hbln : isStair34Blocked n := hbl_of n (by dsimp only [S, n₀] at *; omega) h2
    rw [buildStaircase34Word_eq]
    simp only [hbln, ↓reduceDIte, hchoose_eq n (by dsimp only [S, n₀] at *; omega) h2]
    have hneq : n ≠ stair34Start m := by dsimp only [S, n₀] at *; omega
    simp only [hneq, ↓reduceIte]
    rfl
  have hn7_lt_E : n₇ < stair34End m := hgb.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hblS : isStair34Blocked S := hbl_of S le_rfl hS_lt_E
    rw [buildStaircase34Word_eq]
    simp only [hblS, ↓reduceDIte, hchoose_eq S le_rfl hS_lt_E]
    simp only [S, ↓reduceIte]
  · intro n h1 h2
    rw [hbranch_at n h1 (by dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at *; omega)]
    unfold stair34Branch; dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at h1 h2 ⊢; split_ifs; omega
  · intro n h1 h2
    rw [hbranch_at n (by dsimp only [n₀, n₁] at *; omega)
      (by dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at *; omega)]
    unfold stair34Branch; dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at h1 h2 ⊢; split_ifs <;> omega
  · intro n h1 h2
    rw [hbranch_at n (by dsimp only [n₀, n₁, n₂] at *; omega)
      (by dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at *; omega)]
    unfold stair34Branch; dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at h1 h2 ⊢; split_ifs <;> omega
  · intro n h1 h2
    rw [hbranch_at n (by dsimp only [n₀, n₁, n₂, n₃] at *; omega)
      (by dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at *; omega)]
    unfold stair34Branch; dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at h1 h2 ⊢; split_ifs <;> omega
  · intro n h1 h2
    rw [hbranch_at n (by dsimp only [n₀, n₁, n₂, n₃, n₄] at *; omega)
      (by dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at *; omega)]
    unfold stair34Branch; dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at h1 h2 ⊢; split_ifs <;> omega
  · intro n h1 h2
    rw [hbranch_at n (by dsimp only [n₀, n₁, n₂, n₃, n₄, n₅] at *; omega)
      (by dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at *; omega)]
    unfold stair34Branch; dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at h1 h2 ⊢; split_ifs <;> omega
  · intro n h1 h2
    rw [hbranch_at n (by dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆] at *; omega)
      (by dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at *; omega)]
    unfold stair34Branch; dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at h1 h2 ⊢; split_ifs <;> omega
  · rw [hbranch_at n₇ (by dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇] at *; omega) hn7_lt_E]
    unfold stair34Branch; dsimp only [n₀, n₁, n₂, n₃, n₄, n₅, n₆, n₇]; split_ifs <;> omega

/-- **Exponential Prefix Lower Bound for `Ω_{staircase, 34}(K)`**:
For every `K ≥ 2` and every horizon `N`, there is an explicit injection from
`({n // n ∈ stair34FreeIndices N} → Bool)` into length-`N` prefixes of words in
`InOmegaStaircase34 K`, where `N ≤ 13 * (stair34FreeIndices N).card` for all `N` and
`499 * stair34Start m ≤ 500 * (stair34FreeIndices (stair34Start m)).card` along scales
`stair34Start m` (full topological entropy `h = log 2`). -/
theorem omegaStaircase34_exponential_prefixes {K : ℕ} (hK : 2 ≤ K) (N : ℕ) :
    ∃ Φ : ({n // n ∈ stair34FreeIndices N} → Bool) →
        {w : Fin N → ℕ // ∃ g, InOmegaStaircase34 K g ∧ ∀ i : Fin N, w i = g i.1},
      Function.Injective Φ := by
  refine ⟨fun f =>
      ⟨fun i => buildStaircase34Word K N f i.1,
       ⟨buildStaircase34Word K N f, buildStaircase34Word_in_omegaStaircase34 hK f, fun _ => rfl⟩⟩, ?_⟩
  intro f₁ f₂ hEq
  funext ⟨n, hn⟩
  have hn_lt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  have hnotbl : ¬ isStair34Blocked n := (Finset.mem_filter.mp hn).2
  have hval : buildStaircase34Word K N f₁ n = buildStaircase34Word K N f₂ n :=
    congrArg (fun x => x.1 ⟨n, hn_lt⟩) hEq
  rw [buildStaircase34Word_eq, buildStaircase34Word_eq] at hval
  simp only [hnotbl, hn, ↓reduceDIte] at hval
  cases hf1 : f₁ ⟨n, hn⟩ <;> cases hf2 : f₂ ⟨n, hn⟩ <;> simp_all

/-- **Strict Set-Theoretic Disjointness from Module #63's `Ω_sparse`**:
For every `K ≥ 2`, EVERY word `g` in `InOmegaStaircase34 K` lies strictly outside Module #63's
`Ω_sparse` (`Ω_{staircase, 34}(K) ∩ Ω_sparse(K) = ∅`): at scale `m = 0`, `n₃ ∈ [16384, 32768) =
[4 ^ 7, 2 * 4 ^ 7)` satisfies `g n₃ = K + 1 ≠ K`. -/
theorem omegaStaircase34_disjoint_from_omegaSparse {K : ℕ} (hK : 2 ≤ K)
    {g : ℕ → ℕ} (hg : InOmegaStaircase34 K g) :
    ¬ (∀ k n, 4 ^ (k + 1) ≤ n → n < 2 * 4 ^ (k + 1) → g n = K) := by
  intro hsp
  have hg_geK : ∀ n, K ≤ g n := fun n => by rcases hg.1 n with h | h <;> omega
  have hg_leK1 : ∀ n, g n ≤ K + 1 := fun n => by rcases hg.1 n with h | h <;> omega
  have hst := hg.2 0
  dsimp only at hst
  set S := stair34Start 0
  set n₀ := S + 1
  set T₀ := gapPos g n₀
  set d₁ := stair34D1 K T₀
  set d₂ := stair34D2 K T₀
  set d₃ := stair34D3 K T₀
  set d₄ := stair34D4 K T₀
  set n₁ := n₀ + d₁
  set n₂ := n₁ + d₂
  set n₃ := n₂ + d₃
  have hT_lo : K * n₀ ≤ T₀ := gapPos_ge_mul hg_geK n₀
  have hT_hi : T₀ ≤ (K + 1) * n₀ := gapPos_le_mul hg_leK1 n₀
  have hgb := stair34_geom_bounds (K := K) (m := 0) (T₀ := T₀) hK hT_lo hT_hi
  dsimp only at hgb
  have hS0 : S = 10000 := rfl
  have hK1_le : 2 * (K + 1) ≤ 3 * K := by omega
  have hd1_le : 1000 * K * d₁ ≤ 300 * T₀ := Nat.mul_div_le (300 * T₀) (1000 * K)
  have hd1_gt : 300 * T₀ < 1000 * K * (d₁ + 1) := by
    have hlt := Nat.lt_div_mul_add (a := 300 * T₀) (by omega : 0 < 1000 * K)
    change 300 * T₀ < d₁ * (1000 * K) + 1000 * K at hlt; linarith
  have hd2_le : 1000 * (K + 1) * d₂ ≤ 300 * stair34T1 K T₀ :=
    Nat.mul_div_le (300 * stair34T1 K T₀) (1000 * (K + 1))
  have hd2_gt : 300 * stair34T1 K T₀ < 1000 * (K + 1) * (d₂ + 1) := by
    have hlt := Nat.lt_div_mul_add (a := 300 * stair34T1 K T₀) (by omega : 0 < 1000 * (K + 1))
    change 300 * stair34T1 K T₀ < d₂ * (1000 * (K + 1)) + 1000 * (K + 1) at hlt; linarith
  have hd3_le : 1000 * K * d₃ ≤ 300 * stair34T2 K T₀ :=
    Nat.mul_div_le (300 * stair34T2 K T₀) (1000 * K)
  have hd3_gt : 300 * stair34T2 K T₀ < 1000 * K * (d₃ + 1) := by
    have hlt := Nat.lt_div_mul_add (a := 300 * stair34T2 K T₀) (by omega : 0 < 1000 * K)
    change 300 * stair34T2 K T₀ < d₃ * (1000 * K) + 1000 * K at hlt; linarith
  have hT1_lo : 1299 * T₀ ≤ 1000 * stair34T1 K T₀ := hgb.2.2.1.1
  have hT1_hi : 1000 * stair34T1 K T₀ ≤ 1301 * T₀ := hgb.2.2.1.2
  have hT2_lo : 1299 * stair34T1 K T₀ ≤ 1000 * stair34T2 K T₀ := hgb.2.2.2.1.1
  have hT2_hi : 1000 * stair34T2 K T₀ ≤ 1301 * stair34T1 K T₀ := hgb.2.2.2.1.2
  -- Bounds on d₁, d₂, d₃ (using Nat.lt_of_mul_lt_mul_left / Nat.le_of_mul_le_mul_left for instant checking)
  have hd1_lo : 2999 ≤ d₁ := by
    have hmul : K * (300 * n₀) < K * (1000 * (d₁ + 1)) := by
      calc K * (300 * n₀) = 300 * (K * n₀) := by ring
        _ ≤ 300 * T₀ := Nat.mul_le_mul_left 300 hT_lo
        _ < 1000 * K * (d₁ + 1) := hd1_gt
        _ = K * (1000 * (d₁ + 1)) := by ring
    have := Nat.lt_of_mul_lt_mul_left hmul
    omega
  have hd1_hi : d₁ ≤ 4501 := by
    have hmul : K * (2000 * d₁) ≤ K * (900 * n₀) := by
      calc K * (2000 * d₁) = 2 * (1000 * K * d₁) := by ring
        _ ≤ 2 * (300 * T₀) := Nat.mul_le_mul_left 2 hd1_le
        _ ≤ 2 * (300 * ((K + 1) * n₀)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 300 hT_hi)
        _ = 300 * (2 * (K + 1)) * n₀ := by ring
        _ ≤ 300 * (3 * K) * n₀ :=
            Nat.mul_le_mul_right n₀ (Nat.mul_le_mul_left 300 hK1_le)
        _ = K * (900 * n₀) := by ring
    have := Nat.le_of_mul_le_mul_left hmul (by omega)
    omega
  have hd2_lo : 2597 ≤ d₂ := by
    have hmul : K * (2 * 300 * 1299 * n₀) < K * (3000000 * (d₂ + 1)) := by
      calc K * (2 * 300 * 1299 * n₀) = 2 * 300 * 1299 * (K * n₀) := by ring
        _ ≤ 2 * 300 * 1299 * T₀ := Nat.mul_le_mul_left _ hT_lo
        _ = 2 * 300 * (1299 * T₀) := by ring
        _ ≤ 2 * 300 * (1000 * stair34T1 K T₀) := Nat.mul_le_mul_left _ hT1_lo
        _ = 2000 * (300 * stair34T1 K T₀) := by ring
        _ < 2000 * (1000 * (K + 1) * (d₂ + 1)) := Nat.mul_lt_mul_of_pos_left hd2_gt (by omega)
        _ = 1000000 * (2 * (K + 1)) * (d₂ + 1) := by ring
        _ ≤ 1000000 * (3 * K) * (d₂ + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK1_le)
        _ = K * (3000000 * (d₂ + 1)) := by ring
    have := Nat.lt_of_mul_lt_mul_left hmul
    omega
  have hd2_hi : d₂ ≤ 3904 := by
    have hmul : (K + 1) * (1000000 * d₂) ≤ (K + 1) * (300 * 1301 * n₀) := by
      calc (K + 1) * (1000000 * d₂) = 1000 * (1000 * (K + 1) * d₂) := by ring
        _ ≤ 1000 * (300 * stair34T1 K T₀) := Nat.mul_le_mul_left _ hd2_le
        _ = 300 * (1000 * stair34T1 K T₀) := by ring
        _ ≤ 300 * (1301 * T₀) := Nat.mul_le_mul_left _ hT1_hi
        _ ≤ 300 * (1301 * ((K + 1) * n₀)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT_hi)
        _ = (K + 1) * (300 * 1301 * n₀) := by ring
    have := Nat.le_of_mul_le_mul_left hmul (by omega)
    omega
  have hd3_lo : 5060 ≤ d₃ := by
    have hmul : K * (300 * 1299 * 1299 * n₀) < K * (1000000000 * (d₃ + 1)) := by
      calc K * (300 * 1299 * 1299 * n₀) = 300 * 1299 * 1299 * (K * n₀) := by ring
        _ ≤ 300 * 1299 * 1299 * T₀ := Nat.mul_le_mul_left _ hT_lo
        _ = 300 * 1299 * (1299 * T₀) := by ring
        _ ≤ 300 * 1299 * (1000 * stair34T1 K T₀) := Nat.mul_le_mul_left _ hT1_lo
        _ = 300000 * (1299 * stair34T1 K T₀) := by ring
        _ ≤ 300000 * (1000 * stair34T2 K T₀) := Nat.mul_le_mul_left _ hT2_lo
        _ = 1000000 * (300 * stair34T2 K T₀) := by ring
        _ < 1000000 * (1000 * K * (d₃ + 1)) := Nat.mul_lt_mul_of_pos_left hd3_gt (by omega)
        _ = K * (1000000000 * (d₃ + 1)) := by ring
    have := Nat.lt_of_mul_lt_mul_left hmul
    omega
  have hd3_hi : d₃ ≤ 7618 := by
    have hmul : K * (2000000000 * d₃) ≤ K * (3 * 300 * 1301 * 1301 * n₀) := by
      calc K * (2000000000 * d₃) = 2000000 * (1000 * K * d₃) := by ring
        _ ≤ 2000000 * (300 * stair34T2 K T₀) := Nat.mul_le_mul_left _ hd3_le
        _ = 2 * 300 * 1000 * (1000 * stair34T2 K T₀) := by ring
        _ ≤ 2 * 300 * 1000 * (1301 * stair34T1 K T₀) := Nat.mul_le_mul_left _ hT2_hi
        _ = 2 * 300 * 1301 * (1000 * stair34T1 K T₀) := by ring
        _ ≤ 2 * 300 * 1301 * (1301 * T₀) := Nat.mul_le_mul_left _ hT1_hi
        _ ≤ 2 * 300 * 1301 * (1301 * ((K + 1) * n₀)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT_hi)
        _ = 300 * 1301 * 1301 * (2 * (K + 1)) * n₀ := by ring
        _ ≤ 300 * 1301 * 1301 * (3 * K) * n₀ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK1_le)
        _ = K * (3 * 300 * 1301 * 1301 * n₀) := by ring
    have := Nat.le_of_mul_le_mul_left hmul (by omega)
    omega
  have hn3_lo : 4 ^ (6 + 1) ≤ n₃ := by omega
  have hn3_hi : n₃ < 2 * 4 ^ (6 + 1) := by omega
  have hgn3_K1 : g n₃ = K + 1 := hst.2.2.2.2.1 n₃ le_rfl (by omega)
  have hgn3_K : g n₃ = K := hsp 6 n₃ hn3_lo hn3_hi
  omega

/-- **Strict Set-Theoretic Disjointness from Module #67's `Ω_{staircase, 2}`**:
For every `K`, EVERY word `g` in `InOmegaStaircase34 K` lies strictly outside Module #67's
`Ω_{staircase, 2}` (`Ω_{staircase, 34}(K) ∩ Ω_{staircase, 2}(K) = ∅`): Module #67's
`InOmegaStaircase2 K` requires `∀ m, g (10000 * 1000 ^ m) = K`, whereas `InOmegaStaircase34 K`
forces `g (10000 * 1000 ^ 0) = g 10000 = K + 1 ≠ K`. -/
theorem omegaStaircase34_disjoint_from_omegaStaircase2 {K : ℕ}
    {g : ℕ → ℕ} (hg : InOmegaStaircase34 K g) :
    ¬ (∀ m : ℕ, g (10000 * 1000 ^ m) = K) := by
  intro h2
  have hst := hg.2 0
  have h0 : g 10000 = K + 1 := hst.1
  have h0' : g 10000 = K := by simpa using h2 0
  omega

end SparseFamily129Geom130Exclusion

#print axioms SparseFamily129Geom130Exclusion.c_fam_l1_norm
#print axioms SparseFamily129Geom130Exclusion.c_fam_linf_norm
#print axioms SparseFamily129Geom130Exclusion.family129_interior_sum_zero
#print axioms SparseFamily129Geom130Exclusion.family129_cancel_rat
#print axioms SparseFamily129Geom130Exclusion.family129_exact_v2_nonzero
#print axioms SparseFamily129Geom130Exclusion.family129_no_rational_value
#print axioms SparseFamily129Geom130Exclusion.two_gap_telescoping_identity
#print axioms SparseFamily129Geom130Exclusion.two_gap_orbit_to_alt_series
#print axioms SparseFamily129Geom130Exclusion.family129_gap_word_no_rational_orbit
#print axioms SparseFamily129Geom130Exclusion.family129_gap_word_no_positive_orbit
#print axioms SparseFamily129Geom130Exclusion.family129_KK1_no_rational_orbit
#print axioms SparseFamily129Geom130Exclusion.family129_KK1_no_positive_orbit
#print axioms SparseFamily129Geom130Exclusion.local_geom130_admissible
#print axioms SparseFamily129Geom130Exclusion.local_geom130_zero_log_growth
#print axioms SparseFamily129Geom130Exclusion.geom_130_no_rational_value
#print axioms SparseFamily129Geom130Exclusion.geom130_canonical_no_rational_value
#print axioms SparseFamily129Geom130Exclusion.geom_130_no_rational_orbit
#print axioms SparseFamily129Geom130Exclusion.geom_130_no_positive_orbit
#print axioms SparseFamily129Geom130Exclusion.stair34BlockedIndices_scale_bound
#print axioms SparseFamily129Geom130Exclusion.stair34BlockedIndices_card_bound
#print axioms SparseFamily129Geom130Exclusion.stair34FreeIndices_card_ge
#print axioms SparseFamily129Geom130Exclusion.stair34FreeIndices_card_at_scale
#print axioms SparseFamily129Geom130Exclusion.omegaStaircase34_no_rational_orbit
#print axioms SparseFamily129Geom130Exclusion.omegaStaircase34_no_positive_orbit
#print axioms SparseFamily129Geom130Exclusion.omegaStaircase34_exponential_prefixes
#print axioms SparseFamily129Geom130Exclusion.omegaStaircase34_disjoint_from_omegaSparse
#print axioms SparseFamily129Geom130Exclusion.omegaStaircase34_disjoint_from_omegaStaircase2
