import Mathlib

/-!
# GA-1 Golden-Ratio Tschakaloff Padé 2-Adic Irrationality & `V_sqrt_balanced` Exclusion (Module #59)

100% elementary, zero-`sorry`, zero-Subspace-Theorem Lean 4 proof of the **Golden-Ratio
Tschakaloff Padé** 2-adic irrationality and effective finite-scale height lower bound theorem,
and **100% unconditional exclusion of `V_sqrt_balanced` from ALL positive `3/2`-orbits AND
ALL `ℤ_{(2)}`-rational orbits for EVERY `K ≥ 1`**:

1. **Section 1 — Exact 2-Adic Telescoping Identity & `V_sqrt_balanced` Definition:**
   - `alphaGap`, `cK_const`, `cK_const_eq`, `cK_const_ne_zero`.
   - `gap_word_telescoping_identity`: Exact finite rational telescoping identity for any
     alternating `{K, K + 1}` gap word with run-transition indices `x : ℕ → ℕ`.
   - Concrete `{K, K + 1}` gap word `vSqrtBalancedT K`, `vSqrtBalancedEps K` with run lengths
     `r (2 * j) = (K + 1) * (2 * j + 1)` (gap `K`) and `r (2 * j + 1) = K * (2 * j + 2)`
     (gap `K + 1`), proving `vSqrtBalanced_is_gap_word` and `vSqrtBalanced_transition_times`:
     `vSqrtBalancedT K (vSqrtBalancedX K k) = K * (K + 1) * (k * (k + 1) / 2)`.

2. **Section 2 — `q`-Binomial Coefficients & Asymmetric Tschakaloff Padé Identity:**
   - Division-free recursive `qBinom` via `q`-Pascal, proving `qBinom_nonneg`,
     `qBinom_eq_zero_of_gt`, `qBinom_thm`, `qBinom_denom_bound`, and `qBinom_real_upper_bound`
     (`qBinom q n j ≤ 20` for all `0 ≤ q ≤ 2 / 3`, zero `exp`/`log`).
   - Asymmetric Padé approximants `padeP`, `padeQ` and partial sum `tschakaloffPartialSum`,
     proving `tschakaloff_pade_vanishing_and_remainder`.

3. **Section 3 — Cleared Denominators, Archimedean Bounds, & Exact 2-Adic Valuation:**
   - At golden-ratio degrees `d₁ = 3 * k`, `d₂ = 5 * k` (`k ≥ 1`), clearing `3`-exponent
     `D_exp M k = M * (17 * k ^ 2 + 4 * k)` and exact remainder 2-adic valuation
     `V_exp M k = M * ((55 * k ^ 2 + 21 * k + 2) / 2)`.
   - Integer Padé approximants `P_int M k`, `Q_int M k` with `Odd (P_int M k)`,
     `|P_int M k| ≤ 60 * 3 ^ (D_exp M k)`, `|Q_int M k| ≤ 180 * 3 ^ (D_exp M k)`,
     exact 2-adic valuation of the remainder, and Padé determinant non-vanishing
     `tschakaloff_pade_det_ne_zero`.

4. **Section 4 — Main Public Theorems:**
   - `tschakaloff_pade_2adic_irrational`: Unconditional 2-adic irrationality of `T_q(-q)` at
     `q = (2 / 3) ^ M` for EVERY `M ≥ 1` (zero real logarithms via `2 ^ 55 > 2 * 3 ^ 34`).
   - `tschakaloff_pade_effective_height_bound`: Effective finite-scale height lower bound
     `(2 : ℝ) ^ (V_exp M k) ≤ ((|a| + (b : ℤ) : ℤ) : ℝ) * 180 * (3 : ℝ) ^ (D_exp M (k + 1))`.
   - `vSqrtBalanced_no_rational_orbit`: Unconditional exclusion of `vSqrtBalancedEps K` from
     ALL `ℤ_{(2)}`-rational orbits (`Odd q`) for EVERY `K ≥ 1`.
   - `vSqrtBalanced_no_positive_orbit`: Immediate corollary excluding `vSqrtBalancedEps K` from
     ALL positive `3/2`-orbits for EVERY `K ≥ 1`.
-/

namespace TschakaloffGoldenRatioPade

open scoped BigOperators

/-! ## Section 1: Exact 2-Adic Telescoping Identity & `V_sqrt_balanced` Definition -/

/-- Exact rational geometric-series constant for a constant-gap `g` block:
`alphaGap g = -3^(g - 1) / (3^g - 2^g)`. -/
def alphaGap (g : ℕ) : ℚ :=
  -((3 : ℚ) ^ (g - 1)) / ((3 : ℚ) ^ g - (2 : ℚ) ^ g)

/-- Alternating-block jump constant `c_K = alphaGap (K + 1) - alphaGap K`. -/
def cK_const (K : ℕ) : ℚ :=
  alphaGap (K + 1) - alphaGap K

private lemma three_pow_sub_two_pow_pos {g : ℕ} (hg : 1 ≤ g) :
    (0 : ℚ) < (3 : ℚ) ^ g - (2 : ℚ) ^ g := by
  have hlt : (2 : ℚ) ^ g < (3 : ℚ) ^ g := by
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  linarith

private lemma three_pow_sub_two_pow_ne_zero {g : ℕ} (hg : 1 ≤ g) :
    ((3 : ℚ) ^ g - (2 : ℚ) ^ g) ≠ 0 :=
  ne_of_gt (three_pow_sub_two_pow_pos hg)

/-- Closed form for `cK_const K` for `1 ≤ K`. -/
theorem cK_const_eq {K : ℕ} (hK : 1 ≤ K) :
    cK_const K =
      ((2 : ℚ) ^ K * (3 : ℚ) ^ (K - 1)) /
        (((3 : ℚ) ^ K - (2 : ℚ) ^ K) * ((3 : ℚ) ^ (K + 1) - (2 : ℚ) ^ (K + 1))) := by
  unfold cK_const alphaGap
  have h1 : ((3 : ℚ) ^ K - (2 : ℚ) ^ K) ≠ 0 := three_pow_sub_two_pow_ne_zero hK
  have h2 : ((3 : ℚ) ^ (K + 1) - (2 : ℚ) ^ (K + 1)) ≠ 0 :=
    three_pow_sub_two_pow_ne_zero (by omega)
  have hpow : (3 : ℚ) ^ K = (3 : ℚ) ^ (K - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel hK]
  have hpow1 : (3 : ℚ) ^ (K + 1) = (3 : ℚ) ^ (K - 1) * 9 := by
    rw [pow_succ, hpow]
    ring
  have hpow2 : (2 : ℚ) ^ (K + 1) = (2 : ℚ) ^ K * 2 := by
    rw [pow_succ]
  rw [Nat.add_sub_cancel]
  field_simp [h1, h2]
  rw [hpow, hpow1, hpow2]
  ring

/-- `cK_const K` is nonzero for every `1 ≤ K`. -/
theorem cK_const_ne_zero {K : ℕ} (hK : 1 ≤ K) : cK_const K ≠ 0 := by
  rw [cK_const_eq hK]
  have hnum : (0 : ℚ) < (2 : ℚ) ^ K * (3 : ℚ) ^ (K - 1) := by positivity
  have hden : (0 : ℚ) <
      ((3 : ℚ) ^ K - (2 : ℚ) ^ K) * ((3 : ℚ) ^ (K + 1) - (2 : ℚ) ^ (K + 1)) :=
    mul_pos (three_pow_sub_two_pow_pos hK) (three_pow_sub_two_pow_pos (by omega))
  exact ne_of_gt (div_pos hnum hden)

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
  have h3g : (3 : ℚ) ^ g ≠ 0 := pow_ne_zero g (by norm_num)
  have h3sub : (3 : ℚ) ^ g - (2 : ℚ) ^ g ≠ 0 := three_pow_sub_two_pow_ne_zero hg
  have h1sub : 1 - (2 / 3 : ℚ) ^ g ≠ 0 := sub_ne_zero.mpr hr.symm
  have hpow : (3 : ℚ) ^ g = (3 : ℚ) ^ (g - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel hg]
  have hdiv : (2 / 3 : ℚ) ^ g = (2 : ℚ) ^ g / (3 : ℚ) ^ g := div_pow 2 3 g
  rw [hdiv] at h1sub ⊢
  field_simp [h3g, h3sub, h1sub]
  rw [hpow]
  ring

private lemma block_T_formula {T : ℕ → ℕ} {a b g : ℕ} (hg : 1 ≤ g)
    (hstep : ∀ n, a ≤ n → n < b → T (n + 1) - T n = g) :
    ∀ i, i ≤ b - a → T (a + i) = T a + i * g := by
  intro i hi
  induction i with
  | zero => simp
  | succ j ih =>
    have hj : j ≤ b - a := by omega
    have hlt : a + j < b := by omega
    have hle : a ≤ a + j := by omega
    have hdiff := hstep (a + j) hle hlt
    have hadd : T (a + j + 1) = T (a + j) + g := by omega
    have hih := ih hj
    rw [show a + (j + 1) = a + j + 1 by omega, hadd, hih]
    ring

private lemma block_sum_identity {T : ℕ → ℕ} {a b g : ℕ} (hab : a ≤ b) (hg : 1 ≤ g)
    (hstep : ∀ n, a ≤ n → n < b → T (n + 1) - T n = g) :
    -(1 / 3 : ℚ) * (∑ n ∈ Finset.Ico a b, (2 / 3 : ℚ) ^ (T n)) =
      alphaGap g * ((2 / 3 : ℚ) ^ (T a) - (2 / 3 : ℚ) ^ (T b)) := by
  have hT := block_T_formula hg hstep
  have hsum : ∑ n ∈ Finset.Ico a b, (2 / 3 : ℚ) ^ (T n) =
      (2 / 3 : ℚ) ^ (T a) * ∑ i ∈ Finset.range (b - a), ((2 / 3 : ℚ) ^ g) ^ i := by
    rw [Finset.mul_sum]
    have hbij : ∑ n ∈ Finset.Ico a b, (2 / 3 : ℚ) ^ (T n) =
        ∑ i ∈ Finset.range (b - a), (2 / 3 : ℚ) ^ (T (a + i)) := by
      refine Finset.sum_nbij (fun n => n - a) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Ico] at hn
        simp only [Finset.mem_range]
        omega
      · intro n₁ hn₁ n₂ hn₂ h
        simp only [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
        dsimp only at h
        omega
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_range] at hi
        refine ⟨a + i, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Ico]
          omega
        · dsimp only
          omega
      · intro n hn
        simp only [Finset.mem_Ico] at hn
        rw [Nat.add_sub_cancel' hn.1]
    rw [hbij]
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [hT i (by omega), pow_add, ← pow_mul, mul_comm g i]
  rw [hsum, ← mul_assoc, mul_comm (-(1 / 3 : ℚ)), mul_assoc, geom_block_sum hg]
  have hTb : T b = T a + (b - a) * g := by
    have := hT (b - a) le_rfl
    rwa [Nat.add_sub_cancel' hab] at this
  rw [hTb, pow_add, ← pow_mul, mul_comm g (b - a)]
  ring

private lemma alternating_gap_formula {K : ℕ} {g : ℕ → ℕ}
    (hg : ∀ k, g k = K ∨ g k = K + 1) (halt : ∀ k, g (k + 1) ≠ g k) :
    ∀ k, (g 0 = K → g k = if k % 2 = 0 then K else K + 1) ∧
         (g 0 = K + 1 → g k = if k % 2 = 0 then K + 1 else K) := by
  intro k
  induction k with
  | zero =>
    constructor <;> intro h <;> simp [h]
  | succ j ih =>
    constructor
    · intro h0
      have hj := ih.1 h0
      have hne := halt j
      rcases hg (j + 1) with h1 | h1 <;>
        (by_cases hmod : j % 2 = 0 <;> simp [hmod] at hj <;> split_ifs <;> omega)
    · intro h0
      have hj := ih.2 h0
      have hne := halt j
      rcases hg (j + 1) with h1 | h1 <;>
        (by_cases hmod : j % 2 = 0 <;> simp [hmod] at hj <;> split_ifs <;> omega)

private lemma alternating_alpha_diff {K : ℕ} {g : ℕ → ℕ}
    (hg : ∀ k, g k = K ∨ g k = K + 1) (halt : ∀ k, g (k + 1) ≠ g k) (k : ℕ) :
    alphaGap (g (k + 1)) - alphaGap (g k) =
      (if g 0 = K then (-1 : ℚ) else 1) * cK_const K * (-1 : ℚ) ^ (k + 1) := by
  have hform := alternating_gap_formula hg halt
  rcases hg 0 with h0 | h0
  · have h1 := (hform k).1 h0
    have h2 := (hform (k + 1)).1 h0
    have hK : (if g 0 = K then (-1 : ℚ) else 1) = -1 := by simp [h0]
    rw [hK]
    by_cases hmod : k % 2 = 0
    · have hmod1 : (k + 1) % 2 = 1 := by omega
      have hpow : (-1 : ℚ) ^ (k + 1) = -1 := by
        obtain ⟨r, hr⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
        rw [hr, pow_succ, pow_mul]
        norm_num
      simp only [hmod, ↓reduceIte, hmod1, one_ne_zero] at h1 h2
      rw [h1, h2, hpow]
      unfold cK_const
      ring
    · have hmod1 : (k + 1) % 2 = 0 := by omega
      have hpow : (-1 : ℚ) ^ (k + 1) = 1 := by
        obtain ⟨r, hr⟩ : ∃ r, k + 1 = 2 * r := ⟨(k + 1) / 2, by omega⟩
        rw [hr, pow_mul]
        norm_num
      simp only [hmod, ↓reduceIte, hmod1] at h1 h2
      rw [h1, h2, hpow]
      unfold cK_const
      ring
  · have h1 := (hform k).2 h0
    have h2 := (hform (k + 1)).2 h0
    have hK : (if g 0 = K then (-1 : ℚ) else 1) = 1 := by
      have : g 0 ≠ K := by omega
      simp [this]
    rw [hK]
    by_cases hmod : k % 2 = 0
    · have hmod1 : (k + 1) % 2 = 1 := by omega
      have hpow : (-1 : ℚ) ^ (k + 1) = -1 := by
        obtain ⟨r, hr⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
        rw [hr, pow_succ, pow_mul]
        norm_num
      simp only [hmod, ↓reduceIte, hmod1, one_ne_zero] at h1 h2
      rw [h1, h2, hpow]
      unfold cK_const
      ring
    · have hmod1 : (k + 1) % 2 = 0 := by omega
      have hpow : (-1 : ℚ) ^ (k + 1) = 1 := by
        obtain ⟨r, hr⟩ : ∃ r, k + 1 = 2 * r := ⟨(k + 1) / 2, by omega⟩
        rw [hr, pow_mul]
        norm_num
      simp only [hmod, ↓reduceIte, hmod1] at h1 h2
      rw [h1, h2, hpow]
      unfold cK_const
      ring

/-- **Exact 2-Adic Telescoping Identity** for any alternating `{K, K + 1}` gap word with
strictly increasing run-transition indices `x : ℕ → ℕ`. -/
theorem gap_word_telescoping_identity {K : ℕ} (hK : 1 ≤ K)
    {T x g : ℕ → ℕ} (hT0 : T 0 = 0) (hx0 : x 0 = 0)
    (hx_mono : StrictMono x)
    (hg : ∀ k, g k = K ∨ g k = K + 1)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k) :
    ∀ m : ℕ,
      -(1 / 3 : ℚ) * (∑ n ∈ Finset.range (x m), ((2 / 3 : ℚ) ^ (T n))) =
        alphaGap (g 0) +
          (if g 0 = K then (-1 : ℚ) else 1) * cK_const K *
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
      have hdiff := alternating_alpha_diff hg halt j
      simp only [Nat.add_sub_cancel]
      linear_combination (2 / 3 : ℚ) ^ (T (x (j + 1))) * hdiff

/-- Run lengths of the balanced `√N`-variation `{K, K + 1}` gap word `V_sqrt_balanced`:
`r (2*j) = (K + 1) * (2*j + 1)` (gap `K`) and `r (2*j + 1) = K * (2*j + 2)` (gap `K + 1`). -/
def vSqrtBalancedRunLen (K k : ℕ) : ℕ :=
  if k % 2 = 0 then (K + 1) * (k + 1) else K * (k + 1)

/-- Alternating block gap of `V_sqrt_balanced`: `K` on even blocks, `K + 1` on odd blocks. -/
def vSqrtBalancedGap (K k : ℕ) : ℕ :=
  if k % 2 = 0 then K else K + 1

/-- Run-transition indices `x k` of `V_sqrt_balanced`. -/
def vSqrtBalancedX (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => vSqrtBalancedX K k + vSqrtBalancedRunLen K k

/-- Unique block index containing step `n`. -/
def vSqrtBalancedBlock (K n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k => vSqrtBalancedX K (k + 1) ≤ n)).card

/-- `1`-positions `T n` of `V_sqrt_balanced`. -/
def vSqrtBalancedT (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => vSqrtBalancedT K n + vSqrtBalancedGap K (vSqrtBalancedBlock K n)

/-- Binary itinerary `ε t ∈ {0, 1}` of `V_sqrt_balanced`. -/
def vSqrtBalancedEps (K t : ℕ) : ℕ :=
  if ∃ n ≤ t, vSqrtBalancedT K n = t then 1 else 0

lemma vSqrtBalancedX_strictMono {K : ℕ} (hK : 1 ≤ K) : StrictMono (vSqrtBalancedX K) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  simp only [vSqrtBalancedX, vSqrtBalancedRunLen]
  split_ifs <;> nlinarith

private lemma vSqrtBalancedX_ge_id {K : ℕ} (hK : 1 ≤ K) : ∀ k, k ≤ vSqrtBalancedX K k := by
  intro k
  induction k with
  | zero => simp [vSqrtBalancedX]
  | succ j ih =>
    have hlt : vSqrtBalancedX K j < vSqrtBalancedX K (j + 1) :=
      vSqrtBalancedX_strictMono hK (Nat.lt_succ_self j)
    omega

lemma vSqrtBalancedBlock_eq {K k n : ℕ} (hK : 1 ≤ K)
    (hlo : vSqrtBalancedX K k ≤ n) (hhi : n < vSqrtBalancedX K (k + 1)) :
    vSqrtBalancedBlock K n = k := by
  unfold vSqrtBalancedBlock
  have hmono := vSqrtBalancedX_strictMono hK
  have hge := vSqrtBalancedX_ge_id hK
  have hset : (Finset.range (n + 1)).filter (fun j => vSqrtBalancedX K (j + 1) ≤ n) =
      Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨_, hle⟩
      by_contra hnot
      push Not at hnot
      have : k + 1 ≤ j + 1 := by omega
      have h1 : vSqrtBalancedX K (k + 1) ≤ vSqrtBalancedX K (j + 1) := hmono.monotone this
      omega
    · intro hj
      have h1 : j + 1 ≤ k := by omega
      have h2 : vSqrtBalancedX K (j + 1) ≤ vSqrtBalancedX K k := hmono.monotone h1
      have h3 : k ≤ vSqrtBalancedX K k := hge k
      exact ⟨by omega, by omega⟩
  rw [hset, Finset.card_range]

/-- `vSqrtBalancedT K` is a valid `{K, K + 1}` gap word with `T 0 = 0`. -/
theorem vSqrtBalanced_is_gap_word {K : ℕ} :
    vSqrtBalancedT K 0 = 0 ∧
      ∀ n, vSqrtBalancedT K (n + 1) - vSqrtBalancedT K n = K ∨
           vSqrtBalancedT K (n + 1) - vSqrtBalancedT K n = K + 1 := by
  refine ⟨rfl, ?_⟩
  intro n
  simp only [vSqrtBalancedT, Nat.add_sub_cancel_left, vSqrtBalancedGap]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact transition times of `V_sqrt_balanced`:
`vSqrtBalancedT K (vSqrtBalancedX K k) = K * (K + 1) * (k * (k + 1) / 2)`. -/
theorem vSqrtBalanced_transition_times {K : ℕ} (hK : 1 ≤ K) :
    ∀ k, vSqrtBalancedT K (vSqrtBalancedX K k) = K * (K + 1) * (k * (k + 1) / 2) := by
  intro k
  induction k with
  | zero =>
    simp [vSqrtBalancedX, vSqrtBalancedT]
  | succ j ih =>
    have hstep : ∀ n, vSqrtBalancedX K j ≤ n → n < vSqrtBalancedX K (j + 1) →
        vSqrtBalancedT K (n + 1) - vSqrtBalancedT K n = vSqrtBalancedGap K j := by
      intro n hlo hhi
      simp only [vSqrtBalancedT, Nat.add_sub_cancel_left]
      rw [vSqrtBalancedBlock_eq hK hlo hhi]
    have hg : 1 ≤ vSqrtBalancedGap K j := by
      unfold vSqrtBalancedGap
      split_ifs <;> omega
    have hT := block_T_formula hg hstep
    have hle : vSqrtBalancedX K j ≤ vSqrtBalancedX K (j + 1) :=
      le_of_lt (vSqrtBalancedX_strictMono hK (Nat.lt_succ_self j))
    have hval := hT (vSqrtBalancedX K (j + 1) - vSqrtBalancedX K j) le_rfl
    rw [Nat.add_sub_cancel' hle] at hval
    have hdiff : vSqrtBalancedX K (j + 1) - vSqrtBalancedX K j = vSqrtBalancedRunLen K j := by
      simp [vSqrtBalancedX]
    rw [hval, ih, hdiff]
    have hprod : vSqrtBalancedRunLen K j * vSqrtBalancedGap K j = K * (K + 1) * (j + 1) := by
      unfold vSqrtBalancedRunLen vSqrtBalancedGap
      split_ifs <;> ring
    rw [hprod, ← mul_add]
    congr 1
    have htri : (j + 1) * (j + 2) / 2 = j * (j + 1) / 2 + (j + 1) := by
      have heven : 2 ∣ j * (j + 1) := Nat.even_mul_succ_self j |>.two_dvd
      obtain ⟨t, ht⟩ := heven
      have h1 : (j + 1) * (j + 2) = 2 * (t + (j + 1)) := by
        nlinarith
      rw [ht, h1]
      omega
    exact htri.symm

/-! ## Section 2: `q`-Binomial Coefficients & Asymmetric Tschakaloff Padé Identity -/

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
              exact Nat.even_mul_succ_self r |>.two_dvd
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
              exact Nat.even_mul_succ_self r |>.two_dvd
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

/-- Finite partial sum `S_N(q) = ∑_{m=0}^N q^(m*(m-1)/2) * (-q)^m` of the Tschakaloff series
`T_q(-q)` at `q = (2 / 3) ^ M`. -/
def tschakaloffPartialSum (M N : ℕ) : ℚ :=
  let q : ℚ := (2 / 3 : ℚ) ^ M
  ∑ m ∈ Finset.range (N + 1), q ^ (m * (m - 1) / 2) * (-q) ^ m

/-- Numerator-like Padé polynomial evaluated at `z = -q` (`q = (2 / 3) ^ M`). -/
def padeP (M d₁ d₂ : ℕ) : ℚ :=
  let q : ℚ := (2 / 3 : ℚ) ^ M
  ∑ j ∈ Finset.range (d₁ + 1), q ^ (j * (d₂ + 1)) * qBinom q d₁ j

/-- Denominator-like Padé polynomial evaluated at `z = -q` (`q = (2 / 3) ^ M`). -/
def padeQ (M d₁ d₂ : ℕ) : ℚ :=
  let q : ℚ := (2 / 3 : ℚ) ^ M
  ∑ m ∈ Finset.range (d₂ + 1),
    (∑ j ∈ Finset.range (min (d₁ + 1) (m + 1)),
      (-1 : ℚ) ^ j * q ^ (j * d₂) * qBinom q d₁ j * q ^ ((m - j) * (m - j - 1) / 2)) * (-q) ^ m

/-- Truncation cross-terms of `padeP M d₁ d₂ * tschakaloffPartialSum M N` of total degree
`m ∈ [N + 1, N + d₁]`. -/
def padeTailCrossTerms (M d₁ d₂ N : ℕ) : ℚ :=
  let q : ℚ := (2 / 3 : ℚ) ^ M
  ∑ m ∈ Finset.Icc (N + 1) (N + d₁),
    (∑ j ∈ Finset.Icc (m - N) d₁,
      (-1 : ℚ) ^ j * q ^ (j * d₂) * qBinom q d₁ j * q ^ ((m - j) * (m - j - 1) / 2)) * (-q) ^ m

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
    · have hexp : ((d₂ + 1 + (m - (d₂ + 1)) : ℕ) : ℤ) - (m : ℤ) = 0 := by omega
      have : (d₂ + 1 + ((m - (d₂ + 1) : ℕ) : ℤ) - (m : ℤ)) = 0 := by omega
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

/-- **Asymmetric Tschakaloff Padé Vanishing & Exact Remainder Identity**:
For `q = (2 / 3) ^ M`, `1 ≤ d₁ ≤ d₂`, and `N ≥ d₁ + d₂ + 1`, the coefficients of `(-q)^m`
in `padeP M d₁ d₂ * tschakaloffPartialSum M N - padeQ M d₁ d₂` vanish identically for
`0 ≤ m ≤ d₁ + d₂`, leaving the exact remainder sum over `m ∈ [d₁ + d₂ + 1, N]` plus the
truncation cross-terms of degree `> N`. -/
theorem tschakaloff_pade_vanishing_and_remainder (M d₁ d₂ N : ℕ)
    (hd₁₂ : d₁ ≤ d₂) (hN : d₁ + d₂ + 1 ≤ N) :
    let q : ℚ := (2 / 3 : ℚ) ^ M
    padeP M d₁ d₂ * tschakaloffPartialSum M N - padeQ M d₁ d₂ =
      (∑ m ∈ Finset.Icc (d₁ + d₂ + 1) N,
        (-1 : ℚ) ^ d₁ * q ^ ((m - d₁) * (m - d₁ - 1) / 2 + d₁ * d₂) *
          (∏ k ∈ Finset.range d₁, (1 - q ^ (m - d₂ - 1 - k))) * (-q) ^ m) +
      padeTailCrossTerms M d₁ d₂ N := by
  intro q
  have hq : q ≠ 0 := pow_ne_zero M (by norm_num)
  -- Expand padeP * tschakaloffPartialSum as a double sum grouped by total degree m = j + r
  have hpadeP_eq : padeP M d₁ d₂ =
      ∑ j ∈ Finset.range (d₁ + 1), ((-1 : ℚ) ^ j * q ^ (j * d₂) * qBinom q d₁ j) * (-q) ^ j := by
    unfold padeP
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [neg_pow q j]
    have hsign : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
      rw [← mul_pow]
      norm_num
    have hqpow : q ^ (j * d₂) * q ^ j = q ^ (j * (d₂ + 1)) := by
      rw [← pow_add, mul_add, mul_one]
    calc q ^ (j * (d₂ + 1)) * qBinom q d₁ j
        = 1 * (q ^ (j * d₂) * q ^ j) * qBinom q d₁ j := by rw [one_mul, hqpow]
      _ = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) * (q ^ (j * d₂) * q ^ j) * qBinom q d₁ j := by rw [hsign]
      _ = (-1 : ℚ) ^ j * q ^ (j * d₂) * qBinom q d₁ j * ((-1 : ℚ) ^ j * q ^ j) := by ring
  let p : ℕ → ℚ := fun j => (-1 : ℚ) ^ j * q ^ (j * d₂) * qBinom q d₁ j
  let t : ℕ → ℚ := fun r => q ^ (r * (r - 1) / 2)
  have hmul : padeP M d₁ d₂ * tschakaloffPartialSum M N =
      ∑ m ∈ Finset.range (N + d₁ + 1),
        (∑ j ∈ (Finset.range (d₁ + 1)).filter (fun j => j ≤ m ∧ m - j ≤ N),
          p j * t (m - j)) * (-q) ^ m := by
    rw [hpadeP_eq, tschakaloffPartialSum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hmap : ∑ x ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (N + 1),
        p x.1 * (-q) ^ x.1 * (t x.2 * (-q) ^ x.2) =
        ∑ m ∈ Finset.range (N + d₁ + 1),
          ∑ x ∈ (Finset.range (d₁ + 1) ×ˢ Finset.range (N + 1)).filter (fun x => x.1 + x.2 = m),
            p x.1 * (-q) ^ x.1 * (t x.2 * (-q) ^ x.2) := by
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
  -- Split the range [0, N + d₁] into 4 intervals: [0, d₂], [d₂+1, d₁+d₂], [d₁+d₂+1, N], [N+1, N+d₁]
  let F : ℕ → ℚ := fun m =>
    (∑ j ∈ (Finset.range (d₁ + 1)).filter (fun j => j ≤ m ∧ m - j ≤ N),
      p j * t (m - j)) * (-q) ^ m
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
  -- Part 1: [0, d₂] equals padeQ
  have hpart1 : ∑ m ∈ Finset.range (d₂ + 1), F m = padeQ M d₁ d₂ := by
    unfold padeQ
    refine Finset.sum_congr rfl ?_
    intro m hm
    simp only [Finset.mem_range] at hm
    dsimp only [F]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  -- Part 2: [d₂ + 1, d₁ + d₂] vanishes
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
  -- Part 3: [d₁ + d₂ + 1, N] equals the exact remainder sum
  have hpart3 : ∑ m ∈ Finset.Icc (d₁ + d₂ + 1) N, F m =
      ∑ m ∈ Finset.Icc (d₁ + d₂ + 1) N,
        (-1 : ℚ) ^ d₁ * q ^ ((m - d₁) * (m - d₁ - 1) / 2 + d₁ * d₂) *
          (∏ k ∈ Finset.range d₁, (1 - q ^ (m - d₂ - 1 - k))) * (-q) ^ m := by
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
  -- Part 4: [N + 1, N + d₁] equals padeTailCrossTerms
  have hpart4 : ∑ m ∈ Finset.Icc (N + 1) (N + d₁), F m = padeTailCrossTerms M d₁ d₂ N := by
    unfold padeTailCrossTerms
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

/-! ## Section 3: Cleared Denominators, Archimedean Bounds, & Exact 2-Adic Valuation -/

/-- Exact `3`-power clearing exponent for the golden-ratio Padé approximants
`(d₁, d₂) = (3 * k, 5 * k)`: `D_exp M k = M * (17 * k ^ 2 + 4 * k)`. -/
def D_exp (M k : ℕ) : ℕ :=
  M * (17 * k ^ 2 + 4 * k)

/-- Exact leading 2-adic valuation of the golden-ratio Padé remainder at `m = 8 * k + 1`:
`V_exp M k = M * ((55 * k ^ 2 + 21 * k + 2) / 2)`. -/
def V_exp (M k : ℕ) : ℕ :=
  M * ((55 * k ^ 2 + 21 * k + 2) / 2)

/-- Exact `3`-power clearing exponent for the `N`-th partial sum `tschakaloffPartialSum M N`:
`S_exp M N = M * (N * (N + 1) / 2)`. -/
def S_exp (M N : ℕ) : ℕ :=
  M * (N * (N + 1) / 2)

/-- Cleared integer partial sum `S_int M N = 3 ^ (S_exp M N) * tschakaloffPartialSum M N`. -/
def S_int (M N : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (N + 1),
    (-1 : ℤ) ^ m * (2 : ℤ) ^ (M * (m * (m + 1) / 2)) *
      (3 : ℤ) ^ (S_exp M N - M * (m * (m + 1) / 2))

private lemma two_dvd_55k2_add_21k_add_2 (k : ℕ) : 2 ∣ 55 * k ^ 2 + 21 * k + 2 := by
  have heven : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  obtain ⟨t, ht⟩ := heven
  refine ⟨27 * k ^ 2 + 10 * k + t + 1, ?_⟩
  nlinarith

lemma two_mul_V_exp (M k : ℕ) : 2 * V_exp M k = M * (55 * k ^ 2 + 21 * k + 2) := by
  unfold V_exp
  obtain ⟨t, ht⟩ := two_dvd_55k2_add_21k_add_2 k
  rw [ht]
  have hdiv : 2 * t / 2 = t := by omega
  rw [hdiv]
  ring

lemma V_exp_strictMono {M : ℕ} (hM : 1 ≤ M) : StrictMono (V_exp M) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  have h1 := two_mul_V_exp M k
  have h2 := two_mul_V_exp M (k + 1)
  nlinarith

lemma D_exp_mono (M : ℕ) : Monotone (D_exp M) := by
  intro a b hab
  unfold D_exp
  exact Nat.mul_le_mul_left M (by nlinarith)

private lemma tri_add_self (m : ℕ) : m * (m - 1) / 2 + m = m * (m + 1) / 2 := by
  cases m with
  | zero => simp
  | succ r =>
    have heven : 2 ∣ (r + 1) * r := by
      rw [mul_comm]
      exact (Nat.even_mul_succ_self r).two_dvd
    obtain ⟨t, ht⟩ := heven
    have h1 : (r + 1) * (r + 2) = 2 * (t + (r + 1)) := by nlinarith
    simp only [Nat.add_sub_cancel]
    rw [ht, h1]
    omega

/-- `S_int M N` is the exact cleared integer partial sum:
`(S_int M N : ℚ) = 3 ^ (S_exp M N) * tschakaloffPartialSum M N`. -/
theorem S_int_spec (M N : ℕ) :
    (S_int M N : ℚ) = (3 : ℚ) ^ (S_exp M N) * tschakaloffPartialSum M N := by
  unfold S_int tschakaloffPartialSum
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro m hm
  simp only [Finset.mem_range] at hm
  have hle : M * (m * (m + 1) / 2) ≤ S_exp M N := by
    unfold S_exp
    refine Nat.mul_le_mul_left M ?_
    exact Nat.div_le_div_right (by nlinarith)
  have hqpow : ((2 / 3 : ℚ) ^ M) ^ (m * (m - 1) / 2) * (-((2 / 3 : ℚ) ^ M)) ^ m =
      (-1 : ℚ) ^ m * (2 : ℚ) ^ (M * (m * (m + 1) / 2)) / (3 : ℚ) ^ (M * (m * (m + 1) / 2)) := by
    rw [neg_pow ((2 / 3 : ℚ) ^ M) m, ← pow_mul, ← pow_mul]
    have hmul : (2 / 3 : ℚ) ^ (M * (m * (m - 1) / 2)) * (2 / 3 : ℚ) ^ (M * m) =
        (2 / 3 : ℚ) ^ (M * (m * (m + 1) / 2)) := by
      rw [← pow_add, ← mul_add, tri_add_self]
    calc (2 / 3 : ℚ) ^ (M * (m * (m - 1) / 2)) * ((-1 : ℚ) ^ m * (2 / 3 : ℚ) ^ (M * m))
        = (-1 : ℚ) ^ m * ((2 / 3 : ℚ) ^ (M * (m * (m - 1) / 2)) * (2 / 3 : ℚ) ^ (M * m)) := by
            ring
      _ = (-1 : ℚ) ^ m * (2 / 3 : ℚ) ^ (M * (m * (m + 1) / 2)) := by rw [hmul]
      _ = (-1 : ℚ) ^ m * ((2 : ℚ) ^ (M * (m * (m + 1) / 2)) /
            (3 : ℚ) ^ (M * (m * (m + 1) / 2))) := by rw [div_pow]
      _ = (-1 : ℚ) ^ m * (2 : ℚ) ^ (M * (m * (m + 1) / 2)) /
            (3 : ℚ) ^ (M * (m * (m + 1) / 2)) := by ring
  rw [hqpow]
  have h3ne : (3 : ℚ) ^ (M * (m * (m + 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsplit : (3 : ℚ) ^ (S_exp M N) =
      (3 : ℚ) ^ (S_exp M N - M * (m * (m + 1) / 2)) * (3 : ℚ) ^ (M * (m * (m + 1) / 2)) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hsplit]
  field_simp [h3ne]

private lemma padeP_exp_le (M k j : ℕ) (hj : j ≤ 3 * k) :
    M * (j * (5 * k + 1)) + M * (j * (3 * k - j)) ≤ D_exp M k := by
  unfold D_exp
  rw [← mul_add]
  refine Nat.mul_le_mul_left M ?_
  have hsub : j * (5 * k + 1) + j * (3 * k - j) + j ^ 2 = 8 * k * j + j := by
    have : 3 * k - j + j = 3 * k := Nat.sub_add_cancel hj
    nlinarith
  nlinarith

private lemma padeQ_exp_le (M k m j : ℕ) (hm : m ≤ 5 * k) (hj1 : j ≤ 3 * k) (hj2 : j ≤ m) :
    M * (j * (5 * k)) + M * (j * (3 * k - j)) + M * ((m - j) * (m - j - 1) / 2) + M * m ≤
      D_exp M k := by
  unfold D_exp
  rw [← mul_add, ← mul_add, ← mul_add]
  refine Nat.mul_le_mul_left M ?_
  have hsub : j * (3 * k - j) + j ^ 2 = 3 * k * j := by
    have : 3 * k - j + j = 3 * k := Nat.sub_add_cancel hj1
    nlinarith
  have hdiv : 2 * ((m - j) * (m - j - 1) / 2) ≤ (5 * k - j) * (5 * k - j - 1) := by
    calc 2 * ((m - j) * (m - j - 1) / 2)
        ≤ (m - j) * (m - j - 1) := Nat.mul_div_le _ 2
      _ ≤ (5 * k - j) * (5 * k - j - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hsq : 2 * (j * (5 * k) + j * (3 * k - j) + (m - j) * (m - j - 1) / 2 + m) ≤
      2 * (17 * k ^ 2 + 4 * k) := by
    have h5kj : (5 * k - j) + j = 5 * k := Nat.sub_add_cancel (by omega)
    have htri : (5 * k - j) * (5 * k - j - 1) ≤ (5 * k - j) * (5 * k - j) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    -- Use exact identity: (5k - j)^2 - (5k - j) when 5k - j ≥ 1, or 0 when 5k - j = 0
    by_cases h0 : 5 * k - j = 0
    · rw [h0, zero_mul] at hdiv
      nlinarith
    · have hge1 : 1 ≤ 5 * k - j := by omega
      have h1 : (5 * k - j - 1) + 1 = 5 * k - j := Nat.sub_add_cancel hge1
      nlinarith
  omega

private lemma padeP_cleared_exists {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    ∃ p : ℤ, Odd p ∧ 0 ≤ p ∧ (p : ℚ) = (3 : ℚ) ^ (D_exp M k) * padeP M (3 * k) (5 * k) := by
  have hterm : ∀ j ∈ Finset.range (3 * k + 1),
      ∃ c : ℤ, 0 ≤ c ∧ (j ≠ 0 → Even c) ∧
        (c : ℚ) = (3 : ℚ) ^ (D_exp M k) *
          (((2 / 3 : ℚ) ^ M) ^ (j * (5 * k + 1)) * qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    obtain ⟨cb, hcb_nn, hcb⟩ := qBinom_denom_bound M (3 * k) j
    have hle := padeP_exp_le M k j (by omega)
    refine ⟨(2 : ℤ) ^ (M * (j * (5 * k + 1))) * cb *
        (3 : ℤ) ^ (D_exp M k - (M * (j * (5 * k + 1)) + M * (j * (3 * k - j)))),
      ?_, ?_, ?_⟩
    · exact mul_nonneg (mul_nonneg (pow_nonneg (by omega) _) hcb_nn) (pow_nonneg (by omega) _)
    · intro hj0
      have hj1 : 1 ≤ j := by omega
      have hexp_pos : 1 ≤ M * (j * (5 * k + 1)) :=
        Nat.mul_pos hM (Nat.mul_pos hj1 (by omega))
      have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (M * (j * (5 * k + 1))) :=
        dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := h2dvd
      refine ⟨t * cb * (3 : ℤ) ^ (D_exp M k - (M * (j * (5 * k + 1)) + M * (j * (3 * k - j)))), ?_⟩
      rw [ht]
      ring
    · push_cast
      rw [hcb]
      have hqpow : ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k + 1)) =
          (2 : ℚ) ^ (M * (j * (5 * k + 1))) / (3 : ℚ) ^ (M * (j * (5 * k + 1))) := by
        rw [← pow_mul, div_pow]
      rw [hqpow]
      have h3ne : (3 : ℚ) ^ (M * (j * (5 * k + 1))) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hsplit : (3 : ℚ) ^ (D_exp M k) =
          (3 : ℚ) ^ (D_exp M k - (M * (j * (5 * k + 1)) + M * (j * (3 * k - j)))) *
          (3 : ℚ) ^ (M * (j * (5 * k + 1))) *
          (3 : ℚ) ^ (M * (j * (3 * k - j))) := by
        rw [← pow_add, ← pow_add, add_assoc, Nat.sub_add_cancel hle]
      rw [hsplit]
      field_simp [h3ne]
  choose c hc_nn hc_even hc_eq using hterm
  refine ⟨∑ j ∈ (Finset.range (3 * k + 1)).attach, c j.1 j.2, ?_, ?_, ?_⟩
  · -- Odd: j = 0 term is 3^(D_exp M k) (odd), all j ≥ 1 terms are even
    have hsplit : ∑ j ∈ (Finset.range (3 * k + 1)).attach, c j.1 j.2 =
        c 0 (Finset.mem_range.mpr (by omega)) +
        ∑ j ∈ ((Finset.range (3 * k + 1)).attach).erase ⟨0, Finset.mem_range.mpr (by omega)⟩,
          c j.1 j.2 := by
      let f : {x // x ∈ Finset.range (3 * k + 1)} → ℤ := fun j => c j.1 j.2
      exact (Finset.add_sum_erase _ f (Finset.mem_attach _ ⟨0, Finset.mem_range.mpr (by omega)⟩)).symm
    rw [hsplit]
    have hc0 : c 0 (Finset.mem_range.mpr (by omega)) = (3 : ℤ) ^ (D_exp M k) := by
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
  · exact Finset.sum_nonneg (fun j _ => hc_nn j.1 j.2)
  · unfold padeP
    rw [Finset.mul_sum]
    push_cast
    rw [← Finset.sum_attach (Finset.range (3 * k + 1))]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact hc_eq j.1 j.2

private lemma padeQ_cleared_exists (M k : ℕ) :
    ∃ q_int : ℤ, (q_int : ℚ) = (3 : ℚ) ^ (D_exp M k) * padeQ M (3 * k) (5 * k) := by
  have hterm : ∀ m ∈ Finset.range (5 * k + 1), ∀ j ∈ Finset.range (min (3 * k + 1) (m + 1)),
      ∃ c : ℤ, (c : ℚ) = (3 : ℚ) ^ (D_exp M k) *
        (((-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
          qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
          ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2)) * (-((2 / 3 : ℚ) ^ M)) ^ m) := by
    intro m hm j hj
    simp only [Finset.mem_range] at hm hj
    obtain ⟨cb, _, hcb⟩ := qBinom_denom_bound M (3 * k) j
    have hle := padeQ_exp_le M k m j (by omega) (by omega) (by omega)
    let E_tot := M * (j * (5 * k)) + M * (j * (3 * k - j)) +
        M * ((m - j) * (m - j - 1) / 2) + M * m
    refine ⟨(-1 : ℤ) ^ (j + m) *
        (2 : ℤ) ^ (M * (j * (5 * k)) + M * ((m - j) * (m - j - 1) / 2) + M * m) * cb *
        (3 : ℤ) ^ (D_exp M k - E_tot), ?_⟩
    push_cast
    rw [hcb]
    have hq1 : ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) =
        (2 : ℚ) ^ (M * (j * (5 * k))) / (3 : ℚ) ^ (M * (j * (5 * k))) := by
      rw [← pow_mul, div_pow]
    have hq2 : ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2) =
        (2 : ℚ) ^ (M * ((m - j) * (m - j - 1) / 2)) /
          (3 : ℚ) ^ (M * ((m - j) * (m - j - 1) / 2)) := by
      rw [← pow_mul, div_pow]
    have hq3 : (-((2 / 3 : ℚ) ^ M)) ^ m =
        (-1 : ℚ) ^ m * ((2 : ℚ) ^ (M * m) / (3 : ℚ) ^ (M * m)) := by
      rw [neg_pow ((2 / 3 : ℚ) ^ M) m, ← pow_mul, div_pow]
    rw [hq1, hq2, hq3]
    have h3ne1 : (3 : ℚ) ^ (M * (j * (5 * k))) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3ne2 : (3 : ℚ) ^ (M * ((m - j) * (m - j - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3ne3 : (3 : ℚ) ^ (M * m) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsplit : (3 : ℚ) ^ (D_exp M k) =
        (3 : ℚ) ^ (D_exp M k - E_tot) *
        (3 : ℚ) ^ (M * (j * (5 * k))) *
        (3 : ℚ) ^ (M * (j * (3 * k - j))) *
        (3 : ℚ) ^ (M * ((m - j) * (m - j - 1) / 2)) *
        (3 : ℚ) ^ (M * m) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      dsimp only [E_tot]
      omega
    rw [hsplit, pow_add (-1 : ℚ), pow_add (2 : ℚ), pow_add (2 : ℚ)]
    field_simp [h3ne1, h3ne2, h3ne3]
  have houter : ∀ m ∈ Finset.range (5 * k + 1),
      ∃ cm : ℤ, (cm : ℚ) = (3 : ℚ) ^ (D_exp M k) *
        ((∑ j ∈ Finset.range (min (3 * k + 1) (m + 1)),
          (-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
            qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
            ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2)) * (-((2 / 3 : ℚ) ^ M)) ^ m) := by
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
  unfold padeQ
  rw [Finset.mul_sum]
  push_cast
  rw [← Finset.sum_attach (Finset.range (5 * k + 1))]
  refine Finset.sum_congr rfl ?_
  intro m _
  exact hcm m.1 m.2

/-- Cleared integer numerator-like golden-ratio Padé approximant
`P_int M k = 3 ^ (D_exp M k) * padeP M (3 * k) (5 * k)`. -/
noncomputable def P_int (M k : ℕ) : ℤ :=
  if h : 1 ≤ M ∧ 1 ≤ k then (padeP_cleared_exists h.1 h.2).choose else 0

/-- Cleared integer denominator-like golden-ratio Padé approximant
`Q_int M k = 3 ^ (D_exp M k) * padeQ M (3 * k) (5 * k)`. -/
noncomputable def Q_int (M k : ℕ) : ℤ :=
  (padeQ_cleared_exists M k).choose

lemma P_int_spec {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    (P_int M k : ℚ) = (3 : ℚ) ^ (D_exp M k) * padeP M (3 * k) (5 * k) := by
  simp only [P_int, hM, hk, and_self, ↓reduceDIte]
  exact (padeP_cleared_exists hM hk).choose_spec.2.2

lemma P_int_odd {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) : Odd (P_int M k) := by
  simp only [P_int, hM, hk, and_self, ↓reduceDIte]
  exact (padeP_cleared_exists hM hk).choose_spec.1

lemma Q_int_spec (M k : ℕ) :
    (Q_int M k : ℚ) = (3 : ℚ) ^ (D_exp M k) * padeQ M (3 * k) (5 * k) :=
  (padeQ_cleared_exists M k).choose_spec

private lemma geom_two_thirds_sum_le_three (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 / 3 : ℚ) ^ j ≤ 3 := by
  rw [geom_sum_eq (by norm_num : (2 / 3 : ℚ) ≠ 1)]
  have hnn : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ n := by positivity
  ring_nf
  linarith

private lemma two_thirds_pow_le {M : ℕ} (hM : 1 ≤ M) :
    (2 / 3 : ℚ) ^ M ≤ 2 / 3 := by
  calc (2 / 3 : ℚ) ^ M ≤ (2 / 3 : ℚ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
    _ = 2 / 3 := pow_one _

/-- Uniform Archimedean upper bound on `|padeP M (3 * k) (5 * k)|`. -/
lemma padeP_abs_le {M k : ℕ} (hM : 1 ≤ M) :
    |padeP M (3 * k) (5 * k)| ≤ 60 := by
  unfold padeP
  have hq0 : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ M := by positivity
  have hq : (2 / 3 : ℚ) ^ M ≤ 2 / 3 := two_thirds_pow_le hM
  have hnn : 0 ≤ ∑ j ∈ Finset.range (3 * k + 1),
      ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k + 1)) * qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg hq0 _) (qBinom_nonneg hq0 _ _))
  rw [abs_of_nonneg hnn]
  calc ∑ j ∈ Finset.range (3 * k + 1),
        ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k + 1)) * qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j
      ≤ ∑ j ∈ Finset.range (3 * k + 1), (2 / 3 : ℚ) ^ j * 20 := by
        refine Finset.sum_le_sum ?_
        intro j _
        have h1 : ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k + 1)) ≤ (2 / 3 : ℚ) ^ j := by
          calc ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k + 1))
              ≤ ((2 / 3 : ℚ) ^ M) ^ j :=
                pow_le_pow_of_le_one hq0 (by linarith) (by nlinarith)
            _ ≤ (2 / 3 : ℚ) ^ j := pow_le_pow_left₀ hq0 hq j
        have h2 : qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j ≤ 20 :=
          qBinom_real_upper_bound hq0 hq (3 * k) j
        exact mul_le_mul h1 h2 (qBinom_nonneg hq0 _ _) (by positivity)
    _ = (∑ j ∈ Finset.range (3 * k + 1), (2 / 3 : ℚ) ^ j) * 20 := (Finset.sum_mul _ _ _).symm
    _ ≤ 3 * 20 := by
        have := geom_two_thirds_sum_le_three (3 * k + 1)
        linarith
    _ = 60 := by norm_num

/-- Uniform Archimedean upper bound on `|padeQ M (3 * k) (5 * k)|`. -/
lemma padeQ_abs_le {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    |padeQ M (3 * k) (5 * k)| ≤ 180 := by
  unfold padeQ
  have hq0 : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ M := by positivity
  have hq : (2 / 3 : ℚ) ^ M ≤ 2 / 3 := two_thirds_pow_le hM
  calc |∑ m ∈ Finset.range (5 * k + 1),
        (∑ j ∈ Finset.range (min (3 * k + 1) (m + 1)),
          (-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
            qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
            ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2)) * (-((2 / 3 : ℚ) ^ M)) ^ m|
      ≤ ∑ m ∈ Finset.range (5 * k + 1),
        |(∑ j ∈ Finset.range (min (3 * k + 1) (m + 1)),
          (-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
            qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
            ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2)) * (-((2 / 3 : ℚ) ^ M)) ^ m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (5 * k + 1), 60 * (2 / 3 : ℚ) ^ m := by
        refine Finset.sum_le_sum ?_
        intro m _
        rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hq0]
        have hm_pow : ((2 / 3 : ℚ) ^ M) ^ m ≤ (2 / 3 : ℚ) ^ m := pow_le_pow_left₀ hq0 hq m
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
        exact mul_le_mul hinner hm_pow (pow_nonneg hq0 m) (by norm_num)
    _ = 60 * ∑ m ∈ Finset.range (5 * k + 1), (2 / 3 : ℚ) ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ 60 * 3 := by
        have := geom_two_thirds_sum_le_three (5 * k + 1)
        linarith
    _ = 180 := by norm_num

lemma P_int_abs_le {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    |P_int M k| ≤ 60 * (3 : ℤ) ^ (D_exp M k) := by
  have hq : ((|P_int M k| : ℤ) : ℚ) ≤ ((60 * (3 : ℤ) ^ (D_exp M k) : ℤ) : ℚ) := by
    rw [Int.cast_abs, P_int_spec hM hk, abs_mul, abs_of_nonneg (by positivity)]
    push_cast
    have hle := padeP_abs_le (k := k) hM
    have h3 : (0 : ℚ) ≤ (3 : ℚ) ^ (D_exp M k) := by positivity
    nlinarith
  exact_mod_cast hq

lemma Q_int_abs_le {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    |Q_int M k| ≤ 180 * (3 : ℤ) ^ (D_exp M k) := by
  have hq : ((|Q_int M k| : ℤ) : ℚ) ≤ ((180 * (3 : ℤ) ^ (D_exp M k) : ℤ) : ℚ) := by
    rw [Int.cast_abs, Q_int_spec M k, abs_mul, abs_of_nonneg (by positivity)]
    push_cast
    have hle := padeQ_abs_le hM hk
    have h3 : (0 : ℚ) ≤ (3 : ℚ) ^ (D_exp M k) := by positivity
    nlinarith
  exact_mod_cast hq

/-! ### Exact 2-Adic Valuation of the Golden-Ratio Padé Remainder -/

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

private lemma lead_rem_exp_eq (k : ℕ) :
    ((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 + (3 * k) * (5 * k) + (8 * k + 1) =
      (55 * k ^ 2 + 21 * k + 2) / 2 := by
  have h1 : (8 * k + 1) - 3 * k = 5 * k + 1 := by omega
  have h2 : 5 * k + 1 - 1 = 5 * k := by omega
  rw [h1, h2]
  have heven : 2 ∣ (5 * k + 1) * (5 * k) := by
    rw [mul_comm]
    exact (Nat.even_mul_succ_self (5 * k)).two_dvd
  obtain ⟨t, ht⟩ := heven
  have hdiv1 : (5 * k + 1) * (5 * k) / 2 = t := by rw [ht]; omega
  have hsum : 55 * k ^ 2 + 21 * k + 2 = 2 * (t + 3 * k * (5 * k) + (8 * k + 1)) := by nlinarith
  rw [hdiv1, hsum]
  omega

private lemma rem_exp_gt_lead {k m : ℕ} (hm : 8 * k + 2 ≤ m) :
    (55 * k ^ 2 + 21 * k + 2) / 2 + 1 ≤
      (m - 3 * k) * (m - 3 * k - 1) / 2 + (3 * k) * (5 * k) + m := by
  have hlead := lead_rem_exp_eq k
  rw [← hlead]
  have hmono : ((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 ≤
      (m - 3 * k) * (m - 3 * k - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  omega

private lemma cross_exp_gt_lead {k m j : ℕ} (hm : 8 * k + 2 ≤ m) (hj : j ≤ 3 * k) :
    (55 * k ^ 2 + 21 * k + 2) / 2 + 1 ≤
      j * (5 * k) + (m - j) * (m - j - 1) / 2 + m := by
  have hrem := rem_exp_gt_lead hm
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

/-- **Exact 2-Adic Valuation of the Golden-Ratio Padé Remainder**:
For `1 ≤ M`, `1 ≤ k`, and `8 * k + 1 ≤ N`, the rational remainder
`padeP M (3*k) (5*k) * tschakaloffPartialSum M N - padeQ M (3*k) (5*k)` has exact 2-adic
valuation `V_exp M k` (over a power of `3`). -/
theorem tschakaloff_pade_remainder_exact_val {M k N : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hN : 8 * k + 1 ≤ N) :
    ∃ (E : ℕ) (u : ℤ), Odd u ∧
      (3 : ℚ) ^ E *
        (padeP M (3 * k) (5 * k) * tschakaloffPartialSum M N - padeQ M (3 * k) (5 * k)) =
        (2 : ℚ) ^ (V_exp M k) * (u : ℚ) := by
  rw [tschakaloff_pade_vanishing_and_remainder M (3 * k) (5 * k) N (by omega) (by omega)]
  let q : ℚ := (2 / 3 : ℚ) ^ M
  let remTerm : ℕ → ℚ := fun m =>
    (-1 : ℚ) ^ (3 * k) * q ^ ((m - 3 * k) * (m - 3 * k - 1) / 2 + (3 * k) * (5 * k)) *
      (∏ r ∈ Finset.range (3 * k), (1 - q ^ (m - 5 * k - 1 - r))) * (-q) ^ m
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
      padeTailCrossTerms M (3 * k) (5 * k) N) (V_exp M k)
  rw [hsplit, add_assoc]
  refine hasTwoValOverThree_add_div ?_ (divByTwoOverThree_add ?_ ?_)
  · -- Leading term m = 8 * k + 1 has exact 2-adic valuation V_exp M k
    dsimp only [remTerm, q]
    obtain ⟨Ep, up, hup_odd, hup⟩ := prod_one_sub_q_pow_odd (d₁ := 3 * k) hM
      (fun r => (8 * k + 1) - 5 * k - 1 - r) (by
        intro r hr
        simp only [Finset.mem_range] at hr
        omega)
    refine ⟨Ep + V_exp M k, (-1 : ℤ) ^ (3 * k + (8 * k + 1)) * up,
      Odd.mul (Odd.pow (by decide : Odd (-1 : ℤ))) hup_odd, ?_⟩
    have hqpow : ((2 / 3 : ℚ) ^ M) ^ (((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 +
          3 * k * (5 * k)) * (-((2 / 3 : ℚ) ^ M)) ^ (8 * k + 1) =
        (-1 : ℚ) ^ (8 * k + 1) * ((2 : ℚ) ^ (V_exp M k) / (3 : ℚ) ^ (V_exp M k)) := by
      rw [neg_pow ((2 / 3 : ℚ) ^ M) (8 * k + 1)]
      have hmul : ((2 / 3 : ℚ) ^ M) ^ (((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 +
            3 * k * (5 * k)) * ((2 / 3 : ℚ) ^ M) ^ (8 * k + 1) =
          (2 / 3 : ℚ) ^ (V_exp M k) := by
        rw [← pow_add, ← pow_mul, lead_rem_exp_eq k]
        rfl
      calc ((2 / 3 : ℚ) ^ M) ^ (((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 +
              3 * k * (5 * k)) * ((-1 : ℚ) ^ (8 * k + 1) * ((2 / 3 : ℚ) ^ M) ^ (8 * k + 1))
          = (-1 : ℚ) ^ (8 * k + 1) *
            (((2 / 3 : ℚ) ^ M) ^ (((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 +
              3 * k * (5 * k)) * ((2 / 3 : ℚ) ^ M) ^ (8 * k + 1)) := by ring
        _ = (-1 : ℚ) ^ (8 * k + 1) * (2 / 3 : ℚ) ^ (V_exp M k) := by rw [hmul]
        _ = (-1 : ℚ) ^ (8 * k + 1) * ((2 : ℚ) ^ (V_exp M k) / (3 : ℚ) ^ (V_exp M k)) := by
            rw [div_pow]
    have h3ne : (3 : ℚ) ^ (V_exp M k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrearr : (-1 : ℚ) ^ (3 * k) *
        ((2 / 3 : ℚ) ^ M) ^ (((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 +
          3 * k * (5 * k)) *
        (∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (8 * k + 1 - 5 * k - 1 - r))) *
        (-((2 / 3 : ℚ) ^ M)) ^ (8 * k + 1) =
        (-1 : ℚ) ^ (3 * k) *
        (((2 / 3 : ℚ) ^ M) ^ (((8 * k + 1) - 3 * k) * ((8 * k + 1) - 3 * k - 1) / 2 +
          3 * k * (5 * k)) * (-((2 / 3 : ℚ) ^ M)) ^ (8 * k + 1)) *
        (∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (8 * k + 1 - 5 * k - 1 - r))) := by
      ring
    rw [hrearr, hqpow, pow_add (3 : ℚ)]
    push_cast
    rw [pow_add (-1 : ℚ) (3 * k) (8 * k + 1)]
    calc (3 : ℚ) ^ Ep * (3 : ℚ) ^ (V_exp M k) *
          ((-1 : ℚ) ^ (3 * k) *
            ((-1 : ℚ) ^ (8 * k + 1) * ((2 : ℚ) ^ (V_exp M k) / (3 : ℚ) ^ (V_exp M k))) *
            ∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (8 * k + 1 - 5 * k - 1 - r)))
        = (2 : ℚ) ^ (V_exp M k) * ((-1 : ℚ) ^ (3 * k) * (-1 : ℚ) ^ (8 * k + 1)) *
          ((3 : ℚ) ^ Ep *
            ∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (8 * k + 1 - 5 * k - 1 - r))) *
          ((3 : ℚ) ^ (V_exp M k) / (3 : ℚ) ^ (V_exp M k)) := by ring
      _ = (2 : ℚ) ^ (V_exp M k) * ((-1 : ℚ) ^ (3 * k) * (-1 : ℚ) ^ (8 * k + 1) * (up : ℚ)) := by
          rw [hup, div_self h3ne]
          ring
  · -- Remaining remainder terms m ∈ [8 * k + 2, N] have 2-adic valuation ≥ V_exp M k + 1
    refine divByTwoOverThree_sum _ _ _ ?_
    intro m hm
    simp only [Finset.mem_Icc] at hm
    dsimp only [remTerm, q]
    obtain ⟨Ep, up, _, hup⟩ := prod_one_sub_q_pow_odd (d₁ := 3 * k) hM
      (fun r => m - 5 * k - 1 - r) (by
        intro r hr
        simp only [Finset.mem_range] at hr
        omega)
    let em := M * ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k) + m)
    have hem : V_exp M k + 1 ≤ em := by
      have hge := rem_exp_gt_lead hm.1
      unfold V_exp
      dsimp only [em]
      nlinarith
    refine divByTwoOverThree_mono hem ?_
    refine ⟨Ep + em, (-1 : ℤ) ^ (3 * k + m) * up, ?_⟩
    have hqpow : ((2 / 3 : ℚ) ^ M) ^ ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k)) *
        (-((2 / 3 : ℚ) ^ M)) ^ m =
        (-1 : ℚ) ^ m * ((2 : ℚ) ^ em / (3 : ℚ) ^ em) := by
      rw [neg_pow ((2 / 3 : ℚ) ^ M) m]
      have hmul : ((2 / 3 : ℚ) ^ M) ^ ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k)) *
            ((2 / 3 : ℚ) ^ M) ^ m = (2 / 3 : ℚ) ^ em := by
        rw [← pow_add, ← pow_mul]
      calc ((2 / 3 : ℚ) ^ M) ^ ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k)) *
              ((-1 : ℚ) ^ m * ((2 / 3 : ℚ) ^ M) ^ m)
          = (-1 : ℚ) ^ m *
            (((2 / 3 : ℚ) ^ M) ^ ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k)) *
              ((2 / 3 : ℚ) ^ M) ^ m) := by ring
        _ = (-1 : ℚ) ^ m * (2 / 3 : ℚ) ^ em := by rw [hmul]
        _ = (-1 : ℚ) ^ m * ((2 : ℚ) ^ em / (3 : ℚ) ^ em) := by rw [div_pow]
    have h3ne : (3 : ℚ) ^ em ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrearr : (-1 : ℚ) ^ (3 * k) *
        ((2 / 3 : ℚ) ^ M) ^ ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k)) *
        (∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (m - 5 * k - 1 - r))) *
        (-((2 / 3 : ℚ) ^ M)) ^ m =
        (-1 : ℚ) ^ (3 * k) *
        (((2 / 3 : ℚ) ^ M) ^ ((m - 3 * k) * (m - 3 * k - 1) / 2 + 3 * k * (5 * k)) *
          (-((2 / 3 : ℚ) ^ M)) ^ m) *
        (∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (m - 5 * k - 1 - r))) := by ring
    rw [hrearr, hqpow, pow_add (3 : ℚ)]
    push_cast
    rw [pow_add (-1 : ℚ) (3 * k) m]
    calc (3 : ℚ) ^ Ep * (3 : ℚ) ^ em *
          ((-1 : ℚ) ^ (3 * k) * ((-1 : ℚ) ^ m * ((2 : ℚ) ^ em / (3 : ℚ) ^ em)) *
            ∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (m - 5 * k - 1 - r)))
        = (2 : ℚ) ^ em * ((-1 : ℚ) ^ (3 * k) * (-1 : ℚ) ^ m) *
          ((3 : ℚ) ^ Ep *
            ∏ r ∈ Finset.range (3 * k), (1 - ((2 / 3 : ℚ) ^ M) ^ (m - 5 * k - 1 - r))) *
          ((3 : ℚ) ^ em / (3 : ℚ) ^ em) := by ring
      _ = (2 : ℚ) ^ em * ((-1 : ℚ) ^ (3 * k) * (-1 : ℚ) ^ m * (up : ℚ)) := by
          rw [hup, div_self h3ne]
          ring
  · -- Truncation cross-terms m ∈ [N + 1, N + 3 * k] have 2-adic valuation ≥ V_exp M k + 1
    unfold padeTailCrossTerms
    refine divByTwoOverThree_sum _ _ _ ?_
    intro m hm
    simp only [Finset.mem_Icc] at hm
    rw [Finset.sum_mul]
    refine divByTwoOverThree_sum _ _ _ ?_
    intro j hj
    simp only [Finset.mem_Icc] at hj
    obtain ⟨cb, _, hcb⟩ := qBinom_denom_bound M (3 * k) j
    let emj := M * (j * (5 * k) + (m - j) * (m - j - 1) / 2 + m)
    have hemj : V_exp M k + 1 ≤ emj := by
      have hge := cross_exp_gt_lead (show 8 * k + 2 ≤ m by omega) hj.2
      unfold V_exp
      dsimp only [emj]
      nlinarith
    refine divByTwoOverThree_mono hemj ?_
    refine ⟨emj + M * (j * (3 * k - j)), (-1 : ℤ) ^ (j + m) * cb, ?_⟩
    have hqpow : ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
        ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2) * (-((2 / 3 : ℚ) ^ M)) ^ m =
        (-1 : ℚ) ^ m * ((2 : ℚ) ^ emj / (3 : ℚ) ^ emj) := by
      rw [neg_pow ((2 / 3 : ℚ) ^ M) m]
      have hmul : ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
            ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2) * ((2 / 3 : ℚ) ^ M) ^ m =
          (2 / 3 : ℚ) ^ emj := by
        rw [← pow_add, ← pow_add, ← pow_mul]
      calc ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
              ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2) *
              ((-1 : ℚ) ^ m * ((2 / 3 : ℚ) ^ M) ^ m)
          = (-1 : ℚ) ^ m *
            (((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
              ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2) * ((2 / 3 : ℚ) ^ M) ^ m) := by ring
        _ = (-1 : ℚ) ^ m * (2 / 3 : ℚ) ^ emj := by rw [hmul]
        _ = (-1 : ℚ) ^ m * ((2 : ℚ) ^ emj / (3 : ℚ) ^ emj) := by rw [div_pow]
    have h3ne : (3 : ℚ) ^ emj ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrearr : (-1 : ℚ) ^ j * ((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
        qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j *
        ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2) * (-((2 / 3 : ℚ) ^ M)) ^ m =
        (-1 : ℚ) ^ j *
        (((2 / 3 : ℚ) ^ M) ^ (j * (5 * k)) *
          ((2 / 3 : ℚ) ^ M) ^ ((m - j) * (m - j - 1) / 2) * (-((2 / 3 : ℚ) ^ M)) ^ m) *
        qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j := by ring
    rw [hrearr, hqpow, pow_add (3 : ℚ)]
    push_cast
    rw [pow_add (-1 : ℚ) j m]
    calc (3 : ℚ) ^ emj * (3 : ℚ) ^ (M * (j * (3 * k - j))) *
          ((-1 : ℚ) ^ j * ((-1 : ℚ) ^ m * ((2 : ℚ) ^ emj / (3 : ℚ) ^ emj)) *
            qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j)
        = (2 : ℚ) ^ emj * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ m) *
          ((3 : ℚ) ^ (M * (j * (3 * k - j))) * qBinom ((2 / 3 : ℚ) ^ M) (3 * k) j) *
          ((3 : ℚ) ^ emj / (3 : ℚ) ^ emj) := by ring
      _ = (2 : ℚ) ^ emj * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ m * (cb : ℚ)) := by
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

/-- Exact integer 2-adic valuation of the cleared golden-ratio Padé remainder:
`P_int M k * S_int M N - Q_int M k * 3 ^ (S_exp M N) = 2 ^ (V_exp M k) * u` with `Odd u`. -/
theorem tschakaloff_pade_int_remainder_exact_val {M k N : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hN : 8 * k + 1 ≤ N) :
    ∃ u : ℤ, Odd u ∧
      P_int M k * S_int M N - Q_int M k * (3 : ℤ) ^ (S_exp M N) =
        (2 : ℤ) ^ (V_exp M k) * u := by
  obtain ⟨E, u, hu_odd, hu⟩ := tschakaloff_pade_remainder_exact_val hM hk hN
  have hq : ((3 : ℤ) ^ E * (P_int M k * S_int M N - Q_int M k * (3 : ℤ) ^ (S_exp M N)) : ℚ) =
      ((2 : ℤ) ^ (V_exp M k) * ((3 : ℤ) ^ (D_exp M k + S_exp M N) * u) : ℚ) := by
    push_cast
    rw [P_int_spec hM hk, Q_int_spec M k, S_int_spec M N]
    calc (3 : ℚ) ^ E *
          ((3 : ℚ) ^ (D_exp M k) * padeP M (3 * k) (5 * k) *
            ((3 : ℚ) ^ (S_exp M N) * tschakaloffPartialSum M N) -
            (3 : ℚ) ^ (D_exp M k) * padeQ M (3 * k) (5 * k) * (3 : ℚ) ^ (S_exp M N))
        = (3 : ℚ) ^ (D_exp M k + S_exp M N) *
          ((3 : ℚ) ^ E *
            (padeP M (3 * k) (5 * k) * tschakaloffPartialSum M N - padeQ M (3 * k) (5 * k))) := by
          rw [pow_add]
          ring
      _ = (3 : ℚ) ^ (D_exp M k + S_exp M N) * ((2 : ℚ) ^ (V_exp M k) * (u : ℚ)) := by rw [hu]
      _ = (2 : ℚ) ^ (V_exp M k) * ((3 : ℚ) ^ (D_exp M k + S_exp M N) * (u : ℚ)) := by ring
  have hint : (3 : ℤ) ^ E * (P_int M k * S_int M N - Q_int M k * (3 : ℤ) ^ (S_exp M N)) =
      (2 : ℤ) ^ (V_exp M k) * ((3 : ℤ) ^ (D_exp M k + S_exp M N) * u) := by
    exact_mod_cast hq
  exact int_exact_two_val_cancel_three_pow
    (Odd.mul (Odd.pow (by decide : Odd (3 : ℤ))) hu_odd) hint

/-- **Golden-Ratio Padé Determinant Non-Vanishing**:
For every `1 ≤ M` and `1 ≤ k`, the consecutive Padé approximants are linearly independent:
`P_int M k * Q_int M (k + 1) - P_int M (k + 1) * Q_int M k ≠ 0`. -/
theorem tschakaloff_pade_det_ne_zero {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    P_int M k * Q_int M (k + 1) - P_int M (k + 1) * Q_int M k ≠ 0 := by
  let N := 8 * (k + 1) + 1
  obtain ⟨u₁, hu₁_odd, hu₁⟩ := tschakaloff_pade_int_remainder_exact_val hM hk (by omega : 8 * k + 1 ≤ N)
  obtain ⟨u₂, _, hu₂⟩ := tschakaloff_pade_int_remainder_exact_val hM (by omega : 1 ≤ k + 1) (le_refl N)
  have hdet : (3 : ℤ) ^ (S_exp M N) *
      (P_int M k * Q_int M (k + 1) - P_int M (k + 1) * Q_int M k) =
      P_int M (k + 1) * (P_int M k * S_int M N - Q_int M k * (3 : ℤ) ^ (S_exp M N)) -
      P_int M k * (P_int M (k + 1) * S_int M N - Q_int M (k + 1) * (3 : ℤ) ^ (S_exp M N)) := by
    ring
  rw [hu₁, hu₂] at hdet
  have hv_lt : V_exp M k < V_exp M (k + 1) := V_exp_strictMono hM (Nat.lt_succ_self k)
  have hv_split : (2 : ℤ) ^ (V_exp M (k + 1)) =
      (2 : ℤ) ^ (V_exp M k) * (2 : ℤ) ^ (V_exp M (k + 1) - V_exp M k) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hv_lt)]
  rw [hv_split] at hdet
  have hfac : (3 : ℤ) ^ (S_exp M N) *
      (P_int M k * Q_int M (k + 1) - P_int M (k + 1) * Q_int M k) =
      (2 : ℤ) ^ (V_exp M k) *
        (P_int M (k + 1) * u₁ -
          P_int M k * (2 : ℤ) ^ (V_exp M (k + 1) - V_exp M k) * u₂) := by
    linarith
  have hodd_rhs : Odd (P_int M (k + 1) * u₁ -
      P_int M k * (2 : ℤ) ^ (V_exp M (k + 1) - V_exp M k) * u₂) := by
    have h1 : Odd (P_int M (k + 1) * u₁) := Odd.mul (P_int_odd hM (by omega)) hu₁_odd
    have h2 : Even (P_int M k * (2 : ℤ) ^ (V_exp M (k + 1) - V_exp M k) * u₂) := by
      have hdvd : (2 : ℤ) ∣ (2 : ℤ) ^ (V_exp M (k + 1) - V_exp M k) :=
        dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨P_int M k * t * u₂, ?_⟩
      rw [ht]
      ring
    rw [sub_eq_add_neg]
    exact Odd.add_even h1 (Even.neg h2)
  intro hzero
  rw [hzero, mul_zero] at hfac
  have h2ne : (2 : ℤ) ^ (V_exp M k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hinner0 : P_int M (k + 1) * u₁ -
      P_int M k * (2 : ℤ) ^ (V_exp M (k + 1) - V_exp M k) * u₂ = 0 := by
    rcases mul_eq_zero.mp hfac.symm with h | h
    · exact absurd h h2ne
    · exact h
  rw [hinner0] at hodd_rhs
  exact (Int.not_even_iff_odd.mpr hodd_rhs) ⟨0, rfl⟩

/-! ## Section 4: Main Public Theorems (`T_q(-q)` Irrationality, Effective Bound, & `V_sqrt_balanced` Exclusion) -/

private lemma linear_form_exact_val_of_cong {M k N : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hN : 8 * k + 1 ≤ N) {a : ℤ} {b : ℕ} (hb : Odd b)
    (hcong : (2 : ℤ) ^ (V_exp M k + 1) ∣
      ((b : ℤ) * S_int M N - a * (3 : ℤ) ^ (S_exp M N))) :
    P_int M k * a - Q_int M k * (b : ℤ) ≠ 0 ∧
      (2 : ℤ) ^ (V_exp M k) ∣ (P_int M k * a - Q_int M k * (b : ℤ)) := by
  obtain ⟨u, hu_odd, hu⟩ := tschakaloff_pade_int_remainder_exact_val hM hk hN
  obtain ⟨w, hw⟩ := hcong
  have hid : (3 : ℤ) ^ (S_exp M N) * (P_int M k * a - Q_int M k * (b : ℤ)) =
      (b : ℤ) * (P_int M k * S_int M N - Q_int M k * (3 : ℤ) ^ (S_exp M N)) -
      P_int M k * ((b : ℤ) * S_int M N - a * (3 : ℤ) ^ (S_exp M N)) := by
    ring
  rw [hu, hw, pow_succ] at hid
  have hfac : (3 : ℤ) ^ (S_exp M N) * (P_int M k * a - Q_int M k * (b : ℤ)) =
      (2 : ℤ) ^ (V_exp M k) * ((b : ℤ) * u - 2 * (P_int M k * w)) := by
    linarith
  have hb_int : Odd (b : ℤ) := by
    obtain ⟨r, hr⟩ := hb
    exact ⟨(r : ℤ), by omega⟩
  have hodd : Odd ((b : ℤ) * u - 2 * (P_int M k * w)) := by
    rw [sub_eq_add_neg]
    exact Odd.add_even (Odd.mul hb_int hu_odd) (Even.neg (even_two_mul _))
  obtain ⟨u', hu'_odd, hu'⟩ := int_exact_two_val_cancel_three_pow hodd hfac
  refine ⟨?_, ⟨u', hu'⟩⟩
  intro h0
  rw [h0] at hu'
  have h2ne : (2 : ℤ) ^ (V_exp M k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hu'0 : u' = 0 := by
    rcases mul_eq_zero.mp hu'.symm with h | h
    · exact absurd h h2ne
    · exact h
  rw [hu'0] at hu'_odd
  exact (Int.not_even_iff_odd.mpr hu'_odd) ⟨0, rfl⟩

private lemma linear_form_abs_le {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (a : ℤ) (b : ℕ) :
    |P_int M k * a - Q_int M k * (b : ℤ)| ≤
      180 * (|a| + (b : ℤ)) * (3 : ℤ) ^ (D_exp M k) := by
  have hP := P_int_abs_le hM hk
  have hQ := Q_int_abs_le hM hk
  have h3 : (0 : ℤ) ≤ (3 : ℤ) ^ (D_exp M k) := pow_nonneg (by omega) _
  have hb : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
  have ha : (0 : ℤ) ≤ |a| := abs_nonneg a
  calc |P_int M k * a - Q_int M k * (b : ℤ)|
      ≤ |P_int M k * a| + |Q_int M k * (b : ℤ)| := abs_sub _ _
    _ = |P_int M k| * |a| + |Q_int M k| * (b : ℤ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb]
    _ ≤ (60 * (3 : ℤ) ^ (D_exp M k)) * |a| + (180 * (3 : ℤ) ^ (D_exp M k)) * (b : ℤ) :=
        add_le_add (mul_le_mul_of_nonneg_right hP ha) (mul_le_mul_of_nonneg_right hQ hb)
    _ ≤ 180 * (|a| + (b : ℤ)) * (3 : ℤ) ^ (D_exp M k) := by nlinarith

/-- **Golden-Ratio Tschakaloff Padé 2-Adic Irrationality Theorem (Zero Real Logarithms)**:
For EVERY `M ≥ 1`, `a : ℤ`, and odd `b : ℕ`, the 2-adic Tschakaloff series `T_q(-q)` at
`q = (2 / 3) ^ M` is NOT equal to `a / b` in `ℤ_2`. -/
theorem tschakaloff_pade_2adic_irrational {M : ℕ} (hM : 1 ≤ M)
    (a : ℤ) (b : ℕ) (hb : Odd b) :
    ∃ N : ℕ, ¬ ((2 : ℤ) ^ (S_exp M N) ∣
      ((b : ℤ) * S_int M N - a * (3 : ℤ) ^ (S_exp M N))) := by
  by_contra hall
  push Not at hall
  -- Choose k large enough that 2^(2 * V_exp M k) > (180 * (|a| + b))^2 * 3^(2 * D_exp M k)
  let H : ℕ := (180 * (a.natAbs + b)) ^ 2 + 1
  let k : ℕ := H + 14
  have hk : 1 ≤ k := by omega
  let N : ℕ := 8 * k + 1
  have hS_ge : V_exp M k + 1 ≤ S_exp M N := by
    unfold V_exp S_exp
    have htri : N * (N + 1) / 2 = 32 * k ^ 2 + 12 * k + 1 := by
      have : N * (N + 1) = 2 * (32 * k ^ 2 + 12 * k + 1) := by
        dsimp only [N]
        ring
      rw [this]
      omega
    rw [htri]
    have hV2 := two_mul_V_exp M k
    unfold V_exp at hV2
    nlinarith
  have hcong : (2 : ℤ) ^ (V_exp M k + 1) ∣
      ((b : ℤ) * S_int M N - a * (3 : ℤ) ^ (S_exp M N)) :=
    dvd_trans (pow_dvd_pow 2 hS_ge) (hall N)
  obtain ⟨hL_ne, hL_dvd⟩ := linear_form_exact_val_of_cong hM hk (le_refl N) hb hcong
  have hL_ge : (2 : ℤ) ^ (V_exp M k) ≤ |P_int M k * a - Q_int M k * (b : ℤ)| := by
    obtain ⟨t, ht⟩ := hL_dvd
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0, mul_zero] at ht
      exact hL_ne ht
    have ht1 : (1 : ℤ) ≤ |t| := Int.one_le_abs ht_ne
    rw [ht, abs_mul, abs_of_nonneg (pow_nonneg (by omega) _)]
    calc (2 : ℤ) ^ (V_exp M k) = (2 : ℤ) ^ (V_exp M k) * 1 := (mul_one _).symm
      _ ≤ (2 : ℤ) ^ (V_exp M k) * |t| :=
          mul_le_mul_of_nonneg_left ht1 (pow_nonneg (by omega) _)
  have hL_le := linear_form_abs_le hM hk a b
  have hineq_int : (2 : ℤ) ^ (V_exp M k) ≤
      180 * (|a| + (b : ℤ)) * (3 : ℤ) ^ (D_exp M k) := le_trans hL_ge hL_le
  -- Cast to ℕ and square both sides (pure ℕ arithmetic, zero real logs!)
  have hineq_nat : 2 ^ (V_exp M k) ≤ (180 * (a.natAbs + b)) * 3 ^ (D_exp M k) := by
    have ha_eq : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
    rw [ha_eq] at hineq_int
    exact_mod_cast hineq_int
  have hsq : 2 ^ (2 * V_exp M k) ≤ H * 3 ^ (2 * D_exp M k) := by
    have h1 : (2 ^ (V_exp M k)) ^ 2 ≤ ((180 * (a.natAbs + b)) * 3 ^ (D_exp M k)) ^ 2 :=
      Nat.pow_le_pow_left hineq_nat 2
    rw [← pow_mul, mul_comm (V_exp M k) 2, mul_pow, ← pow_mul, mul_comm (D_exp M k) 2] at h1
    have hH : (180 * (a.natAbs + b)) ^ 2 ≤ H := by omega
    exact le_trans h1 (Nat.mul_le_mul_right _ hH)
  -- Key numerical inequality: 2^55 > 2 * 3^34 and 3^8 < 2^13
  have h55 : 2 * 3 ^ 34 ≤ 2 ^ 55 := by norm_num
  have h38 : 3 ^ 8 ≤ 2 ^ 13 := by norm_num
  have hV_lb : 55 * (M * k ^ 2) ≤ 2 * V_exp M k := by
    rw [two_mul_V_exp M k]
    nlinarith
  have hlhs : 2 ^ (M * k ^ 2) * (3 ^ 34) ^ (M * k ^ 2) ≤ 2 ^ (2 * V_exp M k) := by
    calc 2 ^ (M * k ^ 2) * (3 ^ 34) ^ (M * k ^ 2)
        = (2 * 3 ^ 34) ^ (M * k ^ 2) := (mul_pow _ _ _).symm
      _ ≤ (2 ^ 55) ^ (M * k ^ 2) := Nat.pow_le_pow_left h55 _
      _ = 2 ^ (55 * (M * k ^ 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 * V_exp M k) := Nat.pow_le_pow_right (by omega) hV_lb
  have hrhs : 3 ^ (2 * D_exp M k) ≤ (3 ^ 34) ^ (M * k ^ 2) * 2 ^ (13 * (M * k)) := by
    have hD : 2 * D_exp M k = 34 * (M * k ^ 2) + 8 * (M * k) := by
      unfold D_exp
      ring
    rw [hD, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul_left _ (by
      calc 3 ^ (8 * (M * k))
          = (3 ^ 8) ^ (M * k) := pow_mul 3 8 (M * k)
        _ ≤ (2 ^ 13) ^ (M * k) := Nat.pow_le_pow_left h38 _
        _ = 2 ^ (13 * (M * k)) := (pow_mul 2 13 (M * k)).symm)
  have hcomb : 2 ^ (M * k ^ 2) * (3 ^ 34) ^ (M * k ^ 2) ≤
      (H * 2 ^ (13 * (M * k))) * (3 ^ 34) ^ (M * k ^ 2) := by
    calc 2 ^ (M * k ^ 2) * (3 ^ 34) ^ (M * k ^ 2)
        ≤ 2 ^ (2 * V_exp M k) := hlhs
      _ ≤ H * 3 ^ (2 * D_exp M k) := hsq
      _ ≤ H * ((3 ^ 34) ^ (M * k ^ 2) * 2 ^ (13 * (M * k))) := Nat.mul_le_mul_left H hrhs
      _ = (H * 2 ^ (13 * (M * k))) * (3 ^ 34) ^ (M * k ^ 2) := by ring
  have hcancel : 2 ^ (M * k ^ 2) ≤ H * 2 ^ (13 * (M * k)) :=
    Nat.le_of_mul_le_mul_right hcomb (by positivity)
  have hsplit_pow : 13 * (M * k) + k ≤ M * k ^ 2 := by
    have hk14 : 14 ≤ k := by omega
    have h1 : 14 * (M * k) ≤ M * k ^ 2 := by
      have : 14 * k ≤ k ^ 2 := by nlinarith
      calc 14 * (M * k) = M * (14 * k) := by ring
        _ ≤ M * k ^ 2 := Nat.mul_le_mul_left M this
    have h2 : k ≤ M * k := Nat.le_mul_of_pos_left k hM
    omega
  have hgt : H * 2 ^ (13 * (M * k)) < 2 ^ (M * k ^ 2) := by
    have hHlt : H < 2 ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    calc H * 2 ^ (13 * (M * k))
        < 2 ^ k * 2 ^ (13 * (M * k)) :=
          Nat.mul_lt_mul_of_pos_right hHlt (by positivity)
      _ = 2 ^ (13 * (M * k) + k) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (M * k ^ 2) := Nat.pow_le_pow_right (by omega) hsplit_pow
  omega

/-- **Golden-Ratio Tschakaloff Padé Effective Finite-Scale Height Lower Bound**:
For EVERY `M ≥ 1`, `k ≥ 1`, `a : ℤ`, and odd `b : ℕ` agreeing with `T_q(-q)` modulo
`2 ^ (V_exp M (k + 1))`, we have the effective lower bound
`(2 : ℝ) ^ (V_exp M k) ≤ ((|a| + (b : ℤ) : ℤ) : ℝ) * 180 * (3 : ℝ) ^ (D_exp M (k + 1))`. -/
theorem tschakaloff_pade_effective_height_bound {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    (a : ℤ) (b : ℕ) (hb : Odd b)
    (hcong : (2 : ℤ) ^ (V_exp M (k + 1)) ∣
      ((b : ℤ) * S_int M (8 * (k + 1) + 1) - a * (3 : ℤ) ^ (S_exp M (8 * (k + 1) + 1)))) :
    (2 : ℝ) ^ (V_exp M k) ≤
      ((|a| + (b : ℤ) : ℤ) : ℝ) * 180 * (3 : ℝ) ^ (D_exp M (k + 1)) := by
  have hv_lt : V_exp M k + 1 ≤ V_exp M (k + 1) := V_exp_strictMono hM (Nat.lt_succ_self k)
  have hcong' : (2 : ℤ) ^ (V_exp M k + 1) ∣
      ((b : ℤ) * S_int M (8 * (k + 1) + 1) - a * (3 : ℤ) ^ (S_exp M (8 * (k + 1) + 1))) :=
    dvd_trans (pow_dvd_pow 2 hv_lt) hcong
  obtain ⟨hL_ne, hL_dvd⟩ :=
    linear_form_exact_val_of_cong hM hk (by omega : 8 * k + 1 ≤ 8 * (k + 1) + 1) hb hcong'
  have hL_ge : (2 : ℤ) ^ (V_exp M k) ≤ |P_int M k * a - Q_int M k * (b : ℤ)| := by
    obtain ⟨t, ht⟩ := hL_dvd
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0, mul_zero] at ht
      exact hL_ne ht
    have ht1 : (1 : ℤ) ≤ |t| := Int.one_le_abs ht_ne
    rw [ht, abs_mul, abs_of_nonneg (pow_nonneg (by omega) _)]
    calc (2 : ℤ) ^ (V_exp M k) = (2 : ℤ) ^ (V_exp M k) * 1 := (mul_one _).symm
      _ ≤ (2 : ℤ) ^ (V_exp M k) * |t| :=
          mul_le_mul_of_nonneg_left ht1 (pow_nonneg (by omega) _)
  have hL_le : |P_int M k * a - Q_int M k * (b : ℤ)| ≤
      180 * (|a| + (b : ℤ)) * (3 : ℤ) ^ (D_exp M (k + 1)) := by
    calc |P_int M k * a - Q_int M k * (b : ℤ)|
        ≤ 180 * (|a| + (b : ℤ)) * (3 : ℤ) ^ (D_exp M k) := linear_form_abs_le hM hk a b
      _ ≤ 180 * (|a| + (b : ℤ)) * (3 : ℤ) ^ (D_exp M (k + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_right₀ (by omega) (D_exp_mono M (Nat.le_succ k))
  have hint : (2 : ℤ) ^ (V_exp M k) ≤ (|a| + (b : ℤ)) * 180 * (3 : ℤ) ^ (D_exp M (k + 1)) := by
    linarith
  exact_mod_cast hint

/-! ### Unconditional Exclusion of `V_sqrt_balanced` from ALL `ℤ_{(2)}`-Rational & Positive Orbits -/

private lemma orbit_rat_sum_identity {q : ℕ} {eps : ℕ → ℕ} {a : ℕ → ℤ}
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (eps t : ℤ)) :
    ∀ L : ℕ,
      (2 / 3 : ℚ) ^ L * (a L : ℚ) - (a 0 : ℚ) =
        ((q : ℚ) / 3) * ∑ t ∈ Finset.range L, (2 / 3 : ℚ) ^ t * (eps t : ℚ) := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have hstep : (2 : ℚ) * (a (L + 1) : ℚ) = 3 * (a L : ℚ) + (q : ℚ) * (eps L : ℚ) := by
      exact_mod_cast horb L
    rw [pow_succ]
    linear_combination (1 / 3 : ℚ) * (2 / 3 : ℚ) ^ L * hstep

private lemma vSqrtBalancedT_strictMono {K : ℕ} (hK : 1 ≤ K) :
    StrictMono (vSqrtBalancedT K) := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  simp only [vSqrtBalancedT, vSqrtBalancedGap]
  split_ifs <;> omega

private lemma vSqrtBalancedT_ge_id {K : ℕ} (hK : 1 ≤ K) :
    ∀ n, n ≤ vSqrtBalancedT K n := by
  intro n
  induction n with
  | zero => simp [vSqrtBalancedT]
  | succ r ih =>
    have hlt : vSqrtBalancedT K r < vSqrtBalancedT K (r + 1) :=
      vSqrtBalancedT_strictMono hK (Nat.lt_succ_self r)
    omega

private lemma vSqrtBalancedEps_sum_eq {K : ℕ} (hK : 1 ≤ K) :
    ∀ M : ℕ,
      ∑ t ∈ Finset.range (vSqrtBalancedT K M), (2 / 3 : ℚ) ^ t * (vSqrtBalancedEps K t : ℚ) =
        ∑ n ∈ Finset.range M, (2 / 3 : ℚ) ^ (vSqrtBalancedT K n) := by
  intro M
  have hmono := vSqrtBalancedT_strictMono hK
  have hge := vSqrtBalancedT_ge_id hK
  induction M with
  | zero => simp [vSqrtBalancedT]
  | succ n ih =>
    have hle : vSqrtBalancedT K n ≤ vSqrtBalancedT K (n + 1) :=
      le_of_lt (hmono (Nat.lt_succ_self n))
    have hsplit : ∑ t ∈ Finset.range (vSqrtBalancedT K (n + 1)),
          (2 / 3 : ℚ) ^ t * (vSqrtBalancedEps K t : ℚ) =
        (∑ t ∈ Finset.range (vSqrtBalancedT K n), (2 / 3 : ℚ) ^ t * (vSqrtBalancedEps K t : ℚ)) +
        ∑ t ∈ Finset.Ico (vSqrtBalancedT K n) (vSqrtBalancedT K (n + 1)),
          (2 / 3 : ℚ) ^ t * (vSqrtBalancedEps K t : ℚ) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) hle).symm
    rw [hsplit, ih, Finset.sum_range_succ]
    congr 1
    have hIco : Finset.Ico (vSqrtBalancedT K n) (vSqrtBalancedT K (n + 1)) =
        insert (vSqrtBalancedT K n)
          (Finset.Ico (vSqrtBalancedT K n + 1) (vSqrtBalancedT K (n + 1))) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      have hlt : vSqrtBalancedT K n < vSqrtBalancedT K (n + 1) := hmono (Nat.lt_succ_self n)
      omega
    have hnotmem : vSqrtBalancedT K n ∉
        Finset.Ico (vSqrtBalancedT K n + 1) (vSqrtBalancedT K (n + 1)) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIco, Finset.sum_insert hnotmem]
    have heps1 : vSqrtBalancedEps K (vSqrtBalancedT K n) = 1 := by
      have hex : ∃ r ≤ vSqrtBalancedT K n, vSqrtBalancedT K r = vSqrtBalancedT K n :=
        ⟨n, hge n, rfl⟩
      simp [vSqrtBalancedEps, hex]
    have hrest0 : ∑ t ∈ Finset.Ico (vSqrtBalancedT K n + 1) (vSqrtBalancedT K (n + 1)),
        (2 / 3 : ℚ) ^ t * (vSqrtBalancedEps K t : ℚ) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro t ht
      simp only [Finset.mem_Ico] at ht
      have heps0 : vSqrtBalancedEps K t = 0 := by
        have hno : ¬ ∃ r ≤ t, vSqrtBalancedT K r = t := by
          rintro ⟨r, _, hr⟩
          by_cases hrn : r ≤ n
          · have : vSqrtBalancedT K r ≤ vSqrtBalancedT K n := hmono.monotone hrn
            omega
          · have : n + 1 ≤ r := by omega
            have : vSqrtBalancedT K (n + 1) ≤ vSqrtBalancedT K r := hmono.monotone this
            omega
        simp [vSqrtBalancedEps, hno]
      simp [heps0]
    rw [heps1, hrest0]
    simp

/-- **Unconditional Exclusion of `V_sqrt_balanced` from ALL `ℤ_{(2)}`-Rational Orbits**:
For EVERY `K ≥ 1`, EVERY odd `q ≥ 1`, and EVERY integer sequence `a : ℕ → ℤ` satisfying
`2 * a (t + 1) = 3 * a t + q * vSqrtBalancedEps K t`, we derive `False`. -/
theorem vSqrtBalanced_no_rational_orbit {K q : ℕ} (hK : 1 ≤ K) (hq : Odd q)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (vSqrtBalancedEps K t : ℤ)) :
    False := by
  let M : ℕ := K * (K + 1)
  have hM : 1 ≤ M := Nat.mul_pos (by omega) (by omega)
  have hq_pos : 1 ≤ q := by
    obtain ⟨r, hr⟩ := hq
    omega
  have hq_ne : (q : ℚ) ≠ 0 := by positivity
  -- Apply the exact 2-adic telescoping identity to V_sqrt_balanced
  have htel := gap_word_telescoping_identity hK (T := vSqrtBalancedT K) (x := vSqrtBalancedX K)
    (g := vSqrtBalancedGap K) rfl rfl (vSqrtBalancedX_strictMono hK)
    (fun k => by unfold vSqrtBalancedGap; split_ifs <;> simp)
    (fun k => by
      unfold vSqrtBalancedGap
      by_cases hmod : k % 2 = 0
      · have h1 : (k + 1) % 2 = 1 := by omega
        simp [hmod, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp [hmod, h1])
    (fun k n hlo hhi => by
      simp only [vSqrtBalancedT, Nat.add_sub_cancel_left]
      rw [vSqrtBalancedBlock_eq hK hlo hhi])
  have hT_x := vSqrtBalanced_transition_times hK
  -- Express the rational orbit identity at time T(x m) in terms of S_N M (m - 1)
  let D₁ : ℤ := (3 : ℤ) ^ K - (2 : ℤ) ^ K
  let D₂ : ℤ := (3 : ℤ) ^ (K + 1) - (2 : ℤ) ^ (K + 1)
  let B : ℕ := q * 3 ^ (K - 1)
  let A_raw : ℤ := (q : ℤ) * (2 : ℤ) ^ K * (3 : ℤ) ^ (K - 1) -
      (q : ℤ) * (3 : ℤ) ^ (K - 1) * D₂ - D₁ * D₂ * a 0
  have hB_odd : Odd B := Odd.mul hq (Odd.pow (by decide : Odd 3))
  have hD₁_ne : (D₁ : ℚ) ≠ 0 := by
    push_cast [D₁]
    exact three_pow_sub_two_pow_ne_zero hK
  have hD₂_ne : (D₂ : ℚ) ≠ 0 := by
    push_cast [D₂]
    exact three_pow_sub_two_pow_ne_zero (by omega)
  -- For every N : ℕ, at m = N + 1 we get an exact integer identity
  have hcong_raw : ∀ N : ℕ, ∃ R : ℤ,
      (B : ℤ) * (2 : ℤ) ^ K * (3 : ℤ) ^ (S_exp M (N + 1) - S_exp M N) * S_int M N -
        A_raw * (3 : ℤ) ^ (S_exp M (N + 1)) =
      (2 : ℤ) ^ (S_exp M (N + 1)) * R := by
    intro N
    let m := N + 1
    have hTm : vSqrtBalancedT K (vSqrtBalancedX K m) = S_exp M m := hT_x m
    have horb_m := orbit_rat_sum_identity horb (vSqrtBalancedT K (vSqrtBalancedX K m))
    rw [vSqrtBalancedEps_sum_eq hK (vSqrtBalancedX K m), hTm] at horb_m
    have htel_m := htel m
    rw [hTm] at htel_m
    -- Connect ∑ k ∈ Ico 1 m, (-1)^k * (2/3)^(T (x k)) to tschakaloffPartialSum M N - 1
    have hsum_eq : ∑ k ∈ Finset.Ico 1 m, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (vSqrtBalancedT K (vSqrtBalancedX K k)) =
        tschakaloffPartialSum M N - 1 := by
      have hS_split : tschakaloffPartialSum M N =
          1 + ∑ k ∈ Finset.Ico 1 m,
            ((2 / 3 : ℚ) ^ M) ^ (k * (k - 1) / 2) * (-((2 / 3 : ℚ) ^ M)) ^ k := by
        unfold tschakaloffPartialSum
        have hIco : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
          ext r
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        have hnotmem : 0 ∉ Finset.Ico 1 (N + 1) := by simp
        rw [hIco, Finset.sum_insert hnotmem]
        simp [m]
      rw [hS_split, add_sub_cancel_left]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hT_x k, neg_pow ((2 / 3 : ℚ) ^ M) k]
      have hmul : ((2 / 3 : ℚ) ^ M) ^ (k * (k - 1) / 2) * ((2 / 3 : ℚ) ^ M) ^ k =
          (2 / 3 : ℚ) ^ (M * (k * (k + 1) / 2)) := by
        rw [← pow_add, ← pow_mul, tri_add_self]
      calc (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (M * (k * (k + 1) / 2))
          = (-1 : ℚ) ^ k * (((2 / 3 : ℚ) ^ M) ^ (k * (k - 1) / 2) * ((2 / 3 : ℚ) ^ M) ^ k) := by
            rw [hmul]
        _ = ((2 / 3 : ℚ) ^ M) ^ (k * (k - 1) / 2) * ((-1 : ℚ) ^ k * ((2 / 3 : ℚ) ^ M) ^ k) := by
            ring
    rw [hsum_eq] at htel_m
    have hg0 : vSqrtBalancedGap K 0 = K := by simp [vSqrtBalancedGap]
    simp only [hg0, ↓reduceIte] at htel_m
    -- Integer numerator for D₁ * D₂ * alphaGap (vSqrtBalancedGap K (m - 1))
    have hD₁_qne : ((3 : ℚ) ^ K - (2 : ℚ) ^ K) ≠ 0 := three_pow_sub_two_pow_ne_zero hK
    have hD₂_qne : ((3 : ℚ) ^ (K + 1) - (2 : ℚ) ^ (K + 1)) ≠ 0 :=
      three_pow_sub_two_pow_ne_zero (by omega)
    have hZ_exists : ∃ Z : ℤ, (Z : ℚ) = (D₁ : ℚ) * (D₂ : ℚ) * alphaGap (vSqrtBalancedGap K (m - 1)) := by
      unfold vSqrtBalancedGap
      split_ifs
      · refine ⟨-(3 : ℤ) ^ (K - 1) * D₂, ?_⟩
        unfold alphaGap
        push_cast [D₁, D₂]
        field_simp [hD₁_qne]
      · refine ⟨-(3 : ℤ) ^ K * D₁, ?_⟩
        unfold alphaGap
        rw [Nat.add_sub_cancel]
        push_cast [D₁, D₂]
        field_simp [hD₂_qne]
    obtain ⟨Z, hZ⟩ := hZ_exists
    refine ⟨D₁ * D₂ * a (S_exp M m) - (q : ℤ) * Z, ?_⟩
    -- Combine horb_m and htel_m in ℚ
    have hcomb : ((a 0 : ℚ) - (2 / 3 : ℚ) ^ (S_exp M m) * (a (S_exp M m) : ℚ)) / (q : ℚ) =
        alphaGap K - cK_const K * (tschakaloffPartialSum M N - 1) -
          alphaGap (vSqrtBalancedGap K (m - 1)) * (2 / 3 : ℚ) ^ (S_exp M m) := by
      have h1 : -(1 / 3 : ℚ) * (∑ n ∈ Finset.range (vSqrtBalancedX K m),
            (2 / 3 : ℚ) ^ (vSqrtBalancedT K n)) =
          ((a 0 : ℚ) - (2 / 3 : ℚ) ^ (S_exp M m) * (a (S_exp M m) : ℚ)) / (q : ℚ) := by
        field_simp [hq_ne]
        linarith
      linarith
    have hS_le : S_exp M N ≤ S_exp M m := by
      unfold S_exp
      refine Nat.mul_le_mul_left M ?_
      exact Nat.div_le_div_right (by dsimp only [m]; nlinarith)
    have hrat_eq :
        ((B : ℤ) * (2 : ℤ) ^ K * (3 : ℤ) ^ (S_exp M m - S_exp M N) * S_int M N -
          A_raw * (3 : ℤ) ^ (S_exp M m) : ℚ) =
        ((2 : ℤ) ^ (S_exp M m) * (D₁ * D₂ * a (S_exp M m) - (q : ℤ) * Z) : ℚ) := by
      push_cast
      rw [S_int_spec M N]
      have h3split : (3 : ℚ) ^ (S_exp M m - S_exp M N) * (3 : ℚ) ^ (S_exp M N) =
          (3 : ℚ) ^ (S_exp M m) := by
        rw [← pow_add, Nat.sub_add_cancel hS_le]
      have hB_cast : (B : ℚ) = (q : ℚ) * (3 : ℚ) ^ (K - 1) := by
        dsimp only [B]
        push_cast
        rfl
      have hA_cast : (A_raw : ℚ) = (q : ℚ) * (2 : ℚ) ^ K * (3 : ℚ) ^ (K - 1) -
          (q : ℚ) * (3 : ℚ) ^ (K - 1) * (D₂ : ℚ) - (D₁ : ℚ) * (D₂ : ℚ) * (a 0 : ℚ) := by
        dsimp only [A_raw]
        push_cast
        rfl
      have halphaK : (D₁ : ℚ) * (D₂ : ℚ) * alphaGap K = -(3 : ℚ) ^ (K - 1) * (D₂ : ℚ) := by
        unfold alphaGap
        push_cast [D₁, D₂]
        field_simp [hD₁_qne]
      have hcK : (D₁ : ℚ) * (D₂ : ℚ) * cK_const K = (2 : ℚ) ^ K * (3 : ℚ) ^ (K - 1) := by
        rw [cK_const_eq hK]
        push_cast [D₁, D₂]
        field_simp [hD₁_qne, hD₂_qne]
      have h3m_ne : (3 : ℚ) ^ (S_exp M m) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h23 : (2 / 3 : ℚ) ^ (S_exp M m) = (2 : ℚ) ^ (S_exp M m) / (3 : ℚ) ^ (S_exp M m) :=
        div_pow 2 3 _
      -- Multiply hcomb by q * D₁ * D₂ * 3^(S_exp M m)
      have hmul_comb := congrArg (fun x => (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ (S_exp M m) * x) hcomb
      have hlhs_m : (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ (S_exp M m) *
          (((a 0 : ℚ) - (2 / 3 : ℚ) ^ (S_exp M m) * (a (S_exp M m) : ℚ)) / (q : ℚ)) =
          (D₁ : ℚ) * (D₂ : ℚ) * (a 0 : ℚ) * (3 : ℚ) ^ (S_exp M m) -
          (2 : ℚ) ^ (S_exp M m) * (D₁ : ℚ) * (D₂ : ℚ) * (a (S_exp M m) : ℚ) := by
        rw [h23]
        field_simp [hq_ne, h3m_ne]
      have hrhs_m : (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ (S_exp M m) *
          (alphaGap K - cK_const K * (tschakaloffPartialSum M N - 1) -
            alphaGap (vSqrtBalancedGap K (m - 1)) * (2 / 3 : ℚ) ^ (S_exp M m)) =
          -(q : ℚ) * (3 : ℚ) ^ (K - 1) * (D₂ : ℚ) * (3 : ℚ) ^ (S_exp M m) -
          (q : ℚ) * (2 : ℚ) ^ K * (3 : ℚ) ^ (K - 1) * (3 : ℚ) ^ (S_exp M m) *
            (tschakaloffPartialSum M N - 1) -
          (q : ℚ) * (Z : ℚ) * (2 : ℚ) ^ (S_exp M m) := by
        rw [h23]
        have h1 : (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ (S_exp M m) * alphaGap K =
            (q : ℚ) * (3 : ℚ) ^ (S_exp M m) * ((D₁ : ℚ) * (D₂ : ℚ) * alphaGap K) := by ring
        have h2 : (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ (S_exp M m) *
            (cK_const K * (tschakaloffPartialSum M N - 1)) =
            (q : ℚ) * (3 : ℚ) ^ (S_exp M m) * ((D₁ : ℚ) * (D₂ : ℚ) * cK_const K) *
              (tschakaloffPartialSum M N - 1) := by ring
        have h3 : (q : ℚ) * (D₁ : ℚ) * (D₂ : ℚ) * (3 : ℚ) ^ (S_exp M m) *
            (alphaGap (vSqrtBalancedGap K (m - 1)) *
              ((2 : ℚ) ^ (S_exp M m) / (3 : ℚ) ^ (S_exp M m))) =
            (q : ℚ) * ((D₁ : ℚ) * (D₂ : ℚ) * alphaGap (vSqrtBalancedGap K (m - 1))) *
              (2 : ℚ) ^ (S_exp M m) * ((3 : ℚ) ^ (S_exp M m) / (3 : ℚ) ^ (S_exp M m)) := by ring
        rw [mul_sub, mul_sub, h1, h2, h3, halphaK, hcK, ← hZ, div_self h3m_ne]
        ring
      rw [hlhs_m, hrhs_m] at hmul_comb
      rw [hB_cast, hA_cast]
      have hterm1 : (q : ℚ) * (3 : ℚ) ^ (K - 1) * (2 : ℚ) ^ K * (3 : ℚ) ^ (S_exp M m - S_exp M N) *
          ((3 : ℚ) ^ (S_exp M N) * tschakaloffPartialSum M N) =
          (q : ℚ) * (2 : ℚ) ^ K * (3 : ℚ) ^ (K - 1) *
            ((3 : ℚ) ^ (S_exp M m - S_exp M N) * (3 : ℚ) ^ (S_exp M N)) *
            tschakaloffPartialSum M N := by ring
      rw [hterm1, h3split]
      linarith
    exact_mod_cast hrat_eq
  -- Step 1: Plug in N = 0 to prove 2 ^ K ∣ A_raw
  obtain ⟨R₀, hR₀⟩ := hcong_raw 0
  have hK_le_S1 : K ≤ S_exp M 1 := by
    unfold S_exp
    dsimp only [M]
    nlinarith
  have h2K_dvd_A3 : (2 : ℤ) ^ K ∣ A_raw * (3 : ℤ) ^ (S_exp M 1) := by
    have h1 : (2 : ℤ) ^ K ∣ (B : ℤ) * (2 : ℤ) ^ K * (3 : ℤ) ^ (S_exp M 1 - S_exp M 0) * S_int M 0 :=
      ⟨(B : ℤ) * (3 : ℤ) ^ (S_exp M 1 - S_exp M 0) * S_int M 0, by ring⟩
    have h2 : (2 : ℤ) ^ K ∣ (2 : ℤ) ^ (S_exp M 1) * R₀ :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 hK_le_S1) R₀
    have hsub : A_raw * (3 : ℤ) ^ (S_exp M 1) =
        (B : ℤ) * (2 : ℤ) ^ K * (3 : ℤ) ^ (S_exp M 1 - S_exp M 0) * S_int M 0 -
        (2 : ℤ) ^ (S_exp M 1) * R₀ := by linarith
    rw [hsub]
    exact dvd_sub h1 h2
  have h2K_dvd_A : (2 : ℤ) ^ K ∣ A_raw :=
    (int_isCoprime_two_pow_three_pow K (S_exp M 1)).dvd_of_dvd_mul_right h2K_dvd_A3
  obtain ⟨A, hA⟩ := h2K_dvd_A
  -- Step 2: For every N : ℕ, divide out 2^K and 3^(S_exp M (N + 1) - S_exp M N)
  have hall : ∀ N : ℕ, (2 : ℤ) ^ (S_exp M N) ∣
      ((B : ℤ) * S_int M N - A * (3 : ℤ) ^ (S_exp M N)) := by
    intro N
    obtain ⟨RN, hRN⟩ := hcong_raw N
    have hS_le : S_exp M N ≤ S_exp M (N + 1) := by
      unfold S_exp
      refine Nat.mul_le_mul_left M ?_
      exact Nat.div_le_div_right (by nlinarith)
    have hgap : S_exp M N + K ≤ S_exp M (N + 1) := by
      unfold S_exp
      have htri : (N + 1) * (N + 1 + 1) / 2 = N * (N + 1) / 2 + (N + 1) := by
        have heven : 2 ∣ N * (N + 1) := (Nat.even_mul_succ_self N).two_dvd
        obtain ⟨t, ht⟩ := heven
        have h1 : (N + 1) * (N + 1 + 1) = 2 * (t + (N + 1)) := by nlinarith
        rw [ht, h1]
        omega
      rw [htri, Nat.mul_add M]
      have hK_le : K ≤ M * (N + 1) :=
        calc K ≤ K * (K + 1) := Nat.le_mul_of_pos_right K (by omega)
          _ = M := rfl
          _ ≤ M * (N + 1) := Nat.le_mul_of_pos_right M (by omega)
      omega
    have h3split : (3 : ℤ) ^ (S_exp M (N + 1)) =
        (3 : ℤ) ^ (S_exp M (N + 1) - S_exp M N) * (3 : ℤ) ^ (S_exp M N) := by
      rw [← pow_add, Nat.sub_add_cancel hS_le]
    have h2split : (2 : ℤ) ^ (S_exp M (N + 1)) =
        (2 : ℤ) ^ K * ((2 : ℤ) ^ (S_exp M N) * (2 : ℤ) ^ (S_exp M (N + 1) - S_exp M N - K)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hA, h3split, h2split] at hRN
    have hfac : (2 : ℤ) ^ K * ((3 : ℤ) ^ (S_exp M (N + 1) - S_exp M N) *
          ((B : ℤ) * S_int M N - A * (3 : ℤ) ^ (S_exp M N))) =
        (2 : ℤ) ^ K * ((2 : ℤ) ^ (S_exp M N) *
          ((2 : ℤ) ^ (S_exp M (N + 1) - S_exp M N - K) * RN)) := by
      linarith
    have h2Kne : (2 : ℤ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
    have hcancel := mul_left_cancel₀ h2Kne hfac
    have hdvd : (2 : ℤ) ^ (S_exp M N) ∣
        (3 : ℤ) ^ (S_exp M (N + 1) - S_exp M N) *
          ((B : ℤ) * S_int M N - A * (3 : ℤ) ^ (S_exp M N)) :=
      ⟨(2 : ℤ) ^ (S_exp M (N + 1) - S_exp M N - K) * RN, hcancel⟩
    exact (int_isCoprime_two_pow_three_pow (S_exp M N) (S_exp M (N + 1) - S_exp M N)).dvd_of_dvd_mul_left hdvd
  -- Step 3: Contradict Golden-Ratio Tschakaloff Padé 2-adic irrationality!
  obtain ⟨N, hN⟩ := tschakaloff_pade_2adic_irrational hM A B hB_odd
  exact hN (hall N)

/-- **Unconditional Exclusion of `V_sqrt_balanced` from ALL Positive `3/2`-Orbits**:
For EVERY `K ≥ 1`, NO integer `3/2`-orbit (`2 * a (t + 1) = 3 * a t + vSqrtBalancedEps K t`)
exists. -/
theorem vSqrtBalanced_no_positive_orbit {K : ℕ} (hK : 1 ≤ K)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (vSqrtBalancedEps K t : ℤ)) :
    False :=
  vSqrtBalanced_no_rational_orbit hK odd_one a (fun t => by simpa using horb t)

end TschakaloffGoldenRatioPade


