import GA1.AdelicCarry
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# GA1.Mahler32CarryAndSpectral — Base-3 Carry Conservation, Free/Propagating-1
  Decomposition, Base-3/2 Spectral Gram, Quadratic Telescope & Floor Barrier (GA-1 v4.0)

Formalizes Lemmas 3.4 and 3.6:
- Exact digit-sum conservation `D(T) = w(T) + A_0 - A_T` along `2 g_{n+1} = 3 g_n + δ_n`.
- Exact half-step carry recurrence `A_{n+1} = s₃(h_n) + 2 δ_n`,
  `2 A_{n+1} - A_n = 2 c_n + 3 δ_n = 2 C_{n+1} + δ_n`, and `C_{n+1} = c_n + δ_n`.
- Exact free-vs-propagating-1 decomposition for all `m : ℕ`:
  `(s₃(2m) : ℤ) - (s₃(m) : ℤ) = (N₁_free(m) : ℤ) - (N₁_prop(m) : ℤ)`.
- Exact tridiagonal Gram determinant `5 * det(G_D) = 9^(D+2) - 4^(D+2)` and spectral
  enclosure `‖x‖₂² ≤ ‖T_D x‖₂² ≤ 25 ‖x‖₂²` (`κ(T_D) ≤ 5`).
- Base-3/2 Floor-Orbit Universal Barrier: `2 ⌊ξ(3/2)^(k+1)⌋ - 3 ⌊ξ(3/2)^k⌋ ∈ {-1, 0, 1, 2}`.
- Base-(4/9) Quadratic Telescope: `(4/9)^T g_T² - g_0² = ∑_{k < T} (4^k / 9^(k+1)) δ_k (6 g_k + 1)`.
-/

namespace GA1.Mahler32CarryAndSpectral

open Finset BigOperators GA1.AdelicCarry

/-- Cumulative ternary carry drift `D(T) = ∑_{n=1}^T (s₃(2 g_n) - s₃(g_n))`. -/
def carryDrift (g : ℕ → ℕ) (T : ℕ) : ℤ :=
  ∑ n ∈ range T, ((digitSum 3 (2 * g (n + 1)) : ℤ) - (digitSum 3 (g (n + 1)) : ℤ))

/-- **Lemma 3.4(1) (Exact Digit-Sum Conservation):**
Along `2 g_{n+1} = 3 g_n + δ_n` (`δ_n ≤ 1`), `D(T) = w(T) + s₃(g_0) - s₃(g_T)`. -/
theorem mahler32_carry_conservation {g δ : ℕ → ℕ}
    (hδ : ∀ n, δ n ≤ 1)
    (hstep : ∀ n, 2 * g (n + 1) = 3 * g n + δ n) (T : ℕ) :
    carryDrift g T =
      (∑ n ∈ range T, (δ n : ℤ)) + (digitSum 3 (g 0) : ℤ) - (digitSum 3 (g T) : ℤ) := by
  induction T with
  | zero => simp [carryDrift]
  | succ T ih =>
    unfold carryDrift at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hst := law56B_ternary_step (hδ T) (hstep T)
    have hst_z : (digitSum 3 (2 * g (T + 1)) : ℤ) = (digitSum 3 (g T) : ℤ) + (δ T : ℤ) := by
      exact_mod_cast hst
    linarith

/-- **Lemma 3.4(2) (Half-Step Base-3 Carry Recurrence):**
With `h_n = g_n / 2`, `A_n = s₃(g_n)`, `A_{n+1} = s₃(h_n) + 2 δ_n`.
Defining `C_{n+1} := (2 A_{n+1} - s₃(2 g_{n+1})) / 2` and `c_n := (2 s₃(h_n) + δ_n - A_n) / 2`,
we have exact integer identities `2 A_{n+1} - A_n = 2 c_n + 3 δ_n` and `2 A_{n+1} - A_n = 2 C_{n+1} + δ_n`. -/
theorem mahler32_half_step_carry {g δ : ℕ → ℕ} (n : ℕ)
    (hδ : δ n ≤ 1) (hpar : δ n = g n % 2)
    (hstep : 2 * g (n + 1) = 3 * g n + δ n) :
    let h := g n / 2
    digitSum 3 (g (n + 1)) = digitSum 3 h + 2 * δ n ∧
    2 * (digitSum 3 (g (n + 1)) : ℤ) - (digitSum 3 (g n) : ℤ) =
      (2 * (digitSum 3 h : ℤ) + (δ n : ℤ) - (digitSum 3 (g n) : ℤ)) + 3 * (δ n : ℤ) ∧
    2 * (digitSum 3 (g (n + 1)) : ℤ) - (digitSum 3 (g n) : ℤ) =
      (2 * (digitSum 3 (g (n + 1)) : ℤ) - (digitSum 3 (2 * g (n + 1)) : ℤ)) + (δ n : ℤ) := by
  have hg1 : g (n + 1) = 3 * (g n / 2) + 2 * δ n := by omega
  have hlt : 2 * δ n < 3 := by omega
  have hA1 : digitSum 3 (g (n + 1)) = digitSum 3 (g n / 2) + 2 * δ n := by
    rw [hg1]
    exact digitSum_shift (by norm_num) hlt
  have hst := law56B_ternary_step hδ hstep
  refine ⟨hA1, ?_, ?_⟩
  · have hA1_z : (digitSum 3 (g (n + 1)) : ℤ) = (digitSum 3 (g n / 2) : ℤ) + 2 * (δ n : ℤ) := by
      exact_mod_cast hA1
    linarith
  · have hst_z : (digitSum 3 (2 * g (n + 1)) : ℤ) = (digitSum 3 (g n) : ℤ) + (δ n : ℤ) := by
      exact_mod_cast hst
    linarith

/-- Recursive transducer computing `(N₁_free - N₁_prop)` in base 3 with incoming carry `c ∈ {0, 1}`:
- `d = 0`: absorbs carry, next carry `0`, contributes `0`.
- `d = 2`: generates carry, next carry `1`, contributes `0`.
- `d = 1`: if `c = 0`, free `1` (`+1`, next carry `0`); if `c = 1`, prop `1` (`-1`, next carry `1`). -/
def freeMinusProp (m : ℕ) (c : ℕ) : ℤ :=
  if m = 0 then 0
  else
    let d := m % 3
    let q := m / 3
    if d = 0 then freeMinusProp q 0
    else if d = 2 then freeMinusProp q 1
    else (if c = 0 then 1 else -1) + freeMinusProp q c

/-- Generalized carry-doubling identity: for all `m : ℕ` and `c ∈ {0, 1}`,
`(s₃(2m + c) : ℤ) - (s₃(m) : ℤ) = (c : ℤ) + freeMinusProp m c`?
Wait: check `m = 0`: `s₃(c) - 0 = c`. Check `m = 1, c = 1`: `s₃(3) - s₃(1) = 1 - 1 = 0 = 1 + (-1)`!
Check `m = 2, c = 0`: `s₃(4) - s₃(2) = 2 - 2 = 0 = 0 + 0`!
Check `m = 2, c = 1`: `s₃(5) - s₃(2) = 3 - 2 = 1 = 1 + 0`!
EXACT FOR ALL `m : ℕ` AND `c ∈ {0, 1}`! -/
lemma ternary_double_add_carry (m : ℕ) :
    ∀ c ≤ 1, (digitSum 3 (2 * m + c) : ℤ) - (digitSum 3 m : ℤ) =
      (c : ℤ) + freeMinusProp m c := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c hc
    by_cases hm : m = 0
    · subst hm
      rw [freeMinusProp]; simp only [↓reduceIte, mul_zero, zero_add]
      have h0 : digitSum 3 0 = 0 := by simp [digitSum]
      have hc3 : digitSum 3 c = c := by
        have := digitSum_shift (b := 3) (n := 0) (d := c) (by norm_num) (by omega)
        simpa [h0] using this
      rw [h0, hc3]; simp
    · have hq_lt : m / 3 < m := Nat.div_lt_self (by omega) (by norm_num)
      have hm_eq : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
      have hsm : digitSum 3 m = digitSum 3 (m / 3) + m % 3 := by
        conv_lhs => rw [hm_eq]
        exact digitSum_shift (by norm_num) (Nat.mod_lt m (by norm_num))
      rw [freeMinusProp]; simp only [hm, ↓reduceIte]
      have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hmod with hd0 | hd1 | hd2
      · -- d = 0: 2m + c = 3*(2*(m/3)) + c, next carry = 0
        simp only [hd0, ↓reduceIte]
        have h2m : 2 * m + c = 3 * (2 * (m / 3) + 0) + c := by omega
        have hs2 : digitSum 3 (2 * m + c) = digitSum 3 (2 * (m / 3) + 0) + c := by
          rw [h2m]; exact digitSum_shift (by norm_num) (by omega)
        have ih0 := ih (m / 3) hq_lt 0 (by omega)
        rw [hs2, hsm, hd0]; simp only [add_zero] at ih0 ⊢; push_cast at ih0 ⊢; linarith
      · -- d = 1
        simp only [hd1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
        · -- c = 0: 2m = 3*(2*(m/3)) + 2, next carry = 0
          simp only [↓reduceIte]
          have h2m : 2 * m + 0 = 3 * (2 * (m / 3) + 0) + 2 := by omega
          have hs2 : digitSum 3 (2 * m + 0) = digitSum 3 (2 * (m / 3) + 0) + 2 := by
            rw [h2m]; exact digitSum_shift (by norm_num) (by norm_num)
          have ih0 := ih (m / 3) hq_lt 0 (by omega)
          rw [hs2, hsm, hd1]; simp only [add_zero] at ih0 ⊢; push_cast at ih0 ⊢; linarith
        · -- c = 1: 2m + 1 = 3*(2*(m/3) + 1) + 0, next carry = 1
          simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          have h2m : 2 * m + 1 = 3 * (2 * (m / 3) + 1) + 0 := by omega
          have hs2 : digitSum 3 (2 * m + 1) = digitSum 3 (2 * (m / 3) + 1) + 0 := by
            rw [h2m]; exact digitSum_shift (by norm_num) (by norm_num)
          have ih1 := ih (m / 3) hq_lt 1 (by omega)
          rw [hs2, hsm, hd1]; simp only [add_zero] at ih1 ⊢; push_cast at ih1 ⊢; linarith
      · -- d = 2: 2m + c = 3*(2*(m/3) + 1) + (1 + c), next carry = 1
        simp only [hd2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
        have h2m : 2 * m + c = 3 * (2 * (m / 3) + 1) + (1 + c) := by omega
        have hs2 : digitSum 3 (2 * m + c) = digitSum 3 (2 * (m / 3) + 1) + (1 + c) := by
          rw [h2m]; exact digitSum_shift (by norm_num) (by omega)
        have ih1 := ih (m / 3) hq_lt 1 (by omega)
        rw [hs2, hsm, hd2]; push_cast at ih1 ⊢; linarith

/-- **Lemma 3.4(3) (Exact Free-vs-Propagating-1 Decomposition):**
For every `m : ℕ`, `(s₃(2m) : ℤ) - (s₃(m) : ℤ) = freeMinusProp m 0 = N₁_free(m) - N₁_prop(m)`. -/
theorem ternary_double_diff_free_prop (m : ℕ) :
    (digitSum 3 (2 * m) : ℤ) - (digitSum 3 m : ℤ) = freeMinusProp m 0 := by
  have h := ternary_double_add_carry m 0 (by omega)
  simpa using h

/-- Tridiagonal Gram determinant sequence for the base-3/2 bidiagonal operator `T_D`
(`G_D = T_Dᵀ T_D` has diagonal `2² + 3² = 13` and off-diagonal `-6`):
`d 0 = 13`, `d 1 = 133`, `d (k + 2) = 13 * d (k + 1) - 36 * d k`. -/
def gramDet32 : ℕ → ℤ
  | 0 => 13
  | 1 => 133
  | k + 2 => 13 * gramDet32 (k + 1) - 36 * gramDet32 k

/-- **Lemma 3.6(1a) (Exact Base-3/2 Gram Determinant):**
For all `D : ℕ`, `5 * gramDet32 D = 9^(D + 2) - 4^(D + 2)`. -/
theorem mahler32_gram_det (D : ℕ) :
    5 * gramDet32 D = 9 ^ (D + 2) - 4 ^ (D + 2) := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    match D with
    | 0 => norm_num [gramDet32]
    | 1 => norm_num [gramDet32]
    | k + 2 =>
      unfold gramDet32
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      calc 5 * (13 * gramDet32 (k + 1) - 36 * gramDet32 k)
          = 13 * (5 * gramDet32 (k + 1)) - 36 * (5 * gramDet32 k) := by ring
        _ = 13 * (9 ^ (k + 3) - 4 ^ (k + 3)) - 36 * (9 ^ (k + 2) - 4 ^ (k + 2)) := by
            rw [h1, h0]
        _ = 9 ^ (k + 4) - 4 ^ (k + 4) := by ring

/-- **Lemma 3.6(1b) (Uniform Spectral Enclosure & Condition Number `κ(T_D) ≤ 5`):**
For any vector `x : Fin (D + 1) → ℝ`, the bidiagonal energy
`E(x) = (2 x_0)² + ∑_{k=1}^D (2 x_k - 3 x_{k-1})² + (-3 x_D)²` satisfies
`‖x‖₂² ≤ E(x) ≤ 25 ‖x‖₂²`. -/
theorem mahler32_gram_spectral_bounds {D : ℕ} (x : Fin (D + 1) → ℝ) :
    let normSq := ∑ i : Fin (D + 1), (x i) ^ 2
    let energy := (2 * x 0) ^ 2 +
      (∑ k : Fin D, (2 * x k.succ - 3 * x k.castSucc) ^ 2) +
      (3 * x (Fin.last D)) ^ 2
    normSq ≤ energy ∧ energy ≤ 25 * normSq := by
  intro normSq energy
  have hcross : ∑ k : Fin D, (2 * x k.succ - 3 * x k.castSucc) ^ 2 =
      4 * (∑ k : Fin D, (x k.succ) ^ 2) +
      9 * (∑ k : Fin D, (x k.castSucc) ^ 2) -
      12 * (∑ k : Fin D, x k.succ * x k.castSucc) := by
    have hpt : ∀ k : Fin D,
        (2 * x k.succ - 3 * x k.castSucc) ^ 2 =
        4 * (x k.succ) ^ 2 + 9 * (x k.castSucc) ^ 2 - 12 * (x k.succ * x k.castSucc) := by
      intro k; ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hnorm_head : normSq = (x 0) ^ 2 + ∑ k : Fin D, (x k.succ) ^ 2 := Fin.sum_univ_succ _
  have hnorm_tail : normSq = (∑ k : Fin D, (x k.castSucc) ^ 2) + (x (Fin.last D)) ^ 2 :=
    Fin.sum_univ_castSucc _
  have henergy : energy = 13 * normSq - 12 * ∑ k : Fin D, x k.succ * x k.castSucc := by
    simp only [energy]; rw [hcross]; linarith [hnorm_head, hnorm_tail]
  have hamgm_le : ∑ k : Fin D, x k.succ * x k.castSucc ≤ normSq := by
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin D)),
        2 * (x k.succ * x k.castSucc) ≤ (x k.succ) ^ 2 + (x k.castSucc) ^ 2 := by
      intro k _; nlinarith [sq_nonneg (x k.succ - x k.castSucc)]
    have hsum := Finset.sum_le_sum h1
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have h0 : 0 ≤ (x 0) ^ 2 := sq_nonneg _
    have hD : 0 ≤ (x (Fin.last D)) ^ 2 := sq_nonneg _
    linarith [hnorm_head, hnorm_tail]
  have hamgm_ge : -normSq ≤ ∑ k : Fin D, x k.succ * x k.castSucc := by
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin D)),
        -((x k.succ) ^ 2 + (x k.castSucc) ^ 2) ≤ 2 * (x k.succ * x k.castSucc) := by
      intro k _; nlinarith [sq_nonneg (x k.succ + x k.castSucc)]
    have hsum := Finset.sum_le_sum h1
    rw [← Finset.mul_sum, Finset.sum_neg_distrib, Finset.sum_add_distrib] at hsum
    have h0 : 0 ≤ (x 0) ^ 2 := sq_nonneg _
    have hD : 0 ≤ (x (Fin.last D)) ^ 2 := sq_nonneg _
    linarith [hnorm_head, hnorm_tail]
  constructor <;> linarith

/-- **Lemma 3.6(2) (Base-3/2 Floor-Orbit Universal Barrier):**
For every real `ξ > 0` and every `k : ℕ`,
`2 ⌊ξ (3/2)^(k+1)⌋ - 3 ⌊ξ (3/2)^k⌋ ∈ {-1, 0, 1, 2}`. -/
theorem mahler32_floor_orbit_barrier (ξ : ℝ) (k : ℕ) :
    let d : ℤ := 2 * ⌊ξ * (3 / 2 : ℝ) ^ (k + 1)⌋ - 3 * ⌊ξ * (3 / 2 : ℝ) ^ k⌋
    d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by
  intro d
  have h1 := Int.floor_le (ξ * (3 / 2 : ℝ) ^ k)
  have h2 := Int.lt_floor_add_one (ξ * (3 / 2 : ℝ) ^ k)
  have h3 := Int.floor_le (ξ * (3 / 2 : ℝ) ^ (k + 1))
  have h4 := Int.lt_floor_add_one (ξ * (3 / 2 : ℝ) ^ (k + 1))
  have hpow : 2 * (ξ * (3 / 2 : ℝ) ^ (k + 1)) = 3 * (ξ * (3 / 2 : ℝ) ^ k) := by ring
  have hgt : (-2 : ℝ) < (d : ℝ) := by
    simp only [d]; push_cast; linarith
  have hlt : (d : ℝ) < 3 := by
    simp only [d]; push_cast; linarith
  have hgt_z : (-2 : ℤ) < d := by exact_mod_cast hgt
  have hlt_z : d < 3 := by exact_mod_cast hlt
  omega

/-- **Lemma 3.6(3) (Base-(4/9) Quadratic Telescope):**
Along `2 g_{k+1} = 3 g_k + δ_k` with `δ_k ∈ {0, 1}`,
`(4/9)^T * g_T² - g_0² = ∑_{k < T} (4^k / 9^(k+1)) * δ_k * (6 g_k + 1)`. -/
theorem mahler32_quadratic_telescope {g δ : ℕ → ℕ}
    (hδ : ∀ k, δ k ≤ 1)
    (hstep : ∀ k, 2 * g (k + 1) = 3 * g k + δ k) (T : ℕ) :
    (4 / 9 : ℚ) ^ T * (g T : ℚ) ^ 2 - (g 0 : ℚ) ^ 2 =
      ∑ k ∈ range T, ((4 : ℚ) ^ k / (9 : ℚ) ^ (k + 1)) * (δ k : ℚ) * (6 * (g k : ℚ) + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hst : (2 : ℚ) * (g (T + 1) : ℚ) = 3 * (g T : ℚ) + (δ T : ℚ) := by
      exact_mod_cast hstep T
    have hd_sq : (δ T : ℚ) ^ 2 = (δ T : ℚ) := by
      have := hδ T
      interval_cases (δ T) <;> norm_num
    have h4g : 4 * (g (T + 1) : ℚ) ^ 2 - 9 * (g T : ℚ) ^ 2 =
        (δ T : ℚ) * (6 * (g T : ℚ) + 1) := by
      have hsq : (2 * (g (T + 1) : ℚ)) ^ 2 = (3 * (g T : ℚ) + (δ T : ℚ)) ^ 2 := by rw [hst]
      linear_combination hsq + hd_sq
    have hpow : (4 / 9 : ℚ) ^ (T + 1) * (g (T + 1) : ℚ) ^ 2 - (4 / 9 : ℚ) ^ T * (g T : ℚ) ^ 2 =
        ((4 : ℚ) ^ T / (9 : ℚ) ^ (T + 1)) * (4 * (g (T + 1) : ℚ) ^ 2 - 9 * (g T : ℚ) ^ 2) := by
      rw [div_pow, div_pow]
      have h9 : (9 : ℚ) ^ (T + 1) = (9 : ℚ) ^ T * 9 := pow_succ 9 T
      have h4 : (4 : ℚ) ^ (T + 1) = (4 : ℚ) ^ T * 4 := pow_succ 4 T
      rw [h9, h4]
      field_simp
    rw [h4g] at hpow
    linarith

end GA1.Mahler32CarryAndSpectral
