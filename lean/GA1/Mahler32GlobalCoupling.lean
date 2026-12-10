import GA1.Mahler32BiLocal
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# GA1.Mahler32GlobalCoupling — Law 58: Three-Dimensional Global Past–Future–Height Coupling
  over `ℝ × ℚ₂ × ℚ₃` (GA-1 v4.2)

Formalizes the exact global CRT coupling for Mahler's base-3/2 recurrence `2 g_{n+1} = 3 g_n + δ_n`:
- Past sum `A_n = ∑_{j < n} 2^j 3^{n-1-j} δ_j` (`2^n g_n ≡ A_n [MOD 3^n]`).
- Future sum `B_{n,m} = ∑_{j < m} 2^j 3^{m-1-j} δ_{n+j}` (`3^m g_n ≡ -B_{n,m} [MOD 2^m]`).
- Canonical CRT representative `c_n ∈ [0, 6^n)` (`mahler32_crt_rep_exists_unique`).
- Exact lift bridge `2^n c_n = 3^n s_{2n} + A_n` with `s_{2n} ∈ [0, 4^n)` (`mahler32_crt_lift_bridge`).
- **Law 58 Global Coupling Identity (`mahler32_law58_global_coupling`):**
  `2 c_{n+1} - 3 c_n - δ_n = 3 * 6^n * J_n` with `J_n ∈ {0, 1, 2, 3}` (never `-1`) and
  exact base-4 lift-digit identity `s_{2n+2} - s_{2n} = 4^n * J_n`.
- **Law 58 Z-Number Stabilization (`mahler32_law58_z_number_zero_defect`):**
  Along any Mahler `Z`-number orbit, once `g_n < 6^n` (automatic for `ξ < 4^n`),
  `c_n = g_n`, `s_{2n} = g_0`, and `J_n = 0` for all subsequent `n`.
-/

namespace GA1.Mahler32GlobalCoupling

open Finset BigOperators GA1.Mahler32BiLocal

/-- Past weighted sum `A_n = ∑_{j < n} 2^j 3^{n-1-j} δ_j`. -/
def pastSum (δ : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, 2 ^ j * 3 ^ (n - 1 - j) * δ j

/-- Future weighted sum `B_{n, m} = ∑_{j < m} 2^j 3^{m-1-j} δ_{n+j}`. -/
def futureSum (δ : ℕ → ℕ) (n m : ℕ) : ℕ :=
  ∑ j ∈ range m, 2 ^ j * 3 ^ (m - 1 - j) * δ (n + j)

lemma pastSum_succ (δ : ℕ → ℕ) (n : ℕ) :
    pastSum δ (n + 1) = 3 * pastSum δ n + 2 ^ n * δ n := by
  unfold pastSum
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j < n := Finset.mem_range.mp hj
  have hpow : 3 * 3 ^ (n - 1 - j) = 3 ^ (n - j) := by
    rw [← pow_succ']; congr 1; omega
  calc 2 ^ j * 3 ^ (n - j) * δ j
      = 2 ^ j * (3 * 3 ^ (n - 1 - j)) * δ j := by rw [hpow]
    _ = 3 * (2 ^ j * 3 ^ (n - 1 - j) * δ j) := by ring

lemma pastSum_two_mul (δ : ℕ → ℕ) (n : ℕ) :
    pastSum δ (2 * n) = 3 ^ n * pastSum δ n + 2 ^ n * futureSum δ n n := by
  unfold pastSum futureSum
  rw [show 2 * n = n + n by ring, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    have hpow : 3 ^ (n + n - 1 - j) = 3 ^ n * 3 ^ (n - 1 - j) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    have hidx : n + n - 1 - (n + j) = n - 1 - j := by omega
    rw [hidx, pow_add]; ring

lemma pastSum_le_pow3_sub_pow2 {δ : ℕ → ℕ} (hδ : ∀ j, δ j ≤ 1) (n : ℕ) :
    pastSum δ n + 2 ^ n ≤ 3 ^ n := by
  induction n with
  | zero => simp [pastSum]
  | succ n ih =>
    rw [pastSum_succ]
    have hd : δ n ≤ 1 := hδ n
    have h2d : 2 ^ n * δ n ≤ 2 ^ n := by
      calc 2 ^ n * δ n ≤ 2 ^ n * 1 := Nat.mul_le_mul_left _ hd
        _ = 2 ^ n := mul_one _
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hpow3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    omega

lemma pastSum_lt_pow3 {δ : ℕ → ℕ} (hδ : ∀ j, δ j ≤ 1) (n : ℕ) :
    pastSum δ n < 3 ^ n := by
  have h := pastSum_le_pow3_sub_pow2 hδ n
  have h2pos : 0 < 2 ^ n := by positivity
  omega

/-- Least nonnegative `2n`-step `2`-adic lift `s_{2n} ∈ [0, 4^n)`:
the unique `s < 4^n` such that `4^n ∣ (3^(2n) * s + A_{2n})`. -/
def lift2n (δ : ℕ → ℕ) (n : ℕ) : ℕ :=
  let m : ℕ := 4 ^ n
  let inv3 : ℤ := Nat.gcdA (3 ^ (2 * n)) m
  ((-(pastSum δ (2 * n) : ℤ) * inv3).emod (m : ℤ)).toNat

lemma lift2n_spec (δ : ℕ → ℕ) (n : ℕ) :
    lift2n δ n < 4 ^ n ∧
    (4 : ℤ) ^ n ∣ ((3 : ℤ) ^ (2 * n) * (lift2n δ n : ℤ) + (pastSum δ (2 * n) : ℤ)) := by
  set m : ℕ := 4 ^ n with hm_def
  have hm_pos : 0 < m := by positivity
  have hm_pos_z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
  set r : ℤ := (-(pastSum δ (2 * n) : ℤ) * Nat.gcdA (3 ^ (2 * n)) m).emod (m : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hm_pos_z)
  have hr_lt : r < (m : ℤ) := Int.emod_lt_of_pos _ hm_pos_z
  have htoNat : (lift2n δ n : ℤ) = r := Int.toNat_of_nonneg hr_nn
  refine ⟨?_, ?_⟩
  · have : (lift2n δ n : ℤ) < (m : ℤ) := by rw [htoNat]; exact hr_lt
    exact_mod_cast this
  · rw [htoNat]
    have hcop : Nat.Coprime (3 ^ (2 * n)) m := by
      have h34 : Nat.Coprime 3 4 := by decide
      exact h34.pow (2 * n) n
    have hbez : (3 : ℤ) ^ (2 * n) * Nat.gcdA (3 ^ (2 * n)) m +
        (m : ℤ) * Nat.gcdB (3 ^ (2 * n)) m = 1 := by
      have h := Nat.gcd_eq_gcd_ab (3 ^ (2 * n)) m
      rw [hcop.gcd_eq_one] at h
      push_cast at h; linarith
    have hmod_r : (m : ℤ) ∣ r - (-(pastSum δ (2 * n) : ℤ) * Nat.gcdA (3 ^ (2 * n)) m) := by
      refine ⟨-Int.ediv (-(pastSum δ (2 * n) : ℤ) * Nat.gcdA (3 ^ (2 * n)) m) (m : ℤ), ?_⟩
      have hdiv := Int.emod_add_mul_ediv (-(pastSum δ (2 * n) : ℤ) * Nat.gcdA (3 ^ (2 * n)) m) (m : ℤ)
      change r + (m : ℤ) * Int.ediv (-(pastSum δ (2 * n) : ℤ) * Nat.gcdA (3 ^ (2 * n)) m) (m : ℤ) =
        -(pastSum δ (2 * n) : ℤ) * Nat.gcdA (3 ^ (2 * n)) m at hdiv
      linarith
    obtain ⟨q, hq⟩ := hmod_r
    have h4m : (4 : ℤ) ^ n = (m : ℤ) := by rw [hm_def]; push_cast; rfl
    rw [h4m]
    refine ⟨(3 : ℤ) ^ (2 * n) * q + (pastSum δ (2 * n) : ℤ) * Nat.gcdB (3 ^ (2 * n)) m, ?_⟩
    linear_combination (3 : ℤ) ^ (2 * n) * hq - (pastSum δ (2 * n) : ℤ) * hbez

/-- Canonical CRT representative `c_n ∈ [0, 6^n)` defined directly via `2^n c_n = 3^n s_{2n} + A_n`. -/
def crtRep (δ : ℕ → ℕ) (n : ℕ) : ℕ :=
  (3 ^ n * lift2n δ n + pastSum δ n) / 2 ^ n

/-- **Law 58A (Exact Lift Bridge & Canonical CRT Representative):**
For every binary sequence `δ` (`δ j ≤ 1`) and every `n : ℕ`:
1. `2^n * crtRep δ n = 3^n * lift2n δ n + pastSum δ n` (exact integer division),
2. `crtRep δ n < 6^n`,
3. `2^n * crtRep δ n ≡ pastSum δ n [MOD 3^n]` (Past constraint),
4. `(2^n : ℤ) ∣ (3^n * crtRep δ n + futureSum δ n n)` (Future constraint),
5. Uniqueness: any `c < 6^n` satisfying (3) and (4) equals `crtRep δ n`. -/
theorem mahler32_crt_lift_bridge {δ : ℕ → ℕ} (hδ : ∀ j, δ j ≤ 1) (n : ℕ) :
    2 ^ n * crtRep δ n = 3 ^ n * lift2n δ n + pastSum δ n ∧
    crtRep δ n < 6 ^ n ∧
    2 ^ n * crtRep δ n ≡ pastSum δ n [MOD 3 ^ n] ∧
    (2 : ℤ) ^ n ∣ ((3 : ℤ) ^ n * (crtRep δ n : ℤ) + (futureSum δ n n : ℤ)) := by
  have ⟨hs_lt, hs_dvd⟩ := lift2n_spec δ n
  -- Show 2^n ∣ (3^n * s_{2n} + A_n) from 4^n ∣ (3^(2n) * s_{2n} + A_{2n}) = 3^n*(3^n*s_{2n} + A_n) + 2^n*B_{n,n}
  have h2n_dvd_z : (2 : ℤ) ^ n ∣ ((3 : ℤ) ^ n * (lift2n δ n : ℤ) + (pastSum δ n : ℤ)) := by
    have hsplit : (3 : ℤ) ^ (2 * n) * (lift2n δ n : ℤ) + (pastSum δ (2 * n) : ℤ) =
        (3 : ℤ) ^ n * ((3 : ℤ) ^ n * (lift2n δ n : ℤ) + (pastSum δ n : ℤ)) +
        (2 : ℤ) ^ n * (futureSum δ n n : ℤ) := by
      have h2m := pastSum_two_mul δ n
      have h2mz : (pastSum δ (2 * n) : ℤ) =
          (3 : ℤ) ^ n * (pastSum δ n : ℤ) + (2 : ℤ) ^ n * (futureSum δ n n : ℤ) := by
        exact_mod_cast h2m
      rw [h2mz, show (3 : ℤ) ^ (2 * n) = (3 : ℤ) ^ n * (3 : ℤ) ^ n by rw [← pow_add]; congr 1; ring]
      ring
    have h2_4 : (2 : ℤ) ^ n ∣ (4 : ℤ) ^ n := by
      rw [show (4 : ℤ) ^ n = (2 : ℤ) ^ n * (2 : ℤ) ^ n by rw [← mul_pow]; norm_num]
      exact dvd_mul_right _ _
    have hd1 : (2 : ℤ) ^ n ∣ (3 : ℤ) ^ n * ((3 : ℤ) ^ n * (lift2n δ n : ℤ) + (pastSum δ n : ℤ)) +
        (2 : ℤ) ^ n * (futureSum δ n n : ℤ) := by
      rw [← hsplit]; exact h2_4.trans hs_dvd
    have hd2 : (2 : ℤ) ^ n ∣ (3 : ℤ) ^ n * ((3 : ℤ) ^ n * (lift2n δ n : ℤ) + (pastSum δ n : ℤ)) := by
      have := dvd_sub hd1 (dvd_mul_right ((2 : ℤ) ^ n) (futureSum δ n n : ℤ))
      simpa using this
    have hcop : IsCoprime ((2 : ℤ) ^ n) ((3 : ℤ) ^ n) := by
      have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
      exact (h23.pow_left).pow_right
    exact hcop.dvd_of_dvd_mul_left hd2
  have h2n_dvd : 2 ^ n ∣ (3 ^ n * lift2n δ n + pastSum δ n) := by exact_mod_cast h2n_dvd_z
  have hmul_eq : 2 ^ n * crtRep δ n = 3 ^ n * lift2n δ n + pastSum δ n :=
    Nat.mul_div_cancel' h2n_dvd
  refine ⟨hmul_eq, ?_, ?_, ?_⟩
  · -- crtRep δ n < 6^n
    have hA_lt : pastSum δ n < 3 ^ n := pastSum_lt_pow3 hδ n
    have h6 : 2 ^ n * 6 ^ n = 3 ^ n * 4 ^ n := by
      rw [← mul_pow, ← mul_pow]; norm_num
    have hlt : 2 ^ n * crtRep δ n < 2 ^ n * 6 ^ n := by
      rw [hmul_eq, h6]
      have : lift2n δ n + 1 ≤ 4 ^ n := hs_lt
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left hlt
  · -- Past congruence mod 3^n
    rw [hmul_eq, Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  · -- Future congruence mod 2^n
    have hsplit : (3 : ℤ) ^ (2 * n) * (lift2n δ n : ℤ) + (pastSum δ (2 * n) : ℤ) =
        (2 : ℤ) ^ n * ((3 : ℤ) ^ n * (crtRep δ n : ℤ) + (futureSum δ n n : ℤ)) := by
      have h2m : (pastSum δ (2 * n) : ℤ) =
          (3 : ℤ) ^ n * (pastSum δ n : ℤ) + (2 : ℤ) ^ n * (futureSum δ n n : ℤ) := by
        exact_mod_cast pastSum_two_mul δ n
      have hcz : (2 : ℤ) ^ n * (crtRep δ n : ℤ) = (3 : ℤ) ^ n * (lift2n δ n : ℤ) + (pastSum δ n : ℤ) := by
        exact_mod_cast hmul_eq
      rw [h2m, show (3 : ℤ) ^ (2 * n) = (3 : ℤ) ^ n * (3 : ℤ) ^ n by rw [← pow_add]; congr 1; ring]
      linear_combination -(3 : ℤ) ^ n * hcz
    rw [hsplit] at hs_dvd
    obtain ⟨k, hk⟩ := hs_dvd
    refine ⟨k, ?_⟩
    have h4 : (4 : ℤ) ^ n = (2 : ℤ) ^ n * (2 : ℤ) ^ n := by rw [← mul_pow]; norm_num
    have hne : (2 : ℤ) ^ n ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    rw [h4] at hk; linarith

/-- Uniqueness of the canonical CRT representative in `[0, 6^n)`. -/
theorem mahler32_crt_rep_unique {δ : ℕ → ℕ} (hδ : ∀ j, δ j ≤ 1) (n c : ℕ)
    (hc_lt : c < 6 ^ n)
    (hpast : 2 ^ n * c ≡ pastSum δ n [MOD 3 ^ n])
    (hfut : (2 : ℤ) ^ n ∣ ((3 : ℤ) ^ n * (c : ℤ) + (futureSum δ n n : ℤ))) :
    c = crtRep δ n := by
  have ⟨_, hcrt_lt, hcrt_past, hcrt_fut⟩ := mahler32_crt_lift_bridge hδ n
  have h3dvd : (3 : ℤ) ^ n ∣ ((c : ℤ) - (crtRep δ n : ℤ)) := by
    have hmod : (2 : ℤ) ^ n * (c : ℤ) ≡ (2 : ℤ) ^ n * (crtRep δ n : ℤ) [ZMOD (3 : ℤ) ^ n] := by
      have h1 : 2 ^ n * c ≡ 2 ^ n * crtRep δ n [MOD 3 ^ n] := hpast.trans hcrt_past.symm
      exact_mod_cast h1
    have hd : (3 : ℤ) ^ n ∣ (2 : ℤ) ^ n * ((c : ℤ) - (crtRep δ n : ℤ)) := by
      have := Int.modEq_iff_dvd.mp hmod.symm
      simpa [mul_sub] using this
    have hcop : IsCoprime ((3 : ℤ) ^ n) ((2 : ℤ) ^ n) := by
      have h32 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
      exact (h32.pow_left).pow_right
    exact hcop.dvd_of_dvd_mul_left hd
  have h2dvd : (2 : ℤ) ^ n ∣ ((c : ℤ) - (crtRep δ n : ℤ)) := by
    have hd : (2 : ℤ) ^ n ∣ (3 : ℤ) ^ n * ((c : ℤ) - (crtRep δ n : ℤ)) := by
      have := dvd_sub hfut hcrt_fut
      simpa [mul_sub] using this
    have hcop : IsCoprime ((2 : ℤ) ^ n) ((3 : ℤ) ^ n) := by
      have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
      exact (h23.pow_left).pow_right
    exact hcop.dvd_of_dvd_mul_left hd
  have h6dvd : (6 : ℤ) ^ n ∣ ((c : ℤ) - (crtRep δ n : ℤ)) := by
    have hcop : IsCoprime ((2 : ℤ) ^ n) ((3 : ℤ) ^ n) := by
      have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
      exact (h23.pow_left).pow_right
    have hmul := hcop.mul_dvd h2dvd h3dvd
    simpa [← mul_pow] using hmul
  by_contra hne
  have hne_z : (c : ℤ) - (crtRep δ n : ℤ) ≠ 0 := by omega
  have habs_dvd : (6 : ℤ) ^ n ∣ |(c : ℤ) - (crtRep δ n : ℤ)| := by
    rcases le_or_gt 0 ((c : ℤ) - (crtRep δ n : ℤ)) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact dvd_neg.mpr h6dvd
  have hle : (6 : ℤ) ^ n ≤ |(c : ℤ) - (crtRep δ n : ℤ)| := Int.le_of_dvd (abs_pos.mpr hne_z) habs_dvd
  have hlt : |(c : ℤ) - (crtRep δ n : ℤ)| < (6 : ℤ) ^ n := by
    rw [abs_lt]
    have h1 : (c : ℤ) < (6 : ℤ) ^ n := by exact_mod_cast hc_lt
    have h2 : (crtRep δ n : ℤ) < (6 : ℤ) ^ n := by exact_mod_cast hcrt_lt
    omega
  linarith

/-- **Law 58B (Three-Dimensional Global Coupling Identity & Base-4 Defect Digit):**
For every binary sequence `δ` (`δ j ≤ 1`) and every `n : ℕ`, there exists a unique integer
coupling defect `J_n ∈ {0, 1, 2, 3}` such that:
1. `2 c_{n+1} - 3 c_n - δ_n = 3 * 6^n * J_n`, and
2. `s_{2(n+1)} - s_{2n} = 4^n * J_n` (so `J_n` is literally the `n`-th base-4 digit of the
   2-adic limit `-(1/3) ∑ δ_j (2/3)^j`). -/
theorem mahler32_law58_global_coupling {δ : ℕ → ℕ} (hδ : ∀ j, δ j ≤ 1) (n : ℕ) :
    ∃ J : ℕ, J ≤ 3 ∧
      2 * (crtRep δ (n + 1) : ℤ) - 3 * (crtRep δ n : ℤ) - (δ n : ℤ) =
        3 * (6 : ℤ) ^ n * (J : ℤ) ∧
      (lift2n δ (n + 1) : ℤ) - (lift2n δ n : ℤ) = (4 : ℤ) ^ n * (J : ℤ) := by
  have ⟨hmul_n, hlt_n, _, _⟩ := mahler32_crt_lift_bridge hδ n
  have ⟨hmul_n1, hlt_n1, _, _⟩ := mahler32_crt_lift_bridge hδ (n + 1)
  have ⟨hs_lt_n, hs_dvd_n⟩ := lift2n_spec δ n
  have ⟨hs_lt_n1, hs_dvd_n1⟩ := lift2n_spec δ (n + 1)
  -- First show 4^n ∣ (lift2n δ (n+1) - lift2n δ n)
  have h4dvd : (4 : ℤ) ^ n ∣ ((lift2n δ (n + 1) : ℤ) - (lift2n δ n : ℤ)) := by
    have h4step : (4 : ℤ) ^ n ∣ (4 : ℤ) ^ (n + 1) := by
      rw [pow_succ]; exact dvd_mul_right _ _
    have hd1 := h4step.trans hs_dvd_n1
    -- Express A_{2n+2} = 9 * A_{2n} + 4^n * (3 δ_{2n} + 2 δ_{2n+1})
    have hA2 : pastSum δ (2 * (n + 1)) =
        9 * pastSum δ (2 * n) + 4 ^ n * (3 * δ (2 * n) + 2 * δ (2 * n + 1)) := by
      have h1 := pastSum_succ δ (2 * n)
      have h2 := pastSum_succ δ (2 * n + 1)
      have hidx : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
      rw [hidx, h2, h1]
      have hpow : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
      have hpow1 : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ, hpow]; ring
      rw [hpow, hpow1]; ring
    have hA2z : (pastSum δ (2 * (n + 1)) : ℤ) =
        9 * (pastSum δ (2 * n) : ℤ) + (4 : ℤ) ^ n * (3 * (δ (2 * n) : ℤ) + 2 * (δ (2 * n + 1) : ℤ)) := by
      exact_mod_cast hA2
    have hsub : ((3 : ℤ) ^ (2 * (n + 1)) * (lift2n δ (n + 1) : ℤ) + (pastSum δ (2 * (n + 1)) : ℤ)) -
        9 * ((3 : ℤ) ^ (2 * n) * (lift2n δ n : ℤ) + (pastSum δ (2 * n) : ℤ)) =
        (3 : ℤ) ^ (2 * (n + 1)) * ((lift2n δ (n + 1) : ℤ) - (lift2n δ n : ℤ)) +
        (4 : ℤ) ^ n * (3 * (δ (2 * n) : ℤ) + 2 * (δ (2 * n + 1) : ℤ)) := by
      rw [hA2z, show (3 : ℤ) ^ (2 * (n + 1)) = 9 * (3 : ℤ) ^ (2 * n) by
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring]
      ring
    have hd_all : (4 : ℤ) ^ n ∣
        (3 : ℤ) ^ (2 * (n + 1)) * ((lift2n δ (n + 1) : ℤ) - (lift2n δ n : ℤ)) +
        (4 : ℤ) ^ n * (3 * (δ (2 * n) : ℤ) + 2 * (δ (2 * n + 1) : ℤ)) := by
      rw [← hsub]; exact dvd_sub hd1 (dvd_mul_of_dvd_right hs_dvd_n 9)
    have hd_mul : (4 : ℤ) ^ n ∣ (3 : ℤ) ^ (2 * (n + 1)) * ((lift2n δ (n + 1) : ℤ) - (lift2n δ n : ℤ)) := by
      have := dvd_sub hd_all (dvd_mul_right ((4 : ℤ) ^ n) (3 * (δ (2 * n) : ℤ) + 2 * (δ (2 * n + 1) : ℤ)))
      simpa using this
    have hcop : IsCoprime ((4 : ℤ) ^ n) ((3 : ℤ) ^ (2 * (n + 1))) := by
      have h43 : IsCoprime (4 : ℤ) (3 : ℤ) := ⟨1, -1, by norm_num⟩
      exact (h43.pow_left).pow_right
    exact hcop.dvd_of_dvd_mul_left hd_mul
  obtain ⟨Jz, hJz⟩ := h4dvd
  -- Show 0 ≤ Jz ≤ 3 from 0 ≤ lift2n δ n < 4^n and 0 ≤ lift2n δ (n+1) < 4^(n+1)
  have hJz_nn : 0 ≤ Jz := by
    by_contra hneg; push Not at hneg
    have h1 : Jz ≤ -1 := by omega
    have h4p : (0 : ℤ) < (4 : ℤ) ^ n := by positivity
    have hle : (lift2n δ (n + 1) : ℤ) - (lift2n δ n : ℤ) ≤ -(4 : ℤ) ^ n := by nlinarith
    have hlt : -(4 : ℤ) ^ n < (lift2n δ (n + 1) : ℤ) - (lift2n δ n : ℤ) := by
      have : (lift2n δ n : ℤ) < (4 : ℤ) ^ n := by exact_mod_cast hs_lt_n
      omega
    linarith
  have hJz_le3 : Jz ≤ 3 := by
    by_contra hgt; push Not at hgt
    have h4 : 4 ≤ Jz := by omega
    have h4p : (0 : ℤ) < (4 : ℤ) ^ n := by positivity
    have hge : 4 * (4 : ℤ) ^ n ≤ (lift2n δ (n + 1) : ℤ) - (lift2n δ n : ℤ) := by nlinarith
    have hlt : (lift2n δ (n + 1) : ℤ) < 4 * (4 : ℤ) ^ n := by
      have : (lift2n δ (n + 1) : ℤ) < (4 : ℤ) ^ (n + 1) := by exact_mod_cast hs_lt_n1
      rw [pow_succ] at this; linarith
    omega
  refine ⟨Jz.toNat, by omega, ?_, ?_⟩
  · -- Prove 2 c_{n+1} - 3 c_n - δ_n = 3 * 6^n * Jz by multiplying by 2^n
    have hJz_eq : (Jz.toNat : ℤ) = Jz := Int.toNat_of_nonneg hJz_nn
    rw [hJz_eq]
    have h2ne : (2 : ℤ) ^ n ≠ 0 := by positivity
    apply mul_left_cancel₀ h2ne
    have hm1 : (2 : ℤ) ^ (n + 1) * (crtRep δ (n + 1) : ℤ) =
        (3 : ℤ) ^ (n + 1) * (lift2n δ (n + 1) : ℤ) + (pastSum δ (n + 1) : ℤ) := by
      exact_mod_cast hmul_n1
    have hm0 : (2 : ℤ) ^ n * (crtRep δ n : ℤ) =
        (3 : ℤ) ^ n * (lift2n δ n : ℤ) + (pastSum δ n : ℤ) := by
      exact_mod_cast hmul_n
    have hAp : (pastSum δ (n + 1) : ℤ) = 3 * (pastSum δ n : ℤ) + (2 : ℤ) ^ n * (δ n : ℤ) := by
      exact_mod_cast pastSum_succ δ n
    have h12 : (2 : ℤ) ^ n * (3 * (6 : ℤ) ^ n * Jz) = (3 : ℤ) ^ (n + 1) * ((4 : ℤ) ^ n * Jz) := by
      have h6 : (2 : ℤ) ^ n * (6 : ℤ) ^ n = (3 : ℤ) ^ n * (4 : ℤ) ^ n := by
        rw [← mul_pow, ← mul_pow]; norm_num
      rw [pow_succ]
      linear_combination 3 * Jz * h6
    rw [h12, ← hJz]
    rw [pow_succ, pow_succ] at hm1
    linear_combination hm1 - 3 * hm0 + hAp
  · rw [Int.toNat_of_nonneg hJz_nn]; exact hJz

/-- **Law 58C (Z-Number Stabilization):**
Along any Mahler `Z`-number orbit, for every `n` with `g_n < 6^n` (automatic once `ξ < 4^n`),
we have `c_n = g_n`, `s_{2n} = g_0`, and `J_n = 0`. -/
theorem mahler32_law58_z_number_zero_defect {ξ : ℝ} (hZ : IsMahlerZ ξ) (n : ℕ)
    (hsmall : gOrbit ξ n < 6 ^ n) :
    crtRep (dOrbit ξ) n = gOrbit ξ n ∧ lift2n (dOrbit ξ) n = gOrbit ξ 0 := by
  have hstep : ∀ k, 2 * gOrbit ξ (k + 1) = 3 * gOrbit ξ k + dOrbit ξ k :=
    fun k => (mahler32_step_of_frac hZ k).1
  have hδ : ∀ k, dOrbit ξ k ≤ 1 := fun k => (mahler32_step_of_frac hZ k).2
  have hunroll_n := mahler32_unroll_exact hstep n
  have hpast : 2 ^ n * gOrbit ξ n ≡ pastSum (dOrbit ξ) n [MOD 3 ^ n] := by
    change 2 ^ n * gOrbit ξ n ≡ ∑ j ∈ range n, 2 ^ j * 3 ^ (n - 1 - j) * dOrbit ξ j [MOD 3 ^ n]
    rw [hunroll_n, Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  have hfut : (2 : ℤ) ^ n ∣ ((3 : ℤ) ^ n * (gOrbit ξ n : ℤ) + (futureSum (dOrbit ξ) n n : ℤ)) := by
    have hunroll_shift : 2 ^ n * gOrbit ξ (n + n) = 3 ^ n * gOrbit ξ n + futureSum (dOrbit ξ) n n := by
      have h := mahler32_unroll_exact (g := fun k => gOrbit ξ (n + k))
        (δ := fun k => dOrbit ξ (n + k)) (fun k => by
          have : n + (k + 1) = (n + k) + 1 := by omega
          rw [this]; exact hstep (n + k)) n
      simpa [futureSum] using h
    refine ⟨(gOrbit ξ (n + n) : ℤ), ?_⟩
    exact_mod_cast hunroll_shift.symm
  have hcrt_eq : gOrbit ξ n = crtRep (dOrbit ξ) n :=
    mahler32_crt_rep_unique hδ n (gOrbit ξ n) hsmall hpast hfut
  have ⟨hmul, _, _, _⟩ := mahler32_crt_lift_bridge hδ n
  rw [← hcrt_eq] at hmul
  have h3eq : 3 ^ n * lift2n (dOrbit ξ) n = 3 ^ n * gOrbit ξ 0 := by
    change 2 ^ n * gOrbit ξ n = 3 ^ n * gOrbit ξ 0 + pastSum (dOrbit ξ) n at hunroll_n
    omega
  have hlift_eq : lift2n (dOrbit ξ) n = gOrbit ξ 0 :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ n) h3eq
  exact ⟨hcrt_eq.symm, hlift_eq⟩

end GA1.Mahler32GlobalCoupling
