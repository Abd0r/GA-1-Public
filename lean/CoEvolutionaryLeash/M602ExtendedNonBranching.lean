import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Extended M602 Non-Branching (`a ≤ b` and `a = b + 2`)

Standalone zero-`sorry` Lean 4 formalization extending `M602UniversalNonBranching`
beyond `3 ∤ u` (`a = 0`) to all `(u, q, v)` with `u, q, v ≠ 0` and either:
  - `a ≤ b`, or
  - `a = b + 2`,
where `a = v_3(u)` and `b = v_3(3 * q * v)` (`m = min a b`).

Main theorems:
1. `m602_eventual_3pow_div`: along any `Step u q v` chain, `3 ^ (m + 2) ∣ (f i).1` for all `i ≥ m + 1`,
   and `{ s : State | 3 ^ (m + 2) ∣ s.1 }` is forward-invariant.
2. `m602_reverse_uniqueness_a_le_b`: reverse uniqueness on `{ s | 3 ^ (m + 2) ∣ s.1 }` when `a ≤ b`.
3. `m602_reverse_uniqueness_a_eq_b_add_2`: reverse uniqueness on `{ s | 3 ^ (m + 2) ∣ s.1 }` when `a = b + 2`.
4. `m602_extended_eventually_periodic`: any bounded infinite `Step u q v`-path with `a ≤ b` or `a = b + 2`
   is eventually periodic.
-/

namespace M602ExtendedNonBranching

/-- Gap value in `{3, 4}`. -/
inductive Gap : Type
  | h3 : Gap
  | h4 : Gap
  deriving DecidableEq, Repr

instance : Fintype Gap where
  elems := {.h3, .h4}
  complete x := by cases x <;> simp

/-- `M602` state `(D_i, h_i)`. -/
abbrev State : Type := ℤ × Gap

/-- Numeric value of `Gap`. -/
def gapVal : Gap → ℕ
  | .h3 => 3
  | .h4 => 4

/-- Carry bit `e_i ∈ {0, 1}` determined by `(h_i, h_{i+1})`. -/
def eVal : Gap → Gap → ℤ
  | .h3, _ => 0
  | .h4, .h4 => 0
  | .h4, .h3 => 1

/-- Exact `M602` transition relation:
`2 ^ h_i * D_{i+1} = 3 ^ (h_i - 1) * (3 * D_i - u - 3 * q * v * e_i)`. -/
def Step (u q v : ℤ) (s1 s2 : State) : Prop :=
  (2 ^ gapVal s1.2 : ℤ) * s2.1 =
    (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2)

/-! ## Elementary 3-adic Valuation `v3` -/

/-- `3`-adic valuation on `ℕ` (`v3Nat 0 = 0`). -/
def v3Nat : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if 3 ∣ n + 1 then
      have _ : (n + 1) / 3 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
      1 + v3Nat ((n + 1) / 3)
    else 0

/-- `3`-adic valuation on `ℤ`. -/
def v3 (z : ℤ) : ℕ := v3Nat z.natAbs

private lemma three_pow_v3Nat_dvd (n : ℕ) : 3 ^ v3Nat n ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [v3Nat]
    | succ k =>
      rw [v3Nat]
      split_ifs with h
      · have hlt : (k + 1) / 3 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
        have hd := ih ((k + 1) / 3) hlt
        rw [pow_add, pow_one]
        have hmul : 3 * ((k + 1) / 3) = k + 1 := Nat.mul_div_cancel' h
        conv_rhs => rw [← hmul]
        exact Nat.mul_dvd_mul_left 3 hd
      · simp

private lemma not_three_dvd_div_v3Nat {n : ℕ} (hn : n ≠ 0) : ¬ (3 ∣ n / 3 ^ v3Nat n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact absurd rfl hn
    | succ k =>
      rw [v3Nat]
      split_ifs with h
      · have hlt : (k + 1) / 3 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
        have hpos : (k + 1) / 3 ≠ 0 := by
          rcases h with ⟨m, hm⟩
          have : m ≠ 0 := by intro hm0; subst hm0; simp at hm
          rw [hm, Nat.mul_div_right _ (by norm_num)]
          exact this
        have hih := ih ((k + 1) / 3) hlt hpos
        rw [pow_add, pow_one, ← Nat.div_div_eq_div_mul]
        exact hih
      · simpa using h

lemma v3_spec {z : ℤ} (hz : z ≠ 0) :
    ∃ z' : ℤ, z = (3 ^ v3 z : ℤ) * z' ∧ ¬ (3 ∣ z') := by
  have hna : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hd_nat : 3 ^ v3 z ∣ z.natAbs := three_pow_v3Nat_dvd z.natAbs
  have hd_int : (3 ^ v3 z : ℤ) ∣ z := by
    exact_mod_cast Int.natCast_dvd.mpr hd_nat
  rcases hd_int with ⟨z', hz'⟩
  refine ⟨z', hz', ?_⟩
  intro h3
  have hnat_eq : z.natAbs / 3 ^ v3Nat z.natAbs = z'.natAbs := by
    have hz_abs : z.natAbs = 3 ^ v3Nat z.natAbs * z'.natAbs := by
      have := congrArg Int.natAbs hz'
      simpa [v3, Int.natAbs_mul, Int.natAbs_natCast] using this
    conv_lhs => arg 1; rw [hz_abs]
    exact Nat.mul_div_cancel_left z'.natAbs (pow_pos (by norm_num : 0 < 3) _)
  have h3_nat : 3 ∣ z'.natAbs := Int.natCast_dvd.mp (by simpa using h3)
  rw [← hnat_eq] at h3_nat
  exact not_three_dvd_div_v3Nat hna h3_nat

private lemma isCoprime_three_pow_two_pow (k h : ℕ) : IsCoprime ((3 ^ k : ℤ)) (2 ^ h : ℤ) := by
  have h1 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  exact (h1.pow_left).pow_right

private lemma dvd_of_dvd_two_pow_mul {k h : ℕ} {x : ℤ}
    (hdvd : (3 ^ k : ℤ) ∣ (2 ^ h : ℤ) * x) : (3 ^ k : ℤ) ∣ x :=
  (isCoprime_three_pow_two_pow k h).dvd_of_dvd_mul_left hdvd

/-! ## 1. Eventual `3^(m + 2)` Divisibility and Invariant Subspace -/

lemma step_three_pow_advance {u q v : ℤ} {s1 s2 : State} (k : ℕ)
    (hu : (3 ^ min (v3 u) (v3 (3 * q * v)) : ℤ) ∣ u)
    (hw : (3 ^ min (v3 u) (v3 (3 * q * v)) : ℤ) ∣ 3 * q * v)
    (hk : (3 ^ k : ℤ) ∣ s1.1)
    (hstep : Step u q v s1 s2) :
    (3 ^ min (k + 3) (min (v3 u) (v3 (3 * q * v)) + 2) : ℤ) ∣ s2.1 := by
  set m := min (v3 u) (v3 (3 * q * v))
  have hstep' : (2 ^ gapVal s1.2 : ℤ) * s2.1 =
      (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2) := hstep
  have h3s1 : (3 ^ (k + 1) : ℤ) ∣ 3 * s1.1 := by
    rw [pow_succ']
    exact mul_dvd_mul_left 3 hk
  have hinner : (3 ^ min (k + 1) m : ℤ) ∣ (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2) := by
    have d1 : (3 ^ min (k + 1) m : ℤ) ∣ 3 * s1.1 :=
      dvd_trans (pow_dvd_pow 3 (min_le_left _ _)) h3s1
    have d2 : (3 ^ min (k + 1) m : ℤ) ∣ u :=
      dvd_trans (pow_dvd_pow 3 (min_le_right _ _)) hu
    have d3 : (3 ^ min (k + 1) m : ℤ) ∣ 3 * q * v * eVal s1.2 s2.2 :=
      dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 (min_le_right _ _)) hw) _
    exact dvd_sub (dvd_sub d1 d2) d3
  have hgap_ge : 2 ≤ gapVal s1.2 - 1 := by
    cases s1.2 <;> norm_num [gapVal]
  have hmul : (3 ^ (min (k + 1) m + (gapVal s1.2 - 1)) : ℤ) ∣ (2 ^ gapVal s1.2 : ℤ) * s2.1 := by
    rw [hstep', pow_add, mul_comm (3 ^ min (k + 1) m : ℤ)]
    exact mul_dvd_mul_left _ hinner
  have hle : min (k + 3) (m + 2) ≤ min (k + 1) m + (gapVal s1.2 - 1) := by omega
  have hpow : (3 ^ min (k + 3) (m + 2) : ℤ) ∣ (2 ^ gapVal s1.2 : ℤ) * s2.1 :=
    dvd_trans (pow_dvd_pow 3 hle) hmul
  exact dvd_of_dvd_two_pow_mul hpow

/-- Along any `Step u q v` chain `f`, `3 ^ (m + 2) ∣ (f i).1` for all `i ≥ m + 1`,
and once `3 ^ (m + 2) ∣ s1.1`, `Step u q v s1 s2 → 3 ^ (m + 2) ∣ s2.1`. -/
theorem m602_eventual_3pow_div {u q v : ℤ} (hu0 : u ≠ 0) (hq0 : q ≠ 0) (hv0 : v ≠ 0) :
    (∀ s1 s2, Step u q v s1 s2 →
      (3 ^ (min (v3 u) (v3 (3 * q * v)) + 2) : ℤ) ∣ s1.1 →
      (3 ^ (min (v3 u) (v3 (3 * q * v)) + 2) : ℤ) ∣ s2.1) ∧
    (∀ (f : ℕ → State), (∀ n, Step u q v (f n) (f (n + 1))) →
      ∀ i, min (v3 u) (v3 (3 * q * v)) + 1 ≤ i →
        (3 ^ (min (v3 u) (v3 (3 * q * v)) + 2) : ℤ) ∣ (f i).1) := by
  have hw0 : 3 * q * v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hq0) hv0
  obtain ⟨u', hu_eq, _⟩ := v3_spec hu0
  obtain ⟨w', hw_eq, _⟩ := v3_spec hw0
  have hu_dvd : (3 ^ min (v3 u) (v3 (3 * q * v)) : ℤ) ∣ u := by
    refine dvd_trans (pow_dvd_pow 3 (min_le_left _ _)) ⟨u', hu_eq⟩
  have hw_dvd : (3 ^ min (v3 u) (v3 (3 * q * v)) : ℤ) ∣ 3 * q * v := by
    refine dvd_trans (pow_dvd_pow 3 (min_le_right _ _)) ⟨w', hw_eq⟩
  constructor
  · intro s1 s2 hstep hs1
    have h := step_three_pow_advance (min (v3 u) (v3 (3 * q * v)) + 2) hu_dvd hw_dvd hs1 hstep
    have hmin : min (min (v3 u) (v3 (3 * q * v)) + 2 + 3)
        (min (v3 u) (v3 (3 * q * v)) + 2) = min (v3 u) (v3 (3 * q * v)) + 2 := by omega
    rwa [hmin] at h
  · intro f hf i hi
    have hgen : ∀ n, (3 ^ min (3 * n) (min (v3 u) (v3 (3 * q * v)) + 2) : ℤ) ∣ (f n).1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h := step_three_pow_advance (min (3 * n) (min (v3 u) (v3 (3 * q * v)) + 2))
          hu_dvd hw_dvd ih (hf n)
        have hmin : min (3 * (n + 1)) (min (v3 u) (v3 (3 * q * v)) + 2) ≤
            min (min (3 * n) (min (v3 u) (v3 (3 * q * v)) + 2) + 3)
              (min (v3 u) (v3 (3 * q * v)) + 2) := by omega
        exact dvd_trans (pow_dvd_pow 3 hmin) h
    have hmin_i : min (3 * i) (min (v3 u) (v3 (3 * q * v)) + 2) =
        min (v3 u) (v3 (3 * q * v)) + 2 := by omega
    have hi_dvd := hgen i
    rwa [hmin_i] at hi_dvd

/-! ## 2. Reverse Uniqueness for `a ≤ b` -/

/-- On `{ s : State | 3 ^ (a + 2) ∣ s.1 }`, if `a ≤ b` (`a = v3 u`, `b = v3 (3*q*v)`),
every destination `s2` has at most one predecessor `s1`. -/
theorem m602_reverse_uniqueness_a_le_b {u q v : ℤ} (hu0 : u ≠ 0) (hq0 : q ≠ 0) (hv0 : v ≠ 0)
    (hle : v3 u ≤ v3 (3 * q * v))
    {s1 s1' s2 : State}
    (hs1 : (3 ^ (v3 u + 2) : ℤ) ∣ s1.1) (hs1' : (3 ^ (v3 u + 2) : ℤ) ∣ s1'.1)
    (hstep : Step u q v s1 s2) (hstep' : Step u q v s1' s2) :
    s1 = s1' := by
  have hw0 : 3 * q * v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hq0) hv0
  obtain ⟨u', hu_eq, hu'_ndvd⟩ := v3_spec hu0
  obtain ⟨w', hw_eq, hw'_ndvd⟩ := v3_spec hw0
  set a := v3 u
  set b := v3 (3 * q * v)
  have hgap_eq : s1.2 = s1'.2 := by
    -- Helper: if g = .h3 then ¬ 3^(a+3) ∣ s2.1
    have h3_not_dvd : ∀ s : State, (3 ^ (a + 2) : ℤ) ∣ s.1 → Step u q v s s2 → s.2 = Gap.h3 →
        ¬ ((3 ^ (a + 3) : ℤ) ∣ s2.1) := by
      intro s hs hst hg h27
      rcases hs with ⟨D, hD⟩
      have hst' := hst
      rw [Step, hg, gapVal, hD, hu_eq] at hst'
      norm_num [eVal] at hst'
      rcases h27 with ⟨K, hK⟩
      rw [hK] at hst'
      have hpow_eq1 : (3 ^ (a + 3) : ℤ) = (3 ^ (a + 2) : ℤ) * 3 := by rw [pow_succ]
      have hpow_eq2 : (3 ^ (a + 2) : ℤ) = (3 ^ a : ℤ) * 9 := by
        rw [pow_add]; norm_num
      have hdiv : (3 ^ (a + 2) : ℤ) * (8 * (3 * K)) =
          (3 ^ (a + 2) : ℤ) * (3 ^ 3 * D - u') := by
        calc (3 ^ (a + 2) : ℤ) * (8 * (3 * K))
            = 8 * ((3 ^ (a + 2) : ℤ) * 3 * K) := by ring
          _ = 8 * (3 ^ (a + 3) * K) := by rw [hpow_eq1]
          _ = 9 * (3 * (3 ^ (a + 2) * D) - 3 ^ a * u') := hst'
          _ = 9 * (3 ^ a * (3 ^ 3 * D - u')) := by ring
          _ = (3 ^ a * 9) * (3 ^ 3 * D - u') := by ring
          _ = (3 ^ (a + 2) : ℤ) * (3 ^ 3 * D - u') := by rw [hpow_eq2]
      have hpow_ne : (3 ^ (a + 2) : ℤ) ≠ 0 := by positivity
      have hcancel := mul_left_cancel₀ hpow_ne hdiv
      apply hu'_ndvd
      refine ⟨3 ^ 2 * D - 8 * K, ?_⟩
      linarith
    -- Helper: if g = .h4 then 3^(a+3) ∣ s2.1
    have h4_dvd : ∀ s : State, (3 ^ (a + 2) : ℤ) ∣ s.1 → Step u q v s s2 → s.2 = Gap.h4 →
        (3 ^ (a + 3) : ℤ) ∣ s2.1 := by
      intro s hs hst hg
      rcases hs with ⟨D, hD⟩
      have hst' := hst
      rw [Step, hg, gapVal, hD, hu_eq, hw_eq] at hst'
      norm_num at hst'
      have hba : (3 ^ a : ℤ) ∣ (3 ^ b : ℤ) := pow_dvd_pow 3 hle
      rcases hba with ⟨c, hc⟩
      have h16 : (3 ^ (a + 3) : ℤ) ∣ (16 : ℤ) * s2.1 := by
        refine ⟨3 ^ 3 * D - u' - c * w' * eVal .h4 s2.2, ?_⟩
        rw [hst', hc]
        have hpow_eq : (3 ^ (a + 3) : ℤ) = (3 ^ a : ℤ) * 27 := by
          rw [pow_add]; norm_num
        rw [hpow_eq]
        ring
      exact dvd_of_dvd_two_pow_mul (h := 4) h16
    cases hg1 : s1.2 <;> cases hg2 : s1'.2
    · rfl
    · exact absurd (h4_dvd s1' hs1' hstep' hg2) (h3_not_dvd s1 hs1 hstep hg1)
    · exact absurd (h4_dvd s1 hs1 hstep hg1) (h3_not_dvd s1' hs1' hstep' hg2)
    · rfl
  have hD_eq : s1.1 = s1'.1 := by
    have hs := hstep
    have hs' := hstep'
    rw [Step] at hs hs'
    rw [← hgap_eq] at hs'
    have hpow : (3 ^ (gapVal s1.2 - 1) : ℤ) ≠ 0 := by
      cases s1.2 <;> norm_num [gapVal]
    have heq : (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2) =
        (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1'.1 - u - 3 * q * v * eVal s1.2 s2.2) := by
      linarith
    have hcancel := mul_left_cancel₀ hpow heq
    linarith
  exact Prod.ext hD_eq hgap_eq

/-! ## 3. Reverse Uniqueness for `a = b + 2` -/

/-- On `{ s : State | 3 ^ (b + 2) ∣ s.1 }`, if `a = b + 2` (`a = v3 u`, `b = v3 (3*q*v)`),
every destination `s2` has at most one predecessor `s1`. -/
theorem m602_reverse_uniqueness_a_eq_b_add_2 {u q v : ℤ} (hu0 : u ≠ 0) (hq0 : q ≠ 0) (hv0 : v ≠ 0)
    (heq : v3 u = v3 (3 * q * v) + 2)
    {s1 s1' s2 : State}
    (hs1 : (3 ^ (v3 (3 * q * v) + 2) : ℤ) ∣ s1.1)
    (hs1' : (3 ^ (v3 (3 * q * v) + 2) : ℤ) ∣ s1'.1)
    (hstep : Step u q v s1 s2) (hstep' : Step u q v s1' s2) :
    s1 = s1' := by
  have hw0 : 3 * q * v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hq0) hv0
  obtain ⟨u', hu_eq, hu'_ndvd⟩ := v3_spec hu0
  obtain ⟨w', hw_eq, hw'_ndvd⟩ := v3_spec hw0
  set b := v3 (3 * q * v)
  have hu_eq' : u = (3 ^ (b + 2) : ℤ) * u' := by simpa [heq] using hu_eq
  -- Classify the exact 3-adic level of s2.1 in the 3 cases of (s.2, s2.2):
  -- (h3, _)     => 3^(b+4) ∣ s2.1 ∧ ¬ 3^(b+5) ∣ s2.1
  -- (h4, h4)    => 3^(b+5) ∣ s2.1 ∧ ¬ 3^(b+6) ∣ s2.1
  -- (h4, h3)    => 3^(b+3) ∣ s2.1 ∧ ¬ 3^(b+4) ∣ s2.1
  have hclass : ∀ s : State, (3 ^ (b + 2) : ℤ) ∣ s.1 → Step u q v s s2 →
      (s.2 = Gap.h3 → (3 ^ (b + 4) : ℤ) ∣ s2.1 ∧ ¬ ((3 ^ (b + 5) : ℤ) ∣ s2.1)) ∧
      (s.2 = Gap.h4 → s2.2 = Gap.h4 →
        (3 ^ (b + 5) : ℤ) ∣ s2.1 ∧ ¬ ((3 ^ (b + 6) : ℤ) ∣ s2.1)) ∧
      (s.2 = Gap.h4 → s2.2 = Gap.h3 →
        (3 ^ (b + 3) : ℤ) ∣ s2.1 ∧ ¬ ((3 ^ (b + 4) : ℤ) ∣ s2.1)) := by
    intro s hs hst
    rcases hs with ⟨D, hD⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hg
      have hst' := hst
      rw [Step, hg, gapVal, hD, hu_eq'] at hst'
      norm_num [eVal] at hst'
      have hdvd : (3 ^ (b + 4) : ℤ) ∣ s2.1 := by
        have h8 : (3 ^ (b + 4) : ℤ) ∣ (8 : ℤ) * s2.1 := by
          refine ⟨3 * D - u', ?_⟩
          have hp : (3 ^ (b + 4) : ℤ) = (3 ^ (b + 2) : ℤ) * 9 := by
            rw [show b + 4 = (b + 2) + 2 by omega, pow_add]; norm_num
          rw [hst', hp]; ring
        exact dvd_of_dvd_two_pow_mul (h := 3) h8
      refine ⟨hdvd, ?_⟩
      intro h5
      rcases h5 with ⟨K, hK⟩
      rw [hK] at hst'
      have hp5 : (3 ^ (b + 5) : ℤ) = (3 ^ (b + 4) : ℤ) * 3 := by rw [pow_succ]
      have hp4 : (3 ^ (b + 4) : ℤ) = (3 ^ (b + 2) : ℤ) * 9 := by
        rw [show b + 4 = (b + 2) + 2 by omega, pow_add]; norm_num
      have hdiv : (3 ^ (b + 4) : ℤ) * (8 * (3 * K)) = (3 ^ (b + 4) : ℤ) * (3 * D - u') := by
        calc (3 ^ (b + 4) : ℤ) * (8 * (3 * K))
            = 8 * (3 ^ (b + 5) * K) := by rw [hp5]; ring
          _ = 9 * (3 * (3 ^ (b + 2) * D) - 3 ^ (b + 2) * u') := hst'
          _ = (3 ^ (b + 2) * 9) * (3 * D - u') := by ring
          _ = (3 ^ (b + 4) : ℤ) * (3 * D - u') := by rw [hp4]
      have hcancel := mul_left_cancel₀ (by positivity : (3 ^ (b + 4) : ℤ) ≠ 0) hdiv
      apply hu'_ndvd
      refine ⟨D - 8 * K, ?_⟩
      linarith
    · intro hg hs2
      have hst' := hst
      rw [Step, hg, hs2, gapVal, hD, hu_eq'] at hst'
      norm_num [eVal] at hst'
      have hdvd : (3 ^ (b + 5) : ℤ) ∣ s2.1 := by
        have h16 : (3 ^ (b + 5) : ℤ) ∣ (16 : ℤ) * s2.1 := by
          refine ⟨3 * D - u', ?_⟩
          have hp : (3 ^ (b + 5) : ℤ) = (3 ^ (b + 2) : ℤ) * 27 := by
            rw [show b + 5 = (b + 2) + 3 by omega, pow_add]; norm_num
          rw [hst', hp]; ring
        exact dvd_of_dvd_two_pow_mul (h := 4) h16
      refine ⟨hdvd, ?_⟩
      intro h6
      rcases h6 with ⟨K, hK⟩
      rw [hK] at hst'
      have hp6 : (3 ^ (b + 6) : ℤ) = (3 ^ (b + 5) : ℤ) * 3 := by rw [pow_succ]
      have hp5 : (3 ^ (b + 5) : ℤ) = (3 ^ (b + 2) : ℤ) * 27 := by
        rw [show b + 5 = (b + 2) + 3 by omega, pow_add]; norm_num
      have hdiv : (3 ^ (b + 5) : ℤ) * (16 * (3 * K)) = (3 ^ (b + 5) : ℤ) * (3 * D - u') := by
        calc (3 ^ (b + 5) : ℤ) * (16 * (3 * K))
            = 16 * (3 ^ (b + 6) * K) := by rw [hp6]; ring
          _ = 27 * (3 * (3 ^ (b + 2) * D) - 3 ^ (b + 2) * u') := hst'
          _ = (3 ^ (b + 2) * 27) * (3 * D - u') := by ring
          _ = (3 ^ (b + 5) : ℤ) * (3 * D - u') := by rw [hp5]
      have hcancel := mul_left_cancel₀ (by positivity : (3 ^ (b + 5) : ℤ) ≠ 0) hdiv
      apply hu'_ndvd
      refine ⟨D - 16 * K, ?_⟩
      linarith
    · intro hg hs2
      have hst' := hst
      rw [Step, hg, hs2, gapVal, hD, hu_eq', hw_eq] at hst'
      norm_num [eVal] at hst'
      have hdvd : (3 ^ (b + 3) : ℤ) ∣ s2.1 := by
        have h16 : (3 ^ (b + 3) : ℤ) ∣ (16 : ℤ) * s2.1 := by
          refine ⟨3 ^ 3 * D - 3 ^ 2 * u' - w', ?_⟩
          have hp3 : (3 ^ (b + 3) : ℤ) = (3 ^ b : ℤ) * 27 := by rw [pow_add]; norm_num
          have hp2 : (3 ^ (b + 2) : ℤ) = (3 ^ b : ℤ) * 9 := by rw [pow_add]; norm_num
          rw [hst', hp2, hp3]; ring
        exact dvd_of_dvd_two_pow_mul (h := 4) h16
      refine ⟨hdvd, ?_⟩
      intro h4
      rcases h4 with ⟨K, hK⟩
      rw [hK] at hst'
      have hp4 : (3 ^ (b + 4) : ℤ) = (3 ^ (b + 3) : ℤ) * 3 := by rw [pow_succ]
      have hp3 : (3 ^ (b + 3) : ℤ) = (3 ^ b : ℤ) * 27 := by rw [pow_add]; norm_num
      have hp2 : (3 ^ (b + 2) : ℤ) = (3 ^ b : ℤ) * 9 := by rw [pow_add]; norm_num
      have hdiv : (3 ^ (b + 3) : ℤ) * (16 * (3 * K)) =
          (3 ^ (b + 3) : ℤ) * (3 ^ 3 * D - 3 ^ 2 * u' - w') := by
        calc (3 ^ (b + 3) : ℤ) * (16 * (3 * K))
            = 16 * (3 ^ (b + 4) * K) := by rw [hp4]; ring
          _ = 27 * (3 * (3 ^ (b + 2) * D) - 3 ^ (b + 2) * u' - 3 ^ b * w') := hst'
          _ = 27 * (3 * (3 ^ b * 9 * D) - 3 ^ b * 9 * u' - 3 ^ b * w') := by rw [hp2]
          _ = (3 ^ b * 27) * (3 ^ 3 * D - 3 ^ 2 * u' - w') := by ring
          _ = (3 ^ (b + 3) : ℤ) * (3 ^ 3 * D - 3 ^ 2 * u' - w') := by rw [hp3]
      have hcancel := mul_left_cancel₀ (by positivity : (3 ^ (b + 3) : ℤ) ≠ 0) hdiv
      apply hw'_ndvd
      refine ⟨9 * D - 3 * u' - 16 * K, ?_⟩
      linarith
  have hc1 := hclass s1 hs1 hstep
  have hc2 := hclass s1' hs1' hstep'
  have hgap_eq : s1.2 = s1'.2 := by
    cases hg1 : s1.2 <;> cases hg2 : s1'.2
    · rfl
    · exfalso
      have ⟨h4, hn5⟩ := hc1.1 hg1
      cases hs2g : s2.2
      · have ⟨_, hn4⟩ := hc2.2.2 hg2 hs2g
        exact hn4 h4
      · have ⟨h5, _⟩ := hc2.2.1 hg2 hs2g
        exact hn5 h5
    · exfalso
      have ⟨h4, hn5⟩ := hc2.1 hg2
      cases hs2g : s2.2
      · have ⟨_, hn4⟩ := hc1.2.2 hg1 hs2g
        exact hn4 h4
      · have ⟨h5, _⟩ := hc1.2.1 hg1 hs2g
        exact hn5 h5
    · rfl
  have hD_eq : s1.1 = s1'.1 := by
    have hs := hstep
    have hs' := hstep'
    rw [Step] at hs hs'
    rw [← hgap_eq] at hs'
    have hpow : (3 ^ (gapVal s1.2 - 1) : ℤ) ≠ 0 := by
      cases s1.2 <;> norm_num [gapVal]
    have heq2 : (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2) =
        (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1'.1 - u - 3 * q * v * eVal s1.2 s2.2) := by
      linarith
    have hcancel := mul_left_cancel₀ hpow heq2
    linarith
  exact Prod.ext hD_eq hgap_eq

/-! ## 4. Finite Graph Cycle Collapse and Extended Eventual Periodicity -/

private lemma exists_minimal_repeat {S : Type*} [Fintype S] (f : ℕ → S) (N₀ : ℕ) :
    ∃ i j, N₀ ≤ i ∧ i < j ∧ f i = f j ∧
      ∀ a b, i ≤ a → a < b → b < j → f a ≠ f b := by
  have hrep : ∃ j, N₀ < j ∧ ∃ i, N₀ ≤ i ∧ i < j ∧ f i = f j := by
    let g : Fin (Fintype.card S + 1) → S := fun k => f (N₀ + k.1)
    obtain ⟨k1, k2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨N₀ + k2.1, by omega, N₀ + k1.1, by omega, by omega, heq⟩
    · exact ⟨N₀ + k1.1, by omega, N₀ + k2.1, by omega, by omega, heq.symm⟩
  classical
  let j := Nat.find hrep
  have hj := Nat.find_spec hrep
  rcases hj with ⟨_, i, hi_ge, hi_lt, hij⟩
  refine ⟨i, j, hi_ge, hi_lt, hij, ?_⟩
  intro a b ha hab hb hab_eq
  have hspec : N₀ < b ∧ ∃ i', N₀ ≤ i' ∧ i' < b ∧ f i' = f b :=
    ⟨by omega, a, by omega, hab, hab_eq⟩
  exact absurd (Nat.find_min hrep hb) (not_not.mpr hspec)

private lemma periodic_mod_step {S : Type*} (f : ℕ → S) (i p : ℕ) (hp : 0 < p)
    (hper : ∀ u, u < d → f (i + u) = f (i + u + p)) :
    ∀ u, u < d → f (i + u) = f (i + u % p) := by
  intro u hu
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hup : u < p
    · rw [Nat.mod_eq_of_lt hup]
    · have hle : p ≤ u := le_of_not_gt hup
      have hsub : u - p < u := Nat.sub_lt_self hp hle
      have hmod : (u - p) % p = u % p := by
        have : u = (u - p) + p := (Nat.sub_add_cancel hle).symm
        conv_rhs => rw [this]
        rw [Nat.add_mod_right]
      have h1 : f (i + (u - p)) = f (i + (u - p) + p) := hper (u - p) (by omega)
      have h2 : i + (u - p) + p = i + u := by omega
      rw [h2] at h1
      rw [← h1, ih (u - p) hsub (by omega), hmod]

private lemma no_return_after_exit {S : Type*}
    (R : S → S → Prop) (huniq : ∀ a a' b, R a b → R a' b → a = a')
    (f : ℕ → S) (hf : ∀ n, R (f n) (f (n + 1)))
    {i j : ℕ} (hi_lt : i < j) (hij : f i = f j)
    (hinj : ∀ a b, i ≤ a → a < b → b < j → f a ≠ f b)
    {d₀ : ℕ} (hd₀_ne : f (i + d₀) ≠ f (i + d₀ + (j - i)))
    (hd₀_min : ∀ u, u < d₀ → f (i + u) = f (i + u + (j - i))) :
    ∀ m, i + d₀ + (j - i) ≤ m → ∀ t, t < j - i → f m ≠ f (i + t) := by
  let p := j - i
  have hp : 0 < p := by omega
  have hd₀_pos : 0 < d₀ := by
    by_contra h0
    have hd0 : d₀ = 0 := by omega
    subst hd0
    have : i + (j - i) = j := by omega
    rw [add_zero, this] at hd₀_ne
    exact hd₀_ne hij
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t ht heq
    by_cases hm0 : m = i + d₀ + p
    · have hprev_d : f (m - 1) = f (i + (d₀ - 1)) := by
        have h1 : m - 1 = i + (d₀ - 1) + p := by omega
        rw [h1]
        exact (hd₀_min (d₀ - 1) (by omega)).symm
      have hprev_cyc : f (i + (d₀ - 1)) = f (i + ((d₀ - 1) % p)) :=
        periodic_mod_step f i p hp hd₀_min (d₀ - 1) (by omega)
      have ht_pred_step : R (f (i + ((t + p - 1) % p))) (f (i + t)) := by
        by_cases ht0 : t = 0
        · subst ht0
          have hmod : (0 + p - 1) % p = p - 1 := by
            rw [zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hp one_pos)]
          rw [hmod, add_zero, hij]
          have hjp : i + (p - 1) + 1 = j := by omega
          have hstep := hf (i + (p - 1))
          rwa [hjp] at hstep
        · have hmod : (t + p - 1) % p = t - 1 := by
            have : t + p - 1 = (t - 1) + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hstep := hf (i + (t - 1))
          have htp : i + (t - 1) + 1 = i + t := by omega
          rwa [htp] at hstep
      have hm_step : R (f (m - 1)) (f m) := by
        have hstep := hf (m - 1)
        have hm1 : m - 1 + 1 = m := by omega
        rwa [hm1] at hstep
      rw [heq] at hm_step
      have hpred_eq := huniq _ _ _ hm_step ht_pred_step
      rw [hprev_d, hprev_cyc] at hpred_eq
      have h1_lt : (d₀ - 1) % p < p := Nat.mod_lt _ hp
      have h2_lt : (t + p - 1) % p < p := Nat.mod_lt _ hp
      have hidx_eq : (d₀ - 1) % p = (t + p - 1) % p := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hinj _ _ (by omega) (by omega) (by omega) hpred_eq
        · exact hinj _ _ (by omega) (by omega) (by omega) hpred_eq.symm
      have hd_mod : d₀ % p = t := by
        have hd1 : d₀ = (d₀ - 1) + 1 := by omega
        have ht1 : t + p = (t + p - 1) + 1 := by omega
        calc d₀ % p = ((d₀ - 1) + 1) % p := by rw [← hd1]
          _ = ((d₀ - 1) % p + 1 % p) % p := Nat.add_mod _ _ _
          _ = ((t + p - 1) % p + 1 % p) % p := by rw [hidx_eq]
          _ = ((t + p - 1) + 1) % p := (Nat.add_mod _ _ _).symm
          _ = (t + p) % p := by rw [← ht1]
          _ = t % p := Nat.add_mod_right t p
          _ = t := Nat.mod_eq_of_lt ht
      have hmod_eq : f (i + d₀) = f (i + (d₀ % p)) := by
        by_cases hdp : d₀ < p
        · rw [Nat.mod_eq_of_lt hdp]
        · have hle : p ≤ d₀ := le_of_not_gt hdp
          have h1 : f (i + (d₀ - p)) = f (i + (d₀ - p) + p) := hd₀_min (d₀ - p) (by omega)
          have h2 : i + (d₀ - p) + p = i + d₀ := by omega
          rw [h2] at h1
          have h3 : f (i + (d₀ - p)) = f (i + (d₀ - p) % p) :=
            periodic_mod_step f i p hp hd₀_min (d₀ - p) (by omega)
          have h4 : (d₀ - p) % p = d₀ % p := by
            have : d₀ = (d₀ - p) + p := (Nat.sub_add_cancel hle).symm
            conv_rhs => rw [this]
            rw [Nat.add_mod_right]
          rw [← h1, h3, h4]
      rw [hm0] at heq
      rw [← hd_mod, ← hmod_eq] at heq
      exact hd₀_ne heq.symm
    · have hm_gt : i + d₀ + p < m := by omega
      have hm_step : R (f (m - 1)) (f m) := by
        have hstep := hf (m - 1)
        have hm1 : m - 1 + 1 = m := by omega
        rwa [hm1] at hstep
      have ht_pred_step : R (f (i + ((t + p - 1) % p))) (f (i + t)) := by
        by_cases ht0 : t = 0
        · subst ht0
          have hmod : (0 + p - 1) % p = p - 1 := by
            rw [zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hp one_pos)]
          rw [hmod, add_zero, hij]
          have hjp : i + (p - 1) + 1 = j := by omega
          have hstep := hf (i + (p - 1))
          rwa [hjp] at hstep
        · have hmod : (t + p - 1) % p = t - 1 := by
            have : t + p - 1 = (t - 1) + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hstep := hf (i + (t - 1))
          have htp : i + (t - 1) + 1 = i + t := by omega
          rwa [htp] at hstep
      rw [heq] at hm_step
      have hpred_eq := huniq _ _ _ hm_step ht_pred_step
      exact ih (m - 1) (by omega) (by omega) ((t + p - 1) % p) (Nat.mod_lt _ hp) hpred_eq

theorem m602_finite_indegree_le_one_cycle {S : Type*} [Finite S]
    (R : S → S → Prop)
    (huniq : ∀ a a' b, R a b → R a' b → a = a')
    (f : ℕ → S)
    (hf : ∀ n, R (f n) (f (n + 1))) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → f (n + p) = f n := by
  classical
  let _inst : Fintype S := Fintype.ofFinite S
  let tailSet : ℕ → Finset S := fun N₀ => Finset.univ.filter (fun x => ∃ n, N₀ ≤ n ∧ f n = x)
  suffices h : ∀ k N₀, (tailSet N₀).card ≤ k → ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → f (n + p) = f n by
    exact h (tailSet 0).card 0 le_rfl
  intro k
  induction k with
  | zero =>
    intro N₀ hk
    have hmem : f N₀ ∈ tailSet N₀ := by
      simp [tailSet]
      exact ⟨N₀, le_rfl, rfl⟩
    have hpos : 0 < (tailSet N₀).card := Finset.card_pos.mpr ⟨f N₀, hmem⟩
    omega
  | succ k ih =>
    intro N₀ hk
    obtain ⟨i, j, hi_ge, hi_lt, hij, hinj⟩ := exists_minimal_repeat f N₀
    let p := j - i
    have hp : 0 < p := by omega
    by_cases hper : ∀ d, f (i + d) = f (i + d + p)
    · refine ⟨i, p, hp, fun n hn => ?_⟩
      have hn_eq : n = i + (n - i) := (Nat.add_sub_cancel' hn).symm
      rw [hn_eq]
      exact (hper (n - i)).symm
    · push Not at hper
      let d₀ := Nat.find hper
      have hd₀_ne : f (i + d₀) ≠ f (i + d₀ + p) := Nat.find_spec hper
      have hd₀_min : ∀ u, u < d₀ → f (i + u) = f (i + u + p) := fun u hu => by
        by_contra hne
        exact Nat.find_min hper hu hne
      let N₁ := i + d₀ + p
      have hno_ret := no_return_after_exit R huniq f hf hi_lt hij hinj hd₀_ne hd₀_min
      have hsub : tailSet N₁ ⊂ tailSet N₀ := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨f i, ?_, ?_⟩
          · simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨i, hi_ge, rfl⟩
          · simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
            intro m hm heq
            have := hno_ret m hm 0 hp
            rw [add_zero] at this
            exact this heq
        · intro x hx
          simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ⟨m, hm, rfl⟩
          exact ⟨m, by omega, rfl⟩
      have hcard_lt : (tailSet N₁).card < (tailSet N₀).card := Finset.card_lt_card hsub
      exact ih N₁ (by omega)

/-- 4. Extended `M602` eventual periodicity: for any `u, q, v ≠ 0` with `v3 u ≤ v3 (3*q*v)`
or `v3 u = v3 (3*q*v) + 2`, any bounded infinite `Step u q v`-path is eventually periodic. -/
theorem m602_extended_eventually_periodic {u q v B : ℤ}
    (hu0 : u ≠ 0) (hq0 : q ≠ 0) (hv0 : v ≠ 0)
    (hcase : v3 u ≤ v3 (3 * q * v) ∨ v3 u = v3 (3 * q * v) + 2)
    (f : ℕ → State) (hf : ∀ n, Step u q v (f n) (f (n + 1)))
    (hbound : ∀ n, -B ≤ (f n).1 ∧ (f n).1 ≤ B) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → f (n + p) = f n := by
  let m := min (v3 u) (v3 (3 * q * v))
  let N₀ := m + 1
  have hdiv := (m602_eventual_3pow_div hu0 hq0 hv0).2 f hf
  let S_inv := { s : State // (-B ≤ s.1 ∧ s.1 ≤ B) ∧ (3 ^ (m + 2) : ℤ) ∣ s.1 }
  have hfin_Icc : Set.Finite (Set.Icc (-B) B) := Set.finite_Icc (-B) B
  have hfin_prod : Set.Finite { s : State | -B ≤ s.1 ∧ s.1 ≤ B } := by
    have : { s : State | -B ≤ s.1 ∧ s.1 ≤ B } = Set.Icc (-B) B ×ˢ (Set.univ : Set Gap) := by
      ext s
      simp [Set.Icc]
    rw [this]
    exact hfin_Icc.prod Set.finite_univ
  have hfin_inv : Finite S_inv := by
    have hsub : { s : State | (-B ≤ s.1 ∧ s.1 ≤ B) ∧ (3 ^ (m + 2) : ℤ) ∣ s.1 } ⊆
        { s : State | -B ≤ s.1 ∧ s.1 ≤ B } := fun _ h => h.1
    exact (hfin_prod.subset hsub).to_subtype
  let R_inv : S_inv → S_inv → Prop := fun s1 s2 => Step u q v s1.1 s2.1
  have huniq : ∀ a a' b : S_inv, R_inv a b → R_inv a' b → a = a' := by
    intro a a' b ha ha'
    apply Subtype.ext
    rcases hcase with hle | heq
    · have hm : m = v3 u := min_eq_left hle
      have ha_dvd : (3 ^ (v3 u + 2) : ℤ) ∣ a.1.1 := by simpa [hm] using a.2.2
      have ha'_dvd : (3 ^ (v3 u + 2) : ℤ) ∣ a'.1.1 := by simpa [hm] using a'.2.2
      exact m602_reverse_uniqueness_a_le_b hu0 hq0 hv0 hle ha_dvd ha'_dvd ha ha'
    · have hm : m = v3 (3 * q * v) := min_eq_right (by omega)
      have ha_dvd : (3 ^ (v3 (3 * q * v) + 2) : ℤ) ∣ a.1.1 := by simpa [hm] using a.2.2
      have ha'_dvd : (3 ^ (v3 (3 * q * v) + 2) : ℤ) ∣ a'.1.1 := by simpa [hm] using a'.2.2
      exact m602_reverse_uniqueness_a_eq_b_add_2 hu0 hq0 hv0 heq ha_dvd ha'_dvd ha ha'
  let g : ℕ → S_inv := fun n => ⟨f (N₀ + n), hbound (N₀ + n), hdiv (N₀ + n) (by omega)⟩
  have hg : ∀ n, R_inv (g n) (g (n + 1)) := fun n => by
    dsimp [R_inv, g]
    have h1 : N₀ + (n + 1) = (N₀ + n) + 1 := by omega
    rw [h1]
    exact hf (N₀ + n)
  obtain ⟨N, p, hp, hper⟩ := m602_finite_indegree_le_one_cycle R_inv huniq g hg
  refine ⟨N₀ + N, p, hp, fun n hn => ?_⟩
  have h1 := hper (n - N₀) (by omega)
  have h2 : N₀ + (n - N₀ + p) = n + p := by omega
  have h3 : N₀ + (n - N₀) = n := by omega
  have hval := congrArg Subtype.val h1
  dsimp [g] at hval
  rwa [h2, h3] at hval

end M602ExtendedNonBranching
