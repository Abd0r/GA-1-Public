import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Higher M602 Non-Branching (`a = b + 3`, `a = b + 5`, `a = b + 6`)

Standalone zero-`sorry` Lean 4 formalization of `M602` reverse uniqueness and
eventual periodicity for all `(u, q, v)` with `u, q, v ≠ 0` and
`v_3(u) ∈ {v_3(3qv) + 3, v_3(3qv) + 5, v_3(3qv) + 6}`.

Main theorems:
1. `m602_eventual_3pow_b_add_3`: along any `Step u q v` chain with `a ≥ b + 3`,
   `3 ^ (b + 3) ∣ (f i).1` holds for all `i ≥ b + 2` and is forward-invariant.
2. `step_iff_stepNorm`: equivalence between `Step u q v` on `3^(b+3)`-multiples
   and the normalized recurrence `StepNorm W C`.
3. `stepNorm_unit_label`: in `StepNorm W C s1 s2`, `¬ (3 ∣ s2.1) → s1.2 = h4 ∧ s2.2 = h3`.
4. `stepNorm_reverse_uniqueness_a_eq_b_add_3`: reverse uniqueness on all states when `¬ 3 ∣ W`.
5. `stepNorm_reverse_uniqueness_a_eq_b_add_5`: invariant `Inv5` reached in `≤ 2` steps and
   reverse uniqueness on `Inv5` when `v3 W = 2`.
6. `stepNorm_reverse_uniqueness_a_eq_b_add_6`: invariant `Inv6` reached in `≤ 2` steps and
   reverse uniqueness on `Inv6` when `v3 W = 3`.
7. `m602_higher_eventually_periodic`: any bounded infinite `Step u q v`-path with
   `a ∈ {b + 3, b + 5, b + 6}` is eventually periodic.
-/

namespace M602HigherNonBranching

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

/-- Exact `M602` transition relation. -/
def Step (u q v : ℤ) (s1 s2 : State) : Prop :=
  (2 ^ gapVal s1.2 : ℤ) * s2.1 =
    (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2)

/-- Normalized `M602` transition relation on `Y_i = D_i / 3^(b+3)`. -/
def StepNorm (W C : ℤ) (s1 s2 : State) : Prop :=
  (2 ^ gapVal s1.2 : ℤ) * s2.1 =
    (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1.1 - W) - C * eVal s1.2 s2.2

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

/-! ## 1. Eventual `3^(b + 3)` Divisibility and Normalized Recurrence -/

private lemma step_three_pow_advance {u q v : ℤ} {s1 s2 : State} (k : ℕ)
    (hu : (3 ^ v3 (3 * q * v) : ℤ) ∣ u)
    (hw : (3 ^ v3 (3 * q * v) : ℤ) ∣ 3 * q * v)
    (hk : (3 ^ k : ℤ) ∣ s1.1)
    (hstep : Step u q v s1 s2) :
    (3 ^ min (k + 3) (v3 (3 * q * v) + 2) : ℤ) ∣ s2.1 := by
  set b := v3 (3 * q * v)
  have hstep' : (2 ^ gapVal s1.2 : ℤ) * s2.1 =
      (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2) := hstep
  have h3s1 : (3 ^ (k + 1) : ℤ) ∣ 3 * s1.1 := by
    rw [pow_succ']
    exact mul_dvd_mul_left 3 hk
  have hinner : (3 ^ min (k + 1) b : ℤ) ∣ (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2) := by
    have d1 : (3 ^ min (k + 1) b : ℤ) ∣ 3 * s1.1 :=
      dvd_trans (pow_dvd_pow 3 (min_le_left _ _)) h3s1
    have d2 : (3 ^ min (k + 1) b : ℤ) ∣ u :=
      dvd_trans (pow_dvd_pow 3 (min_le_right _ _)) hu
    have d3 : (3 ^ min (k + 1) b : ℤ) ∣ 3 * q * v * eVal s1.2 s2.2 :=
      dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 (min_le_right _ _)) hw) _
    exact dvd_sub (dvd_sub d1 d2) d3
  have hgap_ge : 2 ≤ gapVal s1.2 - 1 := by
    cases s1.2 <;> norm_num [gapVal]
  have hmul : (3 ^ (min (k + 1) b + (gapVal s1.2 - 1)) : ℤ) ∣ (2 ^ gapVal s1.2 : ℤ) * s2.1 := by
    rw [hstep', pow_add, mul_comm (3 ^ min (k + 1) b : ℤ)]
    exact mul_dvd_mul_left _ hinner
  have hle : min (k + 3) (b + 2) ≤ min (k + 1) b + (gapVal s1.2 - 1) := by omega
  exact dvd_of_dvd_two_pow_mul (dvd_trans (pow_dvd_pow 3 hle) hmul)

private lemma step_b2_to_b3 {u q v : ℤ} {s1 s2 : State}
    (hu : (3 ^ (v3 (3 * q * v) + 3) : ℤ) ∣ u)
    (hw : (3 ^ v3 (3 * q * v) : ℤ) ∣ 3 * q * v)
    (hs1 : (3 ^ (v3 (3 * q * v) + 2) : ℤ) ∣ s1.1)
    (hstep : Step u q v s1 s2) :
    (3 ^ (v3 (3 * q * v) + 3) : ℤ) ∣ s2.1 := by
  set b := v3 (3 * q * v)
  have hstep' : (2 ^ gapVal s1.2 : ℤ) * s2.1 =
      (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1.1 - u - 3 * q * v * eVal s1.2 s2.2) := hstep
  have h3s1 : (3 ^ (b + 3) : ℤ) ∣ 3 * s1.1 := by
    rw [pow_succ']
    exact mul_dvd_mul_left 3 hs1
  cases hg : s1.2
  · rw [hg, gapVal, eVal] at hstep'
    norm_num at hstep'
    have hinner : (3 ^ (b + 3) : ℤ) ∣ (3 * s1.1 - u) := dvd_sub h3s1 hu
    have hmul : (3 ^ (b + 3) : ℤ) ∣ (8 : ℤ) * s2.1 := by
      rw [hstep']
      exact dvd_mul_of_dvd_right hinner 9
    exact dvd_of_dvd_two_pow_mul (h := 3) hmul
  · rw [hg, gapVal] at hstep'
    norm_num at hstep'
    have hinner : (3 ^ b : ℤ) ∣ (3 * s1.1 - u - 3 * q * v * eVal .h4 s2.2) := by
      have d1 : (3 ^ b : ℤ) ∣ 3 * s1.1 := dvd_trans (pow_dvd_pow 3 (by omega)) h3s1
      have d2 : (3 ^ b : ℤ) ∣ u := dvd_trans (pow_dvd_pow 3 (by omega)) hu
      have d3 : (3 ^ b : ℤ) ∣ 3 * q * v * eVal .h4 s2.2 := dvd_mul_of_dvd_left hw _
      exact dvd_sub (dvd_sub d1 d2) d3
    have hmul : (3 ^ (b + 3) : ℤ) ∣ (16 : ℤ) * s2.1 := by
      rw [hstep', show b + 3 = 3 + b by omega, pow_add]
      exact mul_dvd_mul_left (3 ^ 3 : ℤ) hinner
    exact dvd_of_dvd_two_pow_mul (h := 4) hmul

/-- 1. Along any `Step u q v` chain `f` with `a ≥ b + 3`, `3 ^ (b + 3) ∣ (f i).1` holds
for all `i ≥ b + 2`, and is preserved forward. -/
theorem m602_eventual_3pow_b_add_3 {u q v : ℤ} (hu0 : u ≠ 0) (hq0 : q ≠ 0) (hv0 : v ≠ 0)
    (hge : v3 (3 * q * v) + 3 ≤ v3 u) :
    (∀ s1 s2, Step u q v s1 s2 →
      (3 ^ (v3 (3 * q * v) + 3) : ℤ) ∣ s1.1 →
      (3 ^ (v3 (3 * q * v) + 3) : ℤ) ∣ s2.1) ∧
    (∀ (f : ℕ → State), (∀ n, Step u q v (f n) (f (n + 1))) →
      ∀ i, v3 (3 * q * v) + 2 ≤ i →
        (3 ^ (v3 (3 * q * v) + 3) : ℤ) ∣ (f i).1) := by
  have hw0 : 3 * q * v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hq0) hv0
  obtain ⟨u', hu_eq, _⟩ := v3_spec hu0
  obtain ⟨w', hw_eq, _⟩ := v3_spec hw0
  have hu3 : (3 ^ (v3 (3 * q * v) + 3) : ℤ) ∣ u :=
    dvd_trans (pow_dvd_pow 3 hge) ⟨u', hu_eq⟩
  have hu0' : (3 ^ v3 (3 * q * v) : ℤ) ∣ u :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hu3
  have hw0' : (3 ^ v3 (3 * q * v) : ℤ) ∣ 3 * q * v := ⟨w', hw_eq⟩
  constructor
  · intro s1 s2 hstep hs1
    exact step_b2_to_b3 hu3 hw0' (dvd_trans (pow_dvd_pow 3 (by omega)) hs1) hstep
  · intro f hf i hi
    have hb2 : ∀ n, (3 ^ min (3 * n) (v3 (3 * q * v) + 2) : ℤ) ∣ (f n).1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h := step_three_pow_advance (min (3 * n) (v3 (3 * q * v) + 2))
          hu0' hw0' ih (hf n)
        have hmin : min (3 * (n + 1)) (v3 (3 * q * v) + 2) ≤
            min (min (3 * n) (v3 (3 * q * v) + 2) + 3) (v3 (3 * q * v) + 2) := by omega
        exact dvd_trans (pow_dvd_pow 3 hmin) h
    have hi_pos : 1 ≤ i := by omega
    have hprev := hb2 (i - 1)
    have hmin_prev : min (3 * (i - 1)) (v3 (3 * q * v) + 2) = v3 (3 * q * v) + 2 := by omega
    rw [hmin_prev] at hprev
    have hstep_i := hf (i - 1)
    have hi_eq : i - 1 + 1 = i := by omega
    rw [hi_eq] at hstep_i
    exact step_b2_to_b3 hu3 hw0' hprev hstep_i

/-- 2. Equivalence between `Step u q v` on `3^(b+3)`-multiples and `StepNorm W C`. -/
theorem step_iff_stepNorm {u q v W C Y1 Y2 : ℤ} {h1 h2 : Gap}
    (hu : u = (3 ^ (v3 (3 * q * v) + 3) : ℤ) * W)
    (hw : 3 * q * v = (3 ^ v3 (3 * q * v) : ℤ) * C) :
    Step u q v ((3 ^ (v3 (3 * q * v) + 3) : ℤ) * Y1, h1)
      ((3 ^ (v3 (3 * q * v) + 3) : ℤ) * Y2, h2) ↔
      StepNorm W C (Y1, h1) (Y2, h2) := by
  set b := v3 (3 * q * v)
  have hpow_ne : (3 ^ (b + 3) : ℤ) ≠ 0 := by positivity
  unfold Step StepNorm
  cases h1
  · simp only [gapVal, eVal, mul_zero, sub_zero]
    constructor
    · intro h
      have heq : (3 ^ (b + 3) : ℤ) * (2 ^ 3 * Y2) =
          (3 ^ (b + 3) : ℤ) * (3 ^ (3 - 1) * (3 * Y1 - W)) := by
        calc (3 ^ (b + 3) : ℤ) * (2 ^ 3 * Y2)
            = 2 ^ 3 * (3 ^ (b + 3) * Y2) := by ring
          _ = 3 ^ (3 - 1) * (3 * (3 ^ (b + 3) * Y1) - u - 0) := by simpa using h
          _ = 3 ^ (3 - 1) * (3 * (3 ^ (b + 3) * Y1) - 3 ^ (b + 3) * W - 0) := by rw [hu]
          _ = (3 ^ (b + 3) : ℤ) * (3 ^ (3 - 1) * (3 * Y1 - W)) := by ring
      exact mul_left_cancel₀ hpow_ne heq
    · intro h
      calc (2 ^ 3 : ℤ) * (3 ^ (b + 3) * Y2)
          = (3 ^ (b + 3) : ℤ) * (2 ^ 3 * Y2) := by ring
        _ = (3 ^ (b + 3) : ℤ) * (3 ^ (3 - 1) * (3 * Y1 - W)) := by rw [h]
        _ = 3 ^ (3 - 1) * (3 * (3 ^ (b + 3) * Y1) - 3 ^ (b + 3) * W) := by ring
        _ = 3 ^ (3 - 1) * (3 * (3 ^ (b + 3) * Y1) - u) := by rw [← hu]
  · simp only [gapVal]
    have hp3 : (3 ^ (b + 3) : ℤ) = (3 ^ b : ℤ) * 27 := by rw [pow_add]; norm_num
    constructor
    · intro h
      have heq : (3 ^ (b + 3) : ℤ) * (2 ^ 4 * Y2) =
          (3 ^ (b + 3) : ℤ) * (3 ^ (4 - 1) * (3 * Y1 - W) - C * eVal .h4 h2) := by
        calc (3 ^ (b + 3) : ℤ) * (2 ^ 4 * Y2)
            = 2 ^ 4 * (3 ^ (b + 3) * Y2) := by ring
          _ = 3 ^ (4 - 1) * (3 * (3 ^ (b + 3) * Y1) - u - 3 * q * v * eVal .h4 h2) := h
          _ = 3 ^ (4 - 1) * (3 * (3 ^ (b + 3) * Y1) - 3 ^ (b + 3) * W - 3 ^ b * C * eVal .h4 h2) := by
              rw [hu, hw]
          _ = (3 ^ (b + 3) : ℤ) * (3 ^ (4 - 1) * (3 * Y1 - W)) -
                (3 ^ b * 27 : ℤ) * (C * eVal .h4 h2) := by norm_num; ring
          _ = (3 ^ (b + 3) : ℤ) * (3 ^ (4 - 1) * (3 * Y1 - W) - C * eVal .h4 h2) := by
              rw [← hp3]; ring
      exact mul_left_cancel₀ hpow_ne heq
    · intro h
      calc (2 ^ 4 : ℤ) * (3 ^ (b + 3) * Y2)
          = (3 ^ (b + 3) : ℤ) * (2 ^ 4 * Y2) := by ring
        _ = (3 ^ (b + 3) : ℤ) * (3 ^ (4 - 1) * (3 * Y1 - W) - C * eVal .h4 h2) := by rw [h]
        _ = (3 ^ (b + 3) : ℤ) * (3 ^ (4 - 1) * (3 * Y1 - W)) -
              (3 ^ b * 27 : ℤ) * (C * eVal .h4 h2) := by rw [← hp3]; ring
        _ = 3 ^ (4 - 1) * (3 * (3 ^ (b + 3) * Y1) - 3 ^ (b + 3) * W - 3 ^ b * C * eVal .h4 h2) := by
            norm_num; ring
        _ = 3 ^ (4 - 1) * (3 * (3 ^ (b + 3) * Y1) - u - 3 * q * v * eVal .h4 h2) := by
            rw [← hu, ← hw]

/-! ## 2. Unit-Label Invariant and Reverse Uniqueness for `a = b + 3, b + 5, b + 6` -/

/-- 3. Unit-label invariant: in `StepNorm W C s1 s2`, if `¬ (3 ∣ s2.1)`, then
`s1.2 = Gap.h4`, `eVal s1.2 s2.2 = 1`, and `s2.2 = Gap.h3`. -/
theorem stepNorm_unit_label {W C : ℤ} {s1 s2 : State}
    (hstep : StepNorm W C s1 s2) (hunit : ¬ (3 ∣ s2.1)) :
    s1.2 = Gap.h4 ∧ eVal s1.2 s2.2 = 1 ∧ s2.2 = Gap.h3 := by
  cases hg1 : s1.2
  · exfalso
    rw [StepNorm, hg1, gapVal, eVal] at hstep
    norm_num at hstep
    have h3 : 3 ∣ (8 : ℤ) * s2.1 := ⟨3 * (3 * s1.1 - W), by linarith⟩
    exact hunit (dvd_of_dvd_two_pow_mul (k := 1) (h := 3) (by simpa using h3))
  · cases hg2 : s2.2
    · exact ⟨rfl, rfl, rfl⟩
    · exfalso
      rw [StepNorm, hg1, hg2, gapVal, eVal] at hstep
      norm_num at hstep
      have h3 : 3 ∣ (16 : ℤ) * s2.1 := ⟨9 * (3 * s1.1 - W), by linarith⟩
      exact hunit (dvd_of_dvd_two_pow_mul (k := 1) (h := 4) (by simpa using h3))

private lemma stepNorm_cancel_Y {W C : ℤ} {s1 s1' s2 : State}
    (hstep : StepNorm W C s1 s2) (hstep' : StepNorm W C s1' s2)
    (hgap : s1.2 = s1'.2) : s1 = s1' := by
  have hs := hstep
  have hs' := hstep'
  rw [StepNorm] at hs hs'
  rw [← hgap] at hs'
  have hpow : (3 ^ (gapVal s1.2 - 1) : ℤ) ≠ 0 := by
    cases s1.2 <;> norm_num [gapVal]
  have heq : (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1.1 - W) =
      (3 ^ (gapVal s1.2 - 1) : ℤ) * (3 * s1'.1 - W) := by linarith
  have hcancel := mul_left_cancel₀ hpow heq
  exact Prod.ext (by linarith) hgap

/-- 4a. Reverse uniqueness for `a = b + 3` (`¬ 3 ∣ W`, `¬ 3 ∣ C`). -/
theorem stepNorm_reverse_uniqueness_a_eq_b_add_3 {W C : ℤ}
    (hW : ¬ (3 ∣ W)) (hC : ¬ (3 ∣ C))
    {s1 s1' s2 : State} (hstep : StepNorm W C s1 s2) (hstep' : StepNorm W C s1' s2) :
    s1 = s1' := by
  have hclass : ∀ s : State, StepNorm W C s s2 →
      (s.2 = Gap.h3 → (9 : ℤ) ∣ s2.1 ∧ ¬ ((27 : ℤ) ∣ s2.1)) ∧
      (s.2 = Gap.h4 → s2.2 = Gap.h4 → (27 : ℤ) ∣ s2.1) ∧
      (s.2 = Gap.h4 → s2.2 = Gap.h3 → ¬ ((3 : ℤ) ∣ s2.1)) := by
    intro s hst
    refine ⟨?_, ?_, ?_⟩
    · intro hg
      rw [StepNorm, hg, gapVal, eVal] at hst
      norm_num at hst
      refine ⟨dvd_of_dvd_two_pow_mul (k := 2) (h := 3) ⟨3 * s.1 - W, by norm_num; linarith⟩, ?_⟩
      intro h27
      rcases h27 with ⟨K, hK⟩
      rw [hK] at hst
      apply hW
      exact ⟨s.1 - 8 * K, by linarith⟩
    · intro hg hs2
      rw [StepNorm, hg, hs2, gapVal, eVal] at hst
      norm_num at hst
      exact dvd_of_dvd_two_pow_mul (k := 3) (h := 4) ⟨3 * s.1 - W, by norm_num; linarith⟩
    · intro hg hs2
      rw [StepNorm, hg, hs2, gapVal, eVal] at hst
      norm_num at hst
      intro h3
      rcases h3 with ⟨K, hK⟩
      rw [hK] at hst
      apply hC
      exact ⟨9 * (3 * s.1 - W) - 16 * K, by linarith⟩
  have hc1 := hclass s1 hstep
  have hc2 := hclass s1' hstep'
  have hgap : s1.2 = s1'.2 := by
    cases hg1 : s1.2 <;> cases hg2 : s1'.2
    · rfl
    · exfalso
      have ⟨h9, hn27⟩ := hc1.1 hg1
      cases hs2g : s2.2
      · exact hc2.2.2 hg2 hs2g (dvd_trans (by norm_num) h9)
      · exact hn27 (hc2.2.1 hg2 hs2g)
    · exfalso
      have ⟨h9, hn27⟩ := hc2.1 hg2
      cases hs2g : s2.2
      · exact hc1.2.2 hg1 hs2g (dvd_trans (by norm_num) h9)
      · exact hn27 (hc1.2.1 hg1 hs2g)
    · rfl
  exact stepNorm_cancel_Y hstep hstep' hgap

/-- Invariant predicate for `a = b + 5`. -/
def Inv5 (s : State) : Prop :=
  (¬ (3 ∣ s.1) → s.2 = Gap.h3) ∧ (3 ∣ s.1 → 9 ∣ s.1)

lemma inv5_after_two_steps {W C : ℤ} (hW9 : (9 : ℤ) ∣ W) (hC : ¬ (3 ∣ C))
    (g : ℕ → State) (hg : ∀ n, StepNorm W C (g n) (g (n + 1))) :
    ∀ n, 2 ≤ n → Inv5 (g n) := by
  intro n hn
  have hunit : ∀ m, 1 ≤ m → ¬ (3 ∣ (g m).1) → (g m).2 = Gap.h3 := by
    intro m hm hndvd
    have hstep := hg (m - 1)
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1] at hstep
    exact (stepNorm_unit_label hstep hndvd).2.2
  refine ⟨hunit n (by omega), ?_⟩
  intro h3
  have hstep := hg (n - 1)
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at hstep
  have hprev_unit := hunit (n - 1) (by omega)
  rcases hW9 with ⟨W', hW_eq⟩
  cases hgp : (g (n - 1)).2
  · rw [StepNorm, hgp, gapVal, eVal, hW_eq] at hstep
    norm_num at hstep
    have h27 : (27 : ℤ) ∣ (8 : ℤ) * (g n).1 := ⟨(g (n - 1)).1 - 3 * W', by linarith⟩
    exact dvd_trans (by norm_num) (dvd_of_dvd_two_pow_mul (k := 3) (h := 3) h27)
  · cases hgn : (g n).2
    · exfalso
      rw [StepNorm, hgp, hgn, gapVal, eVal, hW_eq] at hstep
      norm_num at hstep
      rcases h3 with ⟨K, hK⟩
      rw [hK] at hstep
      apply hC
      exact ⟨9 * (3 * (g (n - 1)).1 - 9 * W') - 16 * K, by linarith⟩
    · have h3p : (3 : ℤ) ∣ (g (n - 1)).1 := by
        by_contra hnd
        have := hprev_unit hnd
        rw [hgp] at this
        cases this
      rcases h3p with ⟨k, hk⟩
      rw [StepNorm, hgp, hgn, gapVal, eVal, hW_eq, hk] at hstep
      norm_num at hstep
      have h243 : (243 : ℤ) ∣ (16 : ℤ) * (g n).1 := ⟨k - W', by linarith⟩
      exact dvd_trans (by norm_num) (dvd_of_dvd_two_pow_mul (k := 5) (h := 4) h243)

lemma inv5_preserved {W C : ℤ} (hW9 : (9 : ℤ) ∣ W) (hC : ¬ (3 ∣ C))
    {s1 s2 : State} (hs1 : Inv5 s1) (hstep : StepNorm W C s1 s2) : Inv5 s2 := by
  refine ⟨fun hnd => (stepNorm_unit_label hstep hnd).2.2, ?_⟩
  intro h3
  rcases hW9 with ⟨W', hW_eq⟩
  cases hgp : s1.2
  · rw [StepNorm, hgp, gapVal, eVal, hW_eq] at hstep
    norm_num at hstep
    have h27 : (27 : ℤ) ∣ (8 : ℤ) * s2.1 := ⟨s1.1 - 3 * W', by linarith⟩
    exact dvd_trans (by norm_num) (dvd_of_dvd_two_pow_mul (k := 3) (h := 3) h27)
  · cases hgn : s2.2
    · exfalso
      rw [StepNorm, hgp, hgn, gapVal, eVal, hW_eq] at hstep
      norm_num at hstep
      rcases h3 with ⟨K, hK⟩
      rw [hK] at hstep
      apply hC
      exact ⟨9 * (3 * s1.1 - 9 * W') - 16 * K, by linarith⟩
    · have h3p : (3 : ℤ) ∣ s1.1 := by
        by_contra hnd
        have := hs1.1 hnd
        rw [hgp] at this
        cases this
      rcases h3p with ⟨k, hk⟩
      rw [StepNorm, hgp, hgn, gapVal, eVal, hW_eq, hk] at hstep
      norm_num at hstep
      have h243 : (243 : ℤ) ∣ (16 : ℤ) * s2.1 := ⟨k - W', by linarith⟩
      exact dvd_trans (by norm_num) (dvd_of_dvd_two_pow_mul (k := 5) (h := 4) h243)

/-- 4b. Reverse uniqueness on `Inv5` for `a = b + 5` (`W = 9 * W'`, `¬ 3 ∣ W'`, `¬ 3 ∣ C`). -/
theorem stepNorm_reverse_uniqueness_a_eq_b_add_5 {W W' C : ℤ}
    (hW : W = 9 * W') (hW' : ¬ (3 ∣ W')) (hC : ¬ (3 ∣ C))
    {s1 s1' s2 : State} (hs1 : Inv5 s1) (hs1' : Inv5 s1')
    (hstep : StepNorm W C s1 s2) (hstep' : StepNorm W C s1' s2) :
    s1 = s1' := by
  have hclass : ∀ s : State, Inv5 s → StepNorm W C s s2 →
      (s.2 = Gap.h3 → (27 : ℤ) ∣ s2.1 ∧ ¬ ((243 : ℤ) ∣ s2.1)) ∧
      (s.2 = Gap.h4 → s2.2 = Gap.h4 → (243 : ℤ) ∣ s2.1) ∧
      (s.2 = Gap.h4 → s2.2 = Gap.h3 → ¬ ((3 : ℤ) ∣ s2.1)) := by
    intro s hs hst
    refine ⟨?_, ?_, ?_⟩
    · intro hg
      rw [StepNorm, hg, gapVal, eVal, hW] at hst
      norm_num at hst
      have h27 : (27 : ℤ) ∣ s2.1 :=
        dvd_of_dvd_two_pow_mul (k := 3) (h := 3) ⟨s.1 - 3 * W', by norm_num; linarith⟩
      refine ⟨h27, ?_⟩
      intro h243
      rcases h243 with ⟨K, hK⟩
      rw [hK] at hst
      by_cases h3s : (3 : ℤ) ∣ s.1
      · rcases hs.2 h3s with ⟨k, hk⟩
        rw [hk] at hst
        apply hW'
        exact ⟨k - 8 * K, by linarith⟩
      · apply h3s
        exact ⟨W' + 24 * K, by linarith⟩
    · intro hg hs2
      have h3s : (3 : ℤ) ∣ s.1 := by
        by_contra hnd
        have := hs.1 hnd
        rw [hg] at this
        cases this
      rcases hs.2 h3s with ⟨k, hk⟩
      rw [StepNorm, hg, hs2, gapVal, eVal, hW, hk] at hst
      norm_num at hst
      exact dvd_of_dvd_two_pow_mul (k := 5) (h := 4) ⟨3 * k - W', by norm_num; linarith⟩
    · intro hg hs2
      rw [StepNorm, hg, hs2, gapVal, eVal, hW] at hst
      norm_num at hst
      intro h3
      rcases h3 with ⟨K, hK⟩
      rw [hK] at hst
      apply hC
      exact ⟨9 * (3 * s.1 - 9 * W') - 16 * K, by linarith⟩
  have hc1 := hclass s1 hs1 hstep
  have hc2 := hclass s1' hs1' hstep'
  have hgap : s1.2 = s1'.2 := by
    cases hg1 : s1.2 <;> cases hg2 : s1'.2
    · rfl
    · exfalso
      have ⟨h27, hn243⟩ := hc1.1 hg1
      cases hs2g : s2.2
      · exact hc2.2.2 hg2 hs2g (dvd_trans (by norm_num) h27)
      · exact hn243 (hc2.2.1 hg2 hs2g)
    · exfalso
      have ⟨h27, hn243⟩ := hc2.1 hg2
      cases hs2g : s2.2
      · exact hc1.2.2 hg1 hs2g (dvd_trans (by norm_num) h27)
      · exact hn243 (hc1.2.1 hg1 hs2g)
    · rfl
  exact stepNorm_cancel_Y hstep hstep' hgap

/-- Invariant predicate for `a = b + 6`. -/
def Inv6 (s : State) : Prop :=
  (¬ (3 ∣ s.1) → s.2 = Gap.h3) ∧ (3 ∣ s.1 → 27 ∣ s.1)

lemma inv6_after_two_steps {W C : ℤ} (hW27 : (27 : ℤ) ∣ W) (hC : ¬ (3 ∣ C))
    (g : ℕ → State) (hg : ∀ n, StepNorm W C (g n) (g (n + 1))) :
    ∀ n, 2 ≤ n → Inv6 (g n) := by
  intro n hn
  have hunit : ∀ m, 1 ≤ m → ¬ (3 ∣ (g m).1) → (g m).2 = Gap.h3 := by
    intro m hm hndvd
    have hstep := hg (m - 1)
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1] at hstep
    exact (stepNorm_unit_label hstep hndvd).2.2
  refine ⟨hunit n (by omega), ?_⟩
  intro h3
  have hstep := hg (n - 1)
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at hstep
  have hprev_unit := hunit (n - 1) (by omega)
  rcases hW27 with ⟨W', hW_eq⟩
  cases hgp : (g (n - 1)).2
  · rw [StepNorm, hgp, gapVal, eVal, hW_eq] at hstep
    norm_num at hstep
    have h27 : (27 : ℤ) ∣ (8 : ℤ) * (g n).1 := ⟨(g (n - 1)).1 - 9 * W', by linarith⟩
    exact dvd_of_dvd_two_pow_mul (k := 3) (h := 3) h27
  · cases hgn : (g n).2
    · exfalso
      rw [StepNorm, hgp, hgn, gapVal, eVal, hW_eq] at hstep
      norm_num at hstep
      rcases h3 with ⟨K, hK⟩
      rw [hK] at hstep
      apply hC
      exact ⟨9 * (3 * (g (n - 1)).1 - 27 * W') - 16 * K, by linarith⟩
    · have h3p : (3 : ℤ) ∣ (g (n - 1)).1 := by
        by_contra hnd
        have := hprev_unit hnd
        rw [hgp] at this
        cases this
      rcases h3p with ⟨k, hk⟩
      rw [StepNorm, hgp, hgn, gapVal, eVal, hW_eq, hk] at hstep
      norm_num at hstep
      have h243 : (243 : ℤ) ∣ (16 : ℤ) * (g n).1 := ⟨k - 3 * W', by linarith⟩
      exact dvd_trans (by norm_num) (dvd_of_dvd_two_pow_mul (k := 5) (h := 4) h243)

lemma inv6_preserved {W C : ℤ} (hW27 : (27 : ℤ) ∣ W) (hC : ¬ (3 ∣ C))
    {s1 s2 : State} (hs1 : Inv6 s1) (hstep : StepNorm W C s1 s2) : Inv6 s2 := by
  refine ⟨fun hnd => (stepNorm_unit_label hstep hnd).2.2, ?_⟩
  intro h3
  rcases hW27 with ⟨W', hW_eq⟩
  cases hgp : s1.2
  · rw [StepNorm, hgp, gapVal, eVal, hW_eq] at hstep
    norm_num at hstep
    have h27 : (27 : ℤ) ∣ (8 : ℤ) * s2.1 := ⟨s1.1 - 9 * W', by linarith⟩
    exact dvd_of_dvd_two_pow_mul (k := 3) (h := 3) h27
  · cases hgn : s2.2
    · exfalso
      rw [StepNorm, hgp, hgn, gapVal, eVal, hW_eq] at hstep
      norm_num at hstep
      rcases h3 with ⟨K, hK⟩
      rw [hK] at hstep
      apply hC
      exact ⟨9 * (3 * s1.1 - 27 * W') - 16 * K, by linarith⟩
    · have h3p : (3 : ℤ) ∣ s1.1 := by
        by_contra hnd
        have := hs1.1 hnd
        rw [hgp] at this
        cases this
      rcases h3p with ⟨k, hk⟩
      rw [StepNorm, hgp, hgn, gapVal, eVal, hW_eq, hk] at hstep
      norm_num at hstep
      have h243 : (243 : ℤ) ∣ (16 : ℤ) * s2.1 := ⟨k - 3 * W', by linarith⟩
      exact dvd_trans (by norm_num) (dvd_of_dvd_two_pow_mul (k := 5) (h := 4) h243)

/-- 4c. Reverse uniqueness on `Inv6` for `a = b + 6` (`W = 27 * W'`, `¬ 3 ∣ W'`, `¬ 3 ∣ C`). -/
theorem stepNorm_reverse_uniqueness_a_eq_b_add_6 {W W' C : ℤ}
    (hW : W = 27 * W') (hW' : ¬ (3 ∣ W')) (hC : ¬ (3 ∣ C))
    {s1 s1' s2 : State} (hs1 : Inv6 s1) (hs1' : Inv6 s1')
    (hstep : StepNorm W C s1 s2) (hstep' : StepNorm W C s1' s2) :
    s1 = s1' := by
  have hclass : ∀ s : State, Inv6 s → StepNorm W C s s2 →
      (s.2 = Gap.h3 → (27 : ℤ) ∣ s2.1 ∧ ¬ ((729 : ℤ) ∣ s2.1)) ∧
      (s.2 = Gap.h4 → s2.2 = Gap.h4 → (729 : ℤ) ∣ s2.1) ∧
      (s.2 = Gap.h4 → s2.2 = Gap.h3 → ¬ ((3 : ℤ) ∣ s2.1)) := by
    intro s hs hst
    refine ⟨?_, ?_, ?_⟩
    · intro hg
      rw [StepNorm, hg, gapVal, eVal, hW] at hst
      norm_num at hst
      have h27 : (27 : ℤ) ∣ s2.1 :=
        dvd_of_dvd_two_pow_mul (k := 3) (h := 3) ⟨s.1 - 9 * W', by norm_num; linarith⟩
      refine ⟨h27, ?_⟩
      intro h729
      rcases h729 with ⟨K, hK⟩
      rw [hK] at hst
      by_cases h3s : (3 : ℤ) ∣ s.1
      · rcases hs.2 h3s with ⟨k, hk⟩
        rw [hk] at hst
        apply hW'
        exact ⟨k - 8 * K, by linarith⟩
      · apply h3s
        exact ⟨3 * W' + 72 * K, by linarith⟩
    · intro hg hs2
      have h3s : (3 : ℤ) ∣ s.1 := by
        by_contra hnd
        have := hs.1 hnd
        rw [hg] at this
        cases this
      rcases hs.2 h3s with ⟨k, hk⟩
      rw [StepNorm, hg, hs2, gapVal, eVal, hW, hk] at hst
      norm_num at hst
      exact dvd_of_dvd_two_pow_mul (k := 6) (h := 4) ⟨3 * k - W', by norm_num; linarith⟩
    · intro hg hs2
      rw [StepNorm, hg, hs2, gapVal, eVal, hW] at hst
      norm_num at hst
      intro h3
      rcases h3 with ⟨K, hK⟩
      rw [hK] at hst
      apply hC
      exact ⟨9 * (3 * s.1 - 27 * W') - 16 * K, by linarith⟩
  have hc1 := hclass s1 hs1 hstep
  have hc2 := hclass s1' hs1' hstep'
  have hgap : s1.2 = s1'.2 := by
    cases hg1 : s1.2 <;> cases hg2 : s1'.2
    · rfl
    · exfalso
      have ⟨h27, hn729⟩ := hc1.1 hg1
      cases hs2g : s2.2
      · exact hc2.2.2 hg2 hs2g (dvd_trans (by norm_num) h27)
      · exact hn729 (hc2.2.1 hg2 hs2g)
    · exfalso
      have ⟨h27, hn729⟩ := hc2.1 hg2
      cases hs2g : s2.2
      · exact hc1.2.2 hg1 hs2g (dvd_trans (by norm_num) h27)
      · exact hn729 (hc1.2.1 hg1 hs2g)
    · rfl
  exact stepNorm_cancel_Y hstep hstep' hgap

/-! ## 3. Finite Graph Cycle Collapse and Higher Eventual Periodicity -/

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

/-- 5. Higher `M602` eventual periodicity: for any `u, q, v ≠ 0` with
`v3 u ∈ {v3 (3*q*v) + 3, v3 (3*q*v) + 5, v3 (3*q*v) + 6}`, any bounded infinite
`Step u q v`-path is eventually periodic. -/
theorem m602_higher_eventually_periodic {u q v B : ℤ}
    (hu0 : u ≠ 0) (hq0 : q ≠ 0) (hv0 : v ≠ 0)
    (hcase : v3 u = v3 (3 * q * v) + 3 ∨ v3 u = v3 (3 * q * v) + 5 ∨ v3 u = v3 (3 * q * v) + 6)
    (f : ℕ → State) (hf : ∀ n, Step u q v (f n) (f (n + 1)))
    (hbound : ∀ n, -B ≤ (f n).1 ∧ (f n).1 ≤ B) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → f (n + p) = f n := by
  have hw0 : 3 * q * v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hq0) hv0
  obtain ⟨u', hu_eq, hu'_ndvd⟩ := v3_spec hu0
  obtain ⟨C, hC_eq, hC_ndvd⟩ := v3_spec hw0
  set b := v3 (3 * q * v)
  have hge : b + 3 ≤ v3 u := by rcases hcase with h | h | h <;> omega
  have hdiv := (m602_eventual_3pow_b_add_3 hu0 hq0 hv0 hge).2 f hf
  -- Define W = u / 3^(b+3)
  let W : ℤ := (3 ^ (v3 u - (b + 3)) : ℤ) * u'
  have hW_eq : u = (3 ^ (b + 3) : ℤ) * W := by
    dsimp [W]
    conv_lhs => rw [hu_eq]
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  -- Normalized sequence g_full n = ((f (b + 2 + n)).1 / 3^(b+3), (f (b + 2 + n)).2)
  let N₀ := b + 2
  have hdiv_N₀ : ∀ n, ∃ Y : ℤ, (f (N₀ + n)).1 = (3 ^ (b + 3) : ℤ) * Y := fun n =>
    hdiv (N₀ + n) (by omega)
  classical
  let Yfn : ℕ → ℤ := fun n => Classical.choose (hdiv_N₀ n)
  have hYfn : ∀ n, (f (N₀ + n)).1 = (3 ^ (b + 3) : ℤ) * Yfn n := fun n =>
    Classical.choose_spec (hdiv_N₀ n)
  let g : ℕ → State := fun n => (Yfn n, (f (N₀ + n)).2)
  have hg_step : ∀ n, StepNorm W C (g n) (g (n + 1)) := fun n => by
    have hst := hf (N₀ + n)
    have h1 : N₀ + n + 1 = N₀ + (n + 1) := by omega
    rw [h1] at hst
    have hf1 : f (N₀ + n) = ((3 ^ (b + 3) : ℤ) * Yfn n, (f (N₀ + n)).2) :=
      Prod.ext (hYfn n) rfl
    have hf2 : f (N₀ + (n + 1)) = ((3 ^ (b + 3) : ℤ) * Yfn (n + 1), (f (N₀ + (n + 1))).2) :=
      Prod.ext (hYfn (n + 1)) rfl
    rw [hf1, hf2] at hst
    exact (step_iff_stepNorm hW_eq hC_eq).mp hst
  have hg_bound : ∀ n, -B ≤ (g n).1 ∧ (g n).1 ≤ B := fun n => by
    have hb := hbound (N₀ + n)
    rw [hYfn n] at hb
    have hp1 : (1 : ℤ) ≤ (3 ^ (b + 3) : ℤ) := by
      have : (0 : ℤ) < 3 ^ (b + 3) := by positivity
      linarith
    constructor
    · nlinarith
    · nlinarith
  have hfin_Icc : Set.Finite (Set.Icc (-B) B) := Set.finite_Icc (-B) B
  have hfin_prod : Set.Finite { s : State | -B ≤ s.1 ∧ s.1 ≤ B } := by
    have : { s : State | -B ≤ s.1 ∧ s.1 ≤ B } = Set.Icc (-B) B ×ˢ (Set.univ : Set Gap) := by
      ext s; simp [Set.Icc]
    rw [this]
    exact hfin_Icc.prod Set.finite_univ
  -- Helper to lift periodicity of (fun n => g (2 + n)) to f
  have lift_per : ∀ (N p : ℕ), 0 < p → (∀ n, N ≤ n → g (2 + (n + p)) = g (2 + n)) →
      ∃ N' p' : ℕ, 0 < p' ∧ ∀ n, N' ≤ n → f (n + p') = f n := by
    intro N p hp hper
    refine ⟨N₀ + 2 + N, p, hp, fun n hn => ?_⟩
    have h1 := hper (n - (N₀ + 2)) (by omega)
    have ha : 2 + (n - (N₀ + 2) + p) = (n + p) - N₀ := by omega
    have hb : 2 + (n - (N₀ + 2)) = n - N₀ := by omega
    rw [ha, hb] at h1
    have hY_eq : Yfn (n + p - N₀) = Yfn (n - N₀) := congrArg Prod.fst h1
    have hG_eq : (f (N₀ + (n + p - N₀))).2 = (f (N₀ + (n - N₀))).2 := by
      simpa [g] using congrArg Prod.snd h1
    have ha' : N₀ + (n + p - N₀) = n + p := by omega
    have hb' : N₀ + (n - N₀) = n := by omega
    rw [ha', hb'] at hG_eq
    apply Prod.ext
    · conv_lhs => rw [← ha']
      conv_rhs => rw [← hb']
      rw [hYfn (n + p - N₀), hYfn (n - N₀), hY_eq]
    · exact hG_eq
  rcases hcase with h3 | h5 | h6
  · -- a = b + 3
    have hW_ndvd : ¬ (3 ∣ W) := by
      have h0 : v3 u - (b + 3) = 0 := by omega
      simpa [W, h0] using hu'_ndvd
    let S_sub := { s : State // -B ≤ s.1 ∧ s.1 ≤ B }
    have hfin : Finite S_sub := hfin_prod.to_subtype
    let R_sub : S_sub → S_sub → Prop := fun s1 s2 => StepNorm W C s1.1 s2.1
    have huniq : ∀ a a' b : S_sub, R_sub a b → R_sub a' b → a = a' := by
      intro a a' b ha ha'
      exact Subtype.ext (stepNorm_reverse_uniqueness_a_eq_b_add_3 hW_ndvd hC_ndvd ha ha')
    let g' : ℕ → S_sub := fun n => ⟨g (2 + n), hg_bound (2 + n)⟩
    have hg' : ∀ n, R_sub (g' n) (g' (n + 1)) := fun n => by
      dsimp [R_sub, g']
      have h1 : 2 + (n + 1) = (2 + n) + 1 := by omega
      rw [h1]
      exact hg_step (2 + n)
    obtain ⟨N, p, hp, hper⟩ := m602_finite_indegree_le_one_cycle R_sub huniq g' hg'
    exact lift_per N p hp (fun n hn => congrArg Subtype.val (hper n hn))
  · -- a = b + 5
    have hW_eq5 : W = 9 * u' := by
      have h2 : v3 u - (b + 3) = 2 := by omega
      dsimp [W]
      rw [h2]
      norm_num
    have hW9 : (9 : ℤ) ∣ W := ⟨u', hW_eq5⟩
    have hinv := inv5_after_two_steps hW9 hC_ndvd g hg_step
    let S_sub := { s : State // (-B ≤ s.1 ∧ s.1 ≤ B) ∧ Inv5 s }
    have hsub : { s : State | (-B ≤ s.1 ∧ s.1 ≤ B) ∧ Inv5 s } ⊆ { s : State | -B ≤ s.1 ∧ s.1 ≤ B } :=
      fun _ h => h.1
    have hfin : Finite S_sub := (hfin_prod.subset hsub).to_subtype
    let R_sub : S_sub → S_sub → Prop := fun s1 s2 => StepNorm W C s1.1 s2.1
    have huniq : ∀ a a' b : S_sub, R_sub a b → R_sub a' b → a = a' := by
      intro a a' b ha ha'
      exact Subtype.ext
        (stepNorm_reverse_uniqueness_a_eq_b_add_5 hW_eq5 hu'_ndvd hC_ndvd a.2.2 a'.2.2 ha ha')
    let g' : ℕ → S_sub := fun n => ⟨g (2 + n), hg_bound (2 + n), hinv (2 + n) (by omega)⟩
    have hg' : ∀ n, R_sub (g' n) (g' (n + 1)) := fun n => by
      dsimp [R_sub, g']
      have h1 : 2 + (n + 1) = (2 + n) + 1 := by omega
      rw [h1]
      exact hg_step (2 + n)
    obtain ⟨N, p, hp, hper⟩ := m602_finite_indegree_le_one_cycle R_sub huniq g' hg'
    exact lift_per N p hp (fun n hn => congrArg Subtype.val (hper n hn))
  · -- a = b + 6
    have hW_eq6 : W = 27 * u' := by
      have h3 : v3 u - (b + 3) = 3 := by omega
      dsimp [W]
      rw [h3]
      norm_num
    have hW27 : (27 : ℤ) ∣ W := ⟨u', hW_eq6⟩
    have hinv := inv6_after_two_steps hW27 hC_ndvd g hg_step
    let S_sub := { s : State // (-B ≤ s.1 ∧ s.1 ≤ B) ∧ Inv6 s }
    have hsub : { s : State | (-B ≤ s.1 ∧ s.1 ≤ B) ∧ Inv6 s } ⊆ { s : State | -B ≤ s.1 ∧ s.1 ≤ B } :=
      fun _ h => h.1
    have hfin : Finite S_sub := (hfin_prod.subset hsub).to_subtype
    let R_sub : S_sub → S_sub → Prop := fun s1 s2 => StepNorm W C s1.1 s2.1
    have huniq : ∀ a a' b : S_sub, R_sub a b → R_sub a' b → a = a' := by
      intro a a' b ha ha'
      exact Subtype.ext
        (stepNorm_reverse_uniqueness_a_eq_b_add_6 hW_eq6 hu'_ndvd hC_ndvd a.2.2 a'.2.2 ha ha')
    let g' : ℕ → S_sub := fun n => ⟨g (2 + n), hg_bound (2 + n), hinv (2 + n) (by omega)⟩
    have hg' : ∀ n, R_sub (g' n) (g' (n + 1)) := fun n => by
      dsimp [R_sub, g']
      have h1 : 2 + (n + 1) = (2 + n) + 1 := by omega
      rw [h1]
      exact hg_step (2 + n)
    obtain ⟨N, p, hp, hper⟩ := m602_finite_indegree_le_one_cycle R_sub huniq g' hg'
    exact lift_per N p hp (fun n hn => congrArg Subtype.val (hper n hn))

end M602HigherNonBranching
