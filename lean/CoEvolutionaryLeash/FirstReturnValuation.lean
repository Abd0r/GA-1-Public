import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Centered First-Return Valuation Theorem & Exclusion of `a = b + 9` (`w = 6`)

Standalone zero-`sorry` Lean 4 formalization of:
1. Exact centered first-return identities for `A_3`, `A_4`, and `FR W C r s y`.
2. Exact integer denominator clearing and `3`-adic valuation theorem `centered_first_return_v3`
   (giving `4 * s + min (3 * r) (w + 2)` when `3 * r ≠ w + 2`, and the resonant divisibility
   lower bound `3 ^ (4 * s + (w + 2)) ∣ num` when `3 * r = w + 2`).
3. Reverse uniqueness (`first_return_w6_reverse_uniqueness`) and eventual periodicity
   (`first_return_w6_eventually_periodic`) for `w = v_3(W) = 6` (`a = b + 9`).
-/

namespace FirstReturnValuation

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

lemma v3_eq_iff_dvd_and_not_dvd {z : ℤ} (hz : z ≠ 0) (k : ℕ) :
    v3 z = k ↔ ((3 ^ k : ℤ) ∣ z ∧ ¬ ((3 ^ (k + 1) : ℤ) ∣ z)) := by
  obtain ⟨z', hz', hnd⟩ := v3_spec hz
  constructor
  · intro hk
    subst hk
    refine ⟨⟨z', hz'⟩, ?_⟩
    intro ⟨m, hm⟩
    conv_lhs at hm => rw [hz']
    rw [pow_succ] at hm
    have hpow : (3 ^ v3 z : ℤ) ≠ 0 := by positivity
    have heq : (3 ^ v3 z : ℤ) * z' = (3 ^ v3 z : ℤ) * (3 * m) := by linarith
    have hcancel := mul_left_cancel₀ hpow heq
    exact hnd ⟨m, hcancel⟩
  · rintro ⟨⟨a, ha⟩, hnd1⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hk1 : v3 z + 1 ≤ k := hlt
      have hdvd1 : (3 ^ (v3 z + 1) : ℤ) ∣ z :=
        dvd_trans (pow_dvd_pow 3 hk1) ⟨a, ha⟩
      rcases hdvd1 with ⟨m, hm⟩
      conv_lhs at hm => rw [hz']
      rw [pow_succ] at hm
      have hpow : (3 ^ v3 z : ℤ) ≠ 0 := by positivity
      have heq : (3 ^ v3 z : ℤ) * z' = (3 ^ v3 z : ℤ) * (3 * m) := by linarith
      exact hnd ⟨m, mul_left_cancel₀ hpow heq⟩
    · have hk1 : k + 1 ≤ v3 z := hlt
      exact hnd1 (dvd_trans (pow_dvd_pow 3 hk1) ⟨z', hz'⟩)

private lemma three_pow_dvd_eq_mul {k m : ℕ} {x y : ℤ}
    (hx : (3 ^ k : ℤ) ∣ x) (hnx : ¬ ((3 ^ (k + 1) : ℤ) ∣ x))
    (hy : (3 ^ m : ℤ) ∣ y) (hny : ¬ ((3 ^ (m + 1) : ℤ) ∣ y))
    {c d : ℤ} (hc : ¬ (3 ∣ c)) (hd : ¬ (3 ∣ d))
    (heq : x * c = y * d) : k = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hm : k + 1 ≤ m := hlt
    have hdvd : (3 ^ (k + 1) : ℤ) ∣ x * c := by
      rw [heq]
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 hm) hy) d
    have hcop : IsCoprime ((3 ^ (k + 1) : ℤ)) c := by
      have h3c : IsCoprime (3 : ℤ) c := by
        have hp : Prime (3 : ℤ) := Int.prime_three
        exact hp.coprime_iff_not_dvd.mpr hc
      exact h3c.pow_left
    exact hnx (hcop.dvd_of_dvd_mul_right hdvd)
  · have hk : m + 1 ≤ k := hlt
    have hdvd : (3 ^ (m + 1) : ℤ) ∣ y * d := by
      rw [← heq]
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 3 hk) hx) c
    have hcop : IsCoprime ((3 ^ (m + 1) : ℤ)) d := by
      have h3d : IsCoprime (3 : ℤ) d := by
        have hp : Prime (3 : ℤ) := Int.prime_three
        exact hp.coprime_iff_not_dvd.mpr hd
      exact h3d.pow_left
    exact hny (hcop.dvd_of_dvd_mul_right hdvd)

/-! ## 1. Centered First-Return Identities & 3-adic Valuation -/

/-- Fixed point of `A3 W` over `ℚ`. -/
def f3 (W : ℤ) : ℚ := (9 * (W : ℚ)) / 19

/-- Fixed point of `A4 W` over `ℚ`. -/
def f4 (W : ℤ) : ℚ := (27 * (W : ℚ)) / 65

/-- Affine `h = 3` step over `ℚ`. -/
def A3 (W : ℤ) (y : ℚ) : ℚ := (27 * y - 9 * (W : ℚ)) / 8

/-- Affine `h = 4` step over `ℚ`. -/
def A4 (W : ℤ) (y : ℚ) : ℚ := (81 * y - 27 * (W : ℚ)) / 16

/-- First-return map `FR W C r s y = A4^s (A3^r y) - C / 16`. -/
def FR (W C : ℤ) (r s : ℕ) (y : ℚ) : ℚ :=
  Nat.iterate (A4 W) s (Nat.iterate (A3 W) r y) - (C : ℚ) / 16

theorem A3_iter_centered (W : ℤ) (r : ℕ) (y : ℚ) :
    Nat.iterate (A3 W) r y - f3 W = (27 / 8 : ℚ) ^ r * (y - f3 W) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hstep : A3 W (Nat.iterate (A3 W) r y) - f3 W =
        (27 / 8 : ℚ) * (Nat.iterate (A3 W) r y - f3 W) := by
      dsimp [A3, f3]
      ring
    rw [hstep, ih, pow_succ']
    ring

theorem A4_iter_centered (W : ℤ) (s : ℕ) (z : ℚ) :
    Nat.iterate (A4 W) s z - f4 W = (81 / 16 : ℚ) ^ s * (z - f4 W) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    have hstep : A4 W (Nat.iterate (A4 W) s z) - f4 W =
        (81 / 16 : ℚ) * (Nat.iterate (A4 W) s z - f4 W) := by
      dsimp [A4, f4]
      ring
    rw [hstep, ih, pow_succ']
    ring

theorem centered_first_return_identity (W C : ℤ) (r s : ℕ) (y : ℚ) :
    FR W C r s y + (C : ℚ) / 16 - f4 W =
      (81 / 16 : ℚ) ^ s * ((27 / 8 : ℚ) ^ r * (y - f3 W) + (72 * (W : ℚ)) / 1235) := by
  have h1 : FR W C r s y + (C : ℚ) / 16 - f4 W =
      Nat.iterate (A4 W) s (Nat.iterate (A3 W) r y) - f4 W := by
    dsimp [FR]
    ring
  rw [h1, A4_iter_centered]
  have h2 : Nat.iterate (A3 W) r y - f4 W =
      (Nat.iterate (A3 W) r y - f3 W) + (f3 W - f4 W) := by ring
  rw [h2, A3_iter_centered]
  have hdiff : f3 W - f4 W = (72 * (W : ℚ)) / 1235 := by
    dsimp [f3, f4]
    ring
  rw [hdiff]

/-- Exact cleared-denominator integer numerator of `FR W C r s (Y : ℚ) + C/16 - f4 W`. -/
def centeredNum (W : ℤ) (r s : ℕ) (Y : ℤ) : ℤ :=
  (3 ^ (4 * s) : ℤ) * ((3 ^ (3 * r) : ℤ) * (1235 * Y - 585 * W) + (8 ^ r : ℤ) * 72 * W)

/-- Exact rational identity with denominator `16^s * 8^r * 1235`. -/
theorem centered_first_return_rat_eq (W C : ℤ) (r s : ℕ) (Y : ℤ) :
    FR W C r s (Y : ℚ) + (C : ℚ) / 16 - f4 W =
      (centeredNum W r s Y : ℚ) / ((16 ^ s * 8 ^ r * 1235 : ℤ) : ℚ) := by
  rw [centered_first_return_identity]
  dsimp [centeredNum, f3]
  push_cast
  have h81 : (81 : ℚ) ^ s = (3 : ℚ) ^ (4 * s) := by
    rw [show (81 : ℚ) = 3 ^ 4 by norm_num, ← pow_mul]
  have h27 : (27 : ℚ) ^ r = (3 : ℚ) ^ (3 * r) := by
    rw [show (27 : ℚ) = 3 ^ 3 by norm_num, ← pow_mul]
  rw [div_pow, div_pow, h81, h27]
  field_simp
  ring

/-- `3`-adic divisibility and exact valuation of `centeredNum W r s Y`:
1. Unconditionally for `1 ≤ r`, `3 ^ (4*s + min (3*r) (v3 W + 2)) ∣ centeredNum W r s Y`.
2. When `¬ 3 ∣ Y`, `1 ≤ r`, `W ≠ 0`, and `3 * r ≠ v3 W + 2`,
   `v3 (centeredNum W r s Y) = 4 * s + min (3 * r) (v3 W + 2)`.
3. In particular, when `3 * r = v3 W + 2`, `3 ^ (4 * s + (v3 W + 2)) ∣ centeredNum W r s Y`. -/
theorem centered_first_return_v3 {W : ℤ} (hW : W ≠ 0) {r s : ℕ} (_hr : 1 ≤ r) {Y : ℤ} :
    ((3 ^ (4 * s + min (3 * r) (v3 W + 2)) : ℤ) ∣ centeredNum W r s Y) ∧
    (¬ (3 ∣ Y) → 3 * r ≠ v3 W + 2 →
      v3 (centeredNum W r s Y) = 4 * s + min (3 * r) (v3 W + 2)) := by
  obtain ⟨W', hW_eq, hW'_ndvd⟩ := v3_spec hW
  set w := v3 W
  have hdvd1 : (3 ^ (3 * r) : ℤ) ∣ (3 ^ (3 * r) : ℤ) * (1235 * Y - 585 * W) :=
    dvd_mul_right _ _
  have hdvd2 : (3 ^ (w + 2) : ℤ) ∣ (8 ^ r : ℤ) * 72 * W := by
    refine ⟨(8 ^ r : ℤ) * 8 * W', ?_⟩
    rw [hW_eq, show w + 2 = 2 + w by omega, pow_add]
    norm_num
    ring
  have hdvd_sum : (3 ^ min (3 * r) (w + 2) : ℤ) ∣
      ((3 ^ (3 * r) : ℤ) * (1235 * Y - 585 * W) + (8 ^ r : ℤ) * 72 * W) :=
    dvd_add
      (dvd_trans (pow_dvd_pow 3 (min_le_left _ _)) hdvd1)
      (dvd_trans (pow_dvd_pow 3 (min_le_right _ _)) hdvd2)
  have hdvd_full : (3 ^ (4 * s + min (3 * r) (w + 2)) : ℤ) ∣ centeredNum W r s Y := by
    rw [pow_add]
    exact mul_dvd_mul_left _ hdvd_sum
  refine ⟨hdvd_full, ?_⟩
  intro hY hne
  have hnd1 : ¬ (3 ∣ (1235 * Y - 585 * W)) := by
    intro ⟨k, hk⟩
    apply hY
    refine ⟨412 * Y - 195 * W - k, ?_⟩
    linarith
  have hnd2 : ¬ (3 ∣ (8 ^ r : ℤ) * 8 * W') := by
    have hp : Prime (3 : ℤ) := Int.prime_three
    have h38 : ¬ (3 ∣ (8 : ℤ)) := by decide
    have h38r : ¬ (3 ∣ (8 ^ r : ℤ)) := fun h => h38 (hp.dvd_of_dvd_pow h)
    intro h
    rcases hp.dvd_or_dvd h with h1 | hW'
    · rcases hp.dvd_or_dvd h1 with hr8 | h8
      · exact h38r hr8
      · exact h38 h8
    · exact hW'_ndvd hW'
  have hnd_sum : ¬ ((3 ^ (min (3 * r) (w + 2) + 1) : ℤ) ∣
      ((3 ^ (3 * r) : ℤ) * (1235 * Y - 585 * W) + (8 ^ r : ℤ) * 72 * W)) := by
    intro hdiv
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmin : min (3 * r) (w + 2) = 3 * r := min_eq_left hlt.le
      rw [hmin] at hdiv
      have hd2 : (3 ^ (3 * r + 1) : ℤ) ∣ (8 ^ r : ℤ) * 72 * W :=
        dvd_trans (pow_dvd_pow 3 hlt) hdvd2
      have hd1 : (3 ^ (3 * r + 1) : ℤ) ∣ (3 ^ (3 * r) : ℤ) * (1235 * Y - 585 * W) := by
        have := dvd_sub hdiv hd2
        simpa using this
      rcases hd1 with ⟨m, hm⟩
      rw [pow_succ] at hm
      have hpow : (3 ^ (3 * r) : ℤ) ≠ 0 := by positivity
      have heq : (3 ^ (3 * r) : ℤ) * (1235 * Y - 585 * W) = (3 ^ (3 * r) : ℤ) * (3 * m) := by
        linarith
      exact hnd1 ⟨m, mul_left_cancel₀ hpow heq⟩
    · have hmin : min (3 * r) (w + 2) = w + 2 := min_eq_right hlt.le
      rw [hmin] at hdiv
      have hd1 : (3 ^ (w + 2 + 1) : ℤ) ∣ (3 ^ (3 * r) : ℤ) * (1235 * Y - 585 * W) :=
        dvd_trans (pow_dvd_pow 3 hlt) hdvd1
      have hd2 : (3 ^ (w + 2 + 1) : ℤ) ∣ (8 ^ r : ℤ) * 72 * W := by
        have := dvd_sub hdiv hd1
        simpa using this
      rcases hd2 with ⟨m, hm⟩
      have h2_eq : (8 ^ r : ℤ) * 72 * W = (3 ^ (w + 2) : ℤ) * ((8 ^ r : ℤ) * 8 * W') := by
        rw [hW_eq, show w + 2 = 2 + w by omega, pow_add]; norm_num; ring
      conv_lhs at hm => rw [h2_eq]
      conv_rhs at hm => rw [pow_succ]
      have hpow : (3 ^ (w + 2) : ℤ) ≠ 0 := by positivity
      have heq : (3 ^ (w + 2) : ℤ) * ((8 ^ r : ℤ) * 8 * W') = (3 ^ (w + 2) : ℤ) * (3 * m) := by
        linarith
      exact hnd2 ⟨m, mul_left_cancel₀ hpow heq⟩
  have hnd_full : ¬ ((3 ^ (4 * s + min (3 * r) (w + 2) + 1) : ℤ) ∣ centeredNum W r s Y) := by
    intro ⟨m, hm⟩
    apply hnd_sum
    refine ⟨m, ?_⟩
    dsimp [centeredNum] at hm
    rw [show 4 * s + min (3 * r) (w + 2) + 1 = 4 * s + (min (3 * r) (w + 2) + 1) by omega,
      pow_add] at hm
    conv_rhs at hm => rw [mul_assoc]
    have hpow : (3 ^ (4 * s) : ℤ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpow hm
  have hnz : centeredNum W r s Y ≠ 0 := by
    intro h0
    apply hnd_full
    rw [h0]
    exact dvd_zero _
  exact (v3_eq_iff_dvd_and_not_dvd hnz (4 * s + min (3 * r) (w + 2))).mpr ⟨hdvd_full, hnd_full⟩

/-! ## 2. Exclusion of `a = b + 9` (`w = v3 W = 6`) -/

private lemma min_3r_8_mod4 {r r' s s' : ℕ} (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (heq : 4 * s + min (3 * r) 8 = 4 * s' + min (3 * r') 8) :
    s = s' ∧ min (3 * r) 8 = min (3 * r') 8 := by
  have hmin_eq : min (3 * r) 8 = min (3 * r') 8 := by omega
  exact ⟨by omega, hmin_eq⟩

private lemma not_dvd_three_den (s r : ℕ) : ¬ (3 ∣ (16 ^ s * 8 ^ r * 1235 : ℤ)) := by
  have hp : Prime (3 : ℤ) := Int.prime_three
  have h16 : ¬ (3 ∣ (16 : ℤ)) := by decide
  have h8 : ¬ (3 ∣ (8 : ℤ)) := by decide
  have h1235 : ¬ (3 ∣ (1235 : ℤ)) := by decide
  intro h
  rcases hp.dvd_or_dvd h with h1 | h1235'
  · rcases hp.dvd_or_dvd h1 with hs | hr
    · exact h16 (hp.dvd_of_dvd_pow hs)
    · exact h8 (hp.dvd_of_dvd_pow hr)
  · exact h1235 h1235'

/-- 2. Reverse uniqueness for `w = v3 W = 6` (`a = b + 9`):
`FR W C r s Y = FR W C r' s' Y'` with `¬ 3 ∣ Y`, `¬ 3 ∣ Y'`, `r, r', s, s' ≥ 1`
forces `Y = Y'`, `r = r'`, and `s = s'`. -/
theorem first_return_w6_reverse_uniqueness {W C : ℤ} (hW : W ≠ 0) (hw6 : v3 W = 6)
    {Y Y' : ℤ} (hY : ¬ (3 ∣ Y)) (hY' : ¬ (3 ∣ Y'))
    {r r' s s' : ℕ} (hr : 1 ≤ r) (hr' : 1 ≤ r') (hs : 1 ≤ s) (hs' : 1 ≤ s')
    (hFR : FR W C r s (Y : ℚ) = FR W C r' s' (Y' : ℚ)) :
    Y = Y' ∧ r = r' ∧ s = s' := by
  have hne1 : 3 * r ≠ v3 W + 2 := by rw [hw6]; omega
  have hne2 : 3 * r' ≠ v3 W + 2 := by rw [hw6]; omega
  have hv1 := (centered_first_return_v3 (s := s) hW hr).2 hY hne1
  have hv2 := (centered_first_return_v3 (s := s') hW hr').2 hY' hne2
  rw [hw6] at hv1 hv2
  -- Cross-multiply centered_first_return_rat_eq
  have hrat : (centeredNum W r s Y : ℚ) / ((16 ^ s * 8 ^ r * 1235 : ℤ) : ℚ) =
      (centeredNum W r' s' Y' : ℚ) / ((16 ^ s' * 8 ^ r' * 1235 : ℤ) : ℚ) := by
    rw [← centered_first_return_rat_eq W C r s Y, ← centered_first_return_rat_eq W C r' s' Y', hFR]
  have hd1_ne : ((16 ^ s * 8 ^ r * 1235 : ℤ) : ℚ) ≠ 0 := by positivity
  have hd2_ne : ((16 ^ s' * 8 ^ r' * 1235 : ℤ) : ℚ) ≠ 0 := by positivity
  have hint_eq : centeredNum W r s Y * (16 ^ s' * 8 ^ r' * 1235) =
      centeredNum W r' s' Y' * (16 ^ s * 8 ^ r * 1235) := by
    have hq : (centeredNum W r s Y : ℚ) * ((16 ^ s' * 8 ^ r' * 1235 : ℤ) : ℚ) =
        (centeredNum W r' s' Y' : ℚ) * ((16 ^ s * 8 ^ r * 1235 : ℤ) : ℚ) := by
      field_simp at hrat
      linarith
    exact_mod_cast hq
  have hnz1' : centeredNum W r s Y ≠ 0 := by
    intro h0
    have hv0 : v3 (centeredNum W r s Y) = 0 := by simp [h0, v3, v3Nat]
    omega
  have hnz2' : centeredNum W r' s' Y' ≠ 0 := by
    intro h0
    have hv0 : v3 (centeredNum W r' s' Y') = 0 := by simp [h0, v3, v3Nat]
    omega
  have hdvd1 := (v3_eq_iff_dvd_and_not_dvd hnz1' _).mp hv1
  have hdvd2 := (v3_eq_iff_dvd_and_not_dvd hnz2' _).mp hv2
  have hval_eq : 4 * s + min (3 * r) 8 = 4 * s' + min (3 * r') 8 :=
    three_pow_dvd_eq_mul hdvd1.1 hdvd1.2 hdvd2.1 hdvd2.2
      (not_dvd_three_den s' r') (not_dvd_three_den s r) hint_eq
  obtain ⟨hs_eq, _⟩ := min_3r_8_mod4 hr hr' hval_eq
  subst hs_eq
  -- Cancel A4^s
  have hA4_eq : Nat.iterate (A4 W) s (Nat.iterate (A3 W) r (Y : ℚ)) =
      Nat.iterate (A4 W) s (Nat.iterate (A3 W) r' (Y' : ℚ)) := by
    have h := hFR
    dsimp [FR] at h
    linarith
  have hA3_eq : Nat.iterate (A3 W) r (Y : ℚ) = Nat.iterate (A3 W) r' (Y' : ℚ) := by
    have hc1 := A4_iter_centered W s (Nat.iterate (A3 W) r (Y : ℚ))
    have hc2 := A4_iter_centered W s (Nat.iterate (A3 W) r' (Y' : ℚ))
    have hpow : (81 / 16 : ℚ) ^ s ≠ 0 := by positivity
    have hmul : (81 / 16 : ℚ) ^ s * (Nat.iterate (A3 W) r (Y : ℚ) - f4 W) =
        (81 / 16 : ℚ) ^ s * (Nat.iterate (A3 W) r' (Y' : ℚ) - f4 W) := by
      rw [← hc1, ← hc2, hA4_eq]
    have hsub := mul_left_cancel₀ hpow hmul
    linarith
  -- Use A3_iter_centered and compare 3-adic valuation to get r = r'
  have hA3_cent : (27 / 8 : ℚ) ^ r * ((Y : ℚ) - f3 W) =
      (27 / 8 : ℚ) ^ r' * ((Y' : ℚ) - f3 W) := by
    rw [← A3_iter_centered, ← A3_iter_centered, hA3_eq]
  have hA3_int : (3 ^ (3 * r) : ℤ) * (19 * Y - 9 * W) * (8 ^ r' : ℤ) =
      (3 ^ (3 * r') : ℤ) * (19 * Y' - 9 * W) * (8 ^ r : ℤ) := by
    have hq : ((3 ^ (3 * r) : ℤ) * (19 * Y - 9 * W) * (8 ^ r' : ℤ) : ℚ) =
        ((3 ^ (3 * r') : ℤ) * (19 * Y' - 9 * W) * (8 ^ r : ℤ) : ℚ) := by
      dsimp [f3] at hA3_cent
      push_cast
      have h27r : (27 : ℚ) ^ r = (3 : ℚ) ^ (3 * r) := by
        rw [show (27 : ℚ) = 3 ^ 3 by norm_num, ← pow_mul]
      have h27r' : (27 : ℚ) ^ r' = (3 : ℚ) ^ (3 * r') := by
        rw [show (27 : ℚ) = 3 ^ 3 by norm_num, ← pow_mul]
      rw [div_pow, div_pow, h27r, h27r'] at hA3_cent
      field_simp at hA3_cent
      linarith
    exact_mod_cast hq
  have hnd_Y : ¬ (3 ∣ (19 * Y - 9 * W)) := by
    intro ⟨k, hk⟩
    apply hY
    refine ⟨k - 6 * Y + 3 * W, ?_⟩
    linarith
  have hnd_Y' : ¬ (3 ∣ (19 * Y' - 9 * W)) := by
    intro ⟨k, hk⟩
    apply hY'
    refine ⟨k - 6 * Y' + 3 * W, ?_⟩
    linarith
  have hnd_8r : ¬ (3 ∣ (8 ^ r : ℤ)) := fun h =>
    (by decide : ¬ (3 ∣ (8 : ℤ))) (Int.prime_three.dvd_of_dvd_pow h)
  have hnd_8r' : ¬ (3 ∣ (8 ^ r' : ℤ)) := fun h =>
    (by decide : ¬ (3 ∣ (8 : ℤ))) (Int.prime_three.dvd_of_dvd_pow h)
  have hnd_p1 : ¬ ((3 ^ (3 * r + 1) : ℤ) ∣ (3 ^ (3 * r) : ℤ) * (19 * Y - 9 * W)) := by
    intro ⟨m, hm⟩
    rw [pow_succ] at hm
    have hpow : (3 ^ (3 * r) : ℤ) ≠ 0 := by positivity
    have heq : (3 ^ (3 * r) : ℤ) * (19 * Y - 9 * W) = (3 ^ (3 * r) : ℤ) * (3 * m) := by linarith
    exact hnd_Y ⟨m, mul_left_cancel₀ hpow heq⟩
  have hnd_p2 : ¬ ((3 ^ (3 * r' + 1) : ℤ) ∣ (3 ^ (3 * r') : ℤ) * (19 * Y' - 9 * W)) := by
    intro ⟨m, hm⟩
    rw [pow_succ] at hm
    have hpow : (3 ^ (3 * r') : ℤ) ≠ 0 := by positivity
    have heq : (3 ^ (3 * r') : ℤ) * (19 * Y' - 9 * W) = (3 ^ (3 * r') : ℤ) * (3 * m) := by linarith
    exact hnd_Y' ⟨m, mul_left_cancel₀ hpow heq⟩
  have hr3 : 3 * r = 3 * r' :=
    three_pow_dvd_eq_mul (dvd_mul_right _ _) hnd_p1 (dvd_mul_right _ _) hnd_p2
      hnd_8r' hnd_8r hA3_int
  have hr_eq : r = r' := by omega
  subst hr_eq
  have hY_rat : (Y : ℚ) = (Y' : ℚ) := by
    have hpow : (27 / 8 : ℚ) ^ r ≠ 0 := by positivity
    have hsub := mul_left_cancel₀ hpow hA3_cent
    linarith
  exact ⟨by exact_mod_cast hY_rat, rfl, rfl⟩

/-! ## 3. Finite Graph Cycle Collapse and `w = 6` Eventual Periodicity -/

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

/-- Eventual periodicity of any bounded infinite first-return chain of unit states
when `w = v3 W = 6` (`a = b + 9`). -/
theorem first_return_w6_eventually_periodic {W C B : ℤ}
    (hW : W ≠ 0) (hw6 : v3 W = 6)
    (g : ℕ → ℤ)
    (hunit : ∀ n, ¬ (3 ∣ g n))
    (hbound : ∀ n, -B ≤ g n ∧ g n ≤ B)
    (hstep : ∀ n, ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ (g (n + 1) : ℚ) = FR W C r s (g n : ℚ)) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → g (n + p) = g n := by
  let S_sub := { y : ℤ // (-B ≤ y ∧ y ≤ B) ∧ ¬ (3 ∣ y) }
  have hfin_Icc : Set.Finite (Set.Icc (-B) B) := Set.finite_Icc (-B) B
  have hsub : { y : ℤ | (-B ≤ y ∧ y ≤ B) ∧ ¬ (3 ∣ y) } ⊆ Set.Icc (-B) B := fun _ h => h.1
  have hfin : Finite S_sub := (hfin_Icc.subset hsub).to_subtype
  let R_sub : S_sub → S_sub → Prop := fun y1 y2 =>
    ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ (y2.1 : ℚ) = FR W C r s (y1.1 : ℚ)
  have huniq : ∀ a a' b : S_sub, R_sub a b → R_sub a' b → a = a' := by
    rintro a a' b ⟨r, s, hr, hs, ha⟩ ⟨r', s', hr', hs', ha'⟩
    apply Subtype.ext
    have hFR : FR W C r s (a.1 : ℚ) = FR W C r' s' (a'.1 : ℚ) := by linarith
    exact (first_return_w6_reverse_uniqueness hW hw6 a.2.2 a'.2.2 hr hr' hs hs' hFR).1
  let f : ℕ → S_sub := fun n => ⟨g n, hbound n, hunit n⟩
  have hf : ∀ n, R_sub (f n) (f (n + 1)) := fun n => hstep n
  obtain ⟨N, p, hp, hper⟩ := m602_finite_indegree_le_one_cycle R_sub huniq f hf
  exact ⟨N, p, hp, fun n hn => congrArg Subtype.val (hper n hn)⟩

end FirstReturnValuation
