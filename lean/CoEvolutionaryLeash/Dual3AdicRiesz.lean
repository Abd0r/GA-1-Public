import Mathlib.Tactic

/-!
# Dual 3-adic Riesz Interior Good-Depth Lemma (`FA-02`)

Standalone zero-`sorry` Lean 4 formalization of the 3-adic dual of `m101_lemma_b_interior`:
If `w0, w1 ∈ [-1/2, 1/2]` satisfy `3 * w1 = 2 * w0 + (d0 : ℝ)` with `d0 : ℤ`, `d0 ≠ 0`,
then at least one of `w0, w1` has distance `≥ 1 / 5` (hence `≥ 1 / 12`) from every integer `ℤ`.
-/

namespace Dual3AdicRiesz

private lemma dist_to_int_of_half_ge {w : ℝ} (hw : |w| ≤ 1 / 2) {c : ℝ} (hc : c ≤ |w|) :
    ∀ n : ℤ, c ≤ |w - (n : ℝ)| := by
  intro n
  rcases le_or_gt (n : ℝ) (-1) with hn | hn
  · have hw1 : -(1 / 2 : ℝ) ≤ w := (abs_le.mp hw).1
    have hpos : 0 ≤ w - (n : ℝ) := by linarith
    rw [abs_of_nonneg hpos]
    have hc_le : c ≤ 1 / 2 := le_trans hc hw
    linarith
  · rcases le_or_gt (1 : ℝ) (n : ℝ) with hn1 | hn1
    · have hw2 : w ≤ 1 / 2 := (abs_le.mp hw).2
      have hneg : w - (n : ℝ) ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      have hc_le : c ≤ 1 / 2 := le_trans hc hw
      linarith
    · have hn0 : n = 0 := by
        have h1 : (-1 : ℤ) < n := by exact_mod_cast hn
        have h2 : n < (1 : ℤ) := by exact_mod_cast hn1
        omega
      subst hn0
      simpa using hc

/-- 2-step 3-adic interior good-depth lemma (sharp bound `1 / 5`):
If `|w0| ≤ 1/2`, `|w1| ≤ 1/2`, `3 * w1 = 2 * w0 + d0` with `d0 : ℤ`, `d0 ≠ 0`,
then `(∀ n : ℤ, 1 / 5 ≤ |w0 - n|) ∨ (∀ n : ℤ, 1 / 5 ≤ |w1 - n|)`. -/
theorem m101_3_two_step_good_depth {w0 w1 : ℝ} {d0 : ℤ}
    (hw0 : |w0| ≤ 1 / 2) (hw1 : |w1| ≤ 1 / 2)
    (hrec : 3 * w1 = 2 * w0 + (d0 : ℝ)) (hd0 : d0 ≠ 0) :
    (∀ n : ℤ, 1 / 5 ≤ |w0 - (n : ℝ)|) ∨ (∀ n : ℤ, 1 / 5 ≤ |w1 - (n : ℝ)|) := by
  have hd_abs : (1 : ℝ) ≤ |(d0 : ℝ)| := by
    have : (1 : ℤ) ≤ |d0| := Int.one_le_abs hd0
    exact_mod_cast this
  have hd_eq : (d0 : ℝ) = 3 * w1 - 2 * w0 := by linarith
  have htri : |(d0 : ℝ)| ≤ 3 * |w1| + 2 * |w0| := by
    rw [hd_eq]
    calc |3 * w1 - 2 * w0| ≤ |3 * w1| + |2 * w0| := abs_sub _ _
      _ = 3 * |w1| + 2 * |w0| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmax : (1 / 5 : ℝ) ≤ |w0| ∨ (1 / 5 : ℝ) ≤ |w1| := by
    by_contra hlt
    push Not at hlt
    linarith
  rcases hmax with h0 | h1
  · exact Or.inl (dist_to_int_of_half_ge hw0 h0)
  · exact Or.inr (dist_to_int_of_half_ge hw1 h1)

/-- 3-step 3-adic interior good-depth lemma (`m101_3_interior_good_depth`):
If `|3 * w_i| ≤ 3 / 2` for `i ∈ {0, 1, 2}`, `3 * w1 = 2 * w0 + d0`, `3 * w2 = 2 * w1 + d1`,
and `d0 ≠ 0`, then at least one of `w0, w1, w2` has distance `≥ 1 / 12` (in fact `≥ 1 / 5`)
from every integer `ℤ`. -/
theorem m101_3_interior_good_depth {w0 w1 w2 : ℝ} {d0 _d1 : ℤ}
    (hw0 : |3 * w0| ≤ 3 / 2) (hw1 : |3 * w1| ≤ 3 / 2) (_hw2 : |3 * w2| ≤ 3 / 2)
    (hrec0 : 3 * w1 = 2 * w0 + (d0 : ℝ)) (_hrec1 : 3 * w2 = 2 * w1 + (_d1 : ℝ))
    (hd0 : d0 ≠ 0) :
    (∀ n : ℤ, 1 / 12 ≤ |w0 - (n : ℝ)|) ∨
    (∀ n : ℤ, 1 / 12 ≤ |w1 - (n : ℝ)|) ∨
    (∀ n : ℤ, 1 / 12 ≤ |w2 - (n : ℝ)|) := by
  have hw0' : |w0| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hw0
    linarith
  have hw1' : |w1| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hw1
    linarith
  rcases m101_3_two_step_good_depth hw0' hw1' hrec0 hd0 with h0 | h1
  · exact Or.inl (fun n => le_trans (by norm_num) (h0 n))
  · exact Or.inr (Or.inl (fun n => le_trans (by norm_num) (h1 n)))

end Dual3AdicRiesz
