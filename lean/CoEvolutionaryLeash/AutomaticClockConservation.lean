import Mathlib

/-!
# CV-35: Intrinsic Arithmetic Height & Automatic Conservation

Formalizes:
- Row-defect bound `B_d + 2 * B_{d+1} = (282 / 121) * B_{d+1} < Q_{d+1}` under `B_{d+1} ≤ Q_{d+1} / 9`,
  forcing any `Q_{d+1}`-divisible integer row defect to vanish.
- Weighted-column defect bound `5 * B_{d+1} + (81 / 8) * B_d = (1010 / 121) * B_{d+1} < Q_{d+1}`
  under `B_{d+1} ≤ Q_{d+1} / 9`, forcing any `Q_{d+1}`-divisible integer column defect to vanish.
- Explicit counterexample (`Q_{d+1} = 16`, `c = 8`) showing automatic conservation does not
  automatically imply `3 ∣ c_w`.
-/

namespace AutomaticClockConservation

theorem row_defect_vanishes (Q_next : ℤ) (B_d B_next : ℝ) (defect : ℤ)
    (hQ : 0 < Q_next)
    (hB : B_d = (40 / 121 : ℝ) * B_next)
    (h_budget : B_next ≤ (Q_next : ℝ) / 9)
    (h_abs : |(defect : ℝ)| ≤ B_d + 2 * B_next)
    (h_dvd : Q_next ∣ defect) :
    defect = 0 := by
  have h_bound : |(defect : ℝ)| < (Q_next : ℝ) := by
    have hQ_pos : (0 : ℝ) < (Q_next : ℝ) := by exact_mod_cast hQ
    calc |(defect : ℝ)|
        ≤ B_d + 2 * B_next := h_abs
      _ = (282 / 121 : ℝ) * B_next := by rw [hB]; ring
      _ ≤ (282 / 121 : ℝ) * ((Q_next : ℝ) / 9) := by linarith
      _ < (Q_next : ℝ) := by linarith
  rcases h_dvd with ⟨k, rfl⟩
  by_cases hk : k = 0
  · simp [hk]
  · exfalso
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast this
    have hQ_pos : (0 : ℝ) < (Q_next : ℝ) := by exact_mod_cast hQ
    have hmul : (Q_next : ℝ) ≤ |(Q_next : ℝ) * (k : ℝ)| := by
      rw [abs_mul, abs_of_pos hQ_pos]
      nlinarith
    push_cast at h_bound
    linarith

theorem weighted_col_defect_vanishes (Q_next : ℤ) (B_d B_next : ℝ) (defect : ℤ)
    (hQ : 0 < Q_next)
    (hB : B_d = (40 / 121 : ℝ) * B_next)
    (h_budget : B_next ≤ (Q_next : ℝ) / 9)
    (h_abs : |(defect : ℝ)| ≤ 5 * B_next + (81 / 8 : ℝ) * B_d)
    (h_dvd : Q_next ∣ defect) :
    defect = 0 := by
  have h_bound : |(defect : ℝ)| < (Q_next : ℝ) := by
    have hQ_pos : (0 : ℝ) < (Q_next : ℝ) := by exact_mod_cast hQ
    calc |(defect : ℝ)|
        ≤ 5 * B_next + (81 / 8 : ℝ) * B_d := h_abs
      _ = (1010 / 121 : ℝ) * B_next := by rw [hB]; ring
      _ ≤ (1010 / 121 : ℝ) * ((Q_next : ℝ) / 9) := by linarith
      _ < (Q_next : ℝ) := by linarith
  rcases h_dvd with ⟨k, rfl⟩
  by_cases hk : k = 0
  · simp [hk]
  · exfalso
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast this
    have hQ_pos : (0 : ℝ) < (Q_next : ℝ) := by exact_mod_cast hQ
    have hmul : (Q_next : ℝ) ≤ |(Q_next : ℝ) * (k : ℝ)| := by
      rw [abs_mul, abs_of_pos hQ_pos]
      nlinarith
    push_cast at h_bound
    linarith

theorem automatic_conservation_not_div3_counterexample :
    ∃ Q c : ℤ, 0 < Q ∧ -Q ≤ 2 * c ∧ 2 * c ≤ Q ∧ ¬ (3 : ℤ) ∣ c := by
  refine ⟨16, 8, by norm_num, by norm_num, by norm_num, by decide⟩

end AutomaticClockConservation
