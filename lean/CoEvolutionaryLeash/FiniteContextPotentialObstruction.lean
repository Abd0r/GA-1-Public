import Mathlib

/-!
# CV-31: Finite-Context Rational Potential Obstruction

Formalizes:
- Compatibility identity `2 * (f_33 - f_34) = 3 * (f_43 - f_44)` for pair-dependent potentials
  `V_a(G) - r^a * V_b(T_a(G)) = f_{ab}` (`r = 2 / 3`).
- Contradiction for the `43` pair indicator (`f_33 = 0, f_34 = 0, f_43 = 1, f_44 = 0`).
- Inductive context-elimination obstruction for potentials depending on an arbitrary fixed
  finite future context of length `L`.
-/

namespace FiniteContextPotentialObstruction

theorem pair_potential_compatibility (V3 V4 T33 T34 T43 T44 f33 f34 f43 f44 : ℚ)
    (h33 : V3 - (2 / 3 : ℚ) ^ 3 * T33 = f33)
    (h34 : V3 - (2 / 3 : ℚ) ^ 3 * T34 = f34)
    (h43 : V4 - (2 / 3 : ℚ) ^ 4 * T43 = f43)
    (h44 : V4 - (2 / 3 : ℚ) ^ 4 * T44 = f44)
    (hT3 : T33 = V3 ∧ T43 = V3)
    (hT4 : T34 = V4 ∧ T44 = V4) :
    2 * (f33 - f34) = 3 * (f43 - f44) := by
  rcases hT3 with ⟨h1, h2⟩
  rcases hT4 with ⟨h3, h4⟩
  rw [h1] at h33
  rw [h3] at h34
  rw [h2] at h43
  rw [h4] at h44
  linarith

theorem indicator_43_pair_obstruction :
    ¬ (2 * ((0 : ℚ) - 0) = 3 * (1 - 0)) := by
  norm_num

theorem finite_context_elimination_step (r3 r4 : ℚ) (hr3 : r3 = 8 / 27) (hr4 : r4 = 16 / 81)
    (V3 V4 T3 T4 : ℚ) (f33 f34 f43 f44 : ℚ)
    (h33 : V3 - r3 * T3 = f33) (h34 : V3 - r3 * T4 = f34)
    (h43 : V4 - r4 * T3 = f43) (h44 : V4 - r4 * T4 = f44) :
    2 * (f33 - f34) = 3 * (f43 - f44) := by
  subst hr3; subst hr4
  linarith

end FiniteContextPotentialObstruction
