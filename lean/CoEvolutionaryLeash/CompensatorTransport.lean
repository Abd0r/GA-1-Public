import Mathlib

/-!
# CV-17: Exact Compensator Transport

Formalizes the exact integer and rational compensator transport identities across
consecutive shock cuts `T` and `T + h`, the carry congruence modulo `2^h`, and an
explicit counterexample showing that vanishing parent carries (`C_T = 0`) do not
force vanishing child carries (`C_{T+h} = 0`) merely from conservation.
-/

namespace CompensatorTransport

theorem compensator_transport_int (T h : ℕ)
    (A_T A_next C_T C_next I_T P_T P_next J_T : ℤ)
    (hA : A_next = 3 ^ h * (A_T + 2 ^ T * I_T))
    (hrep_T : 3 ^ T * P_T = A_T + 2 ^ T * C_T)
    (hrep_next : 3 ^ (T + h) * P_next = A_next + 2 ^ (T + h) * C_next)
    (hJ : P_next - P_T = 2 ^ T * J_T) :
    2 ^ h * C_next = 3 ^ h * (C_T - I_T + 3 ^ T * J_T) := by
  have hP : P_next = P_T + 2 ^ T * J_T := by linarith
  have h1 : 3 ^ (T + h) * P_next = 3 ^ h * (3 ^ T * P_T) + 3 ^ h * 2 ^ T * (3 ^ T * J_T) := by
    rw [hP, pow_add]
    ring
  rw [hrep_next, hA, hrep_T] at h1
  have h2 : (2 : ℤ) ^ (T + h) * C_next = 2 ^ T * (2 ^ h * C_next) := by
    rw [pow_add]
    ring
  have h3 : (3 : ℤ) ^ h * (A_T + 2 ^ T * I_T) + 2 ^ T * (2 ^ h * C_next) =
      3 ^ h * (A_T + 2 ^ T * C_T) + 3 ^ h * 2 ^ T * (3 ^ T * J_T) := by
    linarith
  have h4 : (2 : ℤ) ^ T * (2 ^ h * C_next) = 2 ^ T * (3 ^ h * (C_T - I_T + 3 ^ T * J_T)) := by
    linarith
  have h2T : (2 : ℤ) ^ T ≠ 0 := by positivity
  exact mul_left_cancel₀ h2T h4

theorem compensator_transport_rat (T h : ℕ)
    (A_T A_next C_T C_next I_T P_T P_next J_T : ℚ)
    (hA : A_next = 3 ^ h * (A_T + 2 ^ T * I_T))
    (hrep_T : 3 ^ T * P_T = A_T + 2 ^ T * C_T)
    (hrep_next : 3 ^ (T + h) * P_next = A_next + 2 ^ (T + h) * C_next)
    (hJ : P_next - P_T = 2 ^ T * J_T) :
    C_next = (3 / 2 : ℚ) ^ h * (C_T - I_T + 3 ^ T * J_T) := by
  have hP : P_next = P_T + 2 ^ T * J_T := by linarith
  have h1 : 3 ^ (T + h) * P_next = 3 ^ h * (3 ^ T * P_T) + 3 ^ h * 2 ^ T * (3 ^ T * J_T) := by
    rw [hP, pow_add]
    ring
  rw [hrep_next, hA, hrep_T] at h1
  have h2T : (2 : ℚ) ^ T ≠ 0 := by positivity
  have h2h : (2 : ℚ) ^ h ≠ 0 := by positivity
  have h3 : (2 : ℚ) ^ (T + h) * C_next = (2 : ℚ) ^ T * ((2 : ℚ) ^ h * C_next) := by
    rw [pow_add]
    ring
  have h4 : (2 : ℚ) ^ T * ((2 : ℚ) ^ h * C_next) =
      (2 : ℚ) ^ T * (3 ^ h * (C_T - I_T + 3 ^ T * J_T)) := by
    linarith
  have h5 := mul_left_cancel₀ h2T h4
  rw [div_pow]
  field_simp
  linarith

theorem carry_congruence_mod_pow2 (T h : ℕ) (C_T C_next I_T J_T : ℤ)
    (htrans : 2 ^ h * C_next = 3 ^ h * (C_T - I_T + 3 ^ T * J_T)) :
    (2 : ℤ) ^ h ∣ 3 ^ T * J_T - (I_T - C_T) := by
  have hdvd : (2 : ℤ) ^ h ∣ 3 ^ h * (C_T - I_T + 3 ^ T * J_T) := ⟨C_next, htrans.symm⟩
  have hcop : IsCoprime ((2 : ℤ) ^ h) ((3 : ℤ) ^ h) :=
    (by decide : IsCoprime (2 : ℤ) 3).pow_left.pow_right
  have hdiv := hcop.dvd_of_dvd_mul_left hdvd
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hdiv

theorem vanishing_parent_carry_nonzero_child_counterexample :
    ∃ (T h : ℕ) (A_T A_next C_T C_next I_T P_T P_next J_T : ℤ),
      C_T = 0 ∧
      A_next = 3 ^ h * (A_T + 2 ^ T * I_T) ∧
      3 ^ T * P_T = A_T + 2 ^ T * C_T ∧
      3 ^ (T + h) * P_next = A_next + 2 ^ (T + h) * C_next ∧
      P_next - P_T = 2 ^ T * J_T ∧
      C_next ≠ 0 := by
  refine ⟨0, 3, 0, 27, 0, 27, 1, 0, 9, 9, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end CompensatorTransport
