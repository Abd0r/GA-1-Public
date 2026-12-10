import Mathlib

/-!
# Dual-Core Switch Engine (`65 Z_n - 19 Y_n = 72`)

Formalizes the symmetric dual-fixed-point run-compression architecture for Benchmark B:
- `dual_fixed_point_identity`: `65 * (19 * G + 9) - 19 * (65 * G + 27) = 72`.
- `gap3_Z_exact_scaling`: `8 * Z' = 27 * Z` on `h = 3`.
- `gap4_Y_exact_scaling`: `16 * Y' = 81 * Y` on `h = 4`.
- `dual_switch_3_to_4` & `dual_switch_4_to_3`: symmetric switch equations
  `65 * U - 19 * 2^(4*ell) * V = 9` and `65 * 2^(3*k_next) * U_next - 19 * 3^(4*ell) * V = 9`.
- `dual_two_run_core_elimination`: exact cancellation of `65` yielding the generalized
  Law 69 two-run equation
  `2^(3*k_next + 4*ell) * U_next + 9 * ∑ i < ell, 81^i * 16^(ell - 1 - i) = 3^(4*ell) * U`.
-/

namespace DualCoreSwitchEngine

theorem dual_fixed_point_identity (G : ℤ) :
    65 * (19 * G + 9) - 19 * (65 * G + 27) = 72 := by
  ring

theorem gap3_Z_exact_scaling (G G_next : ℤ) (h3 : 8 * G_next = 27 * G + 9) :
    8 * (19 * G_next + 9) = 27 * (19 * G + 9) := by
  linarith

theorem gap4_Y_exact_scaling (G G_next : ℤ) (h4 : 16 * G_next = 81 * G + 27) :
    16 * (65 * G_next + 27) = 81 * (65 * G + 27) := by
  linarith

theorem dual_switch_3_to_4 (G U V : ℤ) (ell : ℕ)
    (hZ : 19 * G + 9 = 8 * U)
    (hY : 65 * G + 27 = 2 ^ (4 * ell + 3) * V) :
    65 * U - 19 * 2 ^ (4 * ell) * V = 9 := by
  have h1 : 65 * (19 * G + 9) - 19 * (65 * G + 27) = 72 := dual_fixed_point_identity G
  have hpow : (2 : ℤ) ^ (4 * ell + 3) = 8 * 2 ^ (4 * ell) := by
    rw [pow_add]; norm_num; ring
  rw [hZ, hY, hpow] at h1
  linarith

theorem dual_switch_4_to_3 (G' U_next V : ℤ) (k_next ell : ℕ)
    (hZ' : 19 * G' + 9 = 2 ^ (3 * k_next + 3) * U_next)
    (hY' : 65 * G' + 27 = 8 * 3 ^ (4 * ell) * V) :
    65 * 2 ^ (3 * k_next) * U_next - 19 * 3 ^ (4 * ell) * V = 9 := by
  have h1 : 65 * (19 * G' + 9) - 19 * (65 * G' + 27) = 72 := dual_fixed_point_identity G'
  have hpow : (2 : ℤ) ^ (3 * k_next + 3) = 8 * 2 ^ (3 * k_next) := by
    rw [pow_add]; norm_num; ring
  rw [hZ', hY', hpow] at h1
  linarith

theorem pow81_sub_pow16_factor (ell : ℕ) :
    (3 : ℤ) ^ (4 * ell) - (2 : ℤ) ^ (4 * ell) =
      65 * ∑ i ∈ Finset.range ell, (81 : ℤ) ^ i * (16 : ℤ) ^ (ell - 1 - i) := by
  have h81 : (3 : ℤ) ^ (4 * ell) = (81 : ℤ) ^ ell := by
    rw [pow_mul]; norm_num
  have h16 : (2 : ℤ) ^ (4 * ell) = (16 : ℤ) ^ ell := by
    rw [pow_mul]; norm_num
  rw [h81, h16]
  have hgeom := geom_sum₂_mul (81 : ℤ) (16 : ℤ) ell
  have h65 : (81 : ℤ) - 16 = 65 := by norm_num
  rw [h65] at hgeom
  linarith

theorem dual_two_run_core_elimination (U U_next V : ℤ) (k_next ell : ℕ)
    (hsw1 : 65 * U - 19 * 2 ^ (4 * ell) * V = 9)
    (hsw2 : 65 * 2 ^ (3 * k_next) * U_next - 19 * 3 ^ (4 * ell) * V = 9) :
    2 ^ (3 * k_next + 4 * ell) * U_next +
      9 * ∑ i ∈ Finset.range ell, (81 : ℤ) ^ i * (16 : ℤ) ^ (ell - 1 - i) =
      3 ^ (4 * ell) * U := by
  have h1 : 65 * (2 ^ (3 * k_next + 4 * ell) * U_next - 3 ^ (4 * ell) * U) =
      9 * (2 ^ (4 * ell) - 3 ^ (4 * ell)) := by
    have hpow : (2 : ℤ) ^ (3 * k_next + 4 * ell) = 2 ^ (3 * k_next) * 2 ^ (4 * ell) := pow_add _ _ _
    have hA : 19 * 2 ^ (4 * ell) * 3 ^ (4 * ell) * V = 3 ^ (4 * ell) * (65 * U - 9) := by
      have := congrArg (fun x => (3 : ℤ) ^ (4 * ell) * x) hsw1
      linarith
    have hB : 19 * 2 ^ (4 * ell) * 3 ^ (4 * ell) * V = 2 ^ (4 * ell) * (65 * 2 ^ (3 * k_next) * U_next - 9) := by
      have := congrArg (fun x => (2 : ℤ) ^ (4 * ell) * x) hsw2
      linarith
    rw [hpow]
    linarith
  have hfac := pow81_sub_pow16_factor ell
  linarith

end DualCoreSwitchEngine
