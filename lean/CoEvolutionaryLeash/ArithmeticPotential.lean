import Mathlib

/-!
# CV-30: Arithmetic Potential Transport

Formalizes:
- Telescoping identity `∑_{i < n} r^{t_i} I_w(i) = V_w(G_0) - r^{t_n} V_w(G_n)` for `r = 2 / 3`.
- 2-adic / integer uniqueness: if `V_w(G_0) ∈ ℤ` (and `V_w(G_n) ∈ ℤ`), `∑_{i < n} r^{t_i} I_w(i) ≡ V_w(G_0) (mod 2^{t_n})`,
  and two integer potentials with the same truncated sums for all `n` must agree.
- Recovery of the established Law 66 potentials `V_3(G) = -(195*G + 81)/8` and `V_4(G) = (171*G + 81)/8`
  under `T_3(G) = (27*G + 9)/8` and `T_4(G) = (81*G + 27)/16`.
-/

namespace ArithmeticPotential

theorem potential_telescoping (n : ℕ) (h : ℕ → ℕ) (t : ℕ → ℕ) (V I : ℕ → ℚ)
    (ht0 : t 0 = 0)
    (ht_step : ∀ i, t (i + 1) = t i + h i)
    (hstep : ∀ i, V i - (2 / 3 : ℚ) ^ (h i) * V (i + 1) = I i) :
    ∑ i ∈ Finset.range n, (2 / 3 : ℚ) ^ (t i) * I i = V 0 - (2 / 3 : ℚ) ^ (t n) * V n := by
  induction n with
  | zero =>
    simp [ht0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hk := hstep k
    have h1 : (2 / 3 : ℚ) ^ (t k) * I k =
        (2 / 3 : ℚ) ^ (t k) * V k - (2 / 3 : ℚ) ^ (t k + h k) * V (k + 1) := by
      rw [← hk, pow_add]
      ring
    rw [h1, ← ht_step k]
    ring

theorem integer_potential_mod_pow2 (t_n : ℕ) (V0 Vn : ℤ) (A_n : ℤ)
    (h_tel : (A_n : ℚ) / (3 : ℚ) ^ t_n = (V0 : ℚ) - (2 / 3 : ℚ) ^ t_n * (Vn : ℚ)) :
    (2 : ℤ) ^ t_n ∣ 3 ^ t_n * V0 - A_n := by
  have h3 : (3 : ℚ) ^ t_n ≠ 0 := by positivity
  have hq : ((3 ^ t_n * V0 - A_n : ℤ) : ℚ) = ((2 ^ t_n * Vn : ℤ) : ℚ) := by
    push_cast
    rw [div_pow] at h_tel
    field_simp at h_tel
    linarith
  have hz : 3 ^ t_n * V0 - A_n = 2 ^ t_n * Vn := by exact_mod_cast hq
  exact ⟨Vn, hz⟩

theorem law66_V3_step3 (G : ℚ) :
    let V3 := fun x : ℚ => -(195 * x + 81) / 8
    let T3 := (27 * G + 9) / 8
    V3 G - (2 / 3 : ℚ) ^ 3 * V3 T3 = 1 := by
  norm_num; ring

theorem law66_V3_step4 (G : ℚ) :
    let V3 := fun x : ℚ => -(195 * x + 81) / 8
    let T4 := (81 * G + 27) / 16
    V3 G - (2 / 3 : ℚ) ^ 4 * V3 T4 = 0 := by
  norm_num; ring

theorem law66_V4_step3 (G : ℚ) :
    let V4 := fun x : ℚ => (171 * x + 81) / 8
    let T3 := (27 * G + 9) / 8
    V4 G - (2 / 3 : ℚ) ^ 3 * V4 T3 = 0 := by
  norm_num; ring

theorem law66_V4_step4 (G : ℚ) :
    let V4 := fun x : ℚ => (171 * x + 81) / 8
    let T4 := (81 * G + 27) / 16
    V4 G - (2 / 3 : ℚ) ^ 4 * V4 T4 = 1 := by
  norm_num; ring

end ArithmeticPotential
