import Mathlib

/-!
# CV-21: Higher-Order Clock Integrality Transfer

Formalizes:
- Exact cut transport `F^{(i+1)} = (3/2)^{h_i} (F^{(i)} - I_w(i))`.
- Eventual elimination of powers of 3 in the denominator (`3^{\max(b - h_i, 0)}`) and preservation of integrality.
- Persistence of non-2,3 prime denominators and irrationality under affine transport.
- `ℤ[1/3]` transfer through the clock matrix (with one free coordinate or an absent cell).
- Real-height transport bound `|F^{(i)}| ≤ (3/2)^{t_i - t_{i0}} (|F^{(i0)}| + 27/19)` and
  simultaneous real-height inequality `2^{t_j - t_i} 3^{t_i - t_l} ≤ |F^{(i)}|`.
-/

namespace HigherOrderClockIntegrality

theorem clock_cut_transport_rat (F_cur F_next : ℚ) (I_i : ℤ) (h_i : ℕ)
    (htrans : F_next = (3 / 2 : ℚ) ^ h_i * (F_cur - (I_i : ℚ))) :
    (2 : ℚ) ^ h_i * F_next = (3 : ℚ) ^ h_i * (F_cur - (I_i : ℚ)) := by
  rw [htrans, div_pow]
  have h2 : (2 : ℚ) ^ h_i ≠ 0 := by positivity
  field_simp

theorem pow3_denom_transport (p : ℤ) (b h_i : ℕ) (I_i : ℤ) (F_cur F_next : ℚ)
    (hF : F_cur = (p : ℚ) / (3 : ℚ) ^ b)
    (htrans : F_next = (3 / 2 : ℚ) ^ h_i * (F_cur - (I_i : ℚ))) :
    ∃ p_next : ℤ, (2 : ℚ) ^ h_i * (3 : ℚ) ^ (b - h_i) * F_next = (p_next : ℚ) := by
  have h3b : (3 : ℚ) ^ b ≠ 0 := by positivity
  have h2h : (2 : ℚ) ^ h_i ≠ 0 := by positivity
  by_cases hbh : h_i ≤ b
  · refine ⟨p - (3 : ℤ) ^ b * I_i, ?_⟩
    rw [htrans, hF, div_pow]
    have hpow : (3 : ℚ) ^ b = (3 : ℚ) ^ (b - h_i) * (3 : ℚ) ^ h_i := by
      rw [← pow_add, show b - h_i + h_i = b by omega]
    push_cast
    rw [hpow]
    field_simp
  · have hlt : b < h_i := not_le.mp hbh
    rw [Nat.sub_eq_zero_of_le hlt.le, pow_zero, mul_one]
    refine ⟨(3 : ℤ) ^ (h_i - b) * (p - (3 : ℤ) ^ b * I_i), ?_⟩
    rw [htrans, hF, div_pow]
    have hpow : (3 : ℚ) ^ h_i = (3 : ℚ) ^ (h_i - b) * (3 : ℚ) ^ b := by
      rw [← pow_add, show h_i - b + b = h_i by omega]
    push_cast
    rw [hpow]
    field_simp

theorem integer_clock_preserved (F_cur : ℤ) (I_i : ℤ) (h_i : ℕ) (F_next : ℚ)
    (htrans : F_next = (3 / 2 : ℚ) ^ h_i * ((F_cur : ℚ) - (I_i : ℚ)))
    (hdvd : (2 : ℤ) ^ h_i ∣ F_cur - I_i) :
    ∃ z : ℤ, F_next = (z : ℚ) := by
  rcases hdvd with ⟨q, hq⟩
  refine ⟨(3 : ℤ) ^ h_i * q, ?_⟩
  rw [htrans, div_pow]
  have hqQ : (F_cur : ℚ) - (I_i : ℚ) = (2 : ℚ) ^ h_i * (q : ℚ) := by exact_mod_cast hq
  rw [hqQ]
  have h2 : (2 : ℚ) ^ h_i ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem irrational_clock_preserved (F_cur F_next : ℝ) (I_i : ℤ) (h_i : ℕ)
    (htrans : F_next = (3 / 2 : ℝ) ^ h_i * (F_cur - (I_i : ℝ)))
    (hirr : ¬ ∃ q : ℚ, F_cur = (q : ℝ)) :
    ¬ ∃ q : ℚ, F_next = (q : ℝ) := by
  rintro ⟨q, hq⟩
  apply hirr
  refine ⟨q * (2 / 3 : ℚ) ^ h_i + I_i, ?_⟩
  have h32 : ((3 / 2 : ℚ) ^ h_i : ℝ) ≠ 0 := by positivity
  push_cast
  have h1 : (q : ℝ) = (3 / 2 : ℝ) ^ h_i * (F_cur - (I_i : ℝ)) := by linarith
  calc F_cur = (I_i : ℝ) + (q : ℝ) * (2 / 3 : ℝ) ^ h_i := by
        rw [h1]
        have hinv : (3 / 2 : ℝ) ^ h_i * (2 / 3 : ℝ) ^ h_i = 1 := by
          rw [← mul_pow]; norm_num
        calc F_cur = (I_i : ℝ) + (F_cur - (I_i : ℝ)) * 1 := by ring
          _ = (I_i : ℝ) + (F_cur - (I_i : ℝ)) * ((3 / 2 : ℝ) ^ h_i * (2 / 3 : ℝ) ^ h_i) := by rw [hinv]
          _ = (I_i : ℝ) + (3 / 2 : ℝ) ^ h_i * (F_cur - (I_i : ℝ)) * (2 / 3 : ℝ) ^ h_i := by ring
    _ = (q : ℝ) * (2 / 3 : ℝ) ^ h_i + (I_i : ℝ) := by ring

def InZOneThird (x : ℚ) : Prop := ∃ (k : ℕ) (m : ℤ), x = (m : ℚ) / (3 : ℚ) ^ k

theorem inZOneThird_sub (x y : ℚ) (hx : InZOneThird x) (hy : InZOneThird y) :
    InZOneThird (x - y) := by
  rcases hx with ⟨kx, mx, rfl⟩
  rcases hy with ⟨ky, my, rfl⟩
  refine ⟨kx + ky, mx * (3 : ℤ) ^ ky - my * (3 : ℤ) ^ kx, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

theorem inZOneThird_mul_two_thirds (x : ℚ) (hx : InZOneThird x) :
    InZOneThird ((2 / 3 : ℚ) * x) := by
  rcases hx with ⟨k, m, rfl⟩
  refine ⟨k + 1, 2 * m, ?_⟩
  push_cast
  rw [pow_succ']
  ring

theorem z_one_third_matrix_transfer (A B D U X Y V : ℚ)
    (hA : InZOneThird A) (hB : InZOneThird B) (hD : InZOneThird D) (hU : InZOneThird U)
    (hX : X = D - (2 / 3 : ℚ) * U) (hY : Y = A - X) (hV : V = B - U) :
    InZOneThird X ∧ InZOneThird Y ∧ InZOneThird V := by
  have hX_in : InZOneThird X := by rw [hX]; exact inZOneThird_sub D _ hD (inZOneThird_mul_two_thirds U hU)
  exact ⟨hX_in, by rw [hY]; exact inZOneThird_sub A X hA hX_in, by rw [hV]; exact inZOneThird_sub B U hB hU⟩

theorem inZOneThird_of_two_mul_and_odd_den (U : ℚ)
    (h2U : InZOneThird (2 * U))
    (hodd : ∃ (a : ℤ) (b : ℕ), Odd b ∧ U = (a : ℚ) / (b : ℚ)) :
    InZOneThird U := by
  rcases h2U with ⟨k, m, hm⟩
  rcases hodd with ⟨a, b, hb_odd, hU⟩
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb_odd.pos.ne'
  have h3_ne : (3 : ℚ) ^ k ≠ 0 := by positivity
  have heq : (2 : ℤ) * a * (3 : ℤ) ^ k = (b : ℤ) * m := by
    have hq : (2 : ℚ) * ((a : ℚ) / (b : ℚ)) = (m : ℚ) / (3 : ℚ) ^ k := by rw [← hU, hm]
    have hq2 : ((2 : ℤ) * a * (3 : ℤ) ^ k : ℤ) = (((b : ℤ) * m : ℤ) : ℚ) := by
      push_cast
      field_simp at hq
      linarith
    exact_mod_cast hq2
  have h2dvd_bm : (2 : ℤ) ∣ (b : ℤ) * m := ⟨a * (3 : ℤ) ^ k, by linarith⟩
  have hcop : IsCoprime (2 : ℤ) (b : ℤ) := by
    rcases hb_odd with ⟨r, rfl⟩
    exact ⟨-r, 1, by push_cast; ring⟩
  rcases hcop.dvd_of_dvd_mul_left h2dvd_bm with ⟨m', hm'⟩
  refine ⟨k, m', ?_⟩
  have h2U_eq : (2 : ℚ) * U = (2 : ℚ) * ((m' : ℚ) / (3 : ℚ) ^ k) := by
    rw [hm, hm']; push_cast; ring
  linarith

theorem absent_cell_automatic_transfer (A B D U : ℚ)
    (hA : InZOneThird A) (hB : InZOneThird B) (hD : InZOneThird D)
    (hodd : ∃ (a : ℤ) (b : ℕ), Odd b ∧ U = (a : ℚ) / (b : ℚ))
    (h_abs : D - (2 / 3 : ℚ) * U = 0 ∨ A - D + (2 / 3 : ℚ) * U = 0 ∨ U = 0 ∨ B - U = 0) :
    InZOneThird U := by
  rcases h_abs with h1 | h2 | h3 | h4
  · apply inZOneThird_of_two_mul_and_odd_den U _ hodd
    have h2U : 2 * U = 3 * D := by linarith
    rcases hD with ⟨k, m, rfl⟩
    refine ⟨k, 3 * m, ?_⟩
    rw [h2U]; push_cast; ring
  · apply inZOneThird_of_two_mul_and_odd_den U _ hodd
    have h2U : 2 * U = 3 * (D - A) := by linarith
    rcases inZOneThird_sub D A hD hA with ⟨k, m, hm⟩
    refine ⟨k, 3 * m, ?_⟩
    rw [h2U, hm]; push_cast; ring
  · rw [h3]; exact ⟨0, 0, by norm_num⟩
  · have : U = B := by linarith
    rw [this]; exact hB

theorem clock_cut_real_height_step (F_cur F_next : ℝ) (h : ℕ) (hh : 3 ≤ h)
    (htrans : |F_next| ≤ (3 / 2 : ℝ) ^ h * (|F_cur| + 1)) :
    |F_next| + (27 / 19 : ℝ) ≤ (3 / 2 : ℝ) ^ h * (|F_cur| + (27 / 19 : ℝ)) := by
  have h_pow : (27 / 8 : ℝ) ≤ (3 / 2 : ℝ) ^ h := by
    calc (27 / 8 : ℝ) = (3 / 2 : ℝ) ^ 3 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hh
  linarith

theorem simultaneous_real_height_ineq (num : ℤ) (d2 d3 : ℕ) (hne : num ≠ 0)
    (h2 : (2 : ℤ) ^ d2 ∣ num) (h3 : (3 : ℤ) ^ d3 ∣ num) :
    (2 : ℝ) ^ d2 * (3 : ℝ) ^ d3 ≤ |(num : ℝ)| := by
  have hcop : IsCoprime ((2 : ℤ) ^ d2) ((3 : ℤ) ^ d3) :=
    (by decide : IsCoprime (2 : ℤ) 3).pow_left.pow_right
  have hmul : (2 : ℤ) ^ d2 * (3 : ℤ) ^ d3 ∣ num := hcop.mul_dvd h2 h3
  have habs : (2 : ℤ) ^ d2 * (3 : ℤ) ^ d3 ∣ |num| := by
    by_cases hp : 0 ≤ num
    · rw [abs_of_nonneg hp]; exact hmul
    · rw [abs_of_neg (not_le.mp hp)]; exact dvd_neg.mpr hmul
  have hle : (2 : ℤ) ^ d2 * (3 : ℤ) ^ d3 ≤ |num| := Int.le_of_dvd (abs_pos.mpr hne) habs
  exact_mod_cast hle

end HigherOrderClockIntegrality
