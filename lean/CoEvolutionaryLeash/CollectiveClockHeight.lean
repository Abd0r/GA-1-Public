import Mathlib.Tactic

/-!
# CollectiveClockHeight — CV-01 & CV-02 Lean 4 Formalization

Formalizes with zero `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide`:
1. `CV-01`: Balanced clock-conservation matrix `M_v = ((D - r*U, A - D + r*U), (U, B - U))`
   with `r = 2/3`, `D = (27/8)*(C - I_v3)`, balancing coordinate `U_* = B/2 + (D - (A + r*B)/2)/(1 + r)`,
   and exact `121/40` height bound `M_{k+1} + 1 ≤ (121/40)*H_k + E_k` (`H_k = M_k + 1`).
2. `CV-02`: All four absent-cell configurations (`U = 0`, `B - U = 0`, `D - r*U = 0`, and
   `A - D + r*U = 0` via switching to the right column `D' = (27/8)*(C' - I_v4)`),
   simultaneous parent consistency `D + D' = (27/8)*(P_v - I_v)`, and the uniform
   bound `H_{k+1} ≤ (97/16)*H_k + E_k`.
-/

namespace CollectiveClockHeight

noncomputable def r : ℝ := 2 / 3

noncomputable def U_star (A B D : ℝ) : ℝ :=
  B / 2 + (D - (A + r * B) / 2) / (1 + r)

theorem u_star_expanded (A B D : ℝ) :
    U_star A B D = (3 / 5 : ℝ) * D - (3 / 10 : ℝ) * A + (3 / 10 : ℝ) * B := by
  unfold U_star r
  ring

theorem balanced_entries_bound (A B C I M_k : ℝ)
    (hM : 0 ≤ M_k)
    (hA : |A| ≤ M_k) (hB : |B| ≤ M_k) (hC : |C| ≤ M_k) (hI : |I| ≤ 1) :
    let H_k := M_k + 1
    let D := (27 / 8 : ℝ) * (C - I)
    let u0 := U_star A B D
    |u0| ≤ (121 / 40 : ℝ) * H_k - 1 ∧
      |B - u0| ≤ (121 / 40 : ℝ) * H_k - 1 ∧
      |D - r * u0| ≤ (121 / 40 : ℝ) * H_k - 1 ∧
      |A - D + r * u0| ≤ (121 / 40 : ℝ) * H_k - 1 := by
  intro H_k D u0
  have hD : |D| ≤ (27 / 8 : ℝ) * H_k := by
    dsimp [D, H_k]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27 / 8)]
    have hCI : |C - I| ≤ M_k + 1 := by
      calc |C - I| ≤ |C| + |I| := abs_sub C I
        _ ≤ M_k + 1 := add_le_add hC hI
    linarith
  have hu0 : u0 = (3 / 5 : ℝ) * D - (3 / 10 : ℝ) * A + (3 / 10 : ℝ) * B := u_star_expanded A B D
  have hBu0 : B - u0 = -(3 / 5 : ℝ) * D + (3 / 10 : ℝ) * A + (7 / 10 : ℝ) * B := by
    rw [hu0]; ring
  have hDu0 : D - r * u0 = (3 / 5 : ℝ) * D + (1 / 5 : ℝ) * A - (1 / 5 : ℝ) * B := by
    rw [hu0]; dsimp [r]; ring
  have hADu0 : A - D + r * u0 = -(3 / 5 : ℝ) * D + (4 / 5 : ℝ) * A + (1 / 5 : ℝ) * B := by
    rw [hu0]; dsimp [r]; ring
  have h1 : |u0| ≤ (3 / 5 : ℝ) * |D| + (3 / 10 : ℝ) * |A| + (3 / 10 : ℝ) * |B| := by
    rw [hu0]
    calc |(3 / 5 : ℝ) * D - (3 / 10 : ℝ) * A + (3 / 10 : ℝ) * B|
        ≤ |(3 / 5 : ℝ) * D - (3 / 10 : ℝ) * A| + |(3 / 10 : ℝ) * B| := abs_add_le _ _
      _ ≤ (|(3 / 5 : ℝ) * D| + |(3 / 10 : ℝ) * A|) + |(3 / 10 : ℝ) * B| := by
          gcongr; exact abs_sub _ _
      _ = (3 / 5 : ℝ) * |D| + (3 / 10 : ℝ) * |A| + (3 / 10 : ℝ) * |B| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5),
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]
  have h2 : |B - u0| ≤ (3 / 5 : ℝ) * |D| + (3 / 10 : ℝ) * |A| + (7 / 10 : ℝ) * |B| := by
    rw [hBu0]
    calc |-(3 / 5 : ℝ) * D + (3 / 10 : ℝ) * A + (7 / 10 : ℝ) * B|
        ≤ |-(3 / 5 : ℝ) * D + (3 / 10 : ℝ) * A| + |(7 / 10 : ℝ) * B| := abs_add_le _ _
      _ ≤ (|-(3 / 5 : ℝ) * D| + |(3 / 10 : ℝ) * A|) + |(7 / 10 : ℝ) * B| := by
          gcongr; exact abs_add_le _ _
      _ = (3 / 5 : ℝ) * |D| + (3 / 10 : ℝ) * |A| + (7 / 10 : ℝ) * |B| := by
          simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5),
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10),
            abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10)]
  have h3 : |D - r * u0| ≤ (3 / 5 : ℝ) * |D| + (1 / 5 : ℝ) * |A| + (1 / 5 : ℝ) * |B| := by
    rw [hDu0]
    calc |(3 / 5 : ℝ) * D + (1 / 5 : ℝ) * A - (1 / 5 : ℝ) * B|
        ≤ |(3 / 5 : ℝ) * D + (1 / 5 : ℝ) * A| + |(1 / 5 : ℝ) * B| := abs_sub _ _
      _ ≤ (|(3 / 5 : ℝ) * D| + |(1 / 5 : ℝ) * A|) + |(1 / 5 : ℝ) * B| := by
          gcongr; exact abs_add_le _ _
      _ = (3 / 5 : ℝ) * |D| + (1 / 5 : ℝ) * |A| + (1 / 5 : ℝ) * |B| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
  have h4 : |A - D + r * u0| ≤ (3 / 5 : ℝ) * |D| + (4 / 5 : ℝ) * |A| + (1 / 5 : ℝ) * |B| := by
    rw [hADu0]
    calc |-(3 / 5 : ℝ) * D + (4 / 5 : ℝ) * A + (1 / 5 : ℝ) * B|
        ≤ |-(3 / 5 : ℝ) * D + (4 / 5 : ℝ) * A| + |(1 / 5 : ℝ) * B| := abs_add_le _ _
      _ ≤ (|-(3 / 5 : ℝ) * D| + |(4 / 5 : ℝ) * A|) + |(1 / 5 : ℝ) * B| := by
          gcongr; exact abs_add_le _ _
      _ = (3 / 5 : ℝ) * |D| + (4 / 5 : ℝ) * |A| + (1 / 5 : ℝ) * |B| := by
          simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5),
            abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [H_k] at * <;> linarith

theorem fully_occupied_height_bound (A B C I U M_k E_k : ℝ)
    (hM : 0 ≤ M_k) (hA : |A| ≤ M_k) (hB : |B| ≤ M_k) (hC : |C| ≤ M_k) (hI : |I| ≤ 1)
    (herr : |U - U_star A B ((27 / 8 : ℝ) * (C - I))| ≤ E_k) :
    let H_k := M_k + 1
    let D := (27 / 8 : ℝ) * (C - I)
    |U| + 1 ≤ (121 / 40 : ℝ) * H_k + E_k ∧
      |B - U| + 1 ≤ (121 / 40 : ℝ) * H_k + E_k ∧
      |D - r * U| + 1 ≤ (121 / 40 : ℝ) * H_k + E_k ∧
      |A - D + r * U| + 1 ≤ (121 / 40 : ℝ) * H_k + E_k := by
  intro H_k D
  have hb := balanced_entries_bound A B C I M_k hM hA hB hC hI
  dsimp at hb
  rcases hb with ⟨hb1, hb2, hb3, hb4⟩
  set u0 := U_star A B D
  have h1 : |U| ≤ |u0| + E_k := by
    calc |U| = |u0 + (U - u0)| := by ring_nf
      _ ≤ |u0| + |U - u0| := abs_add_le _ _
      _ ≤ |u0| + E_k := by gcongr
  have h2 : |B - U| ≤ |B - u0| + E_k := by
    calc |B - U| = |(B - u0) - (U - u0)| := by ring_nf
      _ ≤ |B - u0| + |U - u0| := abs_sub _ _
      _ ≤ |B - u0| + E_k := by gcongr
  have h3 : |D - r * U| ≤ |D - r * u0| + E_k := by
    have hE0 : 0 ≤ E_k := le_trans (abs_nonneg _) herr
    calc |D - r * U| = |(D - r * u0) - r * (U - u0)| := by ring_nf
      _ ≤ |D - r * u0| + |r * (U - u0)| := abs_sub _ _
      _ = |D - r * u0| + (2 / 3 : ℝ) * |U - u0| := by
          rw [abs_mul, show r = 2 / 3 from rfl, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      _ ≤ |D - r * u0| + 1 * E_k := by
          gcongr
          norm_num
      _ = |D - r * u0| + E_k := by ring
  have h4 : |A - D + r * U| ≤ |A - D + r * u0| + E_k := by
    have hE0 : 0 ≤ E_k := le_trans (abs_nonneg _) herr
    calc |A - D + r * U| = |(A - D + r * u0) + r * (U - u0)| := by ring_nf
      _ ≤ |A - D + r * u0| + |r * (U - u0)| := abs_add_le _ _
      _ = |A - D + r * u0| + (2 / 3 : ℝ) * |U - u0| := by
          rw [abs_mul, show r = 2 / 3 from rfl, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      _ ≤ |A - D + r * u0| + 1 * E_k := by
          gcongr
          norm_num
      _ = |A - D + r * u0| + E_k := by ring
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Simultaneous consistency of left and right column sums when parent `v` satisfies conservation. -/
theorem clock_hierarchy_consistency (P3v3 P3v4 P4v3 P4v4 Pv3 Pv4 Iv3 Iv4 : ℝ)
    (hcol1 : P3v3 + r * P4v3 = (27 / 8 : ℝ) * (Pv3 - Iv3))
    (hcol2 : P3v4 + r * P4v4 = (27 / 8 : ℝ) * (Pv4 - Iv4)) :
    (P3v3 + P3v4) + r * (P4v3 + P4v4) = (27 / 8 : ℝ) * ((Pv3 + Pv4) - (Iv3 + Iv4)) := by
  linarith

/-- All four absent-cell configurations satisfy `|entry| + 1 ≤ (97 / 16) * H_k`
(Case 4 uses right-column conservation `D' = (27/8)*(C' - I')`). -/
theorem absent_cell_height_bound (A B C I C' I' U M_k : ℝ)
    (hM : 0 ≤ M_k) (hA : |A| ≤ M_k) (hB : |B| ≤ M_k)
    (hC : |C| ≤ M_k) (hI : |I| ≤ 1)
    (hC' : |C'| ≤ M_k) (hI' : |I'| ≤ 1) :
    let H_k := M_k + 1
    let D := (27 / 8 : ℝ) * (C - I)
    let D' := (27 / 8 : ℝ) * (C' - I')
    (U = 0 → max (max |D - r * U| |A - D + r * U|) (max |U| |B - U|) + 1 ≤ (97 / 16 : ℝ) * H_k) ∧
    (B - U = 0 → max (max |D - r * U| |A - D + r * U|) (max |U| |B - U|) + 1 ≤ (97 / 16 : ℝ) * H_k) ∧
    (D - r * U = 0 → max (max |D - r * U| |A - D + r * U|) (max |U| |B - U|) + 1 ≤ (97 / 16 : ℝ) * H_k) ∧
    (A - D + r * U = 0 ∧ (A - D + r * U) + r * (B - U) = D' →
      max (max |D - r * U| |A - D + r * U|) (max |U| |B - U|) + 1 ≤ (97 / 16 : ℝ) * H_k) := by
  intro H_k D D'
  have hD : |D| ≤ (27 / 8 : ℝ) * H_k := by
    dsimp [D, H_k]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27 / 8)]
    have hCI : |C - I| ≤ M_k + 1 := le_trans (abs_sub C I) (add_le_add hC hI)
    linarith
  have hD' : |D'| ≤ (27 / 8 : ℝ) * H_k := by
    dsimp [D', H_k]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27 / 8)]
    have hCI' : |C' - I'| ≤ M_k + 1 := le_trans (abs_sub C' I') (add_le_add hC' hI')
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case 1: U = 0
    intro hU
    have h1 : |D - r * U| ≤ (27 / 8 : ℝ) * H_k := by simpa [hU] using hD
    have h2 : |A - D + r * U| ≤ M_k + (27 / 8 : ℝ) * H_k := by
      rw [hU]; simp only [mul_zero, add_zero]
      exact le_trans (abs_sub A D) (add_le_add hA hD)
    have h3 : |U| ≤ M_k := by rw [hU, abs_zero]; exact hM
    have h4 : |B - U| ≤ M_k := by simpa [hU] using hB
    have hmax : max (max |D - r * U| |A - D + r * U|) (max |U| |B - U|) ≤ (97 / 16 : ℝ) * H_k - 1 := by
      dsimp [H_k] at *
      exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
    linarith
  · -- Case 2: B - U = 0
    intro hBU
    have hU : U = B := by linarith
    have h23 : |(2 / 3 : ℝ) * B| = (2 / 3 : ℝ) * |B| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    have h1 : |D - r * U| ≤ (27 / 8 : ℝ) * H_k + (2 / 3 : ℝ) * M_k := by
      rw [hU, show r = 2 / 3 from rfl]
      calc |D - (2 / 3 : ℝ) * B| ≤ |D| + |(2 / 3 : ℝ) * B| := abs_sub _ _
        _ = |D| + (2 / 3 : ℝ) * |B| := by rw [h23]
        _ ≤ (27 / 8 : ℝ) * H_k + (2 / 3 : ℝ) * M_k := add_le_add hD (by linarith)
    have h2 : |A - D + r * U| ≤ (27 / 8 : ℝ) * H_k + (5 / 3 : ℝ) * M_k := by
      rw [hU, show r = 2 / 3 from rfl]
      calc |A - D + (2 / 3 : ℝ) * B| ≤ |A - D| + |(2 / 3 : ℝ) * B| := abs_add_le _ _
        _ ≤ (|A| + |D|) + (2 / 3 : ℝ) * |B| := by
            rw [h23]
            gcongr
            exact abs_sub _ _
        _ ≤ (27 / 8 : ℝ) * H_k + (5 / 3 : ℝ) * M_k := by linarith
    have h3 : |U| ≤ M_k := by simpa [hU] using hB
    have h4 : |B - U| = 0 := by rw [hBU, abs_zero]
    have hmax : max (max |D - r * U| |A - D + r * U|) (max |U| |B - U|) ≤ (97 / 16 : ℝ) * H_k - 1 := by
      dsimp [H_k] at *
      exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
    linarith
  · -- Case 3: D - r * U = 0
    intro hDU
    have hU_eq : U = (3 / 2 : ℝ) * D := by dsimp [r] at hDU; linarith
    have hU : |U| ≤ (81 / 16 : ℝ) * H_k := by
      rw [hU_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith
    have hBU : |B - U| ≤ M_k + (81 / 16 : ℝ) * H_k :=
      le_trans (abs_sub B U) (add_le_add hB hU)
    have hAD : |A - D + r * U| ≤ M_k := by
      have : A - D + r * U = A := by linarith
      rw [this]; exact hA
    have h1 : |D - r * U| = 0 := by rw [hDU, abs_zero]
    have hmax : max (max |D - r * U| |A - D + r * U|) (max |U| |B - U|) ≤ (97 / 16 : ℝ) * H_k - 1 := by
      dsimp [H_k] at *
      exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
    linarith
  · -- Case 4: A - D + r * U = 0 (switching to right column D')
    rintro ⟨hAD0, hcol2⟩
    rw [hAD0, zero_add] at hcol2
    have hBU_eq : B - U = (3 / 2 : ℝ) * D' := by
      rw [show r = 2 / 3 from rfl] at hcol2; linarith
    have hBU : |B - U| ≤ (81 / 16 : ℝ) * H_k := by
      rw [hBU_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith
    have hU : |U| ≤ M_k + (81 / 16 : ℝ) * H_k := by
      calc |U| = |B - (B - U)| := by ring_nf
        _ ≤ |B| + |B - U| := abs_sub _ _
        _ ≤ M_k + (81 / 16 : ℝ) * H_k := add_le_add hB hBU
    have h1 : |D - r * U| ≤ M_k := by
      have : D - r * U = A := by linarith
      rw [this]; exact hA
    have h2 : |A - D + r * U| = 0 := by rw [hAD0, abs_zero]
    have hmax : max (max |D - r * U| |A - D + r * U|) (max |U| |B - U|) ≤ (97 / 16 : ℝ) * H_k - 1 := by
      dsimp [H_k] at *
      exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
    linarith

end CollectiveClockHeight
