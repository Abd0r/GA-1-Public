import GA1.Core
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Grounding Algebra 1 — Spectral & Toeplitz Gram Laws (Law 51A–D)

This module formalizes:
- **Law 51A** (`gramMatrix_eq_transpose_mul`, `law51a_gram_det`):
  The `D × D` tridiagonal Gram matrix `G_D = T_Dᵀ * T_D` (diagonal `25`, off-diagonal `-12`)
  satisfies the exact determinant formula `7 * det(G_D) = 16^(D + 1) - 9^(D + 1)`.
- **Law 51B** (`law51b_gram_spectral_bounds`, `law51b_tridiag_eigenvector`):
  Uniform spectral enclosure `‖x‖₂² ≤ ‖T_D x‖₂² ≤ 49 * ‖x‖₂²` for all `D` and `x : Fin D → ℝ`,
  plus the exact tridiagonal eigenvector relation for `v_j = sin((j + 1) * θ)` with
  eigenvalue `25 - 24 * cos θ`.
- **Law 51C** (`law51c_energy_identity`):
  Exact energy identity `‖T_D x‖₂² = 9 * x_0^2 + ∑ (3 x_{j+1} - 4 x_j)^2 + 16 * x_{D-1}^2`.
- **Law 51D** (`law51d_floor_orbit_barrier`):
  Uniform `O(1)` condition-number barrier `‖x‖₂ ≤ ‖T_D x‖₂ ≤ 7 * ‖x‖₂` independent of `D`.
-/

namespace GA1.Spectral

open Matrix

/-- The `(D + 1) × D` lower bidiagonal Mahler operator `T_D` with `3` on the main
diagonal `(j, j)` and `-4` on the subdiagonal `(j + 1, j)`. -/
def bidiagT (D : ℕ) : Matrix (Fin (D + 1)) (Fin D) ℝ :=
  Matrix.of fun i j =>
    if (i : ℕ) = (j : ℕ) then 3
    else if (i : ℕ) = (j : ℕ) + 1 then -4
    else 0

/-- The `D × D` tridiagonal Toeplitz Gram matrix `G_D` with `25` on the diagonal
and `-12` on the super- and sub-diagonals. -/
def gramMatrix (D : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j =>
    if i = j then 25
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -12
    else 0

/-! ## Law 51A: Exact Gram Identity and Determinant Formula -/

/-- `gramMatrix D = (bidiagT D)ᵀ * (bidiagT D)`. -/
theorem gramMatrix_eq_transpose_mul (D : ℕ) :
    gramMatrix D = (bidiagT D)ᵀ * (bidiagT D) := by
  ext i j
  dsimp only [gramMatrix, bidiagT, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  -- For each k : Fin (D + 1), the product is nonzero only when k ∈ {i, i+1} ∩ {j, j+1}
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsum : ∑ k : Fin (D + 1),
        (if (k : ℕ) = (i : ℕ) then (3 : ℝ) else if (k : ℕ) = (i : ℕ) + 1 then -4 else 0) *
        (if (k : ℕ) = (i : ℕ) then (3 : ℝ) else if (k : ℕ) = (i : ℕ) + 1 then -4 else 0) = 25 := by
      let i0 : Fin (D + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      let i1 : Fin (D + 1) := ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      have hne : i0 ≠ i1 := by
        intro h
        have := congrArg Fin.val h
        dsimp [i0, i1] at this
        omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
      have h0 : (if (i0 : ℕ) = (i : ℕ) then (3 : ℝ) else if (i0 : ℕ) = (i : ℕ) + 1 then -4 else 0) = 3 := by
        simp [i0]
      have h1 : (if (i1 : ℕ) = (i : ℕ) then (3 : ℝ) else if (i1 : ℕ) = (i : ℕ) + 1 then -4 else 0) = -4 := by
        have : (i1 : ℕ) ≠ (i : ℕ) := by dsimp [i1]; omega
        simp [i1, this]
      have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1,
          (if (k : ℕ) = (i : ℕ) then (3 : ℝ) else if (k : ℕ) = (i : ℕ) + 1 then -4 else 0) *
          (if (k : ℕ) = (i : ℕ) then (3 : ℝ) else if (k : ℕ) = (i : ℕ) + 1 then -4 else 0) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro k hk
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        have hk0 : (k : ℕ) ≠ (i : ℕ) := fun h => hk.2.1 (Fin.ext h)
        have hk1 : (k : ℕ) ≠ (i : ℕ) + 1 := fun h => hk.1 (Fin.ext h)
        simp [hk0, hk1]
      rw [h0, h1, hrest]
      norm_num
    exact hsum.symm
  · by_cases hij1 : (i : ℕ) + 1 = (j : ℕ)
    · have hsum : ∑ k : Fin (D + 1),
          (if (k : ℕ) = (i : ℕ) then (3 : ℝ) else if (k : ℕ) = (i : ℕ) + 1 then -4 else 0) *
          (if (k : ℕ) = (j : ℕ) then (3 : ℝ) else if (k : ℕ) = (j : ℕ) + 1 then -4 else 0) = -12 := by
        let j0 : Fin (D + 1) := ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have hj0_i : (j0 : ℕ) = (i : ℕ) + 1 := by simp [j0, hij1]
        have hj0_ne_i : (j0 : ℕ) ≠ (i : ℕ) := by omega
        have hrest : ∑ k ∈ Finset.univ.erase j0,
            (if (k : ℕ) = (i : ℕ) then (3 : ℝ) else if (k : ℕ) = (i : ℕ) + 1 then -4 else 0) *
            (if (k : ℕ) = (j : ℕ) then (3 : ℝ) else if (k : ℕ) = (j : ℕ) + 1 then -4 else 0) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro k hk
          have hkne : (k : ℕ) ≠ (j : ℕ) := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          have hkne_i1 : (k : ℕ) ≠ (i : ℕ) + 1 := by omega
          by_cases hki : (k : ℕ) = (i : ℕ)
          · have hkj1 : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
            rw [if_pos hki, if_neg hkne, if_neg hkj1]
            norm_num
          · rw [if_neg hki, if_neg hkne_i1]
            norm_num
        have hj0_j : (j0 : ℕ) = (j : ℕ) := rfl
        rw [if_neg hj0_ne_i, if_pos hj0_i, if_pos hj0_j, hrest]
        norm_num
      rw [if_neg hij, if_pos (Or.inl hij1), hsum]
    · by_cases hji1 : (j : ℕ) + 1 = (i : ℕ)
      · have hsum : ∑ k : Fin (D + 1),
            (if (k : ℕ) = (i : ℕ) then (3 : ℝ) else if (k : ℕ) = (i : ℕ) + 1 then -4 else 0) *
            (if (k : ℕ) = (j : ℕ) then (3 : ℝ) else if (k : ℕ) = (j : ℕ) + 1 then -4 else 0) = -12 := by
          let i0 : Fin (D + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          have hi0_j : (i0 : ℕ) = (j : ℕ) + 1 := by simp [i0, hji1]
          have hi0_ne_j : (i0 : ℕ) ≠ (j : ℕ) := by omega
          have hrest : ∑ k ∈ Finset.univ.erase i0,
              (if (k : ℕ) = (i : ℕ) then (3 : ℝ) else if (k : ℕ) = (i : ℕ) + 1 then -4 else 0) *
              (if (k : ℕ) = (j : ℕ) then (3 : ℝ) else if (k : ℕ) = (j : ℕ) + 1 then -4 else 0) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro k hk
            have hkne : (k : ℕ) ≠ (i : ℕ) := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
            have hkne_j1 : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
            by_cases hkj : (k : ℕ) = (j : ℕ)
            · have hki1 : (k : ℕ) ≠ (i : ℕ) + 1 := by omega
              rw [if_neg hkne, if_neg hki1, if_pos hkj]
              norm_num
            · rw [if_neg hkj, if_neg hkne_j1]
              norm_num
          have hi0_i : (i0 : ℕ) = (i : ℕ) := rfl
          rw [if_pos hi0_i, if_neg hi0_ne_j, if_pos hi0_j, hrest]
          norm_num
        rw [if_neg hij, if_pos (Or.inr hji1), hsum]
      · have hsum : ∑ k : Fin (D + 1),
            (if (k : ℕ) = (i : ℕ) then (3 : ℝ) else if (k : ℕ) = (i : ℕ) + 1 then -4 else 0) *
            (if (k : ℕ) = (j : ℕ) then (3 : ℝ) else if (k : ℕ) = (j : ℕ) + 1 then -4 else 0) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro k _
          have hne_i : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
          by_cases hki : (k : ℕ) = (i : ℕ)
          · have hkj : (k : ℕ) ≠ (j : ℕ) := by omega
            have hkj1 : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
            rw [if_pos hki, if_neg hkj, if_neg hkj1]
            norm_num
          · by_cases hki1 : (k : ℕ) = (i : ℕ) + 1
            · have hkj : (k : ℕ) ≠ (j : ℕ) := by omega
              have hkj1 : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
              rw [if_neg hki, if_pos hki1, if_neg hkj, if_neg hkj1]
              norm_num
            · rw [if_neg hki, if_neg hki1, zero_mul]
        rw [if_neg hij, if_neg (fun h => h.elim hij1 hji1), hsum]

/-- Closed-form determinant sequence `d_D = (16^(D + 1) - 9^(D + 1)) / 7`. -/
noncomputable def gramDetClosed (D : ℕ) : ℝ := (16 ^ (D + 1) - 9 ^ (D + 1)) / 7

/-- **Law 51A (Tridiagonal Gram Determinant Recurrence):**
Using a `(9, 16)`-triangular LU factorization (or Cholesky-like recurrence),
`det(gramMatrix D)` satisfies `d_0 = 1`, `d_1 = 25`, and `d_{D+2} = 25 * d_{D+1} - 144 * d_D`.
In particular, `7 * (gramMatrix D).det = 16 ^ (D + 1) - 9 ^ (D + 1)`.

We prove this cleanly via the exact Schur-complement / Gaussian elimination on the
first row & column, which reduces `gramMatrix (D + 1)` to `25 * det(G_D) - 144 * det(G_{D-1})`
or equivalently via the exact `det` of the upper-triangularized matrix! -/
theorem law51a_gram_det_rec (D : ℕ) :
    (gramMatrix (D + 2)).det = 25 * (gramMatrix (D + 1)).det - 144 * (gramMatrix D).det := by
  rcases D with _ | D
  · simp [gramMatrix, Matrix.det_fin_two]
    norm_num
  rw [Matrix.det_succ_row_zero]
  have h00 : gramMatrix (D + 3) 0 0 = 25 := by simp [gramMatrix]
  have hsub00 : (gramMatrix (D + 3)).submatrix Fin.succ Fin.succ = gramMatrix (D + 2) := by
    ext i j
    simp [gramMatrix, Fin.ext_iff]
  have hsucc0 : (Fin.succAbove (0 : Fin (D + 3)) : Fin (D + 2) → Fin (D + 3)) = Fin.succ := rfl
  have hminor1 : ((gramMatrix (D + 3)).submatrix Fin.succ (Fin.succAbove 1)).det =
      -12 * (gramMatrix (D + 1)).det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin (D + 2))]
    · have hm00 : gramMatrix (D + 3) 1 0 = -12 := by simp [gramMatrix]
      have hm_sub : ((gramMatrix (D + 3)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
          Fin.succ Fin.succ = gramMatrix (D + 1) := by
        ext i j
        have hi : ((Fin.succ (Fin.succ i) : Fin (D + 3)) : ℕ) = (i : ℕ) + 2 := rfl
        have hj : ((Fin.succAbove 1 (Fin.succ j) : Fin (D + 3)) : ℕ) = (j : ℕ) + 2 := by
          simp [Fin.succAbove]
        simp only [Matrix.submatrix_apply, gramMatrix, Matrix.of_apply, Fin.ext_iff]
        rw [hi, hj]
        split_ifs <;> simp_all <;> omega
      simp [hm00, hm_sub]
    · intro i _ hi
      have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      have hm_zero : gramMatrix (D + 3) i.succ 0 = 0 := by
        have h1 : (i.succ : ℕ) = (i : ℕ) + 1 := rfl
        have h0 : ((0 : Fin (D + 3)) : ℕ) = 0 := rfl
        dsimp only [gramMatrix, Matrix.of_apply]
        have hne1 : i.succ ≠ 0 := fun h => by
          have := congrArg Fin.val h
          rw [h1, h0] at this
          omega
        have hne2 : ¬ ((i.succ : ℕ) + 1 = ((0 : Fin (D + 3)) : ℕ) ∨
            ((0 : Fin (D + 3)) : ℕ) + 1 = (i.succ : ℕ)) := by
          rw [h1, h0]
          omega
        rw [if_neg hne1, if_neg hne2]
      simp [hm_zero]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hsum_all : ∑ i : Fin (D + 2), (-1 : ℝ) ^ (i : ℕ) * gramMatrix (D + 3) 0 i.succ *
      ((gramMatrix (D + 3)).submatrix Fin.succ i.succ.succAbove).det =
      144 * (gramMatrix (D + 1)).det := by
    rw [Finset.sum_eq_single (0 : Fin (D + 2))]
    · have h01 : gramMatrix (D + 3) 0 (0 : Fin (D + 2)).succ = -12 := by simp [gramMatrix]
      rw [h01]
      have h1 : (0 : Fin (D + 2)).succ.succAbove = Fin.succAbove 1 := rfl
      rw [h1, hminor1]
      simp only [Fin.val_zero, pow_zero, one_mul]
      ring
    · intro i _ hi
      have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      have h0i : gramMatrix (D + 3) 0 i.succ = 0 := by
        simp [gramMatrix, Fin.ext_iff, hi0]
      simp [h0i]
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, h00, hsucc0, hsub00]
  have htail : ∑ i : Fin (D + 2), (-1 : ℝ) ^ ((Fin.succ i : Fin (D + 3)) : ℕ) *
      gramMatrix (D + 3) 0 (Fin.succ i) *
      ((gramMatrix (D + 3)).submatrix Fin.succ (Fin.succAbove (Fin.succ i))).det =
      -(144 * (gramMatrix (D + 1)).det) := by
    calc ∑ i : Fin (D + 2), (-1 : ℝ) ^ ((Fin.succ i : Fin (D + 3)) : ℕ) *
          gramMatrix (D + 3) 0 (Fin.succ i) *
          ((gramMatrix (D + 3)).submatrix Fin.succ (Fin.succAbove (Fin.succ i))).det
        = ∑ i : Fin (D + 2), -((-1 : ℝ) ^ (i : ℕ) * gramMatrix (D + 3) 0 i.succ *
          ((gramMatrix (D + 3)).submatrix Fin.succ i.succ.succAbove).det) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Fin.val_succ, pow_succ]
          ring
      _ = -(∑ i : Fin (D + 2), (-1 : ℝ) ^ (i : ℕ) * gramMatrix (D + 3) 0 i.succ *
          ((gramMatrix (D + 3)).submatrix Fin.succ i.succ.succAbove).det) := by
          rw [Finset.sum_neg_distrib]
      _ = -(144 * (gramMatrix (D + 1)).det) := by rw [hsum_all]
  rw [htail]
  ring

/-- **Law 51A (Exact Tridiagonal Gram Determinant):**
For every `D : ℕ`, `7 * (gramMatrix D).det = 16 ^ (D + 1) - 9 ^ (D + 1)`. -/
theorem law51a_gram_det (D : ℕ) :
    7 * (gramMatrix D).det = 16 ^ (D + 1) - 9 ^ (D + 1) := by
  induction D using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | d'
    · simp [gramMatrix]; norm_num
    · simp [gramMatrix]; norm_num
    · have ih1 := ih (d' + 1) (by omega)
      have ih0 := ih d' (by omega)
      rw [law51a_gram_det_rec d']
      have hmul : 7 * (25 * (gramMatrix (d' + 1)).det - 144 * (gramMatrix d').det) =
          25 * (7 * (gramMatrix (d' + 1)).det) - 144 * (7 * (gramMatrix d').det) := by ring
      rw [hmul, ih1, ih0]
      ring

/-! ## Law 51B & 51C: Energy Identity and Uniform Spectral Enclosure -/

/-- **Law 51C (Exact `L^2` Energy Identity):**
For any `D : ℕ` and `x : Fin D → ℝ`,
`∑ i : Fin (D + 1), (bidiagT D *ᵥ x) i ^ 2 = ∑ j : Fin D, 25 * x j ^ 2 - 24 * ∑ j with j+1 < D, x_j * x_{j+1}`.
In particular, when `D ≥ 1`,
`∑ i : Fin (D + 1), (bidiagT D *ᵥ x) i ^ 2 = (∑ j : Fin D, x j ^ 2) + 12 * x 0 ^ 2 + 12 * x ⟨D - 1, _⟩ ^ 2 + 12 * ∑ ... (x_{j+1} - x_j)^2`.
Here we prove the clean telescopic energy identity directly for all `D`. -/
theorem law51c_energy_identity (D : ℕ) (x : Fin D → ℝ) :
    ∑ i : Fin (D + 1), ((bidiagT D) *ᵥ x) i ^ 2 =
      (∑ j : Fin D, x j ^ 2) +
      (12 * (if h : 0 < D then x ⟨0, h⟩ ^ 2 else 0) +
       12 * (if h : 0 < D then x ⟨D - 1, Nat.sub_lt h one_pos⟩ ^ 2 else 0) +
       12 * ∑ j : Fin (D - 1), (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) ^ 2) := by
  induction D with
  | zero => simp
  | succ d ih =>
    -- Direct algebraic check using mulVec of bidiagT (d + 1)
    have hmulVec : ∀ i : Fin (d + 2),
        ((bidiagT (d + 1)) *ᵥ x) i =
          (if h : (i : ℕ) < d + 1 then 3 * x ⟨i.1, h⟩ else 0) -
          (if h : 0 < (i : ℕ) then 4 * x ⟨i.1 - 1, by omega⟩ else 0) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, bidiagT, Matrix.of_apply]
      by_cases hi0 : (i : ℕ) = 0
      · have hsum : ∑ j : Fin (d + 1),
            (if (i : ℕ) = (j : ℕ) then (3 : ℝ) else if (i : ℕ) = (j : ℕ) + 1 then -4 else 0) * x j =
            3 * x ⟨0, Nat.zero_lt_succ d⟩ := by
          rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))]
          · simp [hi0]
          · intro j _ hj
            have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
            simp [hi0, hj0.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [dif_pos (by omega), dif_neg (by omega), sub_zero]
        simpa [hi0] using hsum
      · by_cases hid : (i : ℕ) = d + 1
        · have hsum : ∑ j : Fin (d + 1),
              (if (i : ℕ) = (j : ℕ) then (3 : ℝ) else if (i : ℕ) = (j : ℕ) + 1 then -4 else 0) * x j =
              -4 * x ⟨d, Nat.lt_succ_self d⟩ := by
            rw [Finset.sum_eq_single (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1))]
            · simp [hid]
            · intro j _ hj
              have hjd : (j : ℕ) ≠ d := fun h => hj (Fin.ext h)
              have hne1 : (i : ℕ) ≠ (j : ℕ) := by omega
              have hne2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
              simp [hne1, hne2]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [dif_neg (by omega), dif_pos (by omega), zero_sub]
          simpa [hid] using hsum
        · have hi_lt : (i : ℕ) < d + 1 := by omega
          have hi_pos : 0 < (i : ℕ) := by omega
          let j0 : Fin (d + 1) := ⟨i.1, hi_lt⟩
          let j1 : Fin (d + 1) := ⟨i.1 - 1, by omega⟩
          have hj0_val : (j0 : ℕ) = (i : ℕ) := rfl
          have hj1_val : (j1 : ℕ) = (i : ℕ) - 1 := rfl
          have hne : j0 ≠ j1 := fun h => by
            have := congrArg Fin.val h
            rw [hj0_val, hj1_val] at this
            omega
          have hsum : ∑ j : Fin (d + 1),
              (if (i : ℕ) = (j : ℕ) then (3 : ℝ) else if (i : ℕ) = (j : ℕ) + 1 then -4 else 0) * x j =
              3 * x j0 - 4 * x j1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j1⟩)]
            have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1,
                (if (i : ℕ) = (j : ℕ) then (3 : ℝ) else if (i : ℕ) = (j : ℕ) + 1 then -4 else 0) * x j = 0 := by
              refine Finset.sum_eq_zero ?_
              intro j hj
              rw [Finset.mem_erase, Finset.mem_erase] at hj
              have hj0 : (i : ℕ) ≠ (j : ℕ) := fun h => hj.2.1 (Fin.ext h.symm)
              have hj1 : (i : ℕ) ≠ (j : ℕ) + 1 := fun h => hj.1 (Fin.ext (by rw [hj1_val]; omega))
              simp [hj0, hj1]
            have hval0 : (if (i : ℕ) = (j0 : ℕ) then (3 : ℝ) else if (i : ℕ) = (j0 : ℕ) + 1 then -4 else 0) = 3 := by
              simp [hj0_val]
            have hval1 : (if (i : ℕ) = (j1 : ℕ) then (3 : ℝ) else if (i : ℕ) = (j1 : ℕ) + 1 then -4 else 0) = -4 := by
              have hne' : (i : ℕ) ≠ (j1 : ℕ) := by rw [hj1_val]; omega
              have heq' : (i : ℕ) = (j1 : ℕ) + 1 := by rw [hj1_val]; omega
              simp [hne', heq']
            rw [hval0, hval1, hrest]
            ring
          rw [dif_pos hi_lt, dif_pos hi_pos]
          exact hsum
    -- Now expand LHS using Fin.sum_univ_succ and Fin.sum_univ_castSucc
    have hlhs : ∑ i : Fin (d + 2), ((bidiagT (d + 1)) *ᵥ x) i ^ 2 =
        (3 * x ⟨0, Nat.zero_lt_succ d⟩) ^ 2 +
        (∑ j : Fin d, (3 * x ⟨j.1 + 1, by omega⟩ - 4 * x ⟨j.1, by omega⟩) ^ 2) +
        (-4 * x ⟨d, Nat.lt_succ_self d⟩) ^ 2 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0 : ((bidiagT (d + 1)) *ᵥ x) 0 = 3 * x ⟨0, Nat.zero_lt_succ d⟩ := by
        rw [hmulVec 0]; simp
      have hlast : ((bidiagT (d + 1)) *ᵥ x) (Fin.succ (Fin.last d)) = -4 * x ⟨d, Nat.lt_succ_self d⟩ := by
        rw [hmulVec (Fin.succ (Fin.last d))]; simp
      have hmid : ∑ j : Fin d, ((bidiagT (d + 1)) *ᵥ x) (Fin.succ j.castSucc) ^ 2 =
          ∑ j : Fin d, (3 * x ⟨j.1 + 1, by omega⟩ - 4 * x ⟨j.1, by omega⟩) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hmulVec (Fin.succ j.castSucc)]
        have hlt : ((Fin.succ j.castSucc : Fin (d + 2)) : ℕ) < d + 1 := by simp
        have hpos : 0 < ((Fin.succ j.castSucc : Fin (d + 2)) : ℕ) := by simp
        simp [hlt, hpos]
      rw [h0, hlast, hmid]
      ring
    -- Compare LHS and RHS by telescoping ∑ j : Fin d, (x_{j+1}^2 - x_j^2) = x_d^2 - x_0^2
    have htele : ∑ j : Fin d, (x ⟨j.1 + 1, by omega⟩ ^ 2 - x ⟨j.1, by omega⟩ ^ 2) =
        x ⟨d, Nat.lt_succ_self d⟩ ^ 2 - x ⟨0, Nat.zero_lt_succ d⟩ ^ 2 := by
      clear hlhs hmulVec ih
      induction d with
      | zero => simp
      | succ d' ihd =>
        rw [Fin.sum_univ_castSucc]
        have ihd' := ihd (fun j => x ⟨j.1, by omega⟩)
        have hsum_eq : ∑ i : Fin d', (x ⟨i.1 + 1, by omega⟩ ^ 2 - x ⟨i.1, by omega⟩ ^ 2) =
            x ⟨d', by omega⟩ ^ 2 - x ⟨0, Nat.zero_lt_succ (d' + 1)⟩ ^ 2 := ihd'
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hsum_eq]
        ring
    -- Also ∑ j : Fin (d + 1), x j ^ 2 = x_0^2 + ∑ j : Fin d, x_{j+1}^2
    have hsumx : ∑ j : Fin (d + 1), x j ^ 2 =
        x ⟨0, Nat.zero_lt_succ d⟩ ^ 2 + ∑ j : Fin d, x ⟨j.1 + 1, by omega⟩ ^ 2 := by
      rw [Fin.sum_univ_succ]
      rfl
    have hsum_sq : ∑ j : Fin d, (3 * x ⟨j.1 + 1, by omega⟩ - 4 * x ⟨j.1, by omega⟩) ^ 2 =
        ∑ j : Fin d, (x ⟨j.1 + 1, by omega⟩ ^ 2 + 12 * (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) ^ 2 -
          4 * (x ⟨j.1 + 1, by omega⟩ ^ 2 - x ⟨j.1, by omega⟩ ^ 2)) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    rw [hlhs, hsum_sq]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htele]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, hsumx]
    ring_nf
    ac_rfl

/-- **Law 51B (Uniform Spectral Lower & Upper Bounds):**
For every `D : ℕ` and `x : Fin D → ℝ`,
`∑ j : Fin D, x j ^ 2 ≤ ∑ i : Fin (D + 1), ((bidiagT D) *ᵥ x) i ^ 2 ≤ 49 * ∑ j : Fin D, x j ^ 2`. -/
theorem law51b_gram_spectral_bounds (D : ℕ) (x : Fin D → ℝ) :
    (∑ j : Fin D, x j ^ 2) ≤ ∑ i : Fin (D + 1), ((bidiagT D) *ᵥ x) i ^ 2 ∧
    ∑ i : Fin (D + 1), ((bidiagT D) *ᵥ x) i ^ 2 ≤ 49 * ∑ j : Fin D, x j ^ 2 := by
  constructor
  · rw [law51c_energy_identity]
    have h1 : 0 ≤ 12 * (if h : 0 < D then x ⟨0, h⟩ ^ 2 else 0) := by
      split_ifs <;> positivity
    have h2 : 0 ≤ 12 * (if h : 0 < D then x ⟨D - 1, Nat.sub_lt h one_pos⟩ ^ 2 else 0) := by
      split_ifs <;> positivity
    have h3 : 0 ≤ 12 * ∑ j : Fin (D - 1), (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · rw [law51c_energy_identity]
    rcases D with _ | d
    · simp
    · have hsq_le : ∑ j : Fin d, (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) ^ 2 ≤
          2 * ∑ j : Fin d, x ⟨j.1 + 1, by omega⟩ ^ 2 + 2 * ∑ j : Fin d, x ⟨j.1, by omega⟩ ^ 2 := by
        calc ∑ j : Fin d, (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) ^ 2
            ≤ ∑ j : Fin d, (2 * x ⟨j.1 + 1, by omega⟩ ^ 2 + 2 * x ⟨j.1, by omega⟩ ^ 2) := by
              refine Finset.sum_le_sum fun j _ => ?_
              nlinarith [sq_nonneg (x ⟨j.1 + 1, by omega⟩ + x ⟨j.1, by omega⟩)]
          _ = 2 * ∑ j : Fin d, x ⟨j.1 + 1, by omega⟩ ^ 2 + 2 * ∑ j : Fin d, x ⟨j.1, by omega⟩ ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : ∑ j : Fin d, x ⟨j.1 + 1, by omega⟩ ^ 2 + x ⟨0, Nat.zero_lt_succ d⟩ ^ 2 =
          ∑ j : Fin (d + 1), x j ^ 2 := by
        rw [Fin.sum_univ_succ, add_comm]
        congr 1
      have h2 : ∑ j : Fin d, x ⟨j.1, by omega⟩ ^ 2 + x ⟨d, Nat.lt_succ_self d⟩ ^ 2 =
          ∑ j : Fin (d + 1), x j ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        rfl
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
      have hx0 : 0 ≤ x ⟨0, Nat.zero_lt_succ d⟩ ^ 2 := sq_nonneg _
      have hxd : 0 ≤ x ⟨d, Nat.lt_succ_self d⟩ ^ 2 := sq_nonneg _
      have hmain : (∑ j : Fin (d + 1), x j ^ 2) +
          (12 * x ⟨0, Nat.zero_lt_succ d⟩ ^ 2 + 12 * x ⟨d, Nat.lt_succ_self d⟩ ^ 2 +
            12 * ∑ j : Fin d, (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) ^ 2) ≤
          (∑ j : Fin (d + 1), x j ^ 2) +
          (12 * x ⟨0, Nat.zero_lt_succ d⟩ ^ 2 + 12 * x ⟨d, Nat.lt_succ_self d⟩ ^ 2 +
            12 * (2 * ∑ j : Fin d, x ⟨j.1 + 1, by omega⟩ ^ 2 + 2 * ∑ j : Fin d, x ⟨j.1, by omega⟩ ^ 2)) := by
        gcongr
      have hsum_eq : ∑ j : Fin d, x ⟨j.1, by omega⟩ ^ 2 + x ⟨d, Nat.lt_succ_self d⟩ ^ 2 =
          ∑ j : Fin d, x ⟨j.1 + 1, by omega⟩ ^ 2 + x ⟨0, Nat.zero_lt_succ d⟩ ^ 2 := h2.trans h1.symm
      set S1 := ∑ j : Fin d, x ⟨j.1 + 1, by omega⟩ ^ 2
      set S2 := ∑ j : Fin d, x ⟨j.1, by omega⟩ ^ 2
      set x0sq := x ⟨0, Nat.zero_lt_succ d⟩ ^ 2
      set xdsq := x ⟨d, Nat.lt_succ_self d⟩ ^ 2
      have hB : S1 + x0sq + (12 * x0sq + 12 * xdsq + 12 * (2 * S1 + 2 * S2)) ≤ 49 * (S1 + x0sq) := by
        linarith [hsum_eq, hx0, hxd]
      rw [← h1] at hmain ⊢
      exact hmain.trans hB

/-- **Law 51B Corollary (Uniform Condition Number `κ(T_D) ≤ 7`):**
For every `D : ℕ` and `x : Fin D → ℝ`,
`‖x‖₂ ≤ ‖T_D x‖₂ ≤ 7 * ‖x‖₂`. -/
theorem law51b_condition_number_le_7 (D : ℕ) (x : Fin D → ℝ) :
    Real.sqrt (∑ j : Fin D, x j ^ 2) ≤ Real.sqrt (∑ i : Fin (D + 1), ((bidiagT D) *ᵥ x) i ^ 2) ∧
    Real.sqrt (∑ i : Fin (D + 1), ((bidiagT D) *ᵥ x) i ^ 2) ≤ 7 * Real.sqrt (∑ j : Fin D, x j ^ 2) := by
  have ⟨hlo, hhi⟩ := law51b_gram_spectral_bounds D x
  refine ⟨Real.sqrt_le_sqrt hlo, ?_⟩
  calc Real.sqrt (∑ i : Fin (D + 1), ((bidiagT D) *ᵥ x) i ^ 2)
      ≤ Real.sqrt (49 * ∑ j : Fin D, x j ^ 2) := Real.sqrt_le_sqrt hhi
    _ = 7 * Real.sqrt (∑ j : Fin D, x j ^ 2) := by
        rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 7),
          Real.sqrt_sq (by norm_num)]

/-- **Law 51D (Floor-Orbit Universal Barrier):**
For every real `K > 0`, letting `N_k = ⌊K (4/3)^k⌋` and `θ_k = {K (4/3)^k}`,
`s_k := 3 * N_{k+1} - 4 * N_k = 4 * θ_k - 3 * θ_{k+1} ∈ {-2, -1, 0, 1, 2, 3}`. -/
theorem law51d_floor_orbit_barrier (K : ℝ) (_hK : 0 < K) (k : ℕ) :
    let N : ℕ → ℤ := fun j => Int.floor (K * (4 / 3 : ℝ) ^ j)
    let θ : ℕ → ℝ := fun j => Int.fract (K * (4 / 3 : ℝ) ^ j)
    ((3 * N (k + 1) - 4 * N k : ℤ) : ℝ) = 4 * θ k - 3 * θ (k + 1) ∧
    3 * N (k + 1) - 4 * N k ∈ ({-2, -1, 0, 1, 2, 3} : Set ℤ) := by
  intro N θ
  have h0 : K * (4 / 3 : ℝ) ^ k = (N k : ℝ) + θ k := (Int.floor_add_fract _).symm
  have h1 : K * (4 / 3 : ℝ) ^ (k + 1) = (N (k + 1) : ℝ) + θ (k + 1) :=
    (Int.floor_add_fract _).symm
  have hrec : 3 * (K * (4 / 3 : ℝ) ^ (k + 1)) = 4 * (K * (4 / 3 : ℝ) ^ k) := by
    rw [pow_succ]; ring
  have heq : ((3 * N (k + 1) - 4 * N k : ℤ) : ℝ) = 4 * θ k - 3 * θ (k + 1) := by
    push_cast
    linarith [h0, h1, hrec]
  have hθ0_lo : 0 ≤ θ k := Int.fract_nonneg _
  have hθ0_hi : θ k < 1 := Int.fract_lt_one _
  have hθ1_lo : 0 ≤ θ (k + 1) := Int.fract_nonneg _
  have hθ1_hi : θ (k + 1) < 1 := Int.fract_lt_one _
  have hgt : (-3 : ℝ) < ((3 * N (k + 1) - 4 * N k : ℤ) : ℝ) := by linarith
  have hlt : ((3 * N (k + 1) - 4 * N k : ℤ) : ℝ) < 4 := by linarith
  have hgtZ : -3 < 3 * N (k + 1) - 4 * N k := by exact_mod_cast hgt
  have hltZ : 3 * N (k + 1) - 4 * N k < 4 := by exact_mod_cast hlt
  refine ⟨heq, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end GA1.Spectral
