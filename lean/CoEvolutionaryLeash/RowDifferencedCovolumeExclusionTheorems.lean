import Mathlib

/-!
# GA-1 Row-Differenced & Single-Spike Covolume Exclusion Theorems (Module #53)

Kernel-verified Lean 4 formalization of the Round 13 row-differenced covolume exclusion
machinery for Benchmark B (`2 y_{t+1} = 3 y_t + ε_t`):

1. **Lemma 53.1 (`gram_det_le_prod_row_sq_norm`):**
   Hadamard inequality for real Gram matrices:
   `Matrix.det (A * Aᵀ) ≤ ∏ i : Fin L, ∑ j : Fin M, (A i j) ^ 2`.
2. **Lemma 53.2a (`gram_det_unit_triangular_eq`):**
   Invariance of Gram determinant under unimodular (`det U = 1`) left transformations:
   `Matrix.det ((U * A) * (U * A)ᵀ) = Matrix.det (A * Aᵀ)`.
3. **Lemma 53.2b (`gram_det_orth_proj_bound`):**
   Closed-form orthogonal-projection Gram determinant bound via unit upper-triangular
   projection onto pairwise orthogonal future rows `P i`.
4. **Theorem 53.3 (`asymptotic_gram_det_infinite_orbit_exclusion`):**
   Master bridge combining `orbit_infinitely_many_nonsingular_hankel` (Module #45) and
   `gram_det_covolume_exclusion` (Module #52) at `M = L + 2`: any orbit with
   `det (W_{L, L+2} W_{L, L+2}ᵀ) ≤ C * θ ^ L` (`θ < 16/9`) for all `L ≥ L₀` yields `False`.
5. **Theorem 53.4 (`direct_binary_variation_product_exclusion`):**
   Unit lower-triangular `U₁ = I - S⁻¹` exclusion in terms of sliding-window binary
   variation `V(i, i + L + 1)`.
6. **Theorem 53.5 (`gap_word_single_spike_unimodular_exclusion`):**
   Single-spike unimodular operator `U_K = (∑_{r=0}^{K-1} S^{-r})(I - S^{-(K+1)})` with
   `det U_K = 1`, exact single-spike row-norm identity on `{K, K+1}` gap words, and
   unconditional infinite-orbit exclusion when the sliding-window gap-transition product
   grows slower than `(16/9)^L`.
7. **Corollary (`gram_det_optimal_aspect_ratio_monotone`):**
   Monotonicity `det (A_trunc * A_truncᵀ) ≤ det (A * Aᵀ)` upon appending a column,
   confirming `M = L + 2` is the unique optimal aspect ratio for `gram_det_covolume_exclusion`.
-/

namespace RowDifferencedCovolumeExclusionTheorems

open scoped Matrix

/-! ## Section 0: Reused Standalone Machinery (Modules #45 & #52) -/

/-- The `d × d` rational Hankel matrix `W_{d, d}[i, j] = ε (i + j)`. -/
private def hankelMat (ε : ℕ → ℕ) (d : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of (fun i j => (ε (i.val + j.val) : ℚ))

/-- Frobenius Hankel persistence:
If `det(W_{d₀, d₀}) ≠ 0` and `∀ d > d₀, det(W_{d, d}) = 0`, then `ε` satisfies a global
order-`d₀` linear recurrence over `ℚ`:
`∃ α : Fin d₀ → ℚ, ∀ m, (ε (m + d₀) : ℚ) = ∑ j : Fin d₀, α j * (ε (m + j.val) : ℚ)`. -/
private theorem frobenius_hankel_persistence (ε : ℕ → ℕ) (d₀ : ℕ)
    (hdet0 : (hankelMat ε d₀).det ≠ 0)
    (hdet_gt : ∀ d > d₀, (hankelMat ε d).det = 0) :
    ∃ α : Fin d₀ → ℚ, ∀ m : ℕ,
      (ε (m + d₀) : ℚ) = ∑ j : Fin d₀, α j * (ε (m + j.val) : ℚ) := by
  let H₀ := hankelMat ε d₀
  have hunit : IsUnit H₀.det := isUnit_iff_ne_zero.mpr hdet0
  let v : Fin d₀ → ℚ := fun i => (ε (i.val + d₀) : ℚ)
  let α : Fin d₀ → ℚ := H₀⁻¹.mulVec v
  have hα_init : ∀ m < d₀, (ε (m + d₀) : ℚ) = ∑ j : Fin d₀, α j * (ε (m + j.val) : ℚ) := by
    intro m hm
    have hmul : H₀.mulVec α = v := by
      dsimp only [α]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H₀ hunit, Matrix.one_mulVec]
    have hi := congr_fun hmul ⟨m, hm⟩
    simp only [Matrix.mulVec, dotProduct, H₀, hankelMat, Matrix.of_apply, v] at hi
    rw [← hi]
    refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  refine ⟨α, ?_⟩
  by_contra hnot
  push Not at hnot
  let m := Nat.find hnot
  have hm_ne : (ε (m + d₀) : ℚ) ≠ ∑ j : Fin d₀, α j * (ε (m + j.val) : ℚ) := Nat.find_spec hnot
  have hm_min : ∀ t < m, (ε (t + d₀) : ℚ) = ∑ j : Fin d₀, α j * (ε (t + j.val) : ℚ) := by
    intro t ht
    have hlt := Nat.find_min hnot ht
    push Not at hlt
    exact hlt
  have hd₀_le : d₀ ≤ m := by
    by_contra hlt
    exact hm_ne (hα_init m (by omega))
  let Δ : ℚ := (ε (m + d₀) : ℚ) - ∑ j : Fin d₀, α j * (ε (m + j.val) : ℚ)
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hm_ne
  let H := hankelMat ε (m + 1)
  have hH_det : H.det = 0 := hdet_gt (m + 1) (by omega)
  -- Explicit unit lower-triangular matrix L_mat ∈ SL_{m+1}(ℚ)
  let L_mat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    Matrix.of (fun k r =>
      if k.val = r.val then 1
      else if h : d₀ ≤ k.val ∧ k.val - d₀ ≤ r.val ∧ r.val < k.val then
        -α ⟨r.val - (k.val - d₀), by omega⟩
      else 0)
  have hL_tri : L_mat.BlockTriangular OrderDual.toDual := by
    intro k r hkr
    have hlt : k.val < r.val := hkr
    simp only [L_mat, Matrix.of_apply]
    have hne : k.val ≠ r.val := by omega
    have hnot_cond : ¬ (d₀ ≤ k.val ∧ k.val - d₀ ≤ r.val ∧ r.val < k.val) := by omega
    simp only [hne, hnot_cond, ↓reduceIte, ↓reduceDIte]
  have hL_det : L_mat.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L_mat hL_tri]
    refine Finset.prod_eq_one (fun k _ => ?_)
    simp [L_mat]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := L_mat * H
  have hM_det_zero : M.det = 0 := by
    rw [Matrix.det_mul, hL_det, one_mul, hH_det]
  have hM_top : ∀ (k c : Fin (m + 1)), k.val < d₀ → M k c = (ε (k.val + c.val) : ℚ) := by
    intro k c hk
    simp only [M, Matrix.mul_apply, L_mat, H, hankelMat, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hr
      have hne : k.val ≠ r.val := fun h => hr (Fin.ext h.symm)
      have hnot_cond : ¬ (d₀ ≤ k.val ∧ k.val - d₀ ≤ r.val ∧ r.val < k.val) := by omega
      simp only [hne, hnot_cond, ↓reduceIte, ↓reduceDIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hM_bot : ∀ (k c : Fin (m + 1)), d₀ ≤ k.val →
      M k c = (ε (k.val + c.val) : ℚ) -
        ∑ j : Fin d₀, α j * (ε ((k.val - d₀ + c.val) + j.val) : ℚ) := by
    intro k c hk
    simp only [M, Matrix.mul_apply, L_mat, H, hankelMat, Matrix.of_apply]
    have hsplit : ∑ r : Fin (m + 1),
        (if k.val = r.val then (1 : ℚ)
         else if h : d₀ ≤ k.val ∧ k.val - d₀ ≤ r.val ∧ r.val < k.val then
           -α ⟨r.val - (k.val - d₀), by omega⟩
         else 0) * (ε (r.val + c.val) : ℚ) =
        (ε (k.val + c.val) : ℚ) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => k.val - d₀ ≤ r.val ∧ r.val < k.val),
          if h : k.val - d₀ ≤ r.val ∧ r.val < k.val then
            -(α ⟨r.val - (k.val - d₀), by omega⟩ * (ε (r.val + c.val) : ℚ))
          else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hdiag : (if k.val = k.val then (1 : ℚ)
          else if h : d₀ ≤ k.val ∧ k.val - d₀ ≤ k.val ∧ k.val < k.val then
            -α ⟨k.val - (k.val - d₀), by omega⟩
          else 0) * (ε (k.val + c.val) : ℚ) = (ε (k.val + c.val) : ℚ) := by simp
      rw [hdiag]
      congr 1
      have hsum_filt : ∑ r ∈ Finset.univ.erase k,
          (if k.val = r.val then (1 : ℚ)
           else if h : d₀ ≤ k.val ∧ k.val - d₀ ≤ r.val ∧ r.val < k.val then
             -α ⟨r.val - (k.val - d₀), by omega⟩
           else 0) * (ε (r.val + c.val) : ℚ) =
          ∑ r ∈ Finset.univ.erase k,
            if h : k.val - d₀ ≤ r.val ∧ r.val < k.val then
              -(α ⟨r.val - (k.val - d₀), by omega⟩ * (ε (r.val + c.val) : ℚ))
            else 0 := by
        refine Finset.sum_congr rfl (fun r hr => ?_)
        have hne : k.val ≠ r.val := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h.symm)
        simp only [hne, ↓reduceIte, hk, true_and]
        split_ifs <;> ring
      rw [hsum_filt]
      refine (Finset.sum_subset (fun r hr => ?_) (fun r _ hr => ?_)).symm
      · have h := (Finset.mem_filter.mp hr).2
        exact Finset.mem_erase.mpr ⟨fun h' => by subst h'; omega, Finset.mem_univ r⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [hr, ↓reduceDIte]
    rw [hsplit, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_bij (fun r hr => ⟨r.val - (k.val - d₀), by
        have h := (Finset.mem_filter.mp hr).2; omega⟩) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      have hv := congr_arg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro j _
      have hklt := k.isLt; have hjlt := j.isLt
      refine ⟨⟨k.val - d₀ + j.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · apply Fin.ext; dsimp only; omega
    · intro r hr
      have h := (Finset.mem_filter.mp hr).2
      have hidx : r.val + c.val = k.val - d₀ + c.val + (r.val - (k.val - d₀)) := by omega
      simp [h, hidx]
  -- Block decomposition Fin d₀ ⊕ Fin p ≃ Fin (m + 1)
  let p := m + 1 - d₀
  have hdp : d₀ + p = m + 1 := by omega
  let e : Fin d₀ ⊕ Fin p ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr hdp)
  let M_blk : Matrix (Fin d₀ ⊕ Fin p) (Fin d₀ ⊕ Fin p) ℚ := M.reindex e.symm e.symm
  have hMblk_det : M_blk.det = 0 := by
    rw [Matrix.det_reindex_self, hM_det_zero]
  let B_ur : Matrix (Fin d₀) (Fin p) ℚ :=
    Matrix.of (fun i j => M (e (Sum.inl i)) (e (Sum.inr j)))
  let D_lr : Matrix (Fin p) (Fin p) ℚ :=
    Matrix.of (fun i j => M (e (Sum.inr i)) (e (Sum.inr j)))
  have hMblk_eq : M_blk = Matrix.fromBlocks H₀ B_ur 0 D_lr := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · -- Top-left block = H₀
      simp only [M_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, H₀, hankelMat, Matrix.of_apply]
      have hei : (e (Sum.inl i)).val = i.val := by simp [e]
      have hej : (e (Sum.inl j)).val = j.val := by simp [e]
      rw [hM_top _ _ (by omega), hei, hej]
    · -- Top-right block = B_ur
      simp [M_blk, B_ur]
    · -- Bottom-left block = 0
      simp only [M_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hei : (e (Sum.inr i)).val = d₀ + i.val := by simp [e]
      have hej : (e (Sum.inl j)).val = j.val := by simp [e]
      rw [hM_bot _ _ (by omega), hei, hej]
      have ht_lt : i.val + j.val < m := by omega
      have hidx : d₀ + i.val + j.val = (i.val + j.val) + d₀ := by omega
      have hsub : d₀ + i.val - d₀ + j.val = i.val + j.val := by omega
      rw [hidx, hsub, hm_min (i.val + j.val) ht_lt, sub_self]
    · -- Bottom-right block = D_lr
      simp [M_blk, D_lr]
  rw [hMblk_eq, Matrix.det_fromBlocks_zero₂₁] at hMblk_det
  -- Show D_lr.det ≠ 0 by reversing rows via Fin.revPerm
  let D' : Matrix (Fin p) (Fin p) ℚ := D_lr.submatrix Fin.revPerm id
  have hD'_tri : D'.BlockTriangular id := by
    intro a b hab
    have hlt : b.val < a.val := hab
    simp only [D', Matrix.submatrix_apply, id_eq, D_lr, Matrix.of_apply]
    have hea : (e (Sum.inr (Fin.revPerm a))).val = d₀ + (p - 1 - a.val) := by
      simp [e, Fin.revPerm]; omega
    have heb : (e (Sum.inr b)).val = d₀ + b.val := by simp [e]
    rw [hM_bot _ _ (by omega), hea, heb]
    have ht_lt : d₀ + (p - 1 - a.val) + b.val < m := by omega
    have hidx : d₀ + (p - 1 - a.val) + (d₀ + b.val) = (d₀ + (p - 1 - a.val) + b.val) + d₀ := by omega
    have hsub : d₀ + (p - 1 - a.val) - d₀ + (d₀ + b.val) = d₀ + (p - 1 - a.val) + b.val := by omega
    rw [hidx, hsub, hm_min _ ht_lt, sub_self]
  have hD'_diag : ∀ a : Fin p, D' a a = Δ := by
    intro a
    simp only [D', Matrix.submatrix_apply, id_eq, D_lr, Matrix.of_apply]
    have hea : (e (Sum.inr (Fin.revPerm a))).val = d₀ + (p - 1 - a.val) := by
      simp [e, Fin.revPerm]; omega
    have heb : (e (Sum.inr a)).val = d₀ + a.val := by simp [e]
    rw [hM_bot _ _ (by omega), hea, heb]
    have hidx1 : d₀ + (p - 1 - a.val) + (d₀ + a.val) = m + d₀ := by omega
    have hidx2 : d₀ + (p - 1 - a.val) - d₀ + (d₀ + a.val) = m := by omega
    rw [hidx1, hidx2]
  have hD'_det : D'.det = Δ ^ p := by
    rw [Matrix.det_of_isUpperTriangular hD'_tri]
    simp only [hD'_diag, Finset.prod_const, Finset.card_fin]
  have hD'_perm : D'.det = (Equiv.Perm.sign (Fin.revPerm (n := p)) : ℚ) * D_lr.det := by
    simpa [D'] using Matrix.det_permute (Fin.revPerm (n := p)) D_lr
  have hD_det_ne : D_lr.det ≠ 0 := by
    intro hD0
    rw [hD0, mul_zero] at hD'_perm
    rw [hD'_det] at hD'_perm
    exact pow_ne_zero p hΔ_ne hD'_perm
  exact mul_ne_zero hdet0 hD_det_ne hMblk_det

/-! ### Private Helpers for Target 3b (Self-Contained Mirror of Sharpened Theorem C) -/

private lemma div_two_X_sub_three_linf_aux (P : Polynomial ℤ) (B : ℕ)
    (hQ : ∀ j, |((2 * Polynomial.X - Polynomial.C 3) * P).coeff j| ≤ (B : ℤ)) :
    ∀ j, |P.coeff j| ≤ (B : ℤ) := by
  have hcoeff0 : ((2 * Polynomial.X - Polynomial.C 3) * P).coeff 0 = -3 * P.coeff 0 := by
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, mul_zero, zero_sub, Polynomial.coeff_C_mul]; ring
  have hcoeff_succ : ∀ k, ((2 * Polynomial.X - Polynomial.C 3) * P).coeff (k + 1) =
      2 * P.coeff k - 3 * P.coeff (k + 1) := by
    intro k
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  intro j
  induction j with
  | zero =>
    have h0 := hQ 0
    rw [hcoeff0, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)] at h0
    have hnonneg : (0 : ℤ) ≤ |P.coeff 0| := abs_nonneg _
    omega
  | succ k ih =>
    have hk := hQ (k + 1)
    rw [hcoeff_succ k] at hk
    have h3 : 3 * |P.coeff (k + 1)| = |2 * P.coeff k - (2 * P.coeff k - 3 * P.coeff (k + 1))| := by
      have hring : 2 * P.coeff k - (2 * P.coeff k - 3 * P.coeff (k + 1)) = 3 * P.coeff (k + 1) := by ring
      rw [hring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)]
    have htri : |2 * P.coeff k - (2 * P.coeff k - 3 * P.coeff (k + 1))| ≤
        |2 * P.coeff k| + |2 * P.coeff k - 3 * P.coeff (k + 1)| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at htri
    omega

private def shiftDiffAux {s : ℕ} (q : Fin s → ℤ) : Fin (s + 1) → ℤ := fun i =>
  (if h1 : 0 < i.val then 2 * q ⟨i.val - 1, by omega⟩ else 0) -
  (if h2 : i.val < s then 3 * q ⟨i.val, h2⟩ else 0)

private lemma shiftDiffAux_sum {R : Type*} [CommRing R] {s : ℕ} (q : Fin s → ℤ) (f : ℕ → R) :
    ∑ i : Fin (s + 1), (shiftDiffAux q i : R) * f i.val =
      ∑ k : Fin s, (q k : R) * (2 * f (k.val + 1) - 3 * f k.val) := by
  have hsplit : ∑ i : Fin (s + 1), (shiftDiffAux q i : R) * f i.val =
      (∑ i : Fin (s + 1), (if h1 : 0 < i.val then 2 * (q ⟨i.val - 1, by omega⟩ : R) * f i.val else 0)) -
      (∑ i : Fin (s + 1), (if h2 : i.val < s then 3 * (q ⟨i.val, h2⟩ : R) * f i.val else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [shiftDiffAux]
    split_ifs <;> push_cast <;> ring
  rw [hsplit]
  have h1 : ∑ i : Fin (s + 1), (if h1 : 0 < i.val then 2 * (q ⟨i.val - 1, by omega⟩ : R) * f i.val else 0) =
      ∑ k : Fin s, 2 * (q k : R) * f (k.val + 1) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.succ_pos, ↓reduceDIte, Fin.eta]
  have h2 : ∑ i : Fin (s + 1), (if h2 : i.val < s then 3 * (q ⟨i.val, h2⟩ : R) * f i.val else 0) =
      ∑ k : Fin s, 3 * (q k : R) * f k.val := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.eta]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private lemma orbit_div_aux (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L r : ℕ) (c : Fin r → ℤ)
    (hker : ∀ j < L, ∑ i : Fin r, c i * (ε (i.val + j) : ℤ) = 0) :
    (2 : ℤ) ^ L * (∑ i : Fin r, c i * (y (i.val + L) : ℤ)) =
      (3 : ℤ) ^ L * (∑ i : Fin r, c i * (y i.val : ℤ)) ∧
    (2 : ℤ) ^ L ∣ (∑ i : Fin r, c i * (y i.val : ℤ)) := by
  have hmain : ∀ k ≤ L,
      (2 : ℤ) ^ k * (∑ i : Fin r, c i * (y (i.val + k) : ℤ)) =
        (3 : ℤ) ^ k * (∑ i : Fin r, c i * (y i.val : ℤ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < L := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hm)
      have hstep : 2 * (∑ i : Fin r, c i * (y (i.val + (m + 1)) : ℤ)) =
          3 * (∑ i : Fin r, c i * (y (i.val + m) : ℤ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hsum : ∑ i : Fin r, (2 : ℤ) * (c i * (y (i.val + (m + 1)) : ℤ)) =
            ∑ i : Fin r, (3 * (c i * (y (i.val + m) : ℤ)) + c i * (ε (i.val + m) : ℤ)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hr : (2 : ℤ) * y (i.val + m + 1) = 3 * y (i.val + m) + ε (i.val + m) := by
            exact_mod_cast hrec (i.val + m)
          have hadd : i.val + (m + 1) = i.val + m + 1 := by omega
          rw [hadd]
          calc (2 : ℤ) * (c i * y (i.val + m + 1)) = c i * (2 * y (i.val + m + 1)) := by ring
            _ = c i * (3 * y (i.val + m) + ε (i.val + m)) := by rw [hr]
            _ = 3 * (c i * y (i.val + m)) + c i * ε (i.val + m) := by ring
        rw [hsum, Finset.sum_add_distrib, hker m hm, add_zero]
      calc (2 : ℤ) ^ (m + 1) * (∑ i : Fin r, c i * (y (i.val + (m + 1)) : ℤ))
          = 2 ^ m * (2 * (∑ i : Fin r, c i * (y (i.val + (m + 1)) : ℤ))) := by rw [pow_succ]; ring
        _ = 2 ^ m * (3 * (∑ i : Fin r, c i * (y (i.val + m) : ℤ))) := by rw [hstep]
        _ = 3 * (2 ^ m * (∑ i : Fin r, c i * (y (i.val + m) : ℤ))) := by ring
        _ = 3 * (3 ^ m * (∑ i : Fin r, c i * (y i.val : ℤ))) := by rw [ih']
        _ = 3 ^ (m + 1) * (∑ i : Fin r, c i * (y i.val : ℤ)) := by rw [pow_succ]; ring
  have hL := hmain L le_rfl
  refine ⟨hL, ?_⟩
  have hdvd : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ L * (∑ i : Fin r, c i * (y i.val : ℤ)) := ⟨_, hL.symm⟩
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  exact h23.pow.dvd_of_dvd_mul_left hdvd

private lemma orbit_ub_aux (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1) (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) :
    ∀ t, 2 ^ t * (y t + 1) ≤ 3 ^ t * (y 0 + 1) := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    have hk := hrec k; have he := heps k
    have hstep : 2 * (y (k + 1) + 1) ≤ 3 * (y k + 1) := by omega
    calc 2 ^ (k + 1) * (y (k + 1) + 1) = 2 ^ k * (2 * (y (k + 1) + 1)) := by rw [pow_succ]; ring
      _ ≤ 2 ^ k * (3 * (y k + 1)) := Nat.mul_le_mul_left (2 ^ k) hstep
      _ = 3 * (2 ^ k * (y k + 1)) := by ring
      _ ≤ 3 * (3 ^ k * (y 0 + 1)) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (k + 1) * (y 0 + 1) := by rw [pow_succ]; ring

private lemma mahler_tail_aux (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1) (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) (hy0 : 1 ≤ y 0) :
    ∃ (α : ℝ) (R : ℕ → ℝ),
      1 ≤ α ∧ (∀ t, 0 ≤ R t ∧ R t ≤ 1) ∧
      (∀ t, (y t : ℝ) = (3 / 2 : ℝ) ^ t * α - R t) := by
  have hgeom : Summable (fun m : ℕ => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3 : ℝ)
  have hterm : ∀ t : ℕ, Summable (fun m : ℕ => (ε (t + m) : ℝ) / 3 * (2 / 3 : ℝ) ^ m) := by
    intro t
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hgeom
    have he : (ε (t + m) : ℝ) ≤ 1 := by exact_mod_cast heps (t + m)
    have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ m := by positivity
    nlinarith
  let R : ℕ → ℝ := fun t => ∑' m : ℕ, (ε (t + m) : ℝ) / 3 * (2 / 3 : ℝ) ^ m
  let α : ℝ := (y 0 : ℝ) + R 0
  have hR : ∀ t, 0 ≤ R t ∧ R t ≤ 1 := by
    intro t
    refine ⟨tsum_nonneg (fun m => by positivity), ?_⟩
    calc R t ≤ ∑' m : ℕ, (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ m := by
          refine (hterm t).tsum_le_tsum (fun m => ?_) hgeom
          have he : (ε (t + m) : ℝ) ≤ 1 := by exact_mod_cast heps (t + m)
          have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ m := by positivity
          nlinarith
      _ = (1 / 3 : ℝ) * ∑' m : ℕ, (2 / 3 : ℝ) ^ m := tsum_mul_left
      _ = (1 / 3 : ℝ) * (1 - (2 / 3 : ℝ))⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 1 := by norm_num
  have hα : 1 ≤ α := by
    have hy0' : (1 : ℝ) ≤ (y 0 : ℝ) := by exact_mod_cast hy0
    linarith [(hR 0).1]
  have hstep : ∀ t, R t = (ε t : ℝ) / 3 + (2 / 3 : ℝ) * R (t + 1) := by
    intro t
    dsimp only [R]
    rw [(hterm t).tsum_eq_zero_add]
    simp only [add_zero, pow_zero, mul_one]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    rw [show t + (m + 1) = t + 1 + m by omega, pow_succ]; ring
  have htail : ∀ t, (y t : ℝ) = (3 / 2 : ℝ) ^ t * α - R t := by
    intro t
    induction t with
    | zero => dsimp only [α]; simp
    | succ k ih =>
      have hr : (2 : ℝ) * y (k + 1) = 3 * y k + ε k := by exact_mod_cast hrec k
      have hRs := hstep k
      rw [pow_succ]; linarith
  exact ⟨α, R, hα, hR, htail⟩

private lemma shiftDiffAux_exists {s : ℕ} (c : Fin (s + 1) → ℤ)
    (hP : ∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val = 0) :
    ∃ q : Fin s → ℤ, shiftDiffAux q = c := by
  let A : Fin s → ℤ := fun k =>
    -(∑ j ∈ Finset.range (k.val + 1),
      (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 2 ^ (k.val - j) * 3 ^ j)
  let B : Fin s → ℤ := fun k =>
    ∑ j ∈ Finset.Ico (k.val + 1) (s + 1),
      (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 3 ^ (j - (k.val + 1)) * 2 ^ (s - j)
  have hAB : ∀ k : Fin s, (2 : ℤ) ^ (s - k.val) * A k = (3 : ℤ) ^ (k.val + 1) * B k := by
    intro k
    have hreal : ((2 : ℤ) ^ (s - k.val) * A k : ℝ) = ((3 : ℤ) ^ (k.val + 1) * B k : ℝ) := by
      have hscale : (2 : ℝ) ^ s * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) = 0 := by
        rw [hP, mul_zero]
      have hsum_eq : (2 : ℝ) ^ s * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) =
          ∑ j ∈ Finset.range (s + 1),
            (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j) := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [i.isLt, ↓reduceDIte, Fin.eta]
        have hi : i.val ≤ s := Nat.le_of_lt_succ i.isLt
        have hpow : (2 : ℝ) ^ s = 2 ^ (s - i.val) * 2 ^ i.val := by
          rw [← pow_add, Nat.sub_add_cancel hi]
        rw [div_pow, hpow]
        have h2i : (2 : ℝ) ^ i.val ≠ 0 := by positivity
        field_simp [h2i]
      rw [hsum_eq] at hscale
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun j => (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j))
        (show k.val + 1 ≤ s + 1 by omega)
      rw [hscale] at hsplit
      have hA_real : ((2 : ℤ) ^ (s - k.val) * A k : ℝ) =
          -(∑ j ∈ Finset.range (k.val + 1),
            (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j)) := by
        dsimp only [A]; push_cast; rw [mul_neg, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        have hexp : s - k.val + (k.val - j) = s - j := by omega
        split_ifs
        · calc (2 : ℝ) ^ (s - k.val) * ((c ⟨j, _⟩ : ℝ) * 2 ^ (k.val - j) * 3 ^ j)
              = (c ⟨j, _⟩ : ℝ) * 3 ^ j * (2 ^ (s - k.val) * 2 ^ (k.val - j)) := by ring
            _ = (c ⟨j, _⟩ : ℝ) * 3 ^ j * 2 ^ (s - j) := by rw [← pow_add, hexp]
        · ring
      have hB_real : ((3 : ℤ) ^ (k.val + 1) * B k : ℝ) =
          ∑ j ∈ Finset.Ico (k.val + 1) (s + 1),
            (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j) := by
        dsimp only [B]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_Ico] at hj
        have hexp : k.val + 1 + (j - (k.val + 1)) = j := by omega
        split_ifs
        · calc (3 : ℝ) ^ (k.val + 1) * ((c ⟨j, _⟩ : ℝ) * 3 ^ (j - (k.val + 1)) * 2 ^ (s - j))
              = (c ⟨j, _⟩ : ℝ) * (3 ^ (k.val + 1) * 3 ^ (j - (k.val + 1))) * 2 ^ (s - j) := by ring
            _ = (c ⟨j, _⟩ : ℝ) * 3 ^ j * 2 ^ (s - j) := by rw [← pow_add, hexp]
        · ring
      linarith
    exact_mod_cast hreal
  have hdvd : ∀ k : Fin s, (3 : ℤ) ^ (k.val + 1) ∣ A k := by
    intro k
    have h32 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
    have hcop : IsCoprime ((3 : ℤ) ^ (k.val + 1)) ((2 : ℤ) ^ (s - k.val)) :=
      (h32.pow_left (m := k.val + 1)).pow_right (n := s - k.val)
    exact hcop.dvd_of_dvd_mul_left ⟨B k, hAB k⟩
  let q : Fin s → ℤ := fun k => A k / (3 : ℤ) ^ (k.val + 1)
  have hq_mul : ∀ k : Fin s, (3 : ℤ) ^ (k.val + 1) * q k = A k := fun k =>
    Int.mul_ediv_cancel' (hdvd k)
  refine ⟨q, ?_⟩
  ext i
  dsimp only [shiftDiffAux]
  by_cases hi0 : i.val = 0
  · by_cases his : i.val < s
    · have hs0 : 0 < s := by omega
      simp only [hi0, lt_self_iff_false, hs0, ↓reduceDIte, zero_sub]
      have h0 := hq_mul ⟨0, hs0⟩
      have hA0 : A ⟨0, hs0⟩ = -c ⟨0, by omega⟩ := by dsimp only [A]; simp
      rw [show (⟨0, by omega⟩ : Fin (s + 1)) = i from Fin.ext hi0.symm] at hA0
      norm_num at h0; linarith
    · have hs0 : s = 0 := by omega
      simp only [hi0, hs0, lt_self_iff_false, ↓reduceDIte, sub_self]
      have hP0 : (c ⟨0, by omega⟩ : ℝ) = 0 := by subst hs0; simpa using hP
      rw [show (⟨0, by omega⟩ : Fin (s + 1)) = i from Fin.ext hi0.symm] at hP0
      have hc0 : c i = 0 := by exact_mod_cast hP0
      exact hc0.symm
  · have hpos : 0 < i.val := by omega
    by_cases his : i.val < s
    · simp only [hpos, his, ↓reduceDIte]
      have hcur := hq_mul ⟨i.val, his⟩
      have hprev := hq_mul ⟨i.val - 1, by omega⟩
      have hA_step : A ⟨i.val, his⟩ = 2 * A ⟨i.val - 1, by omega⟩ - c i * 3 ^ i.val := by
        dsimp only [A]
        rw [show i.val + 1 = (i.val - 1 + 1) + 1 by omega, Finset.sum_range_succ]
        have hlt : i.val - 1 + 1 < s + 1 := by omega
        have hsub : i.val - (i.val - 1 + 1) = 0 := by omega
        have hidx : (⟨i.val - 1 + 1, hlt⟩ : Fin (s + 1)) = i := Fin.ext (by dsimp only; omega)
        simp only [hlt, ↓reduceDIte, hsub, pow_zero, mul_one, hidx]
        have hsum_eq : ∑ j ∈ Finset.range (i.val - 1 + 1),
            (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 2 ^ (i.val - j) * 3 ^ j =
            2 * ∑ j ∈ Finset.range (i.val - 1 + 1),
            (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 2 ^ (i.val - 1 - j) * 3 ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [Finset.mem_range] at hj
          rw [show i.val - j = (i.val - 1 - j) + 1 by omega, pow_succ]; ring
        rw [hsum_eq, show i.val - 1 + 1 = i.val by omega]; ring
      rw [show i.val - 1 + 1 = i.val by omega] at hprev
      have h3i_ne : (3 : ℤ) ^ i.val ≠ 0 := by positivity
      have hmul : (3 : ℤ) ^ i.val * (2 * q ⟨i.val - 1, by omega⟩ - 3 * q ⟨i.val, his⟩) =
          (3 : ℤ) ^ i.val * c i := by
        rw [show (3 : ℤ) ^ (i.val + 1) = 3 * 3 ^ i.val by rw [pow_succ]; ring] at hcur; linarith
      exact mul_left_cancel₀ h3i_ne hmul
    · have his_eq : i.val = s := by omega
      simp only [hpos, his, ↓reduceDIte, sub_zero]
      have hprev := hq_mul ⟨i.val - 1, by omega⟩
      have hAB_last := hAB ⟨i.val - 1, by omega⟩
      rw [show i.val - 1 + 1 = s by omega, show s - (i.val - 1) = 1 by omega, pow_one] at hAB_last
      rw [show i.val - 1 + 1 = s by omega] at hprev
      have hB_last : B ⟨i.val - 1, by omega⟩ = c i := by
        dsimp only [B]
        rw [show i.val - 1 + 1 = s by omega, show Finset.Ico s (s + 1) = {s} by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega]
        simp only [Finset.sum_singleton, lt_add_one, ↓reduceDIte, Nat.sub_self, pow_zero, mul_one]
        congr 1; exact Fin.ext his_eq.symm
      rw [hB_last] at hAB_last
      have h3s_ne : (3 : ℤ) ^ s ≠ 0 := by positivity
      exact mul_left_cancel₀ h3s_ne (show (3 : ℤ) ^ s * (2 * q ⟨i.val - 1, by omega⟩) =
        (3 : ℤ) ^ s * c i by linarith)

private lemma shiftDiffAux_linf {s : ℕ} (q : Fin s → ℤ) (B : ℕ)
    (hc : ∀ i : Fin (s + 1), |shiftDiffAux q i| ≤ (B : ℤ)) :
    ∀ k : Fin s, |q k| ≤ (B : ℤ) := by
  let P : Polynomial ℤ := ∑ k : Fin s, Polynomial.C (q k) * Polynomial.X ^ k.val
  have hPcoeff : ∀ j : ℕ, P.coeff j = if h : j < s then q ⟨j, h⟩ else 0 := by
    intro j
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hj : j < s
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro k _ hne; simp [show j ≠ k.val from fun h => hne (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      simp [show j ≠ k.val from fun h => hj (h ▸ k.isLt)]
  have hQcoeff : ∀ j : ℕ, |((2 * Polynomial.X - Polynomial.C 3) * P).coeff j| ≤ (B : ℤ) := by
    intro j
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    cases j with
    | zero =>
      rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, zero_sub, Polynomial.coeff_C_mul, hPcoeff 0]
      have h0 := hc ⟨0, Nat.zero_lt_succ s⟩
      dsimp only [shiftDiffAux] at h0
      simp only [lt_self_iff_false, ↓reduceDIte, zero_sub] at h0
      split_ifs with hs
      · simp only [hs, ↓reduceDIte] at h0; simpa only [neg_mul] using h0
      · simp
    | succ m =>
      rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hPcoeff m, hPcoeff (m + 1)]
      by_cases hm : m + 1 < s + 1
      · have hstep := hc ⟨m + 1, hm⟩
        dsimp only [shiftDiffAux] at hstep
        simp only [Nat.succ_pos, Nat.add_sub_cancel, ↓reduceDIte] at hstep
        have hm' : m < s := by omega
        simp only [hm', ↓reduceDIte]
        split_ifs at hstep ⊢ <;> simpa using hstep
      · simp only [show ¬ (m < s) by omega, show ¬ (m + 1 < s) by omega, ↓reduceDIte]; simp
  have hbound := div_two_X_sub_three_linf_aux P B hQcoeff
  intro k
  have hk := hbound k.val
  rw [hPcoeff k.val] at hk
  simpa only [k.isLt, ↓reduceDIte, Fin.eta] using hk

private lemma sharpened_theorem_C_aux (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1) (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) (hy0 : 1 ≤ y 0)
    (L r : ℕ) (c : Fin r → ℤ) (B : ℕ)
    (hc_ne : c ≠ 0)
    (hker : ∀ j < L, ∑ i : Fin r, c i * (ε (i.val + j) : ℤ) = 0)
    (hB : ∀ i : Fin r, |c i| ≤ (B : ℤ)) :
    ∃ L' r' : ℕ, L ≤ L' ∧ 1 ≤ r' ∧ r' ≤ r ∧
      ((2 : ℤ) ^ (L' + (r' - 1)) ≤ (r' : ℤ) * B * 3 ^ (r' - 1) * (y 0 + 1) ∨
       (3 / 2 : ℝ) ^ L' ≤ (r' : ℝ) * B * 2 ^ (r' - 1)) := by
  induction r generalizing L with
  | zero => exact absurd (Subsingleton.elim _ _) hc_ne
  | succ s ih =>
    by_cases hZ0 : ∑ i : Fin (s + 1), c i * (y i.val : ℤ) ≠ 0
    · refine ⟨L, s + 1, le_rfl, Nat.succ_pos s, le_rfl, Or.inl ?_⟩
      have hdvd := (orbit_div_aux y ε hrec L (s + 1) c hker).2
      have hdvd_abs : (2 : ℤ) ^ L ∣ |∑ i : Fin (s + 1), c i * (y i.val : ℤ)| := by
        rcases le_or_gt 0 (∑ i : Fin (s + 1), c i * (y i.val : ℤ)) with h | h
        · rwa [abs_of_nonneg h]
        · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
      have h2L_le : (2 : ℤ) ^ L ≤ |∑ i : Fin (s + 1), c i * (y i.val : ℤ)| :=
        Int.le_of_dvd (abs_pos.mpr hZ0) hdvd_abs
      have hub := orbit_ub_aux y ε heps hrec
      have h2s_bound : ∀ i : Fin (s + 1), (2 : ℤ) ^ s * (y i.val : ℤ) ≤ 3 ^ s * (y 0 + 1) := by
        intro i
        have hi : i.val ≤ s := Nat.le_of_lt_succ i.isLt
        have h1 : 2 ^ s * y i.val ≤ 2 ^ s * (y i.val + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        have h2 : 2 ^ s * (y i.val + 1) = 2 ^ (s - i.val) * (2 ^ i.val * (y i.val + 1)) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
        have h3 : 2 ^ (s - i.val) * (2 ^ i.val * (y i.val + 1)) ≤
            3 ^ (s - i.val) * (3 ^ i.val * (y 0 + 1)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (hub i.val)
        have h4 : 3 ^ (s - i.val) * (3 ^ i.val * (y 0 + 1)) = 3 ^ s * (y 0 + 1) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
        exact_mod_cast (show 2 ^ s * y i.val ≤ 3 ^ s * (y 0 + 1) by omega)
      simp only [Nat.add_sub_cancel]
      calc (2 : ℤ) ^ (L + s) = 2 ^ s * 2 ^ L := by rw [pow_add, mul_comm]
        _ ≤ 2 ^ s * |∑ i : Fin (s + 1), c i * (y i.val : ℤ)| :=
            mul_le_mul_of_nonneg_left h2L_le (by positivity)
        _ ≤ 2 ^ s * ∑ i : Fin (s + 1), |c i * (y i.val : ℤ)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin (s + 1), (2 : ℤ) ^ s * (|c i| * (y i.val : ℤ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ y i.val)]
        _ ≤ ∑ _i : Fin (s + 1), (B : ℤ) * (3 ^ s * (y 0 + 1)) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            calc (2 : ℤ) ^ s * (|c i| * (y i.val : ℤ)) = |c i| * ((2 : ℤ) ^ s * (y i.val : ℤ)) := by ring
              _ ≤ (B : ℤ) * (3 ^ s * (y 0 + 1)) :=
                  mul_le_mul (hB i) (h2s_bound i) (by positivity) (by positivity)
        _ = ((s + 1 : ℕ) : ℤ) * B * 3 ^ s * (y 0 + 1) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    · push Not at hZ0
      by_cases hP : ∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val ≠ 0
      · refine ⟨L, s + 1, le_rfl, Nat.succ_pos s, le_rfl, Or.inr ?_⟩
        have hZL : ∑ i : Fin (s + 1), c i * (y (i.val + L) : ℤ) = 0 := by
          have hdiv := (orbit_div_aux y ε hrec L (s + 1) c hker).1
          rw [hZ0, mul_zero] at hdiv
          exact (mul_eq_zero.mp hdiv).resolve_left (by positivity)
        obtain ⟨α, R, hα, hR, htail⟩ := mahler_tail_aux y ε heps hrec hy0
        have hZL_real : ∑ i : Fin (s + 1), (c i : ℝ) * (y (i.val + L) : ℝ) = 0 := by exact_mod_cast hZL
        have hsplit : (3 / 2 : ℝ) ^ L * α * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) =
            ∑ i : Fin (s + 1), (c i : ℝ) * R (i.val + L) := by
          have h1 : ∑ i : Fin (s + 1), (c i : ℝ) * (y (i.val + L) : ℝ) =
              (3 / 2 : ℝ) ^ L * α * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) -
              ∑ i : Fin (s + 1), (c i : ℝ) * R (i.val + L) := by
            have hterm : ∀ i : Fin (s + 1), (c i : ℝ) * (y (i.val + L) : ℝ) =
                (3 / 2 : ℝ) ^ L * α * ((c i : ℝ) * (3 / 2 : ℝ) ^ i.val) -
                (c i : ℝ) * R (i.val + L) := by
              intro i; rw [htail (i.val + L), pow_add]; ring
            rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, ← Finset.mul_sum]
          linarith
        have hR_bound : |∑ i : Fin (s + 1), (c i : ℝ) * R (i.val + L)| ≤ ((s + 1 : ℕ) : ℝ) * B := by
          calc |∑ i : Fin (s + 1), (c i : ℝ) * R (i.val + L)|
              ≤ ∑ i : Fin (s + 1), |(c i : ℝ) * R (i.val + L)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin (s + 1), (B : ℝ) := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                rw [abs_mul, abs_of_nonneg (hR (i.val + L)).1]
                have hBi : |(c i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB i
                calc |(c i : ℝ)| * R (i.val + L) ≤ (B : ℝ) * 1 :=
                      mul_le_mul hBi (hR (i.val + L)).2 (hR (i.val + L)).1 (by positivity)
                  _ = (B : ℝ) := mul_one _
            _ = ((s + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        let M : ℤ := ∑ i : Fin (s + 1), c i * (3 ^ i.val * 2 ^ (s - i.val))
        have hM_cast : (M : ℝ) = (2 : ℝ) ^ s * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) := by
          rw [Finset.mul_sum]; push_cast [M]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi : i.val ≤ s := Nat.le_of_lt_succ i.isLt
          have hpow : (2 : ℝ) ^ s = 2 ^ (s - i.val) * 2 ^ i.val := by
            rw [← pow_add, Nat.sub_add_cancel hi]
          rw [div_pow, hpow]
          have h2i : (2 : ℝ) ^ i.val ≠ 0 := by positivity
          field_simp [h2i]
        have hM_ne : M ≠ 0 := by
          intro hM0
          have h0 : (M : ℝ) = 0 := by exact_mod_cast hM0
          rw [hM_cast] at h0
          exact hP ((mul_eq_zero.mp h0).resolve_left (by positivity))
        have h1_le_absM : (1 : ℝ) ≤ (2 : ℝ) ^ s * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| := by
          have h1 : (1 : ℝ) ≤ |(M : ℝ)| := by exact_mod_cast Int.one_le_abs hM_ne
          rwa [hM_cast, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s)] at h1
        have hstep1 : (3 / 2 : ℝ) ^ L * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| ≤
            ((s + 1 : ℕ) : ℝ) * B := by
          have hprod : (3 / 2 : ℝ) ^ L * α * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| ≤
              ((s + 1 : ℕ) : ℝ) * B := by
            have hpos : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ L * α := mul_nonneg (by positivity) (by linarith)
            calc (3 / 2 : ℝ) ^ L * α * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val|
                = |(3 / 2 : ℝ) ^ L * α * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val)| := by
                  rw [abs_mul, abs_of_nonneg hpos]
              _ = |∑ i : Fin (s + 1), (c i : ℝ) * R (i.val + L)| := by rw [hsplit]
              _ ≤ ((s + 1 : ℕ) : ℝ) * B := hR_bound
          have hle : (3 / 2 : ℝ) ^ L * 1 * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| ≤
              (3 / 2 : ℝ) ^ L * α * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| := by gcongr
          linarith
        simp only [Nat.add_sub_cancel]
        calc (3 / 2 : ℝ) ^ L = (3 / 2 : ℝ) ^ L * 1 := (mul_one _).symm
          _ ≤ (3 / 2 : ℝ) ^ L * ((2 : ℝ) ^ s * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val|) :=
              mul_le_mul_of_nonneg_left h1_le_absM (by positivity)
          _ = (2 : ℝ) ^ s * ((3 / 2 : ℝ) ^ L * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val|) := by ring
          _ ≤ (2 : ℝ) ^ s * (((s + 1 : ℕ) : ℝ) * B) := mul_le_mul_of_nonneg_left hstep1 (by positivity)
          _ = ((s + 1 : ℕ) : ℝ) * B * 2 ^ s := by ring
      · push Not at hP
        obtain ⟨q, hqc⟩ := shiftDiffAux_exists c hP
        have hq_ne : q ≠ 0 := by
          intro hq0; apply hc_ne; rw [← hqc, hq0]; ext i; simp [shiftDiffAux]
        have hZj : ∀ j, ∑ i : Fin (s + 1), c i * (y (i.val + j) : ℤ) =
            ∑ k : Fin s, q k * (ε (k.val + j) : ℤ) := by
          intro j
          rw [← hqc]
          have hs := shiftDiffAux_sum (R := ℤ) q (fun t => (y (t + j) : ℤ))
          simp only [Int.cast_id] at hs
          rw [hs]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have hr : (2 : ℤ) * y (k.val + j + 1) = 3 * y (k.val + j) + ε (k.val + j) := by
            exact_mod_cast hrec (k.val + j)
          rw [show k.val + 1 + j = k.val + j + 1 by omega]
          have hdiff : (2 : ℤ) * y (k.val + j + 1) - 3 * y (k.val + j) = ε (k.val + j) := by linarith
          rw [hdiff]
        have hq_ker : ∀ j < L + 1, ∑ k : Fin s, q k * (ε (k.val + j) : ℤ) = 0 := by
          intro j hj
          rw [← hZj j]
          have hdiv := (orbit_div_aux y ε hrec j (s + 1) c
            (fun m hm => hker m (by omega))).1
          rw [hZ0, mul_zero] at hdiv
          exact (mul_eq_zero.mp hdiv).resolve_left (by positivity)
        have hq_B : ∀ k : Fin s, |q k| ≤ (B : ℤ) :=
          shiftDiffAux_linf q B (by simpa [hqc] using hB)
        obtain ⟨L', r', hLle, hrpos, hrle, hbound⟩ := ih (L + 1) q hq_ne hq_ker hq_B
        exact ⟨L', r', by omega, hrpos, by omega, hbound⟩

private lemma three_halves_pow_ge_linear (n : ℕ) : (1 : ℝ) + (n : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hnonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith

/-- **Target 3b (`orbit_infinitely_many_nonsingular_hankel` — Theorem 3B):**
For every positive orbit `2 y_{t+1} = 3 y_t + ε_t` (`y 0 ≥ 1`, `ε t ≤ 1`), there exist
infinitely many nonsingular square Hankel minors: `∀ N, ∃ d ≥ N, det(W_{d, d}) ≠ 0`. -/
private theorem orbit_infinitely_many_nonsingular_hankel (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0) :
    ∀ N : ℕ, ∃ d ≥ N, (hankelMat ε d).det ≠ 0 := by
  intro N
  by_contra hnot
  push Not at hnot
  have hdet0 : (hankelMat ε 0).det ≠ 0 := by
    simp [hankelMat]
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    exact hdet0 (hnot 0 (by omega))
  let S : Finset ℕ := (Finset.range N).filter (fun d => (hankelMat ε d).det ≠ 0)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN_pos, hdet0⟩⟩
  let d₀ := S.max' hS_ne
  have hd₀_mem : d₀ ∈ S := Finset.max'_mem S hS_ne
  have hd₀_det : (hankelMat ε d₀).det ≠ 0 := (Finset.mem_filter.mp hd₀_mem).2
  have hd₀_gt : ∀ d > d₀, (hankelMat ε d).det = 0 := by
    intro d hd
    by_cases hlt : d < N
    · by_contra hne
      have hmem : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hne⟩
      have hle : d ≤ d₀ := Finset.le_max' S d hmem
      omega
    · exact hnot d (by omega)
  obtain ⟨α, hα⟩ := frobenius_hankel_persistence ε d₀ hd₀_det hd₀_gt
  -- Clear denominators of α : Fin d₀ → ℚ
  let D : ℕ := ∏ j : Fin d₀, (α j).den
  have hD_pos : 0 < D := Finset.prod_pos (fun j _ => (α j).pos)
  let c : Fin (d₀ + 1) → ℤ := fun i =>
    if h : i.val < d₀ then
      (α ⟨i.val, h⟩).num * ((D / (α ⟨i.val, h⟩).den : ℕ) : ℤ)
    else -(D : ℤ)
  have hc_ne : c ≠ 0 := by
    intro h0
    have hlast := congr_fun h0 (Fin.last d₀)
    simp only [c, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Pi.zero_apply] at hlast
    omega
  have hc_cast : ∀ j : Fin d₀, (c j.castSucc : ℚ) = (D : ℚ) * α j := by
    intro j
    simp only [c, Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
    have hdvd : (α j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hden_ne : ((α j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (α j).den_nz
    have hdiv : ((D / (α j).den : ℕ) : ℚ) * ((α j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Int.cast_mul, Int.cast_natCast]
    have hq : α j = ((α j).num : ℚ) / ((α j).den : ℚ) := (Rat.num_div_den (α j)).symm
    conv_rhs => rw [hq]
    field_simp [hden_ne]
    rw [mul_comm ((α j).num : ℚ) (D : ℚ), ← hdiv]
    ring
  have hc_ker : ∀ m : ℕ, ∑ i : Fin (d₀ + 1), c i * (ε (i.val + m) : ℤ) = 0 := by
    intro m
    have hQ : (∑ i : Fin (d₀ + 1), (c i : ℚ) * (ε (i.val + m) : ℚ)) = 0 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (c (Fin.last d₀) : ℚ) = -(D : ℚ) := by
        simp [c]
      rw [hlast, Fin.val_last]
      have hsum : ∑ j : Fin d₀, (c j.castSucc : ℚ) * (ε (j.castSucc.val + m) : ℚ) =
          (D : ℚ) * ∑ j : Fin d₀, α j * (ε (m + j.val) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hc_cast j, Fin.val_castSucc, Nat.add_comm j.val m]
        ring
      rw [hsum, ← hα m, Nat.add_comm d₀ m]
      ring
    exact_mod_cast hQ
  let B : ℕ := ∑ i : Fin (d₀ + 1), (c i).natAbs
  have hB : ∀ i : Fin (d₀ + 1), |c i| ≤ (B : ℤ) := by
    intro i
    have hle : (c i).natAbs ≤ B :=
      Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have habs : |c i| = ((c i).natAbs : ℤ) := Int.abs_eq_natAbs (c i)
    rw [habs]
    exact_mod_cast hle
  -- Choose L large enough to contradict both branches of Sharpened Theorem C
  let M_ub : ℕ := (d₀ + 1) * B * 3 ^ d₀ * (y 0 + 1)
  let L : ℕ := 2 * (M_ub + 1) + 2
  obtain ⟨L', r', hLle, hrpos, hrle, hbound⟩ :=
    sharpened_theorem_C_aux y ε heps hrec hy0 L (d₀ + 1) c B hc_ne
      (fun j _ => hc_ker j) hB
  rcases hbound with hbr1 | hbr2
  · have h2L_le : (2 : ℤ) ^ L ≤ (2 : ℤ) ^ (L' + (r' - 1)) := by
      gcongr; norm_num; omega
    have hrhs_le : (r' : ℤ) * B * 3 ^ (r' - 1) * (y 0 + 1) ≤ (M_ub : ℤ) := by
      have h1 : r' ≤ d₀ + 1 := hrle
      have h2 : 3 ^ (r' - 1) ≤ 3 ^ d₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hnat : r' * B * 3 ^ (r' - 1) * (y 0 + 1) ≤ (d₀ + 1) * B * 3 ^ d₀ * (y 0 + 1) := by
        gcongr
      exact_mod_cast hnat
    have hL_lt : (L : ℤ) < (2 : ℤ) ^ L := by exact_mod_cast Nat.lt_two_pow_self
    omega
  · have hpow_le : (3 / 2 : ℝ) ^ L ≤ (3 / 2 : ℝ) ^ L' :=
      pow_le_pow_right₀ (by norm_num) hLle
    have hlin : (1 : ℝ) + (L : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ L := three_halves_pow_ge_linear L
    have hrhs_le : (r' : ℝ) * B * 2 ^ (r' - 1) ≤ (M_ub : ℝ) := by
      have h1 : r' ≤ d₀ + 1 := hrle
      have h2 : 2 ^ (r' - 1) ≤ 3 ^ d₀ := by
        calc 2 ^ (r' - 1) ≤ 3 ^ (r' - 1) := Nat.pow_le_pow_left (by norm_num) _
          _ ≤ 3 ^ d₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hnat : r' * B * 2 ^ (r' - 1) ≤ (d₀ + 1) * B * 3 ^ d₀ * (y 0 + 1) := by
        calc r' * B * 2 ^ (r' - 1) ≤ (d₀ + 1) * B * 3 ^ d₀ := by gcongr
          _ = (d₀ + 1) * B * 3 ^ d₀ * 1 := (mul_one _).symm
          _ ≤ (d₀ + 1) * B * 3 ^ d₀ * (y 0 + 1) := by gcongr; omega
      exact_mod_cast hnat
    have hL_cast : (L : ℝ) = 2 * ((M_ub : ℝ) + 1) + 2 := by
      dsimp only [L]; push_cast; ring
    linarith


private lemma dvd_abs_of_dvd {a b : ℤ} (h : a ∣ b) : a ∣ |b| := by
  rcases le_total 0 b with hb | hb
  · rwa [abs_of_nonneg hb]
  · rw [abs_of_nonpos hb]
    exact dvd_neg.mpr h

private lemma det_map_intCast {n : ℕ} {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix.det (A.map (Int.cast : ℤ → R)) = ((Matrix.det A : ℤ) : R) := by
  rw [Matrix.det_apply, Matrix.det_apply, Int.cast_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp [Units.smul_def, zsmul_eq_mul, Int.cast_prod]

/-- Positive orbit lower bound `1 ≤ y t`. -/
private lemma orbit_pos (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) (hy0 : 1 ≤ y 0) :
    ∀ t, 1 ≤ y t := by
  intro t
  induction t with
  | zero => exact hy0
  | succ k ih =>
    have hk := hrec k
    omega

/-- Strict monotonicity of any positive `3/2`-orbit. -/
private lemma orbit_strictMono (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) (hy0 : 1 ≤ y 0) :
    StrictMono y :=
  strictMono_nat_of_lt_succ (fun t => by
    have hk := hrec t
    have hpt := orbit_pos y ε hrec hy0 t
    omega)

/-- Elementary Archimedean upper bound `y t + 1 ≤ (3/2)^t * (y 0 + 1)`. -/
private lemma orbit_upper_bound (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) (heps : ∀ t, ε t ≤ 1) :
    ∀ t, (y t : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ t * ((y 0 : ℝ) + 1) := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    have hstep : (y (k + 1) : ℝ) + 1 ≤ (3 / 2 : ℝ) * ((y k : ℝ) + 1) := by
      have hr : (2 : ℝ) * (y (k + 1) : ℝ) = 3 * (y k : ℝ) + (ε k : ℝ) := by
        exact_mod_cast hrec k
      have he : (ε k : ℝ) ≤ 1 := by exact_mod_cast heps k
      linarith
    calc (y (k + 1) : ℝ) + 1
        ≤ (3 / 2 : ℝ) * ((y k : ℝ) + 1) := hstep
      _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * ((y 0 : ℝ) + 1)) := by gcongr
      _ = (3 / 2 : ℝ) ^ (k + 1) * ((y 0 : ℝ) + 1) := by rw [pow_succ]; ring

/-- Elementary Archimedean lower bound `(3/2)^t * y 0 ≤ y t`. -/
private lemma orbit_lower_bound (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) :
    ∀ t, (3 / 2 : ℝ) ^ t * (y 0 : ℝ) ≤ (y t : ℝ) := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    have hr : (2 : ℝ) * (y (k + 1) : ℝ) = 3 * (y k : ℝ) + (ε k : ℝ) := by
      exact_mod_cast hrec k
    have he : (0 : ℝ) ≤ (ε k : ℝ) := Nat.cast_nonneg _
    have hstep : (3 / 2 : ℝ) * (y k : ℝ) ≤ (y (k + 1) : ℝ) := by linarith
    calc (3 / 2 : ℝ) ^ (k + 1) * (y 0 : ℝ)
        = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * (y 0 : ℝ)) := by rw [pow_succ]; ring
      _ ≤ (3 / 2 : ℝ) * (y k : ℝ) := by gcongr
      _ ≤ (y (k + 1) : ℝ) := hstep

/-- Exact geometric sum `∑ j : Fin (r + 1), (3 / 2 : ℝ) ^ (a + j.1) < 3 * (3 / 2 : ℝ) ^ (a + r)`. -/
private lemma geom_sum_three_halves_lt (a r : ℕ) :
    ∑ j : Fin (r + 1), (3 / 2 : ℝ) ^ (a + j.1) < 3 * (3 / 2 : ℝ) ^ (a + r) := by
  have hbase : ∑ j : Fin (r + 1), (3 / 2 : ℝ) ^ j.1 = 3 * (3 / 2 : ℝ) ^ r - 2 := by
    induction r with
    | zero => norm_num
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      ring
  have hfactor : ∑ j : Fin (r + 1), (3 / 2 : ℝ) ^ (a + j.1) =
      (3 / 2 : ℝ) ^ a * ∑ j : Fin (r + 1), (3 / 2 : ℝ) ^ j.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by rw [pow_add])
  rw [hfactor, hbase, pow_add]
  have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ a := by positivity
  nlinarith

/-- Core `2^L` divisibility and recurrence for any kernel vector `v` of `W_{L, N}^{(a)}`. -/
private lemma kernel_Z_recurrence_and_dvd (y ε : ℕ → ℕ) (a N L : ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (v : Fin N → ℤ)
    (hv_ker : ∀ m < L, ∑ j : Fin N, (ε (a + m + j.1) : ℤ) * v j = 0) :
    (∀ k ≤ L, (2 : ℤ) ^ k * (∑ j : Fin N, (y (a + k + j.1) : ℤ) * v j) =
      (3 : ℤ) ^ k * (∑ j : Fin N, (y (a + j.1) : ℤ) * v j)) ∧
    (2 : ℤ) ^ L ∣ (∑ j : Fin N, (y (a + j.1) : ℤ) * v j) := by
  have hmain : ∀ k ≤ L,
      (2 : ℤ) ^ k * (∑ j : Fin N, (y (a + k + j.1) : ℤ) * v j) =
        (3 : ℤ) ^ k * (∑ j : Fin N, (y (a + j.1) : ℤ) * v j) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < L := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hm)
      have hstep : (2 : ℤ) * (∑ j : Fin N, (y (a + (m + 1) + j.1) : ℤ) * v j) =
          3 * (∑ j : Fin N, (y (a + m + j.1) : ℤ) * v j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hker_m := hv_ker m hm
        have hsum_eq : ∑ j : Fin N, (2 : ℤ) * ((y (a + (m + 1) + j.1) : ℤ) * v j) =
            ∑ j : Fin N, (3 * ((y (a + m + j.1) : ℤ) * v j) + (ε (a + m + j.1) : ℤ) * v j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hidx : a + (m + 1) + j.1 = a + m + j.1 + 1 := by omega
          have hr : (2 : ℤ) * (y (a + m + j.1 + 1) : ℤ) =
              3 * (y (a + m + j.1) : ℤ) + (ε (a + m + j.1) : ℤ) := by
            exact_mod_cast hrec (a + m + j.1)
          rw [hidx]
          linear_combination v j * hr
        rw [hsum_eq, Finset.sum_add_distrib, hker_m, add_zero]
      calc (2 : ℤ) ^ (m + 1) * (∑ j : Fin N, (y (a + (m + 1) + j.1) : ℤ) * v j)
          = (2 : ℤ) ^ m * ((2 : ℤ) * (∑ j : Fin N, (y (a + (m + 1) + j.1) : ℤ) * v j)) := by
            rw [pow_succ]; ring
        _ = (2 : ℤ) ^ m * (3 * (∑ j : Fin N, (y (a + m + j.1) : ℤ) * v j)) := by rw [hstep]
        _ = 3 * ((2 : ℤ) ^ m * (∑ j : Fin N, (y (a + m + j.1) : ℤ) * v j)) := by ring
        _ = 3 * ((3 : ℤ) ^ m * (∑ j : Fin N, (y (a + j.1) : ℤ) * v j)) := by rw [ih']
        _ = (3 : ℤ) ^ (m + 1) * (∑ j : Fin N, (y (a + j.1) : ℤ) * v j) := by rw [pow_succ]; ring
  refine ⟨hmain, ?_⟩
  have hdvd : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ L * (∑ j : Fin N, (y (a + j.1) : ℤ) * v j) :=
    ⟨_, (hmain L le_rfl).symm⟩
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  have hcop : IsCoprime ((2 : ℤ) ^ L) ((3 : ℤ) ^ L) :=
    (h23.pow_left (m := L)).pow_right (n := L)
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Dominance bound forces `Z_0^{(a)}(v) = 0` and `Z_L^{(a)}(v) = 0`. -/

private lemma orbit_l2_sq_upper_bound (y ε : ℕ → ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1) :
    5 * (∑ j : Fin M, (y j.1 : ℝ) ^ 2) <
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  clear hM
  simp only [Nat.add_sub_cancel]
  have hgeom : ∑ j : Fin (K + 1), (9 / 4 : ℝ) ^ j.1 = (9 / 5 : ℝ) * (9 / 4 : ℝ) ^ K - 4 / 5 := by
    induction K with
    | zero => norm_num
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      ring
  have hsum_le : ∑ j : Fin (K + 1), (y j.1 : ℝ) ^ 2 ≤
      ((y 0 : ℝ) + 1) ^ 2 * ∑ j : Fin (K + 1), (9 / 4 : ℝ) ^ j.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hy_ub : (y j.1 : ℝ) ≤ (3 / 2 : ℝ) ^ j.1 * ((y 0 : ℝ) + 1) := by
      have h := orbit_upper_bound y ε hrec heps j.1
      linarith
    have hsq : (y j.1 : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) ^ j.1 * ((y 0 : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hy_ub 2
    have hpow : ((3 / 2 : ℝ) ^ j.1 * ((y 0 : ℝ) + 1)) ^ 2 =
        ((y 0 : ℝ) + 1) ^ 2 * (9 / 4 : ℝ) ^ j.1 := by
      rw [mul_pow, ← pow_mul, mul_comm j.1 2, pow_mul]
      norm_num
      ring
    linarith
  have hpow94 : (9 / 4 : ℝ) ^ K = (3 / 2 : ℝ) ^ (2 * K) := by
    rw [pow_mul]
    norm_num
  have hy0_pos : (0 : ℝ) < ((y 0 : ℝ) + 1) ^ 2 := by positivity
  rw [hgeom, hpow94] at hsum_le
  nlinarith

/-- Positive definiteness of the real Gram matrix `B_R * B_Rᵀ` when rows of `B_R` are
linearly independent over `ℝ`. -/
private lemma gram_posDef_of_linearIndependent {d M : ℕ}
    (B : Matrix (Fin d) (Fin M) ℝ)
    (hind : LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => B i j)) :
    (B * Bᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  · intro x hx
    have hquad : star x ⬝ᵥ (B * Bᵀ) *ᵥ x = ∑ j : Fin M, (∑ i : Fin d, x i * B i j) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
      calc ∑ i : Fin d, x i * ∑ k : Fin d, (∑ j : Fin M, B i j * B k j) * x k
          = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin M, x i * B i j * (x k * B k j) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ j : Fin M, ∑ i : Fin d, ∑ k : Fin d, x i * B i j * (x k * B k j) := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2
              ext k
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
        _ = ∑ j : Fin M, (∑ i : Fin d, x i * B i j) * (∑ k : Fin d, x k * B k j) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [hquad]
    have hne : (fun j : Fin M => ∑ i : Fin d, x i * B i j) ≠ 0 := by
      intro h0
      apply hx
      ext i
      exact Fintype.linearIndependent_iff.mp hind x (by
        ext j
        have hj := congr_fun h0 j
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj) i
    obtain ⟨j0, hj0⟩ : ∃ j : Fin M, ∑ i : Fin d, x i * B i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j0, Finset.mem_univ _, sq_pos_of_ne_zero hj0⟩

/-- Unimodular Euclidean row reduction: given `B : Matrix (Fin d) (Fin M) ℤ` (`1 ≤ d`) with
linearly independent rows in `ker(W_{L, M})` and `∃ k, Z_0(row k) ≠ 0`, there exists
`B' : Matrix (Fin d) (Fin M) ℤ` with the exact same Gram determinant, linearly independent rows
in `ker(W_{L, M})`, `Z_0(row i) = 0` for all `i < d - 1`, and `Z_0(row (d - 1)) ≠ 0`. -/
private lemma unimodular_Z0_reduction (y ε : ℕ → ℕ) (L M d : ℕ) (hd : 1 ≤ d)
    (B : Matrix (Fin d) (Fin M) ℤ)
    (hind : LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B i j : ℝ)))
    (hker : ∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B k j = 0)
    (hZ0_ne : ∃ k : Fin d, ∑ j : Fin M, (y j.1 : ℤ) * B k j ≠ 0) :
    ∃ B' : Matrix (Fin d) (Fin M) ℤ,
      Matrix.det (B' * B'ᵀ) = Matrix.det (B * Bᵀ) ∧
      LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B' i j : ℝ)) ∧
      (∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B' k j = 0) ∧
      (∀ i : Fin d, i.1 + 1 < d → ∑ j : Fin M, (y j.1 : ℤ) * B' i j = 0) ∧
      ∑ j : Fin M, (y j.1 : ℤ) * B' ⟨d - 1, by omega⟩ j ≠ 0 := by
  -- Strong induction on N = ∑ i, |Z_0(row i)|
  suffices hmain : ∀ N : ℕ, ∀ B : Matrix (Fin d) (Fin M) ℤ,
      (∑ i : Fin d, (∑ j : Fin M, (y j.1 : ℤ) * B i j).natAbs) = N →
      LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B i j : ℝ)) →
      (∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B k j = 0) →
      (∃ k : Fin d, ∑ j : Fin M, (y j.1 : ℤ) * B k j ≠ 0) →
      ∃ B' : Matrix (Fin d) (Fin M) ℤ,
        Matrix.det (B' * B'ᵀ) = Matrix.det (B * Bᵀ) ∧
        LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B' i j : ℝ)) ∧
        (∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B' k j = 0) ∧
        (∀ i : Fin d, i.1 + 1 < d → ∑ j : Fin M, (y j.1 : ℤ) * B' i j = 0) ∧
        ∑ j : Fin M, (y j.1 : ℤ) * B' ⟨d - 1, by omega⟩ j ≠ 0 by
    exact hmain _ B rfl hind hker hZ0_ne
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro B hN hind hker hZ0_ne
    let z : Fin d → ℤ := fun i => ∑ j : Fin M, (y j.1 : ℤ) * B i j
    by_cases htwo : ∃ i j : Fin d, i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0
    · -- Two distinct nonzero entries: apply elementary row operation row j += s * row i
      obtain ⟨i0, j0, hne0, hi0, hj0⟩ := htwo
      -- Choose (i, j) with |z i| ≤ |z j|
      obtain ⟨i, j, hne, hi, hj, hle⟩ :
          ∃ i j : Fin d, i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0 ∧ (z i).natAbs ≤ (z j).natAbs := by
        by_cases h : (z i0).natAbs ≤ (z j0).natAbs
        · exact ⟨i0, j0, hne0, hi0, hj0, h⟩
        · exact ⟨j0, i0, hne0.symm, hj0, hi0, by omega⟩
      let s : ℤ := if (0 < z i ∧ 0 < z j) ∨ (z i < 0 ∧ z j < 0) then -1 else 1
      let E : Matrix (Fin d) (Fin d) ℤ := Matrix.transvection j i s
      let B1 : Matrix (Fin d) (Fin M) ℤ := E * B
      have hdetE : Matrix.det E = 1 := Matrix.det_transvection_of_ne j i hne.symm s
      have hB1_row : ∀ k : Fin d, ∀ col : Fin M,
          B1 k col = if k = j then B j col + s * B i col else B k col := by
        intro k col
        change (Matrix.transvection j i s * B) k col = _
        rw [Matrix.transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
        by_cases hkj : k = j
        · rw [hkj]
          simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp [Matrix.single]
          · intro l _ hl
            simp [Matrix.single, hl.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hkj, ↓reduceIte]
          have hzero : ∑ x : Fin d, (Matrix.single j i s) k x * B x col = 0 := by
            refine Finset.sum_eq_zero (fun x _ => by simp [Matrix.single, Ne.symm hkj])
          rw [hzero, add_zero]
      have hdet1 : Matrix.det (B1 * B1ᵀ) = Matrix.det (B * Bᵀ) := by
        have hEq : B1 * B1ᵀ = E * (B * Bᵀ) * Eᵀ := by
          dsimp only [B1]
          rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        rw [hEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetE, one_mul, mul_one]
      have hind1 : LinearIndependent ℝ (fun k : Fin d => fun col : Fin M => (B1 k col : ℝ)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc' : ∑ k : Fin d, (if k = i then c i + (s : ℝ) * c j else c k) •
            (fun col : Fin M => (B k col : ℝ)) = 0 := by
          ext col
          have hcol := congr_fun hc col
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol ⊢
          rw [← hcol]
          have hsub : ∑ k : Fin d, (if k = i then c i + (s : ℝ) * c j else c k) * (B k col : ℝ) =
              ∑ k : Fin d, c k * (B1 k col : ℝ) := by
            -- Split both sums on k = i and k = j
            have h1 : ∀ k : Fin d, c k * (B1 k col : ℝ) =
                c k * (B k col : ℝ) + (if k = j then (s : ℝ) * c j * (B i col : ℝ) else 0) := by
              intro k
              rw [hB1_row k col]
              by_cases hkj : k = j
              · subst hkj; push_cast; simp; ring
              · simp [hkj]
            have h2 : ∀ k : Fin d, (if k = i then c i + (s : ℝ) * c j else c k) * (B k col : ℝ) =
                c k * (B k col : ℝ) + (if k = i then (s : ℝ) * c j * (B i col : ℝ) else 0) := by
              intro k
              by_cases hki : k = i
              · subst hki; simp; ring
              · simp [hki]
            simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
          exact hsub
        have hzero := Fintype.linearIndependent_iff.mp hind _ hc'
        intro k
        by_cases hki : k = i
        · rw [hki]
          have hj0' := hzero j
          simp only [hne.symm, ↓reduceIte] at hj0'
          have hi0' := hzero i
          simp only [↓reduceIte, hj0', mul_zero, add_zero] at hi0'
          exact hi0'
        · have hk0 := hzero k
          simpa [hki] using hk0
      have hker1 : ∀ k : Fin d, ∀ m < L, ∑ col : Fin M, (ε (m + col.1) : ℤ) * B1 k col = 0 := by
        intro k m hm
        by_cases hkj : k = j
        · rw [hkj]
          have hsum : ∑ col : Fin M, (ε (m + col.1) : ℤ) * B1 j col =
              (∑ col : Fin M, (ε (m + col.1) : ℤ) * B j col) +
              s * (∑ col : Fin M, (ε (m + col.1) : ℤ) * B i col) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun col _ => by rw [hB1_row j col]; simp; ring)
          rw [hsum, hker j m hm, hker i m hm, mul_zero, add_zero]
        · refine (Finset.sum_congr rfl (fun col _ => by rw [hB1_row k col]; simp [hkj])).trans
            (hker k m hm)
      have hz1 : ∀ k : Fin d, ∑ col : Fin M, (y col.1 : ℤ) * B1 k col =
          if k = j then z j + s * z i else z k := by
        intro k
        by_cases hkj : k = j
        · rw [hkj]
          simp only [↓reduceIte]
          calc ∑ col : Fin M, (y col.1 : ℤ) * B1 j col
              = ∑ col : Fin M, ((y col.1 : ℤ) * B j col + s * ((y col.1 : ℤ) * B i col)) := by
                refine Finset.sum_congr rfl (fun col _ => by rw [hB1_row j col]; simp; ring)
            _ = z j + s * z i := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        · simp only [hkj, ↓reduceIte]
          exact Finset.sum_congr rfl (fun col _ => by rw [hB1_row k col]; simp [hkj])
      have hdec : (z j + s * z i).natAbs < (z j).natAbs := by
        dsimp only [s]
        split_ifs <;> omega
      have hN1_lt : (∑ k : Fin d, (∑ col : Fin M, (y col.1 : ℤ) * B1 k col).natAbs) < N := by
        rw [← hN]
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
        · rw [hz1 k]
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte]; exact le_of_lt hdec
          · simp only [hkj, ↓reduceIte]; exact le_rfl
        · rw [hz1 j]; simp only [↓reduceIte]; exact hdec
      have hZ0_ne1 : ∃ k : Fin d, ∑ col : Fin M, (y col.1 : ℤ) * B1 k col ≠ 0 := by
        refine ⟨i, ?_⟩
        rw [hz1 i]
        simp only [hne, ↓reduceIte]
        exact hi
      obtain ⟨B', hdet', hind', hker', hzero', hlast'⟩ :=
        ih _ hN1_lt B1 rfl hind1 hker1 hZ0_ne1
      exact ⟨B', hdet'.trans hdet1, hind', hker', hzero', hlast'⟩
    · -- At most one nonzero entry: swap it to the last row ⟨d - 1, _⟩
      obtain ⟨i0, hi0⟩ := hZ0_ne
      have hunique : ∀ k : Fin d, k ≠ i0 → z k = 0 := by
        intro k hk
        by_contra hkne
        exact htwo ⟨i0, k, hk.symm, hi0, hkne⟩
      let last : Fin d := ⟨d - 1, by omega⟩
      let σ : Equiv.Perm (Fin d) := Equiv.swap i0 last
      let B' : Matrix (Fin d) (Fin M) ℤ := B.submatrix σ id
      have hdet' : Matrix.det (B' * B'ᵀ) = Matrix.det (B * Bᵀ) := by
        have hEq : B' * B'ᵀ = (B * Bᵀ).submatrix σ σ := by
          ext r c
          simp [B', Matrix.mul_apply, Matrix.submatrix_apply]
        rw [hEq, Matrix.det_submatrix_equiv_self]
      have hind' : LinearIndependent ℝ (fun k : Fin d => fun col : Fin M => (B' k col : ℝ)) := by
        exact hind.comp σ σ.injective
      have hker' : ∀ k : Fin d, ∀ m < L, ∑ col : Fin M, (ε (m + col.1) : ℤ) * B' k col = 0 := by
        intro k m hm
        exact hker (σ k) m hm
      have hzero' : ∀ k : Fin d, k.1 + 1 < d → ∑ col : Fin M, (y col.1 : ℤ) * B' k col = 0 := by
        intro k hk
        have hne_last : k ≠ last := by
          intro heq
          have := congrArg Fin.val heq
          dsimp only [last] at this
          omega
        have hσ_ne : σ k ≠ i0 := by
          intro h
          have : k = σ.symm i0 := (Equiv.eq_symm_apply σ).mpr h
          have hsymm : σ.symm i0 = last := by simp [σ]
          exact hne_last (this.trans hsymm)
        exact hunique (σ k) hσ_ne
      have hlast' : ∑ col : Fin M, (y col.1 : ℤ) * B' last col ≠ 0 := by
        have hσ_last : σ last = i0 := by simp [σ]
        change z (σ last) ≠ 0
        rw [hσ_last]
        exact hi0
      exact ⟨B', hdet', hind', hker', hzero', hlast'⟩

/-- Schur complement + Cauchy–Schwarz covolume bound once `B` is reduced so only the last row
has `Z_0 ≠ 0`. -/
private lemma covolume_bound_of_reduced (y ε : ℕ → ℕ) (L M d : ℕ) (hd : 1 ≤ d)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (B : Matrix (Fin d) (Fin M) ℤ)
    (hind : LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B i j : ℝ)))
    (hker : ∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B k j = 0)
    (hzero : ∀ i : Fin d, i.1 + 1 < d → ∑ j : Fin M, (y j.1 : ℤ) * B i j = 0)
    (hlast : ∑ j : Fin M, (y j.1 : ℤ) * B ⟨d - 1, by omega⟩ j ≠ 0) :
    (2 : ℝ) ^ (2 * L) ≤
      (∑ j : Fin M, (y j.1 : ℝ) ^ 2) * Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) := by
  set g : ℤ := ∑ j : Fin M, (y j.1 : ℤ) * B ⟨d - 1, by omega⟩ j
  have hdvd : (2 : ℤ) ^ L ∣ g := by
    have hker_last : ∀ m < L, ∑ j : Fin M, (ε (0 + m + j.1) : ℤ) * B ⟨d - 1, by omega⟩ j = 0 := by
      simpa using hker ⟨d - 1, by omega⟩
    simpa using (kernel_Z_recurrence_and_dvd y ε 0 M L hrec (fun j => B ⟨d - 1, by omega⟩ j) hker_last).2
  have hg2 : (2 : ℝ) ^ (2 * L) ≤ (g : ℝ) ^ 2 := by
    have h1 : (2 : ℤ) ^ L ≤ |g| := Int.le_of_dvd (abs_pos.mpr hlast) (dvd_abs_of_dvd hdvd)
    have h1_R : (2 : ℝ) ^ L ≤ |(g : ℝ)| := by exact_mod_cast h1
    have h2 : ((2 : ℝ) ^ L) ^ 2 ≤ |(g : ℝ)| ^ 2 := pow_le_pow_left₀ (by positivity) h1_R 2
    rw [sq_abs, ← pow_mul, mul_comm L 2] at h2
    exact h2
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  -- Define B0 (first d' rows) and v (last row)
  let B0 : Matrix (Fin d') (Fin M) ℤ := fun i j => B (Fin.castSucc i) j
  let v : Fin M → ℤ := fun j => B (Fin.last d') j
  let B0R : Matrix (Fin d') (Fin M) ℝ := B0.map (Int.cast : ℤ → ℝ)
  let vR : Fin M → ℝ := fun j => (v j : ℝ)
  let G0 : Matrix (Fin d') (Fin d') ℤ := B0 * B0ᵀ
  let G0R : Matrix (Fin d') (Fin d') ℝ := B0R * B0Rᵀ
  have hind0 : LinearIndependent ℝ (fun i : Fin d' => fun j : Fin M => B0R i j) :=
    hind.comp Fin.castSucc (Fin.castSucc_injective d')
  have hG0_pd : G0R.PosDef := gram_posDef_of_linearIndependent B0R hind0
  have hG0_det_pos : 0 < Matrix.det G0R := hG0_pd.det_pos
  have hG0_cast : Matrix.det G0R = ((Matrix.det G0 : ℤ) : ℝ) := by
    have hEq : G0R = G0.map (Int.cast : ℤ → ℝ) := by
      ext i k
      simp [G0R, G0, B0R, Matrix.mul_apply]
    rw [hEq, det_map_intCast]
  have hG0_det_ge1 : (1 : ℝ) ≤ Matrix.det G0R := by
    have hpos_int : (0 : ℤ) < Matrix.det G0 := by
      have : (0 : ℝ) < ((Matrix.det G0 : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have hge1_int : (1 : ℤ) ≤ Matrix.det G0 := by omega
    rw [hG0_cast]
    exact_mod_cast hge1_int
  have hG0_unit : IsUnit (Matrix.det G0R) := isUnit_iff_ne_zero.mpr (ne_of_gt hG0_det_pos)
  -- Orthogonal projection v_perp = vR - B0Rᵀ *ᵥ (G0R⁻¹ *ᵥ (B0R *ᵥ vR))
  let u : Fin d' → ℝ := B0R *ᵥ vR
  let c : Fin d' → ℝ := G0R⁻¹ *ᵥ u
  let v_perp : Fin M → ℝ := fun j => vR j - ∑ i : Fin d', c i * B0R i j
  have hv_perp_orth : ∀ k : Fin d', ∑ j : Fin M, B0R k j * v_perp j = 0 := by
    intro k
    have h1 : ∑ j : Fin M, B0R k j * v_perp j =
        u k - (G0R *ᵥ c) k := by
      simp only [v_perp, u, G0R, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1]
    have hGc : G0R *ᵥ c = u := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G0R hG0_unit, Matrix.one_mulVec]
    rw [hGc, sub_self]
  have hv_perp_norm : ∑ j : Fin M, (v_perp j) ^ 2 = (∑ j : Fin M, (vR j) ^ 2) - u ⬝ᵥ c := by
    have h1 : ∑ j : Fin M, (v_perp j) ^ 2 =
        ∑ j : Fin M, vR j * v_perp j - ∑ i : Fin d', c i * (∑ j : Fin M, B0R i j * v_perp j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have : v_perp j = vR j - ∑ i : Fin d', c i * B0R i j := rfl
      calc (v_perp j) ^ 2 = (vR j - ∑ i : Fin d', c i * B0R i j) * v_perp j := by rw [sq, ← this]
        _ = vR j * v_perp j - (∑ i : Fin d', c i * B0R i j) * v_perp j := by ring
        _ = vR j * v_perp j - ∑ i : Fin d', c i * (B0R i j * v_perp j) := by
            rw [Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [h1]
    have hzero_sum : ∑ i : Fin d', c i * (∑ j : Fin M, B0R i j * v_perp j) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hv_perp_orth i, mul_zero])
    rw [hzero_sum, sub_zero]
    simp only [v_perp, mul_sub, Finset.sum_sub_distrib, sq]
    congr 1
    calc ∑ j : Fin M, vR j * ∑ i : Fin d', c i * B0R i j
        = ∑ i : Fin d', (∑ j : Fin M, B0R i j * vR j) * c i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = u ⬝ᵥ c := rfl
  -- Schur complement: det(G_R) = det(G0R) * ‖v_perp‖_2^2
  have hschur : Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) =
      Matrix.det G0R * (∑ j : Fin M, (v_perp j) ^ 2) := by
    let e : Fin (d' + 1) ≃ Fin d' ⊕ Fin 1 :=
      (finSumFinEquiv (m := d') (n := 1)).symm
    let G_R : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ := (B * Bᵀ).map (Int.cast : ℤ → ℝ)
    have hperm : Matrix.det G_R = Matrix.det (G_R.submatrix e.symm e.symm) := by
      rw [Matrix.det_submatrix_equiv_self]
    rw [hperm]
    let blk : Matrix (Fin d' ⊕ Fin 1) (Fin d' ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks G0R (Matrix.of (fun i (_ : Fin 1) => u i))
        (Matrix.of (fun (_ : Fin 1) j => u j))
        (Matrix.of (fun _ _ => ∑ j : Fin M, (vR j) ^ 2))
    have hblk_eq : G_R.submatrix e.symm e.symm = blk := by
      ext r c
      rcases r with r | r <;> rcases c with c | c
      · have hr : e.symm (Sum.inl r) = Fin.castSucc r := Fin.ext (by simp [e, finSumFinEquiv])
        have hc : e.symm (Sum.inl c) = Fin.castSucc c := Fin.ext (by simp [e, finSumFinEquiv])
        simp [G_R, blk, G0R, B0R, B0, hr, hc, Matrix.mul_apply, Matrix.map]
      · have hr : e.symm (Sum.inl r) = Fin.castSucc r := Fin.ext (by simp [e, finSumFinEquiv])
        have hc : e.symm (Sum.inr c) = Fin.last d' := by
          fin_cases c; exact Fin.ext (by simp [e, finSumFinEquiv])
        simp [G_R, blk, u, B0R, B0, vR, v, hr, hc, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Matrix.map]
      · have hr : e.symm (Sum.inr r) = Fin.last d' := by
          fin_cases r; exact Fin.ext (by simp [e, finSumFinEquiv])
        have hc : e.symm (Sum.inl c) = Fin.castSucc c := Fin.ext (by simp [e, finSumFinEquiv])
        simp [G_R, blk, u, B0R, B0, vR, v, hr, hc, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Matrix.map, mul_comm]
      · have hr : e.symm (Sum.inr r) = Fin.last d' := by
          fin_cases r; exact Fin.ext (by simp [e, finSumFinEquiv])
        have hc : e.symm (Sum.inr c) = Fin.last d' := by
          fin_cases c; exact Fin.ext (by simp [e, finSumFinEquiv])
        simp [G_R, blk, vR, v, hr, hc, Matrix.mul_apply, sq]
    let _ : Invertible G0R := Matrix.invertibleOfIsUnitDet G0R hG0_unit
    rw [hblk_eq, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    congr 1
    rw [Matrix.det_fin_one, hv_perp_norm]
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply]
    congr 1
    simp only [dotProduct, c, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  -- Inner product ⟨y, v_perp⟩ = g
  have hy_vperp : ∑ j : Fin M, (y j.1 : ℝ) * v_perp j = (g : ℝ) := by
    have h1 : ∑ j : Fin M, (y j.1 : ℝ) * v_perp j =
        (∑ j : Fin M, (y j.1 : ℝ) * vR j) -
        ∑ i : Fin d', c i * (∑ j : Fin M, (y j.1 : ℝ) * B0R i j) := by
      simp only [v_perp, mul_sub, Finset.sum_sub_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1]
    have hzero_y : ∑ i : Fin d', c i * (∑ j : Fin M, (y j.1 : ℝ) * B0R i j) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hi : ∑ j : Fin M, (y j.1 : ℤ) * B (Fin.castSucc i) j = 0 :=
        hzero (Fin.castSucc i) (Nat.succ_lt_succ i.2)
      have hi_R : ∑ j : Fin M, (y j.1 : ℝ) * B0R i j = 0 := by
        change ∑ j : Fin M, (y j.1 : ℝ) * (B (Fin.castSucc i) j : ℝ) = 0
        exact_mod_cast hi
      rw [hi_R, mul_zero]
    rw [hzero_y, sub_zero]
    have hlast_eq : (⟨d' + 1 - 1, by omega⟩ : Fin (d' + 1)) = Fin.last d' := Fin.ext (by simp)
    dsimp only [g, vR, v]
    rw [hlast_eq]
    push_cast
    rfl
  -- Cauchy–Schwarz: g^2 ≤ ‖y‖_2^2 * ‖v_perp‖_2^2
  have hcs : (g : ℝ) ^ 2 ≤ (∑ j : Fin M, (y j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v_perp j) ^ 2) := by
    rw [← hy_vperp]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin M => (y j.1 : ℝ)) v_perp
  rw [hschur]
  have hprod_nn : 0 ≤ (∑ j : Fin M, (y j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v_perp j) ^ 2) :=
    mul_nonneg (Finset.sum_nonneg (fun j _ => sq_nonneg _))
      (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  calc (2 : ℝ) ^ (2 * L)
      ≤ (g : ℝ) ^ 2 := hg2
    _ ≤ (∑ j : Fin M, (y j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v_perp j) ^ 2) := hcs
    _ = 1 * ((∑ j : Fin M, (y j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v_perp j) ^ 2)) := (one_mul _).symm
    _ ≤ Matrix.det G0R * ((∑ j : Fin M, (y j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v_perp j) ^ 2)) :=
        mul_le_mul_of_nonneg_right hG0_det_ge1 hprod_nn
    _ = (∑ j : Fin M, (y j.1 : ℝ) ^ 2) * (Matrix.det G0R * (∑ j : Fin M, (v_perp j) ^ 2)) := by
        ring

/-- **Theorem C (`covolume_exclusion_theorem`):**
Exact covolume exclusion (zero Minkowski, zero `d^{d/2}` overhead): for any positive `3/2`-orbit
and any `d ≥ 1` linearly independent integer rows `B : Matrix (Fin d) (Fin M) ℤ` in `ker(W_{L, M})`
with at least one row having `Z_0 ≠ 0`:
1. `(2 : ℝ) ^ (2 * L) ≤ (∑ j : Fin M, (y j.1 : ℝ) ^ 2) * Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ))`, and
2. `5 * (2 : ℝ) ^ (2 * L) < 9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) * Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ))`. -/
private theorem covolume_exclusion_theorem (y ε : ℕ → ℕ) (L M d : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (B : Matrix (Fin d) (Fin M) ℤ)
    (hind : LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B i j : ℝ)))
    (hker : ∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B k j = 0)
    (hZ0_ne : ∃ k : Fin d, ∑ j : Fin M, (y j.1 : ℤ) * B k j ≠ 0) :
    (2 : ℝ) ^ (2 * L) ≤
      (∑ j : Fin M, (y j.1 : ℝ) ^ 2) * Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) ∧
    5 * (2 : ℝ) ^ (2 * L) <
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
        Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨B', hdet_eq, hind', hker', hzero', hlast'⟩ :=
    unimodular_Z0_reduction y ε L M d hd B hind hker hZ0_ne
  have h1 := covolume_bound_of_reduced y ε L M d hd hrec B' hind' hker' hzero' hlast'
  have hdet_R : Matrix.det ((B' * B'ᵀ).map (Int.cast : ℤ → ℝ)) =
      Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) := by
    rw [det_map_intCast, det_map_intCast, hdet_eq]
  rw [hdet_R] at h1
  refine ⟨h1, ?_⟩
  have hdet_pos : 0 < Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) := by
    have hG_eq : (B * Bᵀ).map (Int.cast : ℤ → ℝ) =
        B.map (Int.cast : ℤ → ℝ) * (B.map (Int.cast : ℤ → ℝ))ᵀ := by
      ext i k
      simp [Matrix.mul_apply]
    rw [hG_eq]
    exact (gram_posDef_of_linearIndependent (B.map (Int.cast : ℤ → ℝ)) hind).det_pos
  have hy_ub := orbit_l2_sq_upper_bound y ε M hM hrec heps
  have hmul : 5 * ((∑ j : Fin M, (y j.1 : ℝ) ^ 2) * Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ))) <
      (9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1))) *
        Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) := by
    have := mul_lt_mul_of_pos_right hy_ub hdet_pos
    linarith
  linarith

/-- **Exact Orthogonal-Lattice Gram Determinant Identity (`orthogonal_lattice_gram_det_le`):**
If `B : Matrix (Fin d) (Fin M) ℤ` and `W : Matrix (Fin L) (Fin M) ℤ` satisfy `d + L = M`,
`B * Wᵀ = 0`, `B` is unimodularly completable by `C : Matrix (Fin L) (Fin M) ℤ`
(`|det [B; C]| = 1`), and `0 < det(B * Bᵀ)` and `0 < det(W * Wᵀ)`, then:
1. `det(W * Wᵀ) = det(B * Bᵀ) * (det(C * Wᵀ)) ^ 2`, and
2. `det(B * Bᵀ) ≤ det(W * Wᵀ)`. -/
private theorem orthogonal_lattice_gram_det_le {d L M : ℕ} (hM : d + L = M)
    (B : Matrix (Fin d) (Fin M) ℤ)
    (W : Matrix (Fin L) (Fin M) ℤ)
    (C : Matrix (Fin L) (Fin M) ℤ)
    (horth : B * Wᵀ = 0)
    (hdetU : |Matrix.det (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
      Sum.elim (fun i => B i j) (fun i => C i j) r) ∘
        (finSumFinEquiv.trans (Equiv.cast (by rw [hM]))).symm)| = 1)
    (hdetB_pos : 0 < Matrix.det (B * Bᵀ))
    (hdetW_pos : 0 < Matrix.det (W * Wᵀ)) :
    Matrix.det (W * Wᵀ) = Matrix.det (B * Bᵀ) * (Matrix.det (C * Wᵀ)) ^ 2 ∧
    Matrix.det (B * Bᵀ) ≤ Matrix.det (W * Wᵀ) := by
  let e : Fin d ⊕ Fin L ≃ Fin M := finSumFinEquiv.trans (Equiv.cast (by rw [hM]))
  let U : Matrix (Fin d ⊕ Fin L) (Fin M) ℤ := Matrix.of (fun r j =>
    Sum.elim (fun i => B i j) (fun i => C i j) r)
  let BW : Matrix (Fin d ⊕ Fin L) (Fin M) ℤ := Matrix.of (fun r j =>
    Sum.elim (fun i => B i j) (fun i => W i j) r)
  -- Reindex columns by e so both U' and BW' are square (Fin d ⊕ Fin L) × (Fin d ⊕ Fin L)
  let U' : Matrix (Fin d ⊕ Fin L) (Fin d ⊕ Fin L) ℤ := U.submatrix id e
  let BW' : Matrix (Fin d ⊕ Fin L) (Fin d ⊕ Fin L) ℤ := BW.submatrix id e
  have hU'_det_sq : (Matrix.det U') ^ 2 = 1 := by
    have hdet_eq : Matrix.det U' = Matrix.det (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
        Sum.elim (fun i => B i j) (fun i => C i j) r) ∘ e.symm) := by
      have h1 : (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
          Sum.elim (fun i => B i j) (fun i => C i j) r) ∘ e.symm) =
          U'.submatrix e.symm e.symm := by
        ext r c
        change Sum.elim (fun i => B i c) (fun i => C i c) (e.symm r) = _
        simp [U', U]
      rw [h1, Matrix.det_submatrix_equiv_self]
    rw [hdet_eq]
    have h1 : |Matrix.det (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
        Sum.elim (fun i => B i j) (fun i => C i j) r) ∘ e.symm)| = 1 := hdetU
    nlinarith [sq_abs (Matrix.det (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
        Sum.elim (fun i => B i j) (fun i => C i j) r) ∘ e.symm))]
  -- Compute U' * BW'ᵀ = fromBlocks (B * Bᵀ) 0 (C * Bᵀ) (C * Wᵀ)
  have hprod1 : U' * BW'ᵀ = Matrix.fromBlocks (B * Bᵀ) 0 (C * Bᵀ) (C * Wᵀ) := by
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · simp only [U', BW', U, BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁]
      exact e.sum_comp (fun j => B r j * B c j)
    · simp only [U', BW', U, BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      have hsum := e.sum_comp (fun j => B r j * W c j)
      rw [hsum]
      have hrc := congr_fun (congr_fun horth r) c
      simpa [Matrix.mul_apply] using hrc
    · simp only [U', BW', U, BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁]
      exact e.sum_comp (fun j => C r j * B c j)
    · simp only [U', BW', U, BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂]
      exact e.sum_comp (fun j => C r j * W c j)
  -- Compute BW' * BW'ᵀ = fromBlocks (B * Bᵀ) 0 0 (W * Wᵀ)
  have hprod2 : BW' * BW'ᵀ = Matrix.fromBlocks (B * Bᵀ) 0 0 (W * Wᵀ) := by
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · simp only [BW', BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁]
      exact e.sum_comp (fun j => B r j * B c j)
    · simp only [BW', BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      have hsum := e.sum_comp (fun j => B r j * W c j)
      rw [hsum]
      have hrc := congr_fun (congr_fun horth r) c
      simpa [Matrix.mul_apply] using hrc
    · simp only [BW', BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      have hsum := e.sum_comp (fun j => W r j * B c j)
      rw [hsum]
      have hrc := congr_fun (congr_fun horth c) r
      simpa [Matrix.mul_apply, mul_comm] using hrc
    · simp only [BW', BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂]
      exact e.sum_comp (fun j => W r j * W c j)
  have hdet1 : Matrix.det U' * Matrix.det BW' = Matrix.det (B * Bᵀ) * Matrix.det (C * Wᵀ) := by
    have h := congrArg Matrix.det hprod1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fromBlocks_zero₁₂] at h
    exact h
  have hdet2 : (Matrix.det BW') ^ 2 = Matrix.det (B * Bᵀ) * Matrix.det (W * Wᵀ) := by
    have h := congrArg Matrix.det hprod2
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_fromBlocks_zero₁₂] at h
    exact h
  have hkey : Matrix.det (B * Bᵀ) * Matrix.det (W * Wᵀ) =
      Matrix.det (B * Bᵀ) * (Matrix.det (B * Bᵀ) * (Matrix.det (C * Wᵀ)) ^ 2) := by
    calc Matrix.det (B * Bᵀ) * Matrix.det (W * Wᵀ)
        = (Matrix.det BW') ^ 2 := hdet2.symm
      _ = (Matrix.det U') ^ 2 * (Matrix.det BW') ^ 2 := by rw [hU'_det_sq, one_mul]
      _ = (Matrix.det U' * Matrix.det BW') ^ 2 := by ring
      _ = (Matrix.det (B * Bᵀ) * Matrix.det (C * Wᵀ)) ^ 2 := by rw [hdet1]
      _ = Matrix.det (B * Bᵀ) * (Matrix.det (B * Bᵀ) * (Matrix.det (C * Wᵀ)) ^ 2) := by ring
  have hmul_eq : Matrix.det (W * Wᵀ) = Matrix.det (B * Bᵀ) * (Matrix.det (C * Wᵀ)) ^ 2 :=
    mul_left_cancel₀ (ne_of_gt hdetB_pos) hkey
  refine ⟨hmul_eq, ?_⟩
  have hCW_ne : Matrix.det (C * Wᵀ) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hmul_eq
    linarith
  have hCW_sq : 1 ≤ (Matrix.det (C * Wᵀ)) ^ 2 := by
    have : 1 ≤ |Matrix.det (C * Wᵀ)| := Int.one_le_abs hCW_ne
    nlinarith [sq_abs (Matrix.det (C * Wᵀ))]
  nlinarith

/-- Local copy of Module #51's 5-line unconditional row-space exclusion (`y ∉ RowSpace_ℚ(W_{L,M})`). -/
private lemma wide_hankel_y_not_in_rowspace_local (y ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hind : LinearIndependent ℚ
      (fun i : Fin (L + 1) => fun j : Fin (M - 1) => (ε (i.1 + j.1) : ℚ))) :
    (fun j : Fin M => (y j.1 : ℚ)) ∉
      Submodule.span ℚ (Set.range (fun i : Fin L => fun j : Fin M => (ε (i.1 + j.1) : ℚ))) := by
  intro hmem
  obtain ⟨c_supp, hc_eq⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hmem
  let c : Fin L → ℚ := fun i => c_supp i
  have hy_eq : ∀ j : Fin M, (y j.1 : ℚ) = ∑ i : Fin L, c i * (ε (i.1 + j.1) : ℚ) := by
    intro j
    have hj := congr_fun hc_eq.symm j
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [hj]
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    simp [Finsupp.notMem_support_iff.mp hi]
  let c_ext : ℕ → ℚ := fun k => if h : k < L then c ⟨k, h⟩ else 0
  let d : Fin (L + 1) → ℚ := fun k =>
    (if k.1 = 0 then (-1 : ℚ) else 2 * c_ext (k.1 - 1)) - 3 * c_ext k.1
  have hd_zero : ∀ k : Fin (L + 1), d k = 0 := by
    apply Fintype.linearIndependent_iff.mp hind d
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hsplit : ∑ k : Fin (L + 1), d k * (ε (k.1 + j.1) : ℚ) =
        (∑ k : Fin (L + 1), (if k.1 = 0 then (-1 : ℚ) else 2 * c_ext (k.1 - 1)) * (ε (k.1 + j.1) : ℚ)) -
        (∑ k : Fin (L + 1), (3 * c_ext k.1) * (ε (k.1 + j.1) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by dsimp only [d]; ring)
    rw [hsplit]
    have hsum1 : ∑ k : Fin (L + 1), (if k.1 = 0 then (-1 : ℚ) else 2 * c_ext (k.1 - 1)) * (ε (k.1 + j.1) : ℚ) =
        -(ε j.1 : ℚ) + 2 * (y (j.1 + 1) : ℚ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, zero_add, neg_one_mul, Fin.val_succ,
        Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hy1 : (y (j.1 + 1) : ℚ) = ∑ i : Fin L, c i * (ε (i.1 + (j.1 + 1)) : ℚ) :=
        hy_eq ⟨j.1 + 1, by omega⟩
      rw [hy1, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hce : c_ext i.1 = c i := by simp only [c_ext, i.2, ↓reduceDIte]
      have hidx : i.1 + 1 + j.1 = i.1 + (j.1 + 1) := by omega
      rw [hce, hidx]
      ring
    have hsum2 : ∑ k : Fin (L + 1), (3 * c_ext k.1) * (ε (k.1 + j.1) : ℚ) =
        3 * (y j.1 : ℚ) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : c_ext L = 0 := by simp only [c_ext, lt_irrefl, ↓reduceDIte]
      simp only [Fin.val_last, hlast, mul_zero, zero_mul, add_zero, Fin.val_castSucc]
      have hy0 : (y j.1 : ℚ) = ∑ i : Fin L, c i * (ε (i.1 + j.1) : ℚ) :=
        hy_eq ⟨j.1, by omega⟩
      rw [hy0, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hce : c_ext i.1 = c i := by simp only [c_ext, i.2, ↓reduceDIte]
      rw [hce]
      ring
    rw [hsum1, hsum2]
    have hr : (2 : ℚ) * (y (j.1 + 1) : ℚ) = 3 * (y j.1 : ℚ) + (ε j.1 : ℚ) := by
      exact_mod_cast hrec j.1
    linarith
  have hc_ext_zero : ∀ t ≤ L, c_ext (L - t) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.sub_zero, c_ext, lt_irrefl, ↓reduceDIte]
    | succ m ih =>
      intro hm
      have hih : c_ext (L - m) = 0 := ih (by omega)
      have hdk : d ⟨L - m, by omega⟩ = 0 := hd_zero ⟨L - m, by omega⟩
      have hne0 : L - m ≠ 0 := by omega
      dsimp only [d] at hdk
      simp only [hne0, ↓reduceIte, hih, mul_zero, sub_zero] at hdk
      have hsub : L - m - 1 = L - (m + 1) := by omega
      rw [hsub] at hdk
      linarith
  have hc0 : c_ext 0 = 0 := by
    have := hc_ext_zero L le_rfl
    simpa using this
  have hd0 : d ⟨0, Nat.succ_pos L⟩ = 0 := hd_zero ⟨0, Nat.succ_pos L⟩
  dsimp only [d] at hd0
  simp only [↓reduceIte, hc0, mul_zero, sub_zero] at hd0
  norm_num at hd0

private lemma fin_val_equiv_cast {a b : ℕ} (h : a = b) (x : Fin a) :
    (Equiv.cast (congrArg Fin h) x).1 = x.1 := by
  subst h; rfl

/-- Elementary Euclidean row reduction: for any `w : Fin n → ℤ` (`1 ≤ n`), there exists a
unimodular matrix `U : Matrix (Fin n) (Fin n) ℤ` (`|det U| = 1`) such that `(U *ᵥ w) i = 0`
for all `i.1 + 1 < n`. -/
private lemma unimodular_vec_reduce (n : ℕ) (hn : 1 ≤ n) (w : Fin n → ℤ) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ,
      |Matrix.det U| = 1 ∧
      ∀ i : Fin n, i.1 + 1 < n → (U *ᵥ w) i = 0 := by
  suffices h : ∀ N : ℕ, ∀ w : Fin n → ℤ,
      (∑ k : Fin n, (w k).natAbs) = N →
      ∃ U : Matrix (Fin n) (Fin n) ℤ,
        |Matrix.det U| = 1 ∧
        ∀ i : Fin n, i.1 + 1 < n → (U *ᵥ w) i = 0 from
    h _ w rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro w hN
    by_cases htwo : ∃ i j : Fin n, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0
    · rcases htwo with ⟨i0, j0, hne0, hi0, hj0⟩
      obtain ⟨i, j, hne, hi, hj, hle⟩ :
          ∃ i j : Fin n, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0 ∧ (w i).natAbs ≤ (w j).natAbs := by
        by_cases hcmp : (w i0).natAbs ≤ (w j0).natAbs
        · exact ⟨i0, j0, hne0, hi0, hj0, hcmp⟩
        · exact ⟨j0, i0, hne0.symm, hj0, hi0, by omega⟩
      let s : ℤ := if (w i > 0 ∧ w j > 0) ∨ (w i < 0 ∧ w j < 0) then -1 else 1
      let E : Matrix (Fin n) (Fin n) ℤ := Matrix.transvection j i s
      have hdetE : Matrix.det E = 1 := Matrix.det_transvection_of_ne j i hne.symm s
      let w1 : Fin n → ℤ := E *ᵥ w
      have hw1 : ∀ k : Fin n, w1 k = if k = j then w j + s * w i else w k := by
        intro k
        change (Matrix.transvection j i s *ᵥ w) k = _
        rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec,
          dotProduct]
        by_cases hkj : k = j
        · rw [hkj]
          simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp [Matrix.single]
          · intro l _ hl; simp [Matrix.single, hl.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hkj, ↓reduceIte]
          have hzero : ∑ x : Fin n, (Matrix.single j i s) k x * w x = 0 :=
            Finset.sum_eq_zero (fun x _ => by simp [Matrix.single, Ne.symm hkj])
          rw [hzero, add_zero]
      have hdec : (w j + s * w i).natAbs < (w j).natAbs := by
        dsimp only [s]
        split_ifs <;> omega
      have hN1_lt : (∑ k : Fin n, (w1 k).natAbs) < N := by
        rw [← hN]
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
        · rw [hw1 k]
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte]; exact le_of_lt hdec
          · simp only [hkj, ↓reduceIte]; exact le_rfl
        · rw [hw1 j]; simp only [↓reduceIte]; exact hdec
      obtain ⟨U1, hdet1, hzero1⟩ := ih _ hN1_lt w1 rfl
      refine ⟨U1 * E, ?_, ?_⟩
      · rw [Matrix.det_mul, hdetE, mul_one]
        exact hdet1
      · intro k hk
        rw [← Matrix.mulVec_mulVec]
        exact hzero1 k hk
    · by_cases hall : ∀ k : Fin n, w k = 0
      · refine ⟨1, by simp, fun k _ => ?_⟩
        rw [Matrix.one_mulVec]
        exact hall k
      · push Not at hall
        obtain ⟨i0, hi0⟩ := hall
        have hunique : ∀ k : Fin n, k ≠ i0 → w k = 0 := by
          intro k hk
          by_contra hkne
          exact htwo ⟨i0, k, hk.symm, hi0, hkne⟩
        let last : Fin n := ⟨n - 1, by omega⟩
        let σ : Equiv.Perm (Fin n) := Equiv.swap i0 last
        let U : Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix σ id
        have hdetU : |Matrix.det U| = 1 := by
          have h1 : Matrix.det U = (Equiv.Perm.sign σ : ℤ) := by
            simpa [U] using (Matrix.det_permute σ (1 : Matrix (Fin n) (Fin n) ℤ))
          rw [h1]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        refine ⟨U, hdetU, fun k hk => ?_⟩
        have hne_last : k ≠ last := by
          intro heq
          have := congrArg Fin.val heq
          dsimp only [last] at this
          omega
        have hσ_ne : σ k ≠ i0 := by
          intro h
          have : k = σ.symm i0 := (Equiv.eq_symm_apply σ).mpr h
          have hsymm : σ.symm i0 = last := by simp [σ]
          exact hne_last (this.trans hsymm)
        have hmul : (U *ᵥ w) k = w (σ k) := by
          simp only [U, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
          rw [Finset.sum_eq_single (σ k)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hmul]
        exact hunique (σ k) hσ_ne

/-- Elementary column-by-column Euclidean reduction: for any `W : Matrix (Fin L) (Fin M) ℤ` with
`d + L = M`, there exists a unimodular matrix `U : Matrix (Fin M) (Fin M) ℤ` (`|det U| = 1`)
whose top `d` rows are orthogonal to every row of `W`. -/
private lemma exists_unimodular_left_kernel_basis (d : ℕ) :
    ∀ (L M : ℕ), d + L = M → ∀ (W : Matrix (Fin L) (Fin M) ℤ),
      ∃ U : Matrix (Fin M) (Fin M) ℤ,
        |Matrix.det U| = 1 ∧
        ∀ i : Fin M, i.1 < d → ∀ m : Fin L, ∑ j : Fin M, U i j * W m j = 0 := by
  intro L
  induction L with
  | zero =>
    intro M hM W
    exact ⟨1, by simp, fun _ _ m => Fin.elim0 m⟩
  | succ L' ih =>
    intro M hM W
    set M' : ℕ := d + L' with hM'_def
    have hMM' : M' + 1 = M := by omega
    let w_last : Fin M → ℤ := fun j => W ⟨L', Nat.lt_succ_self L'⟩ j
    obtain ⟨U1, hdet1, hzero1⟩ := unimodular_vec_reduce M (by omega) w_last
    let W_top : Matrix (Fin L') (Fin M') ℤ := Matrix.of (fun m j =>
      ∑ k : Fin M, U1 ⟨j.1, by omega⟩ k * W ⟨m.1, by omega⟩ k)
    obtain ⟨U2, hdet2, hzero2⟩ := ih M' rfl W_top
    -- Lift U2 to M × M via block diagonal fromBlocks U2 0 0 1
    let e_split : Fin M' ⊕ Fin 1 ≃ Fin M := finSumFinEquiv.trans (Equiv.cast (by rw [hMM']))
    let U2_blk : Matrix (Fin M' ⊕ Fin 1) (Fin M' ⊕ Fin 1) ℤ :=
      Matrix.fromBlocks U2 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ)
    let U2_lift : Matrix (Fin M) (Fin M) ℤ := U2_blk.submatrix e_split.symm e_split.symm
    have hdet2_lift : |Matrix.det U2_lift| = 1 := by
      rw [Matrix.det_submatrix_equiv_self]
      dsimp only [U2_blk]
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
      exact hdet2
    have he_inl : ∀ k : Fin M', e_split (Sum.inl k) = ⟨k.1, by omega⟩ := by
      intro k
      apply Fin.ext
      simp only [e_split, Equiv.trans_apply, finSumFinEquiv_apply_left, fin_val_equiv_cast hMM',
        Fin.val_castAdd]
    have he_symm_lt : ∀ k : Fin M, (hk : k.1 < M') → e_split.symm k = Sum.inl ⟨k.1, hk⟩ := by
      intro k hk
      apply e_split.injective
      rw [Equiv.apply_symm_apply, he_inl]
    refine ⟨U2_lift * U1, ?_, ?_⟩
    · rw [Matrix.det_mul, abs_mul, hdet2_lift, hdet1, mul_one]
    · intro i hi m
      have hiM' : i.1 < M' := by omega
      have hrearr : ∑ j : Fin M, (U2_lift * U1) i j * W m j =
          ∑ k : Fin M, U2_lift i k * (∑ j : Fin M, U1 k j * W m j) := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hrearr]
      -- Reindex k : Fin M via e_split : Fin M' ⊕ Fin 1 ≃ Fin M
      rw [← e_split.sum_comp]
      rw [Fintype.sum_sum_type, Fin.sum_univ_one]
      have hlast_zero : U2_lift i (e_split (Sum.inr 0)) = 0 := by
        simp only [U2_lift, Matrix.submatrix_apply, Equiv.symm_apply_apply, he_symm_lt i hiM',
          U2_blk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [hlast_zero, zero_mul, add_zero]
      have hterm : ∀ k : Fin M',
          U2_lift i (e_split (Sum.inl k)) * (∑ j : Fin M, U1 (e_split (Sum.inl k)) j * W m j) =
          U2 ⟨i.1, hiM'⟩ k * (∑ j : Fin M, U1 ⟨k.1, by omega⟩ j * W m j) := by
        intro k
        have h1 : U2_lift i (e_split (Sum.inl k)) = U2 ⟨i.1, hiM'⟩ k := by
          simp only [U2_lift, Matrix.submatrix_apply, Equiv.symm_apply_apply, he_symm_lt i hiM',
            U2_blk, Matrix.fromBlocks_apply₁₁]
        rw [h1, he_inl]
      simp_rw [hterm]
      by_cases hm : m.1 < L'
      · have hEq : ∀ k : Fin M',
            ∑ j : Fin M, U1 ⟨k.1, by omega⟩ j * W m j = W_top ⟨m.1, hm⟩ k := by
          intro k
          have hm_eq : (⟨m.1, by omega⟩ : Fin (L' + 1)) = m := Fin.ext rfl
          simp only [W_top, Matrix.of_apply, hm_eq]
        simp_rw [hEq]
        exact hzero2 ⟨i.1, hiM'⟩ hi ⟨m.1, hm⟩
      · have hm_eq : m = ⟨L', Nat.lt_succ_self L'⟩ := Fin.ext (show m.1 = L' by have := m.2; omega)
        rw [hm_eq]
        refine Finset.sum_eq_zero (fun k _ => ?_)
        have hk0 : ∑ j : Fin M, U1 ⟨k.1, by omega⟩ j * W ⟨L', Nat.lt_succ_self L'⟩ j = 0 := by
          have h0 := hzero1 ⟨k.1, by omega⟩ (show k.1 + 1 < M by have := k.2; omega)
          simpa [Matrix.mulVec, dotProduct, w_last] using h0
        rw [hk0, mul_zero]

/-- Elementary `ℚ → ℝ` lift of row linear independence for integer matrices via the integer
Gram determinant `det(W * Wᵀ) ≠ 0`. -/
private lemma linearIndependent_real_of_rat {L M : ℕ} (W : Matrix (Fin L) (Fin M) ℤ)
    (hindQ : LinearIndependent ℚ (fun i : Fin L => fun j : Fin M => (W i j : ℚ))) :
    LinearIndependent ℝ (fun i : Fin L => fun j : Fin M => (W i j : ℝ)) := by
  let WQ : Matrix (Fin L) (Fin M) ℚ := W.map (Int.cast : ℤ → ℚ)
  let WR : Matrix (Fin L) (Fin M) ℝ := W.map (Int.cast : ℤ → ℝ)
  have hkerQ : ∀ c : Fin L → ℚ, (WQ * WQᵀ) *ᵥ c = 0 → c = 0 := by
    intro c hc
    have hsum : ∑ j : Fin M, (∑ i : Fin L, c i * WQ i j) ^ 2 = 0 := by
      have hdot : dotProduct c ((WQ * WQᵀ) *ᵥ c) = 0 := by rw [hc, dotProduct_zero]
      rw [← hdot]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ j : Fin M, (∑ i : Fin L, c i * WQ i j) ^ 2
          = ∑ j : Fin M, ∑ i : Fin L, c i * WQ i j * (∑ k : Fin L, c k * WQ k j) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [sq, Finset.sum_mul]
        _ = ∑ i : Fin L, c i * ∑ k : Fin L, (∑ j : Fin M, WQ i j * WQ k j) * c k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
    have hzero_j : ∀ j : Fin M, ∑ i : Fin L, c i * WQ i j = 0 := by
      intro j
      have hsq0 : (∑ i : Fin L, c i * WQ i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsum j (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp hsq0
    funext i
    exact Fintype.linearIndependent_iff.mp hindQ c (by
      ext j
      simpa [WQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hzero_j j) i
  have hdetQ_ne : Matrix.det (WQ * WQᵀ) ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hc_ne (hkerQ c hc0)
  have hdetZ_ne : Matrix.det (W * Wᵀ) ≠ 0 := by
    have hEq : WQ * WQᵀ = (W * Wᵀ).map (Int.cast : ℤ → ℚ) := by
      ext i k; simp [WQ, Matrix.mul_apply]
    rw [hEq, det_map_intCast] at hdetQ_ne
    exact fun h => hdetQ_ne (by simp [h])
  have hdetR_ne : Matrix.det (WR * WRᵀ) ≠ 0 := by
    have hEq : WR * WRᵀ = (W * Wᵀ).map (Int.cast : ℤ → ℝ) := by
      ext i k; simp [WR, Matrix.mul_apply]
    rw [hEq, det_map_intCast]
    exact Int.cast_ne_zero.mpr hdetZ_ne
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : (WR * WRᵀ) *ᵥ c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Pi.zero_apply]
    have hrew : ∑ k : Fin L, (∑ j : Fin M, WR i j * WR k j) * c k =
        ∑ j : Fin M, WR i j * (∑ k : Fin L, c k * WR k j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    rw [hrew]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hj := congr_fun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    rw [show (∑ k : Fin L, c k * WR k j) = 0 by simpa [WR] using hj, mul_zero]
  have hc0 : c = 0 := by
    have hunit : IsUnit (Matrix.det (WR * WRᵀ)) := isUnit_iff_ne_zero.mpr hdetR_ne
    calc c = (1 : Matrix (Fin L) (Fin L) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = ((WR * WRᵀ)⁻¹ * (WR * WRᵀ)) *ᵥ c := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (WR * WRᵀ)⁻¹ *ᵥ ((WR * WRᵀ) *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (WR * WRᵀ)⁻¹ *ᵥ 0 := by rw [hmul]
      _ = 0 := Matrix.mulVec_zero _
  intro i
  exact congr_fun hc0 i

/-- **Direct `W_{L, M}` Gram Determinant Exclusion (`gram_det_covolume_exclusion`):**
100% self-contained direct Hankel Gram determinant exclusion: for any positive `3/2`-orbit
and any `L < M` with `2 ≤ M`, if `W_{L+1, M-1}` has linearly independent rows over `ℚ`, then
`W_{L, M}` automatically admits a unimodularly completable `ℤ`-basis of `ker_ℤ(W_{L, M})` on
which `Z_0` does not vanish, and directly in terms of `W := W_{L, M}`:
`5 * (2 : ℝ) ^ (2 * L) < 9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) * Matrix.det ((W * Wᵀ).map (Int.cast : ℤ → ℝ))`. -/
private theorem gram_det_covolume_exclusion (y ε : ℕ → ℕ) (L M : ℕ)
    (hLM : L < M) (hM2 : 2 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hind_wide : LinearIndependent ℚ
      (fun i : Fin (L + 1) => fun j : Fin (M - 1) => (ε (i.1 + j.1) : ℚ))) :
    let W : Matrix (Fin L) (Fin M) ℤ := Matrix.of (fun i j => (ε (i.1 + j.1) : ℤ))
    5 * (2 : ℝ) ^ (2 * L) <
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
        Matrix.det ((W * Wᵀ).map (Int.cast : ℤ → ℝ)) := by
  intro W
  set d : ℕ := M - L with hd_def
  have hd : 1 ≤ d := by omega
  have hdLM : d + L = M := by omega
  -- Construct unimodular U = [B; C] ∈ GL_M(ℤ) with B * Wᵀ = 0 via column-by-column Euclidean reduction
  obtain ⟨U, hdetU_mat, hU_orth⟩ := exists_unimodular_left_kernel_basis d L M hdLM W
  let B : Matrix (Fin d) (Fin M) ℤ := Matrix.of (fun i j => U ⟨i.1, by omega⟩ j)
  let C : Matrix (Fin L) (Fin M) ℤ := Matrix.of (fun i j => U ⟨d + i.1, by omega⟩ j)
  have hker_B : ∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B k j = 0 := by
    intro k m hm
    have h0 := hU_orth ⟨k.1, by omega⟩ k.2 ⟨m, hm⟩
    rw [← h0]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [B, W, mul_comm]
  have hdetU : |Matrix.det (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
      Sum.elim (fun i => B i j) (fun i => C i j) r) ∘
        (finSumFinEquiv.trans (Equiv.cast (by rw [hdLM]))).symm)| = 1 := by
    let e : Fin d ⊕ Fin L ≃ Fin M := finSumFinEquiv.trans (Equiv.cast (by rw [hdLM]))
    have hEq : (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
        Sum.elim (fun i => B i j) (fun i => C i j) r) ∘ e.symm) = U := by
      ext r c
      change Sum.elim (fun i => B i c) (fun i => C i c) (e.symm r) = U r c
      by_cases hr : r.1 < d
      · have hsymm : e.symm r = Sum.inl ⟨r.1, hr⟩ := by
          apply e.injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, fin_val_equiv_cast hdLM,
            Fin.val_castAdd]
        rw [hsymm]
        simp [B]
      · have hsymm : e.symm r = Sum.inr ⟨r.1 - d, by omega⟩ := by
          apply e.injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, fin_val_equiv_cast hdLM,
            Fin.val_natAdd]
          omega
        rw [hsymm]
        have hadd : d + (r.1 - d) = r.1 := by omega
        simp only [Sum.elim_inr, C, Matrix.of_apply]
        congr 1
        exact Fin.ext hadd
    rw [hEq]
    exact hdetU_mat
  -- Derive hind_B from |det U| = 1
  have hind_B : LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B i j : ℝ)) := by
    let UR : Matrix (Fin M) (Fin M) ℝ := U.map (Int.cast : ℤ → ℝ)
    have hdetUR_ne : Matrix.det UR ≠ 0 := by
      rw [det_map_intCast]
      have hne : Matrix.det U ≠ 0 := by intro h0; rw [h0] at hdetU_mat; norm_num at hdetU_mat
      exact Int.cast_ne_zero.mpr hne
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c_ext : Fin M → ℝ := fun r => if h : r.1 < d then c ⟨r.1, h⟩ else 0
    have hmul : URᵀ *ᵥ c_ext = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      have hj := congr_fun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      have hsum : ∑ r : Fin M, UR r j * c_ext r = ∑ i : Fin d, c i * (B i j : ℝ) := by
        let e : Fin d ⊕ Fin L ≃ Fin M := finSumFinEquiv.trans (Equiv.cast (by rw [hdLM]))
        rw [← e.sum_comp, Fintype.sum_sum_type]
        have hright : ∑ i : Fin L, UR (e (Sum.inr i)) j * c_ext (e (Sum.inr i)) = 0 := by
          refine Finset.sum_eq_zero (fun i _ => ?_)
          have hnot : ¬ (e (Sum.inr i)).1 < d := by
            simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, fin_val_equiv_cast hdLM,
              Fin.val_natAdd]
            omega
          simp [c_ext, hnot]
        rw [hright, add_zero]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hval : (e (Sum.inl i)).1 = i.1 := by
          simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, fin_val_equiv_cast hdLM,
            Fin.val_castAdd]
        have heq : e (Sum.inl i) = ⟨i.1, by omega⟩ := Fin.ext hval
        rw [heq]
        simp only [c_ext, i.2, ↓reduceDIte, UR, B, Matrix.map_apply, Matrix.of_apply]
        ring
      rw [hsum, hj]
    have hcext0 : c_ext = 0 := by
      have hunit : IsUnit (Matrix.det URᵀ) := by
        rw [Matrix.det_transpose]
        exact isUnit_iff_ne_zero.mpr hdetUR_ne
      calc c_ext = (1 : Matrix (Fin M) (Fin M) ℝ) *ᵥ c_ext := (Matrix.one_mulVec _).symm
        _ = ((URᵀ)⁻¹ * URᵀ) *ᵥ c_ext := by rw [Matrix.nonsing_inv_mul _ hunit]
        _ = (URᵀ)⁻¹ *ᵥ (URᵀ *ᵥ c_ext) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (URᵀ)⁻¹ *ᵥ 0 := by rw [hmul]
        _ = 0 := Matrix.mulVec_zero _
    intro i
    have h0 := congr_fun hcext0 ⟨i.1, by omega⟩
    simpa [c_ext, i.2] using h0
  -- Derive hind_W from hind_wide via ℚ → ℝ Gram determinant lift
  have hind_W_Q : LinearIndependent ℚ (fun i : Fin L => fun j : Fin M => (W i j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c_ext : Fin (L + 1) → ℚ := fun i => if h : i.1 < L then c ⟨i.1, h⟩ else 0
    have hwide0 : ∑ i : Fin (L + 1), c_ext i •
        (fun j : Fin (M - 1) => (ε (i.1 + j.1) : ℚ)) = 0 := by
      ext j
      have hj := congr_fun hc ⟨j.1, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      rw [Fin.sum_univ_castSucc]
      have hlast : c_ext (Fin.last L) = 0 := by simp [c_ext]
      rw [hlast, zero_mul, add_zero]
      have hEq : ∑ i : Fin L, c_ext i.castSucc * (ε (i.castSucc.1 + j.1) : ℚ) =
          ∑ i : Fin L, c i * (W i ⟨j.1, by omega⟩ : ℚ) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [c_ext, i.2, W]
      rw [hEq, hj]
    have hzero := Fintype.linearIndependent_iff.mp hind_wide c_ext hwide0
    intro i
    simpa [c_ext, i.2] using hzero i.castSucc
  have hind_W : LinearIndependent ℝ (fun i : Fin L => fun j : Fin M => (ε (i.1 + j.1) : ℝ)) := by
    simpa [W] using linearIndependent_real_of_rat W hind_W_Q
  have horth : B * Wᵀ = 0 := by
    ext k m
    simp only [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
    have h := hker_B k m.1 m.2
    rw [← h]
    refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hdetB_pos_R : 0 < Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) := by
    have hEq : (B * Bᵀ).map (Int.cast : ℤ → ℝ) =
        B.map (Int.cast : ℤ → ℝ) * (B.map (Int.cast : ℤ → ℝ))ᵀ := by
      ext i k; simp [Matrix.mul_apply]
    rw [hEq]
    exact (gram_posDef_of_linearIndependent (B.map (Int.cast : ℤ → ℝ)) hind_B).det_pos
  have hdetW_pos_R : 0 < Matrix.det ((W * Wᵀ).map (Int.cast : ℤ → ℝ)) := by
    have hEq : (W * Wᵀ).map (Int.cast : ℤ → ℝ) =
        W.map (Int.cast : ℤ → ℝ) * (W.map (Int.cast : ℤ → ℝ))ᵀ := by
      ext i k; simp [Matrix.mul_apply]
    rw [hEq]
    have hind_WR : LinearIndependent ℝ (fun i : Fin L => fun j : Fin M => (W.map (Int.cast : ℤ → ℝ)) i j) := by
      simpa [W] using hind_W
    exact (gram_posDef_of_linearIndependent (W.map (Int.cast : ℤ → ℝ)) hind_WR).det_pos
  have hdetB_pos : 0 < Matrix.det (B * Bᵀ) := by
    rw [det_map_intCast] at hdetB_pos_R
    exact_mod_cast hdetB_pos_R
  have hdetW_pos : 0 < Matrix.det (W * Wᵀ) := by
    rw [det_map_intCast] at hdetW_pos_R
    exact_mod_cast hdetW_pos_R
  -- Deduce ∃ k, Z_0(row k of B) ≠ 0 from y ∉ RowSpace_ℚ(W)
  have hZ0_ne : ∃ k : Fin d, ∑ j : Fin M, (y j.1 : ℤ) * B k j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hnotmem := wide_hankel_y_not_in_rowspace_local y ε L M hM2 hrec hind_wide
    apply hnotmem
    -- Over ℚ, [B_Q; W_Q] is invertible and B_Q * W_Qᵀ = 0, so B_Q *ᵥ y = 0 ⇒ y ∈ RowSpace_ℚ(W)
    let e : Fin d ⊕ Fin L ≃ Fin M := finSumFinEquiv.trans (Equiv.cast (by rw [hdLM]))
    let BQ : Matrix (Fin d) (Fin M) ℚ := B.map (Int.cast : ℤ → ℚ)
    let WQ : Matrix (Fin L) (Fin M) ℚ := W.map (Int.cast : ℤ → ℚ)
    let BWQ : Matrix (Fin d ⊕ Fin L) (Fin d ⊕ Fin L) ℚ :=
      (Matrix.of (fun r j => Sum.elim (fun i => BQ i j) (fun i => WQ i j) r)).submatrix id e
    have horthQ : BQ * WQᵀ = 0 := by
      have h : (B * Wᵀ).map (Int.cast : ℤ → ℚ) = 0 := by rw [horth]; ext i j; simp
      rw [← h]
      ext i k
      simp [BQ, WQ, Matrix.mul_apply]
    have hBWQ_gram : BWQ * BWQᵀ = Matrix.fromBlocks (BQ * BQᵀ) 0 0 (WQ * WQᵀ) := by
      ext r c
      rcases r with r | r <;> rcases c with c | c
      · simp only [BWQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.of_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁]
        exact e.sum_comp (fun j => BQ r j * BQ c j)
      · simp only [BWQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [e.sum_comp (fun j => BQ r j * WQ c j)]
        have hrc := congr_fun (congr_fun horthQ r) c
        simpa [Matrix.mul_apply] using hrc
      · simp only [BWQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [e.sum_comp (fun j => WQ r j * BQ c j)]
        have hrc := congr_fun (congr_fun horthQ c) r
        simpa [Matrix.mul_apply, mul_comm] using hrc
      · simp only [BWQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂]
        exact e.sum_comp (fun j => WQ r j * WQ c j)
    have hdetBQ_ne : Matrix.det (BQ * BQᵀ) ≠ 0 := by
      have hEq : BQ * BQᵀ = (B * Bᵀ).map (Int.cast : ℤ → ℚ) := by
        ext i k; simp [BQ, Matrix.mul_apply]
      rw [hEq, det_map_intCast]
      exact Int.cast_ne_zero.mpr (ne_of_gt hdetB_pos)
    have hdetWQ_ne : Matrix.det (WQ * WQᵀ) ≠ 0 := by
      have hEq : WQ * WQᵀ = (W * Wᵀ).map (Int.cast : ℤ → ℚ) := by
        ext i k; simp [WQ, Matrix.mul_apply]
      rw [hEq, det_map_intCast]
      exact Int.cast_ne_zero.mpr (ne_of_gt hdetW_pos)
    have hdetBWQ_ne : Matrix.det BWQ ≠ 0 := by
      intro h0
      have h := congrArg Matrix.det hBWQ_gram
      rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_fromBlocks_zero₁₂] at h
      exact mul_ne_zero hdetBQ_ne hdetWQ_ne h.symm
    have hdetBWQT_unit : IsUnit (Matrix.det BWQᵀ) := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hdetBWQ_ne
    -- Express y_e := y ∘ e = BWQᵀ *ᵥ z, split z into (α, β)
    let yQ : Fin M → ℚ := fun j => (y j.1 : ℚ)
    let y_e : Fin d ⊕ Fin L → ℚ := yQ ∘ e
    let z : Fin d ⊕ Fin L → ℚ := (BWQᵀ)⁻¹ *ᵥ y_e
    have hy_e_eq : BWQᵀ *ᵥ z = y_e := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv BWQᵀ hdetBWQT_unit, Matrix.one_mulVec]
    let α : Fin d → ℚ := fun i => z (Sum.inl i)
    let β : Fin L → ℚ := fun i => z (Sum.inr i)
    have hyQ_eq : ∀ j : Fin M, yQ j = (∑ i : Fin d, α i * BQ i j) + (∑ i : Fin L, β i * WQ i j) := by
      intro j
      have h := congr_fun hy_e_eq (e.symm j)
      simp only [y_e, Function.comp_apply, Equiv.apply_symm_apply] at h
      rw [← h]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, BWQ, Matrix.submatrix_apply,
        id_eq, Equiv.apply_symm_apply, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, α, β]
      congr 1 <;> refine Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    -- Multiply by BQ to get (BQ * BQᵀ) *ᵥ α = 0, hence α = 0
    have hBQ_y : BQ *ᵥ yQ = 0 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, BQ, yQ]
      have hk := hall k
      have hkQ : ((∑ j : Fin M, (y j.1 : ℤ) * B k j : ℤ) : ℚ) = 0 := by exact_mod_cast hk
      push_cast at hkQ
      rw [← hkQ]
      refine Finset.sum_congr rfl (fun j _ => by simp [mul_comm])
    have hBQBQ_α : (BQ * BQᵀ) *ᵥ α = 0 := by
      ext k
      have hk := congr_fun hBQ_y k
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk ⊢
      have h1 : ∑ j : Fin M, BQ k j * yQ j =
          (∑ i : Fin d, (BQ * BQᵀ) k i * α i) + (∑ i : Fin L, (BQ * WQᵀ) k i * β i) := by
        simp_rw [hyQ_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [horthQ] at h1
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h1
      linarith
    have hα_zero : α = 0 := by
      have hunit : IsUnit (Matrix.det (BQ * BQᵀ)) := isUnit_iff_ne_zero.mpr hdetBQ_ne
      calc α = (1 : Matrix (Fin d) (Fin d) ℚ) *ᵥ α := (Matrix.one_mulVec α).symm
        _ = ((BQ * BQᵀ)⁻¹ * (BQ * BQᵀ)) *ᵥ α := by rw [Matrix.nonsing_inv_mul _ hunit]
        _ = (BQ * BQᵀ)⁻¹ *ᵥ ((BQ * BQᵀ) *ᵥ α) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (BQ * BQᵀ)⁻¹ *ᵥ 0 := by rw [hBQBQ_α]
        _ = 0 := Matrix.mulVec_zero _
    -- Therefore yQ = ∑ i : Fin L, β i • row_i(WQ) ∈ span_ℚ(rows of W)
    have hy_span : yQ = ∑ i : Fin L, β i • (fun j : Fin M => (ε (i.1 + j.1) : ℚ)) := by
      ext j
      rw [hyQ_eq j, hα_zero]
      simp [WQ, W, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (fun j : Fin M => (y j.1 : ℚ)) = yQ from rfl, hy_span]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  -- Apply Theorem C + orthogonal_lattice_gram_det_le
  have hcov := (covolume_exclusion_theorem y ε L M d hd (by omega) hrec heps B hind_B hker_B hZ0_ne).2
  have hle_int := (orthogonal_lattice_gram_det_le hdLM B W C horth hdetU hdetB_pos hdetW_pos).2
  have hle_R : Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) ≤
      Matrix.det ((W * Wᵀ).map (Int.cast : ℤ → ℝ)) := by
    rw [det_map_intCast, det_map_intCast]
    exact_mod_cast hle_int
  have hcoeff_nn : (0 : ℝ) ≤ 9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) := by positivity
  have hmul : 9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
        Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) ≤
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
        Matrix.det ((W * Wᵀ).map (Int.cast : ℤ → ℝ)) :=
    mul_le_mul_of_nonneg_left hle_R hcoeff_nn
  linarith


/-! ## Section 1: Gram Determinant Bounds & Unimodular Invariance (Lemmas 53.1, 53.2a, 53.2b) -/

/-- **Lemma 53.2a (`gram_det_unit_triangular_eq`):**
Invariance of the real Gram determinant under any left transformation `U` with `det U = 1`
(in particular, any unit lower-triangular or unit upper-triangular matrix). -/
theorem gram_det_unit_triangular_eq {L M : ℕ}
    (U : Matrix (Fin L) (Fin L) ℝ) (hdet : Matrix.det U = 1)
    (A : Matrix (Fin L) (Fin M) ℝ) :
    Matrix.det ((U * A) * (U * A)ᵀ) = Matrix.det (A * Aᵀ) := by
  have hassoc : (U * A) * (U * A)ᵀ = U * (A * Aᵀ) * Uᵀ := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet, one_mul, mul_one]

/-- Helper: determinant of a unit lower-triangular matrix is `1`. -/
private lemma det_eq_one_of_unit_lowerTriangular {L : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin L) (Fin L) R)
    (hlow : ∀ i j : Fin L, i < j → U i j = 0)
    (hdiag : ∀ i : Fin L, U i i = 1) :
    Matrix.det U = 1 := by
  have htri : U.BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact hlow i j hij
  rw [Matrix.det_of_isLowerTriangular U htri]
  simp [hdiag]

/-- Helper: determinant of a unit upper-triangular matrix is `1`. -/
private lemma det_eq_one_of_unit_upperTriangular {L : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin L) (Fin L) R)
    (hup : ∀ i j : Fin L, j < i → U i j = 0)
    (hdiag : ∀ i : Fin L, U i i = 1) :
    Matrix.det U = 1 := by
  have htri : U.BlockTriangular id := by
    intro i j hij
    exact hup i j hij
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

/-- Helper: product monotonicity on `ℝ` for nonnegative factors. -/
private lemma prod_le_prod_of_nonneg {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hale : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hsle : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs0
    exact mul_le_mul hale (ih hs0 hsle) hprod_nn (le_trans ha0 hale)

/-- Combined nonnegativity and Hadamard upper bound for real Gram determinants,
proved cleanly by induction on `L` via rank-1 orthogonal projection (Schur complement). -/
private lemma gram_det_nonneg_and_le_prod {L M : ℕ} (A : Matrix (Fin L) (Fin M) ℝ) :
    0 ≤ Matrix.det (A * Aᵀ) ∧ Matrix.det (A * Aᵀ) ≤ ∏ i : Fin L, ∑ j : Fin M, (A i j) ^ 2 := by
  induction L with
  | zero =>
    simp
  | succ n ih =>
    let v : Fin M → ℝ := fun j => A 0 j
    let s : ℝ := ∑ j : Fin M, (v j) ^ 2
    have hs_nn : 0 ≤ s := Finset.sum_nonneg (fun j _ => sq_nonneg (v j))
    by_cases hs0 : s = 0
    · have hv0 : ∀ j : Fin M, v j = 0 := by
        intro j
        have hsq : (v j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (v k))).mp hs0 j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hsq
      have hrow0 : ∀ k : Fin (n + 1), (A * Aᵀ) 0 k = 0 := by
        intro k
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        change v j * A k j = 0
        rw [hv0 j, zero_mul]
      have hdet0 : Matrix.det (A * Aᵀ) = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
      refine ⟨by linarith, ?_⟩
      rw [hdet0]
      exact Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (A i j)))
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      let B : Matrix (Fin n) (Fin M) ℝ := Matrix.of (fun i j => A i.succ j)
      let c : Fin n → ℝ := fun i => (∑ j : Fin M, B i j * v j) / s
      let B' : Matrix (Fin n) (Fin M) ℝ := Matrix.of (fun i j => B i j - c i * v j)
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i k =>
        if i = k then 1
        else if k = 0 then
          match i with
          | ⟨0, _⟩ => 0
          | ⟨r + 1, hr⟩ => -(c ⟨r, Nat.lt_of_succ_lt_succ hr⟩)
        else 0
      have hdetU : Matrix.det U = 1 := by
        apply det_eq_one_of_unit_lowerTriangular
        · intro i k hik
          have hne : i ≠ k := ne_of_lt hik
          have hk0 : k ≠ 0 := by
            intro hk
            rw [hk] at hik
            exact absurd hik (Fin.not_lt_zero i)
          simp [U, hne, hk0]
        · intro i
          simp [U]
      let A' : Matrix (Fin (n + 1)) (Fin M) ℝ := U * A
      have hA'0 : ∀ j : Fin M, A' 0 j = v j := by
        intro j
        simp only [A', Matrix.mul_apply]
        rw [Fin.sum_univ_succ]
        have hrest : ∑ i : Fin n, U 0 i.succ * A i.succ j = 0 := by
          refine Finset.sum_eq_zero (fun i _ => ?_)
          have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
          simp [U, hne, Fin.succ_ne_zero i]
        rw [hrest, add_zero]
        simp [U, v]
      have hA'succ : ∀ (i : Fin n) (j : Fin M), A' i.succ j = B' i j := by
        intro i j
        simp only [A', Matrix.mul_apply]
        rw [Fin.sum_univ_succ]
        have h0 : U i.succ 0 = -(c i) := by
          cases i with
          | mk r hr =>
            simp [U]
        have hrest : ∑ k : Fin n, U i.succ k.succ * A k.succ j = B i j := by
          rw [Finset.sum_eq_single i]
          · simp [U, B]
          · intro k _ hki
            have hne : i.succ ≠ k.succ := fun h => hki (Fin.succ_injective _ h).symm
            simp [U, hne, Fin.succ_ne_zero k]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [h0, hrest]
        change -(c i) * v j + B i j = B i j - c i * v j
        ring
      have hG00 : (A' * A'ᵀ) 0 0 = s := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hA'0, s, sq]
      have hG0succ : ∀ k : Fin n, (A' * A'ᵀ) 0 k.succ = 0 := by
        intro k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hA'0, hA'succ]
        have hexp : ∑ j : Fin M, v j * B' k j =
            (∑ j : Fin M, B k j * v j) - c k * (∑ j : Fin M, (v j) ^ 2) := by
          simp only [B', Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
          congr 1
          · refine Finset.sum_congr rfl (fun j _ => by ring)
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hexp]
        change (∑ j : Fin M, B k j * v j) - ((∑ j : Fin M, B k j * v j) / s) * s = 0
        rw [div_mul_cancel₀ _ hs0, sub_self]
      have hGsub : (A' * A'ᵀ).submatrix Fin.succ Fin.succ = B' * B'ᵀ := by
        ext i k
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, hA'succ]
      have hdet_eq : Matrix.det (A * Aᵀ) = s * Matrix.det (B' * B'ᵀ) := by
        rw [← gram_det_unit_triangular_eq U hdetU A]
        change Matrix.det (A' * A'ᵀ) = s * Matrix.det (B' * B'ᵀ)
        rw [Matrix.det_succ_row_zero]
        rw [Fin.sum_univ_succ]
        have hrest : ∑ j : Fin n,
            (-1 : ℝ) ^ (j.succ : ℕ) * (A' * A'ᵀ) 0 j.succ *
              ((A' * A'ᵀ).submatrix Fin.succ j.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          rw [hG0succ j, mul_zero, zero_mul]
        rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hG00]
        have hsub0 : (A' * A'ᵀ).submatrix Fin.succ (0 : Fin (n + 1)).succAbove = B' * B'ᵀ := by
          simpa [Fin.succAbove_zero] using hGsub
        rw [hsub0]
      obtain ⟨hih_nn, hih_le⟩ := ih B'
      refine ⟨by rw [hdet_eq]; exact mul_nonneg hs_nn hih_nn, ?_⟩
      have hrow_le : ∀ i : Fin n,
          ∑ j : Fin M, (B' i j) ^ 2 ≤ ∑ j : Fin M, (B i j) ^ 2 := by
        intro i
        have hexp : ∑ j : Fin M, (B' i j) ^ 2 =
            (∑ j : Fin M, (B i j) ^ 2) - (∑ j : Fin M, B i j * v j) ^ 2 / s := by
          have h1 : ∀ j : Fin M, (B' i j) ^ 2 =
              (B i j) ^ 2 - 2 * c i * (B i j * v j) + (c i) ^ 2 * (v j) ^ 2 := by
            intro j
            simp only [B', Matrix.of_apply]
            ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          change (∑ j : Fin M, (B i j) ^ 2) - 2 * c i * (∑ j : Fin M, B i j * v j) +
              (c i) ^ 2 * s =
              (∑ j : Fin M, (B i j) ^ 2) - (∑ j : Fin M, B i j * v j) ^ 2 / s
          dsimp only [c]
          field_simp [hs0]
          ring
        rw [hexp]
        have hnonneg : 0 ≤ (∑ j : Fin M, B i j * v j) ^ 2 / s :=
          div_nonneg (sq_nonneg _) hs_nn
        linarith
      have hprod_le : ∏ i : Fin n, (∑ j : Fin M, (B' i j) ^ 2) ≤
          ∏ i : Fin n, (∑ j : Fin M, (B i j) ^ 2) :=
        prod_le_prod_of_nonneg Finset.univ _ _
          (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
          (fun i _ => hrow_le i)
      calc Matrix.det (A * Aᵀ)
          = s * Matrix.det (B' * B'ᵀ) := hdet_eq
        _ ≤ s * ∏ i : Fin n, ∑ j : Fin M, (B' i j) ^ 2 :=
            mul_le_mul_of_nonneg_left hih_le hs_nn
        _ ≤ s * ∏ i : Fin n, ∑ j : Fin M, (B i j) ^ 2 :=
            mul_le_mul_of_nonneg_left hprod_le hs_nn
        _ = ∏ i : Fin (n + 1), ∑ j : Fin M, (A i j) ^ 2 := by
            rw [Fin.prod_univ_succ]
            rfl

/-- **Lemma 53.1 (`gram_det_le_prod_row_sq_norm`):**
Hadamard's inequality for real Gram matrices:
`Matrix.det (A * Aᵀ) ≤ ∏ i : Fin L, ∑ j : Fin M, (A i j) ^ 2`. -/
theorem gram_det_le_prod_row_sq_norm {L M : ℕ} (A : Matrix (Fin L) (Fin M) ℝ) :
    Matrix.det (A * Aᵀ) ≤ ∏ i : Fin L, ∑ j : Fin M, (A i j) ^ 2 :=
  (gram_det_nonneg_and_le_prod A).2

/-- **Lemma 53.2b (`gram_det_orth_proj_bound`):**
Closed-form orthogonal-projection Gram determinant bound: for any `A : Matrix (Fin L) (Fin M) ℝ`
and any family of pairwise-orthogonal future row subsets `P : Fin L → Finset (Fin L)` with
positive row norms, projecting row `i` onto `span{A_p : p ∈ P i}` via a unit upper-triangular
transformation yields
`det (A * Aᵀ) ≤ ∏ i, (‖A_i‖_2^2 - ∑ p ∈ P i, ⟨A_i, A_p⟩^2 / ‖A_p‖_2^2)`. -/
theorem gram_det_orth_proj_bound {L M : ℕ} (A : Matrix (Fin L) (Fin M) ℝ)
    (P : Fin L → Finset (Fin L))
    (hP_gt : ∀ i, ∀ p ∈ P i, i < p)
    (hP_orth : ∀ i, ∀ p ∈ P i, ∀ q ∈ P i, p ≠ q → ∑ j : Fin M, A p j * A q j = 0)
    (hP_pos : ∀ i, ∀ p ∈ P i, 0 < ∑ j : Fin M, (A p j) ^ 2) :
    Matrix.det (A * Aᵀ) ≤
      ∏ i : Fin L,
        ((∑ j : Fin M, (A i j) ^ 2) -
          ∑ p ∈ P i, (∑ j : Fin M, A i j * A p j) ^ 2 / (∑ j : Fin M, (A p j) ^ 2)) := by
  let α : Fin L → Fin L → ℝ := fun i p =>
    (∑ j : Fin M, A i j * A p j) / (∑ j : Fin M, (A p j) ^ 2)
  let R : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i k =>
    if i = k then 1 else if k ∈ P i then -(α i k) else 0
  have hdetR : Matrix.det R = 1 := by
    apply det_eq_one_of_unit_upperTriangular
    · intro i k hki
      have hne : i ≠ k := ne_of_gt hki
      have hnotmem : k ∉ P i := fun hmem => not_lt_of_gt hki (hP_gt i k hmem)
      simp [R, hne, hnotmem]
    · intro i
      simp [R]
  have hRA_entry : ∀ (i : Fin L) (j : Fin M),
      (R * A) i j = A i j - ∑ p ∈ P i, α i p * A p j := by
    intro i j
    simp only [Matrix.mul_apply]
    have hi_notmem : i ∉ P i := fun hmem => lt_irrefl i (hP_gt i i hmem)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : R i i * A i j = A i j := by simp [R]
    rw [hdiag]
    have hrest : ∑ k ∈ Finset.univ.erase i, R i k * A k j = -(∑ p ∈ P i, α i p * A p j) := by
      rw [← Finset.sum_neg_distrib]
      have hsub : P i ⊆ Finset.univ.erase i := fun p hp =>
        Finset.mem_erase.mpr ⟨ne_of_gt (hP_gt i p hp), Finset.mem_univ p⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun p hp => ?_)
        have hne : i ≠ p := ne_of_lt (hP_gt i p hp)
        simp [R, hne, hp]
      · intro k hk hknot
        have hne : i ≠ k := (Finset.mem_erase.mp hk).1.symm
        simp [R, hne, hknot]
    rw [hrest]
    ring
  have hrow_sq : ∀ i : Fin L,
      ∑ j : Fin M, ((R * A) i j) ^ 2 =
        (∑ j : Fin M, (A i j) ^ 2) -
          ∑ p ∈ P i, (∑ j : Fin M, A i j * A p j) ^ 2 / (∑ j : Fin M, (A p j) ^ 2) := by
    intro i
    have hexp : ∑ j : Fin M, ((R * A) i j) ^ 2 =
        (∑ j : Fin M, (A i j) ^ 2) -
        2 * (∑ p ∈ P i, α i p * (∑ j : Fin M, A i j * A p j)) +
        (∑ p ∈ P i, ∑ q ∈ P i, α i p * α i q * (∑ j : Fin M, A p j * A q j)) := by
      have hterm : ∀ j : Fin M, ((R * A) i j) ^ 2 =
          (A i j) ^ 2 - 2 * (∑ p ∈ P i, α i p * (A i j * A p j)) +
          (∑ p ∈ P i, ∑ q ∈ P i, α i p * α i q * (A p j * A q j)) := by
        intro j
        rw [hRA_entry i j, sub_sq]
        have hmid : 2 * A i j * (∑ p ∈ P i, α i p * A p j) =
            2 * ∑ p ∈ P i, α i p * (A i j * A p j) := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun p _ => by ring)
        have hsq : (∑ p ∈ P i, α i p * A p j) ^ 2 =
            ∑ p ∈ P i, ∑ q ∈ P i, α i p * α i q * (A p j * A q j) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => by ring)
        rw [hmid, hsq]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      · congr 1
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [← Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [← Finset.mul_sum]
    have hdouble : ∑ p ∈ P i, ∑ q ∈ P i, α i p * α i q * (∑ j : Fin M, A p j * A q j) =
        ∑ p ∈ P i, (∑ j : Fin M, A i j * A p j) ^ 2 / (∑ j : Fin M, (A p j) ^ 2) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [Finset.sum_eq_single p]
      · have hpos : (∑ j : Fin M, (A p j) ^ 2) ≠ 0 := ne_of_gt (hP_pos i p hp)
        have hsq_eq : ∑ j : Fin M, A p j * A p j = ∑ j : Fin M, (A p j) ^ 2 :=
          Finset.sum_congr rfl (fun j _ => by ring)
        rw [hsq_eq]
        dsimp only [α]
        field_simp [hpos]
      · intro q hq hqp
        rw [hP_orth i p hp q hq hqp.symm, mul_zero]
      · intro hnot
        exact absurd hp hnot
    have hlinear : ∑ p ∈ P i, α i p * (∑ j : Fin M, A i j * A p j) =
        ∑ p ∈ P i, (∑ j : Fin M, A i j * A p j) ^ 2 / (∑ j : Fin M, (A p j) ^ 2) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      dsimp only [α]
      ring
    rw [hexp, hlinear, hdouble]
    ring
  calc Matrix.det (A * Aᵀ)
      = Matrix.det ((R * A) * (R * A)ᵀ) := (gram_det_unit_triangular_eq R hdetR A).symm
    _ ≤ ∏ i : Fin L, ∑ j : Fin M, ((R * A) i j) ^ 2 := gram_det_le_prod_row_sq_norm (R * A)
    _ = ∏ i : Fin L,
          ((∑ j : Fin M, (A i j) ^ 2) -
            ∑ p ∈ P i, (∑ j : Fin M, A i j * A p j) ^ 2 / (∑ j : Fin M, (A p j) ^ 2)) := by
        refine Finset.prod_congr rfl (fun i _ => hrow_sq i)

/-- **Corollary (`gram_det_optimal_aspect_ratio_monotone`):**
Appending a column to any real `L × M` matrix weakly increases its Gram determinant:
`det (A_trunc * A_truncᵀ) ≤ det (A * Aᵀ)`.
Combined with the `(3/2)^(2(M-1))` RHS factor in `gram_det_covolume_exclusion`, this confirms
that `M = L + 2` is the unique optimal aspect ratio. -/
theorem gram_det_optimal_aspect_ratio_monotone {L M : ℕ}
    (A : Matrix (Fin L) (Fin (M + 1)) ℝ) :
    let A_trunc : Matrix (Fin L) (Fin M) ℝ := Matrix.of (fun i j => A i j.castSucc)
    Matrix.det (A_trunc * A_truncᵀ) ≤ Matrix.det (A * Aᵀ) := by
  intro A_trunc
  have hnn_A : 0 ≤ Matrix.det (A * Aᵀ) := (gram_det_nonneg_and_le_prod A).1
  have hnn_T : 0 ≤ Matrix.det (A_trunc * A_truncᵀ) := (gram_det_nonneg_and_le_prod A_trunc).1
  by_cases hdet0 : Matrix.det (A_trunc * A_truncᵀ) = 0
  · linarith
  · have hdet_pos : 0 < Matrix.det (A_trunc * A_truncᵀ) :=
      lt_of_le_of_ne hnn_T (Ne.symm hdet0)
    let G : Matrix (Fin L) (Fin L) ℝ := A_trunc * A_truncᵀ
    let v : Fin L → ℝ := fun i => A i (Fin.last M)
    let w : Fin L → ℝ := G⁻¹ *ᵥ v
    let C : Matrix (Fin L) (Fin 1) ℝ := Matrix.of (fun i _ => w i)
    let R : Matrix (Fin 1) (Fin L) ℝ := Matrix.of (fun _ j => v j)
    have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet0
    have hGw : G *ᵥ w = v := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hunit, Matrix.one_mulVec]
    have hdecomp : A * Aᵀ = G * (1 + C * R) := by
      rw [Matrix.mul_add, Matrix.mul_one]
      ext i k
      rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
      congr 1
      have hGC : (G * (C * R)) i k = (G *ᵥ w) i * v k := by
        rw [← Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Fin.sum_univ_one, C, R, Matrix.of_apply,
          Matrix.mulVec, dotProduct]
      rw [hGC, hGw]
      simp [v]
    have hdet_factor : Matrix.det (1 + C * R) = 1 + ∑ i : Fin L, v i * w i := by
      rw [Matrix.det_one_add_mul_comm]
      rw [Matrix.det_fin_one]
      simp [Matrix.add_apply, Matrix.mul_apply, R, C]
    have hquad : ∑ i : Fin L, v i * w i = ∑ j : Fin M, (∑ i : Fin L, w i * A_trunc i j) ^ 2 := by
      have hvw : ∑ i : Fin L, v i * w i = ∑ i : Fin L, (G *ᵥ w) i * w i := by
        refine Finset.sum_congr rfl (fun i _ => by rw [hGw])
      rw [hvw]
      simp only [Matrix.mulVec, dotProduct, G, Matrix.mul_apply, Matrix.transpose_apply, sq]
      calc ∑ i : Fin L, (∑ k : Fin L, (∑ j : Fin M, A_trunc i j * A_trunc k j) * w k) * w i
          = ∑ i : Fin L, ∑ k : Fin L, ∑ j : Fin M,
              (w i * A_trunc i j) * (w k * A_trunc k j) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ i : Fin L, ∑ j : Fin M, ∑ k : Fin L,
              (w i * A_trunc i j) * (w k * A_trunc k j) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ j : Fin M, ∑ i : Fin L, ∑ k : Fin L,
              (w i * A_trunc i j) * (w k * A_trunc k j) := Finset.sum_comm
        _ = ∑ j : Fin M, (∑ i : Fin L, w i * A_trunc i j) * (∑ k : Fin L, w k * A_trunc k j) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
    have hfactor_ge : 1 ≤ Matrix.det (1 + C * R) := by
      rw [hdet_factor, hquad]
      have hsq_nn : 0 ≤ ∑ j : Fin M, (∑ i : Fin L, w i * A_trunc i j) ^ 2 :=
        Finset.sum_nonneg (fun j _ => sq_nonneg _)
      linarith
    rw [hdecomp, Matrix.det_mul]
    nlinarith

/-- **Corollary (`hankel_gram_det_optimal_aspect_ratio_monotone`):**
Hankel-matrix specialization of `gram_det_optimal_aspect_ratio_monotone`:
`det (W_{L, M} W_{L, M}ᵀ) ≤ det (W_{L, M+1} W_{L, M+1}ᵀ)` for every binary sequence `ε`. -/
theorem hankel_gram_det_optimal_aspect_ratio_monotone (ε : ℕ → ℕ) (L M : ℕ) :
    let W_M : Matrix (Fin L) (Fin M) ℝ := Matrix.of (fun i j => (ε (i.1 + j.1) : ℝ))
    let W_M1 : Matrix (Fin L) (Fin (M + 1)) ℝ := Matrix.of (fun i j => (ε (i.1 + j.1) : ℝ))
    Matrix.det (W_M * W_Mᵀ) ≤ Matrix.det (W_M1 * W_M1ᵀ) := by
  intro W_M W_M1
  simpa [W_M, W_M1] using gram_det_optimal_aspect_ratio_monotone W_M1

/-! ## Section 2: Master Bridge (`asymptotic_gram_det_infinite_orbit_exclusion` — Theorem 53.3) -/

/-- Elementary Bernoulli inequality: `1 + n * x ≤ (1 + x) ^ n` for `0 ≤ x`. -/
private lemma one_add_mul_le_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hkx : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx
    nlinarith

/-- **Theorem 53.3 (`asymptotic_gram_det_infinite_orbit_exclusion` — Master Bridge):**
Combines `orbit_infinitely_many_nonsingular_hankel` (Module #45) and
`gram_det_covolume_exclusion` (Module #52) at the optimal aspect ratio `M = L + 2`.
For any positive `3/2`-orbit (`2 * y (t + 1) = 3 * y t + ε t`, `ε t ≤ 1`, `1 ≤ y 0`),
if there exist `C ≥ 0`, `0 ≤ θ < 16 / 9`, and `L₀ : ℕ` such that for all `L ≥ L₀`,
`det (W_{L, L+2} W_{L, L+2}ᵀ) ≤ C * θ ^ L`, then `False`. -/
theorem asymptotic_gram_det_infinite_orbit_exclusion (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (C θ : ℝ) (hC : 0 ≤ C) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 16 / 9) (L₀ : ℕ)
    (hbound : ∀ L ≥ L₀,
      let W : Matrix (Fin L) (Fin (L + 2)) ℤ := Matrix.of (fun i j => (ε (i.1 + j.1) : ℤ))
      Matrix.det ((W * Wᵀ).map (Int.cast : ℤ → ℝ)) ≤ C * θ ^ L) :
    False := by
  let ρ : ℝ := max ((9 / 4 : ℝ) * θ) 1
  have hρ_ge1 : 1 ≤ ρ := le_max_right _ _
  have hρ_pos : 0 < ρ := by linarith
  have hρ_lt4 : ρ < 4 := by
    apply max_lt
    · linarith
    · norm_num
  have h94θ_le_ρ : (9 / 4 : ℝ) * θ ≤ ρ := le_max_left _ _
  let x : ℝ := 4 / ρ - 1
  have hx_pos : 0 < x := by
    dsimp only [x]
    have h1 : 1 < 4 / ρ := (one_lt_div hρ_pos).mpr hρ_lt4
    linarith
  let K_const : ℝ := (81 / 4 : ℝ) * ((y 0 : ℝ) + 1) ^ 2 * C
  have hK_nn : 0 ≤ K_const := by positivity
  let N : ℕ := max (L₀ + 1) (max 2 (Nat.ceil (K_const / (5 * x)) + 2))
  obtain ⟨d, hd_ge, hd_det⟩ := orbit_infinitely_many_nonsingular_hankel y ε heps hrec hy0 N
  have hd_ge2 : 2 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd_ge
  let L : ℕ := d - 1
  have hL_ge_L0 : L₀ ≤ L := by
    have h1 : L₀ + 1 ≤ d := le_trans (le_max_left _ _) hd_ge
    omega
  have hL_ge_ceil : Nat.ceil (K_const / (5 * x)) + 1 ≤ L := by
    have h1 : Nat.ceil (K_const / (5 * x)) + 2 ≤ d :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd_ge
    omega
  have hd_eq : L + 1 = d := by omega
  have hind_wide : LinearIndependent ℚ
      (fun i : Fin (L + 1) => fun j : Fin (L + 2 - 1) => (ε (i.1 + j.1) : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let e : Fin (L + 1) ≃ Fin d := Equiv.cast (congrArg Fin hd_eq)
    let c' : Fin d → ℚ := fun i => c (e.symm i)
    have hvecMul : Matrix.vecMul c' (hankelMat ε d) = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, hankelMat, Matrix.of_apply, Pi.zero_apply]
      have hj := congr_fun hc ⟨j.1, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      rw [← hj]
      refine Fintype.sum_equiv e.symm _ _ (fun i => ?_)
      have hval : (e.symm i).1 = i.1 := by
        dsimp only [e]
        rw [Equiv.cast_symm]
        exact fin_val_equiv_cast hd_eq.symm i
      simp [c', hval]
    have hunit : IsUnit (hankelMat ε d).det := isUnit_iff_ne_zero.mpr hd_det
    have hc'0 : c' = 0 := by
      calc c' = Matrix.vecMul c' (1 : Matrix (Fin d) (Fin d) ℚ) := (Matrix.vecMul_one c').symm
        _ = Matrix.vecMul c' (hankelMat ε d * (hankelMat ε d)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hunit]
        _ = Matrix.vecMul (Matrix.vecMul c' (hankelMat ε d)) (hankelMat ε d)⁻¹ :=
            (Matrix.vecMul_vecMul _ _ _).symm
        _ = Matrix.vecMul 0 (hankelMat ε d)⁻¹ := by rw [hvecMul]
        _ = 0 := Matrix.zero_vecMul _
    intro i
    have hi := congr_fun hc'0 (e i)
    simpa [c'] using hi
  have hcov := gram_det_covolume_exclusion y ε L (L + 2) (by omega) (by omega) hrec heps hind_wide
  have hbd := hbound L hL_ge_L0
  dsimp only at hcov hbd
  have hpow4 : (2 : ℝ) ^ (2 * L) = (4 : ℝ) ^ L := by
    rw [pow_mul]
    norm_num
  have hpow94 : (3 / 2 : ℝ) ^ (2 * (L + 2 - 1)) = (9 / 4 : ℝ) * (9 / 4 : ℝ) ^ L := by
    have hsub : L + 2 - 1 = L + 1 := by omega
    rw [hsub, mul_add, pow_add, pow_mul]
    norm_num
    ring
  have hcoeff_nn : (0 : ℝ) ≤ 9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (L + 2 - 1)) := by
    positivity
  have hstep1 : 5 * (4 : ℝ) ^ L < K_const * ((9 / 4 : ℝ) * θ) ^ L := by
    have hmul := mul_le_mul_of_nonneg_left hbd hcoeff_nn
    have hlt := lt_of_lt_of_le hcov hmul
    rw [hpow4, hpow94] at hlt
    have hrhs : 9 * ((y 0 : ℝ) + 1) ^ 2 * ((9 / 4 : ℝ) * (9 / 4 : ℝ) ^ L) * (C * θ ^ L) =
        K_const * ((9 / 4 : ℝ) * θ) ^ L := by
      dsimp only [K_const]
      rw [mul_pow]
      ring
    linarith
  have hpow_le : ((9 / 4 : ℝ) * θ) ^ L ≤ ρ ^ L :=
    pow_le_pow_left₀ (by positivity) h94θ_le_ρ L
  have hstep2 : 5 * (4 : ℝ) ^ L < K_const * ρ ^ L :=
    lt_of_lt_of_le hstep1 (mul_le_mul_of_nonneg_left hpow_le hK_nn)
  have hρL_pos : (0 : ℝ) < ρ ^ L := pow_pos hρ_pos L
  have hdiv : 5 * (4 / ρ) ^ L < K_const := by
    rw [div_pow, mul_div_assoc', div_lt_iff₀ hρL_pos]
    linarith
  have h4ρ_eq : 4 / ρ = 1 + x := by dsimp only [x]; ring
  have hbern : 1 + (L : ℝ) * x ≤ (4 / ρ) ^ L := by
    rw [h4ρ_eq]
    exact one_add_mul_le_pow (le_of_lt hx_pos) L
  have hL_big : K_const / (5 * x) < (L : ℝ) := by
    have h1 : K_const / (5 * x) ≤ (Nat.ceil (K_const / (5 * x)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (K_const / (5 * x)) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL_ge_ceil
    linarith
  have h5x_pos : 0 < 5 * x := by positivity
  have hK_lt : K_const < 5 * ((L : ℝ) * x) := by
    have h := (div_lt_iff₀ h5x_pos).mp hL_big
    linarith
  linarith

/-! ## Section 3: Direct Binary Variation Product Exclusion (Theorem 53.4) -/

/-- Binary transition count `binaryVariation ε a b`: the number of `t ∈ [a, b]`
with `ε t ≠ ε (t - 1)`. -/
def binaryVariation (ε : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ((Finset.Icc a b).filter (fun t => ε t ≠ ε (t - 1))).card

/-- Unit lower-triangular first-difference matrix `U₁ = I - S⁻¹` of size `L × L`. -/
def firstDiffMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i k =>
    if i = k then 1 else if k.1 + 1 = i.1 then -1 else 0

/-- **Theorem 53.4 (`direct_binary_variation_product_exclusion`):**
Using unit lower-triangular `U₁ = I - S⁻¹` (`(U₁ W)_0 = R_0`, `(U₁ W)_i = R_i - R_{i-1}`),
`‖(U₁ W)_0‖_2^2 ≤ L + 2` and `‖(U₁ W)_i‖_2^2 = binaryVariation ε i (i + L + 1)`.
Consequently, any positive `3/2`-orbit whose sliding-window binary variation product satisfies
`(L + 2) * ∏ i : Fin (L - 1), binaryVariation ε (i + 1) (i + L + 2) ≤ C * θ ^ L` (`θ < 16/9`)
for all `L ≥ L₀` yields `False`. -/
theorem direct_binary_variation_product_exclusion (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (C θ : ℝ) (hC : 0 ≤ C) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 16 / 9) (L₀ : ℕ)
    (hvar : ∀ L ≥ L₀,
      ((L + 2 : ℝ) *
        ∏ i : Fin (L - 1), (binaryVariation ε (i.1 + 1) (i.1 + L + 2) : ℝ)) ≤ C * θ ^ L) :
    False := by
  apply asymptotic_gram_det_infinite_orbit_exclusion y ε heps hrec hy0 C θ hC hθ_nn hθ_lt (max L₀ 1)
  intro L hL_ge W
  have hL_pos : 1 ≤ L := le_trans (le_max_right _ _) hL_ge
  have hL_L0 : L₀ ≤ L := le_trans (le_max_left _ _) hL_ge
  let WR : Matrix (Fin L) (Fin (L + 2)) ℝ := Matrix.of (fun i j => (ε (i.1 + j.1) : ℝ))
  have hmap : (W * Wᵀ).map (Int.cast : ℤ → ℝ) = WR * WRᵀ := by
    ext i k
    simp [W, WR, Matrix.mul_apply]
  rw [hmap]
  let U₁ : Matrix (Fin L) (Fin L) ℝ := firstDiffMatrix L
  have hdetU₁ : Matrix.det U₁ = 1 := by
    apply det_eq_one_of_unit_lowerTriangular
    · intro i k hik
      have hne : i ≠ k := ne_of_lt hik
      have hne2 : k.1 + 1 ≠ i.1 := by omega
      simp [U₁, firstDiffMatrix, hne, hne2]
    · intro i
      simp [U₁, firstDiffMatrix]
  have hrow0 : ∀ j : Fin (L + 2), (U₁ * WR) ⟨0, by omega⟩ j = (ε j.1 : ℝ) := by
    intro j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin L)]
    · simp [U₁, firstDiffMatrix, WR]
    · intro k _ hk0
      have hne : (⟨0, by omega⟩ : Fin L) ≠ k := hk0.symm
      simp [U₁, firstDiffMatrix, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hrow0_sq : ∑ j : Fin (L + 2), ((U₁ * WR) ⟨0, by omega⟩ j) ^ 2 ≤ (L + 2 : ℝ) := by
    calc ∑ j : Fin (L + 2), ((U₁ * WR) ⟨0, by omega⟩ j) ^ 2
        = ∑ j : Fin (L + 2), (ε j.1 : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl (fun j _ => by rw [hrow0 j])
      _ ≤ ∑ _j : Fin (L + 2), (1 : ℝ) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have h1 : (ε j.1 : ℝ) ≤ 1 := by exact_mod_cast heps j.1
          have h0 : (0 : ℝ) ≤ (ε j.1 : ℝ) := Nat.cast_nonneg _
          nlinarith
      _ = (L + 2 : ℝ) := by simp
  have hrow_succ : ∀ (i : Fin (L - 1)) (j : Fin (L + 2)),
      (U₁ * WR) ⟨i.1 + 1, by omega⟩ j = (ε (i.1 + 1 + j.1) : ℝ) - (ε (i.1 + j.1) : ℝ) := by
    intro i j
    simp only [Matrix.mul_apply]
    let r : Fin L := ⟨i.1 + 1, by omega⟩
    let r_prev : Fin L := ⟨i.1, by omega⟩
    have hr_ne : r ≠ r_prev := by
      intro h
      have := congrArg Fin.val h
      simp [r, r_prev] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr_ne.symm, Finset.mem_univ r_prev⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase r).erase r_prev, U₁ r k * WR k j = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hk1 : k ≠ r_prev := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hne1 : r ≠ k := hk2.symm
      have hne2 : k.1 + 1 ≠ r.1 := by
        intro heq
        apply hk1
        apply Fin.ext
        dsimp only [r, r_prev] at heq ⊢
        omega
      simp [U₁, firstDiffMatrix, hne1, hne2]
    rw [hrest, add_zero]
    have h1 : U₁ r r = 1 := by simp [U₁, firstDiffMatrix]
    have h2 : U₁ r r_prev = -1 := by
      simp [U₁, firstDiffMatrix, hr_ne, r, r_prev]
    rw [h1, h2]
    simp only [WR, Matrix.of_apply, r, r_prev]
    ring
  have hrow_succ_sq : ∀ i : Fin (L - 1),
      ∑ j : Fin (L + 2), ((U₁ * WR) ⟨i.1 + 1, by omega⟩ j) ^ 2 =
        (binaryVariation ε (i.1 + 1) (i.1 + L + 2) : ℝ) := by
    intro i
    have hterm : ∀ j : Fin (L + 2),
        ((U₁ * WR) ⟨i.1 + 1, by omega⟩ j) ^ 2 =
          if ε (i.1 + 1 + j.1) ≠ ε (i.1 + 1 + j.1 - 1) then (1 : ℝ) else 0 := by
      intro j
      rw [hrow_succ i j]
      have hsub : i.1 + 1 + j.1 - 1 = i.1 + j.1 := by omega
      rw [hsub]
      have h1 := heps (i.1 + 1 + j.1)
      have h2 := heps (i.1 + j.1)
      by_cases heq : ε (i.1 + 1 + j.1) = ε (i.1 + j.1)
      · simp [heq]
      · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
        have hcases : (ε (i.1 + 1 + j.1) = 1 ∧ ε (i.1 + j.1) = 0) ∨
            (ε (i.1 + 1 + j.1) = 0 ∧ ε (i.1 + j.1) = 1) := by omega
        rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    congr 1
    dsimp only [binaryVariation]
    refine Finset.card_bij (fun (j : Fin (L + 2)) _ => i.1 + 1 + j.1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hj⟩
    · intro j₁ _ j₂ _ heq
      apply Fin.ext
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht
      refine ⟨⟨t - (i.1 + 1), by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hadd : i.1 + 1 + (t - (i.1 + 1)) = t := by omega
      rw [hadd]
      exact ht.2
  have hprod_split :
      ∏ r : Fin L, (∑ j : Fin (L + 2), ((U₁ * WR) r j) ^ 2) =
        (∑ j : Fin (L + 2), ((U₁ * WR) ⟨0, by omega⟩ j) ^ 2) *
          ∏ i : Fin (L - 1), (∑ j : Fin (L + 2), ((U₁ * WR) ⟨i.1 + 1, by omega⟩ j) ^ 2) := by
    have hEq : L = (L - 1) + 1 := by omega
    let e : Fin ((L - 1) + 1) ≃ Fin L := Equiv.cast (congrArg Fin hEq.symm)
    rw [← Fintype.prod_equiv e (fun x => ∑ j : Fin (L + 2), ((U₁ * WR) (e x) j) ^ 2)
      (fun r => ∑ j : Fin (L + 2), ((U₁ * WR) r j) ^ 2) (fun _ => rfl)]
    rw [Fin.prod_univ_succ]
    congr 1
    · have h0 : e 0 = ⟨0, by omega⟩ := by
        apply Fin.ext
        simpa [e] using fin_val_equiv_cast hEq.symm 0
      rw [h0]
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      have hi : e i.succ = ⟨i.1 + 1, by omega⟩ := by
        apply Fin.ext
        simpa [e] using fin_val_equiv_cast hEq.symm i.succ
      rw [hi]
  have hprod_nn : 0 ≤ ∏ i : Fin (L - 1), (binaryVariation ε (i.1 + 1) (i.1 + L + 2) : ℝ) :=
    Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  calc Matrix.det (WR * WRᵀ)
      = Matrix.det ((U₁ * WR) * (U₁ * WR)ᵀ) := (gram_det_unit_triangular_eq U₁ hdetU₁ WR).symm
    _ ≤ ∏ r : Fin L, ∑ j : Fin (L + 2), ((U₁ * WR) r j) ^ 2 :=
        gram_det_le_prod_row_sq_norm (U₁ * WR)
    _ = (∑ j : Fin (L + 2), ((U₁ * WR) ⟨0, by omega⟩ j) ^ 2) *
          ∏ i : Fin (L - 1), (binaryVariation ε (i.1 + 1) (i.1 + L + 2) : ℝ) := by
        rw [hprod_split]
        congr 1
        refine Finset.prod_congr rfl (fun i _ => hrow_succ_sq i)
    _ ≤ (L + 2 : ℝ) * ∏ i : Fin (L - 1), (binaryVariation ε (i.1 + 1) (i.1 + L + 2) : ℝ) :=
        mul_le_mul_of_nonneg_right hrow0_sq hprod_nn
    _ ≤ C * θ ^ L := hvar L hL_L0

/-! ## Section 4: Single-Spike Unimodular Operator `U_K` on `{K, K+1}` Gap Words (Theorem 53.5) -/

/-- Unit lower-triangular integer matrix `U_K` representing
`(∑_{r=0}^{K-1} S^{-r})(I - S^{-(K+1)})` on rows `i ≥ 2K`, and the identity on rows `i < 2K`. -/
def singleSpikeMatrix (K L : ℕ) : Matrix (Fin L) (Fin L) ℤ :=
  Matrix.of fun i k =>
    if i.1 < 2 * K then
      if i = k then 1 else 0
    else if i.1 - (K - 1) ≤ k.1 ∧ k.1 ≤ i.1 then 1
    else if i.1 - 2 * K ≤ k.1 ∧ k.1 ≤ i.1 - (K + 1) then -1
    else 0

/-- **Lemma 53.5a (`singleSpikeMatrix_det_eq_one`):**
For every `K ≥ 1` and `L : ℕ`, `singleSpikeMatrix K L` is unit lower-triangular and hence
unimodular with `det (singleSpikeMatrix K L) = 1`. -/
theorem singleSpikeMatrix_det_eq_one (K L : ℕ) (hK : 1 ≤ K) :
    Matrix.det (singleSpikeMatrix K L) = 1 := by
  apply det_eq_one_of_unit_lowerTriangular
  · intro i k hik
    dsimp only [singleSpikeMatrix, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  · intro i
    dsimp only [singleSpikeMatrix, Matrix.of_apply]
    split_ifs <;> first | rfl | omega

/-- Computable count of gap transitions `T (m + 1) - T m ≠ T (m + 2) - T (m + 1)` whose pivot
`T (m + 1)` lies in the closed interval `[a, b]` (for strictly increasing `T`, `T (m + 1) = n`
automatically implies `m < n`). -/
def gapTransitionCount (T : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ((Finset.Icc a b).filter (fun n =>
    ∃ m < n, T (m + 1) = n ∧ T (m + 1) - T m ≠ T (m + 2) - T (m + 1))).card

/-- Helper: in any `{K, K+1}` gap word, every window `[a, a + K - 1]` of length `K` has sum
in `{0, 1}` (with no assumption on `T 0` or `a`). -/
private lemma gap_word_window_K_sum_01 (K : ℕ) (hK : 1 ≤ K) (T ε : ℕ → ℕ)
    (hTgap_lo : ∀ m, K ≤ T (m + 1) - T m)
    (hTmono : ∀ m, T m < T (m + 1))
    (heps_iff : ∀ n, ε n = 1 ↔ ∃ m, T m = n)
    (heps_le : ∀ n, ε n ≤ 1)
    (a : ℕ) :
    ∑ t ∈ Finset.Icc a (a + K - 1), ε t = 0 ∨ ∑ t ∈ Finset.Icc a (a + K - 1), ε t = 1 := by
  have hT_strict : StrictMono T := strictMono_nat_of_lt_succ hTmono
  have hdist : ∀ p q, p < q → K ≤ T q - T p := by
    intro p q hpq
    have h1 : T (p + 1) ≤ T q := hT_strict.monotone (by omega)
    have h2 := hTgap_lo p
    have h3 := hTmono p
    omega
  have hsum_le1 : ∑ t ∈ Finset.Icc a (a + K - 1), ε t ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hex1 : ∃ t₁ ∈ Finset.Icc a (a + K - 1), ε t₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ t ∈ Finset.Icc a (a + K - 1), ε t = 0 :=
        Finset.sum_eq_zero (fun t ht => hall t ht)
      omega
    obtain ⟨t₁, ht₁_mem, ht₁_ne⟩ := hex1
    have ht₁_eq1 : ε t₁ = 1 := by have := heps_le t₁; omega
    have hex2 : ∃ t₂ ∈ (Finset.Icc a (a + K - 1)).erase t₁, ε t₂ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hrest : ∑ t ∈ (Finset.Icc a (a + K - 1)).erase t₁, ε t = 0 :=
        Finset.sum_eq_zero (fun t ht => hall t ht)
      rw [← Finset.add_sum_erase _ _ ht₁_mem, hrest, add_zero, ht₁_eq1] at hgt
      omega
    obtain ⟨t₂, ht₂_erase, ht₂_ne⟩ := hex2
    have ht₂_ne_t₁ : t₂ ≠ t₁ := (Finset.mem_erase.mp ht₂_erase).1
    have ht₂_mem : t₂ ∈ Finset.Icc a (a + K - 1) := (Finset.mem_erase.mp ht₂_erase).2
    have ht₂_eq1 : ε t₂ = 1 := by have := heps_le t₂; omega
    obtain ⟨m₁, hm₁⟩ := (heps_iff t₁).mp ht₁_eq1
    obtain ⟨m₂, hm₂⟩ := (heps_iff t₂).mp ht₂_eq1
    simp only [Finset.mem_Icc] at ht₁_mem ht₂_mem
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt'
    · have := hdist m₁ m₂ hlt; omega
    · subst heq; exact ht₂_ne_t₁ (hm₂.symm.trans hm₁)
    · have := hdist m₂ m₁ hgt'; omega
  omega

/-- Helper: in any `{K, K+1}` gap word, a window `[a, a + K - 1]` of length `K` with `T 0 ≤ a`
has sum `0` or `1`, and has sum `0` iff there is a `1` at `a + K` preceded by a `K + 1` gap
(i.e. `∃ m, T (m + 1) = a + K ∧ T (m + 1) - T m = K + 1`). Works for arbitrary `T 0 : ℕ`. -/
private lemma gap_word_window_K_sum (K : ℕ) (hK : 1 ≤ K) (T ε : ℕ → ℕ)
    (hTgap_lo : ∀ m, K ≤ T (m + 1) - T m)
    (hTgap_hi : ∀ m, T (m + 1) - T m ≤ K + 1)
    (hTmono : ∀ m, T m < T (m + 1))
    (heps_iff : ∀ n, ε n = 1 ↔ ∃ m, T m = n)
    (heps_le : ∀ n, ε n ≤ 1)
    (a : ℕ) (ha : T 0 ≤ a) :
    (∑ t ∈ Finset.Icc a (a + K - 1), ε t = 0 ∨ ∑ t ∈ Finset.Icc a (a + K - 1), ε t = 1) ∧
    (∑ t ∈ Finset.Icc a (a + K - 1), ε t = 0 ↔
      ∃ m, T (m + 1) = a + K ∧ T (m + 1) - T m = K + 1) := by
  have hT_strict : StrictMono T := strictMono_nat_of_lt_succ hTmono
  have hT_ge : ∀ m, m ≤ T m := by
    intro m
    induction m with
    | zero => omega
    | succ k ih => have := hTmono k; omega
  refine ⟨gap_word_window_K_sum_01 K hK T ε hTgap_lo hTmono heps_iff heps_le a, ?_⟩
  constructor
  · intro hsum0
    have hall0 : ∀ t ∈ Finset.Icc a (a + K - 1), ε t = 0 :=
      (Finset.sum_eq_zero_iff).mp hsum0
    have hex : ∃ k, a + K - 1 < T k :=
      ⟨a + K, lt_of_lt_of_le (by omega) (hT_ge (a + K))⟩
    let k₀ := Nat.find hex
    have hk₀_gt : a + K - 1 < T k₀ := Nat.find_spec hex
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have h0' : k₀ = 0 := by omega
      rw [h0'] at hk₀_gt
      omega
    let m := k₀ - 1
    have hm_succ : m + 1 = k₀ := by omega
    have hTm_le : T m ≤ a + K - 1 := by
      by_contra hgt
      have := Nat.find_min hex (show m < k₀ by omega)
      omega
    have hTm_lt_a : T m < a := by
      by_contra hge
      have hmem : T m ∈ Finset.Icc a (a + K - 1) := Finset.mem_Icc.mpr ⟨by omega, hTm_le⟩
      have h1 : ε (T m) = 1 := (heps_iff (T m)).mpr ⟨m, rfl⟩
      have h0 : ε (T m) = 0 := hall0 (T m) hmem
      omega
    have hgap_hi := hTgap_hi m
    have hgap_lo := hTgap_lo m
    have hmono := hTmono m
    rw [hm_succ] at hgap_hi hgap_lo hmono
    refine ⟨m, ?_, ?_⟩
    · rw [hm_succ]; omega
    · rw [hm_succ]; omega
  · rintro ⟨m, hm_eq, hm_gap⟩
    refine Finset.sum_eq_zero (fun t ht => ?_)
    simp only [Finset.mem_Icc] at ht
    by_contra hne
    have ht1 : ε t = 1 := by have := heps_le t; omega
    obtain ⟨k, hk⟩ := (heps_iff t).mp ht1
    have hTm : T m = a - 1 := by have := hTmono m; omega
    have ha_pos : 1 ≤ a := by have := hTmono m; omega
    rcases lt_or_ge k (m + 1) with hlt | hge
    · have hle : T k ≤ T m := hT_strict.monotone (by omega)
      omega
    · have hge' : T (m + 1) ≤ T k := hT_strict.monotone hge
      omega

/-- Helper: exact entry formula for `((singleSpikeMatrix K L) * W_{L, L+2}) i j` when `2 * K ≤ i.1`. -/
private lemma singleSpike_mul_entry (K L : ℕ) (hK : 1 ≤ K) (ε : ℕ → ℕ)
    (i : Fin L) (hi : 2 * K ≤ i.1) (j : Fin (L + 2)) :
    let UK : Matrix (Fin L) (Fin L) ℝ := (singleSpikeMatrix K L).map (Int.cast : ℤ → ℝ)
    let WR : Matrix (Fin L) (Fin (L + 2)) ℝ := Matrix.of (fun r c => (ε (r.1 + c.1) : ℝ))
    (UK * WR) i j =
      ((∑ t ∈ Finset.Icc (i.1 - 2 * K + j.1 + K + 1) (i.1 - 2 * K + j.1 + 2 * K), ε t : ℕ) : ℝ) -
      ((∑ t ∈ Finset.Icc (i.1 - 2 * K + j.1) (i.1 - 2 * K + j.1 + K - 1), ε t : ℕ) : ℝ) := by
  intro UK WR
  simp only [Matrix.mul_apply, UK, Matrix.map_apply, WR, Matrix.of_apply]
  let A1 : Finset (Fin L) := Finset.univ.filter (fun k => i.1 - (K - 1) ≤ k.1 ∧ k.1 ≤ i.1)
  let A2 : Finset (Fin L) := Finset.univ.filter (fun k => i.1 - 2 * K ≤ k.1 ∧ k.1 ≤ i.1 - (K + 1))
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    omega
  have hsum_split :
      ∑ k : Fin L, ((singleSpikeMatrix K L i k : ℤ) : ℝ) * (ε (k.1 + j.1) : ℝ) =
        (∑ k ∈ A1, (ε (k.1 + j.1) : ℝ)) - (∑ k ∈ A2, (ε (k.1 + j.1) : ℝ)) := by
    have hsub : A1 ∪ A2 ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl (fun k hk => ?_)
        simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hent : singleSpikeMatrix K L i k = 1 := by
          dsimp only [singleSpikeMatrix, Matrix.of_apply]
          split_ifs <;> first | rfl | omega
        rw [hent]; simp
      · refine Finset.sum_congr rfl (fun k hk => ?_)
        simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hent : singleSpikeMatrix K L i k = -1 := by
          dsimp only [singleSpikeMatrix, Matrix.of_apply]
          split_ifs <;> first | rfl | omega
        rw [hent]; simp
    · intro k _ hknot
      simp only [Finset.mem_union, A1, A2, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hknot
      have hent : singleSpikeMatrix K L i k = 0 := by
        dsimp only [singleSpikeMatrix, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      rw [hent]; simp
  rw [hsum_split]
  congr 1
  · rw [Nat.cast_sum]
    refine Finset.sum_bij (fun (k : Fin L) _ => k.1 + j.1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ heq
      apply Fin.ext; omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      refine ⟨⟨t - j.1, by omega⟩, ?_, by dsimp; omega⟩
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro k _; rfl
  · rw [Nat.cast_sum]
    refine Finset.sum_bij (fun (k : Fin L) _ => k.1 + j.1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ heq
      apply Fin.ext; omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      refine ⟨⟨t - j.1, by omega⟩, ?_, by dsimp; omega⟩
      simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro k _; rfl

/-- **Lemma 53.5b' (`gap_word_single_spike_entry`):**
Pointwise single-spike characterization for any `{K, K+1}` gap word (`K ≥ 1`, arbitrary `T 0 : ℕ`)
and any row `i : Fin L` with `2 * K + T 0 ≤ i.1`: every entry `((U_K * W_{L, L+2}) i j)` lies in
`{-1, 0, 1}`, and is nonzero iff `i.1 - K + j.1` is a gap-transition pivot `T (m + 1)` with
`T (m + 1) - T m ≠ T (m + 2) - T (m + 1)`. -/
theorem gap_word_single_spike_entry (K L : ℕ) (hK : 1 ≤ K) (T ε : ℕ → ℕ)
    (hTgap_lo : ∀ m, K ≤ T (m + 1) - T m)
    (hTgap_hi : ∀ m, T (m + 1) - T m ≤ K + 1)
    (hTmono : ∀ m, T m < T (m + 1))
    (heps_iff : ∀ n, ε n = 1 ↔ ∃ m, T m = n)
    (heps_le : ∀ n, ε n ≤ 1)
    (i : Fin L) (hi : 2 * K + T 0 ≤ i.1) (j : Fin (L + 2)) :
    let UK : Matrix (Fin L) (Fin L) ℝ := (singleSpikeMatrix K L).map (Int.cast : ℤ → ℝ)
    let WR : Matrix (Fin L) (Fin (L + 2)) ℝ := Matrix.of (fun r c => (ε (r.1 + c.1) : ℝ))
    ((UK * WR) i j = -1 ∨ (UK * WR) i j = 0 ∨ (UK * WR) i j = 1) ∧
    ((UK * WR) i j ≠ 0 ↔
      ∃ m, T (m + 1) = i.1 - K + j.1 ∧ T (m + 1) - T m ≠ T (m + 2) - T (m + 1)) := by
  intro UK WR
  have hT_strict : StrictMono T := strictMono_nat_of_lt_succ hTmono
  set a := i.1 - 2 * K + j.1
  have ha_ge : T 0 ≤ a := by omega
  have haK : a + K = i.1 - K + j.1 := by omega
  have hidx2 : a + K + 1 + K - 1 = a + 2 * K := by omega
  obtain ⟨hS1_01, hS1_iff⟩ :=
    gap_word_window_K_sum K hK T ε hTgap_lo hTgap_hi hTmono heps_iff heps_le a ha_ge
  obtain ⟨hS2_01, hS2_iff⟩ :=
    gap_word_window_K_sum K hK T ε hTgap_lo hTgap_hi hTmono heps_iff heps_le (a + K + 1) (by omega)
  rw [hidx2] at hS2_01 hS2_iff
  set S1 := ∑ t ∈ Finset.Icc a (a + K - 1), ε t
  set S2 := ∑ t ∈ Finset.Icc (a + K + 1) (a + 2 * K), ε t
  have hent := singleSpike_mul_entry K L hK ε i (by omega) j
  dsimp only at hent
  change (UK * WR) i j = (S2 : ℝ) - (S1 : ℝ) at hent
  rw [hent]
  have hne_iff : S2 ≠ S1 ↔
      ∃ m, T (m + 1) = i.1 - K + j.1 ∧ T (m + 1) - T m ≠ T (m + 2) - T (m + 1) := by
    constructor
    · intro hne
      rcases hS1_01 with h10 | h11 <;> rcases hS2_01 with h20 | h21
      · omega
      · obtain ⟨m, hm_eq, hm_gap⟩ := hS1_iff.mp h10
        refine ⟨m, by omega, ?_⟩
        intro hsame
        have hTm2 : T (m + 1 + 1) = a + K + 1 + K := by
          have := hTmono (m + 1)
          rw [show m + 1 + 1 = m + 2 by omega]
          omega
        have hS2_0 : S2 = 0 := hS2_iff.mpr ⟨m + 1, hTm2, by
          rw [show m + 1 + 1 = m + 2 by omega]; omega⟩
        omega
      · obtain ⟨m', hm'_eq, hm'_gap⟩ := hS2_iff.mp h20
        have hm'_pos : 0 < m' := by
          by_contra h0
          have hm'0 : m' = 0 := by omega
          have hT1 : T (0 + 1) = a + K + 1 + K := by simpa [hm'0] using hm'_eq
          have hgap1 := hTgap_hi 0
          omega
        let m := m' - 1
        have hm_succ : m + 1 = m' := by omega
        have hTm1_eq : T (m + 1) = a + K := by
          have := hTmono m'
          rw [hm_succ]
          omega
        refine ⟨m, by omega, ?_⟩
        intro hsame
        have hgap_m2 : T (m + 2) - T (m + 1) = K + 1 := by
          rw [← hm_succ, show m + 1 + 1 = m + 2 by omega] at hm'_gap
          exact hm'_gap
        have hS1_0 : S1 = 0 := hS1_iff.mpr ⟨m, hTm1_eq, by omega⟩
        omega
      · omega
    · rintro ⟨m, hm_eq, hm_ne⟩
      have hg1_lo := hTgap_lo m
      have hg1_hi := hTgap_hi m
      have hg2_lo : K ≤ T (m + 2) - T (m + 1) := by
        simpa [show m + 1 + 1 = m + 2 by omega] using hTgap_lo (m + 1)
      have hg2_hi : T (m + 2) - T (m + 1) ≤ K + 1 := by
        simpa [show m + 1 + 1 = m + 2 by omega] using hTgap_hi (m + 1)
      have hcases : (T (m + 1) - T m = K + 1 ∧ T (m + 2) - T (m + 1) = K) ∨
          (T (m + 1) - T m = K ∧ T (m + 2) - T (m + 1) = K + 1) := by omega
      rcases hcases with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
      · have hS1_0 : S1 = 0 := hS1_iff.mpr ⟨m, by omega, hg1⟩
        intro hS2_eq
        have hS2_0 : S2 = 0 := by omega
        obtain ⟨m', hm'_eq, hm'_gap⟩ := hS2_iff.mp hS2_0
        have hTm' : T m' = a + K := by have := hTmono m'; omega
        have hm'_eq_m1 : m' = m + 1 := hT_strict.injective (by omega)
        rw [hm'_eq_m1, show m + 1 + 1 = m + 2 by omega] at hm'_gap
        omega
      · have hTm2 : T (m + 1 + 1) = a + K + 1 + K := by
          have := hTmono (m + 1)
          rw [show m + 1 + 1 = m + 2 by omega]
          omega
        have hS2_0 : S2 = 0 := hS2_iff.mpr ⟨m + 1, hTm2, by
          rw [show m + 1 + 1 = m + 2 by omega]; exact hg2⟩
        intro hS1_eq
        have hS1_0 : S1 = 0 := by omega
        obtain ⟨m', hm'_eq, hm'_gap⟩ := hS1_iff.mp hS1_0
        have hm'_eq_m : m' = m := by
          have h1 : m' + 1 = m + 1 := hT_strict.injective (by omega)
          omega
        rw [hm'_eq_m] at hm'_gap
        omega
  constructor
  · rcases hS1_01 with h10 | h11 <;> rcases hS2_01 with h20 | h21
    · right; left; simp [h10, h20]
    · right; right; simp [h10, h21]
    · left; simp [h11, h20]
    · right; left; simp [h11, h21]
  · rw [← hne_iff]
    constructor
    · intro hne heq
      apply hne
      rw [heq, sub_self]
    · intro hne heq
      apply hne
      exact Nat.cast_injective (sub_eq_zero.mp heq)

/-- **Lemma 53.5b (`gap_word_single_spike_row_sq_norm`):**
For any `{K, K+1}` gap word (`K ≥ 1`, arbitrary `T 0 : ℕ`) and any row `i : Fin L` with
`2 * K + T 0 ≤ i.1`, the real row squared `ℓ₂`-norm of `(singleSpikeMatrix K L) * W_{L, L+2}`
equals `gapTransitionCount T (i.1 - K) (i.1 - K + L + 1)`. -/
theorem gap_word_single_spike_row_sq_norm (K L : ℕ) (hK : 1 ≤ K) (T ε : ℕ → ℕ)
    (hTgap_lo : ∀ m, K ≤ T (m + 1) - T m)
    (hTgap_hi : ∀ m, T (m + 1) - T m ≤ K + 1)
    (hTmono : ∀ m, T m < T (m + 1))
    (heps_iff : ∀ n, ε n = 1 ↔ ∃ m, T m = n)
    (heps_le : ∀ n, ε n ≤ 1)
    (i : Fin L) (hi : 2 * K + T 0 ≤ i.1) :
    let UK : Matrix (Fin L) (Fin L) ℝ := (singleSpikeMatrix K L).map (Int.cast : ℤ → ℝ)
    let WR : Matrix (Fin L) (Fin (L + 2)) ℝ := Matrix.of (fun r c => (ε (r.1 + c.1) : ℝ))
    ∑ j : Fin (L + 2), ((UK * WR) i j) ^ 2 =
      (gapTransitionCount T (i.1 - K) (i.1 - K + L + 1) : ℝ) := by
  intro UK WR
  have hT_ge : ∀ m, m ≤ T m := by
    intro m
    induction m with
    | zero => omega
    | succ k ih => have := hTmono k; omega
  have hsq_term : ∀ j : Fin (L + 2),
      ((UK * WR) i j) ^ 2 =
        if ∃ m < i.1 - K + j.1,
            T (m + 1) = i.1 - K + j.1 ∧ T (m + 1) - T m ≠ T (m + 2) - T (m + 1)
        then (1 : ℝ) else 0 := by
    intro j
    obtain ⟨hval, hne_iff⟩ :=
      gap_word_single_spike_entry K L hK T ε hTgap_lo hTgap_hi hTmono heps_iff heps_le i hi j
    have hbdd_iff :
        (∃ m < i.1 - K + j.1,
            T (m + 1) = i.1 - K + j.1 ∧ T (m + 1) - T m ≠ T (m + 2) - T (m + 1)) ↔
        (∃ m, T (m + 1) = i.1 - K + j.1 ∧ T (m + 1) - T m ≠ T (m + 2) - T (m + 1)) := by
      constructor
      · rintro ⟨m, _, h1, h2⟩; exact ⟨m, h1, h2⟩
      · rintro ⟨m, h1, h2⟩
        have hm := hT_ge (m + 1)
        exact ⟨m, by omega, h1, h2⟩
    by_cases hcond : ∃ m < i.1 - K + j.1,
        T (m + 1) = i.1 - K + j.1 ∧ T (m + 1) - T m ≠ T (m + 2) - T (m + 1)
    · simp only [hcond, ↓reduceIte]
      have hne : (UK * WR) i j ≠ 0 := hne_iff.mpr (hbdd_iff.mp hcond)
      rcases hval with h | h | h
      · rw [h]; norm_num
      · exact absurd h hne
      · rw [h]; norm_num
    · simp only [hcond, ↓reduceIte]
      have h0 : (UK * WR) i j = 0 := by
        by_contra hne
        exact hcond (hbdd_iff.mpr (hne_iff.mp hne))
      rw [h0]; norm_num
  simp_rw [hsq_term]
  rw [Finset.sum_boole]
  congr 1
  dsimp only [gapTransitionCount]
  refine Finset.card_bij (fun (j : Fin (L + 2)) _ => i.1 - K + j.1) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hj⟩
  · intro j₁ _ j₂ _ heq
    apply Fin.ext; omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    refine ⟨⟨n - (i.1 - K), by omega⟩, ?_, by dsimp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hadd : i.1 - K + (n - (i.1 - K)) = n := by omega
    rw [hadd]
    exact hn.2

/-- **Theorem 53.5 (`gap_word_single_spike_unimodular_exclusion`):**
Any `{K, K+1}` gap word (`K ≥ 1`) whose single-spike transformed row-norm product satisfies
`∏ i : Fin L, ‖(U_K W_{L, L+2})_i‖_2^2 ≤ C * θ ^ L` (`θ < 16/9`) for all `L ≥ L₀`
admits NO positive `3/2`-orbit (`False`). -/
theorem gap_word_single_spike_unimodular_exclusion (K : ℕ) (hK : 1 ≤ K) (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (C θ : ℝ) (hC : 0 ≤ C) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 16 / 9) (L₀ : ℕ)
    (hprod : ∀ L ≥ L₀,
      let UK : Matrix (Fin L) (Fin L) ℝ := (singleSpikeMatrix K L).map (Int.cast : ℤ → ℝ)
      let WR : Matrix (Fin L) (Fin (L + 2)) ℝ := Matrix.of (fun r c => (ε (r.1 + c.1) : ℝ))
      (∏ i : Fin L, ∑ j : Fin (L + 2), ((UK * WR) i j) ^ 2) ≤ C * θ ^ L) :
    False := by
  apply asymptotic_gram_det_infinite_orbit_exclusion y ε heps hrec hy0 C θ hC hθ_nn hθ_lt L₀
  intro L hL_ge W
  let UK : Matrix (Fin L) (Fin L) ℝ := (singleSpikeMatrix K L).map (Int.cast : ℤ → ℝ)
  let WR : Matrix (Fin L) (Fin (L + 2)) ℝ := Matrix.of (fun r c => (ε (r.1 + c.1) : ℝ))
  have hmap : (W * Wᵀ).map (Int.cast : ℤ → ℝ) = WR * WRᵀ := by
    ext i k
    simp [W, WR, Matrix.mul_apply]
  rw [hmap]
  have hdetUK : Matrix.det UK = 1 := by
    dsimp only [UK]
    rw [det_map_intCast, singleSpikeMatrix_det_eq_one K L hK]
    norm_num
  calc Matrix.det (WR * WRᵀ)
      = Matrix.det ((UK * WR) * (UK * WR)ᵀ) := (gram_det_unit_triangular_eq UK hdetUK WR).symm
    _ ≤ ∏ i : Fin L, ∑ j : Fin (L + 2), ((UK * WR) i j) ^ 2 :=
        gram_det_le_prod_row_sq_norm (UK * WR)
    _ ≤ C * θ ^ L := hprod L hL_ge

/-- **Corollary 53.5c (`gap_word_single_spike_transition_exclusion`):**
Explicit gap-transition formulation of Theorem 53.5 for ANY `{K, K+1}` gap word (`K ≥ 1`,
arbitrary `T 0 : ℕ`, covering both odd-seed and even-seed `3/2`-orbits): if the sliding-window
gap-transition product satisfies
`(L + 2) ^ (2 * K + T 0) * ∏ i : Fin (L - (2 * K + T 0)), gapTransitionCount T (i + K + T 0) (i + K + T 0 + L + 1) ≤ C * θ ^ L`
(`θ < 16/9`) for all `L ≥ L₀`, then no positive `3/2`-orbit exists (`False`). -/
theorem gap_word_single_spike_transition_exclusion (K : ℕ) (hK : 1 ≤ K) (T y ε : ℕ → ℕ)
    (hTgap_lo : ∀ m, K ≤ T (m + 1) - T m)
    (hTgap_hi : ∀ m, T (m + 1) - T m ≤ K + 1)
    (hTmono : ∀ m, T m < T (m + 1))
    (heps_iff : ∀ n, ε n = 1 ↔ ∃ m, T m = n)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (C θ : ℝ) (hC : 0 ≤ C) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 16 / 9) (L₀ : ℕ)
    (htrans : ∀ L ≥ L₀,
      ((L + 2 : ℝ) ^ (2 * K + T 0) *
        ∏ i : Fin (L - (2 * K + T 0)),
          (gapTransitionCount T (i.1 + K + T 0) (i.1 + K + T 0 + L + 1) : ℝ)) ≤
          C * θ ^ L) :
    False := by
  apply gap_word_single_spike_unimodular_exclusion K hK y ε heps hrec hy0 C θ hC hθ_nn hθ_lt
    (max L₀ (2 * K + T 0))
  intro L hL_ge UK WR
  have hL_L0 : L₀ ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_2KT : 2 * K + T 0 ≤ L := le_trans (le_max_right _ _) hL_ge
  have hlow_row : ∀ (i : Fin L),
      ∑ j : Fin (L + 2), ((UK * WR) i j) ^ 2 ≤ (L + 2 : ℝ) := by
    intro i
    by_cases hi : i.1 < 2 * K
    · have hentry : ∀ j : Fin (L + 2), (UK * WR) i j = (ε (i.1 + j.1) : ℝ) := by
        intro j
        simp only [Matrix.mul_apply, UK, Matrix.map_apply, WR, Matrix.of_apply]
        rw [Finset.sum_eq_single i]
        · simp [singleSpikeMatrix, hi]
        · intro k _ hki
          simp [singleSpikeMatrix, hi, hki.symm]
        · intro hnot
          exact absurd (Finset.mem_univ i) hnot
      calc ∑ j : Fin (L + 2), ((UK * WR) i j) ^ 2
          = ∑ j : Fin (L + 2), (ε (i.1 + j.1) : ℝ) ^ 2 :=
            Finset.sum_congr rfl (fun j _ => by rw [hentry j])
        _ ≤ ∑ _j : Fin (L + 2), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            have h1 : (ε (i.1 + j.1) : ℝ) ≤ 1 := by exact_mod_cast heps (i.1 + j.1)
            have h0 : (0 : ℝ) ≤ (ε (i.1 + j.1) : ℝ) := Nat.cast_nonneg _
            nlinarith
        _ = (L + 2 : ℝ) := by simp
    · calc ∑ j : Fin (L + 2), ((UK * WR) i j) ^ 2
          ≤ ∑ _j : Fin (L + 2), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            have hent := singleSpike_mul_entry K L hK ε i (by omega) j
            dsimp only at hent
            set a := i.1 - 2 * K + j.1
            have hidx2 : a + K + 1 + K - 1 = a + 2 * K := by omega
            have hS1 := gap_word_window_K_sum_01 K hK T ε hTgap_lo hTmono heps_iff heps a
            have hS2 := gap_word_window_K_sum_01 K hK T ε hTgap_lo hTmono heps_iff heps (a + K + 1)
            rw [hidx2] at hS2
            rw [hent]
            rcases hS1 with h1 | h1 <;> rcases hS2 with h2 | h2 <;> simp [a, h1, h2]
        _ = (L + 2 : ℝ) := by simp
  have hEq : (2 * K + T 0) + (L - (2 * K + T 0)) = L := by omega
  let e : Fin (2 * K + T 0) ⊕ Fin (L - (2 * K + T 0)) ≃ Fin L :=
    finSumFinEquiv.trans (Equiv.cast (congrArg Fin hEq))
  have hprod_split :
      ∏ i : Fin L, (∑ j : Fin (L + 2), ((UK * WR) i j) ^ 2) =
        (∏ i : Fin (2 * K + T 0), ∑ j : Fin (L + 2), ((UK * WR) (e (Sum.inl i)) j) ^ 2) *
        (∏ i : Fin (L - (2 * K + T 0)), ∑ j : Fin (L + 2), ((UK * WR) (e (Sum.inr i)) j) ^ 2) := by
    rw [← Fintype.prod_equiv e (fun x => ∑ j : Fin (L + 2), ((UK * WR) (e x) j) ^ 2)
      (fun i => ∑ j : Fin (L + 2), ((UK * WR) i j) ^ 2) (fun _ => rfl)]
    exact Fintype.prod_sum_type _
  have hleft_le :
      (∏ i : Fin (2 * K + T 0), ∑ j : Fin (L + 2), ((UK * WR) (e (Sum.inl i)) j) ^ 2) ≤
        (L + 2 : ℝ) ^ (2 * K + T 0) := by
    calc ∏ i : Fin (2 * K + T 0), ∑ j : Fin (L + 2), ((UK * WR) (e (Sum.inl i)) j) ^ 2
        ≤ ∏ _i : Fin (2 * K + T 0), (L + 2 : ℝ) := by
          refine prod_le_prod_of_nonneg Finset.univ _ _
            (fun i _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_
          intro i _
          exact hlow_row (e (Sum.inl i))
      _ = (L + 2 : ℝ) ^ (2 * K + T 0) := by simp
  have hright_eq :
      (∏ i : Fin (L - (2 * K + T 0)), ∑ j : Fin (L + 2), ((UK * WR) (e (Sum.inr i)) j) ^ 2) =
        ∏ i : Fin (L - (2 * K + T 0)),
          (gapTransitionCount T (i.1 + K + T 0) (i.1 + K + T 0 + L + 1) : ℝ) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have hval : (e (Sum.inr i)).1 = (2 * K + T 0) + i.1 := by
      simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, fin_val_equiv_cast hEq,
        Fin.val_natAdd]
    have hrow := gap_word_single_spike_row_sq_norm K L hK T ε hTgap_lo hTgap_hi hTmono
      heps_iff heps (e (Sum.inr i)) (by omega)
    dsimp only at hrow
    rw [hrow, hval]
    have hsub1 : (2 * K + T 0) + i.1 - K = i.1 + K + T 0 := by omega
    rw [hsub1]
  have hright_nn :
      0 ≤ ∏ i : Fin (L - (2 * K + T 0)),
        (gapTransitionCount T (i.1 + K + T 0) (i.1 + K + T 0 + L + 1) : ℝ) :=
    Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  calc ∏ i : Fin L, ∑ j : Fin (L + 2), ((UK * WR) i j) ^ 2
      = (∏ i : Fin (2 * K + T 0), ∑ j : Fin (L + 2), ((UK * WR) (e (Sum.inl i)) j) ^ 2) *
          ∏ i : Fin (L - (2 * K + T 0)),
            (gapTransitionCount T (i.1 + K + T 0) (i.1 + K + T 0 + L + 1) : ℝ) := by
        rw [hprod_split, hright_eq]
    _ ≤ (L + 2 : ℝ) ^ (2 * K + T 0) *
          ∏ i : Fin (L - (2 * K + T 0)),
            (gapTransitionCount T (i.1 + K + T 0) (i.1 + K + T 0 + L + 1) : ℝ) :=
        mul_le_mul_of_nonneg_right hleft_le hright_nn
    _ ≤ C * θ ^ L := htrans L hL_L0

#print axioms gram_det_le_prod_row_sq_norm
#print axioms gram_det_unit_triangular_eq
#print axioms gram_det_orth_proj_bound
#print axioms gram_det_optimal_aspect_ratio_monotone
#print axioms hankel_gram_det_optimal_aspect_ratio_monotone
#print axioms asymptotic_gram_det_infinite_orbit_exclusion
#print axioms direct_binary_variation_product_exclusion
#print axioms singleSpikeMatrix_det_eq_one
#print axioms gap_word_single_spike_entry
#print axioms gap_word_single_spike_row_sq_norm
#print axioms gap_word_single_spike_unimodular_exclusion
#print axioms gap_word_single_spike_transition_exclusion

end RowDifferencedCovolumeExclusionTheorems
