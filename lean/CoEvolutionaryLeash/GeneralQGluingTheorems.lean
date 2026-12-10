import Mathlib

/-!
# GA-1 General `q`-Band First-Difference Lift, 3-Window Mayer–Vietoris Gluing & Conditional Leash (Module #47)

Kernel-verified Lean 4 formalization of the Round 5 general-`q` theorem suite for Benchmark B
(`2 y_{t+1} = 3 y_t + ε_t`):

1. **Target 1 (`nonsingular_hankel_imp_qband_sim_indep`):**
   Sharp general-`q` first-difference lift: for `2 ≤ q`, `1 ≤ d < q`, `min d (q - d) + 1 ≤ K`,
   `a = q * K + d`, `hqb : IsQBandGapWord K d q ε`, `(hankelMat ε d_H).det ≠ 0`, and
   `(P + s) * a < d_H ≤ (Q - 1) * a`, any simultaneous relation
   `γ r + ∑ p : Fin P, lam p * (ε ((blk + p + s) * a + r) : ℚ) = 0` across all free offsets
   `r ∈ qBandFreeOffsets K d q` and all `blk : Fin Q` forces `(∀ r, γ r = 0) ∧ (∀ p, lam p = 0)`.

2. **Target 2 (`q_band_codim_le_one`):**
   Complete 3-window `{0, D + 1, D + 2}` linear-algebraic Mayer–Vietoris gluing theorem over `ℚ`:
   for `2 ≤ q`, `1 ≤ d < q`, `D = min d (q - d)`, `2 * D + 2 ≤ K`, `a = q * K + d`,
   `IsQBandGapWord K d q ε`, and `(ND_q)` at shifts `0` and `1`, any `w : Fin (Q * a) → ℚ`
   orthogonal to `V_β` for all `β ∈ {0, D + 1, D + 2}` lies in `rowspace(W_{Pa, Qa}) + ℚ · 1_{Qa}`.

3. **Target 3 (`conditional_q_band_sliding_window_leash`):**
   Conditional general-`q` sliding-window leash combining `q_band_codim_le_one`,
   `ones_not_in_rowspace_of_ND_q`, `unconditional_ones_perp_V_beta_rat` (explicitly requiring the
   `{K, K+1}` gap-word hypothesis alongside `IsQBandGapWord`, since `IsQBandGapWord` alone allows
   gap `K + 2` when `D ≥ 2`), and `codim_one_rowspace_impossible_at_nonsingular_minor`.
-/

namespace GeneralQGluingTheorems

private lemma ite_pos' {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ↓reduceIte]

private lemma ite_neg' {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp only [h, ↓reduceIte]

/-! ## Core Definitions -/

/-- The `d × d` rational Hankel matrix `W_{d, d}[i, j] = ε (i + j)`. -/
def hankelMat (ε : ℕ → ℕ) (d : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of (fun i j => (ε (i.val + j.val) : ℚ))

/-- Lower endpoint of the `j`-th band (`0 ≤ j < q`) in a `q`-band gap word with `a = q * K + d`. -/
def qBandLo (K d q j : ℕ) : ℕ := j * K + (j + d - q)

/-- Upper endpoint of the `j`-th band (`0 ≤ j < q`) in a `q`-band gap word with `a = q * K + d`. -/
def qBandHi (K d _q j : ℕ) : ℕ := j * K + min j d

/-- The set of free indicator offsets `r ∈ (qBandLo K d q j, qBandHi K d q j]` across
all `1 ≤ j < q`. -/
def qBandFreeOffsets (K d q : ℕ) : Finset ℕ :=
  (Finset.Ico 1 q).biUnion (fun j => Finset.Ioc (qBandLo K d q j) (qBandHi K d q j))

/-- A `q`-band gap word `ε : ℕ → ℕ` with block length `a = q * K + d` (`q ≥ 2`, `1 ≤ d < q`):
in every block `m`, `ε(m * a) = 1`, each band `j ∈ {1, ..., q - 1}` contains exactly one `1` in
`[qBandLo K d q j, qBandHi K d q j]`, and `ε` is `0` at all other offsets `< a`. -/
def IsQBandGapWord (K d q : ℕ) (ε : ℕ → ℕ) : Prop :=
  (∀ n, ε n ≤ 1) ∧
  (∀ m, ε (m * (q * K + d)) = 1) ∧
  (∀ m j, 1 ≤ j → j < q →
    ∑ r ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j), ε (m * (q * K + d) + r) = 1) ∧
  (∀ m r, r < q * K + d → r ≠ 0 →
    (∀ j, 1 ≤ j → j < q → ¬ (qBandLo K d q j ≤ r ∧ r ≤ qBandHi K d q j)) →
    ε (m * (q * K + d) + r) = 0)

/-- The `(P * |F| + 1) × Q` augmented `q`-band Hankel matrix over `ℚ`. -/
def augmentedQBandHankel (K d q P Q shift : ℕ) (ε : ℕ → ℕ) :
    Matrix (Option (Fin P × {r // r ∈ qBandFreeOffsets K d q})) (Fin Q) ℚ :=
  Matrix.of (fun row blk =>
    match row with
    | none => 1
    | some (p, r) => (ε ((blk.val + p.val + shift) * (q * K + d) + r.val) : ℚ))

/-- Membership in the `q`-band support `S = {0} ∪ ⋃_{1 ≤ j < q} [lo_j, hi_j]`. -/
def inQBandSupport (K d q r : ℕ) : Prop :=
  r = 0 ∨ ∃ j, 1 ≤ j ∧ j < q ∧ qBandLo K d q j ≤ r ∧ r ≤ qBandHi K d q j

/-- Evaluation of a block-indexed row-combination `c : Fin P → Fin (q * K + d) → ℚ` on `ε`
at block `blk` and offset `α`. -/
def evalQBandC (K d q P : ℕ) (ε : ℕ → ℕ) (c : Fin P → Fin (q * K + d) → ℚ)
    (blk α : ℕ) : ℚ :=
  ∑ p : Fin P, ∑ δ : Fin (q * K + d),
    c p δ * (ε ((blk + p.val) * (q * K + d) + α + δ.val) : ℚ)

/-! ## Shared Linear-Algebraic & `q`-Band Structural Helpers -/

/-- Helper: full row-rank of `augmentedQBandHankel` implies affine linear independence of
the free-offset rows and the constant-1 row over `Fin Q`. -/
private lemma augmentedQBandHankel_rank_imp_indep (K d q P Q shift : ℕ) (ε : ℕ → ℕ)
    (hrank : (augmentedQBandHankel K d q P Q shift ε).rank =
      P * (qBandFreeOffsets K d q).card + 1)
    (γ : ℚ) (lam : Fin P → {r // r ∈ qBandFreeOffsets K d q} → ℚ)
    (hlin : ∀ blk : Fin Q,
      γ + ∑ p : Fin P, ∑ r : {r // r ∈ qBandFreeOffsets K d q},
        lam p r * (ε ((blk.val + p.val + shift) * (q * K + d) + r.val) : ℚ) = 0) :
    γ = 0 ∧ ∀ p r, lam p r = 0 := by
  let M := augmentedQBandHankel K d q P Q shift ε
  have hcard : Fintype.card (Option (Fin P × {r // r ∈ qBandFreeOffsets K d q})) =
      P * (qBandFreeOffsets K d q).card + 1 := by
    simp [Fintype.card_option, Fintype.card_prod]
  have htr : M.transpose.rank = P * (qBandFreeOffsets K d q).card + 1 := by
    rw [Matrix.rank_transpose]; exact hrank
  have hker_dim : Module.finrank ℚ (LinearMap.ker M.transpose.mulVecLin) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
    have hdom : Module.finrank ℚ
        (Option (Fin P × {r // r ∈ qBandFreeOffsets K d q}) → ℚ) =
        P * (qBandFreeOffsets K d q).card + 1 := by
      rw [Module.finrank_pi, hcard]
    have hrange : Module.finrank ℚ (LinearMap.range M.transpose.mulVecLin) =
        P * (qBandFreeOffsets K d q).card + 1 := by
      rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col, htr]
    omega
  have hker_bot : LinearMap.ker M.transpose.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hker_dim
  let u : Option (Fin P × {r // r ∈ qBandFreeOffsets K d q}) → ℚ := fun row =>
    match row with
    | none => γ
    | some (p, r) => lam p r
  have hu_ker : u ∈ LinearMap.ker M.transpose.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext blk
    change ∑ row : Option (Fin P × {r // r ∈ qBandFreeOffsets K d q}), M row blk * u row = 0
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have hnone : M none blk * u none = γ := by simp [M, augmentedQBandHankel, u]
    rw [hnone]
    have hsome : ∑ p : Fin P, ∑ r : {r // r ∈ qBandFreeOffsets K d q},
        M (some (p, r)) blk * u (some (p, r)) =
        ∑ p : Fin P, ∑ r : {r // r ∈ qBandFreeOffsets K d q},
          lam p r * (ε ((blk.val + p.val + shift) * (q * K + d) + r.val) : ℚ) := by
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ => ?_))
      simp only [M, augmentedQBandHankel, Matrix.of_apply, u]
      ring
    rw [hsome]
    exact hlin blk
  rw [hker_bot, Submodule.mem_bot] at hu_ker
  refine ⟨?_, ?_⟩
  · exact congr_fun hu_ker none
  · intro p r
    exact congr_fun hu_ker (some (p, r))

/-- Helper: full row-rank of `augmentedQBandHankel` implies `1 ≤ Q`. -/
private lemma augmentedQBandHankel_rank_imp_Q_pos (K d q P Q shift : ℕ) (ε : ℕ → ℕ)
    (hrank : (augmentedQBandHankel K d q P Q shift ε).rank =
      P * (qBandFreeOffsets K d q).card + 1) : 1 ≤ Q := by
  have hle : (augmentedQBandHankel K d q P Q shift ε).rank ≤ Fintype.card (Fin Q) :=
    Matrix.rank_le_card_width (augmentedQBandHankel K d q P Q shift ε)
  simp only [Fintype.card_fin] at hle
  omega

/-- Finite-dimensional duality: if `w` annihilates every vector `v` supported on `S` that lies
in `ker(W)`, then `w` agrees on `S` with some vector in `rowspace(W)`. -/
private lemma exists_rowspace_agree_on_subset {r L : ℕ} (W : Fin L → Fin r → ℚ)
    (S : Finset (Fin r)) (w : Fin r → ℚ)
    (hperp : ∀ v : Fin r → ℚ,
      (∀ i, i ∉ S → v i = 0) →
      (∀ j : Fin L, ∑ i : Fin r, v i * W j i = 0) →
      ∑ i : Fin r, v i * w i = 0) :
    ∃ c : Fin L → ℚ, ∀ i ∈ S, w i = ∑ j : Fin L, c j * W j i := by
  let T : (S → ℚ) →ₗ[ℚ] (Fin L → ℚ) :=
    { toFun := fun v j => ∑ i : S, v i * W j i.val
      map_add' := fun u v => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by ext j; simp [mul_assoc, Finset.mul_sum] }
  let f : (S → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => ∑ i : S, v i * w i.val
      map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [mul_assoc, Finset.mul_sum] }
  have hker : LinearMap.ker T ≤ LinearMap.ker f := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    let v_ext : Fin r → ℚ := fun i => if h : i ∈ S then v ⟨i, h⟩ else 0
    have hsupp : ∀ i, i ∉ S → v_ext i = 0 := fun i hi => by simp [v_ext, hi]
    have hW : ∀ j : Fin L, ∑ i : Fin r, v_ext i * W j i = 0 := by
      intro j
      have hj := congr_fun hv j
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj
      rw [← hj]
      have h1 : ∑ i : Fin r, v_ext i * W j i =
          ∑ i ∈ S, v_ext i * W j i := by
        refine (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)).symm
        simp [v_ext, hi]
      rw [h1, ← Finset.sum_coe_sort S (fun i => v_ext i * W j i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [v_ext, i.property]
    have hw0 := hperp v_ext hsupp hW
    have h2 : ∑ i : Fin r, v_ext i * w i = ∑ i : S, v i * w i.val := by
      have h1 : ∑ i : Fin r, v_ext i * w i = ∑ i ∈ S, v_ext i * w i := by
        refine (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)).symm
        simp [v_ext, hi]
      rw [h1, ← Finset.sum_coe_sort S (fun i => v_ext i * w i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [v_ext, i.property]
    simpa [f, h2] using hw0
  let fq : ((S → ℚ) ⧸ LinearMap.ker T) →ₗ[ℚ] ℚ := (LinearMap.ker T).liftQ f hker
  let Tq : ((S → ℚ) ⧸ LinearMap.ker T) →ₗ[ℚ] (Fin L → ℚ) := (LinearMap.ker T).liftQ T le_rfl
  obtain ⟨L_inv, hL_inv⟩ := Tq.exists_leftInverse_of_injective
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  let φ : (Fin L → ℚ) →ₗ[ℚ] ℚ := fq.comp L_inv
  have hφ : ∀ v : S → ℚ, φ (T v) = f v := by
    intro v
    have h1 : T v = Tq (Submodule.Quotient.mk v) := rfl
    rw [h1]
    change fq (L_inv (Tq (Submodule.Quotient.mk v))) = f v
    have h2 : L_inv (Tq (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v :=
      LinearMap.congr_fun hL_inv (Submodule.Quotient.mk v)
    rw [h2]
    rfl
  let c : Fin L → ℚ := fun j => φ (Pi.single j 1)
  refine ⟨c, fun i hi => ?_⟩
  let ei : S → ℚ := Pi.single ⟨i, hi⟩ 1
  have hfi : f ei = w i := by
    change ∑ k : S, ei k * w k.val = w i
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp [ei]
    · intro k _ hk; simp [ei, Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hTi : T ei = ∑ j : Fin L, (W j i) • Pi.single j (1 : ℚ) := by
    ext j
    change ∑ k : S, ei k * W j k.val = (∑ j' : Fin L, (W j' i) • Pi.single j' (1 : ℚ)) j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · rw [Finset.sum_eq_single j]
      · simp [ei]
      · intro k _ hk; simp [Pi.single_eq_of_ne (Ne.symm hk)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [ei, Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hfi, ← hφ ei, hTi, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Helper: telescoping sum identity for `t(p) = ∑_{r ≤ p} A(r) - ∑_{r < p} B(r)` when
`∑_p A(p) = ∑_p B(p)`. -/
private lemma telescoping_diff_sum {P : ℕ} (A B : Fin P → ℚ) (x : ℕ → ℚ)
    (hsum : ∑ p : Fin P, A p = ∑ p : Fin P, B p) :
    let t : Fin P → ℚ := fun p =>
      (∑ r ∈ Finset.univ.filter (fun r : Fin P => r.val ≤ p.val), A r) -
      (∑ r ∈ Finset.univ.filter (fun r : Fin P => r.val < p.val), B r)
    ∑ p : Fin P, t p * (x p.val - x (p.val + 1)) =
      ∑ p : Fin P, A p * x p.val - ∑ p : Fin P, B p * x (p.val + 1) := by
  intro t
  cases P with
  | zero => simp
  | succ m =>
    have hsplit : ∑ p : Fin (m + 1), t p * (x p.val - x (p.val + 1)) =
        (∑ p : Fin (m + 1), t p * x p.val) - (∑ p : Fin (m + 1), t p * x (p.val + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    rw [hsplit]
    rw [Fin.sum_univ_succ (f := fun p : Fin (m + 1) => t p * x p.val)]
    rw [Fin.sum_univ_castSucc (f := fun p : Fin (m + 1) => t p * x (p.val + 1))]
    rw [Fin.sum_univ_succ (f := fun p : Fin (m + 1) => A p * x p.val)]
    rw [Fin.sum_univ_castSucc (f := fun p : Fin (m + 1) => B p * x (p.val + 1))]
    have ht0 : t 0 = A 0 := by
      dsimp only [t]
      have h1 : Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ (0 : Fin (m + 1)).val) = {0} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact Fin.ext (Nat.le_zero.mp h)
        · intro h; subst h; exact le_rfl
      have h2 : Finset.univ.filter (fun r : Fin (m + 1) => r.val < (0 : Fin (m + 1)).val) = ∅ := by
        ext r; simp
      rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, sub_zero]
    have ht_last : t (Fin.last m) = B (Fin.last m) := by
      dsimp only [t]
      simp only [Fin.val_last]
      have h1 : Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ m) = Finset.univ := by
        ext r; simp [Nat.le_of_lt_succ r.isLt]
      have h2 : Finset.univ.filter (fun r : Fin (m + 1) => r.val < m) =
          Finset.univ.erase (Fin.last m) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro hlt h; subst h; simp at hlt
        · intro hne
          have hnv : r.val ≠ m := fun h => hne (Fin.ext h)
          have hlt := r.isLt
          omega
      rw [h1, h2, hsum, ← Finset.add_sum_erase _ B (Finset.mem_univ (Fin.last m))]
      ring
    have ht_step : ∀ k : Fin m, t k.succ - t k.castSucc = A k.succ - B k.castSucc := by
      intro k
      dsimp only [t]
      have hA : ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ k.val + 1), A r =
          A k.succ + ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ k.val), A r := by
        have hins : Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ k.val + 1) =
            insert k.succ (Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ k.val)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.val_succ]; omega
        rw [hins, Finset.sum_insert]
        simp [Fin.val_succ]
      have hB : ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.val < k.val + 1), B r =
          B k.castSucc + ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.val < k.val), B r := by
        have hins : Finset.univ.filter (fun r : Fin (m + 1) => r.val < k.val + 1) =
            insert k.castSucc (Finset.univ.filter (fun r : Fin (m + 1) => r.val < k.val)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.val_castSucc]; omega
        rw [hins, Finset.sum_insert]
        simp [Fin.val_castSucc]
      simp only [Fin.val_succ, Fin.val_castSucc] at hA hB ⊢
      linarith
    have hmid : (∑ k : Fin m, t k.succ * x k.succ.val) -
        (∑ k : Fin m, t k.castSucc * x (k.castSucc.val + 1)) =
        (∑ k : Fin m, A k.succ * x k.succ.val) -
        (∑ k : Fin m, B k.castSucc * x (k.castSucc.val + 1)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hxk : k.succ.val = k.castSucc.val + 1 := rfl
      rw [hxk]
      have hs := ht_step k
      calc t k.succ * x (k.castSucc.val + 1) - t k.castSucc * x (k.castSucc.val + 1)
          = (t k.succ - t k.castSucc) * x (k.castSucc.val + 1) := by ring
        _ = (A k.succ - B k.castSucc) * x (k.castSucc.val + 1) := by rw [hs]
        _ = A k.succ * x (k.castSucc.val + 1) - B k.castSucc * x (k.castSucc.val + 1) := by ring
    rw [ht0, ht_last]
    linarith

/-- Structural properties of `qBandLo` and `qBandHi` when `2 ≤ q`, `1 ≤ d < q`,
`min d (q - d) + 1 ≤ K`. -/
private lemma qBand_props (K d q : ℕ) (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K) :
    (∀ j, 1 ≤ j → j < q → qBandLo K d q j < qBandHi K d q j) ∧
    (∀ j, 1 ≤ j → j < q → qBandHi K d q j - qBandLo K d q j ≤ min d (q - d)) ∧
    (∀ j, 1 ≤ j → j + 1 < q → qBandHi K d q j + (K - min d (q - d)) ≤ qBandLo K d q (j + 1)) ∧
    (∀ j, 1 ≤ j → j + 1 < q → qBandHi K d q j < qBandLo K d q (j + 1)) ∧
    (qBandLo K d q 1 = K ∧ qBandHi K d q 1 = K + 1) ∧
    (qBandLo K d q (q - 1) = q * K + d - K - 1 ∧ qBandHi K d q (q - 1) = q * K + d - K) ∧
    (∀ j, 1 ≤ j → j < q → qBandHi K d q j < q * K + d) := by
  have hqK_sub : (q - 1) * K + K = q * K := by
    have : q - 1 + 1 = q := by omega
    calc (q - 1) * K + K = (q - 1 + 1) * K := by ring
      _ = q * K := by rw [this]
  have h1 : ∀ j, 1 ≤ j → j < q → qBandLo K d q j < qBandHi K d q j := by
    intro j hj1 hjq; simp only [qBandLo, qBandHi]; omega
  have h2 : ∀ j, 1 ≤ j → j < q → qBandHi K d q j - qBandLo K d q j ≤ min d (q - d) := by
    intro j hj1 hjq; simp only [qBandLo, qBandHi]; omega
  have h3 : ∀ j, 1 ≤ j → j + 1 < q →
      qBandHi K d q j + (K - min d (q - d)) ≤ qBandLo K d q (j + 1) := by
    intro j hj1 hjq
    simp only [qBandLo, qBandHi]
    have hmul : (j + 1) * K = j * K + K := by ring
    omega
  have h4 : ∀ j, 1 ≤ j → j + 1 < q → qBandHi K d q j < qBandLo K d q (j + 1) := by
    intro j hj1 hjq
    have h3j := h3 j hj1 hjq
    omega
  have h5 : qBandLo K d q 1 = K ∧ qBandHi K d q 1 = K + 1 := by
    simp only [qBandLo, qBandHi, one_mul]; omega
  have h6 : qBandLo K d q (q - 1) = q * K + d - K - 1 ∧ qBandHi K d q (q - 1) = q * K + d - K := by
    simp only [qBandLo, qBandHi]; omega
  have h7 : ∀ j, 1 ≤ j → j < q → qBandHi K d q j < q * K + d := by
    intro j hj1 hjq
    simp only [qBandHi]
    have hmul : j * K + K ≤ q * K := by
      calc j * K + K = (j + 1) * K := by ring
        _ ≤ q * K := Nat.mul_le_mul_right K hjq
    omega
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Monotonicity of bands: `j₁ < j₂ ⇒ hi j₁ < lo j₂`. -/
private lemma qBand_mono (K d q : ℕ) (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K)
    (j₁ j₂ : ℕ) (hj₁ : 1 ≤ j₁) (hlt : j₁ < j₂) (hj₂ : j₂ < q) :
    qBandHi K d q j₁ < qBandLo K d q j₂ := by
  obtain ⟨hband_lt, _, _, hband_disj, _, _, _⟩ := qBand_props K d q hq hd_lo hd_hi hK
  induction j₂ with
  | zero => omega
  | succ m ih =>
    by_cases heq : j₁ = m
    · subst heq; exact hband_disj j₁ hj₁ hj₂
    · have h1 := ih (by omega) (by omega)
      have h2 := hband_lt m (by omega) (by omega)
      have h3 := hband_disj m (by omega) hj₂
      omega

/-- Disjointness of `Finset.Ioc (lo j) (hi j)` across distinct `j ∈ [1, q)`. -/
private lemma qBand_Ioc_pairwiseDisjoint (K d q : ℕ) (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K) :
    (Finset.Ico 1 q : Set ℕ).PairwiseDisjoint
      (fun j => Finset.Ioc (qBandLo K d q j) (qBandHi K d q j)) := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
  rw [Function.onFun, Finset.disjoint_left]
  intro r hr1 hr2
  rw [Finset.mem_Ioc] at hr1 hr2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := qBand_mono K d q hq hd_lo hd_hi hK j₁ j₂ hj₁.1 hlt hj₂.2; omega
  · have := qBand_mono K d q hq hd_lo hd_hi hK j₂ j₁ hj₂.1 hgt hj₁.2; omega

/-- Expression of `ε (m * a + lo j)` in terms of `1 - ∑ u ∈ Ioc (lo j) (hi j), ε (m * a + u)`. -/
private lemma qBand_eps_lo_eq (K d q : ℕ) (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K) (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (m j : ℕ) (hj1 : 1 ≤ j) (hjq : j < q) :
    (ε (m * (q * K + d) + qBandLo K d q j) : ℚ) =
      1 - ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
        (ε (m * (q * K + d) + u) : ℚ) := by
  obtain ⟨hband_lt, _, _, _, _, _, _⟩ := qBand_props K d q hq hd_lo hd_hi hK
  have hlt := hband_lt j hj1 hjq
  have hsum_nat := hqb.2.2.1 m j hj1 hjq
  have hsum_q : ∑ u ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j),
      (ε (m * (q * K + d) + u) : ℚ) = 1 := by exact_mod_cast hsum_nat
  have hsplit : Finset.Icc (qBandLo K d q j) (qBandHi K d q j) =
      insert (qBandLo K d q j) (Finset.Ioc (qBandLo K d q j) (qBandHi K d q j)) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hsum_q
  linarith

/-! ## Target 1: Sharp General-`q` First-Difference Lift (`nonsingular_hankel_imp_qband_sim_indep`) -/

/-- **Target 1 (`nonsingular_hankel_imp_qband_sim_indep`):**
For `2 ≤ q`, `1 ≤ d < q`, `min d (q - d) + 1 ≤ K`, `a = q * K + d`, `hqb : IsQBandGapWord K d q ε`,
`(hankelMat ε d_H).det ≠ 0`, and `(P + s) * a < d_H ≤ (Q - 1) * a`, any simultaneous affine
relation `γ r + ∑ p : Fin P, lam p * ε((blk + p + s) * a + r) = 0` for all free offsets
`r ∈ qBandFreeOffsets K d q` and all `blk : Fin Q` forces `(∀ r, γ r = 0) ∧ (∀ p, lam p = 0)`. -/
theorem nonsingular_hankel_imp_qband_sim_indep
    (K d q P Q s d_H : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (hdet : (hankelMat ε d_H).det ≠ 0)
    (hP_lt : (P + s) * (q * K + d) < d_H)
    (hd_le : d_H ≤ (Q - 1) * (q * K + d))
    (γ : {r // r ∈ qBandFreeOffsets K d q} → ℚ)
    (lam : Fin P → ℚ)
    (hlin : ∀ (r : {r // r ∈ qBandFreeOffsets K d q}) (blk : Fin Q),
      γ r + ∑ p : Fin P, lam p * (ε ((blk.val + p.val + s) * (q * K + d) + r.val) : ℚ) = 0) :
    (∀ r, γ r = 0) ∧ (∀ p, lam p = 0) := by
  let a := q * K + d
  have ha : a = q * K + d := rfl
  have ha_pos : 0 < a := by
    have h2K : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
    omega
  have hQ_ge2 : 2 ≤ Q := by
    have h1 : 0 < (Q - 1) * a := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hP_lt hd_le)
    have h2 : 0 < Q - 1 := Nat.pos_of_mul_pos_right h1
    omega
  -- First-difference lift c : Fin (P + 1) → ℚ
  let c : Fin (P + 1) → ℚ := fun p =>
    (if h1 : 0 < p.val then lam ⟨p.val - 1, by omega⟩ else 0) -
    (if h2 : p.val < P then lam ⟨p.val, h2⟩ else 0)
  have hc_sum : ∑ p : Fin (P + 1), c p = 0 := by
    have h1 : ∑ p : Fin (P + 1), (if h1 : 0 < p.val then lam ⟨p.val - 1, by omega⟩ else 0) =
        ∑ p : Fin P, lam p := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp [Fin.val_succ]
    have h2 : ∑ p : Fin (P + 1), (if h2 : p.val < P then lam ⟨p.val, h2⟩ else 0) =
        ∑ p : Fin P, lam p := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp [Fin.val_castSucc, p.isLt]
    dsimp only [c]
    rw [Finset.sum_sub_distrib, h1, h2, sub_self]
  -- Free offsets vanish under c for all blk < Q - 1
  have hc_free : ∀ (r : {r // r ∈ qBandFreeOffsets K d q}) (blk : ℕ), blk < Q - 1 →
      ∑ p : Fin (P + 1), c p * (ε ((blk + p.val + s) * a + r.val) : ℚ) = 0 := by
    intro r blk hblk
    have h1 : ∑ p : Fin (P + 1),
        (if h1 : 0 < p.val then lam ⟨p.val - 1, by omega⟩ else 0) *
          (ε ((blk + p.val + s) * a + r.val) : ℚ) =
        ∑ p : Fin P, lam p * (ε (((blk + 1) + p.val + s) * a + r.val) : ℚ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      congr 3; ring
    have h2 : ∑ p : Fin (P + 1),
        (if h2 : p.val < P then lam ⟨p.val, h2⟩ else 0) *
          (ε ((blk + p.val + s) * a + r.val) : ℚ) =
        ∑ p : Fin P, lam p * (ε ((blk + p.val + s) * a + r.val) : ℚ) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [Fin.val_castSucc, p.isLt, ↓reduceDIte, Fin.eta]
    dsimp only [c]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, h1, h2]
    have hq1 := hlin r ⟨blk + 1, by omega⟩
    have hq0 := hlin r ⟨blk, by omega⟩
    linarith
  -- Extend to ALL offsets t < a
  have hc_all : ∀ (blk t : ℕ), blk < Q - 1 → t < a →
      ∑ p : Fin (P + 1), c p * (ε ((blk + p.val + s) * a + t) : ℚ) = 0 := by
    intro blk t hblk ht
    by_cases ht0 : t = 0
    · subst ht0
      have : ∑ p : Fin (P + 1), c p * (ε ((blk + p.val + s) * a + 0) : ℚ) =
          ∑ p : Fin (P + 1), c p := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Nat.add_zero, hqb.2.1 (blk + p.val + s)]
        simp
      rw [this, hc_sum]
    · by_cases hmem : ∃ j, 1 ≤ j ∧ j < q ∧ qBandLo K d q j ≤ t ∧ t ≤ qBandHi K d q j
      · rcases hmem with ⟨j, hj1, hjq, hlo, hhi⟩
        by_cases htlo : t = qBandLo K d q j
        · subst htlo
          have hrew : ∑ p : Fin (P + 1), c p * (ε ((blk + p.val + s) * a + qBandLo K d q j) : ℚ) =
              ∑ p : Fin (P + 1), c p * (1 - ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
                (ε ((blk + p.val + s) * a + u) : ℚ)) := by
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [qBand_eps_lo_eq K d q hq hd_lo hd_hi hK ε hqb (blk + p.val + s) j hj1 hjq]
          rw [hrew]
          simp_rw [mul_sub, mul_one]
          rw [Finset.sum_sub_distrib, hc_sum, zero_sub, neg_eq_zero]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero (fun u hu => ?_)
          have hu_free : u ∈ qBandFreeOffsets K d q := by
            rw [qBandFreeOffsets, Finset.mem_biUnion]
            exact ⟨j, Finset.mem_Ico.mpr ⟨hj1, hjq⟩, hu⟩
          exact hc_free ⟨u, hu_free⟩ blk hblk
        · have ht_free : t ∈ qBandFreeOffsets K d q := by
            rw [qBandFreeOffsets, Finset.mem_biUnion]
            exact ⟨j, Finset.mem_Ico.mpr ⟨hj1, hjq⟩, Finset.mem_Ioc.mpr ⟨by omega, hhi⟩⟩
          exact hc_free ⟨t, ht_free⟩ blk hblk
      · push Not at hmem
        refine Finset.sum_eq_zero (fun p _ => ?_)
        have hzero : ε ((blk + p.val + s) * a + t) = 0 :=
          hqb.2.2.2 (blk + p.val + s) t ht ht0 (fun j hj1 hjq ⟨h1, h2⟩ =>
            by have := hmem j hj1 hjq h1; omega)
        simp [hzero]
  -- Embed c into u : Fin d_H → ℚ supported on { (p + s) * a | p < P + 1 }
  let u : Fin d_H → ℚ := fun k =>
    if h : k.val % a = 0 ∧ s ≤ k.val / a ∧ k.val / a ≤ P + s then
      c ⟨k.val / a - s, by omega⟩
    else 0
  have hu_ker : (hankelMat ε d_H).mulVec u = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hankelMat, Matrix.of_apply, Pi.zero_apply]
    let S_supp : Finset (Fin d_H) :=
      Finset.univ.image (fun p : Fin (P + 1) =>
        ⟨(p.val + s) * a, lt_of_le_of_lt (Nat.mul_le_mul_right a (by omega)) hP_lt⟩)
    have hzero_out : ∀ k ∈ (Finset.univ : Finset (Fin d_H)), k ∉ S_supp →
        (ε (i.val + k.val) : ℚ) * u k = 0 := by
      intro k _ hk
      suffices hu0 : u k = 0 by simp [hu0]
      dsimp only [u]
      split_ifs with h
      · exfalso
        apply hk
        rw [Finset.mem_image]
        refine ⟨⟨k.val / a - s, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        dsimp only
        have hdiv : a * (k.val / a) + k.val % a = k.val := Nat.div_add_mod k.val a
        have hsub : k.val / a - s + s = k.val / a := by omega
        rw [hsub, mul_comm]
        omega
      · rfl
    rw [← Finset.sum_subset (Finset.subset_univ S_supp) hzero_out]
    rw [Finset.sum_image (by
      intro p₁ _ p₂ _ heq
      have hval : (p₁.val + s) * a = (p₂.val + s) * a := congrArg Fin.val heq
      have := Nat.eq_of_mul_eq_mul_right ha_pos hval
      exact Fin.ext (by omega))]
    have hsimp : ∑ p : Fin (P + 1),
        (ε (i.val + (p.val + s) * a) : ℚ) *
          u ⟨(p.val + s) * a, lt_of_le_of_lt (Nat.mul_le_mul_right a (by omega)) hP_lt⟩ =
        ∑ p : Fin (P + 1), c p * (ε ((i.val / a + p.val + s) * a + i.val % a) : ℚ) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hmod : ((p.val + s) * a) % a = 0 := Nat.mul_mod_left (p.val + s) a
      have hdiv : ((p.val + s) * a) / a = p.val + s := Nat.mul_div_cancel (p.val + s) ha_pos
      have hu_eq : u ⟨(p.val + s) * a,
          lt_of_le_of_lt (Nat.mul_le_mul_right a (by omega)) hP_lt⟩ = c p := by
        dsimp only [u]
        have hcond : ((p.val + s) * a) % a = 0 ∧ s ≤ ((p.val + s) * a) / a ∧
            ((p.val + s) * a) / a ≤ P + s := by
          rw [hmod, hdiv]; omega
        simp only [hcond, and_self, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      rw [hu_eq, mul_comm]
      congr 2
      have hi_div : a * (i.val / a) + i.val % a = i.val := Nat.div_add_mod i.val a
      have hring : (i.val / a + p.val + s) * a + i.val % a =
          (a * (i.val / a) + i.val % a) + (p.val + s) * a := by ring
      rw [hring, hi_div]
    rw [hsimp]
    have hblk_lt : i.val / a < Q - 1 := by
      have hi_lt : i.val < (Q - 1) * a := lt_of_lt_of_le i.isLt hd_le
      exact (Nat.div_lt_iff_lt_mul ha_pos).mpr hi_lt
    exact hc_all (i.val / a) (i.val % a) hblk_lt (Nat.mod_lt i.val ha_pos)
  -- Since det(W_{d_H, d_H}) ≠ 0, u = 0
  have hu_zero : u = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hu_ker
  have hc_zero : ∀ p : Fin (P + 1), c p = 0 := by
    intro p
    have hk := congr_fun hu_zero ⟨(p.val + s) * a,
      lt_of_le_of_lt (Nat.mul_le_mul_right a (by omega)) hP_lt⟩
    have hmod : ((p.val + s) * a) % a = 0 := Nat.mul_mod_left (p.val + s) a
    have hdiv : ((p.val + s) * a) / a = p.val + s := Nat.mul_div_cancel (p.val + s) ha_pos
    have hcond : ((p.val + s) * a) % a = 0 ∧ s ≤ ((p.val + s) * a) / a ∧
        ((p.val + s) * a) / a ≤ P + s := by
      rw [hmod, hdiv]; omega
    simp only [u, hcond, and_self, ↓reduceDIte, Pi.zero_apply] at hk
    convert hk using 2
    ext; dsimp only; omega
  have hlam_zero : ∀ p : Fin P, lam p = 0 := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      have h0 := hc_zero ⟨0, by omega⟩
      simp only [c, lt_self_iff_false, ↓reduceDIte, hk, zero_sub, neg_eq_zero] at h0
      exact h0
    | succ m ih =>
      have hm := hc_zero ⟨m + 1, by omega⟩
      simp only [c, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hk] at hm
      have hprev := ih (by omega)
      linarith
  refine ⟨fun r => ?_, hlam_zero⟩
  have h0 := hlin r ⟨0, by omega⟩
  have hsum0 : ∑ p : Fin P, lam p * (ε ((0 + p.val + s) * a + r.val) : ℚ) = 0 :=
    Finset.sum_eq_zero (fun p _ => by simp [hlam_zero p])
  linarith

/-! ## Pure Shift-0 & Shift-1 Evaluation Helpers -/

/-- Helper: `(ND_q)` applied to a band-indexed sum over `j ∈ Ico 1 q` and `u ∈ Ioc (lo j) (hi j)`. -/
private lemma qBand_ND_of_band_sum (K d q P Q shift : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K)
    (ε : ℕ → ℕ)
    (hND : (augmentedQBandHankel K d q P Q shift ε).rank =
      P * (qBandFreeOffsets K d q).card + 1)
    (γ : ℚ) (f : Fin P → ℕ → ℕ → ℚ)
    (hlin : ∀ blk : Fin Q,
      γ + ∑ p : Fin P, ∑ j ∈ Finset.Ico 1 q,
        ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          f p j u * (ε ((blk.val + p.val + shift) * (q * K + d) + u) : ℚ) = 0) :
    γ = 0 ∧ ∀ p : Fin P, ∀ j, 1 ≤ j → j < q →
      ∀ u, qBandLo K d q j < u → u ≤ qBandHi K d q j → f p j u = 0 := by
  let bandOf : {r // r ∈ qBandFreeOffsets K d q} → ℕ :=
    fun r => Classical.choose (Finset.mem_biUnion.mp r.property)
  have hbandOf_spec : ∀ r : {r // r ∈ qBandFreeOffsets K d q},
      bandOf r ∈ Finset.Ico 1 q ∧
      r.val ∈ Finset.Ioc (qBandLo K d q (bandOf r)) (qBandHi K d q (bandOf r)) :=
    fun r => Classical.choose_spec (Finset.mem_biUnion.mp r.property)
  have hbandOf_eq : ∀ (r : {r // r ∈ qBandFreeOffsets K d q}) (j : ℕ),
      j ∈ Finset.Ico 1 q → r.val ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j) →
      bandOf r = j := by
    intro r j hj hr
    have hsp := hbandOf_spec r
    by_contra hne
    have hdisj := qBand_Ioc_pairwiseDisjoint K d q hq hd_lo hd_hi hK
      (Finset.mem_coe.mpr hsp.1) (Finset.mem_coe.mpr hj) hne
    exact Finset.disjoint_left.mp hdisj hsp.2 hr
  let lam : Fin P → {r // r ∈ qBandFreeOffsets K d q} → ℚ := fun p r => f p (bandOf r) r.val
  have hlin' : ∀ blk : Fin Q,
      γ + ∑ p : Fin P, ∑ r : {r // r ∈ qBandFreeOffsets K d q},
        lam p r * (ε ((blk.val + p.val + shift) * (q * K + d) + r.val) : ℚ) = 0 := by
    intro blk
    have heq : ∀ p : Fin P,
        ∑ r : {r // r ∈ qBandFreeOffsets K d q},
          lam p r * (ε ((blk.val + p.val + shift) * (q * K + d) + r.val) : ℚ) =
        ∑ j ∈ Finset.Ico 1 q, ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          f p j u * (ε ((blk.val + p.val + shift) * (q * K + d) + u) : ℚ) := by
      intro p
      let g : ℕ → ℚ := fun u =>
        if h : u ∈ qBandFreeOffsets K d q then
          lam p ⟨u, h⟩ * (ε ((blk.val + p.val + shift) * (q * K + d) + u) : ℚ)
        else 0
      have h1 : ∑ r : {r // r ∈ qBandFreeOffsets K d q},
          lam p r * (ε ((blk.val + p.val + shift) * (q * K + d) + r.val) : ℚ) =
          ∑ u ∈ qBandFreeOffsets K d q, g u := by
        rw [Finset.univ_eq_attach]
        rw [← Finset.sum_attach (qBandFreeOffsets K d q) g]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp only [g, r.property, ↓reduceDIte, Subtype.eta]
      rw [h1, qBandFreeOffsets,
        Finset.sum_biUnion (qBand_Ioc_pairwiseDisjoint K d q hq hd_lo hd_hi hK)]
      refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun u hu => ?_))
      have hu_mem : u ∈ qBandFreeOffsets K d q := by
        rw [qBandFreeOffsets, Finset.mem_biUnion]; exact ⟨j, hj, hu⟩
      simp only [g, hu_mem, ↓reduceDIte, lam]
      rw [hbandOf_eq ⟨u, hu_mem⟩ j hj hu]
    simp_rw [heq]
    exact hlin blk
  obtain ⟨hγ, hlam⟩ := augmentedQBandHankel_rank_imp_indep K d q P Q shift ε hND γ lam hlin'
  refine ⟨hγ, fun p j hj1 hjq u hu1 hu2 => ?_⟩
  have hu_mem : u ∈ qBandFreeOffsets K d q := by
    rw [qBandFreeOffsets, Finset.mem_biUnion]
    exact ⟨j, Finset.mem_Ico.mpr ⟨hj1, hjq⟩, Finset.mem_Ioc.mpr ⟨hu1, hu2⟩⟩
  have h0 := hlam p ⟨u, hu_mem⟩
  dsimp only [lam] at h0
  rw [hbandOf_eq ⟨u, hu_mem⟩ j (Finset.mem_Ico.mpr ⟨hj1, hjq⟩)
    (Finset.mem_Ioc.mpr ⟨hu1, hu2⟩)] at h0
  exact h0

/-- Helper: single-block sum `∑ u ∈ Fin a, g u * ε (m * a + u)` decomposes into `u = 0`
plus the `q - 1` bands `[lo j, hi j]`. -/
private lemma qBand_block_sum_decomp (K d q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (m : ℕ) (g : ℕ → ℚ) :
    ∑ u ∈ Finset.range (q * K + d), g u * (ε (m * (q * K + d) + u) : ℚ) =
      g 0 + ∑ j ∈ Finset.Ico 1 q,
        (g (qBandLo K d q j) +
         ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
           (g u - g (qBandLo K d q j)) * (ε (m * (q * K + d) + u) : ℚ)) := by
  let a := q * K + d
  have h2K : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  have ha_pos : 0 < a := by omega
  obtain ⟨hband_lt, _, _, _, ⟨hlo1, _⟩, _, hband_bound⟩ := qBand_props K d q hq hd_lo hd_hi hK
  have hIcc_disj : (Finset.Ico 1 q : Set ℕ).PairwiseDisjoint
      (fun j => Finset.Icc (qBandLo K d q j) (qBandHi K d q j)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr1 hr2
    rw [Finset.mem_Icc] at hr1 hr2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := qBand_mono K d q hq hd_lo hd_hi hK j₁ j₂ hj₁.1 hlt hj₂.2; omega
    · have := qBand_mono K d q hq hd_lo hd_hi hK j₂ j₁ hj₂.1 hgt hj₁.2; omega
  let S_fin : Finset ℕ := insert 0 ((Finset.Ico 1 q).biUnion
    (fun j => Finset.Icc (qBandLo K d q j) (qBandHi K d q j)))
  have hS_sub : S_fin ⊆ Finset.range a := by
    intro r hr
    rw [Finset.mem_range]
    simp only [S_fin, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_Icc] at hr
    rcases hr with rfl | ⟨j, ⟨hj1, hjq⟩, _, hhi⟩
    · exact ha_pos
    · exact lt_of_le_of_lt hhi (hband_bound j hj1 hjq)
  have hzero_out : ∀ r ∈ Finset.range a, r ∉ S_fin →
      g r * (ε (m * a + r) : ℚ) = 0 := by
    intro r hr hrS
    rw [Finset.mem_range] at hr
    simp only [S_fin, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_Icc,
      not_or, not_exists, not_and] at hrS
    have h0 : ε (m * a + r) = 0 := hqb.2.2.2 m r hr hrS.1 (fun j hj1 hjq ⟨h1, h2⟩ =>
      by exact hrS.2 j ⟨hj1, hjq⟩ h1 h2)
    simp [h0]
  rw [← Finset.sum_subset hS_sub hzero_out]
  have h0_not_mem : 0 ∉ (Finset.Ico 1 q).biUnion
      (fun j => Finset.Icc (qBandLo K d q j) (qBandHi K d q j)) := by
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_Icc, not_exists, not_and]
    intro j hj hlo _
    by_cases h1 : j = 1
    · subst h1; omega
    · have := qBand_mono K d q hq hd_lo hd_hi hK 1 j le_rfl (by omega) hj.2
      have := hband_lt 1 le_rfl (by omega); omega
  rw [Finset.sum_insert h0_not_mem, Finset.sum_biUnion hIcc_disj]
  have h0_term : g 0 * (ε (m * a + 0) : ℚ) = g 0 := by
    rw [Nat.add_zero, hqb.2.1 m]; simp
  rw [h0_term]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_Ico] at hj
  have hlt := hband_lt j hj.1 hj.2
  have hsplit : Finset.Icc (qBandLo K d q j) (qBandHi K d q j) =
      insert (qBandLo K d q j) (Finset.Ioc (qBandLo K d q j) (qBandHi K d q j)) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  rw [qBand_eps_lo_eq K d q hq hd_lo hd_hi hK ε hqb m j hj.1 hj.2]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, mul_sub, mul_one, ← Finset.mul_sum]
  ring

/-- Zero-padded `ℕ`-indexed accessor for `c : Fin P → Fin a → ℚ`. -/
private def cNat {P a : ℕ} (c : Fin P → Fin a → ℚ) (p : Fin P) (r : ℕ) : ℚ :=
  if h : r < a then c p ⟨r, h⟩ else 0

/-- Helper: reindex `∑ δ : Fin a, c δ * ε (m * a + α + δ)` into two partial block sums
over `u ∈ [α, a)` (in block `m`) and `u ∈ [0, α)` (in block `m + 1`). -/
private lemma qBand_inner_sum_split (K d q : ℕ)
    (ε : ℕ → ℕ) (c : Fin (q * K + d) → ℚ) (m α : ℕ) (hα : α < q * K + d) :
    ∑ δ : Fin (q * K + d), c δ * (ε (m * (q * K + d) + α + δ.val) : ℚ) =
      (∑ u ∈ Finset.Ico α (q * K + d),
        (if h : u - α < q * K + d then c ⟨u - α, h⟩ else 0) * (ε (m * (q * K + d) + u) : ℚ)) +
      (∑ u ∈ Finset.range α,
        (if h : u + (q * K + d) - α < q * K + d then c ⟨u + (q * K + d) - α, h⟩ else 0) *
          (ε ((m + 1) * (q * K + d) + u) : ℚ)) := by
  let a := q * K + d
  have h1 : ∑ δ : Fin a, c δ * (ε (m * a + α + δ.val) : ℚ) =
      (∑ δ ∈ Finset.univ.filter (fun δ : Fin a => δ.val < a - α),
        c δ * (ε (m * a + α + δ.val) : ℚ)) +
      (∑ δ ∈ Finset.univ.filter (fun δ : Fin a => ¬ δ.val < a - α),
        c δ * (ε (m * a + α + δ.val) : ℚ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [h1]
  congr 1
  · refine Finset.sum_nbij (fun δ : Fin a => α + δ.val) ?_ ?_ ?_ ?_
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    · intro δ₁ _ δ₂ _ heq
      dsimp only at heq
      exact Fin.ext (by omega)
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_Ico] at hu
      exact ⟨⟨u - α, by omega⟩,
        Finset.mem_coe.mpr (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega),
        by dsimp only; omega⟩
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ
      have hlt : α + δ.val - α < q * K + d := by omega
      have heq : (⟨α + δ.val - α, hlt⟩ : Fin (q * K + d)) = δ := Fin.ext (by dsimp only; omega)
      simp only [hlt, ↓reduceDIte, heq, Nat.add_assoc]
      rfl
  · refine Finset.sum_nbij (fun δ : Fin a => α + δ.val - a) ?_ ?_ ?_ ?_
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hδ
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    · intro δ₁ h₁ δ₂ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h₁ h₂
      dsimp only at heq
      exact Fin.ext (by omega)
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_range] at hu
      exact ⟨⟨u + a - α, by omega⟩,
        Finset.mem_coe.mpr (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega),
        by dsimp only; omega⟩
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hδ
      have hlt : α + δ.val - a + a - α < q * K + d := by omega
      have heq : (⟨α + δ.val - a + a - α, hlt⟩ : Fin (q * K + d)) = δ := Fin.ext (by dsimp only; omega)
      have hadd : (m + 1) * a + (α + δ.val - a) = m * a + α + δ.val := by
        have hring : (m + 1) * a = m * a + a := by ring
        omega
      simp only [a, hlt, ↓reduceDIte, heq]
      congr 3
      exact hadd.symm

/-- Exact evaluation of `evalQBandC` at any pure shift-0 offset `α ≤ K`. -/
private lemma evalQBandC_pure_shift0 (K d q P : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (c : Fin P → Fin (q * K + d) → ℚ)
    (blk α : ℕ) (hα : α ≤ K) :
    evalQBandC K d q P ε c blk α =
      (∑ p : Fin P,
        (cNat c p (if α = 0 then 0 else q * K + d - α) +
         ∑ j ∈ Finset.Ico 1 q, cNat c p (qBandLo K d q j - α))) +
      ∑ p : Fin P, ∑ j ∈ Finset.Ico 1 q,
        ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (cNat c p (u - α) - cNat c p (qBandLo K d q j - α)) *
          (ε ((blk + p.val + 0) * (q * K + d) + u) : ℚ) := by
  let a := q * K + d
  have h2K : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  have hα_lt : α < a := by omega
  obtain ⟨hband_lt, _, _, _, ⟨hlo1, _⟩, _, hband_bound⟩ := qBand_props K d q hq hd_lo hd_hi hK
  have hlo_ge_K : ∀ j, 1 ≤ j → j < q → K ≤ qBandLo K d q j := by
    intro j hj1 hjq
    by_cases h1 : j = 1
    · subst h1; omega
    · have := qBand_mono K d q hq hd_lo hd_hi hK 1 j le_rfl (by omega) hjq
      omega
  dsimp only [evalQBandC]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [qBand_inner_sum_split K d q ε (c p) (blk + p.val) α hα_lt]
  have hpart2 : ∑ u ∈ Finset.range α,
      (if h : u + a - α < a then c p ⟨u + a - α, h⟩ else 0) *
        (ε ((blk + p.val + 1) * a + u) : ℚ) =
      if α = 0 then 0 else cNat c p (a - α) := by
    by_cases hα0 : α = 0
    · subst hα0; simp
    · simp only [hα0, ↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · have h1 : ε ((blk + p.val + 1) * a + 0) = 1 := by
          rw [Nat.add_zero]; exact hqb.2.1 (blk + p.val + 1)
        simp only [zero_add, h1, Nat.cast_one, mul_one, cNat]
        rfl
      · intro u hu hu0
        rw [Finset.mem_range] at hu
        have hzero : ε ((blk + p.val + 1) * a + u) = 0 :=
          hqb.2.2.2 (blk + p.val + 1) u (by omega) hu0 (fun j hj1 hjq ⟨hlo, _⟩ => by
            have := hlo_ge_K j hj1 hjq; omega)
        simp [hzero]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  let g : ℕ → ℚ := fun u => if α ≤ u then cNat c p (u - α) else 0
  have hpart1 : ∑ u ∈ Finset.Ico α a,
      (if h : u - α < a then c p ⟨u - α, h⟩ else 0) * (ε ((blk + p.val) * a + u) : ℚ) =
      ∑ u ∈ Finset.range a, g u * (ε ((blk + p.val) * a + u) : ℚ) := by
    rw [← Finset.sum_subset (s₁ := Finset.Ico α a) (s₂ := Finset.range a)
      (by intro u hu; rw [Finset.mem_Ico] at hu; exact Finset.mem_range.mpr hu.2)
      (fun u hu hnot => by
        rw [Finset.mem_range] at hu; rw [Finset.mem_Ico] at hnot
        have hneg : ¬ α ≤ u := fun h => hnot ⟨h, hu⟩
        simp [g, hneg])]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [Finset.mem_Ico] at hu
    simp only [g, hu.1, ↓reduceIte, cNat]
    rfl
  rw [hpart1, hpart2, qBand_block_sum_decomp K d q hq hd_lo hd_hi hK ε hqb (blk + p.val) g]
  have hg0 : g 0 + (if α = 0 then 0 else cNat c p (a - α)) =
      cNat c p (if α = 0 then 0 else a - α) := by
    by_cases hα0 : α = 0
    · subst hα0; simp [g]
    · simp only [hα0, ↓reduceIte, g, Nat.le_zero, zero_add]
  have hbands : ∑ j ∈ Finset.Ico 1 q,
      (g (qBandLo K d q j) +
       ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
         (g u - g (qBandLo K d q j)) * (ε ((blk + p.val) * a + u) : ℚ)) =
      (∑ j ∈ Finset.Ico 1 q, cNat c p (qBandLo K d q j - α)) +
      ∑ j ∈ Finset.Ico 1 q, ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
        (cNat c p (u - α) - cNat c p (qBandLo K d q j - α)) *
        (ε ((blk + p.val + 0) * a + u) : ℚ) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_Ico] at hj
      have hge := hlo_ge_K j hj.1 hj.2
      simp only [g, show α ≤ qBandLo K d q j by omega, ↓reduceIte]
    · refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun u hu => ?_))
      rw [Finset.mem_Ico] at hj; rw [Finset.mem_Ioc] at hu
      have hge := hlo_ge_K j hj.1 hj.2
      simp only [g, show α ≤ u by omega, show α ≤ qBandLo K d q j by omega, ↓reduceIte, Nat.add_zero]
  rw [hbands]
  linarith

/-- Exact evaluation of `evalQBandC` at any pure shift-1 offset `a - K < α < a`. -/
private lemma evalQBandC_pure_shift1 (K d q P : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (c : Fin P → Fin (q * K + d) → ℚ)
    (blk α : ℕ) (hα_lo : q * K + d - K < α) (hα_hi : α < q * K + d) :
    evalQBandC K d q P ε c blk α =
      (∑ p : Fin P,
        (cNat c p (q * K + d - α) +
         ∑ j ∈ Finset.Ico 1 q, cNat c p (qBandLo K d q j + (q * K + d) - α))) +
      ∑ p : Fin P, ∑ j ∈ Finset.Ico 1 q,
        ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (cNat c p (u + (q * K + d) - α) - cNat c p (qBandLo K d q j + (q * K + d) - α)) *
          (ε ((blk + p.val + 1) * (q * K + d) + u) : ℚ) := by
  let a := q * K + d
  have h2K : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  obtain ⟨hband_lt, _, _, _, _, ⟨_, hhiq1⟩, _⟩ := qBand_props K d q hq hd_lo hd_hi hK
  have hhi_le : ∀ j, 1 ≤ j → j < q → qBandHi K d q j ≤ a - K := by
    intro j hj1 hjq
    by_cases heq : j = q - 1
    · subst heq; omega
    · have := qBand_mono K d q hq hd_lo hd_hi hK j (q - 1) hj1 (by omega) (by omega)
      have := hband_lt (q - 1) (by omega) (by omega)
      omega
  dsimp only [evalQBandC]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [qBand_inner_sum_split K d q ε (c p) (blk + p.val) α hα_hi]
  have hpart1 : ∑ u ∈ Finset.Ico α a,
      (if h : u - α < a then c p ⟨u - α, h⟩ else 0) * (ε ((blk + p.val) * a + u) : ℚ) = 0 := by
    refine Finset.sum_eq_zero (fun u hu => ?_)
    rw [Finset.mem_Ico] at hu
    have h0 : ε ((blk + p.val) * a + u) = 0 :=
      hqb.2.2.2 (blk + p.val) u hu.2 (by omega) (fun j hj1 hjq ⟨_, hhi⟩ => by
        have := hhi_le j hj1 hjq; omega)
    simp [h0]
  let g : ℕ → ℚ := fun u => if u < α then cNat c p (u + a - α) else 0
  have hpart2 : ∑ u ∈ Finset.range α,
      (if h : u + a - α < a then c p ⟨u + a - α, h⟩ else 0) *
        (ε ((blk + p.val + 1) * a + u) : ℚ) =
      ∑ u ∈ Finset.range a, g u * (ε ((blk + p.val + 1) * a + u) : ℚ) := by
    rw [← Finset.sum_subset (s₁ := Finset.range α) (s₂ := Finset.range a)
      (by intro u hu; rw [Finset.mem_range] at hu ⊢; omega)
      (fun u _ hnot => by rw [Finset.mem_range] at hnot; simp [g, hnot])]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [Finset.mem_range] at hu
    simp only [g, hu, ↓reduceIte, cNat]
    rfl
  rw [hpart1, zero_add, hpart2,
    qBand_block_sum_decomp K d q hq hd_lo hd_hi hK ε hqb (blk + p.val + 1) g]
  have hg0 : g 0 = cNat c p (a - α) := by
    have h0 : 0 < α := by omega
    simp [g, h0]
  rw [hg0, Finset.sum_add_distrib]
  have hconst : ∑ j ∈ Finset.Ico 1 q, g (qBandLo K d q j) =
      ∑ j ∈ Finset.Ico 1 q, cNat c p (qBandLo K d q j + a - α) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    have := hband_lt j hj.1 hj.2; have := hhi_le j hj.1 hj.2
    simp only [g, show qBandLo K d q j < α by omega, ↓reduceIte]
  have hfree : ∑ j ∈ Finset.Ico 1 q, ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
      (g u - g (qBandLo K d q j)) * (ε ((blk + p.val + 1) * a + u) : ℚ) =
      ∑ j ∈ Finset.Ico 1 q, ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
        (cNat c p (u + a - α) - cNat c p (qBandLo K d q j + a - α)) *
        (ε ((blk + p.val + 1) * a + u) : ℚ) := by
    refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun u hu => ?_))
    rw [Finset.mem_Ico] at hj; rw [Finset.mem_Ioc] at hu
    have := hband_lt j hj.1 hj.2; have := hhi_le j hj.1 hj.2
    simp only [g, show u < α by omega, show qBandLo K d q j < α by omega, ↓reduceIte]
  rw [hconst, hfree]
  ring

/-- Pure shift-0 `(ND_q)` extraction: if `α ≤ K` and `evalQBandC ... blk α = C` for all `blk`,
then the constant term equals `C` and `cNat c p (u - α) = cNat c p (lo j - α)` for all `u ∈ (lo j, hi j]`. -/
private lemma evalQBandC_pure_shift0_eq_const (K d q P Q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (hND0 : (augmentedQBandHankel K d q P Q 0 ε).rank =
      P * (qBandFreeOffsets K d q).card + 1)
    (c : Fin P → Fin (q * K + d) → ℚ) (α : ℕ) (hα : α ≤ K) (C : ℚ)
    (heval : ∀ blk : Fin Q, evalQBandC K d q P ε c blk.val α = C) :
    (∑ p : Fin P,
      (cNat c p (if α = 0 then 0 else q * K + d - α) +
       ∑ j ∈ Finset.Ico 1 q, cNat c p (qBandLo K d q j - α))) = C ∧
    (∀ p : Fin P, ∀ j, 1 ≤ j → j < q →
      ∀ u, qBandLo K d q j < u → u ≤ qBandHi K d q j →
        cNat c p (u - α) = cNat c p (qBandLo K d q j - α)) := by
  have hlin : ∀ blk : Fin Q,
      ((∑ p : Fin P,
        (cNat c p (if α = 0 then 0 else q * K + d - α) +
         ∑ j ∈ Finset.Ico 1 q, cNat c p (qBandLo K d q j - α))) - C) +
      ∑ p : Fin P, ∑ j ∈ Finset.Ico 1 q,
        ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (cNat c p (u - α) - cNat c p (qBandLo K d q j - α)) *
          (ε ((blk.val + p.val + 0) * (q * K + d) + u) : ℚ) = 0 := by
    intro blk
    have h := evalQBandC_pure_shift0 K d q P hq hd_lo hd_hi hK ε hqb c blk.val α hα
    have hC := heval blk
    linarith
  obtain ⟨hγ, hf⟩ := qBand_ND_of_band_sum K d q P Q 0 hq hd_lo hd_hi hK ε hND0 _ _ hlin
  exact ⟨by linarith, fun p j hj1 hjq u hu1 hu2 => by
    have := hf p j hj1 hjq u hu1 hu2; linarith⟩

/-- Pure shift-1 `(ND_q)` extraction: if `a - K < α < a` and `evalQBandC ... blk α = C` for all
`blk`, then the constant term equals `C` and `cNat c p (u + a - α) = cNat c p (lo j + a - α)`. -/
private lemma evalQBandC_pure_shift1_eq_const (K d q P Q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (hND1 : (augmentedQBandHankel K d q P Q 1 ε).rank =
      P * (qBandFreeOffsets K d q).card + 1)
    (c : Fin P → Fin (q * K + d) → ℚ) (α : ℕ)
    (hα_lo : q * K + d - K < α) (hα_hi : α < q * K + d) (C : ℚ)
    (heval : ∀ blk : Fin Q, evalQBandC K d q P ε c blk.val α = C) :
    (∑ p : Fin P,
      (cNat c p (q * K + d - α) +
       ∑ j ∈ Finset.Ico 1 q, cNat c p (qBandLo K d q j + (q * K + d) - α))) = C ∧
    (∀ p : Fin P, ∀ j, 1 ≤ j → j < q →
      ∀ u, qBandLo K d q j < u → u ≤ qBandHi K d q j →
        cNat c p (u + (q * K + d) - α) = cNat c p (qBandLo K d q j + (q * K + d) - α)) := by
  have hlin : ∀ blk : Fin Q,
      ((∑ p : Fin P,
        (cNat c p (q * K + d - α) +
         ∑ j ∈ Finset.Ico 1 q, cNat c p (qBandLo K d q j + (q * K + d) - α))) - C) +
      ∑ p : Fin P, ∑ j ∈ Finset.Ico 1 q,
        ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (cNat c p (u + (q * K + d) - α) - cNat c p (qBandLo K d q j + (q * K + d) - α)) *
          (ε ((blk.val + p.val + 1) * (q * K + d) + u) : ℚ) = 0 := by
    intro blk
    have h := evalQBandC_pure_shift1 K d q P hq hd_lo hd_hi hK ε hqb c blk.val α hα_lo hα_hi
    have hC := heval blk
    linarith
  obtain ⟨hγ, hf⟩ := qBand_ND_of_band_sum K d q P Q 1 hq hd_lo hd_hi hK ε hND1 _ _ hlin
  exact ⟨by linarith, fun p j hj1 hjq u hu1 hu2 => by
    have := hf p j hj1 hjq u hu1 hu2; linarith⟩

/-! ## Upper-Tail Indicator & Universal Block-Window Ones Count -/

/-- Upper-tail band indicator `X_α(m)`: `1` at `α = 0`, `∑_{u ∈ [α, hi j]} ε(m*a + u)` when
`α ∈ [lo j, hi j]`, and `0` when `α ∉ S`. -/
def qBandUpperTail (K d q : ℕ) (ε : ℕ → ℕ) (α m : ℕ) : ℚ :=
  if α = 0 then 1
  else ∑ j ∈ Finset.Ico 1 q,
    if qBandLo K d q j ≤ α ∧ α ≤ qBandHi K d q j then
      ∑ u ∈ Finset.Icc α (qBandHi K d q j), (ε (m * (q * K + d) + u) : ℚ)
    else 0

private lemma qBandUpperTail_eq_of_mem_band (K d q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K) (ε : ℕ → ℕ)
    (m₀ α m : ℕ) (hm1 : 1 ≤ m₀) (hmq : m₀ < q)
    (hlo : qBandLo K d q m₀ ≤ α) (hhi : α ≤ qBandHi K d q m₀) :
    qBandUpperTail K d q ε α m =
      ∑ u ∈ Finset.Icc α (qBandHi K d q m₀), (ε (m * (q * K + d) + u) : ℚ) := by
  obtain ⟨_, _, _, _, ⟨hlo1, _⟩, _, _⟩ := qBand_props K d q hq hd_lo hd_hi hK
  have hα_pos : α ≠ 0 := by
    by_cases h1 : m₀ = 1
    · subst h1; omega
    · have := qBand_mono K d q hq hd_lo hd_hi hK 1 m₀ le_rfl (by omega) hmq; omega
  simp only [qBandUpperTail, hα_pos, ↓reduceIte]
  rw [Finset.sum_eq_single m₀]
  · simp [hlo, hhi]
  · intro j hj hne
    rw [Finset.mem_Ico] at hj
    have hnot : ¬ (qBandLo K d q j ≤ α ∧ α ≤ qBandHi K d q j) := by
      intro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := qBand_mono K d q hq hd_lo hd_hi hK j m₀ hj.1 hlt hmq; omega
      · have := qBand_mono K d q hq hd_lo hd_hi hK m₀ j hm1 hgt hj.2; omega
    simp [hnot]
  · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hm1, hmq⟩) hnot

private lemma qBandUpperTail_eq_zero_of_not_support (K d q : ℕ) (ε : ℕ → ℕ)
    (α m : ℕ) (hnot : ¬ inQBandSupport K d q α) :
    qBandUpperTail K d q ε α m = 0 := by
  dsimp only [inQBandSupport] at hnot
  push Not at hnot
  simp only [qBandUpperTail, hnot.1, ↓reduceIte]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  rw [Finset.mem_Ico] at hj
  have hneg : ¬ (qBandLo K d q j ≤ α ∧ α ≤ qBandHi K d q j) := fun ⟨h1, h2⟩ =>
    by have := hnot.2 j hj.1 hj.2 h1; omega
  simp [hneg]

private lemma qBandUpperTail_eq_one_of_lo (K d q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K) (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (m₀ m : ℕ) (hm1 : 1 ≤ m₀) (hmq : m₀ < q) :
    qBandUpperTail K d q ε (qBandLo K d q m₀) m = 1 := by
  obtain ⟨hband_lt, _, _, _, _, _, _⟩ := qBand_props K d q hq hd_lo hd_hi hK
  rw [qBandUpperTail_eq_of_mem_band K d q hq hd_lo hd_hi hK ε m₀ _ m hm1 hmq le_rfl
    (le_of_lt (hband_lt m₀ hm1 hmq))]
  exact_mod_cast hqb.2.2.1 m m₀ hm1 hmq

/-- Universal window ones-count identity: for EVERY `α < a` and EVERY `m`,
`∑ δ : Fin a, ε (m * a + α + δ) = q + X_α(m) - X_α(m + 1)`. -/
private lemma qBand_window_ones_count (K d q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (m α : ℕ) (hα : α < q * K + d) :
    ∑ δ : Fin (q * K + d), (ε (m * (q * K + d) + α + δ.val) : ℚ) =
      (q : ℚ) + qBandUpperTail K d q ε α m - qBandUpperTail K d q ε α (m + 1) := by
  let a := q * K + d
  have h2K : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  obtain ⟨hband_lt, _, _, _, ⟨hlo1, _⟩, _, hband_bound⟩ := qBand_props K d q hq hd_lo hd_hi hK
  -- Express LHS via qBand_inner_sum_split with c = fun _ => 1
  have h1 : ∑ δ : Fin a, (ε (m * a + α + δ.val) : ℚ) =
      (∑ u ∈ Finset.Ico α a, (ε (m * a + u) : ℚ)) +
      (∑ u ∈ Finset.range α, (ε ((m + 1) * a + u) : ℚ)) := by
    have hs := qBand_inner_sum_split K d q ε (fun _ => 1) m α hα
    simp only [one_mul] at hs
    rw [hs]
    congr 1
    · refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [Finset.mem_Ico] at hu
      have hlt : u - α < q * K + d := by omega
      simp only [hlt, ↓reduceDIte, one_mul]; rfl
    · refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [Finset.mem_range] at hu
      have hlt : u + (q * K + d) - α < q * K + d := by omega
      simp only [hlt, ↓reduceDIte, one_mul]; rfl
  rw [h1]
  -- Helper: sum of ε over an entire block is q
  have hfull : ∀ blk : ℕ, ∑ u ∈ Finset.range a, (ε (blk * a + u) : ℚ) = (q : ℚ) := by
    intro blk
    have hd := qBand_block_sum_decomp K d q hq hd_lo hd_hi hK ε hqb blk (fun _ => 1)
    simp only [one_mul, sub_self, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, mul_one] at hd
    rw [hd]
    have : (1 : ℚ) + ((q - 1 : ℕ) : ℚ) = (q : ℚ) := by
      have hq1 : 1 + (q - 1) = q := by omega
      exact_mod_cast hq1
    exact this
  -- Rewrite Ico α a sum as (range a sum) - (range α sum)
  have hsplit_m : ∑ u ∈ Finset.Ico α a, (ε (m * a + u) : ℚ) =
      (q : ℚ) - ∑ u ∈ Finset.range α, (ε (m * a + u) : ℚ) := by
    have hadd : (∑ u ∈ Finset.range α, (ε (m * a + u) : ℚ)) +
        (∑ u ∈ Finset.Ico α a, (ε (m * a + u) : ℚ)) =
        ∑ u ∈ Finset.range a, (ε (m * a + u) : ℚ) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun u h1 h2 => by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega))]
      congr 1; ext u; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfull m] at hadd
    linarith
  rw [hsplit_m]
  -- Now it suffices to prove: for all blk,
  -- (∑ u ∈ range α, ε(blk*a + u)) + qBandUpperTail α blk = const_α (independent of blk)!
  suffices hinv : ∀ blk : ℕ,
      (∑ u ∈ Finset.range α, (ε (blk * a + u) : ℚ)) + qBandUpperTail K d q ε α blk =
      (if α = 0 then 1 else 1 + ((Finset.Ico 1 q).filter (fun j => qBandLo K d q j ≤ α)).card) by
    have hm1 := hinv m
    have hm2 := hinv (m + 1)
    linarith
  intro blk
  by_cases hα0 : α = 0
  · subst hα0; simp [qBandUpperTail]
  · simp only [hα0, ↓reduceIte]
    -- Compute ∑ u ∈ range α, ε(blk*a + u) via qBand_block_sum_decomp with g(u) = if u < α then 1 else 0
    let g : ℕ → ℚ := fun u => if u < α then 1 else 0
    have hsum_range : ∑ u ∈ Finset.range α, (ε (blk * a + u) : ℚ) =
        ∑ u ∈ Finset.range a, g u * (ε (blk * a + u) : ℚ) := by
      rw [← Finset.sum_subset (s₁ := Finset.range α) (s₂ := Finset.range a)
        (by intro u hu; rw [Finset.mem_range] at hu ⊢; omega)
        (fun u _ hnot => by rw [Finset.mem_range] at hnot; simp [g, hnot])]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [Finset.mem_range] at hu; simp [g, hu]
    rw [hsum_range, qBand_block_sum_decomp K d q hq hd_lo hd_hi hK ε hqb blk g]
    have hg0 : g 0 = 1 := by simp [g, show 0 < α by omega]
    rw [hg0]
    simp only [qBandUpperTail, hα0, ↓reduceIte, add_assoc]
    have hcard : (((Finset.Ico 1 q).filter (fun j => qBandLo K d q j ≤ α)).card : ℚ) =
        ∑ j ∈ Finset.Ico 1 q, (if qBandLo K d q j ≤ α then (1 : ℚ) else 0) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1c : ((1 + ((Finset.Ico 1 q).filter (fun j => qBandLo K d q j ≤ α)).card : ℕ) : ℚ) =
        1 + ∑ j ∈ Finset.Ico 1 q, (if qBandLo K d q j ≤ α then (1 : ℚ) else 0) := by
      push_cast; rw [hcard]
    rw [h1c]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    have hlt := hband_lt j hj.1 hj.2
    by_cases hlo : qBandLo K d q j ≤ α
    · rw [ite_pos' hlo]
      by_cases hhi : α ≤ qBandHi K d q j
      · -- α ∈ [lo j, hi j]
        rw [ite_pos' ⟨hlo, hhi⟩]
        by_cases heq : qBandLo K d q j = α
        · -- α = lo j
          have hglo : g (qBandLo K d q j) = 0 := by simp [g, heq]
          have hIoc : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
              (g u - g (qBandLo K d q j)) * (ε (blk * a + u) : ℚ) = 0 := by
            refine Finset.sum_eq_zero (fun u hu => ?_)
            rw [Finset.mem_Ioc] at hu
            have : ¬ u < α := by omega
            simp [g, this, hglo]
          rw [hIoc, hglo, add_zero, zero_add, ← heq]
          exact_mod_cast hqb.2.2.1 blk j hj.1 hj.2
        · -- lo j < α ≤ hi j
          have hglo : g (qBandLo K d q j) = 1 := by simp [g, show qBandLo K d q j < α by omega]
          rw [hglo]
          have hIoc : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
              (g u - 1) * (ε (blk * a + u) : ℚ) =
              - ∑ u ∈ Finset.Icc α (qBandHi K d q j), (ε (blk * a + u) : ℚ) := by
            rw [← Finset.sum_neg_distrib]
            have hsub : Finset.Icc α (qBandHi K d q j) ⊆
                Finset.Ioc (qBandLo K d q j) (qBandHi K d q j) := by
              intro u hu; rw [Finset.mem_Icc] at hu; rw [Finset.mem_Ioc]; omega
            rw [← Finset.sum_subset hsub (fun u hu hnot => by
              rw [Finset.mem_Ioc] at hu; rw [Finset.mem_Icc] at hnot
              have hlt_u : u < α := by omega
              simp [g, hlt_u])]
            refine Finset.sum_congr rfl (fun u hu => ?_)
            rw [Finset.mem_Icc] at hu
            have hge_u : ¬ u < α := by omega
            simp [g, hge_u]
          rw [hIoc]; ring
      · -- hi j < α
        have hnot : ¬ (qBandLo K d q j ≤ α ∧ α ≤ qBandHi K d q j) := fun h => hhi h.2
        rw [ite_neg' hnot, add_zero]
        have hglo : g (qBandLo K d q j) = 1 := by simp [g, show qBandLo K d q j < α by omega]
        have hIoc : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
            (g u - g (qBandLo K d q j)) * (ε (blk * a + u) : ℚ) = 0 := by
          refine Finset.sum_eq_zero (fun u hu => ?_)
          rw [Finset.mem_Ioc] at hu
          have hgu : g u = 1 := by simp [g, show u < α by omega]
          rw [hgu, hglo, sub_self, zero_mul]
        rw [hIoc, hglo, add_zero]
    · -- α < lo j
      rw [ite_neg' hlo]
      have hnot : ¬ (qBandLo K d q j ≤ α ∧ α ≤ qBandHi K d q j) := fun h => hlo h.1
      rw [ite_neg' hnot, add_zero]
      have hglo : g (qBandLo K d q j) = 0 := by simp [g, show ¬ qBandLo K d q j < α by omega]
      have hIoc : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (g u - g (qBandLo K d q j)) * (ε (blk * a + u) : ℚ) = 0 := by
        refine Finset.sum_eq_zero (fun u hu => ?_)
        rw [Finset.mem_Ioc] at hu
        have hgu : g u = 0 := by simp [g, show ¬ u < α by omega]
        rw [hgu, hglo, sub_self, zero_mul]
      rw [hIoc, hglo, add_zero]

/-! ## Target 2: Full 3-Window `{0, D + 1, D + 2}` Mayer–Vietoris Gluing (`q_band_codim_le_one`) -/

/-- Step 0 avoidance facts for `β ∈ {0, D + 1, D + 2}` when `2 * D + 2 ≤ K`. -/
private lemma qBand_avoidance_facts (K d q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : 2 * min d (q - d) + 2 ≤ K) :
    let D := min d (q - d)
    let a := q * K + d
    (∀ α < a, ¬ (inQBandSupport K d q α ∧ inQBandSupport K d q ((α + D + 1) % a))) ∧
    (¬ inQBandSupport K d q 1 ∧ ¬ inQBandSupport K d q ((1 + D + 1) % a)) ∧
    (¬ inQBandSupport K d q ((0 + D + 2) % a)) ∧
    (¬ inQBandSupport K d q (a - 1) ∧ ¬ inQBandSupport K d q (((a - 1) + D + 2) % a)) ∧
    (¬ inQBandSupport K d q ((K + D + 1) % a) ∧ ¬ inQBandSupport K d q ((K + D + 2) % a)) ∧
    (∀ α ≤ K, α ≠ 0 → α ≠ K - D - 1 → α ≠ K - D → α ≠ K →
      ¬ inQBandSupport K d q α ∧ ¬ inQBandSupport K d q ((α + D + 1) % a)) ∧
    (∀ α, a - K < α → α < a → α ≠ a - D - 1 →
      ¬ inQBandSupport K d q α ∧ ¬ inQBandSupport K d q ((α + D + 1) % a)) := by
  let D := min d (q - d)
  let a := q * K + d
  have hD_pos : 1 ≤ D := by omega
  have hK_lo : D + 1 ≤ K := by omega
  have h2K : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  obtain ⟨hband_lt, hband_w, hband_gap, _, ⟨hlo1, hhi1⟩, ⟨hloq1, hhiq1⟩, hband_bound⟩ :=
    qBand_props K d q hq hd_lo hd_hi hK_lo
  have hlo_ge_K : ∀ j, 1 ≤ j → j < q → K ≤ qBandLo K d q j := by
    intro j hj1 hjq
    by_cases h1 : j = 1
    · subst h1; omega
    · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 j le_rfl (by omega) hjq; omega
  have hhi_le : ∀ j, 1 ≤ j → j < q → qBandHi K d q j ≤ a - K := by
    intro j hj1 hjq
    by_cases h1 : j = q - 1
    · subst h1; omega
    · have := qBand_mono K d q hq hd_lo hd_hi hK_lo j (q - 1) hj1 (by omega) (by omega)
      have := hband_lt (q - 1) (by omega) (by omega); omega
  -- Helper: r ∈ (0, K) is not in S
  have hnot_lt_K : ∀ r, 0 < r → r < K → ¬ inQBandSupport K d q r := by
    intro r hr0 hrK hS
    rcases hS with rfl | ⟨j, hj1, hjq, hlo, _⟩
    · omega
    · have := hlo_ge_K j hj1 hjq; omega
  -- Helper: r ∈ (a - K, a) is not in S
  have hnot_gt_aK : ∀ r, a - K < r → r < a → ¬ inQBandSupport K d q r := by
    intro r hr1 hr2 hS
    rcases hS with rfl | ⟨j, hj1, hjq, _, hhi⟩
    · omega
    · have := hhi_le j hj1 hjq; omega
  -- Helper: r ∈ (K + 1, 2K) is not in S
  have hnot_K1_2K : ∀ r, K + 1 < r → r < 2 * K → ¬ inQBandSupport K d q r := by
    intro r hr1 hr2 hS
    rcases hS with rfl | ⟨j, hj1, hjq, hlo, hhi⟩
    · omega
    · by_cases h1 : j = 1
      · subst h1; omega
      · have hlo2 : 2 * K ≤ qBandLo K d q j := by
          simp only [qBandLo]
          have : 2 * K ≤ j * K := Nat.mul_le_mul_right K (by omega)
          omega
        omega
  -- Fact 1: F_0 ∩ F_{D+1} = ∅
  have hf1 : ∀ α < a, ¬ (inQBandSupport K d q α ∧ inQBandSupport K d q ((α + D + 1) % a)) := by
    intro α hα ⟨hS0, hS1⟩
    rcases hS0 with rfl | ⟨j, hj1, hjq, hlo, hhi⟩
    · have hmod : (0 + D + 1) % a = D + 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hS1
      exact hnot_lt_K (D + 1) (by omega) (by omega) hS1
    · have hhi_j := hhi_le j hj1 hjq
      have hmod : (α + D + 1) % a = α + D + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hS1
      rcases hS1 with h0 | ⟨j', hj1', hjq', hlo', hhi'⟩
      · omega
      · have hw := hband_w j hj1 hjq
        have hgt_hi : qBandHi K d q j < α + D + 1 := by omega
        by_cases hjlast : j = q - 1
        · subst hjlast
          have hhi_j' := hhi_le j' hj1' hjq'
          omega
        · have hgap := hband_gap j hj1 (by omega)
          have hlt_lo : α + D + 1 < qBandLo K d q (j + 1) := by omega
          by_cases hle_j : j' ≤ j
          · have hhi_le' : qBandHi K d q j' ≤ qBandHi K d q j := by
              by_cases heq : j' = j
              · subst heq; exact le_rfl
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo j' j hj1' (by omega) hjq
                have := hband_lt j hj1 hjq; omega
            omega
          · have hlo_ge' : qBandLo K d q (j + 1) ≤ qBandLo K d q j' := by
              by_cases heq : j' = j + 1
              · subst heq; exact le_rfl
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (j + 1) j' (by omega) (by omega) hjq'
                have := hband_lt (j + 1) (by omega) (by omega); omega
            omega
  -- Fact 2: 1 ∉ F_0 ∪ F_{D+1}
  have hf2 : ¬ inQBandSupport K d q 1 ∧ ¬ inQBandSupport K d q ((1 + D + 1) % a) := by
    refine ⟨hnot_lt_K 1 (by omega) (by omega), ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hnot_lt_K (1 + D + 1) (by omega) (by omega)
  -- Fact 3: 0 ∉ F_{D+2}
  have hf3 : ¬ inQBandSupport K d q ((0 + D + 2) % a) := by
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hnot_lt_K (0 + D + 2) (by omega) (by omega)
  -- Fact 4: a - 1 ∉ F_0 ∪ F_{D+2}
  have hf4 : ¬ inQBandSupport K d q (a - 1) ∧ ¬ inQBandSupport K d q (((a - 1) + D + 2) % a) := by
    refine ⟨hnot_gt_aK (a - 1) (by omega) (by omega), ?_⟩
    have hmod : ((a - 1) + D + 2) % a = D + 1 := by
      have : (a - 1) + D + 2 = (D + 1) + a := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    exact hnot_lt_K (D + 1) (by omega) (by omega)
  -- Fact 5: K ∉ F_{D+1} ∪ F_{D+2}
  have hf5 : ¬ inQBandSupport K d q ((K + D + 1) % a) ∧
      ¬ inQBandSupport K d q ((K + D + 2) % a) := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨hnot_K1_2K (K + D + 1) (by omega) (by omega),
           hnot_K1_2K (K + D + 2) (by omega) (by omega)⟩
  -- Fact 6: pure shift-0 avoidance
  have hf6 : ∀ α ≤ K, α ≠ 0 → α ≠ K - D - 1 → α ≠ K - D → α ≠ K →
      ¬ inQBandSupport K d q α ∧ ¬ inQBandSupport K d q ((α + D + 1) % a) := by
    intro α hα h0 h1 h2 hK_ne
    refine ⟨hnot_lt_K α (by omega) (by omega), ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    by_cases hlt : α + D + 1 < K
    · exact hnot_lt_K (α + D + 1) (by omega) hlt
    · exact hnot_K1_2K (α + D + 1) (by omega) (by omega)
  -- Fact 7: pure shift-1 avoidance
  have hf7 : ∀ α, a - K < α → α < a → α ≠ a - D - 1 →
      ¬ inQBandSupport K d q α ∧ ¬ inQBandSupport K d q ((α + D + 1) % a) := by
    intro α hlo hhi hne
    refine ⟨hnot_gt_aK α hlo hhi, ?_⟩
    by_cases hlt : α + D + 1 < a
    · rw [Nat.mod_eq_of_lt hlt]
      exact hnot_gt_aK (α + D + 1) (by omega) hlt
    · have hmod : (α + D + 1) % a = α + D + 1 - a := by
        have h1 : α + D + 1 = (α + D + 1 - a) + a := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      exact hnot_lt_K (α + D + 1 - a) (by omega) (by omega)
  exact ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩

/-- Cut set `E_0` for `Δ_0 = c_0 - c_base`. -/
def qBandCutE0 (K d q : ℕ) : Finset ℕ :=
  if min d (q - d) = 1 then
    insert 0 ((Finset.Ico 1 q).image (qBandLo K d q))
  else
    {0, K, q * K + d - K - 1}

/-- Cut set `E_{D+1}` for `Δ_{D+1} = c_{D+1} - c_base`. -/
def qBandCutED1 (K d q : ℕ) : Finset ℕ :=
  if min d (q - d) = 1 then
    insert 1 (insert 2 ((Finset.Ico 1 q).image (fun j => qBandLo K d q j + 2)))
  else
    {min d (q - d), min d (q - d) + 1, K + min d (q - d) + 1, q * K + d - K + min d (q - d)}

/-- Helper: if `f : ℕ → ℚ` has `f r = f (r + 1)` on `[r₁, r₂)`, then `f r₁ = f r₂`. -/
private lemma eq_of_step_eq (f : ℕ → ℚ) (r₁ r₂ : ℕ) (hle : r₁ ≤ r₂)
    (hstep : ∀ r, r₁ ≤ r → r < r₂ → f r = f (r + 1)) : f r₁ = f r₂ := by
  induction r₂ with
  | zero =>
    have : r₁ = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases h : r₁ ≤ m
    · rw [ih h (fun r h1 h2 => hstep r h1 (by omega)), hstep m h (by omega)]
    · have : r₁ = m + 1 := by omega
      subst this; rfl

/-- Helper: finding the band index `m ∈ [1, q - 2]` with `lo m < r ≤ lo (m + 1)` for
`K < r < lo (q - 1)`. -/
private lemma qBand_find_interval (K d q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K) (r : ℕ)
    (hr_lo : K < r) (hr_hi : r < qBandLo K d q (q - 1)) :
    ∃ m, 1 ≤ m ∧ m + 1 < q ∧ qBandLo K d q m < r ∧ r ≤ qBandLo K d q (m + 1) := by
  obtain ⟨hband_lt, _, _, _, ⟨hlo1, _⟩, _, _⟩ := qBand_props K d q hq hd_lo hd_hi hK
  have hex : ∃ k, 1 ≤ k ∧ k < q ∧ r ≤ qBandLo K d q k :=
    ⟨q - 1, by omega, by omega, le_of_lt hr_hi⟩
  let k₀ := Nat.find hex
  have hk₀ := Nat.find_spec hex
  have hk₀_gt1 : 1 < k₀ := by
    by_contra hle
    have hk1 : k₀ = 1 := by omega
    have hspec : r ≤ qBandLo K d q k₀ := hk₀.2.2
    rw [hk1, hlo1] at hspec
    omega
  refine ⟨k₀ - 1, by omega, by omega, ?_, ?_⟩
  · by_contra hle
    have hlt : k₀ - 1 < k₀ := by omega
    have hnot := Nat.find_min hex hlt
    exact hnot ⟨by omega, by omega, by omega⟩
  · have : k₀ - 1 + 1 = k₀ := by omega
    rw [this]; exact hk₀.2.2

/-- Edge-constancy outside `E_0 ∪ E_{D+1}`: if `evalQBandC Δ blk α = 0` for all `α ∉ F_0 ∪ F_{D+1}`,
then `cNat Δ p r = cNat Δ p (r + 1)` for every `r < a - 1` outside `E_0 ∪ E_{D+1}`. -/
private lemma qBand_edge_const_outside_cuts (K d q P Q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : 2 * min d (q - d) + 2 ≤ K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (hND0 : (augmentedQBandHankel K d q P Q 0 ε).rank =
      P * (qBandFreeOffsets K d q).card + 1)
    (hND1 : (augmentedQBandHankel K d q P Q 1 ε).rank =
      P * (qBandFreeOffsets K d q).card + 1)
    (Δ : Fin P → Fin (q * K + d) → ℚ)
    (hzero : ∀ α < q * K + d, ¬ inQBandSupport K d q α →
      ¬ inQBandSupport K d q ((α + min d (q - d) + 1) % (q * K + d)) →
      ∀ blk : Fin Q, evalQBandC K d q P ε Δ blk.val α = 0)
    (p : Fin P) (r : ℕ) (hr : r < q * K + d - 1)
    (hrE0 : r ∉ qBandCutE0 K d q) (hrED1 : r ∉ qBandCutED1 K d q) :
    cNat Δ p r = cNat Δ p (r + 1) := by
  let D := min d (q - d)
  let a := q * K + d
  have hD_pos : 1 ≤ D := by omega
  have hK_lo : D + 1 ≤ K := by omega
  have h2K : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  obtain ⟨hband_lt, _, _, _, ⟨hlo1, hhi1⟩, ⟨hloq1, hhiq1⟩, _⟩ :=
    qBand_props K d q hq hd_lo hd_hi hK_lo
  obtain ⟨_, _, _, _, _, hshift0_av, hshift1_av⟩ :=
    qBand_avoidance_facts K d q hq hd_lo hd_hi hK
  -- Helper: pure shift-0 witness
  have use_s0 : ∀ (α j u : ℕ), α ≤ K → α ≠ 0 → α ≠ K - D - 1 → α ≠ K - D → α ≠ K →
      1 ≤ j → j < q → qBandLo K d q j ≤ u → u < qBandHi K d q j →
      u = r + α → cNat Δ p r = cNat Δ p (r + 1) := by
    intro α j u hα h0 h1 h2 hKn hj1 hjq hulo huhi hu_eq
    have hav := hshift0_av α hα h0 h1 h2 hKn
    have hev := hzero α (by omega) hav.1 hav.2
    have hrel := (evalQBandC_pure_shift0_eq_const K d q P Q hq hd_lo hd_hi hK_lo ε hqb hND0
      Δ α hα 0 hev).2 p j hj1 hjq
    have h_u1 := hrel (u + 1) (by omega) (by omega)
    have h_u : cNat Δ p (u - α) = cNat Δ p (qBandLo K d q j - α) := by
      by_cases heq : u = qBandLo K d q j
      · rw [heq]
      · exact hrel u (by omega) (by omega)
    have hr1 : u - α = r := by omega
    have hr2 : u + 1 - α = r + 1 := by omega
    calc cNat Δ p r = cNat Δ p (u - α) := by rw [hr1]
      _ = cNat Δ p (u + 1 - α) := by rw [h_u, h_u1]
      _ = cNat Δ p (r + 1) := by rw [hr2]
  -- Helper: pure shift-1 witness
  have use_s1 : ∀ (α j u : ℕ), a - K < α → α < a → α ≠ a - D - 1 →
      1 ≤ j → j < q → qBandLo K d q j ≤ u → u < qBandHi K d q j →
      a + u = r + α → cNat Δ p r = cNat Δ p (r + 1) := by
    intro α j u hlo hhi hne hj1 hjq hulo huhi hu_eq
    have hav := hshift1_av α hlo hhi hne
    have hev := hzero α hhi hav.1 hav.2
    have hrel := (evalQBandC_pure_shift1_eq_const K d q P Q hq hd_lo hd_hi hK_lo ε hqb hND1
      Δ α hlo hhi 0 hev).2 p j hj1 hjq
    have h_u1 := hrel (u + 1) (by omega) (by omega)
    have h_u : cNat Δ p (u + a - α) = cNat Δ p (qBandLo K d q j + a - α) := by
      by_cases heq : u = qBandLo K d q j
      · rw [heq]
      · exact hrel u (by omega) (by omega)
    have hr1 : u + a - α = r := by omega
    have hr2 : u + 1 + a - α = r + 1 := by omega
    calc cNat Δ p r = cNat Δ p (u + a - α) := by rw [hr1]
      _ = cNat Δ p (u + 1 + a - α) := by rw [h_u, h_u1]
      _ = cNat Δ p (r + 1) := by rw [hr2]
  -- Split on D = 1 vs D ≥ 2
  by_cases hD1 : min d (q - d) = 1
  · -- D = 1 case
    simp only [qBandCutE0, qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
      Finset.mem_Ico, not_or, not_exists, not_and] at hrE0 hrED1
    have hr_ne0 : r ≠ 0 := hrE0.1
    have hr_ne_lo : ∀ j, 1 ≤ j → j < q → qBandLo K d q j ≠ r := fun j hj1 hjq =>
      hrE0.2 j ⟨hj1, hjq⟩
    have hr_ne1 : r ≠ 1 := hrED1.1
    have hr_ne2 : r ≠ 2 := hrED1.2.1
    have hr_ne_lo2 : ∀ j, 1 ≤ j → j < q → qBandLo K d q j + 2 ≠ r := fun j hj1 hjq =>
      hrED1.2.2 j ⟨hj1, hjq⟩
    by_cases hrK : r < K
    · -- Branch 1: 3 ≤ r < K
      exact use_s0 (K - r) 1 K (by omega) (by omega) (by omega) (by omega) (by omega)
        le_rfl (by omega) (by omega) (by omega) (by omega)
    · by_cases hr_mid : r < qBandLo K d q (q - 1)
      · -- Branch 2: K < r < lo (q - 1)
        have hr_gtK : K < r := by
          have := hr_ne_lo 1 le_rfl (by omega); omega
        obtain ⟨m, hm1, hmq, hmlo, hmhi⟩ := qBand_find_interval K d q hq hd_lo hd_hi hK_lo r hr_gtK hr_mid
        have hm_lt : r < qBandLo K d q (m + 1) := by
          have := hr_ne_lo (m + 1) (by omega) hmq; omega
        have hstep_lo : qBandLo K d q (m + 1) ≤ qBandLo K d q m + K + 1 := by
          simp only [qBandLo]
          have : (m + 1) * K = m * K + K := by ring
          omega
        by_cases hlt_s1 : r < qBandLo K d q m + K
        · have hne2 := hr_ne_lo2 m hm1 (by omega)
          exact use_s1 (a + qBandLo K d q m - r) m (qBandLo K d q m)
            (by omega) (by omega) (by omega) hm1 (by omega) le_rfl (hband_lt m hm1 (by omega))
            (by omega)
        · -- r = lo (m + 1) - 1
          exact use_s0 1 (m + 1) (qBandLo K d q (m + 1))
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) hmq le_rfl (hband_lt (m + 1) (by omega) hmq) (by omega)
      · -- Branch 3: lo (q - 1) < r < a - 1
        have hne_lo := hr_ne_lo (q - 1) (by omega) (by omega)
        have hne_lo2 := hr_ne_lo2 (q - 1) (by omega) (by omega)
        exact use_s1 (a + qBandLo K d q (q - 1) - r) (q - 1) (qBandLo K d q (q - 1))
          (by omega) (by omega) (by omega) (by omega) (by omega)
          le_rfl (hband_lt (q - 1) (by omega) (by omega)) (by omega)
  · -- D ≥ 2 case
    have hD2 : 2 ≤ D := by omega
    simp only [qBandCutE0, qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hrE0 hrED1
    -- Middle band width ≥ 2 for 2 ≤ m ≤ q - 2
    have hmid_w2 : ∀ m, 2 ≤ m → m + 1 < q → qBandLo K d q m + 2 ≤ qBandHi K d q m := by
      intro m hm2 hmq; simp only [qBandLo, qBandHi]; omega
    by_cases hrK : r < K
    · -- Branch 1: 1 ≤ r < K, r ∉ {D, D + 1}
      exact use_s0 (K - r) 1 K (by omega) (by omega) (by omega) (by omega) (by omega)
        le_rfl (by omega) (by omega) (by omega) (by omega)
    · by_cases hr_mid : r < qBandLo K d q (q - 1)
      · -- Branch 2: K < r < a - K - 1, r ≠ K + D + 1
        have hr_gtK : K < r := by omega
        obtain ⟨m, hm1, hmq, hmlo, hmhi⟩ := qBand_find_interval K d q hq hd_lo hd_hi hK_lo r hr_gtK hr_mid
        have hstep_lo : qBandLo K d q (m + 1) ≤ qBandLo K d q m + K + 1 := by
          simp only [qBandLo]
          have : (m + 1) * K = m * K + K := by ring
          omega
        by_cases hlt_s1 : r < qBandLo K d q m + K
        · by_cases hne : r ≠ qBandLo K d q m + D + 1
          · exact use_s1 (a + qBandLo K d q m - r) m (qBandLo K d q m)
              (by omega) (by omega) (by omega) hm1 (by omega) le_rfl (hband_lt m hm1 (by omega))
              (by omega)
          · push Not at hne
            have hm2 : 2 ≤ m := by
              by_contra hlt2
              have hm_eq : m = 1 := by omega
              rw [hm_eq, hlo1] at hne
              exact hrED1.2.2.1 hne
            have hw2 := hmid_w2 m hm2 hmq
            exact use_s1 (a + (qBandLo K d q m + 1) - r) m (qBandLo K d q m + 1)
              (by omega) (by omega) (by omega) hm1 (by omega) (by omega) (by omega) (by omega)
        · -- lo m + K ≤ r ≤ lo (m + 1)
          by_cases heq : r = qBandLo K d q (m + 1)
          · have hm1_lt : m + 1 + 1 < q := by
              by_contra hge
              have : m + 1 = q - 1 := by omega
              rw [this] at heq; omega
            have hw2 := hmid_w2 (m + 1) (by omega) hm1_lt
            exact use_s0 1 (m + 1) (qBandLo K d q (m + 1) + 1)
              (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) hmq (by omega) (by omega) (by omega)
          · exact use_s0 1 (m + 1) (qBandLo K d q (m + 1))
              (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) hmq le_rfl (hband_lt (m + 1) (by omega) hmq) (by omega)
      · -- Branch 3: a - K ≤ r < a - 1, r ≠ a - K + D
        exact use_s1 (a + qBandLo K d q (q - 1) - r) (q - 1) (qBandLo K d q (q - 1))
          (by omega) (by omega) (by omega) (by omega) (by omega)
          le_rfl (hband_lt (q - 1) (by omega) (by omega)) (by omega)

set_option maxHeartbeats 400000 in
/-- Step 1 evaluation: if `Δ_0` only jumps at `E_0`, then `evalQBandC Δ_0 blk α` is a constant `C`
independent of `blk` AND `α` for all `α < a` with `α ∉ S` (equal to `evalQBandC Δ_0 0 1`). -/
private lemma qBand_step1_eval_delta0 (K d q P : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : 2 * min d (q - d) + 2 ≤ K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (Δ0 : Fin P → Fin (q * K + d) → ℚ)
    (hcut0 : ∀ p : Fin P, ∀ r < q * K + d - 1, r ∉ qBandCutE0 K d q →
      cNat Δ0 p r = cNat Δ0 p (r + 1))
    (blk α : ℕ) (hα_lt : α < q * K + d) (hα_notS : ¬ inQBandSupport K d q α) :
    evalQBandC K d q P ε Δ0 blk α =
      ∑ p : Fin P, (cNat Δ0 p (q * K + d - 1) +
        ∑ j ∈ Finset.Ico 1 q, cNat Δ0 p (qBandLo K d q j - 1)) := by
  let D := min d (q - d)
  let a := q * K + d
  have hD_pos : 1 ≤ D := by omega
  have hK_lo : D + 1 ≤ K := by omega
  have h2K : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  obtain ⟨hband_lt, hband_w, _, hband_disj, ⟨hlo1, hhi1⟩, ⟨hloq1, hhiq1⟩, hband_bound⟩ :=
    qBand_props K d q hq hd_lo hd_hi hK_lo
  have hα_pos : 0 < α := by
    by_contra h0; exact hα_notS (Or.inl (by omega))
  -- Expand evalQBandC directly per p via qBand_inner_sum_split + qBand_block_sum_decomp
  dsimp only [evalQBandC]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [qBand_inner_sum_split K d q ε (Δ0 p) (blk + p.val) α hα_lt]
  -- Define g_L(u) = if α ≤ u then cNat Δ0 p (u - α) else 0
  -- and g_R(u) = if u < α then cNat Δ0 p (u + a - α) else 0
  let gL : ℕ → ℚ := fun u => if α ≤ u then cNat Δ0 p (u - α) else 0
  let gR : ℕ → ℚ := fun u => if u < α then cNat Δ0 p (u + a - α) else 0
  have hp1 : ∑ u ∈ Finset.Ico α a,
      (if h : u - α < a then Δ0 p ⟨u - α, h⟩ else 0) * (ε ((blk + p.val) * a + u) : ℚ) =
      ∑ u ∈ Finset.range a, gL u * (ε ((blk + p.val) * a + u) : ℚ) := by
    rw [← Finset.sum_subset (s₁ := Finset.Ico α a) (s₂ := Finset.range a)
      (by intro u hu; rw [Finset.mem_Ico] at hu; exact Finset.mem_range.mpr hu.2)
      (fun u hu hnot => by
        rw [Finset.mem_range] at hu; rw [Finset.mem_Ico] at hnot
        simp [gL, show ¬ α ≤ u by omega])]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [Finset.mem_Ico] at hu; simp only [gL, hu.1, ↓reduceIte, cNat]; rfl
  have hp2 : ∑ u ∈ Finset.range α,
      (if h : u + a - α < a then Δ0 p ⟨u + a - α, h⟩ else 0) *
        (ε ((blk + p.val + 1) * a + u) : ℚ) =
      ∑ u ∈ Finset.range a, gR u * (ε ((blk + p.val + 1) * a + u) : ℚ) := by
    rw [← Finset.sum_subset (s₁ := Finset.range α) (s₂ := Finset.range a)
      (by intro u hu; rw [Finset.mem_range] at hu ⊢; omega)
      (fun u _ hnot => by rw [Finset.mem_range] at hnot; simp [gR, hnot])]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [Finset.mem_range] at hu; simp only [gR, hu, ↓reduceIte, cNat]; rfl
  rw [hp1, hp2,
    qBand_block_sum_decomp K d q hq hd_lo hd_hi hK_lo ε hqb (blk + p.val) gL,
    qBand_block_sum_decomp K d q hq hd_lo hd_hi hK_lo ε hqb (blk + p.val + 1) gR]
  have hgL0 : gL 0 = 0 := by simp [gL, show ¬ α ≤ 0 by omega]
  have hgR0 : gR 0 = cNat Δ0 p (a - α) := by simp [gR, hα_pos]
  -- Helper: interval constancy of cNat Δ0 p between r1 ≤ r2 < a with no cuts of E_0 in [r1, r2)
  have hconst_seg : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < a →
      (∀ r, r₁ ≤ r → r < r₂ → r ∉ qBandCutE0 K d q) →
      cNat Δ0 p r₁ = cNat Δ0 p r₂ := fun r₁ r₂ hle hlt hno =>
    eq_of_step_eq (cNat Δ0 p) r₁ r₂ hle (fun r h1 h2 => hcut0 p r (by omega) (hno r h1 h2))
  -- For each band j, since α ∉ S, either α < lo j (gR = 0, gL constant on [lo j, hi j])
  -- or hi j < α (gL = 0, gR constant on [lo j, hi j])!
  have hband_each : ∀ j, 1 ≤ j → j < q →
      (gL (qBandLo K d q j) + ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
        (gL u - gL (qBandLo K d q j)) * (ε ((blk + p.val) * a + u) : ℚ)) +
      (gR (qBandLo K d q j) + ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
        (gR u - gR (qBandLo K d q j)) * (ε ((blk + p.val + 1) * a + u) : ℚ)) =
      if α < qBandLo K d q j then cNat Δ0 p (qBandLo K d q j - α)
      else cNat Δ0 p (qBandLo K d q j + a - α) := by
    intro j hj1 hjq
    have hlt_j := hband_lt j hj1 hjq
    have hbd_j := hband_bound j hj1 hjq
    have hnot_in : ¬ (qBandLo K d q j ≤ α ∧ α ≤ qBandHi K d q j) := fun h =>
      hα_notS (Or.inr ⟨j, hj1, hjq, h.1, h.2⟩)
    by_cases hlt_lo : α < qBandLo K d q j
    · rw [ite_pos' hlt_lo]
      have hR_zero : gR (qBandLo K d q j) = 0 ∧
          ∀ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j), gR u = 0 := by
        refine ⟨by simp [gR, show ¬ qBandLo K d q j < α by omega], fun u hu => ?_⟩
        rw [Finset.mem_Ioc] at hu; simp [gR, show ¬ u < α by omega]
      have hL_eq : ∀ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          gL u = gL (qBandLo K d q j) := by
        intro u hu
        rw [Finset.mem_Ioc] at hu
        simp only [gL, show α ≤ u by omega, show α ≤ qBandLo K d q j by omega, ↓reduceIte]
        symm
        refine hconst_seg (qBandLo K d q j - α) (u - α) (by omega) (by omega) (fun r hr1 hr2 hmem => ?_)
        by_cases hD1 : min d (q - d) = 1
        · simp only [qBandCutE0, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
            Finset.mem_Ico] at hmem
          have hw1 : qBandHi K d q j = qBandLo K d q j + 1 := by
            simp only [qBandLo, qBandHi]
            rcases (show d = 1 ∨ d = q - 1 by omega) with hd1 | hdq1 <;> omega
          have hr_eq : r = qBandLo K d q j - α := by omega
          rcases hmem with h0 | ⟨k, ⟨hk1, hkq⟩, hk_eq⟩
          · omega
          · -- lo k = lo j - α ⇒ α = lo j - lo k ∈ S
            have hk_lt : k < j := by
              by_contra hge
              have hle : qBandLo K d q j ≤ qBandLo K d q k := by
                by_cases heq : j = k
                · subst heq; exact le_rfl
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo j k hj1 (by omega) hkq; omega
              omega
            -- α ∈ [lo (j - k), hi (j - k)]
            apply hα_notS
            right
            refine ⟨j - k, by omega, by omega, ?_, ?_⟩
            · simp only [qBandLo] at hk_eq hr_eq ⊢
              have hmul : (j - k) * K + k * K = j * K := by
                have : j - k + k = j := by omega
                calc (j - k) * K + k * K = (j - k + k) * K := by ring
                  _ = j * K := by rw [this]
              rcases (show d = 1 ∨ d = q - 1 by omega) with hd1 | hdq1 <;> omega
            · simp only [qBandLo, qBandHi] at hk_eq hr_eq ⊢
              have hmul : (j - k) * K + k * K = j * K := by
                have : j - k + k = j := by omega
                calc (j - k) * K + k * K = (j - k + k) * K := by ring
                  _ = j * K := by rw [this]
              rcases (show d = 1 ∨ d = q - 1 by omega) with hd1 | hdq1 <;> omega
        · simp only [qBandCutE0, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
          have hhi_le : qBandHi K d q j ≤ a - K := by
            by_cases heq : j = q - 1
            · subst heq; omega
            · have := qBand_mono K d q hq hd_lo hd_hi hK_lo j (q - 1) hj1 (by omega) (by omega)
              have := hband_lt (q - 1) (by omega) (by omega); omega
          rcases hmem with h0 | hK_eq | haK_eq
          · omega
          · -- r = K ⇒ lo j - K ≤ α < hi j - K
            by_cases hj_eq1 : j = 1
            · subst hj_eq1; omega
            · apply hα_notS
              right
              refine ⟨j - 1, by omega, by omega, ?_, ?_⟩
              · simp only [qBandLo] at *
                have : (j - 1) * K + K = j * K := by
                  have h1 : j - 1 + 1 = j := by omega
                  calc (j - 1) * K + K = (j - 1 + 1) * K := by ring
                    _ = j * K := by rw [h1]
                omega
              · simp only [qBandLo, qBandHi] at *
                have : (j - 1) * K + K = j * K := by
                  have h1 : j - 1 + 1 = j := by omega
                  calc (j - 1) * K + K = (j - 1 + 1) * K := by ring
                    _ = j * K := by rw [h1]
                omega
          · omega
      have hsumL : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (gL u - gL (qBandLo K d q j)) * (ε ((blk + p.val) * a + u) : ℚ) = 0 :=
        Finset.sum_eq_zero (fun u hu => by rw [hL_eq u hu, sub_self, zero_mul])
      have hsumR : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (gR u - gR (qBandLo K d q j)) * (ε ((blk + p.val + 1) * a + u) : ℚ) = 0 :=
        Finset.sum_eq_zero (fun u hu => by rw [hR_zero.2 u hu, hR_zero.1, sub_self, zero_mul])
      rw [hsumL, hsumR, hR_zero.1]
      simp [gL, show α ≤ qBandLo K d q j by omega]
    · -- hi j < α
      have hhi_lt : qBandHi K d q j < α := by omega
      rw [ite_neg' hlt_lo]
      have hL_zero : gL (qBandLo K d q j) = 0 ∧
          ∀ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j), gL u = 0 := by
        refine ⟨by simp [gL, show ¬ α ≤ qBandLo K d q j by omega], fun u hu => ?_⟩
        rw [Finset.mem_Ioc] at hu; simp [gL, show ¬ α ≤ u by omega]
      have hR_eq : ∀ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          gR u = gR (qBandLo K d q j) := by
        intro u hu
        rw [Finset.mem_Ioc] at hu
        simp only [gR, show u < α by omega, show qBandLo K d q j < α by omega, ↓reduceIte]
        symm
        refine hconst_seg (qBandLo K d q j + a - α) (u + a - α) (by omega) (by omega)
          (fun r hr1 hr2 hmem => ?_)
        by_cases hD1 : min d (q - d) = 1
        · simp only [qBandCutE0, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
            Finset.mem_Ico] at hmem
          have hw1 : qBandHi K d q j = qBandLo K d q j + 1 := by
            simp only [qBandLo, qBandHi]
            rcases (show d = 1 ∨ d = q - 1 by omega) with hd1 | hdq1 <;> omega
          have hr_eq : r = qBandLo K d q j + a - α := by omega
          rcases hmem with h0 | ⟨k, ⟨hk1, hkq⟩, hk_eq⟩
          · omega
          · -- lo k = lo j + a - α ⇒ α = lo j + a - lo k ∈ [lo (q + j - k), hi (q + j - k)]
            have hj_lt : j < k := by
              by_contra hle
              have : qBandLo K d q k ≤ qBandLo K d q j := by
                by_cases heq : k = j
                · subst heq; exact le_rfl
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo k j hk1 (by omega) hjq
                  have := hband_lt k hk1 hkq; omega
              omega
            apply hα_notS
            right
            refine ⟨q + j - k, by omega, by omega, ?_, ?_⟩
            · simp only [qBandLo] at hk_eq hr_eq ⊢
              have hmul : (q + j - k) * K + k * K = q * K + j * K := by
                have : q + j - k + k = q + j := by omega
                calc (q + j - k) * K + k * K = (q + j - k + k) * K := by ring
                  _ = (q + j) * K := by rw [this]
                  _ = q * K + j * K := by ring
              rcases (show d = 1 ∨ d = q - 1 by omega) with hd1 | hdq1 <;> omega
            · simp only [qBandLo, qBandHi] at hk_eq hr_eq ⊢
              have hmul : (q + j - k) * K + k * K = q * K + j * K := by
                have : q + j - k + k = q + j := by omega
                calc (q + j - k) * K + k * K = (q + j - k + k) * K := by ring
                  _ = (q + j) * K := by rw [this]
                  _ = q * K + j * K := by ring
              rcases (show d = 1 ∨ d = q - 1 by omega) with hd1 | hdq1 <;> omega
        · simp only [qBandCutE0, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
          have hlo_ge : K ≤ qBandLo K d q j := by
            by_cases h1 : j = 1
            · subst h1; omega
            · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 j le_rfl (by omega) hjq; omega
          rcases hmem with h0 | hK_eq | haK_eq
          · omega
          · omega
          · -- r = a - K - 1 ⇒ lo j + K < α ≤ hi j + K
            by_cases hjlast : j = q - 1
            · subst hjlast; omega
            · apply hα_notS
              right
              refine ⟨j + 1, by omega, by omega, ?_, ?_⟩
              · simp only [qBandLo] at *
                have : (j + 1) * K = j * K + K := by ring
                omega
              · simp only [qBandLo, qBandHi] at *
                have : (j + 1) * K = j * K + K := by ring
                omega
      have hsumL : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (gL u - gL (qBandLo K d q j)) * (ε ((blk + p.val) * a + u) : ℚ) = 0 :=
        Finset.sum_eq_zero (fun u hu => by rw [hL_zero.2 u hu, hL_zero.1, sub_self, zero_mul])
      have hsumR : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (gR u - gR (qBandLo K d q j)) * (ε ((blk + p.val + 1) * a + u) : ℚ) = 0 :=
        Finset.sum_eq_zero (fun u hu => by rw [hR_eq u hu, sub_self, zero_mul])
      rw [hsumL, hsumR, hL_zero.1]
      simp [gR, show qBandLo K d q j < α by omega]
  have hcombine : (gL 0 + ∑ j ∈ Finset.Ico 1 q, (gL (qBandLo K d q j) +
        ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (gL u - gL (qBandLo K d q j)) * (ε ((blk + p.val) * a + u) : ℚ))) +
      (gR 0 + ∑ j ∈ Finset.Ico 1 q, (gR (qBandLo K d q j) +
        ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (gR u - gR (qBandLo K d q j)) * (ε ((blk + p.val + 1) * a + u) : ℚ))) =
      cNat Δ0 p (a - α) + ∑ j ∈ Finset.Ico 1 q,
        if α < qBandLo K d q j then cNat Δ0 p (qBandLo K d q j - α)
        else cNat Δ0 p (qBandLo K d q j + a - α) := by
    rw [hgL0, hgR0, zero_add]
    have hsum_eq : ∑ j ∈ Finset.Ico 1 q,
        ((gL (qBandLo K d q j) + ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (gL u - gL (qBandLo K d q j)) * (ε ((blk + p.val) * a + u) : ℚ)) +
         (gR (qBandLo K d q j) + ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (gR u - gR (qBandLo K d q j)) * (ε ((blk + p.val + 1) * a + u) : ℚ))) =
        ∑ j ∈ Finset.Ico 1 q,
          if α < qBandLo K d q j then cNat Δ0 p (qBandLo K d q j - α)
          else cNat Δ0 p (qBandLo K d q j + a - α) :=
      Finset.sum_congr rfl (fun j hj => by rw [Finset.mem_Ico] at hj; exact hband_each j hj.1 hj.2)
    rw [← hsum_eq]
    rw [Finset.sum_add_distrib
      (f := fun j => gL (qBandLo K d q j) + ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
        (gL u - gL (qBandLo K d q j)) * (ε ((blk + p.val) * a + u) : ℚ))]
    ring
  rw [hcombine]
  -- Now compare the q-point sum at α with the q-point sum at 1!
  -- Define loExt(0) = 0, loExt(j) = lo j for 1 ≤ j < q, loExt(q) = a.
  -- Notice the LHS is ∑ j ∈ range q, cNat Δ0 p ((loExt j + a - α) % a)
  -- and the RHS is ∑ j ∈ range q, cNat Δ0 p ((loExt j + a - 1) % a)!
  -- Find the unique gap index m ∈ [0, q) such that (m = 0 ∨ hi m < α) ∧ (m + 1 = q ∨ α < lo (m + 1)).
  have hgap_ex : ∃ m, m < q ∧ (m = 0 ∨ qBandHi K d q m < α) ∧
      (m + 1 = q ∨ α < qBandLo K d q (m + 1)) := by
    by_cases hlt1 : α < qBandLo K d q 1
    · exact ⟨0, by omega, Or.inl rfl, Or.inr hlt1⟩
    · by_cases hgtq : qBandHi K d q (q - 1) < α
      · exact ⟨q - 1, by omega, Or.inr hgtq, Or.inl (by omega)⟩
      · have hex : ∃ k, 1 ≤ k ∧ k < q ∧ α < qBandLo K d q k := by
          -- α ≤ hi (q - 1) and α ∉ S ⇒ α < lo (q - 1)
          have hnotq : ¬ (qBandLo K d q (q - 1) ≤ α ∧ α ≤ qBandHi K d q (q - 1)) := fun h =>
            hα_notS (Or.inr ⟨q - 1, by omega, by omega, h.1, h.2⟩)
          exact ⟨q - 1, by omega, by omega, by omega⟩
        let k₀ := Nat.find hex
        have hk₀ := Nat.find_spec hex
        have hk₀_gt1 : 1 < k₀ := by
          by_contra hle
          have hk1 : k₀ = 1 := by omega
          have hspec : α < qBandLo K d q k₀ := hk₀.2.2
          rw [hk1] at hspec; omega
        refine ⟨k₀ - 1, by omega, Or.inr ?_, Or.inr (by rw [show k₀ - 1 + 1 = k₀ by omega]; exact hk₀.2.2)⟩
        have hmin := Nat.find_min hex (show k₀ - 1 < k₀ by omega)
        have hge : qBandLo K d q (k₀ - 1) ≤ α := by
          by_contra hlt; exact hmin ⟨by omega, by omega, by omega⟩
        have hnotm : ¬ (qBandLo K d q (k₀ - 1) ≤ α ∧ α ≤ qBandHi K d q (k₀ - 1)) := fun h =>
          hα_notS (Or.inr ⟨k₀ - 1, by omega, by omega, h.1, h.2⟩)
        omega
  rcases hgap_ex with ⟨m, hm_lt, hm_lo, hm_hi⟩
  -- Rewrite LHS and RHS as sums over Fin q, then reindex by cyclic shift k = (j + q - 1 - m) % q!
  let loE : ℕ → ℕ := fun j => if j = 0 then 0 else if j < q then qBandLo K d q j else a
  let ptα : ℕ → ℕ := fun j => if j = 0 then a - α else if α < qBandLo K d q j then qBandLo K d q j - α else qBandLo K d q j + a - α
  let pt1 : ℕ → ℕ := fun j => if j = 0 then a - 1 else qBandLo K d q j - 1
  have hlhs_eq : cNat Δ0 p (a - α) + ∑ j ∈ Finset.Ico 1 q,
        (if α < qBandLo K d q j then cNat Δ0 p (qBandLo K d q j - α)
         else cNat Δ0 p (qBandLo K d q j + a - α)) =
      ∑ j ∈ Finset.range q, cNat Δ0 p (ptα j) := by
    have hrg : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrg, Finset.sum_insert (by simp)]
    simp only [ptα, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    have hj0 : j ≠ 0 := by omega
    simp only [hj0, ↓reduceIte]
    split_ifs <;> rfl
  have hrhs_eq : cNat Δ0 p (a - 1) + ∑ j ∈ Finset.Ico 1 q, cNat Δ0 p (qBandLo K d q j - 1) =
      ∑ j ∈ Finset.range q, cNat Δ0 p (pt1 j) := by
    have hrg : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrg, Finset.sum_insert (by simp)]
    simp only [pt1, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    have hj0 : j ≠ 0 := by omega
    simp only [hj0, ↓reduceIte]
  rw [hlhs_eq, hrhs_eq]
  -- Bijection φ : range q → range q sending j ↦ (j + q - m) % q (wait: j = m + 1 ↦ 1, j = m ↦ 0!)
  let φ : ℕ → ℕ := fun j => (j + q - m) % q
  refine Finset.sum_nbij φ ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    dsimp only [φ] at heq
    have h1 : (j₁ + q - m) % q = if j₁ < m then j₁ + q - m else j₁ - m := by
      by_cases h : j₁ < m
      · rw [ite_pos' h, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_neg' h]; have : j₁ + q - m = (j₁ - m) + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (j₂ + q - m) % q = if j₂ < m then j₂ + q - m else j₂ - m := by
      by_cases h : j₂ < m
      · rw [ite_pos' h, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_neg' h]; have : j₂ + q - m = (j₂ - m) + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at heq
    split_ifs at heq <;> omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    refine ⟨(k + m) % q, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))), ?_⟩
    dsimp only [φ]
    by_cases h : k + m < q
    · rw [Nat.mod_eq_of_lt h]
      have : k + m + q - m = k + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hmod : (k + m) % q = k + m - q := by
        have h1 : k + m = (k + m - q) + q := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have h2 : k + m - q + q - m = k := by omega
      rw [h2, Nat.mod_eq_of_lt hk]
  · intro j hj
    rw [Finset.mem_range] at hj
    -- Prove cNat Δ0 p (ptα j) = cNat Δ0 p (pt1 (φ j))!
    have hφ_eq : φ j = if j < m then j + q - m else j - m := by
      dsimp only [φ]
      by_cases h : j < m
      · rw [ite_pos' h, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_neg' h]; have h1 : j + q - m = (j - m) + q := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hk_lt_φ : φ j < q := Nat.mod_lt _ (by omega)
    generalize hk_def : φ j = k at hφ_eq hk_lt_φ ⊢
    have hk_lt : k < q := hk_lt_φ
    -- Helper to show two points in (L, R] with no E_0 cut in (L, R) have equal cNat Δ0 p
    have hsame : ∀ x y, 0 < x → x < a → 0 < y → y < a →
        (∀ c ∈ qBandCutE0 K d q, (c < x ↔ c < y)) → cNat Δ0 p x = cNat Δ0 p y := by
      intro x y hx0 hxa hy0 hya hsep
      rcases le_total x y with hxy | hyx
      · exact hconst_seg x y hxy hya (fun r hr1 hr2 hmem => by
          have := (hsep r hmem).mpr (by omega); omega)
      · exact (hconst_seg y x hyx hxa (fun r hr1 hr2 hmem => by
          have := (hsep r hmem).mp (by omega); omega)).symm
    -- Show ptα j and pt1 k are in (0, a) and have the same position relative to every c ∈ E_0!
    -- First establish bounds on α relative to m:
    have hα_gt_lo : ∀ j', 1 ≤ j' → j' ≤ m → qBandHi K d q j' < α := by
      intro j' hj'1 hj'm
      rcases hm_lo with rfl | hhi_m
      · omega
      · by_cases heq : j' = m
        · subst heq; exact hhi_m
        · have := qBand_mono K d q hq hd_lo hd_hi hK_lo j' m hj'1 (by omega) hm_lt
          have := hband_lt m (by omega) hm_lt; omega
    have hα_lt_lo : ∀ j', m + 1 ≤ j' → j' < q → α < qBandLo K d q j' := by
      intro j' hj'1 hj'q
      rcases hm_hi with hmq | hlo_m1
      · omega
      · by_cases heq : j' = m + 1
        · subst heq; exact hlo_m1
        · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (m + 1) j' (by omega) (by omega) hj'q
          have := hband_lt (m + 1) (by omega) (by omega); omega
    -- Compute ptα j explicitly in the 3 cases j = 0, 1 ≤ j ≤ m, m < j < q
    have hptα_pos : 0 < ptα j ∧ ptα j < a := by
      dsimp only [ptα]
      by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte]; omega
      · rw [ite_neg' hj0]
        by_cases hjm : j ≤ m
        · have hhi := hα_gt_lo j (by omega) hjm
          have hlt := hband_lt j (by omega) hj
          rw [ite_neg' (by omega)]; omega
        · have hlo := hα_lt_lo j (by omega) hj
          have hlt := hband_lt j (by omega) hj
          have hbd := hband_bound j (by omega) hj
          rw [ite_pos' hlo]; omega
    have hpt1_pos : 0 < pt1 k ∧ pt1 k < a := by
      dsimp only [pt1]
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte]; omega
      · rw [ite_neg' hk0]
        have hlt := hband_lt k (by omega) hk_lt
        have hbd := hband_bound k (by omega) hk_lt
        have hge : K ≤ qBandLo K d q k := by
          by_cases h1 : k = 1
          · subst h1; omega
          · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 k le_rfl (by omega) hk_lt; omega
        omega
    refine hsame (ptα j) (pt1 k) hptα_pos.1 hptα_pos.2 hpt1_pos.1 hpt1_pos.2 ?_
    intro c hc
    by_cases hD1 : min d (q - d) = 1
    · -- D = 1: c ∈ {0} ∪ {lo l | 1 ≤ l < q}
      simp only [qBandCutE0, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
        Finset.mem_Ico] at hc
      rcases hc with rfl | ⟨l, ⟨hl1, hlq⟩, rfl⟩
      · exact ⟨fun _ => hpt1_pos.1, fun _ => hptα_pos.1⟩
      · -- Compare lo l < ptα j ↔ lo l < pt1 k
        -- Notice pt1 k: if k = 0 then a - 1 (so lo l < pt1 0 is TRUE);
        -- if 1 ≤ k < q then lo k - 1 (so lo l < lo k - 1 ↔ l < k)!
        have hpt1_cmp : qBandLo K d q l < pt1 k ↔ (k = 0 ∨ l < k) := by
          dsimp only [pt1]
          by_cases hk0 : k = 0
          · subst hk0; simp only [↓reduceIte, true_or, iff_true]
            have := hband_lt l hl1 hlq; have := hband_bound l hl1 hlq; omega
          · rw [ite_neg' hk0]
            simp only [hk0, false_or]
            constructor
            · intro hlt
              by_contra hge
              have hle : qBandLo K d q k ≤ qBandLo K d q l := by
                by_cases heq : k = l
                · subst heq; exact le_rfl
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo k l (by omega) (by omega) hlq
                  have := hband_lt k (by omega) hk_lt; omega
              omega
            · intro hlt
              have := qBand_mono K d q hq hd_lo hd_hi hK_lo l k hl1 hlt hk_lt
              have := hband_lt l hl1 hlq; omega
        rw [hpt1_cmp]
        -- Now prove lo l < ptα j ↔ (k = 0 ∨ l < k) using D = 1 (d = 1 ∨ d = q - 1)!
        have hD1_or : d = 1 ∨ d = q - 1 := by omega
        -- Bounds on α from m:
        have hα_lb : (if m = 0 then 0 else qBandHi K d q m) < α := by
          rcases hm_lo with rfl | h; · simp [hα_pos]
          · by_cases hm0 : m = 0; · subst hm0; simp [hα_pos]
            · simp [hm0, h]
        have hα_ub : α < (if m + 1 = q then a else qBandLo K d q (m + 1)) := by
          by_cases hmq : m + 1 = q
          · rw [ite_pos' hmq]; exact hα_lt
          · rcases hm_hi with h | h; · exact absurd h hmq
            · rw [ite_neg' hmq]; exact h
        have hmul_sub : ∀ x y : ℕ, y ≤ x → (x - y) * K + y * K = x * K := by
          intro x y hxy; have : x - y + y = x := by omega
          calc (x - y) * K + y * K = (x - y + y) * K := by ring
            _ = x * K := by rw [this]
        dsimp only [ptα]
        by_cases hj0 : j = 0
        · subst hj0; simp only [↓reduceIte]
          by_cases hm0 : m = 0
          · subst hm0
            have hk0 : k = 0 := by split_ifs at hφ_eq <;> omega
            simp only [hk0, true_or, iff_true]
            have hbd := hband_bound l hl1 hlq
            have hlt := hband_lt l hl1 hlq
            have hhi_le : qBandHi K d q l ≤ a - K := by
              by_cases heq : l = q - 1; · subst heq; omega
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo l (q - 1) hl1 (by omega) (by omega)
                have := hband_lt (q - 1) (by omega) (by omega); omega
            simp only [show (0 : ℕ) + 1 ≠ q by omega, ↓reduceIte, hlo1] at hα_ub
            omega
          · have hk_val : k = q - m := by split_ifs at hφ_eq <;> omega
            have hqK : (q - m) * K + m * K = q * K := hmul_sub q m (by omega)
            have hlK : ∀ x y : ℕ, x < y → x * K + K ≤ y * K := by
              intro x y hxy
              calc x * K + K = (x + 1) * K := by ring
                _ ≤ y * K := Nat.mul_le_mul_right K hxy
            constructor
            · intro hlt
              right
              by_contra hge
              have hle : (q - m) * K ≤ l * K := Nat.mul_le_mul_right K (by omega)
              simp only [qBandLo, qBandHi, hm0, ↓reduceIte] at hlt hα_lb hα_ub
              rcases hD1_or with hd1 | hdq1 <;> (split_ifs at hα_ub <;> omega)
            · intro hor
              have hlk : l < q - m := by rcases hor with h | h <;> omega
              have hle : l * K + K ≤ (q - m) * K := hlK l (q - m) hlk
              have hm1K : (m + 1) * K = m * K + K := by ring
              simp only [qBandLo, qBandHi, hm0, ↓reduceIte] at hα_lb hα_ub ⊢
              dsimp only [a] at hα_ub ⊢
              rcases hD1_or with hd1 | hdq1 <;> (split_ifs at hα_ub <;> omega)
        · rw [ite_neg' hj0]
          by_cases hjm : j ≤ m
          · have hhi_j := hα_gt_lo j (by omega) hjm
            have hlt_j := hband_lt j (by omega) hj
            rw [ite_neg' (by omega)]
            by_cases heqm : j = m
            · subst heqm
              have hk0 : k = 0 := by split_ifs at hφ_eq <;> omega
              simp only [hk0, true_or, iff_true]
              have hlo_ge : qBandLo K d q l ≤ qBandLo K d q (q - 1) := by
                by_cases h1 : l = q - 1; · subst h1; exact le_rfl
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo l (q - 1) hl1 (by omega) (by omega)
                  have := hband_lt l hl1 hlq; omega
              simp only [qBandLo, qBandHi, hj0, ↓reduceIte] at hα_lb hα_ub hlo_ge ⊢
              dsimp only [a] at hα_ub ⊢
              have hm1K : (j + 1) * K = j * K + K := by ring
              have hq1K : (q - 1) * K + K = q * K := by
                have : q - 1 + 1 = q := by omega
                calc (q - 1) * K + K = (q - 1 + 1) * K := by ring
                  _ = q * K := by rw [this]
              have hjq_K : j + 1 = q → j * K = (q - 1) * K := fun h => by
                rw [show j = q - 1 by omega]
              rcases hD1_or with hd1 | hdq1 <;>
                (split_ifs at hα_ub with hjq'
                 · have := hjq_K hjq'; omega
                 · omega)
            · have hk_val : k = j + q - m := by split_ifs at hφ_eq <;> omega
              have hmul_k : k * K + m * K = j * K + q * K := by
                have : k + m = j + q := by omega
                calc k * K + m * K = (k + m) * K := by ring
                  _ = (j + q) * K := by rw [this]
                  _ = j * K + q * K := by ring
              have hlK : ∀ x y : ℕ, x < y → x * K + K ≤ y * K := by
                intro x y hxy
                calc x * K + K = (x + 1) * K := by ring
                  _ ≤ y * K := Nat.mul_le_mul_right K hxy
              have hm0 : m ≠ 0 := by omega
              have hm1K : (m + 1) * K = m * K + K := by ring
              constructor
              · intro hlt
                right
                by_contra hge
                have hle : k * K ≤ l * K := Nat.mul_le_mul_right K (by omega)
                simp only [qBandLo, qBandHi, hm0, ↓reduceIte] at hlt hα_lb hα_ub
                rcases hD1_or with hd1 | hdq1 <;> (split_ifs at hα_ub <;> omega)
              · intro hor
                have hlk : l < k := by rcases hor with h | h <;> omega
                have hle : l * K + K ≤ k * K := hlK l k hlk
                have hmq_K : m + 1 = q → q * K = m * K + K := fun h => by rw [← h]; ring
                simp only [qBandLo, qBandHi, hm0, ↓reduceIte] at hα_lb hα_ub ⊢
                dsimp only [a] at hα_ub ⊢
                rcases hD1_or with hd1 | hdq1 <;>
                  (split_ifs at hα_ub with hmq'
                   · have := hmq_K hmq'; omega
                   · omega)
          · -- m < j < q
            have hlo_j := hα_lt_lo j (by omega) hj
            rw [ite_pos' hlo_j]
            have hk_val : k = j - m := by split_ifs at hφ_eq <;> omega
            have hmul_k : k * K + m * K = j * K := by
              have : k + m = j := by omega
              calc k * K + m * K = (k + m) * K := by ring
                _ = j * K := by rw [this]
            have hlK : ∀ x y : ℕ, x < y → x * K + K ≤ y * K := by
              intro x y hxy
              calc x * K + K = (x + 1) * K := by ring
                _ ≤ y * K := Nat.mul_le_mul_right K hxy
            have hm1K : (m + 1) * K = m * K + K := by ring
            constructor
            · intro hlt
              right
              by_contra hge
              have hle : k * K ≤ l * K := Nat.mul_le_mul_right K (by omega)
              have hm0_K : m = 0 → m * K = 0 := fun h => by rw [h]; simp
              simp only [qBandLo, qBandHi] at hlt hα_lb hα_ub
              dsimp only [a] at hα_ub
              rcases hD1_or with hd1 | hdq1 <;>
                (split_ifs at hα_lb hα_ub with hm0' hmq'
                 · have := hm0_K hm0'; omega
                 · have := hm0_K hm0'; omega
                 · omega
                 · omega)
            · intro hor
              have hlk : l < k := by rcases hor with h | h <;> omega
              have hle : l * K + K ≤ k * K := hlK l k hlk
              simp only [qBandLo, qBandHi] at hα_lb hα_ub ⊢
              dsimp only [a] at hα_ub
              rcases hD1_or with hd1 | hdq1 <;> (split_ifs at hα_lb hα_ub <;> omega)
    · -- D ≥ 2: c ∈ {0, K, a - K - 1}
      have hD2 : 2 ≤ D := by omega
      simp only [qBandCutE0, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | hcK | rfl
      · exact ⟨fun _ => hpt1_pos.1, fun _ => hptα_pos.1⟩
      · rw [hcK]
        -- c = K: pt1 k > K ↔ k ≠ 1!
        have hpt1_K : K < pt1 k ↔ k ≠ 1 := by
          dsimp only [pt1]
          by_cases hk0 : k = 0
          · subst hk0; simp only [↓reduceIte]; omega
          · rw [ite_neg' hk0]
            by_cases hk1 : k = 1
            · subst hk1; simp only [hlo1, ne_eq, not_true_eq_false, iff_false, not_lt]; omega
            · simp only [hk1, ne_eq, not_false_eq_true, iff_true]
              have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 k le_rfl (by omega) hk_lt
              omega
        rw [hpt1_K]
        -- Check K < ptα j ↔ k ≠ 1 (i.e., j ≠ (m + 1) % q)
        have hα_lb : (if m = 0 then 0 else qBandHi K d q m) < α := by
          rcases hm_lo with rfl | h; · simp [hα_pos]
          · by_cases hm0 : m = 0; · subst hm0; simp [hα_pos]
            · simp [hm0, h]
        have hα_ub : α < (if m + 1 = q then a else qBandLo K d q (m + 1)) := by
          by_cases hmq : m + 1 = q
          · rw [ite_pos' hmq]; exact hα_lt
          · rcases hm_hi with h | h; · exact absurd h hmq
            · rw [ite_neg' hmq]; exact h
        dsimp only [ptα]
        by_cases hj0 : j = 0
        · subst hj0; simp only [↓reduceIte]
          by_cases hmq : m + 1 = q
          · have hk1 : k = 1 := by split_ifs at hφ_eq <;> omega
            simp only [hk1, ne_eq, not_true_eq_false, iff_false, not_lt]
            have hm0 : m ≠ 0 := by omega
            have hmeq : m = q - 1 := by omega
            rw [ite_neg' hm0, hmeq, hhiq1] at hα_lb
            omega
          · have hk_ne1 : k ≠ 1 := by split_ifs at hφ_eq <;> omega
            simp only [hk_ne1, ne_eq, not_false_eq_true, iff_true]
            rw [ite_neg' hmq] at hα_ub
            have hlo_le : qBandLo K d q (m + 1) ≤ qBandLo K d q (q - 1) := by
              by_cases heq : m + 1 = q - 1; · rw [heq]
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (m + 1) (q - 1) (by omega) (by omega) (by omega)
                have := hband_lt (m + 1) (by omega) (by omega); omega
            omega
        · rw [ite_neg' hj0]
          by_cases hjm : j ≤ m
          · have hhi_j := hα_gt_lo j (by omega) hjm
            have hlt_j := hband_lt j (by omega) hj
            rw [ite_neg' (by omega)]
            have hk_ne1 : k ≠ 1 := by split_ifs at hφ_eq <;> omega
            simp only [hk_ne1, ne_eq, not_false_eq_true, iff_true]
            have hlo_ge : K ≤ qBandLo K d q j := by
              by_cases h1 : j = 1; · subst h1; omega
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 j le_rfl (by omega) hj; omega
            omega
          · have hlo_j := hα_lt_lo j (by omega) hj
            rw [ite_pos' hlo_j]
            by_cases hjm1 : j = m + 1
            · subst hjm1
              have hk1 : k = 1 := by split_ifs at hφ_eq <;> omega
              simp only [hk1, ne_eq, not_true_eq_false, iff_false, not_lt]
              by_cases hm0 : m = 0
              · subst hm0; simp only [zero_add, hlo1]; omega
              · rw [ite_neg' hm0] at hα_lb
                have hdiff : qBandLo K d q (m + 1) - qBandHi K d q m ≤ K := by
                  simp only [qBandLo, qBandHi]
                  have : (m + 1) * K = m * K + K := by ring
                  omega
                omega
            · have hk_ne1 : k ≠ 1 := by split_ifs at hφ_eq <;> omega
              simp only [hk_ne1, ne_eq, not_false_eq_true, iff_true]
              have hmq : m + 1 ≠ q := by omega
              rw [ite_neg' hmq] at hα_ub
              have hdiff : qBandLo K d q (m + 1) + K ≤ qBandLo K d q j := by
                simp only [qBandLo]
                have : (m + 1) * K + K ≤ j * K := by
                  calc (m + 1) * K + K = (m + 2) * K := by ring
                    _ ≤ j * K := Nat.mul_le_mul_right K (by omega)
                omega
              omega
      · -- c = a - K - 1: pt1 k > a - K - 1 ↔ k = 0!
        have hpt1_aK : a - K - 1 < pt1 k ↔ k = 0 := by
          dsimp only [pt1]
          by_cases hk0 : k = 0
          · subst hk0; simp only [↓reduceIte, iff_true]; omega
          · rw [ite_neg' hk0]
            simp only [hk0, iff_false, not_lt]
            have hle : qBandLo K d q k ≤ qBandLo K d q (q - 1) := by
              by_cases heq : k = q - 1; · subst heq; exact le_rfl
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo k (q - 1) (by omega) (by omega) (by omega)
                have := hband_lt k (by omega) hk_lt; omega
            omega
        rw [hpt1_aK]
        -- Check a - K - 1 < ptα j ↔ k = 0 (i.e., j = m)
        have hα_lb : (if m = 0 then 0 else qBandHi K d q m) < α := by
          rcases hm_lo with rfl | h; · simp [hα_pos]
          · by_cases hm0 : m = 0; · subst hm0; simp [hα_pos]
            · simp [hm0, h]
        have hα_ub : α < (if m + 1 = q then a else qBandLo K d q (m + 1)) := by
          by_cases hmq : m + 1 = q
          · rw [ite_pos' hmq]; exact hα_lt
          · rcases hm_hi with h | h; · exact absurd h hmq
            · rw [ite_neg' hmq]; exact h
        dsimp only [ptα]
        by_cases hj0 : j = 0
        · subst hj0; simp only [↓reduceIte]
          by_cases hm0 : m = 0
          · subst hm0
            have hk0 : k = 0 := by split_ifs at hφ_eq <;> omega
            simp only [hk0, iff_true]
            rw [ite_neg' (show (0 : ℕ) + 1 ≠ q by omega), hlo1] at hα_ub
            omega
          · have hk_ne0 : k ≠ 0 := by split_ifs at hφ_eq <;> omega
            simp only [hk_ne0, iff_false, not_lt]
            rw [ite_neg' hm0] at hα_lb
            have hhi_ge : K + 1 ≤ qBandHi K d q m := by
              by_cases h1 : m = 1; · subst h1; omega
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 m le_rfl (by omega) hm_lt
                have := hband_lt m (by omega) hm_lt; omega
            omega
        · rw [ite_neg' hj0]
          by_cases hjm : j ≤ m
          · have hhi_j := hα_gt_lo j (by omega) hjm
            have hlt_j := hband_lt j (by omega) hj
            rw [ite_neg' (by omega)]
            by_cases heqm : j = m
            · subst heqm
              have hk0 : k = 0 := by split_ifs at hφ_eq <;> omega
              simp only [hk0, iff_true]
              by_cases hmq : j + 1 = q
              · have : j = q - 1 := by omega
                rw [this, hloq1]; omega
              · rw [ite_neg' hmq] at hα_ub
                have hstep : qBandLo K d q (j + 1) ≤ qBandLo K d q j + K + 1 := by
                  simp only [qBandLo]
                  have : (j + 1) * K = j * K + K := by ring
                  omega
                omega
            · have hk_ne0 : k ≠ 0 := by split_ifs at hφ_eq <;> omega
              simp only [hk_ne0, iff_false, not_lt]
              have hm0 : m ≠ 0 := by omega
              rw [ite_neg' hm0] at hα_lb
              have hdiff : qBandLo K d q j + K ≤ qBandHi K d q m := by
                simp only [qBandLo, qBandHi]
                have : j * K + K ≤ m * K := by
                  calc j * K + K = (j + 1) * K := by ring
                    _ ≤ m * K := Nat.mul_le_mul_right K (by omega)
                omega
              omega
          · have hlo_j := hα_lt_lo j (by omega) hj
            rw [ite_pos' hlo_j]
            have hk_ne0 : k ≠ 0 := by split_ifs at hφ_eq <;> omega
            simp only [hk_ne0, iff_false, not_lt]
            have hle : qBandLo K d q j ≤ a - K - 1 := by
              by_cases heq : j = q - 1; · subst heq; omega
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo j (q - 1) (by omega) (by omega) (by omega)
                have := hband_lt j (by omega) hj; omega
            omega

set_option maxHeartbeats 400000 in
/-- Step 2 evaluation: if `Δ_{D+1}` only jumps at `E_{D+1}`, then for EVERY `α ∈ S`,
`evalQBandC Δ_{D+1} blk α = C + ∑ p, A p * X_α(blk + p) - ∑ p, B p * X_α(blk + p + 1)`
where `C = evalQBandC Δ_{D+1} 0 1`, `A p = cNat Δ_{D+1} p 0`, `B p = cNat Δ_{D+1} p (a - 1)`. -/
private lemma qBand_step2_eval_deltaD1 (K d q P : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : 2 * min d (q - d) + 2 ≤ K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (ΔD1 : Fin P → Fin (q * K + d) → ℚ)
    (hcutD1 : ∀ p : Fin P, ∀ r < q * K + d - 1, r ∉ qBandCutED1 K d q →
      cNat ΔD1 p r = cNat ΔD1 p (r + 1))
    (blk α : ℕ) (hα_S : inQBandSupport K d q α) :
    evalQBandC K d q P ε ΔD1 blk α =
      (∑ p : Fin P, (cNat ΔD1 p (q * K + d - 1) +
        ∑ j ∈ Finset.Ico 1 q, cNat ΔD1 p (qBandLo K d q j - 1))) +
      ∑ p : Fin P, cNat ΔD1 p 0 * qBandUpperTail K d q ε α (blk + p.val) -
      ∑ p : Fin P, cNat ΔD1 p (q * K + d - 1) * qBandUpperTail K d q ε α (blk + p.val + 1) := by
  let D := min d (q - d)
  let a := q * K + d
  have hD_pos : 1 ≤ D := by omega
  have hK_lo : D + 1 ≤ K := by omega
  have h2K : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  obtain ⟨hband_lt, hband_w, hband_gap, _, ⟨hlo1, hhi1⟩, ⟨hloq1, hhiq1⟩, hband_bound⟩ :=
    qBand_props K d q hq hd_lo hd_hi hK_lo
  -- Helper: interval constancy of cNat ΔD1 p
  have hconst_seg : ∀ (p : Fin P) (r₁ r₂ : ℕ), r₁ ≤ r₂ → r₂ < a →
      (∀ r, r₁ ≤ r → r < r₂ → r ∉ qBandCutED1 K d q) →
      cNat ΔD1 p r₁ = cNat ΔD1 p r₂ := fun p r₁ r₂ hle hlt hno =>
    eq_of_step_eq (cNat ΔD1 p) r₁ r₂ hle (fun r h1 h2 => hcutD1 p r (by omega) (hno r h1 h2))
  -- Helper: same E_{D+1} component
  have hsame : ∀ (p : Fin P) (x y : ℕ), x < a → y < a →
      (∀ c ∈ qBandCutED1 K d q, (c < x ↔ c < y)) → cNat ΔD1 p x = cNat ΔD1 p y := by
    intro p x y hxa hya hsep
    rcases le_total x y with hxy | hyx
    · exact hconst_seg p x y hxy hya (fun r hr1 hr2 hmem => by
        have := (hsep r hmem).mpr (by omega); omega)
    · exact (hconst_seg p y x hyx hxa (fun r hr1 hr2 hmem => by
        have := (hsep r hmem).mp (by omega); omega)).symm
  -- First handle α = 0
  rcases hα_S with rfl | ⟨m, hm1, hmq, hm_lo, hm_hi⟩
  · -- α = 0: pure shift 0!
    rw [evalQBandC_pure_shift0 K d q P hq hd_lo hd_hi hK_lo ε hqb ΔD1 blk 0 (Nat.zero_le K)]
    simp only [↓reduceIte, Nat.sub_zero, qBandUpperTail, mul_one]
    -- All X_u coefficients vanish since [lo j, hi j) contains no cut of E_{D+1}
    have hX0 : ∑ p : Fin P, ∑ j ∈ Finset.Ico 1 q,
        ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (cNat ΔD1 p u - cNat ΔD1 p (qBandLo K d q j)) *
          (ε ((blk + p.val + 0) * a + u) : ℚ) = 0 := by
      refine Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun j hj =>
        Finset.sum_eq_zero (fun u hu => ?_)))
      rw [Finset.mem_Ico] at hj; rw [Finset.mem_Ioc] at hu
      have hbd := hband_bound j hj.1 hj.2
      have heq : cNat ΔD1 p (qBandLo K d q j) = cNat ΔD1 p u := by
        refine hconst_seg p _ _ (by omega) (by omega) (fun r hr1 hr2 hmem => ?_)
        by_cases hD1 : min d (q - d) = 1
        · simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
            Finset.mem_Ico] at hmem
          have hlo_ge : K ≤ qBandLo K d q j := by
            by_cases h1 : j = 1; · subst h1; omega
            · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 j le_rfl (by omega) hj.2; omega
          rcases hmem with rfl | rfl | ⟨k, ⟨hk1, hkq⟩, rfl⟩
          · omega
          · omega
          · by_cases hkj : k < j
            · have := hband_gap k hk1 (by omega)
              have hle : qBandLo K d q (k + 1) ≤ qBandLo K d q j := by
                by_cases h1 : k + 1 = j; · subst h1; exact le_rfl
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (k + 1) j (by omega) (by omega) hj.2
                  have := hband_lt (k + 1) (by omega) (by omega); omega
              have := hband_lt k hk1 hkq; omega
            · have hle : qBandLo K d q j ≤ qBandLo K d q k := by
                by_cases h1 : j = k; · subst h1; exact le_rfl
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo j k hj.1 (by omega) hkq; omega
              have hw := hband_w j hj.1 hj.2; omega
        · simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
          have hlo_ge : K ≤ qBandLo K d q j := by
            by_cases h1 : j = 1; · subst h1; omega
            · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 j le_rfl (by omega) hj.2; omega
          have hhi_le : qBandHi K d q j ≤ a - K := by
            by_cases h1 : j = q - 1; · subst h1; omega
            · have := qBand_mono K d q hq hd_lo hd_hi hK_lo j (q - 1) hj.1 (by omega) (by omega)
              have := hband_lt (q - 1) (by omega) (by omega); omega
          rcases hmem with rfl | rfl | rfl | rfl
          · omega
          · omega
          · by_cases h1 : j = 1; · subst h1; omega
            · have h2 : 2 * K ≤ qBandLo K d q j := by
                simp only [qBandLo]; have := Nat.mul_le_mul_right K (show 2 ≤ j by omega); omega
              omega
          · omega
      rw [← heq, sub_self, zero_mul]
    rw [hX0, add_zero]
    -- Also lo j - 1 ∉ E_{D+1}, so cNat ΔD1 p (lo j) = cNat ΔD1 p (lo j - 1)
    have hlo_shift : ∀ p : Fin P, ∀ j ∈ Finset.Ico 1 q,
        cNat ΔD1 p (qBandLo K d q j) = cNat ΔD1 p (qBandLo K d q j - 1) := by
      intro p j hj
      rw [Finset.mem_Ico] at hj
      have hlo_ge : K ≤ qBandLo K d q j := by
        by_cases h1 : j = 1; · subst h1; omega
        · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 j le_rfl (by omega) hj.2; omega
      have hbd := hband_bound j hj.1 hj.2
      have hlt := hband_lt j hj.1 hj.2
      symm
      refine hconst_seg p (qBandLo K d q j - 1) (qBandLo K d q j) (by omega) (by omega)
        (fun r hr1 hr2 hmem => ?_)
      have hreq : r = qBandLo K d q j - 1 := by omega
      subst hreq
      by_cases hD1 : min d (q - d) = 1
      · simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
          Finset.mem_Ico] at hmem
        rcases hmem with h1 | h2 | ⟨k, ⟨hk1, hkq⟩, hk_eq⟩
        · omega
        · omega
        · by_cases hkj : k < j
          · have := hband_gap k hk1 (by omega)
            have hle : qBandLo K d q (k + 1) ≤ qBandLo K d q j := by
              by_cases h1 : k + 1 = j; · subst h1; exact le_rfl
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (k + 1) j (by omega) (by omega) hj.2
                have := hband_lt (k + 1) (by omega) (by omega); omega
            have := hband_lt k hk1 hkq; omega
          · have hle : qBandLo K d q j ≤ qBandLo K d q k := by
              by_cases h1 : j = k; · subst h1; exact le_rfl
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo j k hj.1 (by omega) hkq; omega
            omega
      · simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
        have hlo_le : qBandLo K d q j ≤ a - K - 1 := by
          by_cases h1 : j = q - 1; · subst h1; omega
          · have := qBand_mono K d q hq hd_lo hd_hi hK_lo j (q - 1) hj.1 (by omega) (by omega); omega
        rcases hmem with h1 | h2 | h3 | h4
        · omega
        · omega
        · by_cases h1 : j = 1; · subst h1; omega
          · have h2 : 2 * K ≤ qBandLo K d q j := by
              simp only [qBandLo]; have := Nat.mul_le_mul_right K (show 2 ≤ j by omega); omega
            omega
        · omega
    have hrew : ∑ p : Fin P, (cNat ΔD1 p 0 + ∑ j ∈ Finset.Ico 1 q, cNat ΔD1 p (qBandLo K d q j)) =
        ∑ p : Fin P, (cNat ΔD1 p 0 + ∑ j ∈ Finset.Ico 1 q, cNat ΔD1 p (qBandLo K d q j - 1)) :=
      Finset.sum_congr rfl (fun p _ => by congr 1; exact Finset.sum_congr rfl (hlo_shift p))
    rw [hrew]
    simp_rw [Finset.sum_add_distrib]
    ring
  · -- α ∈ [lo m, hi m] for 1 ≤ m < q!
    have hα_lt : α < a := lt_of_le_of_lt hm_hi (hband_bound m hm1 hmq)
    have hα_pos : 0 < α := by
      have hge : K ≤ qBandLo K d q m := by
        by_cases h1 : m = 1; · subst h1; omega
        · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 m le_rfl (by omega) hmq; omega
      omega
    -- Rewrite per p
    dsimp only [evalQBandC]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [qBand_inner_sum_split K d q ε (ΔD1 p) (blk + p.val) α hα_lt]
    let gL : ℕ → ℚ := fun u => if α ≤ u then cNat ΔD1 p (u - α) else 0
    let gR : ℕ → ℚ := fun u => if u < α then cNat ΔD1 p (u + a - α) else 0
    have hp1 : ∑ u ∈ Finset.Ico α a,
        (if h : u - α < a then ΔD1 p ⟨u - α, h⟩ else 0) * (ε ((blk + p.val) * a + u) : ℚ) =
        ∑ u ∈ Finset.range a, gL u * (ε ((blk + p.val) * a + u) : ℚ) := by
      rw [← Finset.sum_subset (s₁ := Finset.Ico α a) (s₂ := Finset.range a)
        (by intro u hu; rw [Finset.mem_Ico] at hu; exact Finset.mem_range.mpr hu.2)
        (fun u hu hnot => by
          rw [Finset.mem_range] at hu; rw [Finset.mem_Ico] at hnot
          simp [gL, show ¬ α ≤ u by omega])]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [Finset.mem_Ico] at hu; simp only [gL, hu.1, ↓reduceIte, cNat]; rfl
    have hp2 : ∑ u ∈ Finset.range α,
        (if h : u + a - α < a then ΔD1 p ⟨u + a - α, h⟩ else 0) *
          (ε ((blk + p.val + 1) * a + u) : ℚ) =
        ∑ u ∈ Finset.range a, gR u * (ε ((blk + p.val + 1) * a + u) : ℚ) := by
      rw [← Finset.sum_subset (s₁ := Finset.range α) (s₂ := Finset.range a)
        (by intro u hu; rw [Finset.mem_range] at hu ⊢; omega)
        (fun u _ hnot => by rw [Finset.mem_range] at hnot; simp [gR, hnot])]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [Finset.mem_range] at hu; simp only [gR, hu, ↓reduceIte, cNat]; rfl
    rw [hp1, hp2,
      qBand_block_sum_decomp K d q hq hd_lo hd_hi hK_lo ε hqb (blk + p.val) gL,
      qBand_block_sum_decomp K d q hq hd_lo hd_hi hK_lo ε hqb (blk + p.val + 1) gR]
    have hgL0 : gL 0 = 0 := by simp [gL, show ¬ α ≤ 0 by omega]
    have hgR0 : gR 0 = cNat ΔD1 p (a - α) := by simp [gR, hα_pos]
    -- Helper: for any x ≤ D, cNat ΔD1 p x = cNat ΔD1 p 0
    have hleft_const : ∀ x ≤ D, cNat ΔD1 p x = cNat ΔD1 p 0 := by
      intro x hx
      symm
      refine hconst_seg p 0 x (Nat.zero_le x) (by omega) (fun r _ hr2 hmem => ?_)
      by_cases hD1 : min d (q - d) = 1
      · simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
          Finset.mem_Ico] at hmem
        rcases hmem with rfl | rfl | ⟨k, ⟨hk1, hkq⟩, rfl⟩
        · omega
        · omega
        · have hge : K ≤ qBandLo K d q k := by
            by_cases h1 : k = 1; · subst h1; omega
            · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 k le_rfl (by omega) hkq; omega
          omega
      · simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> omega
    -- Helper: for any x with a - D ≤ x < a, cNat ΔD1 p x = cNat ΔD1 p (a - 1)
    have hright_const : ∀ x, a - D ≤ x → x < a → cNat ΔD1 p x = cNat ΔD1 p (a - 1) := by
      intro x hx1 hx2
      refine hconst_seg p x (a - 1) (by omega) (by omega) (fun r hr1 hr2 hmem => ?_)
      by_cases hD1 : min d (q - d) = 1
      · simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
          Finset.mem_Ico] at hmem
        rcases hmem with rfl | rfl | ⟨k, ⟨hk1, hkq⟩, rfl⟩
        · omega
        · omega
        · have hle : qBandLo K d q k ≤ a - K - 1 := by
            by_cases h1 : k = q - 1; · subst h1; omega
            · have := qBand_mono K d q hq hd_lo hd_hi hK_lo k (q - 1) hk1 (by omega) (by omega); omega
          omega
      · simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> omega
    -- 1. Evaluate band m itself!
    have hband_m :
        (gL (qBandLo K d q m) + ∑ u ∈ Finset.Ioc (qBandLo K d q m) (qBandHi K d q m),
          (gL u - gL (qBandLo K d q m)) * (ε ((blk + p.val) * a + u) : ℚ)) +
        (gR (qBandLo K d q m) + ∑ u ∈ Finset.Ioc (qBandLo K d q m) (qBandHi K d q m),
          (gR u - gR (qBandLo K d q m)) * (ε ((blk + p.val + 1) * a + u) : ℚ)) =
        cNat ΔD1 p (a - 1) +
        cNat ΔD1 p 0 * qBandUpperTail K d q ε α (blk + p.val) -
        cNat ΔD1 p (a - 1) * qBandUpperTail K d q ε α (blk + p.val + 1) := by
      have hw_m := hband_w m hm1 hmq
      have hlt_m := hband_lt m hm1 hmq
      rw [qBandUpperTail_eq_of_mem_band K d q hq hd_lo hd_hi hK_lo ε m α (blk + p.val) hm1 hmq hm_lo hm_hi,
          qBandUpperTail_eq_of_mem_band K d q hq hd_lo hd_hi hK_lo ε m α (blk + p.val + 1) hm1 hmq hm_lo hm_hi]
      by_cases hα_lo : α = qBandLo K d q m
      · -- α = lo m
        subst hα_lo
        have h1L : gL (qBandLo K d q m) = cNat ΔD1 p 0 := by simp [gL]
        have h1R : gR (qBandLo K d q m) = 0 := by simp [gR]
        have hsumL : ∑ u ∈ Finset.Ioc (qBandLo K d q m) (qBandHi K d q m),
            (gL u - gL (qBandLo K d q m)) * (ε ((blk + p.val) * a + u) : ℚ) = 0 := by
          refine Finset.sum_eq_zero (fun u hu => ?_)
          rw [Finset.mem_Ioc] at hu
          have hgu : gL u = cNat ΔD1 p 0 := by
            simp only [gL, show qBandLo K d q m ≤ u by omega, ↓reduceIte]
            exact hleft_const (u - qBandLo K d q m) (by omega)
          rw [hgu, h1L, sub_self, zero_mul]
        have hsumR : ∑ u ∈ Finset.Ioc (qBandLo K d q m) (qBandHi K d q m),
            (gR u - gR (qBandLo K d q m)) * (ε ((blk + p.val + 1) * a + u) : ℚ) = 0 := by
          refine Finset.sum_eq_zero (fun u hu => ?_)
          rw [Finset.mem_Ioc] at hu
          simp [gR, show ¬ u < qBandLo K d q m by omega]
        have htot1 : ∑ u ∈ Finset.Icc (qBandLo K d q m) (qBandHi K d q m),
            (ε ((blk + p.val) * a + u) : ℚ) = 1 := by exact_mod_cast hqb.2.2.1 (blk + p.val) m hm1 hmq
        have htot2 : ∑ u ∈ Finset.Icc (qBandLo K d q m) (qBandHi K d q m),
            (ε ((blk + p.val + 1) * a + u) : ℚ) = 1 := by exact_mod_cast hqb.2.2.1 (blk + p.val + 1) m hm1 hmq
        rw [hsumL, hsumR, h1L, h1R, htot1, htot2]; ring
      · -- lo m < α ≤ hi m
        have h1L : gL (qBandLo K d q m) = 0 := by simp [gL, show ¬ α ≤ qBandLo K d q m by omega]
        have h1R : gR (qBandLo K d q m) = cNat ΔD1 p (a - 1) := by
          simp only [gR, show qBandLo K d q m < α by omega, ↓reduceIte]
          exact hright_const (qBandLo K d q m + a - α) (by omega) (by omega)
        have hsub : Finset.Icc α (qBandHi K d q m) ⊆
            Finset.Ioc (qBandLo K d q m) (qBandHi K d q m) := by
          intro u hu; rw [Finset.mem_Icc] at hu; rw [Finset.mem_Ioc]; omega
        have hsumL : ∑ u ∈ Finset.Ioc (qBandLo K d q m) (qBandHi K d q m),
            (gL u - gL (qBandLo K d q m)) * (ε ((blk + p.val) * a + u) : ℚ) =
            cNat ΔD1 p 0 * ∑ u ∈ Finset.Icc α (qBandHi K d q m), (ε ((blk + p.val) * a + u) : ℚ) := by
          rw [h1L, Finset.mul_sum]
          rw [← Finset.sum_subset hsub (fun u hu hnot => by
            rw [Finset.mem_Ioc] at hu; rw [Finset.mem_Icc] at hnot
            simp [gL, show ¬ α ≤ u by omega])]
          refine Finset.sum_congr rfl (fun u hu => ?_)
          rw [Finset.mem_Icc] at hu
          simp only [gL, hu.1, ↓reduceIte, sub_zero]
          rw [hleft_const (u - α) (by omega)]
        have hsumR : ∑ u ∈ Finset.Ioc (qBandLo K d q m) (qBandHi K d q m),
            (gR u - gR (qBandLo K d q m)) * (ε ((blk + p.val + 1) * a + u) : ℚ) =
            - cNat ΔD1 p (a - 1) * ∑ u ∈ Finset.Icc α (qBandHi K d q m),
              (ε ((blk + p.val + 1) * a + u) : ℚ) := by
          rw [h1R, Finset.mul_sum]
          rw [← Finset.sum_subset hsub (fun u hu hnot => by
            rw [Finset.mem_Ioc] at hu; rw [Finset.mem_Icc] at hnot
            have hlt_u : u < α := by omega
            simp only [gR, hlt_u, ↓reduceIte]
            rw [hright_const (u + a - α) (by omega) (by omega), sub_self, zero_mul])]
          refine Finset.sum_congr rfl (fun u hu => ?_)
          rw [Finset.mem_Icc] at hu
          simp only [gR, show ¬ u < α by omega, ↓reduceIte]
          ring
        rw [hsumL, hsumR, h1L, h1R]; ring
    -- 2. For every band j ≠ m, the X_u coefficients vanish!
    have hband_other : ∀ j ∈ Finset.Ico 1 q, j ≠ m →
        (gL (qBandLo K d q j) + ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (gL u - gL (qBandLo K d q j)) * (ε ((blk + p.val) * a + u) : ℚ)) +
        (gR (qBandLo K d q j) + ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (gR u - gR (qBandLo K d q j)) * (ε ((blk + p.val + 1) * a + u) : ℚ)) =
        if m < j then cNat ΔD1 p (qBandLo K d q j - α)
        else cNat ΔD1 p (qBandLo K d q j + a - α) := by
      intro j hj hne
      rw [Finset.mem_Ico] at hj
      have hlt_j := hband_lt j hj.1 hj.2
      have hbd_j := hband_bound j hj.1 hj.2
      rcases lt_or_gt_of_ne hne with hjm | hmj
      · -- j < m ⇒ hi j < lo m ≤ α (pure shift 1)
        have hhi_lt : qBandHi K d q j < α := by
          have := qBand_mono K d q hq hd_lo hd_hi hK_lo j m hj.1 hjm hmq; omega
        rw [ite_neg' (by omega)]
        have hL0 : gL (qBandLo K d q j) = 0 ∧
            ∀ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j), gL u = 0 :=
          ⟨by simp [gL, show ¬ α ≤ qBandLo K d q j by omega],
           fun u hu => by rw [Finset.mem_Ioc] at hu; simp [gL, show ¬ α ≤ u by omega]⟩
        have hR_eq : ∀ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
            gR u = gR (qBandLo K d q j) := by
          intro u hu
          rw [Finset.mem_Ioc] at hu
          simp only [gR, show u < α by omega, show qBandLo K d q j < α by omega, ↓reduceIte]
          symm
          refine hconst_seg p (qBandLo K d q j + a - α) (u + a - α) (by omega) (by omega)
            (fun r hr1 hr2 hmem => ?_)
          -- Check lo j + a - α > K + D + 1 and hi j + a - α ≤ a - K + D (for D ≥ 2)
          -- or lo j + a - α ∉ E_2 (for D = 1)
          by_cases hD1 : min d (q - d) = 1
          · simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
              Finset.mem_Ico] at hmem
            have hw1 : qBandHi K d q j = qBandLo K d q j + 1 := by
              simp only [qBandLo, qBandHi]
              rcases (show d = 1 ∨ d = q - 1 by omega) with hd1 | hdq1 <;> omega
            have hwm1 : qBandHi K d q m = qBandLo K d q m + 1 := by
              simp only [qBandLo, qBandHi]
              rcases (show d = 1 ∨ d = q - 1 by omega) with hd1 | hdq1 <;> omega
            have hr_eq : r = qBandLo K d q j + a - α := by omega
            have hlo_ge : K ≤ qBandLo K d q j := by
              by_cases h1 : j = 1; · subst h1; omega
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 j le_rfl (by omega) hj.2; omega
            rcases hmem with h1 | h2 | ⟨k, ⟨hk1, hkq⟩, hk_eq⟩
            · omega
            · omega
            · -- lo k + 2 = lo j + a - α
              have hD1_or : d = 1 ∨ d = q - 1 := by omega
              have hmul : ∀ x y : ℕ, x < y → x * K + K ≤ y * K := by
                intro x y hxy; calc x * K + K = (x + 1) * K := by ring
                  _ ≤ y * K := Nat.mul_le_mul_right K hxy
              have hmul_eq : (q + j - m) * K + m * K = q * K + j * K := by
                have : q + j - m + m = q + j := by omega
                calc (q + j - m) * K + m * K = (q + j - m + m) * K := by ring
                  _ = (q + j) * K := by rw [this]
                  _ = q * K + j * K := by ring
              rcases lt_trichotomy k (q + j - m) with hlt | heq | hgt
              · have := hmul k (q + j - m) hlt
                simp only [qBandLo] at hk_eq hr_eq hm_lo hm_hi hwm1
                rcases hD1_or with hd1 | hdq1 <;> omega
              · subst heq
                simp only [qBandLo] at hk_eq hr_eq hm_lo hm_hi hwm1
                rcases hD1_or with hd1 | hdq1 <;> omega
              · have := hmul (q + j - m) k hgt
                simp only [qBandLo] at hk_eq hr_eq hm_lo hm_hi hwm1
                rcases hD1_or with hd1 | hdq1 <;> omega
          · simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
            have hlo_ge : K ≤ qBandLo K d q j := by
              by_cases h1 : j = 1; · subst h1; omega
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 j le_rfl (by omega) hj.2; omega
            have hhi_m_le : qBandHi K d q m ≤ a - K := by
              by_cases h1 : m = q - 1; · subst h1; omega
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo m (q - 1) hm1 (by omega) (by omega)
                have := hband_lt (q - 1) (by omega) (by omega); omega
            have hgap_jm : qBandHi K d q j + (K - D) ≤ qBandLo K d q m := by
              have h1 := hband_gap j hj.1 (by omega)
              by_cases h2 : j + 1 = m; · subst h2; exact h1
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (j + 1) m (by omega) (by omega) hmq
                have := hband_lt (j + 1) (by omega) (by omega); omega
            rcases hmem with rfl | rfl | rfl | rfl <;> omega
        have hsumL : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
            (gL u - gL (qBandLo K d q j)) * (ε ((blk + p.val) * a + u) : ℚ) = 0 :=
          Finset.sum_eq_zero (fun u hu => by rw [hL0.2 u hu, hL0.1, sub_self, zero_mul])
        have hsumR : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
            (gR u - gR (qBandLo K d q j)) * (ε ((blk + p.val + 1) * a + u) : ℚ) = 0 :=
          Finset.sum_eq_zero (fun u hu => by rw [hR_eq u hu, sub_self, zero_mul])
        rw [hsumL, hsumR, hL0.1]; simp [gR, show qBandLo K d q j < α by omega]
      · -- m < j ⇒ α ≤ hi m < lo j (pure shift 0)
        have hlo_gt : α < qBandLo K d q j := by
          have := qBand_mono K d q hq hd_lo hd_hi hK_lo m j hm1 hmj hj.2; omega
        rw [ite_pos' hmj]
        have hR0 : gR (qBandLo K d q j) = 0 ∧
            ∀ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j), gR u = 0 :=
          ⟨by simp [gR, show ¬ qBandLo K d q j < α by omega],
           fun u hu => by rw [Finset.mem_Ioc] at hu; simp [gR, show ¬ u < α by omega]⟩
        have hL_eq : ∀ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
            gL u = gL (qBandLo K d q j) := by
          intro u hu
          rw [Finset.mem_Ioc] at hu
          simp only [gL, show α ≤ u by omega, show α ≤ qBandLo K d q j by omega, ↓reduceIte]
          symm
          refine hconst_seg p (qBandLo K d q j - α) (u - α) (by omega) (by omega)
            (fun r hr1 hr2 hmem => ?_)
          by_cases hD1 : min d (q - d) = 1
          · simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
              Finset.mem_Ico] at hmem
            have hw1 : qBandHi K d q j = qBandLo K d q j + 1 := by
              simp only [qBandLo, qBandHi]
              rcases (show d = 1 ∨ d = q - 1 by omega) with hd1 | hdq1 <;> omega
            have hwm1 : qBandHi K d q m = qBandLo K d q m + 1 := by
              simp only [qBandLo, qBandHi]
              rcases (show d = 1 ∨ d = q - 1 by omega) with hd1 | hdq1 <;> omega
            have hr_eq : r = qBandLo K d q j - α := by omega
            have hgap_mj : qBandHi K d q m + (K - D) ≤ qBandLo K d q j := by
              have h1 := hband_gap m hm1 (by omega)
              by_cases h2 : m + 1 = j; · subst h2; exact h1
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (m + 1) j (by omega) (by omega) hj.2
                have := hband_lt (m + 1) (by omega) (by omega); omega
            rcases hmem with h1 | h2 | ⟨k, ⟨hk1, hkq⟩, hk_eq⟩
            · omega
            · omega
            · have hD1_or : d = 1 ∨ d = q - 1 := by omega
              have hmul : ∀ x y : ℕ, x < y → x * K + K ≤ y * K := by
                intro x y hxy; calc x * K + K = (x + 1) * K := by ring
                  _ ≤ y * K := Nat.mul_le_mul_right K hxy
              have hmul_eq : (j - m) * K + m * K = j * K := by
                have : j - m + m = j := by omega
                calc (j - m) * K + m * K = (j - m + m) * K := by ring
                  _ = j * K := by rw [this]
              rcases lt_trichotomy k (j - m) with hlt | heq | hgt
              · have := hmul k (j - m) hlt
                simp only [qBandLo] at hk_eq hr_eq hm_lo hm_hi hwm1
                rcases hD1_or with hd1 | hdq1 <;> omega
              · subst heq
                simp only [qBandLo] at hk_eq hr_eq hm_lo hm_hi hwm1
                rcases hD1_or with hd1 | hdq1 <;> omega
              · have := hmul (j - m) k hgt
                simp only [qBandLo] at hk_eq hr_eq hm_lo hm_hi hwm1
                rcases hD1_or with hd1 | hdq1 <;> omega
          · simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hmem
            have hgap_mj : qBandHi K d q m + (K - D) ≤ qBandLo K d q j := by
              have h1 := hband_gap m hm1 (by omega)
              by_cases h2 : m + 1 = j; · subst h2; exact h1
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (m + 1) j (by omega) (by omega) hj.2
                have := hband_lt (m + 1) (by omega) (by omega); omega
            have hhi_le : qBandHi K d q j ≤ a - K := by
              by_cases h1 : j = q - 1; · subst h1; omega
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo j (q - 1) hj.1 (by omega) (by omega)
                have := hband_lt (q - 1) (by omega) (by omega); omega
            have hlo_m_ge : K ≤ qBandLo K d q m := by
              by_cases h1 : m = 1; · subst h1; omega
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 m le_rfl (by omega) hmq; omega
            rcases hmem with rfl | rfl | rfl | rfl
            · omega
            · omega
            · -- K + D + 1: split j = m + 1 vs j ≥ m + 2
              by_cases hj1 : j = m + 1
              · subst hj1
                have hdiff : qBandHi K d q (m + 1) - qBandLo K d q m ≤ K + D + 1 := by
                  simp only [qBandLo, qBandHi]
                  have : (m + 1) * K = m * K + K := by ring
                  omega
                omega
              · have hdiff : qBandHi K d q m + (2 * K - D) ≤ qBandLo K d q j := by
                  simp only [qBandLo, qBandHi]
                  have : m * K + 2 * K ≤ j * K := by
                    calc m * K + 2 * K = (m + 2) * K := by ring
                      _ ≤ j * K := Nat.mul_le_mul_right K (by omega)
                  omega
                omega
            · omega
        have hsumL : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
            (gL u - gL (qBandLo K d q j)) * (ε ((blk + p.val) * a + u) : ℚ) = 0 :=
          Finset.sum_eq_zero (fun u hu => by rw [hL_eq u hu, sub_self, zero_mul])
        have hsumR : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
            (gR u - gR (qBandLo K d q j)) * (ε ((blk + p.val + 1) * a + u) : ℚ) = 0 :=
          Finset.sum_eq_zero (fun u hu => by rw [hR0.2 u hu, hR0.1, sub_self, zero_mul])
        rw [hsumL, hsumR, hR0.1]; simp [gL, show α ≤ qBandLo K d q j by omega]
    -- 3. Combine band m and the other q - 1 bands + {0}
    have hsplit_sum : (gL 0 + ∑ j ∈ Finset.Ico 1 q, (gL (qBandLo K d q j) +
          ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
            (gL u - gL (qBandLo K d q j)) * (ε ((blk + p.val) * a + u) : ℚ))) +
        (gR 0 + ∑ j ∈ Finset.Ico 1 q, (gR (qBandLo K d q j) +
          ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
            (gR u - gR (qBandLo K d q j)) * (ε ((blk + p.val + 1) * a + u) : ℚ))) =
        (cNat ΔD1 p (a - 1) +
         cNat ΔD1 p 0 * qBandUpperTail K d q ε α (blk + p.val) -
         cNat ΔD1 p (a - 1) * qBandUpperTail K d q ε α (blk + p.val + 1)) +
        (cNat ΔD1 p (a - α) + ∑ j ∈ (Finset.Ico 1 q).erase m,
          if m < j then cNat ΔD1 p (qBandLo K d q j - α)
          else cNat ΔD1 p (qBandLo K d q j + a - α)) := by
      rw [hgL0, hgR0, zero_add]
      have hadd_sum : (∑ j ∈ Finset.Ico 1 q, (gL (qBandLo K d q j) +
            ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
              (gL u - gL (qBandLo K d q j)) * (ε ((blk + p.val) * a + u) : ℚ))) +
          (∑ j ∈ Finset.Ico 1 q, (gR (qBandLo K d q j) +
            ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
              (gR u - gR (qBandLo K d q j)) * (ε ((blk + p.val + 1) * a + u) : ℚ))) =
          (cNat ΔD1 p (a - 1) +
           cNat ΔD1 p 0 * qBandUpperTail K d q ε α (blk + p.val) -
           cNat ΔD1 p (a - 1) * qBandUpperTail K d q ε α (blk + p.val + 1)) +
          ∑ j ∈ (Finset.Ico 1 q).erase m,
            if m < j then cNat ΔD1 p (qBandLo K d q j - α)
            else cNat ΔD1 p (qBandLo K d q j + a - α) := by
        rw [← Finset.sum_add_distrib]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨hm1, hmq⟩), hband_m]
        congr 1
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_erase] at hj
        exact hband_other j hj.2 hj.1
      linarith
    rw [hsplit_sum]
    suffices hmid : cNat ΔD1 p (a - α) + ∑ j ∈ (Finset.Ico 1 q).erase m,
          (if m < j then cNat ΔD1 p (qBandLo K d q j - α)
           else cNat ΔD1 p (qBandLo K d q j + a - α)) =
        ∑ j ∈ Finset.Ico 1 q, cNat ΔD1 p (qBandLo K d q j - 1) by
      linarith
    -- Bijection between (Finset.range q).erase m and Finset.Ico 1 q via j ↦ (j + q - m) % q!
    let ptα : ℕ → ℕ := fun j => if j = 0 then a - α else if m < j then qBandLo K d q j - α else qBandLo K d q j + a - α
    have hlhs_eq : cNat ΔD1 p (a - α) + ∑ j ∈ (Finset.Ico 1 q).erase m,
          (if m < j then cNat ΔD1 p (qBandLo K d q j - α)
           else cNat ΔD1 p (qBandLo K d q j + a - α)) =
        ∑ j ∈ (Finset.range q).erase m, cNat ΔD1 p (ptα j) := by
      have hrg : (Finset.range q).erase m = insert 0 ((Finset.Ico 1 q).erase m) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrg, Finset.sum_insert (by simp)]
      simp only [ptα, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_erase, Finset.mem_Ico] at hj
      have hj0 : j ≠ 0 := by omega
      simp only [hj0, ↓reduceIte]
      split_ifs <;> rfl
    rw [hlhs_eq]
    let φ : ℕ → ℕ := fun j => (j + q - m) % q
    refine Finset.sum_nbij φ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_range] at hj
      have hlt := Nat.mod_lt (j + q - m) (by omega : 0 < q)
      have hpos : 1 ≤ φ j := by
        dsimp only [φ]
        by_cases h : j < m
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have h1 : j + q - m = (j - m) + q := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      exact Finset.mem_Ico.mpr ⟨hpos, hlt⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at hj₁ hj₂
      dsimp only [φ] at heq
      have h1 : (j₁ + q - m) % q = if j₁ < m then j₁ + q - m else j₁ - m := by
        by_cases h : j₁ < m
        · rw [ite_pos' h, Nat.mod_eq_of_lt (by omega)]
        · rw [ite_neg' h]; have : j₁ + q - m = (j₁ - m) + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (j₂ + q - m) % q = if j₂ < m then j₂ + q - m else j₂ - m := by
        by_cases h : j₂ < m
        · rw [ite_pos' h, Nat.mod_eq_of_lt (by omega)]
        · rw [ite_neg' h]; have : j₂ + q - m = (j₂ - m) + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at heq
      split_ifs at heq <;> omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Ico] at hk
      refine ⟨(k + m) % q, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩), ?_⟩
      · by_cases h : k + m < q
        · rw [Nat.mod_eq_of_lt h]; omega
        · have : k + m = (k + m - q) + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · dsimp only [φ]
        by_cases h : k + m < q
        · rw [Nat.mod_eq_of_lt h]
          have : k + m + q - m = k + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk.2]
        · have hmod : (k + m) % q = k + m - q := by
            have h1 : k + m = (k + m - q) + q := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have h2 : k + m - q + q - m = k := by omega
          rw [h2, Nat.mod_eq_of_lt hk.2]
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_range] at hj
      have hφ_eq : φ j = if j < m then j + q - m else j - m := by
        dsimp only [φ]
        by_cases h : j < m
        · rw [ite_pos' h, Nat.mod_eq_of_lt (by omega)]
        · rw [ite_neg' h]; have h1 : j + q - m = (j - m) + q := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      generalize hk_def : φ j = k at hφ_eq ⊢
      have hk_ge1 : 1 ≤ k := by split_ifs at hφ_eq <;> omega
      have hk_lt : k < q := by split_ifs at hφ_eq <;> omega
      have hptα_lt : ptα j < a := by
        dsimp only [ptα]
        by_cases hj0 : j = 0
        · subst hj0; simp only [↓reduceIte]; omega
        · rw [ite_neg' hj0]
          by_cases hmj : m < j
          · rw [ite_pos' hmj]; have := hband_bound j (by omega) hj.2; have := hband_lt j (by omega) hj.2; omega
          · rw [ite_neg' hmj]
            have := qBand_mono K d q hq hd_lo hd_hi hK_lo j m (by omega) (by omega) hmq
            have := hband_lt j (by omega) hj.2; omega
      have hlo_k_lt : qBandLo K d q k - 1 < a := by
        have := hband_bound k hk_ge1 hk_lt; have := hband_lt k hk_ge1 hk_lt; omega
      refine hsame p (ptα j) (qBandLo K d q k - 1) hptα_lt hlo_k_lt ?_
      intro c hc
      by_cases hD1 : min d (q - d) = 1
      · -- D = 1: c ∈ {1, 2} ∪ {lo l + 2 | 1 ≤ l < q}
        simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
          Finset.mem_Ico] at hc
        have hlo_k_ge : K ≤ qBandLo K d q k := by
          by_cases h1 : k = 1; · subst h1; omega
          · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 k le_rfl (by omega) hk_lt; omega
        have hptα_ge3 : 3 ≤ ptα j := by
          dsimp only [ptα]
          by_cases hj0 : j = 0
          · subst hj0; simp only [↓reduceIte]
            have hle : qBandHi K d q m ≤ a - K := by
              by_cases h1 : m = q - 1; · subst h1; omega
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo m (q - 1) hm1 (by omega) (by omega)
                have := hband_lt (q - 1) (by omega) (by omega); omega
            omega
          · rw [ite_neg' hj0]
            by_cases hmj : m < j
            · rw [ite_pos' hmj]
              have h1 := hband_gap m hm1 (by omega)
              have hle : qBandLo K d q (m + 1) ≤ qBandLo K d q j := by
                by_cases h2 : m + 1 = j; · subst h2; exact le_rfl
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (m + 1) j (by omega) (by omega) hj.2
                  have := hband_lt (m + 1) (by omega) (by omega); omega
              omega
            · rw [ite_neg' hmj]
              have hge : K ≤ qBandLo K d q j := by
                by_cases h1 : j = 1; · subst h1; omega
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 j le_rfl (by omega) hj.2; omega
              omega
        rcases hc with rfl | rfl | ⟨l, ⟨hl1, hlq⟩, rfl⟩
        · exact ⟨fun _ => by omega, fun _ => by omega⟩
        · exact ⟨fun _ => by omega, fun _ => by omega⟩
        · -- Compare lo l + 2 < ptα j ↔ lo l + 2 < lo k - 1 (↔ l < k)!
          have hlo_k_cmp : qBandLo K d q l + 2 < qBandLo K d q k - 1 ↔ l < k := by
            constructor
            · intro hlt
              by_contra hge
              have hle : qBandLo K d q k ≤ qBandLo K d q l := by
                by_cases heq : k = l; · subst heq; exact le_rfl
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo k l hk_ge1 (by omega) hlq
                  have := hband_lt k hk_ge1 hk_lt; omega
              omega
            · intro hlt
              have h1 := hband_gap l hl1 (by omega)
              have h2 := hband_lt l hl1 hlq
              have hle : qBandLo K d q (l + 1) ≤ qBandLo K d q k := by
                by_cases heq : l + 1 = k; · subst heq; exact le_rfl
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (l + 1) k (by omega) (by omega) hk_lt
                  have := hband_lt (l + 1) (by omega) (by omega); omega
              omega
          rw [hlo_k_cmp]
          have hD1_or : d = 1 ∨ d = q - 1 := by omega
          have hwm1 : qBandHi K d q m = qBandLo K d q m + 1 := by
            simp only [qBandLo, qBandHi]; omega
          have hlK : ∀ x y : ℕ, x < y → x * K + K ≤ y * K := by
            intro x y hxy; calc x * K + K = (x + 1) * K := by ring
              _ ≤ y * K := Nat.mul_le_mul_right K hxy
          dsimp only [ptα]
          by_cases hj0 : j = 0
          · subst hj0; simp only [↓reduceIte]
            have hk_val : k = q - m := by split_ifs at hφ_eq <;> omega
            have hmul_k : k * K + m * K = q * K := by
              have : k + m = q := by omega
              calc k * K + m * K = (k + m) * K := by ring
                _ = q * K := by rw [this]
            constructor
            · intro hlt; by_contra hge
              have := Nat.mul_le_mul_right K (show k ≤ l by omega)
              simp only [qBandLo] at hlt hm_lo hm_hi hwm1
              rcases hD1_or with hd1 | hdq1 <;> omega
            · intro hlk
              have := hlK l k hlk
              simp only [qBandLo] at hm_lo hm_hi hwm1 ⊢
              rcases hD1_or with hd1 | hdq1 <;> omega
          · rw [ite_neg' hj0]
            by_cases hmj : m < j
            · rw [ite_pos' hmj]
              have hk_val : k = j - m := by split_ifs at hφ_eq <;> omega
              have hmul_k : k * K + m * K = j * K := by
                have : k + m = j := by omega
                calc k * K + m * K = (k + m) * K := by ring
                  _ = j * K := by rw [this]
              constructor
              · intro hlt; by_contra hge
                have := Nat.mul_le_mul_right K (show k ≤ l by omega)
                simp only [qBandLo] at hlt hm_lo hm_hi hwm1
                rcases hD1_or with hd1 | hdq1 <;> omega
              · intro hlk
                have := hlK l k hlk
                simp only [qBandLo] at hm_lo hm_hi hwm1 ⊢
                rcases hD1_or with hd1 | hdq1 <;> omega
            · rw [ite_neg' hmj]
              have hk_val : k = j + q - m := by split_ifs at hφ_eq <;> omega
              have hmul_k : k * K + m * K = j * K + q * K := by
                have : k + m = j + q := by omega
                calc k * K + m * K = (k + m) * K := by ring
                  _ = (j + q) * K := by rw [this]
                  _ = j * K + q * K := by ring
              constructor
              · intro hlt; by_contra hge
                have := Nat.mul_le_mul_right K (show k ≤ l by omega)
                simp only [qBandLo] at hlt hm_lo hm_hi hwm1
                rcases hD1_or with hd1 | hdq1 <;> omega
              · intro hlk
                have := hlK l k hlk
                simp only [qBandLo] at hm_lo hm_hi hwm1 ⊢
                rcases hD1_or with hd1 | hdq1 <;> omega
      · -- D ≥ 2: c ∈ {D, D + 1, K + D + 1, a - K + D}
        have hD2 : 2 ≤ D := by omega
        simp only [qBandCutED1, hD1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hc
        have hlo_k_ge : K ≤ qBandLo K d q k := by
          by_cases h1 : k = 1; · subst h1; omega
          · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 k le_rfl (by omega) hk_lt; omega
        have hlo_k_le : qBandLo K d q k ≤ a - K - 1 := by
          by_cases h1 : k = q - 1; · subst h1; omega
          · have := qBand_mono K d q hq hd_lo hd_hi hK_lo k (q - 1) hk_ge1 (by omega) (by omega)
            have := hband_lt k hk_ge1 hk_lt; omega
        have hptα_bounds : D + 1 < ptα j ∧ ptα j ≤ a - K + D := by
          dsimp only [ptα]
          by_cases hj0 : j = 0
          · subst hj0; simp only [↓reduceIte]
            have hle : qBandHi K d q m ≤ a - K := by
              by_cases h1 : m = q - 1; · subst h1; omega
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo m (q - 1) hm1 (by omega) (by omega)
                have := hband_lt (q - 1) (by omega) (by omega); omega
            have hge : K ≤ qBandLo K d q m := by
              by_cases h1 : m = 1; · subst h1; omega
              · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 m le_rfl (by omega) hmq; omega
            omega
          · rw [ite_neg' hj0]
            by_cases hmj : m < j
            · rw [ite_pos' hmj]
              have h1 := hband_gap m hm1 (by omega)
              have hle : qBandLo K d q (m + 1) ≤ qBandLo K d q j := by
                by_cases h2 : m + 1 = j; · subst h2; exact le_rfl
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (m + 1) j (by omega) (by omega) hj.2
                  have := hband_lt (m + 1) (by omega) (by omega); omega
              have hle2 : qBandLo K d q j ≤ a - K - 1 := by
                by_cases h2 : j = q - 1; · subst h2; omega
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo j (q - 1) (by omega) (by omega) (by omega)
                  have := hband_lt j (by omega) hj.2; omega
              omega
            · rw [ite_neg' hmj]
              have h1 := hband_gap j (by omega) (by omega)
              have hle : qBandLo K d q (j + 1) ≤ qBandLo K d q m := by
                by_cases h2 : j + 1 = m; · subst h2; exact le_rfl
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (j + 1) m (by omega) (by omega) hmq
                  have := hband_lt (j + 1) (by omega) (by omega); omega
              have hlt_j := hband_lt j (by omega) hj.2
              have hge_j : K ≤ qBandLo K d q j := by
                by_cases h2 : j = 1; · subst h2; omega
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 j le_rfl (by omega) hj.2; omega
              omega
        rcases hc with rfl | rfl | rfl | rfl
        · exact ⟨fun _ => by omega, fun _ => by omega⟩
        · exact ⟨fun _ => by omega, fun _ => by omega⟩
        · -- c = K + D + 1: lo k - 1 > K + D + 1 ↔ k ≠ 1!
          have hlo_k_cmp : K + D + 1 < qBandLo K d q k - 1 ↔ k ≠ 1 := by
            by_cases hk1 : k = 1
            · subst hk1; simp only [hlo1, ne_eq, not_true_eq_false, iff_false, not_lt]; omega
            · simp only [hk1, ne_eq, not_false_eq_true, iff_true]
              have : 2 * K ≤ qBandLo K d q k := by
                simp only [qBandLo]; have := Nat.mul_le_mul_right K (show 2 ≤ k by omega); omega
              omega
          rw [hlo_k_cmp]
          dsimp only [ptα]
          by_cases hj0 : j = 0
          · subst hj0; simp only [↓reduceIte]
            by_cases hmq1 : m = q - 1
            · subst hmq1
              have hk1 : k = 1 := by split_ifs at hφ_eq <;> omega
              simp only [hk1, ne_eq, not_true_eq_false, iff_false, not_lt]
              omega
            · have hk_ne1 : k ≠ 1 := by split_ifs at hφ_eq <;> omega
              simp only [hk_ne1, ne_eq, not_false_eq_true, iff_true]
              have hhi_m : qBandHi K d q m ≤ a - 2 * K + D := by
                have h1 := hband_gap m hm1 (by omega)
                have hle : qBandLo K d q (m + 1) ≤ a - K - 1 := by
                  by_cases h2 : m + 1 = q - 1; · rw [h2, hloq1]
                  · have := qBand_mono K d q hq hd_lo hd_hi hK_lo (m + 1) (q - 1) (by omega) (by omega) (by omega)
                    have := hband_lt (m + 1) (by omega) (by omega); omega
                omega
              omega
          · rw [ite_neg' hj0]
            by_cases hmj : m < j
            · rw [ite_pos' hmj]
              by_cases hj1 : j = m + 1
              · subst hj1
                have hk1 : k = 1 := by split_ifs at hφ_eq <;> omega
                simp only [hk1, ne_eq, not_true_eq_false, iff_false, not_lt]
                have hstep : qBandLo K d q (m + 1) ≤ qBandLo K d q m + K + 1 := by
                  simp only [qBandLo]
                  have : (m + 1) * K = m * K + K := by ring
                  omega
                omega
              · have hk_ne1 : k ≠ 1 := by split_ifs at hφ_eq <;> omega
                simp only [hk_ne1, ne_eq, not_false_eq_true, iff_true]
                have hdiff : qBandHi K d q m + (2 * K - D) ≤ qBandLo K d q j := by
                  simp only [qBandLo, qBandHi]
                  have : m * K + 2 * K ≤ j * K := by
                    calc m * K + 2 * K = (m + 2) * K := by ring
                      _ ≤ j * K := Nat.mul_le_mul_right K (by omega)
                  omega
                omega
            · rw [ite_neg' hmj]
              have hk_ne1 : k ≠ 1 := by split_ifs at hφ_eq <;> omega
              simp only [hk_ne1, ne_eq, not_false_eq_true, iff_true]
              have hge_j : K ≤ qBandLo K d q j := by
                by_cases h2 : j = 1; · subst h2; omega
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo 1 j le_rfl (by omega) hj.2; omega
              have hhi_m : qBandHi K d q m ≤ a - K := by
                by_cases h2 : m = q - 1; · subst h2; omega
                · have := qBand_mono K d q hq hd_lo hd_hi hK_lo m (q - 1) hm1 (by omega) (by omega)
                  have := hband_lt (q - 1) (by omega) (by omega); omega
              omega
        · exact ⟨fun h => by omega, fun h => by omega⟩

/-- **Target 2 (`q_band_codim_le_one` — Full 3-Window `{0, D + 1, D + 2}` Mayer–Vietoris Gluing):**
For `2 ≤ q`, `1 ≤ d < q`, `D = min d (q - d)`, `2 * D + 2 ≤ K`, `a = q * K + d`,
`IsQBandGapWord K d q ε`, and `(ND_q)` at shifts `0` and `1`: if `w : Fin (Q * a) → ℚ` is
orthogonal to `V_β` for all `β ∈ {0, D + 1, D + 2}`, then `w ∈ rowspace(W_{Pa, Qa}) + ℚ · 1_{Qa}`. -/
theorem q_band_codim_le_one (K d q P Q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : 2 * min d (q - d) + 2 ≤ K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (hND0 : (augmentedQBandHankel K d q P Q 0 ε).rank =
      P * (qBandFreeOffsets K d q).card + 1)
    (hND1 : (augmentedQBandHankel K d q P Q 1 ε).rank =
      P * (qBandFreeOffsets K d q).card + 1)
    (w : Fin (Q * (q * K + d)) → ℚ)
    (hw : ∀ β ∈ ({0, min d (q - d) + 1, min d (q - d) + 2} : Finset ℕ),
      ∀ v : Fin (Q * (q * K + d)) → ℚ,
        (∀ i : Fin (Q * (q * K + d)), ε (i.val + β) ≠ 0 → v i = 0) →
        (∀ j : Fin (P * (q * K + d)),
          ∑ i : Fin (Q * (q * K + d)), v i * (ε (i.val + j.val) : ℚ) = 0) →
        ∑ i : Fin (Q * (q * K + d)), v i * w i = 0) :
    ∃ (c : Fin (P * (q * K + d)) → ℚ) (lam : ℚ),
      ∀ i : Fin (Q * (q * K + d)),
        w i = lam + ∑ j : Fin (P * (q * K + d)), c j * (ε (i.val + j.val) : ℚ) := by
  let D := min d (q - d)
  let a := q * K + d
  have hD_pos : 1 ≤ D := by omega
  have hK_lo : D + 1 ≤ K := by omega
  have h2K : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  have ha_pos : 0 < a := by omega
  have hQ_pos : 1 ≤ Q := augmentedQBandHankel_rank_imp_Q_pos K d q P Q 0 ε hND0
  obtain ⟨hband_lt, _, _, _, ⟨hlo1, hhi1⟩, ⟨hloq1, hhiq1⟩, hband_bound⟩ :=
    qBand_props K d q hq hd_lo hd_hi hK_lo
  obtain ⟨hf_disj, hf_one, hf_zero, hf_am1, hf_K, _, _⟩ :=
    qBand_avoidance_facts K d q hq hd_lo hd_hi hK
  -- Helper: block-indexed view of w and flat-to-block conversion
  let wBlk : Fin Q → Fin a → ℚ := fun blk α =>
    w ⟨blk.val * a + α.val, by
      have h1 : blk.val * a + α.val < (blk.val + 1) * a := by
        have : (blk.val + 1) * a = blk.val * a + a := by ring
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right a blk.isLt)⟩
  have hflat_eval : ∀ (c : Fin P → Fin a → ℚ) (blk : Fin Q) (α : Fin a),
      evalQBandC K d q P ε c blk.val α.val =
      ∑ j : Fin (P * a),
        c ⟨j.val / a, (Nat.div_lt_iff_lt_mul ha_pos).mpr j.isLt⟩
          ⟨j.val % a, Nat.mod_lt j.val ha_pos⟩ *
        (ε ((blk.val * a + α.val) + j.val) : ℚ) := by
    intro c blk α
    dsimp only [evalQBandC]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finProdFinEquiv (m := P) (n := a)) _ _ (fun ⟨p, δ⟩ => ?_)
    have hval : (finProdFinEquiv (p, δ)).val = p.val * a + δ.val := by
      simp [finProdFinEquiv, mul_comm, add_comm]
    have hdiv : (p.val * a + δ.val) / a = p.val := by
      rw [mul_comm, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt δ.isLt, add_zero]
    have hmod : (p.val * a + δ.val) % a = δ.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt δ.isLt]
    have hp_eq : (⟨(finProdFinEquiv (p, δ)).val / a,
        (Nat.div_lt_iff_lt_mul ha_pos).mpr (finProdFinEquiv (p, δ)).isLt⟩ : Fin P) = p :=
      Fin.ext (by dsimp only; rw [hval, hdiv])
    have hδ_eq : (⟨(finProdFinEquiv (p, δ)).val % a,
        Nat.mod_lt (finProdFinEquiv (p, δ)).val ha_pos⟩ : Fin a) = δ :=
      Fin.ext (by dsimp only; rw [hval, hmod])
    rw [hp_eq, hδ_eq, hval]
    congr 3
    dsimp only [a]
    ring
  -- Step 0: Duality extraction for β ∈ {0, D + 1, D + 2}
  have extract : ∀ β ∈ ({0, D + 1, D + 2} : Finset ℕ),
      ∃ c : Fin P → Fin a → ℚ, ∀ (blk : Fin Q) (α : Fin a),
        ¬ inQBandSupport K d q ((α.val + β) % a) → wBlk blk α = evalQBandC K d q P ε c blk.val α.val := by
    intro β hβ
    let S_β : Finset (Fin (Q * a)) := Finset.univ.filter (fun i => ε (i.val + β) = 0)
    obtain ⟨cflat, hcflat⟩ := exists_rowspace_agree_on_subset
      (fun (j : Fin (P * a)) (i : Fin (Q * a)) => (ε (i.val + j.val) : ℚ))
      S_β w (fun v hv hker => hw β hβ v (fun i hi => hv i (by simp [S_β, hi])) hker)
    let c : Fin P → Fin a → ℚ := fun p δ =>
      cflat ⟨p.val * a + δ.val, by
        have h1 : p.val * a + δ.val < (p.val + 1) * a := by
          have : (p.val + 1) * a = p.val * a + a := by ring
          omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right a p.isLt)⟩
    refine ⟨c, fun blk α hnot => ?_⟩
    have hi_mem : (⟨blk.val * a + α.val, by
        have h1 : blk.val * a + α.val < (blk.val + 1) * a := by
          have : (blk.val + 1) * a = blk.val * a + a := by ring
          omega
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right a blk.isLt)⟩ : Fin (Q * a)) ∈ S_β := by
      simp only [S_β, Finset.mem_filter, Finset.mem_univ, true_and]
      set n := blk.val * a + α.val + β
      have hn_div : n = (n / a) * a + n % a := by
        have h := Nat.div_add_mod n a; rw [mul_comm] at h; exact h.symm
      have hn_mod : n % a = (α.val + β) % a := by
        have : n = blk.val * a + (α.val + β) := by omega
        rw [this, mul_comm, Nat.mul_add_mod]
      rw [hn_div, hn_mod]
      dsimp only [inQBandSupport] at hnot
      push Not at hnot
      exact hqb.2.2.2 (n / a) ((α.val + β) % a) (Nat.mod_lt _ ha_pos) hnot.1
        (fun j hj1 hjq ⟨h1, h2⟩ => by have := hnot.2 j hj1 hjq h1; omega)
    have heq := hcflat _ hi_mem
    dsimp only [wBlk]
    rw [heq, hflat_eval c blk α]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 2
    ext
    dsimp only [c]
    have h := Nat.div_add_mod j.val a
    rw [mul_comm] at h
    exact h.symm
  obtain ⟨c0, hc0⟩ := extract 0 (by simp)
  obtain ⟨cD1, hcD1⟩ := extract (D + 1) (by simp)
  obtain ⟨cD2, hcD2⟩ := extract (D + 2) (by simp)
  -- Step 1: Glue c_base from c0 and cD1 via E_0 / E_{D+1} jump splitting
  let Δ : Fin P → Fin a → ℚ := fun p δ => cD1 p δ - c0 p δ
  have hΔ_zero : ∀ α < a, ¬ inQBandSupport K d q α →
      ¬ inQBandSupport K d q ((α + D + 1) % a) →
      ∀ blk : Fin Q, evalQBandC K d q P ε Δ blk.val α = 0 := by
    intro α hα h0 h1 blk
    have h0' : ¬ inQBandSupport K d q ((α + 0) % a) := by
      rwa [Nat.add_zero, Nat.mod_eq_of_lt hα]
    have e0 := hc0 blk ⟨α, hα⟩ h0'
    have e1 := hcD1 blk ⟨α, hα⟩ h1
    have hsub : evalQBandC K d q P ε Δ blk.val α =
        evalQBandC K d q P ε cD1 blk.val α - evalQBandC K d q P ε c0 blk.val α := by
      simp only [evalQBandC, Δ, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, ← e1, ← e0, sub_self]
  have hΔ_edge : ∀ p : Fin P, ∀ r < a - 1, r ∉ qBandCutE0 K d q → r ∉ qBandCutED1 K d q →
      cNat Δ p r = cNat Δ p (r + 1) :=
    qBand_edge_const_outside_cuts K d q P Q hq hd_lo hd_hi hK ε hqb hND0 hND1 Δ hΔ_zero
  -- Define Δ_0(p, δ) = - ∑_{r ∈ E_0, r < δ} (cNat Δ p (r + 1) - cNat Δ p r)
  let Δ0 : Fin P → Fin a → ℚ := fun p δ =>
    - ∑ r ∈ (qBandCutE0 K d q).filter (fun r => r < δ.val),
        (cNat Δ p (r + 1) - cNat Δ p r)
  let c_base : Fin P → Fin a → ℚ := fun p δ => c0 p δ - Δ0 p δ
  let ΔD1 : Fin P → Fin a → ℚ := fun p δ => cD1 p δ - c_base p δ
  -- Verify Δ_0 only jumps at E_0
  have hΔ0_cut : ∀ p : Fin P, ∀ r < a - 1, r ∉ qBandCutE0 K d q →
      cNat Δ0 p r = cNat Δ0 p (r + 1) := by
    intro p r hr hnot
    simp only [cNat, show r < a by omega, show r + 1 < a by omega, ↓reduceDIte, Δ0]
    congr 2
    ext x
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hx, hlt⟩; exact ⟨hx, by omega⟩
    · intro ⟨hx, hlt⟩
      have hne : x ≠ r := fun h => hnot (h ▸ hx)
      exact ⟨hx, by omega⟩
  -- Verify Δ_{D+1} only jumps at E_{D+1}
  have hΔD1_cut : ∀ p : Fin P, ∀ r < a - 1, r ∉ qBandCutED1 K d q →
      cNat ΔD1 p r = cNat ΔD1 p (r + 1) := by
    intro p r hr hnot
    have hstep_Δ0 : cNat Δ0 p (r + 1) - cNat Δ0 p r =
        if r ∈ qBandCutE0 K d q then -(cNat Δ p (r + 1) - cNat Δ p r) else 0 := by
      have h1 : cNat Δ0 p (r + 1) = Δ0 p ⟨r + 1, by omega⟩ := by
        dsimp only [cNat]; simp only [show r + 1 < a by omega, ↓reduceDIte]
      have h2 : cNat Δ0 p r = Δ0 p ⟨r, by omega⟩ := by
        dsimp only [cNat]; simp only [show r < a by omega, ↓reduceDIte]
      rw [h1, h2]
      dsimp only [Δ0]
      by_cases hmem : r ∈ qBandCutE0 K d q
      · rw [ite_pos' hmem]
        have hins : (qBandCutE0 K d q).filter (fun x => x < r + 1) =
            insert r ((qBandCutE0 K d q).filter (fun x => x < r)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · intro ⟨hx, hlt⟩; by_cases h : x = r; · exact Or.inl h
            · exact Or.inr ⟨hx, by omega⟩
          · intro hor; rcases hor with rfl | ⟨hx, hlt⟩
            · exact ⟨hmem, by omega⟩
            · exact ⟨hx, by omega⟩
        rw [hins, Finset.sum_insert (by simp)]
        ring
      · rw [ite_neg' hmem]
        have heq : (qBandCutE0 K d q).filter (fun x => x < r + 1) =
            (qBandCutE0 K d q).filter (fun x => x < r) := by
          ext x; simp only [Finset.mem_filter]; constructor
          · intro ⟨hx, hlt⟩; exact ⟨hx, by have : x ≠ r := fun h => hmem (h ▸ hx); omega⟩
          · intro ⟨hx, hlt⟩; exact ⟨hx, by omega⟩
        rw [heq, sub_self]
    have hrel : ∀ δ < a, cNat ΔD1 p δ = cNat Δ p δ + cNat Δ0 p δ := by
      intro δ hδ
      simp only [cNat, hδ, ↓reduceDIte, ΔD1, c_base, Δ]
      ring
    rw [hrel r (by omega), hrel (r + 1) (by omega)]
    by_cases hmem : r ∈ qBandCutE0 K d q
    · rw [ite_pos' hmem] at hstep_Δ0; linarith
    · rw [ite_neg' hmem] at hstep_Δ0
      have h0 := hΔ_edge p r hr hmem hnot
      linarith
  -- Define C, A, B
  let C : ℚ := ∑ p : Fin P, (cNat Δ0 p (a - 1) +
    ∑ j ∈ Finset.Ico 1 q, cNat Δ0 p (qBandLo K d q j - 1))
  let A : Fin P → ℚ := fun p => cNat ΔD1 p 0
  let B : Fin P → ℚ := fun p => cNat ΔD1 p (a - 1)
  -- Step 1 consequence: for all α ∉ S, wBlk blk α - evalC c_base blk α = C
  have hstep1 : ∀ (blk : Fin Q) (α : Fin a), ¬ inQBandSupport K d q α.val →
      wBlk blk α - evalQBandC K d q P ε c_base blk.val α.val = C := by
    intro blk α hnot
    have h0' : ¬ inQBandSupport K d q ((α.val + 0) % a) := by
      rwa [Nat.add_zero, Nat.mod_eq_of_lt α.isLt]
    rw [hc0 blk α h0']
    have hsub : evalQBandC K d q P ε c0 blk.val α.val -
        evalQBandC K d q P ε c_base blk.val α.val =
        evalQBandC K d q P ε Δ0 blk.val α.val := by
      simp only [evalQBandC, c_base]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun δ _ => by ring)
    rw [hsub]
    exact qBand_step1_eval_delta0 K d q P hq hd_lo hd_hi hK ε hqb Δ0 hΔ0_cut blk.val α.val α.isLt hnot
  -- Calibration at α = 1: C = ∑ p, (cNat ΔD1 p (a - 1) + ∑ j ∈ Ico 1 q, cNat ΔD1 p (lo j - 1))
  have hcalib : C = ∑ p : Fin P, (cNat ΔD1 p (a - 1) +
      ∑ j ∈ Finset.Ico 1 q, cNat ΔD1 p (qBandLo K d q j - 1)) := by
    have h1_lt : 1 < a := by omega
    have hev1 : ∀ blk : Fin Q, evalQBandC K d q P ε ΔD1 blk.val 1 = C := by
      intro blk
      have hsub : evalQBandC K d q P ε ΔD1 blk.val 1 =
          evalQBandC K d q P ε cD1 blk.val 1 - evalQBandC K d q P ε c_base blk.val 1 := by
        simp only [evalQBandC, ΔD1, sub_mul, Finset.sum_sub_distrib]
      rw [hsub, ← hcD1 blk ⟨1, h1_lt⟩ hf_one.2]
      exact hstep1 blk ⟨1, h1_lt⟩ hf_one.1
    have hconst := (evalQBandC_pure_shift0_eq_const K d q P Q hq hd_lo hd_hi hK_lo ε hqb hND0
      ΔD1 1 (by omega) C hev1).1
    simp only [one_ne_zero, ↓reduceIte] at hconst
    exact hconst.symm
  -- Step 2 consequence: for EVERY α : Fin a and blk : Fin Q,
  -- wBlk blk α - evalC c_base blk α = C + ∑ p, A p * X_α(blk + p) - ∑ p, B p * X_α(blk + p + 1)
  have hstep2 : ∀ (blk : Fin Q) (α : Fin a),
      wBlk blk α - evalQBandC K d q P ε c_base blk.val α.val =
      C + ∑ p : Fin P, A p * qBandUpperTail K d q ε α.val (blk.val + p.val) -
      ∑ p : Fin P, B p * qBandUpperTail K d q ε α.val (blk.val + p.val + 1) := by
    intro blk α
    by_cases hS : inQBandSupport K d q α.val
    · have hnotD1 : ¬ inQBandSupport K d q ((α.val + D + 1) % a) :=
        fun h => hf_disj α.val α.isLt ⟨hS, h⟩
      rw [hcD1 blk α hnotD1]
      have hsub : evalQBandC K d q P ε cD1 blk.val α.val -
          evalQBandC K d q P ε c_base blk.val α.val =
          evalQBandC K d q P ε ΔD1 blk.val α.val := by
        simp only [evalQBandC, ΔD1, sub_mul, Finset.sum_sub_distrib]
      rw [hsub, qBand_step2_eval_deltaD1 K d q P hq hd_lo hd_hi hK ε hqb ΔD1 hΔD1_cut blk.val α.val hS,
        ← hcalib]
    · rw [hstep1 blk α hS]
      have h0 : ∀ m, qBandUpperTail K d q ε α.val m = 0 := fun m =>
        qBandUpperTail_eq_zero_of_not_support K d q ε α.val m hS
      simp [h0]
  -- Step 3: Three-point proof (α ∈ {0, a - 1, K}) via β = D + 2 that ∑ p, A p = ∑ p, B p!
  have hsum_AB : ∑ p : Fin P, A p = ∑ p : Fin P, B p := by
    let Δ2 : Fin P → Fin a → ℚ := fun p δ => cD2 p δ - c_base p δ
    have hΔ2_eval : ∀ (α : Fin a), ¬ inQBandSupport K d q ((α.val + (D + 2)) % a) →
        ∀ blk : Fin Q, evalQBandC K d q P ε Δ2 blk.val α.val =
          wBlk blk α - evalQBandC K d q P ε c_base blk.val α.val := by
      intro α hnot blk
      have hsub : evalQBandC K d q P ε Δ2 blk.val α.val =
          evalQBandC K d q P ε cD2 blk.val α.val - evalQBandC K d q P ε c_base blk.val α.val := by
        simp only [evalQBandC, Δ2, sub_mul, Finset.sum_sub_distrib]
      rw [hsub, ← hcD2 blk α hnot]
    -- Point 1: α = 0 (pure shift 0)
    have hpt0_ev : ∀ blk : Fin Q, evalQBandC K d q P ε Δ2 blk.val 0 =
        C + ∑ p : Fin P, A p - ∑ p : Fin P, B p := by
      intro blk
      have h0_not : ¬ inQBandSupport K d q ((0 + (D + 2)) % a) := by
        simpa [Nat.add_assoc] using hf_zero
      rw [hΔ2_eval ⟨0, ha_pos⟩ h0_not blk, hstep2 blk ⟨0, ha_pos⟩]
      simp [qBandUpperTail]
    obtain ⟨h0_const, h0_rel⟩ := evalQBandC_pure_shift0_eq_const K d q P Q hq hd_lo hd_hi hK_lo
      ε hqb hND0 Δ2 0 (Nat.zero_le K) (C + ∑ p : Fin P, A p - ∑ p : Fin P, B p) hpt0_ev
    simp only [↓reduceIte, Nat.sub_zero] at h0_const h0_rel
    -- Point 2: α = a - 1 (pure shift 1)
    have hpt_am1_ev : ∀ blk : Fin Q, evalQBandC K d q P ε Δ2 blk.val (a - 1) = C := by
      intro blk
      have ham1_not : ¬ inQBandSupport K d q (((a - 1) + (D + 2)) % a) := by
        simpa [Nat.add_assoc] using hf_am1.2
      rw [hΔ2_eval ⟨a - 1, by omega⟩ ham1_not blk, hstep1 blk ⟨a - 1, by omega⟩ hf_am1.1]
    have ham1_const := (evalQBandC_pure_shift1_eq_const K d q P Q hq hd_lo hd_hi hK_lo
      ε hqb hND1 Δ2 (a - 1) (by omega) (by omega) C hpt_am1_ev).1
    -- Point 3: α = K (pure shift 0)
    have hptK_ev : ∀ blk : Fin Q, evalQBandC K d q P ε Δ2 blk.val K =
        C + ∑ p : Fin P, A p - ∑ p : Fin P, B p := by
      intro blk
      have hK_not : ¬ inQBandSupport K d q ((K + (D + 2)) % a) := by
        simpa [Nat.add_assoc] using hf_K.2
      rw [hΔ2_eval ⟨K, by omega⟩ hK_not blk, hstep2 blk ⟨K, by omega⟩]
      have hXK : ∀ m, qBandUpperTail K d q ε K m = 1 := fun m => by
        have h := qBandUpperTail_eq_one_of_lo K d q hq hd_lo hd_hi hK_lo ε hqb 1 m le_rfl (by omega)
        rwa [hlo1] at h
      simp [hXK]
    have hK_rel := (evalQBandC_pure_shift0_eq_const K d q P Q hq hd_lo hd_hi hK_lo
      ε hqb hND0 Δ2 K le_rfl (C + ∑ p : Fin P, A p - ∑ p : Fin P, B p) hptK_ev).2
    -- From Point 3 at j = 1, u = K + 1: Δ2 p 1 = Δ2 p 0!
    have hΔ2_10 : ∀ p : Fin P, cNat Δ2 p 1 = cNat Δ2 p 0 := by
      intro p
      have h := hK_rel p 1 le_rfl (by omega) (K + 1) (by omega) (by omega)
      rw [hlo1] at h
      simpa using h
    -- From Point 1 at u = lo j + 1: Δ2 p (lo j + 1) = Δ2 p (lo j)!
    have hΔ2_lo1 : ∀ p : Fin P, ∀ j ∈ Finset.Ico 1 q,
        cNat Δ2 p (qBandLo K d q j + a - (a - 1)) = cNat Δ2 p (qBandLo K d q j) := by
      intro p j hj
      rw [Finset.mem_Ico] at hj
      have hlt := hband_lt j hj.1 hj.2
      have heq : qBandLo K d q j + a - (a - 1) = qBandLo K d q j + 1 := by omega
      rw [heq]
      exact h0_rel p j hj.1 hj.2 (qBandLo K d q j + 1) (by omega) (by omega)
    -- Compare Point 1 and Point 2 constant terms!
    have heq_const : ∑ p : Fin P,
        (cNat Δ2 p (a - (a - 1)) + ∑ j ∈ Finset.Ico 1 q, cNat Δ2 p (qBandLo K d q j + a - (a - 1))) =
        ∑ p : Fin P, (cNat Δ2 p 0 + ∑ j ∈ Finset.Ico 1 q, cNat Δ2 p (qBandLo K d q j)) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have h1 : a - (a - 1) = 1 := by omega
      rw [h1, hΔ2_10 p]
      congr 1
      exact Finset.sum_congr rfl (hΔ2_lo1 p)
    linarith
  -- Step 4: Universal telescoping shift!
  let t : Fin P → ℚ := fun p =>
    (∑ r ∈ Finset.univ.filter (fun r : Fin P => r.val ≤ p.val), A r) -
    (∑ r ∈ Finset.univ.filter (fun r : Fin P => r.val < p.val), B r)
  let c_star : Fin P → Fin a → ℚ := fun p δ => c_base p δ + t p
  let lam : ℚ := C - (q : ℚ) * ∑ p : Fin P, t p
  refine ⟨fun j => c_star ⟨j.val / a, (Nat.div_lt_iff_lt_mul ha_pos).mpr j.isLt⟩
      ⟨j.val % a, Nat.mod_lt j.val ha_pos⟩, lam, fun i => ?_⟩
  let blk : Fin Q := ⟨i.val / a, (Nat.div_lt_iff_lt_mul ha_pos).mpr i.isLt⟩
  let α : Fin a := ⟨i.val % a, Nat.mod_lt i.val ha_pos⟩
  have hi_eq : blk.val * a + α.val = i.val := by
    have h := Nat.div_add_mod i.val a; rw [mul_comm] at h; exact h
  have hwi : w i = wBlk blk α := by
    dsimp only [wBlk]; congr 1; exact Fin.ext hi_eq.symm
  rw [hwi]
  have hrhs_eval : ∑ j : Fin (P * a),
      c_star ⟨j.val / a, (Nat.div_lt_iff_lt_mul ha_pos).mpr j.isLt⟩
        ⟨j.val % a, Nat.mod_lt j.val ha_pos⟩ * (ε (i.val + j.val) : ℚ) =
      evalQBandC K d q P ε c_star blk.val α.val := by
    rw [hflat_eval c_star blk α]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hi_eq]
  rw [hrhs_eval]
  have hcstar_split : evalQBandC K d q P ε c_star blk.val α.val =
      evalQBandC K d q P ε c_base blk.val α.val +
      ∑ p : Fin P, t p * ∑ δ : Fin a, (ε ((blk.val + p.val) * a + α.val + δ.val) : ℚ) := by
    dsimp only [evalQBandC, c_star, a]
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hcstar_split]
  have hones : ∑ p : Fin P, t p * ∑ δ : Fin a, (ε ((blk.val + p.val) * a + α.val + δ.val) : ℚ) =
      (q : ℚ) * ∑ p : Fin P, t p +
      ∑ p : Fin P, t p * (qBandUpperTail K d q ε α.val (blk.val + p.val) -
        qBandUpperTail K d q ε α.val (blk.val + p.val + 1)) := by
    have h1 : ∑ p : Fin P, t p * ∑ δ : Fin a, (ε ((blk.val + p.val) * a + α.val + δ.val) : ℚ) =
        ∑ p : Fin P, (t p * (q : ℚ) + t p * (qBandUpperTail K d q ε α.val (blk.val + p.val) -
          qBandUpperTail K d q ε α.val (blk.val + p.val + 1))) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [qBand_window_ones_count K d q hq hd_lo hd_hi hK_lo ε hqb (blk.val + p.val) α.val α.isLt]
      ring
    rw [h1, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun p _ => by ring)
  rw [hones]
  have htele := telescoping_diff_sum A B (fun m => qBandUpperTail K d q ε α.val (blk.val + m)) hsum_AB
  have htele' : ∑ p : Fin P, t p * (qBandUpperTail K d q ε α.val (blk.val + p.val) -
        qBandUpperTail K d q ε α.val (blk.val + p.val + 1)) =
      ∑ p : Fin P, A p * qBandUpperTail K d q ε α.val (blk.val + p.val) -
      ∑ p : Fin P, B p * qBandUpperTail K d q ε α.val (blk.val + p.val + 1) := by
    simpa only [Nat.add_assoc] using htele
  rw [htele']
  have hs2 := hstep2 blk α
  dsimp only [lam]
  linarith

/-! ## Target 3: Conditional General-`q` Sliding-Window Leash (`conditional_q_band_sliding_window_leash`) -/

/-- Helper (Lemma 4.3a): Under `(ND_q)` at shifts `0` and `1`, `1_{Qa} ∉ rowspace(W_{Pa, Qa})`. -/
theorem ones_not_in_rowspace_of_ND_q (K d q P Q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K)
    (ε : ℕ → ℕ) (hqb : IsQBandGapWord K d q ε)
    (hND0 : (augmentedQBandHankel K d q P Q 0 ε).rank =
      P * (qBandFreeOffsets K d q).card + 1)
    (hND1 : (augmentedQBandHankel K d q P Q 1 ε).rank =
      P * (qBandFreeOffsets K d q).card + 1) :
    ¬ ∃ c : Fin (P * (q * K + d)) → ℚ,
        ∀ i : Fin (Q * (q * K + d)),
          (1 : ℚ) = ∑ j : Fin (P * (q * K + d)), c j * (ε (i.val + j.val) : ℚ) := by
  rintro ⟨cflat, hcflat⟩
  let a := q * K + d
  have h2K : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  have ha_pos : 0 < a := by omega
  have hQ_pos : 1 ≤ Q := augmentedQBandHankel_rank_imp_Q_pos K d q P Q 0 ε hND0
  obtain ⟨hband_lt, _, _, _, ⟨hlo1, hhi1⟩, ⟨hloq1, hhiq1⟩, _⟩ :=
    qBand_props K d q hq hd_lo hd_hi hK
  let c : Fin P → Fin a → ℚ := fun p δ =>
    cflat ⟨p.val * a + δ.val, by
      have h1 : p.val * a + δ.val < (p.val + 1) * a := by
        have : (p.val + 1) * a = p.val * a + a := by ring
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right a p.isLt)⟩
  have heval1 : ∀ (blk : Fin Q) (α : ℕ), α < a →
      evalQBandC K d q P ε c blk.val α = 1 := by
    intro blk α hα
    have hflat_eq : evalQBandC K d q P ε c blk.val α =
        ∑ j : Fin (P * a), cflat j * (ε ((blk.val * a + α) + j.val) : ℚ) := by
      dsimp only [evalQBandC]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (finProdFinEquiv (m := P) (n := a)) _ _ (fun ⟨p, δ⟩ => ?_)
      have hval : (finProdFinEquiv (p, δ)).val = p.val * a + δ.val := by
        simp [finProdFinEquiv, mul_comm, add_comm]
      have hfin : (⟨p.val * a + δ.val, by
          have h1 : p.val * a + δ.val < (p.val + 1) * a := by
            have : (p.val + 1) * a = p.val * a + a := by ring
            omega
          exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right a p.isLt)⟩ : Fin (P * a)) =
          finProdFinEquiv (p, δ) := Fin.ext hval.symm
      dsimp only [c]
      rw [hfin, hval]
      congr 3; dsimp only [a]; ring
    rw [hflat_eq]
    have hi : blk.val * a + α < Q * a := by
      have h1 : blk.val * a + α < (blk.val + 1) * a := by
        have : (blk.val + 1) * a = blk.val * a + a := by ring
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right a blk.isLt)
    exact (hcflat ⟨blk.val * a + α, hi⟩).symm
  -- Step 1: c is block-constant (cNat c p r = cNat c p (r + 1) for all r < a - 1)
  have hstep : ∀ (p : Fin P) (r : ℕ), r < a - 1 → cNat c p r = cNat c p (r + 1) := by
    intro p r hr
    have use_s0 : ∀ (α j u : ℕ), α ≤ K → 1 ≤ j → j < q → qBandLo K d q j ≤ u → u < qBandHi K d q j →
        u = r + α → cNat c p r = cNat c p (r + 1) := by
      intro α j u hα hj1 hjq hulo huhi hu_eq
      have hrel := (evalQBandC_pure_shift0_eq_const K d q P Q hq hd_lo hd_hi hK ε hqb hND0
        c α hα 1 (fun blk => heval1 blk α (by omega))).2 p j hj1 hjq
      have h_u1 := hrel (u + 1) (by omega) (by omega)
      have h_u : cNat c p (u - α) = cNat c p (qBandLo K d q j - α) := by
        by_cases heq : u = qBandLo K d q j
        · rw [heq]
        · exact hrel u (by omega) (by omega)
      have hr1 : u - α = r := by omega
      have hr2 : u + 1 - α = r + 1 := by omega
      calc cNat c p r = cNat c p (u - α) := by rw [hr1]
        _ = cNat c p (u + 1 - α) := by rw [h_u, h_u1]
        _ = cNat c p (r + 1) := by rw [hr2]
    have use_s1 : ∀ (α j u : ℕ), a - K < α → α < a → 1 ≤ j → j < q →
        qBandLo K d q j ≤ u → u < qBandHi K d q j → a + u = r + α →
        cNat c p r = cNat c p (r + 1) := by
      intro α j u hlo hhi hj1 hjq hulo huhi hu_eq
      have hrel := (evalQBandC_pure_shift1_eq_const K d q P Q hq hd_lo hd_hi hK ε hqb hND1
        c α hlo hhi 1 (fun blk => heval1 blk α hhi)).2 p j hj1 hjq
      have h_u1 := hrel (u + 1) (by omega) (by omega)
      have h_u : cNat c p (u + a - α) = cNat c p (qBandLo K d q j + a - α) := by
        by_cases heq : u = qBandLo K d q j
        · rw [heq]
        · exact hrel u (by omega) (by omega)
      have hr1 : u + a - α = r := by omega
      have hr2 : u + 1 + a - α = r + 1 := by omega
      calc cNat c p r = cNat c p (u + a - α) := by rw [hr1]
        _ = cNat c p (u + 1 + a - α) := by rw [h_u, h_u1]
        _ = cNat c p (r + 1) := by rw [hr2]
    by_cases hrK : r ≤ K
    · exact use_s0 (K - r) 1 K (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
    · by_cases hr_mid : r < qBandLo K d q (q - 1)
      · obtain ⟨m, hm1, hmq, hmlo, hmhi⟩ := qBand_find_interval K d q hq hd_lo hd_hi hK r (by omega) hr_mid
        have hstep_lo : qBandLo K d q (m + 1) ≤ qBandLo K d q m + K + 1 := by
          simp only [qBandLo]
          have : (m + 1) * K = m * K + K := by ring
          omega
        by_cases hlt : r < qBandLo K d q m + K
        · exact use_s1 (a + qBandLo K d q m - r) m (qBandLo K d q m)
            (by omega) (by omega) hm1 (by omega) le_rfl (hband_lt m hm1 (by omega)) (by omega)
        · exact use_s0 (qBandLo K d q (m + 1) - r) (m + 1) (qBandLo K d q (m + 1))
            (by omega) (by omega) hmq le_rfl (hband_lt (m + 1) (by omega) hmq) (by omega)
      · by_cases heq : r = qBandLo K d q (q - 1)
        · exact use_s0 0 (q - 1) (qBandLo K d q (q - 1))
            (Nat.zero_le K) (by omega) (by omega) le_rfl (hband_lt (q - 1) (by omega) (by omega))
            (by omega)
        · exact use_s1 (a + qBandLo K d q (q - 1) - r) (q - 1) (qBandLo K d q (q - 1))
            (by omega) (by omega) (by omega) (by omega) le_rfl
            (hband_lt (q - 1) (by omega) (by omega)) (by omega)
  let α_p : Fin P → ℚ := fun p => cNat c p 0
  have hc_const : ∀ (p : Fin P) (δ : Fin a), c p δ = α_p p := by
    intro p δ
    have h1 : cNat c p 0 = cNat c p δ.val :=
      eq_of_step_eq (cNat c p) 0 δ.val (Nat.zero_le _) (fun r _ hr2 => hstep p r (by omega))
    dsimp only [α_p]
    rw [h1]
    dsimp only [cNat]
    simp only [δ.isLt, ↓reduceDIte, Fin.eta]
  -- Step 2: Evaluate at α = 0 to get q * ∑ p, α_p p = 1
  have hq_sum : (q : ℚ) * ∑ p : Fin P, α_p p = 1 := by
    have h0 := heval1 ⟨0, hQ_pos⟩ 0 ha_pos
    dsimp only [evalQBandC] at h0
    have hrew : ∑ p : Fin P, ∑ δ : Fin a, c p δ * (ε ((0 + p.val) * a + 0 + δ.val) : ℚ) =
        (q : ℚ) * ∑ p : Fin P, α_p p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp_rw [hc_const p, ← Finset.mul_sum]
      rw [qBand_window_ones_count K d q hq hd_lo hd_hi hK ε hqb (0 + p.val) 0 ha_pos]
      simp only [qBandUpperTail, ↓reduceIte]
      ring
    linarith
  -- Step 3: Evaluate at α = K + 1 (hi 1) to get f(blk + 1) = f(blk) for all blk < Q
  let f : ℕ → ℚ := fun m => ∑ p : Fin P, α_p p * (ε ((m + p.val) * a + (K + 1)) : ℚ)
  have hf_step : ∀ blk : Fin Q, f (blk.val + 1) = f blk.val := by
    intro blk
    have hK1 := heval1 blk (K + 1) (by omega)
    dsimp only [evalQBandC] at hK1
    have hX : ∀ m, qBandUpperTail K d q ε (K + 1) m = (ε (m * a + (K + 1)) : ℚ) := by
      intro m
      rw [qBandUpperTail_eq_of_mem_band K d q hq hd_lo hd_hi hK ε 1 (K + 1) m le_rfl (by omega)
        (by omega) (by omega), hhi1]
      simp only [Finset.Icc_self, Finset.sum_singleton]
      rfl
    have hrew : ∑ p : Fin P, ∑ δ : Fin a, c p δ * (ε ((blk.val + p.val) * a + (K + 1) + δ.val) : ℚ) =
        (q : ℚ) * ∑ p : Fin P, α_p p + f blk.val - f (blk.val + 1) := by
      have h1 : ∑ p : Fin P, ∑ δ : Fin a, c p δ * (ε ((blk.val + p.val) * a + (K + 1) + δ.val) : ℚ) =
          ∑ p : Fin P, (α_p p * (q : ℚ) + α_p p * (ε ((blk.val + p.val) * a + (K + 1)) : ℚ) -
            α_p p * (ε ((blk.val + 1 + p.val) * a + (K + 1)) : ℚ)) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        simp_rw [hc_const p, ← Finset.mul_sum]
        rw [qBand_window_ones_count K d q hq hd_lo hd_hi hK ε hqb (blk.val + p.val) (K + 1) (by omega),
          hX, hX, show blk.val + p.val + 1 = blk.val + 1 + p.val by omega]
        ring
      rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      dsimp only [f]
      have hqcomm : ∑ p : Fin P, α_p p * (q : ℚ) = ∑ p : Fin P, (q : ℚ) * α_p p :=
        Finset.sum_congr rfl (fun p _ => mul_comm _ _)
      rw [hqcomm]
    linarith
  have hf_const : ∀ blk : Fin Q, f blk.val = f 0 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [hf_step ⟨m, by omega⟩, ih (by omega)]
  -- Step 4: Contradict (ND_q) at shift 0
  have hK1_mem : K + 1 ∈ qBandFreeOffsets K d q := by
    rw [qBandFreeOffsets, Finset.mem_biUnion]
    exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  let lam : Fin P → {r // r ∈ qBandFreeOffsets K d q} → ℚ := fun p r =>
    if r.val = K + 1 then α_p p else 0
  have hlin : ∀ blk : Fin Q,
      (-f 0) + ∑ p : Fin P, ∑ r : {r // r ∈ qBandFreeOffsets K d q},
        lam p r * (ε ((blk.val + p.val + 0) * a + r.val) : ℚ) = 0 := by
    intro blk
    have hsum : ∑ p : Fin P, ∑ r : {r // r ∈ qBandFreeOffsets K d q},
        lam p r * (ε ((blk.val + p.val + 0) * a + r.val) : ℚ) = f blk.val := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_eq_single ⟨K + 1, hK1_mem⟩]
      · simp [lam]
      · intro r _ hne
        have hval_ne : r.val ≠ K + 1 := fun h => hne (Subtype.ext h)
        simp [lam, hval_ne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hf_const blk]; ring
  obtain ⟨_, hlam0⟩ := augmentedQBandHankel_rank_imp_indep K d q P Q 0 ε hND0 (-f 0) lam hlin
  have hα0 : ∀ p : Fin P, α_p p = 0 := fun p => by
    have h := hlam0 p ⟨K + 1, hK1_mem⟩
    simpa [lam] using h
  have hsum0 : ∑ p : Fin P, α_p p = 0 := Finset.sum_eq_zero (fun p _ => hα0 p)
  rw [hsum0, mul_zero] at hq_sum
  norm_num at hq_sum

/-- Helper (Theorem 1B, `{K, K+1}` gap-word window sum): for any `{K, K+1}` gap word `ε`
(`T 0 = 0`, `K ≤ T (m + 1) - T m ≤ K + 1`), `ε (i + β) = 0` implies `∑ j ∈ Icc 1 K, ε (i + β + j) = 1`. -/
private lemma gap_word_window_sum_eq_one (K : ℕ) (_hK : 1 ≤ K) (T ε : ℕ → ℕ)
    (hT0 : T 0 = 0)
    (hTgap_lo : ∀ m, K ≤ T (m + 1) - T m)
    (hTgap_hi : ∀ m, T (m + 1) - T m ≤ K + 1)
    (hTmono : ∀ m, T m < T (m + 1))
    (heps_iff : ∀ n, ε n = 1 ↔ ∃ m, T m = n)
    (heps_le : ∀ n, ε n ≤ 1)
    (i β : ℕ) (hzero : ε (i + β) = 0) :
    ∑ j ∈ Finset.Icc 1 K, ε (i + β + j) = 1 := by
  set n := i + β
  have hT_strict : StrictMono T := strictMono_nat_of_lt_succ hTmono
  have hT_ge : ∀ m, m ≤ T m := by
    intro m
    induction m with
    | zero => omega
    | succ k ih => have := hTmono k; omega
  have hex : ∃ k, n < T k := ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hT_ge (n + 1))⟩
  let k₀ := Nat.find hex
  have hk₀_gt : n < T k₀ := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have h0' : k₀ = 0 := by omega
    rw [h0', hT0] at hk₀_gt
    omega
  set m := k₀ - 1
  have hm_succ : m + 1 = k₀ := by omega
  have hTm_le : T m ≤ n := by
    have hnot := Nat.find_min hex (show m < k₀ by omega)
    omega
  have hTm_lt : T m < n := by
    rcases eq_or_lt_of_le hTm_le with heq | hlt
    · exfalso; have h1 : ε n = 1 := (heps_iff n).mpr ⟨m, heq⟩; omega
    · exact hlt
  have hTm1_gt : n < T (m + 1) := by rwa [hm_succ]
  have hTm1_le : T (m + 1) ≤ n + K := by
    have := hTgap_hi m; have := hTmono m; omega
  set j₀ := T (m + 1) - n
  have hj₀_mem : j₀ ∈ Finset.Icc 1 K := by rw [Finset.mem_Icc]; omega
  have hj₀_eq : n + j₀ = T (m + 1) := by omega
  rw [Finset.sum_eq_single j₀]
  · exact (heps_iff (n + j₀)).mpr ⟨m + 1, hj₀_eq.symm⟩
  · intro j hj hne
    rw [Finset.mem_Icc] at hj
    have hle := heps_le (n + j)
    by_contra hnz
    have heq1 : ε (n + j) = 1 := by omega
    obtain ⟨r, hr⟩ := (heps_iff (n + j)).mp heq1
    have hmr : m < r := by
      by_contra hle_r
      have hTr_le : T r ≤ T m := hT_strict.monotone (by omega)
      omega
    have hr_eq : r = m + 1 := by
      by_contra hne_r
      have hTr_ge : T (m + 2) ≤ T r := hT_strict.monotone (by omega)
      have hgap2 : K ≤ T (m + 2) - T (m + 1) := hTgap_lo (m + 1)
      have hlt2 : T (m + 1) < T (m + 2) := hTmono (m + 1)
      omega
    subst hr_eq; omega
  · intro hnot; exact absurd hj₀_mem hnot

/-- Helper (Theorem 1B over `ℚ`): for any `{K, K+1}` gap word `ε` (`1 ≤ K`), `β < a`,
`a + K ≤ Pa`, every `v : Fin r → ℚ` in `V_β` satisfies `∑ i, v i = 0`. -/
private lemma unconditional_ones_perp_V_beta_rat (K : ℕ) (hK : 1 ≤ K) (T ε : ℕ → ℕ)
    (hT0 : T 0 = 0)
    (hTgap_lo : ∀ m, K ≤ T (m + 1) - T m)
    (hTgap_hi : ∀ m, T (m + 1) - T m ≤ K + 1)
    (hTmono : ∀ m, T m < T (m + 1))
    (heps_iff : ∀ n, ε n = 1 ↔ ∃ m, T m = n)
    (heps_le : ∀ n, ε n ≤ 1)
    (a Pa r β : ℕ) (hβ : β < a) (hPa : a + K ≤ Pa)
    (v : Fin r → ℚ)
    (hsupp : ∀ i : Fin r, ε (i.val + β) ≠ 0 → v i = 0)
    (hker : ∀ j : Fin Pa, ∑ i : Fin r, v i * (ε (i.val + j.val) : ℚ) = 0) :
    ∑ i : Fin r, v i = 0 := by
  have hrewrite : ∑ i : Fin r, v i =
      ∑ i : Fin r, v i * ∑ j ∈ Finset.Icc 1 K, (ε (i.val + β + j) : ℚ) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h0 : ε (i.val + β) = 0
    · have hsum := gap_word_window_sum_eq_one K hK T ε hT0 hTgap_lo hTgap_hi hTmono
        heps_iff heps_le i.val β h0
      have hsumQ : ∑ j ∈ Finset.Icc 1 K, (ε (i.val + β + j) : ℚ) = 1 := by exact_mod_cast hsum
      rw [hsumQ, mul_one]
    · rw [hsupp i h0, zero_mul]
  rw [hrewrite]
  have hswap : ∑ i : Fin r, v i * ∑ j ∈ Finset.Icc 1 K, (ε (i.val + β + j) : ℚ) =
      ∑ j ∈ Finset.Icc 1 K, ∑ i : Fin r, v i * (ε (i.val + (β + j)) : ℚ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [Nat.add_assoc]
  rw [hswap]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  rw [Finset.mem_Icc] at hj
  exact hker ⟨β + j, by omega⟩

/-- Helper (Theorem A2 + Theorem 3C): at any nonsingular minor `d_H` with `L + 2 ≤ d_H ≤ r - 2`,
an orbit `2 y_{t+1} = 3 y_t + ε_t` cannot satisfy `y_i = c₀ + ∑_{j < L} α_j ε_{i+j}` for `i < r`. -/
private lemma codim_one_rowspace_impossible_at_nonsingular_minor (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L d_H r : ℕ) (_hL : 1 ≤ L) (hLd : L + 2 ≤ d_H) (hdr : d_H ≤ r - 2)
    (hdet : (hankelMat ε d_H).det ≠ 0) :
    ¬ ∃ (c₀ : ℚ) (α : ℕ → ℚ),
        ∀ i < r, (y i : ℚ) = c₀ + ∑ j ∈ Finset.range L, α j * (ε (i + j) : ℚ) := by
  rintro ⟨c₀, α, hrow⟩
  let α' : ℕ → ℚ := fun k => if k < L then α k else 0
  let γf : ℕ → ℚ := fun j =>
    (if 2 ≤ j then 2 * α' (j - 2) else 0) -
    (if 1 ≤ j then 5 * α' (j - 1) else 0) +
    3 * α' j +
    (if j = 0 then 1 else 0) -
    (if j = 1 then 1 else 0)
  have hsplit : ∀ f : ℕ → ℚ,
      ∑ j ∈ Finset.range (L + 2), γf j * f j =
        2 * (∑ j ∈ Finset.range L, α j * f (j + 2)) -
        5 * (∑ j ∈ Finset.range L, α j * f (j + 1)) +
        3 * (∑ j ∈ Finset.range L, α j * f j) + f 0 - f 1 := by
    intro f
    have hlin : ∑ j ∈ Finset.range (L + 2), γf j * f j =
        (∑ j ∈ Finset.range (L + 2), (if 2 ≤ j then 2 * α' (j - 2) * f j else 0)) -
        (∑ j ∈ Finset.range (L + 2), (if 1 ≤ j then 5 * α' (j - 1) * f j else 0)) +
        (∑ j ∈ Finset.range (L + 2), 3 * α' j * f j) +
        (∑ j ∈ Finset.range (L + 2), (if j = 0 then f j else 0)) -
        (∑ j ∈ Finset.range (L + 2), (if j = 1 then f j else 0)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [γf]; split_ifs <;> ring
    rw [hlin]
    have h2 : ∑ j ∈ Finset.range (L + 2), (if 2 ≤ j then 2 * α' (j - 2) * f j else 0) =
        2 * ∑ j ∈ Finset.range L, α j * f (j + 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      simp only [show 2 ≤ j + 1 + 1 by omega, ↓reduceIte, show j + 1 + 1 - 2 = j by omega,
        α', hj]; ring
    have h5 : ∑ j ∈ Finset.range (L + 2), (if 1 ≤ j then 5 * α' (j - 1) * f j else 0) =
        5 * ∑ j ∈ Finset.range L, α j * f (j + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [show ¬ (1 ≤ 0) by omega, show (1 : ℕ) ≤ L + 1 by omega, ↓reduceIte, add_zero,
        Nat.add_sub_cancel, α', lt_self_iff_false, mul_zero, zero_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      simp only [show 1 ≤ j + 1 by omega, ↓reduceIte, hj]; ring
    have h3 : ∑ j ∈ Finset.range (L + 2), 3 * α' j * f j =
        3 * ∑ j ∈ Finset.range L, α j * f j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [α', show ¬ (L + 1 < L) by omega, lt_self_iff_false, ↓reduceIte, mul_zero,
        zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj; simp only [hj, ↓reduceIte]; ring
    have hf0 : ∑ j ∈ Finset.range (L + 2), (if j = 0 then f j else 0) = f 0 := by
      rw [Finset.sum_ite_eq' (Finset.range (L + 2)) 0 f]; simp
    have hf1 : ∑ j ∈ Finset.range (L + 2), (if j = 1 then f j else 0) = f 1 := by
      rw [Finset.sum_ite_eq' (Finset.range (L + 2)) 1 f]; simp [show 1 < L + 2 by omega]
    rw [h2, h5, h3, hf0, hf1]
  have heval : ∑ j ∈ Finset.range (L + 2), γf j * (3 / 2 : ℚ) ^ j = -(1 / 2) := by
    rw [hsplit (fun t => (3 / 2 : ℚ) ^ t)]
    have hcancel : 2 * (∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ (j + 2)) -
        5 * (∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ (j + 1)) +
        3 * (∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ j) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [pow_succ, pow_succ]; ring
    linarith [hcancel, show ((3 / 2 : ℚ) ^ 0 - (3 / 2 : ℚ) ^ 1 = -(1 / 2)) by norm_num]
  let γ_pad : Fin d_H → ℚ := fun j => if j.val < L + 2 then γf j.val else 0
  have hmul : (hankelMat ε d_H).mulVec γ_pad = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hankelMat, Matrix.of_apply, Pi.zero_apply]
    have hsub : ∑ j : Fin d_H, (ε (i.val + j.val) : ℚ) * γ_pad j =
        ∑ j ∈ Finset.range (L + 2), γf j * (ε (i.val + j) : ℚ) := by
      have h1 : ∑ j : Fin d_H, (ε (i.val + j.val) : ℚ) * γ_pad j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin d_H => j.val < L + 2),
            (ε (i.val + j.val) : ℚ) * γ_pad j := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => ?_)).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [γ_pad, hj]
      rw [h1]
      refine Finset.sum_nbij (fun j : Fin d_H => j.val) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ heq; exact Fin.ext heq
      · intro k hk; rw [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨⟨k, lt_of_lt_of_le hk hLd⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩), rfl⟩
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [γ_pad, hj, ↓reduceIte]; ring
    rw [hsub, hsplit (fun t => (ε (i.val + t) : ℚ))]
    have hi_lt : i.val + 2 < r := by have := i.isLt; omega
    have hy0 := hrow i.val (by omega)
    have hy1 := hrow (i.val + 1) (by omega)
    have hy2 := hrow (i.val + 2) hi_lt
    have hs1 : ∑ j ∈ Finset.range L, α j * (ε (i.val + (j + 1)) : ℚ) =
        ∑ j ∈ Finset.range L, α j * (ε (i.val + 1 + j) : ℚ) :=
      Finset.sum_congr rfl (fun j _ => by rw [show i.val + (j + 1) = i.val + 1 + j by omega])
    have hs2 : ∑ j ∈ Finset.range L, α j * (ε (i.val + (j + 2)) : ℚ) =
        ∑ j ∈ Finset.range L, α j * (ε (i.val + 2 + j) : ℚ) :=
      Finset.sum_congr rfl (fun j _ => by rw [show i.val + (j + 2) = i.val + 2 + j by omega])
    rw [hs1, hs2]
    have hr0 : (2 : ℚ) * y (i.val + 1) = 3 * y i.val + ε i.val := by exact_mod_cast hrec i.val
    have hr1 : (2 : ℚ) * y (i.val + 2) = 3 * y (i.val + 1) + ε (i.val + 1) := by
      exact_mod_cast hrec (i.val + 1)
    simp only [add_zero]; linarith
  have hpad0 : γ_pad = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  have hzero : ∑ j ∈ Finset.range (L + 2), γf j * (3 / 2 : ℚ) ^ j = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have h0 := congr_fun hpad0 ⟨j, lt_of_lt_of_le hj hLd⟩
    simp only [γ_pad, hj, ↓reduceIte, Pi.zero_apply] at h0
    rw [h0, zero_mul]
  linarith

/-- **Target 3 (`conditional_q_band_sliding_window_leash`):**
For any positive integer `3/2`-orbit satisfying BOTH `{K, K+1}` gap-word structure AND
`IsQBandGapWord K d q ε` with `2 ≤ q`, `1 ≤ d < q`, `D = min d (q - d)`, `2 * D + 2 ≤ K`,
`a = q * K + d`, at any scale `(P, Q, d_H)` where `a + K ≤ P * a`, `P * a + 2 ≤ d_H ≤ Q * a - 2`,
`det(W_{d_H, d_H}) ≠ 0`, and `(ND_q)` holds at shifts `0` and `1`:
1. Exact `codim(∑_{β ∈ {0, D + 1, D + 2}} V_β) = 1`:
   `1_{Qa} ∉ rowspace(W_{Pa, Qa})`, `1_{Qa} ⊥ V_β` for all `β ∈ {0, D + 1, D + 2}`, and
   `(∑_{β ∈ {0, D + 1, D + 2}} V_β)^⊥ ⊆ rowspace(W_{Pa, Qa}) + ℚ · 1_{Qa}`.
2. Sliding-window leash witness:
   `∃ β ∈ {0, D + 1, D + 2}, ∃ v ∈ V_β ⊆ ker(W_{Pa, Qa})` with `∑ i, v i = 0` and
   `∑ i, v i * y i ≠ 0`. -/
theorem conditional_q_band_sliding_window_leash
    (K d q P Q d_H : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : 2 * min d (q - d) + 2 ≤ K)
    (y T ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hT0 : T 0 = 0)
    (hTgap_lo : ∀ m, K ≤ T (m + 1) - T m)
    (hTgap_hi : ∀ m, T (m + 1) - T m ≤ K + 1)
    (hTmono : ∀ m, T m < T (m + 1))
    (heps_iff : ∀ n, ε n = 1 ↔ ∃ m, T m = n)
    (hqb : IsQBandGapWord K d q ε)
    (hPa_ge : (q * K + d) + K ≤ P * (q * K + d))
    (hLd : P * (q * K + d) + 2 ≤ d_H)
    (hdr : d_H ≤ Q * (q * K + d) - 2)
    (hdet : (hankelMat ε d_H).det ≠ 0)
    (hND0 : (augmentedQBandHankel K d q P Q 0 ε).rank =
      P * (qBandFreeOffsets K d q).card + 1)
    (hND1 : (augmentedQBandHankel K d q P Q 1 ε).rank =
      P * (qBandFreeOffsets K d q).card + 1) :
    let D := min d (q - d)
    let a := q * K + d
    (¬ ∃ c : Fin (P * a) → ℚ,
        ∀ i : Fin (Q * a), (1 : ℚ) = ∑ j : Fin (P * a), c j * (ε (i.val + j.val) : ℚ)) ∧
    (∀ β ∈ ({0, D + 1, D + 2} : Finset ℕ),
      ∀ v : Fin (Q * a) → ℚ,
        (∀ i : Fin (Q * a), ε (i.val + β) ≠ 0 → v i = 0) →
        (∀ j : Fin (P * a), ∑ i : Fin (Q * a), v i * (ε (i.val + j.val) : ℚ) = 0) →
        ∑ i : Fin (Q * a), v i = 0) ∧
    (∀ w : Fin (Q * a) → ℚ,
      (∀ β ∈ ({0, D + 1, D + 2} : Finset ℕ),
        ∀ v : Fin (Q * a) → ℚ,
          (∀ i : Fin (Q * a), ε (i.val + β) ≠ 0 → v i = 0) →
          (∀ j : Fin (P * a), ∑ i : Fin (Q * a), v i * (ε (i.val + j.val) : ℚ) = 0) →
          ∑ i : Fin (Q * a), v i * w i = 0) →
      ∃ (c : Fin (P * a) → ℚ) (lam : ℚ),
        ∀ i : Fin (Q * a), w i = lam + ∑ j : Fin (P * a), c j * (ε (i.val + j.val) : ℚ)) ∧
    (∃ β ∈ ({0, D + 1, D + 2} : Finset ℕ),
      ∃ v : Fin (Q * a) → ℚ,
        (∀ i : Fin (Q * a), ε (i.val + β) ≠ 0 → v i = 0) ∧
        (∀ j : Fin (P * a), ∑ i : Fin (Q * a), v i * (ε (i.val + j.val) : ℚ) = 0) ∧
        ∑ i : Fin (Q * a), v i = 0 ∧
        ∑ i : Fin (Q * a), v i * (y i.val : ℚ) ≠ 0) := by
  let D := min d (q - d)
  let a := q * K + d
  have hD_pos : 1 ≤ D := by omega
  have hK_lo : D + 1 ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have h2K : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  have hnot_ones : ¬ ∃ c : Fin (P * a) → ℚ,
      ∀ i : Fin (Q * a), (1 : ℚ) = ∑ j : Fin (P * a), c j * (ε (i.val + j.val) : ℚ) :=
    ones_not_in_rowspace_of_ND_q K d q P Q hq hd_lo hd_hi hK_lo ε hqb hND0 hND1
  have hones_perp : ∀ β ∈ ({0, D + 1, D + 2} : Finset ℕ),
      ∀ v : Fin (Q * a) → ℚ,
        (∀ i : Fin (Q * a), ε (i.val + β) ≠ 0 → v i = 0) →
        (∀ j : Fin (P * a), ∑ i : Fin (Q * a), v i * (ε (i.val + j.val) : ℚ) = 0) →
        ∑ i : Fin (Q * a), v i = 0 := by
    intro β hβ v hsupp hker
    have hβ_lt : β < a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
      rcases hβ with rfl | rfl | rfl <;> omega
    exact unconditional_ones_perp_V_beta_rat K hK1 T ε hT0 hTgap_lo hTgap_hi hTmono heps_iff
      hqb.1 a (P * a) (Q * a) β hβ_lt hPa_ge v hsupp hker
  have hcodim : ∀ w : Fin (Q * a) → ℚ,
      (∀ β ∈ ({0, D + 1, D + 2} : Finset ℕ),
        ∀ v : Fin (Q * a) → ℚ,
          (∀ i : Fin (Q * a), ε (i.val + β) ≠ 0 → v i = 0) →
          (∀ j : Fin (P * a), ∑ i : Fin (Q * a), v i * (ε (i.val + j.val) : ℚ) = 0) →
          ∑ i : Fin (Q * a), v i * w i = 0) →
      ∃ (c : Fin (P * a) → ℚ) (lam : ℚ),
        ∀ i : Fin (Q * a), w i = lam + ∑ j : Fin (P * a), c j * (ε (i.val + j.val) : ℚ) :=
    q_band_codim_le_one K d q P Q hq hd_lo hd_hi hK ε hqb hND0 hND1
  have hwitness : ∃ β ∈ ({0, D + 1, D + 2} : Finset ℕ),
      ∃ v : Fin (Q * a) → ℚ,
        (∀ i : Fin (Q * a), ε (i.val + β) ≠ 0 → v i = 0) ∧
        (∀ j : Fin (P * a), ∑ i : Fin (Q * a), v i * (ε (i.val + j.val) : ℚ) = 0) ∧
        ∑ i : Fin (Q * a), v i = 0 ∧
        ∑ i : Fin (Q * a), v i * (y i.val : ℚ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hy_perp : ∀ β ∈ ({0, D + 1, D + 2} : Finset ℕ),
        ∀ v : Fin (Q * a) → ℚ,
          (∀ i : Fin (Q * a), ε (i.val + β) ≠ 0 → v i = 0) →
          (∀ j : Fin (P * a), ∑ i : Fin (Q * a), v i * (ε (i.val + j.val) : ℚ) = 0) →
          ∑ i : Fin (Q * a), v i * (y i.val : ℚ) = 0 := by
      intro β hβ v hsupp hker
      exact hall β hβ v hsupp hker (hones_perp β hβ v hsupp hker)
    obtain ⟨c, lam, hc⟩ := hcodim (fun i => (y i.val : ℚ)) hy_perp
    let α_fn : ℕ → ℚ := fun j => if h : j < P * a then c ⟨j, h⟩ else 0
    have hL_ge1 : 1 ≤ P * a := by dsimp only [a]; omega
    refine codim_one_rowspace_impossible_at_nonsingular_minor y ε hrec (P * a) d_H (Q * a)
      hL_ge1 hLd hdr hdet ⟨lam, α_fn, fun i hi => ?_⟩
    have hci := hc ⟨i, hi⟩
    dsimp only at hci
    rw [hci]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun j => α_fn j * (ε (i + j) : ℚ)) (P * a)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [α_fn]
  exact ⟨hnot_ones, hones_perp, hcodim, hwitness⟩

#print axioms nonsingular_hankel_imp_qband_sim_indep
#print axioms q_band_codim_le_one
#print axioms ones_not_in_rowspace_of_ND_q
#print axioms conditional_q_band_sliding_window_leash

end GeneralQGluingTheorems
