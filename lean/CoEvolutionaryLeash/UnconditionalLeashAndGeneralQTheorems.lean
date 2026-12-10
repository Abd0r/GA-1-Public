import Mathlib

/-!
# GA-1 Unconditional Sliding-Window Leash & General `q`-Band Theorems (Module #46)

Kernel-verified Lean 4 formalization of the Round 4 theorem groups established for
Benchmark B (`2 y_{t+1} = 3 y_t + ε_t`):

1. **Blueprint A — Unconditional Pair-Balanced Sliding-Window Leash (Theorem 4.1, Lemma 4.3a, Corollary 4.2):**
   - `nonsingular_hankel_imp_pair_balanced_indep`: For any pair-balanced `{K, K+1}` word
     (`1 ≤ K`, `a = 2K + 1`), any shift `s`, if `det(W_{d, d}) ≠ 0` and
     `(P + s) * a < d ≤ (Q - 1) * a`, then the `P` shifted bit-word rows and the constant-1
     row are linearly independent over `Fin Q` (via the first-difference lift into `ker(W_{d, d})`).
   - `nonsingular_hankel_imp_augmentedBitHankel_rank`: Wraps the above via rank-nullity into
     `(augmentedBitHankel b P Q s).rank = P + 1`.
   - `pair_balanced_ones_not_in_rowspace_of_ND` (Lemma 4.3a for pair-balanced): Under `(ND)`
     at shifts `0` and `1`, `1_{Qa} ∉ rowspace(W_{Pa, Qa})`.
   - `pair_balanced_ones_perp_V_beta`: Unconditional `1_{Qa} ⊥ V_β` for pair-balanced words.
   - `unconditional_pair_balanced_sliding_window_leash` (Corollary 4.2): For every positive
     integer pair-balanced `3/2`-orbit (`K ≥ 3`, `y 0 ≥ 1`, `2 y (t + 1) = 3 y t + ε t`)
     and every `N : ℕ`, there exist `P ≥ N`, `Q = P + 3`, and `d` with unconditional `(ND)`
     at shifts `0` and `1`, exact codimension `1` (`1_{Qa} ∉ rowspace`, `1_{Qa} ⊥ V_β`),
     and a nonzero sliding-window leash witness `v ∈ V_β` (`β ∈ {K, 1, 2}`) with `∑ v_i = 0`
     and `∑ v_i y_i ≠ 0`.

2. **Blueprint B — General `q ≥ 2, 1 ≤ d < q` `q`-Band Gap Words (Theorem 4.3):**
   - `qBandLo`, `qBandHi`, `qBandFreeOffsets`, `IsQBandGapWord`, `augmentedQBandHankel`.
   - `ones_not_in_rowspace_of_ND_q` (Lemma 4.3a in full generality for all `q ≥ 2`,
     `1 ≤ d < q`, `K ≥ min d (q - d) + 1`, in particular all `K ≥ 2 * min d (q - d) + 2`).
   - `q_band_four_cut_exact_cut_set`: For `D = min d (q - d) ≥ 2` and `K ≥ 2 * D + 2`,
     at window `β = D`, the exact set of edges `(r, r + 1)` (`r < a - 1`) not covered by
     pure shift-0 or pure shift-1 offsets avoiding `F_D` is precisely the 4-cut set
     `E_D = {D - 1, D, qBandLo K d q 1 + D, qBandLo K d q (q - 1) + D}`.
   - `q_band_four_cut_bridged_by_zero`: Explicit closed-form 4-cut witness lemma proving
     that every cut `r ∈ E_D` is covered at window `β' = 0` (`qBandPureEdgeCovered K d q 0 r`),
     and hence every edge `r < a - 1` is covered by the two-window pair `{D, 0}`.
-/

namespace UnconditionalLeashAndGeneralQTheorems

/-- The `d × d` rational Hankel matrix `W_{d, d}[i, j] = ε (i + j)`. -/
def hankelMat (ε : ℕ → ℕ) (d : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of (fun i j => (ε (i.val + j.val) : ℚ))

/-- A `{K, K+1}` gap word `ε` is *pair-balanced* with bit-word `b : ℕ → ℕ` (`b m ≤ 1`)
and block length `a = 2K + 1` if in each block `m`, `ε` is `1` at offset `0`, `1 - b m` at
offset `K`, `b m` at offset `K + 1`, and `0` at all other offsets `< 2K + 1`. -/
def IsPairBalanced (K : ℕ) (b ε : ℕ → ℕ) : Prop :=
  (∀ m, b m ≤ 1) ∧
  (∀ m t, t < 2 * K + 1 →
    ε (m * (2 * K + 1) + t) =
      if t = 0 then 1
      else if t = K then 1 - b m
      else if t = K + 1 then b m
      else 0)

/-- The `(P + 1) × Q` augmented bit-Hankel matrix `[H_b^(shift); 1_Q^T]` over `ℚ`, whose first
`P` rows are `(b (q + p + shift))_{q < Q}` (`p < P`) and whose last row is the all-ones row `1_Q^T`. -/
def augmentedBitHankel (b : ℕ → ℕ) (P Q shift : ℕ) : Matrix (Fin (P + 1)) (Fin Q) ℚ :=
  Matrix.of (fun i q =>
    if i.val < P then (b (q.val + i.val + shift) : ℚ) else 1)

/-- Helper: full row-rank `rank([H_b^(shift); 1_Q^T]) = P + 1` implies affine linear independence. -/
private lemma augmentedBitHankel_rank_imp_indep (b : ℕ → ℕ) (P Q shift : ℕ)
    (hrank : (augmentedBitHankel b P Q shift).rank = P + 1)
    (γ : ℚ) (lam : Fin P → ℚ)
    (hlin : ∀ q : Fin Q, γ + ∑ p : Fin P, lam p * (b (q.val + p.val + shift) : ℚ) = 0) :
    γ = 0 ∧ ∀ p : Fin P, lam p = 0 := by
  let M := augmentedBitHankel b P Q shift
  have htr : M.transpose.rank = P + 1 := by
    rw [Matrix.rank_transpose]
    exact hrank
  have hker_dim : Module.finrank ℚ (LinearMap.ker M.transpose.mulVecLin) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
    have hdom : Module.finrank ℚ (Fin (P + 1) → ℚ) = P + 1 := by simp
    have hrange : Module.finrank ℚ (LinearMap.range M.transpose.mulVecLin) = P + 1 := by
      rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col, htr]
    omega
  have hker_bot : LinearMap.ker M.transpose.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hker_dim
  let u : Fin (P + 1) → ℚ := fun i =>
    if h : i.val < P then lam ⟨i.val, h⟩ else γ
  have hu_ker : u ∈ LinearMap.ker M.transpose.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext q
    change ∑ i : Fin (P + 1), M i q * u i = 0
    rw [Fin.sum_univ_castSucc]
    have hlast : M (Fin.last P) q * u (Fin.last P) = γ := by
      simp [M, augmentedBitHankel, u]
    rw [hlast]
    have hsum : ∑ p : Fin P, M p.castSucc q * u p.castSucc =
        ∑ p : Fin P, lam p * (b (q.val + p.val + shift) : ℚ) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [M, augmentedBitHankel, Matrix.of_apply, u, Fin.val_castSucc, p.isLt, ↓reduceIte,
        ↓reduceDIte, Fin.eta]
      ring
    rw [hsum, add_comm]
    exact hlin q
  rw [hker_bot, Submodule.mem_bot] at hu_ker
  refine ⟨?_, ?_⟩
  · have h := congr_fun hu_ker (Fin.last P)
    simpa [u] using h
  · intro p
    have h := congr_fun hu_ker p.castSucc
    simpa [u, p.isLt] using h

/-! ## Priority 1 (Blueprint A): Unconditional `(ND)` from Nonsingular Hankel Minor (Theorem 4.1) -/

/-- **Theorem 4.1a (`nonsingular_hankel_imp_pair_balanced_indep`):**
For any pair-balanced `{K, K+1}` word (`1 ≤ K`, `a = 2K + 1`), any shift `s`, if
`det(W_{d, d}) ≠ 0` and `(P + s) * a < d ≤ (Q - 1) * a`, then any affine relation
`γ + ∑_{p < P} lam_p * b (q + p + s) = 0` for all `q < Q` forces `γ = 0` and `∀ p, lam_p = 0`. -/
theorem nonsingular_hankel_imp_pair_balanced_indep (K P Q s d : ℕ) (hK : 1 ≤ K)
    (b ε : ℕ → ℕ) (hpb : IsPairBalanced K b ε)
    (hdet : (hankelMat ε d).det ≠ 0)
    (hP_lt : (P + s) * (2 * K + 1) < d)
    (hd_le : d ≤ (Q - 1) * (2 * K + 1))
    (γ : ℚ) (lam : Fin P → ℚ)
    (hlin : ∀ q : Fin Q, γ + ∑ p : Fin P, lam p * (b (q.val + p.val + s) : ℚ) = 0) :
    γ = 0 ∧ ∀ p : Fin P, lam p = 0 := by
  let a := 2 * K + 1
  have ha : a = 2 * K + 1 := rfl
  have ha_pos : 0 < a := by omega
  have hQ_ge2 : 2 ≤ Q := by
    have h1 : 0 < (Q - 1) * a := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hP_lt hd_le)
    have h2 : 0 < Q - 1 := Nat.pos_of_mul_pos_right h1
    omega
  -- First-difference coefficients c : Fin (P + 1) → ℚ
  let c : Fin (P + 1) → ℚ := fun p =>
    (if h1 : 0 < p.val then lam ⟨p.val - 1, by omega⟩ else 0) -
    (if h2 : p.val < P then lam ⟨p.val, h2⟩ else 0)
  -- Sum of c is 0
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
  -- For every q < Q - 1, ∑ p, c p * b (q + p + s) = 0
  have hc_b : ∀ q : ℕ, q < Q - 1 →
      ∑ p : Fin (P + 1), c p * (b (q + p.val + s) : ℚ) = 0 := by
    intro q hq
    have h1 : ∑ p : Fin (P + 1),
        (if h1 : 0 < p.val then lam ⟨p.val - 1, by omega⟩ else 0) * (b (q + p.val + s) : ℚ) =
        ∑ p : Fin P, lam p * (b ((q + 1) + p.val + s) : ℚ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      congr 3
      omega
    have h2 : ∑ p : Fin (P + 1),
        (if h2 : p.val < P then lam ⟨p.val, h2⟩ else 0) * (b (q + p.val + s) : ℚ) =
        ∑ p : Fin P, lam p * (b (q + p.val + s) : ℚ) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp [Fin.val_castSucc, p.isLt]
    have hsub : ∑ p : Fin (P + 1), c p * (b (q + p.val + s) : ℚ) =
        (∑ p : Fin P, lam p * (b ((q + 1) + p.val + s) : ℚ)) -
        (∑ p : Fin P, lam p * (b (q + p.val + s) : ℚ)) := by
      have hexp : ∀ p : Fin (P + 1), c p * (b (q + p.val + s) : ℚ) =
          (if h1 : 0 < p.val then lam ⟨p.val - 1, by omega⟩ else 0) * (b (q + p.val + s) : ℚ) -
          (if h2 : p.val < P then lam ⟨p.val, h2⟩ else 0) * (b (q + p.val + s) : ℚ) := by
        intro p; dsimp only [c]; ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, h1, h2]
    rw [hsub]
    have hq0 := hlin ⟨q, by omega⟩
    have hq1 := hlin ⟨q + 1, by omega⟩
    dsimp only at hq0 hq1
    linarith
  -- Lift c to u : Fin d → ℚ supported at (p + s) * a
  let u : Fin d → ℚ := fun j =>
    if h : j.val % a = 0 ∧ s ≤ j.val / a ∧ j.val / a - s < P + 1 then
      c ⟨j.val / a - s, h.2.2⟩
    else 0
  have hmul : (hankelMat ε d).mulVec u = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hankelMat, Matrix.of_apply, Pi.zero_apply]
    -- Reindex the sum over the support {(p + s) * a | p : Fin (P + 1)}
    let supp : Finset (Fin d) :=
      Finset.univ.filter (fun j : Fin d => j.val % a = 0 ∧ s ≤ j.val / a ∧ j.val / a - s < P + 1)
    have hsub : ∑ j : Fin d, (ε (i.val + j.val) : ℚ) * u j =
        ∑ j ∈ supp, (ε (i.val + j.val) : ℚ) * u j := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => ?_)).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      dsimp only [u]
      split_ifs
      ring
    rw [hsub]
    have hbij : ∑ j ∈ supp, (ε (i.val + j.val) : ℚ) * u j =
        ∑ p : Fin (P + 1), (ε (i.val + (p.val + s) * a) : ℚ) * c p := by
      refine Finset.sum_bij (fun j hj => ⟨j.val / a - s, (Finset.mem_filter.mp hj).2.2.2⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hval : j₁.val / a - s = j₂.val / a - s := congr_arg Fin.val heq
        have hdiv : j₁.val / a = j₂.val / a := by omega
        apply Fin.ext
        have hd1 := Nat.div_add_mod j₁.val a
        have hd2 := Nat.div_add_mod j₂.val a
        rw [h1.1, add_zero] at hd1
        rw [h2.1, add_zero] at hd2
        rw [← hd1, ← hd2, hdiv]
      · intro p _
        have hlt : (p.val + s) * a < d := by
          have hp : p.val + s ≤ P + s := by omega
          exact lt_of_le_of_lt (Nat.mul_le_mul_right a hp) hP_lt
        refine ⟨⟨(p.val + s) * a, hlt⟩, ?_, ?_⟩
        · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and,
            Nat.mul_mod_left, Nat.mul_div_cancel _ ha_pos]
          omega
        · apply Fin.ext
          simp only [Nat.mul_div_cancel _ ha_pos]
          omega
      · intro j hj
        have h := (Finset.mem_filter.mp hj).2
        have hjeq : (j.val / a - s + s) * a = j.val := by
          have hd := Nat.div_add_mod j.val a
          rw [h.1, add_zero] at hd
          have hsub_add : j.val / a - s + s = j.val / a := by omega
          rw [hsub_add, mul_comm, hd]
        dsimp only [u]
        split_ifs
        rw [hjeq]
    rw [hbij]
    -- Write i = q * a + t with q < Q - 1 and t < a
    set q := i.val / a
    set t := i.val % a
    have ht_lt : t < a := Nat.mod_lt i.val ha_pos
    have hi_eq : i.val = q * a + t := by
      have hd := Nat.div_add_mod i.val a
      rw [mul_comm] at hd
      exact hd.symm
    have hq_lt : q < Q - 1 := by
      have h1 : q * a ≤ i.val := by omega
      have h2 : q * a < (Q - 1) * a := lt_of_le_of_lt h1 (lt_of_lt_of_le i.isLt hd_le)
      exact Nat.lt_of_mul_lt_mul_right h2
    have heval : ∀ p : Fin (P + 1),
        (ε (i.val + (p.val + s) * a) : ℚ) =
          if t = 0 then 1
          else if t = K then 1 - (b (q + p.val + s) : ℚ)
          else if t = K + 1 then (b (q + p.val + s) : ℚ)
          else 0 := by
      intro p
      have hidx : i.val + (p.val + s) * a = (q + p.val + s) * (2 * K + 1) + t := by
        rw [hi_eq, ha]; ring
      rw [hidx, hpb.2 (q + p.val + s) t ht_lt]
      split_ifs with h0 hK' hK1
      · norm_num
      · have hble : b (q + p.val + s) ≤ 1 := hpb.1 _
        rw [Nat.cast_sub hble]
        norm_num
      · rfl
      · norm_num
    simp_rw [heval]
    split_ifs with h0 hK' hK1
    · simp_rw [one_mul]; exact hc_sum
    · have hlin_sub : ∑ p : Fin (P + 1), (1 - (b (q + p.val + s) : ℚ)) * c p =
          (∑ p : Fin (P + 1), c p) - ∑ p : Fin (P + 1), c p * (b (q + p.val + s) : ℚ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun p _ => by ring)
      rw [hlin_sub, hc_sum, hc_b q hq_lt, sub_zero]
    · have hcomm : ∑ p : Fin (P + 1), (b (q + p.val + s) : ℚ) * c p =
          ∑ p : Fin (P + 1), c p * (b (q + p.val + s) : ℚ) :=
        Finset.sum_congr rfl (fun p _ => mul_comm _ _)
      rw [hcomm]
      exact hc_b q hq_lt
    · simp
  have hu0 : u = 0 := by
    by_contra hne
    exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M := hankelMat ε d)).mp ⟨u, hne, hmul⟩)
  have hc0 : ∀ p : Fin (P + 1), c p = 0 := by
    intro p
    have hlt : (p.val + s) * a < d := by
      have hp : p.val + s ≤ P + s := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right a hp) hP_lt
    have h := congr_fun hu0 ⟨(p.val + s) * a, hlt⟩
    have hcond : ((p.val + s) * a) % a = 0 ∧ s ≤ ((p.val + s) * a) / a ∧
        ((p.val + s) * a) / a - s < P + 1 := by
      rw [Nat.mul_mod_left, Nat.mul_div_cancel _ ha_pos]
      omega
    dsimp only [u] at h
    split_ifs at h
    have hp_eq : (⟨((p.val + s) * a) / a - s, hcond.2.2⟩ : Fin (P + 1)) = p := by
      apply Fin.ext
      dsimp only
      rw [Nat.mul_div_cancel _ ha_pos]
      omega
    rwa [hp_eq] at h
  have hlam0 : ∀ p : Fin P, lam p = 0 := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      have h0 := hc0 ⟨0, by omega⟩
      simp only [c, lt_self_iff_false, ↓reduceDIte, hk, zero_sub, neg_eq_zero] at h0
      exact h0
    | succ k ih =>
      have hk_lt : k < P := by omega
      have hprev : lam ⟨k, hk_lt⟩ = 0 := ih hk_lt
      have hstep := hc0 ⟨k + 1, by omega⟩
      simp only [c, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hk] at hstep
      rw [hprev, zero_sub, neg_eq_zero] at hstep
      exact hstep
  refine ⟨?_, hlam0⟩
  have h0 := hlin ⟨0, by omega⟩
  simp only [hlam0, zero_mul, Finset.sum_const_zero, add_zero] at h0
  exact h0

/-- **Theorem 4.1b (`nonsingular_hankel_imp_augmentedBitHankel_rank`):**
Under the hypotheses of `nonsingular_hankel_imp_pair_balanced_indep`, the `(P + 1) × Q`
augmented bit-Hankel matrix `[H_b^(s); 1_Q^T]` has full row rank `P + 1`. -/
theorem nonsingular_hankel_imp_augmentedBitHankel_rank (K P Q s d : ℕ) (hK : 1 ≤ K)
    (b ε : ℕ → ℕ) (hpb : IsPairBalanced K b ε)
    (hdet : (hankelMat ε d).det ≠ 0)
    (hP_lt : (P + s) * (2 * K + 1) < d)
    (hd_le : d ≤ (Q - 1) * (2 * K + 1)) :
    (augmentedBitHankel b P Q s).rank = P + 1 := by
  let M := augmentedBitHankel b P Q s
  have hker_bot : LinearMap.ker M.transpose.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    let γ : ℚ := u (Fin.last P)
    let lam : Fin P → ℚ := fun p => u p.castSucc
    have hlin : ∀ q : Fin Q, γ + ∑ p : Fin P, lam p * (b (q.val + p.val + s) : ℚ) = 0 := by
      intro q
      have hq := congr_fun hu q
      change ∑ i : Fin (P + 1), M i q * u i = 0 at hq
      rw [Fin.sum_univ_castSucc] at hq
      have hlast : M (Fin.last P) q * u (Fin.last P) = γ := by
        simp [M, augmentedBitHankel, γ]
      have hsum : ∑ p : Fin P, M p.castSucc q * u p.castSucc =
          ∑ p : Fin P, lam p * (b (q.val + p.val + s) : ℚ) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        simp only [M, augmentedBitHankel, Matrix.of_apply, lam, Fin.val_castSucc, p.isLt,
          ↓reduceIte]
        ring
      rw [hsum, hlast, add_comm] at hq
      exact hq
    obtain ⟨hγ0, hlam0⟩ :=
      nonsingular_hankel_imp_pair_balanced_indep K P Q s d hK b ε hpb hdet hP_lt hd_le γ lam hlin
    ext i
    by_cases hi : i.val < P
    · have hi_eq : i = (⟨i.val, hi⟩ : Fin P).castSucc := Fin.ext rfl
      rw [hi_eq]
      exact hlam0 ⟨i.val, hi⟩
    · have hi_eq : i = Fin.last P := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hi_eq]
      exact hγ0
  have hker_dim : Module.finrank ℚ (LinearMap.ker M.transpose.mulVecLin) = 0 := by
    rw [hker_bot, finrank_bot]
  have hrn := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
  have hdom : Module.finrank ℚ (Fin (P + 1) → ℚ) = P + 1 := by simp
  have hrange : Module.finrank ℚ (LinearMap.range M.transpose.mulVecLin) = M.rank := by
    rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col, Matrix.rank_transpose]
  change M.rank = P + 1
  omega

/-- **Lemma 4.3a for Pair-Balanced Words (`pair_balanced_ones_not_in_rowspace_of_ND`):**
Under affine non-degeneracy `(ND)` at shifts `0` and `1`, the all-ones vector `1_{Qa}`
does NOT lie in `rowspace(W_{Pa, Qa})`. -/
theorem pair_balanced_ones_not_in_rowspace_of_ND (K P Q : ℕ) (hK : 1 ≤ K)
    (b ε : ℕ → ℕ) (hpb : IsPairBalanced K b ε)
    (hND0 : (augmentedBitHankel b P Q 0).rank = P + 1)
    (hND1 : (augmentedBitHankel b P Q 1).rank = P + 1) :
    ¬ ∃ c : Fin (P * (2 * K + 1)) → ℚ,
        ∀ i : Fin (Q * (2 * K + 1)),
          (1 : ℚ) = ∑ j : Fin (P * (2 * K + 1)), c j * (ε (i.val + j.val) : ℚ) := by
  rintro ⟨cflat, hcflat⟩
  let a := 2 * K + 1
  have ha : a = 2 * K + 1 := rfl
  have ha_pos : 0 < a := by omega
  have hind0 := augmentedBitHankel_rank_imp_indep b P Q 0 hND0
  have hind1 := augmentedBitHankel_rank_imp_indep b P Q 1 hND1
  -- Reshape cflat into c : Fin P → Fin a → ℚ
  let c : Fin P → Fin a → ℚ := fun p r =>
    cflat ⟨p.val * a + r.val, by
      calc p.val * a + r.val < p.val * a + a := Nat.add_lt_add_left r.isLt _
        _ = (p.val + 1) * a := by ring
        _ ≤ P * a := Nat.mul_le_mul_right a p.isLt⟩
  have hrow : ∀ (q : Fin Q) (t : Fin a),
      (1 : ℚ) = ∑ p : Fin P, ∑ r : Fin a,
        c p r * (ε ((q.val * a + t.val) + (p.val * a + r.val)) : ℚ) := by
    intro q t
    let i : Fin (Q * a) := ⟨q.val * a + t.val, by
      calc q.val * a + t.val < q.val * a + a := Nat.add_lt_add_left t.isLt _
        _ = (q.val + 1) * a := by ring
        _ ≤ Q * a := Nat.mul_le_mul_right a q.isLt⟩
    have h := hcflat i
    rw [← (finProdFinEquiv (m := P) (n := a)).sum_comp, Fintype.sum_prod_type] at h
    rw [h]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ => ?_))
    have hval : (finProdFinEquiv (p, r)).val = p.val * a + r.val := by
      simp [finProdFinEquiv, add_comm, mul_comm]
    have hfin : finProdFinEquiv (p, r) = ⟨p.val * a + r.val, by
      calc p.val * a + r.val < p.val * a + a := Nat.add_lt_add_left r.isLt _
        _ = (p.val + 1) * a := by ring
        _ ≤ P * a := Nat.mul_le_mul_right a p.isLt⟩ := Fin.ext hval
    rw [hfin]
  -- Helper: evaluate ε at (q + p) * a + (t + r)
  have heps_blk : ∀ (m r : ℕ), r < a →
      (ε (m * a + r) : ℚ) =
        if r = 0 then 1
        else if r = K then 1 - (b m : ℚ)
        else if r = K + 1 then (b m : ℚ)
        else 0 := by
    intro m r hr
    change (ε (m * (2 * K + 1) + r) : ℚ) = _
    rw [hpb.2 m r hr]
    split_ifs
    · norm_num
    · rw [Nat.cast_sub (hpb.1 m)]; norm_num
    · rfl
    · norm_num
  -- Step 1: For 0 ≤ t ≤ K, pure shift-0 equation gives c p (K + 1 - t) = c p (K - t)
  -- and at t = 0 also ∑ p, (c p 0 + c p K) = 1.
  have hshift0_eq : ∀ (t : ℕ) (ht : t ≤ K),
      (∀ p : Fin P, c p ⟨K + 1 - t, by omega⟩ = c p ⟨K - t, by omega⟩) ∧
      (t = 0 → ∑ p : Fin P, (c p ⟨0, by omega⟩ + c p ⟨K, by omega⟩) = 1) := by
    intro t ht
    have ht_lt : t < a := by omega
    have hlin : ∀ q : Fin Q,
        ((∑ p : Fin P, (c p ⟨K - t, by omega⟩ +
            (if h0 : t = 0 then c p ⟨0, by omega⟩ else c p ⟨a - t, by omega⟩))) - 1) +
        ∑ p : Fin P, (c p ⟨K + 1 - t, by omega⟩ - c p ⟨K - t, by omega⟩) *
            (b (q.val + p.val + 0) : ℚ) = 0 := by
      intro q
      have hq := hrow q ⟨t, ht_lt⟩
      have hinner : ∀ p : Fin P,
          ∑ r : Fin a, c p r * (ε ((q.val * a + t) + (p.val * a + r.val)) : ℚ) =
            (c p ⟨K - t, by omega⟩ +
              (if h0 : t = 0 then c p ⟨0, by omega⟩ else c p ⟨a - t, by omega⟩)) +
            (c p ⟨K + 1 - t, by omega⟩ - c p ⟨K - t, by omega⟩) *
              (b (q.val + p.val) : ℚ) := by
        intro p
        have hterm : ∀ r : Fin a,
            c p r * (ε ((q.val * a + t) + (p.val * a + r.val)) : ℚ) =
              (if r.val = K - t then c p r * (1 - (b (q.val + p.val) : ℚ)) else 0) +
              (if r.val = K + 1 - t then c p r * (b (q.val + p.val) : ℚ) else 0) +
              (if r.val = (if t = 0 then 0 else a - t) then c p r else 0) := by
          intro r
          by_cases hlt : t + r.val < a
          · have hidx : (q.val * a + t) + (p.val * a + r.val) =
                (q.val + p.val) * a + (t + r.val) := by ring
            rw [hidx, heps_blk (q.val + p.val) (t + r.val) hlt]
            split_ifs <;> first | omega | ring
          · have hlt2 : t + r.val - a < a := by omega
            have hidx : (q.val * a + t) + (p.val * a + r.val) =
                (q.val + p.val + 1) * a + (t + r.val - a) := by
              have hmul : (q.val + p.val + 1) * a = q.val * a + p.val * a + a := by ring
              omega
            rw [hidx, heps_blk (q.val + p.val + 1) (t + r.val - a) hlt2]
            have hneK : t + r.val - a ≠ K := by omega
            have hneK1 : t + r.val - a ≠ K + 1 := by omega
            split_ifs <;> first | omega | ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hs1 : ∑ r : Fin a, (if r.val = K - t then c p r * (1 - (b (q.val + p.val) : ℚ)) else 0) =
            c p ⟨K - t, by omega⟩ * (1 - (b (q.val + p.val) : ℚ)) := by
          rw [Finset.sum_eq_single (⟨K - t, by omega⟩ : Fin a)]
          · simp
          · intro r _ hne
            have : r.val ≠ K - t := fun heq => hne (Fin.ext heq)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 : ∑ r : Fin a, (if r.val = K + 1 - t then c p r * (b (q.val + p.val) : ℚ) else 0) =
            c p ⟨K + 1 - t, by omega⟩ * (b (q.val + p.val) : ℚ) := by
          rw [Finset.sum_eq_single (⟨K + 1 - t, by omega⟩ : Fin a)]
          · simp
          · intro r _ hne
            have : r.val ≠ K + 1 - t := fun heq => hne (Fin.ext heq)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs3 : ∑ r : Fin a, (if r.val = (if t = 0 then 0 else a - t) then c p r else 0) =
            (if h0 : t = 0 then c p ⟨0, by omega⟩ else c p ⟨a - t, by omega⟩) := by
          by_cases h0 : t = 0
          · simp only [h0, ↓reduceIte, ↓reduceDIte]
            rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin a)]
            · simp
            · intro r _ hne
              have : r.val ≠ 0 := fun heq => hne (Fin.ext heq)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [h0, ↓reduceIte, ↓reduceDIte]
            rw [Finset.sum_eq_single (⟨a - t, by omega⟩ : Fin a)]
            · simp
            · intro r _ hne
              have : r.val ≠ a - t := fun heq => hne (Fin.ext heq)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs1, hs2, hs3]
        ring
      simp_rw [hinner] at hq
      rw [Finset.sum_add_distrib] at hq
      simp only [Nat.add_zero]
      linarith
    obtain ⟨hγ0, hlam0⟩ := hind0 _ _ hlin
    refine ⟨fun p => by have := hlam0 p; linarith, fun ht0 => ?_⟩
    subst ht0
    simp only [↓reduceDIte, Nat.sub_zero] at hγ0
    have hcomm : ∑ p : Fin P, (c p ⟨0, by omega⟩ + c p ⟨K, by omega⟩) =
        ∑ p : Fin P, (c p ⟨K, by omega⟩ + c p ⟨0, by omega⟩) :=
      Finset.sum_congr rfl (fun p _ => add_comm _ _)
    linarith
  -- Step 2: For K + 2 ≤ t < a, pure shift-1 equation gives c p (a + K + 1 - t) = c p (a + K - t)
  have hshift1_eq : ∀ (t : ℕ) (ht_lo : K + 2 ≤ t) (ht_hi : t < a),
      ∀ p : Fin P, c p ⟨a + K + 1 - t, by omega⟩ = c p ⟨a + K - t, by omega⟩ := by
    intro t ht_lo ht_hi
    have hlin : ∀ q : Fin Q,
        ((∑ p : Fin P, (c p ⟨a - t, by omega⟩ + c p ⟨a + K - t, by omega⟩)) - 1) +
        ∑ p : Fin P, (c p ⟨a + K + 1 - t, by omega⟩ - c p ⟨a + K - t, by omega⟩) *
            (b (q.val + p.val + 1) : ℚ) = 0 := by
      intro q
      have hq := hrow q ⟨t, ht_hi⟩
      have hinner : ∀ p : Fin P,
          ∑ r : Fin a, c p r * (ε ((q.val * a + t) + (p.val * a + r.val)) : ℚ) =
            (c p ⟨a - t, by omega⟩ + c p ⟨a + K - t, by omega⟩) +
            (c p ⟨a + K + 1 - t, by omega⟩ - c p ⟨a + K - t, by omega⟩) *
              (b (q.val + p.val + 1) : ℚ) := by
        intro p
        have hterm : ∀ r : Fin a,
            c p r * (ε ((q.val * a + t) + (p.val * a + r.val)) : ℚ) =
              (if r.val = a - t then c p r else 0) +
              (if r.val = a + K - t then c p r * (1 - (b (q.val + p.val + 1) : ℚ)) else 0) +
              (if r.val = a + K + 1 - t then c p r * (b (q.val + p.val + 1) : ℚ) else 0) := by
          intro r
          by_cases hlt : t + r.val < a
          · have hidx : (q.val * a + t) + (p.val * a + r.val) =
                (q.val + p.val) * a + (t + r.val) := by ring
            rw [hidx, heps_blk (q.val + p.val) (t + r.val) hlt]
            split_ifs <;> first | omega | ring
          · have hlt2 : t + r.val - a < a := by omega
            have hidx : (q.val * a + t) + (p.val * a + r.val) =
                (q.val + p.val + 1) * a + (t + r.val - a) := by
              have hmul : (q.val + p.val + 1) * a = q.val * a + p.val * a + a := by ring
              omega
            rw [hidx, heps_blk (q.val + p.val + 1) (t + r.val - a) hlt2]
            split_ifs <;> first | omega | ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hs1 : ∑ r : Fin a, (if r.val = a - t then c p r else 0) =
            c p ⟨a - t, by omega⟩ := by
          rw [Finset.sum_eq_single (⟨a - t, by omega⟩ : Fin a)]
          · simp
          · intro r _ hne
            have : r.val ≠ a - t := fun heq => hne (Fin.ext heq)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 : ∑ r : Fin a,
            (if r.val = a + K - t then c p r * (1 - (b (q.val + p.val + 1) : ℚ)) else 0) =
            c p ⟨a + K - t, by omega⟩ * (1 - (b (q.val + p.val + 1) : ℚ)) := by
          rw [Finset.sum_eq_single (⟨a + K - t, by omega⟩ : Fin a)]
          · simp
          · intro r _ hne
            have : r.val ≠ a + K - t := fun heq => hne (Fin.ext heq)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs3 : ∑ r : Fin a,
            (if r.val = a + K + 1 - t then c p r * (b (q.val + p.val + 1) : ℚ) else 0) =
            c p ⟨a + K + 1 - t, by omega⟩ * (b (q.val + p.val + 1) : ℚ) := by
          rw [Finset.sum_eq_single (⟨a + K + 1 - t, by omega⟩ : Fin a)]
          · simp
          · intro r _ hne
            have : r.val ≠ a + K + 1 - t := fun heq => hne (Fin.ext heq)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs1, hs2, hs3]
        ring
      simp_rw [hinner] at hq
      rw [Finset.sum_add_distrib] at hq
      linarith
    obtain ⟨_, hlam0⟩ := hind1 _ _ hlin
    intro p
    have := hlam0 p
    linarith
  -- Step 3: c p r = c p 0 for ALL r : Fin a
  let α : Fin P → ℚ := fun p => c p ⟨0, ha_pos⟩
  have hc_const : ∀ (p : Fin P) (r : Fin a), c p r = α p := by
    intro p ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < a := by omega
      have hprev : c p ⟨k, hk_lt⟩ = α p := ih hk_lt
      rw [← hprev]
      by_cases hle : k ≤ K
      · have h := (hshift0_eq (K - k) (by omega)).1 p
        have h1 : K + 1 - (K - k) = k + 1 := by omega
        have h2 : K - (K - k) = k := by omega
        simpa only [h1, h2] using h
      · have h := hshift1_eq (a + K - k) (by omega) (by omega) p
        have h1 : a + K + 1 - (a + K - k) = k + 1 := by omega
        have h2 : a + K - (a + K - k) = k := by omega
        simpa only [h1, h2] using h
  -- From t = 0: 2 * ∑ p, α p = 1
  have hsum_α : 2 * ∑ p : Fin P, α p = 1 := by
    have h0 := (hshift0_eq 0 (Nat.zero_le K)).2 rfl
    have hrew : ∑ p : Fin P, (c p ⟨0, by omega⟩ + c p ⟨K, by omega⟩) =
        2 * ∑ p : Fin P, α p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [hc_const p ⟨0, by omega⟩, hc_const p ⟨K, by omega⟩]
      ring
    linarith
  -- Step 4: Plug t = K + 1 into hrow: S(q) = S(q + 1) for all q < Q, where S(q) = ∑ p, α p * b(q + p)
  let S : ℕ → ℚ := fun q => ∑ p : Fin P, α p * (b (q + p.val) : ℚ)
  have hS_step : ∀ q : Fin Q, S (q.val + 1) = S q.val := by
    intro q
    have hq := hrow q ⟨K + 1, by omega⟩
    have hinner : ∀ p : Fin P,
        ∑ r : Fin a, c p r * (ε ((q.val * a + (K + 1)) + (p.val * a + r.val)) : ℚ) =
          2 * α p + α p * (b (q.val + p.val) : ℚ) - α p * (b (q.val + 1 + p.val) : ℚ) := by
      intro p
      have hterm : ∀ r : Fin a,
          c p r * (ε ((q.val * a + (K + 1)) + (p.val * a + r.val)) : ℚ) =
            (if r.val = 0 then α p * (b (q.val + p.val) : ℚ) else 0) +
            (if r.val = K then α p else 0) +
            (if r.val = 2 * K then α p * (1 - (b (q.val + 1 + p.val) : ℚ)) else 0) := by
        intro r
        rw [hc_const p r]
        by_cases hlt : K + 1 + r.val < a
        · have hidx : (q.val * a + (K + 1)) + (p.val * a + r.val) =
              (q.val + p.val) * a + (K + 1 + r.val) := by ring
          rw [hidx, heps_blk (q.val + p.val) (K + 1 + r.val) hlt]
          split_ifs <;> first | omega | ring
        · have hlt2 : K + 1 + r.val - a < a := by omega
          have hidx : (q.val * a + (K + 1)) + (p.val * a + r.val) =
              (q.val + 1 + p.val) * a + (K + 1 + r.val - a) := by
            have hmul : (q.val + 1 + p.val) * a = q.val * a + p.val * a + a := by ring
            omega
          rw [hidx, heps_blk (q.val + 1 + p.val) (K + 1 + r.val - a) hlt2]
          split_ifs <;> first | omega | ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ r : Fin a, (if r.val = 0 then α p * (b (q.val + p.val) : ℚ) else 0) =
          α p * (b (q.val + p.val) : ℚ) := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin a)]
        · simp
        · intro r _ hne
          have : r.val ≠ 0 := fun heq => hne (Fin.ext heq)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : ∑ r : Fin a, (if r.val = K then α p else 0) = α p := by
        rw [Finset.sum_eq_single (⟨K, by omega⟩ : Fin a)]
        · simp
        · intro r _ hne
          have : r.val ≠ K := fun heq => hne (Fin.ext heq)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs3 : ∑ r : Fin a,
          (if r.val = 2 * K then α p * (1 - (b (q.val + 1 + p.val) : ℚ)) else 0) =
          α p * (1 - (b (q.val + 1 + p.val) : ℚ)) := by
        rw [Finset.sum_eq_single (⟨2 * K, by omega⟩ : Fin a)]
        · simp
        · intro r _ hne
          have : r.val ≠ 2 * K := fun heq => hne (Fin.ext heq)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, hs2, hs3]
      ring
    simp_rw [hinner] at hq
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hq
    dsimp only [S]
    linarith
  have hS_const : ∀ q : Fin Q, S q.val = S 0 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hS_step ⟨k, by omega⟩, ih (by omega)]
  have hlin_α : ∀ q : Fin Q, (-S 0) + ∑ p : Fin P, α p * (b (q.val + p.val + 0) : ℚ) = 0 := by
    intro q
    simp only [Nat.add_zero]
    have := hS_const q
    dsimp only [S] at this
    linarith
  obtain ⟨_, hα0⟩ := hind0 (-S 0) α hlin_α
  have hsum0 : ∑ p : Fin P, α p = 0 := Finset.sum_eq_zero (fun p _ => hα0 p)
  linarith

/-- Unconditional `1_{Qa} ⊥ V_β` directly for pair-balanced words over `ℚ`. -/
theorem pair_balanced_ones_perp_V_beta (K P Q β : ℕ) (hK : 1 ≤ K)
    (b ε : ℕ → ℕ) (hpb : IsPairBalanced K b ε)
    (hβ : β < 2 * K + 1)
    (hPa : (2 * K + 1) + K ≤ P * (2 * K + 1))
    (v : Fin (Q * (2 * K + 1)) → ℚ)
    (hsupp : ∀ i : Fin (Q * (2 * K + 1)), ε (i.val + β) ≠ 0 → v i = 0)
    (hker : ∀ j : Fin (P * (2 * K + 1)),
      ∑ i : Fin (Q * (2 * K + 1)), v i * (ε (i.val + j.val) : ℚ) = 0) :
    ∑ i : Fin (Q * (2 * K + 1)), v i = 0 := by
  let a := 2 * K + 1
  have ha : a = 2 * K + 1 := rfl
  have ha_pos : 0 < a := by omega
  have hwin : ∀ n : ℕ, ε n = 0 → ∑ j ∈ Finset.Icc 1 K, (ε (n + j) : ℚ) = 1 := by
    intro n h0
    set m := n / a
    set t := n % a
    have ht_lt : t < a := Nat.mod_lt n ha_pos
    have hn_eq : n = m * a + t := by
      have hd := Nat.div_add_mod n a; rw [mul_comm] at hd; exact hd.symm
    have heps_blk : ∀ (m' r : ℕ), r < a →
        (ε (m' * a + r) : ℚ) =
          if r = 0 then 1
          else if r = K then 1 - (b m' : ℚ)
          else if r = K + 1 then (b m' : ℚ)
          else 0 := by
      intro m' r hr
      change (ε (m' * (2 * K + 1) + r) : ℚ) = _
      rw [hpb.2 m' r hr]
      split_ifs
      · norm_num
      · rw [Nat.cast_sub (hpb.1 m')]; norm_num
      · rfl
      · norm_num
    have h0' : (ε (m * a + t) : ℚ) = 0 := by rw [← hn_eq, h0]; norm_num
    rw [heps_blk m t ht_lt] at h0'
    have ht_ne0 : t ≠ 0 := by
      intro ht0; rw [ht0] at h0'; norm_num at h0'
    by_cases ht_ltK : t < K
    · -- 1 ≤ t ≤ K - 1: both K - t and K + 1 - t are in Icc 1 K
      have hterm : ∀ j ∈ Finset.Icc 1 K, (ε (n + j) : ℚ) =
          (if j = K - t then 1 - (b m : ℚ) else 0) +
          (if j = K + 1 - t then (b m : ℚ) else 0) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hidx : n + j = m * a + (t + j) := by rw [hn_eq]; omega
        rw [hidx, heps_blk m (t + j) (by omega)]
        split_ifs <;> first | omega | ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hs1 : ∑ j ∈ Finset.Icc 1 K, (if j = K - t then 1 - (b m : ℚ) else 0) = 1 - (b m : ℚ) := by
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_Icc]; omega
      have hs2 : ∑ j ∈ Finset.Icc 1 K, (if j = K + 1 - t then (b m : ℚ) else 0) = (b m : ℚ) := by
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_Icc]; omega
      rw [hs1, hs2]; ring
    · by_cases htK : t = K
      · simp only [htK, ↓reduceIte] at h0'
        have hK_ne0 : K ≠ 0 := by omega
        simp only [hK_ne0, ↓reduceIte] at h0'
        have hbm : (b m : ℚ) = 1 := by linarith
        rw [Finset.sum_eq_single 1]
        · have hidx : n + 1 = m * a + (K + 1) := by rw [hn_eq, htK, Nat.add_assoc]
          rw [hidx, heps_blk m (K + 1) (by omega)]
          have h1 : K + 1 ≠ 0 := by omega
          have h2 : K + 1 ≠ K := by omega
          simp [hbm]
        · intro j hj hne
          rw [Finset.mem_Icc] at hj
          have hidx : n + j = m * a + (K + j) := by rw [hn_eq, htK, Nat.add_assoc]
          rw [hidx, heps_blk m (K + j) (by omega)]
          split_ifs <;> first | omega | rfl
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩) h
      · -- K + 1 ≤ t ≤ 2K: the unique 1 is at j = a - t ∈ Icc 1 K (landing at (m + 1) * a + 0)
        have ht_ge : K + 1 ≤ t := by omega
        have hm1 : (m + 1) * a = m * a + a := by ring
        rw [Finset.sum_eq_single (a - t)]
        · have hidx : n + (a - t) = (m + 1) * a + 0 := by omega
          rw [hidx, heps_blk (m + 1) 0 ha_pos]
          simp
        · intro j hj hne
          rw [Finset.mem_Icc] at hj
          by_cases hlt : t + j < a
          · have hidx : n + j = m * a + (t + j) := by rw [hn_eq, Nat.add_assoc]
            rw [hidx, heps_blk m (t + j) hlt]
            split_ifs <;> first | omega | rfl
          · have hidx : n + j = (m + 1) * a + (t + j - a) := by omega
            rw [hidx, heps_blk (m + 1) (t + j - a) (by omega)]
            split_ifs <;> first | omega | rfl
        · intro h; exact absurd (Finset.mem_Icc.mpr (by omega)) h
  have hrewrite : ∑ i : Fin (Q * a), v i =
      ∑ i : Fin (Q * a), v i * ∑ j ∈ Finset.Icc 1 K, (ε (i.val + β + j) : ℚ) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h0 : ε (i.val + β) = 0
    · rw [hwin (i.val + β) h0, mul_one]
    · rw [hsupp i h0, zero_mul]
  rw [hrewrite]
  have hswap : ∑ i : Fin (Q * a), v i * ∑ j ∈ Finset.Icc 1 K, (ε (i.val + β + j) : ℚ) =
      ∑ j ∈ Finset.Icc 1 K, ∑ i : Fin (Q * a), v i * (ε (i.val + (β + j)) : ℚ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [Nat.add_assoc]
  rw [hswap]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  rw [Finset.mem_Icc] at hj
  exact hker ⟨β + j, by omega⟩

/-! ## Priority 2 (Blueprint B): General `q ≥ 2, 1 ≤ d < q` `q`-Band Gap Words (Theorem 4.3) -/

/-- Lower endpoint of the `j`-th band (`0 ≤ j < q`) in a `q`-band `{K, K+1}` gap word
with block length `a = q * K + d`. -/
def qBandLo (K d q j : ℕ) : ℕ := j * K + (j + d - q)

/-- Upper endpoint of the `j`-th band (`0 ≤ j < q`) in a `q`-band `{K, K+1}` gap word
with block length `a = q * K + d`. -/
def qBandHi (K d _q j : ℕ) : ℕ := j * K + min j d

/-- The set of free indicator offsets `r ∈ (qBandLo K d q j, qBandHi K d q j]` across
all `1 ≤ j < q`. -/
def qBandFreeOffsets (K d q : ℕ) : Finset ℕ :=
  (Finset.Ico 1 q).biUnion (fun j => Finset.Ioc (qBandLo K d q j) (qBandHi K d q j))

/-- A `q`-band `{K, K+1}` gap word `ε : ℕ → ℕ` with block length `a = q * K + d` (`q ≥ 2`,
`1 ≤ d < q`): in every block `m`, `ε(m * a) = 1`, each band `j ∈ {1, ..., q - 1}` contains
exactly one `1` in `[qBandLo K d q j, qBandHi K d q j]`, and `ε` is `0` at all other offsets `< a`. -/
def IsQBandGapWord (K d q : ℕ) (ε : ℕ → ℕ) : Prop :=
  (∀ n, ε n ≤ 1) ∧
  (∀ m, ε (m * (q * K + d)) = 1) ∧
  (∀ m j, 1 ≤ j → j < q →
    ∑ r ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j), ε (m * (q * K + d) + r) = 1) ∧
  (∀ m r, r < q * K + d → r ≠ 0 →
    (∀ j, 1 ≤ j → j < q → ¬ (qBandLo K d q j ≤ r ∧ r ≤ qBandHi K d q j)) →
    ε (m * (q * K + d) + r) = 0)

/-- The `(P * |F| + 1) × Q` augmented `q`-band Hankel matrix over `ℚ`, indexed by
`Option (Fin P × qBandFreeOffsets K d q)` on rows (where `none` is the constant-1 row and
`some (p, r)` is the free-offset row `blk ↦ ε((blk + p + shift) * a + r)`). -/
def augmentedQBandHankel (K d q P Q shift : ℕ) (ε : ℕ → ℕ) :
    Matrix (Option (Fin P × {r // r ∈ qBandFreeOffsets K d q})) (Fin Q) ℚ :=
  Matrix.of (fun row blk =>
    match row with
    | none => 1
    | some (p, r) => (ε ((blk.val + p.val + shift) * (q * K + d) + r.val) : ℚ))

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

/-- Helper: disjointness and bounds of the `q` bands when `K ≥ min d (q - d) + 1`. -/
private lemma qBand_props (K d q : ℕ) (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hK : min d (q - d) + 1 ≤ K) :
    (∀ j, 1 ≤ j → j < q → qBandLo K d q j < qBandHi K d q j) ∧
    (∀ j, 1 ≤ j → j + 1 < q → qBandHi K d q j < qBandLo K d q (j + 1)) ∧
    (qBandLo K d q 1 = K ∧ qBandHi K d q 1 = K + 1) ∧
    (qBandLo K d q (q - 1) = (q - 1) * K + d - 1 ∧ qBandHi K d q (q - 1) = (q - 1) * K + d) ∧
    (∀ j, 1 ≤ j → j < q → qBandHi K d q j < q * K + d) := by
  have h1 : ∀ j, 1 ≤ j → j < q → qBandLo K d q j < qBandHi K d q j := by
    intro j hj1 hjq
    simp only [qBandLo, qBandHi]
    omega
  have h2 : ∀ j, 1 ≤ j → j + 1 < q → qBandHi K d q j < qBandLo K d q (j + 1) := by
    intro j hj1 hjq
    simp only [qBandLo, qBandHi]
    have hmul : (j + 1) * K = j * K + K := by ring
    omega
  have h3 : qBandLo K d q 1 = K ∧ qBandHi K d q 1 = K + 1 := by
    simp only [qBandLo, qBandHi, one_mul]
    omega
  have h4 : qBandLo K d q (q - 1) = (q - 1) * K + d - 1 ∧
      qBandHi K d q (q - 1) = (q - 1) * K + d := by
    simp only [qBandLo, qBandHi]
    omega
  have h5 : ∀ j, 1 ≤ j → j < q → qBandHi K d q j < q * K + d := by
    intro j hj1 hjq
    simp only [qBandHi]
    have hmul : j * K + K ≤ q * K := by
      have : j + 1 ≤ q := hjq
      calc j * K + K = (j + 1) * K := by ring
        _ ≤ q * K := Nat.mul_le_mul_right K this
    omega
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Lemma 4.3a in Full Generality (`ones_not_in_rowspace_of_ND_q` — Theorem 4.3a):**
For ANY `q ≥ 2`, `1 ≤ d < q`, `D = min d (q - d)`, `K ≥ D + 1` (in particular all `K ≥ 2 * D + 2`),
`a = q * K + d`, and ANY `q`-band gap word `ε` satisfying affine non-degeneracy `(ND)` at shifts
`0` and `1`, the all-ones vector `1_{Qa}` does NOT lie in `rowspace(W_{Pa, Qa})`. -/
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
  have ha : a = q * K + d := rfl
  have hD_pos : 1 ≤ min d (q - d) := by omega
  have hK_lo : min d (q - d) + 1 ≤ K := hK
  have h2K_le : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  have ha_pos : 0 < a := by omega
  obtain ⟨hband_lt, hband_disj, ⟨hlo1, hhi1⟩, ⟨hloq1, hhiq1⟩, hband_bound⟩ :=
    qBand_props K d q hq hd_lo hd_hi hK_lo
  have hqK_sub : (q - 1) * K + K = q * K := by
    have : q - 1 + 1 = q := by omega
    calc (q - 1) * K + K = (q - 1 + 1) * K := by ring
      _ = q * K := by rw [this]
  have hhiq1_eq : qBandHi K d q (q - 1) = a - K := by omega
  have hloq1_eq : qBandLo K d q (q - 1) = a - K - 1 := by omega
  have hband_mono : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ < q →
      qBandHi K d q j₁ < qBandLo K d q j₂ := by
    intro j₁ j₂ hj₁ hlt hj₂
    induction j₂ with
    | zero => omega
    | succ k ih =>
      by_cases heq : j₁ = k
      · subst heq; exact hband_disj j₁ hj₁ hj₂
      · have h1 := ih (by omega) (by omega)
        have h2 := hband_lt k (by omega) (by omega)
        have h3 := hband_disj k (by omega) hj₂
        omega
  have hband_unique : ∀ r j₁ j₂, 1 ≤ j₁ → j₁ < q → 1 ≤ j₂ → j₂ < q →
      qBandLo K d q j₁ ≤ r → r ≤ qBandHi K d q j₁ →
      qBandLo K d q j₂ ≤ r → r ≤ qBandHi K d q j₂ → j₁ = j₂ := by
    intro r j₁ j₂ hj₁ hq₁ hj₂ hq₂ hlo₁ hhi₁ hlo₂ hhi₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hband_mono j₁ j₂ hj₁ hlt hq₂; omega
    · have := hband_mono j₂ j₁ hj₂ hgt hq₁; omega
  have hband_lo_ge : ∀ j, 1 ≤ j → j < q → K ≤ qBandLo K d q j := by
    intro j hj1 hjq
    by_cases heq : j = 1
    · rw [heq, hlo1]
    · have := hband_mono 1 j le_rfl (by omega) hjq
      omega
  -- Helper: decompose ∑_{u ∈ [lo_j, hi_j]} f u * ε(m * a + u) into constant + free offsets
  have hband_elim : ∀ (m j : ℕ), 1 ≤ j → j < q →
      ∀ f : ℕ → ℚ,
      ∑ u ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j), f u * (ε (m * a + u) : ℚ) =
        f (qBandLo K d q j) +
        ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
          (f u - f (qBandLo K d q j)) * (ε (m * a + u) : ℚ) := by
    intro m j hj1 hjq f
    have hlo_lt : qBandLo K d q j < qBandHi K d q j := hband_lt j hj1 hjq
    have hsum1 : ∑ u ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j), (ε (m * a + u) : ℚ) = 1 := by
      exact_mod_cast hqb.2.2.1 m j hj1 hjq
    have hsplit : ∀ g : ℕ → ℚ,
        ∑ u ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j), g u =
          g (qBandLo K d q j) + ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j), g u := by
      intro g
      have hdisj : Disjoint ({qBandLo K d q j} : Finset ℕ)
          (Finset.Ioc (qBandLo K d q j) (qBandHi K d q j)) := by
        simp [Finset.disjoint_singleton_left]
      have hunion : {qBandLo K d q j} ∪ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j) =
          Finset.Icc (qBandLo K d q j) (qBandHi K d q j) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc, Finset.mem_Icc]
        omega
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
    have hsum1' := hsplit (fun u => (ε (m * a + u) : ℚ))
    rw [hsum1] at hsum1'
    have hlo_val : (ε (m * a + qBandLo K d q j) : ℚ) =
        1 - ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j), (ε (m * a + u) : ℚ) := by
      linarith
    rw [hsplit (fun u => f u * (ε (m * a + u) : ℚ)), hlo_val]
    have hrhs : ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
        (f u - f (qBandLo K d q j)) * (ε (m * a + u) : ℚ) =
        (∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j), f u * (ε (m * a + u) : ℚ)) -
        f (qBandLo K d q j) *
          ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j), (ε (m * a + u) : ℚ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => by ring)
    rw [hrhs]
    ring
  -- Helper: sum over u < a of f u * ε(m * a + u)
  have hblk_sum : ∀ (m : ℕ) (f : ℕ → ℚ),
      ∑ u ∈ Finset.range a, f u * (ε (m * a + u) : ℚ) =
        f 0 + ∑ j ∈ Finset.Ico 1 q,
          ∑ u ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j), f u * (ε (m * a + u) : ℚ) := by
    intro m f
    -- Partition range a into {0}, the disjoint bands [lo_j, hi_j], and zeros
    let B : Finset ℕ := {0} ∪ (Finset.Ico 1 q).biUnion (fun j => Finset.Icc (qBandLo K d q j) (qBandHi K d q j))
    have hB_sub : B ⊆ Finset.range a := by
      intro u hu
      simp only [B, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_Ico,
        Finset.mem_Icc] at hu
      rw [Finset.mem_range]
      rcases hu with rfl | ⟨j, ⟨hj1, hjq⟩, _, hhi⟩
      · exact ha_pos
      · exact lt_of_le_of_lt hhi (hband_bound j hj1 hjq)
    have hsub : ∑ u ∈ Finset.range a, f u * (ε (m * a + u) : ℚ) =
        ∑ u ∈ B, f u * (ε (m * a + u) : ℚ) := by
      refine (Finset.sum_subset hB_sub (fun u hu huB => ?_)).symm
      rw [Finset.mem_range] at hu
      simp only [B, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_Ico,
        Finset.mem_Icc, not_or, not_exists, not_and] at huB
      have h0 : ε (m * a + u) = 0 :=
        hqb.2.2.2 m u hu huB.1 (fun j hj1 hjq ⟨hlo, hhi⟩ => huB.2 j ⟨hj1, hjq⟩ hlo hhi)
      simp [h0]
    rw [hsub]
    have hdisj0 : Disjoint ({0} : Finset ℕ)
        ((Finset.Ico 1 q).biUnion (fun j => Finset.Icc (qBandLo K d q j) (qBandHi K d q j))) := by
      rw [Finset.disjoint_singleton_left]
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_Icc, not_exists, not_and]
      intro j ⟨hj1, hjq⟩ hlo _
      have := hband_lo_ge j hj1 hjq
      omega
    rw [Finset.sum_union hdisj0, Finset.sum_singleton]
    have heps0 : (ε (m * a + 0) : ℚ) = 1 := by
      rw [Nat.add_zero]
      exact_mod_cast hqb.2.1 m
    rw [heps0, mul_one]
    congr 1
    rw [Finset.sum_biUnion]
    intro j₁ hj₁ j₂ hj₂ hne
    simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [Finset.mem_Icc] at hu₁ hu₂
    exact hne (hband_unique u j₁ j₂ hj₁.1 hj₁.2 hj₂.1 hj₂.2 hu₁.1 hu₁.2 hu₂.1 hu₂.2)
  -- For any r ∈ qBandFreeOffsets K d q, there is a unique band j with lo_j < r ≤ hi_j
  have hfree_band : ∀ r : {r // r ∈ qBandFreeOffsets K d q},
      ∃ j, 1 ≤ j ∧ j < q ∧ qBandLo K d q j < r.val ∧ r.val ≤ qBandHi K d q j := by
    intro ⟨r, hr⟩
    simp only [qBandFreeOffsets, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_Ioc] at hr
    obtain ⟨j, ⟨hj1, hjq⟩, hlo, hhi⟩ := hr
    exact ⟨j, hj1, hjq, hlo, hhi⟩
  -- Helper: sum over j ∈ Ico 1 q of ∑_{u ∈ Ioc lo_j hi_j} g u equals ∑_{r : qBandFreeOffsets} g r
  have hfree_sum : ∀ g : ℕ → ℚ,
      ∑ j ∈ Finset.Ico 1 q, ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j), g u =
        ∑ r : {r // r ∈ qBandFreeOffsets K d q}, g r.val := by
    intro g
    rw [← Finset.sum_biUnion]
    · exact (Finset.sum_coe_sort (qBandFreeOffsets K d q) g).symm
    · intro j₁ hj₁ j₂ hj₂ hne
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      rw [Finset.mem_Ioc] at hu₁ hu₂
      exact hne (hband_unique u j₁ j₂ hj₁.1 hj₁.2 hj₂.1 hj₂.2 (le_of_lt hu₁.1) hu₁.2 (le_of_lt hu₂.1) hu₂.2)
  -- Reshape cflat into c : Fin P → Fin a → ℚ
  let c : Fin P → Fin a → ℚ := fun p r =>
    cflat ⟨p.val * a + r.val, by
      calc p.val * a + r.val < p.val * a + a := Nat.add_lt_add_left r.isLt _
        _ = (p.val + 1) * a := by ring
        _ ≤ P * a := Nat.mul_le_mul_right a p.isLt⟩
  have hrow : ∀ (blk : Fin Q) (t : Fin a),
      (1 : ℚ) = ∑ p : Fin P, ∑ r : Fin a,
        c p r * (ε ((blk.val * a + t.val) + (p.val * a + r.val)) : ℚ) := by
    intro blk t
    let i : Fin (Q * a) := ⟨blk.val * a + t.val, by
      calc blk.val * a + t.val < blk.val * a + a := Nat.add_lt_add_left t.isLt _
        _ = (blk.val + 1) * a := by ring
        _ ≤ Q * a := Nat.mul_le_mul_right a blk.isLt⟩
    have h := hcflat i
    rw [← (finProdFinEquiv (m := P) (n := a)).sum_comp, Fintype.sum_prod_type] at h
    rw [h]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun r _ => ?_))
    have hval : (finProdFinEquiv (p, r)).val = p.val * a + r.val := by
      simp [finProdFinEquiv, add_comm, mul_comm]
    have hfin : finProdFinEquiv (p, r) = ⟨p.val * a + r.val, by
      calc p.val * a + r.val < p.val * a + a := Nat.add_lt_add_left r.isLt _
        _ = (p.val + 1) * a := by ring
        _ ≤ P * a := Nat.mul_le_mul_right a p.isLt⟩ := Fin.ext hval
    rw [hfin]
  have hind0 := augmentedQBandHankel_rank_imp_indep K d q P Q 0 ε hND0
  have hind1 := augmentedQBandHankel_rank_imp_indep K d q P Q 1 ε hND1
  -- Step 1: For 0 ≤ t ≤ K, pure shift-0 gives c p (u - t) = c p (lo_j - t) for all lo_j < u ≤ hi_j
  have hshift0_eq : ∀ (t : ℕ) (_ht : t ≤ K) (p : Fin P) (j : ℕ) (hj1 : 1 ≤ j) (hjq : j < q)
      (u : ℕ) (_hlo : qBandLo K d q j < u) (_hhi : u ≤ qBandHi K d q j),
      c p ⟨u - t, by have := hband_bound j hj1 hjq; omega⟩ =
        c p ⟨qBandLo K d q j - t, by have := hband_bound j hj1 hjq; have := hband_lt j hj1 hjq; omega⟩ := by
    intro t ht
    -- Define the coefficient function lam p r for each free offset r
    let bandOf : {r // r ∈ qBandFreeOffsets K d q} → ℕ := fun r =>
      Nat.find (hfree_band r)
    have hbandOf_spec : ∀ r, 1 ≤ bandOf r ∧ bandOf r < q ∧
        qBandLo K d q (bandOf r) < r.val ∧ r.val ≤ qBandHi K d q (bandOf r) :=
      fun r => Nat.find_spec (hfree_band r)
    have hbandOf_eq : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjq : j < q)
        (r : {r // r ∈ qBandFreeOffsets K d q}),
        qBandLo K d q j < r.val → r.val ≤ qBandHi K d q j → bandOf r = j := by
      intro j hj1 hjq r hlo hhi
      obtain ⟨hb1, hbq, hblo, hbhi⟩ := hbandOf_spec r
      exact hband_unique r.val (bandOf r) j hb1 hbq hj1 hjq (le_of_lt hblo) hbhi (le_of_lt hlo) hhi
    let f : Fin P → ℕ → ℚ := fun p u =>
      if h : t ≤ u ∧ u - t < a then c p ⟨u - t, h.2⟩ else 0
    let γ : ℚ := (∑ p : Fin P,
      ((if h0 : t = 0 then c p ⟨0, ha_pos⟩ else c p ⟨a - t, by omega⟩) +
        ∑ j ∈ Finset.Ico 1 q, f p (qBandLo K d q j))) - 1
    let lam : Fin P → {r // r ∈ qBandFreeOffsets K d q} → ℚ := fun p r =>
      f p r.val - f p (qBandLo K d q (bandOf r))
    have hlin : ∀ blk : Fin Q,
        γ + ∑ p : Fin P, ∑ r : {r // r ∈ qBandFreeOffsets K d q},
          lam p r * (ε ((blk.val + p.val + 0) * a + r.val) : ℚ) = 0 := by
      intro blk
      have hq_eq := hrow blk ⟨t, by omega⟩
      have hinner : ∀ p : Fin P,
          ∑ r : Fin a, c p r * (ε ((blk.val * a + t) + (p.val * a + r.val)) : ℚ) =
            ((if h0 : t = 0 then c p ⟨0, ha_pos⟩ else c p ⟨a - t, by omega⟩) +
              ∑ j ∈ Finset.Ico 1 q, f p (qBandLo K d q j)) +
            ∑ r : {r // r ∈ qBandFreeOffsets K d q},
              lam p r * (ε ((blk.val + p.val) * a + r.val) : ℚ) := by
        intro p
        -- Split r : Fin a into t + r < a (shift 0) and t + r ≥ a (shift 1; only t + r = a can be nonzero!)
        have hsplit_r : ∑ r : Fin a, c p r * (ε ((blk.val * a + t) + (p.val * a + r.val)) : ℚ) =
            (∑ r ∈ Finset.univ.filter (fun r : Fin a => t + r.val < a),
              c p r * (ε ((blk.val + p.val) * a + (t + r.val)) : ℚ)) +
            (∑ r ∈ Finset.univ.filter (fun r : Fin a => ¬ (t + r.val < a)),
              c p r * (ε ((blk.val + p.val + 1) * a + (t + r.val - a)) : ℚ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin a => t + r.val < a)]
          congr 1
          · refine Finset.sum_congr rfl (fun r _ => ?_)
            congr 3; ring
          · refine Finset.sum_congr rfl (fun r hr => ?_)
            rw [Finset.mem_filter] at hr
            congr 3
            have hmul : (blk.val + p.val + 1) * a = blk.val * a + p.val * a + a := by ring
            omega
        rw [hsplit_r]
        -- Shift-1 part: since t ≤ K, t + r - a < t ≤ K = lo_1, so ONLY t + r = a is nonzero!
        have hs1 : ∑ r ∈ Finset.univ.filter (fun r : Fin a => ¬ (t + r.val < a)),
            c p r * (ε ((blk.val + p.val + 1) * a + (t + r.val - a)) : ℚ) =
            if h0 : t = 0 then 0 else c p ⟨a - t, by omega⟩ := by
          by_cases h0 : t = 0
          · simp only [h0, ↓reduceDIte]
            refine Finset.sum_eq_zero (fun r hr => ?_)
            rw [Finset.mem_filter] at hr
            omega
          · simp only [h0, ↓reduceDIte]
            rw [Finset.sum_eq_single (⟨a - t, by omega⟩ : Fin a)]
            · have hsub0 : t + (a - t) - a = 0 := by omega
              rw [hsub0, Nat.add_zero]
              have he1 : (ε ((blk.val + p.val + 1) * a) : ℚ) = 1 := by
                exact_mod_cast hqb.2.1 (blk.val + p.val + 1)
              rw [he1, mul_one]
            · intro r hr hne
              rw [Finset.mem_filter] at hr
              have hr_ne : t + r.val - a ≠ 0 := by
                intro hz; exact hne (Fin.ext (by dsimp only; omega))
              have hzero : ε ((blk.val + p.val + 1) * a + (t + r.val - a)) = 0 := by
                refine hqb.2.2.2 _ _ (by omega) hr_ne (fun j hj1 hjq ⟨hlo, _⟩ => ?_)
                have := hband_lo_ge j hj1 hjq
                omega
              simp [hzero]
            · intro hnot
              exfalso
              apply hnot
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
        -- Shift-0 part: reindex u = t + r ∈ range a, using f p u
        have hs0 : ∑ r ∈ Finset.univ.filter (fun r : Fin a => t + r.val < a),
            c p r * (ε ((blk.val + p.val) * a + (t + r.val)) : ℚ) =
            ∑ u ∈ Finset.range a, f p u * (ε ((blk.val + p.val) * a + u) : ℚ) := by
          have hsub_u : ∑ u ∈ Finset.range a, f p u * (ε ((blk.val + p.val) * a + u) : ℚ) =
              ∑ u ∈ (Finset.range a).filter (fun u => t ≤ u),
                f p u * (ε ((blk.val + p.val) * a + u) : ℚ) := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) (fun u hu hnu => ?_)).symm
            simp only [Finset.mem_filter, hu, true_and] at hnu
            simp [f, hnu]
          rw [hsub_u]
          refine Finset.sum_bij (fun r _ => t + r.val) ?_ ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter] at hr
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨hr.2, Nat.le_add_right t r.val⟩
          · intro r₁ _ r₂ _ heq
            exact Fin.ext (by omega)
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_range] at hu
            refine ⟨⟨u - t, by omega⟩, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · intro r hr
            rw [Finset.mem_filter] at hr
            have hcond : t ≤ t + r.val ∧ t + r.val - t < a := ⟨Nat.le_add_right _ _, by omega⟩
            dsimp only [f]
            split_ifs
            simp only [Nat.add_sub_cancel_left, Fin.eta]
        rw [hs0, hs1, hblk_sum (blk.val + p.val) (f p)]
        have hf0 : f p 0 + (if h0 : t = 0 then 0 else c p ⟨a - t, by omega⟩) =
            if h0 : t = 0 then c p ⟨0, ha_pos⟩ else c p ⟨a - t, by omega⟩ := by
          by_cases h0 : t = 0
          · subst h0
            simp only [↓reduceDIte, add_zero, f, le_refl, Nat.sub_zero, ha_pos, and_self]
          · simp only [h0, ↓reduceDIte, f]
            split_ifs with hnt
            · omega
            · ring
        have hbands : ∑ j ∈ Finset.Ico 1 q,
            ∑ u ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j),
              f p u * (ε ((blk.val + p.val) * a + u) : ℚ) =
            (∑ j ∈ Finset.Ico 1 q, f p (qBandLo K d q j)) +
            ∑ r : {r // r ∈ qBandFreeOffsets K d q},
              lam p r * (ε ((blk.val + p.val) * a + r.val) : ℚ) := by
          have hrew : ∑ j ∈ Finset.Ico 1 q,
              ∑ u ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j),
                f p u * (ε ((blk.val + p.val) * a + u) : ℚ) =
              ∑ j ∈ Finset.Ico 1 q, (f p (qBandLo K d q j) +
                ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
                  (f p u - f p (qBandLo K d q j)) * (ε ((blk.val + p.val) * a + u) : ℚ)) := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [Finset.mem_Ico] at hj
            exact hband_elim (blk.val + p.val) j hj.1 hj.2 (f p)
          rw [hrew, Finset.sum_add_distrib]
          congr 1
          have hrew2 : ∑ r : {r // r ∈ qBandFreeOffsets K d q},
              lam p r * (ε ((blk.val + p.val) * a + r.val) : ℚ) =
              ∑ r : {r // r ∈ qBandFreeOffsets K d q},
                (if h : r.val ∈ qBandFreeOffsets K d q then
                  lam p ⟨r.val, h⟩ * (ε ((blk.val + p.val) * a + r.val) : ℚ)
                else 0) :=
            Finset.sum_congr rfl (fun r _ => by simp [r.property])
          rw [hrew2, ← hfree_sum (fun u =>
            if h : u ∈ qBandFreeOffsets K d q then
              lam p ⟨u, h⟩ * (ε ((blk.val + p.val) * a + u) : ℚ)
            else 0)]
          refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun u hu => ?_))
          rw [Finset.mem_Ico] at hj
          rw [Finset.mem_Ioc] at hu
          have hmem : u ∈ qBandFreeOffsets K d q := by
            simp only [qBandFreeOffsets, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_Ioc]
            exact ⟨j, hj, hu.1, hu.2⟩
          simp only [hmem, ↓reduceDIte, lam]
          rw [hbandOf_eq j hj.1 hj.2 ⟨u, hmem⟩ hu.1 hu.2]
        rw [hbands]
        linarith
      simp_rw [hinner] at hq_eq
      rw [Finset.sum_add_distrib] at hq_eq
      simp only [Nat.add_zero]
      dsimp only [γ]
      linarith
    obtain ⟨_, hlam0⟩ := hind0 γ lam hlin
    intro p j hj1 hjq u hlo hhi
    have hmem : u ∈ qBandFreeOffsets K d q := by
      simp only [qBandFreeOffsets, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_Ioc]
      exact ⟨j, ⟨hj1, hjq⟩, hlo, hhi⟩
    have h0 := hlam0 p ⟨u, hmem⟩
    dsimp only [lam] at h0
    rw [hbandOf_eq j hj1 hjq ⟨u, hmem⟩ hlo hhi] at h0
    have hlo_ge : t ≤ qBandLo K d q j := le_trans ht (hband_lo_ge j hj1 hjq)
    have h1 : t ≤ u ∧ u - t < a := ⟨by omega, by have := hband_bound j hj1 hjq; omega⟩
    have h2 : t ≤ qBandLo K d q j ∧ qBandLo K d q j - t < a :=
      ⟨hlo_ge, by have := hband_bound j hj1 hjq; have := hband_lt j hj1 hjq; omega⟩
    dsimp only [f] at h0
    split_ifs at h0
    linarith
  -- Step 2: For a - K < t < a, pure shift-1 gives c p (2*a - K - t) = c p (2*a - K - 1 - t)
  have hshift1_eq : ∀ (t : ℕ) (ht_lo : a - K < t) (ht_hi : t < a) (p : Fin P),
      c p ⟨2 * a - K - t, by omega⟩ = c p ⟨2 * a - K - 1 - t, by omega⟩ := by
    intro t ht_lo ht_hi
    let bandOf : {r // r ∈ qBandFreeOffsets K d q} → ℕ := fun r =>
      Nat.find (hfree_band r)
    have hbandOf_spec : ∀ r, 1 ≤ bandOf r ∧ bandOf r < q ∧
        qBandLo K d q (bandOf r) < r.val ∧ r.val ≤ qBandHi K d q (bandOf r) :=
      fun r => Nat.find_spec (hfree_band r)
    have hbandOf_eq : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjq : j < q)
        (r : {r // r ∈ qBandFreeOffsets K d q}),
        qBandLo K d q j < r.val → r.val ≤ qBandHi K d q j → bandOf r = j := by
      intro j hj1 hjq r hlo hhi
      obtain ⟨hb1, hbq, hblo, hbhi⟩ := hbandOf_spec r
      exact hband_unique r.val (bandOf r) j hb1 hbq hj1 hjq (le_of_lt hblo) hbhi (le_of_lt hlo) hhi
    let f : Fin P → ℕ → ℚ := fun p u =>
      if h : a + u - t < a then c p ⟨a + u - t, h⟩ else 0
    let γ : ℚ := (∑ p : Fin P,
      (f p 0 + ∑ j ∈ Finset.Ico 1 q, f p (qBandLo K d q j))) - 1
    let lam : Fin P → {r // r ∈ qBandFreeOffsets K d q} → ℚ := fun p r =>
      f p r.val - f p (qBandLo K d q (bandOf r))
    have hlin : ∀ blk : Fin Q,
        γ + ∑ p : Fin P, ∑ r : {r // r ∈ qBandFreeOffsets K d q},
          lam p r * (ε ((blk.val + p.val + 1) * a + r.val) : ℚ) = 0 := by
      intro blk
      have hq_eq := hrow blk ⟨t, ht_hi⟩
      have hinner : ∀ p : Fin P,
          ∑ r : Fin a, c p r * (ε ((blk.val * a + t) + (p.val * a + r.val)) : ℚ) =
            (f p 0 + ∑ j ∈ Finset.Ico 1 q, f p (qBandLo K d q j)) +
            ∑ r : {r // r ∈ qBandFreeOffsets K d q},
              lam p r * (ε ((blk.val + p.val + 1) * a + r.val) : ℚ) := by
        intro p
        have hsplit_r : ∑ r : Fin a, c p r * (ε ((blk.val * a + t) + (p.val * a + r.val)) : ℚ) =
            (∑ r ∈ Finset.univ.filter (fun r : Fin a => t + r.val < a),
              c p r * (ε ((blk.val + p.val) * a + (t + r.val)) : ℚ)) +
            (∑ r ∈ Finset.univ.filter (fun r : Fin a => ¬ (t + r.val < a)),
              c p r * (ε ((blk.val + p.val + 1) * a + (t + r.val - a)) : ℚ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin a => t + r.val < a)]
          congr 1
          · refine Finset.sum_congr rfl (fun r _ => ?_); congr 3; ring
          · refine Finset.sum_congr rfl (fun r hr => ?_)
            rw [Finset.mem_filter] at hr
            congr 3
            have hmul : (blk.val + p.val + 1) * a = blk.val * a + p.val * a + a := by ring
            omega
        rw [hsplit_r]
        -- Shift-0 part is 0 because t > a - K = hi_{q-1}
        have hs0 : ∑ r ∈ Finset.univ.filter (fun r : Fin a => t + r.val < a),
            c p r * (ε ((blk.val + p.val) * a + (t + r.val)) : ℚ) = 0 := by
          refine Finset.sum_eq_zero (fun r hr => ?_)
          rw [Finset.mem_filter] at hr
          have h0 : ε ((blk.val + p.val) * a + (t + r.val)) = 0 := by
            refine hqb.2.2.2 _ _ hr.2 (by omega) (fun j hj1 hjq ⟨_, hhi⟩ => ?_)
            have hle : qBandHi K d q j ≤ qBandHi K d q (q - 1) := by
              by_cases heq : j = q - 1
              · rw [heq]
              · have := hband_mono j (q - 1) hj1 (by omega) (by omega)
                have := hband_lt (q - 1) (by omega) (by omega)
                omega
            omega
          simp [h0]
        -- Shift-1 part reindexes to u = t + r - a ∈ range a
        have hs1 : ∑ r ∈ Finset.univ.filter (fun r : Fin a => ¬ (t + r.val < a)),
            c p r * (ε ((blk.val + p.val + 1) * a + (t + r.val - a)) : ℚ) =
            ∑ u ∈ Finset.range a, f p u * (ε ((blk.val + p.val + 1) * a + u) : ℚ) := by
          have hsub_u : ∑ u ∈ Finset.range a, f p u * (ε ((blk.val + p.val + 1) * a + u) : ℚ) =
              ∑ u ∈ (Finset.range a).filter (fun u => u < t),
                f p u * (ε ((blk.val + p.val + 1) * a + u) : ℚ) := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) (fun u hu hnu => ?_)).symm
            simp only [Finset.mem_filter, hu, true_and] at hnu
            have hnot : ¬ (a + u - t < a) := by omega
            simp [f, hnot]
          rw [hsub_u]
          refine Finset.sum_bij (fun r _ => t + r.val - a) ?_ ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter] at hr
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          · intro r₁ hr₁ r₂ hr₂ heq
            rw [Finset.mem_filter] at hr₁ hr₂
            exact Fin.ext (by omega)
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_range] at hu
            refine ⟨⟨a + u - t, by omega⟩, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · intro r hr
            rw [Finset.mem_filter] at hr
            have hlt : a + (t + r.val - a) - t < a := by omega
            simp only [f, hlt, dite_true]
            congr 2
            apply Fin.ext
            dsimp only
            omega
        rw [hs0, zero_add, hs1, hblk_sum (blk.val + p.val + 1) (f p)]
        have hbands : ∑ j ∈ Finset.Ico 1 q,
            ∑ u ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j),
              f p u * (ε ((blk.val + p.val + 1) * a + u) : ℚ) =
            (∑ j ∈ Finset.Ico 1 q, f p (qBandLo K d q j)) +
            ∑ r : {r // r ∈ qBandFreeOffsets K d q},
              lam p r * (ε ((blk.val + p.val + 1) * a + r.val) : ℚ) := by
          have hrew : ∑ j ∈ Finset.Ico 1 q,
              ∑ u ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j),
                f p u * (ε ((blk.val + p.val + 1) * a + u) : ℚ) =
              ∑ j ∈ Finset.Ico 1 q, (f p (qBandLo K d q j) +
                ∑ u ∈ Finset.Ioc (qBandLo K d q j) (qBandHi K d q j),
                  (f p u - f p (qBandLo K d q j)) * (ε ((blk.val + p.val + 1) * a + u) : ℚ)) := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [Finset.mem_Ico] at hj
            exact hband_elim (blk.val + p.val + 1) j hj.1 hj.2 (f p)
          rw [hrew, Finset.sum_add_distrib]
          congr 1
          have hrew2 : ∑ r : {r // r ∈ qBandFreeOffsets K d q},
              lam p r * (ε ((blk.val + p.val + 1) * a + r.val) : ℚ) =
              ∑ r : {r // r ∈ qBandFreeOffsets K d q},
                (if h : r.val ∈ qBandFreeOffsets K d q then
                  lam p ⟨r.val, h⟩ * (ε ((blk.val + p.val + 1) * a + r.val) : ℚ)
                else 0) :=
            Finset.sum_congr rfl (fun r _ => by simp [r.property])
          rw [hrew2, ← hfree_sum (fun u =>
            if h : u ∈ qBandFreeOffsets K d q then
              lam p ⟨u, h⟩ * (ε ((blk.val + p.val + 1) * a + u) : ℚ)
            else 0)]
          refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun u hu => ?_))
          rw [Finset.mem_Ico] at hj
          rw [Finset.mem_Ioc] at hu
          have hmem : u ∈ qBandFreeOffsets K d q := by
            simp only [qBandFreeOffsets, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_Ioc]
            exact ⟨j, hj, hu.1, hu.2⟩
          simp only [hmem, ↓reduceDIte, lam]
          rw [hbandOf_eq j hj.1 hj.2 ⟨u, hmem⟩ hu.1 hu.2]
        rw [hbands]
        ring
      simp_rw [hinner] at hq_eq
      rw [Finset.sum_add_distrib] at hq_eq
      dsimp only [γ]
      linarith
    obtain ⟨_, hlam0⟩ := hind1 γ lam hlin
    intro p
    have hmem : a - K ∈ qBandFreeOffsets K d q := by
      simp only [qBandFreeOffsets, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_Ioc]
      refine ⟨q - 1, ⟨by omega, by omega⟩, by omega, by omega⟩
    have h0 := hlam0 p ⟨a - K, hmem⟩
    dsimp only [lam] at h0
    rw [hbandOf_eq (q - 1) (by omega) (by omega) ⟨a - K, hmem⟩ (by dsimp only; omega) (by dsimp only; omega)] at h0
    have h1 : a + (a - K) - t < a := by omega
    have h2 : a + qBandLo K d q (q - 1) - t < a := by omega
    simp only [f, h1, h2, dite_true] at h0
    have heq1 : a + (a - K) - t = 2 * a - K - t := by omega
    have heq2 : a + qBandLo K d q (q - 1) - t = 2 * a - K - 1 - t := by omega
    simp only [heq1, heq2] at h0
    linarith
  -- Step 3: c p r = c p 0 for ALL r : Fin a
  let α : Fin P → ℚ := fun p => c p ⟨0, ha_pos⟩
  have hc_const : ∀ (p : Fin P) (r : Fin a), c p r = α p := by
    intro p ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < a := by omega
      have hprev : c p ⟨k, hk_lt⟩ = α p := ih hk_lt
      rw [← hprev]
      by_cases hhi_case : k < a - K
      · -- Find minimal j ∈ [1, q - 1] with k ≤ lo_j
        have hex_j : ∃ j, 1 ≤ j ∧ j < q ∧ k ≤ qBandLo K d q j :=
          ⟨q - 1, by omega, by omega, by omega⟩
        let j₀ := Nat.find hex_j
        have hj₀_spec := Nat.find_spec hex_j
        obtain ⟨hj₀1, hj₀q, hk_le⟩ := hj₀_spec
        change 1 ≤ j₀ at hj₀1
        change j₀ < q at hj₀q
        change k ≤ qBandLo K d q j₀ at hk_le
        -- Show lo_{j₀} - k ≤ K
        have hdiff_le : qBandLo K d q j₀ - k ≤ K := by
          by_cases hj1 : j₀ = 1
          · rw [hj1, hlo1]; omega
          · have hmin := Nat.find_min hex_j (show j₀ - 1 < j₀ by omega)
            push Not at hmin
            have hgt : qBandLo K d q (j₀ - 1) < k := hmin (by omega) (by omega)
            have hstep_lo : qBandLo K d q j₀ - qBandLo K d q (j₀ - 1) ≤ K + 1 := by
              simp only [qBandLo]
              have hmul : (j₀ - 1) * K + K = j₀ * K := by
                have : j₀ - 1 + 1 = j₀ := by omega
                calc (j₀ - 1) * K + K = (j₀ - 1 + 1) * K := by ring
                  _ = j₀ * K := by rw [this]
              omega
            omega
        have h := hshift0_eq (qBandLo K d q j₀ - k) hdiff_le p j₀ hj₀1 hj₀q
          (qBandLo K d q j₀ + 1) (by omega) (by have := hband_lt j₀ hj₀1 hj₀q; omega)
        have h1 : qBandLo K d q j₀ + 1 - (qBandLo K d q j₀ - k) = k + 1 := by omega
        have h2 : qBandLo K d q j₀ - (qBandLo K d q j₀ - k) = k := by omega
        simpa only [h1, h2] using h
      · -- a - K ≤ k < a - 1: use hshift1_eq with t = 2 * a - K - 1 - k
        have h := hshift1_eq (2 * a - K - 1 - k) (by omega) (by omega) p
        have h1 : 2 * a - K - (2 * a - K - 1 - k) = k + 1 := by omega
        have h2 : 2 * a - K - 1 - (2 * a - K - 1 - k) = k := by omega
        simpa only [h1, h2] using h
  -- Step 4: Evaluate at t = 0 to get q * ∑ p, α p = 1
  have hblk_total : ∀ m : ℕ, ∑ u ∈ Finset.range a, (ε (m * a + u) : ℚ) = (q : ℚ) := by
    intro m
    have h := hblk_sum m (fun _ => 1)
    simp only [one_mul] at h
    rw [h]
    have hbands : ∑ j ∈ Finset.Ico 1 q,
        ∑ u ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j), (ε (m * a + u) : ℚ) =
        ((q - 1 : ℕ) : ℚ) := by
      have h1 : ∀ j ∈ Finset.Ico 1 q,
          ∑ u ∈ Finset.Icc (qBandLo K d q j) (qBandHi K d q j), (ε (m * a + u) : ℚ) = 1 := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        exact_mod_cast hqb.2.2.1 m j hj.1 hj.2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [hbands]
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast
    ring
  have hQ_pos : 0 < Q := by
    by_contra hQ0
    have hQeq : Q = 0 := by omega
    have h0 := hind0 1 (fun _ _ => 0) (fun blk => absurd blk.isLt (by omega))
    norm_num at h0
  have hsum_α : (q : ℚ) * ∑ p : Fin P, α p = 1 := by
    have h0 := hrow ⟨0, hQ_pos⟩ ⟨0, ha_pos⟩
    have hinner : ∀ p : Fin P,
        ∑ r : Fin a, c p r * (ε ((0 * a + 0) + (p.val * a + r.val)) : ℚ) =
          α p * (q : ℚ) := by
      intro p
      have hrew : ∀ r : Fin a, c p r * (ε ((0 * a + 0) + (p.val * a + r.val)) : ℚ) =
          α p * (ε (p.val * a + r.val) : ℚ) := by
        intro r
        rw [hc_const p r]
        congr 3; omega
      simp_rw [hrew]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun u => (ε (p.val * a + u) : ℚ)) a,
        hblk_total p.val]
    simp_rw [hinner] at h0
    rw [← Finset.sum_mul] at h0
    linarith
  -- Step 5: Evaluate at t = K + 1 to get S(blk + 1) = S(blk), where S(m) = ∑ p, α p * (2 - ε((m + p) * a + K + 1))
  have hprefix : ∀ m : ℕ,
      ∑ u ∈ Finset.range (K + 1), (ε (m * a + u) : ℚ) =
        2 - (ε (m * a + (K + 1)) : ℚ) := by
    intro m
    have hsum1 : (ε (m * a + K) : ℚ) + (ε (m * a + (K + 1)) : ℚ) = 1 := by
      have h := hqb.2.2.1 m 1 le_rfl (by omega)
      rw [hlo1, hhi1] at h
      have hIcc : Finset.Icc K (K + 1) = {K, K + 1} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hIcc, Finset.sum_pair (by omega : K ≠ K + 1)] at h
      exact_mod_cast h
    have hsplit : ∑ u ∈ Finset.range (K + 1), (ε (m * a + u) : ℚ) =
        (ε (m * a + 0) : ℚ) + (ε (m * a + K) : ℚ) := by
      have hsub : {0, K} ⊆ Finset.range (K + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        omega
      rw [← Finset.sum_pair (f := fun u => (ε (m * a + u) : ℚ)) (by omega : 0 ≠ K)]
      refine (Finset.sum_subset hsub (fun u hu hnu => ?_)).symm
      rw [Finset.mem_range] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnu
      have h0 : ε (m * a + u) = 0 := by
        refine hqb.2.2.2 m u (by omega) hnu.1 (fun j hj1 hjq ⟨hlo, _⟩ => ?_)
        have := hband_lo_ge j hj1 hjq
        omega
      simp [h0]
    rw [hsplit]
    have he0 : (ε (m * a + 0) : ℚ) = 1 := by rw [Nat.add_zero]; exact_mod_cast hqb.2.1 m
    linarith
  let S : ℕ → ℚ := fun m => ∑ p : Fin P, α p * (2 - (ε ((m + p.val) * a + (K + 1)) : ℚ))
  have hS_step : ∀ blk : Fin Q, S (blk.val + 1) = S blk.val := by
    intro blk
    have hq_eq := hrow blk ⟨K + 1, by omega⟩
    have hinner : ∀ p : Fin P,
        ∑ r : Fin a, c p r * (ε ((blk.val * a + (K + 1)) + (p.val * a + r.val)) : ℚ) =
          α p * ((q : ℚ) + (2 - (ε ((blk.val + 1 + p.val) * a + (K + 1)) : ℚ)) -
            (2 - (ε ((blk.val + p.val) * a + (K + 1)) : ℚ))) := by
      intro p
      have hrew : ∀ r : Fin a,
          c p r * (ε ((blk.val * a + (K + 1)) + (p.val * a + r.val)) : ℚ) =
            α p * (ε ((blk.val * a + (K + 1)) + (p.val * a + r.val)) : ℚ) :=
        fun r => by rw [hc_const p r]
      simp_rw [hrew, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin a => K + 1 + r.val < a)]
      -- First sum: u = K + 1 + r ranges over Ico (K + 1) a
      have hs0 : ∑ r ∈ Finset.univ.filter (fun r : Fin a => K + 1 + r.val < a),
          (ε ((blk.val * a + (K + 1)) + (p.val * a + r.val)) : ℚ) =
          (q : ℚ) - (2 - (ε ((blk.val + p.val) * a + (K + 1)) : ℚ)) := by
        have hbij : ∑ r ∈ Finset.univ.filter (fun r : Fin a => K + 1 + r.val < a),
            (ε ((blk.val * a + (K + 1)) + (p.val * a + r.val)) : ℚ) =
            ∑ u ∈ Finset.Ico (K + 1) a, (ε ((blk.val + p.val) * a + u) : ℚ) := by
          refine Finset.sum_bij (fun r _ => K + 1 + r.val) ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_filter] at hr; rw [Finset.mem_Ico]; omega
          · intro r₁ _ r₂ _ heq; exact Fin.ext (by omega)
          · intro u hu; rw [Finset.mem_Ico] at hu
            refine ⟨⟨u - (K + 1), by omega⟩, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro r _; congr 2; ring
        rw [hbij]
        have htot := hblk_total (blk.val + p.val)
        have hpre := hprefix (blk.val + p.val)
        have hsplit := Finset.sum_range_add_sum_Ico (fun u => (ε ((blk.val + p.val) * a + u) : ℚ))
          (show K + 1 ≤ a by omega)
        linarith
      -- Second sum: u = K + 1 + r - a ranges over range (K + 1)
      have hs1 : ∑ r ∈ Finset.univ.filter (fun r : Fin a => ¬ (K + 1 + r.val < a)),
          (ε ((blk.val * a + (K + 1)) + (p.val * a + r.val)) : ℚ) =
          2 - (ε ((blk.val + 1 + p.val) * a + (K + 1)) : ℚ) := by
        have hbij : ∑ r ∈ Finset.univ.filter (fun r : Fin a => ¬ (K + 1 + r.val < a)),
            (ε ((blk.val * a + (K + 1)) + (p.val * a + r.val)) : ℚ) =
            ∑ u ∈ Finset.range (K + 1), (ε ((blk.val + 1 + p.val) * a + u) : ℚ) := by
          refine Finset.sum_bij (fun r _ => K + 1 + r.val - a) ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_filter] at hr; rw [Finset.mem_range]; omega
          · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_filter] at hr₁ hr₂; exact Fin.ext (by omega)
          · intro u hu; rw [Finset.mem_range] at hu
            refine ⟨⟨a + u - (K + 1), by omega⟩, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro r hr; rw [Finset.mem_filter] at hr; congr 2
            have hmul : (blk.val + 1 + p.val) * a = blk.val * a + p.val * a + a := by ring
            omega
        rw [hbij, hprefix (blk.val + 1 + p.val)]
      rw [hs0, hs1]
      ring
    simp_rw [hinner] at hq_eq
    have hexp : ∑ p : Fin P, α p * ((q : ℚ) + (2 - (ε ((blk.val + 1 + p.val) * a + (K + 1)) : ℚ)) -
        (2 - (ε ((blk.val + p.val) * a + (K + 1)) : ℚ))) =
        (q : ℚ) * (∑ p : Fin P, α p) + S (blk.val + 1) - S blk.val := by
      dsimp only [S]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    rw [hexp, hsum_α] at hq_eq
    linarith
  have hS_const : ∀ blk : Fin Q, S blk.val = S 0 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih => rw [hS_step ⟨k, by omega⟩, ih (by omega)]
  -- Step 6: Apply (ND) at shift 0 to the free offset K + 1 ∈ qBandFreeOffsets K d q
  have hK1_mem : K + 1 ∈ qBandFreeOffsets K d q := by
    simp only [qBandFreeOffsets, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_Ioc]
    exact ⟨1, ⟨le_rfl, by omega⟩, by omega, by omega⟩
  let rK1 : {r // r ∈ qBandFreeOffsets K d q} := ⟨K + 1, hK1_mem⟩
  let lam_final : Fin P → {r // r ∈ qBandFreeOffsets K d q} → ℚ := fun p r =>
    if r = rK1 then -α p else 0
  have hlin_final : ∀ blk : Fin Q,
      (2 * (∑ p : Fin P, α p) - S 0) +
      ∑ p : Fin P, ∑ r : {r // r ∈ qBandFreeOffsets K d q},
        lam_final p r * (ε ((blk.val + p.val + 0) * a + r.val) : ℚ) = 0 := by
    intro blk
    have hinner : ∀ p : Fin P,
        ∑ r : {r // r ∈ qBandFreeOffsets K d q},
          lam_final p r * (ε ((blk.val + p.val + 0) * a + r.val) : ℚ) =
          -α p * (ε ((blk.val + p.val) * a + (K + 1)) : ℚ) := by
      intro p
      rw [Finset.sum_eq_single rK1]
      · simp [lam_final, rK1]
      · intro r _ hne; simp [lam_final, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hSc := hS_const blk
    dsimp only [S] at hSc
    have hrew : ∑ p : Fin P, α p * (2 - (ε ((blk.val + p.val) * a + (K + 1)) : ℚ)) =
        2 * (∑ p : Fin P, α p) +
        ∑ p : Fin P, -α p * (ε ((blk.val + p.val) * a + (K + 1)) : ℚ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    linarith
  obtain ⟨_, hlam_final0⟩ := hind0 _ lam_final hlin_final
  have hα0 : ∀ p : Fin P, α p = 0 := by
    intro p
    have h := hlam_final0 p rK1
    simp only [lam_final, ↓reduceIte, neg_eq_zero] at h
    exact h
  have hsum0 : ∑ p : Fin P, α p = 0 := Finset.sum_eq_zero (fun p _ => hα0 p)
  rw [hsum0, mul_zero] at hsum_α
  norm_num at hsum_α

/-! ## Priority 2 (Blueprint B): 4-Cut Exact Cut-Set Lemma (Theorem 4.3b) -/

/-- Membership in the `q`-band support `S = {0} ∪ ⋃_{1 ≤ j < q} [lo_j, hi_j]`. -/
def inQBandSupport (K d q r : ℕ) : Prop :=
  r = 0 ∨ ∃ j, 1 ≤ j ∧ j < q ∧ qBandLo K d q j ≤ r ∧ r ≤ qBandHi K d q j

/-- Edge `(r, r + 1)` (`r < a - 1`) is covered by a pure shift-0 (`α ≤ K`) or pure shift-1
(`a - K < α < a`) offset `α` avoiding `F_β = {α | (α + β) % a ∈ S}`. -/
def qBandPureEdgeCovered (K d q β r : ℕ) : Prop :=
  let a := q * K + d
  (∃ α j u, α ≤ K ∧ ¬ inQBandSupport K d q ((α + β) % a) ∧
    1 ≤ j ∧ j < q ∧ qBandLo K d q j ≤ u ∧ u < qBandHi K d q j ∧ u = r + α) ∨
  (∃ α j u, a - K < α ∧ α < a ∧ ¬ inQBandSupport K d q ((α + β) % a) ∧
    1 ≤ j ∧ j < q ∧ qBandLo K d q j ≤ u ∧ u < qBandHi K d q j ∧ a + u = r + α)

/-- **Theorem 4.3b (`q_band_four_cut_exact_cut_set`):**
For any `q ≥ 2`, `1 ≤ d < q`, `D = min d (q - d) ≥ 2`, `K ≥ 2 * D + 2`, `a = q * K + d`,
at window `β = D`, an edge `(r, r + 1)` (`r < a - 1`) is NOT covered by pure shift-0 or pure
shift-1 offsets avoiding `F_D` if and only if `r` lies in the exact 4-cut set
`E_D = {D - 1, D, qBandLo K d q 1 + D, qBandLo K d q (q - 1) + D}`. -/
theorem q_band_four_cut_exact_cut_set (K d q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hD : 2 ≤ min d (q - d))
    (hK : 2 * min d (q - d) + 2 ≤ K)
    (r : ℕ) (hr : r < q * K + d - 1) :
    ¬ qBandPureEdgeCovered K d q (min d (q - d)) r ↔
      r ∈ ({min d (q - d) - 1, min d (q - d),
            qBandLo K d q 1 + min d (q - d),
            qBandLo K d q (q - 1) + min d (q - d)} : Finset ℕ) := by
  set D := min d (q - d) with hD_def
  set a := q * K + d with ha_def
  have hK_lo : D + 1 ≤ K := by omega
  have hq_ge4 : 4 ≤ q := by omega
  have h2K_le : 2 * K ≤ q * K := Nat.mul_le_mul_right K hq
  have h4K_le : 4 * K ≤ q * K := Nat.mul_le_mul_right K hq_ge4
  obtain ⟨hband_lt, hband_disj, ⟨hlo1, hhi1⟩, ⟨hloq1, hhiq1⟩, hband_bound⟩ :=
    qBand_props K d q hq hd_lo hd_hi hK_lo
  have hqK_sub : (q - 1) * K + K = q * K := by
    have : q - 1 + 1 = q := by omega
    calc (q - 1) * K + K = (q - 1 + 1) * K := by ring
      _ = q * K := by rw [this]
  have hloq1_eq : qBandLo K d q (q - 1) = a - K - 1 := by omega
  have hhiq1_eq : qBandHi K d q (q - 1) = a - K := by omega
  have hband_mono : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ < q →
      qBandHi K d q j₁ < qBandLo K d q j₂ := by
    intro j₁ j₂ hj₁ hlt hj₂
    induction j₂ with
    | zero => omega
    | succ k ih =>
      by_cases heq : j₁ = k
      · subst heq; exact hband_disj j₁ hj₁ hj₂
      · have h1 := ih (by omega) (by omega)
        have h2 := hband_lt k (by omega) (by omega)
        have h3 := hband_disj k (by omega) hj₂
        omega
  have hband_lo_ge : ∀ j, 1 ≤ j → j < q → K ≤ qBandLo K d q j := by
    intro j hj1 hjq
    by_cases heq : j = 1
    · rw [heq, hlo1]
    · have := hband_mono 1 j le_rfl (by omega) hjq; omega
  have hlo2_ge : 2 * K ≤ qBandLo K d q 2 := by
    simp only [qBandLo]; omega
  -- Helper: x ∈ (0, K) is not in S
  have hnotS_low : ∀ x, 0 < x → x < K → ¬ inQBandSupport K d q x := by
    intro x hx0 hxK hS
    rcases hS with rfl | ⟨j, hj1, hjq, hlo, _⟩
    · omega
    · have := hband_lo_ge j hj1 hjq; omega
  -- Helper: x ∈ (K + 1, 2 * K) is not in S
  have hnotS_mid : ∀ x, K + 1 < x → x < 2 * K → ¬ inQBandSupport K d q x := by
    intro x hx1 hx2 hS
    rcases hS with rfl | ⟨j, hj1, hjq, hlo, hhi⟩
    · omega
    · by_cases heq : j = 1
      · rw [heq, hhi1] at hhi; omega
      · have h2le : qBandLo K d q 2 ≤ qBandLo K d q j := by
          by_cases h2 : j = 2
          · rw [h2]
          · have := hband_mono 2 j (by omega) (by omega) hjq
            have := hband_lt 2 (by omega) (by omega)
            omega
        omega
  -- Helper: x ∈ (a - K, a) is not in S
  have hnotS_high : ∀ x, a - K < x → x < a → ¬ inQBandSupport K d q x := by
    intro x hx1 hx2 hS
    rcases hS with rfl | ⟨j, hj1, hjq, _, hhi⟩
    · omega
    · have hle : qBandHi K d q j ≤ qBandHi K d q (q - 1) := by
        by_cases heq : j = q - 1
        · rw [heq]
        · have := hband_mono j (q - 1) hj1 (by omega) (by omega)
          have := hband_lt (q - 1) (by omega) (by omega)
          omega
      omega
  -- Helper: x ∈ {0, K, K + 1} IS in S
  have hS_0 : inQBandSupport K d q 0 := Or.inl rfl
  have hS_K : inQBandSupport K d q K :=
    Or.inr ⟨1, le_rfl, by omega, by omega, by omega⟩
  have hS_K1 : inQBandSupport K d q (K + 1) :=
    Or.inr ⟨1, le_rfl, by omega, by omega, by omega⟩
  constructor
  · -- Forward: ¬ covered → r ∈ E_D (contrapositive: r ∉ E_D → covered)
    intro hnotcov
    by_contra hnotmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotmem
    obtain ⟨hne1, hne2, hne3, hne4⟩ := hnotmem
    apply hnotcov
    -- Case 1: r < K
    by_cases hrK : r < K
    · left
      refine ⟨K - r, 1, K, by omega, ?_, le_rfl, by omega, by omega, by omega, by omega⟩
      have hmod : (K - r + D) % a = K - r + D := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      by_cases hlt : K - r + D < K
      · exact hnotS_low _ (by omega) hlt
      · exact hnotS_mid _ (by omega) (by omega)
    -- Case 2: K ≤ r < a - 1
    · -- Case 2: K ≤ r < a - 1
      -- Find largest j ≤ q - 1 with lo_j ≤ r via smallest k = (q - 1) - j
      have hex_k : ∃ k, k ≤ q - 2 ∧ qBandLo K d q (q - 1 - k) ≤ r :=
        ⟨q - 2, le_rfl, by
          have : q - 1 - (q - 2) = 1 := by omega
          rw [this, hlo1]; omega⟩
      let k₀ := Nat.find hex_k
      obtain ⟨hk₀_le, hlo_le⟩ := Nat.find_spec hex_k
      set j₀ := q - 1 - k₀
      have hj₀1 : 1 ≤ j₀ := by omega
      have hj₀q : j₀ < q := by omega
      -- Upper bound on r relative to lo_{j₀}
      have hr_ub : j₀ = q - 1 ∨ (j₀ + 1 < q ∧ r < qBandLo K d q (j₀ + 1)) := by
        by_cases hk0 : k₀ = 0
        · left; omega
        · right
          refine ⟨by omega, ?_⟩
          have hmin := Nat.find_min hex_k (show k₀ - 1 < k₀ by omega)
          push Not at hmin
          have hlt := hmin (by omega)
          have heq : q - 1 - (k₀ - 1) = j₀ + 1 := by omega
          rwa [heq] at hlt
      -- Subcase 2a: r = lo_{j₀} → α = 0 works!
      by_cases hreq : r = qBandLo K d q j₀
      · left
        refine ⟨0, j₀, qBandLo K d q j₀, Nat.zero_le K, ?_, hj₀1, hj₀q, le_rfl,
          hband_lt j₀ hj₀1 hj₀q, by omega⟩
        have hmod : (0 + D) % a = D := by
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        exact hnotS_low D (by omega) (by omega)
      -- Subcase 2b: lo_{j₀} < r ≤ lo_{j₀} + K - 1
      · by_cases hr_s1 : r ≤ qBandLo K d q j₀ + K - 1
        · by_cases hrD : r ≠ qBandLo K d q j₀ + D
          · -- Shift-1 with u = lo_{j₀} works!
            right
            refine ⟨a + qBandLo K d q j₀ - r, j₀, qBandLo K d q j₀,
              by omega, by omega, ?_, hj₀1, hj₀q, le_rfl, hband_lt j₀ hj₀1 hj₀q, by omega⟩
            by_cases hltD : r < qBandLo K d q j₀ + D
            · have hmod : (a + qBandLo K d q j₀ - r + D) % a = qBandLo K d q j₀ + D - r := by
                have heq : a + qBandLo K d q j₀ - r + D = (qBandLo K d q j₀ + D - r) + a * 1 := by omega
                rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              rw [hmod]
              exact hnotS_low _ (by omega) (by omega)
            · have hmod : (a + qBandLo K d q j₀ - r + D) % a = a + qBandLo K d q j₀ + D - r := by
                have heq : a + qBandLo K d q j₀ - r + D = a + qBandLo K d q j₀ + D - r := by omega
                rw [heq, Nat.mod_eq_of_lt (by omega)]
              rw [hmod]
              exact hnotS_high _ (by omega) (by omega)
          · -- r = lo_{j₀} + D: since r ∉ {lo_1 + D, lo_{q-1} + D}, we have 2 ≤ j₀ ≤ q - 2!
            push Not at hrD
            have hj₀_ge2 : 2 ≤ j₀ := by
              by_contra h1
              have : j₀ = 1 := by omega
              rw [this] at hrD
              exact hne3 hrD
            have hj₀_le : j₀ ≤ q - 2 := by
              by_contra h1
              have : j₀ = q - 1 := by omega
              rw [this] at hrD
              exact hne4 hrD
            -- For 2 ≤ j₀ ≤ q - 2 and D ≥ 2, hi_{j₀} - lo_{j₀} ≥ 2, so u = lo_{j₀} + 1 works!
            have hwidth2 : qBandLo K d q j₀ + 1 < qBandHi K d q j₀ := by
              simp only [qBandLo, qBandHi]
              omega
            right
            refine ⟨a + (qBandLo K d q j₀ + 1) - r, j₀, qBandLo K d q j₀ + 1,
              by omega, by omega, ?_, hj₀1, hj₀q, by omega, hwidth2, by omega⟩
            have hmod : (a + (qBandLo K d q j₀ + 1) - r + D) % a = 1 := by
              have heq : a + (qBandLo K d q j₀ + 1) - r + D = 1 + a * 1 := by omega
              rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            exact hnotS_low 1 (by omega) (by omega)
        -- Subcase 2c: r ≥ lo_{j₀} + K (so j₀ < q - 1 and r = lo_{j₀ + 1} - 1)
        · have hj₀_lt : j₀ + 1 < q := by
            rcases hr_ub with heq | ⟨hlt_q, _⟩
            · rw [heq, hloq1_eq] at hr_s1; omega
            · exact hlt_q
          have hstep_lo : qBandLo K d q (j₀ + 1) - qBandLo K d q j₀ ≤ K + 1 := by
            simp only [qBandLo]
            have hmul : (j₀ + 1) * K = j₀ * K + K := by ring
            omega
          have hr_eq_sub1 : r + 1 = qBandLo K d q (j₀ + 1) := by
            rcases hr_ub with heq | ⟨_, hlt⟩
            · omega
            · omega
          -- Shift-0 with α = 1 and band j₀ + 1 works!
          left
          refine ⟨1, j₀ + 1, qBandLo K d q (j₀ + 1), by omega, ?_,
            by omega, hj₀_lt, le_rfl, hband_lt (j₀ + 1) (by omega) hj₀_lt, by omega⟩
          have hmod : (1 + D) % a = 1 + D := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          exact hnotS_low (1 + D) (by omega) (by omega)
  · -- Backward: r ∈ E_D → ¬ covered
    intro hmem hcov
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · -- r = D - 1
      rcases hcov with ⟨α, j, u, hαK, hnotS, hj1, hjq, hlo, hhi, heq⟩ |
                       ⟨α, j, u, _, hαa, _, hj1, hjq, hlo, _, heq⟩
      · have hj_eq : j = 1 := by
          by_contra hne
          have h2 := hband_lo_ge 2 (by omega) (by omega)
          have hle : qBandLo K d q 2 ≤ qBandLo K d q j := by
            by_cases h2' : j = 2
            · rw [h2']
            · have := hband_mono 2 j (by omega) (by omega) hjq
              have := hband_lt 2 (by omega) (by omega)
              omega
          omega
        subst hj_eq
        have hu : u = K := by omega
        have hα : α = K + 1 - D := by omega
        have hmod : (α + D) % a = K + 1 := by
          have : α + D = K + 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hnotS
        exact hnotS hS_K1
      · have := hband_lo_ge j hj1 hjq
        omega
    · -- r = D
      rcases hcov with ⟨α, j, u, hαK, hnotS, hj1, hjq, hlo, hhi, heq⟩ |
                       ⟨α, j, u, _, hαa, _, hj1, hjq, hlo, _, heq⟩
      · have hj_eq : j = 1 := by
          by_contra hne
          have hle : qBandLo K d q 2 ≤ qBandLo K d q j := by
            by_cases h2' : j = 2
            · rw [h2']
            · have := hband_mono 2 j (by omega) (by omega) hjq
              have := hband_lt 2 (by omega) (by omega)
              omega
          omega
        subst hj_eq
        have hu : u = K := by omega
        have hα : α = K - D := by omega
        have hmod : (α + D) % a = K := by
          have : α + D = K := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hnotS
        exact hnotS hS_K
      · have := hband_lo_ge j hj1 hjq
        omega
    · -- r = qBandLo K d q 1 + D = K + D
      rcases hcov with ⟨α, j, u, hαK, hnotS, hj1, hjq, hlo, hhi, heq⟩ |
                       ⟨α, j, u, hαlo, hαa, hnotS, hj1, hjq, hlo, hhi, heq⟩
      · -- Shift-0: u ∈ [K + D, 2K + D] forces j = 2 and u ∈ {2K, 2K + 1}
        have hj_eq : j = 2 := by
          by_contra hne
          by_cases h1 : j = 1
          · subst h1; omega
          · have hge3 : 3 ≤ j := by omega
            have hlo3 : 3 * K ≤ qBandLo K d q j := by
              simp only [qBandLo]
              have : 3 * K ≤ j * K := Nat.mul_le_mul_right K hge3
              omega
            omega
        subst hj_eq
        have hhi2 : qBandHi K d q 2 = 2 * K + 2 := by simp only [qBandHi]; omega
        have hu_cases : u = 2 * K ∨ u = 2 * K + 1 := by omega
        rcases hu_cases with rfl | rfl
        · have hmod : (α + D) % a = K := by
            have : α + D = K := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hnotS
          exact hnotS hS_K
        · have hmod : (α + D) % a = K + 1 := by
            have : α + D = K + 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hnotS
          exact hnotS hS_K1
      · -- Shift-1: u < K + D < 2K forces j = 1 and u = K, so α = a - D, (α + D) % a = 0 ∈ S
        have hj_eq : j = 1 := by
          by_contra hne
          have hle : qBandLo K d q 2 ≤ qBandLo K d q j := by
            by_cases h2' : j = 2
            · rw [h2']
            · have := hband_mono 2 j (by omega) (by omega) hjq
              have := hband_lt 2 (by omega) (by omega)
              omega
          omega
        subst hj_eq
        have hu : u = K := by omega
        have hmod : (α + D) % a = 0 := by
          have : α + D = a := by omega
          rw [this, Nat.mod_self]
        rw [hmod] at hnotS
        exact hnotS hS_0
    · -- r = qBandLo K d q (q - 1) + D = a - K - 1 + D
      rcases hcov with ⟨α, j, u, hαK, _, hj1, hjq, _, hhi, heq⟩ |
                       ⟨α, j, u, hαlo, hαa, hnotS, hj1, hjq, hlo, hhi, heq⟩
      · -- Shift-0 impossible since u ≥ r > a - K = hi_{q-1}
        have hle : qBandHi K d q j ≤ qBandHi K d q (q - 1) := by
          by_cases heq' : j = q - 1
          · rw [heq']
          · have := hband_mono j (q - 1) hj1 (by omega) (by omega)
            have := hband_lt (q - 1) (by omega) (by omega)
            omega
        omega
      · -- Shift-1: u ≥ a - 2K + D > hi_{q-2} forces j = q - 1 and u = a - K - 1
        have hhi_q2 : qBandHi K d q (q - 2) ≤ a - 2 * K := by
          simp only [qBandHi]
          have hmul : (q - 2) * K + 2 * K = q * K := by
            have : q - 2 + 2 = q := by omega
            calc (q - 2) * K + 2 * K = (q - 2 + 2) * K := by ring
              _ = q * K := by rw [this]
          omega
        have hj_eq : j = q - 1 := by
          by_contra hne
          have hle : qBandHi K d q j ≤ qBandHi K d q (q - 2) := by
            by_cases h2' : j = q - 2
            · rw [h2']
            · have := hband_mono j (q - 2) hj1 (by omega) (by omega)
              have := hband_lt (q - 2) (by omega) (by omega)
              omega
          omega
        subst hj_eq
        have hu : u = a - K - 1 := by omega
        have hmod : (α + D) % a = 0 := by
          have : α + D = a := by omega
          rw [this, Nat.mod_self]
        rw [hmod] at hnotS
        exact hnotS hS_0

/-- **Theorem 4.3c (`q_band_four_cut_bridged_by_zero` — 4-Cut Witness Lemma):**
For any `q ≥ 2`, `1 ≤ d < q`, `D = min d (q - d) ≥ 2`, and `K ≥ 2 * D + 2`,
every cut `r ∈ E_D = {D - 1, D, qBandLo K d q 1 + D, qBandLo K d q (q - 1) + D}` is explicitly
covered at window `β' = 0` (`qBandPureEdgeCovered K d q 0 r`), and consequently EVERY edge
`r < q * K + d - 1` is covered by the two-window pair `{β = D, β' = 0}`. -/
theorem q_band_four_cut_bridged_by_zero (K d q : ℕ)
    (hq : 2 ≤ q) (hd_lo : 1 ≤ d) (hd_hi : d < q)
    (hD : 2 ≤ min d (q - d))
    (hK : 2 * min d (q - d) + 2 ≤ K) :
    (∀ r ∈ ({min d (q - d) - 1, min d (q - d),
             qBandLo K d q 1 + min d (q - d),
             qBandLo K d q (q - 1) + min d (q - d)} : Finset ℕ),
      qBandPureEdgeCovered K d q 0 r) ∧
    (∀ r, r < q * K + d - 1 →
      qBandPureEdgeCovered K d q (min d (q - d)) r ∨ qBandPureEdgeCovered K d q 0 r) := by
  set D := min d (q - d) with hD_def
  set a := q * K + d with ha_def
  have hK_lo : D + 1 ≤ K := by omega
  have hq_ge4 : 4 ≤ q := by omega
  have h4K_le : 4 * K ≤ q * K := Nat.mul_le_mul_right K hq_ge4
  obtain ⟨hband_lt, hband_disj, ⟨hlo1, hhi1⟩, ⟨hloq1, hhiq1⟩, hband_bound⟩ :=
    qBand_props K d q hq hd_lo hd_hi hK_lo
  have hqK_sub : (q - 1) * K + K = q * K := by
    have : q - 1 + 1 = q := by omega
    calc (q - 1) * K + K = (q - 1 + 1) * K := by ring
      _ = q * K := by rw [this]
  have hloq1_eq : qBandLo K d q (q - 1) = a - K - 1 := by omega
  have hhiq1_eq : qBandHi K d q (q - 1) = a - K := by omega
  have hband_mono : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ < q →
      qBandHi K d q j₁ < qBandLo K d q j₂ := by
    intro j₁ j₂ hj₁ hlt hj₂
    induction j₂ with
    | zero => omega
    | succ k ih =>
      by_cases heq : j₁ = k
      · subst heq; exact hband_disj j₁ hj₁ hj₂
      · have h1 := ih (by omega) (by omega)
        have h2 := hband_lt k (by omega) (by omega)
        have h3 := hband_disj k (by omega) hj₂
        omega
  have hband_lo_ge : ∀ j, 1 ≤ j → j < q → K ≤ qBandLo K d q j := by
    intro j hj1 hjq
    by_cases heq : j = 1
    · rw [heq, hlo1]
    · have := hband_mono 1 j le_rfl (by omega) hjq
      omega
  have hband_hi_le : ∀ j, 1 ≤ j → j < q → qBandHi K d q j ≤ a - K := by
    intro j hj1 hjq
    by_cases heq : j = q - 1
    · rw [heq, hhiq1_eq]
    · have := hband_mono j (q - 1) hj1 (by omega) (by omega)
      omega
  have hnotS_low : ∀ x, 0 < x → x < K → ¬ inQBandSupport K d q x := by
    intro x hx0 hxK hS
    rcases hS with rfl | ⟨j, hj1, hjq, hlo, _⟩
    · omega
    · have := hband_lo_ge j hj1 hjq; omega
  have hnotS_high : ∀ x, a - K < x → x < a → ¬ inQBandSupport K d q x := by
    intro x hx1 hx2 hS
    rcases hS with rfl | ⟨j, hj1, hjq, _, hhi⟩
    · omega
    · have := hband_hi_le j hj1 hjq; omega
  have hbridge : ∀ r ∈ ({D - 1, D, qBandLo K d q 1 + D, qBandLo K d q (q - 1) + D} : Finset ℕ),
      qBandPureEdgeCovered K d q 0 r := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · -- Cut 1: r = D - 1, witness shift-0: α = K - D + 1, j = 1, u = K
      left
      refine ⟨K - D + 1, 1, K, by omega, ?_, le_rfl, by omega, by omega, by omega, by omega⟩
      have hmod : (K - D + 1 + 0) % a = K - D + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact hnotS_low (K - D + 1) (by omega) (by omega)
    · -- Cut 2: r = D, witness shift-0: α = K - D, j = 1, u = K
      left
      refine ⟨K - D, 1, K, by omega, ?_, le_rfl, by omega, by omega, by omega, by omega⟩
      have hmod : (K - D + 0) % a = K - D := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact hnotS_low (K - D) (by omega) (by omega)
    · -- Cut 3: r = qBandLo K d q 1 + D = K + D, witness shift-0: α = K - D, j = 2, u = 2 * K
      left
      have hlo2 : qBandLo K d q 2 = 2 * K := by simp only [qBandLo]; omega
      have hhi2 : qBandHi K d q 2 = 2 * K + 2 := by simp only [qBandHi]; omega
      refine ⟨K - D, 2, 2 * K, by omega, ?_, by omega, by omega, by omega, by omega, by omega⟩
      have hmod : (K - D + 0) % a = K - D := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact hnotS_low (K - D) (by omega) (by omega)
    · -- Cut 4: r = qBandLo K d q (q - 1) + D = a - K - 1 + D, witness shift-1: α = a - D, j = q - 1, u = a - K - 1
      right
      refine ⟨a - D, q - 1, a - K - 1, by omega, by omega, ?_, by omega, by omega,
        by omega, by omega, by omega⟩
      have hmod : (a - D + 0) % a = a - D := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact hnotS_high (a - D) (by omega) (by omega)
  refine ⟨hbridge, fun r hr => ?_⟩
  by_cases hcov : qBandPureEdgeCovered K d q D r
  · exact Or.inl hcov
  · right
    have hmem := (q_band_four_cut_exact_cut_set K d q hq hd_lo hd_hi hD hK r hr).mp hcov
    exact hbridge r hmem


/-! ## Standalone Dependencies from Module #45 (Private) -/

/-- **Target 2a (`full_rank_W_L_plus_2_from_square_minor` — Theorem 3C):**
If `det(W_{d, d}) ≠ 0`, `L + 2 ≤ d`, and `d ≤ r - 2`, then there is no nonzero
`γ : Fin (L + 2) → ℚ` with `∑ j, γ j * ε (i + j) = 0` for all `i < r - 2`. -/
private theorem full_rank_W_L_plus_2_from_square_minor (ε : ℕ → ℕ) (L d r : ℕ)
    (hdet : (hankelMat ε d).det ≠ 0)
    (hLd : L + 2 ≤ d)
    (hdr : d ≤ r - 2)
    (γ : Fin (L + 2) → ℚ)
    (hker : ∀ i < r - 2, ∑ j : Fin (L + 2), γ j * (ε (i + j.val) : ℚ) = 0) :
    γ = 0 := by
  let γ_pad : Fin d → ℚ := fun j => if h : j.val < L + 2 then γ ⟨j.val, h⟩ else 0
  have hmul : (hankelMat ε d).mulVec γ_pad = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hankelMat, Matrix.of_apply, Pi.zero_apply]
    have hsplit : ∑ j : Fin d, (ε (i.val + j.val) : ℚ) * γ_pad j =
        ∑ j : Fin (L + 2), γ j * (ε (i.val + j.val) : ℚ) := by
      have hsub : ∑ j : Fin d, (ε (i.val + j.val) : ℚ) * γ_pad j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < L + 2),
            (ε (i.val + j.val) : ℚ) * γ_pad j := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => ?_)).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [γ_pad, hj]
      rw [hsub]
      refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (congr_arg (Fin.val : Fin (L + 2) → ℕ) heq)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hLd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        simp only [γ_pad, hlt, ↓reduceDIte]
        ring
    rw [hsplit]
    exact hker i.val (lt_of_lt_of_le i.isLt hdr)
  have hpad0 : γ_pad = 0 := by
    by_contra hne
    exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M := hankelMat ε d)).mp ⟨γ_pad, hne, hmul⟩)
  ext j
  have h0 := congr_fun hpad0 ⟨j.val, lt_of_lt_of_le j.isLt hLd⟩
  simpa only [γ_pad, j.isLt, ↓reduceDIte, Fin.eta, Pi.zero_apply] using h0

/-- Private mirror of `CoEvolutionaryLeashTheorems.codim_one_rowspace_exclusion_nonzero`
for standalone kernel compilation. -/
private lemma codim_one_rowspace_exclusion_aux (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L r : ℕ) (_hL : 1 ≤ L) (c₀ : ℚ) (α : ℕ → ℚ)
    (hrow : ∀ i < r, (y i : ℚ) = c₀ + ∑ j ∈ Finset.range L, α j * (ε (i + j) : ℚ)) :
    ∃ γ : Fin (L + 2) → ℚ,
      γ ≠ 0 ∧
      (∀ i, i + 2 < r → ∑ j : Fin (L + 2), γ j * (ε (i + j.val) : ℚ) = 0) := by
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
      dsimp only [γf]
      split_ifs <;> ring
    rw [hlin]
    have h2 : ∑ j ∈ Finset.range (L + 2), (if 2 ≤ j then 2 * α' (j - 2) * f j else 0) =
        2 * ∑ j ∈ Finset.range L, α j * f (j + 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have hge : 2 ≤ j + 1 + 1 := by omega
      have hsub : j + 1 + 1 - 2 = j := by omega
      simp only [hge, ↓reduceIte, hsub, α', hj]; ring
    have h5 : ∑ j ∈ Finset.range (L + 2), (if 1 ≤ j then 5 * α' (j - 1) * f j else 0) =
        5 * ∑ j ∈ Finset.range L, α j * f (j + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [show ¬ (1 ≤ 0) by omega, show (1 : ℕ) ≤ L + 1 by omega, ↓reduceIte, add_zero,
        Nat.add_sub_cancel, α', lt_self_iff_false, mul_zero, zero_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have hge : 1 ≤ j + 1 := by omega
      simp only [hge, ↓reduceIte, hj]; ring
    have h3 : ∑ j ∈ Finset.range (L + 2), 3 * α' j * f j =
        3 * ∑ j ∈ Finset.range L, α j * f j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [α', show ¬ (L + 1 < L) by omega, lt_self_iff_false, ↓reduceIte, mul_zero,
        zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      simp only [hj, ↓reduceIte]; ring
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
  refine ⟨fun j => γf j.val, ?_, ?_⟩
  · intro h0
    have hzero : ∑ j ∈ Finset.range (L + 2), γf j * (3 / 2 : ℚ) ^ j = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hj := congr_fun h0 j
      simp only [Pi.zero_apply] at hj
      rw [hj, zero_mul]
    linarith
  · intro i hi
    rw [Fin.sum_univ_eq_sum_range (fun j => γf j * (ε (i + j) : ℚ)) (L + 2)]
    rw [hsplit (fun t => (ε (i + t) : ℚ))]
    have hy0 := hrow i (by omega)
    have hy1 := hrow (i + 1) (by omega)
    have hy2 := hrow (i + 2) hi
    have hs1 : ∑ j ∈ Finset.range L, α j * (ε (i + (j + 1)) : ℚ) =
        ∑ j ∈ Finset.range L, α j * (ε (i + 1 + j) : ℚ) :=
      Finset.sum_congr rfl (fun j _ => by rw [show i + (j + 1) = i + 1 + j by omega])
    have hs2 : ∑ j ∈ Finset.range L, α j * (ε (i + (j + 2)) : ℚ) =
        ∑ j ∈ Finset.range L, α j * (ε (i + 2 + j) : ℚ) :=
      Finset.sum_congr rfl (fun j _ => by rw [show i + (j + 2) = i + 2 + j by omega])
    rw [hs1, hs2]
    have hr0 : (2 : ℚ) * y (i + 1) = 3 * y i + ε i := by exact_mod_cast hrec i
    have hr1 : (2 : ℚ) * y (i + 2) = 3 * y (i + 1) + ε (i + 1) := by exact_mod_cast hrec (i + 1)
    simp only [add_zero]
    linarith

/-- **Target 2b (`codim_one_rowspace_impossible_at_nonsingular_minor` — Theorem 3C):**
For any orbit `2 y_{t+1} = 3 y_t + ε_t` with `1 ≤ L`, `L + 2 ≤ d ≤ r - 2`, and
`det(W_{d, d}) ≠ 0`, `y` cannot lie in `rowspace(W_{L, r}) + ℚ · 1_r`. -/
private theorem codim_one_rowspace_impossible_at_nonsingular_minor (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L d r : ℕ) (hL : 1 ≤ L) (hLd : L + 2 ≤ d) (hdr : d ≤ r - 2)
    (hdet : (hankelMat ε d).det ≠ 0) :
    ¬ ∃ (c₀ : ℚ) (α : ℕ → ℚ),
        ∀ i < r, (y i : ℚ) = c₀ + ∑ j ∈ Finset.range L, α j * (ε (i + j) : ℚ) := by
  rintro ⟨c₀, α, hrow⟩
  obtain ⟨γ, hγ_ne, hγ_ker⟩ := codim_one_rowspace_exclusion_aux y ε hrec L r hL c₀ α hrow
  have hγ0 := full_rank_W_L_plus_2_from_square_minor ε L d r hdet hLd hdr γ
    (fun i hi => hγ_ker i (by omega))
  exact hγ_ne hγ0

/-! ## Target 3: Frobenius Hankel Persistence & Infinitely Many Nonsingular Minors (Theorems 3A–3B) -/

/-- **Target 3a (`frobenius_hankel_persistence` — Theorem 3A):**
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

/-- Evaluation of a row-combination `c : Fin P → Fin (2K + 1) → ℚ` on a pair-balanced word at
position `q * (2K + 1) + α`, split into the four residue regimes `α = 0`, `1 ≤ α ≤ K`,
`α = K + 1`, and `K + 2 ≤ α ≤ 2K`. -/
private lemma pairBalanced_eps_val (K : ℕ) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε) (q p : ℕ) (α δ : Fin (2 * K + 1)) :
    (ε ((q * (2 * K + 1) + α.val) + (p * (2 * K + 1) + δ.val)) : ℚ) =
      if α.val + δ.val < 2 * K + 1 then
        if α.val + δ.val = 0 then 1
        else if α.val + δ.val = K then 1 - (b (q + p) : ℚ)
        else if α.val + δ.val = K + 1 then (b (q + p) : ℚ)
        else 0
      else
        if α.val + δ.val = 2 * K + 1 then 1
        else if α.val + δ.val = 2 * K + 1 + K then 1 - (b (q + p + 1) : ℚ)
        else if α.val + δ.val = 2 * K + 1 + K + 1 then (b (q + p + 1) : ℚ)
        else 0 := by
  have hαlt := α.isLt; have hδlt := δ.isLt
  by_cases hlt : α.val + δ.val < 2 * K + 1
  · simp only [hlt, ↓reduceIte]
    have hidx : (q * (2 * K + 1) + α.val) + (p * (2 * K + 1) + δ.val) =
        (q + p) * (2 * K + 1) + (α.val + δ.val) := by ring
    rw [hidx, hpb.2 (q + p) (α.val + δ.val) hlt]
    have hb : b (q + p) ≤ 1 := hpb.1 (q + p)
    split_ifs <;> simp [Nat.cast_sub hb]
  · simp only [hlt, ↓reduceIte]
    have hsub_lt : α.val + δ.val - (2 * K + 1) < 2 * K + 1 := by omega
    have hidx : (q * (2 * K + 1) + α.val) + (p * (2 * K + 1) + δ.val) =
        (q + p + 1) * (2 * K + 1) + (α.val + δ.val - (2 * K + 1)) := by
      have h1 : (q + p + 1) * (2 * K + 1) = q * (2 * K + 1) + p * (2 * K + 1) + (2 * K + 1) := by ring
      omega
    rw [hidx, hpb.2 (q + p + 1) (α.val + δ.val - (2 * K + 1)) hsub_lt]
    have hb : b (q + p + 1) ≤ 1 := hpb.1 (q + p + 1)
    have h0 : (α.val + δ.val - (2 * K + 1) = 0) ↔ (α.val + δ.val = 2 * K + 1) := by omega
    have hK' : (α.val + δ.val - (2 * K + 1) = K) ↔ (α.val + δ.val = 2 * K + 1 + K) := by omega
    have hK1 : (α.val + δ.val - (2 * K + 1) = K + 1) ↔ (α.val + δ.val = 2 * K + 1 + K + 1) := by omega
    simp only [h0, hK', hK1]
    split_ifs <;> simp [Nat.cast_sub hb]

private lemma pairBalanced_eval_zero (K P : ℕ) (hK : 3 ≤ K) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε) (c : Fin P → Fin (2 * K + 1) → ℚ) (q : ℕ) :
    (∑ p : Fin P, ∑ δ : Fin (2 * K + 1),
        c p δ * (ε ((q * (2 * K + 1) + 0) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      ((∑ p : Fin P, c p ⟨0, by omega⟩) + (∑ p : Fin P, c p ⟨K, by omega⟩)) +
      ∑ p : Fin P, (c p ⟨K + 1, by omega⟩ - c p ⟨K, by omega⟩) * (b (q + p.val) : ℚ) := by
  have hinner : ∀ p : Fin P,
      (∑ δ : Fin (2 * K + 1),
          c p δ * (ε ((q * (2 * K + 1) + 0) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      c p ⟨0, by omega⟩ + c p ⟨K, by omega⟩ * (1 - (b (q + p.val) : ℚ)) +
      c p ⟨K + 1, by omega⟩ * (b (q + p.val) : ℚ) := by
    intro p
    have hv := fun δ => pairBalanced_eps_val K b ε hpb q p.val ⟨0, by omega⟩ δ
    simp_rw [hv]
    let δ₀ : Fin (2 * K + 1) := ⟨0, by omega⟩
    let δ₁ : Fin (2 * K + 1) := ⟨K, by omega⟩
    let δ₂ : Fin (2 * K + 1) := ⟨K + 1, by omega⟩
    have hsupp : ∀ δ : Fin (2 * K + 1), δ ∉ ({δ₀, δ₁, δ₂} : Finset (Fin (2 * K + 1))) →
        c p δ * (if 0 + δ.val < 2 * K + 1 then
          if 0 + δ.val = 0 then (1 : ℚ)
          else if 0 + δ.val = K then 1 - (b (q + p.val) : ℚ)
          else if 0 + δ.val = K + 1 then (b (q + p.val) : ℚ)
          else 0
        else
          if 0 + δ.val = 2 * K + 1 then 1
          else if 0 + δ.val = 2 * K + 1 + K then 1 - (b (q + p.val + 1) : ℚ)
          else if 0 + δ.val = 2 * K + 1 + K + 1 then (b (q + p.val + 1) : ℚ)
          else 0) = 0 := by
      intro δ hδ
      have hδlt := δ.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hδ
      have hne0 : δ.val ≠ 0 := fun h => hδ.1 (Fin.ext h)
      have hneK : δ.val ≠ K := fun h => hδ.2.1 (Fin.ext h)
      have hneK1 : δ.val ≠ K + 1 := fun h => hδ.2.2 (Fin.ext h)
      split_ifs <;> first | exact mul_zero _ | (exfalso; omega)
    rw [← Finset.sum_subset (Finset.subset_univ {δ₀, δ₁, δ₂}) (fun δ _ hδ => hsupp δ hδ)]
    have h01 : δ₀ ≠ δ₁ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₁] at this; omega
    have h02 : δ₀ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₂] at this; omega
    have h12 : δ₁ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₁, δ₂] at this; omega
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp only [δ₀, δ₁, δ₂, zero_add, show 0 < 2 * K + 1 by omega, show K < 2 * K + 1 by omega,
      show K + 1 < 2 * K + 1 by omega, show K ≠ 0 by omega, show K + 1 ≠ 0 by omega,
      show K + 1 ≠ K by omega, ↓reduceIte, mul_one]
    ring
  simp_rw [hinner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => by ring)

private lemma pairBalanced_eval_le_K (K P : ℕ) (hK : 3 ≤ K) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε) (c : Fin P → Fin (2 * K + 1) → ℚ) (q : ℕ)
    (α : Fin (2 * K + 1)) (h0 : α.val ≠ 0) (hleK : α.val ≤ K) :
    (∑ p : Fin P, ∑ δ : Fin (2 * K + 1),
        c p δ * (ε ((q * (2 * K + 1) + α.val) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      ((∑ p : Fin P, c p ⟨2 * K + 1 - α.val, by omega⟩) +
       (∑ p : Fin P, c p ⟨K - α.val, by omega⟩)) +
      ∑ p : Fin P, (c p ⟨K + 1 - α.val, by omega⟩ - c p ⟨K - α.val, by omega⟩) *
        (b (q + p.val) : ℚ) := by
  have hinner : ∀ p : Fin P,
      (∑ δ : Fin (2 * K + 1),
          c p δ * (ε ((q * (2 * K + 1) + α.val) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      c p ⟨2 * K + 1 - α.val, by omega⟩ +
      c p ⟨K - α.val, by omega⟩ * (1 - (b (q + p.val) : ℚ)) +
      c p ⟨K + 1 - α.val, by omega⟩ * (b (q + p.val) : ℚ) := by
    intro p
    simp_rw [pairBalanced_eps_val K b ε hpb q p.val α]
    let δ₀ : Fin (2 * K + 1) := ⟨2 * K + 1 - α.val, by omega⟩
    let δ₁ : Fin (2 * K + 1) := ⟨K - α.val, by omega⟩
    let δ₂ : Fin (2 * K + 1) := ⟨K + 1 - α.val, by omega⟩
    have hsupp : ∀ δ : Fin (2 * K + 1), δ ∉ ({δ₀, δ₁, δ₂} : Finset (Fin (2 * K + 1))) →
        c p δ * (if α.val + δ.val < 2 * K + 1 then
          if α.val + δ.val = 0 then (1 : ℚ)
          else if α.val + δ.val = K then 1 - (b (q + p.val) : ℚ)
          else if α.val + δ.val = K + 1 then (b (q + p.val) : ℚ)
          else 0
        else
          if α.val + δ.val = 2 * K + 1 then 1
          else if α.val + δ.val = 2 * K + 1 + K then 1 - (b (q + p.val + 1) : ℚ)
          else if α.val + δ.val = 2 * K + 1 + K + 1 then (b (q + p.val + 1) : ℚ)
          else 0) = 0 := by
      intro δ hδ
      have hδlt := δ.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hδ
      have hne0 : δ.val ≠ 2 * K + 1 - α.val := fun h => hδ.1 (Fin.ext h)
      have hne1 : δ.val ≠ K - α.val := fun h => hδ.2.1 (Fin.ext h)
      have hne2 : δ.val ≠ K + 1 - α.val := fun h => hδ.2.2 (Fin.ext h)
      split_ifs <;> first | exact mul_zero _ | (exfalso; omega)
    rw [← Finset.sum_subset (Finset.subset_univ {δ₀, δ₁, δ₂}) (fun δ _ hδ => hsupp δ hδ)]
    have h01 : δ₀ ≠ δ₁ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₁] at this; omega
    have h02 : δ₀ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₂] at this; omega
    have h12 : δ₁ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₁, δ₂] at this; omega
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    have s0 : α.val + δ₀.val = 2 * K + 1 := by dsimp [δ₀]; omega
    have s1 : α.val + δ₁.val = K := by dsimp [δ₁]; omega
    have s2 : α.val + δ₂.val = K + 1 := by dsimp [δ₂]; omega
    simp only [s0, s1, s2, lt_self_iff_false, show K < 2 * K + 1 by omega,
      show K + 1 < 2 * K + 1 by omega, show K ≠ 0 by omega, show K + 1 ≠ 0 by omega,
      show K + 1 ≠ K by omega, ↓reduceIte, mul_one]
    ring
  simp_rw [hinner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => by ring)

private lemma pairBalanced_eval_K1 (K P : ℕ) (hK : 3 ≤ K) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε) (c : Fin P → Fin (2 * K + 1) → ℚ) (q : ℕ) :
    (∑ p : Fin P, ∑ δ : Fin (2 * K + 1),
        c p δ * (ε ((q * (2 * K + 1) + (K + 1)) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      ((∑ p : Fin P, c p ⟨K, by omega⟩) + (∑ p : Fin P, c p ⟨2 * K, by omega⟩)) +
      (∑ p : Fin P, c p ⟨0, by omega⟩ * (b (q + p.val) : ℚ)) -
      (∑ p : Fin P, c p ⟨2 * K, by omega⟩ * (b (q + p.val + 1) : ℚ)) := by
  have hinner : ∀ p : Fin P,
      (∑ δ : Fin (2 * K + 1),
          c p δ * (ε ((q * (2 * K + 1) + (K + 1)) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      c p ⟨K, by omega⟩ + c p ⟨2 * K, by omega⟩ * (1 - (b (q + p.val + 1) : ℚ)) +
      c p ⟨0, by omega⟩ * (b (q + p.val) : ℚ) := by
    intro p
    have hv := fun δ => pairBalanced_eps_val K b ε hpb q p.val ⟨K + 1, by omega⟩ δ
    simp_rw [hv]
    let δ₀ : Fin (2 * K + 1) := ⟨K, by omega⟩
    let δ₁ : Fin (2 * K + 1) := ⟨2 * K, by omega⟩
    let δ₂ : Fin (2 * K + 1) := ⟨0, by omega⟩
    have hsupp : ∀ δ : Fin (2 * K + 1), δ ∉ ({δ₀, δ₁, δ₂} : Finset (Fin (2 * K + 1))) →
        c p δ * (if K + 1 + δ.val < 2 * K + 1 then
          if K + 1 + δ.val = 0 then (1 : ℚ)
          else if K + 1 + δ.val = K then 1 - (b (q + p.val) : ℚ)
          else if K + 1 + δ.val = K + 1 then (b (q + p.val) : ℚ)
          else 0
        else
          if K + 1 + δ.val = 2 * K + 1 then 1
          else if K + 1 + δ.val = 2 * K + 1 + K then 1 - (b (q + p.val + 1) : ℚ)
          else if K + 1 + δ.val = 2 * K + 1 + K + 1 then (b (q + p.val + 1) : ℚ)
          else 0) = 0 := by
      intro δ hδ
      have hδlt := δ.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hδ
      have hne0 : δ.val ≠ K := fun h => hδ.1 (Fin.ext h)
      have hne1 : δ.val ≠ 2 * K := fun h => hδ.2.1 (Fin.ext h)
      have hne2 : δ.val ≠ 0 := fun h => hδ.2.2 (Fin.ext h)
      split_ifs <;> first | exact mul_zero _ | (exfalso; omega)
    rw [← Finset.sum_subset (Finset.subset_univ {δ₀, δ₁, δ₂}) (fun δ _ hδ => hsupp δ hδ)]
    have h01 : δ₀ ≠ δ₁ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₁] at this; omega
    have h02 : δ₀ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₂] at this; omega
    have h12 : δ₁ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₁, δ₂] at this; omega
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    have s0 : K + 1 + δ₀.val = 2 * K + 1 := by dsimp [δ₀]; omega
    have s1 : K + 1 + δ₁.val = 2 * K + 1 + K := by dsimp [δ₁]; omega
    have s2 : K + 1 + δ₂.val = K + 1 := rfl
    simp only [s0, s1, s2, lt_self_iff_false, show ¬ (2 * K + 1 + K < 2 * K + 1) by omega,
      show K + 1 < 2 * K + 1 by omega, show K + 1 ≠ 0 by omega, show K + 1 ≠ K by omega,
      show 2 * K + 1 + K ≠ 2 * K + 1 by omega, ↓reduceIte, mul_one]
    ring
  simp_rw [hinner, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p _ => by ring)

private lemma pairBalanced_eval_gt_K1 (K P : ℕ) (hK : 3 ≤ K) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε) (c : Fin P → Fin (2 * K + 1) → ℚ) (q : ℕ)
    (α : Fin (2 * K + 1)) (hgt : K + 2 ≤ α.val) :
    (∑ p : Fin P, ∑ δ : Fin (2 * K + 1),
        c p δ * (ε ((q * (2 * K + 1) + α.val) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      ((∑ p : Fin P, c p ⟨2 * K + 1 - α.val, by have := α.isLt; omega⟩) +
       (∑ p : Fin P, c p ⟨2 * K + 1 + K - α.val, by have := α.isLt; omega⟩)) +
      ∑ p : Fin P, (c p ⟨2 * K + 1 + K + 1 - α.val, by have := α.isLt; omega⟩ -
        c p ⟨2 * K + 1 + K - α.val, by have := α.isLt; omega⟩) * (b (q + p.val + 1) : ℚ) := by
  have hαlt := α.isLt
  have hinner : ∀ p : Fin P,
      (∑ δ : Fin (2 * K + 1),
          c p δ * (ε ((q * (2 * K + 1) + α.val) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      c p ⟨2 * K + 1 - α.val, by omega⟩ +
      c p ⟨2 * K + 1 + K - α.val, by omega⟩ * (1 - (b (q + p.val + 1) : ℚ)) +
      c p ⟨2 * K + 1 + K + 1 - α.val, by omega⟩ * (b (q + p.val + 1) : ℚ) := by
    intro p
    simp_rw [pairBalanced_eps_val K b ε hpb q p.val α]
    let δ₀ : Fin (2 * K + 1) := ⟨2 * K + 1 - α.val, by omega⟩
    let δ₁ : Fin (2 * K + 1) := ⟨2 * K + 1 + K - α.val, by omega⟩
    let δ₂ : Fin (2 * K + 1) := ⟨2 * K + 1 + K + 1 - α.val, by omega⟩
    have hsupp : ∀ δ : Fin (2 * K + 1), δ ∉ ({δ₀, δ₁, δ₂} : Finset (Fin (2 * K + 1))) →
        c p δ * (if α.val + δ.val < 2 * K + 1 then
          if α.val + δ.val = 0 then (1 : ℚ)
          else if α.val + δ.val = K then 1 - (b (q + p.val) : ℚ)
          else if α.val + δ.val = K + 1 then (b (q + p.val) : ℚ)
          else 0
        else
          if α.val + δ.val = 2 * K + 1 then 1
          else if α.val + δ.val = 2 * K + 1 + K then 1 - (b (q + p.val + 1) : ℚ)
          else if α.val + δ.val = 2 * K + 1 + K + 1 then (b (q + p.val + 1) : ℚ)
          else 0) = 0 := by
      intro δ hδ
      have hδlt := δ.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hδ
      have hne0 : δ.val ≠ 2 * K + 1 - α.val := fun h => hδ.1 (Fin.ext h)
      have hne1 : δ.val ≠ 2 * K + 1 + K - α.val := fun h => hδ.2.1 (Fin.ext h)
      have hne2 : δ.val ≠ 2 * K + 1 + K + 1 - α.val := fun h => hδ.2.2 (Fin.ext h)
      split_ifs <;> first | exact mul_zero _ | (exfalso; omega)
    rw [← Finset.sum_subset (Finset.subset_univ {δ₀, δ₁, δ₂}) (fun δ _ hδ => hsupp δ hδ)]
    have h01 : δ₀ ≠ δ₁ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₁] at this; omega
    have h02 : δ₀ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₂] at this; omega
    have h12 : δ₁ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₁, δ₂] at this; omega
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    have s0 : α.val + δ₀.val = 2 * K + 1 := by dsimp [δ₀]; omega
    have s1 : α.val + δ₁.val = 2 * K + 1 + K := by dsimp [δ₁]; omega
    have s2 : α.val + δ₂.val = 2 * K + 1 + K + 1 := by dsimp [δ₂]; omega
    simp only [s0, s1, s2, lt_self_iff_false, show ¬ (2 * K + 1 + K < 2 * K + 1) by omega,
      show ¬ (2 * K + 1 + K + 1 < 2 * K + 1) by omega, show 2 * K + 1 + K ≠ 2 * K + 1 by omega,
      show 2 * K + 1 + K + 1 ≠ 2 * K + 1 by omega,
      show 2 * K + 1 + K + 1 ≠ 2 * K + 1 + K by omega, ↓reduceIte, mul_one]
    ring
  simp_rw [hinner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => by ring)

/-- Telescoping identity: if `∑ A_p = ∑ B_p`, then
`∑ p, t p * (x p - x (p + 1)) = ∑ p, A p * x p - ∑ p, B p * x (p + 1)`
where `t p = (∑ r ≤ p, A r) - (∑ r < p, B r)`. -/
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

/-- **Target 4 (`pair_balanced_codim_le_one` — Theorem 2, 3-Window Proof):**
For any pair-balanced `{K, K+1}` word `ε` with `K ≥ 3`, `a = 2K + 1`, `S = {0, K, K+1}`,
and bit-word `b` satisfying affine non-degeneracy `(ND)` (`rank([H_b^(0); 1_Q^T]) = P + 1`
and `rank([H_b^(1); 1_Q^T]) = P + 1`), every `w ∈ ⋂_{β ∈ {K, 1, 2}} V_β^⊥` lies in
`rowspace(W_{Pa, Qa}) + ℚ · 1_r` (proving `codim(∑_β V_β) ≤ 1`). -/
private theorem pair_balanced_codim_le_one (K P Q : ℕ) (hK : 3 ≤ K) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε)
    (hND0 : ∀ (γ : ℚ) (lam : Fin P → ℚ),
      (∀ q : Fin Q, γ + ∑ p : Fin P, lam p * (b (q.val + p.val) : ℚ) = 0) →
      γ = 0 ∧ ∀ p : Fin P, lam p = 0)
    (hND1 : ∀ (γ : ℚ) (mu : Fin P → ℚ),
      (∀ q : Fin Q, γ + ∑ p : Fin P, mu p * (b (q.val + p.val + 1) : ℚ) = 0) →
      γ = 0 ∧ ∀ p : Fin P, mu p = 0)
    (w : Fin (Q * (2 * K + 1)) → ℚ)
    (hw : ∀ β ∈ ({K, 1, 2} : Finset ℕ),
      ∀ v : Fin (Q * (2 * K + 1)) → ℚ,
        (∀ i : Fin (Q * (2 * K + 1)), ε (i.val + β) ≠ 0 → v i = 0) →
        (∀ j : Fin (P * (2 * K + 1)),
          ∑ i : Fin (Q * (2 * K + 1)), v i * (ε (i.val + j.val) : ℚ) = 0) →
        ∑ i : Fin (Q * (2 * K + 1)), v i * w i = 0) :
    ∃ (c : Fin (P * (2 * K + 1)) → ℚ) (lam : ℚ),
      ∀ i : Fin (Q * (2 * K + 1)),
        w i = lam + ∑ j : Fin (P * (2 * K + 1)), c j * (ε (i.val + j.val) : ℚ) := by
  let a := 2 * K + 1
  have ha : a = 2 * K + 1 := rfl
  have ha_pos : 0 < a := by omega
  -- Helper: residue-based zero set S_res β ⊆ {i | ε (i + β) = 0}
  have hres_zero : ∀ (β : ℕ) (i : Fin (Q * a)),
      (i.val + β) % a ≠ 0 → (i.val + β) % a ≠ K → (i.val + β) % a ≠ K + 1 →
      ε (i.val + β) = 0 := by
    intro β i h0 hK' hK1
    have hdiv : i.val + β = ((i.val + β) / a) * a + (i.val + β) % a := by
      have h := Nat.div_add_mod (i.val + β) a
      rw [mul_comm] at h
      exact h.symm
    rw [hdiv]
    change ε (((i.val + β) / (2 * K + 1)) * (2 * K + 1) + (i.val + β) % (2 * K + 1)) = 0
    rw [hpb.2 _ _ (Nat.mod_lt _ ha_pos)]
    simp [← ha, h0, hK', hK1]
  -- Extract rowspace representatives cK, c1, c2 via finite-dimensional duality
  have hextract : ∀ β ∈ ({K, 1, 2} : Finset ℕ),
      ∃ c : Fin P → Fin a → ℚ,
        ∀ (q : Fin Q) (α : Fin a),
          (α.val + β) % a ≠ 0 → (α.val + β) % a ≠ K → (α.val + β) % a ≠ K + 1 →
          w ⟨q.val * a + α.val, by
              have hq := q.isLt; have hα := α.isLt
              calc q.val * a + α.val < q.val * a + a := Nat.add_lt_add_left hα _
                _ = (q.val + 1) * a := by ring
                _ ≤ Q * a := Nat.mul_le_mul_right a hq⟩ =
            ∑ p : Fin P, ∑ δ : Fin a,
              c p δ * (ε ((q.val * a + α.val) + (p.val * a + δ.val)) : ℚ) := by
    intro β hβ
    let Sβ : Finset (Fin (Q * a)) :=
      Finset.univ.filter (fun i =>
        (i.val + β) % a ≠ 0 ∧ (i.val + β) % a ≠ K ∧ (i.val + β) % a ≠ K + 1)
    obtain ⟨cflat, hcflat⟩ := exists_rowspace_agree_on_subset
      (fun (j : Fin (P * a)) (i : Fin (Q * a)) => (ε (i.val + j.val) : ℚ)) Sβ w
      (fun v hsupp hker => hw β hβ v (fun i hnz => hsupp i (by
        simp only [Sβ, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨h0, hK', hK1⟩
        exact hnz (hres_zero β i h0 hK' hK1))) hker)
    let c : Fin P → Fin a → ℚ := fun p δ =>
      cflat ⟨p.val * a + δ.val, by
        calc p.val * a + δ.val < p.val * a + a := Nat.add_lt_add_left δ.isLt _
          _ = (p.val + 1) * a := by ring
          _ ≤ P * a := Nat.mul_le_mul_right a p.isLt⟩
    refine ⟨c, fun q α h0 hK' hK1 => ?_⟩
    let idx : Fin (Q * a) := ⟨q.val * a + α.val, by
      calc q.val * a + α.val < q.val * a + a := Nat.add_lt_add_left α.isLt _
        _ = (q.val + 1) * a := by ring
        _ ≤ Q * a := Nat.mul_le_mul_right a q.isLt⟩
    have hmod : (idx.val + β) % a = (α.val + β) % a := by
      dsimp only [idx]
      rw [Nat.add_assoc, Nat.mul_comm q.val a, Nat.mul_add_mod]
    have hmem : idx ∈ Sβ := by
      simp only [Sβ, Finset.mem_filter, Finset.mem_univ, true_and, hmod]
      exact ⟨h0, hK', hK1⟩
    rw [hcflat idx hmem]
    -- Reindex Fin (P * a) ≃ Fin P × Fin a
    rw [← (finProdFinEquiv (m := P) (n := a)).sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun δ _ => ?_))
    have hval : (finProdFinEquiv (p, δ)).val = p.val * a + δ.val := by
      simp [finProdFinEquiv, add_comm, mul_comm]
    have hfin : finProdFinEquiv (p, δ) = ⟨p.val * a + δ.val, by
        calc p.val * a + δ.val < p.val * a + a := Nat.add_lt_add_left δ.isLt _
          _ = (p.val + 1) * a := by ring
          _ ≤ P * a := Nat.mul_le_mul_right a p.isLt⟩ := Fin.ext hval
    simp only [c, idx, hfin]
  obtain ⟨cK, hcK⟩ := hextract K (by simp)
  obtain ⟨c1, hc1⟩ := hextract 1 (by simp)
  obtain ⟨c2, hc2⟩ := hextract 2 (by simp)
  -- Helper: evaluate a coefficient table c at (q, α)
  let evalC : (Fin P → Fin a → ℚ) → Fin Q → Fin a → ℚ := fun c q α =>
    ∑ p : Fin P, ∑ δ : Fin a, c p δ * (ε ((q.val * a + α.val) + (p.val * a + δ.val)) : ℚ)
  let wBlk : Fin Q → Fin a → ℚ := fun q α =>
    w ⟨q.val * a + α.val, by
      calc q.val * a + α.val < q.val * a + a := Nat.add_lt_add_left α.isLt _
        _ = (q.val + 1) * a := by ring
        _ ≤ Q * a := Nat.mul_le_mul_right a q.isLt⟩
  -- Clean residue-avoidance wrappers for cK, c1, c2
  have hK_eq : ∀ (q : Fin Q) (α : Fin a),
      α.val ≠ 0 → α.val ≠ 1 → α.val ≠ K + 1 → wBlk q α = evalC cK q α := by
    intro q α h0 h1 hK1
    refine hcK q α ?_ ?_ ?_
    · intro hm; have := α.isLt
      by_cases hlt : α.val + K < a
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · rw [show α.val + K = a * 1 + (α.val + K - a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)] at hm; omega
    · intro hm; have := α.isLt
      by_cases hlt : α.val + K < a
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · rw [show α.val + K = a * 1 + (α.val + K - a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)] at hm; omega
    · intro hm; have := α.isLt
      by_cases hlt : α.val + K < a
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · rw [show α.val + K = a * 1 + (α.val + K - a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)] at hm; omega
  have h1_eq : ∀ (q : Fin Q) (α : Fin a),
      α.val ≠ K - 1 → α.val ≠ K → α.val ≠ 2 * K → wBlk q α = evalC c1 q α := by
    intro q α h1 h2 h3
    refine hc1 q α ?_ ?_ ?_
    · intro hm; have := α.isLt
      have hlt : α.val + 1 < a := by omega
      rw [Nat.mod_eq_of_lt hlt] at hm; omega
    · intro hm; have := α.isLt
      have hlt : α.val + 1 < a := by omega
      rw [Nat.mod_eq_of_lt hlt] at hm; omega
    · intro hm; have := α.isLt
      have hlt : α.val + 1 < a := by omega
      rw [Nat.mod_eq_of_lt hlt] at hm; omega
  have h2_eq : ∀ (q : Fin Q) (α : Fin a),
      α.val ≠ K - 2 → α.val ≠ K - 1 → α.val ≠ 2 * K - 1 → wBlk q α = evalC c2 q α := by
    intro q α h1 h2 h3
    refine hc2 q α ?_ ?_ ?_
    · intro hm; have := α.isLt
      by_cases hlt : α.val + 2 < a
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · rw [show α.val + 2 = a * 1 + (α.val + 2 - a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)] at hm; omega
    · intro hm; have := α.isLt
      by_cases hlt : α.val + 2 < a
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · rw [show α.val + 2 = a * 1 + (α.val + 2 - a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)] at hm; omega
    · intro hm; have := α.isLt
      by_cases hlt : α.val + 2 < a
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · rw [show α.val + 2 = a * 1 + (α.val + 2 - a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)] at hm; omega
  -- Construct the glued difference sequence g_p(δ) for δ < 2K
  let g : Fin P → Fin (2 * K) → ℚ := fun p δ =>
    if δ.val = K - 1 ∨ δ.val = K then
      c1 p ⟨δ.val + 1, by omega⟩ - c1 p ⟨δ.val, by omega⟩
    else
      cK p ⟨δ.val + 1, by omega⟩ - cK p ⟨δ.val, by omega⟩
  -- Construct c_base(p, δ) = ∑_{m < δ} g(p, m)
  let c0 : Fin P → Fin a → ℚ := fun p δ =>
    ∑ m : Fin (2 * K), if m.val < δ.val then g p m else 0
  have hc0_step : ∀ (p : Fin P) (δ : ℕ) (hδ : δ < 2 * K),
      c0 p ⟨δ + 1, by omega⟩ - c0 p ⟨δ, by omega⟩ = g p ⟨δ, hδ⟩ := by
    intro p δ hδ
    dsimp only [c0]
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single ⟨δ, hδ⟩]
    · simp
    · intro m _ hne
      have hnev : m.val ≠ δ := fun h => hne (Fin.ext h)
      by_cases hlt : m.val < δ
      · have hlt1 : m.val < δ + 1 := by omega
        simp [hlt, hlt1]
      · have hlt1 : ¬ (m.val < δ + 1) := by omega
        simp [hlt, hlt1]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Define differences ΔK, Δ1, Δ2 relative to c0
  let ΔK : Fin P → Fin a → ℚ := fun p δ => cK p δ - c0 p δ
  let Δ1 : Fin P → Fin a → ℚ := fun p δ => c1 p δ - c0 p δ
  let Δ2 : Fin P → Fin a → ℚ := fun p δ => c2 p δ - c0 p δ
  -- Linearity of evalC
  have heval_sub : ∀ (x y : Fin P → Fin a → ℚ) (q : Fin Q) (α : Fin a),
      evalC (fun p δ => x p δ - y p δ) q α = evalC x q α - evalC y q α := by
    intro x y q α
    dsimp only [evalC]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  -- Step 1: ΔK is piecewise constant on [0, K-1] and [K+1, 2K]
  have hΔK_step : ∀ (p : Fin P) (δ : ℕ) (hδ : δ < 2 * K),
      δ ≠ K - 1 → δ ≠ K → ΔK p ⟨δ + 1, by omega⟩ = ΔK p ⟨δ, by omega⟩ := by
    intro p δ hδ h1 h2
    dsimp only [ΔK]
    have hs := hc0_step p δ hδ
    have hg : g p ⟨δ, hδ⟩ = cK p ⟨δ + 1, by omega⟩ - cK p ⟨δ, by omega⟩ := by
      dsimp only [g]; simp [h1, h2]
    linarith
  have hΔK_lo : ∀ (p : Fin P) (δ : Fin a), δ.val ≤ K - 1 → ΔK p δ = ΔK p ⟨0, by omega⟩ := by
    intro p δ hle
    obtain ⟨n, hn⟩ := δ
    dsimp only at hle ⊢
    induction n with
    | zero => rfl
    | succ k ih =>
      have hk := hΔK_step p k (by omega) (by omega) (by omega)
      rw [hk, ih (by omega) (by omega)]
  have hΔK_hi : ∀ (p : Fin P) (δ : Fin a), K + 1 ≤ δ.val → ΔK p δ = ΔK p ⟨K + 1, by omega⟩ := by
    intro p δ hge
    obtain ⟨n, hn⟩ := δ
    dsimp only at hge ⊢
    have hdiff : ∀ (d : ℕ) (hd : K + 1 + d < a), ΔK p ⟨K + 1 + d, hd⟩ = ΔK p ⟨K + 1, by omega⟩ := by
      intro d hd
      induction d with
      | zero => rfl
      | succ k ih =>
        have hk := hΔK_step p (K + 1 + k) (by omega) (by omega) (by omega)
        have heq : (⟨K + 1 + (k + 1), hd⟩ : Fin a) = ⟨(K + 1 + k) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, hk, ih (by omega)]
    have heq : (⟨n, hn⟩ : Fin a) = ⟨K + 1 + (n - (K + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]
    exact hdiff (n - (K + 1)) (by omega)
  let AK : ℚ := ∑ p : Fin P, ΔK p ⟨0, by omega⟩
  let BK : ℚ := ∑ p : Fin P, ΔK p ⟨K + 1, by omega⟩
  let C : ℚ := AK + BK
  -- Show wBlk q α - evalC c0 q α = C for all α ∉ {0, 1, K+1}
  have hC_off_FK : ∀ (q : Fin Q) (α : Fin a),
      α.val ≠ 0 → α.val ≠ 1 → α.val ≠ K + 1 → wBlk q α - evalC c0 q α = C := by
    intro q α h0 h1 hK1
    have hαlt := α.isLt
    rw [hK_eq q α h0 h1 hK1, ← heval_sub cK c0 q α]
    change evalC ΔK q α = C
    dsimp only [evalC]
    by_cases hleK : α.val ≤ K
    · rw [pairBalanced_eval_le_K K P hK b ε hpb ΔK q.val α h0 hleK]
      have hdiff0 : ∀ p : Fin P, ΔK p ⟨K + 1 - α.val, by omega⟩ - ΔK p ⟨K - α.val, by omega⟩ = 0 := by
        intro p
        rw [hΔK_lo p ⟨K + 1 - α.val, by omega⟩ (by dsimp; omega),
          hΔK_lo p ⟨K - α.val, by omega⟩ (by dsimp; omega), sub_self]
      have hS1 : ∑ p : Fin P, ΔK p ⟨2 * K + 1 - α.val, by omega⟩ = BK :=
        Finset.sum_congr rfl (fun p _ => hΔK_hi p ⟨2 * K + 1 - α.val, by omega⟩ (by dsimp; omega))
      have hS2 : ∑ p : Fin P, ΔK p ⟨K - α.val, by omega⟩ = AK :=
        Finset.sum_congr rfl (fun p _ => hΔK_lo p ⟨K - α.val, by omega⟩ (by dsimp; omega))
      simp only [hdiff0, zero_mul, Finset.sum_const_zero, add_zero, hS1, hS2, C]
      ring
    · have hgt : K + 2 ≤ α.val := by omega
      rw [pairBalanced_eval_gt_K1 K P hK b ε hpb ΔK q.val α hgt]
      have hdiff0 : ∀ p : Fin P,
          ΔK p ⟨2 * K + 1 + K + 1 - α.val, by omega⟩ - ΔK p ⟨2 * K + 1 + K - α.val, by omega⟩ = 0 := by
        intro p
        rw [hΔK_hi p ⟨2 * K + 1 + K + 1 - α.val, by omega⟩ (by dsimp; omega),
          hΔK_hi p ⟨2 * K + 1 + K - α.val, by omega⟩ (by dsimp; omega), sub_self]
      have hS1 : ∑ p : Fin P, ΔK p ⟨2 * K + 1 - α.val, by omega⟩ = AK :=
        Finset.sum_congr rfl (fun p _ => hΔK_lo p ⟨2 * K + 1 - α.val, by omega⟩ (by dsimp; omega))
      have hS2 : ∑ p : Fin P, ΔK p ⟨2 * K + 1 + K - α.val, by omega⟩ = BK :=
        Finset.sum_congr rfl (fun p _ => hΔK_hi p ⟨2 * K + 1 + K - α.val, by omega⟩ (by dsimp; omega))
      simp only [hdiff0, zero_mul, Finset.sum_const_zero, add_zero, hS1, hS2, C]
  -- Step 2: Δ1 is piecewise constant on [2, K+1] and [K+2, 2K]
  have hΔ1_step_mid : ∀ (p : Fin P) (δ : ℕ) (hδ : 2 ≤ δ ∧ δ ≤ K),
      Δ1 p ⟨δ + 1, by omega⟩ = Δ1 p ⟨δ, by omega⟩ := by
    intro p δ hδ
    by_cases hspecial : δ = K - 1 ∨ δ = K
    · dsimp only [Δ1]
      have hs := hc0_step p δ (by omega)
      have hg : g p ⟨δ, by omega⟩ = c1 p ⟨δ + 1, by omega⟩ - c1 p ⟨δ, by omega⟩ := by
        dsimp only [g]; simp [hspecial]
      linarith
    · -- α = K - δ ∈ {2, ..., K - 2} avoids both F_K and F_1
      let α : Fin a := ⟨K - δ, by omega⟩
      have hzero : ∀ q : Fin Q, evalC (fun p' δ' => c1 p' δ' - cK p' δ') q α = 0 := by
        intro q
        rw [heval_sub, ← h1_eq q α (by dsimp [α]; omega) (by dsimp [α]; omega) (by dsimp [α]; omega),
          ← hK_eq q α (by dsimp [α]; omega) (by dsimp [α]; omega) (by dsimp [α]; omega), sub_self]
      have hnd := hND0
        ((∑ p' : Fin P, (c1 p' ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩ -
            cK p' ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩)) +
         (∑ p' : Fin P, (c1 p' ⟨K - α.val, by dsimp [α]; omega⟩ -
            cK p' ⟨K - α.val, by dsimp [α]; omega⟩)))
        (fun p' => (c1 p' ⟨K + 1 - α.val, by dsimp [α]; omega⟩ -
            cK p' ⟨K + 1 - α.val, by dsimp [α]; omega⟩) -
          (c1 p' ⟨K - α.val, by dsimp [α]; omega⟩ - cK p' ⟨K - α.val, by dsimp [α]; omega⟩))
        (fun q => by
          have hq0 := hzero q
          dsimp only [evalC] at hq0
          rw [pairBalanced_eval_le_K K P hK b ε hpb (fun p' δ' => c1 p' δ' - cK p' δ') q.val α
            (by dsimp [α]; omega) (by dsimp [α]; omega)] at hq0
          exact hq0)
      have hp := hnd.2 p
      have heq1 : (⟨K + 1 - α.val, by dsimp [α]; omega⟩ : Fin a) = ⟨δ + 1, by omega⟩ :=
        Fin.ext (by dsimp [α]; omega)
      have heq2 : (⟨K - α.val, by dsimp [α]; omega⟩ : Fin a) = ⟨δ, by omega⟩ :=
        Fin.ext (by dsimp [α]; omega)
      rw [heq1, heq2] at hp
      have hs := hc0_step p δ (by omega)
      have hg : g p ⟨δ, by omega⟩ = cK p ⟨δ + 1, by omega⟩ - cK p ⟨δ, by omega⟩ := by
        dsimp only [g]; simp [hspecial]
      dsimp only [Δ1]
      linarith
  have hΔ1_step_hi : ∀ (p : Fin P) (δ : ℕ) (hδ : K + 2 ≤ δ ∧ δ < 2 * K),
      Δ1 p ⟨δ + 1, by omega⟩ = Δ1 p ⟨δ, by omega⟩ := by
    intro p δ hδ
    -- α = a + K - δ ∈ {K + 2, ..., 2K - 1} avoids both F_K and F_1
    let α : Fin a := ⟨2 * K + 1 + K - δ, by omega⟩
    have hzero : ∀ q : Fin Q, evalC (fun p' δ' => c1 p' δ' - cK p' δ') q α = 0 := by
      intro q
      rw [heval_sub, ← h1_eq q α (by dsimp [α]; omega) (by dsimp [α]; omega) (by dsimp [α]; omega),
        ← hK_eq q α (by dsimp [α]; omega) (by dsimp [α]; omega) (by dsimp [α]; omega), sub_self]
    have hnd := hND1
      ((∑ p' : Fin P, (c1 p' ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩ -
          cK p' ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩)) +
       (∑ p' : Fin P, (c1 p' ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩ -
          cK p' ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩)))
      (fun p' => (c1 p' ⟨2 * K + 1 + K + 1 - α.val, by dsimp [α]; omega⟩ -
          cK p' ⟨2 * K + 1 + K + 1 - α.val, by dsimp [α]; omega⟩) -
        (c1 p' ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩ -
          cK p' ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩))
      (fun q => by
        have hq0 := hzero q
        dsimp only [evalC] at hq0
        rw [pairBalanced_eval_gt_K1 K P hK b ε hpb (fun p' δ' => c1 p' δ' - cK p' δ') q.val α
          (by dsimp [α]; omega)] at hq0
        exact hq0)
    have hp := hnd.2 p
    have heq1 : (⟨2 * K + 1 + K + 1 - α.val, by dsimp [α]; omega⟩ : Fin a) = ⟨δ + 1, by omega⟩ :=
      Fin.ext (by dsimp [α]; omega)
    have heq2 : (⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩ : Fin a) = ⟨δ, by omega⟩ :=
      Fin.ext (by dsimp [α]; omega)
    rw [heq1, heq2] at hp
    have hs := hc0_step p δ (by omega)
    have hg : g p ⟨δ, by omega⟩ = cK p ⟨δ + 1, by omega⟩ - cK p ⟨δ, by omega⟩ := by
      dsimp only [g]; simp [show ¬ (δ = K - 1 ∨ δ = K) by omega]
    dsimp only [Δ1]
    linarith
  have hΔ1_mid : ∀ (p : Fin P) (δ : Fin a), 2 ≤ δ.val → δ.val ≤ K + 1 →
      Δ1 p δ = Δ1 p ⟨2, by omega⟩ := by
    intro p δ hlo hhi
    obtain ⟨n, hn⟩ := δ
    dsimp only at hlo hhi ⊢
    have hdiff : ∀ (d : ℕ) (hd : 2 + d ≤ K + 1), Δ1 p ⟨2 + d, by omega⟩ = Δ1 p ⟨2, by omega⟩ := by
      intro d hd
      induction d with
      | zero => rfl
      | succ k ih =>
        have hk := hΔ1_step_mid p (2 + k) (by omega)
        have heq : (⟨2 + (k + 1), by omega⟩ : Fin a) = ⟨(2 + k) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, hk, ih (by omega)]
    have heq : (⟨n, hn⟩ : Fin a) = ⟨2 + (n - 2), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]
    exact hdiff (n - 2) (by omega)
  have hΔ1_hi : ∀ (p : Fin P) (δ : Fin a), K + 2 ≤ δ.val →
      Δ1 p δ = Δ1 p ⟨2 * K, by omega⟩ := by
    intro p δ hlo
    obtain ⟨n, hn⟩ := δ
    dsimp only at hlo ⊢
    have hdiff : ∀ (d : ℕ) (hd : K + 2 + d < a), Δ1 p ⟨K + 2 + d, hd⟩ = Δ1 p ⟨K + 2, by omega⟩ := by
      intro d hd
      induction d with
      | zero => rfl
      | succ k ih =>
        have hk := hΔ1_step_hi p (K + 2 + k) (by omega)
        have heq : (⟨K + 2 + (k + 1), hd⟩ : Fin a) = ⟨(K + 2 + k) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, hk, ih (by omega)]
    have h1 : Δ1 p ⟨n, hn⟩ = Δ1 p ⟨K + 2, by omega⟩ := by
      have heq : (⟨n, hn⟩ : Fin a) = ⟨K + 2 + (n - (K + 2)), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hdiff (n - (K + 2)) (by omega)
    have h2 : Δ1 p ⟨2 * K, by omega⟩ = Δ1 p ⟨K + 2, by omega⟩ := by
      have heq : (⟨2 * K, by omega⟩ : Fin a) = ⟨K + 2 + (2 * K - (K + 2)), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq]; exact hdiff (2 * K - (K + 2)) (by omega)
    rw [h1, h2]
  let A1 : Fin P → ℚ := fun p => Δ1 p ⟨0, by omega⟩
  let M1 : ℚ := ∑ p : Fin P, Δ1 p ⟨2, by omega⟩
  let B1 : Fin P → ℚ := fun p => Δ1 p ⟨2 * K, by omega⟩
  -- Compare at α = K + 2 (∉ F_K, ∉ F_1) to get M1 + ∑ B1 = C
  have hM1B1 : M1 + ∑ p : Fin P, B1 p = C := by
    let α : Fin a := ⟨K + 2, by omega⟩
    have hconst : ∀ q : Fin Q, evalC Δ1 q α = C := by
      intro q
      rw [heval_sub, ← h1_eq q α (by dsimp [α]; omega) (by dsimp [α]; omega) (by dsimp [α]; omega)]
      exact hC_off_FK q α (by dsimp [α]; omega) (by dsimp [α]; omega) (by dsimp [α]; omega)
    have hnd := hND1
      (((∑ p : Fin P, Δ1 p ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩) +
        (∑ p : Fin P, Δ1 p ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩)) - C)
      (fun p => Δ1 p ⟨2 * K + 1 + K + 1 - α.val, by dsimp [α]; omega⟩ -
        Δ1 p ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩)
      (fun q => by
        have hq := hconst q
        dsimp only [evalC] at hq
        rw [pairBalanced_eval_gt_K1 K P hK b ε hpb Δ1 q.val α (by dsimp [α]; omega)] at hq
        linarith)
    have h0 := hnd.1
    have hS1 : ∑ p : Fin P, Δ1 p ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩ = M1 :=
      Finset.sum_congr rfl (fun p _ => hΔ1_mid p ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩
        (by dsimp [α]; omega) (by dsimp [α]; omega))
    have hS2 : ∑ p : Fin P, Δ1 p ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩ = ∑ p : Fin P, B1 p :=
      Finset.sum_congr rfl (fun p _ => hΔ1_hi p ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩
        (by dsimp [α]; omega))
    rw [hS1, hS2] at h0
    linarith
  -- Evaluate wBlk - evalC c0 at α = 1 (using c1)
  have hC_at_1 : ∀ q : Fin Q, wBlk q ⟨1, by omega⟩ - evalC c0 q ⟨1, by omega⟩ = C := by
    intro q
    rw [h1_eq q ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), ← heval_sub c1 c0]
    change evalC Δ1 q ⟨1, by omega⟩ = C
    dsimp only [evalC]
    rw [pairBalanced_eval_le_K K P hK b ε hpb Δ1 q.val ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    have hdiff0 : ∀ p : Fin P, Δ1 p ⟨K + 1 - 1, by omega⟩ - Δ1 p ⟨K - 1, by omega⟩ = 0 := by
      intro p
      rw [hΔ1_mid p ⟨K + 1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        hΔ1_mid p ⟨K - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega), sub_self]
    have hS1 : ∑ p : Fin P, Δ1 p ⟨2 * K + 1 - 1, by omega⟩ = ∑ p : Fin P, B1 p :=
      Finset.sum_congr rfl (fun p _ => hΔ1_hi p ⟨2 * K + 1 - 1, by omega⟩ (by dsimp; omega))
    have hS2 : ∑ p : Fin P, Δ1 p ⟨K - 1, by omega⟩ = M1 :=
      Finset.sum_congr rfl (fun p _ => hΔ1_mid p ⟨K - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    simp only [hdiff0, zero_mul, Finset.sum_const_zero, add_zero, hS1, hS2]
    linarith [hM1B1]
  -- Evaluate wBlk - evalC c0 at α = 0 (using c1)
  have h0_from_1 : ∀ q : Fin Q,
      wBlk q ⟨0, by omega⟩ - evalC c0 q ⟨0, by omega⟩ = (∑ p : Fin P, A1 p) + M1 := by
    intro q
    rw [h1_eq q ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), ← heval_sub c1 c0]
    change evalC Δ1 q ⟨0, by omega⟩ = (∑ p : Fin P, A1 p) + M1
    dsimp only [evalC]
    rw [pairBalanced_eval_zero K P hK b ε hpb Δ1 q.val]
    have hdiff0 : ∀ p : Fin P, Δ1 p ⟨K + 1, by omega⟩ - Δ1 p ⟨K, by omega⟩ = 0 := by
      intro p
      rw [hΔ1_mid p ⟨K + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        hΔ1_mid p ⟨K, by omega⟩ (by dsimp; omega) (by dsimp; omega), sub_self]
    have hS2 : ∑ p : Fin P, Δ1 p ⟨K, by omega⟩ = M1 :=
      Finset.sum_congr rfl (fun p _ => hΔ1_mid p ⟨K, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    simp only [hdiff0, zero_mul, Finset.sum_const_zero, add_zero, hS2, A1]
  -- Evaluate wBlk - evalC c0 at α = K + 1 (using c1)
  have hK1_from_1 : ∀ q : Fin Q,
      wBlk q ⟨K + 1, by omega⟩ - evalC c0 q ⟨K + 1, by omega⟩ =
        C + (∑ p : Fin P, A1 p * (b (q.val + p.val) : ℚ)) -
          (∑ p : Fin P, B1 p * (b (q.val + p.val + 1) : ℚ)) := by
    intro q
    rw [h1_eq q ⟨K + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), ← heval_sub c1 c0]
    change evalC Δ1 q ⟨K + 1, by omega⟩ = _
    dsimp only [evalC]
    rw [pairBalanced_eval_K1 K P hK b ε hpb Δ1 q.val]
    have hS1 : ∑ p : Fin P, Δ1 p ⟨K, by omega⟩ = M1 :=
      Finset.sum_congr rfl (fun p _ => hΔ1_mid p ⟨K, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    rw [hS1]
    change M1 + (∑ p : Fin P, B1 p) + _ - _ = _
    rw [hM1B1]
  -- Step 3: Window β = 2 at α = 0 and α = K proves ∑ A1 = ∑ B1!
  have hsum_A1_B1 : ∑ p : Fin P, A1 p = ∑ p : Fin P, B1 p := by
    -- At α = 0 (∉ F_2, ∉ F_1): evalC Δ2 q 0 = ∑ A1 + M1
    have h2_at_0 : ∀ q : Fin Q, evalC Δ2 q ⟨0, by omega⟩ = (∑ p : Fin P, A1 p) + M1 := by
      intro q
      rw [heval_sub, ← h2_eq q ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      exact h0_from_1 q
    have hnd0 := hND0
      (((∑ p : Fin P, Δ2 p ⟨0, by omega⟩) + (∑ p : Fin P, Δ2 p ⟨K, by omega⟩)) -
        ((∑ p : Fin P, A1 p) + M1))
      (fun p => Δ2 p ⟨K + 1, by omega⟩ - Δ2 p ⟨K, by omega⟩)
      (fun q => by
        have hq := h2_at_0 q
        dsimp only [evalC] at hq
        rw [pairBalanced_eval_zero K P hK b ε hpb Δ2 q.val] at hq
        linarith)
    -- At α = K (∉ F_2, ∉ F_K): evalC Δ2 q K = C
    have h2_at_K : ∀ q : Fin Q, evalC Δ2 q ⟨K, by omega⟩ = C := by
      intro q
      rw [heval_sub, ← h2_eq q ⟨K, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      exact hC_off_FK q ⟨K, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    have hndK := hND0
      (((∑ p : Fin P, Δ2 p ⟨2 * K + 1 - K, by omega⟩) + (∑ p : Fin P, Δ2 p ⟨K - K, by omega⟩)) - C)
      (fun p => Δ2 p ⟨K + 1 - K, by omega⟩ - Δ2 p ⟨K - K, by omega⟩)
      (fun q => by
        have hq := h2_at_K q
        dsimp only [evalC] at hq
        rw [pairBalanced_eval_le_K K P hK b ε hpb Δ2 q.val ⟨K, by omega⟩ (by dsimp; omega) (by dsimp; omega)] at hq
        linarith)
    have hS2_eq : ∑ p : Fin P, Δ2 p ⟨K + 1, by omega⟩ = ∑ p : Fin P, Δ2 p ⟨K, by omega⟩ := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hp := hnd0.2 p
      linarith
    have hidx1 : (⟨2 * K + 1 - K, by omega⟩ : Fin a) = ⟨K + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx0 : (⟨K - K, by omega⟩ : Fin a) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hK_const := hndK.1
    rw [hidx1, hidx0, hS2_eq] at hK_const
    linarith [hnd0.1, hK_const, hM1B1]
  -- Step 4: Telescoping shift c* p δ = c0 p δ + t p and lam = C - 2 * ∑ t p
  let t : Fin P → ℚ := fun p =>
    (∑ r ∈ Finset.univ.filter (fun r : Fin P => r.val ≤ p.val), A1 r) -
    (∑ r ∈ Finset.univ.filter (fun r : Fin P => r.val < p.val), B1 r)
  let c_star : Fin P → Fin a → ℚ := fun p δ => c0 p δ + t p
  let lam : ℚ := C - 2 * ∑ p : Fin P, t p
  -- Flatten c_star to Fin (P * a) → ℚ
  let c_flat : Fin (P * a) → ℚ := fun j =>
    c_star ⟨j.val / a, Nat.div_lt_of_lt_mul (mul_comm P a ▸ j.isLt)⟩
      ⟨j.val % a, Nat.mod_lt _ ha_pos⟩
  refine ⟨c_flat, lam, ?_⟩
  intro i
  let q : Fin Q := ⟨i.val / a, Nat.div_lt_of_lt_mul (mul_comm Q a ▸ i.isLt)⟩
  let α : Fin a := ⟨i.val % a, Nat.mod_lt _ ha_pos⟩
  have hi_eq : i = ⟨q.val * a + α.val, by
      calc q.val * a + α.val < q.val * a + a := Nat.add_lt_add_left α.isLt _
        _ = (q.val + 1) * a := by ring
        _ ≤ Q * a := Nat.mul_le_mul_right a q.isLt⟩ := by
    apply Fin.ext
    dsimp only [q, α]
    have h := Nat.div_add_mod i.val a
    rw [mul_comm] at h
    exact h.symm
  have hsum_flat : ∑ j : Fin (P * a), c_flat j * (ε (i.val + j.val) : ℚ) = evalC c_star q α := by
    rw [← (finProdFinEquiv (m := P) (n := a)).sum_comp, Fintype.sum_prod_type]
    dsimp only [evalC]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun δ _ => ?_))
    have hval : (finProdFinEquiv (p, δ)).val = p.val * a + δ.val := by
      simp [finProdFinEquiv, add_comm, mul_comm]
    have hdiv : (p.val * a + δ.val) / a = p.val := by
      rw [Nat.mul_comm p.val a, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt δ.isLt, add_zero]
    have hmod : (p.val * a + δ.val) % a = δ.val := by
      rw [Nat.mul_comm p.val a, Nat.mul_add_mod, Nat.mod_eq_of_lt δ.isLt]
    have hcflat_eq : c_flat (finProdFinEquiv (p, δ)) = c_star p δ := by
      simp only [c_flat, hval, hdiv, hmod, Fin.eta]
    have hival : i.val = q.val * a + α.val := congr_arg Fin.val hi_eq
    rw [hcflat_eq, hval, hival]
  rw [hsum_flat]
  have hwi : w i = wBlk q α := by dsimp only [wBlk]; congr 1
  rw [hwi]
  -- Evaluate evalC c_star q α = evalC c0 q α + evalC (fun p _ => t p) q α
  have hadd : evalC c_star q α = evalC c0 q α + evalC (fun p _ => t p) q α := by
    dsimp only [evalC, c_star]
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hadd]
  have het' : evalC (fun p _ => t p) q α =
      if α.val = K + 1 then
        2 * (∑ p : Fin P, t p) +
        (∑ p : Fin P, t p * (b (q.val + p.val) : ℚ)) -
        (∑ p : Fin P, t p * (b (q.val + p.val + 1) : ℚ))
      else 2 * (∑ p : Fin P, t p) := by
    dsimp only [evalC]
    by_cases h0 : α.val = 0
    · simp only [h0, show (0 : ℕ) ≠ K + 1 by omega, ↓reduceIte]
      rw [pairBalanced_eval_zero K P hK b ε hpb (fun p _ => t p) q.val]
      simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero]; ring
    · by_cases hleK : α.val ≤ K
      · simp only [show α.val ≠ K + 1 by omega, ↓reduceIte]
        rw [pairBalanced_eval_le_K K P hK b ε hpb (fun p _ => t p) q.val α h0 hleK]
        simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero]; ring
      · by_cases hK1 : α.val = K + 1
        · simp only [hK1, ↓reduceIte]
          rw [pairBalanced_eval_K1 K P hK b ε hpb (fun p _ => t p) q.val]
          ring
        · simp only [hK1, ↓reduceIte]
          rw [pairBalanced_eval_gt_K1 K P hK b ε hpb (fun p _ => t p) q.val α (by omega)]
          simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero]; ring
  rw [het']
  by_cases hK1 : α.val = K + 1
  · simp only [hK1, ↓reduceIte]
    have hα_eq : α = ⟨K + 1, by omega⟩ := Fin.ext hK1
    rw [hα_eq]
    have htele := telescoping_diff_sum A1 B1 (fun m => (b (q.val + m) : ℚ)) hsum_A1_B1
    simp only [← Nat.add_assoc] at htele
    have htele' : (∑ p : Fin P, t p * (b (q.val + p.val) : ℚ)) -
        (∑ p : Fin P, t p * (b (q.val + p.val + 1) : ℚ)) =
        (∑ p : Fin P, A1 p * (b (q.val + p.val) : ℚ)) -
        (∑ p : Fin P, B1 p * (b (q.val + p.val + 1) : ℚ)) := by
      rw [← htele, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    have hk1 := hK1_from_1 q
    dsimp only [lam]
    linarith
  · simp only [hK1, ↓reduceIte]
    have hC_eq : wBlk q α - evalC c0 q α = C := by
      by_cases h0 : α.val = 0
      · have hα_eq : α = ⟨0, by omega⟩ := Fin.ext h0
        rw [hα_eq, h0_from_1 q, hsum_A1_B1]
        linarith [hM1B1]
      · by_cases h1 : α.val = 1
        · have hα_eq : α = ⟨1, by omega⟩ := Fin.ext h1
          rw [hα_eq, hC_at_1 q]
        · exact hC_off_FK q α h0 h1 hK1
    dsimp only [lam]
    linarith



/-! ## Priority 1 (Blueprint A): Unconditional Pair-Balanced Sliding-Window Leash (Corollary 4.2) -/

/-- **Corollary 4.2 (`unconditional_pair_balanced_sliding_window_leash`):**
For EVERY positive integer pair-balanced `3/2`-orbit (`K ≥ 3`, `y 0 ≥ 1`,
`2 y (t + 1) = 3 y t + ε t`, `IsPairBalanced K b ε`) and EVERY `N : ℕ`, there exist
`P ≥ N`, `Q = P + 3`, and `d` such that:
1. `(hankelMat ε d).det ≠ 0`,
2. `(augmentedBitHankel b P (P + 3) 0).rank = P + 1` and
   `(augmentedBitHankel b P (P + 3) 1).rank = P + 1` (both `(ND)` conditions hold unconditionally),
3. `1_{Qa} ∉ rowspace(W_{Pa, Qa})` AND `1_{Qa} ⊥ V_β` for `β ∈ {K, 1, 2}` (exact codimension `1`),
4. `∃ β ∈ ({K, 1, 2} : Finset ℕ), ∃ v : Fin ((P + 3) * (2 * K + 1)) → ℚ` with
   `v ∈ V_β ⊆ ker(W_{Pa, Qa})`, `∑ i, v i = 0`, and `∑ i, v i * (y i : ℚ) ≠ 0`. -/
theorem unconditional_pair_balanced_sliding_window_leash (K : ℕ) (hK : 3 ≤ K)
    (y b ε : ℕ → ℕ)
    (hy0 : 1 ≤ y 0)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hpb : IsPairBalanced K b ε)
    (N : ℕ) :
    ∃ (P d : ℕ),
      N ≤ P ∧
      (hankelMat ε d).det ≠ 0 ∧
      (augmentedBitHankel b P (P + 3) 0).rank = P + 1 ∧
      (augmentedBitHankel b P (P + 3) 1).rank = P + 1 ∧
      (¬ ∃ c : Fin (P * (2 * K + 1)) → ℚ,
          ∀ i : Fin ((P + 3) * (2 * K + 1)),
            (1 : ℚ) = ∑ j : Fin (P * (2 * K + 1)), c j * (ε (i.val + j.val) : ℚ)) ∧
      (∀ β ∈ ({K, 1, 2} : Finset ℕ),
        ∀ v : Fin ((P + 3) * (2 * K + 1)) → ℚ,
          (∀ i : Fin ((P + 3) * (2 * K + 1)), ε (i.val + β) ≠ 0 → v i = 0) →
          (∀ j : Fin (P * (2 * K + 1)),
            ∑ i : Fin ((P + 3) * (2 * K + 1)), v i * (ε (i.val + j.val) : ℚ) = 0) →
          ∑ i : Fin ((P + 3) * (2 * K + 1)), v i = 0) ∧
      (∃ β ∈ ({K, 1, 2} : Finset ℕ),
        ∃ v : Fin ((P + 3) * (2 * K + 1)) → ℚ,
          (∀ i : Fin ((P + 3) * (2 * K + 1)), ε (i.val + β) ≠ 0 → v i = 0) ∧
          (∀ j : Fin (P * (2 * K + 1)),
            ∑ i : Fin ((P + 3) * (2 * K + 1)), v i * (ε (i.val + j.val) : ℚ) = 0) ∧
          ∑ i : Fin ((P + 3) * (2 * K + 1)), v i = 0 ∧
          ∑ i : Fin ((P + 3) * (2 * K + 1)), v i * (y i.val : ℚ) ≠ 0) := by
  let a := 2 * K + 1
  have ha : a = 2 * K + 1 := rfl
  have ha_pos : 0 < a := by omega
  have hK1 : 1 ≤ K := by omega
  -- Pair-balanced implies ε n ≤ 1 for all n
  have heps_le : ∀ n, ε n ≤ 1 := by
    intro n
    have hdiv : n = (n / a) * a + n % a := by
      have h := Nat.div_add_mod n a; rw [mul_comm] at h; exact h.symm
    rw [hdiv]
    change ε ((n / a) * (2 * K + 1) + n % a) ≤ 1
    rw [hpb.2 (n / a) (n % a) (Nat.mod_lt n ha_pos)]
    have hb := hpb.1 (n / a)
    split_ifs <;> omega
  -- Obtain a nonsingular square Hankel minor of size d ≥ (max N 2 + 1) * a + 1
  obtain ⟨d, hd_ge, hdet⟩ :=
    orbit_infinitely_many_nonsingular_hankel y ε heps_le hrec hy0 ((max N 2 + 1) * a + 1)
  -- Set m = (d - 1) / a, P = m - 1, Q = P + 3
  set m := (d - 1) / a
  have hm_ge : max N 2 + 1 ≤ m := by
    have h1 : (max N 2 + 1) * a ≤ d - 1 := by omega
    exact (Nat.le_div_iff_mul_le ha_pos).mpr h1
  set P := m - 1
  have hP_ge_N : N ≤ P := by omega
  have hP_ge2 : 2 ≤ P := by omega
  have hm_eq : m = P + 1 := by omega
  -- Key scale alignment: (P + 1) * a < d ≤ (P + 2) * a = (Q - 1) * a
  have hP1_lt : (P + 1) * a < d := by
    have h1 : m * a ≤ d - 1 := by
      rw [mul_comm]
      exact Nat.mul_div_le (d - 1) a
    rw [hm_eq] at h1
    omega
  have hP0_lt : (P + 0) * a < d := by
    have h1 : (P + 0) * a ≤ (P + 1) * a := Nat.mul_le_mul_right a (by omega)
    omega
  have hd_le : d ≤ (P + 3 - 1) * a := by
    have h1 : d - 1 < (m + 1) * a := by
      have hdiv : a * m + (d - 1) % a = d - 1 := Nat.div_add_mod (d - 1) a
      have hmod := Nat.mod_lt (d - 1) ha_pos
      have hmul : (m + 1) * a = a * m + a := by ring
      omega
    have heq : P + 3 - 1 = m + 1 := by omega
    rw [heq]
    omega
  -- 1. Unconditional (ND) at shifts 0 and 1
  have hND0 : (augmentedBitHankel b P (P + 3) 0).rank = P + 1 :=
    nonsingular_hankel_imp_augmentedBitHankel_rank K P (P + 3) 0 d hK1 b ε hpb hdet hP0_lt hd_le
  have hND1 : (augmentedBitHankel b P (P + 3) 1).rank = P + 1 :=
    nonsingular_hankel_imp_augmentedBitHankel_rank K P (P + 3) 1 d hK1 b ε hpb hdet hP1_lt hd_le
  -- 2. Exact codimension 1: 1_{Qa} ∉ rowspace and 1_{Qa} ⊥ V_β
  have hnot_ones : ¬ ∃ c : Fin (P * (2 * K + 1)) → ℚ,
      ∀ i : Fin ((P + 3) * (2 * K + 1)),
        (1 : ℚ) = ∑ j : Fin (P * (2 * K + 1)), c j * (ε (i.val + j.val) : ℚ) :=
    pair_balanced_ones_not_in_rowspace_of_ND K P (P + 3) hK1 b ε hpb hND0 hND1
  have hPa_ge : (2 * K + 1) + K ≤ P * (2 * K + 1) := by
    have h1 : 2 * (2 * K + 1) ≤ P * (2 * K + 1) := Nat.mul_le_mul_right (2 * K + 1) hP_ge2
    omega
  have hones_perp : ∀ β ∈ ({K, 1, 2} : Finset ℕ),
      ∀ v : Fin ((P + 3) * (2 * K + 1)) → ℚ,
        (∀ i : Fin ((P + 3) * (2 * K + 1)), ε (i.val + β) ≠ 0 → v i = 0) →
        (∀ j : Fin (P * (2 * K + 1)),
          ∑ i : Fin ((P + 3) * (2 * K + 1)), v i * (ε (i.val + j.val) : ℚ) = 0) →
        ∑ i : Fin ((P + 3) * (2 * K + 1)), v i = 0 := by
    intro β hβ v hsupp hker
    have hβ_lt : β < 2 * K + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
      rcases hβ with rfl | rfl | rfl <;> omega
    exact pair_balanced_ones_perp_V_beta K P (P + 3) β hK1 b ε hpb hβ_lt hPa_ge v hsupp hker
  -- 3. Nonzero sliding-window leash witness v ∈ V_β with ∑ v_i = 0 and ∑ v_i * y_i ≠ 0
  have hwitness : ∃ β ∈ ({K, 1, 2} : Finset ℕ),
      ∃ v : Fin ((P + 3) * (2 * K + 1)) → ℚ,
        (∀ i : Fin ((P + 3) * (2 * K + 1)), ε (i.val + β) ≠ 0 → v i = 0) ∧
        (∀ j : Fin (P * (2 * K + 1)),
          ∑ i : Fin ((P + 3) * (2 * K + 1)), v i * (ε (i.val + j.val) : ℚ) = 0) ∧
        ∑ i : Fin ((P + 3) * (2 * K + 1)), v i = 0 ∧
        ∑ i : Fin ((P + 3) * (2 * K + 1)), v i * (y i.val : ℚ) ≠ 0 := by
    by_contra hall
    push Not at hall
    -- Every v ∈ V_β (β ∈ {K, 1, 2}) annihilates y
    have hy_perp : ∀ β ∈ ({K, 1, 2} : Finset ℕ),
        ∀ v : Fin ((P + 3) * (2 * K + 1)) → ℚ,
          (∀ i : Fin ((P + 3) * (2 * K + 1)), ε (i.val + β) ≠ 0 → v i = 0) →
          (∀ j : Fin (P * (2 * K + 1)),
            ∑ i : Fin ((P + 3) * (2 * K + 1)), v i * (ε (i.val + j.val) : ℚ) = 0) →
          ∑ i : Fin ((P + 3) * (2 * K + 1)), v i * (y i.val : ℚ) = 0 := by
      intro β hβ v hsupp hker
      exact hall β hβ v hsupp hker (hones_perp β hβ v hsupp hker)
    -- By Theorem 2 (pair_balanced_codim_le_one), y ∈ rowspace(W_{Pa, Qa}) + ℚ · 1_{Qa}
    obtain ⟨c, lam, hc⟩ := pair_balanced_codim_le_one K P (P + 3) hK b ε hpb
      (fun γ mu hlin => augmentedBitHankel_rank_imp_indep b P (P + 3) 0 hND0 γ mu
        (fun q => by simpa only [Nat.add_zero] using hlin q))
      (fun γ mu hlin => augmentedBitHankel_rank_imp_indep b P (P + 3) 1 hND1 γ mu hlin)
      (fun i => (y i.val : ℚ)) hy_perp
    -- Contradicts Theorem 3C (codim_one_rowspace_impossible_at_nonsingular_minor) at scale d
    let α_fn : ℕ → ℚ := fun j => if h : j < P * a then c ⟨j, h⟩ else 0
    have hL_ge1 : 1 ≤ P * a := by
      have : 2 * a ≤ P * a := Nat.mul_le_mul_right a hP_ge2
      omega
    have hLd : P * a + 2 ≤ d := by
      have : (P + 1) * a = P * a + a := by ring
      omega
    have hdr : d ≤ (P + 3) * a - 2 := by
      have : (P + 3) * a = (P + 3 - 1) * a + a := by
        have h1 : P + 3 - 1 + 1 = P + 3 := by omega
        calc (P + 3) * a = (P + 3 - 1 + 1) * a := by rw [h1]
          _ = (P + 3 - 1) * a + a := by ring
      omega
    refine codim_one_rowspace_impossible_at_nonsingular_minor y ε hrec (P * a) d ((P + 3) * a)
      hL_ge1 hLd hdr hdet ⟨lam, α_fn, fun i hi => ?_⟩
    have hci := hc ⟨i, hi⟩
    dsimp only at hci
    rw [hci]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun j => α_fn j * (ε (i + j) : ℚ)) (P * a)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [α_fn]
  exact ⟨P, d, hP_ge_N, hdet, hND0, hND1, hnot_ones, hones_perp, hwitness⟩

#print axioms nonsingular_hankel_imp_pair_balanced_indep
#print axioms nonsingular_hankel_imp_augmentedBitHankel_rank
#print axioms pair_balanced_ones_not_in_rowspace_of_ND
#print axioms pair_balanced_ones_perp_V_beta
#print axioms ones_not_in_rowspace_of_ND_q
#print axioms q_band_four_cut_exact_cut_set
#print axioms q_band_four_cut_bridged_by_zero
#print axioms unconditional_pair_balanced_sliding_window_leash

end UnconditionalLeashAndGeneralQTheorems
