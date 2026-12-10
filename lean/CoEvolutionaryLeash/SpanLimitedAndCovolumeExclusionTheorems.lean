import Mathlib

/-!
# GA-1 Span-Limited Short-Vector Exclusion, Weight-≤4 All-Span Exclusion, Quotient Height & Exact Covolume Exclusion Theorems (Module #52)

Kernel-verified Lean 4 formalization of the four Round 12 breakthroughs for Benchmark B
(`2 y_{t+1} = 3 y_t + ε_t`, `ε_t ≤ 1`, `1 ≤ y_0`):

1. **Section 1 — Theorem A (`span_limited_short_vector_exclusion`):**
   100% analysis-free finite proof that any nonzero short kernel vector `v : Fin (r + 1) → ℤ`
   (`|v j| ≤ B`) in `ker(W_{L, r+1}^{(a)})` satisfying the dominance bound
   `3 * B * (3/2)^(a + r) * (y 0 + 1) < 2^L`, the span-vs-horizon bound
   `2^r * r * B ≤ y 0 * (3/2)^(a + L)`, and non-vanishing `∃ m < L + r, ε (a + m) ≠ 0`
   is impossible (`False`). Uses finite remainder expansion, `2^r * P_v(3/2) ∈ ℤ`, exact `(2X - 3)`
   divisibility over `ℤ`, global `ℓ_∞` contraction, summation by parts, and strong induction on `r`.

2. **Section 2 — Bonus Theorem (`weight_le_four_Z0_zero_span_le_eight` & `weight_le_four_all_span_exclusion`):**
   - Any nonzero `{-1, 0, 1}` vector `v : Fin M → ℤ` of Hamming weight `≤ 4` with `Z_0(v) = 0`
     has sharp support span `i_max - i_min ≤ 8`.
   - Combined with Theorem A, under `3 * (3/2)^(M - 1) * (y 0 + 1) < 2^L`, `19 ≤ L`, and
     window non-vanishing, NO nonzero `{-1, 0, 1}` vector of Hamming weight `≤ 4` can lie in
     `ker(W_{L, M})` regardless of span.

3. **Section 3 — Theorem B1 (`quotient_Q_LM_H32_height_lower_bound`):**
   Exact `ℤ`-saturation `D(ker(W_{L+1, M-1})) = H_{3/2} ∩ ker(Z_0)` and sharp `ℓ_∞` & `ℓ_2`
   height lower bounds for any `v ∈ ker(W_{L, M}) ∩ H_{3/2} \ D(ker(W_{L+1, M-1}))`:
   - `2^L ≤ (∑ ε_j) * B ≤ (M - 1) * B`
   - `2^(2 * L) ≤ (∑ ε_j) * ∑ v_i^2` (via the exact algebraic identity `‖Du‖_2^2 ≥ ‖u‖_2^2`).

4. **Section 4 — Theorem C (`covolume_exclusion_theorem`, `orthogonal_lattice_gram_det_le`,
   & `gram_det_covolume_exclusion`):**
   Exact covolume exclusion (zero Minkowski, zero `d^{d/2}` overhead) via unimodular Euclidean
   reduction + Schur complement + Cauchy–Schwarz:
   - `5 * 2^(2 * L) < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * det(B * Bᵀ)` for any `d` linearly
     independent rows `B` in `ker(W_{L, M})` not all in `ker(Z_0)`.
   - Exact orthogonal-lattice Gram determinant identity `det(W * Wᵀ) = det(B * Bᵀ) * det(C * Wᵀ)^2`
     yielding `det(B * Bᵀ) ≤ det(W * Wᵀ)` and the direct `W_{L, M}` Gram determinant exclusion
     `5 * 2^(2 * L) < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * det(W * Wᵀ)` whenever `W_{L+1, M-1}`
     has full row rank.
-/

namespace SpanLimitedAndCovolumeExclusionTheorems

open scoped Matrix

/-! ## Shared Core Helpers -/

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
private lemma kernel_Z0_ZL_eq_zero (y ε : ℕ → ℕ) (a r L B : ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hB : 1 ≤ B)
    (v : Fin (r + 1) → ℤ)
    (hv_bound : ∀ j, |v j| ≤ (B : ℤ))
    (hv_ker : ∀ m < L, ∑ j : Fin (r + 1), (ε (a + m + j.1) : ℤ) * v j = 0)
    (hdom : (3 : ℝ) * (B : ℝ) * (3 / 2 : ℝ) ^ (a + r) * ((y 0 : ℝ) + 1) < (2 : ℝ) ^ L) :
    (∑ j : Fin (r + 1), (y (a + j.1) : ℤ) * v j = 0) ∧
    (∑ j : Fin (r + 1), (y (a + L + j.1) : ℤ) * v j = 0) := by
  obtain ⟨hrecZ, hdvd⟩ := kernel_Z_recurrence_and_dvd y ε a (r + 1) L hrec v hv_ker
  set Z0 : ℤ := ∑ j : Fin (r + 1), (y (a + j.1) : ℤ) * v j
  have hZ0_abs_lt : |(Z0 : ℝ)| < (2 : ℝ) ^ L := by
    have htri : |(Z0 : ℝ)| ≤ ∑ j : Fin (r + 1), (y (a + j.1) : ℝ) * |(v j : ℝ)| := by
      have hcast : (Z0 : ℝ) = ∑ j : Fin (r + 1), (y (a + j.1) : ℝ) * (v j : ℝ) := by
        dsimp only [Z0]; push_cast; rfl
      rw [hcast]
      calc |∑ j : Fin (r + 1), (y (a + j.1) : ℝ) * (v j : ℝ)|
          ≤ ∑ j : Fin (r + 1), |(y (a + j.1) : ℝ) * (v j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin (r + 1), (y (a + j.1) : ℝ) * |(v j : ℝ)| := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hterm : ∑ j : Fin (r + 1), (y (a + j.1) : ℝ) * |(v j : ℝ)| ≤
        (B : ℝ) * ((y 0 : ℝ) + 1) * ∑ j : Fin (r + 1), (3 / 2 : ℝ) ^ (a + j.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hy_ub : (y (a + j.1) : ℝ) ≤ (3 / 2 : ℝ) ^ (a + j.1) * ((y 0 : ℝ) + 1) := by
        have h := orbit_upper_bound y ε hrec heps (a + j.1)
        linarith
      have hv_ub : |(v j : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hv_bound j
      have hy_nn : (0 : ℝ) ≤ (y (a + j.1) : ℝ) := Nat.cast_nonneg _
      have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
      have h1 : (y (a + j.1) : ℝ) * |(v j : ℝ)| ≤ (y (a + j.1) : ℝ) * (B : ℝ) :=
        mul_le_mul_of_nonneg_left hv_ub hy_nn
      have h2 : (y (a + j.1) : ℝ) * (B : ℝ) ≤
          ((3 / 2 : ℝ) ^ (a + j.1) * ((y 0 : ℝ) + 1)) * (B : ℝ) :=
        mul_le_mul_of_nonneg_right hy_ub hB_nn
      linarith
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hy0_pos : (0 : ℝ) < (y 0 : ℝ) + 1 := by positivity
    have hgeom : ∑ j : Fin (r + 1), (3 / 2 : ℝ) ^ (a + j.1) < 3 * (3 / 2 : ℝ) ^ (a + r) :=
      geom_sum_three_halves_lt a r
    have hmul : (B : ℝ) * ((y 0 : ℝ) + 1) * ∑ j : Fin (r + 1), (3 / 2 : ℝ) ^ (a + j.1) <
        (B : ℝ) * ((y 0 : ℝ) + 1) * (3 * (3 / 2 : ℝ) ^ (a + r)) :=
      mul_lt_mul_of_pos_left hgeom (mul_pos hB_pos hy0_pos)
    linarith
  have hZ0 : Z0 = 0 := by
    by_contra hne
    have hpos : (0 : ℤ) < |Z0| := abs_pos.mpr hne
    have hdvd_abs : (2 : ℤ) ^ L ∣ |Z0| := dvd_abs_of_dvd hdvd
    have hle : (2 : ℤ) ^ L ≤ |Z0| := Int.le_of_dvd hpos hdvd_abs
    have hle_R : (2 : ℝ) ^ L ≤ |(Z0 : ℝ)| := by exact_mod_cast hle
    linarith
  have hZL : ∑ j : Fin (r + 1), (y (a + L + j.1) : ℤ) * v j = 0 := by
    have h := hrecZ L le_rfl
    change (2 : ℤ) ^ L * (∑ j : Fin (r + 1), (y (a + L + j.1) : ℤ) * v j) = (3 : ℤ) ^ L * Z0 at h
    rw [hZ0, mul_zero] at h
    have h2ne : (2 : ℤ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
    exact (mul_eq_zero.mp h).resolve_left h2ne
  exact ⟨hZ0, hZL⟩

/-- Coefficient relation for `P_v(X) = (2X - 3) * P_u(X)`. -/
def IsTwoSSubThreeProduct {M : ℕ} (hM : 2 ≤ M) (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ) : Prop :=
  v ⟨0, by omega⟩ = -3 * u ⟨0, by omega⟩ ∧
  (∀ i : ℕ, (hi : i + 1 < M - 1) →
    v ⟨i + 1, by omega⟩ = 2 * u ⟨i, by omega⟩ - 3 * u ⟨i + 1, hi⟩) ∧
  v ⟨M - 1, by omega⟩ = 2 * u ⟨M - 2, by omega⟩

/-- Global `(2S - 3I)`-descent `ℓ_∞` contraction: `‖v‖_∞ ≤ B → ‖u‖_∞ ≤ B`. -/
private lemma global_two_S_sub_three_descent_linf_bound {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ) (B : ℕ)
    (hprod : IsTwoSSubThreeProduct hM v u)
    (hv : ∀ i : Fin M, |v i| ≤ (B : ℤ)) :
    ∀ i : Fin (M - 1), |u i| ≤ (B : ℤ) := by
  rcases hprod with ⟨h0, hmid, _⟩
  have haux : ∀ k : ℕ, (hk : k < M - 1) → |u ⟨k, hk⟩| ≤ (B : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hv0 : |v ⟨0, by omega⟩| ≤ (B : ℤ) := hv ⟨0, by omega⟩
      rw [h0] at hv0
      rw [abs_le] at hv0 ⊢
      omega
    | succ m ih =>
      intro hmk
      have ihm : |u ⟨m, by omega⟩| ≤ (B : ℤ) := ih (by omega)
      have hvm : |v ⟨m + 1, by omega⟩| ≤ (B : ℤ) := hv ⟨m + 1, by omega⟩
      have heq := hmid m hmk
      rw [heq] at hvm
      rw [abs_le] at ihm hvm ⊢
      omega
  intro i
  exact haux i.1 i.2

/-- Exact `(2X - 3)` factorization in `ℤ` from `∑_{j=0}^{M-1} v_j * 2^(M - 1 - j) * 3^j = 0`,
together with uniqueness of `u`. -/
private lemma exists_unique_two_S_sub_three_factor {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ)
    (hroot : ∑ j : Fin M, v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1 = 0) :
    ∃! u : Fin (M - 1) → ℤ, IsTwoSSubThreeProduct hM v u := by
  -- Define partial sum S k = ∑_{j ≤ k} v j * 2^(k - j) * 3^j
  let S : ℕ → ℤ := fun k =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 ≤ k),
      v j * (2 : ℤ) ^ (k - j.1) * (3 : ℤ) ^ j.1
  -- Show 3^(k + 1) ∣ S k for all k < M - 1
  have hS_dvd : ∀ k : ℕ, k < M - 1 → (3 : ℤ) ^ (k + 1) ∣ S k := by
    intro k hk
    have hsplit : (∑ j : Fin M, v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1) =
        (2 : ℤ) ^ (M - 1 - k) * S k +
        (3 : ℤ) ^ (k + 1) * (∑ j ∈ Finset.univ.filter (fun j : Fin M => ¬ j.1 ≤ k),
          v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ (j.1 - (k + 1))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M => j.1 ≤ k)]
      congr 1
      · dsimp only [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjk : j.1 ≤ k := (Finset.mem_filter.mp hj).2
        have hexp : (M - 1 - k) + (k - j.1) = M - 1 - j.1 := by omega
        calc v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1
            = v j * ((2 : ℤ) ^ (M - 1 - k) * (2 : ℤ) ^ (k - j.1)) * (3 : ℤ) ^ j.1 := by
              rw [← pow_add, hexp]
          _ = (2 : ℤ) ^ (M - 1 - k) * (v j * (2 : ℤ) ^ (k - j.1) * (3 : ℤ) ^ j.1) := by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjk : ¬ j.1 ≤ k := (Finset.mem_filter.mp hj).2
        have hexp : (k + 1) + (j.1 - (k + 1)) = j.1 := by omega
        calc v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1
            = v j * (2 : ℤ) ^ (M - 1 - j.1) * ((3 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (j.1 - (k + 1))) := by
              rw [← pow_add, hexp]
          _ = (3 : ℤ) ^ (k + 1) * (v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ (j.1 - (k + 1))) := by
              ring
    rw [hroot] at hsplit
    have hdvd_mul : (3 : ℤ) ^ (k + 1) ∣ (2 : ℤ) ^ (M - 1 - k) * S k := by
      refine ⟨-(∑ j ∈ Finset.univ.filter (fun j : Fin M => ¬ j.1 ≤ k),
          v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ (j.1 - (k + 1))), ?_⟩
      linarith
    have h32 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
    have hcop : IsCoprime ((3 : ℤ) ^ (k + 1)) ((2 : ℤ) ^ (M - 1 - k)) :=
      (h32.pow_left (m := k + 1)).pow_right (n := M - 1 - k)
    exact hcop.dvd_of_dvd_mul_left hdvd_mul
  -- Recurrence S (k + 1) = 2 * S k + 3^(k + 1) * v (k + 1) for k + 1 < M
  have hS_rec : ∀ k : ℕ, (hk : k + 1 < M) →
      S (k + 1) = 2 * S k + (3 : ℤ) ^ (k + 1) * v ⟨k + 1, hk⟩ := by
    intro k hk
    dsimp only [S]
    have hfilt : Finset.univ.filter (fun j : Fin M => j.1 ≤ k + 1) =
        insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin M => j.1 ≤ k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k + 1, hk⟩ : Fin M) ∉ Finset.univ.filter (fun j : Fin M => j.1 ≤ k) := by
      simp
    rw [hfilt, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, mul_one, mul_comm (v ⟨k + 1, hk⟩)]
    rw [Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjk : j.1 ≤ k := (Finset.mem_filter.mp hj).2
    have hexp : k + 1 - j.1 = (k - j.1) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  -- Define u k := -(S k / 3^(k + 1))
  let u : Fin (M - 1) → ℤ := fun k => -(S k.1 / (3 : ℤ) ^ (k.1 + 1))
  have hu_mul : ∀ k : Fin (M - 1), -(3 : ℤ) ^ (k.1 + 1) * u k = S k.1 := by
    intro k
    dsimp only [u]
    have hd := hS_dvd k.1 k.2
    have hmul : (3 : ℤ) ^ (k.1 + 1) * (S k.1 / (3 : ℤ) ^ (k.1 + 1)) = S k.1 :=
      Int.mul_ediv_cancel' hd
    linarith
  have hprod : IsTwoSSubThreeProduct hM v u := by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hu_mul ⟨0, by omega⟩
      have hS0 : S 0 = v ⟨0, by omega⟩ := by
        dsimp only [S]
        have hfilt : Finset.univ.filter (fun j : Fin M => j.1 ≤ 0) = {⟨0, by omega⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]
        simp
      rw [hS0] at h0
      simp only [zero_add, pow_one] at h0
      linarith
    · intro i hi
      have h1 := hu_mul ⟨i, by omega⟩
      have h2 := hu_mul ⟨i + 1, hi⟩
      dsimp only at h1 h2
      have hrecS := hS_rec i (by omega)
      rw [← h1, ← h2] at hrecS
      have hpow : (3 : ℤ) ^ (i + 1 + 1) = (3 : ℤ) ^ (i + 1) * 3 := by rw [pow_succ]
      have h3ne : (3 : ℤ) ^ (i + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hcancel : (3 : ℤ) ^ (i + 1) * (v ⟨i + 1, by omega⟩ - (2 * u ⟨i, by omega⟩ - 3 * u ⟨i + 1, hi⟩)) = 0 := by
        calc (3 : ℤ) ^ (i + 1) * (v ⟨i + 1, by omega⟩ - (2 * u ⟨i, by omega⟩ - 3 * u ⟨i + 1, hi⟩))
            = (2 * (-(3 : ℤ) ^ (i + 1) * u ⟨i, by omega⟩) + (3 : ℤ) ^ (i + 1) * v ⟨i + 1, by omega⟩) -
              (-((3 : ℤ) ^ (i + 1) * 3) * u ⟨i + 1, hi⟩) := by ring
          _ = (-(3 : ℤ) ^ (i + 1 + 1) * u ⟨i + 1, hi⟩) - (-((3 : ℤ) ^ (i + 1) * 3) * u ⟨i + 1, hi⟩) := by
              rw [← hrecS]
          _ = 0 := by rw [hpow]; ring
      have hzero := (mul_eq_zero.mp hcancel).resolve_left h3ne
      linarith
    · have hSM : S (M - 1) = 0 := by
        dsimp only [S]
        have hfilt : Finset.univ.filter (fun j : Fin M => j.1 ≤ M - 1) = Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        rw [hfilt]
        exact hroot
      have hrecS := hS_rec (M - 2) (by omega)
      have hsub : M - 2 + 1 = M - 1 := by omega
      simp only [hsub] at hrecS
      rw [hSM] at hrecS
      have hlast := hu_mul ⟨M - 2, by omega⟩
      simp only [hsub] at hlast
      rw [← hlast] at hrecS
      have h3ne : (3 : ℤ) ^ (M - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hcancel : (3 : ℤ) ^ (M - 1) * (v ⟨M - 1, by omega⟩ - 2 * u ⟨M - 2, by omega⟩) = 0 := by
        linarith
      have hzero := (mul_eq_zero.mp hcancel).resolve_left h3ne
      linarith
  refine ⟨u, hprod, ?_⟩
  -- Uniqueness of u
  intro u' hu'
  rcases hprod with ⟨h0, hmid, _⟩
  rcases hu' with ⟨h0', hmid', _⟩
  have heq : ∀ k : ℕ, (hk : k < M - 1) → u' ⟨k, hk⟩ = u ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      linarith
    | succ m ih =>
      intro hmk
      have ihm := ih (by omega)
      have hm1 := hmid m hmk
      have hm2 := hmid' m hmk
      linarith
  ext i
  exact heq i.1 i.2

/-- Summation by parts for `M = K + 2`. -/
private lemma summation_by_parts_two_S_sub_three_succ (K : ℕ)
    (v : Fin (K + 2) → ℤ) (u : Fin (K + 1) → ℤ)
    (h0 : v 0 = -3 * u 0)
    (hmid : ∀ i : Fin K, v (Fin.succ (Fin.castSucc i)) = 2 * u (Fin.castSucc i) - 3 * u (Fin.succ i))
    (hlast : v (Fin.succ (Fin.last K)) = 2 * u (Fin.last K))
    (f : ℕ → ℤ) (s : ℕ) :
    ∑ j : Fin (K + 2), f (s + j.1) * v j =
      ∑ i : Fin (K + 1), (2 * f (s + i.1 + 1) - 3 * f (s + i.1)) * u i := by
  have hrhs : ∑ i : Fin (K + 1), (2 * f (s + i.1 + 1) - 3 * f (s + i.1)) * u i =
      (∑ i : Fin (K + 1), 2 * f (s + i.1 + 1) * u i) -
      (∑ i : Fin (K + 1), 3 * f (s + i.1) * u i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hrhs, Fin.sum_univ_succ]
  simp only [Fin.val_zero, add_zero, Fin.val_succ]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have ht0 : f s * v 0 = -(3 * f s * u 0) := by rw [h0]; ring
  have htlast : f (s + (K + 1)) * v (Fin.succ (Fin.last K)) =
      2 * f (s + K + 1) * u (Fin.last K) := by
    rw [hlast, show s + (K + 1) = s + K + 1 by omega]; ring
  have htmid : ∑ i : Fin K, f (s + (i.1 + 1)) * v (Fin.succ (Fin.castSucc i)) =
      (∑ i : Fin K, 2 * f (s + i.1 + 1) * u (Fin.castSucc i)) -
      (∑ i : Fin K, 3 * f (s + (i.1 + 1)) * u (Fin.succ i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hmid i, show s + (i.1 + 1) = s + i.1 + 1 by omega]
    ring
  rw [ht0, htlast, htmid]
  conv_rhs =>
    arg 1
    rw [Fin.sum_univ_castSucc]
  conv_rhs =>
    arg 2
    rw [Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, add_zero, Fin.val_succ]
  ring

/-- Summation by parts for any sequence `f : ℕ → ℤ` and `v = D u`:
`∑ j : Fin M, f (s + j) * v j = ∑ i : Fin (M - 1), (2 * f (s + i + 1) - 3 * f (s + i)) * u i`. -/
private lemma summation_by_parts_two_S_sub_three {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ)
    (hprod : IsTwoSSubThreeProduct hM v u)
    (f : ℕ → ℤ) (s : ℕ) :
    ∑ j : Fin M, f (s + j.1) * v j =
      ∑ i : Fin (M - 1), (2 * f (s + i.1 + 1) - 3 * f (s + i.1)) * u i := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 2 := ⟨M - 2, by omega⟩
  rcases hprod with ⟨h0, hmid, hlast⟩
  exact summation_by_parts_two_S_sub_three_succ K v u h0
    (fun i => hmid i.1 (by omega)) hlast f s

/-- Specialization of summation by parts to `y`: `Z_m^{(a)}(Du) = E_m^{(a)}(u)`. -/
private lemma Z_eq_E_of_two_S_sub_three {M : ℕ} (hM : 2 ≤ M)
    (y ε : ℕ → ℕ) (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ)
    (hprod : IsTwoSSubThreeProduct hM v u) (s : ℕ) :
    ∑ j : Fin M, (y (s + j.1) : ℤ) * v j =
      ∑ i : Fin (M - 1), (ε (s + i.1) : ℤ) * u i := by
  rw [summation_by_parts_two_S_sub_three hM v u hprod (fun t => (y t : ℤ)) s]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hr : (2 : ℤ) * (y (s + i.1 + 1) : ℤ) = 3 * (y (s + i.1) : ℤ) + (ε (s + i.1) : ℤ) := by
    exact_mod_cast hrec (s + i.1)
  linear_combination u i * hr

/-! ## Section 1: Theorem A (`span_limited_short_vector_exclusion`) -/

/-- Finite remainder `R t n` satisfying `y t = (2/3)^n * y (t + n) - R t n`, `0 ≤ R t n < 1`,
and `R t 0 = 0`. -/
private noncomputable def orbitRem (ε : ℕ → ℕ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | t, n + 1 => (2 / 3 : ℝ) * orbitRem ε (t + 1) n + (ε t : ℝ) / 3

private lemma orbitRem_bounds (ε : ℕ → ℕ) (heps : ∀ t, ε t ≤ 1) :
    ∀ n t, 0 ≤ orbitRem ε t n ∧ orbitRem ε t n < 1 := by
  intro n
  induction n with
  | zero =>
    intro t
    simp [orbitRem]
  | succ k ih =>
    intro t
    obtain ⟨h0, h1⟩ := ih (t + 1)
    have he0 : (0 : ℝ) ≤ (ε t : ℝ) := Nat.cast_nonneg _
    have he1 : (ε t : ℝ) ≤ 1 := by exact_mod_cast heps t
    simp only [orbitRem]
    constructor <;> linarith

private lemma orbit_finite_remainder_identity (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) :
    ∀ n t, (y t : ℝ) = (2 / 3 : ℝ) ^ n * (y (t + n) : ℝ) - orbitRem ε t n := by
  intro n
  induction n with
  | zero =>
    intro t
    simp [orbitRem]
  | succ k ih =>
    intro t
    have hr : (2 : ℝ) * (y (t + 1) : ℝ) = 3 * (y t : ℝ) + (ε t : ℝ) := by
      exact_mod_cast hrec t
    have ih' := ih (t + 1)
    have hidx : t + 1 + k = t + (k + 1) := by omega
    rw [hidx] at ih'
    simp only [orbitRem, pow_succ]
    linarith

/-- **Theorem A (`span_limited_short_vector_exclusion`):**
100% analysis-free finite exclusion of short span-limited kernel vectors `v : Fin (r + 1) → ℤ`
for any positive `3/2`-orbit. -/
theorem span_limited_short_vector_exclusion (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (a r L B : ℕ) (hB : 1 ≤ B)
    (v : Fin (r + 1) → ℤ)
    (hv_ne : ∃ j : Fin (r + 1), v j ≠ 0)
    (hv_bound : ∀ j : Fin (r + 1), |v j| ≤ (B : ℤ))
    (hv_ker : ∀ m < L, ∑ j : Fin (r + 1), (ε (a + m + j.1) : ℤ) * v j = 0)
    (hdom : (3 : ℝ) * (B : ℝ) * (3 / 2 : ℝ) ^ (a + r) * ((y 0 : ℝ) + 1) < (2 : ℝ) ^ L)
    (hspan : (2 : ℝ) ^ r * (r : ℝ) * (B : ℝ) ≤ (y 0 : ℝ) * (3 / 2 : ℝ) ^ (a + L))
    (hnonvan : ∃ m < L + r, ε (a + m) ≠ 0) :
    False := by
  induction r generalizing L with
  | zero =>
    obtain ⟨j, hj⟩ := hv_ne
    have hj0 : j = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
    rw [hj0] at hj
    obtain ⟨m, hm, hm_ne⟩ := hnonvan
    have hmL : m < L := by omega
    have hker := hv_ker m hmL
    rw [Fin.sum_univ_one] at hker
    have hker' : (ε (a + m) : ℤ) * v ⟨0, Nat.succ_pos 0⟩ = 0 := by simpa using hker
    have he0 : (ε (a + m) : ℤ) = 0 := (mul_eq_zero.mp hker').resolve_right hj
    exact hm_ne (by exact_mod_cast he0)
  | succ r' ih =>
    -- Step 1: Z_0^{(a)}(v) = 0 and Z_L^{(a)}(v) = 0
    obtain ⟨hZ0, hZL⟩ := kernel_Z0_ZL_eq_zero y ε a (r' + 1) L B hrec heps hB v hv_bound hv_ker hdom
    -- Step 2: Show 2^(r'+1) * P_v(3/2) = 0 in ℤ via finite remainder identity
    set Pv_int : ℤ := ∑ j : Fin (r' + 2), v j * (2 : ℤ) ^ (r' + 1 - j.1) * (3 : ℤ) ^ j.1
    have hPv_zero : Pv_int = 0 := by
      -- Express (Z_L : ℝ) = (2/3)^(r'+1) * y (a + L + r' + 1) * (Pv_int / 2^(r'+1)) - rem_sum
      have hZL_R : (∑ j : Fin (r' + 2), (y (a + L + j.1) : ℝ) * (v j : ℝ)) = 0 := by
        exact_mod_cast hZL
      have hdecomp : (∑ j : Fin (r' + 2), (y (a + L + j.1) : ℝ) * (v j : ℝ)) =
          ((2 / 3 : ℝ) ^ (r' + 1) * (y (a + L + (r' + 1)) : ℝ)) *
            ((Pv_int : ℝ) / (2 : ℝ) ^ (r' + 1)) -
          ∑ j : Fin (r' + 2), (v j : ℝ) * orbitRem ε (a + L + j.1) (r' + 1 - j.1) := by
        have h1 : ∑ j : Fin (r' + 2), (y (a + L + j.1) : ℝ) * (v j : ℝ) =
            (∑ j : Fin (r' + 2),
              (2 / 3 : ℝ) ^ (r' + 1 - j.1) * (y (a + L + (r' + 1)) : ℝ) * (v j : ℝ)) -
            (∑ j : Fin (r' + 2), (v j : ℝ) * orbitRem ε (a + L + j.1) (r' + 1 - j.1)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hid := orbit_finite_remainder_identity y ε hrec (r' + 1 - j.1) (a + L + j.1)
          have hidx : a + L + j.1 + (r' + 1 - j.1) = a + L + (r' + 1) := by omega
          rw [hidx] at hid
          rw [hid]; ring
        rw [h1]
        congr 1
        have hPv_cast : (Pv_int : ℝ) =
            ∑ j : Fin (r' + 2), (v j : ℝ) * (2 : ℝ) ^ (r' + 1 - j.1) * (3 : ℝ) ^ j.1 := by
          dsimp only [Pv_int]; push_cast; rfl
        rw [hPv_cast, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hpow_split : (2 : ℝ) ^ (r' + 1) = (2 : ℝ) ^ (r' + 1 - j.1) * (2 : ℝ) ^ j.1 := by
          rw [← pow_add, show (r' + 1 - j.1) + j.1 = r' + 1 by omega]
        have hpow3 : (3 : ℝ) ^ (r' + 1) = (3 : ℝ) ^ (r' + 1 - j.1) * (3 : ℝ) ^ j.1 := by
          rw [← pow_add, show (r' + 1 - j.1) + j.1 = r' + 1 by omega]
        have h2ne : (2 : ℝ) ^ (r' + 1) ≠ 0 := by positivity
        have h3ne : (3 : ℝ) ^ (r' + 1) ≠ 0 := by positivity
        have h3jne : (3 : ℝ) ^ (r' + 1 - j.1) ≠ 0 := by positivity
        rw [div_pow, div_pow]
        field_simp
        rw [hpow3]
        ring
      -- Bound the remainder sum strictly by (r' + 1) * B
      have hrem_lt : |∑ j : Fin (r' + 2), (v j : ℝ) * orbitRem ε (a + L + j.1) (r' + 1 - j.1)| <
          ((r' + 1 : ℕ) : ℝ) * (B : ℝ) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, Nat.sub_self, orbitRem, mul_zero, add_zero, Fin.val_castSucc]
        have htri : |∑ j : Fin (r' + 1), (v (Fin.castSucc j) : ℝ) *
              orbitRem ε (a + L + j.1) (r' + 1 - j.1)| ≤
            ∑ j : Fin (r' + 1), |(v (Fin.castSucc j) : ℝ)| *
              orbitRem ε (a + L + j.1) (r' + 1 - j.1) := by
          calc |∑ j : Fin (r' + 1), (v (Fin.castSucc j) : ℝ) *
                orbitRem ε (a + L + j.1) (r' + 1 - j.1)|
              ≤ ∑ j : Fin (r' + 1), |(v (Fin.castSucc j) : ℝ) *
                  orbitRem ε (a + L + j.1) (r' + 1 - j.1)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin (r' + 1), |(v (Fin.castSucc j) : ℝ)| *
                  orbitRem ε (a + L + j.1) (r' + 1 - j.1) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [abs_mul, abs_of_nonneg (orbitRem_bounds ε heps _ _).1]
        have hstrict : ∑ j : Fin (r' + 1), |(v (Fin.castSucc j) : ℝ)| *
              orbitRem ε (a + L + j.1) (r' + 1 - j.1) <
            ∑ _j : Fin (r' + 1), (B : ℝ) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => ?_)
          have hv_le : |(v (Fin.castSucc j) : ℝ)| ≤ (B : ℝ) := by
            exact_mod_cast hv_bound (Fin.castSucc j)
          have hR_lt : orbitRem ε (a + L + j.1) (r' + 1 - j.1) < 1 :=
            (orbitRem_bounds ε heps _ _).2
          have hR_nn : 0 ≤ orbitRem ε (a + L + j.1) (r' + 1 - j.1) :=
            (orbitRem_bounds ε heps _ _).1
          have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
          nlinarith
        have hconst : (∑ _j : Fin (r' + 1), (B : ℝ)) = ((r' + 1 : ℕ) : ℝ) * (B : ℝ) := by
          simp
        linarith
      -- Lower bound (2/3)^(r'+1) * y (a + L + r' + 1) ≥ y 0 * (3/2)^(a + L)
      have hylb : (y 0 : ℝ) * (3 / 2 : ℝ) ^ (a + L) ≤
          (2 / 3 : ℝ) ^ (r' + 1) * (y (a + L + (r' + 1)) : ℝ) := by
        have h := orbit_lower_bound y ε hrec (a + L + (r' + 1))
        have hpow : (2 / 3 : ℝ) ^ (r' + 1) * (3 / 2 : ℝ) ^ (a + L + (r' + 1)) =
            (3 / 2 : ℝ) ^ (a + L) := by
          rw [pow_add (3 / 2 : ℝ) (a + L) (r' + 1)]
          calc (2 / 3 : ℝ) ^ (r' + 1) * ((3 / 2 : ℝ) ^ (a + L) * (3 / 2 : ℝ) ^ (r' + 1))
              = (3 / 2 : ℝ) ^ (a + L) * ((2 / 3 : ℝ) * (3 / 2 : ℝ)) ^ (r' + 1) := by
                rw [mul_pow]; ring
            _ = (3 / 2 : ℝ) ^ (a + L) := by norm_num
        have h23_nn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (r' + 1) := by positivity
        calc (y 0 : ℝ) * (3 / 2 : ℝ) ^ (a + L)
            = (2 / 3 : ℝ) ^ (r' + 1) * ((3 / 2 : ℝ) ^ (a + L + (r' + 1)) * (y 0 : ℝ)) := by
              rw [← mul_assoc, hpow]; ring
          _ ≤ (2 / 3 : ℝ) ^ (r' + 1) * (y (a + L + (r' + 1)) : ℝ) :=
              mul_le_mul_of_nonneg_left h h23_nn
      -- Deduce |(Pv_int : ℝ)| < 1, hence Pv_int = 0
      have hPv_abs_lt_one : |(Pv_int : ℝ)| < 1 := by
        have heq_abs : ((2 / 3 : ℝ) ^ (r' + 1) * (y (a + L + (r' + 1)) : ℝ)) *
            (|(Pv_int : ℝ)| / (2 : ℝ) ^ (r' + 1)) =
            |∑ j : Fin (r' + 2), (v j : ℝ) * orbitRem ε (a + L + j.1) (r' + 1 - j.1)| := by
          have hmain : ((2 / 3 : ℝ) ^ (r' + 1) * (y (a + L + (r' + 1)) : ℝ)) *
              ((Pv_int : ℝ) / (2 : ℝ) ^ (r' + 1)) =
              ∑ j : Fin (r' + 2), (v j : ℝ) * orbitRem ε (a + L + j.1) (r' + 1 - j.1) := by
            linarith
          rw [← hmain, abs_mul, abs_div,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (r' + 1) * (y (a + L + (r' + 1)) : ℝ)),
            abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (r' + 1))]
        have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (r' + 1) := by positivity
        have hprod_lt : ((2 / 3 : ℝ) ^ (r' + 1) * (y (a + L + (r' + 1)) : ℝ)) * |(Pv_int : ℝ)| <
            (2 : ℝ) ^ (r' + 1) * ((r' + 1 : ℕ) : ℝ) * (B : ℝ) := by
          have hmul : ((2 / 3 : ℝ) ^ (r' + 1) * (y (a + L + (r' + 1)) : ℝ)) *
              (|(Pv_int : ℝ)| / (2 : ℝ) ^ (r' + 1)) < ((r' + 1 : ℕ) : ℝ) * (B : ℝ) := by
            linarith
          have hmul2 := mul_lt_mul_of_pos_left hmul h2pow_pos
          have hlhs : (2 : ℝ) ^ (r' + 1) * (((2 / 3 : ℝ) ^ (r' + 1) * (y (a + L + (r' + 1)) : ℝ)) *
              (|(Pv_int : ℝ)| / (2 : ℝ) ^ (r' + 1))) =
              ((2 / 3 : ℝ) ^ (r' + 1) * (y (a + L + (r' + 1)) : ℝ)) * |(Pv_int : ℝ)| := by
            field_simp
          linarith
        have hcoeff_pos : (0 : ℝ) < (y 0 : ℝ) * (3 / 2 : ℝ) ^ (a + L) := by
          have hy0_pos : (0 : ℝ) < (y 0 : ℝ) := by exact_mod_cast (by omega : 0 < y 0)
          positivity
        have hprod_ge : ((y 0 : ℝ) * (3 / 2 : ℝ) ^ (a + L)) * |(Pv_int : ℝ)| ≤
            ((2 / 3 : ℝ) ^ (r' + 1) * (y (a + L + (r' + 1)) : ℝ)) * |(Pv_int : ℝ)| :=
          mul_le_mul_of_nonneg_right hylb (abs_nonneg _)
        have hlt_final : ((y 0 : ℝ) * (3 / 2 : ℝ) ^ (a + L)) * |(Pv_int : ℝ)| <
            ((y 0 : ℝ) * (3 / 2 : ℝ) ^ (a + L)) * 1 := by
          linarith
        exact lt_of_mul_lt_mul_left hlt_final (le_of_lt hcoeff_pos)
      by_contra hne
      have h1 : (1 : ℤ) ≤ |Pv_int| := Int.one_le_abs hne
      have h1_R : (1 : ℝ) ≤ |(Pv_int : ℝ)| := by exact_mod_cast h1
      linarith
    -- Step 3: Exact (2X - 3) factorization v = D u with u : Fin (r' + 1) → ℤ
    obtain ⟨u, hprod, _⟩ := exists_unique_two_S_sub_three_factor (M := r' + 2) (by omega) v hPv_zero
    -- u is nonzero
    have hu_ne : ∃ j : Fin (r' + 1), u j ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases hv_ne with ⟨j, hj⟩
      rcases hprod with ⟨h0, hmid, hlast⟩
      by_cases hj0 : j.1 = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [this, h0, hall ⟨0, by omega⟩] at hj
        norm_num at hj
      · by_cases hjl : j.1 = r' + 1
        · have : j = ⟨r' + 2 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, hlast, hall ⟨r' + 2 - 2, by omega⟩] at hj
          norm_num at hj
        · have hjmid : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjmid, hmid (j.1 - 1) (by omega), hall ⟨j.1 - 1, by omega⟩, hall ⟨(j.1 - 1) + 1, by omega⟩] at hj
          norm_num at hj
    -- ‖u‖_∞ ≤ B
    have hu_bound : ∀ j : Fin (r' + 1), |u j| ≤ (B : ℤ) :=
      global_two_S_sub_three_descent_linf_bound (by omega) v u B hprod hv_bound
    -- E_0^{(a)}(u) = Z_0^{(a)}(v) = 0, and 2 E_{m+1}(u) = 3 E_m(u) for m < L
    have hE0 : ∑ j : Fin (r' + 1), (ε (a + j.1) : ℤ) * u j = 0 := by
      have hZE := Z_eq_E_of_two_S_sub_three (M := r' + 2) (by omega) y ε hrec v u hprod a
      rw [hZ0] at hZE
      exact hZE.symm
    have hu_ker : ∀ m < L + 1, ∑ j : Fin (r' + 1), (ε (a + m + j.1) : ℤ) * u j = 0 := by
      intro m hm
      induction m with
      | zero => simpa using hE0
      | succ k ihk =>
        have hkL : k < L := by omega
        have hEk : ∑ j : Fin (r' + 1), (ε (a + k + j.1) : ℤ) * u j = 0 := ihk (by omega)
        have hker_v := hv_ker k hkL
        have hsbp := summation_by_parts_two_S_sub_three (M := r' + 2) (by omega) v u hprod (fun t => (ε t : ℤ)) (a + k)
        rw [hker_v] at hsbp
        have hsplit : ∑ i : Fin (r' + 1),
              (2 * (ε (a + k + i.1 + 1) : ℤ) - 3 * (ε (a + k + i.1) : ℤ)) * u i =
            2 * (∑ i : Fin (r' + 1), (ε (a + (k + 1) + i.1) : ℤ) * u i) -
            3 * (∑ i : Fin (r' + 1), (ε (a + k + i.1) : ℤ) * u i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hidx : a + k + i.1 + 1 = a + (k + 1) + i.1 := by omega
          rw [hidx]; ring
        have hsbp' : (0 : ℤ) = ∑ i : Fin (r' + 1),
            (2 * (ε (a + k + i.1 + 1) : ℤ) - 3 * (ε (a + k + i.1) : ℤ)) * u i := hsbp
        rw [hsplit, hEk, mul_zero, sub_zero] at hsbp'
        omega
    -- Step 4: Verify preserved hypotheses for (r', L + 1)
    have hdom' : (3 : ℝ) * (B : ℝ) * (3 / 2 : ℝ) ^ (a + r') * ((y 0 : ℝ) + 1) < (2 : ℝ) ^ (L + 1) := by
      have h1 : (3 / 2 : ℝ) ^ (a + r') ≤ (3 / 2 : ℝ) ^ (a + (r' + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (L + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hcoeff_nn : (0 : ℝ) ≤ (3 : ℝ) * (B : ℝ) := by positivity
      have hy0_nn : (0 : ℝ) ≤ (y 0 : ℝ) + 1 := by positivity
      have hle : (3 : ℝ) * (B : ℝ) * (3 / 2 : ℝ) ^ (a + r') * ((y 0 : ℝ) + 1) ≤
          (3 : ℝ) * (B : ℝ) * (3 / 2 : ℝ) ^ (a + (r' + 1)) * ((y 0 : ℝ) + 1) := by
        gcongr
      linarith
    have hspan' : (2 : ℝ) ^ r' * (r' : ℝ) * (B : ℝ) ≤ (y 0 : ℝ) * (3 / 2 : ℝ) ^ (a + (L + 1)) := by
      have h1 : (2 : ℝ) ^ r' ≤ (2 : ℝ) ^ (r' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (r' : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r' ≤ r' + 1)
      have h3 : (3 / 2 : ℝ) ^ (a + L) ≤ (3 / 2 : ℝ) ^ (a + (L + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hlhs : (2 : ℝ) ^ r' * (r' : ℝ) * (B : ℝ) ≤
          (2 : ℝ) ^ (r' + 1) * ((r' + 1 : ℕ) : ℝ) * (B : ℝ) := by gcongr
      have hrhs : (y 0 : ℝ) * (3 / 2 : ℝ) ^ (a + L) ≤ (y 0 : ℝ) * (3 / 2 : ℝ) ^ (a + (L + 1)) := by
        gcongr
      linarith
    have hnonvan' : ∃ m < (L + 1) + r', ε (a + m) ≠ 0 := by
      simpa [show (L + 1) + r' = L + (r' + 1) by omega] using hnonvan
    exact ih (L + 1) u hu_ne hu_bound hu_ker hdom' hspan' hnonvan'

/-! ## Section 2: Weight-≤4 Sharp Span Bound & All-Span Exclusion -/

/-- Elementary `2^k * y (t + k) ≥ 3^k * y t` lower bound in `ℕ`. -/
private lemma orbit_pow_lower_nat (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) :
    ∀ k t, 3 ^ k * y t ≤ 2 ^ k * y (t + k) := by
  intro k
  induction k with
  | zero => intro t; simp
  | succ m ih =>
    intro t
    have ihm := ih t
    have hr := hrec (t + m)
    have hidx : t + (m + 1) = t + m + 1 := by omega
    rw [hidx]
    calc 3 ^ (m + 1) * y t = 3 * (3 ^ m * y t) := by rw [pow_succ]; ring
      _ ≤ 3 * (2 ^ m * y (t + m)) := Nat.mul_le_mul_left 3 ihm
      _ = 2 ^ m * (3 * y (t + m)) := by ring
      _ ≤ 2 ^ m * (2 * y (t + m + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (m + 1) * y (t + m + 1) := by rw [pow_succ]; ring

/-- Helper: if `y d = y a + y b + y c` with `a < b < c < d` in a positive `3/2`-orbit,
then `d ≤ a + 8`. -/
private lemma four_term_pppm_span_le_eight (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1) (hy0 : 1 ≤ y 0)
    (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (heq : y d = y a + y b + y c) :
    d ≤ a + 8 := by
  have hmono := orbit_strictMono y ε hrec hy0
  have hya_pos : 1 ≤ y a := orbit_pos y ε hrec hy0 a
  have hyb_pos : 1 ≤ y b := orbit_pos y ε hrec hy0 b
  have hyc_pos : 1 ≤ y c := orbit_pos y ε hrec hy0 c
  have hyab : y a < y b := hmono hab
  have hybc : y b < y c := hmono hbc
  -- First show d - c ≤ 2
  have hdc_le2 : d ≤ c + 2 := by
    by_contra h
    have hge : c + 3 ≤ d := by omega
    have h3 : 27 * y c ≤ 8 * y (c + 3) := by simpa using orbit_pow_lower_nat y ε hrec 3 c
    have hmono_d : y (c + 3) ≤ y d := hmono.monotone hge
    omega
  -- Case split d = c + 2 vs d = c + 1
  by_cases hd2 : d = c + 2
  · -- d = c + 2 is impossible!
    subst hd2
    have hr1 := hrec c
    have hr2 := hrec (c + 1)
    rw [show c + 1 + 1 = c + 2 by omega] at hr2
    have he1 := heps c
    have he2 := heps (c + 1)
    have hcb_le1 : c = b + 1 := by
      by_contra h
      have hge : b + 2 ≤ c := by omega
      have h2 : 9 * y b ≤ 4 * y (b + 2) := by simpa using orbit_pow_lower_nat y ε hrec 2 b
      have hmono_c : y (b + 2) ≤ y c := hmono.monotone hge
      omega
    subst hcb_le1
    have hrb := hrec b
    have hba1 : 3 * y a ≤ 2 * y (a + 1) := by simpa using orbit_pow_lower_nat y ε hrec 1 a
    have hmono_b : y (a + 1) ≤ y b := hmono.monotone (by omega)
    omega
  · -- d = c + 1
    have hd1 : d = c + 1 := by omega
    subst hd1
    have hrc := hrec c
    have hec := heps c
    -- y c + ε c = 2 * y a + 2 * y b < 4 * y b
    have hcb_le3 : c ≤ b + 3 := by
      by_contra h
      have hge : b + 4 ≤ c := by omega
      have h4 : 81 * y b ≤ 16 * y (b + 4) := by simpa using orbit_pow_lower_nat y ε hrec 4 b
      have hmono_c : y (b + 4) ≤ y c := hmono.monotone hge
      omega
    -- Check c = b + 3, c = b + 2, c = b + 1
    by_cases hc3 : c = b + 3
    · subst hc3
      have h3 : 27 * y b ≤ 8 * y (b + 3) := by simpa using orbit_pow_lower_nat y ε hrec 3 b
      have hba1 : 3 * y a ≤ 2 * y (a + 1) := by simpa using orbit_pow_lower_nat y ε hrec 1 a
      have hmono_b : y (a + 1) ≤ y b := hmono.monotone (by omega)
      omega
    · by_cases hc2 : c = b + 2
      · subst hc2
        have h2 : 9 * y b ≤ 4 * y (b + 2) := by simpa using orbit_pow_lower_nat y ε hrec 2 b
        have hba_le5 : b ≤ a + 5 := by
          by_contra h
          have hge : a + 6 ≤ b := by omega
          have h6 : 729 * y a ≤ 64 * y (a + 6) := by
            simpa using orbit_pow_lower_nat y ε hrec 6 a
          have hmono_b : y (a + 6) ≤ y b := hmono.monotone hge
          omega
        omega
      · -- c = b + 1 is impossible: 3 * y b + ε b + 2 * ε c = 4 * y a + 4 * y b
        have hc1 : c = b + 1 := by omega
        subst hc1
        have hrb := hrec b
        have heb := heps b
        omega

/-- Helper: if `y a + y d = y b + y c` with `a < b < c < d` in a positive `3/2`-orbit,
then `d ≤ a + 6` (hence `d ≤ a + 8`). -/
private lemma four_term_pmmp_span_le_eight (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1) (hy0 : 1 ≤ y 0)
    (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (heq : y a + y d = y b + y c) :
    d ≤ a + 8 := by
  have hmono := orbit_strictMono y ε hrec hy0
  have hya_pos : 1 ≤ y a := orbit_pos y ε hrec hy0 a
  have hybc : y b < y c := hmono hbc
  -- First show d = c + 1
  have hd1 : d = c + 1 := by
    by_contra h
    have hge : c + 2 ≤ d := by omega
    have h2 : 9 * y c ≤ 4 * y (c + 2) := by simpa using orbit_pow_lower_nat y ε hrec 2 c
    have hmono_d : y (c + 2) ≤ y d := hmono.monotone hge
    omega
  subst hd1
  -- Next show c = b + 1
  have hrc := hrec c
  have hec := heps c
  have hc1 : c = b + 1 := by
    by_contra h
    have hge : b + 2 ≤ c := by omega
    have h2 : 9 * y b ≤ 4 * y (b + 2) := by simpa using orbit_pow_lower_nat y ε hrec 2 b
    have hmono_c : y (b + 2) ≤ y c := hmono.monotone hge
    omega
  subst hc1
  -- Next show b ≤ a + 4 (so d ≤ a + 6 ≤ a + 8)
  have hrb := hrec b
  have heb := heps b
  have hba_le4 : b ≤ a + 4 := by
    by_contra h
    have hge : a + 5 ≤ b := by omega
    have h5 : 243 * y a ≤ 32 * y (a + 5) := by simpa using orbit_pow_lower_nat y ε hrec 5 a
    have hmono_b : y (a + 5) ≤ y b := hmono.monotone hge
    omega
  omega

/-- **Sharp Span Bound for Weight-≤4 `Z_0 = 0` Vectors (`weight_le_four_Z0_zero_span_le_eight`):**
For any positive `3/2`-orbit and any `v : Fin M → ℤ` with `|v i| ≤ 1`, Hamming weight `≤ 4`,
and `Z_0(v) = 0`, any two indices in the support of `v` lie within distance `8`. -/
theorem weight_le_four_Z0_zero_span_le_eight (y ε : ℕ → ℕ) (M : ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (v : Fin M → ℤ)
    (hv_bound : ∀ i : Fin M, |v i| ≤ 1)
    (hv_wt : (Finset.univ.filter (fun i : Fin M => v i ≠ 0)).card ≤ 4)
    (hv_Z0 : ∑ i : Fin M, (y i.1 : ℤ) * v i = 0) :
    ∀ i j : Fin M, v i ≠ 0 → v j ≠ 0 → i.1 ≤ j.1 + 8 := by
  set S : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => v i ≠ 0)
  have hsum_S : ∑ i ∈ S, (y i.1 : ℤ) * v i = 0 := by
    rw [← hv_Z0]
    refine Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)
    have hv0 : v i = 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact hi
    simp [hv0]
  have hmono := orbit_strictMono y ε hrec hy0
  -- Sort S into a strictly increasing list of length ≤ 4
  set L := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort _
  have hL_le : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := S.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    have hand := hL_le.and hL_nodup
    exact hand.imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hL_sum : (L.map (fun i : Fin M => (y i.1 : ℤ) * v i)).sum = 0 := by
    rw [← hsum_S]
    have htoFinset : L.toFinset = S := Finset.sort_toFinset S (· ≤ ·)
    rw [← htoFinset, List.sum_toFinset _ hL_nodup]
  have hmem_L : ∀ i : Fin M, v i ≠ 0 → i ∈ L := by
    intro i hi
    exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hmem_S_of_L : ∀ i : Fin M, i ∈ L → i ∈ S := fun i hi =>
    (Finset.mem_sort (· ≤ ·)).mp hi
  -- Helper: any v i with v i ≠ 0 is ±1
  have hpm1 : ∀ i : Fin M, v i ≠ 0 → v i = 1 ∨ v i = -1 := by
    intro i hi
    have hb := hv_bound i
    rw [abs_le] at hb
    omega
  -- Case split on L
  rcases hL_eq : L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · -- w = 0
    intro i _ hi
    have := hmem_L i hi
    rw [hL_eq] at this
    simp at this
  · -- w = 1: impossible
    rw [hL_eq] at hL_sum
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hL_sum
    have ha_mem : a ∈ S := hmem_S_of_L a (by rw [hL_eq]; simp)
    have hva : v a ≠ 0 := (Finset.mem_filter.mp ha_mem).2
    have hya : 1 ≤ y a.1 := orbit_pos y ε hrec hy0 a.1
    exfalso
    rcases hpm1 a hva with ha1 | ha1 <;> rw [ha1] at hL_sum <;> omega
  · -- w = 2: impossible
    rw [hL_eq] at hL_sum hL_sorted
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hL_sum
    have hab : a.1 < b.1 := (List.pairwise_cons.mp hL_sorted).1 b (by simp)
    have ha_mem : a ∈ S := hmem_S_of_L a (by rw [hL_eq]; simp)
    have hb_mem : b ∈ S := hmem_S_of_L b (by rw [hL_eq]; simp)
    have hya : 1 ≤ y a.1 := orbit_pos y ε hrec hy0 a.1
    have hyab : y a.1 < y b.1 := hmono hab
    exfalso
    rcases hpm1 a (Finset.mem_filter.mp ha_mem).2 with ha1 | ha1 <;>
    rcases hpm1 b (Finset.mem_filter.mp hb_mem).2 with hb1 | hb1 <;>
    rw [ha1, hb1] at hL_sum <;> omega
  · -- w = 3: c ≤ a + 2 ≤ a + 8
    rw [hL_eq] at hL_sum hL_sorted
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hL_sum
    have hab : a.1 < b.1 := (List.pairwise_cons.mp hL_sorted).1 b (by simp)
    have hbc : b.1 < c.1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sorted).2).1 c (by simp)
    have ha_mem : a ∈ S := hmem_S_of_L a (by rw [hL_eq]; simp)
    have hb_mem : b ∈ S := hmem_S_of_L b (by rw [hL_eq]; simp)
    have hc_mem : c ∈ S := hmem_S_of_L c (by rw [hL_eq]; simp)
    have hya : 1 ≤ y a.1 := orbit_pos y ε hrec hy0 a.1
    have hyab : y a.1 < y b.1 := hmono hab
    have hybc : y b.1 < y c.1 := hmono hbc
    -- Deduce y c = y a + y b
    have hyeq : y c.1 = y a.1 + y b.1 := by
      rcases hpm1 a (Finset.mem_filter.mp ha_mem).2 with ha1 | ha1 <;>
      rcases hpm1 b (Finset.mem_filter.mp hb_mem).2 with hb1 | hb1 <;>
      rcases hpm1 c (Finset.mem_filter.mp hc_mem).2 with hc1 | hc1 <;>
      rw [ha1, hb1, hc1] at hL_sum <;> omega
    -- Show c.1 ≤ a.1 + 2
    have hcb : c.1 = b.1 + 1 := by
      by_contra h
      have hge : b.1 + 2 ≤ c.1 := by omega
      have h2 : 9 * y b.1 ≤ 4 * y (b.1 + 2) := by simpa using orbit_pow_lower_nat y ε hrec 2 b.1
      have hmono_c : y (b.1 + 2) ≤ y c.1 := hmono.monotone hge
      omega
    have hrb := hrec b.1
    have heb := heps b.1
    have hba : b.1 = a.1 + 1 := by
      by_contra h
      have hge : a.1 + 2 ≤ b.1 := by omega
      have h2 : 9 * y a.1 ≤ 4 * y (a.1 + 2) := by simpa using orbit_pow_lower_nat y ε hrec 2 a.1
      have hmono_b : y (a.1 + 2) ≤ y b.1 := hmono.monotone hge
      rw [hcb] at hyeq
      omega
    intro i j hi hj
    have hiL := hmem_L i hi
    have hjL := hmem_L j hj
    rw [hL_eq] at hiL hjL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hiL hjL
    rcases hiL with rfl | rfl | rfl <;> rcases hjL with rfl | rfl | rfl <;> omega
  · -- w ≥ 4, so rest = [] since card ≤ 4
    have hrest : rest = [] := by
      have hlen : L.length ≤ 4 := by rw [hL_len]; exact hv_wt
      rw [hL_eq] at hlen
      cases rest with
      | nil => rfl
      | cons _ _ => simp at hlen; omega
    subst hrest
    rw [hL_eq] at hL_sum hL_sorted
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hL_sum
    have hab : a.1 < b.1 := (List.pairwise_cons.mp hL_sorted).1 b (by simp)
    have hbc : b.1 < c.1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sorted).2).1 c (by simp)
    have hcd : c.1 < d.1 :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sorted).2).2).1 d (by simp)
    have ha_mem : a ∈ S := hmem_S_of_L a (by rw [hL_eq]; simp)
    have hb_mem : b ∈ S := hmem_S_of_L b (by rw [hL_eq]; simp)
    have hc_mem : c ∈ S := hmem_S_of_L c (by rw [hL_eq]; simp)
    have hd_mem : d ∈ S := hmem_S_of_L d (by rw [hL_eq]; simp)
    have hya : 1 ≤ y a.1 := orbit_pos y ε hrec hy0 a.1
    have hyab : y a.1 < y b.1 := hmono hab
    have hybc : y b.1 < y c.1 := hmono hbc
    have hycd : y c.1 < y d.1 := hmono hcd
    have hda : d.1 ≤ a.1 + 8 := by
      rcases hpm1 a (Finset.mem_filter.mp ha_mem).2 with ha1 | ha1 <;>
      rcases hpm1 b (Finset.mem_filter.mp hb_mem).2 with hb1 | hb1 <;>
      rcases hpm1 c (Finset.mem_filter.mp hc_mem).2 with hc1 | hc1 <;>
      rcases hpm1 d (Finset.mem_filter.mp hd_mem).2 with hd1 | hd1 <;>
      rw [ha1, hb1, hc1, hd1] at hL_sum
      · omega
      · exact four_term_pppm_span_le_eight y ε hrec heps hy0 a.1 b.1 c.1 d.1 hab hbc hcd (by omega)
      · omega
      · omega
      · omega
      · omega
      · exact four_term_pmmp_span_le_eight y ε hrec heps hy0 a.1 b.1 c.1 d.1 hab hbc hcd (by omega)
      · omega
      · omega
      · exact four_term_pmmp_span_le_eight y ε hrec heps hy0 a.1 b.1 c.1 d.1 hab hbc hcd (by omega)
      · omega
      · omega
      · omega
      · omega
      · exact four_term_pppm_span_le_eight y ε hrec heps hy0 a.1 b.1 c.1 d.1 hab hbc hcd (by omega)
      · omega
    intro i j hi hj
    have hiL := hmem_L i hi
    have hjL := hmem_L j hj
    rw [hL_eq] at hiL hjL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hiL hjL
    rcases hiL with rfl | rfl | rfl | rfl <;> rcases hjL with rfl | rfl | rfl | rfl <;> omega

/-- **Bonus Theorem (`weight_le_four_all_span_exclusion`):**
For any positive `3/2`-orbit, under dominance `3 * (3/2)^(M - 1) * (y 0 + 1) < 2^L`, `19 ≤ L`,
and window non-vanishing `∀ a < M, ∃ m < L, ε (a + m) ≠ 0`, NO nonzero `{-1, 0, 1}` vector
`v : Fin M → ℤ` of Hamming weight `≤ 4` can lie in `ker(W_{L, M})` regardless of span. -/
theorem weight_le_four_all_span_exclusion (y ε : ℕ → ℕ) (L M : ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (v : Fin M → ℤ)
    (hv_ne : ∃ i : Fin M, v i ≠ 0)
    (hv_bound : ∀ i : Fin M, |v i| ≤ 1)
    (hv_wt : (Finset.univ.filter (fun i : Fin M => v i ≠ 0)).card ≤ 4)
    (hv_ker : ∀ m < L, ∑ i : Fin M, (ε (m + i.1) : ℤ) * v i = 0)
    (hdom : (3 : ℝ) * (3 / 2 : ℝ) ^ (M - 1) * ((y 0 : ℝ) + 1) < (2 : ℝ) ^ L)
    (hL : 19 ≤ L)
    (hnonvan : ∀ a < M, ∃ m < L, ε (a + m) ≠ 0) :
    False := by
  -- M ≥ 1 since hv_ne gives an element of Fin M
  obtain ⟨i0, hi0⟩ := hv_ne
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by have := i0.2; omega⟩
  simp only [Nat.add_sub_cancel] at hdom
  -- Step 1: Z_0(v) = 0 from dominance
  have hZ0 : ∑ i : Fin (M' + 1), (y i.1 : ℤ) * v i = 0 := by
    have hdom1 : (3 : ℝ) * ((1 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ (0 + M') * ((y 0 : ℝ) + 1) < (2 : ℝ) ^ L := by
      simpa using hdom
    have hker0 : ∀ m < L, ∑ i : Fin (M' + 1), (ε (0 + m + i.1) : ℤ) * v i = 0 := by
      simpa using hv_ker
    have h := (kernel_Z0_ZL_eq_zero y ε 0 M' L 1 hrec heps le_rfl v hv_bound hker0 hdom1).1
    simpa using h
  -- Step 2: Find min and max of supp(v)
  set S : Finset (Fin (M' + 1)) := Finset.univ.filter (fun i => v i ≠ 0)
  have hS_ne : S.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
  set i_min : Fin (M' + 1) := S.min' hS_ne
  set i_max : Fin (M' + 1) := S.max' hS_ne
  have hmin_mem : v i_min ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
  have hmax_mem : v i_max ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hmin_le : ∀ i : Fin (M' + 1), v i ≠ 0 → i_min.1 ≤ i.1 := fun i hi =>
    S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hle_max : ∀ i : Fin (M' + 1), v i ≠ 0 → i.1 ≤ i_max.1 := fun i hi =>
    S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hmin_le_max : i_min.1 ≤ i_max.1 := hmin_le i_max hmax_mem
  -- Step 3: Sharp span bound r := i_max - i_min ≤ 8
  set r : ℕ := i_max.1 - i_min.1
  have hr_le8 : r ≤ 8 := by
    have hspan8 := weight_le_four_Z0_zero_span_le_eight y ε (M' + 1) hrec heps hy0 v hv_bound hv_wt hZ0
      i_max i_min hmax_mem hmin_mem
    omega
  -- Step 4: Restrict v to Fin (r + 1) starting at a = i_min.1
  let v' : Fin (r + 1) → ℤ := fun j => v ⟨i_min.1 + j.1, by omega⟩
  have hv'_ne : ∃ j : Fin (r + 1), v' j ≠ 0 := ⟨⟨0, Nat.succ_pos r⟩, by simpa [v'] using hmin_mem⟩
  have hv'_bound : ∀ j : Fin (r + 1), |v' j| ≤ ((1 : ℕ) : ℤ) := fun j => hv_bound _
  have hv'_ker : ∀ m < L, ∑ j : Fin (r + 1), (ε (i_min.1 + m + j.1) : ℤ) * v' j = 0 := by
    intro m hm
    have hker_m := hv_ker m hm
    rw [← hker_m]
    -- Both sums equal the sum over S
    have hlhs : ∑ j : Fin (r + 1), (ε (i_min.1 + m + j.1) : ℤ) * v' j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (M' + 1) => i_min.1 ≤ i.1 ∧ i.1 ≤ i_max.1),
          (ε (m + i.1) : ℤ) * v i := by
      refine Finset.sum_bij (fun (j : Fin (r + 1)) _ => (⟨i_min.1 + j.1, by omega⟩ : Fin (M' + 1)))
        ?_ ?_ ?_ ?_
      · intro j _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j1 _ j2 _ h
        ext
        have := congrArg Fin.val h
        dsimp at this
        omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨i.1 - i_min.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        dsimp
        omega
      · intro j _
        dsimp only [v']
        rw [show i_min.1 + m + j.1 = m + (i_min.1 + j.1) by omega]
    rw [hlhs]
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    have hv0 : v i = 0 := by
      by_contra hne
      have h1 := hmin_le i hne
      have h2 := hle_max i hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
    simp [hv0]
  have hdom' : (3 : ℝ) * ((1 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ (i_min.1 + r) * ((y 0 : ℝ) + 1) < (2 : ℝ) ^ L := by
    have hpow : (3 / 2 : ℝ) ^ (i_min.1 + r) ≤ (3 / 2 : ℝ) ^ M' :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hle : (3 : ℝ) * (3 / 2 : ℝ) ^ (i_min.1 + r) * ((y 0 : ℝ) + 1) ≤
        (3 : ℝ) * (3 / 2 : ℝ) ^ M' * ((y 0 : ℝ) + 1) := by gcongr
    simp only [Nat.cast_one, mul_one]
    linarith
  have hspan' : (2 : ℝ) ^ r * (r : ℝ) * ((1 : ℕ) : ℝ) ≤ (y 0 : ℝ) * (3 / 2 : ℝ) ^ (i_min.1 + L) := by
    have h1 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ 8 := pow_le_pow_right₀ (by norm_num) hr_le8
    have h2 : (r : ℝ) ≤ 8 := by exact_mod_cast hr_le8
    have h3 : (2 : ℝ) ^ 8 * 8 ≤ (3 / 2 : ℝ) ^ 19 := by norm_num
    have h4 : (3 / 2 : ℝ) ^ 19 ≤ (3 / 2 : ℝ) ^ (i_min.1 + L) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hy0_ge1 : (1 : ℝ) ≤ (y 0 : ℝ) := by exact_mod_cast hy0
    have hlhs : (2 : ℝ) ^ r * (r : ℝ) * ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 8 * 8 := by
      simp only [Nat.cast_one, mul_one]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r]
    have hrhs : (3 / 2 : ℝ) ^ 19 ≤ (y 0 : ℝ) * (3 / 2 : ℝ) ^ (i_min.1 + L) := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 19]
    exact le_trans hlhs (le_trans h3 hrhs)
  have hnonvan' : ∃ m < L + r, ε (i_min.1 + m) ≠ 0 := by
    obtain ⟨m, hm, hne⟩ := hnonvan i_min.1 i_min.2
    exact ⟨m, by omega, hne⟩
  exact span_limited_short_vector_exclusion y ε hrec heps hy0 i_min.1 r L 1 le_rfl v'
    hv'_ne hv'_bound hv'_ker hdom' hspan' hnonvan'

/-! ## Section 3: Theorem B1 (`quotient_Q_LM_H32_height_lower_bound`) -/

/-- Exact `ℓ_2` lower bound for `M = K + 2`. -/
private lemma two_S_sub_three_l2_ge_succ (K : ℕ)
    (v : Fin (K + 2) → ℤ) (u : Fin (K + 1) → ℤ)
    (h0 : v 0 = -3 * u 0)
    (hmid : ∀ i : Fin K, v (Fin.succ (Fin.castSucc i)) = 2 * u (Fin.castSucc i) - 3 * u (Fin.succ i))
    (hlast : v (Fin.succ (Fin.last K)) = 2 * u (Fin.last K)) :
    ∑ j : Fin (K + 1), (u j : ℝ) ^ 2 ≤ ∑ i : Fin (K + 2), (v i : ℝ) ^ 2 := by
  have hid : (∑ i : Fin (K + 2), (v i : ℝ) ^ 2) - (∑ j : Fin (K + 1), (u j : ℝ) ^ 2) =
      6 * (u 0 : ℝ) ^ 2 + 6 * (u (Fin.last K) : ℝ) ^ 2 +
      6 * ∑ i : Fin K, ((u (Fin.castSucc i) : ℝ) - (u (Fin.succ i) : ℝ)) ^ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hv0 : (v 0 : ℝ) = -3 * (u 0 : ℝ) := by exact_mod_cast h0
    have hvl : (v (Fin.succ (Fin.last K)) : ℝ) = 2 * (u (Fin.last K) : ℝ) := by
      exact_mod_cast hlast
    have hvm : ∑ i : Fin K, (v (Fin.succ (Fin.castSucc i)) : ℝ) ^ 2 =
        ∑ i : Fin K, (2 * (u (Fin.castSucc i) : ℝ) - 3 * (u (Fin.succ i) : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hm : (v (Fin.succ (Fin.castSucc i)) : ℝ) =
          2 * (u (Fin.castSucc i) : ℝ) - 3 * (u (Fin.succ i) : ℝ) := by
        exact_mod_cast hmid i
      rw [hm]
    rw [hv0, hvl, hvm]
    have hsum_cast : ∑ j : Fin (K + 1), (u j : ℝ) ^ 2 =
        (∑ i : Fin K, (u (Fin.castSucc i) : ℝ) ^ 2) + (u (Fin.last K) : ℝ) ^ 2 :=
      Fin.sum_univ_castSucc _
    have hsum_succ : ∑ j : Fin (K + 1), (u j : ℝ) ^ 2 =
        (u 0 : ℝ) ^ 2 + (∑ i : Fin K, (u (Fin.succ i) : ℝ) ^ 2) :=
      Fin.sum_univ_succ _
    have hexp_v : ∑ i : Fin K, (2 * (u (Fin.castSucc i) : ℝ) - 3 * (u (Fin.succ i) : ℝ)) ^ 2 =
        4 * (∑ i : Fin K, (u (Fin.castSucc i) : ℝ) ^ 2) -
        12 * (∑ i : Fin K, (u (Fin.castSucc i) : ℝ) * (u (Fin.succ i) : ℝ)) +
        9 * (∑ i : Fin K, (u (Fin.succ i) : ℝ) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hexp_sq : ∑ i : Fin K, ((u (Fin.castSucc i) : ℝ) - (u (Fin.succ i) : ℝ)) ^ 2 =
        (∑ i : Fin K, (u (Fin.castSucc i) : ℝ) ^ 2) -
        2 * (∑ i : Fin K, (u (Fin.castSucc i) : ℝ) * (u (Fin.succ i) : ℝ)) +
        (∑ i : Fin K, (u (Fin.succ i) : ℝ) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hexp_v, hexp_sq]
    linarith
  have hnonneg : (0 : ℝ) ≤ 6 * (u 0 : ℝ) ^ 2 + 6 * (u (Fin.last K) : ℝ) ^ 2 +
      6 * ∑ i : Fin K, ((u (Fin.castSucc i) : ℝ) - (u (Fin.succ i) : ℝ)) ^ 2 := by
    have hsum_nn : 0 ≤ ∑ i : Fin K, ((u (Fin.castSucc i) : ℝ) - (u (Fin.succ i) : ℝ)) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    positivity
  linarith

/-- Exact `ℓ_2` lower bound for `D = 2S - 3I`: `∑ u_j^2 ≤ ∑ v_i^2`. -/
private lemma two_S_sub_three_l2_ge {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ)
    (hprod : IsTwoSSubThreeProduct hM v u) :
    ∑ j : Fin (M - 1), (u j : ℝ) ^ 2 ≤ ∑ i : Fin M, (v i : ℝ) ^ 2 := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 2 := ⟨M - 2, by omega⟩
  rcases hprod with ⟨h0, hmid, hlast⟩
  exact two_S_sub_three_l2_ge_succ K v u h0 (fun i => hmid i.1 (by omega)) hlast

/-- **Theorem B1 (`quotient_Q_LM_H32_height_lower_bound`):**
For `2 ≤ M` and any `v ∈ ker(W_{L, M}) ∩ H_{3/2}` (`P_v(3/2) = 0`), there is a unique
`u : Fin (M - 1) → ℤ` with `v = Du` (`IsTwoSSubThreeProduct hM v u`), satisfying:
1. Exact `ℤ`-saturation: `u ∈ ker(W_{L+1, M-1}) ↔ Z_0(v) = 0`;
2. If `Z_0(v) ≠ 0` and `∀ i, |v i| ≤ B`, then:
   - `(2 : ℝ) ^ L ≤ (∑ j : Fin (M - 1), (ε j.1 : ℝ)) * (B : ℝ)`,
   - `(2 : ℝ) ^ L ≤ ((M - 1 : ℕ) : ℝ) * (B : ℝ)`, and
   - `(2 : ℝ) ^ (2 * L) ≤ (∑ j : Fin (M - 1), (ε j.1 : ℝ)) * (∑ i : Fin M, (v i : ℝ) ^ 2)`. -/
theorem quotient_Q_LM_H32_height_lower_bound (y ε : ℕ → ℕ) (L M B : ℕ) (hM : 2 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (v : Fin M → ℤ)
    (hv_bound : ∀ i : Fin M, |v i| ≤ (B : ℤ))
    (hv_ker : ∀ m < L, ∑ i : Fin M, (ε (m + i.1) : ℤ) * v i = 0)
    (hH32 : ∑ i : Fin M, (v i : ℚ) * (3 / 2 : ℚ) ^ i.1 = 0) :
    ∃! u : Fin (M - 1) → ℤ,
      IsTwoSSubThreeProduct hM v u ∧
      ((∀ m < L + 1, ∑ j : Fin (M - 1), (ε (m + j.1) : ℤ) * u j = 0) ↔
        ∑ i : Fin M, (y i.1 : ℤ) * v i = 0) ∧
      (∑ i : Fin M, (y i.1 : ℤ) * v i ≠ 0 →
        (2 : ℝ) ^ L ≤ (∑ j : Fin (M - 1), (ε j.1 : ℝ)) * (B : ℝ) ∧
        (2 : ℝ) ^ L ≤ ((M - 1 : ℕ) : ℝ) * (B : ℝ) ∧
        (2 : ℝ) ^ (2 * L) ≤ (∑ j : Fin (M - 1), (ε j.1 : ℝ)) * (∑ i : Fin M, (v i : ℝ) ^ 2)) := by
  -- Convert P_v(3/2) = 0 in ℚ to ∑ v_j * 2^(M - 1 - j) * 3^j = 0 in ℤ
  have hroot_int : ∑ j : Fin M, v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1 = 0 := by
    have hq : ((∑ j : Fin M, v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1 : ℤ) : ℚ) = 0 := by
      push_cast
      have hmul : (2 : ℚ) ^ (M - 1) * (∑ j : Fin M, (v j : ℚ) * (3 / 2 : ℚ) ^ j.1) = 0 := by
        rw [hH32, mul_zero]
      rw [Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hpow : (2 : ℚ) ^ (M - 1) = (2 : ℚ) ^ (M - 1 - j.1) * (2 : ℚ) ^ j.1 := by
        rw [← pow_add, show M - 1 - j.1 + j.1 = M - 1 by omega]
      rw [hpow, div_pow]
      have h2ne : (2 : ℚ) ^ j.1 ≠ 0 := by positivity
      field_simp
    exact_mod_cast hq
  obtain ⟨u, hprod, huniq⟩ := exists_unique_two_S_sub_three_factor hM v hroot_int
  have hZ0_eq_E0 : ∑ i : Fin M, (y i.1 : ℤ) * v i = ∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j := by
    simpa using Z_eq_E_of_two_S_sub_three hM y ε hrec v u hprod 0
  have hiff : (∀ m < L + 1, ∑ j : Fin (M - 1), (ε (m + j.1) : ℤ) * u j = 0) ↔
      ∑ i : Fin M, (y i.1 : ℤ) * v i = 0 := by
    constructor
    · intro hker_u
      rw [hZ0_eq_E0]
      simpa using hker_u 0 (Nat.succ_pos L)
    · intro hZ0 m hm
      induction m with
      | zero => simpa [← hZ0_eq_E0] using hZ0
      | succ k ihk =>
        have hkL : k < L := by omega
        have hEk := ihk (by omega)
        have hker_v := hv_ker k hkL
        have hsbp := summation_by_parts_two_S_sub_three hM v u hprod (fun t => (ε t : ℤ)) k
        rw [hker_v] at hsbp
        have hsplit : ∑ i : Fin (M - 1),
              (2 * (ε (k + i.1 + 1) : ℤ) - 3 * (ε (k + i.1) : ℤ)) * u i =
            2 * (∑ i : Fin (M - 1), (ε ((k + 1) + i.1) : ℤ) * u i) -
            3 * (∑ i : Fin (M - 1), (ε (k + i.1) : ℤ) * u i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hidx : k + i.1 + 1 = (k + 1) + i.1 := by omega
          rw [hidx]; ring
        rw [hsplit, hEk, mul_zero, sub_zero] at hsbp
        omega
  have hbounds : ∑ i : Fin M, (y i.1 : ℤ) * v i ≠ 0 →
      (2 : ℝ) ^ L ≤ (∑ j : Fin (M - 1), (ε j.1 : ℝ)) * (B : ℝ) ∧
      (2 : ℝ) ^ L ≤ ((M - 1 : ℕ) : ℝ) * (B : ℝ) ∧
      (2 : ℝ) ^ (2 * L) ≤ (∑ j : Fin (M - 1), (ε j.1 : ℝ)) * (∑ i : Fin M, (v i : ℝ) ^ 2) := by
    intro hZ0_ne
    have hker0 : ∀ m < L, ∑ i : Fin M, (ε (0 + m + i.1) : ℤ) * v i = 0 := by simpa using hv_ker
    have hdvd : (2 : ℤ) ^ L ∣ ∑ i : Fin M, (y i.1 : ℤ) * v i := by
      simpa using (kernel_Z_recurrence_and_dvd y ε 0 M L hrec v hker0).2
    have h2L_le_int : (2 : ℤ) ^ L ≤ |∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j| := by
      rw [← hZ0_eq_E0]
      exact Int.le_of_dvd (abs_pos.mpr hZ0_ne) (dvd_abs_of_dvd hdvd)
    have h2L_le_R : (2 : ℝ) ^ L ≤ |∑ j : Fin (M - 1), (ε j.1 : ℝ) * (u j : ℝ)| := by
      have h : ((2 : ℤ) ^ L : ℝ) ≤ (|∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j| : ℝ) := by
        exact_mod_cast h2L_le_int
      push_cast at h
      exact h
    have hu_bound : ∀ j : Fin (M - 1), |u j| ≤ (B : ℤ) :=
      global_two_S_sub_three_descent_linf_bound hM v u B hprod hv_bound
    have hlinf1 : (2 : ℝ) ^ L ≤ (∑ j : Fin (M - 1), (ε j.1 : ℝ)) * (B : ℝ) := by
      calc (2 : ℝ) ^ L
          ≤ |∑ j : Fin (M - 1), (ε j.1 : ℝ) * (u j : ℝ)| := h2L_le_R
        _ ≤ ∑ j : Fin (M - 1), |(ε j.1 : ℝ) * (u j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin (M - 1), (ε j.1 : ℝ) * |(u j : ℝ)| := by
            refine Finset.sum_congr rfl (fun j _ => by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)])
        _ ≤ ∑ j : Fin (M - 1), (ε j.1 : ℝ) * (B : ℝ) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu_bound j) (Nat.cast_nonneg _)
        _ = (∑ j : Fin (M - 1), (ε j.1 : ℝ)) * (B : ℝ) := by rw [Finset.sum_mul]
    have hlinf2 : (2 : ℝ) ^ L ≤ ((M - 1 : ℕ) : ℝ) * (B : ℝ) := by
      have hsum_le : ∑ j : Fin (M - 1), (ε j.1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
        calc ∑ j : Fin (M - 1), (ε j.1 : ℝ)
            ≤ ∑ _j : Fin (M - 1), (1 : ℝ) := Finset.sum_le_sum (fun j _ => by exact_mod_cast heps j.1)
          _ = ((M - 1 : ℕ) : ℝ) := by simp
      exact le_trans hlinf1 (mul_le_mul_of_nonneg_right hsum_le (Nat.cast_nonneg _))
    have hl2 : (2 : ℝ) ^ (2 * L) ≤
        (∑ j : Fin (M - 1), (ε j.1 : ℝ)) * (∑ i : Fin M, (v i : ℝ) ^ 2) := by
      have hsq : (2 : ℝ) ^ (2 * L) ≤ (∑ j : Fin (M - 1), (ε j.1 : ℝ) * (u j : ℝ)) ^ 2 := by
        have h1 : ((2 : ℝ) ^ L) ^ 2 ≤ (|∑ j : Fin (M - 1), (ε j.1 : ℝ) * (u j : ℝ)|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2L_le_R 2
        rw [sq_abs, ← pow_mul, mul_comm L 2] at h1
        exact h1
      have hcs : (∑ j : Fin (M - 1), (ε j.1 : ℝ) * (u j : ℝ)) ^ 2 ≤
          (∑ j : Fin (M - 1), (ε j.1 : ℝ) ^ 2) * (∑ j : Fin (M - 1), (u j : ℝ) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j : Fin (M - 1) => (ε j.1 : ℝ)) (fun j : Fin (M - 1) => (u j : ℝ))
      have heps_sq : ∑ j : Fin (M - 1), (ε j.1 : ℝ) ^ 2 = ∑ j : Fin (M - 1), (ε j.1 : ℝ) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hle := heps j.1
        have h01 : ε j.1 = 0 ∨ ε j.1 = 1 := by omega
        rcases h01 with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
      have hl2_u := two_S_sub_three_l2_ge hM v u hprod
      have heps_nn : 0 ≤ ∑ j : Fin (M - 1), (ε j.1 : ℝ) :=
        Finset.sum_nonneg (fun j _ => Nat.cast_nonneg _)
      calc (2 : ℝ) ^ (2 * L)
          ≤ (∑ j : Fin (M - 1), (ε j.1 : ℝ) * (u j : ℝ)) ^ 2 := hsq
        _ ≤ (∑ j : Fin (M - 1), (ε j.1 : ℝ) ^ 2) * (∑ j : Fin (M - 1), (u j : ℝ) ^ 2) := hcs
        _ = (∑ j : Fin (M - 1), (ε j.1 : ℝ)) * (∑ j : Fin (M - 1), (u j : ℝ) ^ 2) := by
            rw [heps_sq]
        _ ≤ (∑ j : Fin (M - 1), (ε j.1 : ℝ)) * (∑ i : Fin M, (v i : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hl2_u heps_nn
    exact ⟨hlinf1, hlinf2, hl2⟩
  refine ⟨u, ⟨hprod, hiff, hbounds⟩, ?_⟩
  rintro u' ⟨hprod', _, _⟩
  exact huniq u' hprod'

/-! ## Section 4: Exact Covolume Exclusion Theorem (Theorem C) -/

/-- Geometric sum upper bound for `‖y_{[0, M)}‖_2^2`:
`5 * ∑ j : Fin M, (y j)^2 < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1))`. -/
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
theorem covolume_exclusion_theorem (y ε : ℕ → ℕ) (L M d : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M)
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
theorem orthogonal_lattice_gram_det_le {d L M : ℕ} (hM : d + L = M)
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
theorem gram_det_covolume_exclusion (y ε : ℕ → ℕ) (L M : ℕ)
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

#print axioms span_limited_short_vector_exclusion
#print axioms weight_le_four_Z0_zero_span_le_eight
#print axioms weight_le_four_all_span_exclusion
#print axioms quotient_Q_LM_H32_height_lower_bound
#print axioms covolume_exclusion_theorem
#print axioms orthogonal_lattice_gram_det_le
#print axioms gram_det_covolume_exclusion

end SpanLimitedAndCovolumeExclusionTheorems
