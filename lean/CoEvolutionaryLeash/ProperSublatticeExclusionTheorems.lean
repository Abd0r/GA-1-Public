import Mathlib

/-!
# GA-1 Proper-Sublattice `Z_0`-Nonvanishing, Covolume Exclusion & Collapse Theorems (Module #54)

Kernel-verified Lean 4 formalization of the Round 14 Attack 1 breakthrough for Benchmark B
(`2 y_{t+1} = 3 y_t + ε_t`, `ε_t ≤ 1`): 100% word-only, `y_0`-independent proper-sublattice
`Z_0`-nonvanishing, covolume exclusion, asymptotic exclusion, and contrapositive structural
collapse laws that shatter the full-lattice `L log(L / K)` covolume wall on `geom13`, `V_sqrt`,
and `rand_gap`.

1. **Section 1 — Word-Only `1D` & `2D` `Z_0`-Nonvanishing:**
   - `intEvalThreeHalves v := ∑ j : Fin M, v j * 2^(M - 1 - j) * 3^j`
   - `one_dim_H32_Z0_nonvanishing`: If `intEvalThreeHalves v = 0`, then the unique integer
     factor `u` with `v = D u` satisfies `E_0(u) = Z_0(v)`, hence `E_0(u) ≠ 0 → Z_0(v) ≠ 0`.
   - `two_dim_sublattice_Z0_nonvanishing`: For ANY `v₁, v₂ : Fin M → ℤ`, the integer combination
     `w := intEvalThreeHalves v₂ • v₁ - intEvalThreeHalves v₁ • v₂` automatically lies in `H_{3/2}`
     (`intEvalThreeHalves w = 0`), uniquely factors as `w = D u` over `ℤ`, and satisfies
     `E_0(u) = intEvalThreeHalves v₂ * Z_0(v₁) - intEvalThreeHalves v₁ * Z_0(v₂)`; hence
     `E_0(u) ≠ 0 → Z_0(v₁) ≠ 0 ∨ Z_0(v₂) ≠ 0`.

2. **Section 2 — `2D` Proper-Sublattice Covolume & Norm Exclusion:**
   - `two_dim_sublattice_covolume_exclusion`: Any linearly independent `v₁, v₂ ∈ ker_ℤ(W_{L, M})`
     with `E_0(u) ≠ 0` satisfies
     `5 * 2^(2 * L) < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * det(B₂ * B₂ᵀ)`.
   - `two_dim_sublattice_norm_exclusion`: Norm corollary
     `5 * 2^(2 * L) < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * ‖v₁‖₂² * ‖v₂‖₂²`.

3. **Section 3 — General `d' ≥ 2` Proper-Sublattice Theorems:**
   - `sublattice_Z0_nonvanishing_of_avoids_Dker`: For any `d' ≥ 2` linearly independent rows
     `B : Matrix (Fin d') (Fin M) ℤ` in `ker_ℤ(W_{L, M})`, if
     `finrank_ℚ (rowSubmodule B ⊓ DkerSubmodule ε L M hM) < d' - 1`, then `∃ k, Z_0(B k) ≠ 0`.
   - `general_sublattice_covolume_exclusion`: Exact covolume exclusion for arbitrary `d' ≥ 2`
     proper sublattices avoiding `D(ker_ℚ(W_{L+1, M-1}))`.

4. **Section 4 — Asymptotic Infinite-Orbit Exclusion:**
   - `asymptotic_two_dim_sublattice_infinite_orbit_exclusion`: Unboundedly small `2D`
     proper-sublattice covolume ratio `(3/2)^(2(M-1)) * det(B₂ B₂ᵀ) / 2^(2L) → 0` with
     `E_0(u) ≠ 0` gives `False`.

5. **Section 5 — Contrapositive Structural Collapse Laws:**
   - `genuine_orbit_short_pair_collapse`: On any positive `3/2`-orbit, every short `2D` pair
     below the covolume threshold MUST satisfy `E_0(u) = 0`.
   - `genuine_orbit_short_sublattice_collapse`: On any positive `3/2`-orbit, every short `d'`-dim
     sublattice below the covolume threshold MUST satisfy
     `d' - 1 ≤ finrank_ℚ (rowSubmodule B ⊓ DkerSubmodule ε L M hM)`.
-/

namespace ProperSublatticeExclusionTheorems

open scoped Matrix

/-! ## Section 0: Reused Standalone Machinery (Module #52) -/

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

/-- Coefficient relation for `P_v(X) = (2X - 3) * P_u(X)` (i.e., `v = D u` over `ℤ`). -/
def IsTwoSSubThreeProduct {M : ℕ} (hM : 2 ≤ M) (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ) : Prop :=
  v ⟨0, by omega⟩ = -3 * u ⟨0, by omega⟩ ∧
  (∀ i : ℕ, (hi : i + 1 < M - 1) →
    v ⟨i + 1, by omega⟩ = 2 * u ⟨i, by omega⟩ - 3 * u ⟨i + 1, hi⟩) ∧
  v ⟨M - 1, by omega⟩ = 2 * u ⟨M - 2, by omega⟩

private lemma exists_unique_two_S_sub_three_factor {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ)
    (hroot : ∑ j : Fin M, v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1 = 0) :
    ∃! u : Fin (M - 1) → ℤ, IsTwoSSubThreeProduct hM v u := by
  let S : ℕ → ℤ := fun k =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 ≤ k),
      v j * (2 : ℤ) ^ (k - j.1) * (3 : ℤ) ^ j.1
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
    · obtain ⟨i0, j0, hne0, hi0, hj0⟩ := htwo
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
    · obtain ⟨i0, hi0⟩ := hZ0_ne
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
  let u : Fin d' → ℝ := B0R *ᵥ vR
  let c : Fin d' → ℝ := G0R⁻¹ *ᵥ u
  let v_perp : Fin M → ℝ := fun j => vR j - ∑ i : Fin d', c i * B0R i j
  have hv_perp_orth : ∀ k : Fin d', ∑ j : Fin M, B0R k j * v_perp j = 0 := by
    intro k
    have h1 : ∑ j : Fin M, B0R k j * v_perp j = u k - (G0R *ᵥ c) k := by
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

/-! ## Section 1: Word-Only `1D` & `2D` `Z_0`-Nonvanishing -/

/-- Cleared-denominator integer evaluation `2^(M - 1) * P_v(3/2) = ∑ v_j * 2^(M - 1 - j) * 3^j`. -/
def intEvalThreeHalves {M : ℕ} (v : Fin M → ℤ) : ℤ :=
  ∑ j : Fin M, v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1

/-- **1D `H_{3/2}` `Z_0`-Nonvanishing (`one_dim_H32_Z0_nonvanishing`):**
For `2 ≤ M` and any `v : Fin M → ℤ` with `intEvalThreeHalves v = 0`, there is a unique
`u : Fin (M - 1) → ℤ` with `v = D u` (`IsTwoSSubThreeProduct hM v u`), satisfying
`E_0(u) = Z_0(v)` and hence `E_0(u) ≠ 0 → Z_0(v) ≠ 0`. -/
theorem one_dim_H32_Z0_nonvanishing (y ε : ℕ → ℕ) (M : ℕ) (hM : 2 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (v : Fin M → ℤ)
    (hroot : intEvalThreeHalves v = 0) :
    ∃! u : Fin (M - 1) → ℤ,
      IsTwoSSubThreeProduct hM v u ∧
      ∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j = ∑ j : Fin M, (y j.1 : ℤ) * v j ∧
      (∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j ≠ 0 → ∑ j : Fin M, (y j.1 : ℤ) * v j ≠ 0) := by
  obtain ⟨u, hprod, huniq⟩ := exists_unique_two_S_sub_three_factor hM v hroot
  have hEZ : ∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j = ∑ j : Fin M, (y j.1 : ℤ) * v j := by
    simpa using (Z_eq_E_of_two_S_sub_three hM y ε hrec v u hprod 0).symm
  refine ⟨u, ⟨hprod, hEZ, fun hne => by rwa [← hEZ]⟩, ?_⟩
  rintro u' ⟨hprod', _, _⟩
  exact huniq u' hprod'

/-- **2D Proper-Sublattice `Z_0`-Nonvanishing (`two_dim_sublattice_Z0_nonvanishing`):**
For `2 ≤ M` and ANY `v₁, v₂ : Fin M → ℤ`, the integer combination
`w := intEvalThreeHalves v₂ • v₁ - intEvalThreeHalves v₁ • v₂` automatically lies in `H_{3/2}`
(`intEvalThreeHalves w = 0`), uniquely factors as `w = D u` over `ℤ`, and satisfies the exact
`y_0`-independent identity:
`∑ j : Fin (M - 1), (ε j : ℤ) * u j = intEvalThreeHalves v₂ * Z_0(v₁) - intEvalThreeHalves v₁ * Z_0(v₂)`.
Consequently, `E_0(u) ≠ 0` unconditionally forces `Z_0(v₁) ≠ 0 ∨ Z_0(v₂) ≠ 0`. -/
theorem two_dim_sublattice_Z0_nonvanishing (y ε : ℕ → ℕ) (M : ℕ) (hM : 2 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (v₁ v₂ : Fin M → ℤ) :
    let w : Fin M → ℤ := fun j => intEvalThreeHalves v₂ * v₁ j - intEvalThreeHalves v₁ * v₂ j
    intEvalThreeHalves w = 0 ∧
    ∃! u : Fin (M - 1) → ℤ,
      IsTwoSSubThreeProduct hM w u ∧
      ∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j =
        intEvalThreeHalves v₂ * (∑ j : Fin M, (y j.1 : ℤ) * v₁ j) -
        intEvalThreeHalves v₁ * (∑ j : Fin M, (y j.1 : ℤ) * v₂ j) ∧
      (∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j ≠ 0 →
        (∑ j : Fin M, (y j.1 : ℤ) * v₁ j ≠ 0) ∨ (∑ j : Fin M, (y j.1 : ℤ) * v₂ j ≠ 0)) := by
  dsimp only
  set w : Fin M → ℤ := fun j => intEvalThreeHalves v₂ * v₁ j - intEvalThreeHalves v₁ * v₂ j
  have hroot : intEvalThreeHalves w = 0 := by
    change ∑ j : Fin M,
        (intEvalThreeHalves v₂ * v₁ j - intEvalThreeHalves v₁ * v₂ j) *
          (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1 = 0
    have hsplit : ∑ j : Fin M,
        (intEvalThreeHalves v₂ * v₁ j - intEvalThreeHalves v₁ * v₂ j) *
          (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1 =
        intEvalThreeHalves v₂ * (∑ j : Fin M, v₁ j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1) -
        intEvalThreeHalves v₁ * (∑ j : Fin M, v₂ j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hsplit]
    dsimp only [intEvalThreeHalves]
    ring
  obtain ⟨u, hprod, huniq⟩ := exists_unique_two_S_sub_three_factor hM w hroot
  have hEZ : ∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j =
      intEvalThreeHalves v₂ * (∑ j : Fin M, (y j.1 : ℤ) * v₁ j) -
      intEvalThreeHalves v₁ * (∑ j : Fin M, (y j.1 : ℤ) * v₂ j) := by
    have hZE : ∑ j : Fin M, (y j.1 : ℤ) * w j = ∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j := by
      simpa using Z_eq_E_of_two_S_sub_three hM y ε hrec w u hprod 0
    rw [← hZE]
    dsimp only [w]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  refine ⟨hroot, u, ⟨hprod, hEZ, ?_⟩, ?_⟩
  · intro hne
    by_contra hall
    push Not at hall
    rcases hall with ⟨h1, h2⟩
    rw [h1, h2, mul_zero, mul_zero, sub_self] at hEZ
    exact hne hEZ
  · rintro u' ⟨hprod', _, _⟩
    exact huniq u' hprod'

/-! ## Section 2: `2D` Proper-Sublattice Covolume & Norm Exclusion -/

/-- **2D Proper-Sublattice Covolume Exclusion (`two_dim_sublattice_covolume_exclusion`):**
For `2 ≤ M`, any positive `3/2`-orbit, and any two linearly independent vectors
`v₁, v₂ ∈ ker_ℤ(W_{L, M})`, if the unique integer factor `u` of
`w = intEvalThreeHalves v₂ • v₁ - intEvalThreeHalves v₁ • v₂ = D u` satisfies `E_0(u) ≠ 0`
(a 100% word-only, `y_0`-independent condition), then setting `B₂ := ![v₁, v₂]`:
1. `2^(2 * L) ≤ (∑ j, (y j)^2) * det(B₂ * B₂ᵀ)`, and
2. `5 * 2^(2 * L) < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * det(B₂ * B₂ᵀ)`. -/
theorem two_dim_sublattice_covolume_exclusion (y ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (v₁ v₂ : Fin M → ℤ)
    (hind : LinearIndependent ℝ (fun i : Fin 2 => fun j : Fin M => ((![v₁, v₂] i j : ℤ) : ℝ)))
    (hker₁ : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₁ j = 0)
    (hker₂ : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₂ j = 0)
    (u : Fin (M - 1) → ℤ)
    (hprod : IsTwoSSubThreeProduct hM
      (fun j => intEvalThreeHalves v₂ * v₁ j - intEvalThreeHalves v₁ * v₂ j) u)
    (hE0 : ∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j ≠ 0) :
    let B₂ : Matrix (Fin 2) (Fin M) ℤ := ![v₁, v₂]
    (2 : ℝ) ^ (2 * L) ≤
      (∑ j : Fin M, (y j.1 : ℝ) ^ 2) * Matrix.det ((B₂ * B₂ᵀ).map (Int.cast : ℤ → ℝ)) ∧
    5 * (2 : ℝ) ^ (2 * L) <
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
        Matrix.det ((B₂ * B₂ᵀ).map (Int.cast : ℤ → ℝ)) := by
  dsimp only
  let B₂ : Matrix (Fin 2) (Fin M) ℤ := ![v₁, v₂]
  have h2d := two_dim_sublattice_Z0_nonvanishing y ε M hM hrec v₁ v₂
  obtain ⟨hroot, u₀, ⟨hprod₀, _, himp₀⟩, _⟩ := h2d
  have hu_eq : u = u₀ := by
    obtain ⟨u₁, _, huniq₁⟩ := exists_unique_two_S_sub_three_factor hM _ hroot
    exact (huniq₁ u hprod).trans (huniq₁ u₀ hprod₀).symm
  subst hu_eq
  have hZ0_or := himp₀ hE0
  have hZ0_ne : ∃ k : Fin 2, ∑ j : Fin M, (y j.1 : ℤ) * B₂ k j ≠ 0 := by
    rcases hZ0_or with h1 | h2
    · exact ⟨0, by simpa [B₂] using h1⟩
    · exact ⟨1, by simpa [B₂] using h2⟩
  have hker : ∀ k : Fin 2, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B₂ k j = 0 := by
    intro k m hm
    fin_cases k
    · simpa [B₂] using hker₁ m hm
    · simpa [B₂] using hker₂ m hm
  exact covolume_exclusion_theorem y ε L M 2 (by omega) (by omega) hrec heps B₂ hind hker hZ0_ne

/-- **2D Proper-Sublattice Norm Exclusion (`two_dim_sublattice_norm_exclusion`):**
Hadamard/Cauchy–Schwarz norm corollary of `two_dim_sublattice_covolume_exclusion`:
`5 * 2^(2 * L) < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * (∑ (v₁ j)^2) * (∑ (v₂ j)^2)`. -/
theorem two_dim_sublattice_norm_exclusion (y ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (v₁ v₂ : Fin M → ℤ)
    (hind : LinearIndependent ℝ (fun i : Fin 2 => fun j : Fin M => ((![v₁, v₂] i j : ℤ) : ℝ)))
    (hker₁ : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₁ j = 0)
    (hker₂ : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₂ j = 0)
    (u : Fin (M - 1) → ℤ)
    (hprod : IsTwoSSubThreeProduct hM
      (fun j => intEvalThreeHalves v₂ * v₁ j - intEvalThreeHalves v₁ * v₂ j) u)
    (hE0 : ∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j ≠ 0) :
    5 * (2 : ℝ) ^ (2 * L) <
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
        (∑ j : Fin M, (v₁ j : ℝ) ^ 2) * (∑ j : Fin M, (v₂ j : ℝ) ^ 2) := by
  let B₂ : Matrix (Fin 2) (Fin M) ℤ := ![v₁, v₂]
  have hcov := (two_dim_sublattice_covolume_exclusion y ε L M hM hrec heps v₁ v₂ hind
    hker₁ hker₂ u hprod hE0).2
  have hdet_le : Matrix.det ((B₂ * B₂ᵀ).map (Int.cast : ℤ → ℝ)) ≤
      (∑ j : Fin M, (v₁ j : ℝ) ^ 2) * (∑ j : Fin M, (v₂ j : ℝ) ^ 2) := by
    rw [Matrix.det_fin_two]
    have h00 : ((B₂ * B₂ᵀ).map (Int.cast : ℤ → ℝ)) 0 0 = ∑ j : Fin M, (v₁ j : ℝ) ^ 2 := by
      rw [Matrix.map_apply, Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply]
      simp [B₂, sq]
    have h11 : ((B₂ * B₂ᵀ).map (Int.cast : ℤ → ℝ)) 1 1 = ∑ j : Fin M, (v₂ j : ℝ) ^ 2 := by
      rw [Matrix.map_apply, Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply]
      simp [B₂, sq]
    have h01 : ((B₂ * B₂ᵀ).map (Int.cast : ℤ → ℝ)) 0 1 =
        ∑ j : Fin M, (v₁ j : ℝ) * (v₂ j : ℝ) := by
      rw [Matrix.map_apply, Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply]
      simp [B₂]
    have h10 : ((B₂ * B₂ᵀ).map (Int.cast : ℤ → ℝ)) 1 0 =
        ∑ j : Fin M, (v₁ j : ℝ) * (v₂ j : ℝ) := by
      rw [Matrix.map_apply, Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply]
      simp [B₂, mul_comm]
    rw [h00, h11, h01, h10]
    nlinarith [sq_nonneg (∑ j : Fin M, (v₁ j : ℝ) * (v₂ j : ℝ))]
  have hpref_nn : 0 ≤ 9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) := by positivity
  have hmul : 9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
      Matrix.det ((B₂ * B₂ᵀ).map (Int.cast : ℤ → ℝ)) ≤
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
        ((∑ j : Fin M, (v₁ j : ℝ) ^ 2) * (∑ j : Fin M, (v₂ j : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hdet_le hpref_nn
  linarith

/-! ## Section 3: General `d' ≥ 2` Proper-Sublattice `Z_0`-Nonvanishing & Covolume Exclusion -/

/-- Rational `(2S - 3I)` operator `D_ℚ : (Fin (M - 1) → ℚ) → (Fin M → ℚ)`. -/
def twoSSubThreeRat {M : ℕ} (hM : 2 ≤ M) (u : Fin (M - 1) → ℚ) : Fin M → ℚ :=
  fun i =>
    if h0 : i.1 = 0 then -3 * u ⟨0, by omega⟩
    else if hlast : i.1 = M - 1 then 2 * u ⟨M - 2, by omega⟩
    else 2 * u ⟨i.1 - 1, by omega⟩ - 3 * u ⟨i.1, by omega⟩

private lemma twoSSubThreeRat_zero {M : ℕ} (hM : 2 ≤ M) :
    twoSSubThreeRat hM 0 = 0 := by
  ext i
  dsimp only [twoSSubThreeRat, Pi.zero_apply]
  split_ifs <;> ring

private lemma twoSSubThreeRat_add {M : ℕ} (hM : 2 ≤ M) (u₁ u₂ : Fin (M - 1) → ℚ) :
    twoSSubThreeRat hM (u₁ + u₂) = twoSSubThreeRat hM u₁ + twoSSubThreeRat hM u₂ := by
  ext i
  dsimp only [twoSSubThreeRat, Pi.add_apply]
  split_ifs <;> ring

private lemma twoSSubThreeRat_smul {M : ℕ} (hM : 2 ≤ M) (c : ℚ) (u : Fin (M - 1) → ℚ) :
    twoSSubThreeRat hM (c • u) = c • twoSSubThreeRat hM u := by
  ext i
  dsimp only [twoSSubThreeRat, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Rational row span `V_ℚ = span_ℚ {row_k(B)} ⊆ ℚ^M`. -/
def rowSubmodule {d' M : ℕ} (B : Matrix (Fin d') (Fin M) ℤ) : Submodule ℚ (Fin M → ℚ) :=
  Submodule.span ℚ (Set.range (fun k : Fin d' => fun j : Fin M => (B k j : ℚ)))

/-- Rational submodule `D(ker_ℚ(W_{L+1, M-1})) ⊆ ℚ^M`. -/
def DkerSubmodule (ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M) : Submodule ℚ (Fin M → ℚ) where
  carrier := {w : Fin M → ℚ |
    ∃ u : Fin (M - 1) → ℚ,
      (∀ m < L + 1, ∑ j : Fin (M - 1), (ε (m + j.1) : ℚ) * u j = 0) ∧
      w = twoSSubThreeRat hM u}
  zero_mem' := ⟨0, fun _ _ => by simp, (twoSSubThreeRat_zero hM).symm⟩
  add_mem' := by
    rintro w₁ w₂ ⟨u₁, hker₁, rfl⟩ ⟨u₂, hker₂, rfl⟩
    refine ⟨u₁ + u₂, fun m hm => ?_, (twoSSubThreeRat_add hM u₁ u₂).symm⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hker₁ m hm, hker₂ m hm, add_zero]
  smul_mem' := by
    rintro c w ⟨u, hker, rfl⟩
    refine ⟨c • u, fun m hm => ?_, (twoSSubThreeRat_smul hM c u).symm⟩
    calc ∑ j : Fin (M - 1), (ε (m + j.1) : ℚ) * (c • u) j
        = c * ∑ j : Fin (M - 1), (ε (m + j.1) : ℚ) * u j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      _ = 0 := by rw [hker m hm, mul_zero]

private lemma linearIndependent_rat_of_real {d' M : ℕ} (B : Matrix (Fin d') (Fin M) ℤ)
    (hind : LinearIndependent ℝ (fun k : Fin d' => fun j : Fin M => (B k j : ℝ))) :
    LinearIndependent ℚ (fun k : Fin d' => fun j : Fin M => (B k j : ℚ)) := by
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc
  have hcR : ∑ k : Fin d', (c k : ℝ) • (fun j : Fin M => (B k j : ℝ)) = 0 := by
    ext j
    have hj := congr_fun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    have hcast : ((∑ k : Fin d', c k * (B k j : ℚ) : ℚ) : ℝ) = 0 := by
      rw [hj, Rat.cast_zero]
    simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hcast
  intro k
  have hkR : (c k : ℝ) = 0 := hind (fun i => (c i : ℝ)) hcR k
  exact_mod_cast hkR

/-- **General `d' ≥ 2` Proper-Sublattice `Z_0`-Nonvanishing
(`sublattice_Z0_nonvanishing_of_avoids_Dker`):**
For `2 ≤ M`, `2 ≤ d'`, and `B : Matrix (Fin d') (Fin M) ℤ` whose rows lie in `ker_ℤ(W_{L, M})`
and are linearly independent over `ℚ`, if
`Module.finrank ℚ (rowSubmodule B ⊓ DkerSubmodule ε L M hM : Submodule ℚ (Fin M → ℚ)) < d' - 1`,
then `∃ k : Fin d', ∑ j : Fin M, (y j : ℤ) * B k j ≠ 0`. -/
theorem sublattice_Z0_nonvanishing_of_avoids_Dker (y ε : ℕ → ℕ) (L M d' : ℕ)
    (hM : 2 ≤ M) (hd' : 2 ≤ d')
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (B : Matrix (Fin d') (Fin M) ℤ)
    (hind : LinearIndependent ℚ (fun k : Fin d' => fun j : Fin M => (B k j : ℚ)))
    (hker : ∀ k : Fin d', ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B k j = 0)
    (havoids : Module.finrank ℚ
      (rowSubmodule B ⊓ DkerSubmodule ε L M hM : Submodule ℚ (Fin M → ℚ)) < d' - 1) :
    ∃ k : Fin d', ∑ j : Fin M, (y j.1 : ℤ) * B k j ≠ 0 := by
  by_contra hZ0_all
  push Not at hZ0_all
  -- Define H_{3/2}^ℚ = ker(eval32)
  let eval32 : (Fin M → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun w => ∑ j : Fin M, w j * (3 / 2 : ℚ) ^ j.1
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring) }
  let H32 : Submodule ℚ (Fin M → ℚ) := LinearMap.ker eval32
  let V : Submodule ℚ (Fin M → ℚ) := rowSubmodule B
  -- Step 1: finrank V = d'
  have hfinV : Module.finrank ℚ V = d' := by
    have hcard : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun k : Fin d' => fun j : Fin M => (B k j : ℚ)))) =
        Fintype.card (Fin d') := finrank_span_eq_card hind
    rw [Fintype.card_fin] at hcard
    exact hcard
  -- Step 2: finrank (V ⊓ H32) ≥ d' - 1 via rank-nullity on eval32 restricted to V
  let f : V →ₗ[ℚ] ℚ := eval32.domRestrict V
  have hrn : Module.finrank ℚ (LinearMap.range f) + Module.finrank ℚ (LinearMap.ker f) =
      Module.finrank ℚ V := LinearMap.finrank_range_add_finrank_ker f
  have hrange_le : Module.finrank ℚ (LinearMap.range f) ≤ 1 := by
    have h1 := Submodule.finrank_le (LinearMap.range f)
    simpa using h1
  have hker_equiv : LinearEquiv (RingHom.id ℚ) (LinearMap.ker f) (V ⊓ H32 : Submodule ℚ (Fin M → ℚ)) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfin_VH32 : d' - 1 ≤ Module.finrank ℚ (V ⊓ H32 : Submodule ℚ (Fin M → ℚ)) := by
    rw [← hker_equiv.finrank_eq]
    omega
  -- Step 3: Show V ⊓ H32 ≤ V ⊓ DkerSubmodule ε L M hM
  have hle : V ⊓ H32 ≤ V ⊓ DkerSubmodule ε L M hM := by
    intro w hw
    rcases hw with ⟨hwV, hwH32⟩
    refine ⟨hwV, ?_⟩
    -- Every w ∈ V is annihilated by W_{L, M} and by y
    have hw_ker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℚ) * w j = 0 := by
      intro m hm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hwV
      · rintro _ ⟨k, rfl⟩
        dsimp only
        exact_mod_cast hker k m hm
      · simp
      · intro x y _ _ hx hy
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
      · intro c x _ hx
        calc ∑ j : Fin M, (ε (m + j.1) : ℚ) * (c • x) j
            = c * ∑ j : Fin M, (ε (m + j.1) : ℚ) * x j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
          _ = 0 := by rw [hx, mul_zero]
    have hw_Z0 : ∑ j : Fin M, (y j.1 : ℚ) * w j = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hwV
      · rintro _ ⟨k, rfl⟩
        dsimp only
        exact_mod_cast hZ0_all k
      · simp
      · intro x y _ _ hx hy
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
      · intro c x _ hx
        calc ∑ j : Fin M, (y j.1 : ℚ) * (c • x) j
            = c * ∑ j : Fin M, (y j.1 : ℚ) * x j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
          _ = 0 := by rw [hx, mul_zero]
    -- Clear denominators using D_den = ∏ j, (w j).den
    let D_den : ℕ := ∏ j : Fin M, (w j).den
    have hD_pos : 0 < D_den := Finset.prod_pos (fun j _ => (w j).pos)
    have hD_ne : (D_den : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD_pos)
    let v : Fin M → ℤ := fun j => (w j).num * ((D_den / (w j).den : ℕ) : ℤ)
    have hv_eq : ∀ j : Fin M, (v j : ℚ) = (D_den : ℚ) * w j := by
      intro j
      have hdvd : (w j).den ∣ D_den := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hmul_den : ((D_den / (w j).den : ℕ) : ℚ) * ((w j).den : ℚ) = (D_den : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hw_den_ne : ((w j).den : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (w j).pos)
      calc (v j : ℚ)
          = ((w j).num : ℚ) * ((D_den / (w j).den : ℕ) : ℚ) := by dsimp only [v]; push_cast; rfl
        _ = (((w j).num : ℚ) / ((w j).den : ℚ)) * (((D_den / (w j).den : ℕ) : ℚ) * ((w j).den : ℚ)) := by
            field_simp [hw_den_ne]
        _ = w j * (D_den : ℚ) := by rw [Rat.num_div_den, hmul_den]
        _ = (D_den : ℚ) * w j := mul_comm _ _
    -- Lift H_{3/2}, W_{L, M}, and Z_0 = 0 to v : Fin M → ℤ
    have hv_root : intEvalThreeHalves v = 0 := by
      have hq : ((intEvalThreeHalves v : ℤ) : ℚ) = 0 := by
        dsimp only [intEvalThreeHalves]
        push_cast
        have heval : ∑ j : Fin M, w j * (3 / 2 : ℚ) ^ j.1 = 0 := hwH32
        have hmul : (2 : ℚ) ^ (M - 1) * (D_den : ℚ) * (∑ j : Fin M, w j * (3 / 2 : ℚ) ^ j.1) = 0 := by
          rw [heval, mul_zero]
        rw [Finset.mul_sum] at hmul
        rw [← hmul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hv_eq j]
        have hpow : (2 : ℚ) ^ (M - 1) = (2 : ℚ) ^ (M - 1 - j.1) * (2 : ℚ) ^ j.1 := by
          rw [← pow_add, show M - 1 - j.1 + j.1 = M - 1 by omega]
        rw [hpow, div_pow]
        have h2ne : (2 : ℚ) ^ j.1 ≠ 0 := by positivity
        field_simp
      exact_mod_cast hq
    have hv_ker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0 := by
      intro m hm
      have hq : ((∑ j : Fin M, (ε (m + j.1) : ℤ) * v j : ℤ) : ℚ) = 0 := by
        push_cast
        calc ∑ j : Fin M, (ε (m + j.1) : ℚ) * (v j : ℚ)
            = (D_den : ℚ) * ∑ j : Fin M, (ε (m + j.1) : ℚ) * w j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => by rw [hv_eq j]; ring)
          _ = 0 := by rw [hw_ker m hm, mul_zero]
      exact_mod_cast hq
    have hv_Z0 : ∑ j : Fin M, (y j.1 : ℤ) * v j = 0 := by
      have hq : ((∑ j : Fin M, (y j.1 : ℤ) * v j : ℤ) : ℚ) = 0 := by
        push_cast
        calc ∑ j : Fin M, (y j.1 : ℚ) * (v j : ℚ)
            = (D_den : ℚ) * ∑ j : Fin M, (y j.1 : ℚ) * w j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => by rw [hv_eq j]; ring)
          _ = 0 := by rw [hw_Z0, mul_zero]
      exact_mod_cast hq
    -- Factor v = D u_int over ℤ and propagate E_m(u_int) = 0 for all m < L + 1
    obtain ⟨u_int, hprod, _⟩ := exists_unique_two_S_sub_three_factor hM v hv_root
    have hZ0_eq_E0 : ∑ j : Fin M, (y j.1 : ℤ) * v j = ∑ j : Fin (M - 1), (ε j.1 : ℤ) * u_int j := by
      simpa using Z_eq_E_of_two_S_sub_three hM y ε hrec v u_int hprod 0
    have hu_int_ker : ∀ m < L + 1, ∑ j : Fin (M - 1), (ε (m + j.1) : ℤ) * u_int j = 0 := by
      intro m hm
      induction m with
      | zero => simpa [← hZ0_eq_E0] using hv_Z0
      | succ k ihk =>
        have hkL : k < L := by omega
        have hEk := ihk (by omega)
        have hker_v := hv_ker k hkL
        have hsbp := summation_by_parts_two_S_sub_three hM v u_int hprod (fun t => (ε t : ℤ)) k
        rw [hker_v] at hsbp
        have hsplit : ∑ i : Fin (M - 1),
              (2 * (ε (k + i.1 + 1) : ℤ) - 3 * (ε (k + i.1) : ℤ)) * u_int i =
            2 * (∑ i : Fin (M - 1), (ε ((k + 1) + i.1) : ℤ) * u_int i) -
            3 * (∑ i : Fin (M - 1), (ε (k + i.1) : ℤ) * u_int i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hidx : k + i.1 + 1 = (k + 1) + i.1 := by omega
          rw [hidx]; ring
        rw [hsplit, hEk, mul_zero, sub_zero] at hsbp
        omega
    -- Divide back by D_den to obtain u_rat : Fin (M - 1) → ℚ
    let u_rat : Fin (M - 1) → ℚ := fun j => (u_int j : ℚ) / (D_den : ℚ)
    refine ⟨u_rat, ?_, ?_⟩
    · intro m hm
      have hq : ∑ j : Fin (M - 1), (ε (m + j.1) : ℚ) * (u_int j : ℚ) = 0 := by
        exact_mod_cast hu_int_ker m hm
      calc ∑ j : Fin (M - 1), (ε (m + j.1) : ℚ) * u_rat j
          = (∑ j : Fin (M - 1), (ε (m + j.1) : ℚ) * (u_int j : ℚ)) / (D_den : ℚ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl (fun j _ => by dsimp only [u_rat]; ring)
        _ = 0 := by rw [hq, zero_div]
    · ext i
      rcases hprod with ⟨h0, hmid, hlast⟩
      dsimp only [twoSSubThreeRat, u_rat]
      have hwi : w i = (v i : ℚ) / (D_den : ℚ) := by
        rw [hv_eq i, mul_div_cancel_left₀ _ hD_ne]
      rw [hwi]
      split_ifs with hi0 hilast
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, h0]
        push_cast
        ring
      · have hi_eq : i = ⟨M - 1, by omega⟩ := Fin.ext hilast
        rw [hi_eq, hlast]
        push_cast
        ring
      · have hi_sub : i.1 - 1 + 1 = i.1 := by omega
        have hi_lt : i.1 - 1 + 1 < M - 1 := by omega
        have hmid_i := hmid (i.1 - 1) hi_lt
        have hi_eq1 : (⟨i.1 - 1 + 1, by omega⟩ : Fin M) = i := Fin.ext hi_sub
        have hi_eq2 : (⟨i.1 - 1 + 1, hi_lt⟩ : Fin (M - 1)) = ⟨i.1, by omega⟩ := Fin.ext hi_sub
        rw [hi_eq1, hi_eq2] at hmid_i
        rw [hmid_i]
        push_cast
        ring
  -- Step 4: Contradiction with havoids
  have hmono : Module.finrank ℚ (V ⊓ H32 : Submodule ℚ (Fin M → ℚ)) ≤
      Module.finrank ℚ (V ⊓ DkerSubmodule ε L M hM : Submodule ℚ (Fin M → ℚ)) :=
    Submodule.finrank_mono hle
  dsimp only [V] at hmono hfin_VH32
  omega

/-- **General `d' ≥ 2` Proper-Sublattice Covolume Exclusion
(`general_sublattice_covolume_exclusion`):**
Combines `sublattice_Z0_nonvanishing_of_avoids_Dker` with `covolume_exclusion_theorem`:
any `d' ≥ 2` linearly independent integer rows `B : Matrix (Fin d') (Fin M) ℤ` in `ker_ℤ(W_{L, M})`
whose `ℚ`-span meets `D(ker_ℚ(W_{L+1, M-1}))` in dimension `< d' - 1` satisfies:
1. `2^(2 * L) ≤ (∑ j, (y j)^2) * det(B * Bᵀ)`, and
2. `5 * 2^(2 * L) < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * det(B * Bᵀ)`. -/
theorem general_sublattice_covolume_exclusion (y ε : ℕ → ℕ) (L M d' : ℕ)
    (hM : 2 ≤ M) (hd' : 2 ≤ d')
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (B : Matrix (Fin d') (Fin M) ℤ)
    (hind : LinearIndependent ℝ (fun k : Fin d' => fun j : Fin M => (B k j : ℝ)))
    (hker : ∀ k : Fin d', ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B k j = 0)
    (havoids : Module.finrank ℚ
      (rowSubmodule B ⊓ DkerSubmodule ε L M hM : Submodule ℚ (Fin M → ℚ)) < d' - 1) :
    (2 : ℝ) ^ (2 * L) ≤
      (∑ j : Fin M, (y j.1 : ℝ) ^ 2) * Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) ∧
    5 * (2 : ℝ) ^ (2 * L) <
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
        Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) := by
  have hindQ := linearIndependent_rat_of_real B hind
  have hZ0_ne := sublattice_Z0_nonvanishing_of_avoids_Dker y ε L M d' hM hd' hrec B hindQ hker havoids
  exact covolume_exclusion_theorem y ε L M d' (by omega) (by omega) hrec heps B hind hker hZ0_ne

/-! ## Section 4: Asymptotic `2D` Proper-Sublattice Infinite-Orbit Exclusion -/

/-- **Asymptotic `2D` Proper-Sublattice Infinite-Orbit Exclusion
(`asymptotic_two_dim_sublattice_infinite_orbit_exclusion`):**
If for every `R : ℝ` there exist `L, M` (`2 ≤ M`) and linearly independent
`v₁, v₂ ∈ ker_ℤ(W_{L, M})` whose `H_{3/2}`-factor `u` satisfies `E_0(u) ≠ 0` and
`R * (3/2)^(2 * (M - 1)) * det(B₂ * B₂ᵀ) ≤ 2^(2 * L)`, then no positive `3/2`-orbit can
produce `ε` (`False`). -/
theorem asymptotic_two_dim_sublattice_infinite_orbit_exclusion (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hasymp : ∀ R : ℝ, ∃ L M : ℕ, ∃ hM : 2 ≤ M,
      ∃ v₁ v₂ : Fin M → ℤ,
        LinearIndependent ℝ (fun i : Fin 2 => fun j : Fin M => ((![v₁, v₂] i j : ℤ) : ℝ)) ∧
        (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₁ j = 0) ∧
        (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₂ j = 0) ∧
        (∃ u : Fin (M - 1) → ℤ,
          IsTwoSSubThreeProduct hM
            (fun j => intEvalThreeHalves v₂ * v₁ j - intEvalThreeHalves v₁ * v₂ j) u ∧
          ∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j ≠ 0) ∧
        (let B₂ : Matrix (Fin 2) (Fin M) ℤ := ![v₁, v₂]
        R * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
          Matrix.det ((B₂ * B₂ᵀ).map (Int.cast : ℤ → ℝ)) ≤
          (2 : ℝ) ^ (2 * L))) :
    False := by
  obtain ⟨L, M, hM, v₁, v₂, hind, hker₁, hker₂, ⟨u, hprod, hE0⟩, hbound⟩ :=
    hasymp ((9 / 5 : ℝ) * ((y 0 : ℝ) + 1) ^ 2)
  have hcov := (two_dim_sublattice_covolume_exclusion y ε L M hM hrec heps v₁ v₂ hind
    hker₁ hker₂ u hprod hE0).2
  dsimp only at hbound hcov
  linarith

/-! ## Section 5: Contrapositive Structural Collapse Laws -/

/-- **Short-Pair Collapse Law (`genuine_orbit_short_pair_collapse`):**
On any positive `3/2`-orbit, every linearly independent pair `v₁, v₂ ∈ ker_ℤ(W_{L, M})`
with `9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * det(B₂ * B₂ᵀ) ≤ 5 * 2^(2 * L)` MUST have
`E_0(u) = 0` (i.e., its `H_{3/2}`-combination collapses into `D(ker_ℤ(W_{L+1, M-1}))`). -/
theorem genuine_orbit_short_pair_collapse (y ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (v₁ v₂ : Fin M → ℤ)
    (hind : LinearIndependent ℝ (fun i : Fin 2 => fun j : Fin M => ((![v₁, v₂] i j : ℤ) : ℝ)))
    (hker₁ : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₁ j = 0)
    (hker₂ : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₂ j = 0)
    (u : Fin (M - 1) → ℤ)
    (hprod : IsTwoSSubThreeProduct hM
      (fun j => intEvalThreeHalves v₂ * v₁ j - intEvalThreeHalves v₁ * v₂ j) u)
    (hshort : let B₂ : Matrix (Fin 2) (Fin M) ℤ := ![v₁, v₂]
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
        Matrix.det ((B₂ * B₂ᵀ).map (Int.cast : ℤ → ℝ)) ≤
      5 * (2 : ℝ) ^ (2 * L)) :
    ∑ j : Fin (M - 1), (ε j.1 : ℤ) * u j = 0 := by
  by_contra hE0
  have hcov := (two_dim_sublattice_covolume_exclusion y ε L M hM hrec heps v₁ v₂ hind
    hker₁ hker₂ u hprod hE0).2
  dsimp only at hshort hcov
  linarith

/-- **General Short-Sublattice Collapse Law (`genuine_orbit_short_sublattice_collapse`):**
On any positive `3/2`-orbit, every `d' ≥ 2` linearly independent integer sublattice
`B : Matrix (Fin d') (Fin M) ℤ` in `ker_ℤ(W_{L, M})` with
`9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * det(B * Bᵀ) ≤ 5 * 2^(2 * L)` MUST satisfy
`d' - 1 ≤ Module.finrank ℚ (rowSubmodule B ⊓ DkerSubmodule ε L M hM)`. -/
theorem genuine_orbit_short_sublattice_collapse (y ε : ℕ → ℕ) (L M d' : ℕ)
    (hM : 2 ≤ M) (hd' : 2 ≤ d')
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (B : Matrix (Fin d') (Fin M) ℤ)
    (hind : LinearIndependent ℝ (fun k : Fin d' => fun j : Fin M => (B k j : ℝ)))
    (hker : ∀ k : Fin d', ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B k j = 0)
    (hshort : 9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
      Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) ≤
      5 * (2 : ℝ) ^ (2 * L)) :
    d' - 1 ≤ Module.finrank ℚ
      (rowSubmodule B ⊓ DkerSubmodule ε L M hM : Submodule ℚ (Fin M → ℚ)) := by
  by_contra hlt
  push Not at hlt
  have hcov := (general_sublattice_covolume_exclusion y ε L M d' hM hd' hrec heps B hind hker hlt).2
  linarith

#print axioms one_dim_H32_Z0_nonvanishing
#print axioms two_dim_sublattice_Z0_nonvanishing
#print axioms two_dim_sublattice_covolume_exclusion
#print axioms two_dim_sublattice_norm_exclusion
#print axioms sublattice_Z0_nonvanishing_of_avoids_Dker
#print axioms general_sublattice_covolume_exclusion
#print axioms asymptotic_two_dim_sublattice_infinite_orbit_exclusion
#print axioms genuine_orbit_short_pair_collapse
#print axioms genuine_orbit_short_sublattice_collapse

end ProperSublatticeExclusionTheorems
