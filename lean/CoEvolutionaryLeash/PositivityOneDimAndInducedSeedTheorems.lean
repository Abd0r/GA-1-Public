import Mathlib

/-!
# GA-1 1D Positivity-Only Exponential `P_v(3/2)`-Nonvanishing, Analytic Corollaries & Induced-Seed Hyperplane Equivalence (Module #55)

Kernel-verified Lean 4 formalization of the Round 15 breakthrough for Benchmark B
(`2 y_{t+1} = 3 y_t + ε_t`, `ε_t ≤ 1`, `1 ≤ y 0`):

1. **Section 1 — 1D Positivity-Only Exponential `P_v(3/2)`-Nonvanishing & Exclusion:**
   - `one_dim_positivity_Z0_nonvanishing`: For ANY nonzero `v ∈ ker_ℤ(W_{L, M})` (`1 ≤ M`),
     if `2^(L + M - 1) * (∑ j, |v j|) ≤ 3^L * |intEvalThreeHalves v|` (equivalently
     `|P_v(3/2)| ≥ (2/3)^L * ‖v‖₁`), then `Z_0(v) ≠ 0` on every positive `3/2`-orbit (`1 ≤ y 0`).
   - `one_dim_positivity_l1_exclusion`: Under the same hypotheses,
     `2^L < (y 0 + 1) * (3/2)^(M - 1) * (∑ j, |v j|)`.
   - `one_dim_positivity_norm_exclusion`: Under the same hypotheses, BOTH
     - `ℓ_2` bound: `5 * 2^(2 * L) < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * (∑ j, (v j)^2)`, and
     - `ℓ_1` bound: `2^L < (y 0 + 1) * (3/2)^(M - 1) * (∑ j, |v j|)`.
   - `asymptotic_one_dim_positivity_infinite_orbit_exclusion`: Asymptotic infinite-orbit exclusion
     (`False`) whenever unboundedly small `1D` `ℓ_2`-ratios occur outside the `(2/3)^L`-neighborhood
     of `H_{3/2}`.
   - `genuine_orbit_one_dim_exponential_P32_collapse`: Contrapositive structural law — every short
     nonzero `v ∈ ker_ℤ(W_{L, M})` on a positive `3/2`-orbit MUST satisfy
     `3^L * |intEvalThreeHalves v| < 2^(L + M - 1) * (∑ j, |v j|)`.

2. **Section 2 — Unconditional Analytic 1D Corollaries:**
   - `two_sparse_repeated_column_exclusion`: If `a < b < M`, `4 ≤ L`, and
     `∀ m < L, ε (m + a) = ε (m + b)`, then `y a ≠ y b` (i.e. `Z_0(e_a - e_b) ≠ 0`) and
     `2^L < 2 * (y 0 + 1) * (3/2)^(M - 1)`.
   - `leading_gap_three_sign_vector_exclusion`: Any `{-1, 0, 1}` vector `v ∈ ker_ℤ(W_{L, M})`
     with a gap `≥ 3` below its largest nonzero index `m` and `9 * ‖v‖₁ ≤ (3/2)^L` satisfies
     `Z_0(v) ≠ 0` together with both `ℓ_2` and `ℓ_1` exclusion bounds.

3. **Section 3 — Induced Rational Seed & `ℙ¹(ℚ)` Hyperplane Equivalence:**
   - `Phi ε M : (Fin M → ℚ) →ₗ[ℚ] (ℚ × ℚ)`, `v ↦ (phiHom v, phiPart ε v)`.
   - `ker_Phi_eq_Dker`: On `ker_ℚ(W_{L, M})` (`2 ≤ M`), `Phi ε M v = 0 ↔ v ∈ D(ker_ℚ(W_{L+1, M-1}))`.
   - `shift_pair_collapse`: For `u ∈ ker_ℤ(W_{L+1, M-1})`, the shift pair `v₁ = (u, 0)`,
     `v₂ = (0, u)` lies in `ker_ℤ(W_{L, M})` with `2 * v₂ - 3 * v₁ = D u ∈ D(ker_ℚ(W_{L+1, M-1}))`
     and `E_0(u_w) = 0`.
   - `induced_rational_seed_collapse_iff`: For `v₁, v₂` with `intEvalThreeHalves v₁ ≠ 0` and
     `intEvalThreeHalves v₂ ≠ 0`, `E_0(u) = 0 ↔ (-phiPart v₁ / phiHom v₁ = -phiPart v₂ / phiHom v₂)`.
   - `hyperplane_equivalence_of_sublattice_collapse`: For any subspace `V ≤ ker_ℚ(W_{L, M})`,
     `finrank_ℚ V - 1 ≤ finrank_ℚ (V ⊓ D(ker_ℚ(W_{L+1, M-1}))) ↔ ∃ (a b : ℚ), (a ≠ 0 ∨ b ≠ 0) ∧
     ∀ v ∈ V, a * phiHom v + b * phiPart ε v = 0`.
-/

namespace PositivityOneDimAndInducedSeedTheorems

/-! ## Section 0: Reused Standalone Machinery (Module #54) -/

private lemma dvd_abs_of_dvd {a b : ℤ} (h : a ∣ b) : a ∣ |b| := by
  rcases le_total 0 b with hb | hb
  · rwa [abs_of_nonneg hb]
  · rw [abs_of_nonpos hb]
    exact dvd_neg.mpr h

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

/-- Cleared-denominator integer evaluation `2^(M - 1) * P_v(3/2) = ∑ v_j * 2^(M - 1 - j) * 3^j`. -/
def intEvalThreeHalves {M : ℕ} (v : Fin M → ℤ) : ℤ :=
  ∑ j : Fin M, v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1

/-- Coefficient relation for `P_v(X) = (2X - 3) * P_u(X)` (i.e., `v = D u` over `ℤ`). -/
def IsTwoSSubThreeProduct {M : ℕ} (hM : 2 ≤ M) (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ) : Prop :=
  v ⟨0, by omega⟩ = -3 * u ⟨0, by omega⟩ ∧
  (∀ i : ℕ, (hi : i + 1 < M - 1) →
    v ⟨i + 1, by omega⟩ = 2 * u ⟨i, by omega⟩ - 3 * u ⟨i + 1, hi⟩) ∧
  v ⟨M - 1, by omega⟩ = 2 * u ⟨M - 2, by omega⟩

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

private lemma summation_by_parts_two_S_sub_three_rat_succ (K : ℕ)
    (v : Fin (K + 2) → ℚ) (u : Fin (K + 1) → ℚ)
    (h0 : v 0 = -3 * u 0)
    (hmid : ∀ i : Fin K, v (Fin.succ (Fin.castSucc i)) = 2 * u (Fin.castSucc i) - 3 * u (Fin.succ i))
    (hlast : v (Fin.succ (Fin.last K)) = 2 * u (Fin.last K))
    (f : ℕ → ℚ) (s : ℕ) :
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

private lemma summation_by_parts_twoSSubThreeRat {M : ℕ} (hM : 2 ≤ M)
    (u : Fin (M - 1) → ℚ) (f : ℕ → ℚ) (s : ℕ) :
    ∑ j : Fin M, f (s + j.1) * twoSSubThreeRat hM u j =
      ∑ i : Fin (M - 1), (2 * f (s + i.1 + 1) - 3 * f (s + i.1)) * u i := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 2 := ⟨M - 2, by omega⟩
  have h0 : twoSSubThreeRat hM u 0 = -3 * u ⟨0, by omega⟩ := by
    simp [twoSSubThreeRat]
  have hmid : ∀ i : Fin K,
      twoSSubThreeRat hM u (Fin.succ (Fin.castSucc i)) =
        2 * u (Fin.castSucc i) - 3 * u (Fin.succ i) := by
    intro i
    dsimp only [twoSSubThreeRat]
    have h1 : (Fin.succ (Fin.castSucc i) : Fin (K + 2)).1 ≠ 0 := by simp
    have h2 : (Fin.succ (Fin.castSucc i) : Fin (K + 2)).1 ≠ K + 2 - 1 := by
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    simp only [h1, h2, ↓reduceDIte]
    have heq1 : (⟨(Fin.succ (Fin.castSucc i) : Fin (K + 2)).1 - 1, by omega⟩ : Fin (K + 2 - 1)) =
        Fin.castSucc i := by
      apply Fin.ext; simp
    have heq2 : (⟨(Fin.succ (Fin.castSucc i) : Fin (K + 2)).1, by omega⟩ : Fin (K + 2 - 1)) =
        Fin.succ i := by
      apply Fin.ext; simp
    rw [heq1, heq2]
  have hlast : twoSSubThreeRat hM u (Fin.succ (Fin.last K)) = 2 * u (Fin.last K) := by
    dsimp only [twoSSubThreeRat]
    split_ifs with ha hb
    · simp at ha
    · have heq : (⟨K + 2 - 2, by omega⟩ : Fin (K + 2 - 1)) = Fin.last K := by
        apply Fin.ext; simp
      rw [heq]
    · simp at hb
  have h0' : twoSSubThreeRat hM u 0 = -3 * u (0 : Fin (K + 1)) := h0
  exact summation_by_parts_two_S_sub_three_rat_succ K (twoSSubThreeRat hM u) u h0' hmid hlast f s

/-- Rational Hankel kernel `ker_ℚ(W_{L, M}) ⊆ ℚ^M`. -/
def kerSubmodule (ε : ℕ → ℕ) (L M : ℕ) : Submodule ℚ (Fin M → ℚ) where
  carrier := {v : Fin M → ℚ | ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℚ) * v j = 0}
  zero_mem' := fun _ _ => by simp
  add_mem' := by
    intro v₁ v₂ hv₁ hv₂ m hm
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv₁ m hm, hv₂ m hm, add_zero]
  smul_mem' := by
    intro c v hv m hm
    calc ∑ j : Fin M, (ε (m + j.1) : ℚ) * (c • v) j
        = c * ∑ j : Fin M, (ε (m + j.1) : ℚ) * v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      _ = 0 := by rw [hv m hm, mul_zero]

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

/-! ## Section 1: 1D Positivity-Only Exponential `P_v(3/2)`-Nonvanishing & Exclusion -/

private lemma geom_sum_two_thirds (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 / 3 : ℝ) ^ i = 3 * (1 - (2 / 3 : ℝ) ^ m) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma intEvalThreeHalves_cast_real {M : ℕ} (hM : 1 ≤ M) (v : Fin M → ℤ) :
    (intEvalThreeHalves v : ℝ) =
      (2 : ℝ) ^ (M - 1) * (∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1) := by
  dsimp only [intEvalThreeHalves]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hj : j.1 ≤ M - 1 := by omega
  have hexp : (M - 1 - j.1) + j.1 = M - 1 := by omega
  have h2pow : (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ (M - 1 - j.1) * (2 : ℝ) ^ j.1 := by
    rw [← pow_add, hexp]
  have h32 : (3 / 2 : ℝ) ^ j.1 = (3 : ℝ) ^ j.1 / (2 : ℝ) ^ j.1 := div_pow 3 2 j.1
  have h2ne : (2 : ℝ) ^ j.1 ≠ 0 := by positivity
  rw [h2pow, h32]
  field_simp [h2ne]

/-- **1D Positivity-Only Exponential `P_v(3/2)`-Nonvanishing
(`one_dim_positivity_Z0_nonvanishing`):**
For any positive `3/2`-orbit (`1 ≤ y 0`, `2 y_{t+1} = 3 y_t + ε_t`, `ε_t ≤ 1`) and any nonzero
`v ∈ ker_ℤ(W_{L, M})` (`1 ≤ M`), if
`2^(L + M - 1) * (∑ j, |v j|) ≤ 3^L * |intEvalThreeHalves v|`
(equivalently `|P_v(3/2)| ≥ (2/3)^L * ‖v‖₁`), then `∑ j, y_j * v_j ≠ 0`. -/
theorem one_dim_positivity_Z0_nonvanishing (y ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (v : Fin M → ℤ)
    (hv_ne : v ≠ 0)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0)
    (hP : (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |v j|) ≤
      (3 : ℤ) ^ L * |intEvalThreeHalves v|) :
    ∑ j : Fin M, (y j.1 : ℤ) * v j ≠ 0 := by
  intro hZ0
  set N : ℕ := L + M - 1
  let cN : ℝ := ∑ k ∈ Finset.range N, (ε k : ℝ) * (2 : ℝ) ^ k / (3 : ℝ) ^ (k + 1)
  let r : ℕ → ℝ := fun t =>
    ∑ k ∈ Finset.Ico t N, (ε k : ℝ) * (2 : ℝ) ^ (k - t) / (3 : ℝ) ^ (k - t + 1)
  have hcN_nonneg : 0 ≤ cN :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have hr_nonneg : ∀ t, 0 ≤ r t := fun t =>
    Finset.sum_nonneg (fun k _ => by positivity)
  have hr_lt_one : ∀ t, r t < 1 := by
    intro t
    have hle1 : r t ≤ ∑ k ∈ Finset.Ico t N, (2 : ℝ) ^ (k - t) / (3 : ℝ) ^ (k - t + 1) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      have he : (ε k : ℝ) ≤ 1 := by exact_mod_cast heps k
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (k - t) / (3 : ℝ) ^ (k - t + 1) := by positivity
      calc (ε k : ℝ) * (2 : ℝ) ^ (k - t) / (3 : ℝ) ^ (k - t + 1)
          = (ε k : ℝ) * ((2 : ℝ) ^ (k - t) / (3 : ℝ) ^ (k - t + 1)) := by ring
        _ ≤ 1 * ((2 : ℝ) ^ (k - t) / (3 : ℝ) ^ (k - t + 1)) :=
            mul_le_mul_of_nonneg_right he hpos
        _ = (2 : ℝ) ^ (k - t) / (3 : ℝ) ^ (k - t + 1) := one_mul _
    have hreindex : ∑ k ∈ Finset.Ico t N, (2 : ℝ) ^ (k - t) / (3 : ℝ) ^ (k - t + 1) =
        (1 / 3 : ℝ) * ∑ i ∈ Finset.range (N - t), (2 / 3 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - t) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Ico] at hk₁ hk₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨t + i, ?_, by omega⟩
        rw [Finset.mem_Ico]
        omega
      · intro k _
        rw [pow_succ, div_pow]
        ring
    rw [hreindex, geom_sum_two_thirds] at hle1
    have hpow_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ (N - t) := by positivity
    linarith
  have hr_rec : ∀ t < N, 2 * r (t + 1) = 3 * r t - (ε t : ℝ) := by
    intro t ht
    have hsplit : Finset.Ico t N = insert t (Finset.Ico (t + 1) N) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : t ∉ Finset.Ico (t + 1) N := by
      simp
    have hrt : r t = (ε t : ℝ) / 3 + (2 / 3 : ℝ) * r (t + 1) := by
      dsimp only [r]
      rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, zero_add, pow_one, mul_one]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_Ico] at hk
      have hsub : k - t = (k - (t + 1)) + 1 := by omega
      rw [hsub, pow_succ, pow_succ]
      ring
    linarith
  have hy_exact : ∀ t ≤ N, (y t : ℝ) = (3 / 2 : ℝ) ^ t * ((y 0 : ℝ) + cN) - r t := by
    intro t ht
    induction t with
    | zero =>
      have hr0 : r 0 = cN := by
        dsimp only [r, cN]
        have hIco : Finset.Ico 0 N = Finset.range N := by
          ext k; simp
        rw [hIco]
        refine Finset.sum_congr rfl (fun k _ => by simp)
      rw [pow_zero, one_mul, hr0]
      ring
    | succ k ih =>
      have hk : k < N := by omega
      have ih' := ih (Nat.le_of_lt hk)
      have hrecR : (2 : ℝ) * (y (k + 1) : ℝ) = 3 * (y k : ℝ) + (ε k : ℝ) := by
        exact_mod_cast hrec k
      have hrk := hr_rec k hk
      rw [ih'] at hrecR
      rw [pow_succ]
      linarith
  -- Step 2: Z_0(v) = 0 implies Z_L(v) = 0
  have hker0 : ∀ m < L, ∑ j : Fin M, (ε (0 + m + j.1) : ℤ) * v j = 0 := by
    simpa using hker
  have hZL_mul := (kernel_Z_recurrence_and_dvd y ε 0 M L hrec v hker0).1 L le_rfl
  simp only [zero_add] at hZL_mul
  rw [hZ0, mul_zero] at hZL_mul
  have hZL : ∑ j : Fin M, (y (L + j.1) : ℤ) * v j = 0 :=
    (mul_eq_zero.mp hZL_mul).resolve_left (pow_ne_zero _ (by norm_num))
  have hZL_R : ∑ j : Fin M, (y (L + j.1) : ℝ) * (v j : ℝ) = 0 := by
    exact_mod_cast hZL
  -- Step 3: Substitute y(L + j) = (3/2)^(L + j) * (y 0 + cN) - r(L + j)
  have hident : (3 / 2 : ℝ) ^ L * ((y 0 : ℝ) + cN) *
      (∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1) =
      ∑ j : Fin M, r (L + j.1) * (v j : ℝ) := by
    have hsub : ∑ j : Fin M, (y (L + j.1) : ℝ) * (v j : ℝ) =
        (3 / 2 : ℝ) ^ L * ((y 0 : ℝ) + cN) * (∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1) -
        ∑ j : Fin M, r (L + j.1) * (v j : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hjN : L + j.1 ≤ N := by omega
      rw [hy_exact (L + j.1) hjN, pow_add]
      ring
    linarith
  -- Step 4: Strict triangle inequality using r(L + j) < 1 and v ≠ 0
  obtain ⟨j0, hj0⟩ : ∃ j : Fin M, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  have hrhs_lt : |∑ j : Fin M, r (L + j.1) * (v j : ℝ)| < ∑ j : Fin M, |(v j : ℝ)| := by
    calc |∑ j : Fin M, r (L + j.1) * (v j : ℝ)|
        ≤ ∑ j : Fin M, |r (L + j.1) * (v j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin M, r (L + j.1) * |(v j : ℝ)| := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [abs_mul, abs_of_nonneg (hr_nonneg _)]
      _ < ∑ j : Fin M, |(v j : ℝ)| := by
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j0, Finset.mem_univ _, ?_⟩
          · exact mul_le_of_le_one_left (abs_nonneg _) (le_of_lt (hr_lt_one _))
          · have hvj0 : (0 : ℝ) < |(v j0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hj0)
            exact mul_lt_of_lt_one_left hvj0 (hr_lt_one _)
  have hy0_ge1 : (1 : ℝ) ≤ (y 0 : ℝ) + cN := by
    have h1 : (1 : ℝ) ≤ (y 0 : ℝ) := by exact_mod_cast hy0
    linarith
  have hlhs_ge : (3 / 2 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| ≤
      |(3 / 2 : ℝ) ^ L * ((y 0 : ℝ) + cN) * (∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ L),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (y 0 : ℝ) + cN)]
    have hfac : (3 / 2 : ℝ) ^ L ≤ (3 / 2 : ℝ) ^ L * ((y 0 : ℝ) + cN) :=
      le_mul_of_one_le_right (by positivity) hy0_ge1
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  have hstrict : (3 / 2 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| <
      ∑ j : Fin M, |(v j : ℝ)| := by
    rw [← hident] at hrhs_lt
    linarith
  -- Step 5: Clear denominators by multiplying by 2^(L + M - 1) to contradict hP
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (L + M - 1) := by positivity
  have hmul_lt := mul_lt_mul_of_pos_left hstrict h2pos
  have hlhs_eq : (2 : ℝ) ^ (L + M - 1) *
      ((3 / 2 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1|) =
      (3 : ℝ) ^ L * |(intEvalThreeHalves v : ℝ)| := by
    rw [intEvalThreeHalves_cast_real hM v, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (M - 1))]
    have hexp : L + M - 1 = L + (M - 1) := by omega
    rw [hexp, pow_add, div_pow]
    have h2ne : (2 : ℝ) ^ L ≠ 0 := by positivity
    field_simp [h2ne]
  rw [hlhs_eq] at hmul_lt
  have hP_R : (2 : ℝ) ^ (L + M - 1) * (∑ j : Fin M, |(v j : ℝ)|) ≤
      (3 : ℝ) ^ L * |(intEvalThreeHalves v : ℝ)| := by
    exact_mod_cast hP
  linarith

/-- **1D Positivity-Only `ℓ_1` Exclusion (`one_dim_positivity_l1_exclusion`):**
Under the hypotheses of `one_dim_positivity_Z0_nonvanishing`,
`2^L < (y 0 + 1) * (3/2)^(M - 1) * (∑ j, |v j|)`. -/
theorem one_dim_positivity_l1_exclusion (y ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (v : Fin M → ℤ)
    (hv_ne : v ≠ 0)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0)
    (hP : (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |v j|) ≤
      (3 : ℤ) ^ L * |intEvalThreeHalves v|) :
    (2 : ℝ) ^ L < ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) * (∑ j : Fin M, |(v j : ℝ)|) := by
  have hZ0_ne := one_dim_positivity_Z0_nonvanishing y ε L M hM hrec heps hy0 v hv_ne hker hP
  have hker0 : ∀ m < L, ∑ j : Fin M, (ε (0 + m + j.1) : ℤ) * v j = 0 := by
    simpa using hker
  have hdvd : (2 : ℤ) ^ L ∣ ∑ j : Fin M, (y j.1 : ℤ) * v j := by
    simpa using (kernel_Z_recurrence_and_dvd y ε 0 M L hrec v hker0).2
  have hle_Z : (2 : ℤ) ^ L ≤ |∑ j : Fin M, (y j.1 : ℤ) * v j| :=
    Int.le_of_dvd (abs_pos.mpr hZ0_ne) (dvd_abs_of_dvd hdvd)
  have hle_R : (2 : ℝ) ^ L ≤ |∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)| := by
    exact_mod_cast hle_Z
  obtain ⟨j0, hj0⟩ : ∃ j : Fin M, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  have hy_lt : ∀ j : Fin M, (y j.1 : ℝ) < ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) := by
    intro j
    have hub := orbit_upper_bound y ε hrec heps j.1
    have hpow : (3 / 2 : ℝ) ^ j.1 ≤ (3 / 2 : ℝ) ^ (M - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hy0_nn : (0 : ℝ) ≤ (y 0 : ℝ) + 1 := by positivity
    have hmul : (3 / 2 : ℝ) ^ j.1 * ((y 0 : ℝ) + 1) ≤ (3 / 2 : ℝ) ^ (M - 1) * ((y 0 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hpow hy0_nn
    linarith
  have hsum_lt : |∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)| <
      ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) * (∑ j : Fin M, |(v j : ℝ)|) := by
    calc |∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)|
        ≤ ∑ j : Fin M, |(y j.1 : ℝ) * (v j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin M, (y j.1 : ℝ) * |(v j : ℝ)| := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ < ∑ j : Fin M, (((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1)) * |(v j : ℝ)| := by
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j0, Finset.mem_univ _, ?_⟩
          · exact mul_le_mul_of_nonneg_right (le_of_lt (hy_lt j)) (abs_nonneg _)
          · have hvj0 : (0 : ℝ) < |(v j0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hj0)
            exact mul_lt_mul_of_pos_right (hy_lt j0) hvj0
      _ = ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) * (∑ j : Fin M, |(v j : ℝ)|) := by
          rw [← Finset.mul_sum]
  linarith

/-- **1D Positivity-Only `ℓ_2` & `ℓ_1` Norm Exclusion
(`one_dim_positivity_norm_exclusion`):**
Under the hypotheses of `one_dim_positivity_Z0_nonvanishing`, deduces BOTH:
1. `ℓ_2` bound: `5 * 2^(2 * L) < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * (∑ j, (v j)^2)`, and
2. `ℓ_1` bound: `2^L < (y 0 + 1) * (3/2)^(M - 1) * (∑ j, |v j|)`. -/
theorem one_dim_positivity_norm_exclusion (y ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (v : Fin M → ℤ)
    (hv_ne : v ≠ 0)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0)
    (hP : (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |v j|) ≤
      (3 : ℤ) ^ L * |intEvalThreeHalves v|) :
    5 * (2 : ℝ) ^ (2 * L) <
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) * (∑ j : Fin M, (v j : ℝ) ^ 2) ∧
    (2 : ℝ) ^ L < ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) * (∑ j : Fin M, |(v j : ℝ)|) := by
  refine ⟨?_, one_dim_positivity_l1_exclusion y ε L M hM hrec heps hy0 v hv_ne hker hP⟩
  have hZ0_ne := one_dim_positivity_Z0_nonvanishing y ε L M hM hrec heps hy0 v hv_ne hker hP
  have hker0 : ∀ m < L, ∑ j : Fin M, (ε (0 + m + j.1) : ℤ) * v j = 0 := by
    simpa using hker
  have hdvd : (2 : ℤ) ^ L ∣ ∑ j : Fin M, (y j.1 : ℤ) * v j := by
    simpa using (kernel_Z_recurrence_and_dvd y ε 0 M L hrec v hker0).2
  have hle_Z : (2 : ℤ) ^ L ≤ |∑ j : Fin M, (y j.1 : ℤ) * v j| :=
    Int.le_of_dvd (abs_pos.mpr hZ0_ne) (dvd_abs_of_dvd hdvd)
  have hle_R : (2 : ℝ) ^ L ≤ |∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)| := by
    exact_mod_cast hle_Z
  have hsq : (2 : ℝ) ^ (2 * L) ≤ (∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)) ^ 2 := by
    have h2 := pow_le_pow_left₀ (by positivity) hle_R 2
    rw [sq_abs, ← pow_mul, mul_comm L 2] at h2
    exact h2
  have hcs : (∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)) ^ 2 ≤
      (∑ j : Fin M, (y j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v j : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin M => (y j.1 : ℝ)) (fun j : Fin M => (v j : ℝ))
  obtain ⟨j0, hj0⟩ : ∃ j : Fin M, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  have hv_sq_pos : (0 : ℝ) < ∑ j : Fin M, (v j : ℝ) ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨j0, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hj0)⟩
  have hy_ub := orbit_l2_sq_upper_bound y ε M hM hrec heps
  have hmul := mul_lt_mul_of_pos_right hy_ub hv_sq_pos
  linarith

/-- **Asymptotic 1D Positivity-Only Infinite-Orbit Exclusion
(`asymptotic_one_dim_positivity_infinite_orbit_exclusion`):**
If for every `R : ℝ` there exist `L, M` (`1 ≤ M`) and nonzero `v ∈ ker_ℤ(W_{L, M})` with
`2^(L + M - 1) * (∑ j, |v j|) ≤ 3^L * |intEvalThreeHalves v|` and
`R * (3/2)^(2 * (M - 1)) * (∑ j, (v j)^2) ≤ 2^(2 * L)`, then no positive `3/2`-orbit can
produce `ε` (`False`). -/
theorem asymptotic_one_dim_positivity_infinite_orbit_exclusion (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (hasymp : ∀ R : ℝ, ∃ L M : ℕ, 1 ≤ M ∧ ∃ v : Fin M → ℤ,
      v ≠ 0 ∧
      (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0) ∧
      (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |v j|) ≤ (3 : ℤ) ^ L * |intEvalThreeHalves v| ∧
      R * (3 / 2 : ℝ) ^ (2 * (M - 1)) * (∑ j : Fin M, (v j : ℝ) ^ 2) ≤ (2 : ℝ) ^ (2 * L)) :
    False := by
  obtain ⟨L, M, hM, v, hv_ne, hker, hP, hbound⟩ :=
    hasymp ((9 / 5 : ℝ) * ((y 0 : ℝ) + 1) ^ 2)
  have hexcl := (one_dim_positivity_norm_exclusion y ε L M hM hrec heps hy0 v hv_ne hker hP).1
  linarith

/-- **Genuine-Orbit 1D Exponential `P_v(3/2)`-Collapse Law
(`genuine_orbit_one_dim_exponential_P32_collapse`):**
Contrapositive structural law: on any positive `3/2`-orbit (`1 ≤ y 0`), every nonzero
`v ∈ ker_ℤ(W_{L, M})` satisfying
`9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * (∑ j, (v j)^2) ≤ 5 * 2^(2 * L)`
MUST lie in the exponentially thin `(2/3)^L`-neighborhood of `H_{3/2}`:
`3^L * |intEvalThreeHalves v| < 2^(L + M - 1) * (∑ j, |v j|)`. -/
theorem genuine_orbit_one_dim_exponential_P32_collapse (y ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (v : Fin M → ℤ)
    (hv_ne : v ≠ 0)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0)
    (hshort : 9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
      (∑ j : Fin M, (v j : ℝ) ^ 2) ≤ 5 * (2 : ℝ) ^ (2 * L)) :
    (3 : ℤ) ^ L * |intEvalThreeHalves v| < (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |v j|) := by
  by_contra hge
  push Not at hge
  have hexcl := (one_dim_positivity_norm_exclusion y ε L M hM hrec heps hy0 v hv_ne hker hge).1
  linarith

/-! ## Section 2: Unconditional Analytic 1D Corollaries -/

/-- **Two-Sparse Repeated-Column Exclusion (`two_sparse_repeated_column_exclusion`):**
If `a < b < M`, `4 ≤ L`, and columns `a, b` of `W_{L, M}` agree (`∀ m < L, ε (m + a) = ε (m + b)`),
then for `v = e_a - e_b ∈ ker_ℤ(W_{L, M})` on any positive `3/2`-orbit (`1 ≤ y 0`):
1. `Z_0(e_a - e_b) = (y a : ℤ) - (y b : ℤ) ≠ 0`, and
2. `2^L < 2 * (y 0 + 1) * (3/2)^(M - 1)`. -/
theorem two_sparse_repeated_column_exclusion (y ε : ℕ → ℕ) (L M a b : ℕ)
    (hab : a < b) (hbM : b < M) (hL : 4 ≤ L)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (hrep : ∀ m < L, ε (m + a) = ε (m + b)) :
    (y a : ℤ) - (y b : ℤ) ≠ 0 ∧
    (2 : ℝ) ^ L < 2 * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) := by
  have hM : 1 ≤ M := by omega
  let ia : Fin M := ⟨a, by omega⟩
  let ib : Fin M := ⟨b, hbM⟩
  have hiab : ia ≠ ib := by
    intro h
    have := congrArg Fin.val h
    dsimp only [ia, ib] at this
    omega
  let v : Fin M → ℤ := fun j => if j = ia then 1 else if j = ib then -1 else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congr_fun h0 ia
    simp [v] at this
  have hsum_fn : ∀ f : Fin M → ℤ, ∑ j : Fin M, f j * v j = f ia - f ib := by
    intro f
    have hsplit : ∑ j : Fin M, f j * v j =
        ∑ j : Fin M, ((if j = ia then f ia else 0) + (if j = ib then -f ib else 0)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [v]
      by_cases hja : j = ia
      · subst hja; simp [hiab]
      · by_cases hjb : j = ib
        · subst hjb; simp [hja]
        · simp [hja, hjb]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0 := by
    intro m hm
    rw [hsum_fn (fun j => (ε (m + j.1) : ℤ))]
    dsimp only [ia, ib]
    rw [hrep m hm, sub_self]
  have hl1_Z : ∑ j : Fin M, |v j| = 2 := by
    have hsplit : ∑ j : Fin M, |v j| =
        ∑ j : Fin M, ((if j = ia then (1 : ℤ) else 0) + (if j = ib then (1 : ℤ) else 0)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [v]
      by_cases hja : j = ia
      · subst hja; simp [hiab]
      · by_cases hjb : j = ib
        · subst hjb; simp [hja]
        · simp [hja, hjb]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hPv : ∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1 =
      (3 / 2 : ℝ) ^ a - (3 / 2 : ℝ) ^ b := by
    have hsplit : ∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1 =
        ∑ j : Fin M, ((if j = ia then (3 / 2 : ℝ) ^ a else 0) +
          (if j = ib then -((3 / 2 : ℝ) ^ b) else 0)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [v]
      by_cases hja : j = ia
      · subst hja; simp [hiab, ia]
      · by_cases hjb : j = ib
        · subst hjb; simp [hja, ib]
        · simp [hja, hjb]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hPv_ge : (1 / 2 : ℝ) ≤ |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
    rw [hPv, abs_sub_comm]
    have ha_le : a + 1 ≤ b := by omega
    have hpow_b : (3 / 2 : ℝ) ^ (a + 1) ≤ (3 / 2 : ℝ) ^ b :=
      pow_le_pow_right₀ (by norm_num) ha_le
    have hpow_a : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
    rw [pow_succ] at hpow_b
    have hdiff : (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ b - (3 / 2 : ℝ) ^ a := by linarith
    rw [abs_of_nonneg (by linarith)]
    exact hdiff
  have h32_L : (4 : ℝ) ≤ (3 / 2 : ℝ) ^ L := by
    calc (4 : ℝ) ≤ (3 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL
  have hP_R : (2 : ℝ) ^ (L + M - 1) * (∑ j : Fin M, |(v j : ℝ)|) ≤
      (3 : ℝ) ^ L * |(intEvalThreeHalves v : ℝ)| := by
    have hl1_R : ∑ j : Fin M, |(v j : ℝ)| = 2 := by exact_mod_cast hl1_Z
    rw [hl1_R, intEvalThreeHalves_cast_real hM v, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (M - 1))]
    have hexp : L + M - 1 = L + (M - 1) := by omega
    rw [hexp, pow_add]
    have hprod : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
      calc (2 : ℝ) = 4 * (1 / 2 : ℝ) := by norm_num
        _ ≤ (3 / 2 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| :=
            mul_le_mul h32_L hPv_ge (by positivity) (by positivity)
    have h2ne : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (M - 1))
    have hrew : (2 : ℝ) ^ L * (2 : ℝ) ^ (M - 1) *
        ((3 / 2 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1|) =
        (3 : ℝ) ^ L * ((2 : ℝ) ^ (M - 1) * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1|) := by
      rw [div_pow]
      field_simp [h2ne]
    linarith
  have hP : (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |v j|) ≤
      (3 : ℤ) ^ L * |intEvalThreeHalves v| := by
    exact_mod_cast hP_R
  have hZ0 := one_dim_positivity_Z0_nonvanishing y ε L M hM hrec heps hy0 v hv_ne hker hP
  have hl1 := one_dim_positivity_l1_exclusion y ε L M hM hrec heps hy0 v hv_ne hker hP
  rw [hsum_fn (fun j => (y j.1 : ℤ))] at hZ0
  have hl1_R : ∑ j : Fin M, |(v j : ℝ)| = 2 := by exact_mod_cast hl1_Z
  rw [hl1_R] at hl1
  exact ⟨hZ0, by linarith⟩

private lemma geom_sum_three_halves (k : ℕ) :
    ∑ i ∈ Finset.range k, (3 / 2 : ℝ) ^ i = 2 * ((3 / 2 : ℝ) ^ k - 1) := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- **Leading-Gap-3 `{-1, 0, 1}` Sign-Vector Exclusion
(`leading_gap_three_sign_vector_exclusion`):**
If `v ∈ ker_ℤ(W_{L, M})` satisfies `∀ j, |v j| ≤ 1`, has largest nonzero index `m : Fin M`
(`v m ≠ 0`, `∀ j > m, v j = 0`) with a gap `≥ 3` below `m` (`∀ j < m, v j ≠ 0 → j.1 + 3 ≤ m.1`),
and `9 * (∑ j, |v j|) ≤ (3/2)^L`, then on any positive `3/2`-orbit (`1 ≤ y 0`):
1. `Z_0(v) ≠ 0`,
2. `5 * 2^(2 * L) < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * (∑ j, (v j)^2)`, and
3. `2^L < (y 0 + 1) * (3/2)^(M - 1) * (∑ j, |v j|)`. -/
theorem leading_gap_three_sign_vector_exclusion (y ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (v : Fin M → ℤ)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0)
    (hsign : ∀ j : Fin M, |v j| ≤ 1)
    (m : Fin M)
    (hm_ne : v m ≠ 0)
    (hm_top : ∀ j : Fin M, m < j → v j = 0)
    (hgap : ∀ j : Fin M, j < m → v j ≠ 0 → j.1 + 3 ≤ m.1)
    (hL : (9 : ℝ) * (∑ j : Fin M, |(v j : ℝ)|) ≤ (3 / 2 : ℝ) ^ L) :
    ∑ j : Fin M, (y j.1 : ℤ) * v j ≠ 0 ∧
    5 * (2 : ℝ) ^ (2 * L) <
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) * (∑ j : Fin M, (v j : ℝ) ^ 2) ∧
    (2 : ℝ) ^ L < ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) * (∑ j : Fin M, |(v j : ℝ)|) := by
  have hv_ne : v ≠ 0 := by
    intro h0
    exact hm_ne (congr_fun h0 m)
  have hvm_abs : |(v m : ℝ)| = 1 := by
    have h1 : |v m| ≤ 1 := hsign m
    have h2 : 1 ≤ |v m| := by
      have : 0 < |v m| := abs_pos.mpr hm_ne
      omega
    have heq : |v m| = 1 := le_antisymm h1 h2
    exact_mod_cast heq
  -- Lower bound |P_v(3/2)| ≥ 1/9
  have hPv_lb : (1 / 9 : ℝ) ≤ |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
    have hsplit : ∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1 =
        (v m : ℝ) * (3 / 2 : ℝ) ^ m.1 +
        ∑ j ∈ Finset.univ.erase m, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    have hlead : |(v m : ℝ) * (3 / 2 : ℝ) ^ m.1| = (3 / 2 : ℝ) ^ m.1 := by
      rw [abs_mul, hvm_abs, one_mul, abs_of_nonneg (by positivity)]
    have htail_le : |∑ j ∈ Finset.univ.erase m, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 + 3 ≤ m.1), (3 / 2 : ℝ) ^ j.1 := by
      calc |∑ j ∈ Finset.univ.erase m, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1|
          ≤ ∑ j ∈ Finset.univ.erase m, |(v j : ℝ) * (3 / 2 : ℝ) ^ j.1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase m, |(v j : ℝ)| * (3 / 2 : ℝ) ^ j.1 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ j.1)]
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 + 3 ≤ m.1),
              |(v j : ℝ)| * (3 / 2 : ℝ) ^ j.1 := by
            refine Finset.sum_subset ?_ ?_ |>.symm
            · intro j hj
              rw [Finset.mem_filter] at hj
              rw [Finset.mem_erase]
              refine ⟨?_, Finset.mem_univ _⟩
              intro hjm; subst hjm; omega
            · intro j hj hnot
              rw [Finset.mem_erase] at hj
              rw [Finset.mem_filter] at hnot
              push Not at hnot
              have hnot_le : m.1 < j.1 + 3 := hnot (Finset.mem_univ j)
              have hvj0 : v j = 0 := by
                rcases lt_trichotomy j m with hlt | rfl | hgt
                · by_contra hne
                  have := hgap j hlt hne
                  omega
                · exact absurd rfl hj.1
                · exact hm_top j hgt
              simp [hvj0]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 + 3 ≤ m.1), (3 / 2 : ℝ) ^ j.1 := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            have hle1 : |(v j : ℝ)| ≤ 1 := by exact_mod_cast hsign j
            exact mul_le_of_le_one_left (by positivity) hle1
    have htri : (3 / 2 : ℝ) ^ m.1 -
        |∑ j ∈ Finset.univ.erase m, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| ≤
        |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
      have h := abs_sub_abs_le_abs_add ((v m : ℝ) * (3 / 2 : ℝ) ^ m.1)
        (∑ j ∈ Finset.univ.erase m, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1)
      rw [hlead, ← hsplit] at h
      exact h
    by_cases hm3 : m.1 < 3
    · have hempty : Finset.univ.filter (fun j : Fin M => j.1 + 3 ≤ m.1) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hempty, Finset.sum_empty] at htail_le
      have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m.1 := one_le_pow₀ (by norm_num)
      linarith
    · push Not at hm3
      have hsum_filt : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 + 3 ≤ m.1), (3 / 2 : ℝ) ^ j.1 ≤
          ∑ i ∈ Finset.range (m.1 - 2), (3 / 2 : ℝ) ^ i := by
        have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 + 3 ≤ m.1), (3 / 2 : ℝ) ^ j.1 =
            ∑ i ∈ Finset.range (m.1 - 2), (3 / 2 : ℝ) ^ i := by
          refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj
            rw [Finset.mem_range]; omega
          · intro j₁ _ j₂ _ heq
            exact Fin.ext heq
          · intro i hi
            rw [Finset.mem_range] at hi
            refine ⟨⟨i, by omega⟩, ?_, rfl⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
          · intro j _; rfl
        rw [hbij]
      rw [geom_sum_three_halves] at hsum_filt
      have hpow_m : (3 / 2 : ℝ) ^ m.1 = (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ (m.1 - 2) := by
        have hexp : m.1 = (m.1 - 2) + 2 := by omega
        conv_lhs => rw [hexp, pow_add]
        norm_num
        ring
      have hpow_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (m.1 - 2) := one_le_pow₀ (by norm_num)
      linarith
  -- Combine |P_v(3/2)| ≥ 1/9 with hL to apply Section 1 theorems
  have hP_R : (2 : ℝ) ^ (L + M - 1) * (∑ j : Fin M, |(v j : ℝ)|) ≤
      (3 : ℝ) ^ L * |(intEvalThreeHalves v : ℝ)| := by
    have hprod : ∑ j : Fin M, |(v j : ℝ)| ≤
        (3 / 2 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
      have h1 : (1 / 9 : ℝ) * (3 / 2 : ℝ) ^ L ≤
          |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| * (3 / 2 : ℝ) ^ L :=
        mul_le_mul_of_nonneg_right hPv_lb (by positivity)
      linarith
    rw [intEvalThreeHalves_cast_real hM v, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (M - 1))]
    have hexp : L + M - 1 = L + (M - 1) := by omega
    rw [hexp, pow_add]
    have hmul := mul_le_mul_of_nonneg_left hprod
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (M - 1))
    have h2ne : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hrew : (2 : ℝ) ^ L * (2 : ℝ) ^ (M - 1) *
        ((3 / 2 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1|) =
        (3 : ℝ) ^ L * ((2 : ℝ) ^ (M - 1) * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1|) := by
      rw [div_pow]
      field_simp [h2ne]
    linarith
  have hP : (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |v j|) ≤
      (3 : ℤ) ^ L * |intEvalThreeHalves v| := by
    exact_mod_cast hP_R
  have hZ0 := one_dim_positivity_Z0_nonvanishing y ε L M hM hrec heps hy0 v hv_ne hker hP
  have hnorm := one_dim_positivity_norm_exclusion y ε L M hM hrec heps hy0 v hv_ne hker hP
  exact ⟨hZ0, hnorm.1, hnorm.2⟩

/-! ## Section 3: Induced Rational Seed & `ℙ¹(ℚ)` Hyperplane Equivalence -/

/-- Particular rational orbit `y_part` with `y_part 0 = 0` and
`2 * y_part (t + 1) = 3 * y_part t + ε t`. -/
def yPart (ε : ℕ → ℕ) : ℕ → ℚ
  | 0 => 0
  | t + 1 => (3 * yPart ε t + (ε t : ℚ)) / 2

private lemma yPart_rec (ε : ℕ → ℕ) (t : ℕ) :
    2 * yPart ε (t + 1) - 3 * yPart ε t = (ε t : ℚ) := by
  simp only [yPart]
  ring

/-- Homogeneous functional `φ_hom(v) = P_v(3/2) = ∑ v_j * (3/2)^j`. -/
def phiHom {M : ℕ} (v : Fin M → ℚ) : ℚ :=
  ∑ j : Fin M, v j * (3 / 2 : ℚ) ^ j.1

/-- Particular functional `φ_part(v) = ∑ v_j * y_part(j)`. -/
def phiPart (ε : ℕ → ℕ) {M : ℕ} (v : Fin M → ℚ) : ℚ :=
  ∑ j : Fin M, v j * yPart ε j.1

/-- Linear map `Φ : ℚ^M →ₗ[ℚ] ℚ × ℚ`, `v ↦ (φ_hom(v), φ_part(v))`. -/
def Phi (ε : ℕ → ℕ) (M : ℕ) : (Fin M → ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun v := (phiHom v, phiPart ε v)
  map_add' v₁ v₂ := by
    ext <;> simp [phiHom, phiPart, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext <;> simp [phiHom, phiPart, Finset.mul_sum, mul_assoc]

private lemma intEvalThreeHalves_cast_rat {M : ℕ} (hM : 1 ≤ M) (v : Fin M → ℤ) :
    (intEvalThreeHalves v : ℚ) = (2 : ℚ) ^ (M - 1) * phiHom (fun j => (v j : ℚ)) := by
  dsimp only [intEvalThreeHalves, phiHom]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hj : j.1 ≤ M - 1 := by omega
  have hexp : (M - 1 - j.1) + j.1 = M - 1 := by omega
  have h2pow : (2 : ℚ) ^ (M - 1) = (2 : ℚ) ^ (M - 1 - j.1) * (2 : ℚ) ^ j.1 := by
    rw [← pow_add, hexp]
  have h32 : (3 / 2 : ℚ) ^ j.1 = (3 : ℚ) ^ j.1 / (2 : ℚ) ^ j.1 := div_pow 3 2 j.1
  have h2ne : (2 : ℚ) ^ j.1 ≠ 0 := by positivity
  rw [h2pow, h32]
  field_simp [h2ne]

private lemma exists_twoSSubThreeRat_of_phiHom_eq_zero {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℚ) (hroot : phiHom v = 0) :
    ∃ u : Fin (M - 1) → ℚ, v = twoSSubThreeRat hM u := by
  let S : ℕ → ℚ := fun k =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 ≤ k),
      v j * (2 : ℚ) ^ (k - j.1) * (3 : ℚ) ^ j.1
  have hS_rec : ∀ k : ℕ, (hk : k + 1 < M) →
      S (k + 1) = 2 * S k + (3 : ℚ) ^ (k + 1) * v ⟨k + 1, hk⟩ := by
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
  have hSM : S (M - 1) = 0 := by
    dsimp only [S]
    have hfilt : Finset.univ.filter (fun j : Fin M => j.1 ≤ M - 1) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [hfilt]
    have hrel : ∑ j : Fin M, v j * (2 : ℚ) ^ (M - 1 - j.1) * (3 : ℚ) ^ j.1 =
        (2 : ℚ) ^ (M - 1) * phiHom v := by
      dsimp only [phiHom]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj : j.1 ≤ M - 1 := by omega
      have hexp : (M - 1 - j.1) + j.1 = M - 1 := by omega
      have h2pow : (2 : ℚ) ^ (M - 1) = (2 : ℚ) ^ (M - 1 - j.1) * (2 : ℚ) ^ j.1 := by
        rw [← pow_add, hexp]
      have h32 : (3 / 2 : ℚ) ^ j.1 = (3 : ℚ) ^ j.1 / (2 : ℚ) ^ j.1 := div_pow 3 2 j.1
      have h2ne : (2 : ℚ) ^ j.1 ≠ 0 := by positivity
      rw [h2pow, h32]
      field_simp [h2ne]
    rw [hrel, hroot, mul_zero]
  let u : Fin (M - 1) → ℚ := fun k => -S k.1 / (3 : ℚ) ^ (k.1 + 1)
  have hu_mul : ∀ k : Fin (M - 1), -(3 : ℚ) ^ (k.1 + 1) * u k = S k.1 := by
    intro k
    dsimp only [u]
    have h3ne : (3 : ℚ) ^ (k.1 + 1) ≠ 0 := by positivity
    field_simp [h3ne]
  refine ⟨u, ?_⟩
  ext i
  dsimp only [twoSSubThreeRat]
  split_ifs with hi0 hilast
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq]
    have h0 := hu_mul ⟨0, by omega⟩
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
  · have hi_eq : i = ⟨M - 1, by omega⟩ := Fin.ext hilast
    rw [hi_eq]
    have hrecS := hS_rec (M - 2) (by omega)
    have hsub : M - 2 + 1 = M - 1 := by omega
    simp only [hsub] at hrecS
    rw [hSM] at hrecS
    have hlast := hu_mul ⟨M - 2, by omega⟩
    simp only [hsub] at hlast
    rw [← hlast] at hrecS
    have h3ne : (3 : ℚ) ^ (M - 1) ≠ 0 := by positivity
    have hcancel : (3 : ℚ) ^ (M - 1) * (v ⟨M - 1, by omega⟩ - 2 * u ⟨M - 2, by omega⟩) = 0 := by
      linarith
    have hzero := (mul_eq_zero.mp hcancel).resolve_left h3ne
    linarith
  · have h1 := hu_mul ⟨i.1 - 1, by omega⟩
    have h2 := hu_mul ⟨i.1, by omega⟩
    have hsub : i.1 - 1 + 1 = i.1 := by omega
    have hrecS := hS_rec (i.1 - 1) (by omega)
    have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin M) = i := Fin.ext hsub
    rw [hi_eq] at hrecS
    simp only [hsub] at hrecS h1
    rw [← h1, ← h2] at hrecS
    have hpow : (3 : ℚ) ^ (i.1 + 1) = (3 : ℚ) ^ i.1 * 3 := by rw [pow_succ]
    have h3ne : (3 : ℚ) ^ i.1 ≠ 0 := by positivity
    have hcancel : (3 : ℚ) ^ i.1 * (v i - (2 * u ⟨i.1 - 1, by omega⟩ - 3 * u ⟨i.1, by omega⟩)) = 0 := by
      calc (3 : ℚ) ^ i.1 * (v i - (2 * u ⟨i.1 - 1, by omega⟩ - 3 * u ⟨i.1, by omega⟩))
          = (2 * (-(3 : ℚ) ^ i.1 * u ⟨i.1 - 1, by omega⟩) + (3 : ℚ) ^ i.1 * v i) -
            (-((3 : ℚ) ^ i.1 * 3) * u ⟨i.1, by omega⟩) := by ring
        _ = (-(3 : ℚ) ^ (i.1 + 1) * u ⟨i.1, by omega⟩) -
            (-((3 : ℚ) ^ i.1 * 3) * u ⟨i.1, by omega⟩) := by rw [← hrecS]
        _ = 0 := by rw [hpow]; ring
    have hzero := (mul_eq_zero.mp hcancel).resolve_left h3ne
    linarith

/-- **Exact Kernel Characterization of `Φ` on `ker_ℚ(W_{L, M})` (`ker_Phi_eq_Dker`):**
For `2 ≤ M` and any `v ∈ ker_ℚ(W_{L, M})`,
`Phi ε M v = 0 ↔ v ∈ D(ker_ℚ(W_{L+1, M-1}))`. -/
theorem ker_Phi_eq_Dker (ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (v : Fin M → ℚ) (hv : v ∈ kerSubmodule ε L M) :
    Phi ε M v = 0 ↔ v ∈ DkerSubmodule ε L M hM := by
  constructor
  · intro hPhi
    have hhom : phiHom v = 0 := congrArg Prod.fst hPhi
    have hpart : phiPart ε v = 0 := congrArg Prod.snd hPhi
    obtain ⟨u, rfl⟩ := exists_twoSSubThreeRat_of_phiHom_eq_zero hM v hhom
    refine ⟨u, ?_, rfl⟩
    intro m hm
    induction m with
    | zero =>
      have hsbp := summation_by_parts_twoSSubThreeRat hM u (yPart ε) 0
      simp only [zero_add] at hsbp
      have hEq : ∑ i : Fin (M - 1), (ε i.1 : ℚ) * u i = phiPart ε (twoSSubThreeRat hM u) := by
        dsimp only [phiPart]
        conv_rhs => rw [Finset.sum_congr rfl (fun j _ => mul_comm _ _)]
        rw [hsbp]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [yPart_rec]
      simpa [hEq] using hpart
    | succ k ih =>
      have hkL : k < L := by omega
      have hEk := ih (by omega)
      have hv_k : ∑ j : Fin M, (ε (k + j.1) : ℚ) * twoSSubThreeRat hM u j = 0 := hv k hkL
      have hsbp := summation_by_parts_twoSSubThreeRat hM u (fun t => (ε t : ℚ)) k
      rw [hv_k] at hsbp
      have hsplit : ∑ i : Fin (M - 1),
            (2 * (ε (k + i.1 + 1) : ℚ) - 3 * (ε (k + i.1) : ℚ)) * u i =
          2 * (∑ i : Fin (M - 1), (ε ((k + 1) + i.1) : ℚ) * u i) -
          3 * (∑ i : Fin (M - 1), (ε (k + i.1) : ℚ) * u i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hidx : k + i.1 + 1 = (k + 1) + i.1 := by omega
        rw [hidx]; ring
      rw [hsplit, hEk, mul_zero, sub_zero] at hsbp
      linarith
  · rintro ⟨u, hu_ker, rfl⟩
    apply Prod.ext
    · change phiHom (twoSSubThreeRat hM u) = 0
      dsimp only [phiHom]
      have hsbp := summation_by_parts_twoSSubThreeRat hM u (fun t => (3 / 2 : ℚ) ^ t) 0
      simp only [zero_add] at hsbp
      rw [Finset.sum_congr rfl (fun j _ => mul_comm _ _), hsbp]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [pow_succ]
      ring
    · change phiPart ε (twoSSubThreeRat hM u) = 0
      dsimp only [phiPart]
      have hsbp := summation_by_parts_twoSSubThreeRat hM u (yPart ε) 0
      simp only [zero_add] at hsbp
      rw [Finset.sum_congr rfl (fun j _ => mul_comm _ _), hsbp]
      have hEq : ∑ i : Fin (M - 1), (2 * yPart ε (i.1 + 1) - 3 * yPart ε i.1) * u i =
          ∑ i : Fin (M - 1), (ε (0 + i.1) : ℚ) * u i := by
        refine Finset.sum_congr rfl (fun i _ => by simp only [zero_add, yPart_rec])
      rw [hEq]
      exact hu_ker 0 (by omega)

/-- **Shift-Pair Collapse (`shift_pair_collapse`):**
If `u ∈ ker_ℤ(W_{L+1, M-1})` (`2 ≤ M`), then the shift pair `v₁ = (u, 0)` and `v₂ = (0, u)`
satisfies:
1. `v₁, v₂ ∈ ker_ℤ(W_{L, M})`,
2. `2 * v₂ - 3 * v₁ = D u` (`IsTwoSSubThreeProduct hM (fun j => 2 * v₂ j - 3 * v₁ j) u`),
3. `(fun j => (2 * v₂ j - 3 * v₁ j : ℚ)) ∈ DkerSubmodule ε L M hM`, and
4. the `H_{3/2}`-combination `w = intEvalThreeHalves v₂ • v₁ - intEvalThreeHalves v₁ • v₂`
   has unique `D`-factor `u_w` with `E_0(u_w) = 0`. -/
theorem shift_pair_collapse (ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (u : Fin (M - 1) → ℤ)
    (hu : ∀ m < L + 1, ∑ i : Fin (M - 1), (ε (m + i.1) : ℤ) * u i = 0) :
    let v₁ : Fin M → ℤ := fun j => if h : j.1 < M - 1 then u ⟨j.1, h⟩ else 0
    let v₂ : Fin M → ℤ := fun j => if h : 0 < j.1 then u ⟨j.1 - 1, by omega⟩ else 0
    (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₁ j = 0) ∧
    (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₂ j = 0) ∧
    IsTwoSSubThreeProduct hM (fun j => 2 * v₂ j - 3 * v₁ j) u ∧
    (fun j => ((2 * v₂ j - 3 * v₁ j : ℤ) : ℚ)) ∈ DkerSubmodule ε L M hM ∧
    ∃ u_w : Fin (M - 1) → ℤ,
      IsTwoSSubThreeProduct hM
        (fun j => intEvalThreeHalves v₂ * v₁ j - intEvalThreeHalves v₁ * v₂ j) u_w ∧
      ∑ i : Fin (M - 1), (ε i.1 : ℤ) * u_w i = 0 := by
  dsimp only
  let v₁ : Fin M → ℤ := fun j => if h : j.1 < M - 1 then u ⟨j.1, h⟩ else 0
  let v₂ : Fin M → ℤ := fun j => if h : 0 < j.1 then u ⟨j.1 - 1, by omega⟩ else 0
  have hv₁_ker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₁ j = 0 := by
    intro m hm
    have hsum : ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₁ j =
        ∑ i : Fin (M - 1), (ε (m + i.1) : ℤ) * u i := by
      have hlast : Finset.univ = insert (⟨M - 1, by omega⟩ : Fin M)
          (Finset.univ.filter (fun j : Fin M => j.1 < M - 1)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]
        have hj := j.2; omega
      have hnotmem : (⟨M - 1, by omega⟩ : Fin M) ∉
          Finset.univ.filter (fun j : Fin M => j.1 < M - 1) := by simp
      rw [hlast, Finset.sum_insert hnotmem]
      have hzero_last : (ε (m + (⟨M - 1, by omega⟩ : Fin M).1) : ℤ) * v₁ ⟨M - 1, by omega⟩ = 0 := by
        simp [v₁]
      rw [hzero_last, zero_add]
      refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact Fin.ext hval
      · intro i _
        refine ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.2⟩
      · intro j hj
        have hlt : j.1 < M - 1 := (Finset.mem_filter.mp hj).2
        simp [v₁, hlt]
    rw [hsum]
    exact hu m (by omega)
  have hv₂_ker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₂ j = 0 := by
    intro m hm
    have hsum : ∑ j : Fin M, (ε (m + j.1) : ℤ) * v₂ j =
        ∑ i : Fin (M - 1), (ε ((m + 1) + i.1) : ℤ) * u i := by
      have hfirst : Finset.univ = insert (⟨0, by omega⟩ : Fin M)
          (Finset.univ.filter (fun j : Fin M => 0 < j.1)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]
        have hj := j.2; omega
      have hnotmem : (⟨0, by omega⟩ : Fin M) ∉
          Finset.univ.filter (fun j : Fin M => 0 < j.1) := by simp
      rw [hfirst, Finset.sum_insert hnotmem]
      have hzero_first : (ε (m + (⟨0, by omega⟩ : Fin M).1) : ℤ) * v₂ ⟨0, by omega⟩ = 0 := by
        simp [v₂]
      rw [hzero_first, zero_add]
      refine Finset.sum_bij (fun j hj => ⟨j.1 - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨i.1 + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro j hj
        have hgt : 0 < j.1 := (Finset.mem_filter.mp hj).2
        simp only [v₂, hgt, ↓reduceDIte]
        have hidx : m + j.1 = m + 1 + (j.1 - 1) := by omega
        rw [hidx]
    rw [hsum]
    exact hu (m + 1) (by omega)
  have hprod : IsTwoSSubThreeProduct hM (fun j => 2 * v₂ j - 3 * v₁ j) u := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [v₁, v₂]
      have hlt : 0 < M - 1 := by omega
      simp [hlt]
    · intro i hi
      simp only [v₁, v₂]
      have h1 : 0 < i + 1 := by omega
      have h2 : i + 1 < M - 1 := hi
      simp [h1, h2]
    · simp only [v₁, v₂]
      have h1 : 0 < M - 1 := by omega
      have h2 : ¬ (M - 1 < M - 1) := by omega
      simp only [h1, h2, ↓reduceDIte, mul_zero, sub_zero]
      have hsub : (⟨M - 1 - 1, by omega⟩ : Fin (M - 1)) = ⟨M - 2, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hsub]
  have hmem_Dker : (fun j => ((2 * v₂ j - 3 * v₁ j : ℤ) : ℚ)) ∈ DkerSubmodule ε L M hM := by
    refine ⟨fun i => (u i : ℚ), ?_, ?_⟩
    · intro m hm
      have hq : ∑ i : Fin (M - 1), (ε (m + i.1) : ℚ) * (u i : ℚ) = 0 := by
        exact_mod_cast hu m hm
      exact hq
    · ext j
      rcases hprod with ⟨h0, hmid, hlast⟩
      dsimp only [twoSSubThreeRat] at h0 hmid hlast ⊢
      split_ifs with hj0 hjlast
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq, h0]; push_cast; ring
      · have hj_eq : j = ⟨M - 1, by omega⟩ := Fin.ext hjlast
        rw [hj_eq, hlast]; push_cast; ring
      · have hj_sub : j.1 - 1 + 1 = j.1 := by omega
        have hj_lt : j.1 - 1 + 1 < M - 1 := by omega
        have hmid_j := hmid (j.1 - 1) hj_lt
        have hj_eq1 : (⟨j.1 - 1 + 1, by omega⟩ : Fin M) = j := Fin.ext hj_sub
        have hj_eq2 : (⟨j.1 - 1 + 1, hj_lt⟩ : Fin (M - 1)) = ⟨j.1, by omega⟩ := Fin.ext hj_sub
        rw [hj_eq1, hj_eq2] at hmid_j
        rw [hmid_j]; push_cast; ring
  -- Compute intEvalThreeHalves v₁ and intEvalThreeHalves v₂ in terms of c := intEvalThreeHalves u
  let c : ℤ := intEvalThreeHalves u
  have hev1 : intEvalThreeHalves v₁ = 2 * c := by
    dsimp only [intEvalThreeHalves, c]
    rw [Finset.mul_sum]
    have hlast : Finset.univ = insert (⟨M - 1, by omega⟩ : Fin M)
        (Finset.univ.filter (fun j : Fin M => j.1 < M - 1)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, true_iff]
      have hj := j.2; omega
    have hnotmem : (⟨M - 1, by omega⟩ : Fin M) ∉
        Finset.univ.filter (fun j : Fin M => j.1 < M - 1) := by simp
    rw [hlast, Finset.sum_insert hnotmem]
    have hzero_last : v₁ ⟨M - 1, by omega⟩ * (2 : ℤ) ^ (M - 1 - (M - 1)) * (3 : ℤ) ^ (M - 1) = 0 := by
      simp [v₁]
    simp only [hzero_last, zero_add]
    refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      exact Fin.ext hval
    · intro i _
      refine ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.2⟩
    · intro j hj
      have hlt : j.1 < M - 1 := (Finset.mem_filter.mp hj).2
      simp only [v₁, hlt, ↓reduceDIte]
      have hexp : M - 1 - j.1 = (M - 1 - 1 - j.1) + 1 := by omega
      rw [hexp, pow_succ]
      ring
  have hev2 : intEvalThreeHalves v₂ = 3 * c := by
    dsimp only [intEvalThreeHalves, c]
    rw [Finset.mul_sum]
    have hfirst : Finset.univ = insert (⟨0, by omega⟩ : Fin M)
        (Finset.univ.filter (fun j : Fin M => 0 < j.1)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, true_iff]
      have hj := j.2; omega
    have hnotmem : (⟨0, by omega⟩ : Fin M) ∉
        Finset.univ.filter (fun j : Fin M => 0 < j.1) := by simp
    rw [hfirst, Finset.sum_insert hnotmem]
    have hzero_first : v₂ ⟨0, by omega⟩ * (2 : ℤ) ^ (M - 1 - 0) * (3 : ℤ) ^ 0 = 0 := by
      simp [v₂]
    simp only [hzero_first, zero_add]
    refine Finset.sum_bij (fun j hj => ⟨j.1 - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
      ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      have hval := congrArg Fin.val heq
      dsimp only at hval
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨i.1 + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro j hj
      have hgt : 0 < j.1 := (Finset.mem_filter.mp hj).2
      simp only [v₂, hgt, ↓reduceDIte]
      have hexp1 : M - 1 - j.1 = M - 1 - 1 - (j.1 - 1) := by omega
      have h3pow : (3 : ℤ) ^ j.1 = (3 : ℤ) ^ (j.1 - 1) * 3 := by
        rw [← pow_succ, show j.1 - 1 + 1 = j.1 by omega]
      rw [hexp1, h3pow]
      ring
  refine ⟨hv₁_ker, hv₂_ker, hprod, hmem_Dker, fun i => -c * u i, ?_, ?_⟩
  · rcases hprod with ⟨h0, hmid, hlast⟩
    dsimp only at h0 hmid hlast
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [hev1, hev2]
      linear_combination -c * h0
    · intro i hi
      dsimp only
      rw [hev1, hev2]
      linear_combination -c * hmid i hi
    · dsimp only
      rw [hev1, hev2]
      linear_combination -c * hlast
  · calc ∑ i : Fin (M - 1), (ε i.1 : ℤ) * (-c * u i)
        = -c * ∑ i : Fin (M - 1), (ε (0 + i.1) : ℤ) * u i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by simp only [zero_add]; ring)
      _ = 0 := by rw [hu 0 (by omega), mul_zero]

/-- **Induced Rational Seed Collapse Equivalence (`induced_rational_seed_collapse_iff`):**
For `2 ≤ M` and any `v₁, v₂ : Fin M → ℤ` with `intEvalThreeHalves v₁ ≠ 0` and
`intEvalThreeHalves v₂ ≠ 0`, if `u : Fin (M - 1) → ℤ` is the `D`-factor of
`w = intEvalThreeHalves v₂ • v₁ - intEvalThreeHalves v₁ • v₂`, then
`E_0(u) = 0 ↔ (-phiPart ε v₁ / phiHom v₁ = -phiPart ε v₂ / phiHom v₂)`. -/
theorem induced_rational_seed_collapse_iff (ε : ℕ → ℕ) (M : ℕ) (hM : 2 ≤ M)
    (v₁ v₂ : Fin M → ℤ)
    (h1 : intEvalThreeHalves v₁ ≠ 0)
    (h2 : intEvalThreeHalves v₂ ≠ 0)
    (u : Fin (M - 1) → ℤ)
    (hprod : IsTwoSSubThreeProduct hM
      (fun j => intEvalThreeHalves v₂ * v₁ j - intEvalThreeHalves v₁ * v₂ j) u) :
    ∑ i : Fin (M - 1), (ε i.1 : ℤ) * u i = 0 ↔
      -phiPart ε (fun j => (v₁ j : ℚ)) / phiHom (fun j => (v₁ j : ℚ)) =
      -phiPart ε (fun j => (v₂ j : ℚ)) / phiHom (fun j => (v₂ j : ℚ)) := by
  let w : Fin M → ℤ := fun j => intEvalThreeHalves v₂ * v₁ j - intEvalThreeHalves v₁ * v₂ j
  have hw_rat : (fun j => (w j : ℚ)) = twoSSubThreeRat hM (fun i => (u i : ℚ)) := by
    ext j
    rcases hprod with ⟨h0, hmid, hlast⟩
    dsimp only [twoSSubThreeRat, w] at h0 hmid hlast ⊢
    split_ifs with hj0 hjlast
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq, h0]; push_cast; ring
    · have hj_eq : j = ⟨M - 1, by omega⟩ := Fin.ext hjlast
      rw [hj_eq, hlast]; push_cast; ring
    · have hj_sub : j.1 - 1 + 1 = j.1 := by omega
      have hj_lt : j.1 - 1 + 1 < M - 1 := by omega
      have hmid_j := hmid (j.1 - 1) hj_lt
      have hj_eq1 : (⟨j.1 - 1 + 1, by omega⟩ : Fin M) = j := Fin.ext hj_sub
      have hj_eq2 : (⟨j.1 - 1 + 1, hj_lt⟩ : Fin (M - 1)) = ⟨j.1, by omega⟩ := Fin.ext hj_sub
      rw [hj_eq1, hj_eq2] at hmid_j
      rw [hmid_j]; push_cast; ring
  have hE0_Q : ((∑ i : Fin (M - 1), (ε i.1 : ℤ) * u i : ℤ) : ℚ) =
      (2 : ℚ) ^ (M - 1) *
        (phiHom (fun j => (v₂ j : ℚ)) * phiPart ε (fun j => (v₁ j : ℚ)) -
         phiHom (fun j => (v₁ j : ℚ)) * phiPart ε (fun j => (v₂ j : ℚ))) := by
    have hsbp := summation_by_parts_twoSSubThreeRat hM (fun i => (u i : ℚ)) (yPart ε) 0
    simp only [zero_add] at hsbp
    have hlhs : ((∑ i : Fin (M - 1), (ε i.1 : ℤ) * u i : ℤ) : ℚ) =
        ∑ i : Fin (M - 1), (2 * yPart ε (i.1 + 1) - 3 * yPart ε i.1) * (u i : ℚ) := by
      push_cast
      refine Finset.sum_congr rfl (fun i _ => by rw [yPart_rec])
    rw [hlhs, ← hsbp, ← hw_rat]
    have hsplit : ∑ j : Fin M, yPart ε j.1 * (w j : ℚ) =
        (intEvalThreeHalves v₂ : ℚ) * phiPart ε (fun j => (v₁ j : ℚ)) -
        (intEvalThreeHalves v₁ : ℚ) * phiPart ε (fun j => (v₂ j : ℚ)) := by
      dsimp only [w, phiPart]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by push_cast; ring)
    rw [hsplit, intEvalThreeHalves_cast_rat (by omega) v₁, intEvalThreeHalves_cast_rat (by omega) v₂]
    ring
  have hhom1 : phiHom (fun j => (v₁ j : ℚ)) ≠ 0 := by
    intro h0
    have hcast := intEvalThreeHalves_cast_rat (by omega) v₁
    rw [h0, mul_zero] at hcast
    exact h1 (by exact_mod_cast hcast)
  have hhom2 : phiHom (fun j => (v₂ j : ℚ)) ≠ 0 := by
    intro h0
    have hcast := intEvalThreeHalves_cast_rat (by omega) v₂
    rw [h0, mul_zero] at hcast
    exact h2 (by exact_mod_cast hcast)
  have h2ne : (2 : ℚ) ^ (M - 1) ≠ 0 := by positivity
  constructor
  · intro hE0
    have hE0' : ((∑ i : Fin (M - 1), (ε i.1 : ℤ) * u i : ℤ) : ℚ) = 0 := by
      exact_mod_cast hE0
    rw [hE0_Q] at hE0'
    have hdiff := (mul_eq_zero.mp hE0').resolve_left h2ne
    field_simp [hhom1, hhom2]
    linarith
  · intro hseed
    have hcross : phiHom (fun j => (v₂ j : ℚ)) * phiPart ε (fun j => (v₁ j : ℚ)) -
        phiHom (fun j => (v₁ j : ℚ)) * phiPart ε (fun j => (v₂ j : ℚ)) = 0 := by
      field_simp [hhom1, hhom2] at hseed
      linarith
    have hE0' : ((∑ i : Fin (M - 1), (ε i.1 : ℤ) * u i : ℤ) : ℚ) = 0 := by
      rw [hE0_Q, hcross, mul_zero]
    exact_mod_cast hE0'

/-- **Hyperplane Equivalence of Sublattice Collapse
(`hyperplane_equivalence_of_sublattice_collapse`):**
For `2 ≤ M` and any subspace `V ≤ ker_ℚ(W_{L, M})`,
`finrank_ℚ V - 1 ≤ finrank_ℚ (V ⊓ D(ker_ℚ(W_{L+1, M-1})))`
if and only if `V` is contained in a single `ℙ¹(ℚ)`-hyperplane
`H(a : b) = {v | a * phiHom v + b * phiPart ε v = 0}` with `(a, b) ≠ (0, 0)`. -/
theorem hyperplane_equivalence_of_sublattice_collapse (ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (V : Submodule ℚ (Fin M → ℚ))
    (hV : V ≤ kerSubmodule ε L M) :
    Module.finrank ℚ V - 1 ≤
      Module.finrank ℚ (V ⊓ DkerSubmodule ε L M hM : Submodule ℚ (Fin M → ℚ)) ↔
    ∃ a b : ℚ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ v ∈ V, a * phiHom v + b * phiPart ε v = 0 := by
  let f : V →ₗ[ℚ] (ℚ × ℚ) := (Phi ε M).domRestrict V
  -- Identify ker f with V ⊓ DkerSubmodule
  have hker_eq : Module.finrank ℚ (LinearMap.ker f) =
      Module.finrank ℚ (V ⊓ DkerSubmodule ε L M hM : Submodule ℚ (Fin M → ℚ)) := by
    let e : (LinearMap.ker f) ≃ₗ[ℚ] (V ⊓ DkerSubmodule ε L M hM : Submodule ℚ (Fin M → ℚ)) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, (ker_Phi_eq_Dker ε L M hM x.1.1 (hV x.1.2)).mp x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, (ker_Phi_eq_Dker ε L M hM y.1 (hV y.2.1)).mpr y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrn : Module.finrank ℚ (LinearMap.range f) +
      Module.finrank ℚ (V ⊓ DkerSubmodule ε L M hM : Submodule ℚ (Fin M → ℚ)) =
      Module.finrank ℚ V := by
    rw [← hker_eq]
    exact LinearMap.finrank_range_add_finrank_ker f
  have hiff_range :
      Module.finrank ℚ V - 1 ≤
        Module.finrank ℚ (V ⊓ DkerSubmodule ε L M hM : Submodule ℚ (Fin M → ℚ)) ↔
      Module.finrank ℚ (LinearMap.range f) ≤ 1 := by
    omega
  rw [hiff_range]
  constructor
  · intro hle1
    by_cases h0 : Module.finrank ℚ (LinearMap.range f) = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, fun v hv => ?_⟩
      have hbot : LinearMap.range f = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hmem : f ⟨v, hv⟩ ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) := by
        rw [← hbot]
        exact LinearMap.mem_range_self f ⟨v, hv⟩
      rw [Submodule.mem_bot] at hmem
      have hhom : phiHom v = 0 := congrArg Prod.fst hmem
      rw [hhom]; ring
    · have h1 : Module.finrank ℚ (LinearMap.range f) = 1 := by omega
      have hne_bot : LinearMap.range f ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at h1
        omega
      obtain ⟨p, hp_mem, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hspan_le : Submodule.span ℚ ({p} : Set (ℚ × ℚ)) ≤ LinearMap.range f :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)
      have hspan_fr : Module.finrank ℚ (Submodule.span ℚ ({p} : Set (ℚ × ℚ))) = 1 :=
        finrank_span_singleton hp_ne
      have hspan_eq : Submodule.span ℚ ({p} : Set (ℚ × ℚ)) = LinearMap.range f :=
        Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
      refine ⟨p.2, -p.1, ?_, fun v hv => ?_⟩
      · by_contra hall
        push Not at hall
        apply hp_ne
        ext
        · change p.1 = 0
          linarith [hall.2]
        · exact hall.1
      · have hfv : f ⟨v, hv⟩ ∈ Submodule.span ℚ ({p} : Set (ℚ × ℚ)) := by
          rw [hspan_eq]
          exact LinearMap.mem_range_self f ⟨v, hv⟩
        rw [Submodule.mem_span_singleton] at hfv
        obtain ⟨c, hc⟩ := hfv
        have hfst : c * p.1 = phiHom v := congrArg Prod.fst hc
        have hsnd : c * p.2 = phiPart ε v := congrArg Prod.snd hc
        rw [← hfst, ← hsnd]
        ring
  · rintro ⟨a, b, hab, hall⟩
    let L_ab : (ℚ × ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun p => a * p.1 + b * p.2
        map_add' := fun p q => by simp; ring
        map_smul' := fun c p => by simp; ring }
    have hle_ker : LinearMap.range f ≤ LinearMap.ker L_ab := by
      rintro p ⟨⟨v, hv⟩, rfl⟩
      exact hall v hv
    have hsurj : LinearMap.range L_ab = ⊤ := by
      rw [eq_top_iff]
      intro y _
      rcases hab with ha | hb
      · refine ⟨(y / a, 0), ?_⟩
        change a * (y / a) + b * 0 = y
        field_simp [ha]
        ring
      · refine ⟨(0, y / b), ?_⟩
        change a * 0 + b * (y / b) = y
        field_simp [hb]
        ring
    have hfr_range : Module.finrank ℚ (LinearMap.range L_ab) = 1 := by
      rw [hsurj, finrank_top, Module.finrank_self]
    have hfr_dom : Module.finrank ℚ (ℚ × ℚ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    have hfr_ker : Module.finrank ℚ (LinearMap.ker L_ab) = 1 := by
      have hrn_L := LinearMap.finrank_range_add_finrank_ker L_ab
      omega
    have hmono := Submodule.finrank_mono hle_ker
    omega

#print axioms one_dim_positivity_Z0_nonvanishing
#print axioms one_dim_positivity_l1_exclusion
#print axioms one_dim_positivity_norm_exclusion
#print axioms asymptotic_one_dim_positivity_infinite_orbit_exclusion
#print axioms genuine_orbit_one_dim_exponential_P32_collapse
#print axioms two_sparse_repeated_column_exclusion
#print axioms leading_gap_three_sign_vector_exclusion
#print axioms ker_Phi_eq_Dker
#print axioms shift_pair_collapse
#print axioms induced_rational_seed_collapse_iff
#print axioms hyperplane_equivalence_of_sublattice_collapse

end PositivityOneDimAndInducedSeedTheorems
