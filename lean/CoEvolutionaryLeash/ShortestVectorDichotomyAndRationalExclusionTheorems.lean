import Mathlib

/-!
# GA-1 Sharp Strict `D`-Contraction, Universal 2-Way Dichotomy, Two-Scale Rational Stabilization & Unconditional `ℤ_{(2)}`-Rational Orbit Lifts (Module #57)

Kernel-verified Lean 4 formalization of the Round 17 breakthroughs for Benchmark B
(`2 y_{t+1} = 3 y_t + ε_t`, `ε_t ≤ 1`, `1 ≤ y 0`):

1. **Section 1 — Sharp Strict `D`-Contraction & Unconditional Case-2 Kill:**
   - `two_S_sub_three_l2_sq_identity`: Exact `ℤ`-identity
     `(∑ j, (v j)^2) - (∑ i, (u i)^2) = 6 * u_0^2 + 6 * u_{M-2}^2 + 6 * ∑_{i=0}^{M-3} (u_i - u_{i+1})^2`.
   - `two_S_sub_three_strict_l2_contraction`: `u ≠ 0 → ∑ i, (u i)^2 + 12 ≤ ∑ j, (v j)^2` (sharp `+12`).
   - `two_S_sub_three_strict_l1_contraction`: `u ≠ 0 → ∑ i, |u i| + 4 ≤ ∑ j, |v j|` (sharp `+4`).
   - `two_S_sub_three_strict_linf_contraction`: `u ≠ 0 → (∀ i, |u i| ≤ B) → (∃ i, |u i| = B) → ∃ j, B + 2 ≤ |v j|` (sharp `+2`).
   - `B_int_two_S_sub_three_eq`: Pure-`ℤ` identity `B_int ε v = 2^(M - 1) * ∑ i, (ε i.1 : ℤ) * u i`.
   - `shortest_kernel_vector_avoids_Dker_l2`, `shortest_kernel_vector_avoids_Dker_l1`,
     `shortest_kernel_vector_avoids_Dker_linf`: Unconditional Case-2 kill for ALL `L ≥ 0, M ≥ 2`:
     any `ℓ_2` (resp. `ℓ_1`, `ℓ_∞`) shortest nonzero vector `v_min ∈ ker_ℤ(W_{L, M})` satisfies
     `A_int v_min ≠ 0 ∨ B_int ε v_min ≠ 0`.

2. **Section 2 — Row-Sum Siegel's Lemma & Existence of `v_min`:**
   - `siegel_short_kernel_vector_row_sum`: For `1 ≤ L < M`, `1 ≤ S`, row sums `≤ S`, and
     `S ^ L < (B + 1) ^ (M - L)`, `∃ v ∈ ker_ℤ(W_{L, M}) \ {0}` with `∀ j, |v j| ≤ B`.
   - `exists_l2_shortest_kernel_vector`: Via `Nat.find` on `∑ j, (v j).natAbs ^ 2`, obtaining
     `v_min ∈ ker_ℤ(W_{L, M}) \ {0}` with `∑ (v_min j)^2 ≤ M * B^2`, `∑ |v_min j| ≤ M * B`,
     and `A_int v_min ≠ 0 ∨ B_int ε v_min ≠ 0`.

3. **Section 3 — Universal 2-Way Dichotomy, Distinct-Rational Exclusion & Two-Scale Stabilization:**
   - `universal_two_way_dichotomy`: Clean API without external `r_N` — either every positive
     `3/2`-orbit `(y, ε)` obeys explicit `ℓ_2` and `ℓ_1` lower bounds (Branch 1), OR `ε` agrees
     bit-for-bit on `[0, T)` with a reduced `ℤ_{(2)}`-rational orbit `p / q` with explicit height
     and horizon bounds (Branch 2).
   - `dichotomy_distinct_rational_seed_exclusion` & `dichotomy_distinct_integer_seed_exclusion`:
     Any `ℤ_{(2)}`-rational (resp. integer) orbit `(q₀, p₀)` with `q * p₀ ≠ q₀ * p` satisfies
     `3^L < M * B * (|p₀| + 2 * q₀)` (resp. `3^L < M * B * (y 0 + 2)`).
   - `rational_orbit_stabilization_of_two_scales`: Two scales `(L₁, M₁, B₁, q₁, p₁, T₁)` and
     `(L₂, M₂, B₂, q₂, p₂, T₂)` with `4 * (M₁ * B₁) * (M₂ * B₂) * 2^(max T₁ T₂) ≤ 3^(L₁ + L₂)`
     force `q₁ = q₂ ∧ p₁ = p₂`.

4. **Section 4 — Unconditional Lifts to `ℤ_{(2)}`-Rational Orbits:**
   - `wide_hankel_rational_orbit_not_in_rowspace`: Finite-horizon `a ∉ RowSpace_ℚ(W_{L, M})`
     for all `1 ≤ q`, zero positivity needed.
   - `rational_orbit_gram_det_covolume_exclusion`: Exact Gram-determinant covolume exclusion for
     all finite-horizon `ℤ_{(2)}`-rational orbits (`1 ≤ q`, `L < M`, `2 ≤ M`).
   - `rational_orbit_bounded_core_periodicity`: Fixed-point-aware bounded-core periodicity:
     `Odd q`, `1 ≤ q`, `q + 1 ≤ T`, `∀ t < T, -q ≤ a t ≤ 0` forces `t₁ < t₂ < T`, `t₂ - t₁ ≤ q`
     with bit-for-bit periodicity on `[t₂, T)`.
   - `rational_orbit_periodic_run_height_lower_bound`: Unconditional lift of periodic-run exclusion
     to all `ℤ_{(2)}`-rational orbits (`Odd q`, `1 ≤ q`).
-/

namespace ShortestVectorDichotomyAndRationalExclusionTheorems

open scoped Matrix

/-! ## Section 0: Shared Core Definitions & Reused Standalone Machinery -/

/-- Coefficient relation for `P_v(X) = (2X - 3) * P_u(X)`. -/
def IsTwoSSubThreeProduct {M : ℕ} (hM : 2 ≤ M) (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ) : Prop :=
  v ⟨0, by omega⟩ = -3 * u ⟨0, by omega⟩ ∧
  (∀ i : ℕ, (hi : i + 1 < M - 1) →
    v ⟨i + 1, by omega⟩ = 2 * u ⟨i, by omega⟩ - 3 * u ⟨i + 1, hi⟩) ∧
  v ⟨M - 1, by omega⟩ = 2 * u ⟨M - 2, by omega⟩

/-- Cleared-denominator integer evaluation `2^(M - 1) * P_v(3/2) = ∑ v_j * 2^(M - 1 - j) * 3^j`. -/
def intEvalThreeHalves {M : ℕ} (v : Fin M → ℤ) : ℤ :=
  ∑ j : Fin M, v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1

/-- Recursive integer numerator `Y_t = ∑_{k=0}^{t-1} ε_k * 2^k * 3^(t - 1 - k)`. -/
def Yseq (ε : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | t + 1 => 3 * Yseq ε t + (2 : ℤ) ^ t * (ε t : ℤ)

/-- Integer polynomial evaluation `A(v) := 2^(M - 1) * P_v(3/2)`. -/
def A_int {M : ℕ} (v : Fin M → ℤ) : ℤ := intEvalThreeHalves v

/-- Integer inhomogeneous sum `B(v) := ∑_{j=0}^{M-1} 2^(M - 1 - j) * Y_j * v_j`. -/
def B_int {M : ℕ} (ε : ℕ → ℕ) (v : Fin M → ℤ) : ℤ :=
  ∑ j : Fin M, (2 : ℤ) ^ (M - 1 - j.1) * Yseq ε j.1 * v j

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

private lemma geom_sum_two_thirds (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 / 3 : ℝ) ^ i = 3 * (1 - (2 / 3 : ℝ) ^ m) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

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

private lemma rational_orbit_upper_bound (a : ℕ → ℤ) (ε : ℕ → ℕ) (q N : ℕ)
    (hrec : ∀ t < N, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (heps : ∀ t < N, ε t ≤ 1) :
    ∀ t ≤ N, |(a t : ℝ)| + (q : ℝ) ≤ (3 / 2 : ℝ) ^ t * (|(a 0 : ℝ)| + (q : ℝ)) := by
  intro t ht
  induction t with
  | zero => simp
  | succ k ih =>
    have hk : k < N := by omega
    have ih' := ih (Nat.le_of_lt hk)
    have hstep : |(a (k + 1) : ℝ)| + (q : ℝ) ≤ (3 / 2 : ℝ) * (|(a k : ℝ)| + (q : ℝ)) := by
      have hr : (2 : ℝ) * (a (k + 1) : ℝ) = 3 * (a k : ℝ) + (q : ℝ) * (ε k : ℝ) := by
        exact_mod_cast hrec k hk
      have he : (ε k : ℝ) ≤ 1 := by exact_mod_cast heps k hk
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have he_nn : (0 : ℝ) ≤ (ε k : ℝ) := Nat.cast_nonneg _
      have habs : (2 : ℝ) * |(a (k + 1) : ℝ)| ≤ 3 * |(a k : ℝ)| + (q : ℝ) := by
        have h1 : |(2 : ℝ) * (a (k + 1) : ℝ)| = (2 : ℝ) * |(a (k + 1) : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
        have h2 : |3 * (a k : ℝ) + (q : ℝ) * (ε k : ℝ)| ≤
            |3 * (a k : ℝ)| + |(q : ℝ) * (ε k : ℝ)| := abs_add_le _ _
        have h3 : |3 * (a k : ℝ)| = 3 * |(a k : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
        have h4 : |(q : ℝ) * (ε k : ℝ)| = (q : ℝ) * (ε k : ℝ) := by
          rw [abs_mul, abs_of_nonneg hq_nn, abs_of_nonneg he_nn]
        have h5 : (q : ℝ) * (ε k : ℝ) ≤ (q : ℝ) := by nlinarith
        rw [← h1, hr]
        linarith
      linarith
    calc |(a (k + 1) : ℝ)| + (q : ℝ)
        ≤ (3 / 2 : ℝ) * (|(a k : ℝ)| + (q : ℝ)) := hstep
      _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * (|(a 0 : ℝ)| + (q : ℝ))) := by gcongr
      _ = (3 / 2 : ℝ) ^ (k + 1) * (|(a 0 : ℝ)| + (q : ℝ)) := by rw [pow_succ]; ring

private lemma rational_orbit_l2_sq_upper_bound (a : ℕ → ℤ) (ε : ℕ → ℕ) (q M : ℕ)
    (hq : 1 ≤ q) (hM : 1 ≤ M)
    (hrec : ∀ t < M - 1, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (heps : ∀ t < M - 1, ε t ≤ 1) :
    5 * (∑ j : Fin M, (a j.1 : ℝ) ^ 2) <
      9 * (|(a 0 : ℝ)| + (q : ℝ)) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  clear hM
  simp only [Nat.add_sub_cancel] at hrec heps ⊢
  have hgeom : ∀ n : ℕ, ∑ j : Fin (n + 1), (9 / 4 : ℝ) ^ j.1 = (9 / 5 : ℝ) * (9 / 4 : ℝ) ^ n - 4 / 5 := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      ring
  have hsum_le : ∑ j : Fin (K + 1), (a j.1 : ℝ) ^ 2 ≤
      (|(a 0 : ℝ)| + (q : ℝ)) ^ 2 * ∑ j : Fin (K + 1), (9 / 4 : ℝ) ^ j.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have ha_ub : |(a j.1 : ℝ)| ≤ (3 / 2 : ℝ) ^ j.1 * (|(a 0 : ℝ)| + (q : ℝ)) := by
      have h := rational_orbit_upper_bound a ε q K hrec heps j.1 (by omega)
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith
    have hsq : (a j.1 : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) ^ j.1 * (|(a 0 : ℝ)| + (q : ℝ))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha_ub 2
    have hpow : ((3 / 2 : ℝ) ^ j.1 * (|(a 0 : ℝ)| + (q : ℝ))) ^ 2 =
        (|(a 0 : ℝ)| + (q : ℝ)) ^ 2 * (9 / 4 : ℝ) ^ j.1 := by
      rw [mul_pow, ← pow_mul, mul_comm j.1 2, pow_mul]
      norm_num
      ring
    linarith
  have hpow94 : (9 / 4 : ℝ) ^ K = (3 / 2 : ℝ) ^ (2 * K) := by
    rw [pow_mul]
    norm_num
  have hbase_pos : (0 : ℝ) < (|(a 0 : ℝ)| + (q : ℝ)) ^ 2 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hsum_pos : (0 : ℝ) < |(a 0 : ℝ)| + (q : ℝ) := by linarith [abs_nonneg (a 0 : ℝ)]
    exact sq_pos_of_pos hsum_pos
  rw [hgeom K, hpow94] at hsum_le
  nlinarith

private lemma orbit_l2_sq_upper_bound (y ε : ℕ → ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1) :
    5 * (∑ j : Fin M, (y j.1 : ℝ) ^ 2) <
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) := by
  have h := rational_orbit_l2_sq_upper_bound (fun t => (y t : ℤ)) ε 1 M le_rfl hM
    (fun t _ => by simpa using (by exact_mod_cast hrec t : 2 * (y (t + 1) : ℤ) = 3 * (y t : ℤ) + (ε t : ℤ)))
    (fun t _ => heps t)
  simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (y 0))] using h

private lemma kernel_Z_recurrence_and_dvd_int (a : ℕ → ℤ) (ε : ℕ → ℕ) (q M L : ℕ)
    (hrec : ∀ t < L + M - 1, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (v : Fin M → ℤ)
    (hv_ker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0) :
    (∀ k ≤ L, (2 : ℤ) ^ k * (∑ j : Fin M, a (k + j.1) * v j) =
      (3 : ℤ) ^ k * (∑ j : Fin M, a j.1 * v j)) ∧
    (2 : ℤ) ^ L ∣ (∑ j : Fin M, a j.1 * v j) := by
  have hmain : ∀ k ≤ L,
      (2 : ℤ) ^ k * (∑ j : Fin M, a (k + j.1) * v j) =
        (3 : ℤ) ^ k * (∑ j : Fin M, a j.1 * v j) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < L := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hm)
      have hstep : (2 : ℤ) * (∑ j : Fin M, a ((m + 1) + j.1) * v j) =
          3 * (∑ j : Fin M, a (m + j.1) * v j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hker_m := hv_ker m hm
        have hsum_eq : ∑ j : Fin M, (2 : ℤ) * (a ((m + 1) + j.1) * v j) =
            ∑ j : Fin M, (3 * (a (m + j.1) * v j) + (q : ℤ) * ((ε (m + j.1) : ℤ) * v j)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hidx : (m + 1) + j.1 = (m + j.1) + 1 := by omega
          have hlt : m + j.1 < L + M - 1 := by omega
          have hr := hrec (m + j.1) hlt
          rw [hidx]
          linear_combination v j * hr
        have hq_sum : ∑ j : Fin M, (q : ℤ) * ((ε (m + j.1) : ℤ) * v j) = 0 := by
          rw [← Finset.mul_sum, hker_m, mul_zero]
        rw [hsum_eq, Finset.sum_add_distrib, hq_sum, add_zero]
      calc (2 : ℤ) ^ (m + 1) * (∑ j : Fin M, a ((m + 1) + j.1) * v j)
          = (2 : ℤ) ^ m * ((2 : ℤ) * (∑ j : Fin M, a ((m + 1) + j.1) * v j)) := by
            rw [pow_succ]; ring
        _ = (2 : ℤ) ^ m * (3 * (∑ j : Fin M, a (m + j.1) * v j)) := by rw [hstep]
        _ = 3 * ((2 : ℤ) ^ m * (∑ j : Fin M, a (m + j.1) * v j)) := by ring
        _ = 3 * ((3 : ℤ) ^ m * (∑ j : Fin M, a j.1 * v j)) := by rw [ih']
        _ = (3 : ℤ) ^ (m + 1) * (∑ j : Fin M, a j.1 * v j) := by rw [pow_succ]; ring
  refine ⟨hmain, ?_⟩
  have hdvd : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ L * (∑ j : Fin M, a j.1 * v j) :=
    ⟨_, (hmain L le_rfl).symm⟩
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  have hcop : IsCoprime ((2 : ℤ) ^ L) ((3 : ℤ) ^ L) :=
    (h23.pow_left (m := L)).pow_right (n := L)
  exact hcop.dvd_of_dvd_mul_left hdvd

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

/-- Exact `(2X - 3)` factorization in `ℤ` from `intEvalThreeHalves v = 0`, with uniqueness. -/
private lemma exists_unique_two_S_sub_three_factor {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ) (hroot : intEvalThreeHalves v = 0) :
    ∃! u : Fin (M - 1) → ℤ, IsTwoSSubThreeProduct hM v u := by
  let S : ℕ → ℤ := fun k =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 ≤ k),
      v j * (2 : ℤ) ^ (k - j.1) * (3 : ℤ) ^ j.1
  have hS_dvd : ∀ k : ℕ, k < M - 1 → (3 : ℤ) ^ (k + 1) ∣ S k := by
    intro k hk
    have hsplit : intEvalThreeHalves v =
        (2 : ℤ) ^ (M - 1 - k) * S k +
        (3 : ℤ) ^ (k + 1) * (∑ j ∈ Finset.univ.filter (fun j : Fin M => ¬ j.1 ≤ k),
          v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ (j.1 - (k + 1))) := by
      dsimp only [intEvalThreeHalves]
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
    have hmul : (3 : ℤ) ^ (k.1 + 1) * (S k.1 / (3 : ℤ) ^ (k.1 + 1)) = S k.1 :=
      Int.mul_ediv_cancel' (hS_dvd k.1 k.2)
    linarith
  have hprod : IsTwoSSubThreeProduct hM v u := by
    refine ⟨?_, ?_, ?_⟩
    · have hS0 : S 0 = v ⟨0, by omega⟩ := by
        dsimp only [S]
        have hfilt : Finset.univ.filter (fun j : Fin M => j.1 ≤ 0) = {⟨0, by omega⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]
        simp
      have h0 := hu_mul ⟨0, by omega⟩
      simp only [zero_add, pow_one] at h0
      linarith
    · intro i hi
      have hrec_i := hS_rec i (by omega)
      have h1 := hu_mul ⟨i, by omega⟩
      have h2 := hu_mul ⟨i + 1, hi⟩
      have hmul : (3 : ℤ) ^ (i + 1) * v ⟨i + 1, by omega⟩ =
          (3 : ℤ) ^ (i + 1) * (2 * u ⟨i, by omega⟩ - 3 * u ⟨i + 1, hi⟩) := by
        have hpow : (3 : ℤ) ^ (i + 1 + 1) = (3 : ℤ) ^ (i + 1) * 3 := pow_succ 3 (i + 1)
        rw [hpow] at h2
        linarith
      exact mul_left_cancel₀ (pow_ne_zero (i + 1) (by norm_num)) hmul
    · have hSM : S (M - 1) = intEvalThreeHalves v := by
        dsimp only [S, intEvalThreeHalves]
        have hfilt : Finset.univ.filter (fun j : Fin M => j.1 ≤ M - 1) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
        rw [hfilt]
      have hrec_last := hS_rec (M - 2) (by omega)
      have hsub : M - 2 + 1 = M - 1 := by omega
      have hfin : (⟨M - 2 + 1, by omega⟩ : Fin M) = ⟨M - 1, by omega⟩ := Fin.ext hsub
      rw [hfin] at hrec_last
      rw [hsub, hSM, hroot] at hrec_last
      have hlast := hu_mul ⟨M - 2, by omega⟩
      rw [hsub] at hlast
      have hmul : (3 : ℤ) ^ (M - 1) * v ⟨M - 1, by omega⟩ =
          (3 : ℤ) ^ (M - 1) * (2 * u ⟨M - 2, by omega⟩) := by linarith
      exact mul_left_cancel₀ (pow_ne_zero (M - 1) (by norm_num)) hmul
  refine ⟨u, hprod, ?_⟩
  intro u' hu'
  funext k
  have haux : ∀ m : ℕ, (hm : m < M - 1) → u' ⟨m, hm⟩ = u ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h1 := hu'.1
      have h2 := hprod.1
      omega
    | succ r ih =>
      intro hr
      have hih := ih (by omega)
      have h1 := hu'.2.1 r hr
      have h2 := hprod.2.1 r hr
      omega
  exact haux k.1 k.2

/-- Summation by parts for `v = (2S - 3I) u`:
`∑ j : Fin M, f j * v j = ∑ i : Fin (M - 1), (2 * f (i + 1) - 3 * f i) * u i`. -/
private lemma sum_by_parts_two_S_sub_three {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ)
    (hprod : IsTwoSSubThreeProduct hM v u) (f : ℕ → ℤ) :
    ∑ j : Fin M, f j.1 * v j =
      ∑ i : Fin (M - 1), (2 * f (i.1 + 1) - 3 * f i.1) * u i := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 2 := ⟨M - 2, by omega⟩
  rcases hprod with ⟨h0, hmid, hlast⟩
  have hsum_v : ∑ j : Fin (K + 2), f j.1 * v j =
      f 0 * (-3 * u ⟨0, by omega⟩) +
      (∑ i : Fin K, f (i.1 + 1) * (2 * u ⟨i.1, by omega⟩ - 3 * u ⟨i.1 + 1, by omega⟩)) +
      f (K + 1) * (2 * u ⟨K, by omega⟩) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_succ, Fin.val_last]
    have h0' : v (Fin.castSucc 0) = -3 * u ⟨0, by omega⟩ := h0
    have hlast' : v (Fin.last (K + 1)) = 2 * u ⟨K, by omega⟩ := hlast
    rw [h0', hlast']
    congr 2
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hmi := hmid i.1 (by omega)
    have hfin : (Fin.castSucc i.succ : Fin (K + 2)) = ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
    rw [hfin, hmi]
  have hsum_u : ∑ i : Fin (K + 1), (2 * f (i.1 + 1) - 3 * f i.1) * u i =
      (∑ i : Fin (K + 1), 2 * f (i.1 + 1) * u i) -
      (∑ i : Fin (K + 1), 3 * f i.1 * u i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hsplit1 : ∑ i : Fin (K + 1), 2 * f (i.1 + 1) * u i =
      (∑ i : Fin K, 2 * f (i.1 + 1) * u ⟨i.1, by omega⟩) + 2 * f (K + 1) * u ⟨K, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rfl
  have hsplit2 : ∑ i : Fin (K + 1), 3 * f i.1 * u i =
      3 * f 0 * u ⟨0, by omega⟩ + ∑ i : Fin K, 3 * f (i.1 + 1) * u ⟨i.1 + 1, by omega⟩ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    rfl
  have hmid_split : ∑ i : Fin K, f (i.1 + 1) * (2 * u ⟨i.1, by omega⟩ - 3 * u ⟨i.1 + 1, by omega⟩) =
      (∑ i : Fin K, 2 * f (i.1 + 1) * u ⟨i.1, by omega⟩) -
      (∑ i : Fin K, 3 * f (i.1 + 1) * u ⟨i.1 + 1, by omega⟩) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hsubK : K + 2 - 1 = K + 1 := by omega
  change ∑ j : Fin (K + 2), f j.1 * v j =
      ∑ i : Fin (K + 1), (2 * f (i.1 + 1) - 3 * f i.1) * u i
  rw [hsum_v, hmid_split, hsum_u, hsplit1, hsplit2]
  ring

/-! ## Section 1: Sharp Strict `D`-Contraction & Unconditional Case-2 Kill -/

/-- **Theorem 1.1 — Exact `ℓ_2^2` Identity for `v = (2S - 3I) u` (`two_S_sub_three_l2_sq_identity`):**
For all `M ≥ 2` and `v = (2S - 3I) u`:
`(∑ j, (v j)^2) - (∑ i, (u i)^2) = 6 * u_0^2 + 6 * u_{M-2}^2 + 6 * ∑_{i=0}^{M-3} (u_i - u_{i+1})^2`. -/
theorem two_S_sub_three_l2_sq_identity {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ)
    (hprod : IsTwoSSubThreeProduct hM v u) :
    (∑ j : Fin M, (v j) ^ 2) - (∑ i : Fin (M - 1), (u i) ^ 2) =
      6 * (u ⟨0, by omega⟩) ^ 2 + 6 * (u ⟨M - 2, by omega⟩) ^ 2 +
      6 * ∑ i : Fin (M - 2), (u ⟨i.1, by omega⟩ - u ⟨i.1 + 1, by omega⟩) ^ 2 := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 2 := ⟨M - 2, by omega⟩
  rcases hprod with ⟨h0, hmid, hlast⟩
  have hsum_v : ∑ j : Fin (K + 2), (v j) ^ 2 =
      9 * (u ⟨0, by omega⟩) ^ 2 +
      (∑ i : Fin K, (2 * u ⟨i.1, by omega⟩ - 3 * u ⟨i.1 + 1, by omega⟩) ^ 2) +
      4 * (u ⟨K, by omega⟩) ^ 2 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have h0' : v (Fin.castSucc 0) = -3 * u ⟨0, by omega⟩ := h0
    have hlast' : v (Fin.last (K + 1)) = 2 * u ⟨K, by omega⟩ := hlast
    rw [h0', hlast']
    have hmid_sum : ∑ i : Fin K, (v (Fin.castSucc i.succ)) ^ 2 =
        ∑ i : Fin K, (2 * u ⟨i.1, by omega⟩ - 3 * u ⟨i.1 + 1, by omega⟩) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hmi := hmid i.1 (by omega)
      have hfin : (Fin.castSucc i.succ : Fin (K + 2)) = ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
      rw [hfin, hmi]
    rw [hmid_sum]
    ring
  have hmid_exp : ∑ i : Fin K, (2 * u ⟨i.1, by omega⟩ - 3 * u ⟨i.1 + 1, by omega⟩) ^ 2 =
      4 * (∑ i : Fin K, (u ⟨i.1, by omega⟩) ^ 2) +
      9 * (∑ i : Fin K, (u ⟨i.1 + 1, by omega⟩) ^ 2) -
      12 * (∑ i : Fin K, u ⟨i.1, by omega⟩ * u ⟨i.1 + 1, by omega⟩) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hdiff_exp : ∑ i : Fin K, (u ⟨i.1, by omega⟩ - u ⟨i.1 + 1, by omega⟩) ^ 2 =
      (∑ i : Fin K, (u ⟨i.1, by omega⟩) ^ 2) +
      (∑ i : Fin K, (u ⟨i.1 + 1, by omega⟩) ^ 2) -
      2 * (∑ i : Fin K, u ⟨i.1, by omega⟩ * u ⟨i.1 + 1, by omega⟩) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hu_castSucc : ∑ i : Fin (K + 1), (u i) ^ 2 =
      (∑ i : Fin K, (u ⟨i.1, by omega⟩) ^ 2) + (u ⟨K, by omega⟩) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    rfl
  have hu_succ : ∑ i : Fin (K + 1), (u i) ^ 2 =
      (u ⟨0, by omega⟩) ^ 2 + (∑ i : Fin K, (u ⟨i.1 + 1, by omega⟩) ^ 2) := by
    rw [Fin.sum_univ_succ]
    rfl
  change (∑ j : Fin (K + 2), (v j) ^ 2) - (∑ i : Fin (K + 1), (u i) ^ 2) =
      6 * (u ⟨0, by omega⟩) ^ 2 + 6 * (u ⟨K, by omega⟩) ^ 2 +
      6 * ∑ i : Fin K, (u ⟨i.1, by omega⟩ - u ⟨i.1 + 1, by omega⟩) ^ 2
  rw [hsum_v, hmid_exp, hdiff_exp]
  linarith [hu_castSucc, hu_succ]

/-- **Theorem 1.2 — Sharp Strict `ℓ_2` Contraction (`two_S_sub_three_strict_l2_contraction`):**
For all `M ≥ 2`, `v = (2S - 3I) u`, and `u ≠ 0`:
`(∑ i, (u i)^2) + 12 ≤ ∑ j, (v j)^2`. -/
theorem two_S_sub_three_strict_l2_contraction {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ)
    (hprod : IsTwoSSubThreeProduct hM v u) (hu : u ≠ 0) :
    (∑ i : Fin (M - 1), (u i) ^ 2) + 12 ≤ ∑ j : Fin M, (v j) ^ 2 := by
  have hid := two_S_sub_three_l2_sq_identity hM v u hprod
  suffices hge2 : (2 : ℤ) ≤ (u ⟨0, by omega⟩) ^ 2 + (u ⟨M - 2, by omega⟩) ^ 2 +
      ∑ i : Fin (M - 2), (u ⟨i.1, by omega⟩ - u ⟨i.1 + 1, by omega⟩) ^ 2 by
    linarith
  have hsq_ge1 : ∀ x : ℤ, x ≠ 0 → (1 : ℤ) ≤ x ^ 2 := fun x hx => by nlinarith [Int.one_le_abs hx, sq_abs x]
  let g : Fin (M - 2) → ℤ := fun i => (u ⟨i.1, by omega⟩ - u ⟨i.1 + 1, by omega⟩) ^ 2
  have hsum_nn : 0 ≤ ∑ i : Fin (M - 2), g i :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hex_diff : ∀ a b : ℕ, (ha : a < M - 1) → (hb : b < M - 1) → a ≤ b →
      u ⟨a, ha⟩ ≠ u ⟨b, hb⟩ →
      ∃ i : Fin (M - 2), a ≤ i.1 ∧ i.1 < b ∧ u ⟨i.1, by omega⟩ ≠ u ⟨i.1 + 1, by omega⟩ := by
    intro a b ha hb hab hne
    by_contra hall
    push Not at hall
    have hconst : ∀ k : ℕ, (hk : a + k ≤ b) → u ⟨a + k, by omega⟩ = u ⟨a, ha⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        have hstep := hall ⟨a + r, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hih := ih (by omega)
        have hfin : (⟨a + r + 1, by omega⟩ : Fin (M - 1)) = ⟨a + (r + 1), by omega⟩ := Fin.ext rfl
        rw [← hfin, ← hstep, hih]
    have hb_eq := hconst (b - a) (by omega)
    have hba : a + (b - a) = b := by omega
    have hfin : (⟨a + (b - a), by omega⟩ : Fin (M - 1)) = ⟨b, hb⟩ := Fin.ext hba
    rw [hfin] at hb_eq
    exact hne hb_eq.symm
  by_cases h0 : u ⟨0, by omega⟩ = 0
  · by_cases hlast : u ⟨M - 2, by omega⟩ = 0
    · obtain ⟨k, hk⟩ : ∃ k : Fin (M - 1), u k ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      obtain ⟨i1, _, hi1_lt, hi1_ne⟩ := hex_diff 0 k.1 (by omega) k.2 (Nat.zero_le _) (by
        rw [h0]; exact Ne.symm hk)
      obtain ⟨i2, hi2_ge, _, hi2_ne⟩ := hex_diff k.1 (M - 2) k.2 (by omega) (by omega) (by
        rw [hlast]; exact hk)
      have hi12 : i1 ≠ i2 := fun heq => by rw [heq] at hi1_lt; omega
      have hterm1 : (1 : ℤ) ≤ g i1 := hsq_ge1 _ (sub_ne_zero.mpr hi1_ne)
      have hterm2 : (1 : ℤ) ≤ g i2 := hsq_ge1 _ (sub_ne_zero.mpr hi2_ne)
      have hsub : ({i1, i2} : Finset (Fin (M - 2))) ⊆ Finset.univ := Finset.subset_univ _
      have hle : ∑ i ∈ ({i1, i2} : Finset (Fin (M - 2))), g i ≤ ∑ i : Fin (M - 2), g i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      rw [Finset.sum_pair hi12] at hle
      change (2 : ℤ) ≤ (u ⟨0, by omega⟩) ^ 2 + (u ⟨M - 2, by omega⟩) ^ 2 + ∑ i : Fin (M - 2), g i
      linarith [sq_nonneg (u ⟨0, by omega⟩), sq_nonneg (u ⟨M - 2, by omega⟩)]
    · obtain ⟨i1, _, _, hi1_ne⟩ := hex_diff 0 (M - 2) (by omega) (by omega) (Nat.zero_le _) (by
        rw [h0]; exact Ne.symm hlast)
      have hterm1 : (1 : ℤ) ≤ g i1 := hsq_ge1 _ (sub_ne_zero.mpr hi1_ne)
      have hle : g i1 ≤ ∑ i : Fin (M - 2), g i :=
        Finset.single_le_sum (fun i _ => sq_nonneg (u ⟨i.1, by omega⟩ - u ⟨i.1 + 1, by omega⟩)) (Finset.mem_univ i1)
      have hlast_ge1 := hsq_ge1 _ hlast
      change (2 : ℤ) ≤ (u ⟨0, by omega⟩) ^ 2 + (u ⟨M - 2, by omega⟩) ^ 2 + ∑ i : Fin (M - 2), g i
      linarith [sq_nonneg (u ⟨0, by omega⟩)]
  · by_cases hlast : u ⟨M - 2, by omega⟩ = 0
    · obtain ⟨i1, _, _, hi1_ne⟩ := hex_diff 0 (M - 2) (by omega) (by omega) (Nat.zero_le _) (by
        rw [hlast]; exact h0)
      have hterm1 : (1 : ℤ) ≤ g i1 := hsq_ge1 _ (sub_ne_zero.mpr hi1_ne)
      have hle : g i1 ≤ ∑ i : Fin (M - 2), g i :=
        Finset.single_le_sum (fun i _ => sq_nonneg (u ⟨i.1, by omega⟩ - u ⟨i.1 + 1, by omega⟩)) (Finset.mem_univ i1)
      have h0_ge1 := hsq_ge1 _ h0
      change (2 : ℤ) ≤ (u ⟨0, by omega⟩) ^ 2 + (u ⟨M - 2, by omega⟩) ^ 2 + ∑ i : Fin (M - 2), g i
      linarith [sq_nonneg (u ⟨M - 2, by omega⟩)]
    · have h0_ge1 := hsq_ge1 _ h0
      have hlast_ge1 := hsq_ge1 _ hlast
      change (2 : ℤ) ≤ (u ⟨0, by omega⟩) ^ 2 + (u ⟨M - 2, by omega⟩) ^ 2 + ∑ i : Fin (M - 2), g i
      linarith

/-- **Theorem 1.3 — Sharp Strict `ℓ_1` Contraction (`two_S_sub_three_strict_l1_contraction`):**
For all `M ≥ 2`, `v = (2S - 3I) u`, and `u ≠ 0`:
`(∑ i, |u i|) + 4 ≤ ∑ j, |v j|`. -/
theorem two_S_sub_three_strict_l1_contraction {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ)
    (hprod : IsTwoSSubThreeProduct hM v u) (hu : u ≠ 0) :
    (∑ i : Fin (M - 1), |u i|) + 4 ≤ ∑ j : Fin M, |v j| := by
  -- Find the largest index k < M - 1 with u k ≠ 0
  have hex : ∃ k : ℕ, ∃ hk : k < M - 1, u ⟨k, hk⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (funext (fun i => hall i.1 i.2))
  let S_nz : Finset ℕ := (Finset.range (M - 1)).filter (fun k => ∃ hk : k < M - 1, u ⟨k, hk⟩ ≠ 0)
  have hS_ne : S_nz.Nonempty := by
    obtain ⟨k, hk, hne⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, hne⟩⟩
  set k : ℕ := S_nz.max' hS_ne
  have hk_mem : k ∈ S_nz := Finset.max'_mem S_nz hS_ne
  have hk_lt : k < M - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have huk_ne : u ⟨k, hk_lt⟩ ≠ 0 := (Finset.mem_filter.mp hk_mem).2.2
  have hu_gt_zero : ∀ i : Fin (M - 1), k < i.1 → u i = 0 := by
    intro i hi
    by_contra hne
    have hmem : i.1 ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, i.2, hne⟩
    have hle := Finset.le_max' S_nz i.1 hmem
    omega
  rcases hprod with ⟨h0, hmid, hlast⟩
  -- Auxiliary telescopic lower bound on prefix [0, m]:
  -- (∑_{i=0}^m |u i|) + 2 * |u m| ≤ ∑_{j=0}^m |v j|
  let fu : ℕ → ℤ := fun i => if hi : i < M - 1 then |u ⟨i, hi⟩| else 0
  let fv : ℕ → ℤ := fun j => if hj : j < M then |v ⟨j, hj⟩| else 0
  have hpref : ∀ m : ℕ, (hm : m < M - 1) →
      (∑ i ∈ Finset.range (m + 1), fu i) + 2 * |u ⟨m, hm⟩| ≤
      ∑ j ∈ Finset.range (m + 1), fv j := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [zero_add, Finset.sum_range_one, Finset.sum_range_one]
      simp only [fu, fv, hm, ↓reduceDIte, show 0 < M by omega]
      rw [h0, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)]
      linarith
    | succ r ih =>
      intro hr
      have hih := ih (by omega)
      rw [Finset.sum_range_succ fu, Finset.sum_range_succ fv]
      have hfu : fu (r + 1) = |u ⟨r + 1, hr⟩| := by simp [fu, hr]
      have hfv : fv (r + 1) = |v ⟨r + 1, by omega⟩| := by simp [fv, show r + 1 < M by omega]
      rw [hfu, hfv]
      have hstep : 3 * |u ⟨r + 1, hr⟩| - 2 * |u ⟨r, by omega⟩| ≤ |v ⟨r + 1, by omega⟩| := by
        rw [hmid r hr]
        have htri := abs_sub_abs_le_abs_sub (3 * u ⟨r + 1, hr⟩) (2 * u ⟨r, by omega⟩)
        rw [abs_sub_comm, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3),
          abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at htri
        linarith
      linarith
  have hvk1 : |v ⟨k + 1, by omega⟩| = 2 * |u ⟨k, hk_lt⟩| := by
    by_cases hkeq : k + 1 = M - 1
    · have hfin1 : (⟨k + 1, by omega⟩ : Fin M) = ⟨M - 1, by omega⟩ := Fin.ext hkeq
      have hfin2 : (⟨k, hk_lt⟩ : Fin (M - 1)) = ⟨M - 2, by omega⟩ := Fin.ext (show k = M - 2 by omega)
      rw [hfin1, hlast, hfin2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    · have hk1_lt : k + 1 < M - 1 := by omega
      have hgt : k < (⟨k + 1, hk1_lt⟩ : Fin (M - 1)).1 := by dsimp; omega
      rw [hmid k hk1_lt, hu_gt_zero ⟨k + 1, hk1_lt⟩ hgt, mul_zero, sub_zero,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  have hsum_u_eq : ∑ i : Fin (M - 1), |u i| = ∑ i ∈ Finset.range (k + 1), fu i := by
    have h1 : ∑ i : Fin (M - 1), |u i| = ∑ i : Fin (M - 1), fu i.1 :=
      Finset.sum_congr rfl (fun i _ => by simp [fu, i.2])
    rw [h1, Fin.sum_univ_eq_sum_range]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun i hi hnot => ?_)
    rw [Finset.mem_range] at hi hnot
    simp only [fu, hi, ↓reduceDIte]
    have hgt : k < (⟨i, hi⟩ : Fin (M - 1)).1 := by dsimp; omega
    rw [hu_gt_zero ⟨i, hi⟩ hgt, abs_zero]
  have hsum_v_ge : (∑ j ∈ Finset.range (k + 2), fv j) ≤ ∑ j : Fin M, |v j| := by
    have h1 : ∑ j : Fin M, |v j| = ∑ j : Fin M, fv j.1 :=
      Finset.sum_congr rfl (fun j _ => by simp [fv, j.2])
    rw [h1, Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ => ?_)
    dsimp only [fv]; split_ifs <;> simp
  have hpref_k := hpref k hk_lt
  have hstep_k2 : ∑ j ∈ Finset.range (k + 2), fv j =
      (∑ j ∈ Finset.range (k + 1), fv j) + |v ⟨k + 1, by omega⟩| := by
    rw [Finset.sum_range_succ]
    simp [fv, show k + 1 < M by omega]
  have huk_ge1 : (1 : ℤ) ≤ |u ⟨k, hk_lt⟩| := Int.one_le_abs huk_ne
  linarith

/-- **Theorem 1.4 — Sharp Strict `ℓ_∞` Contraction (`two_S_sub_three_strict_linf_contraction`):**
For all `M ≥ 2`, `v = (2S - 3I) u`, `u ≠ 0`, `∀ i, |u i| ≤ B`, and `∃ i, |u i| = B`:
`∃ j, B + 2 ≤ |v j|`. -/
theorem two_S_sub_three_strict_linf_contraction {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ) (B : ℤ)
    (hprod : IsTwoSSubThreeProduct hM v u) (hu : u ≠ 0)
    (hB_ub : ∀ i : Fin (M - 1), |u i| ≤ B) (hB_hit : ∃ i : Fin (M - 1), |u i| = B) :
    ∃ j : Fin M, B + 2 ≤ |v j| := by
  have hB_ge1 : 1 ≤ B := by
    obtain ⟨i0, hi0⟩ : ∃ i : Fin (M - 1), u i ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    linarith [Int.one_le_abs hi0, hB_ub i0]
  by_contra hno
  push Not at hno
  rcases hprod with ⟨h0, hmid, _⟩
  have hlt_all : ∀ k : ℕ, (hk : k < M - 1) → |u ⟨k, hk⟩| ≤ B - 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hv0 := hno ⟨0, by omega⟩
      rw [h0, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)] at hv0
      omega
    | succ r ih =>
      intro hr
      have hih := ih (by omega)
      have hvr := hno ⟨r + 1, by omega⟩
      rw [hmid r hr] at hvr
      have htri := abs_sub_abs_le_abs_sub (3 * u ⟨r + 1, hr⟩) (2 * u ⟨r, by omega⟩)
      rw [abs_sub_comm, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3),
        abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at htri
      omega
  obtain ⟨i, hi⟩ := hB_hit
  have hle := hlt_all i.1 i.2
  linarith

/-- **Theorem 1.5 — Pure-`ℤ` Identity for `B_int` on `v = (2S - 3I) u` (`B_int_two_S_sub_three_eq`):**
For all `M ≥ 2` and `v = (2S - 3I) u`:
`B_int ε v = (2 : ℤ) ^ (M - 1) * ∑ i : Fin (M - 1), (ε i.1 : ℤ) * u i`. -/
theorem B_int_two_S_sub_three_eq (ε : ℕ → ℕ) {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ)
    (hprod : IsTwoSSubThreeProduct hM v u) :
    B_int ε v = (2 : ℤ) ^ (M - 1) * ∑ i : Fin (M - 1), (ε i.1 : ℤ) * u i := by
  let f : ℕ → ℤ := fun j => (2 : ℤ) ^ (M - 1 - j) * Yseq ε j
  have hB : B_int ε v = ∑ j : Fin M, f j.1 * v j := rfl
  rw [hB, sum_by_parts_two_S_sub_three hM v u hprod f, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only [f]
  have hpow : (2 : ℤ) * (2 : ℤ) ^ (M - 1 - (i.1 + 1)) = (2 : ℤ) ^ (M - 1 - i.1) := by
    rw [← pow_succ', show M - 1 - (i.1 + 1) + 1 = M - 1 - i.1 by omega]
  have hpow2 : (2 : ℤ) ^ (M - 1 - i.1) * (2 : ℤ) ^ i.1 = (2 : ℤ) ^ (M - 1) := by
    rw [← pow_add, show M - 1 - i.1 + i.1 = M - 1 by omega]
  simp only [Yseq]
  calc (2 * ((2 : ℤ) ^ (M - 1 - (i.1 + 1)) * (3 * Yseq ε i.1 + (2 : ℤ) ^ i.1 * (ε i.1 : ℤ))) -
        3 * ((2 : ℤ) ^ (M - 1 - i.1) * Yseq ε i.1)) * u i
      = ((2 * (2 : ℤ) ^ (M - 1 - (i.1 + 1))) * (3 * Yseq ε i.1 + (2 : ℤ) ^ i.1 * (ε i.1 : ℤ)) -
        3 * (2 : ℤ) ^ (M - 1 - i.1) * Yseq ε i.1) * u i := by ring
    _ = ((2 : ℤ) ^ (M - 1 - i.1) * (2 : ℤ) ^ i.1) * ((ε i.1 : ℤ) * u i) := by rw [hpow]; ring
    _ = (2 : ℤ) ^ (M - 1) * ((ε i.1 : ℤ) * u i) := by rw [hpow2]

/-- Helper: if `v ∈ ker_ℤ(W_{L, M}) \ {0}` has `A_int v = 0` and `B_int ε v = 0`, then its unique
`(2S - 3I)` preimage `u` satisfies `u ≠ 0` and its zero-padded lift `u_pad` lies in
`ker_ℤ(W_{L, M}) \ {0}`. -/
private lemma kernel_preimage_of_A_B_zero (ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (v : Fin M → ℤ) (hv_ne : v ≠ 0)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0)
    (hA : A_int v = 0) (hB : B_int ε v = 0) :
    ∃ u : Fin (M - 1) → ℤ,
      IsTwoSSubThreeProduct hM v u ∧
      u ≠ 0 ∧
      ∀ m ≤ L, ∑ i : Fin (M - 1), (ε (m + i.1) : ℤ) * u i = 0 := by
  obtain ⟨u, hprod, _⟩ := exists_unique_two_S_sub_three_factor hM v hA
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hv_ne
    funext j
    rcases hprod with ⟨h0v, hmidv, hlastv⟩
    by_cases hj0 : j.1 = 0
    · have hfin : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hfin, h0v, h0]; simp
    · by_cases hjlast : j.1 = M - 1
      · have hfin : j = ⟨M - 1, by omega⟩ := Fin.ext hjlast
        rw [hfin, hlastv, h0]; simp
      · have hj_eq : j.1 = (j.1 - 1) + 1 := by omega
        have hfin : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext hj_eq
        rw [hfin, hmidv (j.1 - 1) (by omega), h0]; simp
  have hS0 : ∑ i : Fin (M - 1), (ε i.1 : ℤ) * u i = 0 := by
    have hBeq := B_int_two_S_sub_three_eq ε hM v u hprod
    rw [hB] at hBeq
    exact (mul_eq_zero.mp hBeq.symm).resolve_left (pow_ne_zero (M - 1) (by norm_num))
  have hker_u : ∀ m ≤ L, ∑ i : Fin (M - 1), (ε (m + i.1) : ℤ) * u i = 0 := by
    intro m hm
    induction m with
    | zero => simpa using hS0
    | succ r ih =>
      have hr : r < L := Nat.lt_of_succ_le hm
      have hih := ih (Nat.le_of_lt hr)
      have hparts := sum_by_parts_two_S_sub_three hM v u hprod (fun j => (ε (r + j) : ℤ))
      rw [hker r hr] at hparts
      have hsplit : ∑ i : Fin (M - 1), (2 * (ε (r + (i.1 + 1)) : ℤ) - 3 * (ε (r + i.1) : ℤ)) * u i =
          2 * (∑ i : Fin (M - 1), (ε ((r + 1) + i.1) : ℤ) * u i) -
          3 * (∑ i : Fin (M - 1), (ε (r + i.1) : ℤ) * u i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hidx : r + (i.1 + 1) = (r + 1) + i.1 := by omega
        rw [hidx]; ring
      rw [hsplit, hih, mul_zero, sub_zero] at hparts
      linarith
  exact ⟨u, hprod, hu_ne, hker_u⟩

/-- Zero-padding `u : Fin (M - 1) → ℤ` to `Fin M → ℤ`. -/
private def padZero {M : ℕ} (u : Fin (M - 1) → ℤ) : Fin M → ℤ :=
  fun j => if h : j.1 < M - 1 then u ⟨j.1, h⟩ else 0

private lemma padZero_ne_zero {M : ℕ} (hM : 2 ≤ M) {u : Fin (M - 1) → ℤ} (hu : u ≠ 0) :
    padZero (M := M) u ≠ 0 := by
  intro h0
  apply hu
  funext i
  have hi := congr_fun h0 ⟨i.1, by omega⟩
  simpa [padZero, i.2] using hi

private lemma padZero_sum_eq {M : ℕ} (hM : 2 ≤ M) (u : Fin (M - 1) → ℤ) (g : ℕ → ℤ → ℤ)
    (hg0 : ∀ j, g j 0 = 0) :
    ∑ j : Fin M, g j.1 (padZero (M := M) u j) = ∑ i : Fin (M - 1), g i.1 (u i) := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]
  have hlast : padZero (M := K + 1) u (Fin.last K) = 0 := by
    simp [padZero]
  rw [hlast, hg0, add_zero]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [padZero, i.2]

/-- **Theorem 1.6a — Unconditional Case-2 Kill (`ℓ_2`) (`shortest_kernel_vector_avoids_Dker_l2`):**
For ALL `L ≥ 0, M ≥ 2`, any `ℓ_2`-minimal nonzero `v_min ∈ ker_ℤ(W_{L, M})` satisfies
`A_int v_min ≠ 0 ∨ B_int ε v_min ≠ 0`. -/
theorem shortest_kernel_vector_avoids_Dker_l2 (ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (v_min : Fin M → ℤ) (hv_ne : v_min ≠ 0)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v_min j = 0)
    (hmin : ∀ w : Fin M → ℤ, w ≠ 0 →
      (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * w j = 0) →
      ∑ j : Fin M, (v_min j) ^ 2 ≤ ∑ j : Fin M, (w j) ^ 2) :
    A_int v_min ≠ 0 ∨ B_int ε v_min ≠ 0 := by
  by_contra hAB
  push Not at hAB
  obtain ⟨u, hprod, hu_ne, hker_u⟩ := kernel_preimage_of_A_B_zero ε L M hM v_min hv_ne hker hAB.1 hAB.2
  let w : Fin M → ℤ := padZero (M := M) u
  have hw_ne : w ≠ 0 := padZero_ne_zero hM hu_ne
  have hw_ker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * w j = 0 := by
    intro m hm
    have heq := padZero_sum_eq hM u (fun j x => (ε (m + j) : ℤ) * x) (fun _ => mul_zero _)
    exact heq.trans (hker_u m (Nat.le_of_lt hm))
  have hw_norm : ∑ j : Fin M, (w j) ^ 2 = ∑ i : Fin (M - 1), (u i) ^ 2 :=
    padZero_sum_eq hM u (fun _ x => x ^ 2) (fun _ => by norm_num)
  have hle := hmin w hw_ne hw_ker
  have hstrict := two_S_sub_three_strict_l2_contraction hM v_min u hprod hu_ne
  linarith

/-- **Theorem 1.6b — Unconditional Case-2 Kill (`ℓ_1`) (`shortest_kernel_vector_avoids_Dker_l1`):**
For ALL `L ≥ 0, M ≥ 2`, any `ℓ_1`-minimal nonzero `v_min ∈ ker_ℤ(W_{L, M})` satisfies
`A_int v_min ≠ 0 ∨ B_int ε v_min ≠ 0`. -/
theorem shortest_kernel_vector_avoids_Dker_l1 (ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (v_min : Fin M → ℤ) (hv_ne : v_min ≠ 0)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v_min j = 0)
    (hmin : ∀ w : Fin M → ℤ, w ≠ 0 →
      (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * w j = 0) →
      ∑ j : Fin M, |v_min j| ≤ ∑ j : Fin M, |w j|) :
    A_int v_min ≠ 0 ∨ B_int ε v_min ≠ 0 := by
  by_contra hAB
  push Not at hAB
  obtain ⟨u, hprod, hu_ne, hker_u⟩ := kernel_preimage_of_A_B_zero ε L M hM v_min hv_ne hker hAB.1 hAB.2
  let w : Fin M → ℤ := padZero (M := M) u
  have hw_ne : w ≠ 0 := padZero_ne_zero hM hu_ne
  have hw_ker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * w j = 0 := by
    intro m hm
    have heq := padZero_sum_eq hM u (fun j x => (ε (m + j) : ℤ) * x) (fun _ => mul_zero _)
    exact heq.trans (hker_u m (Nat.le_of_lt hm))
  have hw_norm : ∑ j : Fin M, |w j| = ∑ i : Fin (M - 1), |u i| :=
    padZero_sum_eq hM u (fun _ x => |x|) (fun _ => abs_zero)
  have hle := hmin w hw_ne hw_ker
  have hstrict := two_S_sub_three_strict_l1_contraction hM v_min u hprod hu_ne
  linarith

/-- **Theorem 1.6c — Unconditional Case-2 Kill (`ℓ_∞`) (`shortest_kernel_vector_avoids_Dker_linf`):**
For ALL `L ≥ 0, M ≥ 2`, any `ℓ_∞`-minimal nonzero `v_min ∈ ker_ℤ(W_{L, M})` satisfies
`A_int v_min ≠ 0 ∨ B_int ε v_min ≠ 0`. -/
theorem shortest_kernel_vector_avoids_Dker_linf (ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (v_min : Fin M → ℤ) (hv_ne : v_min ≠ 0)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v_min j = 0)
    (hmin : ∀ w : Fin M → ℤ, w ≠ 0 →
      (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * w j = 0) →
      ∀ B : ℤ, (∀ j : Fin M, |w j| ≤ B) → ∀ j : Fin M, |v_min j| ≤ B) :
    A_int v_min ≠ 0 ∨ B_int ε v_min ≠ 0 := by
  by_contra hAB
  push Not at hAB
  obtain ⟨u, hprod, hu_ne, hker_u⟩ := kernel_preimage_of_A_B_zero ε L M hM v_min hv_ne hker hAB.1 hAB.2
  let w : Fin M → ℤ := padZero (M := M) u
  have hw_ne : w ≠ 0 := padZero_ne_zero hM hu_ne
  have hw_ker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * w j = 0 := by
    intro m hm
    have heq := padZero_sum_eq hM u (fun j x => (ε (m + j) : ℤ) * x) (fun _ => mul_zero _)
    exact heq.trans (hker_u m (Nat.le_of_lt hm))
  have hne_fin : (Finset.univ : Finset (Fin (M - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin (M - 1) => |u i|) hne_fin
  set B : ℤ := |u i_max|
  have hw_le : ∀ j : Fin M, |w j| ≤ B := by
    intro j
    dsimp only [w, padZero]
    split_ifs with hj
    · exact hi_max ⟨j.1, hj⟩ (Finset.mem_univ _)
    · simp only [abs_zero]
      exact abs_nonneg (u i_max)
  obtain ⟨j0, hj0⟩ := two_S_sub_three_strict_linf_contraction hM v_min u B hprod hu_ne
    (fun i => hi_max i (Finset.mem_univ _)) ⟨i_max, rfl⟩
  have hle := hmin w hw_ne hw_ker B hw_le j0
  linarith

/-! ## Section 2: Row-Sum Siegel's Lemma & Existence of `v_min` -/

/-- **Theorem 2.1 — Row-Sum Siegel's Lemma (`siegel_short_kernel_vector_row_sum`):**
For `1 ≤ L < M`, `1 ≤ S`, row sums `∑ j, ε (m + j.1) ≤ S` for all `m < L`, and
`S ^ L < (B + 1) ^ (M - L)`, there exists a nonzero `v ∈ ker_ℤ(W_{L, M})` with `∀ j, |v j| ≤ B`. -/
theorem siegel_short_kernel_vector_row_sum (ε : ℕ → ℕ) (L M S B : ℕ)
    (hL : 1 ≤ L) (hLM : L < M) (hS : 1 ≤ S)
    (hrow : ∀ m < L, ∑ j : Fin M, ε (m + j.1) ≤ S)
    (hsiegel : S ^ L < (B + 1) ^ (M - L)) :
    ∃ v : Fin M → ℤ,
      v ≠ 0 ∧
      (∀ j : Fin M, |v j| ≤ (B : ℤ)) ∧
      (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0) := by
  have _ := hL
  let f : (Fin M → Fin (B + 1)) → (Fin L → Fin (S * B + 1)) := fun x m =>
    ⟨∑ j : Fin M, ε (m.1 + j.1) * (x j).1, by
      have h1 : ∑ j : Fin M, ε (m.1 + j.1) * (x j).1 ≤ ∑ j : Fin M, ε (m.1 + j.1) * B :=
        Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (by omega))
      rw [← Finset.sum_mul] at h1
      have h2 : (∑ j : Fin M, ε (m.1 + j.1)) * B ≤ S * B :=
        Nat.mul_le_mul_right B (hrow m.1 m.2)
      omega⟩
  have hcard : Fintype.card (Fin L → Fin (S * B + 1)) < Fintype.card (Fin M → Fin (B + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hSB : S * B + 1 ≤ S * (B + 1) := by nlinarith
    have hpow1 : (S * B + 1) ^ L ≤ (S * (B + 1)) ^ L := Nat.pow_le_pow_left hSB L
    have hpow2 : (S * (B + 1)) ^ L = S ^ L * (B + 1) ^ L := mul_pow S (B + 1) L
    have hpow3 : S ^ L * (B + 1) ^ L < (B + 1) ^ (M - L) * (B + 1) ^ L :=
      Nat.mul_lt_mul_of_pos_right hsiegel (Nat.pow_pos (Nat.succ_pos B))
    have hpow4 : (B + 1) ^ (M - L) * (B + 1) ^ L = (B + 1) ^ M := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hLM)]
    omega
  obtain ⟨x, y, hxy_ne, hxy_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let v : Fin M → ℤ := fun j => ((x j).1 : ℤ) - ((y j).1 : ℤ)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hv0
    apply hxy_ne
    funext j
    have hj := congr_fun hv0 j
    apply Fin.ext
    simp only [v, Pi.zero_apply] at hj
    omega
  · intro j
    dsimp only [v]
    rw [abs_le]
    have hx := (x j).2
    have hy := (y j).2
    omega
  · intro m hm
    have hfm := congrArg Fin.val (congr_fun hxy_eq ⟨m, hm⟩)
    dsimp only [f] at hfm
    have hfm_Z : (∑ j : Fin M, (ε (m + j.1) : ℤ) * ((x j).1 : ℤ)) =
        ∑ j : Fin M, (ε (m + j.1) : ℤ) * ((y j).1 : ℤ) := by
      exact_mod_cast hfm
    dsimp only [v]
    calc ∑ j : Fin M, (ε (m + j.1) : ℤ) * (((x j).1 : ℤ) - ((y j).1 : ℤ))
        = (∑ j : Fin M, (ε (m + j.1) : ℤ) * ((x j).1 : ℤ)) -
          (∑ j : Fin M, (ε (m + j.1) : ℤ) * ((y j).1 : ℤ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = 0 := sub_eq_zero.mpr hfm_Z

/-- **Theorem 2.2 — Existence of `ℓ_2`-Shortest Kernel Vector (`exists_l2_shortest_kernel_vector`):**
Under the row-sum Siegel hypotheses (`1 ≤ L < M`, `1 ≤ S`, row sums `≤ S`,
`S ^ L < (B + 1) ^ (M - L)`), there exists `v_min ∈ ker_ℤ(W_{L, M}) \ {0}` minimizing `ℓ_2` norm,
satisfying:
- `∑ j, (v_min j) ^ 2 ≤ M * B ^ 2`,
- `∑ j, |v_min j| ≤ M * B`, and
- `A_int v_min ≠ 0 ∨ B_int ε v_min ≠ 0`. -/
theorem exists_l2_shortest_kernel_vector (ε : ℕ → ℕ) (L M S B : ℕ)
    (hL : 1 ≤ L) (hLM : L < M) (hS : 1 ≤ S)
    (hrow : ∀ m < L, ∑ j : Fin M, ε (m + j.1) ≤ S)
    (hsiegel : S ^ L < (B + 1) ^ (M - L)) :
    ∃ v_min : Fin M → ℤ,
      v_min ≠ 0 ∧
      (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v_min j = 0) ∧
      (∑ j : Fin M, (v_min j) ^ 2 ≤ (M : ℤ) * (B : ℤ) ^ 2) ∧
      (∑ j : Fin M, |v_min j| ≤ (M : ℤ) * (B : ℤ)) ∧
      (A_int v_min ≠ 0 ∨ B_int ε v_min ≠ 0) := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ v : Fin M → ℤ, v ≠ 0 ∧
      (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0) ∧
      ∑ j : Fin M, (v j).natAbs ^ 2 = n
  obtain ⟨v0, hv0_ne, hv0_bound, hv0_ker⟩ :=
    siegel_short_kernel_vector_row_sum ε L M S B hL hLM hS hrow hsiegel
  have hexP : ∃ n, P n := ⟨∑ j : Fin M, (v0 j).natAbs ^ 2, v0, hv0_ne, hv0_ker, rfl⟩
  set n_min : ℕ := Nat.find hexP
  obtain ⟨v_min, hv_ne, hv_ker, hv_norm⟩ := Nat.find_spec hexP
  have hmin_nat : ∀ w : Fin M → ℤ, w ≠ 0 →
      (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * w j = 0) →
      n_min ≤ ∑ j : Fin M, (w j).natAbs ^ 2 := by
    intro w hw_ne hw_ker
    exact Nat.find_min' hexP ⟨w, hw_ne, hw_ker, rfl⟩
  have hcast_sq : ∀ w : Fin M → ℤ,
      ∑ j : Fin M, (w j) ^ 2 = ((∑ j : Fin M, (w j).natAbs ^ 2 : ℕ) : ℤ) := by
    intro w
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (sq_abs (w j)).symm
  have hmin_int : ∀ w : Fin M → ℤ, w ≠ 0 →
      (∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * w j = 0) →
      ∑ j : Fin M, (v_min j) ^ 2 ≤ ∑ j : Fin M, (w j) ^ 2 := by
    intro w hw_ne hw_ker
    rw [hcast_sq v_min, hcast_sq w, hv_norm]
    exact_mod_cast hmin_nat w hw_ne hw_ker
  have hl2_le : ∑ j : Fin M, (v_min j) ^ 2 ≤ (M : ℤ) * (B : ℤ) ^ 2 := by
    have h1 := hmin_int v0 hv0_ne hv0_ker
    have h2 : ∑ j : Fin M, (v0 j) ^ 2 ≤ (M : ℤ) * (B : ℤ) ^ 2 := by
      calc ∑ j : Fin M, (v0 j) ^ 2
          ≤ ∑ _j : Fin M, (B : ℤ) ^ 2 := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hv0_bound j) 2
        _ = (M : ℤ) * (B : ℤ) ^ 2 := by simp
    exact le_trans h1 h2
  have hl1_le : ∑ j : Fin M, |v_min j| ≤ (M : ℤ) * (B : ℤ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun _ => (1 : ℤ)) (fun j => |v_min j|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hsq_le : (∑ j : Fin M, |v_min j|) ^ 2 ≤ ((M : ℤ) * (B : ℤ)) ^ 2 := by
      calc (∑ j : Fin M, |v_min j|) ^ 2
          ≤ (M : ℤ) * (∑ j : Fin M, (v_min j) ^ 2) := hcs
        _ ≤ (M : ℤ) * ((M : ℤ) * (B : ℤ) ^ 2) := mul_le_mul_of_nonneg_left hl2_le (Nat.cast_nonneg M)
        _ = ((M : ℤ) * (B : ℤ)) ^ 2 := by ring
    have hnn1 : 0 ≤ ∑ j : Fin M, |v_min j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hnn2 : 0 ≤ (M : ℤ) * (B : ℤ) := mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg B)
    nlinarith
  have havoid := shortest_kernel_vector_avoids_Dker_l2 ε L M (by omega) v_min hv_ne hv_ker hmin_int
  exact ⟨v_min, hv_ne, hv_ker, hl2_le, hl1_le, havoid⟩

/-! ## Section 3: Universal 2-Way Dichotomy, Distinct-Rational Exclusion & Two-Scale Stabilization -/

/-- Tail remainder `r_N(t) = ∑_{k=t}^{N-1} ε_k * 2^(k-t) / 3^(k-t+1)`. -/
private noncomputable def tailRem (ε : ℕ → ℕ) (N t : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico t N, (ε k : ℝ) * (2 : ℝ) ^ (k - t) / (3 : ℝ) ^ (k - t + 1)

private lemma tailRem_nonneg (ε : ℕ → ℕ) (N t : ℕ) : 0 ≤ tailRem ε N t :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private lemma tailRem_lt_one (ε : ℕ → ℕ) (heps : ∀ t, ε t ≤ 1) (N t : ℕ) :
    tailRem ε N t < 1 := by
  have hle1 : tailRem ε N t ≤
      ∑ k ∈ Finset.Ico t N, (2 : ℝ) ^ (k - t) / (3 : ℝ) ^ (k - t + 1) := by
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
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro i hi; rw [Finset.mem_range] at hi; exact ⟨t + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; rw [pow_succ, div_pow]; ring
  rw [hreindex, geom_sum_two_thirds] at hle1
  have hpow_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ (N - t) := by positivity
  linarith

private lemma tailRem_rec (ε : ℕ → ℕ) (N : ℕ) :
    ∀ t < N, 2 * tailRem ε N (t + 1) = 3 * tailRem ε N t - (ε t : ℝ) := by
  intro t ht
  have hsplit : Finset.Ico t N = insert t (Finset.Ico (t + 1) N) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnotmem : t ∉ Finset.Ico (t + 1) N := by simp
  have hrt : tailRem ε N t = (ε t : ℝ) / 3 + (2 / 3 : ℝ) * tailRem ε N (t + 1) := by
    dsimp only [tailRem]
    rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, zero_add, pow_one, mul_one]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Ico] at hk
    have h1 : k - t = (k - (t + 1)) + 1 := by omega
    rw [h1, pow_succ, pow_succ]
    ring
  linarith

private lemma one_dim_positivity_exclusions (y ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1) (hy0 : 1 ≤ y 0)
    (v : Fin M → ℤ) (hv_ne : v ≠ 0)
    (hv_ker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0)
    (hdom : (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |v j|) ≤ (3 : ℤ) ^ L * |A_int v|) :
    5 * (2 : ℝ) ^ (2 * L) <
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) * (∑ j : Fin M, (v j : ℝ) ^ 2) ∧
    (2 : ℝ) ^ L <
      ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) * (∑ j : Fin M, |(v j : ℝ)|) := by
  set N : ℕ := L + M - 1
  have hZ0_ne : ∑ j : Fin M, (y j.1 : ℤ) * v j ≠ 0 := by
    intro hZ0
    have hrec_int : ∀ t < N, 2 * (y (t + 1) : ℤ) = 3 * (y t : ℤ) + (1 : ℕ) * (ε t : ℤ) := by
      intro t _; simpa using (by exact_mod_cast hrec t : 2 * (y (t + 1) : ℤ) = 3 * (y t : ℤ) + (ε t : ℤ))
    have hZL_eq : (2 : ℤ) ^ L * (∑ j : Fin M, (y (L + j.1) : ℤ) * v j) = 0 := by
      have h := (kernel_Z_recurrence_and_dvd_int (fun t => (y t : ℤ)) ε 1 M L hrec_int v hv_ker).1 L le_rfl
      rw [hZ0, mul_zero] at h
      exact h
    have hZL : ∑ j : Fin M, (y (L + j.1) : ℤ) * v j = 0 :=
      (mul_eq_zero.mp hZL_eq).resolve_left (pow_ne_zero L (by norm_num))
    let cN : ℝ := tailRem ε N 0
    have hdecomp : ∀ t ≤ N, (y t : ℝ) = (3 / 2 : ℝ) ^ t * ((y 0 : ℝ) + cN) - tailRem ε N t := by
      intro t ht
      induction t with
      | zero => simp [cN]
      | succ k ih =>
        have hk : k < N := by omega
        have ih' := ih (Nat.le_of_lt hk)
        have hrR : (2 : ℝ) * (y (k + 1) : ℝ) = 3 * (y k : ℝ) + (ε k : ℝ) := by
          exact_mod_cast hrec k
        have htr := tailRem_rec ε N k hk
        rw [pow_succ]
        linarith
    have hsum_L : (3 / 2 : ℝ) ^ L * ((y 0 : ℝ) + cN) *
        (∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1) =
        ∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ) := by
      have hZL_R : ∑ j : Fin M, (y (L + j.1) : ℝ) * (v j : ℝ) = 0 := by exact_mod_cast hZL
      have hrew : ∑ j : Fin M, (y (L + j.1) : ℝ) * (v j : ℝ) =
          (3 / 2 : ℝ) ^ L * ((y 0 : ℝ) + cN) * (∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1) -
          ∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hdecomp (L + j.1) (by omega), pow_add]
        ring
      linarith
    obtain ⟨j0, hj0⟩ : ∃ j : Fin M, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    have hrhs_lt : |∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ)| <
        ∑ j : Fin M, |(v j : ℝ)| := by
      calc |∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ)|
          ≤ ∑ j : Fin M, |tailRem ε N (L + j.1) * (v j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin M, tailRem ε N (L + j.1) * |(v j : ℝ)| := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (tailRem_nonneg _ _ _)]
        _ < ∑ j : Fin M, |(v j : ℝ)| := by
            refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j0, Finset.mem_univ _, ?_⟩
            · exact mul_le_of_le_one_left (abs_nonneg _) (le_of_lt (tailRem_lt_one ε heps N _))
            · have hvj0 : (0 : ℝ) < |(v j0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hj0)
              exact mul_lt_of_lt_one_left hvj0 (tailRem_lt_one ε heps N _)
    have hcoeff_ge1 : (1 : ℝ) ≤ (y 0 : ℝ) + cN := by
      have hy1 : (1 : ℝ) ≤ (y 0 : ℝ) := by exact_mod_cast hy0
      linarith [tailRem_nonneg ε N 0]
    have hlhs_ge : (3 / 2 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| ≤
        |∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ)| := by
      rw [← hsum_L, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ L),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ (y 0 : ℝ) + cN)]
      have h1 : (3 / 2 : ℝ) ^ L * 1 ≤ (3 / 2 : ℝ) ^ L * ((y 0 : ℝ) + cN) :=
        mul_le_mul_of_nonneg_left hcoeff_ge1 (by positivity)
      rw [mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hdomR : (2 : ℝ) ^ N * (∑ j : Fin M, |(v j : ℝ)|) ≤ (3 : ℝ) ^ L * |(A_int v : ℝ)| := by
      exact_mod_cast hdom
    have hA_eq : |(A_int v : ℝ)| =
        (2 : ℝ) ^ (M - 1) * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
      dsimp only [A_int]
      rw [intEvalThreeHalves_cast_real hM, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (M - 1))]
    rw [hA_eq] at hdomR
    have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ L * (2 : ℝ) ^ (M - 1) := by
      rw [← pow_add, show L + (M - 1) = N by omega]
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ (M - 1) := by positivity
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have h32L : (3 / 2 : ℝ) ^ L = (3 : ℝ) ^ L / (2 : ℝ) ^ L := div_pow 3 2 L
    have hcontr : (∑ j : Fin M, |(v j : ℝ)|) ≤
        (3 / 2 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
      rw [h32L]
      rw [h2N] at hdomR
      have hmul : (2 : ℝ) ^ L * (∑ j : Fin M, |(v j : ℝ)|) ≤
          (3 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
        nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ h2L_pos]
      linarith
    linarith
  have hrec_int : ∀ t < N, 2 * (y (t + 1) : ℤ) = 3 * (y t : ℤ) + (1 : ℕ) * (ε t : ℤ) := by
    intro t _; simpa using (by exact_mod_cast hrec t : 2 * (y (t + 1) : ℤ) = 3 * (y t : ℤ) + (ε t : ℤ))
  have hdvd := (kernel_Z_recurrence_and_dvd_int (fun t => (y t : ℤ)) ε 1 M L hrec_int v hv_ker).2
  have hZ0_ge : (2 : ℤ) ^ L ≤ |∑ j : Fin M, (y j.1 : ℤ) * v j| :=
    Int.le_of_dvd (abs_pos.mpr hZ0_ne) (dvd_abs_of_dvd hdvd)
  have hZ0_ge_R : (2 : ℝ) ^ L ≤ |∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)| := by
    have hcast : ((∑ j : Fin M, (y j.1 : ℤ) * v j : ℤ) : ℝ) =
        ∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ) := by push_cast; rfl
    rw [← hcast]
    exact_mod_cast hZ0_ge
  refine ⟨?_, ?_⟩
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun j => (y j.1 : ℝ)) (fun j => (v j : ℝ))
    have h2L_sq : (2 : ℝ) ^ (2 * L) ≤ (∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hZ0_ge_R 2
      rw [sq_abs, ← pow_mul, mul_comm L 2] at hsq
      exact hsq
    have hv_sq_pos : 0 < ∑ j : Fin M, (v j : ℝ) ^ 2 := by
      obtain ⟨j0, hj0⟩ : ∃ j : Fin M, v j ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨j0, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hj0)⟩
    have hy_ub := orbit_l2_sq_upper_bound y ε M hM hrec heps
    have hmul := mul_lt_mul_of_pos_right hy_ub hv_sq_pos
    linarith
  · obtain ⟨j0, hj0⟩ : ∃ j : Fin M, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    have htri : |∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)| ≤
        ∑ j : Fin M, (y j.1 : ℝ) * |(v j : ℝ)| := by
      calc |∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)|
          ≤ ∑ j : Fin M, |(y j.1 : ℝ) * (v j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin M, (y j.1 : ℝ) * |(v j : ℝ)| := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hterm : ∑ j : Fin M, (y j.1 : ℝ) * |(v j : ℝ)| <
        ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) * (∑ j : Fin M, |(v j : ℝ)|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j0, Finset.mem_univ _, ?_⟩
      · have hyj : (y j.1 : ℝ) < (3 / 2 : ℝ) ^ (M - 1) * ((y 0 : ℝ) + 1) := by
          have h1 := orbit_upper_bound y ε hrec heps j.1
          have hpow : (3 / 2 : ℝ) ^ j.1 ≤ (3 / 2 : ℝ) ^ (M - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        nlinarith [abs_nonneg (v j : ℝ)]
      · have hyj : (y j0.1 : ℝ) < (3 / 2 : ℝ) ^ (M - 1) * ((y 0 : ℝ) + 1) := by
          have h1 := orbit_upper_bound y ε hrec heps j0.1
          have hpow : (3 / 2 : ℝ) ^ j0.1 ≤ (3 / 2 : ℝ) ^ (M - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        have hvj0 : (0 : ℝ) < |(v j0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hj0)
        nlinarith
    linarith

private lemma exists_two_adic_seed (ε : ℕ → ℕ) (N : ℕ) :
    ∃ r_N : ℤ, (2 : ℤ) ^ N ∣ (3 ^ N * r_N + Yseq ε N) := by
  have h32 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
  have hcop : IsCoprime ((3 : ℤ) ^ N) ((2 : ℤ) ^ N) :=
    (h32.pow_left (m := N)).pow_right (n := N)
  obtain ⟨u, w, huw⟩ := hcop
  refine ⟨-u * Yseq ε N, w * Yseq ε N, ?_⟩
  have h1 : 3 ^ N * (-u * Yseq ε N) + Yseq ε N = (1 - u * 3 ^ N) * Yseq ε N := by ring
  rw [h1, show 1 - u * 3 ^ N = w * (2 : ℤ) ^ N by linarith]
  ring

private lemma dvd_two_pow_downward (ε : ℕ → ℕ) (q : ℕ) (p : ℤ) {T : ℕ}
    (hdvd : (2 : ℤ) ^ T ∣ (3 ^ T * p + (q : ℤ) * Yseq ε T)) :
    ∀ t ≤ T, (2 : ℤ) ^ t ∣ (3 ^ t * p + (q : ℤ) * Yseq ε t) := by
  have hdown : ∀ k ≤ T, (2 : ℤ) ^ (T - k) ∣ (3 ^ (T - k) * p + (q : ℤ) * Yseq ε (T - k)) := by
    intro k hk
    induction k with
    | zero => simpa using hdvd
    | succ m ih =>
      have hm : m ≤ T := by omega
      have ih' := ih hm
      set t := T - (m + 1)
      rw [show T - m = t + 1 by omega] at ih'
      have hrel : 3 ^ (t + 1) * p + (q : ℤ) * Yseq ε (t + 1) =
          3 * (3 ^ t * p + (q : ℤ) * Yseq ε t) + (2 : ℤ) ^ t * ((q : ℤ) * (ε t : ℤ)) := by
        simp only [Yseq, pow_succ]; ring
      have hdvd_t : (2 : ℤ) ^ t ∣ (3 ^ (t + 1) * p + (q : ℤ) * Yseq ε (t + 1)) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_succ t)) ih'
      rw [hrel] at hdvd_t
      have hdvd_3 : (2 : ℤ) ^ t ∣ 3 * (3 ^ t * p + (q : ℤ) * Yseq ε t) := by
        simpa using dvd_sub hdvd_t (dvd_mul_right ((2 : ℤ) ^ t) ((q : ℤ) * (ε t : ℤ)))
      have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
      exact (h23.pow_left (m := t)).dvd_of_dvd_mul_left hdvd_3
  intro t ht
  have h := hdown (T - t) (by omega)
  rwa [show T - (T - t) = t by omega] at h

private lemma rational_orbit_closed_form (a : ℕ → ℤ) (ε : ℕ → ℕ) (q T : ℕ)
    (hrec : ∀ t < T, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    ∀ t ≤ T, (2 : ℤ) ^ t * a t = 3 ^ t * a 0 + (q : ℤ) * Yseq ε t := by
  intro t ht
  induction t with
  | zero => simp [Yseq]
  | succ k ih =>
    have hk : k < T := Nat.lt_of_succ_le ht
    have ih' := ih (Nat.le_of_lt hk)
    have hr := hrec k hk
    simp only [Yseq, pow_succ]
    calc (2 : ℤ) ^ k * 2 * a (k + 1)
        = (2 : ℤ) ^ k * (2 * a (k + 1)) := by ring
      _ = (2 : ℤ) ^ k * (3 * a k + (q : ℤ) * (ε k : ℤ)) := by rw [hr]
      _ = 3 * ((2 : ℤ) ^ k * a k) + (q : ℤ) * ((2 : ℤ) ^ k * (ε k : ℤ)) := by ring
      _ = 3 * (3 ^ k * a 0 + (q : ℤ) * Yseq ε k) + (q : ℤ) * ((2 : ℤ) ^ k * (ε k : ℤ)) := by
          rw [ih']
      _ = 3 ^ k * 3 * a 0 + (q : ℤ) * (3 * Yseq ε k + (2 : ℤ) ^ k * (ε k : ℤ)) := by ring

private lemma two_adic_orbit_of_dvd (ε : ℕ → ℕ) (q T : ℕ) (p : ℤ)
    (hdvd : (2 : ℤ) ^ T ∣ (3 ^ T * p + (q : ℤ) * Yseq ε T)) :
    ∃ a : ℕ → ℤ, a 0 = p ∧
      (∀ t ≤ T, (2 : ℤ) ^ t * a t = 3 ^ t * p + (q : ℤ) * Yseq ε t) ∧
      (∀ t < T, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) := by
  have hdvd_t := dvd_two_pow_downward ε q p hdvd
  let a : ℕ → ℤ := fun t => (3 ^ t * p + (q : ℤ) * Yseq ε t) / (2 : ℤ) ^ t
  have ha_mul : ∀ t ≤ T, (2 : ℤ) ^ t * a t = 3 ^ t * p + (q : ℤ) * Yseq ε t :=
    fun t ht => Int.mul_ediv_cancel' (hdvd_t t ht)
  refine ⟨a, ?_, ha_mul, ?_⟩
  · have h := ha_mul 0 (Nat.zero_le T)
    simpa [Yseq] using h
  · intro t ht
    have h1 := ha_mul t (by omega)
    have h2 := ha_mul (t + 1) (by omega)
    have hmul : (2 : ℤ) ^ t * (2 * a (t + 1)) = (2 : ℤ) ^ t * (3 * a t + (q : ℤ) * (ε t : ℤ)) := by
      calc (2 : ℤ) ^ t * (2 * a (t + 1))
          = (2 : ℤ) ^ (t + 1) * a (t + 1) := by rw [pow_succ]; ring
        _ = 3 ^ (t + 1) * p + (q : ℤ) * Yseq ε (t + 1) := h2
        _ = 3 * (3 ^ t * p + (q : ℤ) * Yseq ε t) + (2 : ℤ) ^ t * ((q : ℤ) * (ε t : ℤ)) := by
            simp only [Yseq, pow_succ]; ring
        _ = 3 * ((2 : ℤ) ^ t * a t) + (2 : ℤ) ^ t * ((q : ℤ) * (ε t : ℤ)) := by rw [← h1]
        _ = (2 : ℤ) ^ t * (3 * a t + (q : ℤ) * (ε t : ℤ)) := by ring
    exact mul_left_cancel₀ (pow_ne_zero t (by norm_num)) hmul

private lemma collapsing_two_adic_dvd_local (ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
    (r_N : ℤ) (hrN : (2 : ℤ) ^ (L + M - 1) ∣ (3 ^ (L + M - 1) * r_N + Yseq ε (L + M - 1)))
    (v : Fin M → ℤ)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0) :
    (2 : ℤ) ^ (L + M - 1) ∣ (r_N * A_int v + B_int ε v) := by
  set N : ℕ := L + M - 1
  have hrN1 : (2 : ℤ) ^ N ∣ (3 ^ N * r_N + (1 : ℕ) * Yseq ε N) := by simpa using hrN
  obtain ⟨a, _, ha_mul, ha_rec⟩ := two_adic_orbit_of_dvd ε 1 N r_N hrN1
  have hdvdL : (2 : ℤ) ^ L ∣ ∑ j : Fin M, a j.1 * v j :=
    (kernel_Z_recurrence_and_dvd_int a ε 1 M L ha_rec v hker).2
  have hsum_eq : (2 : ℤ) ^ (M - 1) * (∑ j : Fin M, a j.1 * v j) = r_N * A_int v + B_int ε v := by
    dsimp only [A_int, B_int, intEvalThreeHalves]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hjN : j.1 ≤ N := by omega
    have h2pow : (2 : ℤ) ^ (M - 1) = (2 : ℤ) ^ (M - 1 - j.1) * (2 : ℤ) ^ j.1 := by
      rw [← pow_add, show M - 1 - j.1 + j.1 = M - 1 by omega]
    have hmulj : (2 : ℤ) ^ j.1 * a j.1 = 3 ^ j.1 * r_N + Yseq ε j.1 := by
      simpa using ha_mul j.1 hjN
    calc (2 : ℤ) ^ (M - 1) * (a j.1 * v j)
        = (2 : ℤ) ^ (M - 1 - j.1) * ((2 : ℤ) ^ j.1 * a j.1) * v j := by rw [h2pow]; ring
      _ = (2 : ℤ) ^ (M - 1 - j.1) * (3 ^ j.1 * r_N + Yseq ε j.1) * v j := by rw [hmulj]
      _ = r_N * (v j * (2 : ℤ) ^ (M - 1 - j.1) * 3 ^ j.1) +
          (2 : ℤ) ^ (M - 1 - j.1) * Yseq ε j.1 * v j := by ring
  rw [← hsum_eq, show N = (M - 1) + L by omega, pow_add]
  exact mul_dvd_mul_left ((2 : ℤ) ^ (M - 1)) hdvdL

private lemma collapsing_real_approx_local (ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
    (heps : ∀ t, ε t ≤ 1) (v : Fin M → ℤ) (hv_ne : v ≠ 0)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0) :
    |(B_int ε v : ℝ) - tailRem ε (L + M - 1) 0 * (A_int v : ℝ)| <
      ((2 : ℝ) ^ (L + M - 1) / (3 : ℝ) ^ L) * (∑ j : Fin M, |(v j : ℝ)|) := by
  set N : ℕ := L + M - 1
  let cN : ℝ := tailRem ε N 0
  have hY_exact : ∀ t ≤ N,
      (Yseq ε t : ℝ) = (3 : ℝ) ^ t * cN - (2 : ℝ) ^ t * tailRem ε N t := by
    intro t ht
    induction t with
    | zero => simp [Yseq, cN]
    | succ k ih =>
      have hk : k < N := by omega
      have ih' := ih (Nat.le_of_lt hk)
      have hrecR : (Yseq ε (k + 1) : ℝ) = 3 * (Yseq ε k : ℝ) + (2 : ℝ) ^ k * (ε k : ℝ) := by
        simp only [Yseq]; push_cast; ring
      have hrk := tailRem_rec ε N k hk
      rw [hrecR, ih', pow_succ, pow_succ]
      linear_combination (2 : ℝ) ^ k * hrk
  have hB_sub : (B_int ε v : ℝ) - cN * (A_int v : ℝ) =
      -(2 : ℝ) ^ (M - 1) * (∑ j : Fin M, tailRem ε N j.1 * (v j : ℝ)) := by
    dsimp only [A_int, B_int, intEvalThreeHalves]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h2pow : (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ (M - 1 - j.1) * (2 : ℝ) ^ j.1 := by
      rw [← pow_add, show M - 1 - j.1 + j.1 = M - 1 by omega]
    rw [hY_exact j.1 (by omega), h2pow]
    ring
  have hr_shift : ∀ k ≤ L,
      (2 : ℝ) ^ k * (∑ j : Fin M, tailRem ε N (k + j.1) * (v j : ℝ)) =
        (3 : ℝ) ^ k * (∑ j : Fin M, tailRem ε N j.1 * (v j : ℝ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < L := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hm)
      have hkerR : ∑ j : Fin M, (ε (m + j.1) : ℝ) * (v j : ℝ) = 0 := by exact_mod_cast hker m hm
      have hstep : 2 * (∑ j : Fin M, tailRem ε N ((m + 1) + j.1) * (v j : ℝ)) =
          3 * (∑ j : Fin M, tailRem ε N (m + j.1) * (v j : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hsum_eq : ∑ j : Fin M, 2 * (tailRem ε N ((m + 1) + j.1) * (v j : ℝ)) =
            ∑ j : Fin M, (3 * (tailRem ε N (m + j.1) * (v j : ℝ)) -
              (ε (m + j.1) : ℝ) * (v j : ℝ)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hidx : (m + 1) + j.1 = (m + j.1) + 1 := by omega
          have hr := tailRem_rec ε N (m + j.1) (by omega)
          rw [hidx]; linear_combination (v j : ℝ) * hr
        rw [hsum_eq, Finset.sum_sub_distrib, hkerR, sub_zero]
      calc (2 : ℝ) ^ (m + 1) * (∑ j : Fin M, tailRem ε N ((m + 1) + j.1) * (v j : ℝ))
          = (2 : ℝ) ^ m * (2 * (∑ j : Fin M, tailRem ε N ((m + 1) + j.1) * (v j : ℝ))) := by
            rw [pow_succ]; ring
        _ = (2 : ℝ) ^ m * (3 * (∑ j : Fin M, tailRem ε N (m + j.1) * (v j : ℝ))) := by rw [hstep]
        _ = 3 * ((2 : ℝ) ^ m * (∑ j : Fin M, tailRem ε N (m + j.1) * (v j : ℝ))) := by ring
        _ = 3 * ((3 : ℝ) ^ m * (∑ j : Fin M, tailRem ε N j.1 * (v j : ℝ))) := by rw [ih']
        _ = (3 : ℝ) ^ (m + 1) * (∑ j : Fin M, tailRem ε N j.1 * (v j : ℝ)) := by rw [pow_succ]; ring
  have hshiftL := hr_shift L le_rfl
  have h3L_ne : (3 : ℝ) ^ L ≠ 0 := by positivity
  have hB_L : (B_int ε v : ℝ) - cN * (A_int v : ℝ) =
      -((2 : ℝ) ^ N / (3 : ℝ) ^ L) * (∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ)) := by
    rw [hB_sub]
    have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ L * (2 : ℝ) ^ (M - 1) := by
      rw [← pow_add, show L + (M - 1) = N by omega]
    have hsum0 : ∑ j : Fin M, tailRem ε N j.1 * (v j : ℝ) =
        (2 : ℝ) ^ L / (3 : ℝ) ^ L * (∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ)) := by
      field_simp [h3L_ne]; linarith
    rw [hsum0, h2N]; ring
  obtain ⟨j0, hj0⟩ : ∃ j : Fin M, v j ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  have hrhs_lt : |∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ)| < ∑ j : Fin M, |(v j : ℝ)| := by
    calc |∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ)|
        ≤ ∑ j : Fin M, |tailRem ε N (L + j.1) * (v j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin M, tailRem ε N (L + j.1) * |(v j : ℝ)| := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [abs_mul, abs_of_nonneg (tailRem_nonneg _ _ _)]
      _ < ∑ j : Fin M, |(v j : ℝ)| := by
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j0, Finset.mem_univ _, ?_⟩
          · exact mul_le_of_le_one_left (abs_nonneg _) (le_of_lt (tailRem_lt_one ε heps N _))
          · exact mul_lt_of_lt_one_left (abs_pos.mpr (by exact_mod_cast hj0))
              (tailRem_lt_one ε heps N _)
  rw [hB_L, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N / (3 : ℝ) ^ L)]
  exact mul_lt_mul_of_pos_left hrhs_lt (by positivity)

private lemma nat_factor_two_pow (d : ℕ) (hd : 0 < d) :
    ∃ k m : ℕ, d = 2 ^ k * m ∧ Odd m := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    by_cases heven : 2 ∣ n
    · obtain ⟨n', rfl⟩ := heven
      obtain ⟨k, m, hm_eq, hm_odd⟩ := ih n' (by omega) (by omega)
      exact ⟨k + 1, m, by rw [pow_succ, hm_eq]; ring, hm_odd⟩
    · exact ⟨0, n, by simp, by rw [Nat.odd_iff]; omega⟩

private lemma single_collapsing_extract_local (ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (heps : ∀ t, ε t ≤ 1)
    (v : Fin M → ℤ)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0)
    (hne : A_int v ≠ 0 ∨ B_int ε v ≠ 0)
    (hcoll : (3 : ℤ) ^ L * |A_int v| < (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |v j|))
    (hnorm : (∑ j : Fin M, |v j|) ≤ (3 : ℤ) ^ L) :
    ∃ (q : ℕ) (p : ℤ) (T : ℕ) (a : ℕ → ℤ),
      Odd q ∧ 1 ≤ q ∧ Int.gcd p q = 1 ∧
      1 ≤ T ∧ T ≤ L + M - 1 ∧
      a 0 = p ∧
      (∀ t < T, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) ∧
      (2 : ℤ) ^ T ∣ (3 ^ T * p + (q : ℤ) * Yseq ε T) ∧
      (3 : ℤ) ^ L < (2 : ℤ) ^ T * (∑ j : Fin M, |v j|) ∧
      (q : ℤ) * (3 : ℤ) ^ L < (2 : ℤ) ^ T * (∑ j : Fin M, |v j|) ∧
      |p| * (3 : ℤ) ^ L < 2 * (2 : ℤ) ^ T * (∑ j : Fin M, |v j|) := by
  set N : ℕ := L + M - 1
  obtain ⟨r_N, hrN⟩ := exists_two_adic_seed ε N
  have hv_ne : v ≠ 0 := by
    intro h0; subst h0
    rcases hne with hA | hB
    · exact hA (by simp [A_int, intEvalThreeHalves])
    · exact hB (by simp [B_int])
  set A : ℤ := A_int v
  set B : ℤ := B_int ε v
  set d : ℕ := Int.gcd A B
  have hd_pos : 0 < d := by
    rcases hne with hA | hB
    · exact Int.gcd_pos_of_ne_zero_left B hA
    · exact Int.gcd_pos_of_ne_zero_right A hB
  obtain ⟨k, d_odd, hd_eq, hd_odd⟩ := nat_factor_two_pow d hd_pos
  have hd_odd_pos : 1 ≤ d_odd := by rcases hd_odd with ⟨m, rfl⟩; omega
  have hdvdA : (d : ℤ) ∣ A := Int.gcd_dvd_left A B
  have hdvdB : (d : ℤ) ∣ B := Int.gcd_dvd_right A B
  set A' : ℤ := A / (d : ℤ)
  set B' : ℤ := B / (d : ℤ)
  have hA_eq : A = (d : ℤ) * A' := (Int.mul_ediv_cancel' hdvdA).symm
  have hB_eq : B = (d : ℤ) * B' := (Int.mul_ediv_cancel' hdvdB).symm
  have hcopAB : Int.gcd A' B' = 1 := by
    have hmul : Int.gcd ((d : ℤ) * A') ((d : ℤ) * B') = d * Int.gcd A' B' := by
      rw [Int.gcd, Int.gcd, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
    rw [← hA_eq, ← hB_eq] at hmul
    exact (Nat.mul_left_cancel hd_pos (by rw [mul_one]; exact hmul)).symm
  have happrox := collapsing_real_approx_local ε L M (by omega) heps v hv_ne hker
  have hdvdN := collapsing_two_adic_dvd_local ε L M (by omega) r_N hrN v hker
  have hk_lt_N : k < N := by
    by_contra hge
    push Not at hge
    have h2Nd : (2 : ℤ) ^ N ∣ (d : ℤ) :=
      dvd_trans (pow_dvd_pow 2 hge) ⟨(d_odd : ℤ), by exact_mod_cast hd_eq⟩
    have hA_lt : |A| < (2 : ℤ) ^ N := by
      have h1 : (3 : ℤ) ^ L * |A| < (2 : ℤ) ^ N * (3 : ℤ) ^ L :=
        lt_of_lt_of_le hcoll (mul_le_mul_of_nonneg_left hnorm (by positivity))
      have h3L_pos : (0 : ℤ) < (3 : ℤ) ^ L := by positivity
      nlinarith
    have hA0 : A = 0 := by
      by_contra hAne
      linarith [Int.le_of_dvd (abs_pos.mpr hAne) (dvd_abs_of_dvd (dvd_trans h2Nd hdvdA))]
    have hB_lt : |B| < (2 : ℤ) ^ N := by
      have happrox0 : |(B : ℝ)| < ((2 : ℝ) ^ N / (3 : ℝ) ^ L) * (∑ j : Fin M, |(v j : ℝ)|) := by
        simpa [A, B, hA0] using happrox
      have hnormR : (∑ j : Fin M, |(v j : ℝ)|) ≤ (3 : ℝ) ^ L := by exact_mod_cast hnorm
      have h3ne : (3 : ℝ) ^ L ≠ 0 := by positivity
      have hle2N : ((2 : ℝ) ^ N / (3 : ℝ) ^ L) * (∑ j : Fin M, |(v j : ℝ)|) ≤ (2 : ℝ) ^ N := by
        calc ((2 : ℝ) ^ N / (3 : ℝ) ^ L) * (∑ j : Fin M, |(v j : ℝ)|)
            ≤ ((2 : ℝ) ^ N / (3 : ℝ) ^ L) * (3 : ℝ) ^ L :=
              mul_le_mul_of_nonneg_left hnormR (by positivity)
          _ = (2 : ℝ) ^ N := by field_simp [h3ne]
      exact_mod_cast (lt_of_lt_of_le happrox0 hle2N)
    have hB0 : B = 0 := by
      by_contra hBne
      linarith [Int.le_of_dvd (abs_pos.mpr hBne) (dvd_abs_of_dvd (dvd_trans h2Nd hdvdB))]
    rcases hne with hA' | hB'
    · exact hA' hA0
    · exact hB' hB0
  set T : ℕ := N - k
  have h2T_dvd : (2 : ℤ) ^ T ∣ (r_N * A' + B') := by
    have hd_Z : (d : ℤ) = (2 : ℤ) ^ k * (d_odd : ℤ) := by exact_mod_cast hd_eq
    have hrew : r_N * A + B = (2 : ℤ) ^ k * ((d_odd : ℤ) * (r_N * A' + B')) := by
      rw [hA_eq, hB_eq, hd_Z]; ring
    have hdvdN' : (2 : ℤ) ^ (k + T) ∣ (r_N * A + B) := by
      simpa only [N, show k + T = L + M - 1 by omega] using hdvdN
    rw [pow_add, hrew] at hdvdN'
    have hdvd_prod : (2 : ℤ) ^ T ∣ (d_odd : ℤ) * (r_N * A' + B') :=
      (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num))).mp hdvdN'
    have h2d : IsCoprime (2 : ℤ) (d_odd : ℤ) := by
      rcases hd_odd with ⟨m, rfl⟩
      exact ⟨-(m : ℤ), 1, by push_cast; ring⟩
    exact (h2d.pow_left (m := T)).dvd_of_dvd_mul_left hdvd_prod
  have hA'_odd : Odd A'.natAbs := by
    rw [Nat.odd_iff]
    by_contra hne1
    have h2A'nat : 2 ∣ A'.natAbs := by omega
    have h2A' : (2 : ℤ) ∣ A' := Int.natCast_dvd.mpr h2A'nat
    have h2_sum : (2 : ℤ) ∣ (r_N * A' + B') :=
      dvd_trans (dvd_pow_self (2 : ℤ) (by omega : T ≠ 0)) h2T_dvd
    have h2B' : (2 : ℤ) ∣ B' := by simpa using dvd_sub h2_sum (dvd_mul_of_dvd_right h2A' r_N)
    have h2gcd : 2 ∣ Int.gcd A' B' := Nat.dvd_gcd h2A'nat (Int.natCast_dvd.mp h2B')
    rw [hcopAB] at h2gcd
    omega
  let q : ℕ := A'.natAbs
  let p : ℤ := if 0 ≤ A' then -B' else B'
  have hq_odd : Odd q := hA'_odd
  have hq_ge1 : 1 ≤ q := by rcases hq_odd with ⟨m, hm⟩; omega
  have hgcd_pq : Int.gcd p q = 1 := by
    dsimp only [p, q]
    split_ifs
    · rw [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_comm]; exact hcopAB
    · rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]; exact hcopAB
  have h2T_pq : (2 : ℤ) ^ T ∣ ((q : ℤ) * r_N - p) := by
    dsimp only [p, q]
    split_ifs with hA'pos
    · rw [Int.natAbs_of_nonneg hA'pos, sub_neg_eq_add, mul_comm A' r_N]; exact h2T_dvd
    · rw [Int.ofNat_natAbs_of_nonpos (by omega), show -A' * r_N - B' = -(r_N * A' + B') by ring]
      exact dvd_neg.mpr h2T_dvd
  have h2T_Y : (2 : ℤ) ^ T ∣ (3 ^ T * p + (q : ℤ) * Yseq ε T) := by
    have hrN_T : (2 : ℤ) ^ T ∣ (3 ^ T * r_N + (1 : ℕ) * Yseq ε T) :=
      dvd_two_pow_downward ε 1 r_N (by simpa using hrN) T (by omega)
    have hcomb : 3 ^ T * p + (q : ℤ) * Yseq ε T =
        (q : ℤ) * (3 ^ T * r_N + (1 : ℕ) * Yseq ε T) - 3 ^ T * ((q : ℤ) * r_N - p) := by
      push_cast; ring
    rw [hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right hrN_T _) (dvd_mul_of_dvd_right h2T_pq _)
  obtain ⟨a, ha0, _, ha_rec⟩ := two_adic_orbit_of_dvd ε q T p h2T_Y
  have hq_bound : (q : ℤ) * (3 : ℤ) ^ L < (2 : ℤ) ^ T * (∑ j : Fin M, |v j|) := by
    have hA_abs : |A| = (d : ℤ) * (q : ℤ) := by
      rw [hA_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), Int.abs_eq_natAbs A']
    have h2kq_le : (2 : ℤ) ^ k * (q : ℤ) ≤ |A| := by
      rw [hA_abs, show (d : ℤ) = (2 : ℤ) ^ k * (d_odd : ℤ) by exact_mod_cast hd_eq]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd_odd_pos)) (Nat.cast_nonneg q)
    have hmul : (2 : ℤ) ^ k * ((q : ℤ) * (3 : ℤ) ^ L) <
        (2 : ℤ) ^ k * ((2 : ℤ) ^ T * (∑ j : Fin M, |v j|)) := by
      calc (2 : ℤ) ^ k * ((q : ℤ) * (3 : ℤ) ^ L)
          = (3 : ℤ) ^ L * ((2 : ℤ) ^ k * (q : ℤ)) := by ring
        _ ≤ (3 : ℤ) ^ L * |A| := mul_le_mul_of_nonneg_left h2kq_le (by positivity)
        _ < (2 : ℤ) ^ N * (∑ j : Fin M, |v j|) := hcoll
        _ = (2 : ℤ) ^ k * ((2 : ℤ) ^ T * (∑ j : Fin M, |v j|)) := by
            rw [show N = k + T by omega, pow_add]; ring
    exact lt_of_mul_lt_mul_left hmul (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ k)
  have h3L_lt : (3 : ℤ) ^ L < (2 : ℤ) ^ T * (∑ j : Fin M, |v j|) := by
    have hq1_Z : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq_ge1
    have h1 : (3 : ℤ) ^ L ≤ (q : ℤ) * (3 : ℤ) ^ L := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1_Z (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ L)
    exact lt_of_le_of_lt h1 hq_bound
  have hp_bound : |p| * (3 : ℤ) ^ L < 2 * (2 : ℤ) ^ T * (∑ j : Fin M, |v j|) := by
    have hp_abs : |p| = |B'| := by dsimp only [p]; split_ifs <;> simp
    have hB_abs : |B| = (d : ℤ) * |p| := by
      rw [hB_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), hp_abs]
    have h2kp_le : (2 : ℤ) ^ k * |p| ≤ |B| := by
      rw [hB_abs, show (d : ℤ) = (2 : ℤ) ^ k * (d_odd : ℤ) by exact_mod_cast hd_eq]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd_odd_pos)) (abs_nonneg p)
    have hB_R_lt : |(B : ℝ)| * (3 : ℝ) ^ L < 2 * (2 : ℝ) ^ N * (∑ j : Fin M, |(v j : ℝ)|) := by
      let cN : ℝ := tailRem ε N 0
      have hcN_nn : 0 ≤ cN := tailRem_nonneg ε N 0
      have hcN_lt1 : cN < 1 := tailRem_lt_one ε heps N 0
      have htri : |(B : ℝ)| ≤ |(B : ℝ) - cN * (A : ℝ)| + cN * |(A : ℝ)| := by
        have h1 := abs_add_le ((B : ℝ) - cN * (A : ℝ)) (cN * (A : ℝ))
        rw [sub_add_cancel, abs_mul, abs_of_nonneg hcN_nn] at h1
        exact h1
      have hcA_le : cN * |(A : ℝ)| ≤ |(A : ℝ)| :=
        mul_le_of_le_one_left (abs_nonneg _) (le_of_lt hcN_lt1)
      have hcollR : (3 : ℝ) ^ L * |(A : ℝ)| < (2 : ℝ) ^ N * (∑ j : Fin M, |(v j : ℝ)|) := by
        exact_mod_cast hcoll
      have h3L_pos : (0 : ℝ) < (3 : ℝ) ^ L := by positivity
      have happrox_mul : |(B : ℝ) - cN * (A : ℝ)| * (3 : ℝ) ^ L <
          (2 : ℝ) ^ N * (∑ j : Fin M, |(v j : ℝ)|) := by
        have hm := mul_lt_mul_of_pos_right happrox h3L_pos
        have hrew : ((2 : ℝ) ^ N / (3 : ℝ) ^ L) * (∑ j : Fin M, |(v j : ℝ)|) * (3 : ℝ) ^ L =
            (2 : ℝ) ^ N * (∑ j : Fin M, |(v j : ℝ)|) := by
          field_simp [ne_of_gt h3L_pos]
        linarith
      nlinarith
    have hB_Z_lt : |B| * (3 : ℤ) ^ L < 2 * (2 : ℤ) ^ N * (∑ j : Fin M, |v j|) := by
      exact_mod_cast hB_R_lt
    have hmul : (2 : ℤ) ^ k * (|p| * (3 : ℤ) ^ L) <
        (2 : ℤ) ^ k * (2 * (2 : ℤ) ^ T * (∑ j : Fin M, |v j|)) := by
      calc (2 : ℤ) ^ k * (|p| * (3 : ℤ) ^ L)
          = ((2 : ℤ) ^ k * |p|) * (3 : ℤ) ^ L := by ring
        _ ≤ |B| * (3 : ℤ) ^ L := mul_le_mul_of_nonneg_right h2kp_le (by positivity)
        _ < 2 * (2 : ℤ) ^ N * (∑ j : Fin M, |v j|) := hB_Z_lt
        _ = (2 : ℤ) ^ k * (2 * (2 : ℤ) ^ T * (∑ j : Fin M, |v j|)) := by
            rw [show N = k + T by omega, pow_add]; ring
    exact lt_of_mul_lt_mul_left hmul (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ k)
  exact ⟨q, p, T, a, hq_odd, hq_ge1, hgcd_pq, by omega, by omega, ha0, ha_rec, h2T_Y,
    h3L_lt, hq_bound, hp_bound⟩

/-- **Theorem 3.1 — Universal 2-Way Dichotomy (`universal_two_way_dichotomy`):**
Given `1 ≤ L < M`, `1 ≤ S`, `ε_t ≤ 1`, row sums `≤ S`, `S ^ L < (B + 1) ^ (M - L)`, and
`M * B ≤ 3 ^ L`:
- **Branch 1:** Every positive `3/2`-orbit `(y, ε)` (`1 ≤ y 0`) satisfies explicit `ℓ_2` and `ℓ_1`
  seed lower bounds; OR
- **Branch 2:** There exists a reduced `ℤ_{(2)}`-rational orbit `(q, p, T, a)` agreeing bit-for-bit
  with `ε` on `[0, T)` (`1 ≤ T ≤ L + M - 1`) with `2^T ∣ (3^T * p + q * Yseq ε T)`,
  `3^L < 2^T * (M * B)`, `q * 3^L < 2^T * (M * B)`, and `|p| * 3^L < 2 * 2^T * (M * B)`. -/
theorem universal_two_way_dichotomy (ε : ℕ → ℕ) (L M S B : ℕ)
    (hL : 1 ≤ L) (hLM : L < M) (hS : 1 ≤ S)
    (heps : ∀ t, ε t ≤ 1)
    (hrow : ∀ m < L, ∑ j : Fin M, ε (m + j.1) ≤ S)
    (hsiegel : S ^ L < (B + 1) ^ (M - L))
    (hnorm_bound : (M : ℤ) * (B : ℤ) ≤ (3 : ℤ) ^ L) :
    (∀ y : ℕ → ℕ, (∀ t, 2 * y (t + 1) = 3 * y t + ε t) → 1 ≤ y 0 →
      5 * (2 : ℝ) ^ (2 * L) <
        9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) * (M : ℝ) * (B : ℝ) ^ 2 ∧
      (2 : ℝ) ^ L <
        ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) * (M : ℝ) * (B : ℝ)) ∨
    (∃ (q : ℕ) (p : ℤ) (T : ℕ) (a : ℕ → ℤ),
      Odd q ∧ 1 ≤ q ∧ Int.gcd p q = 1 ∧
      1 ≤ T ∧ T ≤ L + M - 1 ∧
      a 0 = p ∧
      (∀ t < T, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) ∧
      (2 : ℤ) ^ T ∣ (3 ^ T * p + (q : ℤ) * Yseq ε T) ∧
      (3 : ℤ) ^ L < (2 : ℤ) ^ T * ((M : ℤ) * (B : ℤ)) ∧
      (q : ℤ) * (3 : ℤ) ^ L < (2 : ℤ) ^ T * ((M : ℤ) * (B : ℤ)) ∧
      |p| * (3 : ℤ) ^ L < 2 * (2 : ℤ) ^ T * ((M : ℤ) * (B : ℤ))) := by
  obtain ⟨v, hv_ne, hv_ker, hl2, hl1, havoid⟩ :=
    exists_l2_shortest_kernel_vector ε L M S B hL hLM hS hrow hsiegel
  by_cases hdom : (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |v j|) ≤ (3 : ℤ) ^ L * |A_int v|
  · left
    intro y hrec hy0
    obtain ⟨h1, h2⟩ := one_dim_positivity_exclusions y ε L M (by omega) hrec heps hy0 v hv_ne hv_ker hdom
    have hl2_R : ∑ j : Fin M, (v j : ℝ) ^ 2 ≤ (M : ℝ) * (B : ℝ) ^ 2 := by exact_mod_cast hl2
    have hl1_R : ∑ j : Fin M, |(v j : ℝ)| ≤ (M : ℝ) * (B : ℝ) := by exact_mod_cast hl1
    refine ⟨?_, ?_⟩
    · have hc_nn : (0 : ℝ) ≤ 9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hl2_R hc_nn
      linarith
    · have hc_nn : (0 : ℝ) ≤ ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hl1_R hc_nn
      linarith
  · right
    push Not at hdom
    have hv_norm_le : (∑ j : Fin M, |v j|) ≤ (3 : ℤ) ^ L := le_trans hl1 hnorm_bound
    obtain ⟨q, p, T, a, hq_odd, hq_ge1, hgcd, hT1, hTM, ha0, ha_rec, hdvd, h3L, hq_b, hp_b⟩ :=
      single_collapsing_extract_local ε L M (by omega) heps v hv_ker havoid hdom hv_norm_le
    have h2T_nn : (0 : ℤ) ≤ (2 : ℤ) ^ T := by positivity
    refine ⟨q, p, T, a, hq_odd, hq_ge1, hgcd, hT1, hTM, ha0, ha_rec, hdvd, ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le h3L (mul_le_mul_of_nonneg_left hl1 h2T_nn)
    · exact lt_of_lt_of_le hq_b (mul_le_mul_of_nonneg_left hl1 h2T_nn)
    · exact lt_of_lt_of_le hp_b (by nlinarith)

/-- **Theorem 3.2a — Distinct-Rational Seed Exclusion (`dichotomy_distinct_rational_seed_exclusion`):**
If `(q, p, T)` satisfies the Branch-2 bounds and `(q₀, p₀, a₀)` (`1 ≤ q₀`) is any `ℤ_{(2)}`-rational
orbit agreeing with `ε` on `[0, T)` with `q * p₀ ≠ q₀ * p`, then
`3^L < (M * B) * (|p₀| + 2 * q₀)`. -/
theorem dichotomy_distinct_rational_seed_exclusion (ε : ℕ → ℕ) (L M B q T q₀ : ℕ)
    (p p₀ : ℤ) (a₀ : ℕ → ℤ) (hq₀ : 1 ≤ q₀)
    (ha₀0 : a₀ 0 = p₀)
    (hrec₀ : ∀ t < T, 2 * a₀ (t + 1) = 3 * a₀ t + (q₀ : ℤ) * (ε t : ℤ))
    (hdvd : (2 : ℤ) ^ T ∣ (3 ^ T * p + (q : ℤ) * Yseq ε T))
    (hq_bound : (q : ℤ) * (3 : ℤ) ^ L < (2 : ℤ) ^ T * ((M : ℤ) * (B : ℤ)))
    (hp_bound : |p| * (3 : ℤ) ^ L < 2 * (2 : ℤ) ^ T * ((M : ℤ) * (B : ℤ)))
    (hne : (q : ℤ) * p₀ ≠ (q₀ : ℤ) * p) :
    (3 : ℤ) ^ L < ((M : ℤ) * (B : ℤ)) * (|p₀| + 2 * (q₀ : ℤ)) := by
  have hcf := rational_orbit_closed_form a₀ ε q₀ T hrec₀ T le_rfl
  rw [ha₀0] at hcf
  have hdvd₀ : (2 : ℤ) ^ T ∣ (3 ^ T * p₀ + (q₀ : ℤ) * Yseq ε T) := ⟨a₀ T, hcf.symm⟩
  have hcomb : (3 : ℤ) ^ T * ((q : ℤ) * p₀ - (q₀ : ℤ) * p) =
      (q : ℤ) * (3 ^ T * p₀ + (q₀ : ℤ) * Yseq ε T) -
      (q₀ : ℤ) * (3 ^ T * p + (q : ℤ) * Yseq ε T) := by ring
  have hdvd_3diff : (2 : ℤ) ^ T ∣ (3 : ℤ) ^ T * ((q : ℤ) * p₀ - (q₀ : ℤ) * p) := by
    rw [hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd₀ _) (dvd_mul_of_dvd_right hdvd _)
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  have hdvd_diff : (2 : ℤ) ^ T ∣ ((q : ℤ) * p₀ - (q₀ : ℤ) * p) :=
    ((h23.pow_left (m := T)).pow_right (n := T)).dvd_of_dvd_mul_left hdvd_3diff
  have h2T_le : (2 : ℤ) ^ T ≤ (q : ℤ) * |p₀| + (q₀ : ℤ) * |p| := by
    have h1 : (2 : ℤ) ^ T ≤ |(q : ℤ) * p₀ - (q₀ : ℤ) * p| :=
      Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) (dvd_abs_of_dvd hdvd_diff)
    have h2 : |(q : ℤ) * p₀ - (q₀ : ℤ) * p| ≤ |(q : ℤ) * p₀| + |(q₀ : ℤ) * p| := abs_sub _ _
    have hq_abs : |(q : ℤ)| = (q : ℤ) := abs_of_nonneg (Nat.cast_nonneg q)
    have hq₀_abs : |(q₀ : ℤ)| = (q₀ : ℤ) := abs_of_nonneg (Nat.cast_nonneg q₀)
    rw [abs_mul, abs_mul, hq_abs, hq₀_abs] at h2
    linarith
  have hmul : (2 : ℤ) ^ T * (3 : ℤ) ^ L <
      (2 : ℤ) ^ T * (((M : ℤ) * (B : ℤ)) * (|p₀| + 2 * (q₀ : ℤ))) := by
    have h1 : (2 : ℤ) ^ T * (3 : ℤ) ^ L ≤
        ((q : ℤ) * (3 : ℤ) ^ L) * |p₀| + (q₀ : ℤ) * (|p| * (3 : ℤ) ^ L) := by
      have hm := mul_le_mul_of_nonneg_right h2T_le (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ L)
      linarith
    have h2 : ((q : ℤ) * (3 : ℤ) ^ L) * |p₀| ≤ ((2 : ℤ) ^ T * ((M : ℤ) * (B : ℤ))) * |p₀| :=
      mul_le_mul_of_nonneg_right (le_of_lt hq_bound) (abs_nonneg p₀)
    have h3 : (q₀ : ℤ) * (|p| * (3 : ℤ) ^ L) <
        (q₀ : ℤ) * (2 * (2 : ℤ) ^ T * ((M : ℤ) * (B : ℤ))) :=
      mul_lt_mul_of_pos_left hp_bound (by exact_mod_cast (by omega : 0 < q₀))
    linarith
  exact lt_of_mul_lt_mul_left hmul (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ T)

/-- **Theorem 3.2b — Integer-Orbit Corollary (`dichotomy_distinct_integer_seed_exclusion`):**
For any integer `3/2`-orbit `(y, ε)` on `[0, T)` with `q * y 0 ≠ p`:
`3^L < (M * B) * (y 0 + 2)`. -/
theorem dichotomy_distinct_integer_seed_exclusion (ε : ℕ → ℕ) (L M B q T : ℕ)
    (p : ℤ) (y : ℕ → ℕ)
    (hrec : ∀ t < T, 2 * y (t + 1) = 3 * y t + ε t)
    (hdvd : (2 : ℤ) ^ T ∣ (3 ^ T * p + (q : ℤ) * Yseq ε T))
    (hq_bound : (q : ℤ) * (3 : ℤ) ^ L < (2 : ℤ) ^ T * ((M : ℤ) * (B : ℤ)))
    (hp_bound : |p| * (3 : ℤ) ^ L < 2 * (2 : ℤ) ^ T * ((M : ℤ) * (B : ℤ)))
    (hne : (q : ℤ) * (y 0 : ℤ) ≠ p) :
    (3 : ℤ) ^ L < ((M : ℤ) * (B : ℤ)) * ((y 0 : ℤ) + 2) := by
  have h := dichotomy_distinct_rational_seed_exclusion ε L M B q T 1 p (y 0 : ℤ)
    (fun t => (y t : ℤ)) le_rfl rfl
    (fun t ht => by simpa using (by exact_mod_cast hrec t ht : 2 * (y (t + 1) : ℤ) = 3 * (y t : ℤ) + (ε t : ℤ)))
    hdvd hq_bound hp_bound (by simpa using hne)
  simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (y 0))] using h

/-- **Theorem 3.3 — Two-Scale Rational Orbit Stabilization (`rational_orbit_stabilization_of_two_scales`):**
If two scales `(L₁, M₁, B₁, q₁, p₁, T₁)` and `(L₂, M₂, B₂, q₂, p₂, T₂)` satisfy the Branch-2
bounds and `4 * (M₁ * B₁) * (M₂ * B₂) * 2^(max T₁ T₂) ≤ 3^(L₁ + L₂)`, then `q₁ = q₂ ∧ p₁ = p₂`. -/
theorem rational_orbit_stabilization_of_two_scales (ε : ℕ → ℕ)
    (L₁ M₁ B₁ q₁ T₁ L₂ M₂ B₂ q₂ T₂ : ℕ) (p₁ p₂ : ℤ)
    (hq₁ : 1 ≤ q₁) (hgcd₁ : Int.gcd p₁ q₁ = 1)
    (hdvd₁ : (2 : ℤ) ^ T₁ ∣ (3 ^ T₁ * p₁ + (q₁ : ℤ) * Yseq ε T₁))
    (hq₁_b : (q₁ : ℤ) * (3 : ℤ) ^ L₁ < (2 : ℤ) ^ T₁ * ((M₁ : ℤ) * (B₁ : ℤ)))
    (hp₁_b : |p₁| * (3 : ℤ) ^ L₁ < 2 * (2 : ℤ) ^ T₁ * ((M₁ : ℤ) * (B₁ : ℤ)))
    (hq₂ : 1 ≤ q₂) (hgcd₂ : Int.gcd p₂ q₂ = 1)
    (hdvd₂ : (2 : ℤ) ^ T₂ ∣ (3 ^ T₂ * p₂ + (q₂ : ℤ) * Yseq ε T₂))
    (hq₂_b : (q₂ : ℤ) * (3 : ℤ) ^ L₂ < (2 : ℤ) ^ T₂ * ((M₂ : ℤ) * (B₂ : ℤ)))
    (hp₂_b : |p₂| * (3 : ℤ) ^ L₂ < 2 * (2 : ℤ) ^ T₂ * ((M₂ : ℤ) * (B₂ : ℤ)))
    (hstab : 4 * ((M₁ : ℤ) * (B₁ : ℤ)) * ((M₂ : ℤ) * (B₂ : ℤ)) * (2 : ℤ) ^ (max T₁ T₂) ≤
      (3 : ℤ) ^ (L₁ + L₂)) :
    q₁ = q₂ ∧ p₁ = p₂ := by
  set T : ℕ := min T₁ T₂
  have hdvd₁T := dvd_two_pow_downward ε q₁ p₁ hdvd₁ T (min_le_left T₁ T₂)
  have hdvd₂T := dvd_two_pow_downward ε q₂ p₂ hdvd₂ T (min_le_right T₁ T₂)
  have hcomb : (3 : ℤ) ^ T * ((q₁ : ℤ) * p₂ - (q₂ : ℤ) * p₁) =
      (q₁ : ℤ) * (3 ^ T * p₂ + (q₂ : ℤ) * Yseq ε T) -
      (q₂ : ℤ) * (3 ^ T * p₁ + (q₁ : ℤ) * Yseq ε T) := by ring
  have hdvd_3diff : (2 : ℤ) ^ T ∣ (3 : ℤ) ^ T * ((q₁ : ℤ) * p₂ - (q₂ : ℤ) * p₁) := by
    rw [hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd₂T _) (dvd_mul_of_dvd_right hdvd₁T _)
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  have hdvd_diff : (2 : ℤ) ^ T ∣ ((q₁ : ℤ) * p₂ - (q₂ : ℤ) * p₁) :=
    ((h23.pow_left (m := T)).pow_right (n := T)).dvd_of_dvd_mul_left hdvd_3diff
  have heq_cross : (q₁ : ℤ) * p₂ = (q₂ : ℤ) * p₁ := by
    by_contra hne
    have h2T_le : (2 : ℤ) ^ T ≤ (q₁ : ℤ) * |p₂| + (q₂ : ℤ) * |p₁| := by
      have h1 : (2 : ℤ) ^ T ≤ |(q₁ : ℤ) * p₂ - (q₂ : ℤ) * p₁| :=
        Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) (dvd_abs_of_dvd hdvd_diff)
      have h2 : |(q₁ : ℤ) * p₂ - (q₂ : ℤ) * p₁| ≤ |(q₁ : ℤ) * p₂| + |(q₂ : ℤ) * p₁| := abs_sub _ _
      have hq₁_abs : |(q₁ : ℤ)| = (q₁ : ℤ) := abs_of_nonneg (Nat.cast_nonneg q₁)
      have hq₂_abs : |(q₂ : ℤ)| = (q₂ : ℤ) := abs_of_nonneg (Nat.cast_nonneg q₂)
      rw [abs_mul, abs_mul, hq₁_abs, hq₂_abs] at h2
      linarith
    have hterm1 : ((q₁ : ℤ) * (3 : ℤ) ^ L₁) * (|p₂| * (3 : ℤ) ^ L₂) <
        ((2 : ℤ) ^ T₁ * ((M₁ : ℤ) * (B₁ : ℤ))) * (2 * (2 : ℤ) ^ T₂ * ((M₂ : ℤ) * (B₂ : ℤ))) := by
      have hq1_pos : (0 : ℤ) < (q₁ : ℤ) * (3 : ℤ) ^ L₁ := by
        exact mul_pos (by exact_mod_cast (by omega : 0 < q₁)) (by positivity)
      have h2_pos : (0 : ℤ) < 2 * (2 : ℤ) ^ T₂ * ((M₂ : ℤ) * (B₂ : ℤ)) :=
        lt_of_le_of_lt (mul_nonneg (abs_nonneg p₂) (by positivity)) hp₂_b
      exact mul_lt_mul'' hq₁_b hp₂_b (le_of_lt hq1_pos) (mul_nonneg (abs_nonneg p₂) (by positivity))
    have hterm2 : ((q₂ : ℤ) * (3 : ℤ) ^ L₂) * (|p₁| * (3 : ℤ) ^ L₁) <
        ((2 : ℤ) ^ T₂ * ((M₂ : ℤ) * (B₂ : ℤ))) * (2 * (2 : ℤ) ^ T₁ * ((M₁ : ℤ) * (B₁ : ℤ))) := by
      have hq2_pos : (0 : ℤ) < (q₂ : ℤ) * (3 : ℤ) ^ L₂ := by
        exact mul_pos (by exact_mod_cast (by omega : 0 < q₂)) (by positivity)
      exact mul_lt_mul'' hq₂_b hp₁_b (le_of_lt hq2_pos) (mul_nonneg (abs_nonneg p₁) (by positivity))
    have hsum_lt : (2 : ℤ) ^ T * (3 : ℤ) ^ (L₁ + L₂) <
        (2 : ℤ) ^ T * (4 * ((M₁ : ℤ) * (B₁ : ℤ)) * ((M₂ : ℤ) * (B₂ : ℤ)) * (2 : ℤ) ^ (max T₁ T₂)) := by
      have hpow3 : (3 : ℤ) ^ (L₁ + L₂) = (3 : ℤ) ^ L₁ * (3 : ℤ) ^ L₂ := pow_add 3 L₁ L₂
      have hpow2 : (2 : ℤ) ^ T * (2 : ℤ) ^ (max T₁ T₂) = (2 : ℤ) ^ T₁ * (2 : ℤ) ^ T₂ := by
        rw [← pow_add, ← pow_add, min_add_max]
      have h1 : (2 : ℤ) ^ T * ((3 : ℤ) ^ L₁ * (3 : ℤ) ^ L₂) ≤
          ((q₁ : ℤ) * (3 : ℤ) ^ L₁) * (|p₂| * (3 : ℤ) ^ L₂) +
          ((q₂ : ℤ) * (3 : ℤ) ^ L₂) * (|p₁| * (3 : ℤ) ^ L₁) := by
        have hm := mul_le_mul_of_nonneg_right h2T_le
          (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ L₁ * (3 : ℤ) ^ L₂)
        linarith
      rw [hpow3]
      calc (2 : ℤ) ^ T * ((3 : ℤ) ^ L₁ * (3 : ℤ) ^ L₂)
          < ((2 : ℤ) ^ T₁ * ((M₁ : ℤ) * (B₁ : ℤ))) * (2 * (2 : ℤ) ^ T₂ * ((M₂ : ℤ) * (B₂ : ℤ))) +
            ((2 : ℤ) ^ T₂ * ((M₂ : ℤ) * (B₂ : ℤ))) * (2 * (2 : ℤ) ^ T₁ * ((M₁ : ℤ) * (B₁ : ℤ))) := by
            linarith
        _ = 4 * ((M₁ : ℤ) * (B₁ : ℤ)) * ((M₂ : ℤ) * (B₂ : ℤ)) * ((2 : ℤ) ^ T₁ * (2 : ℤ) ^ T₂) := by
            ring
        _ = (2 : ℤ) ^ T * (4 * ((M₁ : ℤ) * (B₁ : ℤ)) * ((M₂ : ℤ) * (B₂ : ℤ)) * (2 : ℤ) ^ (max T₁ T₂)) := by
            rw [← hpow2]; ring
    have hlt := lt_of_mul_lt_mul_left hsum_lt (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ T)
    linarith
  have hq_eq : q₁ = q₂ := by
    have hcop₁ : Nat.Coprime q₁ p₁.natAbs := by
      rw [Nat.Coprime, Nat.gcd_comm]; exact hgcd₁
    have hcop₂ : Nat.Coprime q₂ p₂.natAbs := by
      rw [Nat.Coprime, Nat.gcd_comm]; exact hgcd₂
    have hnat_eq : q₁ * p₂.natAbs = q₂ * p₁.natAbs := by
      have habs := congrArg Int.natAbs heq_cross
      simpa [Int.natAbs_mul] using habs
    have h12 : q₁ ∣ q₂ := hcop₁.dvd_of_dvd_mul_right ⟨p₂.natAbs, hnat_eq.symm⟩
    have h21 : q₂ ∣ q₁ := hcop₂.dvd_of_dvd_mul_right ⟨p₁.natAbs, hnat_eq⟩
    exact Nat.dvd_antisymm h12 h21
  refine ⟨hq_eq, ?_⟩
  subst hq_eq
  exact (mul_left_cancel₀ (by exact_mod_cast (by omega : q₁ ≠ 0)) heq_cross).symm

/-! ## Section 4: Unconditional Lifts to `ℤ_{(2)}`-Rational Orbits -/

/-- **Theorem 4.1 — Wide-Hankel Row-Space Exclusion for `ℤ_{(2)}`-Rational Orbits
(`wide_hankel_rational_orbit_not_in_rowspace`):**
Finite-horizon (`∀ t < M - 1`), zero-positivity exclusion: for any `1 ≤ q`, `2 ≤ M`, and
`a : ℕ → ℤ` with `∀ t < M - 1, 2 * a (t + 1) = 3 * a t + q * ε t`, if `W_{L+1, M-1}` has
linearly independent rows over `ℚ`, then `(a 0, ..., a (M - 1)) ∉ RowSpace_ℚ(W_{L, M})`. -/
theorem wide_hankel_rational_orbit_not_in_rowspace (a : ℕ → ℤ) (ε : ℕ → ℕ) (q L M : ℕ)
    (hq : 1 ≤ q) (hM : 2 ≤ M)
    (hrec : ∀ t < M - 1, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (hind_wide : LinearIndependent ℚ
      (fun i : Fin (L + 1) => fun j : Fin (M - 1) => (ε (i.1 + j.1) : ℚ))) :
    (fun j : Fin M => (a j.1 : ℚ)) ∉
      Submodule.span ℚ (Set.range (fun i : Fin L => fun j : Fin M => (ε (i.1 + j.1) : ℚ))) := by
  intro hmem
  obtain ⟨c_supp, hc_eq⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hmem
  let c : Fin L → ℚ := fun i => c_supp i
  have ha_eq : ∀ j : Fin M, (a j.1 : ℚ) = ∑ i : Fin L, c i * (ε (i.1 + j.1) : ℚ) := by
    intro j
    have hj := congr_fun hc_eq.symm j
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [hj]
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    simp [Finsupp.notMem_support_iff.mp hi]
  let c_ext : ℕ → ℚ := fun k => if h : k < L then c ⟨k, h⟩ else 0
  let d : Fin (L + 1) → ℚ := fun k =>
    (if k.1 = 0 then (-(q : ℚ)) else 2 * c_ext (k.1 - 1)) - 3 * c_ext k.1
  have hd_zero : ∀ k : Fin (L + 1), d k = 0 := by
    apply Fintype.linearIndependent_iff.mp hind_wide d
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hsplit : ∑ k : Fin (L + 1), d k * (ε (k.1 + j.1) : ℚ) =
        (∑ k : Fin (L + 1), (if k.1 = 0 then (-(q : ℚ)) else 2 * c_ext (k.1 - 1)) * (ε (k.1 + j.1) : ℚ)) -
        (∑ k : Fin (L + 1), (3 * c_ext k.1) * (ε (k.1 + j.1) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by dsimp only [d]; ring)
    rw [hsplit]
    have hsum1 : ∑ k : Fin (L + 1),
        (if k.1 = 0 then (-(q : ℚ)) else 2 * c_ext (k.1 - 1)) * (ε (k.1 + j.1) : ℚ) =
        -(q : ℚ) * (ε j.1 : ℚ) + 2 * (a (j.1 + 1) : ℚ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ,
        Nat.succ_ne_zero, Nat.add_sub_cancel]
      have ha1 : (a (j.1 + 1) : ℚ) = ∑ i : Fin L, c i * (ε (i.1 + (j.1 + 1)) : ℚ) :=
        ha_eq ⟨j.1 + 1, by omega⟩
      rw [ha1, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hce : c_ext i.1 = c i := by simp only [c_ext, i.2, ↓reduceDIte]
      have hidx : i.1 + 1 + j.1 = i.1 + (j.1 + 1) := by omega
      rw [hce, hidx]; ring
    have hsum2 : ∑ k : Fin (L + 1), (3 * c_ext k.1) * (ε (k.1 + j.1) : ℚ) =
        3 * (a j.1 : ℚ) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : c_ext L = 0 := by simp only [c_ext, lt_irrefl, ↓reduceDIte]
      simp only [Fin.val_last, hlast, mul_zero, zero_mul, add_zero, Fin.val_castSucc]
      have ha0 : (a j.1 : ℚ) = ∑ i : Fin L, c i * (ε (i.1 + j.1) : ℚ) :=
        ha_eq ⟨j.1, by omega⟩
      rw [ha0, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hce : c_ext i.1 = c i := by simp only [c_ext, i.2, ↓reduceDIte]
      rw [hce]; ring
    rw [hsum1, hsum2]
    have hr : (2 : ℚ) * (a (j.1 + 1) : ℚ) = 3 * (a j.1 : ℚ) + (q : ℚ) * (ε j.1 : ℚ) := by
      exact_mod_cast hrec j.1 j.2
    linarith
  have hc_ext_zero : ∀ t ≤ L, c_ext (L - t) = 0 := by
    intro t
    induction t with
    | zero => intro _; simp only [Nat.sub_zero, c_ext, lt_irrefl, ↓reduceDIte]
    | succ m ih =>
      intro hm
      have hih : c_ext (L - m) = 0 := ih (by omega)
      have hdk : d ⟨L - m, by omega⟩ = 0 := hd_zero ⟨L - m, by omega⟩
      have hne0 : L - m ≠ 0 := by omega
      dsimp only [d] at hdk
      simp only [hne0, ↓reduceIte, hih, mul_zero, sub_zero] at hdk
      rw [show L - m - 1 = L - (m + 1) by omega] at hdk
      linarith
  have hc0 : c_ext 0 = 0 := by simpa using hc_ext_zero L le_rfl
  have hd0 : d ⟨0, Nat.succ_pos L⟩ = 0 := hd_zero ⟨0, Nat.succ_pos L⟩
  dsimp only [d] at hd0
  simp only [↓reduceIte, hc0, mul_zero, sub_zero, neg_eq_zero] at hd0
  have hq0 : q = 0 := by exact_mod_cast hd0
  omega

-- Standalone Gram-determinant helpers (adapted from Module #52 for `a : ℕ → ℤ`)

private lemma gram_posDef_of_linearIndependent {d M : ℕ} (B : Matrix (Fin d) (Fin M) ℝ)
    (hind : LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => B i j)) :
    (B * Bᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i k; simp [Matrix.mul_apply, mul_comm]
  · intro x hx
    have hsum : dotProduct (star x) ((B * Bᵀ) *ᵥ x) =
        ∑ j : Fin M, (∑ i : Fin d, x i * B i j) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ i : Fin d, x i * ∑ k : Fin d, (∑ j : Fin M, B i j * B k j) * x k
          = ∑ j : Fin M, ∑ i : Fin d, ∑ k : Fin d, x i * B i j * (x k * B k j) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ =>
              Finset.sum_congr rfl (fun k _ => by ring)))
        _ = ∑ j : Fin M, ∑ i : Fin d, x i * B i j * (∑ k : Fin d, x k * B k j) := by
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
            rw [← Finset.mul_sum]
        _ = ∑ j : Fin M, (∑ i : Fin d, x i * B i j) ^ 2 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [sq, Finset.sum_mul]
    rw [hsum]
    have hne : (fun j : Fin M => ∑ i : Fin d, x i * B i j) ≠ 0 := by
      intro h0
      exact hx (funext (Fintype.linearIndependent_iff.mp hind x (by
        ext j; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun h0 j)))
    obtain ⟨j0, hj0⟩ : ∃ j : Fin M, ∑ i : Fin d, x i * B i j ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j0, Finset.mem_univ _, sq_pos_of_ne_zero hj0⟩

private lemma unimodular_Z0_reduction_int (a : ℕ → ℤ) (ε : ℕ → ℕ) (L M d : ℕ) (hd : 1 ≤ d)
    (B : Matrix (Fin d) (Fin M) ℤ)
    (hind : LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B i j : ℝ)))
    (hker : ∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B k j = 0)
    (hZ0_ne : ∃ k : Fin d, ∑ j : Fin M, a j.1 * B k j ≠ 0) :
    ∃ B' : Matrix (Fin d) (Fin M) ℤ,
      Matrix.det (B' * B'ᵀ) = Matrix.det (B * Bᵀ) ∧
      LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B' i j : ℝ)) ∧
      (∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B' k j = 0) ∧
      (∀ i : Fin d, i.1 + 1 < d → ∑ j : Fin M, a j.1 * B' i j = 0) ∧
      ∑ j : Fin M, a j.1 * B' ⟨d - 1, by omega⟩ j ≠ 0 := by
  suffices hmain : ∀ N : ℕ, ∀ B : Matrix (Fin d) (Fin M) ℤ,
      (∑ i : Fin d, (∑ j : Fin M, a j.1 * B i j).natAbs) = N →
      LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B i j : ℝ)) →
      (∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B k j = 0) →
      (∃ k : Fin d, ∑ j : Fin M, a j.1 * B k j ≠ 0) →
      ∃ B' : Matrix (Fin d) (Fin M) ℤ,
        Matrix.det (B' * B'ᵀ) = Matrix.det (B * Bᵀ) ∧
        LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B' i j : ℝ)) ∧
        (∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B' k j = 0) ∧
        (∀ i : Fin d, i.1 + 1 < d → ∑ j : Fin M, a j.1 * B' i j = 0) ∧
        ∑ j : Fin M, a j.1 * B' ⟨d - 1, by omega⟩ j ≠ 0 from
    hmain _ B rfl hind hker hZ0_ne
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro B hN hind hker hZ0_ne
    let z : Fin d → ℤ := fun i => ∑ j : Fin M, a j.1 * B i j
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
        · rw [hkj]; simp only [↓reduceIte]; congr 1
          rw [Finset.sum_eq_single i]
          · simp [Matrix.single]
          · intro l _ hl; simp [Matrix.single, hl.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hkj, ↓reduceIte]
          rw [Finset.sum_eq_zero (fun x _ => by simp [Matrix.single, Ne.symm hkj]), add_zero]
      have hdet1 : Matrix.det (B1 * B1ᵀ) = Matrix.det (B * Bᵀ) := by
        have hEq : B1 * B1ᵀ = E * (B * Bᵀ) * Eᵀ := by
          dsimp only [B1]; rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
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
          have h1 : ∀ k : Fin d, c k * (B1 k col : ℝ) =
              c k * (B k col : ℝ) + (if k = j then (s : ℝ) * c j * (B i col : ℝ) else 0) := by
            intro k; rw [hB1_row k col]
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
        have hzero := Fintype.linearIndependent_iff.mp hind _ hc'
        intro k
        by_cases hki : k = i
        · rw [hki]
          have hj0' := hzero j; simp only [hne.symm, ↓reduceIte] at hj0'
          have hi0' := hzero i; simp only [↓reduceIte, hj0', mul_zero, add_zero] at hi0'
          exact hi0'
        · simpa [hki] using hzero k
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
        · exact (Finset.sum_congr rfl (fun col _ => by rw [hB1_row k col]; simp [hkj])).trans
            (hker k m hm)
      have hz1 : ∀ k : Fin d, ∑ col : Fin M, a col.1 * B1 k col =
          if k = j then z j + s * z i else z k := by
        intro k
        by_cases hkj : k = j
        · rw [hkj]; simp only [↓reduceIte]
          calc ∑ col : Fin M, a col.1 * B1 j col
              = ∑ col : Fin M, (a col.1 * B j col + s * (a col.1 * B i col)) :=
                Finset.sum_congr rfl (fun col _ => by rw [hB1_row j col]; simp; ring)
            _ = z j + s * z i := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        · simp only [hkj, ↓reduceIte]
          exact Finset.sum_congr rfl (fun col _ => by rw [hB1_row k col]; simp [hkj])
      have hdec : (z j + s * z i).natAbs < (z j).natAbs := by dsimp only [s]; split_ifs <;> omega
      have hN1_lt : (∑ k : Fin d, (∑ col : Fin M, a col.1 * B1 k col).natAbs) < N := by
        rw [← hN]
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
        · rw [hz1 k]
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte]; exact le_of_lt hdec
          · simp only [hkj, ↓reduceIte]; exact le_rfl
        · rw [hz1 j]; simp only [↓reduceIte]; exact hdec
      obtain ⟨B', hdet', hind', hker', hzero', hlast'⟩ :=
        ih _ hN1_lt B1 rfl hind1 hker1 ⟨i, by rw [hz1 i]; simp [hne, hi]⟩
      exact ⟨B', hdet'.trans hdet1, hind', hker', hzero', hlast'⟩
    · obtain ⟨i0, hi0⟩ := hZ0_ne
      have hunique : ∀ k : Fin d, k ≠ i0 → z k = 0 := fun k hk =>
        by_contra (fun hkne => htwo ⟨i0, k, hk.symm, hi0, hkne⟩)
      let last : Fin d := ⟨d - 1, by omega⟩
      let σ : Equiv.Perm (Fin d) := Equiv.swap i0 last
      let B' : Matrix (Fin d) (Fin M) ℤ := B.submatrix σ id
      have hdet' : Matrix.det (B' * B'ᵀ) = Matrix.det (B * Bᵀ) := by
        have hEq : B' * B'ᵀ = (B * Bᵀ).submatrix σ σ := by
          ext r c; simp [B', Matrix.mul_apply, Matrix.submatrix_apply]
        rw [hEq, Matrix.det_submatrix_equiv_self]
      refine ⟨B', hdet', hind.comp σ σ.injective, fun k m hm => hker (σ k) m hm, ?_, ?_⟩
      · intro k hk
        have hne_last : k ≠ last := fun heq => by have := congrArg Fin.val heq; dsimp only [last] at this; omega
        have hσ_ne : σ k ≠ i0 := fun h => hne_last (((Equiv.eq_symm_apply σ).mpr h).trans (by simp [σ]))
        exact hunique (σ k) hσ_ne
      · change z (σ last) ≠ 0; rw [show σ last = i0 by simp [σ]]; exact hi0

private lemma covolume_bound_of_reduced_int (a : ℕ → ℤ) (ε : ℕ → ℕ) (q L M d : ℕ) (hd : 1 ≤ d)
    (hrec : ∀ t < L + M - 1, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (B : Matrix (Fin d) (Fin M) ℤ)
    (hind : LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B i j : ℝ)))
    (hker : ∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B k j = 0)
    (hzero : ∀ i : Fin d, i.1 + 1 < d → ∑ j : Fin M, a j.1 * B i j = 0)
    (hlast : ∑ j : Fin M, a j.1 * B ⟨d - 1, by omega⟩ j ≠ 0) :
    (2 : ℝ) ^ (2 * L) ≤
      (∑ j : Fin M, (a j.1 : ℝ) ^ 2) * Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) := by
  set g : ℤ := ∑ j : Fin M, a j.1 * B ⟨d - 1, by omega⟩ j
  have hdvd : (2 : ℤ) ^ L ∣ g :=
    (kernel_Z_recurrence_and_dvd_int a ε q M L hrec (fun j => B ⟨d - 1, by omega⟩ j)
      (hker ⟨d - 1, by omega⟩)).2
  have hg2 : (2 : ℝ) ^ (2 * L) ≤ (g : ℝ) ^ 2 := by
    have h1 : (2 : ℤ) ^ L ≤ |g| := Int.le_of_dvd (abs_pos.mpr hlast) (dvd_abs_of_dvd hdvd)
    have h1_R : (2 : ℝ) ^ L ≤ |(g : ℝ)| := by exact_mod_cast h1
    have h2 := pow_le_pow_left₀ (by positivity) h1_R 2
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
  have hG0_det_pos : 0 < Matrix.det G0R := (gram_posDef_of_linearIndependent B0R hind0).det_pos
  have hG0_cast : Matrix.det G0R = ((Matrix.det G0 : ℤ) : ℝ) := by
    have hEq : G0R = G0.map (Int.cast : ℤ → ℝ) := by ext i k; simp [G0R, G0, B0R, Matrix.mul_apply]
    rw [hEq, det_map_intCast]
  have hG0_det_ge1 : (1 : ℝ) ≤ Matrix.det G0R := by
    have hpos_int : (0 : ℤ) < Matrix.det G0 := by exact_mod_cast (by linarith : (0 : ℝ) < ((Matrix.det G0 : ℤ) : ℝ))
    rw [hG0_cast]; exact_mod_cast (by omega : (1 : ℤ) ≤ Matrix.det G0)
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
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1]
    have hGc : G0R *ᵥ c = u := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G0R hG0_unit, Matrix.one_mulVec]
    rw [hGc, sub_self]
  have hv_perp_norm : ∑ j : Fin M, (v_perp j) ^ 2 = (∑ j : Fin M, (vR j) ^ 2) - u ⬝ᵥ c := by
    have h1 : ∑ j : Fin M, (v_perp j) ^ 2 =
        ∑ j : Fin M, vR j * v_perp j - ∑ i : Fin d', c i * (∑ j : Fin M, B0R i j * v_perp j) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have : v_perp j = vR j - ∑ i : Fin d', c i * B0R i j := rfl
      calc (v_perp j) ^ 2 = (vR j - ∑ i : Fin d', c i * B0R i j) * v_perp j := by rw [sq, ← this]
        _ = vR j * v_perp j - (∑ i : Fin d', c i * B0R i j) * v_perp j := by ring
        _ = vR j * v_perp j - ∑ i : Fin d', c i * (B0R i j * v_perp j) := by
            rw [Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl (fun i _ => by ring)
    have hzero_sum : ∑ i : Fin d', c i * (∑ j : Fin M, B0R i j * v_perp j) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hv_perp_orth i, mul_zero])
    rw [h1, hzero_sum, sub_zero]
    simp only [v_perp, mul_sub, Finset.sum_sub_distrib, sq]
    congr 1
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [u, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by ring)
  have hschur : Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) =
      Matrix.det G0R * (∑ j : Fin M, (v_perp j) ^ 2) := by
    let e : Fin (d' + 1) ≃ Fin d' ⊕ Fin 1 := (finSumFinEquiv (m := d') (n := 1)).symm
    let G_R : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ := (B * Bᵀ).map (Int.cast : ℤ → ℝ)
    rw [show Matrix.det G_R = Matrix.det (G_R.submatrix e.symm e.symm) by rw [Matrix.det_submatrix_equiv_self]]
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
        have hc : e.symm (Sum.inr c) = Fin.last d' := by fin_cases c; exact Fin.ext (by simp [e, finSumFinEquiv])
        simp [G_R, blk, u, B0R, B0, vR, v, hr, hc, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map]
      · have hr : e.symm (Sum.inr r) = Fin.last d' := by fin_cases r; exact Fin.ext (by simp [e, finSumFinEquiv])
        have hc : e.symm (Sum.inl c) = Fin.castSucc c := Fin.ext (by simp [e, finSumFinEquiv])
        simp [G_R, blk, u, B0R, B0, vR, v, hr, hc, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map, mul_comm]
      · have hr : e.symm (Sum.inr r) = Fin.last d' := by fin_cases r; exact Fin.ext (by simp [e, finSumFinEquiv])
        have hc : e.symm (Sum.inr c) = Fin.last d' := by fin_cases c; exact Fin.ext (by simp [e, finSumFinEquiv])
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
  have ha_vperp : ∑ j : Fin M, (a j.1 : ℝ) * v_perp j = (g : ℝ) := by
    have h1 : ∑ j : Fin M, (a j.1 : ℝ) * v_perp j =
        (∑ j : Fin M, (a j.1 : ℝ) * vR j) -
        ∑ i : Fin d', c i * (∑ j : Fin M, (a j.1 : ℝ) * B0R i j) := by
      simp only [v_perp, mul_sub, Finset.sum_sub_distrib]
      congr 1
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [h1]
    have hzero_a : ∑ i : Fin d', c i * (∑ j : Fin M, (a j.1 : ℝ) * B0R i j) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hi : ∑ j : Fin M, a j.1 * B (Fin.castSucc i) j = 0 := hzero (Fin.castSucc i) (Nat.succ_lt_succ i.2)
      have hi_R : ∑ j : Fin M, (a j.1 : ℝ) * B0R i j = 0 := by
        change ∑ j : Fin M, (a j.1 : ℝ) * (B (Fin.castSucc i) j : ℝ) = 0; exact_mod_cast hi
      rw [hi_R, mul_zero]
    rw [hzero_a, sub_zero]
    have hlast_eq : (⟨d' + 1 - 1, by omega⟩ : Fin (d' + 1)) = Fin.last d' := Fin.ext (by simp)
    dsimp only [g, vR, v]; rw [hlast_eq]; push_cast; rfl
  have hcs : (g : ℝ) ^ 2 ≤ (∑ j : Fin M, (a j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v_perp j) ^ 2) := by
    rw [← ha_vperp]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin M => (a j.1 : ℝ)) v_perp
  rw [hschur]
  have hprod_nn : 0 ≤ (∑ j : Fin M, (a j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v_perp j) ^ 2) :=
    mul_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  calc (2 : ℝ) ^ (2 * L)
      ≤ (g : ℝ) ^ 2 := hg2
    _ ≤ (∑ j : Fin M, (a j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v_perp j) ^ 2) := hcs
    _ = 1 * ((∑ j : Fin M, (a j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v_perp j) ^ 2)) := (one_mul _).symm
    _ ≤ Matrix.det G0R * ((∑ j : Fin M, (a j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v_perp j) ^ 2)) :=
        mul_le_mul_of_nonneg_right hG0_det_ge1 hprod_nn
    _ = (∑ j : Fin M, (a j.1 : ℝ) ^ 2) * (Matrix.det G0R * (∑ j : Fin M, (v_perp j) ^ 2)) := by ring

private lemma orthogonal_lattice_gram_det_le_local {d L M : ℕ} (hM : d + L = M)
    (B : Matrix (Fin d) (Fin M) ℤ) (W : Matrix (Fin L) (Fin M) ℤ) (C : Matrix (Fin L) (Fin M) ℤ)
    (horth : B * Wᵀ = 0)
    (hdetU : |Matrix.det (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
      Sum.elim (fun i => B i j) (fun i => C i j) r) ∘
        (finSumFinEquiv.trans (Equiv.cast (by rw [hM]))).symm)| = 1)
    (hdetB_pos : 0 < Matrix.det (B * Bᵀ)) (hdetW_pos : 0 < Matrix.det (W * Wᵀ)) :
    Matrix.det (B * Bᵀ) ≤ Matrix.det (W * Wᵀ) := by
  let e : Fin d ⊕ Fin L ≃ Fin M := finSumFinEquiv.trans (Equiv.cast (by rw [hM]))
  let U : Matrix (Fin d ⊕ Fin L) (Fin M) ℤ := Matrix.of (fun r j => Sum.elim (fun i => B i j) (fun i => C i j) r)
  let BW : Matrix (Fin d ⊕ Fin L) (Fin M) ℤ := Matrix.of (fun r j => Sum.elim (fun i => B i j) (fun i => W i j) r)
  let U' : Matrix (Fin d ⊕ Fin L) (Fin d ⊕ Fin L) ℤ := U.submatrix id e
  let BW' : Matrix (Fin d ⊕ Fin L) (Fin d ⊕ Fin L) ℤ := BW.submatrix id e
  have hU'_det_sq : (Matrix.det U') ^ 2 = 1 := by
    have hdet_eq : Matrix.det U' = Matrix.det (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
        Sum.elim (fun i => B i j) (fun i => C i j) r) ∘ e.symm) := by
      have h1 : (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
          Sum.elim (fun i => B i j) (fun i => C i j) r) ∘ e.symm) = U'.submatrix e.symm e.symm := by
        ext r c; change Sum.elim (fun i => B i c) (fun i => C i c) (e.symm r) = _; simp [U', U]
      rw [h1, Matrix.det_submatrix_equiv_self]
    rw [hdet_eq]
    nlinarith [sq_abs (Matrix.det (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
      Sum.elim (fun i => B i j) (fun i => C i j) r) ∘ e.symm))]
  have hprod1 : U' * BW'ᵀ = Matrix.fromBlocks (B * Bᵀ) 0 (C * Bᵀ) (C * Wᵀ) := by
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · simp only [U', BW', U, BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁]
      exact e.sum_comp (fun j => B r j * B c j)
    · simp only [U', BW', U, BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [e.sum_comp (fun j => B r j * W c j)]
      simpa [Matrix.mul_apply] using congr_fun (congr_fun horth r) c
    · simp only [U', BW', U, BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁]
      exact e.sum_comp (fun j => C r j * B c j)
    · simp only [U', BW', U, BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂]
      exact e.sum_comp (fun j => C r j * W c j)
  have hprod2 : BW' * BW'ᵀ = Matrix.fromBlocks (B * Bᵀ) 0 0 (W * Wᵀ) := by
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · simp only [BW', BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁]
      exact e.sum_comp (fun j => B r j * B c j)
    · simp only [BW', BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [e.sum_comp (fun j => B r j * W c j)]
      simpa [Matrix.mul_apply] using congr_fun (congr_fun horth r) c
    · simp only [BW', BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [e.sum_comp (fun j => W r j * B c j)]
      simpa [Matrix.mul_apply, mul_comm] using congr_fun (congr_fun horth c) r
    · simp only [BW', BW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂]
      exact e.sum_comp (fun j => W r j * W c j)
  have hdet1 : Matrix.det U' * Matrix.det BW' = Matrix.det (B * Bᵀ) * Matrix.det (C * Wᵀ) := by
    have h := congrArg Matrix.det hprod1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fromBlocks_zero₁₂] at h; exact h
  have hdet2 : (Matrix.det BW') ^ 2 = Matrix.det (B * Bᵀ) * Matrix.det (W * Wᵀ) := by
    have h := congrArg Matrix.det hprod2
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_fromBlocks_zero₁₂] at h; exact h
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
  have hCW_ne : Matrix.det (C * Wᵀ) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), mul_zero] at hmul_eq; linarith
  have hCW_sq : 1 ≤ (Matrix.det (C * Wᵀ)) ^ 2 := by
    nlinarith [Int.one_le_abs hCW_ne, sq_abs (Matrix.det (C * Wᵀ))]
  nlinarith

private lemma fin_val_equiv_cast {a b : ℕ} (h : a = b) (x : Fin a) :
    (Equiv.cast (congrArg Fin h) x).1 = x.1 := by subst h; rfl

private lemma unimodular_vec_reduce (n : ℕ) (hn : 1 ≤ n) (w : Fin n → ℤ) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ,
      |Matrix.det U| = 1 ∧ ∀ i : Fin n, i.1 + 1 < n → (U *ᵥ w) i = 0 := by
  suffices h : ∀ N : ℕ, ∀ w : Fin n → ℤ, (∑ k : Fin n, (w k).natAbs) = N →
      ∃ U : Matrix (Fin n) (Fin n) ℤ,
        |Matrix.det U| = 1 ∧ ∀ i : Fin n, i.1 + 1 < n → (U *ᵥ w) i = 0 from h _ w rfl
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
        rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct]
        by_cases hkj : k = j
        · rw [hkj]; simp only [↓reduceIte]; congr 1
          rw [Finset.sum_eq_single i]
          · simp [Matrix.single]
          · intro l _ hl; simp [Matrix.single, hl.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hkj, ↓reduceIte]
          rw [Finset.sum_eq_zero (fun x _ => by simp [Matrix.single, Ne.symm hkj]), add_zero]
      have hdec : (w j + s * w i).natAbs < (w j).natAbs := by dsimp only [s]; split_ifs <;> omega
      have hN1_lt : (∑ k : Fin n, (w1 k).natAbs) < N := by
        rw [← hN]
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
        · rw [hw1 k]; by_cases hkj : k = j <;> simp [hkj, le_of_lt hdec]
        · rw [hw1 j]; simp [hdec]
      obtain ⟨U1, hdet1, hzero1⟩ := ih _ hN1_lt w1 rfl
      exact ⟨U1 * E, by rw [Matrix.det_mul, hdetE, mul_one]; exact hdet1,
        fun k hk => by rw [← Matrix.mulVec_mulVec]; exact hzero1 k hk⟩
    · by_cases hall : ∀ k : Fin n, w k = 0
      · exact ⟨1, by simp, fun k _ => by rw [Matrix.one_mulVec]; exact hall k⟩
      · push Not at hall
        obtain ⟨i0, hi0⟩ := hall
        have hunique : ∀ k : Fin n, k ≠ i0 → w k = 0 := fun k hk =>
          by_contra (fun hkne => htwo ⟨i0, k, hk.symm, hi0, hkne⟩)
        let last : Fin n := ⟨n - 1, by omega⟩
        let σ : Equiv.Perm (Fin n) := Equiv.swap i0 last
        let U : Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix σ id
        have hdetU : |Matrix.det U| = 1 := by
          have h1 : Matrix.det U = (Equiv.Perm.sign σ : ℤ) := by
            simpa [U] using (Matrix.det_permute σ (1 : Matrix (Fin n) (Fin n) ℤ))
          rw [h1]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        refine ⟨U, hdetU, fun k hk => ?_⟩
        have hne_last : k ≠ last := fun heq => by have := congrArg Fin.val heq; dsimp only [last] at this; omega
        have hσ_ne : σ k ≠ i0 := fun h => hne_last (((Equiv.eq_symm_apply σ).mpr h).trans (by simp [σ]))
        have hmul : (U *ᵥ w) k = w (σ k) := by
          simp only [U, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
          rw [Finset.sum_eq_single (σ k)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hmul]; exact hunique (σ k) hσ_ne

private lemma exists_unimodular_left_kernel_basis (d : ℕ) :
    ∀ (L M : ℕ), d + L = M → ∀ (W : Matrix (Fin L) (Fin M) ℤ),
      ∃ U : Matrix (Fin M) (Fin M) ℤ,
        |Matrix.det U| = 1 ∧
        ∀ i : Fin M, i.1 < d → ∀ m : Fin L, ∑ j : Fin M, U i j * W m j = 0 := by
  intro L
  induction L with
  | zero => intro M hM W; exact ⟨1, by simp, fun _ _ m => Fin.elim0 m⟩
  | succ L' ih =>
    intro M hM W
    set M' : ℕ := d + L'
    have hMM' : M' + 1 = M := by omega
    let w_last : Fin M → ℤ := fun j => W ⟨L', Nat.lt_succ_self L'⟩ j
    obtain ⟨U1, hdet1, hzero1⟩ := unimodular_vec_reduce M (by omega) w_last
    let W_top : Matrix (Fin L') (Fin M') ℤ := Matrix.of (fun m j =>
      ∑ k : Fin M, U1 ⟨j.1, by omega⟩ k * W ⟨m.1, by omega⟩ k)
    obtain ⟨U2, hdet2, hzero2⟩ := ih M' rfl W_top
    let e_split : Fin M' ⊕ Fin 1 ≃ Fin M := finSumFinEquiv.trans (Equiv.cast (by rw [hMM']))
    let U2_blk : Matrix (Fin M' ⊕ Fin 1) (Fin M' ⊕ Fin 1) ℤ :=
      Matrix.fromBlocks U2 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ)
    let U2_lift : Matrix (Fin M) (Fin M) ℤ := U2_blk.submatrix e_split.symm e_split.symm
    have hdet2_lift : |Matrix.det U2_lift| = 1 := by
      rw [Matrix.det_submatrix_equiv_self]
      dsimp only [U2_blk]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]; exact hdet2
    have he_inl : ∀ k : Fin M', e_split (Sum.inl k) = ⟨k.1, by omega⟩ := fun k =>
      Fin.ext (by simp only [e_split, Equiv.trans_apply, finSumFinEquiv_apply_left, fin_val_equiv_cast hMM', Fin.val_castAdd])
    have he_symm_lt : ∀ k : Fin M, (hk : k.1 < M') → e_split.symm k = Sum.inl ⟨k.1, hk⟩ :=
      fun k hk => e_split.injective (by rw [Equiv.apply_symm_apply, he_inl])
    refine ⟨U2_lift * U1, by rw [Matrix.det_mul, abs_mul, hdet2_lift, hdet1, mul_one], ?_⟩
    intro i hi m
    have hiM' : i.1 < M' := by omega
    have hrearr : ∑ j : Fin M, (U2_lift * U1) i j * W m j =
        ∑ k : Fin M, U2_lift i k * (∑ j : Fin M, U1 k j * W m j) := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring))
    rw [hrearr, ← e_split.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one]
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
    · have hEq : ∀ k : Fin M', ∑ j : Fin M, U1 ⟨k.1, by omega⟩ j * W m j = W_top ⟨m.1, hm⟩ k := by
        intro k; have hm_eq : (⟨m.1, by omega⟩ : Fin (L' + 1)) = m := Fin.ext rfl
        simp only [W_top, Matrix.of_apply, hm_eq]
      simp_rw [hEq]; exact hzero2 ⟨i.1, hiM'⟩ hi ⟨m.1, hm⟩
    · have hm_eq : m = ⟨L', Nat.lt_succ_self L'⟩ := Fin.ext (show m.1 = L' by have := m.2; omega)
      rw [hm_eq]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hk0 : ∑ j : Fin M, U1 ⟨k.1, by omega⟩ j * W ⟨L', Nat.lt_succ_self L'⟩ j = 0 := by
        simpa [Matrix.mulVec, dotProduct, w_last] using hzero1 ⟨k.1, by omega⟩ (show k.1 + 1 < M by have := k.2; omega)
      rw [hk0, mul_zero]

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
          = ∑ j : Fin M, ∑ i : Fin L, c i * WQ i j * (∑ k : Fin L, c k * WQ k j) :=
            Finset.sum_congr rfl (fun j _ => by rw [sq, Finset.sum_mul])
        _ = ∑ i : Fin L, c i * ∑ k : Fin L, (∑ j : Fin M, WQ i j * WQ k j) * c k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring))
    funext i
    exact Fintype.linearIndependent_iff.mp hindQ c (by
      ext j
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum j (Finset.mem_univ _)
      simpa [WQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using sq_eq_zero_iff.mp hsq0) i
  have hdetQ_ne : Matrix.det (WQ * WQᵀ) ≠ 0 := fun h0 => by
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0; exact hc_ne (hkerQ c hc0)
  have hdetZ_ne : Matrix.det (W * Wᵀ) ≠ 0 := by
    have hEq : WQ * WQᵀ = (W * Wᵀ).map (Int.cast : ℤ → ℚ) := by ext i k; simp [WQ, Matrix.mul_apply]
    rw [hEq, det_map_intCast] at hdetQ_ne; exact fun h => hdetQ_ne (by simp [h])
  have hdetR_ne : Matrix.det (WR * WRᵀ) ≠ 0 := by
    have hEq : WR * WRᵀ = (W * Wᵀ).map (Int.cast : ℤ → ℝ) := by ext i k; simp [WR, Matrix.mul_apply]
    rw [hEq, det_map_intCast]; exact Int.cast_ne_zero.mpr hdetZ_ne
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : (WR * WRᵀ) *ᵥ c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Pi.zero_apply]
    have hrew : ∑ k : Fin L, (∑ j : Fin M, WR i j * WR k j) * c k =
        ∑ j : Fin M, WR i j * (∑ k : Fin L, c k * WR k j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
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
  intro i; exact congr_fun hc0 i

/-- **Theorem 4.2 — Unconditional Gram-Determinant Covolume Exclusion for `ℤ_{(2)}`-Rational Orbits
(`rational_orbit_gram_det_covolume_exclusion`):**
For any finite-horizon `ℤ_{(2)}`-rational orbit (`1 ≤ q`, `L < M`, `2 ≤ M`,
`∀ t < L + M - 1, 2 * a (t + 1) = 3 * a t + q * ε t`, `∀ t < L + M - 1, ε t ≤ 1`) and full row rank
of `W_{L+1, M-1}` over `ℚ`:
`5 * 2^(2*L) < 9 * (|a 0| + q)^2 * (3/2)^(2*(M - 1)) * det(W * Wᵀ)`. -/
theorem rational_orbit_gram_det_covolume_exclusion (a : ℕ → ℤ) (ε : ℕ → ℕ) (q L M : ℕ)
    (hq : 1 ≤ q) (hLM : L < M) (hM2 : 2 ≤ M)
    (hrec : ∀ t < L + M - 1, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (heps : ∀ t < L + M - 1, ε t ≤ 1)
    (hind_wide : LinearIndependent ℚ
      (fun i : Fin (L + 1) => fun j : Fin (M - 1) => (ε (i.1 + j.1) : ℚ))) :
    let W : Matrix (Fin L) (Fin M) ℤ := Matrix.of (fun i j => (ε (i.1 + j.1) : ℤ))
    5 * (2 : ℝ) ^ (2 * L) <
      9 * (|(a 0 : ℝ)| + (q : ℝ)) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
        Matrix.det ((W * Wᵀ).map (Int.cast : ℤ → ℝ)) := by
  intro W
  set d : ℕ := M - L
  have hd : 1 ≤ d := by omega
  have hdLM : d + L = M := by omega
  obtain ⟨U, hdetU_mat, hU_orth⟩ := exists_unimodular_left_kernel_basis d L M hdLM W
  let B : Matrix (Fin d) (Fin M) ℤ := Matrix.of (fun i j => U ⟨i.1, by omega⟩ j)
  let C : Matrix (Fin L) (Fin M) ℤ := Matrix.of (fun i j => U ⟨d + i.1, by omega⟩ j)
  have hker_B : ∀ k : Fin d, ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * B k j = 0 := by
    intro k m hm
    rw [← hU_orth ⟨k.1, by omega⟩ k.2 ⟨m, hm⟩]
    refine Finset.sum_congr rfl (fun j _ => by simp [B, W, mul_comm])
  have hdetU : |Matrix.det (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
      Sum.elim (fun i => B i j) (fun i => C i j) r) ∘
        (finSumFinEquiv.trans (Equiv.cast (by rw [hdLM]))).symm)| = 1 := by
    let e : Fin d ⊕ Fin L ≃ Fin M := finSumFinEquiv.trans (Equiv.cast (by rw [hdLM]))
    have hEq : (Matrix.of (fun r : Fin d ⊕ Fin L => fun j : Fin M =>
        Sum.elim (fun i => B i j) (fun i => C i j) r) ∘ e.symm) = U := by
      ext r c
      change Sum.elim (fun i => B i c) (fun i => C i c) (e.symm r) = U r c
      by_cases hr : r.1 < d
      · have hsymm : e.symm r = Sum.inl ⟨r.1, hr⟩ := e.injective (by
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (by simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, fin_val_equiv_cast hdLM, Fin.val_castAdd]))
        rw [hsymm]; simp [B]
      · have hsymm : e.symm r = Sum.inr ⟨r.1 - d, by omega⟩ := e.injective (by
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (by simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, fin_val_equiv_cast hdLM, Fin.val_natAdd]; omega))
        rw [hsymm]; simp only [Sum.elim_inr, C, Matrix.of_apply]
        congr 1; exact Fin.ext (show d + (r.1 - d) = r.1 by omega)
    rw [hEq]; exact hdetU_mat
  have hind_B : LinearIndependent ℝ (fun i : Fin d => fun j : Fin M => (B i j : ℝ)) := by
    let UR : Matrix (Fin M) (Fin M) ℝ := U.map (Int.cast : ℤ → ℝ)
    have hdetUR_ne : Matrix.det UR ≠ 0 := by
      rw [det_map_intCast]
      exact Int.cast_ne_zero.mpr (fun h0 => by rw [h0] at hdetU_mat; norm_num at hdetU_mat)
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c_ext : Fin M → ℝ := fun r => if h : r.1 < d then c ⟨r.1, h⟩ else 0
    have hmul : URᵀ *ᵥ c_ext = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      have hj := congr_fun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      let e : Fin d ⊕ Fin L ≃ Fin M := finSumFinEquiv.trans (Equiv.cast (by rw [hdLM]))
      have hsum : ∑ r : Fin M, UR r j * c_ext r = ∑ i : Fin d, c i * (B i j : ℝ) := by
        rw [← e.sum_comp, Fintype.sum_sum_type]
        have hright : ∑ i : Fin L, UR (e (Sum.inr i)) j * c_ext (e (Sum.inr i)) = 0 :=
          Finset.sum_eq_zero (fun i _ => by
            have hnot : ¬ (e (Sum.inr i)).1 < d := by
              simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, fin_val_equiv_cast hdLM, Fin.val_natAdd]
              omega
            simp [c_ext, hnot])
        rw [hright, add_zero]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have heq : e (Sum.inl i) = ⟨i.1, by omega⟩ :=
          Fin.ext (by simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, fin_val_equiv_cast hdLM, Fin.val_castAdd])
        rw [heq]; simp only [c_ext, i.2, ↓reduceDIte, UR, B, Matrix.map_apply, Matrix.of_apply]; ring
      rw [hsum, hj]
    have hcext0 : c_ext = 0 := by
      have hunit : IsUnit (Matrix.det URᵀ) := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdetUR_ne
      calc c_ext = (1 : Matrix (Fin M) (Fin M) ℝ) *ᵥ c_ext := (Matrix.one_mulVec _).symm
        _ = ((URᵀ)⁻¹ * URᵀ) *ᵥ c_ext := by rw [Matrix.nonsing_inv_mul _ hunit]
        _ = (URᵀ)⁻¹ *ᵥ (URᵀ *ᵥ c_ext) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (URᵀ)⁻¹ *ᵥ 0 := by rw [hmul]
        _ = 0 := Matrix.mulVec_zero _
    intro i; simpa [c_ext, i.2] using congr_fun hcext0 ⟨i.1, by omega⟩
  have hind_W_Q : LinearIndependent ℚ (fun i : Fin L => fun j : Fin M => (W i j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c_ext : Fin (L + 1) → ℚ := fun i => if h : i.1 < L then c ⟨i.1, h⟩ else 0
    have hwide0 : ∑ i : Fin (L + 1), c_ext i • (fun j : Fin (M - 1) => (ε (i.1 + j.1) : ℚ)) = 0 := by
      ext j
      have hj := congr_fun hc ⟨j.1, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      rw [Fin.sum_univ_castSucc, show c_ext (Fin.last L) = 0 by simp [c_ext], zero_mul, add_zero]
      have hEq : ∑ i : Fin L, c_ext i.castSucc * (ε (i.castSucc.1 + j.1) : ℚ) =
          ∑ i : Fin L, c i * (W i ⟨j.1, by omega⟩ : ℚ) :=
        Finset.sum_congr rfl (fun i _ => by simp [c_ext, i.2, W])
      rw [hEq, hj]
    have hzero := Fintype.linearIndependent_iff.mp hind_wide c_ext hwide0
    intro i; simpa [c_ext, i.2] using hzero i.castSucc
  have hind_W : LinearIndependent ℝ (fun i : Fin L => fun j : Fin M => (W i j : ℝ)) :=
    linearIndependent_real_of_rat W hind_W_Q
  have horth : B * Wᵀ = 0 := by
    ext k m; simp only [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [← hker_B k m.1 m.2]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hdetB_pos_R : 0 < Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) := by
    have hEq : (B * Bᵀ).map (Int.cast : ℤ → ℝ) = B.map (Int.cast : ℤ → ℝ) * (B.map (Int.cast : ℤ → ℝ))ᵀ := by
      ext i k; simp [Matrix.mul_apply]
    rw [hEq]; exact (gram_posDef_of_linearIndependent (B.map (Int.cast : ℤ → ℝ)) hind_B).det_pos
  have hdetW_pos_R : 0 < Matrix.det ((W * Wᵀ).map (Int.cast : ℤ → ℝ)) := by
    have hEq : (W * Wᵀ).map (Int.cast : ℤ → ℝ) = W.map (Int.cast : ℤ → ℝ) * (W.map (Int.cast : ℤ → ℝ))ᵀ := by
      ext i k; simp [Matrix.mul_apply]
    rw [hEq]; exact (gram_posDef_of_linearIndependent (W.map (Int.cast : ℤ → ℝ)) hind_W).det_pos
  have hdetB_pos : 0 < Matrix.det (B * Bᵀ) := by rw [det_map_intCast] at hdetB_pos_R; exact_mod_cast hdetB_pos_R
  have hdetW_pos : 0 < Matrix.det (W * Wᵀ) := by rw [det_map_intCast] at hdetW_pos_R; exact_mod_cast hdetW_pos_R
  have hZ0_ne : ∃ k : Fin d, ∑ j : Fin M, a j.1 * B k j ≠ 0 := by
    by_contra hall; push Not at hall
    apply wide_hankel_rational_orbit_not_in_rowspace a ε q L M hq hM2
      (fun t ht => hrec t (by omega)) hind_wide
    let e : Fin d ⊕ Fin L ≃ Fin M := finSumFinEquiv.trans (Equiv.cast (by rw [hdLM]))
    let BQ : Matrix (Fin d) (Fin M) ℚ := B.map (Int.cast : ℤ → ℚ)
    let WQ : Matrix (Fin L) (Fin M) ℚ := W.map (Int.cast : ℤ → ℚ)
    let BWQ : Matrix (Fin d ⊕ Fin L) (Fin d ⊕ Fin L) ℚ :=
      (Matrix.of (fun r j => Sum.elim (fun i => BQ i j) (fun i => WQ i j) r)).submatrix id e
    have horthQ : BQ * WQᵀ = 0 := by
      have h : (B * Wᵀ).map (Int.cast : ℤ → ℚ) = 0 := by rw [horth]; ext i j; simp
      rw [← h]; ext i k; simp [BQ, WQ, Matrix.mul_apply]
    have hBWQ_gram : BWQ * BWQᵀ = Matrix.fromBlocks (BQ * BQᵀ) 0 0 (WQ * WQᵀ) := by
      ext r c
      rcases r with r | r <;> rcases c with c | c
      · simp only [BWQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.of_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁]
        exact e.sum_comp (fun j => BQ r j * BQ c j)
      · simp only [BWQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [e.sum_comp (fun j => BQ r j * WQ c j)]
        simpa [Matrix.mul_apply] using congr_fun (congr_fun horthQ r) c
      · simp only [BWQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [e.sum_comp (fun j => WQ r j * BQ c j)]
        simpa [Matrix.mul_apply, mul_comm] using congr_fun (congr_fun horthQ c) r
      · simp only [BWQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂]
        exact e.sum_comp (fun j => WQ r j * WQ c j)
    have hdetBQ_ne : Matrix.det (BQ * BQᵀ) ≠ 0 := by
      have hEq : BQ * BQᵀ = (B * Bᵀ).map (Int.cast : ℤ → ℚ) := by ext i k; simp [BQ, Matrix.mul_apply]
      rw [hEq, det_map_intCast]; exact Int.cast_ne_zero.mpr (ne_of_gt hdetB_pos)
    have hdetWQ_ne : Matrix.det (WQ * WQᵀ) ≠ 0 := by
      have hEq : WQ * WQᵀ = (W * Wᵀ).map (Int.cast : ℤ → ℚ) := by ext i k; simp [WQ, Matrix.mul_apply]
      rw [hEq, det_map_intCast]; exact Int.cast_ne_zero.mpr (ne_of_gt hdetW_pos)
    have hdetBWQ_ne : Matrix.det BWQ ≠ 0 := fun h0 => by
      have h := congrArg Matrix.det hBWQ_gram
      rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_fromBlocks_zero₁₂] at h
      exact mul_ne_zero hdetBQ_ne hdetWQ_ne h.symm
    have hdetBWQT_unit : IsUnit (Matrix.det BWQᵀ) := by
      rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdetBWQ_ne
    let aQ : Fin M → ℚ := fun j => (a j.1 : ℚ)
    let z : Fin d ⊕ Fin L → ℚ := (BWQᵀ)⁻¹ *ᵥ (aQ ∘ e)
    have ha_e_eq : BWQᵀ *ᵥ z = aQ ∘ e := by
      dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv BWQᵀ hdetBWQT_unit, Matrix.one_mulVec]
    let α : Fin d → ℚ := fun i => z (Sum.inl i)
    let β : Fin L → ℚ := fun i => z (Sum.inr i)
    have haQ_eq : ∀ j : Fin M, aQ j = (∑ i : Fin d, α i * BQ i j) + (∑ i : Fin L, β i * WQ i j) := by
      intro j
      have h := congr_fun ha_e_eq (e.symm j)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      rw [← h]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, BWQ, Matrix.submatrix_apply,
        id_eq, Equiv.apply_symm_apply, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, α, β]
      congr 1 <;> refine Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have hBQ_a : BQ *ᵥ aQ = 0 := by
      ext k; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, BQ, aQ]
      have hkQ : ((∑ j : Fin M, a j.1 * B k j : ℤ) : ℚ) = 0 := by exact_mod_cast hall k
      push_cast at hkQ; rw [← hkQ]
      exact Finset.sum_congr rfl (fun _ _ => by simp [mul_comm])
    have hBQBQ_α : (BQ * BQᵀ) *ᵥ α = 0 := by
      ext k
      have hk := congr_fun hBQ_a k
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk ⊢
      have h1 : ∑ j : Fin M, BQ k j * aQ j =
          (∑ i : Fin d, (BQ * BQᵀ) k i * α i) + (∑ i : Fin L, (BQ * WQᵀ) k i * β i) := by
        simp_rw [haQ_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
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
    have ha_span : aQ = ∑ i : Fin L, β i • (fun j : Fin M => (ε (i.1 + j.1) : ℚ)) := by
      ext j; rw [haQ_eq j, hα_zero]; simp [WQ, W, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (fun j : Fin M => (a j.1 : ℚ)) = aQ from rfl, ha_span]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨B', hdet_eq, hind', hker', hzero', hlast'⟩ :=
    unimodular_Z0_reduction_int a ε L M d hd B hind_B hker_B hZ0_ne
  have hcov := covolume_bound_of_reduced_int a ε q L M d hd hrec B' hind' hker' hzero' hlast'
  rw [det_map_intCast, hdet_eq, ← det_map_intCast] at hcov
  have ha_ub := rational_orbit_l2_sq_upper_bound a ε q M hq (by omega)
    (fun t ht => hrec t (by omega)) (fun t ht => heps t (by omega))
  have hle_int := orthogonal_lattice_gram_det_le_local hdLM B W C horth hdetU hdetB_pos hdetW_pos
  have hle_R : Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) ≤
      Matrix.det ((W * Wᵀ).map (Int.cast : ℤ → ℝ)) := by
    rw [det_map_intCast, det_map_intCast]; exact_mod_cast hle_int
  have hmul1 : 5 * ((∑ j : Fin M, (a j.1 : ℝ) ^ 2) * Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ))) <
      (9 * (|(a 0 : ℝ)| + (q : ℝ)) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1))) *
        Matrix.det ((B * Bᵀ).map (Int.cast : ℤ → ℝ)) := by
    have := mul_lt_mul_of_pos_right ha_ub hdetB_pos_R; linarith
  have hcoeff_nn : (0 : ℝ) ≤ 9 * (|(a 0 : ℝ)| + (q : ℝ)) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) := by positivity
  have hmul2 := mul_le_mul_of_nonneg_left hle_R hcoeff_nn
  linarith

/-- Helper: for `Odd q` and `ε t₁, ε t₂ ≤ 1`, if `a t₁ = a t₂`, then `ε t₁ = ε t₂` and
`a (t₁ + 1) = a (t₂ + 1)`. -/
private lemma odd_q_state_determines_bit_and_next (a : ℕ → ℤ) (ε : ℕ → ℕ) (q T : ℕ)
    (hq_odd : Odd q)
    (hrec : ∀ t < T, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (heps : ∀ t < T, ε t ≤ 1)
    {t₁ t₂ : ℕ} (ht₁ : t₁ < T) (ht₂ : t₂ < T) (ha_eq : a t₁ = a t₂) :
    ε t₁ = ε t₂ ∧ a (t₁ + 1) = a (t₂ + 1) := by
  have h1 := hrec t₁ ht₁
  have h2 := hrec t₂ ht₂
  have hsub : 2 * (a (t₁ + 1) - a (t₂ + 1)) = (q : ℤ) * ((ε t₁ : ℤ) - (ε t₂ : ℤ)) := by
    rw [ha_eq] at h1; linarith
  have hε1 := heps t₁ ht₁
  have hε2 := heps t₂ ht₂
  have hε_eq : ε t₁ = ε t₂ := by
    rcases hq_odd with ⟨m, rfl⟩
    have h1c : ε t₁ = 0 ∨ ε t₁ = 1 := by omega
    have h2c : ε t₂ = 0 ∨ ε t₂ = 1 := by omega
    rcases h1c with h1v | h1v <;> rcases h2c with h2v | h2v <;>
      simp [h1v, h2v] at hsub ⊢ <;> omega
  refine ⟨hε_eq, ?_⟩
  rw [hε_eq] at hsub
  omega

/-- **Theorem 4.3 — Fixed-Point-Aware Bounded-Core Periodicity (`rational_orbit_bounded_core_periodicity`):**
If `Odd q`, `1 ≤ q`, `q + 1 ≤ T`, `∀ t < T, 2 * a (t + 1) = 3 * a t + q * ε t`,
`∀ t < T, ε t ≤ 1`, and `∀ t < T, -(q : ℤ) ≤ a t ∧ a t ≤ 0`, then there exist `t₁ < t₂ < T`
with `t₂ - t₁ ≤ q` and `∀ k, t₂ + k < T → ε (t₁ + k) = ε (t₂ + k)`. -/
theorem rational_orbit_bounded_core_periodicity (a : ℕ → ℤ) (ε : ℕ → ℕ) (q T : ℕ)
    (hq_odd : Odd q) (hq : 1 ≤ q) (hT : q + 1 ≤ T)
    (hrec : ∀ t < T, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (heps : ∀ t < T, ε t ≤ 1)
    (hcore : ∀ t < T, -(q : ℤ) ≤ a t ∧ a t ≤ 0) :
    ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ t₂ < T ∧ t₂ - t₁ ≤ q ∧
      ∀ k, t₂ + k < T → ε (t₁ + k) = ε (t₂ + k) := by
  -- First find t₁ < t₂ < T with t₂ - t₁ ≤ q and a t₁ = a t₂
  have hcoll : ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ t₂ < T ∧ t₂ - t₁ ≤ q ∧ a t₁ = a t₂ := by
    by_cases hfp0 : ∃ t < q, a t = 0
    · obtain ⟨t, htq, hat0⟩ := hfp0
      have hr := hrec t (by omega)
      have he := heps t (by omega)
      have hnext0 : a (t + 1) = 0 := by
        rw [hat0] at hr
        rcases hq_odd with ⟨m, rfl⟩
        have hεc : ε t = 0 ∨ ε t = 1 := by omega
        rcases hεc with hε | hε <;> simp [hε] at hr <;> omega
      exact ⟨t, t + 1, by omega, by omega, by omega, by rw [hat0, hnext0]⟩
    · by_cases hfpq : ∃ t < q, a t = -(q : ℤ)
      · obtain ⟨t, htq, hatq⟩ := hfpq
        have hr := hrec t (by omega)
        have he := heps t (by omega)
        have hnextq : a (t + 1) = -(q : ℤ) := by
          rw [hatq] at hr
          rcases hq_odd with ⟨m, rfl⟩
          have hεc : ε t = 0 ∨ ε t = 1 := by omega
          rcases hεc with hε | hε <;> simp [hε] at hr ⊢ <;> omega
        exact ⟨t, t + 1, by omega, by omega, by omega, by rw [hatq, hnextq]⟩
      · push Not at hfp0 hfpq
        -- Every t < q satisfies -(q - 1) ≤ a t ≤ -1, i.e., (-a t - 1) ∈ Fin (q - 1)
        let f : Fin q → Fin (q - 1) := fun t =>
          ⟨(-a t.1 - 1).toNat, by
            have hc := hcore t.1 (by omega)
            have hne0 := hfp0 t.1 t.2
            have hneq := hfpq t.1 t.2
            omega⟩
        have hcard : Fintype.card (Fin (q - 1)) < Fintype.card (Fin q) := by
          simp only [Fintype.card_fin]; omega
        obtain ⟨x, y, hxy_ne, hxy_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        have ha_eq : a x.1 = a y.1 := by
          have hval := congrArg Fin.val hxy_eq
          dsimp only [f] at hval
          have hcx := hcore x.1 (by omega)
          have hcy := hcore y.1 (by omega)
          have hxne := hfp0 x.1 x.2
          have hyne := hfp0 y.1 y.2
          omega
        have hval_ne : x.1 ≠ y.1 := fun h => hxy_ne (Fin.ext h)
        by_cases hlt : x.1 < y.1
        · exact ⟨x.1, y.1, hlt, by omega, by omega, ha_eq⟩
        · exact ⟨y.1, x.1, by omega, by omega, by omega, ha_eq.symm⟩
  obtain ⟨t₁, t₂, h12, h2T, hdiff, ha_eq⟩ := hcoll
  refine ⟨t₁, t₂, h12, h2T, hdiff, ?_⟩
  have hpropagate : ∀ k, t₂ + k < T → a (t₁ + k) = a (t₂ + k) ∧ ε (t₁ + k) = ε (t₂ + k) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hstep := odd_q_state_determines_bit_and_next a ε q T hq_odd hrec heps
        (by omega : t₁ < T) (by omega : t₂ < T) ha_eq
      simpa using And.intro ha_eq hstep.1
    | succ r ih =>
      intro hr
      have hih := ih (by omega)
      have hstep1 := odd_q_state_determines_bit_and_next a ε q T hq_odd hrec heps
        (by omega : t₁ + r < T) (by omega : t₂ + r < T) hih.1
      have ha_succ : a (t₁ + (r + 1)) = a (t₂ + (r + 1)) := by
        simpa [Nat.add_assoc] using hstep1.2
      have hstep2 := odd_q_state_determines_bit_and_next a ε q T hq_odd hrec heps
        (by omega : t₁ + (r + 1) < T) (by omega : t₂ + (r + 1) < T) ha_succ
      exact ⟨ha_succ, hstep2.1⟩
  intro k hk
  exact (hpropagate k hk).2

/-- **Theorem 4.4 — Unconditional Periodic-Run Height Lower Bound for `ℤ_{(2)}`-Rational Orbits
(`rational_orbit_periodic_run_height_lower_bound`):**
For any `Odd q`, `1 ≤ q`, `s + Δ + L < T`, `∀ t < T, 2 * a (t + 1) = 3 * a t + q * ε t`,
`∀ t < T, ε t ≤ 1`, if `∀ i < L, ε (s + Δ + i) = ε (s + i)` and `ε (s + Δ + L) ≠ ε (s + L)`, then
`(2 : ℝ) ^ L < 2 * (|(a 0 : ℝ)| + (q : ℝ)) * (3 / 2 : ℝ) ^ (s + Δ)`. -/
theorem rational_orbit_periodic_run_height_lower_bound (a : ℕ → ℤ) (ε : ℕ → ℕ) (q s Δ L T : ℕ)
    (hq_odd : Odd q) (hq : 1 ≤ q) (hT : s + Δ + L < T)
    (hrec : ∀ t < T, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (heps : ∀ t < T, ε t ≤ 1)
    (hmatch : ∀ i < L, ε (s + Δ + i) = ε (s + i))
    (hbreak : ε (s + Δ + L) ≠ ε (s + L)) :
    (2 : ℝ) ^ L < 2 * (|(a 0 : ℝ)| + (q : ℝ)) * (3 / 2 : ℝ) ^ (s + Δ) := by
  have hshift : ∀ k ≤ L,
      (2 : ℤ) ^ k * (a (s + Δ + k) - a (s + k)) = (3 : ℤ) ^ k * (a (s + Δ) - a s) := by
    intro k hk
    induction k with
    | zero => simp
    | succ r ih =>
      have hr : r < L := Nat.lt_of_succ_le hk
      have hih := ih (Nat.le_of_lt hr)
      have h1 := hrec (s + Δ + r) (by omega)
      have h2 := hrec (s + r) (by omega)
      have hm := hmatch r hr
      have hstep : 2 * (a (s + Δ + (r + 1)) - a (s + (r + 1))) =
          3 * (a (s + Δ + r) - a (s + r)) := by
        rw [show s + Δ + (r + 1) = (s + Δ + r) + 1 by omega,
          show s + (r + 1) = (s + r) + 1 by omega]
        rw [hm] at h1
        linarith
      calc (2 : ℤ) ^ (r + 1) * (a (s + Δ + (r + 1)) - a (s + (r + 1)))
          = (2 : ℤ) ^ r * (2 * (a (s + Δ + (r + 1)) - a (s + (r + 1)))) := by rw [pow_succ]; ring
        _ = (2 : ℤ) ^ r * (3 * (a (s + Δ + r) - a (s + r))) := by rw [hstep]
        _ = 3 * ((2 : ℤ) ^ r * (a (s + Δ + r) - a (s + r))) := by ring
        _ = 3 * ((3 : ℤ) ^ r * (a (s + Δ) - a s)) := by rw [hih]
        _ = (3 : ℤ) ^ (r + 1) * (a (s + Δ) - a s) := by rw [pow_succ]; ring
  have hdvd : (2 : ℤ) ^ L ∣ (a (s + Δ) - a s) := by
    have hdvd3 : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ L * (a (s + Δ) - a s) := ⟨_, (hshift L le_rfl).symm⟩
    have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
    exact ((h23.pow_left (m := L)).pow_right (n := L)).dvd_of_dvd_mul_left hdvd3
  have hdiff_ne : a (s + Δ) - a s ≠ 0 := by
    intro h0
    have hL := hshift L le_rfl
    rw [h0, mul_zero] at hL
    have hL_eq : a (s + Δ + L) = a (s + L) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hL).resolve_left (pow_ne_zero L (by norm_num)))
    have hstep := odd_q_state_determines_bit_and_next a ε q T hq_odd hrec heps
      (by omega : s + Δ + L < T) (by omega : s + L < T) hL_eq
    exact hbreak hstep.1
  have h2L_le : (2 : ℤ) ^ L ≤ |a (s + Δ) - a s| :=
    Int.le_of_dvd (abs_pos.mpr hdiff_ne) (dvd_abs_of_dvd hdvd)
  have h2L_R : (2 : ℝ) ^ L ≤ |(a (s + Δ) : ℝ)| + |(a s : ℝ)| := by
    have h1 : (2 : ℝ) ^ L ≤ |(a (s + Δ) : ℝ) - (a s : ℝ)| := by exact_mod_cast h2L_le
    linarith [abs_sub (a (s + Δ) : ℝ) (a s : ℝ)]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hub1 : |(a (s + Δ) : ℝ)| < (3 / 2 : ℝ) ^ (s + Δ) * (|(a 0 : ℝ)| + (q : ℝ)) := by
    have h := rational_orbit_upper_bound a ε q T hrec heps (s + Δ) (by omega)
    linarith
  have hub2 : |(a s : ℝ)| < (3 / 2 : ℝ) ^ (s + Δ) * (|(a 0 : ℝ)| + (q : ℝ)) := by
    have h := rational_orbit_upper_bound a ε q T hrec heps s (by omega)
    have hpow : (3 / 2 : ℝ) ^ s ≤ (3 / 2 : ℝ) ^ (s + Δ) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_right s Δ)
    have hbase_nn : (0 : ℝ) ≤ |(a 0 : ℝ)| + (q : ℝ) := by linarith [abs_nonneg (a 0 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_right hpow hbase_nn
    linarith
  linarith

#print axioms two_S_sub_three_l2_sq_identity
#print axioms two_S_sub_three_strict_l2_contraction
#print axioms two_S_sub_three_strict_l1_contraction
#print axioms two_S_sub_three_strict_linf_contraction
#print axioms B_int_two_S_sub_three_eq
#print axioms shortest_kernel_vector_avoids_Dker_l2
#print axioms shortest_kernel_vector_avoids_Dker_l1
#print axioms shortest_kernel_vector_avoids_Dker_linf
#print axioms siegel_short_kernel_vector_row_sum
#print axioms exists_l2_shortest_kernel_vector
#print axioms universal_two_way_dichotomy
#print axioms dichotomy_distinct_rational_seed_exclusion
#print axioms dichotomy_distinct_integer_seed_exclusion
#print axioms rational_orbit_stabilization_of_two_scales
#print axioms wide_hankel_rational_orbit_not_in_rowspace
#print axioms rational_orbit_gram_det_covolume_exclusion
#print axioms rational_orbit_bounded_core_periodicity
#print axioms rational_orbit_periodic_run_height_lower_bound

end ShortestVectorDichotomyAndRationalExclusionTheorems
