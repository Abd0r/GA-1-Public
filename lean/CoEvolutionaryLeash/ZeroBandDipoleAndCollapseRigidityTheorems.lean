import Mathlib

/-!
# GA-1 Zero-Band Exclusion, `Q_K(S)` Dipole Pullback, General Rational-Orbit Collapse & Converse Rigidity Theorem (Module #56)

Kernel-verified Lean 4 formalization of the Round 16 breakthroughs for Benchmark B
(`2 y_{t+1} = 3 y_t + ε_t`, `ε_t ≤ 1`, `1 ≤ y 0`):

1. **Section 1 — Zero-Band Short-Vector Exclusion:**
   - `zero_band_short_vector_exclusion`: Any `v ∈ ker_ℤ(W_{L, M})` (`1 ≤ M`) with largest nonzero
     index `m : Fin M`, bounded coordinates `|v j| ≤ B`, a zero-band of width `g` immediately below
     `m` (`∀ j, m.1 - g ≤ j.1 → j.1 < m.1 → v j = 0`) satisfying `4 * B * 2^g ≤ 3^g`, and
     `2^(L + M) * ‖v‖₁ ≤ 3^(L + m.1) * 2^(M - 1 - m.1)` satisfies `Z_0(v) ≠ 0`, `ℓ_2` exclusion,
     and `ℓ_1` exclusion on every positive `3/2`-orbit.

2. **Section 2 — `Q_K(S)` Dipole Pullback & Two-Transition Dipole-Match Exclusions:**
   - `epsDipole K ε t := ε t - ε (t + K) - ε (t + K + 1) + ε (t + 2 * K + 1)`.
   - `qKPullback K M u`: pullback `v = Q_K(S) u = (I - S^K)(I - S^{K+1}) u` satisfying
     `∑ ε(m + j) * v_j = ∑ epsDipole K ε (m + i) * u_i`,
     `P_v(3/2) = (1 - (3/2)^K) * (1 - (3/2)^{K+1}) * P_u(3/2)`, and `‖v‖₁ ≤ 4 * ‖u‖₁`.
   - `qK_operator_pullback_1D_exclusion`: 1D `Z_0 ≠ 0`, `ℓ_2`, and `ℓ_1` exclusions for nonzero
     `u ∈ ker_ℤ(W_{L, M - (2*K+1)}(epsDipole K ε))` whenever `v = qKPullback K M u` satisfies the
     exponential `P_v(3/2)`-nonvanishing inequality.
   - `two_transition_dipole_match_exclusion`: For `1 ≤ K`, `2 * K + 2 ≤ M`, `a < b < M - (2*K+1)`,
     `s ∈ {-1, 1}`, and **`8 ≤ L`**, if `∀ m < L, epsDipole K ε (m + a) = s * epsDipole K ε (m + b)`,
     then `2^L < 8 * (y 0 + 1) * (3/2)^(M - 1)`.
   - `two_transition_dipole_match_exclusion_K2`: Specialization for `2 ≤ K` and **`5 ≤ L`**.

3. **Section 3 — General Rational-Orbit 1D Exponential `P_v(3/2)`-Collapse (Dropping `≥ 1`):**
   - `rational_orbit_one_dim_exponential_P32_collapse`: For any `1 ≤ q`, `a : ℕ → ℤ`, `ε : ℕ → ℕ`
     (`ε_t ≤ 1`, `2 * a(t + 1) = 3 * a t + q * ε t`), `1 ≤ M`, and nonzero `v ∈ ker_ℤ(W_{L, M})`
     with `∑ a_j * v_j = 0`,
     `|a 0 + q * c_N| * |P_v(3/2)| < q * (2/3)^L * ‖v‖₁`, with NO `|a 0 / q + c_N| ≥ 1` assumption.
   - `rational_orbit_norm_threshold_P32_collapse`: Norm-threshold corollary showing that
     `9 * (|a 0| + q)^2 * (3/2)^(2*(M-1)) * ‖v‖₂^2 ≤ 5 * 2^(2*L)` automatically forces
     `∑ a_j * v_j = 0` and hence the same exponential collapse bound.

4. **Section 4 — Converse Rigidity Theorem (`single_collapsing_vector_rational_orbit_extraction`):**
   - `Yseq`, `A_int`, `B_int`, and `exists_two_adic_seed_mod_two_pow`.
   - `collapsing_two_adic_dvd`: `2^N ∣ (r_N * A_int v + B_int ε v)` for all `v ∈ ker_ℤ(W_{L, M})`.
   - `collapsing_real_approx`: `|B_int ε v - c_N * A_int v| < (2^N / 3^L) * ‖v‖₁` for nonzero
     `v ∈ ker_ℤ(W_{L, M})`.
   - `single_collapsing_vector_rational_orbit_extraction`: Any single `v ∈ ker_ℤ(W_{L, M})` with
     `A_int v ≠ 0 ∨ B_int ε v ≠ 0`, `3^L * |A_int v| < 2^N * ‖v‖₁`, and `‖v‖₁ ≤ 3^L` extracts a
     reduced `ℤ_{(2)}`-rational seed `p / q` (`Odd q`, `1 ≤ q`, `gcd(p, q) = 1`) and horizon
     `1 ≤ T ≤ N` with `3^L < 2^T * ‖v‖₁`, `q * 3^L < 2^T * ‖v‖₁`, `|p| * 3^L < 2 * 2^T * ‖v‖₁`,
     and `2^T ∣ (q * r_N - p)`.
   - `rational_orbit_bit_agreement_of_dvd`: Explicitly confirms `2^T ∣ (q * r_N - p)` yields an
     integer orbit `a 0 = p`, `2 * a (t + 1) = 3 * a t + q * ε t` agreeing bit-for-bit with `ε`
     on `[0, T)`.
-/

namespace ZeroBandDipoleAndCollapseRigidityTheorems

/-! ## Section 0: Reused Standalone Machinery (Module #55) -/

private lemma dvd_abs_of_dvd {a b : ℤ} (h : a ∣ b) : a ∣ |b| := by
  rcases le_total 0 b with hb | hb
  · rwa [abs_of_nonneg hb]
  · rw [abs_of_nonpos hb]
    exact dvd_neg.mpr h

private lemma geom_sum_two_thirds (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 / 3 : ℝ) ^ i = 3 * (1 - (2 / 3 : ℝ) ^ m) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma geom_sum_three_halves (k : ℕ) :
    ∑ i ∈ Finset.range k, (3 / 2 : ℝ) ^ i = 2 * ((3 / 2 : ℝ) ^ k - 1) := by
  induction k with
  | zero => norm_num
  | succ n ih =>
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

/-- Cleared-denominator integer evaluation `2^(M - 1) * P_v(3/2) = ∑ v_j * 2^(M - 1 - j) * 3^j`. -/
def intEvalThreeHalves {M : ℕ} (v : Fin M → ℤ) : ℤ :=
  ∑ j : Fin M, v j * (2 : ℤ) ^ (M - 1 - j.1) * (3 : ℤ) ^ j.1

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
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨t + i, ?_, by omega⟩
      rw [Finset.mem_Ico]; omega
    · intro k _
      rw [pow_succ, div_pow]; ring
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
    have hsub : k - t = (k - (t + 1)) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    ring
  linarith

private lemma tailRem_zero (ε : ℕ → ℕ) (N : ℕ) :
    tailRem ε N 0 = ∑ k ∈ Finset.range N, (ε k : ℝ) * (2 : ℝ) ^ k / (3 : ℝ) ^ (k + 1) := by
  dsimp only [tailRem]
  have hIco : Finset.Ico 0 N = Finset.range N := by ext k; simp
  rw [hIco]
  refine Finset.sum_congr rfl (fun k _ => by simp)

private lemma one_dim_positivity_Z0_nonvanishing (y ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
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
  let cN : ℝ := tailRem ε N 0
  have hcN_nonneg : 0 ≤ cN := tailRem_nonneg ε N 0
  have hy_exact : ∀ t ≤ N, (y t : ℝ) = (3 / 2 : ℝ) ^ t * ((y 0 : ℝ) + cN) - tailRem ε N t := by
    intro t ht
    induction t with
    | zero =>
      rw [pow_zero, one_mul]
      dsimp only [cN]; ring
    | succ k ih =>
      have hk : k < N := by omega
      have ih' := ih (Nat.le_of_lt hk)
      have hrecR : (2 : ℝ) * (y (k + 1) : ℝ) = 3 * (y k : ℝ) + (ε k : ℝ) := by
        exact_mod_cast hrec k
      have hrk := tailRem_rec ε N k hk
      rw [ih'] at hrecR
      rw [pow_succ]
      linarith
  have hrecZ : ∀ t < L + M - 1, 2 * (y (t + 1) : ℤ) = 3 * (y t : ℤ) + (1 : ℕ) * (ε t : ℤ) := by
    intro t _
    have hr : (2 : ℤ) * (y (t + 1) : ℤ) = 3 * (y t : ℤ) + (ε t : ℤ) := by exact_mod_cast hrec t
    simpa using hr
  have hZL_mul := (kernel_Z_recurrence_and_dvd_int (fun t => (y t : ℤ)) ε 1 M L hrecZ v hker).1 L le_rfl
  rw [hZ0, mul_zero] at hZL_mul
  have hZL : ∑ j : Fin M, (y (L + j.1) : ℤ) * v j = 0 :=
    (mul_eq_zero.mp hZL_mul).resolve_left (pow_ne_zero _ (by norm_num))
  have hZL_R : ∑ j : Fin M, (y (L + j.1) : ℝ) * (v j : ℝ) = 0 := by exact_mod_cast hZL
  have hident : (3 / 2 : ℝ) ^ L * ((y 0 : ℝ) + cN) *
      (∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1) =
      ∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ) := by
    have hsub : ∑ j : Fin M, (y (L + j.1) : ℝ) * (v j : ℝ) =
        (3 / 2 : ℝ) ^ L * ((y 0 : ℝ) + cN) * (∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1) -
        ∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hjN : L + j.1 ≤ N := by omega
      rw [hy_exact (L + j.1) hjN, pow_add]; ring
    linarith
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
          · have hvj0 : (0 : ℝ) < |(v j0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hj0)
            exact mul_lt_of_lt_one_left hvj0 (tailRem_lt_one ε heps N _)
  have hy0_ge1 : (1 : ℝ) ≤ (y 0 : ℝ) + cN := by
    have h1 : (1 : ℝ) ≤ (y 0 : ℝ) := by exact_mod_cast hy0
    linarith
  have hlhs_ge : (3 / 2 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| ≤
      |(3 / 2 : ℝ) ^ L * ((y 0 : ℝ) + cN) * (∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ L),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (y 0 : ℝ) + cN)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hy0_ge1) (abs_nonneg _)
  have hstrict : (3 / 2 : ℝ) ^ L * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| <
      ∑ j : Fin M, |(v j : ℝ)| := by
    rw [← hident] at hrhs_lt; linarith
  have hmul_lt := mul_lt_mul_of_pos_left hstrict (by positivity : (0 : ℝ) < (2 : ℝ) ^ (L + M - 1))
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
      (3 : ℝ) ^ L * |(intEvalThreeHalves v : ℝ)| := by exact_mod_cast hP
  linarith

private lemma one_dim_positivity_l1_exclusion (y ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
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
  have hrecZ : ∀ t < L + M - 1, 2 * (y (t + 1) : ℤ) = 3 * (y t : ℤ) + (1 : ℕ) * (ε t : ℤ) := by
    intro t _
    have hr : (2 : ℤ) * (y (t + 1) : ℤ) = 3 * (y t : ℤ) + (ε t : ℤ) := by exact_mod_cast hrec t
    simpa using hr
  have hdvd : (2 : ℤ) ^ L ∣ ∑ j : Fin M, (y j.1 : ℤ) * v j :=
    (kernel_Z_recurrence_and_dvd_int (fun t => (y t : ℤ)) ε 1 M L hrecZ v hker).2
  have hle_Z : (2 : ℤ) ^ L ≤ |∑ j : Fin M, (y j.1 : ℤ) * v j| :=
    Int.le_of_dvd (abs_pos.mpr hZ0_ne) (dvd_abs_of_dvd hdvd)
  have hle_R : (2 : ℝ) ^ L ≤ |∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)| := by exact_mod_cast hle_Z
  obtain ⟨j0, hj0⟩ : ∃ j : Fin M, v j ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  have hy_lt : ∀ j : Fin M, (y j.1 : ℝ) < ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) := by
    intro j
    have hub := orbit_upper_bound y ε hrec heps j.1
    have hpow : (3 / 2 : ℝ) ^ j.1 ≤ (3 / 2 : ℝ) ^ (M - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : (3 / 2 : ℝ) ^ j.1 * ((y 0 : ℝ) + 1) ≤ (3 / 2 : ℝ) ^ (M - 1) * ((y 0 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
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

private lemma one_dim_positivity_norm_exclusion (y ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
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
  have hrecZ : ∀ t < L + M - 1, 2 * (y (t + 1) : ℤ) = 3 * (y t : ℤ) + (1 : ℕ) * (ε t : ℤ) := by
    intro t _
    have hr : (2 : ℤ) * (y (t + 1) : ℤ) = 3 * (y t : ℤ) + (ε t : ℤ) := by exact_mod_cast hrec t
    simpa using hr
  have hdvd : (2 : ℤ) ^ L ∣ ∑ j : Fin M, (y j.1 : ℤ) * v j :=
    (kernel_Z_recurrence_and_dvd_int (fun t => (y t : ℤ)) ε 1 M L hrecZ v hker).2
  have hle_Z : (2 : ℤ) ^ L ≤ |∑ j : Fin M, (y j.1 : ℤ) * v j| :=
    Int.le_of_dvd (abs_pos.mpr hZ0_ne) (dvd_abs_of_dvd hdvd)
  have hle_R : (2 : ℝ) ^ L ≤ |∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)| := by exact_mod_cast hle_Z
  have hsq : (2 : ℝ) ^ (2 * L) ≤ (∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)) ^ 2 := by
    have h2 := pow_le_pow_left₀ (by positivity) hle_R 2
    rw [sq_abs, ← pow_mul, mul_comm L 2] at h2
    exact h2
  have hcs : (∑ j : Fin M, (y j.1 : ℝ) * (v j : ℝ)) ^ 2 ≤
      (∑ j : Fin M, (y j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v j : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin M => (y j.1 : ℝ)) (fun j : Fin M => (v j : ℝ))
  obtain ⟨j0, hj0⟩ : ∃ j : Fin M, v j ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  have hv_sq_pos : (0 : ℝ) < ∑ j : Fin M, (v j : ℝ) ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j0, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hj0)⟩
  have hy_ub := orbit_l2_sq_upper_bound y ε M hM hrec heps
  have hmul := mul_lt_mul_of_pos_right hy_ub hv_sq_pos
  linarith

/-! ## Section 1: Zero-Band Short-Vector Exclusion -/

/-- **Theorem 1 — Zero-Band Short-Vector Exclusion (`zero_band_short_vector_exclusion`):**
If `v ∈ ker_ℤ(W_{L, M})` (`1 ≤ M`) has largest nonzero coordinate at `m : Fin M`, bounded
coordinates `|v j| ≤ B`, a zero-band of width `g` immediately below `m`
(`∀ j, m.1 - g ≤ j.1 → j.1 < m.1 → v j = 0`) with `4 * B * 2^g ≤ 3^g`, and
`2^(L + M) * ‖v‖₁ ≤ 3^(L + m.1) * 2^(M - 1 - m.1)`, then on every positive `3/2`-orbit
(`1 ≤ y 0`):
1. `Z_0(v) ≠ 0`,
2. `5 * 2^(2 * L) < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * ‖v‖₂^2`, and
3. `2^L < (y 0 + 1) * (3/2)^(M - 1) * ‖v‖₁`. -/
theorem zero_band_short_vector_exclusion (y ε : ℕ → ℕ) (L M g B : ℕ) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (v : Fin M → ℤ)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0)
    (m : Fin M)
    (hvm : v m ≠ 0)
    (htop : ∀ j : Fin M, m < j → v j = 0)
    (hband : ∀ j : Fin M, m.1 - g ≤ j.1 → j.1 < m.1 → v j = 0)
    (hB : ∀ j : Fin M, |v j| ≤ (B : ℤ))
    (hgap : 4 * B * 2 ^ g ≤ 3 ^ g)
    (hL : (2 : ℤ) ^ (L + M) * (∑ j : Fin M, |v j|) ≤
      (3 : ℤ) ^ (L + m.1) * (2 : ℤ) ^ (M - 1 - m.1)) :
    ∑ j : Fin M, (y j.1 : ℤ) * v j ≠ 0 ∧
    5 * (2 : ℝ) ^ (2 * L) <
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) * (∑ j : Fin M, (v j : ℝ) ^ 2) ∧
    (2 : ℝ) ^ L < ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) * (∑ j : Fin M, |(v j : ℝ)|) := by
  have hv_ne : v ≠ 0 := fun h0 => hvm (congr_fun h0 m)
  have hvm_ge1 : (1 : ℝ) ≤ |(v m : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |v m| := by
      have : 0 < |v m| := abs_pos.mpr hvm
      omega
    exact_mod_cast h1
  -- Lower bound |P_v(3/2)| ≥ (1/2) * (3/2)^m.1
  have hPv_lb : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ m.1 ≤ |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
    have hsplit : ∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1 =
        (v m : ℝ) * (3 / 2 : ℝ) ^ m.1 +
        ∑ j ∈ Finset.univ.erase m, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    have hlead : (3 / 2 : ℝ) ^ m.1 ≤ |(v m : ℝ) * (3 / 2 : ℝ) ^ m.1| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ m.1)]
      exact le_mul_of_one_le_left (by positivity) hvm_ge1
    have htail_le : |∑ j ∈ Finset.univ.erase m, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| ≤
        (B : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < m.1 - g), (3 / 2 : ℝ) ^ j.1 := by
      calc |∑ j ∈ Finset.univ.erase m, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1|
          ≤ ∑ j ∈ Finset.univ.erase m, |(v j : ℝ) * (3 / 2 : ℝ) ^ j.1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase m, |(v j : ℝ)| * (3 / 2 : ℝ) ^ j.1 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ j.1)]
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < m.1 - g),
              |(v j : ℝ)| * (3 / 2 : ℝ) ^ j.1 := by
            refine (Finset.sum_subset ?_ ?_).symm
            · intro j hj
              rw [Finset.mem_filter] at hj
              rw [Finset.mem_erase]
              refine ⟨?_, Finset.mem_univ _⟩
              intro hjm; subst hjm; omega
            · intro j hj hnot
              rw [Finset.mem_erase] at hj
              rw [Finset.mem_filter] at hnot
              push Not at hnot
              have hge : m.1 - g ≤ j.1 := hnot (Finset.mem_univ j)
              have hvj0 : v j = 0 := by
                rcases lt_trichotomy j m with hlt | rfl | hgt
                · exact hband j hge hlt
                · exact absurd rfl hj.1
                · exact htop j hgt
              simp [hvj0]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < m.1 - g),
              (B : ℝ) * (3 / 2 : ℝ) ^ j.1 := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            have hBj : |(v j : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB j
            exact mul_le_mul_of_nonneg_right hBj (by positivity)
        _ = (B : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < m.1 - g),
              (3 / 2 : ℝ) ^ j.1 := by
            rw [← Finset.mul_sum]
    have htri : |(v m : ℝ) * (3 / 2 : ℝ) ^ m.1| -
        |∑ j ∈ Finset.univ.erase m, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| ≤
        |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
      have h := abs_sub_abs_le_abs_add ((v m : ℝ) * (3 / 2 : ℝ) ^ m.1)
        (∑ j ∈ Finset.univ.erase m, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1)
      rw [← hsplit] at h
      exact h
    have hsum_filt : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < m.1 - g), (3 / 2 : ℝ) ^ j.1 =
        ∑ i ∈ Finset.range (m.1 - g), (3 / 2 : ℝ) ^ i := by
      refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; exact hj.2
      · intro j₁ _ j₂ _ heq; exact Fin.ext heq
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨⟨i, by omega⟩, ?_, rfl⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi⟩
      · intro _ _; rfl
    rw [hsum_filt, geom_sum_three_halves] at htail_le
    by_cases hmg : m.1 ≤ g
    · have hsub0 : m.1 - g = 0 := by omega
      rw [hsub0, pow_zero] at htail_le
      have hpow_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ m.1 := by positivity
      linarith
    · push Not at hmg
      have hgapR : (4 : ℝ) * (B : ℝ) * (2 : ℝ) ^ g ≤ (3 : ℝ) ^ g := by exact_mod_cast hgap
      have h4B : (4 : ℝ) * (B : ℝ) ≤ (3 / 2 : ℝ) ^ g := by
        rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ g)]
        exact hgapR
      have hpow_split : (3 / 2 : ℝ) ^ m.1 = (3 / 2 : ℝ) ^ g * (3 / 2 : ℝ) ^ (m.1 - g) := by
        rw [← pow_add, show g + (m.1 - g) = m.1 by omega]
      have h2B_le : (2 : ℝ) * (B : ℝ) * (3 / 2 : ℝ) ^ (m.1 - g) ≤ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ m.1 := by
        rw [hpow_split]
        have hmul := mul_le_mul_of_nonneg_right h4B
          (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (m.1 - g))
        linarith
      have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      linarith
  -- Deduce 2^(L + M - 1) * ∑ |v j| ≤ 3^L * |intEvalThreeHalves v|
  have hP_R : (2 : ℝ) ^ (L + M - 1) * (∑ j : Fin M, |(v j : ℝ)|) ≤
      (3 : ℝ) ^ L * |(intEvalThreeHalves v : ℝ)| := by
    have h2ev : (3 : ℝ) ^ m.1 * (2 : ℝ) ^ (M - 1 - m.1) ≤ 2 * |(intEvalThreeHalves v : ℝ)| := by
      rw [intEvalThreeHalves_cast_real hM v, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (M - 1))]
      have hmul := mul_le_mul_of_nonneg_left hPv_lb
        (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (M - 1))
      have hrew : 2 * (2 : ℝ) ^ (M - 1) * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ m.1) =
          (3 : ℝ) ^ m.1 * (2 : ℝ) ^ (M - 1 - m.1) := by
        have h2pow : (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ (M - 1 - m.1) * (2 : ℝ) ^ m.1 := by
          rw [← pow_add, show M - 1 - m.1 + m.1 = M - 1 by omega]
        rw [h2pow, div_pow]
        have h2ne : (2 : ℝ) ^ m.1 ≠ 0 := by positivity
        field_simp [h2ne]
      linarith
    have hmul3L := mul_le_mul_of_nonneg_left h2ev (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ L)
    have hL_R : (2 : ℝ) ^ (L + M) * (∑ j : Fin M, |(v j : ℝ)|) ≤
        (3 : ℝ) ^ (L + m.1) * (2 : ℝ) ^ (M - 1 - m.1) := by exact_mod_cast hL
    have h2pow : (2 : ℝ) ^ (L + M) = 2 * (2 : ℝ) ^ (L + M - 1) := by
      have hexp : L + M = (L + M - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ]
      ring
    have h3pow : (3 : ℝ) ^ (L + m.1) = (3 : ℝ) ^ L * (3 : ℝ) ^ m.1 := pow_add 3 L m.1
    rw [h2pow, h3pow] at hL_R
    linarith
  have hP : (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |v j|) ≤
      (3 : ℤ) ^ L * |intEvalThreeHalves v| := by exact_mod_cast hP_R
  have hZ0 := one_dim_positivity_Z0_nonvanishing y ε L M hM hrec heps hy0 v hv_ne hker hP
  have hnorm := one_dim_positivity_norm_exclusion y ε L M hM hrec heps hy0 v hv_ne hker hP
  exact ⟨hZ0, hnorm.1, hnorm.2⟩

/-! ## Section 2: `Q_K(S)` Dipole Pullback & Two-Transition Dipole-Match Exclusions -/

/-- Second-order dipole difference `epsDipole K ε t = ε_t - ε_{t+K} - ε_{t+K+1} + ε_{t+2K+1}`. -/
def epsDipole (K : ℕ) (ε : ℕ → ℕ) (t : ℕ) : ℤ :=
  (ε t : ℤ) - (ε (t + K) : ℤ) - (ε (t + K + 1) : ℤ) + (ε (t + 2 * K + 1) : ℤ)

/-- Pullback operator `Q_K(S) = (I - S^K)(I - S^{K+1})` from `ℤ^{M - (2K+1)}` to `ℤ^M`. -/
def qKPullback (K M : ℕ) (u : Fin (M - (2 * K + 1)) → ℤ) : Fin M → ℤ := fun j =>
  (if h0 : j.1 < M - (2 * K + 1) then u ⟨j.1, h0⟩ else 0)
  - (if h1 : K ≤ j.1 ∧ j.1 - K < M - (2 * K + 1) then u ⟨j.1 - K, h1.2⟩ else 0)
  - (if h2 : K + 1 ≤ j.1 ∧ j.1 - (K + 1) < M - (2 * K + 1) then u ⟨j.1 - (K + 1), h2.2⟩ else 0)
  + (if h3 : 2 * K + 1 ≤ j.1 ∧ j.1 - (2 * K + 1) < M - (2 * K + 1) then
      u ⟨j.1 - (2 * K + 1), h3.2⟩ else 0)

private lemma shift_term_sum {R : Type*} [CommRing R] (K M d : ℕ)
    (hd : d ≤ 2 * K + 1) (hM : 2 * K + 2 ≤ M)
    (g : ℕ → R) (u : Fin (M - (2 * K + 1)) → R) :
    ∑ j : Fin M, g j.1 *
        (if h : d ≤ j.1 ∧ j.1 - d < M - (2 * K + 1) then u ⟨j.1 - d, h.2⟩ else 0) =
      ∑ i : Fin (M - (2 * K + 1)), g (i.1 + d) * u i := by
  have hsub : ∑ j : Fin M, g j.1 *
        (if h : d ≤ j.1 ∧ j.1 - d < M - (2 * K + 1) then u ⟨j.1 - d, h.2⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin M => d ≤ j.1 ∧ j.1 - d < M - (2 * K + 1)),
        g j.1 * (if h : d ≤ j.1 ∧ j.1 - d < M - (2 * K + 1) then u ⟨j.1 - d, h.2⟩ else 0) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro j _ hnot
    rw [Finset.mem_filter] at hnot
    have hcond : ¬ (d ≤ j.1 ∧ j.1 - d < M - (2 * K + 1)) := fun h => hnot ⟨Finset.mem_univ j, h⟩
    rw [dite_eq_right_of_eq_false (eq_false hcond), mul_zero]
  rw [hsub]
  refine Finset.sum_bij (fun j hj => ⟨j.1 - d, (Finset.mem_filter.mp hj).2.2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (Finset.mem_filter.mp hj₁).2.1
    have h2 := (Finset.mem_filter.mp hj₂).2.1
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro i _
    refine ⟨⟨i.1 + d, by omega⟩, ?_, Fin.ext (by simp)⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
  · intro j hj
    have hcond := (Finset.mem_filter.mp hj).2
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hidx : j.1 - d + d = j.1 := by omega
    rw [hidx]

private lemma qKPullback_sum_eq {R : Type*} [CommRing R] (K M : ℕ) (hM : 2 * K + 2 ≤ M)
    (g : ℕ → R) (u : Fin (M - (2 * K + 1)) → ℤ) :
    ∑ j : Fin M, g j.1 * (qKPullback K M u j : R) =
      ∑ i : Fin (M - (2 * K + 1)),
        (g i.1 - g (i.1 + K) - g (i.1 + K + 1) + g (i.1 + 2 * K + 1)) * (u i : R) := by
  let t0 : Fin M → R := fun j =>
    if h : 0 ≤ j.1 ∧ j.1 - 0 < M - (2 * K + 1) then (u ⟨j.1 - 0, h.2⟩ : R) else 0
  let t1 : Fin M → R := fun j =>
    if h : K ≤ j.1 ∧ j.1 - K < M - (2 * K + 1) then (u ⟨j.1 - K, h.2⟩ : R) else 0
  let t2 : Fin M → R := fun j =>
    if h : K + 1 ≤ j.1 ∧ j.1 - (K + 1) < M - (2 * K + 1) then (u ⟨j.1 - (K + 1), h.2⟩ : R) else 0
  let t3 : Fin M → R := fun j =>
    if h : 2 * K + 1 ≤ j.1 ∧ j.1 - (2 * K + 1) < M - (2 * K + 1) then
      (u ⟨j.1 - (2 * K + 1), h.2⟩ : R) else 0
  have hpoint : ∀ j : Fin M, (qKPullback K M u j : R) = t0 j - t1 j - t2 j + t3 j := by
    intro j
    dsimp only [qKPullback, t0, t1, t2, t3]
    push_cast
    have hc0 : ((if h0 : j.1 < M - (2 * K + 1) then u ⟨j.1, h0⟩ else 0 : ℤ) : R) =
        if h : 0 ≤ j.1 ∧ j.1 - 0 < M - (2 * K + 1) then (u ⟨j.1 - 0, h.2⟩ : R) else 0 := by
      by_cases hj : j.1 < M - (2 * K + 1) <;> simp [hj]
    have hc1 : ((if h1 : K ≤ j.1 ∧ j.1 - K < M - (2 * K + 1) then u ⟨j.1 - K, h1.2⟩ else 0 : ℤ) : R) =
        if h : K ≤ j.1 ∧ j.1 - K < M - (2 * K + 1) then (u ⟨j.1 - K, h.2⟩ : R) else 0 := by
      split_ifs <;> simp
    have hc2 : ((if h2 : K + 1 ≤ j.1 ∧ j.1 - (K + 1) < M - (2 * K + 1) then
          u ⟨j.1 - (K + 1), h2.2⟩ else 0 : ℤ) : R) =
        if h : K + 1 ≤ j.1 ∧ j.1 - (K + 1) < M - (2 * K + 1) then
          (u ⟨j.1 - (K + 1), h.2⟩ : R) else 0 := by
      split_ifs <;> simp
    have hc3 : ((if h3 : 2 * K + 1 ≤ j.1 ∧ j.1 - (2 * K + 1) < M - (2 * K + 1) then
          u ⟨j.1 - (2 * K + 1), h3.2⟩ else 0 : ℤ) : R) =
        if h : 2 * K + 1 ≤ j.1 ∧ j.1 - (2 * K + 1) < M - (2 * K + 1) then
          (u ⟨j.1 - (2 * K + 1), h.2⟩ : R) else 0 := by
      split_ifs <;> simp
    rw [hc0, hc1, hc2, hc3]
  have hsplit : ∑ j : Fin M, g j.1 * (qKPullback K M u j : R) =
      (∑ j : Fin M, g j.1 * t0 j) - (∑ j : Fin M, g j.1 * t1 j) -
      (∑ j : Fin M, g j.1 * t2 j) + (∑ j : Fin M, g j.1 * t3 j) := by
    simp_rw [hpoint, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit]
  have hs0 := shift_term_sum K M 0 (by omega) hM g (fun i => (u i : R))
  have hs1 := shift_term_sum K M K (by omega) hM g (fun i => (u i : R))
  have hs2 := shift_term_sum K M (K + 1) (by omega) hM g (fun i => (u i : R))
  have hs3 := shift_term_sum K M (2 * K + 1) (by omega) hM g (fun i => (u i : R))
  dsimp only [t0, t1, t2, t3]
  rw [hs0, hs1, hs2, hs3]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h0 : i.1 + 0 = i.1 := by omega
  have h2 : i.1 + (K + 1) = i.1 + K + 1 := by omega
  have h3 : i.1 + (2 * K + 1) = i.1 + 2 * K + 1 := by omega
  rw [h0, h2, h3]
  ring

private lemma qKPullback_ker_eq (K M : ℕ) (hM : 2 * K + 2 ≤ M)
    (ε : ℕ → ℕ) (u : Fin (M - (2 * K + 1)) → ℤ) (m : ℕ) :
    ∑ j : Fin M, (ε (m + j.1) : ℤ) * qKPullback K M u j =
      ∑ i : Fin (M - (2 * K + 1)), epsDipole K ε (m + i.1) * u i := by
  have h := qKPullback_sum_eq (R := ℤ) K M hM (fun t => (ε (m + t) : ℤ)) u
  simpa only [epsDipole, add_assoc, Int.cast_id] using h

private lemma qKPullback_poly_eval (K M : ℕ) (hM : 2 * K + 2 ≤ M)
    (u : Fin (M - (2 * K + 1)) → ℤ) :
    ∑ j : Fin M, (qKPullback K M u j : ℝ) * (3 / 2 : ℝ) ^ j.1 =
      (1 - (3 / 2 : ℝ) ^ K) * (1 - (3 / 2 : ℝ) ^ (K + 1)) *
        ∑ i : Fin (M - (2 * K + 1)), (u i : ℝ) * (3 / 2 : ℝ) ^ i.1 := by
  have h := qKPullback_sum_eq (R := ℝ) K M hM (fun t => (3 / 2 : ℝ) ^ t) u
  have hcomm : ∑ j : Fin M, (qKPullback K M u j : ℝ) * (3 / 2 : ℝ) ^ j.1 =
      ∑ j : Fin M, (3 / 2 : ℝ) ^ j.1 * (qKPullback K M u j : ℝ) :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hcomm, h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 : (3 / 2 : ℝ) ^ (i.1 + K) = (3 / 2 : ℝ) ^ i.1 * (3 / 2 : ℝ) ^ K := pow_add _ _ _
  have h2 : (3 / 2 : ℝ) ^ (i.1 + K + 1) = (3 / 2 : ℝ) ^ i.1 * (3 / 2 : ℝ) ^ (K + 1) := by
    rw [show i.1 + K + 1 = i.1 + (K + 1) by omega, pow_add]
  have h3 : (3 / 2 : ℝ) ^ (i.1 + 2 * K + 1) =
      (3 / 2 : ℝ) ^ i.1 * (3 / 2 : ℝ) ^ K * (3 / 2 : ℝ) ^ (K + 1) := by
    rw [show i.1 + 2 * K + 1 = i.1 + K + (K + 1) by omega, pow_add, pow_add]
  rw [h1, h2, h3]
  ring

private lemma qKPullback_l1_le (K M : ℕ) (hM : 2 * K + 2 ≤ M)
    (u : Fin (M - (2 * K + 1)) → ℤ) :
    ∑ j : Fin M, |qKPullback K M u j| ≤ 4 * ∑ i : Fin (M - (2 * K + 1)), |u i| := by
  let a0 : Fin M → ℤ := fun j =>
    if h : 0 ≤ j.1 ∧ j.1 - 0 < M - (2 * K + 1) then |u ⟨j.1 - 0, h.2⟩| else 0
  let a1 : Fin M → ℤ := fun j =>
    if h : K ≤ j.1 ∧ j.1 - K < M - (2 * K + 1) then |u ⟨j.1 - K, h.2⟩| else 0
  let a2 : Fin M → ℤ := fun j =>
    if h : K + 1 ≤ j.1 ∧ j.1 - (K + 1) < M - (2 * K + 1) then |u ⟨j.1 - (K + 1), h.2⟩| else 0
  let a3 : Fin M → ℤ := fun j =>
    if h : 2 * K + 1 ≤ j.1 ∧ j.1 - (2 * K + 1) < M - (2 * K + 1) then
      |u ⟨j.1 - (2 * K + 1), h.2⟩| else 0
  have hpt : ∀ j : Fin M, |qKPullback K M u j| ≤ a0 j + a1 j + a2 j + a3 j := by
    intro j
    dsimp only [qKPullback, a0, a1, a2, a3]
    have h0 : |if h : j.1 < M - (2 * K + 1) then u ⟨j.1, h⟩ else 0| =
        if h : 0 ≤ j.1 ∧ j.1 - 0 < M - (2 * K + 1) then |u ⟨j.1 - 0, h.2⟩| else 0 := by
      by_cases hj : j.1 < M - (2 * K + 1) <;> simp [hj]
    have h1 : |if h : K ≤ j.1 ∧ j.1 - K < M - (2 * K + 1) then u ⟨j.1 - K, h.2⟩ else 0| =
        if h : K ≤ j.1 ∧ j.1 - K < M - (2 * K + 1) then |u ⟨j.1 - K, h.2⟩| else 0 := by
      split_ifs <;> simp
    have h2 : |if h : K + 1 ≤ j.1 ∧ j.1 - (K + 1) < M - (2 * K + 1) then
          u ⟨j.1 - (K + 1), h.2⟩ else 0| =
        if h : K + 1 ≤ j.1 ∧ j.1 - (K + 1) < M - (2 * K + 1) then
          |u ⟨j.1 - (K + 1), h.2⟩| else 0 := by
      split_ifs <;> simp
    have h3 : |if h : 2 * K + 1 ≤ j.1 ∧ j.1 - (2 * K + 1) < M - (2 * K + 1) then
          u ⟨j.1 - (2 * K + 1), h.2⟩ else 0| =
        if h : 2 * K + 1 ≤ j.1 ∧ j.1 - (2 * K + 1) < M - (2 * K + 1) then
          |u ⟨j.1 - (2 * K + 1), h.2⟩| else 0 := by
      split_ifs <;> simp
    rw [← h0, ← h1, ← h2, ← h3]
    have t1 := abs_add_le
      ((if h0 : j.1 < M - (2 * K + 1) then u ⟨j.1, h0⟩ else 0)
        - (if h1 : K ≤ j.1 ∧ j.1 - K < M - (2 * K + 1) then u ⟨j.1 - K, h1.2⟩ else 0)
        - (if h2 : K + 1 ≤ j.1 ∧ j.1 - (K + 1) < M - (2 * K + 1) then u ⟨j.1 - (K + 1), h2.2⟩ else 0))
      (if h3 : 2 * K + 1 ≤ j.1 ∧ j.1 - (2 * K + 1) < M - (2 * K + 1) then
        u ⟨j.1 - (2 * K + 1), h3.2⟩ else 0)
    have t2 := abs_sub
      ((if h0 : j.1 < M - (2 * K + 1) then u ⟨j.1, h0⟩ else 0)
        - (if h1 : K ≤ j.1 ∧ j.1 - K < M - (2 * K + 1) then u ⟨j.1 - K, h1.2⟩ else 0))
      (if h2 : K + 1 ≤ j.1 ∧ j.1 - (K + 1) < M - (2 * K + 1) then u ⟨j.1 - (K + 1), h2.2⟩ else 0)
    have t3 := abs_sub
      (if h0 : j.1 < M - (2 * K + 1) then u ⟨j.1, h0⟩ else 0)
      (if h1 : K ≤ j.1 ∧ j.1 - K < M - (2 * K + 1) then u ⟨j.1 - K, h1.2⟩ else 0)
    linarith
  have hsum : ∑ j : Fin M, |qKPullback K M u j| ≤
      (∑ j : Fin M, a0 j) + (∑ j : Fin M, a1 j) + (∑ j : Fin M, a2 j) + (∑ j : Fin M, a3 j) := by
    calc ∑ j : Fin M, |qKPullback K M u j|
        ≤ ∑ j : Fin M, (a0 j + a1 j + a2 j + a3 j) := Finset.sum_le_sum (fun j _ => hpt j)
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hs0 := shift_term_sum (R := ℤ) K M 0 (by omega) hM (fun _ => (1 : ℤ)) (fun i => |u i|)
  have hs1 := shift_term_sum (R := ℤ) K M K (by omega) hM (fun _ => (1 : ℤ)) (fun i => |u i|)
  have hs2 := shift_term_sum (R := ℤ) K M (K + 1) (by omega) hM (fun _ => (1 : ℤ)) (fun i => |u i|)
  have hs3 := shift_term_sum (R := ℤ) K M (2 * K + 1) (by omega) hM (fun _ => (1 : ℤ)) (fun i => |u i|)
  simp only [one_mul] at hs0 hs1 hs2 hs3
  dsimp only [a0, a1, a2, a3] at hsum
  rw [hs0, hs1, hs2, hs3] at hsum
  linarith

private lemma qKPullback_ne_zero (K M : ℕ) (hK : 1 ≤ K) (hM : 2 * K + 2 ≤ M)
    (u : Fin (M - (2 * K + 1)) → ℤ) (hu : u ≠ 0) :
    qKPullback K M u ≠ 0 := by
  have hex : ∃ n : ℕ, ∃ h : n < M - (2 * K + 1), u ⟨n, h⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    ext i
    exact hall i.1 i.2
  classical
  let n0 := Nat.find hex
  obtain ⟨hn0_lt, hn0_ne⟩ := Nat.find_spec hex
  have hn0_min : ∀ k < n0, ∀ hk : k < M - (2 * K + 1), u ⟨k, hk⟩ = 0 := by
    intro k hk hk_lt
    by_contra hne
    exact Nat.find_min hex hk ⟨hk_lt, hne⟩
  intro hv0
  have hval := congr_fun hv0 ⟨n0, by omega⟩
  dsimp only [qKPullback, Pi.zero_apply] at hval
  have ht0 : (if h0 : n0 < M - (2 * K + 1) then u ⟨n0, h0⟩ else 0) = u ⟨n0, hn0_lt⟩ :=
    dite_eq_left_of_eq_true (eq_true hn0_lt)
  have ht1 : (if h1 : K ≤ n0 ∧ n0 - K < M - (2 * K + 1) then u ⟨n0 - K, h1.2⟩ else 0) = 0 := by
    split_ifs with h1
    · exact hn0_min (n0 - K) (by omega) h1.2
    · rfl
  have ht2 : (if h2 : K + 1 ≤ n0 ∧ n0 - (K + 1) < M - (2 * K + 1) then
      u ⟨n0 - (K + 1), h2.2⟩ else 0) = 0 := by
    split_ifs with h2
    · exact hn0_min (n0 - (K + 1)) (by omega) h2.2
    · rfl
  have ht3 : (if h3 : 2 * K + 1 ≤ n0 ∧ n0 - (2 * K + 1) < M - (2 * K + 1) then
      u ⟨n0 - (2 * K + 1), h3.2⟩ else 0) = 0 := by
    split_ifs with h3
    · exact hn0_min (n0 - (2 * K + 1)) (by omega) h3.2
    · rfl
  rw [ht0, ht1, ht2, ht3] at hval
  exact hn0_ne (by linarith)

/-- **Theorem 2a — `Q_K(S)` Operator Pullback 1D Exclusion (`qK_operator_pullback_1D_exclusion`):**
If `1 ≤ K`, `2 * K + 2 ≤ M`, `u ≠ 0` lies in `ker_ℤ(W_{L, M - (2*K+1)}(epsDipole K ε))`, and
`v := qKPullback K M u` satisfies `2^(L + M - 1) * ‖v‖₁ ≤ 3^L * |intEvalThreeHalves v|`, then on
every positive `3/2`-orbit (`1 ≤ y 0`):
1. `Z_0(v) ≠ 0`,
2. `5 * 2^(2 * L) < 9 * (y 0 + 1)^2 * (3/2)^(2 * (M - 1)) * ‖v‖₂^2`, and
3. `2^L < (y 0 + 1) * (3/2)^(M - 1) * ‖v‖₁`. -/
theorem qK_operator_pullback_1D_exclusion (y ε : ℕ → ℕ) (K L M : ℕ)
    (hK : 1 ≤ K) (hM : 2 * K + 2 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (u : Fin (M - (2 * K + 1)) → ℤ)
    (hu_ne : u ≠ 0)
    (hker_u : ∀ m < L, ∑ i : Fin (M - (2 * K + 1)), epsDipole K ε (m + i.1) * u i = 0)
    (hP : (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |qKPullback K M u j|) ≤
      (3 : ℤ) ^ L * |intEvalThreeHalves (qKPullback K M u)|) :
    ∑ j : Fin M, (y j.1 : ℤ) * qKPullback K M u j ≠ 0 ∧
    5 * (2 : ℝ) ^ (2 * L) <
      9 * ((y 0 : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
        (∑ j : Fin M, (qKPullback K M u j : ℝ) ^ 2) ∧
    (2 : ℝ) ^ L < ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) *
      (∑ j : Fin M, |(qKPullback K M u j : ℝ)|) := by
  let v := qKPullback K M u
  have hv_ne : v ≠ 0 := qKPullback_ne_zero K M hK hM u hu_ne
  have hv_ker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0 := by
    intro m hm
    rw [qKPullback_ker_eq K M hM ε u m]
    exact hker_u m hm
  have hZ0 := one_dim_positivity_Z0_nonvanishing y ε L M (by omega) hrec heps hy0 v hv_ne hv_ker hP
  have hnorm := one_dim_positivity_norm_exclusion y ε L M (by omega) hrec heps hy0 v hv_ne hv_ker hP
  exact ⟨hZ0, hnorm.1, hnorm.2⟩

private lemma two_transition_dipole_match_core (y ε : ℕ → ℕ) (K L M a b : ℕ) (s : ℤ)
    (hK : 1 ≤ K) (hM : 2 * K + 2 ≤ M)
    (hab : a < b) (hb : b < M - (2 * K + 1))
    (hs : s = 1 ∨ s = -1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (hmatch : ∀ m < L, epsDipole K ε (m + a) = s * epsDipole K ε (m + b))
    (hprod_lb : (16 : ℝ) ≤ (3 / 2 : ℝ) ^ L *
      (((3 / 2 : ℝ) ^ K - 1) * ((3 / 2 : ℝ) ^ (K + 1) - 1))) :
    (2 : ℝ) ^ L < 8 * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) := by
  let ia : Fin (M - (2 * K + 1)) := ⟨a, by omega⟩
  let ib : Fin (M - (2 * K + 1)) := ⟨b, hb⟩
  have hiab : ia ≠ ib := by
    intro h; have := congrArg Fin.val h; dsimp only [ia, ib] at this; omega
  let u : Fin (M - (2 * K + 1)) → ℤ := fun i => if i = ia then 1 else if i = ib then -s else 0
  have hu_ne : u ≠ 0 := by
    intro h0; have := congr_fun h0 ia; simp [u] at this
  have hsum_fn : ∀ f : Fin (M - (2 * K + 1)) → ℤ,
      ∑ i : Fin (M - (2 * K + 1)), f i * u i = f ia - s * f ib := by
    intro f
    have hsplit : ∑ i : Fin (M - (2 * K + 1)), f i * u i =
        ∑ i : Fin (M - (2 * K + 1)),
          ((if i = ia then f ia else 0) + (if i = ib then -(s * f ib) else 0)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [u]
      by_cases hia : i = ia
      · subst hia; simp [hiab]
      · by_cases hib : i = ib
        · subst hib; simp [hia]; ring
        · simp [hia, hib]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hker_u : ∀ m < L, ∑ i : Fin (M - (2 * K + 1)), epsDipole K ε (m + i.1) * u i = 0 := by
    intro m hm
    rw [hsum_fn (fun i => epsDipole K ε (m + i.1))]
    dsimp only [ia, ib]
    rw [hmatch m hm, sub_self]
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hu_l1 : ∑ i : Fin (M - (2 * K + 1)), |u i| = 2 := by
    have hsplit : ∑ i : Fin (M - (2 * K + 1)), |u i| =
        ∑ i : Fin (M - (2 * K + 1)),
          ((if i = ia then (1 : ℤ) else 0) + (if i = ib then (1 : ℤ) else 0)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [u]
      by_cases hia : i = ia
      · subst hia; simp [hiab]
      · by_cases hib : i = ib
        · subst hib; simp [hia, hs_abs]
        · simp [hia, hib]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hv_l1_Z : ∑ j : Fin M, |qKPullback K M u j| ≤ 8 := by
    have h := qKPullback_l1_le K M hM u
    rw [hu_l1] at h
    linarith
  have hPu : ∑ i : Fin (M - (2 * K + 1)), (u i : ℝ) * (3 / 2 : ℝ) ^ i.1 =
      (3 / 2 : ℝ) ^ a - (s : ℝ) * (3 / 2 : ℝ) ^ b := by
    have hsplit : ∑ i : Fin (M - (2 * K + 1)), (u i : ℝ) * (3 / 2 : ℝ) ^ i.1 =
        ∑ i : Fin (M - (2 * K + 1)),
          ((if i = ia then (3 / 2 : ℝ) ^ a else 0) +
           (if i = ib then -((s : ℝ) * (3 / 2 : ℝ) ^ b) else 0)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [u]
      by_cases hia : i = ia
      · subst hia; simp [hiab, ia]
      · by_cases hib : i = ib
        · subst hib; simp [hia, ib]
        · simp [hia, hib]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hPu_lb : (1 / 2 : ℝ) ≤ |∑ i : Fin (M - (2 * K + 1)), (u i : ℝ) * (3 / 2 : ℝ) ^ i.1| := by
    rw [hPu]
    have hpow_a : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
    have hpow_b : (3 / 2 : ℝ) ^ (a + 1) ≤ (3 / 2 : ℝ) ^ b :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hpow_b
    rcases hs with rfl | rfl
    · push_cast
      rw [one_mul, abs_sub_comm]
      have hdiff : (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ b - (3 / 2 : ℝ) ^ a := by linarith
      rw [abs_of_nonneg (by linarith)]
      exact hdiff
    · push_cast
      have hsum : (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ a - -1 * (3 / 2 : ℝ) ^ b := by linarith
      rw [abs_of_nonneg (by linarith)]
      exact hsum
  have hPv_lb : (1 / 2 : ℝ) * (((3 / 2 : ℝ) ^ K - 1) * ((3 / 2 : ℝ) ^ (K + 1) - 1)) ≤
      |∑ j : Fin M, (qKPullback K M u j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
    rw [qKPullback_poly_eval K M hM u, abs_mul, abs_mul]
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (K + 1) := one_le_pow₀ (by norm_num)
    have habs1 : |1 - (3 / 2 : ℝ) ^ K| = (3 / 2 : ℝ) ^ K - 1 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have habs2 : |1 - (3 / 2 : ℝ) ^ (K + 1)| = (3 / 2 : ℝ) ^ (K + 1) - 1 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [habs1, habs2]
    have hfac_nn : (0 : ℝ) ≤ ((3 / 2 : ℝ) ^ K - 1) * ((3 / 2 : ℝ) ^ (K + 1) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hPu_lb hfac_nn]
  have hP_R : (2 : ℝ) ^ (L + M - 1) * (∑ j : Fin M, |(qKPullback K M u j : ℝ)|) ≤
      (3 : ℝ) ^ L * |(intEvalThreeHalves (qKPullback K M u) : ℝ)| := by
    have hv_l1_R : ∑ j : Fin M, |(qKPullback K M u j : ℝ)| ≤ 8 := by exact_mod_cast hv_l1_Z
    have hprod : ∑ j : Fin M, |(qKPullback K M u j : ℝ)| ≤
        (3 / 2 : ℝ) ^ L * |∑ j : Fin M, (qKPullback K M u j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
      have hmul := mul_le_mul_of_nonneg_left hPv_lb (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ L)
      linarith
    rw [intEvalThreeHalves_cast_real (by omega) (qKPullback K M u), abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (M - 1))]
    have hexp : L + M - 1 = L + (M - 1) := by omega
    rw [hexp, pow_add]
    have hmul := mul_le_mul_of_nonneg_left hprod
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (M - 1))
    have h2ne : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hrew : (2 : ℝ) ^ L * (2 : ℝ) ^ (M - 1) *
        ((3 / 2 : ℝ) ^ L * |∑ j : Fin M, (qKPullback K M u j : ℝ) * (3 / 2 : ℝ) ^ j.1|) =
        (3 : ℝ) ^ L * ((2 : ℝ) ^ (M - 1) *
          |∑ j : Fin M, (qKPullback K M u j : ℝ) * (3 / 2 : ℝ) ^ j.1|) := by
      rw [div_pow]; field_simp [h2ne]
    linarith
  have hP : (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |qKPullback K M u j|) ≤
      (3 : ℤ) ^ L * |intEvalThreeHalves (qKPullback K M u)| := by exact_mod_cast hP_R
  have hl1 := (qK_operator_pullback_1D_exclusion y ε K L M hK hM hrec heps hy0 u hu_ne hker_u hP).2.2
  have hv_l1_R : ∑ j : Fin M, |(qKPullback K M u j : ℝ)| ≤ 8 := by exact_mod_cast hv_l1_Z
  have hfac_nn : (0 : ℝ) ≤ ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) := by positivity
  have hub := mul_le_mul_of_nonneg_left hv_l1_R hfac_nn
  linarith

/-- **Theorem 2b — Two-Transition Dipole-Match Exclusion (`two_transition_dipole_match_exclusion`):**
For `1 ≤ K`, `2 * K + 2 ≤ M`, `a < b < M - (2 * K + 1)`, `s ∈ {-1, 1}`, and **`8 ≤ L`**, if
`∀ m < L, epsDipole K ε (m + a) = s * epsDipole K ε (m + b)`, then on every positive `3/2`-orbit
(`1 ≤ y 0`): `2^L < 8 * (y 0 + 1) * (3/2)^(M - 1)`. -/
theorem two_transition_dipole_match_exclusion (y ε : ℕ → ℕ) (K L M a b : ℕ) (s : ℤ)
    (hK : 1 ≤ K) (hM : 2 * K + 2 ≤ M)
    (hab : a < b) (hb : b < M - (2 * K + 1))
    (hs : s = 1 ∨ s = -1) (hL : 8 ≤ L)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (hmatch : ∀ m < L, epsDipole K ε (m + a) = s * epsDipole K ε (m + b)) :
    (2 : ℝ) ^ L < 8 * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) := by
  refine two_transition_dipole_match_core y ε K L M a b s hK hM hab hb hs hrec heps hy0 hmatch ?_
  have h1 : (3 / 2 : ℝ) ^ 1 ≤ (3 / 2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK
  have h2 : (3 / 2 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (3 / 2 : ℝ) ^ 8 ≤ (3 / 2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL
  have hprod : (5 / 8 : ℝ) ≤ ((3 / 2 : ℝ) ^ K - 1) * ((3 / 2 : ℝ) ^ (K + 1) - 1) := by
    have ha : (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ K - 1 := by norm_num at h1; linarith
    have hb' : (5 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ (K + 1) - 1 := by norm_num at h2; linarith
    nlinarith
  have h3' : (6561 / 256 : ℝ) ≤ (3 / 2 : ℝ) ^ L := by norm_num at h3; linarith
  nlinarith

/-- **Theorem 2c — Two-Transition Dipole-Match Exclusion for `K ≥ 2`
(`two_transition_dipole_match_exclusion_K2`):**
Specialization of `two_transition_dipole_match_exclusion` for `2 ≤ K` with tightened threshold
**`5 ≤ L`**. -/
theorem two_transition_dipole_match_exclusion_K2 (y ε : ℕ → ℕ) (K L M a b : ℕ) (s : ℤ)
    (hK : 2 ≤ K) (hM : 2 * K + 2 ≤ M)
    (hab : a < b) (hb : b < M - (2 * K + 1))
    (hs : s = 1 ∨ s = -1) (hL : 5 ≤ L)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (hmatch : ∀ m < L, epsDipole K ε (m + a) = s * epsDipole K ε (m + b)) :
    (2 : ℝ) ^ L < 8 * ((y 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ (M - 1) := by
  refine two_transition_dipole_match_core y ε K L M a b s (by omega) hM hab hb hs hrec heps hy0 hmatch ?_
  have h1 : (3 / 2 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK
  have h2 : (3 / 2 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (3 / 2 : ℝ) ^ 5 ≤ (3 / 2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL
  have hprod : (95 / 32 : ℝ) ≤ ((3 / 2 : ℝ) ^ K - 1) * ((3 / 2 : ℝ) ^ (K + 1) - 1) := by
    have ha : (5 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ K - 1 := by norm_num at h1; linarith
    have hb' : (19 / 8 : ℝ) ≤ (3 / 2 : ℝ) ^ (K + 1) - 1 := by norm_num at h2; linarith
    nlinarith
  have h3' : (243 / 32 : ℝ) ≤ (3 / 2 : ℝ) ^ L := by norm_num at h3; linarith
  nlinarith

/-! ## Section 3: General Rational-Orbit 1D Exponential `P_v(3/2)`-Collapse -/

/-- **Theorem 3a — General Rational-Orbit 1D Exponential `P_v(3/2)`-Collapse
(`rational_orbit_one_dim_exponential_P32_collapse`):**
For any `1 ≤ q`, `a : ℕ → ℤ`, `ε : ℕ → ℕ` (`ε_t ≤ 1`, `2 * a(t + 1) = 3 * a t + q * ε t`),
`1 ≤ M`, and nonzero `v ∈ ker_ℤ(W_{L, M})` with `∑ j, a j * v j = 0`,
`|(a 0 : ℝ) + (q : ℝ) * c_N| * |P_v(3/2)| < (q : ℝ) * (2/3)^L * ∑ j, |v j|`,
with NO `|a 0 / q + c_N| ≥ 1` assumption. -/
theorem rational_orbit_one_dim_exponential_P32_collapse (a : ℕ → ℤ) (ε : ℕ → ℕ)
    (q L M : ℕ) (hq : 1 ≤ q) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (heps : ∀ t, ε t ≤ 1)
    (v : Fin M → ℤ)
    (hv_ne : v ≠ 0)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0)
    (hZ0 : ∑ j : Fin M, a j.1 * v j = 0) :
    |(a 0 : ℝ) + (q : ℝ) *
        (∑ k ∈ Finset.range (L + M - 1), (ε k : ℝ) * (2 : ℝ) ^ k / (3 : ℝ) ^ (k + 1))| *
      |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| <
    (q : ℝ) * (2 / 3 : ℝ) ^ L * (∑ j : Fin M, |(v j : ℝ)|) := by
  set N : ℕ := L + M - 1
  rw [← tailRem_zero ε N]
  let cN : ℝ := tailRem ε N 0
  have ha_exact : ∀ t ≤ N,
      (a t : ℝ) = (3 / 2 : ℝ) ^ t * ((a 0 : ℝ) + (q : ℝ) * cN) - (q : ℝ) * tailRem ε N t := by
    intro t ht
    induction t with
    | zero =>
      rw [pow_zero, one_mul]
      dsimp only [cN]; ring
    | succ k ih =>
      have hk : k < N := by omega
      have ih' := ih (Nat.le_of_lt hk)
      have hrecR : (2 : ℝ) * (a (k + 1) : ℝ) = 3 * (a k : ℝ) + (q : ℝ) * (ε k : ℝ) := by
        exact_mod_cast hrec k
      have hrk := tailRem_rec ε N k hk
      rw [ih'] at hrecR
      rw [pow_succ]
      linear_combination (1 / 2 : ℝ) * hrecR + (q : ℝ) / 2 * hrk
  have hZL_mul := (kernel_Z_recurrence_and_dvd_int a ε q M L (fun t _ => hrec t) v hker).1 L le_rfl
  rw [hZ0, mul_zero] at hZL_mul
  have hZL : ∑ j : Fin M, a (L + j.1) * v j = 0 :=
    (mul_eq_zero.mp hZL_mul).resolve_left (pow_ne_zero _ (by norm_num))
  have hZL_R : ∑ j : Fin M, (a (L + j.1) : ℝ) * (v j : ℝ) = 0 := by exact_mod_cast hZL
  have hident : (3 / 2 : ℝ) ^ L * ((a 0 : ℝ) + (q : ℝ) * cN) *
      (∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1) =
      (q : ℝ) * ∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ) := by
    have hsub : ∑ j : Fin M, (a (L + j.1) : ℝ) * (v j : ℝ) =
        (3 / 2 : ℝ) ^ L * ((a 0 : ℝ) + (q : ℝ) * cN) *
          (∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1) -
        (q : ℝ) * ∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hjN : L + j.1 ≤ N := by omega
      rw [ha_exact (L + j.1) hjN, pow_add]; ring
    linarith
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
          · have hvj0 : (0 : ℝ) < |(v j0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hj0)
            exact mul_lt_of_lt_one_left hvj0 (tailRem_lt_one ε heps N _)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have habs_eq : (3 / 2 : ℝ) ^ L * |(a 0 : ℝ) + (q : ℝ) * cN| *
      |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| =
      (q : ℝ) * |∑ j : Fin M, tailRem ε N (L + j.1) * (v j : ℝ)| := by
    have h := congrArg abs hident
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ L),
      abs_of_nonneg (le_of_lt hq_pos)] at h
    exact h
  have hstrict : (3 / 2 : ℝ) ^ L * |(a 0 : ℝ) + (q : ℝ) * cN| *
      |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| < (q : ℝ) * ∑ j : Fin M, |(v j : ℝ)| := by
    rw [habs_eq]
    exact mul_lt_mul_of_pos_left hrhs_lt hq_pos
  have hmul := mul_lt_mul_of_pos_left hstrict (by positivity : (0 : ℝ) < (2 / 3 : ℝ) ^ L)
  have hcancel : (2 / 3 : ℝ) ^ L * ((3 / 2 : ℝ) ^ L * |(a 0 : ℝ) + (q : ℝ) * cN| *
      |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1|) =
      |(a 0 : ℝ) + (q : ℝ) * cN| * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| := by
    have h1 : (2 / 3 : ℝ) ^ L * (3 / 2 : ℝ) ^ L = 1 := by
      rw [← mul_pow]; norm_num
    calc (2 / 3 : ℝ) ^ L * ((3 / 2 : ℝ) ^ L * |(a 0 : ℝ) + (q : ℝ) * cN| *
            |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1|)
        = ((2 / 3 : ℝ) ^ L * (3 / 2 : ℝ) ^ L) *
            (|(a 0 : ℝ) + (q : ℝ) * cN| * |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1|) := by ring
      _ = _ := by rw [h1, one_mul]
  rw [hcancel] at hmul
  linarith

private lemma signed_orbit_upper_bound (a : ℕ → ℤ) (ε : ℕ → ℕ) (q : ℕ)
    (hrec : ∀ t, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (heps : ∀ t, ε t ≤ 1) :
    ∀ t, |(a t : ℝ)| + (q : ℝ) ≤ (3 / 2 : ℝ) ^ t * (|(a 0 : ℝ)| + (q : ℝ)) := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    have hstep : |(a (k + 1) : ℝ)| + (q : ℝ) ≤ (3 / 2 : ℝ) * (|(a k : ℝ)| + (q : ℝ)) := by
      have hr : (2 : ℝ) * (a (k + 1) : ℝ) = 3 * (a k : ℝ) + (q : ℝ) * (ε k : ℝ) := by
        exact_mod_cast hrec k
      have habs : (2 : ℝ) * |(a (k + 1) : ℝ)| ≤ 3 * |(a k : ℝ)| + (q : ℝ) := by
        have h1 : |(2 : ℝ) * (a (k + 1) : ℝ)| = (2 : ℝ) * |(a (k + 1) : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
        have h2 : |3 * (a k : ℝ) + (q : ℝ) * (ε k : ℝ)| ≤
            |3 * (a k : ℝ)| + |(q : ℝ) * (ε k : ℝ)| := abs_add_le _ _
        have h3 : |3 * (a k : ℝ)| = 3 * |(a k : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
        have h4 : |(q : ℝ) * (ε k : ℝ)| ≤ (q : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q), abs_of_nonneg (Nat.cast_nonneg _)]
          have he : (ε k : ℝ) ≤ 1 := by exact_mod_cast heps k
          exact mul_le_of_le_one_right (Nat.cast_nonneg q) he
        rw [hr] at h1
        linarith
      linarith
    calc |(a (k + 1) : ℝ)| + (q : ℝ)
        ≤ (3 / 2 : ℝ) * (|(a k : ℝ)| + (q : ℝ)) := hstep
      _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * (|(a 0 : ℝ)| + (q : ℝ))) := by gcongr
      _ = (3 / 2 : ℝ) ^ (k + 1) * (|(a 0 : ℝ)| + (q : ℝ)) := by rw [pow_succ]; ring

private lemma signed_orbit_l2_sq_upper_bound (a : ℕ → ℤ) (ε : ℕ → ℕ) (q M : ℕ)
    (hq : 1 ≤ q) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (heps : ∀ t, ε t ≤ 1) :
    5 * (∑ j : Fin M, (a j.1 : ℝ) ^ 2) <
      9 * (|(a 0 : ℝ)| + (q : ℝ)) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) := by
  obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
  clear hM
  simp only [Nat.add_sub_cancel]
  have hgeom : ∑ j : Fin (K + 1), (9 / 4 : ℝ) ^ j.1 =
      (9 / 5 : ℝ) * (9 / 4 : ℝ) ^ K - 4 / 5 := by
    induction K with
    | zero => norm_num
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]; ring
  have hsum_le : ∑ j : Fin (K + 1), (a j.1 : ℝ) ^ 2 ≤
      (|(a 0 : ℝ)| + (q : ℝ)) ^ 2 * ∑ j : Fin (K + 1), (9 / 4 : ℝ) ^ j.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have ha_ub : |(a j.1 : ℝ)| ≤ (3 / 2 : ℝ) ^ j.1 * (|(a 0 : ℝ)| + (q : ℝ)) := by
      have h := signed_orbit_upper_bound a ε q hrec heps j.1
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith
    have hsq_j : (a j.1 : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) ^ j.1 * (|(a 0 : ℝ)| + (q : ℝ))) ^ 2 := by
      rw [← sq_abs (a j.1 : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) ha_ub 2
    have hpow : ((3 / 2 : ℝ) ^ j.1 * (|(a 0 : ℝ)| + (q : ℝ))) ^ 2 =
        (|(a 0 : ℝ)| + (q : ℝ)) ^ 2 * (9 / 4 : ℝ) ^ j.1 := by
      rw [mul_pow, ← pow_mul, mul_comm j.1 2, pow_mul]; norm_num; ring
    linarith
  have hpow94 : (9 / 4 : ℝ) ^ K = (3 / 2 : ℝ) ^ (2 * K) := by rw [pow_mul]; norm_num
  have hq_pos : (0 : ℝ) < (|(a 0 : ℝ)| + (q : ℝ)) ^ 2 := by
    have h1 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have h2 : (0 : ℝ) ≤ |(a 0 : ℝ)| := abs_nonneg _
    positivity
  rw [hgeom, hpow94] at hsum_le
  nlinarith

/-- **Theorem 3b — Rational-Orbit Norm-Threshold `P_v(3/2)`-Collapse Corollary
(`rational_orbit_norm_threshold_P32_collapse`):**
Under the hypotheses of `rational_orbit_one_dim_exponential_P32_collapse`, the short-vector norm
threshold `9 * (|a 0| + q)^2 * (3/2)^(2 * (M - 1)) * ‖v‖₂^2 ≤ 5 * 2^(2 * L)` automatically forces
`∑ j, a j * v j = 0` and hence the full exponential `P_v(3/2)`-collapse bound. -/
theorem rational_orbit_norm_threshold_P32_collapse (a : ℕ → ℤ) (ε : ℕ → ℕ)
    (q L M : ℕ) (hq : 1 ≤ q) (hM : 1 ≤ M)
    (hrec : ∀ t, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ))
    (heps : ∀ t, ε t ≤ 1)
    (v : Fin M → ℤ)
    (hv_ne : v ≠ 0)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0)
    (hshort : 9 * (|(a 0 : ℝ)| + (q : ℝ)) ^ 2 * (3 / 2 : ℝ) ^ (2 * (M - 1)) *
      (∑ j : Fin M, (v j : ℝ) ^ 2) ≤ 5 * (2 : ℝ) ^ (2 * L)) :
    ∑ j : Fin M, a j.1 * v j = 0 ∧
    |(a 0 : ℝ) + (q : ℝ) *
        (∑ k ∈ Finset.range (L + M - 1), (ε k : ℝ) * (2 : ℝ) ^ k / (3 : ℝ) ^ (k + 1))| *
      |∑ j : Fin M, (v j : ℝ) * (3 / 2 : ℝ) ^ j.1| <
    (q : ℝ) * (2 / 3 : ℝ) ^ L * (∑ j : Fin M, |(v j : ℝ)|) := by
  have hZ0 : ∑ j : Fin M, a j.1 * v j = 0 := by
    by_contra hne
    have hdvd : (2 : ℤ) ^ L ∣ ∑ j : Fin M, a j.1 * v j :=
      (kernel_Z_recurrence_and_dvd_int a ε q M L (fun t _ => hrec t) v hker).2
    have hle_Z : (2 : ℤ) ^ L ≤ |∑ j : Fin M, a j.1 * v j| :=
      Int.le_of_dvd (abs_pos.mpr hne) (dvd_abs_of_dvd hdvd)
    have hle_R : (2 : ℝ) ^ L ≤ |∑ j : Fin M, (a j.1 : ℝ) * (v j : ℝ)| := by exact_mod_cast hle_Z
    have hsq : (2 : ℝ) ^ (2 * L) ≤ (∑ j : Fin M, (a j.1 : ℝ) * (v j : ℝ)) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) hle_R 2
      rw [sq_abs, ← pow_mul, mul_comm L 2] at h2
      exact h2
    have hcs : (∑ j : Fin M, (a j.1 : ℝ) * (v j : ℝ)) ^ 2 ≤
        (∑ j : Fin M, (a j.1 : ℝ) ^ 2) * (∑ j : Fin M, (v j : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin M => (a j.1 : ℝ)) (fun j : Fin M => (v j : ℝ))
    have ha_l2 := signed_orbit_l2_sq_upper_bound a ε q M hq hM hrec heps
    obtain ⟨j0, hj0⟩ : ∃ j : Fin M, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    have hv_sq_pos : (0 : ℝ) < ∑ j : Fin M, (v j : ℝ) ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨j0, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hj0)⟩
    have hmul := mul_lt_mul_of_pos_right ha_l2 hv_sq_pos
    linarith
  exact ⟨hZ0, rational_orbit_one_dim_exponential_P32_collapse a ε q L M hq hM hrec heps v hv_ne hker hZ0⟩

/-! ## Section 4: Converse Rigidity Theorem (`single_collapsing_vector_rational_orbit_extraction`) -/

/-- Cleared-denominator particular sequence `Yseq ε 0 = 0`, `Yseq ε (t + 1) = 3 * Yseq ε t + 2^t * ε t`. -/
def Yseq (ε : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | t + 1 => 3 * Yseq ε t + (2 : ℤ) ^ t * (ε t : ℤ)

/-- Integer homogeneous coordinate `A_int v = intEvalThreeHalves v = 2^(M - 1) * P_v(3/2)`. -/
def A_int {M : ℕ} (v : Fin M → ℤ) : ℤ := intEvalThreeHalves v

/-- Integer particular coordinate `B_int ε v = ∑ j, 2^(M - 1 - j) * Yseq ε j * v_j`. -/
def B_int (ε : ℕ → ℕ) {M : ℕ} (v : Fin M → ℤ) : ℤ :=
  ∑ j : Fin M, (2 : ℤ) ^ (M - 1 - j.1) * Yseq ε j.1 * v j

/-- Existence of a `2`-adic seed `r_N : ℤ` satisfying `2^N ∣ (3^N * r_N + Yseq ε N)`. -/
theorem exists_two_adic_seed_mod_two_pow (ε : ℕ → ℕ) (N : ℕ) :
    ∃ r_N : ℤ, (2 : ℤ) ^ N ∣ (3 ^ N * r_N + Yseq ε N) := by
  have h32 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
  have hcop : IsCoprime ((3 : ℤ) ^ N) ((2 : ℤ) ^ N) :=
    (h32.pow_left (m := N)).pow_right (n := N)
  obtain ⟨u, w, huw⟩ := hcop
  refine ⟨-u * Yseq ε N, w * Yseq ε N, ?_⟩
  have h1 : 3 ^ N * (-u * Yseq ε N) + Yseq ε N = (1 - u * 3 ^ N) * Yseq ε N := by ring
  rw [h1]
  have h2 : 1 - u * 3 ^ N = w * (2 : ℤ) ^ N := by linarith
  rw [h2]
  ring

private lemma two_adic_orbit_of_seed (ε : ℕ → ℕ) (N : ℕ) (r_N : ℤ)
    (hrN : (2 : ℤ) ^ N ∣ (3 ^ N * r_N + Yseq ε N)) :
    ∃ a : ℕ → ℤ,
      (∀ t ≤ N, (2 : ℤ) ^ t * a t = 3 ^ t * r_N + Yseq ε t) ∧
      (∀ t < N, 2 * a (t + 1) = 3 * a t + (ε t : ℤ)) := by
  have hdvd_all : ∀ k ≤ N, (2 : ℤ) ^ (N - k) ∣ (3 ^ (N - k) * r_N + Yseq ε (N - k)) := by
    intro k hk
    induction k with
    | zero => simpa using hrN
    | succ m ih =>
      have hm : m ≤ N := by omega
      have ih' := ih hm
      set t := N - (m + 1)
      have hsucc : N - m = t + 1 := by omega
      rw [hsucc] at ih'
      have hrel : 3 ^ (t + 1) * r_N + Yseq ε (t + 1) =
          3 * (3 ^ t * r_N + Yseq ε t) + (2 : ℤ) ^ t * (ε t : ℤ) := by
        simp only [Yseq, pow_succ]
        ring
      have hdvd_t : (2 : ℤ) ^ t ∣ (3 ^ (t + 1) * r_N + Yseq ε (t + 1)) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_succ t)) ih'
      rw [hrel] at hdvd_t
      have hdvd_3 : (2 : ℤ) ^ t ∣ 3 * (3 ^ t * r_N + Yseq ε t) := by
        have hsub := dvd_sub hdvd_t (dvd_mul_right ((2 : ℤ) ^ t) (ε t : ℤ))
        simpa using hsub
      have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
      have hcop : IsCoprime ((2 : ℤ) ^ t) (3 : ℤ) := h23.pow_left (m := t)
      exact hcop.dvd_of_dvd_mul_left hdvd_3
  have hdvd_t : ∀ t ≤ N, (2 : ℤ) ^ t ∣ (3 ^ t * r_N + Yseq ε t) := by
    intro t ht
    have h := hdvd_all (N - t) (by omega)
    rwa [show N - (N - t) = t by omega] at h
  let a : ℕ → ℤ := fun t => (3 ^ t * r_N + Yseq ε t) / (2 : ℤ) ^ t
  have ha_mul : ∀ t ≤ N, (2 : ℤ) ^ t * a t = 3 ^ t * r_N + Yseq ε t := by
    intro t ht
    exact Int.mul_ediv_cancel' (hdvd_t t ht)
  refine ⟨a, ha_mul, ?_⟩
  intro t ht
  have h1 := ha_mul t (by omega)
  have h2 := ha_mul (t + 1) (by omega)
  have hrel : 3 ^ (t + 1) * r_N + Yseq ε (t + 1) =
      3 * (3 ^ t * r_N + Yseq ε t) + (2 : ℤ) ^ t * (ε t : ℤ) := by
    simp only [Yseq, pow_succ]
    ring
  have hmul : (2 : ℤ) ^ t * (2 * a (t + 1)) = (2 : ℤ) ^ t * (3 * a t + (ε t : ℤ)) := by
    calc (2 : ℤ) ^ t * (2 * a (t + 1))
        = (2 : ℤ) ^ (t + 1) * a (t + 1) := by rw [pow_succ]; ring
      _ = 3 ^ (t + 1) * r_N + Yseq ε (t + 1) := h2
      _ = 3 * (3 ^ t * r_N + Yseq ε t) + (2 : ℤ) ^ t * (ε t : ℤ) := hrel
      _ = 3 * ((2 : ℤ) ^ t * a t) + (2 : ℤ) ^ t * (ε t : ℤ) := by rw [← h1]
      _ = (2 : ℤ) ^ t * (3 * a t + (ε t : ℤ)) := by ring
  exact mul_left_cancel₀ (pow_ne_zero t (by norm_num)) hmul

/-- **Lemma 4a — `2`-Adic Divisibility for Hankel Kernel Vectors (`collapsing_two_adic_dvd`):**
For any `v ∈ ker_ℤ(W_{L, M})` (`1 ≤ M`), `N := L + M - 1`, and any `r_N : ℤ` with
`2^N ∣ (3^N * r_N + Yseq ε N)`, we have `2^N ∣ (r_N * A_int v + B_int ε v)`. -/
theorem collapsing_two_adic_dvd (ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
    (r_N : ℤ) (hrN : (2 : ℤ) ^ (L + M - 1) ∣ (3 ^ (L + M - 1) * r_N + Yseq ε (L + M - 1)))
    (v : Fin M → ℤ)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0) :
    (2 : ℤ) ^ (L + M - 1) ∣ (r_N * A_int v + B_int ε v) := by
  set N : ℕ := L + M - 1
  obtain ⟨a, ha_mul, ha_rec⟩ := two_adic_orbit_of_seed ε N r_N hrN
  have ha_rec1 : ∀ t < L + M - 1, 2 * a (t + 1) = 3 * a t + (1 : ℕ) * (ε t : ℤ) := by
    intro t ht; simpa using ha_rec t ht
  have hdvdL : (2 : ℤ) ^ L ∣ ∑ j : Fin M, a j.1 * v j :=
    (kernel_Z_recurrence_and_dvd_int a ε 1 M L ha_rec1 v hker).2
  have hsum_eq : (2 : ℤ) ^ (M - 1) * (∑ j : Fin M, a j.1 * v j) = r_N * A_int v + B_int ε v := by
    dsimp only [A_int, B_int, intEvalThreeHalves]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hjN : j.1 ≤ N := by omega
    have hjM : j.1 ≤ M - 1 := by omega
    have h2pow : (2 : ℤ) ^ (M - 1) = (2 : ℤ) ^ (M - 1 - j.1) * (2 : ℤ) ^ j.1 := by
      rw [← pow_add, show M - 1 - j.1 + j.1 = M - 1 by omega]
    calc (2 : ℤ) ^ (M - 1) * (a j.1 * v j)
        = (2 : ℤ) ^ (M - 1 - j.1) * ((2 : ℤ) ^ j.1 * a j.1) * v j := by rw [h2pow]; ring
      _ = (2 : ℤ) ^ (M - 1 - j.1) * (3 ^ j.1 * r_N + Yseq ε j.1) * v j := by rw [ha_mul j.1 hjN]
      _ = r_N * (v j * (2 : ℤ) ^ (M - 1 - j.1) * 3 ^ j.1) +
          (2 : ℤ) ^ (M - 1 - j.1) * Yseq ε j.1 * v j := by ring
  rw [← hsum_eq]
  have hexp : N = (M - 1) + L := by omega
  rw [hexp, pow_add]
  exact mul_dvd_mul_left ((2 : ℤ) ^ (M - 1)) hdvdL

/-- **Lemma 4b — Real Approximation for Hankel Kernel Vectors (`collapsing_real_approx`):**
For any nonzero `v ∈ ker_ℤ(W_{L, M})` (`1 ≤ M`, `ε_t ≤ 1`) and `N := L + M - 1`:
`|(B_int ε v : ℝ) - c_N * (A_int v : ℝ)| < ((2 : ℝ)^N / (3 : ℝ)^L) * ∑ j, |(v j : ℝ)|`. -/
theorem collapsing_real_approx (ε : ℕ → ℕ) (L M : ℕ) (hM : 1 ≤ M)
    (heps : ∀ t, ε t ≤ 1)
    (v : Fin M → ℤ)
    (hv_ne : v ≠ 0)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0) :
    |(B_int ε v : ℝ) -
        (∑ k ∈ Finset.range (L + M - 1), (ε k : ℝ) * (2 : ℝ) ^ k / (3 : ℝ) ^ (k + 1)) *
          (A_int v : ℝ)| <
      ((2 : ℝ) ^ (L + M - 1) / (3 : ℝ) ^ L) * (∑ j : Fin M, |(v j : ℝ)|) := by
  set N : ℕ := L + M - 1
  rw [← tailRem_zero ε N]
  let cN : ℝ := tailRem ε N 0
  have hY_exact : ∀ t ≤ N,
      (Yseq ε t : ℝ) = (3 : ℝ) ^ t * cN - (2 : ℝ) ^ t * tailRem ε N t := by
    intro t ht
    induction t with
    | zero =>
      simp only [Yseq, Int.cast_zero, pow_zero, one_mul]
      dsimp only [cN]; ring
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
    have hjN : j.1 ≤ N := by omega
    have h2pow : (2 : ℝ) ^ (M - 1) = (2 : ℝ) ^ (M - 1 - j.1) * (2 : ℝ) ^ j.1 := by
      rw [← pow_add, show M - 1 - j.1 + j.1 = M - 1 by omega]
    rw [hY_exact j.1 hjN, h2pow]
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
      have hkerR : ∑ j : Fin M, (ε (m + j.1) : ℝ) * (v j : ℝ) = 0 := by
        exact_mod_cast hker m hm
      have hstep : 2 * (∑ j : Fin M, tailRem ε N ((m + 1) + j.1) * (v j : ℝ)) =
          3 * (∑ j : Fin M, tailRem ε N (m + j.1) * (v j : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hsum_eq : ∑ j : Fin M, 2 * (tailRem ε N ((m + 1) + j.1) * (v j : ℝ)) =
            ∑ j : Fin M, (3 * (tailRem ε N (m + j.1) * (v j : ℝ)) -
              (ε (m + j.1) : ℝ) * (v j : ℝ)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hidx : (m + 1) + j.1 = (m + j.1) + 1 := by omega
          have hlt : m + j.1 < N := by omega
          have hr := tailRem_rec ε N (m + j.1) hlt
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
      field_simp [h3L_ne]
      linarith
    rw [hsum0, h2N]
    ring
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
          · have hvj0 : (0 : ℝ) < |(v j0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hj0)
            exact mul_lt_of_lt_one_left hvj0 (tailRem_lt_one ε heps N _)
  rw [hB_L, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N / (3 : ℝ) ^ L)]
  exact mul_lt_mul_of_pos_left hrhs_lt (by positivity)

private lemma nat_factor_two_pow (d : ℕ) (hd : 0 < d) :
    ∃ k m : ℕ, d = 2 ^ k * m ∧ Odd m := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    by_cases heven : 2 ∣ n
    · obtain ⟨n', rfl⟩ := heven
      have hn'pos : 0 < n' := by omega
      have hn'lt : n' < 2 * n' := by omega
      obtain ⟨k, m, hm_eq, hm_odd⟩ := ih n' hn'lt hn'pos
      refine ⟨k + 1, m, ?_, hm_odd⟩
      rw [pow_succ, hm_eq]; ring
    · refine ⟨0, n, by simp, ?_⟩
      rw [Nat.odd_iff]
      omega

/-- **Theorem 4 — Converse Rigidity Theorem
(`single_collapsing_vector_rational_orbit_extraction`):**
If `v ∈ ker_ℤ(W_{L, M})` (`1 ≤ L`, `2 ≤ M`, `N := L + M - 1`) satisfies:
- `hne : A_int v ≠ 0 ∨ B_int ε v ≠ 0` (i.e. `v ∉ D(ker_ℚ(W_{L+1, M-1}))`),
- `hcoll : 3^L * |A_int v| < 2^N * ‖v‖₁`,
- `hnorm : ‖v‖₁ ≤ 3^L`,
then for any `2`-adic seed `r_N : ℤ` (`2^N ∣ (3^N * r_N + Yseq ε N)`), there exist `q : ℕ`,
`p : ℤ`, and `T : ℕ` such that:
1. `Odd q` and `1 ≤ q`,
2. `Int.gcd p q = 1`,
3. `1 ≤ T`, `T ≤ L + M - 1`, and `3^L < 2^T * ‖v‖₁`,
4. `q * 3^L < 2^T * ‖v‖₁` and `|p| * 3^L < 2 * 2^T * ‖v‖₁`,
5. `2^T ∣ (q * r_N - p)`. -/
theorem single_collapsing_vector_rational_orbit_extraction (ε : ℕ → ℕ) (L M : ℕ)
    (hL : 1 ≤ L) (hM : 2 ≤ M)
    (heps : ∀ t, ε t ≤ 1)
    (r_N : ℤ) (hrN : (2 : ℤ) ^ (L + M - 1) ∣ (3 ^ (L + M - 1) * r_N + Yseq ε (L + M - 1)))
    (v : Fin M → ℤ)
    (hker : ∀ m < L, ∑ j : Fin M, (ε (m + j.1) : ℤ) * v j = 0)
    (hne : A_int v ≠ 0 ∨ B_int ε v ≠ 0)
    (hcoll : (3 : ℤ) ^ L * |A_int v| < (2 : ℤ) ^ (L + M - 1) * (∑ j : Fin M, |v j|))
    (hnorm : (∑ j : Fin M, |v j|) ≤ (3 : ℤ) ^ L) :
    ∃ (q : ℕ) (p : ℤ) (T : ℕ),
      Odd q ∧ 1 ≤ q ∧
      Int.gcd p q = 1 ∧
      1 ≤ T ∧ T ≤ L + M - 1 ∧
      (3 : ℤ) ^ L < (2 : ℤ) ^ T * (∑ j : Fin M, |v j|) ∧
      (q : ℤ) * (3 : ℤ) ^ L < (2 : ℤ) ^ T * (∑ j : Fin M, |v j|) ∧
      |p| * (3 : ℤ) ^ L < 2 * (2 : ℤ) ^ T * (∑ j : Fin M, |v j|) ∧
      (2 : ℤ) ^ T ∣ ((q : ℤ) * r_N - p) := by
  have _ := hL
  set N : ℕ := L + M - 1
  have hv_ne : v ≠ 0 := by
    intro h0
    subst h0
    rcases hne with hA | hB
    · apply hA; simp [A_int, intEvalThreeHalves]
    · apply hB; simp [B_int]
  set A : ℤ := A_int v
  set B : ℤ := B_int ε v
  set d : ℕ := Int.gcd A B
  have hd_pos : 0 < d := by
    dsimp only [d]
    rcases hne with hA | hB
    · exact Int.gcd_pos_of_ne_zero_left B hA
    · exact Int.gcd_pos_of_ne_zero_right A hB
  obtain ⟨k, d_odd, hd_eq, hd_odd⟩ := nat_factor_two_pow d hd_pos
  have hd_odd_pos : 1 ≤ d_odd := by
    rcases hd_odd with ⟨m, rfl⟩; omega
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
    have h1 : d * 1 = d * Int.gcd A' B' := by rw [mul_one]; exact hmul
    exact (Nat.mul_left_cancel hd_pos h1).symm
  have happrox := collapsing_real_approx ε L M (by omega) heps v hv_ne hker
  have hdvdN := collapsing_two_adic_dvd ε L M (by omega) r_N hrN v hker
  -- Show k < N
  have hk_lt_N : k < N := by
    by_contra hge
    push Not at hge
    have h2Nd : (2 : ℤ) ^ N ∣ (d : ℤ) := by
      have h1 : (2 : ℤ) ^ N ∣ (2 : ℤ) ^ k := pow_dvd_pow 2 hge
      have h2 : (2 : ℤ) ^ k ∣ (d : ℤ) := ⟨(d_odd : ℤ), by exact_mod_cast hd_eq⟩
      exact dvd_trans h1 h2
    have h2NA : (2 : ℤ) ^ N ∣ A := dvd_trans h2Nd hdvdA
    have h2NB : (2 : ℤ) ^ N ∣ B := dvd_trans h2Nd hdvdB
    have hA_lt : |A| < (2 : ℤ) ^ N := by
      have h3L_pos : (0 : ℤ) < (3 : ℤ) ^ L := by positivity
      have h1 : (3 : ℤ) ^ L * |A| < (2 : ℤ) ^ N * (3 : ℤ) ^ L := by
        calc (3 : ℤ) ^ L * |A|
            < (2 : ℤ) ^ N * (∑ j : Fin M, |v j|) := hcoll
          _ ≤ (2 : ℤ) ^ N * (3 : ℤ) ^ L := mul_le_mul_of_nonneg_left hnorm (by positivity)
      nlinarith
    have hA0 : A = 0 := by
      by_contra hAne
      have hle : (2 : ℤ) ^ N ≤ |A| := Int.le_of_dvd (abs_pos.mpr hAne) (dvd_abs_of_dvd h2NA)
      linarith
    have hB_lt : |B| < (2 : ℤ) ^ N := by
      have happrox0 : |(B : ℝ)| < ((2 : ℝ) ^ N / (3 : ℝ) ^ L) * (∑ j : Fin M, |(v j : ℝ)|) := by
        simpa [A, B, hA0] using happrox
      have hnormR : (∑ j : Fin M, |(v j : ℝ)|) ≤ (3 : ℝ) ^ L := by exact_mod_cast hnorm
      have hle2N : ((2 : ℝ) ^ N / (3 : ℝ) ^ L) * (∑ j : Fin M, |(v j : ℝ)|) ≤ (2 : ℝ) ^ N := by
        have h3ne : (3 : ℝ) ^ L ≠ 0 := by positivity
        calc ((2 : ℝ) ^ N / (3 : ℝ) ^ L) * (∑ j : Fin M, |(v j : ℝ)|)
            ≤ ((2 : ℝ) ^ N / (3 : ℝ) ^ L) * (3 : ℝ) ^ L :=
              mul_le_mul_of_nonneg_left hnormR (by positivity)
          _ = (2 : ℝ) ^ N := by field_simp [h3ne]
      have hBR : |(B : ℝ)| < (2 : ℝ) ^ N := lt_of_lt_of_le happrox0 hle2N
      exact_mod_cast hBR
    have hB0 : B = 0 := by
      by_contra hBne
      have hle : (2 : ℤ) ^ N ≤ |B| := Int.le_of_dvd (abs_pos.mpr hBne) (dvd_abs_of_dvd h2NB)
      linarith
    rcases hne with hA' | hB'
    · exact hA' hA0
    · exact hB' hB0
  set T : ℕ := N - k
  have hT_ge1 : 1 ≤ T := by omega
  have hT_le : T ≤ N := by omega
  have h2T_dvd : (2 : ℤ) ^ T ∣ (r_N * A' + B') := by
    have hd_Z : (d : ℤ) = (2 : ℤ) ^ k * (d_odd : ℤ) := by exact_mod_cast hd_eq
    have hrew : r_N * A + B = (2 : ℤ) ^ k * ((d_odd : ℤ) * (r_N * A' + B')) := by
      rw [hA_eq, hB_eq, hd_Z]; ring
    have hdvdN' : (2 : ℤ) ^ (k + T) ∣ (r_N * A + B) := by
      simpa only [N, show k + T = L + M - 1 by omega] using hdvdN
    rw [pow_add, hrew] at hdvdN'
    have hdvd_prod : (2 : ℤ) ^ T ∣ (d_odd : ℤ) * (r_N * A' + B') :=
      (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num))).mp hdvdN'
    have hcop2d : IsCoprime ((2 : ℤ) ^ T) (d_odd : ℤ) := by
      have h2d : IsCoprime (2 : ℤ) (d_odd : ℤ) := by
        rcases hd_odd with ⟨m, rfl⟩
        exact ⟨-(m : ℤ), 1, by push_cast; ring⟩
      exact h2d.pow_left (m := T)
    exact hcop2d.dvd_of_dvd_mul_left hdvd_prod
  -- A' must be odd (else 2 ∣ A' and 2 ∣ B', contradicting gcd(A', B') = 1)
  have hA'_odd : Odd A'.natAbs := by
    rw [Nat.odd_iff]
    by_contra hne1
    have h2A'nat : 2 ∣ A'.natAbs := by omega
    have h2A' : (2 : ℤ) ∣ A' := Int.natCast_dvd.mpr h2A'nat
    have h2_sum : (2 : ℤ) ∣ (r_N * A' + B') :=
      dvd_trans (dvd_pow_self (2 : ℤ) (by omega : T ≠ 0)) h2T_dvd
    have h2B' : (2 : ℤ) ∣ B' := by
      have h := dvd_sub h2_sum (dvd_mul_of_dvd_right h2A' r_N)
      simpa using h
    have h2B'nat : 2 ∣ B'.natAbs := Int.natCast_dvd.mp h2B'
    have h2gcd : 2 ∣ Int.gcd A' B' := Nat.dvd_gcd h2A'nat h2B'nat
    rw [hcopAB] at h2gcd
    omega
  -- Choose q = A'.natAbs and p = ±B' so that 2^T ∣ (q * r_N - p)
  let q : ℕ := A'.natAbs
  let p : ℤ := if 0 ≤ A' then -B' else B'
  have hq_odd : Odd q := hA'_odd
  have hq_ge1 : 1 ≤ q := by rcases hq_odd with ⟨m, hm⟩; omega
  have hgcd_pq : Int.gcd p q = 1 := by
    dsimp only [p, q]
    split_ifs
    · rw [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_comm]
      exact hcopAB
    · rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
      exact hcopAB
  have h2T_pq : (2 : ℤ) ^ T ∣ ((q : ℤ) * r_N - p) := by
    dsimp only [p, q]
    split_ifs with hA'pos
    · have hqeq : (A'.natAbs : ℤ) = A' := Int.natAbs_of_nonneg hA'pos
      rw [hqeq, sub_neg_eq_add, mul_comm A' r_N]
      exact h2T_dvd
    · have hA'neg : A' ≤ 0 := by omega
      have hqeq : (A'.natAbs : ℤ) = -A' := Int.ofNat_natAbs_of_nonpos hA'neg
      rw [hqeq]
      have hneg : -A' * r_N - B' = -(r_N * A' + B') := by ring
      rw [hneg]
      exact dvd_neg.mpr h2T_dvd
  -- Size bounds for q and |p|
  have hq_bound : (q : ℤ) * (3 : ℤ) ^ L < (2 : ℤ) ^ T * (∑ j : Fin M, |v j|) := by
    have hA_abs : |A| = (d : ℤ) * (q : ℤ) := by
      rw [hA_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      congr 1
      exact Int.abs_eq_natAbs A'
    have h2kq_le : (2 : ℤ) ^ k * (q : ℤ) ≤ |A| := by
      rw [hA_abs, show (d : ℤ) = (2 : ℤ) ^ k * (d_odd : ℤ) by exact_mod_cast hd_eq]
      have h1 : (1 : ℤ) ≤ (d_odd : ℤ) := by exact_mod_cast hd_odd_pos
      have h2k : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ k * (d_odd : ℤ) :=
        le_mul_of_one_le_right (by positivity) h1
      exact mul_le_mul_of_nonneg_right h2k (Nat.cast_nonneg q)
    have hmul : (2 : ℤ) ^ k * ((q : ℤ) * (3 : ℤ) ^ L) <
        (2 : ℤ) ^ k * ((2 : ℤ) ^ T * (∑ j : Fin M, |v j|)) := by
      have h3L_nn : (0 : ℤ) ≤ (3 : ℤ) ^ L := by positivity
      calc (2 : ℤ) ^ k * ((q : ℤ) * (3 : ℤ) ^ L)
          = (3 : ℤ) ^ L * ((2 : ℤ) ^ k * (q : ℤ)) := by ring
        _ ≤ (3 : ℤ) ^ L * |A| := mul_le_mul_of_nonneg_left h2kq_le h3L_nn
        _ < (2 : ℤ) ^ N * (∑ j : Fin M, |v j|) := hcoll
        _ = (2 : ℤ) ^ k * ((2 : ℤ) ^ T * (∑ j : Fin M, |v j|)) := by
            rw [show N = k + T by omega, pow_add]; ring
    exact lt_of_mul_lt_mul_left hmul (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ k)
  have h3L_lt : (3 : ℤ) ^ L < (2 : ℤ) ^ T * (∑ j : Fin M, |v j|) := by
    have h1 : (3 : ℤ) ^ L ≤ (q : ℤ) * (3 : ℤ) ^ L := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by exact_mod_cast hq_ge1 : (1 : ℤ) ≤ (q : ℤ)) (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ L)
    exact lt_of_le_of_lt h1 hq_bound
  have hp_bound : |p| * (3 : ℤ) ^ L < 2 * (2 : ℤ) ^ T * (∑ j : Fin M, |v j|) := by
    have hp_abs : |p| = |B'| := by
      dsimp only [p]; split_ifs <;> simp
    have hB_abs : |B| = (d : ℤ) * |p| := by
      rw [hB_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), hp_abs]
    have h2kp_le : (2 : ℤ) ^ k * |p| ≤ |B| := by
      rw [hB_abs, show (d : ℤ) = (2 : ℤ) ^ k * (d_odd : ℤ) by exact_mod_cast hd_eq]
      have h1 : (1 : ℤ) ≤ (d_odd : ℤ) := by exact_mod_cast hd_odd_pos
      have h2k : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ k * (d_odd : ℤ) :=
        le_mul_of_one_le_right (by positivity) h1
      exact mul_le_mul_of_nonneg_right h2k (abs_nonneg p)
    have hB_R_lt : |(B : ℝ)| * (3 : ℝ) ^ L < 2 * (2 : ℝ) ^ N * (∑ j : Fin M, |(v j : ℝ)|) := by
      let cN : ℝ := tailRem ε N 0
      have hcN_nn : 0 ≤ cN := tailRem_nonneg ε N 0
      have hcN_lt1 : cN < 1 := tailRem_lt_one ε heps N 0
      have happrox' : |(B : ℝ) - cN * (A : ℝ)| <
          ((2 : ℝ) ^ N / (3 : ℝ) ^ L) * (∑ j : Fin M, |(v j : ℝ)|) := by
        simpa only [cN, tailRem_zero, A, B, N] using happrox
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
        have hm := mul_lt_mul_of_pos_right happrox' h3L_pos
        have hrew : ((2 : ℝ) ^ N / (3 : ℝ) ^ L) * (∑ j : Fin M, |(v j : ℝ)|) * (3 : ℝ) ^ L =
            (2 : ℝ) ^ N * (∑ j : Fin M, |(v j : ℝ)|) := by
          field_simp [ne_of_gt h3L_pos]
        linarith
      have hB_le : |(B : ℝ)| * (3 : ℝ) ^ L ≤
          |(B : ℝ) - cN * (A : ℝ)| * (3 : ℝ) ^ L + (3 : ℝ) ^ L * |(A : ℝ)| := by
        nlinarith
      linarith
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
  exact ⟨q, p, T, hq_odd, hq_ge1, hgcd_pq, hT_ge1, hT_le, h3L_lt, hq_bound, hp_bound, h2T_pq⟩

/-- **Bit-for-Bit Rational-Orbit Agreement (`rational_orbit_bit_agreement_of_dvd`):**
If `2^N ∣ (3^N * r_N + Yseq ε N)`, `T ≤ N`, and `2^T ∣ (q * r_N - p)`, then the unique integer
sequence `a` with `a 0 = p` and `2 * a (t + 1) = 3 * a t + q * ε t` exists as integers for all
`t < T` (so the `ℤ_{(2)}`-rational orbit of `p / q` agrees bit-for-bit with `ε` on `[0, T)`). -/
theorem rational_orbit_bit_agreement_of_dvd (ε : ℕ → ℕ) (N T q : ℕ) (hTN : T ≤ N)
    (r_N p : ℤ)
    (hrN : (2 : ℤ) ^ N ∣ (3 ^ N * r_N + Yseq ε N))
    (hdvd : (2 : ℤ) ^ T ∣ ((q : ℤ) * r_N - p)) :
    ∃ a : ℕ → ℤ, a 0 = p ∧ ∀ t < T, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ) := by
  obtain ⟨a0, ha0_mul, ha0_rec⟩ := two_adic_orbit_of_seed ε N r_N hrN
  obtain ⟨k, hk⟩ := hdvd
  let a : ℕ → ℤ := fun t => (q : ℤ) * a0 t - (3 : ℤ) ^ t * (2 : ℤ) ^ (T - t) * k
  refine ⟨a, ?_, ?_⟩
  · have h0 : a0 0 = r_N := by
      have h := ha0_mul 0 (Nat.zero_le N)
      simpa [Yseq] using h
    dsimp only [a]
    rw [h0, pow_zero, Nat.sub_zero, one_mul]
    linarith
  · intro t ht
    have hrec_t := ha0_rec t (by omega)
    have h2pow : (2 : ℤ) * (2 : ℤ) ^ (T - (t + 1)) = (2 : ℤ) ^ (T - t) := by
      rw [← pow_succ', show T - (t + 1) + 1 = T - t by omega]
    dsimp only [a]
    calc 2 * ((q : ℤ) * a0 (t + 1) - (3 : ℤ) ^ (t + 1) * (2 : ℤ) ^ (T - (t + 1)) * k)
        = (q : ℤ) * (2 * a0 (t + 1)) -
          (3 : ℤ) ^ (t + 1) * (2 * (2 : ℤ) ^ (T - (t + 1))) * k := by ring
      _ = (q : ℤ) * (3 * a0 t + (ε t : ℤ)) -
          ((3 : ℤ) ^ t * 3) * (2 : ℤ) ^ (T - t) * k := by rw [hrec_t, h2pow, pow_succ]
      _ = 3 * ((q : ℤ) * a0 t - (3 : ℤ) ^ t * (2 : ℤ) ^ (T - t) * k) +
          (q : ℤ) * (ε t : ℤ) := by ring

#print axioms zero_band_short_vector_exclusion
#print axioms qK_operator_pullback_1D_exclusion
#print axioms two_transition_dipole_match_exclusion
#print axioms two_transition_dipole_match_exclusion_K2
#print axioms rational_orbit_one_dim_exponential_P32_collapse
#print axioms rational_orbit_norm_threshold_P32_collapse
#print axioms exists_two_adic_seed_mod_two_pow
#print axioms collapsing_two_adic_dvd
#print axioms collapsing_real_approx
#print axioms single_collapsing_vector_rational_orbit_extraction
#print axioms rational_orbit_bit_agreement_of_dvd

end ZeroBandDipoleAndCollapseRigidityTheorems
