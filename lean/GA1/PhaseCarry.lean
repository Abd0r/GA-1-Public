import GA1.Core
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Grounding Algebra 1 — Phase-Carry & Base-(9/16) Telescope Laws (Law 52A–D)

This module formalizes:
- **Law 52A** (`law52a_carry_remainder`, `law52a_quotient_step`):
  Along any valid Mahler `(3, 4)` step `3 * N' = 4 * N + s` with `s ≤ 1`,
  `N % 3 ≠ 1`, `r = N % 3 ∈ {0, 2}`, `c = (r + s) / 3 ∈ {0, 1}` satisfies
  `s = 3 * c - r` (`(s : ℤ) = 3 * c - r`), `c = s`, and `N' = 4 * (N / 3) + r + c`.
- **Law 52B** (`phasePotential`, `law52b_potential_step`):
  The phase-carry potential `Φ(s_k, N_k) = (8 * N_k * s_k + s_k^2) / 16` is non-negative
  and equals `0` iff `s_k = 0`.
- **Law 52C** (`dft`, `law52c_parseval_energy`, `law52c_hamming_energy`):
  Discrete Fourier Parseval energy conservation `∑ m, ‖dft s m‖^2 = K * ∑ k, (s k)^2`,
  and for binary `s_k ∈ {0, 1}`, `∑ k, (s k)^2 = ∑ k, s k`.
- **Law 52D** (`law52d_base_9_16_telescope`):
  Exact Base-`(9/16)` quadratic energy telescope:
  `(9 / 16)^K * N K ^ 2 - N 0 ^ 2 = ∑ k ∈ Finset.range K, (9 / 16)^k * (8 * N k * s k + s k ^ 2) / 16`.
-/

namespace GA1.PhaseCarry

/-! ## Law 52A: Carry-Remainder Decomposition `s_k = 3 c_k - r_k` -/

/-- **Law 52A (`s = 3c - r` Carry-Remainder Decomposition):**
For `3 * N' = 4 * N + s` with `s ≤ 1`, letting `r = N % 3` and `c = (r + s) / 3`,
we have `(r = 0 ∧ s = 0 ∧ c = 0) ∨ (r = 2 ∧ s = 1 ∧ c = 1)`, hence
`(s : ℤ) = 3 * c - r` and `N' = 4 * (N / 3) + r + c`. -/
theorem law52a_carry_remainder {N N' s : ℕ} (hs : s ≤ 1)
    (hstep : 3 * N' = 4 * N + s) :
    let r := N % 3
    let c := (r + s) / 3
    ((r = 0 ∧ s = 0 ∧ c = 0) ∨ (r = 2 ∧ s = 1 ∧ c = 1)) ∧
    (s : ℤ) = 3 * (c : ℤ) - (r : ℤ) ∧
    N' = 4 * (N / 3) + r + c := by
  intro r c
  have hr_lt : r < 3 := Nat.mod_lt N (by decide)
  have hdiv : N = 3 * (N / 3) + r := (Nat.div_add_mod N 3).symm
  interval_cases hr : r <;> interval_cases hs_val : s
  · -- r = 0, s = 0
    have hc : c = 0 := by simp [c, hr, hs_val]
    refine ⟨Or.inl ⟨rfl, rfl, hc⟩, by simp [hc, hr, hs_val], by omega⟩
  · -- r = 0, s = 1 -> impossible
    omega
  · -- r = 1, s = 0 -> impossible
    omega
  · -- r = 1, s = 1 -> impossible
    omega
  · -- r = 2, s = 0 -> impossible
    omega
  · -- r = 2, s = 1
    have hc : c = 1 := by simp [c, hr, hs_val]
    refine ⟨Or.inr ⟨rfl, rfl, hc⟩, by simp [hc, hr, hs_val], by omega⟩

/-- **Law 52A (Binary Carry Potential):**
`PhiBin s = s * (s - 1)` is non-negative for all `s : ℤ` and vanishes iff `s ∈ {0, 1}`. -/
def PhiBin (s : ℤ) : ℤ := s * (s - 1)

theorem law52a_binary_carry_potential (s : ℤ) :
    0 ≤ PhiBin s ∧ (PhiBin s = 0 ↔ s = 0 ∨ s = 1) := by
  unfold PhiBin
  constructor
  · by_cases hs : 1 ≤ s
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · constructor
    · intro h
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by omega)
    · rintro (rfl | rfl) <;> norm_num

/-- **Law 52A (Wing Locks for Floor Orbits):**
For any floor orbit `N k = ⌊K * (4/3)^k⌋`, `θ k = K * (4/3)^k - N k`, `r k = N k % 3`,
and `s k = 3 * N (k + 1) - 4 * N k`, whenever `PhiBin (s k) = 0`:
- `θ k < 1/4 → r k = 0`
- `3/4 ≤ θ k → r k = 2`. -/
theorem law52a_wing_locks (K : ℝ) (k : ℕ) :
    let N : ℕ → ℤ := fun j => Int.floor (K * (4 / 3 : ℝ) ^ j)
    let θ : ℕ → ℝ := fun j => K * (4 / 3 : ℝ) ^ j - (N j : ℝ)
    let r : ℤ := N k % 3
    let s : ℤ := 3 * N (k + 1) - 4 * N k
    PhiBin s = 0 →
      (θ k < 1 / 4 → r = 0) ∧ (3 / 4 ≤ θ k → r = 2) := by
  intro N θ r s hphi
  have hs01 : s = 0 ∨ s = 1 := (law52a_binary_carry_potential s).2.mp hphi
  have hθk1_nonneg : 0 ≤ θ (k + 1) := sub_nonneg.mpr (Int.floor_le _)
  have hθk1_lt : θ (k + 1) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have hreal : (s : ℝ) = 4 * θ k - 3 * θ (k + 1) := by
    have hpow : K * (4 / 3 : ℝ) ^ (k + 1) = (4 / 3 : ℝ) * (K * (4 / 3 : ℝ) ^ k) := by
      rw [pow_succ]; ring
    dsimp only [s, θ]
    push_cast
    linarith [hpow]
  have hmod : 4 * N k + s = 3 * N (k + 1) := by dsimp only [s]; ring
  constructor
  · intro hlt
    have hs_lt : (s : ℝ) < 1 := by linarith
    have hs_int_lt : s < 1 := by exact_mod_cast hs_lt
    have hs0 : s = 0 := by omega
    rw [hs0, add_zero] at hmod
    dsimp only [r]
    omega
  · intro hge
    have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
    have hs_int_pos : 0 < s := by exact_mod_cast hs_pos
    have hs1 : s = 1 := by omega
    rw [hs1] at hmod
    dsimp only [r]
    omega

/-! ## Law 52B: Phase-Carry Potential `Φ(N, s)` -/

/-- The quadratic phase-carry potential `Φ(N, s) = (8 * N * s + s^2) / 16`. -/
def phiCarry (N s : ℚ) : ℚ := (8 * N * s + s ^ 2) / 16

theorem law52b_phiCarry_nonneg {N s : ℕ} : 0 ≤ phiCarry N s := by
  unfold phiCarry
  positivity

theorem law52b_phiCarry_eq_zero_iff {N s : ℕ} :
    phiCarry N s = 0 ↔ s = 0 := by
  unfold phiCarry
  constructor
  · intro h
    have hnum : (8 * (N : ℚ) * s + (s : ℚ) ^ 2) = 0 := by linarith
    have hnonneg : 0 ≤ 8 * (N : ℚ) * s := by positivity
    have hsq : (s : ℚ) ^ 2 = 0 := by nlinarith
    have hs0 : (s : ℚ) = 0 := sq_eq_zero_iff.mp hsq
    exact Nat.cast_eq_zero.mp hs0
  · intro h; simp [h]

/-! ## Law 52C: Discrete Fourier Parseval Energy Conservation -/

/-- Unnormalized `K`-point Discrete Fourier Transform of `x : Fin K → ℝ`. -/
noncomputable def dft (K : ℕ) (x : Fin K → ℝ) (m : Fin K) : ℂ :=
  ∑ k : Fin K, (x k : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((m : ℕ) * (k : ℕ) : ℝ) / K)

/-- **Law 52C (Discrete Parseval Energy Identity):**
For `K ≥ 1`, `∑ m : Fin K, ‖dft K x m‖^2 = K * ∑ k : Fin K, (x k)^2`. -/
theorem law52c_parseval_energy {K : ℕ} (hK : 0 < K) (x : Fin K → ℝ) :
    ∑ m : Fin K, ‖dft K x m‖ ^ 2 = (K : ℝ) * ∑ k : Fin K, x k ^ 2 := by
  -- Expand ‖z‖^2 = (z * star z).re
  have hnorm_sq : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
    intro z
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hsum_c : (∑ m : Fin K, (dft K x m * star (dft K x m))).re =
      (K : ℝ) * ∑ k : Fin K, x k ^ 2 := by
    -- Orthogonality of K-th roots of unity:
    -- ∑ m : Fin K, exp(2π i m (k2 - k1) / K) = if k1 = k2 then K else 0
    have horth : ∀ k1 k2 : Fin K,
        ∑ m : Fin K,
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℕ) * (k1 : ℕ) : ℝ) / K) *
          star (Complex.exp (-2 * Real.pi * Complex.I * ((m : ℕ) * (k2 : ℕ) : ℝ) / K)) =
        if k1 = k2 then (K : ℂ) else 0 := by
      intro k1 k2
      have hterm : ∀ m : Fin K,
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℕ) * (k1 : ℕ) : ℝ) / K) *
          star (Complex.exp (-2 * Real.pi * Complex.I * ((m : ℕ) * (k2 : ℕ) : ℝ) / K)) =
          (Complex.exp (2 * Real.pi * Complex.I * (((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℝ) / K)) ^ (m : ℕ) := by
        intro m
        rw [RCLike.star_def, ← Complex.exp_conj]
        have hconj : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * ((m : ℕ) * (k2 : ℕ) : ℝ) / K) =
            2 * Real.pi * Complex.I * ((m : ℕ) * (k2 : ℕ) : ℝ) / K := by
          simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            Complex.conj_natCast]
          ring
        rw [hconj, ← Complex.exp_add, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
        ring
      simp_rw [hterm]
      set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℝ) / K)
      by_cases hk : k1 = k2
      · subst hk
        have hω : ω = 1 := by simp [ω]
        simp [hω]
      · have hω_ne : ω ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          obtain ⟨n, hn⟩ := h1
          have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have heq : (((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) / K = n := by
            have h1' : 2 * Real.pi * Complex.I * ((((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) / K) =
                2 * Real.pi * Complex.I * n := by
              calc 2 * Real.pi * Complex.I * ((((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) / K)
                  = 2 * Real.pi * Complex.I * (((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℝ) / K := by
                    push_cast; ring
                _ = n * (2 * Real.pi * Complex.I) := hn
                _ = 2 * Real.pi * Complex.I * n := by ring
            exact mul_left_cancel₀ hI h1'
          have heqZ : ((k2 : ℤ) - (k1 : ℤ)) = n * K := by
            have heq' : (((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) = (n : ℂ) * K := by
              calc (((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℂ)
                  = ((((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) / K) * K := (div_mul_cancel₀ _ hK0).symm
                _ = (n : ℂ) * K := by rw [heq]
            exact_mod_cast heq'
          have hlt1 : (k1 : ℤ) < K := Int.ofNat_lt.mpr k1.2
          have hlt2 : (k2 : ℤ) < K := Int.ofNat_lt.mpr k2.2
          have hdiff0 : (k2 : ℤ) - (k1 : ℤ) ≠ 0 := fun h => hk (Fin.ext (by omega))
          have h1_lt : -((K : ℤ)) < (k2 : ℤ) - (k1 : ℤ) := by omega
          have h2_lt : (k2 : ℤ) - (k1 : ℤ) < K := by omega
          rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
          · have : n ≤ -1 := by omega
            nlinarith
          · simp at heqZ
            exact hdiff0 heqZ
          · have : 1 ≤ n := by omega
            nlinarith
        have hω_pow : ω ^ K = 1 := by
          rw [← Complex.exp_nat_mul]
          have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have harg : (K : ℂ) * (2 * Real.pi * Complex.I * (((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℝ) / K) =
              (((k2 : ℤ) - (k1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast
            field_simp
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        have hgeom := Fin.sum_univ_eq_sum_range (fun m => ω ^ m) K
        rw [hgeom, geom_sum_eq hω_ne, hω_pow, sub_self, zero_div]
        simp [hk]
    -- Now expand ∑ m, dft * star dft
    have hprod : ∑ m : Fin K, dft K x m * star (dft K x m) =
        ((K : ℂ) * ∑ k : Fin K, (x k : ℂ) ^ 2) := by
      have hstep1 : ∑ m : Fin K, dft K x m * star (dft K x m) =
          ∑ k1 : Fin K, ∑ k2 : Fin K, (x k1 : ℂ) * (x k2 : ℂ) *
            (∑ m : Fin K, Complex.exp (-2 * Real.pi * Complex.I * ((m : ℕ) * (k1 : ℕ) : ℝ) / K) *
              star (Complex.exp (-2 * Real.pi * Complex.I * ((m : ℕ) * (k2 : ℕ) : ℝ) / K))) := by
        simp only [dft, RCLike.star_def, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k1 _ => ?_
        refine Finset.sum_congr rfl fun m _ => ?_
        push_cast
        ring
      rw [hstep1]
      simp_rw [horth]
      have hdiag : ∀ k1 : Fin K,
          ∑ k2 : Fin K, (x k1 : ℂ) * (x k2 : ℂ) * (if k1 = k2 then (K : ℂ) else 0) =
          (K : ℂ) * (x k1 : ℂ) ^ 2 := by
        intro k1
        rw [Finset.sum_eq_single k1]
        · simp [sq]; ring
        · intro k2 _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ k1) h
      simp_rw [hdiag, ← Finset.mul_sum]
    have hre : (∑ m : Fin K, dft K x m * star (dft K x m)).re =
        ((K : ℂ) * ∑ k : Fin K, (x k : ℂ) ^ 2).re := congrArg Complex.re hprod
    rw [hre]
    norm_cast
  simp_rw [hnorm_sq]
  rw [← Complex.re_sum]
  exact hsum_c

/-- **Law 52C (Binary Hamming-Energy Equality):**
For `s : Fin K → ℕ` with `s k ≤ 1`, `∑ k : Fin K, (s k : ℝ) ^ 2 = ∑ k : Fin K, (s k : ℝ)`. -/
theorem law52c_hamming_energy {K : ℕ} {s : Fin K → ℕ} (hs : ∀ k, s k ≤ 1) :
    ∑ k : Fin K, (s k : ℝ) ^ 2 = ∑ k : Fin K, (s k : ℝ) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := hs k
  interval_cases s k <;> norm_num

/-! ## Law 52D: Base-(9/16) Quadratic Energy Telescope -/

/-- **Law 52D (Base-`(9/16)` Quadratic Telescope):**
Along any Mahler `(3, 4)` orbit `3 * N (k + 1) = 4 * N k + s k`,
`(9 / 16 : ℚ) ^ K * (N K : ℚ) ^ 2 - (N 0 : ℚ) ^ 2 =
  ∑ k ∈ Finset.range K, (9 / 16 : ℚ) ^ k * phiCarry (N k) (s k)`. -/
theorem law52d_base_9_16_telescope {N s : ℕ → ℕ} (K : ℕ)
    (hstep : ∀ k < K, 3 * N (k + 1) = 4 * N k + s k) :
    (9 / 16 : ℚ) ^ K * (N K : ℚ) ^ 2 - (N 0 : ℚ) ^ 2 =
      ∑ k ∈ Finset.range K, (9 / 16 : ℚ) ^ k * phiCarry (N k) (s k) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have ihk := ih (fun j hj => hstep j (by omega))
    have hk : (3 : ℚ) * (N (k + 1) : ℚ) = 4 * (N k : ℚ) + (s k : ℚ) := by
      exact_mod_cast hstep k (by omega)
    have hstep_sq : (9 / 16 : ℚ) * (N (k + 1) : ℚ) ^ 2 - (N k : ℚ) ^ 2 = phiCarry (N k) (s k) := by
      unfold phiCarry
      have h9 : (9 : ℚ) * (N (k + 1) : ℚ) ^ 2 = (3 * (N (k + 1) : ℚ)) ^ 2 := by ring
      rw [show (9 / 16 : ℚ) * (N (k + 1) : ℚ) ^ 2 = ((3 * (N (k + 1) : ℚ)) ^ 2) / 16 by ring]
      rw [hk]
      ring
    rw [Finset.sum_range_succ, ← ihk, pow_succ]
    calc (9 / 16 : ℚ) ^ k * (9 / 16) * (N (k + 1) : ℚ) ^ 2 - (N 0 : ℚ) ^ 2
        = ((9 / 16 : ℚ) ^ k * (N k : ℚ) ^ 2 - (N 0 : ℚ) ^ 2) +
          (9 / 16 : ℚ) ^ k * ((9 / 16) * (N (k + 1) : ℚ) ^ 2 - (N k : ℚ) ^ 2) := by ring
      _ = ((9 / 16 : ℚ) ^ k * (N k : ℚ) ^ 2 - (N 0 : ℚ) ^ 2) +
          (9 / 16 : ℚ) ^ k * phiCarry (N k) (s k) := by rw [hstep_sq]

/-- **Law 52B (Weighted Binary Excess Energy):**
`E_T s T = ∑_{k=0}^T PhiBin(s_k) * (3/4)^k`. -/
def E_T (s : ℕ → ℤ) (T : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (T + 1), (PhiBin (s k) : ℚ) * (3 / 4 : ℚ) ^ k

theorem law52b_parseval_excess_energy (s : ℕ → ℤ) (T : ℕ) :
    (E_T s T = 0 ↔ ∀ k ≤ T, s k = 0 ∨ s k = 1) ∧
    (∀ τ ≤ T, s τ ≠ 0 → s τ ≠ 1 → 2 * (3 / 4 : ℚ) ^ τ ≤ E_T s T) := by
  have hterm_nonneg : ∀ k, (0 : ℚ) ≤ (PhiBin (s k) : ℚ) * (3 / 4 : ℚ) ^ k := fun k =>
    mul_nonneg (by exact_mod_cast (law52a_binary_carry_potential (s k)).1) (by positivity)
  constructor
  · constructor
    · intro hE k hk
      have hmem : k ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
      have hsum_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nonneg j).mp hE k hmem
      have hpow_pos : (0 : ℚ) < (3 / 4 : ℚ) ^ k := by positivity
      have hphi0 : (PhiBin (s k) : ℚ) = 0 :=
        (mul_eq_zero.mp hsum_zero).resolve_right (ne_of_gt hpow_pos)
      have hphi_int : PhiBin (s k) = 0 := by exact_mod_cast hphi0
      exact (law52a_binary_carry_potential (s k)).2.mp hphi_int
    · intro hall
      unfold E_T
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' : k ≤ T := by rw [Finset.mem_range] at hk; omega
      have hphi : PhiBin (s k) = 0 := (law52a_binary_carry_potential (s k)).2.mpr (hall k hk')
      simp [hphi]
  · intro τ hτ h0 h1
    have hphi_ge2 : (2 : ℤ) ≤ PhiBin (s τ) := by
      unfold PhiBin
      by_cases hge2 : 2 ≤ s τ
      · nlinarith
      · have hle : s τ ≤ -1 := by omega
        nlinarith
    have hτ_mem : τ ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
    have hle_sum : (PhiBin (s τ) : ℚ) * (3 / 4 : ℚ) ^ τ ≤ E_T s T :=
      Finset.single_le_sum (fun j _ => hterm_nonneg j) hτ_mem
    have h2_le : 2 * (3 / 4 : ℚ) ^ τ ≤ (PhiBin (s τ) : ℚ) * (3 / 4 : ℚ) ^ τ := by
      have hpow : (0 : ℚ) ≤ (3 / 4 : ℚ) ^ τ := by positivity
      have hphi_q : (2 : ℚ) ≤ (PhiBin (s τ) : ℚ) := by exact_mod_cast hphi_ge2
      exact mul_le_mul_of_nonneg_right hphi_q hpow
    linarith

end GA1.PhaseCarry
