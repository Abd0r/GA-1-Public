import GA1.Mahler32BiLocal
import GA1.TriLocal
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# GA1.Mahler32AnnihilatorAndSubspace — Base-3/2 Complexity Cliff,
  Polynomial (3X - 2)-Descent, Sharp Linear-Recurrence Kill, Exact 3^(D-R)
  Siegel Boundary, and Adelic Subspace Identities (GA-1 v4.0)

Formalizes Lemmas 3.5 and 3.7 (unconditional algebraic & analytic core):
- First-Repeat Horizon (`mahler32_first_repeat_horizon`): matching length-`m` blocks
  at `a < b` force `2^m ∣ (g_b - g_a)` and `2^m < ξ (3/2)^b`.
- Polynomial `(3X - 2)`-Descent (`mahler32_poly_3z_minus_2_descent`): for `Q ∈ ℤ[X]` with
  `Q.eval (2/3 : ℚ) = 0`, `∃ P ∈ ℤ[X], Q = (3X - 2) * P` with `‖P‖_∞ ≤ ‖Q‖_∞`.
- Exact shift identity (`mahler32_annihilator_index_identity`): `Y_k = 3 Z_{k-1} - 2 Z_k`.
- Sharp Unconditional Linear-Recurrence Kill (`mahler32_sharp_linear_recurrence_kill`):
  no nonzero `Q ∈ ℤ[X]` of degree `≤ D` and height `≤ B` can annihilate `δ` on `[a, a+R-1]`
  whenever `3 B ξ (3/2)^a < 2^R` and `(1/2)(D+1) B · 3^D < ξ (3/2)^(a+R)`.
- Exact Siegel-Annihilator Obstruction Factor (`mahler32_siegel_obstruction_factor`):
  `(3/2)^a < 2^R / (3 B ξ)` forces `((D+1) B / (2 ξ)) (2/3)^(a+R) > (3/2)(D+1) B² · 3^(D-R) · 3^(-D)`.
- Exact 2-adic non-vanishing of signed defect sums (`mahler32_defect_sum_nonzero_2adic`):
  any nonempty sum `∑ σ_j 2^j 3^(b-1-j)` with `σ_j ∈ {-1, 0, 1}` is nonzero.
- Exact 4-term cross-repeat `ξ`-elimination identity (`mahler32_cross_repeat_identity`)
  and exact arithmetic thresholds `(3/2)^78 < 24^10` and `(3/2)^44 < 6^10`.
-/

namespace GA1.Mahler32AnnihilatorAndSubspace

open Finset BigOperators Polynomial GA1.Mahler32BiLocal

/-- **Lemma 3.5(1) (Base-3/2 First-Repeat Horizon / Complexity Cliff):**
If `δ (a + j) = δ (b + j)` for all `j < m` with `a < b` along a Mahler `Z`-number orbit
with `g 0 ≥ 1`, then `2^m ∣ (g b - g a)` and `2^m < ξ * (3/2)^b`. -/
theorem mahler32_first_repeat_horizon {ξ : ℝ} (hZ : IsMahlerZ ξ)
    (hg0 : 1 ≤ gOrbit ξ 0) {a b m : ℕ} (hab : a < b)
    (hrep : ∀ j < m, dOrbit ξ (a + j) = dOrbit ξ (b + j)) :
    (2 : ℤ) ^ m ∣ ((gOrbit ξ b : ℤ) - (gOrbit ξ a : ℤ)) ∧
    (2 : ℝ) ^ m < ξ * (3 / 2 : ℝ) ^ b := by
  have hstep : ∀ n, 2 * gOrbit ξ (n + 1) = 3 * gOrbit ξ n + dOrbit ξ n :=
    fun n => (mahler32_step_of_frac hZ n).1
  -- Strict monotonicity of gOrbit when g 0 ≥ 1
  have hg_pos : ∀ n, 1 ≤ gOrbit ξ n := by
    intro n; induction n with
    | zero => exact hg0
    | succ n ih => have := hstep n; omega
  have hg_strict : StrictMono (gOrbit ξ) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have := hstep n
    have := hg_pos n
    omega
  -- Shared-prefix 2^m divisibility via induction on m
  have hdvd : (2 : ℤ) ^ m ∣ ((gOrbit ξ b : ℤ) - (gOrbit ξ a : ℤ)) := by
    have hpow : (2 : ℤ) ^ m * ((gOrbit ξ (b + m) : ℤ) - (gOrbit ξ (a + m) : ℤ)) =
        (3 : ℤ) ^ m * ((gOrbit ξ b : ℤ) - (gOrbit ξ a : ℤ)) := by
      induction m with
      | zero => simp
      | succ k ih =>
        have ih' := ih (fun j hj => hrep j (by omega))
        have hsb := hstep (b + k)
        have hsa := hstep (a + k)
        have hdk := hrep k (by omega)
        have hdiff : (2 : ℤ) * ((gOrbit ξ (b + (k + 1)) : ℤ) - (gOrbit ξ (a + (k + 1)) : ℤ)) =
            3 * ((gOrbit ξ (b + k) : ℤ) - (gOrbit ξ (a + k) : ℤ)) := by
          have hb' : b + (k + 1) = b + k + 1 := by omega
          have ha' : a + (k + 1) = a + k + 1 := by omega
          rw [hb', ha']
          have hsb_z : (2 : ℤ) * gOrbit ξ (b + k + 1) = 3 * gOrbit ξ (b + k) + dOrbit ξ (b + k) := by
            exact_mod_cast hsb
          have hsa_z : (2 : ℤ) * gOrbit ξ (a + k + 1) = 3 * gOrbit ξ (a + k) + dOrbit ξ (a + k) := by
            exact_mod_cast hsa
          rw [hdk] at hsa_z
          linarith
        calc (2 : ℤ) ^ (k + 1) * ((gOrbit ξ (b + (k + 1)) : ℤ) - (gOrbit ξ (a + (k + 1)) : ℤ))
            = (2 : ℤ) ^ k * (2 * ((gOrbit ξ (b + (k + 1)) : ℤ) - (gOrbit ξ (a + (k + 1)) : ℤ))) := by ring
          _ = (2 : ℤ) ^ k * (3 * ((gOrbit ξ (b + k) : ℤ) - (gOrbit ξ (a + k) : ℤ))) := by rw [hdiff]
          _ = 3 * ((2 : ℤ) ^ k * ((gOrbit ξ (b + k) : ℤ) - (gOrbit ξ (a + k) : ℤ))) := by ring
          _ = 3 * ((3 : ℤ) ^ k * ((gOrbit ξ b : ℤ) - (gOrbit ξ a : ℤ))) := by rw [ih']
          _ = (3 : ℤ) ^ (k + 1) * ((gOrbit ξ b : ℤ) - (gOrbit ξ a : ℤ)) := by ring
    have hcop : IsCoprime ((2 : ℤ) ^ m) ((3 : ℤ) ^ m) := by
      have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
      exact (h23.pow_left).pow_right
    have hdvd3 : (2 : ℤ) ^ m ∣ (3 : ℤ) ^ m * ((gOrbit ξ b : ℤ) - (gOrbit ξ a : ℤ)) :=
      ⟨(gOrbit ξ (b + m) : ℤ) - (gOrbit ξ (a + m) : ℤ), hpow.symm⟩
    exact hcop.dvd_of_dvd_mul_left hdvd3
  refine ⟨hdvd, ?_⟩
  have hlt_ab : gOrbit ξ a < gOrbit ξ b := hg_strict hab
  have hpos_diff : (0 : ℤ) < (gOrbit ξ b : ℤ) - (gOrbit ξ a : ℤ) := by omega
  have hle_diff : (2 : ℤ) ^ m ≤ (gOrbit ξ b : ℤ) - (gOrbit ξ a : ℤ) :=
    Int.le_of_dvd hpos_diff hdvd
  have hle_real : (2 : ℝ) ^ m ≤ (gOrbit ξ b : ℝ) - (gOrbit ξ a : ℝ) := by
    exact_mod_cast hle_diff
  have hga_pos : (1 : ℝ) ≤ (gOrbit ξ a : ℝ) := by exact_mod_cast hg_pos a
  have hgb_le : (gOrbit ξ b : ℝ) ≤ ξ * (3 / 2 : ℝ) ^ b := by
    have := gOrbit_add_rOrbit hZ.1 b
    have hr := Int.fract_nonneg (ξ * (3 / 2 : ℝ) ^ b)
    unfold rOrbit at this
    linarith
  linarith

/-- Backward rational quotient recurrence for dividing `Q ∈ ℤ[X]` (deg ≤ `D`) by `3X - 2`. -/
def bq32 (Q : ℤ[X]) (D : ℕ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => ((Q.coeff (D - k) : ℚ) + 2 * bq32 Q D k) / 3

/-- **Lemma 3.5(2) (Polynomial `(3X - 2)`-Descent with `‖P‖_∞ ≤ ‖Q‖_∞`):**
If `Q ∈ ℤ[X]` has degree `≤ D`, `|Q.coeff d| ≤ B`, and `Q.eval (2/3 : ℚ) = 0`,
then there exists `P ∈ ℤ[X]` of degree `≤ D - 1` such that `Q = (3X - 2) * P`
and `∀ d, |P.coeff d| ≤ B`. -/
theorem mahler32_poly_3z_minus_2_descent (Q : ℤ[X]) (D : ℕ) (B : ℤ)
    (hdeg : ∀ d > D, Q.coeff d = 0)
    (hB : ∀ d, |Q.coeff d| ≤ B)
    (hroot : (Q.map (Int.castRingHom ℚ)).eval (2 / 3 : ℚ) = 0) :
    ∃ P : ℤ[X], Q = (C 3 * X - C 2) * P ∧ (∀ d ≥ D, P.coeff d = 0) ∧ ∀ d, |P.coeff d| ≤ B := by
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  let b_rat : ℕ → ℚ := fun d => if d < D then bq32 Q D (D - d) else 0
  have hb_rec : ∀ d, 3 * b_rat d - 2 * b_rat (d + 1) = (Q.coeff (d + 1) : ℚ) := by
    intro d
    by_cases hd : d < D
    · simp only [b_rat, hd, ↓reduceIte]
      have hDd : D - d = (D - d - 1) + 1 := by omega
      rw [hDd, bq32]
      have hidx : D - (D - d - 1) = d + 1 := by omega
      rw [hidx]
      by_cases hd1 : d + 1 < D
      · simp only [hd1, ↓reduceIte]
        have hsub : D - (d + 1) = D - d - 1 := by omega
        rw [hsub]; ring
      · simp only [hd1, ↓reduceIte]
        have h0 : D - d - 1 = 0 := by omega
        rw [h0, bq32]; ring
    · simp only [b_rat, hd, ↓reduceIte, show ¬ (d + 1 < D) by omega, mul_zero, sub_self]
      have hq0 : Q.coeff (d + 1) = 0 := hdeg (d + 1) (by omega)
      simp [hq0]
  have hb0 : -2 * b_rat 0 = (Q.coeff 0 : ℚ) := by
    have heval : (Q.map (Int.castRingHom ℚ)).eval (2 / 3 : ℚ) =
        ∑ d ∈ range (D + 1), (Q.coeff d : ℚ) * (2 / 3 : ℚ) ^ d := by
      rw [eval_eq_sum_range' (n := D + 1)]
      · refine Finset.sum_congr rfl fun d _ => ?_; simp
      · by_cases hQ0 : Q.map (Int.castRingHom ℚ) = 0
        · simp [hQ0]
        · rw [Polynomial.natDegree_lt_iff_degree_lt hQ0]
          exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm => by
            simp [hdeg m (by omega)]
    have hgen : ∀ N : ℕ, ∑ d ∈ range N,
        (3 * b_rat d - 2 * b_rat (d + 1)) * (2 / 3 : ℚ) ^ (d + 1) =
        2 * b_rat 0 - 2 * b_rat N * (2 / 3 : ℚ) ^ N := by
      intro N; induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    have htele : ∑ d ∈ range D, (Q.coeff (d + 1) : ℚ) * (2 / 3 : ℚ) ^ (d + 1) =
        2 * b_rat 0 - 2 * b_rat D * (2 / 3 : ℚ) ^ D := by
      simpa [hb_rec] using hgen D
    have hbD : b_rat D = 0 := by simp [b_rat]
    rw [hbD, mul_zero, zero_mul, sub_zero] at htele
    rw [Finset.sum_range_succ'] at heval
    simp only [pow_zero, mul_one] at heval
    linarith
  have hden3 : ∀ k, ∃ z : ℤ, (3 : ℚ) ^ k * bq32 Q D k = z := by
    intro k; induction k with
    | zero => exact ⟨0, by simp [bq32]⟩
    | succ k ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨3 ^ k * Q.coeff (D - k) + 2 * z, ?_⟩
      rw [bq32]; push_cast; rw [← hz]; ring
  have hden2 : ∀ d, ∃ w : ℤ, (2 : ℚ) ^ (d + 1) * b_rat d = w := by
    intro d; induction d with
    | zero => exact ⟨-Q.coeff 0, by push_cast; linarith⟩
    | succ d ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨3 * w - 2 ^ (d + 1) * Q.coeff (d + 1), ?_⟩
      have hr := hb_rec d
      push_cast; rw [← hw]
      have h2m : (2 : ℚ) ^ (d + 1 + 1) * b_rat (d + 1) = (2 : ℚ) ^ (d + 1) * (2 * b_rat (d + 1)) := by
        ring
      rw [h2m]
      linear_combination -(2 : ℚ) ^ (d + 1) * hr
  have hb_int : ∀ d, ∃ z : ℤ, b_rat d = z := by
    intro d
    by_cases hd : d < D
    · obtain ⟨z, hz⟩ := hden3 (D - d)
      obtain ⟨w, hw⟩ := hden2 d
      have hz' : (3 : ℚ) ^ (D - d) * b_rat d = z := by simpa [b_rat, hd] using hz
      have hcop : IsCoprime ((3 : ℤ) ^ (D - d)) ((2 : ℤ) ^ (d + 1)) := by
        have h32 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
        exact (h32.pow_left).pow_right
      obtain ⟨u, v, huv⟩ := hcop
      refine ⟨u * z + v * w, ?_⟩
      have huv_q : (u : ℚ) * (3 : ℚ) ^ (D - d) + (v : ℚ) * (2 : ℚ) ^ (d + 1) = 1 := by
        exact_mod_cast huv
      push_cast
      rw [← hz', ← hw]
      linear_combination b_rat d * (-huv_q)
    · exact ⟨0, by simp [b_rat, hd]⟩
  have hbq_le : ∀ k, |bq32 Q D k| ≤ (B : ℚ) := by
    intro k; induction k with
    | zero => simp [bq32]; exact_mod_cast hB_nn
    | succ k ih =>
      rw [bq32, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 3)]
      have hqB : |(Q.coeff (D - k) : ℚ)| ≤ (B : ℚ) := by exact_mod_cast hB (D - k)
      have htri : |(Q.coeff (D - k) : ℚ) + 2 * bq32 Q D k| ≤
          |(Q.coeff (D - k) : ℚ)| + 2 * |bq32 Q D k| := by
        calc |(Q.coeff (D - k) : ℚ) + 2 * bq32 Q D k|
            ≤ |(Q.coeff (D - k) : ℚ)| + |2 * bq32 Q D k| := abs_add_le _ _
          _ = |(Q.coeff (D - k) : ℚ)| + 2 * |bq32 Q D k| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
      linarith
  choose b_int hb_int_eq using hb_int
  let P : ℤ[X] := ∑ d ∈ range D, C (b_int d) * X ^ d
  have hP_coeff : ∀ d, P.coeff d = if d < D then b_int d else 0 := by
    intro d
    change (Polynomial.lcoeff ℤ d) (∑ x ∈ range D, C (b_int x) * X ^ x) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
    by_cases hd : d < D
    · simp only [hd, ↓reduceIte]
      rw [Finset.sum_eq_single d]
      · simp
      · intro x _ hxd; simp [Ne.symm hxd]
      · intro h; exact absurd (Finset.mem_range.mpr hd) h
    · simp only [hd, ↓reduceIte]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxd : d ≠ x := by have := Finset.mem_range.mp hx; omega
      simp [hxd]
  have hP_rat : ∀ d, (P.coeff d : ℚ) = b_rat d := by
    intro d
    rw [hP_coeff d]
    by_cases hd : d < D
    · simp only [hd, ↓reduceIte]; exact (hb_int_eq d).symm
    · simp only [hd, ↓reduceIte, b_rat]; rfl
  refine ⟨P, ?_, ?_, ?_⟩
  · ext d
    apply Int.cast_injective (α := ℚ)
    have hcoeff_prod : (((C 3 * X - C 2) * P).coeff d : ℚ) =
        (if d = 0 then -2 * (P.coeff 0 : ℚ) else 3 * (P.coeff (d - 1) : ℚ) - 2 * (P.coeff d : ℚ)) := by
      cases d with
      | zero => simp [sub_mul, mul_assoc]
      | succ d => simp [sub_mul, mul_assoc, coeff_X_mul]
    rw [hcoeff_prod]
    cases d with
    | zero =>
      simp only [↓reduceIte, hP_rat 0]; exact hb0.symm
    | succ d =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hP_rat d, hP_rat (d + 1)]
      exact (hb_rec d).symm
  · intro d hd
    rw [hP_coeff d]
    simp [show ¬ (d < D) by omega]
  · intro d
    have hq : |(P.coeff d : ℚ)| ≤ (B : ℚ) := by
      rw [hP_rat d]
      by_cases hd : d < D
      · simp only [b_rat, hd, ↓reduceIte]; exact hbq_le (D - d)
      · simp only [b_rat, hd, ↓reduceIte, abs_zero]; exact_mod_cast hB_nn
    exact_mod_cast hq

/-- **Lemma 3.5(3a) (Exact Shift Index Identity for `(3X - 2)`-Descent):**
If `Q = (3X - 2) * P` with `deg P ≤ D - 1`, then for every sequence `g : ℕ → ℤ` and every `k ≥ D`,
`∑_{d ≤ D} Q_d g_{k-d} = 3 (∑_{d < D} P_d g_{k-1-d}) - 2 (∑_{d < D} P_d g_{k-d})`. -/
theorem mahler32_annihilator_index_identity (Q P : ℤ[X]) (D : ℕ)
    (hQ : Q = (C 3 * X - C 2) * P)
    (hPdeg : ∀ d ≥ D, P.coeff d = 0)
    (g : ℕ → ℤ) (k : ℕ) (_hk : D ≤ k) :
    ∑ d ∈ range (D + 1), Q.coeff d * g (k - d) =
      3 * (∑ d ∈ range D, P.coeff d * g (k - 1 - d)) -
      2 * (∑ d ∈ range D, P.coeff d * g (k - d)) := by
  have hQ0 : Q.coeff 0 = -2 * P.coeff 0 := by
    rw [hQ]; simp [sub_mul, mul_assoc]
  have hQs : ∀ d, Q.coeff (d + 1) = 3 * P.coeff d - 2 * P.coeff (d + 1) := by
    intro d; rw [hQ]; simp [sub_mul, mul_assoc, coeff_X_mul]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, hQ0]
  have hsplit : ∑ d ∈ range D, Q.coeff (d + 1) * g (k - (d + 1)) =
      3 * (∑ d ∈ range D, P.coeff d * g (k - 1 - d)) -
      2 * (∑ d ∈ range D, P.coeff (d + 1) * g (k - (d + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hQs d]
    have hidx : k - (d + 1) = k - 1 - d := by omega
    rw [hidx]; ring
  rw [hsplit]
  -- Shift ∑_{d < D} P.coeff (d+1) g (k - (d+1)) + P.coeff 0 g k = ∑_{d < D} P.coeff d g (k - d)
  have hshift : P.coeff 0 * g k + ∑ d ∈ range D, P.coeff (d + 1) * g (k - (d + 1)) =
      ∑ d ∈ range D, P.coeff d * g (k - d) := by
    have h1 := Finset.sum_range_succ' (fun d => P.coeff d * g (k - d)) D
    have h2 := Finset.sum_range_succ (fun d => P.coeff d * g (k - d)) D
    have hPD : P.coeff D = 0 := hPdeg D le_rfl
    simp only [Nat.sub_zero, hPD, zero_mul, add_zero] at h1 h2
    linarith
  linarith

/-- **Lemma 3.5(3b) (Sharp Unconditional Linear-Recurrence Kill):**
No nonzero `Q ∈ ℤ[X]` of degree `≤ D` and height `≤ B` can annihilate `δ` on `[a, a+R-1]`
(`D ≤ a`) along a Mahler `Z`-number orbit whenever `3 * B * ξ * (3/2)^a < 2^R` and
`(1/2) * (D + 1) * B * 3^D < ξ * (3/2)^(a + R)`. -/
theorem mahler32_sharp_linear_recurrence_kill {ξ : ℝ} (hZ : IsMahlerZ ξ)
    (Q : ℤ[X]) (hQ0 : Q ≠ 0) (D R a : ℕ) (B : ℤ)
    (hDa : D ≤ a)
    (hdeg : ∀ d > D, Q.coeff d = 0)
    (hB : ∀ d, |Q.coeff d| ≤ B)
    (hann : ∀ k, a ≤ k → k < a + R →
      ∑ d ∈ range (D + 1), Q.coeff d * (dOrbit ξ (k - d) : ℤ) = 0)
    (h_orb : 3 * (B : ℝ) * ξ * (3 / 2 : ℝ) ^ a < (2 : ℝ) ^ R)
    (h_sqz : (1 / 2 : ℝ) * ((D : ℝ) + 1) * (B : ℝ) * (3 : ℝ) ^ D <
      ξ * (3 / 2 : ℝ) ^ (a + R)) :
    False := by
  -- Helper: any polynomial P of degree ≤ d_cur, height ≤ B that annihilates gOrbit on [a0, a+R]
  -- with 3*B*ξ*(3/2)^a0 < 2^(a+R-a0) and (1/2)*(d_cur+1)*B*3^d_cur < ξ*(3/2)^(a+R) must be 0.
  have hstep : ∀ n, 2 * (gOrbit ξ (n + 1) : ℤ) = 3 * (gOrbit ξ n : ℤ) + (dOrbit ξ n : ℤ) := by
    intro n; exact_mod_cast (mahler32_step_of_frac hZ n).1
  -- Step 1: Forced orbit annihilation on [a, a + R]
  let Y : ℕ → ℤ := fun k => ∑ d ∈ range (D + 1), Q.coeff d * (gOrbit ξ (k - d) : ℤ)
  have hY_rec : ∀ k, a ≤ k → k < a + R → 2 * Y (k + 1) = 3 * Y k := by
    intro k hka hkR
    have h1 : 2 * Y (k + 1) - 3 * Y k =
        ∑ d ∈ range (D + 1), Q.coeff d * (dOrbit ξ (k - d) : ℤ) := by
      simp only [Y, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdD : d ≤ D := by have := Finset.mem_range.mp hd; omega
      have hidx : k + 1 - d = (k - d) + 1 := by omega
      rw [hidx]
      have hst := hstep (k - d)
      linear_combination Q.coeff d * hst
    linarith [hann k hka hkR]
  have hY_pow : ∀ t ≤ R, (2 : ℤ) ^ t * Y (a + t) = (3 : ℤ) ^ t * Y a := by
    intro t ht; induction t with
    | zero => simp
    | succ t ih =>
      have hrec := hY_rec (a + t) (by omega) (by omega)
      calc (2 : ℤ) ^ (t + 1) * Y (a + (t + 1))
          = (2 : ℤ) ^ t * (2 * Y ((a + t) + 1)) := by ring
        _ = (2 : ℤ) ^ t * (3 * Y (a + t)) := by rw [hrec]
        _ = 3 * ((2 : ℤ) ^ t * Y (a + t)) := by ring
        _ = 3 * ((3 : ℤ) ^ t * Y a) := by rw [ih (by omega)]
        _ = (3 : ℤ) ^ (t + 1) * Y a := by ring
  have h2R_dvd : (2 : ℤ) ^ R ∣ Y a := by
    have hcop : IsCoprime ((2 : ℤ) ^ R) ((3 : ℤ) ^ R) := by
      have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
      exact (h23.pow_left).pow_right
    exact hcop.dvd_of_dvd_mul_left ⟨Y (a + R), (hY_pow R le_rfl).symm⟩
  -- Bound |Y a| < 3 * B * ξ * (3/2)^a < 2^R
  have hY_bound : ∀ (P : ℤ[X]) (d_cur k0 : ℕ), d_cur ≤ k0 →
      (∀ d, |P.coeff d| ≤ B) →
      |(∑ d ∈ range (d_cur + 1), P.coeff d * (gOrbit ξ (k0 - d) : ℤ) : ℝ)| <
        3 * (B : ℝ) * ξ * (3 / 2 : ℝ) ^ k0 := by
    intro P d_cur k0 hk0 hPB
    have hB_pos : (0 : ℝ) < (B : ℝ) := by
      have hB_nn : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans (abs_nonneg _) (hB 0)
      by_contra hle; push Not at hle
      have hB0 : (B : ℝ) = 0 := le_antisymm hle hB_nn
      have hB0z : B = 0 := by exact_mod_cast hB0
      apply hQ0; ext d
      have := hB d; rw [hB0z] at this; exact abs_nonpos_iff.mp this
    have hsum_le : |(∑ d ∈ range (d_cur + 1), (P.coeff d : ℝ) * (gOrbit ξ (k0 - d) : ℝ))| ≤
        (B : ℝ) * ξ * (3 / 2 : ℝ) ^ k0 * ∑ d ∈ range (d_cur + 1), (2 / 3 : ℝ) ^ d := by
      calc |(∑ d ∈ range (d_cur + 1), (P.coeff d : ℝ) * (gOrbit ξ (k0 - d) : ℝ))|
          ≤ ∑ d ∈ range (d_cur + 1), |(P.coeff d : ℝ) * (gOrbit ξ (k0 - d) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ range (d_cur + 1), (B : ℝ) * (ξ * (3 / 2 : ℝ) ^ k0 * (2 / 3 : ℝ) ^ d) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_le : d ≤ d_cur := by have := Finset.mem_range.mp hd; omega
            have hgnn : (0 : ℝ) ≤ (gOrbit ξ (k0 - d) : ℝ) := Nat.cast_nonneg _
            rw [abs_mul, abs_of_nonneg hgnn]
            have hg_le : (gOrbit ξ (k0 - d) : ℝ) ≤ ξ * (3 / 2 : ℝ) ^ (k0 - d) := by
              have := gOrbit_add_rOrbit hZ.1 (k0 - d)
              have hr := Int.fract_nonneg (ξ * (3 / 2 : ℝ) ^ (k0 - d))
              unfold rOrbit at this; linarith
            have hpow : (3 / 2 : ℝ) ^ (k0 - d) = (3 / 2 : ℝ) ^ k0 * (2 / 3 : ℝ) ^ d := by
              have h1 : (3 / 2 : ℝ) ^ k0 = (3 / 2 : ℝ) ^ (k0 - d) * (3 / 2 : ℝ) ^ d := by
                rw [← pow_add]; congr 1; omega
              rw [h1, mul_assoc, ← mul_pow]; norm_num
            rw [hpow] at hg_le
            have hc_le : |(P.coeff d : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hPB d
            have hnn : 0 ≤ (gOrbit ξ (k0 - d) : ℝ) := Nat.cast_nonneg _
            calc |(P.coeff d : ℝ)| * (gOrbit ξ (k0 - d) : ℝ)
                ≤ (B : ℝ) * (gOrbit ξ (k0 - d) : ℝ) := mul_le_mul_of_nonneg_right hc_le hnn
              _ ≤ (B : ℝ) * (ξ * ((3 / 2 : ℝ) ^ k0 * (2 / 3 : ℝ) ^ d)) :=
                  mul_le_mul_of_nonneg_left hg_le (le_of_lt hB_pos)
              _ = (B : ℝ) * (ξ * (3 / 2 : ℝ) ^ k0 * (2 / 3 : ℝ) ^ d) := by ring
        _ = (B : ℝ) * ξ * (3 / 2 : ℝ) ^ k0 * ∑ d ∈ range (d_cur + 1), (2 / 3 : ℝ) ^ d := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    have hgeom : ∑ d ∈ range (d_cur + 1), (2 / 3 : ℝ) ^ d < 3 := by
      rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
      have hpos : (0 : ℝ) < (2 / 3 : ℝ) ^ (d_cur + 1) := by positivity
      have hrew : ((2 / 3 : ℝ) ^ (d_cur + 1) - 1) / (2 / 3 - 1) =
          3 * (1 - (2 / 3 : ℝ) ^ (d_cur + 1)) := by ring
      rw [hrew]; linarith
    have hfac_pos : 0 < (B : ℝ) * ξ * (3 / 2 : ℝ) ^ k0 := by have := hZ.1; positivity
    have hcast : (∑ d ∈ range (d_cur + 1), P.coeff d * (gOrbit ξ (k0 - d) : ℤ) : ℝ) =
        ∑ d ∈ range (d_cur + 1), (P.coeff d : ℝ) * (gOrbit ξ (k0 - d) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    calc |(∑ d ∈ range (d_cur + 1), (P.coeff d : ℝ) * (gOrbit ξ (k0 - d) : ℝ))|
        ≤ (B : ℝ) * ξ * (3 / 2 : ℝ) ^ k0 * ∑ d ∈ range (d_cur + 1), (2 / 3 : ℝ) ^ d := hsum_le
      _ < (B : ℝ) * ξ * (3 / 2 : ℝ) ^ k0 * 3 := mul_lt_mul_of_pos_left hgeom hfac_pos
      _ = 3 * (B : ℝ) * ξ * (3 / 2 : ℝ) ^ k0 := by ring
  have hYa0 : Y a = 0 := by
    by_contra hne
    have hdvd_abs : (2 : ℤ) ^ R ∣ |Y a| := by
      rcases le_or_gt 0 (Y a) with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact dvd_neg.mpr h2R_dvd
    have habs : (2 : ℤ) ^ R ≤ |Y a| := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
    have habs_r : (2 : ℝ) ^ R ≤ |(Y a : ℝ)| := by exact_mod_cast habs
    have hlt := hY_bound Q D a hDa hB
    have hlt' : |(Y a : ℝ)| < 3 * (B : ℝ) * ξ * (3 / 2 : ℝ) ^ a := by simpa [Y] using hlt
    linarith
  have hY_zero : ∀ k, a ≤ k → k ≤ a + R → Y k = 0 := by
    intro k hka hkR
    have hp := hY_pow (k - a) (by omega)
    have hidx : a + (k - a) = k := by omega
    rw [hidx, hYa0, mul_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_left (by positivity)
  -- Step 2: Strong induction on degree d_cur to strip all (3X - 2) factors until P(2/3) ≠ 0
  have hdesc : ∀ d_cur : ℕ, d_cur ≤ D →
      ∀ (P : ℤ[X]), P ≠ 0 →
        (∀ d > d_cur, P.coeff d = 0) →
        (∀ d, |P.coeff d| ≤ B) →
        (∀ k, a - (D - d_cur) ≤ k → k ≤ a + R →
          ∑ d ∈ range (d_cur + 1), P.coeff d * (gOrbit ξ (k - d) : ℤ) = 0) →
        False := by
    intro d_cur
    induction d_cur with
    | zero =>
      intro _ P hP0 hPdeg hPB hPann
      have hP0_ne : P.coeff 0 ≠ 0 := by
        intro hc0; apply hP0; ext d
        cases d with
        | zero => exact hc0
        | succ d => exact hPdeg (d + 1) (by omega)
      have hz := hPann (a + R) (by omega) le_rfl
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero] at hz
      have hg0 : gOrbit ξ (a + R) = 0 := by
        have := (mul_eq_zero.mp hz).resolve_left hP0_ne
        exact_mod_cast this
      -- Contradicts h_sqz: ξ * (3/2)^(a+R) > (1/2)*(D+1)*B*3^D ≥ 1/2, wait: g = 0 → ξ*(3/2)^(a+R) = r < 1/2!
      have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by
        have h1 : (1 : ℤ) ≤ |P.coeff 0| := Int.one_le_abs hP0_ne
        have h2 : (1 : ℤ) ≤ B := le_trans h1 (hPB 0)
        exact_mod_cast h2
      have h3D : (1 : ℝ) ≤ (3 : ℝ) ^ D := one_le_pow₀ (by norm_num)
      have hD1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
      have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ((D : ℝ) + 1) * (B : ℝ) * (3 : ℝ) ^ D := by
        have hprod1 : (1 : ℝ) ≤ ((D : ℝ) + 1) * (B : ℝ) :=
          one_le_mul_of_one_le_of_one_le hD1 hB_ge1
        have hprod2 : (1 : ℝ) ≤ ((D : ℝ) + 1) * (B : ℝ) * (3 : ℝ) ^ D :=
          one_le_mul_of_one_le_of_one_le hprod1 h3D
        linarith
      have hr := gOrbit_add_rOrbit hZ.1 (a + R)
      rw [hg0, Nat.cast_zero, zero_add] at hr
      have hrl : rOrbit ξ (a + R) < 1 / 2 := hZ.2 (a + R)
      linarith
    | succ d' ih =>
      intro hd'D P hP0 hPdeg hPB hPann
      by_cases hroot : (P.map (Int.castRingHom ℚ)).eval (2 / 3 : ℚ) = 0
      · -- Factor P = (3X - 2) * P' and descend!
        obtain ⟨P', hPeq, hP'deg, hP'B⟩ :=
          mahler32_poly_3z_minus_2_descent P (d' + 1) B hPdeg hPB hroot
        have hP'0 : P' ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hPeq; exact hP0 hPeq
        let a0 := a - (D - (d' + 1))
        let Z : ℕ → ℤ := fun k => ∑ d ∈ range (d' + 1), P'.coeff d * (gOrbit ξ (k - d) : ℤ)
        have hZ_rec : ∀ k, a0 ≤ k → k ≤ a + R → 2 * Z k = 3 * Z (k - 1) := by
          intro k hka0 hkR
          have hkD : d' + 1 ≤ k := by omega
          have hidx := mahler32_annihilator_index_identity P P' (d' + 1) hPeq hP'deg
            (fun n => (gOrbit ξ n : ℤ)) k hkD
          have hzero := hPann k hka0 hkR
          simp only [Z] at ⊢
          linarith
        have hZ_pow : ∀ t ≤ (a + R) - (a0 - 1),
            (2 : ℤ) ^ t * Z ((a0 - 1) + t) = (3 : ℤ) ^ t * Z (a0 - 1) := by
          intro t ht; induction t with
          | zero => simp
          | succ t iht =>
            have hrec := hZ_rec ((a0 - 1) + (t + 1)) (by omega) (by omega)
            have hsub : (a0 - 1) + (t + 1) - 1 = (a0 - 1) + t := by omega
            rw [hsub] at hrec
            calc (2 : ℤ) ^ (t + 1) * Z ((a0 - 1) + (t + 1))
                = (2 : ℤ) ^ t * (2 * Z ((a0 - 1) + (t + 1))) := by ring
              _ = (2 : ℤ) ^ t * (3 * Z ((a0 - 1) + t)) := by rw [hrec]
              _ = 3 * ((2 : ℤ) ^ t * Z ((a0 - 1) + t)) := by ring
              _ = 3 * ((3 : ℤ) ^ t * Z (a0 - 1)) := by rw [iht (by omega)]
              _ = (3 : ℤ) ^ (t + 1) * Z (a0 - 1) := by ring
        have hlen : R ≤ (a + R) - (a0 - 1) := by omega
        have h2R : (2 : ℤ) ^ R ∣ Z (a0 - 1) := by
          have hcop : IsCoprime ((2 : ℤ) ^ R) ((3 : ℤ) ^ R) := by
            have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
            exact (h23.pow_left).pow_right
          exact hcop.dvd_of_dvd_mul_left ⟨Z ((a0 - 1) + R), (hZ_pow R hlen).symm⟩
        have hZ0 : Z (a0 - 1) = 0 := by
          by_contra hne
          have hdvd_abs : (2 : ℤ) ^ R ∣ |Z (a0 - 1)| := by
            rcases le_or_gt 0 (Z (a0 - 1)) with h | h
            · rwa [abs_of_nonneg h]
            · rw [abs_of_neg h]; exact dvd_neg.mpr h2R
          have habs : (2 : ℤ) ^ R ≤ |Z (a0 - 1)| := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
          have habs_r : (2 : ℝ) ^ R ≤ |(Z (a0 - 1) : ℝ)| := by exact_mod_cast habs
          have hlt := hY_bound P' d' (a0 - 1) (by omega) hP'B
          have hpow_le : (3 / 2 : ℝ) ^ (a0 - 1) ≤ (3 / 2 : ℝ) ^ a :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hB_nn : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans (abs_nonneg _) (hB 0)
          have hle2 : 3 * (B : ℝ) * ξ * (3 / 2 : ℝ) ^ (a0 - 1) ≤ 3 * (B : ℝ) * ξ * (3 / 2 : ℝ) ^ a :=
            mul_le_mul_of_nonneg_left hpow_le (by have := hZ.1; positivity)
          have hlt' : |(Z (a0 - 1) : ℝ)| < 3 * (B : ℝ) * ξ * (3 / 2 : ℝ) ^ (a0 - 1) := by
            simpa [Z] using hlt
          linarith
        have hZ_zero : ∀ k, a - (D - d') ≤ k → k ≤ a + R → Z k = 0 := by
          intro k hk1 hk2
          have ha0_eq : a - (D - d') = a0 - 1 := by omega
          rw [ha0_eq] at hk1
          have hp := hZ_pow (k - (a0 - 1)) (by omega)
          have hidx : (a0 - 1) + (k - (a0 - 1)) = k := by omega
          rw [hidx, hZ0, mul_zero] at hp
          exact (mul_eq_zero.mp hp).resolve_left (by positivity)
        exact ih (by omega) P' hP'0 (fun d hd => hP'deg d (by omega)) hP'B hZ_zero
      · -- P(2/3) ≠ 0: apply non-vanishing squeeze at k = a + R!
        have hz := hPann (a + R) (by omega) le_rfl
        have hz_r : ∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * (gOrbit ξ (a + R - d) : ℝ) = 0 := by
          exact_mod_cast hz
        have heval_q : (P.map (Int.castRingHom ℚ)).eval (2 / 3 : ℚ) =
            ∑ d ∈ range (d' + 2), (P.coeff d : ℚ) * (2 / 3 : ℚ) ^ d := by
          rw [eval_eq_sum_range' (n := d' + 2)]
          · refine Finset.sum_congr rfl fun d _ => ?_; simp
          · by_cases hPmap : P.map (Int.castRingHom ℚ) = 0
            · simp [hPmap]
            · rw [Polynomial.natDegree_lt_iff_degree_lt hPmap]
              exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm => by
                simp [hPdeg m (by omega)]
        -- 3^(d'+1) * P(2/3) is a nonzero integer, hence |P(2/3)| ≥ 3^(-(d'+1)) ≥ 3^(-D)
        have hint : ∃ z : ℤ, (3 : ℚ) ^ (d' + 1) * (P.map (Int.castRingHom ℚ)).eval (2 / 3 : ℚ) = z := by
          refine ⟨∑ d ∈ range (d' + 2), P.coeff d * 2 ^ d * 3 ^ (d' + 1 - d), ?_⟩
          rw [heval_q, Finset.mul_sum]; push_cast
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_le : d ≤ d' + 1 := by have := Finset.mem_range.mp hd; omega
          have h3p : (3 : ℚ) ^ (d' + 1) = (3 : ℚ) ^ d * (3 : ℚ) ^ (d' + 1 - d) := by
            rw [← pow_add]; congr 1; omega
          rw [div_pow, h3p]; field_simp
        obtain ⟨z, hz_eq⟩ := hint
        have hz_ne : z ≠ 0 := by
          intro h0; rw [h0, Int.cast_zero] at hz_eq
          exact hroot ((mul_eq_zero.mp hz_eq).resolve_left (by positivity))
        have hP_lb : (1 : ℝ) / (3 : ℝ) ^ D ≤
            |∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * (2 / 3 : ℝ) ^ d| := by
          have hz_ge1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
          have hcast_eq : (3 : ℝ) ^ (d' + 1) *
              (∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * (2 / 3 : ℝ) ^ d) = (z : ℝ) := by
            have := congrArg (Rat.cast : ℚ → ℝ) hz_eq
            rw [heval_q] at this; push_cast at this; exact this
          have h3le : (3 : ℝ) ^ (d' + 1) ≤ (3 : ℝ) ^ D :=
            pow_le_pow_right₀ (by norm_num) hd'D
          rw [div_le_iff₀ (by positivity)]
          calc (1 : ℝ) ≤ |(z : ℝ)| := hz_ge1
            _ = (3 : ℝ) ^ (d' + 1) * |∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * (2 / 3 : ℝ) ^ d| := by
                rw [← hcast_eq, abs_mul, abs_of_pos (by positivity)]
            _ ≤ (3 : ℝ) ^ D * |∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * (2 / 3 : ℝ) ^ d| :=
                mul_le_mul_of_nonneg_right h3le (abs_nonneg _)
            _ = |∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * (2 / 3 : ℝ) ^ d| * (3 : ℝ) ^ D := by ring
        -- Substitute g = ξ*(3/2)^(a+R-d) - r into hz_r
        have hsub_eq : ξ * (3 / 2 : ℝ) ^ (a + R) *
            (∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * (2 / 3 : ℝ) ^ d) =
            ∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * rOrbit ξ (a + R - d) := by
          have h1 : ∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * (gOrbit ξ (a + R - d) : ℝ) =
              ξ * (3 / 2 : ℝ) ^ (a + R) *
                (∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * (2 / 3 : ℝ) ^ d) -
              ∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * rOrbit ξ (a + R - d) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_le : d ≤ d' + 1 := by have := Finset.mem_range.mp hd; omega
            have hg := gOrbit_add_rOrbit hZ.1 (a + R - d)
            have hpow : (3 / 2 : ℝ) ^ (a + R - d) = (3 / 2 : ℝ) ^ (a + R) * (2 / 3 : ℝ) ^ d := by
              have h2 : (3 / 2 : ℝ) ^ (a + R) = (3 / 2 : ℝ) ^ (a + R - d) * (3 / 2 : ℝ) ^ d := by
                rw [← pow_add]; congr 1; omega
              rw [h2, mul_assoc, ← mul_pow]; norm_num
            rw [hpow] at hg
            linear_combination (P.coeff d : ℝ) * hg
          linarith
        have hr_ub : |∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * rOrbit ξ (a + R - d)| ≤
            (1 / 2 : ℝ) * ((D : ℝ) + 1) * (B : ℝ) := by
          calc |∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * rOrbit ξ (a + R - d)|
              ≤ ∑ d ∈ range (d' + 2), |(P.coeff d : ℝ) * rOrbit ξ (a + R - d)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _d ∈ range (d' + 2), (B : ℝ) * (1 / 2 : ℝ) := by
                refine Finset.sum_le_sum fun d _ => ?_
                have hrnn : 0 ≤ rOrbit ξ (a + R - d) := Int.fract_nonneg _
                rw [abs_mul, abs_of_nonneg hrnn]
                have hc : |(P.coeff d : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hPB d
                have hr : rOrbit ξ (a + R - d) ≤ 1 / 2 := le_of_lt (hZ.2 (a + R - d))
                have hBnn : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans (abs_nonneg _) (hB 0)
                exact mul_le_mul hc hr (Int.fract_nonneg _) hBnn
            _ = ((d' + 2 : ℕ) : ℝ) * ((B : ℝ) * (1 / 2 : ℝ)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ ((D : ℝ) + 1) * ((B : ℝ) * (1 / 2 : ℝ)) := by
                have hle : ((d' + 2 : ℕ) : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast (show d' + 2 ≤ D + 1 by omega)
                have hBnn : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans (abs_nonneg _) (hB 0)
                exact mul_le_mul_of_nonneg_right hle (by positivity)
            _ = (1 / 2 : ℝ) * ((D : ℝ) + 1) * (B : ℝ) := by ring
        have hcontra : ξ * (3 / 2 : ℝ) ^ (a + R) * ((1 : ℝ) / (3 : ℝ) ^ D) ≤
            (1 / 2 : ℝ) * ((D : ℝ) + 1) * (B : ℝ) := by
          calc ξ * (3 / 2 : ℝ) ^ (a + R) * ((1 : ℝ) / (3 : ℝ) ^ D)
              ≤ ξ * (3 / 2 : ℝ) ^ (a + R) *
                  |∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * (2 / 3 : ℝ) ^ d| :=
                mul_le_mul_of_nonneg_left hP_lb (by have := hZ.1; positivity)
            _ = |ξ * (3 / 2 : ℝ) ^ (a + R) *
                  (∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * (2 / 3 : ℝ) ^ d)| := by
                rw [abs_mul, abs_of_pos (mul_pos hZ.1 (by positivity))]
            _ = |∑ d ∈ range (d' + 2), (P.coeff d : ℝ) * rOrbit ξ (a + R - d)| := by rw [hsub_eq]
            _ ≤ (1 / 2 : ℝ) * ((D : ℝ) + 1) * (B : ℝ) := hr_ub
        have hcontra2 : ξ * (3 / 2 : ℝ) ^ (a + R) ≤
            (1 / 2 : ℝ) * ((D : ℝ) + 1) * (B : ℝ) * (3 : ℝ) ^ D := by
          have h3pos : (0 : ℝ) < (3 : ℝ) ^ D := by positivity
          have hmul := mul_le_mul_of_nonneg_right hcontra (le_of_lt h3pos)
          have hlhs : ξ * (3 / 2 : ℝ) ^ (a + R) * (1 / (3 : ℝ) ^ D) * (3 : ℝ) ^ D =
              ξ * (3 / 2 : ℝ) ^ (a + R) := by field_simp
          linarith
        linarith
  exact hdesc D le_rfl Q hQ0 hdeg hB (fun k hk1 hk2 => by
    simp only [Nat.sub_self, Nat.sub_zero] at hk1
    exact hY_zero k hk1 hk2)

/-- **Lemma 3.5(4) (Exact Siegel-Annihilator Obstruction Factor `(3/2)(D+1) B² · 3^(D-R)`):**
If `(3/2)^a < 2^R / (3 B ξ)` with `B > 0, ξ > 0`, then
`((D+1) B / (2 ξ)) * (2/3)^(a+R) > (3/2) * (D+1) * B² * 3^(D - R) * 3^(-D)`. -/
theorem mahler32_siegel_obstruction_factor {D R a : ℕ} {B ξ : ℝ}
    (hB : 0 < B) (hξ : 0 < ξ) (hDR : R ≤ D)
    (h_ann : 3 * B * ξ * (3 / 2 : ℝ) ^ a < (2 : ℝ) ^ R) :
    (3 / 2 : ℝ) * ((D : ℝ) + 1) * B ^ 2 * (3 : ℝ) ^ (D - R) * (3 : ℝ) ^ (-(D : ℤ)) <
      (((D : ℝ) + 1) * B / (2 * ξ)) * (2 / 3 : ℝ) ^ (a + R) := by
  have h23a : (3 * B * ξ) / (2 : ℝ) ^ R < (2 / 3 : ℝ) ^ a := by
    rw [div_lt_iff₀ (by positivity)]
    have hinv : (3 / 2 : ℝ) ^ a * (2 / 3 : ℝ) ^ a = 1 := by
      rw [← mul_pow]; norm_num
    have hmul : 3 * B * ξ * (3 / 2 : ℝ) ^ a * (2 / 3 : ℝ) ^ a < (2 : ℝ) ^ R * (2 / 3 : ℝ) ^ a :=
      mul_lt_mul_of_pos_right h_ann (by positivity)
    have hlhs : 3 * B * ξ * (3 / 2 : ℝ) ^ a * (2 / 3 : ℝ) ^ a = 3 * B * ξ := by
      rw [mul_assoc, hinv, mul_one]
    linarith
  have hpos_fac : 0 < (((D : ℝ) + 1) * B / (2 * ξ)) * (2 / 3 : ℝ) ^ R := by positivity
  have hstep : (((D : ℝ) + 1) * B / (2 * ξ)) * (2 / 3 : ℝ) ^ R * ((3 * B * ξ) / (2 : ℝ) ^ R) <
      (((D : ℝ) + 1) * B / (2 * ξ)) * (2 / 3 : ℝ) ^ R * (2 / 3 : ℝ) ^ a :=
    mul_lt_mul_of_pos_left h23a hpos_fac
  have hrhs : (((D : ℝ) + 1) * B / (2 * ξ)) * (2 / 3 : ℝ) ^ R * (2 / 3 : ℝ) ^ a =
      (((D : ℝ) + 1) * B / (2 * ξ)) * (2 / 3 : ℝ) ^ (a + R) := by
    rw [mul_assoc, ← pow_add, add_comm R a]
  have hlhs : (((D : ℝ) + 1) * B / (2 * ξ)) * (2 / 3 : ℝ) ^ R * ((3 * B * ξ) / (2 : ℝ) ^ R) =
      (3 / 2 : ℝ) * ((D : ℝ) + 1) * B ^ 2 * (3 : ℝ) ^ (D - R) * (3 : ℝ) ^ (-(D : ℤ)) := by
    have hpow3 : (3 : ℝ) ^ (D - R) * (3 : ℝ) ^ (-(D : ℤ)) = ((3 : ℝ) ^ R)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
      have hD : (3 : ℝ) ^ D = (3 : ℝ) ^ (D - R) * (3 : ℝ) ^ R := by
        rw [← pow_add]; congr 1; omega
      rw [hD]
      have h1 : (3 : ℝ) ^ (D - R) ≠ 0 := by positivity
      have h2 : (3 : ℝ) ^ R ≠ 0 := by positivity
      field_simp
    rw [mul_assoc _ ((3 : ℝ) ^ (D - R)), hpow3, div_pow]
    have h2R : (2 : ℝ) ^ R ≠ 0 := by positivity
    have h3R : (3 : ℝ) ^ R ≠ 0 := by positivity
    have hξne : ξ ≠ 0 := ne_of_gt hξ
    field_simp
  linarith

/-- **Lemma 3.7(1) Key 2-Adic Non-Vanishing Lemma:**
For any `σ : ℕ → ℤ` with `∀ j, σ j = -1 ∨ σ j = 0 ∨ σ j = 1` and any finite interval `[a, b)`,
if there exists `j ∈ [a, b)` with `σ j ≠ 0`, then
`∑ j ∈ Finset.Ico a b, σ j * 2^j * 3^(b - 1 - j) ≠ 0`. -/
theorem mahler32_defect_sum_nonzero_2adic {σ : ℕ → ℤ}
    (hσ : ∀ j, σ j = -1 ∨ σ j = 0 ∨ σ j = 1) {a b : ℕ}
    (hne : ∃ j ∈ Finset.Ico a b, σ j ≠ 0) :
    ∑ j ∈ Finset.Ico a b, σ j * (2 : ℤ) ^ j * (3 : ℤ) ^ (b - 1 - j) ≠ 0 := by
  classical
  let S := (Finset.Ico a b).filter (fun j => σ j ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨j, hj, hσj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hσj⟩⟩
  let j0 := S.min' hSne
  have hj0_mem : j0 ∈ S := Finset.min'_mem S hSne
  have hj0_ico : j0 ∈ Finset.Ico a b := (Finset.mem_filter.mp hj0_mem).1
  have hj0_ne : σ j0 ≠ 0 := (Finset.mem_filter.mp hj0_mem).2
  intro hsum0
  -- Split the sum into j0 and the rest (all j > j0 with σ j ≠ 0 are divisible by 2^(j0+1))
  have hrest_dvd : (2 : ℤ) ^ (j0 + 1) ∣
      ∑ j ∈ (Finset.Ico a b).erase j0, σ j * (2 : ℤ) ^ j * (3 : ℤ) ^ (b - 1 - j) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj_ico : j ∈ Finset.Ico a b := Finset.mem_of_mem_erase hj
    have hj_ne : j ≠ j0 := Finset.ne_of_mem_erase hj
    by_cases hσj : σ j = 0
    · simp [hσj]
    · have hj_S : j ∈ S := Finset.mem_filter.mpr ⟨hj_ico, hσj⟩
      have hle : j0 ≤ j := Finset.min'_le S j hj_S
      have hgt : j0 + 1 ≤ j := by omega
      have hpow : (2 : ℤ) ^ (j0 + 1) ∣ (2 : ℤ) ^ j := pow_dvd_pow 2 hgt
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  have hsplit : ∑ j ∈ Finset.Ico a b, σ j * (2 : ℤ) ^ j * (3 : ℤ) ^ (b - 1 - j) =
      σ j0 * (2 : ℤ) ^ j0 * (3 : ℤ) ^ (b - 1 - j0) +
      ∑ j ∈ (Finset.Ico a b).erase j0, σ j * (2 : ℤ) ^ j * (3 : ℤ) ^ (b - 1 - j) :=
    (Finset.add_sum_erase _ _ hj0_ico).symm
  have hdvd_j0 : (2 : ℤ) ^ (j0 + 1) ∣ σ j0 * (2 : ℤ) ^ j0 * (3 : ℤ) ^ (b - 1 - j0) := by
    have heq : σ j0 * (2 : ℤ) ^ j0 * (3 : ℤ) ^ (b - 1 - j0) =
        -(∑ j ∈ (Finset.Ico a b).erase j0, σ j * (2 : ℤ) ^ j * (3 : ℤ) ^ (b - 1 - j)) := by
      linarith
    rw [heq]; exact dvd_neg.mpr hrest_dvd
  -- Cancel 2^j0 to get 2 ∣ σ j0 * 3^(b - 1 - j0), impossible since both are odd!
  have h2dvd : (2 : ℤ) ∣ σ j0 * (3 : ℤ) ^ (b - 1 - j0) := by
    obtain ⟨k, hk⟩ := hdvd_j0
    refine ⟨k, ?_⟩
    have hpow : (2 : ℤ) ^ (j0 + 1) = (2 : ℤ) ^ j0 * 2 := pow_succ 2 j0
    have hne2 : (2 : ℤ) ^ j0 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne2
    linarith [show (2 : ℤ) ^ j0 * (σ j0 * (3 : ℤ) ^ (b - 1 - j0)) =
      σ j0 * (2 : ℤ) ^ j0 * (3 : ℤ) ^ (b - 1 - j0) by ring,
      show (2 : ℤ) ^ j0 * (2 * k) = (2 : ℤ) ^ (j0 + 1) * k by rw [hpow]; ring]
  have h3odd : (3 : ℤ) ^ (b - 1 - j0) % 2 = 1 := by
    induction (b - 1 - j0) with
    | zero => rfl
    | succ t ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
  rcases hσ j0 with hneg | h0 | hpos
  · rw [hneg] at h2dvd
    obtain ⟨k, hk⟩ := h2dvd
    omega
  · exact hj0_ne h0
  · rw [hpos, one_mul] at h2dvd
    obtain ⟨k, hk⟩ := h2dvd
    omega

/-- **Lemma 3.7(3) Exact Arithmetic Thresholds for Base-3/2 Cross-Repeat `K`-Elimination:**
`(3/2)^78 < 24^10` (since `log_{3/2}(24) ≈ 7.83804`) and `(3/2)^44 < 6^10`
(since `log_{3/2}(6) ≈ 4.41902`). -/
theorem mahler32_cross_repeat_thresholds :
    (3 / 2 : ℚ) ^ 78 < (24 : ℚ) ^ 10 ∧ (3 / 2 : ℚ) ^ 44 < (6 : ℚ) ^ 10 := by
  constructor <;> norm_num

end GA1.Mahler32AnnihilatorAndSubspace
