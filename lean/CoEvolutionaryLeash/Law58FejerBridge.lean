import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Law 58–Fejér Archimedean-Window Bridge (Chain 1, Steps 1–4)

Standalone Lean 4 formalization of the core analytical inequalities for the
Chain 1 Law 58–Fejér Archimedean-Window Bridge in Benchmark B.
-/

noncomputable section

open scoped BigOperators

namespace Law58FejerBridge

/-! ## 1. Growth Rate α and Geometric Series Bound -/

/-- If `1 < α` and `α ^ 4 = α + 1`, then `α < 123 / 100`. -/
theorem alpha_lt_123 {α : ℝ} (h1 : 1 < α) (h4 : α ^ 4 = α + 1) :
    α < 123 / 100 := by
  by_contra h
  push Not at h
  have hpoly : α ^ 4 - α - 1 =
      (α - 123 / 100) * (α ^ 3 + (123 / 100) * α ^ 2 + (123 / 100) ^ 2 * α + (123 / 100) ^ 3 - 1) +
        ((123 / 100 : ℝ) ^ 4 - 123 / 100 - 1) := by ring
  have hfac1 : 0 ≤ α - 123 / 100 := by linarith
  have hfac2 : 0 ≤ α ^ 3 + (123 / 100) * α ^ 2 + (123 / 100) ^ 2 * α + (123 / 100) ^ 3 - 1 := by
    nlinarith
  have hrem : (0 : ℝ) < (123 / 100 : ℝ) ^ 4 - 123 / 100 - 1 := by norm_num
  linarith [mul_nonneg hfac1 hfac2]

/-- If `1 < α` and `α ^ 4 = α + 1`, then `α < 4 / 3`. -/
theorem alpha_lt_four_thirds {α : ℝ} (h1 : 1 < α) (h4 : α ^ 4 = α + 1) :
    α < 4 / 3 := by
  linarith [alpha_lt_123 h1 h4]

/-- Geometric series bound for `(α / 2)^s`: bounded by `2 / (2 - α)` and `< 3`. -/
theorem geom_sum_alpha_half_bound {α : ℝ} (h1 : 1 < α) (h4 : α ^ 4 = α + 1) (S : ℕ) :
    ∑ s ∈ Finset.range S, (α / 2) ^ s ≤ 2 / (2 - α) ∧
      ∑ s ∈ Finset.range S, (α / 2) ^ s < 3 := by
  have hα123 : α < 123 / 100 := alpha_lt_123 h1 h4
  have hr_nonneg : 0 ≤ α / 2 := by linarith
  have hr_lt_one : α / 2 < 1 := by linarith
  have hr_ne_one : α / 2 ≠ 1 := ne_of_lt hr_lt_one
  have hsum : ∑ s ∈ Finset.range S, (α / 2) ^ s = (1 - (α / 2) ^ S) / (1 - α / 2) := by
    rw [geom_sum_eq hr_ne_one]
    have h1r : α / 2 - 1 = -(1 - α / 2) := by ring
    have h2r : (α / 2) ^ S - 1 = -(1 - (α / 2) ^ S) := by ring
    rw [h1r, h2r, neg_div_neg_eq]
  have hpow : 0 ≤ (α / 2) ^ S := pow_nonneg hr_nonneg S
  have hden : 0 < 1 - α / 2 := by linarith
  have hle : ∑ s ∈ Finset.range S, (α / 2) ^ s ≤ 2 / (2 - α) := by
    rw [hsum]
    have hle1 : (1 - (α / 2) ^ S) / (1 - α / 2) ≤ 1 / (1 - α / 2) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    have heq : 1 / (1 - α / 2) = 2 / (2 - α) := by field_simp
    linarith
  have hlt3 : 2 / (2 - α) < 3 := by
    rw [div_lt_iff₀ (by linarith : 0 < 2 - α)]
    linarith
  exact ⟨hle, lt_of_le_of_lt hle hlt3⟩

/-! ## 2. Fejér Kernel Identity, Nonnegativity, and Positive Lower Bound -/

/-- Real Fejér kernel of order `V` at `t : ℝ`. -/
def fejerKernel (V : ℕ) (t : ℝ) : ℝ :=
  (1 / (V : ℝ)) *
    ∑ v ∈ Finset.Icc (-(V : ℤ) + 1) ((V : ℤ) - 1),
      (1 - (|v| : ℝ) / (V : ℝ)) * Real.cos (2 * Real.pi * (v : ℝ) * t)

private lemma sum_Icc_neg_pos (f : ℤ → ℝ) (hf : ∀ v, f (-v) = f v) (V : ℕ) :
    ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), f v =
      f 0 + 2 * ∑ n ∈ Finset.range V, f ((V : ℤ) - (n : ℤ)) := by
  induction V with
  | zero => simp
  | succ V ih =>
    have hIcc : Finset.Icc (-((V + 1 : ℕ) : ℤ)) ((V + 1 : ℕ) : ℤ) =
        insert (-((V + 1 : ℕ) : ℤ)) (insert ((V + 1 : ℕ) : ℤ) (Finset.Icc (-(V : ℤ)) (V : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert, Finset.sum_insert]
    · rw [ih, Finset.sum_range_succ']
      have h1 : f (-((V + 1 : ℕ) : ℤ)) = f ((V + 1 : ℕ) : ℤ) := hf _
      have h2 : ∑ k ∈ Finset.range V, f (((V + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) =
          ∑ k ∈ Finset.range V, f ((V : ℤ) - (k : ℤ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        omega
      rw [h1, h2]
      push_cast
      ring
    · simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]
      omega

private lemma double_sum_eq_fejer_sum_gen (f : ℤ → ℝ) (hf : ∀ v, f (-v) = f v) (V : ℕ) :
    ∑ n ∈ Finset.range V, ∑ m ∈ Finset.range V, f ((n : ℤ) - (m : ℤ)) =
      ∑ v ∈ Finset.Icc (-(V : ℤ) + 1) ((V : ℤ) - 1), ((V : ℝ) - (|v| : ℝ)) * f v := by
  induction V with
  | zero => simp
  | succ V ih =>
    rw [Finset.sum_range_succ]
    have hinner : ∑ n ∈ Finset.range V, ∑ m ∈ Finset.range (V + 1), f ((n : ℤ) - (m : ℤ)) =
        (∑ n ∈ Finset.range V, ∑ m ∈ Finset.range V, f ((n : ℤ) - (m : ℤ))) +
          ∑ n ∈ Finset.range V, f ((n : ℤ) - (V : ℤ)) := by
      simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    rw [hinner, Finset.sum_range_succ, ih]
    have hsymm : ∑ n ∈ Finset.range V, f ((n : ℤ) - (V : ℤ)) =
        ∑ m ∈ Finset.range V, f ((V : ℤ) - (m : ℤ)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← hf ((n : ℤ) - (V : ℤ))]
      congr 1
      omega
    have hdiag : f ((V : ℤ) - (V : ℤ)) = f 0 := by simp
    rw [hsymm, hdiag]
    have hIcc_eq : Finset.Icc (-((V + 1 : ℕ) : ℤ) + 1) (((V + 1 : ℕ) : ℤ) - 1) =
        Finset.Icc (-(V : ℤ)) (V : ℤ) := by
      ext x
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc_eq]
    have hsplit : ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), (((V + 1 : ℕ) : ℝ) - (|v| : ℝ)) * f v =
        (∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), ((V : ℝ) - (|v| : ℝ)) * f v) +
          ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), f v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      push_cast
      ring
    rw [hsplit, sum_Icc_neg_pos f hf V]
    have htrim : ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), ((V : ℝ) - (|v| : ℝ)) * f v =
        ∑ v ∈ Finset.Icc (-(V : ℤ) + 1) ((V : ℤ) - 1), ((V : ℝ) - (|v| : ℝ)) * f v := by
      by_cases hV : V = 0
      · subst hV; simp
      · have hIcc2 : Finset.Icc (-(V : ℤ)) (V : ℤ) =
            insert (-(V : ℤ)) (insert (V : ℤ) (Finset.Icc (-(V : ℤ) + 1) ((V : ℤ) - 1))) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc2, Finset.sum_insert, Finset.sum_insert]
        · have hz1 : ((V : ℝ) - (|(V : ℤ)| : ℝ)) = 0 := by simp
          have hz2 : ((V : ℝ) - |((-(V : ℤ) : ℤ) : ℝ)|) = 0 := by simp
          rw [hz1, hz2, zero_mul, zero_mul, zero_add, zero_add]
        · simp only [Finset.mem_Icc]; omega
        · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [htrim]
    ring

private lemma double_sum_eq_fejer_sum (t : ℝ) (V : ℕ) :
    ∑ n ∈ Finset.range V, ∑ m ∈ Finset.range V, Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t) =
      ∑ v ∈ Finset.Icc (-(V : ℤ) + 1) ((V : ℤ) - 1),
        ((V : ℝ) - (|v| : ℝ)) * Real.cos (2 * Real.pi * (v : ℝ) * t) := by
  have hgen := double_sum_eq_fejer_sum_gen (fun v => Real.cos (2 * Real.pi * (v : ℝ) * t)) (fun v => by
    push_cast
    have : 2 * Real.pi * -(v : ℝ) * t = -(2 * Real.pi * (v : ℝ) * t) := by ring
    rw [this, Real.cos_neg]) V
  simpa only [Int.cast_sub, Int.cast_natCast] using hgen

/-- Fejér kernel equals `(1 / V^2) * ‖∑_{n < V} exp(2π i n t)‖^2`. -/
theorem fejerKernel_eq_norm_sq {V : ℕ} (hV : 1 ≤ V) (t : ℝ) :
    fejerKernel V t =
      (1 / (V : ℝ) ^ 2) *
        ‖∑ n ∈ Finset.range V, Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * t)‖ ^ 2 := by
  have hVpos : (0 : ℝ) < V := by exact_mod_cast hV
  let z : ℕ → ℂ := fun n => Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * t)
  have hnormSq : ‖∑ n ∈ Finset.range V, z n‖ ^ 2 =
      ((∑ n ∈ Finset.range V, z n) * starRingEnd ℂ (∑ m ∈ Finset.range V, z m)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), Complex.mul_conj]
  rw [hnormSq, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  have hre : ∀ n m : ℕ, (z n * starRingEnd ℂ (z m)).re =
      Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t) := by
    intro n m
    dsimp only [z]
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (m : ℝ) * t) =
        -(2 * Real.pi * Complex.I * (m : ℝ) * t) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, ← Complex.exp_add]
    have hexp : 2 * Real.pi * Complex.I * (n : ℝ) * t + -(2 * Real.pi * Complex.I * (m : ℝ) * t) =
        ↑(2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  simp_rw [hre, double_sum_eq_fejer_sum]
  dsimp [fejerKernel]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp

/-- Nonnegativity of the Fejér kernel for all `V ≥ 1` and `t : ℝ`. -/
theorem fejerKernel_nonneg {V : ℕ} (hV : 1 ≤ V) (t : ℝ) : 0 ≤ fejerKernel V t := by
  rw [fejerKernel_eq_norm_sq hV t]
  positivity

private lemma norm_exp_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (↑(2 * θ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin θ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hcos : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    have := Real.cos_two_mul' θ
    linarith [Real.sin_sq_add_cos_sq θ]
  have hsin : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  rw [hcos, hsin]
  have hid : (1 - 2 * Real.sin θ ^ 2 - 1) * (1 - 2 * Real.sin θ ^ 2 - 1) +
      (2 * Real.sin θ * Real.cos θ - 0) * (2 * Real.sin θ * Real.cos θ - 0) =
      4 * Real.sin θ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [hid, Real.sin_sq_add_cos_sq θ, mul_one]

private lemma sin_ge_secant_on_pi_div_four {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 4) :
    (2 * Real.sqrt 2 / Real.pi) * u ≤ Real.sin u := by
  have hconc : ConcaveOn ℝ (Set.Icc 0 Real.pi) Real.sin :=
    StrictConcaveOn.concaveOn strictConcaveOn_sin_Icc
  have hpi4_mem : Real.pi / 4 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  let a : ℝ := u / (Real.pi / 4)
  have ha0 : 0 ≤ a := div_nonneg hu0 (by positivity)
  have ha1 : a ≤ 1 := div_le_one_of_le₀ hu1 (by positivity)
  have hcomb : (1 - a) • (0 : ℝ) + a • (Real.pi / 4) = u := by
    dsimp [a]
    field_simp
    ring
  have hineq := hconc.2 h0_mem hpi4_mem (sub_nonneg.mpr ha1) ha0 (by ring)
  rw [hcomb, smul_eq_mul, smul_eq_mul, Real.sin_zero, Real.sin_pi_div_four, mul_zero, zero_add] at hineq
  have heq : a * (Real.sqrt 2 / 2) = (2 * Real.sqrt 2 / Real.pi) * u := by
    dsimp [a]
    field_simp
    ring
  linarith

/-- Combined Fejér identity, nonnegativity, and `8 / π^2` (and `1 / 2`) lower bound for `|t| ≤ 1 / (4V)`. -/
theorem fejer_sum_identity_and_nonneg {V : ℕ} (hV : 1 ≤ V) (t : ℝ) :
    (fejerKernel V t =
      (1 / (V : ℝ) ^ 2) *
        ‖∑ n ∈ Finset.range V, Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * t)‖ ^ 2) ∧
    (0 ≤ fejerKernel V t) ∧
    (|t| ≤ 1 / (4 * (V : ℝ)) → 8 / Real.pi ^ 2 ≤ fejerKernel V t ∧ 1 / 2 ≤ fejerKernel V t) := by
  refine ⟨fejerKernel_eq_norm_sq hV t, fejerKernel_nonneg hV t, ?_⟩
  intro ht
  have hVpos : (0 : ℝ) < V := by exact_mod_cast hV
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have h8pi : 1 / 2 ≤ 8 / Real.pi ^ 2 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hpi_pos)]
    nlinarith
  suffices hmain : 8 / Real.pi ^ 2 ≤ fejerKernel V t from ⟨hmain, h8pi.trans hmain⟩
  rw [fejerKernel_eq_norm_sq hV t]
  by_cases ht0 : t = 0
  · subst ht0
    have hsum0 : ∑ n ∈ Finset.range V, Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * (0 : ℝ)) =
        (V : ℂ) := by simp
    rw [hsum0, Complex.norm_natCast]
    have h1 : (1 / (V : ℝ) ^ 2) * (V : ℝ) ^ 2 = 1 := by field_simp
    rw [h1, div_le_one (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.pi_gt_three]
  · have ht_abs_pos : 0 < |t| := abs_pos.mpr ht0
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)
    have hsum_w : ∑ n ∈ Finset.range V, Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * t) =
        ∑ n ∈ Finset.range V, w ^ n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [w]
      rw [← Complex.exp_natCast_mul]
      congr 1
      ring
    have hsin_t_pos : 0 < |Real.sin (Real.pi * t)| := by
      have h1 : 0 < Real.pi * |t| := mul_pos Real.pi_pos ht_abs_pos
      have h2 : Real.pi * |t| ≤ Real.pi / 4 := by
        have : |t| ≤ 1 / 4 := by
          calc |t| ≤ 1 / (4 * (V : ℝ)) := ht
            _ ≤ 1 / 4 := by
              apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
              linarith
        nlinarith [Real.pi_pos]
      have h3 : Real.pi * |t| < Real.pi := by linarith [Real.pi_pos]
      have hsin : 0 < Real.sin (Real.pi * |t|) := Real.sin_pos_of_pos_of_lt_pi h1 h3
      rw [← abs_eq_self.mpr hsin.le] at hsin
      rcases le_or_gt 0 t with ht_nonneg | ht_neg
      · rwa [abs_of_nonneg ht_nonneg] at hsin
      · rw [abs_of_neg ht_neg, mul_neg, Real.sin_neg, abs_neg] at hsin
        exact hsin
    have hw_sub_norm : ‖w - 1‖ ^ 2 = 4 * Real.sin (Real.pi * t) ^ 2 := by
      dsimp [w]
      have hexp : 2 * Real.pi * Complex.I * t = ↑(2 * (Real.pi * t)) * Complex.I := by
        push_cast; ring
      rw [hexp, norm_exp_sub_one_sq]
    have hw_ne_one : w ≠ 1 := by
      intro hw1
      rw [hw1, sub_self, norm_zero, sq, mul_zero] at hw_sub_norm
      have : Real.sin (Real.pi * t) = 0 := by nlinarith
      simp [this] at hsin_t_pos
    rw [hsum_w, geom_sum_eq hw_ne_one, norm_div, div_pow, hw_sub_norm]
    have hwV_sub_norm : ‖w ^ V - 1‖ ^ 2 = 4 * Real.sin (Real.pi * (V : ℝ) * t) ^ 2 := by
      dsimp [w]
      rw [← Complex.exp_natCast_mul]
      have hexp : ↑V * (2 * Real.pi * Complex.I * t) =
          ↑(2 * (Real.pi * (V : ℝ) * t)) * Complex.I := by
        push_cast; ring
      rw [hexp, norm_exp_sub_one_sq]
    rw [hwV_sub_norm]
    have hden_pos : 0 < (V : ℝ) ^ 2 * (4 * Real.sin (Real.pi * t) ^ 2) := by
      have : 0 < Real.sin (Real.pi * t) ^ 2 := sq_pos_iff.mpr (abs_pos.mp hsin_t_pos)
      positivity
    have hden_le : Real.sin (Real.pi * t) ^ 2 ≤ (Real.pi * |t|) ^ 2 := by
      have habs : |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
      have habs2 : |Real.sin (Real.pi * t)| ≤ Real.pi * |t| := by
        rwa [abs_mul, abs_of_pos Real.pi_pos] at habs
      nlinarith [sq_abs (Real.sin (Real.pi * t)), abs_nonneg (Real.sin (Real.pi * t))]
    let u : ℝ := Real.pi * (V : ℝ) * |t|
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ Real.pi / 4 := by
      have hVt : (V : ℝ) * |t| ≤ 1 / 4 := by
        rw [← le_div_iff₀' hVpos]
        have : 1 / 4 / (V : ℝ) = 1 / (4 * (V : ℝ)) := by ring
        linarith
      dsimp [u]
      nlinarith [Real.pi_pos]
    have hsin_u : (2 * Real.sqrt 2 / Real.pi) * u ≤ Real.sin u :=
      sin_ge_secant_on_pi_div_four hu0 hu1
    have hsin_Vt_sq : (8 / Real.pi ^ 2) * u ^ 2 ≤ Real.sin (Real.pi * (V : ℝ) * t) ^ 2 := by
      have hsin_abs : Real.sin u = |Real.sin (Real.pi * (V : ℝ) * t)| := by
        dsimp [u]
        dsimp [u] at hsin_u
        rcases le_or_gt 0 t with ht_nonneg | ht_neg
        · rw [abs_of_nonneg ht_nonneg] at hsin_u ⊢
          have hsin_nn : 0 ≤ Real.sin (Real.pi * (V : ℝ) * t) := by
            linarith [show 0 ≤ (2 * Real.sqrt 2 / Real.pi) * (Real.pi * (V : ℝ) * t) by positivity]
          rw [abs_of_nonneg hsin_nn]
        · rw [abs_of_neg ht_neg] at hsin_u ⊢
          have heq : Real.pi * (V : ℝ) * -t = -(Real.pi * (V : ℝ) * t) := by ring
          rw [heq, Real.sin_neg] at hsin_u ⊢
          have hnt : 0 ≤ -t := by linarith
          have hsin_nn : 0 ≤ -Real.sin (Real.pi * (V : ℝ) * t) := by
            linarith [show 0 ≤ (2 * Real.sqrt 2 / Real.pi) * (Real.pi * (V : ℝ) * -t) by positivity]
          rw [← abs_neg, abs_of_nonneg hsin_nn]
      have hnonneg : 0 ≤ (2 * Real.sqrt 2 / Real.pi) * u := by positivity
      have hsq : ((2 * Real.sqrt 2 / Real.pi) * u) ^ 2 ≤ Real.sin (Real.pi * (V : ℝ) * t) ^ 2 := by
        rw [← sq_abs (Real.sin (Real.pi * (V : ℝ) * t)), ← hsin_abs]
        exact pow_le_pow_left₀ hnonneg hsin_u 2
      have hsq_eq : ((2 * Real.sqrt 2 / Real.pi) * u) ^ 2 = (8 / Real.pi ^ 2) * u ^ 2 := by
        have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [Real.pi_ne_zero]
        nlinarith [h2]
      linarith
    have hnum_ge : (8 / Real.pi ^ 2) * ((V : ℝ) ^ 2 * (4 * (Real.pi * |t|) ^ 2)) ≤
        4 * Real.sin (Real.pi * (V : ℝ) * t) ^ 2 := by
      have hu_eq : 4 * ((8 / Real.pi ^ 2) * u ^ 2) =
          (8 / Real.pi ^ 2) * ((V : ℝ) ^ 2 * (4 * (Real.pi * |t|) ^ 2)) := by
        dsimp [u]
        ring
      linarith
    have hden_le' : (V : ℝ) ^ 2 * (4 * Real.sin (Real.pi * t) ^ 2) ≤
        (V : ℝ) ^ 2 * (4 * (Real.pi * |t|) ^ 2) := by
      nlinarith [sq_nonneg (V : ℝ)]
    have hpos_rhs : 0 < (V : ℝ) ^ 2 * (4 * (Real.pi * |t|) ^ 2) := by positivity
    calc 8 / Real.pi ^ 2
        = ((8 / Real.pi ^ 2) * ((V : ℝ) ^ 2 * (4 * (Real.pi * |t|) ^ 2))) /
            ((V : ℝ) ^ 2 * (4 * (Real.pi * |t|) ^ 2)) := by field_simp
      _ ≤ (4 * Real.sin (Real.pi * (V : ℝ) * t) ^ 2) /
            ((V : ℝ) ^ 2 * (4 * (Real.pi * |t|) ^ 2)) :=
          div_le_div_of_nonneg_right hnum_ge hpos_rhs.le
      _ ≤ (4 * Real.sin (Real.pi * (V : ℝ) * t) ^ 2) /
            ((V : ℝ) ^ 2 * (4 * Real.sin (Real.pi * t) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le'
      _ = (1 / (V : ℝ) ^ 2) * (4 * Real.sin (Real.pi * (V : ℝ) * t) ^ 2 /
            (4 * Real.sin (Real.pi * t) ^ 2)) := by ring

/-! ## 3. Dyadic Tail Geometric Bound -/

/-- Dyadic tail bound: `∑ s ∈ Finset.Ico S0 K, (1/2)^s ≤ 2 * (1/2)^S0`. -/
theorem dyadic_tail_geometric_bound (S0 K : ℕ) :
    ∑ s ∈ Finset.Ico S0 K, (1 / 2 : ℝ) ^ s ≤ 2 * (1 / 2 : ℝ) ^ S0 := by
  by_cases h : S0 ≤ K
  · rw [Finset.sum_Ico_eq_sum_range]
    have hpow : ∀ x : ℕ, (1 / 2 : ℝ) ^ (S0 + x) = (1 / 2 : ℝ) ^ S0 * (1 / 2 : ℝ) ^ x := by
      intro x; rw [pow_add]
    simp_rw [hpow, ← Finset.mul_sum]
    have hsum : ∑ x ∈ Finset.range (K - S0), (1 / 2 : ℝ) ^ x ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have heq : ((1 / 2 : ℝ) ^ (K - S0) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (K - S0)) := by
        ring
      rw [heq]
      have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (K - S0) := by positivity
      linarith
    calc (1 / 2 : ℝ) ^ S0 * ∑ x ∈ Finset.range (K - S0), (1 / 2 : ℝ) ^ x
        ≤ (1 / 2 : ℝ) ^ S0 * 2 := mul_le_mul_of_nonneg_left hsum (pow_nonneg (by norm_num) S0)
      _ = 2 * (1 / 2 : ℝ) ^ S0 := by ring
  · have hIco : Finset.Ico S0 K = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_ge h)
    rw [hIco, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)

/-! ## 4. Weakened C1-L1 Reduction and Contradiction -/

/-- Shell-wise `C1-L1` bound implies the aggregate bound `(2 / (2 - α)) * C * α^(-k)`. -/
theorem c1_l1_sum_bound {α C : ℝ} {k : ℤ} {S0 : ℕ} {T : ℕ → ℝ}
    (h1 : 1 < α) (h4 : α ^ 4 = α + 1) (hC : 0 ≤ C)
    (hT : ∀ s, s < S0 → |T s| ≤ C * α ^ (-((k : ℤ) - (s : ℤ)))) :
    ∑ s ∈ Finset.range S0, (1 / 2 : ℝ) ^ s * |T s| ≤ (2 / (2 - α)) * C * α ^ (-(k : ℤ)) := by
  have hαpos : 0 < α := by linarith
  have hαne : α ≠ 0 := hαpos.ne'
  have hterm : ∀ s ∈ Finset.range S0,
      (1 / 2 : ℝ) ^ s * |T s| ≤ C * α ^ (-(k : ℤ)) * (α / 2) ^ s := by
    intro s hs
    have hs_lt : s < S0 := Finset.mem_range.mp hs
    have hTs := hT s hs_lt
    have hzpow : α ^ (-((k : ℤ) - (s : ℤ))) = α ^ (-(k : ℤ)) * α ^ s := by
      have : -((k : ℤ) - (s : ℤ)) = -(k : ℤ) + (s : ℤ) := by ring
      rw [this, zpow_add₀ hαne, zpow_natCast]
    calc (1 / 2 : ℝ) ^ s * |T s|
        ≤ (1 / 2 : ℝ) ^ s * (C * α ^ (-((k : ℤ) - (s : ℤ)))) :=
          mul_le_mul_of_nonneg_left hTs (by positivity)
      _ = (1 / 2 : ℝ) ^ s * (C * (α ^ (-(k : ℤ)) * α ^ s)) := by rw [hzpow]
      _ = C * α ^ (-(k : ℤ)) * (α / 2) ^ s := by
          simp only [div_pow, one_div, inv_pow]
          ring
  calc ∑ s ∈ Finset.range S0, (1 / 2 : ℝ) ^ s * |T s|
      ≤ ∑ s ∈ Finset.range S0, C * α ^ (-(k : ℤ)) * (α / 2) ^ s :=
        Finset.sum_le_sum hterm
    _ = C * α ^ (-(k : ℤ)) * ∑ s ∈ Finset.range S0, (α / 2) ^ s := by
        rw [← Finset.mul_sum]
    _ ≤ C * α ^ (-(k : ℤ)) * (2 / (2 - α)) :=
        mul_le_mul_of_nonneg_left (geom_sum_alpha_half_bound h1 h4 S0).1 (by positivity)
    _ = (2 / (2 - α)) * C * α ^ (-(k : ℤ)) := by ring

/-- Weakened `C1-L1` reduction: combines the shell-wise upper bound with the Fejér-window
lower bound `c_lhs * N * α^(-k) ≤ eps_terms + ∑ (1/2)^s |T s|` to derive `False`
whenever `N` exceeds the explicit constant threshold `(E + (2 / (2 - α)) * C) / c_lhs`. -/
theorem c1_l1_weakened_reduction {α C E c_lhs eps_terms : ℝ} {k : ℤ} {S0 N : ℕ} {T : ℕ → ℝ}
    (h1 : 1 < α) (h4 : α ^ 4 = α + 1) (hC : 0 ≤ C) (hc_lhs : 0 < c_lhs)
    (heps : eps_terms ≤ E * α ^ (-(k : ℤ)))
    (hT : ∀ s, s < S0 → |T s| ≤ C * α ^ (-((k : ℤ) - (s : ℤ))))
    (hlower : c_lhs * (N : ℝ) * α ^ (-(k : ℤ)) ≤
      eps_terms + ∑ s ∈ Finset.range S0, (1 / 2 : ℝ) ^ s * |T s|)
    (hN : (E + (2 / (2 - α)) * C) / c_lhs < (N : ℝ)) : False := by
  have hαpos : 0 < α := by linarith
  have hpow_pos : 0 < α ^ (-(k : ℤ)) := zpow_pos hαpos (-(k : ℤ))
  have hsum := c1_l1_sum_bound h1 h4 hC hT
  have hcomb : c_lhs * (N : ℝ) * α ^ (-(k : ℤ)) ≤ (E + (2 / (2 - α)) * C) * α ^ (-(k : ℤ)) := by
    linarith
  have hcancel : c_lhs * (N : ℝ) ≤ E + (2 / (2 - α)) * C :=
    le_of_mul_le_mul_right hcomb hpow_pos
  have hN_gt : E + (2 / (2 - α)) * C < c_lhs * (N : ℝ) := by
    rw [div_lt_iff₀ hc_lhs] at hN
    linarith
  linarith

end Law58FejerBridge
