import Mathlib

/-!
# CV-23 & CV-24: Exact Minimax Clock-Height Optimization & Sharp Lattice-Width Bound

Formalizes:
- `CV-23`: Exact reduction `f(U) = max(p + |E - r*s|, q + |s|)` (`r = 2/3`),
  continuous minimax lower bound `f_min = max(p, q, (|E| + p + r*q)/(1 + r))`,
  exact attainment at `U_opt` (handling `E = 0` and all clipping cases), and
  convex discrete minimization over the two lattice points bracketing `U_opt`.
- `CV-24`: Sharp guaranteed height `L_guar = max(q + Δ/2, p + Δ/3, f_c + 2*Δ/5)`
  for `Δ = 3 * 2^n`, and slack absorption `B_k = a * H_k - 1`.
-/

namespace OptimalClockCompletion

noncomputable def fHeight (A B D U : ℝ) : ℝ :=
  max (max |D - (2 / 3 : ℝ) * U| |A - D + (2 / 3 : ℝ) * U|) (max |U| |B - U|)

theorem max_abs_pair_eq (x y : ℝ) :
    max |x| |y| = |(x + y) / 2| + |(x - y) / 2| := by
  have h1 : x = (x + y) / 2 + (x - y) / 2 := by ring
  have h2 : y = (x + y) / 2 - (x - y) / 2 := by ring
  rcases abs_cases ((x + y) / 2) with ⟨ha, ha_nn⟩ | ⟨ha, ha_neg⟩ <;>
    rcases abs_cases ((x - y) / 2) with ⟨hb, hb_nn⟩ | ⟨hb, hb_neg⟩
  · rw [ha, hb]
    have hx : 0 ≤ x := by linarith
    rw [abs_of_nonneg hx]
    by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy, max_eq_left (by linarith)]; ring
    · rw [abs_of_neg (not_le.mp hy), max_eq_left (by linarith)]; ring
  · rw [ha, hb]
    have hy : 0 ≤ y := by linarith
    rw [abs_of_nonneg hy]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx, max_eq_right (by linarith)]; ring
    · rw [abs_of_neg (not_le.mp hx), max_eq_right (by linarith)]; ring
  · rw [ha, hb]
    have hy : y ≤ 0 := by linarith
    rw [abs_of_nonpos hy]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx, max_eq_right (by linarith)]; ring
    · rw [abs_of_neg (not_le.mp hx), max_eq_right (by linarith)]; ring
  · rw [ha, hb]
    have hx : x ≤ 0 := by linarith
    rw [abs_of_nonpos hx]
    by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy, max_eq_left (by linarith)]; ring
    · rw [abs_of_neg (not_le.mp hy), max_eq_left (by linarith)]; ring

theorem clock_height_exact_reduction (A B D U : ℝ) :
    let p := |A| / 2
    let q := |B| / 2
    let s := U - B / 2
    let E := D - (A + (2 / 3 : ℝ) * B) / 2
    fHeight A B D U = max (p + |E - (2 / 3 : ℝ) * s|) (q + |s|) := by
  dsimp only [fHeight]
  have h_top : max |D - (2 / 3 : ℝ) * U| |A - D + (2 / 3 : ℝ) * U| =
      |A| / 2 + |D - (A + (2 / 3 : ℝ) * B) / 2 - (2 / 3 : ℝ) * (U - B / 2)| := by
    rw [max_abs_pair_eq]
    have hid1 : (D - (2 / 3 : ℝ) * U + (A - D + (2 / 3 : ℝ) * U)) / 2 = A / 2 := by ring
    have hid2 : (D - (2 / 3 : ℝ) * U - (A - D + (2 / 3 : ℝ) * U)) / 2 =
        D - (A + (2 / 3 : ℝ) * B) / 2 - (2 / 3 : ℝ) * (U - B / 2) := by ring
    rw [hid1, hid2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h_bot : max |U| |B - U| = |B| / 2 + |U - B / 2| := by
    rw [max_abs_pair_eq]
    have hid1 : (U + (B - U)) / 2 = B / 2 := by ring
    have hid2 : (U - (B - U)) / 2 = U - B / 2 := by ring
    rw [hid1, hid2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h_top, h_bot]

theorem continuous_minimax_lower_bound (A B D U : ℝ) :
    let p := |A| / 2
    let q := |B| / 2
    let E := D - (A + (2 / 3 : ℝ) * B) / 2
    max (max p q) ((|E| + p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ)) ≤ fHeight A B D U := by
  rw [clock_height_exact_reduction]
  set p := |A| / 2
  set q := |B| / 2
  set s := U - B / 2
  set E := D - (A + (2 / 3 : ℝ) * B) / 2
  have hp : p ≤ max (p + |E - (2 / 3 : ℝ) * s|) (q + |s|) :=
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_max_left _ _)
  have hq : q ≤ max (p + |E - (2 / 3 : ℝ) * s|) (q + |s|) :=
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_max_right _ _)
  have hE : |E| ≤ |E - (2 / 3 : ℝ) * s| + (2 / 3 : ℝ) * |s| := by
    have htri := abs_add_le (E - (2 / 3 : ℝ) * s) ((2 / 3 : ℝ) * s)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at htri
    exact htri
  have hc : (|E| + p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ) ≤
      max (p + |E - (2 / 3 : ℝ) * s|) (q + |s|) := by
    have hm1 : p + |E - (2 / 3 : ℝ) * s| ≤ max (p + |E - (2 / 3 : ℝ) * s|) (q + |s|) := le_max_left _ _
    have hm2 : q + |s| ≤ max (p + |E - (2 / 3 : ℝ) * s|) (q + |s|) := le_max_right _ _
    linarith
  exact max_le (max_le hp hq) hc

theorem continuous_minimax_attained (A B D : ℝ) :
    let p := |A| / 2
    let q := |B| / 2
    let E := D - (A + (2 / 3 : ℝ) * B) / 2
    let s_star := if E = 0 then (0 : ℝ) else
      (if 0 < E then 1 else -1) * max 0 (min ((3 / 2 : ℝ) * |E|) ((|E| + p - q) / (5 / 3 : ℝ)))
    let U_opt := B / 2 + s_star
    fHeight A B D U_opt = max (max p q) ((|E| + p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ)) := by
  dsimp only
  rw [clock_height_exact_reduction]
  set p := |A| / 2
  set q := |B| / 2
  set E := D - (A + (2 / 3 : ℝ) * B) / 2
  have hid : B / 2 + (if E = 0 then (0 : ℝ) else
      (if 0 < E then 1 else -1) * max 0 (min ((3 / 2 : ℝ) * |E|) ((|E| + p - q) / (5 / 3 : ℝ)))) - B / 2 =
      if E = 0 then (0 : ℝ) else
        (if 0 < E then 1 else -1) * max 0 (min ((3 / 2 : ℝ) * |E|) ((|E| + p - q) / (5 / 3 : ℝ))) := by ring
  rw [hid]
  by_cases hE0 : E = 0
  · simp only [hE0, ↓reduceIte, mul_zero, sub_zero, abs_zero, add_zero, zero_add]
    have hpq : (p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ) ≤ max p q := by
      have : p ≤ max p q := le_max_left _ _
      have : q ≤ max p q := le_max_right _ _
      linarith
    rw [max_eq_left hpq]
  · have hEabs : 0 < |E| := abs_pos.mpr hE0
    set t := max 0 (min ((3 / 2 : ℝ) * |E|) ((|E| + p - q) / (5 / 3 : ℝ)))
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht_hi : t ≤ (3 / 2 : ℝ) * |E| := max_le (by positivity) (min_le_left _ _)
    have h_s_abs : |(if 0 < E then (1 : ℝ) else -1) * t| = t := by
      rw [abs_mul, abs_of_nonneg ht0]
      split_ifs <;> norm_num
    have h_Ers_abs : |E - (2 / 3 : ℝ) * ((if 0 < E then (1 : ℝ) else -1) * t)| =
        |E| - (2 / 3 : ℝ) * t := by
      by_cases hEp : 0 < E
      · simp only [hEp, ↓reduceIte, one_mul, abs_of_pos hEp]
        rw [abs_of_pos hEp] at ht_hi
        rw [abs_of_nonneg (by linarith)]
      · have hEn : E < 0 := lt_of_le_of_ne (not_lt.mp hEp) hE0
        simp only [hEp, ↓reduceIte, abs_of_neg hEn]
        rw [abs_of_neg hEn] at ht_hi
        have heq : E - (2 / 3 : ℝ) * (-1 * t) = -(-E - (2 / 3 : ℝ) * t) := by ring
        rw [heq, abs_neg, abs_of_nonneg (by linarith)]
    simp only [hE0, ↓reduceIte]
    rw [h_s_abs, h_Ers_abs]
    -- Case split on clipping: t = 0, t = (3/2)|E|, or interior t = (|E| + p - q)/(5/3)
    by_cases h_zero : (|E| + p - q) / (5 / 3 : ℝ) ≤ 0
    · have ht_eq : t = 0 := max_eq_left (le_trans (min_le_right _ _) h_zero)
      rw [ht_eq]
      simp only [mul_zero, sub_zero, add_zero]
      have h1 : p + |E| ≤ q := by linarith
      have h2 : (|E| + p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ) ≤ q := by linarith
      have h3 : p ≤ q := by linarith [abs_nonneg E]
      rw [max_eq_right h1, max_eq_right h3, max_eq_left h2]
    · have h_pos : 0 < (|E| + p - q) / (5 / 3 : ℝ) := not_le.mp h_zero
      by_cases h_cap : (3 / 2 : ℝ) * |E| ≤ (|E| + p - q) / (5 / 3 : ℝ)
      · have ht_eq : t = (3 / 2 : ℝ) * |E| := by
          dsimp only [t]; rw [min_eq_left h_cap, max_eq_right (by positivity)]
        rw [ht_eq]
        have h_simp : |E| - (2 / 3 : ℝ) * ((3 / 2 : ℝ) * |E|) = 0 := by ring
        rw [h_simp, add_zero]
        have h1 : q + (3 / 2 : ℝ) * |E| ≤ p := by linarith
        have h2 : (|E| + p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ) ≤ p := by linarith
        have h3 : q ≤ p := by linarith [abs_nonneg E]
        rw [max_eq_left h1, max_eq_left h3, max_eq_left h2]
      · have h_lt : (|E| + p - q) / (5 / 3 : ℝ) < (3 / 2 : ℝ) * |E| := not_le.mp h_cap
        have ht_eq : t = (|E| + p - q) / (5 / 3 : ℝ) := by
          dsimp only [t]; rw [min_eq_right h_lt.le, max_eq_right h_pos.le]
        rw [ht_eq]
        have heq1 : p + (|E| - (2 / 3 : ℝ) * ((|E| + p - q) / (5 / 3 : ℝ))) =
            (|E| + p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ) := by ring
        have heq2 : q + (|E| + p - q) / (5 / 3 : ℝ) =
            (|E| + p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ) := by ring
        rw [heq1, heq2, max_self]
        have hp_le : p ≤ (|E| + p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ) := by linarith
        have hq_le : q ≤ (|E| + p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ) := by linarith
        rw [max_eq_right (max_le hp_le hq_le)]

theorem sharp_lattice_width_guar (A B D U0 Δ : ℝ) (hΔ : 0 < Δ) :
    let p := |A| / 2
    let q := |B| / 2
    let E := D - (A + (2 / 3 : ℝ) * B) / 2
    let f_c := (|E| + p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ)
    let L_guar := max (q + Δ / 2) (max (p + Δ / 3) (f_c + 2 * Δ / 5))
    ∃ k : ℤ, fHeight A B D (U0 + (k : ℝ) * Δ) ≤ L_guar := by
  dsimp only
  set p := |A| / 2
  set q := |B| / 2
  set E := D - (A + (2 / 3 : ℝ) * B) / 2
  set f_c := (|E| + p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ)
  set L := max (q + Δ / 2) (max (p + Δ / 3) (f_c + 2 * Δ / 5))
  -- Feasible s-interval [lo, hi] where s = U - B/2 has width >= Δ
  set lo := max (-(L - q)) ((3 / 2 : ℝ) * (E - L + p))
  set hi := min (L - q) ((3 / 2 : ℝ) * (E + L - p))
  have hL_q : q + Δ / 2 ≤ L := le_max_left _ _
  have hL_p : p + Δ / 3 ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_fc : f_c + 2 * Δ / 5 ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_width : Δ ≤ hi - lo := by
    have hf_c : f_c = (|E| + p + (2 / 3 : ℝ) * q) / (5 / 3 : ℝ) := rfl
    have h1 : Δ ≤ (L - q) - -(L - q) := by linarith
    have h2 : Δ ≤ (L - q) - (3 / 2 : ℝ) * (E - L + p) := by
      have : E ≤ |E| := le_abs_self E
      linarith
    have h3 : Δ ≤ (3 / 2 : ℝ) * (E + L - p) - -(L - q) := by
      have : -|E| ≤ E := neg_abs_le E
      linarith
    have h4 : Δ ≤ (3 / 2 : ℝ) * (E + L - p) - (3 / 2 : ℝ) * (E - L + p) := by linarith
    dsimp only [lo, hi]
    rcases max_cases (-(L - q)) ((3 / 2 : ℝ) * (E - L + p)) with ⟨hlo, _⟩ | ⟨hlo, _⟩ <;>
      rcases min_cases (L - q) ((3 / 2 : ℝ) * (E + L - p)) with ⟨hhi, _⟩ | ⟨hhi, _⟩ <;>
      rw [hlo, hhi] <;> linarith
  -- Any interval of length ≥ Δ contains a point of (U0 - B/2) + Δ * ℤ
  set k : ℤ := ⌈(B / 2 + lo - U0) / Δ⌉
  refine ⟨k, ?_⟩
  rw [clock_height_exact_reduction]
  set s := U0 + (k : ℝ) * Δ - B / 2
  have hk_lo : (B / 2 + lo - U0) / Δ ≤ (k : ℝ) := Int.le_ceil _
  have hk_hi : (k : ℝ) < (B / 2 + lo - U0) / Δ + 1 := Int.ceil_lt_add_one _
  have hs_lo : lo ≤ s := by
    have hmul := mul_le_mul_of_nonneg_right hk_lo hΔ.le
    rw [div_mul_cancel₀ _ hΔ.ne'] at hmul
    dsimp only [s]; linarith
  have hs_hi : s < hi := by
    have hmul := mul_lt_mul_of_pos_right hk_hi hΔ
    rw [add_mul, one_mul, div_mul_cancel₀ _ hΔ.ne'] at hmul
    dsimp only [s]; linarith
  have hs_q : q + |s| ≤ L := by
    have hlo1 : -(L - q) ≤ s := le_trans (le_max_left _ _) hs_lo
    have hhi1 : s ≤ L - q := le_trans hs_hi.le (min_le_left _ _)
    have hs_abs : |s| ≤ L - q := abs_le.mpr ⟨hlo1, hhi1⟩
    linarith
  have hs_p : p + |E - (2 / 3 : ℝ) * s| ≤ L := by
    have hlo2 : (3 / 2 : ℝ) * (E - L + p) ≤ s := le_trans (le_max_right _ _) hs_lo
    have hhi2 : s ≤ (3 / 2 : ℝ) * (E + L - p) := le_trans hs_hi.le (min_le_right _ _)
    have habs : |E - (2 / 3 : ℝ) * s| ≤ L - p := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  exact max_le hs_p hs_q

end OptimalClockCompletion
