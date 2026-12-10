import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Duration-Rigidity Theorem & Complete Periodicity Reduction

Standalone zero-`sorry` Lean 4 formalization of:
1. `rho_inequality_exact`: `1 - (2/3)^12 > (2/3)^7 / (1 - (2/3)^7)`.
2. `first_return_contracting_step`: backward contracting form of the first-return map
   `Y_j - f3 W = ρ^L * (Y_{j+1} + C/16 - f4 W) - d * ρ^(3*r)`.
3. `duration_rigidity_theorem`: for `W ≠ 0`, two bounded return trajectories with
   identical initial return state `Y 0 = Yt 0` and identical duration sequence
   `L_j = 3*r_j + 4*s_j` must have identical `(r_j, s_j)` and `Y_j` for all `j`.
4. `duration_periodicity_implies_run_periodicity`: eventual periodicity of `L_j` on any
   finite return-state set `S` implies eventual periodicity of `(r_j, s_j)` and `Y_j`.
-/

namespace DurationRigidity

noncomputable def rho : ℝ := 2 / 3

noncomputable def f3 (W : ℝ) : ℝ := 9 * W / 19
noncomputable def f4 (W : ℝ) : ℝ := 27 * W / 65
noncomputable def dCoef (W : ℝ) : ℝ := 72 * W / 1235

/-- 1. Exact contraction gap inequality: `1 - ρ^12 > ρ^7 / (1 - ρ^7)` for `ρ = 2/3`. -/
theorem rho_inequality_exact :
    rho ^ 7 / (1 - rho ^ 7) < 1 - rho ^ 12 := by
  dsimp [rho]
  norm_num

/-- 2. Backward contracting identity for a single first-return step. -/
theorem first_return_contracting_step (W C Yj Yj1 : ℝ) (r s : ℕ)
    (hstep : Yj1 + C / 16 - f4 W =
      (81 / 16 : ℝ) ^ s * ((27 / 8 : ℝ) ^ r * (Yj - f3 W) + dCoef W)) :
    Yj - f3 W =
      rho ^ (3 * r + 4 * s) * (Yj1 + C / 16 - f4 W) - dCoef W * rho ^ (3 * r) := by
  have h1 : (27 / 8 : ℝ) * rho ^ 3 = 1 := by dsimp [rho]; norm_num
  have h2 : (81 / 16 : ℝ) * rho ^ 4 = 1 := by dsimp [rho]; norm_num
  have hpow3 : (27 / 8 : ℝ) ^ r * rho ^ (3 * r) = 1 := by
    rw [pow_mul, ← mul_pow, h1, one_pow]
  have hpow4 : (81 / 16 : ℝ) ^ s * rho ^ (4 * s) = 1 := by
    rw [pow_mul, ← mul_pow, h2, one_pow]
  have hmul : rho ^ (3 * r + 4 * s) * (Yj1 + C / 16 - f4 W) =
      (Yj - f3 W) + dCoef W * rho ^ (3 * r) := by
    rw [hstep, pow_add]
    calc (rho ^ (3 * r) * rho ^ (4 * s)) *
          ((81 / 16 : ℝ) ^ s * ((27 / 8 : ℝ) ^ r * (Yj - f3 W) + dCoef W))
        = rho ^ (3 * r) * (((81 / 16 : ℝ) ^ s * rho ^ (4 * s)) *
            ((27 / 8 : ℝ) ^ r * (Yj - f3 W) + dCoef W)) := by ring
      _ = rho ^ (3 * r) * (1 * ((27 / 8 : ℝ) ^ r * (Yj - f3 W) + dCoef W)) := by rw [hpow4]
      _ = ((27 / 8 : ℝ) ^ r * rho ^ (3 * r)) * (Yj - f3 W) + dCoef W * rho ^ (3 * r) := by ring
      _ = 1 * (Yj - f3 W) + dCoef W * rho ^ (3 * r) := by rw [hpow3]
      _ = (Yj - f3 W) + dCoef W * rho ^ (3 * r) := by ring
  linarith

private lemma rho_pos : (0 : ℝ) < rho := by dsimp [rho]; norm_num
private lemma rho_lt_one : rho < 1 := by dsimp [rho]; norm_num

private lemma rho_pow_antitone {a b : ℕ} (h : a ≤ b) : rho ^ b ≤ rho ^ a :=
  pow_le_pow_of_le_one rho_pos.le rho_lt_one.le h

private lemma finite_horizon_delta_bound
    {d M : ℝ} (_hM : 0 ≤ M)
    (Δ : ℕ → ℝ) (L : ℕ → ℕ) (r rt : ℕ → ℕ)
    (hL_ge : ∀ j, 7 ≤ L j)
    (hr_ge : ∀ j, 1 ≤ r j ∧ 1 ≤ rt j)
    (hΔ_bound : ∀ j, |Δ j| ≤ 2 * M)
    (hΔ_step : ∀ j, Δ j = rho ^ (L j) * Δ (j + 1) - d * (rho ^ (3 * r j) - rho ^ (3 * rt j)))
    (k m : ℕ) :
    |Δ k| ≤ rho ^ (7 * m) * (2 * M) +
      |d| * rho ^ 3 * ∑ i ∈ Finset.range m, rho ^ (7 * i) := by
  induction m generalizing k with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, add_zero]
    exact hΔ_bound k
  | succ m ih =>
    have hstep := hΔ_step k
    have hL7 : rho ^ (L k) ≤ rho ^ 7 := rho_pow_antitone (hL_ge k)
    have hdiff_le : |rho ^ (3 * r k) - rho ^ (3 * rt k)| ≤ rho ^ 3 := by
      have h1 : 0 ≤ rho ^ (3 * r k) := pow_nonneg rho_pos.le _
      have h2 : 0 ≤ rho ^ (3 * rt k) := pow_nonneg rho_pos.le _
      have h3 : rho ^ (3 * r k) ≤ rho ^ 3 := rho_pow_antitone (by have := (hr_ge k).1; omega)
      have h4 : rho ^ (3 * rt k) ≤ rho ^ 3 := rho_pow_antitone (by have := (hr_ge k).2; omega)
      rw [abs_le]
      constructor <;> linarith
    have ihk := ih (k + 1)
    have h1 : |Δ k| ≤ rho ^ (L k) * |Δ (k + 1)| + |d| * |rho ^ (3 * r k) - rho ^ (3 * rt k)| := by
      rw [hstep]
      calc |rho ^ (L k) * Δ (k + 1) - d * (rho ^ (3 * r k) - rho ^ (3 * rt k))|
          ≤ |rho ^ (L k) * Δ (k + 1)| + |d * (rho ^ (3 * r k) - rho ^ (3 * rt k))| :=
            abs_sub _ _
        _ = rho ^ (L k) * |Δ (k + 1)| + |d| * |rho ^ (3 * r k) - rho ^ (3 * rt k)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg rho_pos.le _)]
    have h2 : rho ^ (L k) * |Δ (k + 1)| ≤ rho ^ 7 * |Δ (k + 1)| :=
      mul_le_mul_of_nonneg_right hL7 (abs_nonneg _)
    have h3 : |d| * |rho ^ (3 * r k) - rho ^ (3 * rt k)| ≤ |d| * rho ^ 3 :=
      mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
    have hsum_step : ∑ i ∈ Finset.range (m + 1), rho ^ (7 * i) =
        1 + rho ^ 7 * ∑ i ∈ Finset.range m, rho ^ (7 * i) := by
      rw [Finset.sum_range_succ']
      simp only [mul_zero, pow_zero]
      rw [add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show 7 * (i + 1) = 7 + 7 * i by omega, pow_add]
    calc |Δ k|
        ≤ rho ^ 7 * |Δ (k + 1)| + |d| * rho ^ 3 := by linarith
      _ ≤ rho ^ 7 * (rho ^ (7 * m) * (2 * M) +
            |d| * rho ^ 3 * ∑ i ∈ Finset.range m, rho ^ (7 * i)) + |d| * rho ^ 3 := by
            have := mul_le_mul_of_nonneg_left ihk (pow_nonneg rho_pos.le 7)
            linarith
      _ = rho ^ (7 * (m + 1)) * (2 * M) +
            |d| * rho ^ 3 * (1 + rho ^ 7 * ∑ i ∈ Finset.range m, rho ^ (7 * i)) := by
            rw [show 7 * (m + 1) = 7 + 7 * m by omega, pow_add]
            ring
      _ = rho ^ (7 * (m + 1)) * (2 * M) +
            |d| * rho ^ 3 * ∑ i ∈ Finset.range (m + 1), rho ^ (7 * i) := by
            rw [hsum_step]

private lemma geom_sum_rho7_le (m : ℕ) :
    ∑ i ∈ Finset.range m, rho ^ (7 * i) ≤ 1 / (1 - rho ^ 7) := by
  have hne : rho ^ 7 ≠ 1 := by dsimp [rho]; norm_num
  have hden : 0 < 1 - rho ^ 7 := by dsimp [rho]; norm_num
  have hsum : ∑ i ∈ Finset.range m, rho ^ (7 * i) = (1 - (rho ^ 7) ^ m) / (1 - rho ^ 7) := by
    have heq : ∀ i, rho ^ (7 * i) = (rho ^ 7) ^ i := fun i => pow_mul rho 7 i
    simp_rw [heq]
    rw [geom_sum_eq hne]
    have h1 : (rho ^ 7) ^ m - 1 = -(1 - (rho ^ 7) ^ m) := by ring
    have h2 : rho ^ 7 - 1 = -(1 - rho ^ 7) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hsum]
  have hpow : 0 ≤ (rho ^ 7) ^ m := pow_nonneg (pow_nonneg rho_pos.le 7) m
  exact div_le_div_of_nonneg_right (by linarith) hden.le

private lemma abs_rho_pow_sub_ge {r1 r2 : ℕ} (hne : r1 ≠ r2)
    (hdvd : ∃ s1 s2 : ℕ, 3 * r1 + 4 * s1 = 3 * r2 + 4 * s2) :
    rho ^ (3 * min r1 r2) * (1 - rho ^ 12) ≤ |rho ^ (3 * r1) - rho ^ (3 * r2)| := by
  rcases hdvd with ⟨s1, s2, hs⟩
  have h4 : 4 ≤ r1 - r2 ∨ 4 ≤ r2 - r1 := by omega
  rcases h4 with h12 | h21
  · have hmin : min r1 r2 = r2 := by omega
    rw [hmin]
    have hle : r2 + 4 ≤ r1 := by omega
    have hpow : rho ^ (3 * r1) ≤ rho ^ (3 * (r2 + 4)) := rho_pow_antitone (by omega)
    have hge0 : 0 ≤ rho ^ (3 * r2) - rho ^ (3 * r1) := by
      linarith [rho_pow_antitone (by omega : 3 * r2 ≤ 3 * r1)]
    rw [abs_sub_comm, abs_of_nonneg hge0]
    calc rho ^ (3 * r2) * (1 - rho ^ 12)
        = rho ^ (3 * r2) - rho ^ (3 * (r2 + 4)) := by
            rw [show 3 * (r2 + 4) = 3 * r2 + 12 by omega, pow_add]; ring
      _ ≤ rho ^ (3 * r2) - rho ^ (3 * r1) := by linarith
  · have hmin : min r1 r2 = r1 := by omega
    rw [hmin]
    have hle : r1 + 4 ≤ r2 := by omega
    have hpow : rho ^ (3 * r2) ≤ rho ^ (3 * (r1 + 4)) := rho_pow_antitone (by omega)
    have hle0 : rho ^ (3 * r1) - rho ^ (3 * r2) ≥ 0 := by
      linarith [rho_pow_antitone (by omega : 3 * r1 ≤ 3 * r2)]
    rw [abs_of_nonneg hle0]
    calc rho ^ (3 * r1) * (1 - rho ^ 12)
        = rho ^ (3 * r1) - rho ^ (3 * (r1 + 4)) := by
            rw [show 3 * (r1 + 4) = 3 * r1 + 12 by omega, pow_add]; ring
      _ ≤ rho ^ (3 * r1) - rho ^ (3 * r2) := by linarith

/-- 3. Duration-Rigidity Theorem:
For `W ≠ 0`, two bounded return trajectories with `Y 0 = Yt 0` and identical
duration sequence `L_j = 3 * r_j + 4 * s_j` must have identical `(r_j, s_j)` and `Y_j`
for all `j : ℕ`. -/
theorem duration_rigidity_theorem {W C M : ℝ} (hW : W ≠ 0) (hM : 0 ≤ M)
    (Y Yt : ℕ → ℝ) (r s rt st : ℕ → ℕ)
    (hbound : ∀ j, |Y j| ≤ M ∧ |Yt j| ≤ M)
    (hrs : ∀ j, 1 ≤ r j ∧ 1 ≤ s j ∧ 1 ≤ rt j ∧ 1 ≤ st j)
    (hL : ∀ j, 3 * r j + 4 * s j = 3 * rt j + 4 * st j)
    (hY_step : ∀ j, Y j - f3 W =
      rho ^ (3 * r j + 4 * s j) * (Y (j + 1) + C / 16 - f4 W) - dCoef W * rho ^ (3 * r j))
    (hYt_step : ∀ j, Yt j - f3 W =
      rho ^ (3 * rt j + 4 * st j) * (Yt (j + 1) + C / 16 - f4 W) - dCoef W * rho ^ (3 * rt j))
    (hinit : Y 0 = Yt 0) :
    ∀ j, r j = rt j ∧ s j = st j ∧ Y j = Yt j := by
  let Δ : ℕ → ℝ := fun j => Y j - Yt j
  let L : ℕ → ℕ := fun j => 3 * r j + 4 * s j
  have hΔ_step : ∀ j, Δ j = rho ^ (L j) * Δ (j + 1) -
      dCoef W * (rho ^ (3 * r j) - rho ^ (3 * rt j)) := by
    intro j
    have h1 := hY_step j
    have h2 := hYt_step j
    rw [← hL j] at h2
    dsimp [Δ, L]
    linarith
  have hΔ_bound : ∀ j, |Δ j| ≤ 2 * M := fun j => by
    have hb := hbound j
    calc |Y j - Yt j| ≤ |Y j| + |Yt j| := abs_sub _ _
      _ ≤ M + M := add_le_add hb.1 hb.2
      _ = 2 * M := by ring
  have hr_all : ∀ j, r j = rt j := by
    by_contra hex
    push Not at hex
    classical
    let k := Nat.find hex
    have hk_ne : r k ≠ rt k := Nat.find_spec hex
    have hk_min : ∀ j < k, r j = rt j := fun j hj => by
      by_contra hne
      exact Nat.find_min hex hj hne
    have hΔ_k : Δ k = 0 := by
      have h0 : Δ 0 = 0 := by dsimp [Δ]; linarith
      suffices h : ∀ j ≤ k, Δ j = 0 from h k le_rfl
      intro j hj
      induction j with
      | zero => exact h0
      | succ j ih =>
        have hstep := hΔ_step j
        rw [hk_min j (by omega), sub_self, mul_zero, sub_zero, ih (by omega)] at hstep
        have hpow : rho ^ (L j) ≠ 0 := (pow_pos rho_pos _).ne'
        exact (mul_eq_zero.mp hstep.symm).resolve_left hpow
    have hk_eq : dCoef W * (rho ^ (3 * r k) - rho ^ (3 * rt k)) = rho ^ (L k) * Δ (k + 1) := by
      have h := hΔ_step k
      rw [hΔ_k] at h
      linarith
    have hL_ge : ∀ j, 7 ≤ L j := fun j => by
      have := hrs j
      dsimp [L]
      omega
    have hhr_ge : ∀ j, 1 ≤ r j ∧ 1 ≤ rt j := fun j => ⟨(hrs j).1, (hrs j).2.2.1⟩
    have hfb : ∀ m, |Δ (k + 1)| ≤ rho ^ (7 * m) * (2 * M) +
        |dCoef W| * rho ^ 3 * (1 / (1 - rho ^ 7)) := fun m => by
      have h1 := finite_horizon_delta_bound hM Δ L r rt hL_ge hhr_ge hΔ_bound hΔ_step (k + 1) m
      have h2 := geom_sum_rho7_le m
      have h3 : |dCoef W| * rho ^ 3 * ∑ i ∈ Finset.range m, rho ^ (7 * i) ≤
          |dCoef W| * rho ^ 3 * (1 / (1 - rho ^ 7)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) (pow_nonneg rho_pos.le 3))
      linarith
    have hd_pos : 0 < |dCoef W| := by
      dsimp [dCoef]
      exact abs_pos.mpr (fun h => hW (by linarith))
    have hdiff_ge := abs_rho_pow_sub_ge hk_ne ⟨s k, st k, hL k⟩
    set rmin := min (r k) (rt k)
    have hLk_ge : 3 * rmin + 4 ≤ L k := by
      have := hrs k
      dsimp [L, rmin]
      omega
    have hrho_Lk : rho ^ (L k) ≤ rho ^ (3 * rmin + 4) := rho_pow_antitone hLk_ge
    have hgap_pos : 0 < |dCoef W| * rho ^ (3 * rmin) *
        ((1 - rho ^ 12) - rho ^ 7 / (1 - rho ^ 7)) := by
      have hineq := rho_inequality_exact
      have hpow_pos : 0 < rho ^ (3 * rmin) := pow_pos rho_pos _
      exact mul_pos (mul_pos hd_pos hpow_pos) (by linarith)
    have hbound_m : ∀ m, |dCoef W| * rho ^ (3 * rmin) *
        ((1 - rho ^ 12) - rho ^ 7 / (1 - rho ^ 7)) ≤ rho ^ (7 * m) * (2 * M) := fun m => by
      have hLHS : |dCoef W| * rho ^ (3 * rmin) * (1 - rho ^ 12) ≤ rho ^ (L k) * |Δ (k + 1)| := by
        calc |dCoef W| * rho ^ (3 * rmin) * (1 - rho ^ 12)
            ≤ |dCoef W| * |rho ^ (3 * r k) - rho ^ (3 * rt k)| := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdiff_ge (abs_nonneg _)
          _ = |dCoef W * (rho ^ (3 * r k) - rho ^ (3 * rt k))| := (abs_mul _ _).symm
          _ = |rho ^ (L k) * Δ (k + 1)| := by rw [hk_eq]
          _ = rho ^ (L k) * |Δ (k + 1)| := by
              rw [abs_mul, abs_of_nonneg (pow_nonneg rho_pos.le _)]
      have hRHS1 : rho ^ (L k) * (rho ^ (7 * m) * (2 * M)) ≤ rho ^ (7 * m) * (2 * M) := by
        have hL1 : rho ^ (L k) ≤ 1 := pow_le_one₀ rho_pos.le rho_lt_one.le
        exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg rho_pos.le _) (by positivity)) hL1
      have hRHS2 : rho ^ (L k) * (|dCoef W| * rho ^ 3 * (1 / (1 - rho ^ 7))) ≤
          |dCoef W| * rho ^ (3 * rmin) * (rho ^ 7 / (1 - rho ^ 7)) := by
        calc rho ^ (L k) * (|dCoef W| * rho ^ 3 * (1 / (1 - rho ^ 7)))
            ≤ rho ^ (3 * rmin + 4) * (|dCoef W| * rho ^ 3 * (1 / (1 - rho ^ 7))) :=
              mul_le_mul_of_nonneg_right hrho_Lk (by dsimp [rho]; positivity)
          _ = |dCoef W| * rho ^ (3 * rmin) * (rho ^ 7 / (1 - rho ^ 7)) := by
              rw [show 3 * rmin + 4 = 3 * rmin + 4 by rfl, pow_add]
              ring
      have hmul := mul_le_mul_of_nonneg_left (hfb m) (pow_nonneg rho_pos.le (L k))
      rw [mul_add] at hmul
      linarith
    -- Choose m so large that rho^(7*m) * (2*M) < gap
    by_cases hM0 : M = 0
    · have := hbound_m 0
      rw [hM0] at this
      linarith
    · have hM_pos : 0 < 2 * M := by positivity
      set gap := |dCoef W| * rho ^ (3 * rmin) * ((1 - rho ^ 12) - rho ^ 7 / (1 - rho ^ 7))
      have hrho7_pos : 0 ≤ rho ^ 7 := pow_nonneg rho_pos.le 7
      have hrho7_lt : rho ^ 7 < 1 := by dsimp [rho]; norm_num
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hgap_pos hM_pos) hrho7_lt
      have hm' : rho ^ (7 * m) * (2 * M) < gap := by
        rw [pow_mul]
        exact (lt_div_iff₀ hM_pos).mp hm
      linarith [hbound_m m]
  have hs_all : ∀ j, s j = st j := fun j => by
    have := hL j
    rw [hr_all j] at this
    omega
  have hY_all : ∀ j, Y j = Yt j := fun j => by
    suffices h : Δ j = 0 by dsimp [Δ] at h; linarith
    induction j with
    | zero => dsimp [Δ]; linarith
    | succ j ih =>
      have hstep := hΔ_step j
      rw [hr_all j, sub_self, mul_zero, sub_zero, ih] at hstep
      have hpow : rho ^ (L j) ≠ 0 := (pow_pos rho_pos _).ne'
      exact (mul_eq_zero.mp hstep.symm).resolve_left hpow
  exact fun j => ⟨hr_all j, hs_all j, hY_all j⟩

/-- 4. Complete Periodicity Reduction:
If `(Y, r, s)` takes return states in a finite set `S` with `W ≠ 0`, and the duration
sequence `L j = 3 * r j + 4 * s j` is eventually periodic, then `(r, s)` and `Y` are
eventually periodic. -/
theorem duration_periodicity_implies_run_periodicity {W C : ℝ} (hW : W ≠ 0)
    (S : Finset ℝ) (Y : ℕ → ℝ) (r s : ℕ → ℕ)
    (hmem : ∀ j, Y j ∈ S)
    (hrs : ∀ j, 1 ≤ r j ∧ 1 ≤ s j)
    (hY_step : ∀ j, Y j - f3 W =
      rho ^ (3 * r j + 4 * s j) * (Y (j + 1) + C / 16 - f4 W) - dCoef W * rho ^ (3 * r j))
    (hL_per : ∃ J0 P : ℕ, 0 < P ∧ ∀ j, J0 ≤ j →
      3 * r (j + P) + 4 * s (j + P) = 3 * r j + 4 * s j) :
    ∃ J1 Q : ℕ, 0 < Q ∧ ∀ j, J1 ≤ j →
      r (j + Q) = r j ∧ s (j + Q) = s j ∧ Y (j + Q) = Y j := by
  obtain ⟨J0, P, hP, hper⟩ := hL_per
  have hS_ne : S.Nonempty := ⟨Y 0, hmem 0⟩
  let M : ℝ := (S.image (fun x => |x|)).max' (hS_ne.image _)
  have hM_nonneg : 0 ≤ M := by
    have h0 : |Y 0| ∈ S.image (fun x => |x|) := Finset.mem_image_of_mem _ (hmem 0)
    exact le_trans (abs_nonneg _) (Finset.le_max' _ _ h0)
  have hbound : ∀ j, |Y j| ≤ M := fun j =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (hmem j))
  -- Pigeonhole on j ↦ Y (J0 + j * P) in S
  let g : Fin (S.card + 1) → S := fun k => ⟨Y (J0 + k.1 * P), hmem _⟩
  obtain ⟨k1, k2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hval : ∃ a b : ℕ, a < b ∧ Y (J0 + a * P) = Y (J0 + b * P) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨k1.1, k2.1, hlt, congrArg Subtype.val heq⟩
    · exact ⟨k2.1, k1.1, hlt, (congrArg Subtype.val heq).symm⟩
  obtain ⟨a, b, hab, hY_ab⟩ := hval
  let J1 := J0 + a * P
  let Q := (b - a) * P
  have hQ : 0 < Q := Nat.mul_pos (by omega) hP
  have hinit : Y J1 = Y (J1 + Q) := by
    have : J1 + Q = J0 + b * P := by
      dsimp [J1, Q]
      have : a * P + (b - a) * P = b * P := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hab.le]
      omega
    rw [this]
    exact hY_ab
  have hL_shift : ∀ j, 3 * r (J1 + j) + 4 * s (J1 + j) =
      3 * r (J1 + Q + j) + 4 * s (J1 + Q + j) := by
    intro j
    have hmul_per : ∀ m t, J0 ≤ t →
        3 * r (t + m * P) + 4 * s (t + m * P) = 3 * r t + 4 * s t := by
      intro m
      induction m with
      | zero => intro t _; simp
      | succ m ih =>
        intro t ht
        have h1 : t + (m + 1) * P = (t + m * P) + P := by
          rw [Nat.succ_mul]; omega
        rw [h1, hper (t + m * P) (by omega)]
        exact ih t ht
    have hshift_eq : J1 + Q + j = (J1 + j) + (b - a) * P := by
      dsimp [J1, Q]; omega
    rw [hshift_eq]
    exact (hmul_per (b - a) (J1 + j) (by dsimp [J1]; omega)).symm
  have hrig := duration_rigidity_theorem hW hM_nonneg
    (fun j => Y (J1 + j)) (fun j => Y (J1 + Q + j))
    (fun j => r (J1 + j)) (fun j => s (J1 + j))
    (fun j => r (J1 + Q + j)) (fun j => s (J1 + Q + j))
    (fun j => ⟨hbound (J1 + j), hbound (J1 + Q + j)⟩)
    (fun j => ⟨(hrs (J1 + j)).1, (hrs (J1 + j)).2, (hrs (J1 + Q + j)).1, (hrs (J1 + Q + j)).2⟩)
    hL_shift
    (fun j => by
      have h := hY_step (J1 + j)
      have h1 : J1 + j + 1 = J1 + (j + 1) := by omega
      rwa [h1] at h)
    (fun j => by
      have h := hY_step (J1 + Q + j)
      have h1 : J1 + Q + j + 1 = J1 + Q + (j + 1) := by omega
      rwa [h1] at h)
    hinit
  refine ⟨J1, Q, hQ, fun j hj => ?_⟩
  have h := hrig (j - J1)
  have h1 : J1 + (j - J1) = j := by omega
  have h2 : J1 + Q + (j - J1) = j + Q := by omega
  rw [h1, h2] at h
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

end DurationRigidity
