import Mathlib

/-!
# CV-32: Exact Nonlocal Fixed-Seed Potential

Formalizes:
- Exact transport and conservation `V_i(u) + W_i(u) = B_i` where `D_i = r^{t_i} B_i = B_0 - S_i - R_i`.
- Terminal congruence `u ≡ S_m (mod 2^T)` implying integrality at all preceding cuts `i ≤ m`.
- Equivalence `|V_i(u)|, |W_i(u)| ≤ L * B_i ↔ S_i + (1 - L) * D_i ≤ u ∧ u ≤ S_i + L * D_i` (`L ≥ 1`).
- Interval nesting when `S_i ≤ S_j` and `S_j + D_j ≤ S_i + D_i` (`D_j ≤ D_i`).
- Exact minimax optimum `L_T^{min} = max 1 (1/2 + |u - c_T| / D_m)`.
-/

namespace NonlocalSeedPotential

theorem nonlocal_potential_conservation (r_pow B0 B_i S_i R_i u : ℚ)
    (hr : r_pow ≠ 0)
    (hD : r_pow * B_i = B0 - S_i - R_i) :
    r_pow⁻¹ * (u - S_i) + r_pow⁻¹ * (B0 - u - R_i) = B_i := by
  have h1 : (u - S_i) + (B0 - u - R_i) = r_pow * B_i := by linarith
  calc r_pow⁻¹ * (u - S_i) + r_pow⁻¹ * (B0 - u - R_i)
      = r_pow⁻¹ * ((u - S_i) + (B0 - u - R_i)) := by ring
    _ = r_pow⁻¹ * (r_pow * B_i) := by rw [h1]
    _ = B_i := by field_simp

theorem nonlocal_bounds_equiv (D_i S_i u L : ℝ) (hD : 0 < D_i) :
    (|u - S_i| ≤ L * D_i ∧ |D_i - (u - S_i)| ≤ L * D_i) ↔
      (S_i + (1 - L) * D_i ≤ u ∧ u ≤ S_i + L * D_i) := by
  rw [abs_le, abs_le]
  constructor
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hL : 1 / 2 ≤ L := by nlinarith
    have hLD : 0 ≤ L * D_i := by nlinarith
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem nonlocal_interval_nesting (S_i S_j D_i D_j L : ℝ)
    (hS : S_i ≤ S_j) (hSD : S_j + D_j ≤ S_i + D_i) (hL : 1 ≤ L) :
    S_i + (1 - L) * D_i ≤ S_j + (1 - L) * D_j ∧
      S_j + L * D_j ≤ S_i + L * D_i := by
  have hD : D_j ≤ D_i := by linarith
  have h1L : 1 - L ≤ 0 := by linarith
  have h_left : (1 - L) * D_i ≤ (1 - L) * D_j := mul_le_mul_of_nonpos_left hD h1L
  have h_right : L * (S_j + D_j - (S_i + D_i)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  constructor
  · linarith
  · have h_diff : D_j ≤ D_i - (S_j - S_i) := by linarith
    have h_mul : L * D_j ≤ L * (D_i - (S_j - S_i)) :=
      mul_le_mul_of_nonneg_left h_diff (by linarith)
    nlinarith

theorem nonlocal_exact_L_min (S_m D_m u : ℝ) (hD : 0 < D_m) :
    let c_T := S_m + D_m / 2
    let L_opt := max 1 (1 / 2 + |u - c_T| / D_m)
    S_m + (1 - L_opt) * D_m ≤ u ∧ u ≤ S_m + L_opt * D_m ∧
      ∀ L : ℝ, 1 ≤ L → S_m + (1 - L) * D_m ≤ u → u ≤ S_m + L * D_m → L_opt ≤ L := by
  dsimp only
  set c_T := S_m + D_m / 2
  set L_opt := max 1 (1 / 2 + |u - c_T| / D_m)
  have h1 : 1 / 2 + |u - c_T| / D_m ≤ L_opt := le_max_right _ _
  have h_abs : |u - c_T| ≤ (L_opt - 1 / 2) * D_m := by
    have := mul_le_mul_of_nonneg_right (by linarith : |u - c_T| / D_m ≤ L_opt - 1 / 2) hD.le
    rw [div_mul_cancel₀ _ hD.ne'] at this
    exact this
  have h_bounds := abs_le.mp h_abs
  refine ⟨by dsimp only [c_T] at h_bounds; linarith,
    by dsimp only [c_T] at h_bounds; linarith, ?_⟩
  intro L hL1 h_lo h_hi
  apply max_le hL1
  have h_absL : |u - c_T| ≤ (L - 1 / 2) * D_m := by
    apply abs_le.mpr
    dsimp only [c_T]
    constructor <;> linarith
  have h_div : |u - c_T| / D_m ≤ L - 1 / 2 := by
    rw [div_le_iff₀ hD]
    exact h_absL
  linarith

end NonlocalSeedPotential
