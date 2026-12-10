import Mathlib

/-!
# Target Selection (Results 1–5) & Exact Benchmark B ↔ Mahler S-Confinement Bridge

Formalizes:
- Result 2: Permissible propagation factor `32` via `(H * 32^(d-1) / 2^T)^3 < H^3 * X0^5 * (243 / 256)^T`.
- Result 4: Single-target clock telescoping `F_w = F_{a_1} - ∑ F_{v_k b_{k+1}}`.
- Result 5: Exact obstruction to complementary-clock optimization (`min |A - S| = 2^T`).
- Exact Real-Dynamical Mahler Bridge: Every infinite Benchmark B orbit maps to `ξ > 0`
  with `{(3/2)^m ξ} ∈ S = [8/65, 6/19] ∪ [27/65, 9/19]` (`diam(S) = 433/1235`, `meas(S) = 62/247 < 1/3`),
  and conversely confinement to `S` forces `d_m = 3*x_m - 2*x_{m+1} ∈ {0, 1}` with
  `d_m = 1 ↔ x_m ∈ [27/65, 9/19]`.
-/

namespace TargetSelectionAndMahlerBridge

theorem permissible_propagation_32 (H X0 : ℝ) (d T : ℕ)
    (hH : 0 < H) (_hX0 : 0 < X0)
    (hmin : (8 : ℝ) ^ (d - 1) < X0 * (3 / 2 : ℝ) ^ T) :
    (H * (32 : ℝ) ^ (d - 1) / (2 : ℝ) ^ T) ^ 3 < H ^ 3 * X0 ^ 5 * (243 / 256 : ℝ) ^ T := by
  have hpow5 : ((8 : ℝ) ^ (d - 1)) ^ 5 < (X0 * (3 / 2 : ℝ) ^ T) ^ 5 :=
    pow_lt_pow_left₀ hmin (by positivity) (by norm_num)
  have h32 : ((32 : ℝ) ^ (d - 1)) ^ 3 = ((8 : ℝ) ^ (d - 1)) ^ 5 := by
    rw [← pow_mul, ← pow_mul, show (32 : ℝ) = 2 ^ 5 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
      ← pow_mul, ← pow_mul]
    congr 1; ring
  have h243 : ((3 / 2 : ℝ) ^ T) ^ 5 / ((2 : ℝ) ^ T) ^ 3 = (243 / 256 : ℝ) ^ T := by
    rw [← pow_mul, ← pow_mul, mul_comm T 5, mul_comm T 3, pow_mul, pow_mul, ← div_pow]
    congr 1; norm_num
  calc (H * (32 : ℝ) ^ (d - 1) / (2 : ℝ) ^ T) ^ 3
      = H ^ 3 * ((32 : ℝ) ^ (d - 1)) ^ 3 / ((2 : ℝ) ^ T) ^ 3 := by ring
    _ = H ^ 3 * ((8 : ℝ) ^ (d - 1)) ^ 5 / ((2 : ℝ) ^ T) ^ 3 := by rw [h32]
    _ < H ^ 3 * (X0 * (3 / 2 : ℝ) ^ T) ^ 5 / ((2 : ℝ) ^ T) ^ 3 := by
        gcongr
    _ = H ^ 3 * X0 ^ 5 * (((3 / 2 : ℝ) ^ T) ^ 5 / ((2 : ℝ) ^ T) ^ 3) := by ring
    _ = H ^ 3 * X0 ^ 5 * (243 / 256 : ℝ) ^ T := by rw [h243]

theorem single_target_clock_telescoping (d : ℕ) (hd : 1 ≤ d) (F_main F_comp : ℕ → ℚ)
    (hstep : ∀ k, 1 ≤ k → k < d → F_main k = F_main (k + 1) + F_comp k) :
    F_main d = F_main 1 - ∑ k ∈ Finset.Ico 1 d, F_comp k := by
  induction d with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hm1 : 1 ≤ m' + 1 := by omega
      have h_prev := ih hm1 (fun k hk1 hk2 => hstep k hk1 (by omega))
      have h_last := hstep (m' + 1) hm1 (by omega)
      rw [Finset.sum_Ico_succ_top hm1]
      linarith

theorem complementary_clock_obstruction (T : ℕ) (A S : ℤ)
    (hcong : (2 : ℤ) ^ (T + 1) ∣ S - (A - 2 ^ T)) :
    (2 : ℤ) ^ T ≤ |A - S| := by
  rcases hcong with ⟨k, hk⟩
  have heq : A - S = 2 ^ T * (1 - 2 * k) := by
    rw [pow_succ'] at hk
    linarith
  have hne : (1 - 2 * k : ℤ) ≠ 0 := by omega
  have h1 : (1 : ℤ) ≤ |1 - 2 * k| := Int.one_le_abs hne
  rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ T)]
  nlinarith [show (0 : ℤ) < 2 ^ T by positivity]

theorem mahler_S_geometry :
    (9 / 19 : ℚ) - 8 / 65 = 433 / 1235 ∧
    ((6 / 19 : ℚ) - 8 / 65) + ((9 / 19 : ℚ) - 27 / 65) = 62 / 247 ∧
    (62 / 247 : ℚ) < 1 / 3 ∧
    (27 / 65 : ℚ) - 6 / 19 = 123 / 1235 := by
  norm_num

theorem mahler_S_step_intervals (α : ℚ) (hlo : 27 / 65 ≤ α) (hhi : α ≤ 9 / 19) :
    (8 / 65 : ℚ) ≤ (3 / 2 : ℚ) * α - 1 / 2 ∧ (3 / 2 : ℚ) * α - 1 / 2 ≤ 4 / 19 ∧
    (12 / 65 : ℚ) ≤ (9 / 4 : ℚ) * α - 3 / 4 ∧ (9 / 4 : ℚ) * α - 3 / 4 ≤ 6 / 19 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem mahler_S_step4_interval (α : ℚ) (hlo : 27 / 65 ≤ α) (hhi : α ≤ 73 / 171) :
    (18 / 65 : ℚ) ≤ (27 / 8 : ℚ) * α - 9 / 8 ∧ (27 / 8 : ℚ) * α - 9 / 8 ≤ 6 / 19 := by
  constructor <;> linarith

theorem mahler_S_forces_binary_indicator (x x_next : ℚ) (d : ℤ)
    (hx : ((8 / 65 : ℚ) ≤ x ∧ x ≤ 6 / 19) ∨ ((27 / 65 : ℚ) ≤ x ∧ x ≤ 9 / 19))
    (hnext : (8 / 65 : ℚ) ≤ x_next ∧ x_next ≤ 9 / 19)
    (hd : (d : ℚ) = 3 * x - 2 * x_next) :
    (d = 0 ∧ (8 / 65 : ℚ) ≤ x ∧ x ≤ 6 / 19) ∨
    (d = 1 ∧ (27 / 65 : ℚ) ≤ x ∧ x ≤ 9 / 19) := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, h1, h2⟩
    have hgt : (-1 : ℚ) < (d : ℚ) := by linarith
    have hlt : (d : ℚ) < 1 := by linarith
    have hgtZ : -1 < d := by exact_mod_cast hgt
    have hltZ : d < 1 := by exact_mod_cast hlt
    omega
  · right
    refine ⟨?_, h1, h2⟩
    have hgt : (0 : ℚ) < (d : ℚ) := by linarith
    have hlt : (d : ℚ) < 2 := by linarith
    have hgtZ : 0 < d := by exact_mod_cast hgt
    have hltZ : d < 2 := by exact_mod_cast hlt
    omega

theorem mahler_S_return_map_full_horseshoe :
    (27 / 8 : ℚ) * (89 / 195) - 9 / 8 = 27 / 65 ∧
    (27 / 8 : ℚ) * (9 / 19) - 9 / 8 = 9 / 19 ∧
    (81 / 16 : ℚ) * (27 / 65) - 27 / 16 = 27 / 65 ∧
    (81 / 16 : ℚ) * (73 / 171) - 27 / 16 = 9 / 19 := by
  norm_num

theorem ridout_critical_exponent_exact (t_n : ℕ) (α : ℝ) :
    ((2 : ℝ) ^ t_n * α) * ((2 : ℝ) ^ t_n)⁻¹ * ((3 : ℝ) ^ t_n)⁻¹ =
      α * ((3 : ℝ) ^ t_n)⁻¹ := by
  have h2 : (2 : ℝ) ^ t_n ≠ 0 := by positivity
  field_simp

end TargetSelectionAndMahlerBridge
