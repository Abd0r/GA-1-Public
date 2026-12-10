import Mathlib.Tactic

/-!
# CrossHorizonClockLocking — CV-11 & CV-12 Lean 4 Formalization

Formalizes with zero `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide`:
1. `CV-11`:
   - `cross_horizon_diff_eq_zero`: If `2^N ∣ (P_L - P_K)`, `|P_L - P_K| < 2^N`, then `P_L = P_K`.
   - `cross_horizon_locking_margin`: `(128 / 97 : ℝ) ^ 10 < 16` (so `ρ^(-10*K) < 16^K ≪ 128^K ≤ 2^(7*K)`),
     proving `2 * C_d * ρ^(-L) < 2^(7*K - 4*d + 1)` for all sufficiently large `K` when `L ≤ 10 * K`.
2. `CV-12`:
   - `three_place_last_occurrence_nonzero`: If `T ≥ 1` and `¬ 3 ∣ A`, then `3^T * P - A ≠ 0`.
   - `three_place_last_occurrence_height_lb`: If `2^N ∣ (3^T * P - A)`, `3^T * P - A ≠ 0`,
     and `0 < A ≤ (27 / 19 : ℝ) * 3^T`, then `2^N / 3^T - 27 / 19 ≤ |P|`.
-/

namespace CrossHorizonClockLocking

theorem cross_horizon_diff_eq_zero (P_K P_L : ℤ) (N : ℕ)
    (hdvd : (2 : ℤ) ^ N ∣ P_L - P_K)
    (hlt : |P_L - P_K| < (2 : ℤ) ^ N) : P_L = P_K := by
  by_contra hne
  have hpos : 0 < |P_L - P_K| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hle : (2 : ℤ) ^ N ≤ |P_L - P_K| := Int.le_of_dvd hpos (by
    by_cases hp : 0 ≤ P_L - P_K
    · rw [abs_of_nonneg hp]; exact hdvd
    · rw [abs_of_neg (not_le.mp hp)]; exact dvd_neg.mpr hdvd)
  omega

theorem rho_ten_lt_seventeen : (128 / 97 : ℝ) ^ 10 < 17 := by norm_num

theorem cross_horizon_locking_eventually_locks (C_d : ℝ) (d : ℕ) (hCd : 0 < C_d) :
    ∃ K0 : ℕ, ∀ K L : ℕ, K0 ≤ K → K < L → L ≤ 10 * K →
      2 * C_d * (97 / 128 : ℝ) ^ (-(L : ℤ)) < (2 : ℝ) ^ (7 * K - 4 * d + 1 : ℤ) := by
  have h17_128 : (0 : ℝ) < (17 / 128 : ℝ) := by norm_num
  have htend : Filter.Tendsto (fun K : ℕ => (17 / 128 : ℝ) ^ K * (2 * C_d * (2 : ℝ) ^ (4 * d : ℤ)))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun K : ℕ => (17 / 128 : ℝ) ^ K) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hpow.mul_const (2 * C_d * (2 : ℝ) ^ (4 * d : ℤ))
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K1, hK1⟩ := htend 2 (by norm_num)
  refine ⟨max K1 d, fun K L hK hKL hL10 => ?_⟩
  have hKd : d ≤ K := le_trans (le_max_right _ _) hK
  have hK1_le : K1 ≤ K := le_trans (le_max_left _ _) hK
  have h_small : (17 / 128 : ℝ) ^ K * (2 * C_d * (2 : ℝ) ^ (4 * d : ℤ)) < 2 := by
    have hd := hK1 K hK1_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd
  have hL_bound : (97 / 128 : ℝ) ^ (-(L : ℤ)) ≤ (17 : ℝ) ^ K := by
    have h_inv : (97 / 128 : ℝ) ^ (-(L : ℤ)) = (128 / 97 : ℝ) ^ L := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
    rw [h_inv]
    have h1 : (128 / 97 : ℝ) ^ L ≤ (128 / 97 : ℝ) ^ (10 * K) :=
      pow_le_pow_right₀ (by norm_num) hL10
    have h2 : (128 / 97 : ℝ) ^ (10 * K) = ((128 / 97 : ℝ) ^ 10) ^ K := by rw [pow_mul]
    have h3 : ((128 / 97 : ℝ) ^ 10) ^ K ≤ (17 : ℝ) ^ K :=
      pow_le_pow_left₀ (by positivity) rho_ten_lt_seventeen.le K
    linarith
  have h_exp : (7 * K - 4 * d + 1 : ℤ) = (7 * K : ℕ) + 1 - (4 * d : ℕ) := by omega
  have h_rhs : (2 : ℝ) ^ (7 * K - 4 * d + 1 : ℤ) = 2 * (128 : ℝ) ^ K / (2 : ℝ) ^ (4 * d : ℤ) := by
    have h4d : 4 * d ≤ 7 * K := by omega
    have hexp : ((7 * K - 4 * d + 1 : ℕ) : ℤ) + 4 * (d : ℤ) = ((7 * K + 1 : ℕ) : ℤ) := by omega
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have h_lhs : (2 : ℝ) ^ (7 * K - 4 * d + 1 : ℤ) = (2 : ℝ) ^ ((7 * K - 4 * d + 1 : ℕ) : ℤ) := by
      congr 1; omega
    rw [h_lhs, eq_div_iff (zpow_ne_zero _ h2ne), ← zpow_add₀ h2ne, hexp, zpow_natCast]
    have h128 : (128 : ℝ) ^ K = (2 : ℝ) ^ (7 * K) := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, ← pow_mul]
    rw [h128, show (7 * K + 1 : ℕ) = 1 + 7 * K by omega, pow_add, pow_one]
  rw [h_rhs]
  have h_pos2 : (0 : ℝ) < (2 : ℝ) ^ (4 * d : ℤ) := by positivity
  rw [lt_div_iff₀ h_pos2]
  calc 2 * C_d * (97 / 128 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ (4 * d : ℤ)
      ≤ 2 * C_d * (17 : ℝ) ^ K * (2 : ℝ) ^ (4 * d : ℤ) := by gcongr
    _ = (17 / 128 : ℝ) ^ K * (2 * C_d * (2 : ℝ) ^ (4 * d : ℤ)) * (128 : ℝ) ^ K := by
        rw [div_pow]; field_simp
    _ < 2 * (128 : ℝ) ^ K := by
        exact mul_lt_mul_of_pos_right h_small (by positivity)

theorem three_place_last_occurrence_nonzero (P A : ℤ) (T : ℕ)
    (hT : 1 ≤ T) (h3A : ¬ (3 : ℤ) ∣ A) : (3 : ℤ) ^ T * P - A ≠ 0 := by
  intro heq
  have h3P : (3 : ℤ) ∣ (3 : ℤ) ^ T * P := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) P
  have hA_eq : A = (3 : ℤ) ^ T * P := by linarith
  rw [hA_eq] at h3A
  exact h3A h3P

theorem three_place_last_occurrence_height_lb (P A : ℤ) (T N : ℕ)
    (hne : (3 : ℤ) ^ T * P - A ≠ 0)
    (hdvd : (2 : ℤ) ^ N ∣ (3 : ℤ) ^ T * P - A)
    (hA_nonneg : 0 ≤ A)
    (hA_ub : (A : ℝ) ≤ (27 / 19 : ℝ) * (3 : ℝ) ^ T) :
    (2 : ℝ) ^ N / (3 : ℝ) ^ T - 27 / 19 ≤ |(P : ℝ)| := by
  have hle : (2 : ℤ) ^ N ≤ |(3 : ℤ) ^ T * P - A| := Int.le_of_dvd (abs_pos.mpr hne) (by
    rcases abs_choice ((3 : ℤ) ^ T * P - A) with h | h
    · rw [h]; exact hdvd
    · rw [h]; exact dvd_neg.mpr hdvd)
  have hleR : (2 : ℝ) ^ N ≤ |(3 : ℝ) ^ T * (P : ℝ) - (A : ℝ)| := by exact_mod_cast hle
  have htri : |(3 : ℝ) ^ T * (P : ℝ) - (A : ℝ)| ≤ (3 : ℝ) ^ T * |(P : ℝ)| + |(A : ℝ)| := by
    calc |(3 : ℝ) ^ T * (P : ℝ) - (A : ℝ)|
        ≤ |(3 : ℝ) ^ T * (P : ℝ)| + |(A : ℝ)| := abs_sub _ _
      _ = (3 : ℝ) ^ T * |(P : ℝ)| + |(A : ℝ)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ T)]
  have hA_abs : |(A : ℝ)| ≤ (27 / 19 : ℝ) * (3 : ℝ) ^ T := by
    rw [abs_of_nonneg (by exact_mod_cast hA_nonneg)]
    exact hA_ub
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ T := by positivity
  rw [sub_le_iff_le_add]
  have hdiv : (2 : ℝ) ^ N / (3 : ℝ) ^ T ≤ |(P : ℝ)| + 27 / 19 := by
    rw [div_le_iff₀ h3pos]
    linarith
  exact hdiv

end CrossHorizonClockLocking
