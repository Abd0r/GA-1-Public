import Mathlib.Tactic

/-!
# CollectiveSurvivorObstruction — CV-04 & CV-05 Lean 4 Formalization

Formalizes with zero `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide`:
1. `CV-04`:
   - `bilateral_distinct_factors`: `8^K ∣ (Gj - Gi)` and `0 < Gj - Gi < 8^K` is impossible.
   - `late_first_occurrence_clock_lb`: `2^(3*K) ∣ Pw` and `Pw ≠ 0` forces `8^K ≤ |Pw|`
     (so `1 ≤ (|Pw| + 1) / 8^K`).
2. `CV-05`:
   - `geom_sum_97_128_lt`: `∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k) < 128 / 31` (`1 ≤ K`).
   - `collective_error_liminf_lb`: Using explicit horizon-dependent `E K k`,
     `1 ≤ (97/128)^(K-1) * Z1 + ∑ k ∈ Finset.Ico 1 K, (97/128)^(K-1-k) * (E K k / 8^(k+1))`
     implies that for every `ε > 0`, eventually `31 / 128 - ε ≤ m K` where
     `∀ k ∈ Finset.Ico 1 K, E K k / 8^(k+1) ≤ m K`.
   - `complexity_height_sum_lb`: `∑ m ∈ Finset.range p, (8 : ℝ) ^ m = ((8 : ℝ) ^ p - 1) / 7`.
   - `complexity_height_upper_bound`: `(8 : ℝ) ^ (p - 1) ≤ C * c ^ K` (`1 ≤ p`, `0 < C`, `0 < c`)
     implies `(p : ℝ) ≤ 1 + Real.logb 8 C + (K : ℝ) * Real.logb 8 c`.
-/

namespace CollectiveSurvivorObstruction

theorem bilateral_distinct_factors (Gi Gj : ℤ) (K : ℕ)
    (hdiv : (8 : ℤ) ^ K ∣ Gj - Gi)
    (hpos : 0 < Gj - Gi)
    (hlt : Gj - Gi < (8 : ℤ) ^ K) : False := by
  have hle : (8 : ℤ) ^ K ≤ Gj - Gi := Int.le_of_dvd hpos hdiv
  omega

theorem late_first_occurrence_clock_lb (Pw : ℤ) (K : ℕ)
    (hdiv : (2 : ℤ) ^ (3 * K) ∣ Pw) (hne : Pw ≠ 0) :
    (8 : ℤ) ^ K ≤ |Pw| := by
  have h8 : (8 : ℤ) ^ K = (2 : ℤ) ^ (3 * K) := by
    rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num, ← pow_mul]
  rw [h8]
  exact Int.le_of_dvd (abs_pos.mpr hne) (by
    rcases abs_choice Pw with h | h
    · rw [h]; exact hdiv
    · rw [h]; exact dvd_neg.mpr hdiv)

theorem geom_sum_97_128_lt (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k) < 128 / 31 := by
  have h_reidx :
      ∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k) =
        ∑ m ∈ Finset.range (K - 1), (97 / 128 : ℝ) ^ m := by
    refine Finset.sum_bij (fun k _ => K - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hk2 := (Finset.mem_Ico.mp hk).2
      rw [Finset.mem_range]
      omega
    · intro k1 hk1 k2 hk2 heq
      have h1 := (Finset.mem_Ico.mp hk1).2
      have h2 := (Finset.mem_Ico.mp hk2).2
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨K - 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _
      rfl
  rw [h_reidx, geom_sum_eq (x := (97 / 128 : ℝ)) (by norm_num) (K - 1)]
  have hpos : (0 : ℝ) < (97 / 128 : ℝ) ^ (K - 1) := by positivity
  have h_eq : ((97 / 128 : ℝ) ^ (K - 1) - 1) / ((97 / 128 : ℝ) - 1) =
      (1 - (97 / 128 : ℝ) ^ (K - 1)) * (128 / 31) := by ring
  rw [h_eq]
  nlinarith

theorem collective_error_liminf_lb (Z1 : ℝ) (E : ℕ → ℕ → ℝ) (m : ℕ → ℝ)
    (hm_nonneg : ∀ K, 0 ≤ m K)
    (hm_ub : ∀ K ≥ 1, ∀ k ∈ Finset.Ico 1 K, E K k / (8 : ℝ) ^ (k + 1) ≤ m K)
    (hobs : ∀ K ≥ 1, (1 : ℝ) ≤ (97 / 128 : ℝ) ^ (K - 1) * Z1 +
      ∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k) * (E K k / (8 : ℝ) ^ (k + 1))) :
    ∀ ε : ℝ, 0 < ε → ∃ K0 : ℕ, ∀ K ≥ K0, (31 / 128 : ℝ) - ε ≤ m K := by
  intro ε hε
  have htend : Filter.Tendsto (fun K : ℕ => (97 / 128 : ℝ) ^ (K - 1) * Z1)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (97 / 128 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hshift : Filter.Tendsto (fun K : ℕ => (97 / 128 : ℝ) ^ (K - 1)) Filter.atTop (nhds 0) :=
      hpow.comp (Filter.tendsto_sub_atTop_nat 1)
    simpa using hshift.mul_const Z1
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K1, hK1⟩ := htend ((128 / 31 : ℝ) * ε) (by positivity)
  refine ⟨max K1 2, fun K hK => ?_⟩
  have hK_ge1 : 1 ≤ K := by omega
  have hK_K1 : K1 ≤ K := le_trans (le_max_left _ _) hK
  have hZ1_small : (97 / 128 : ℝ) ^ (K - 1) * Z1 < (128 / 31 : ℝ) * ε := by
    have hd := hK1 K hK_K1
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_abs_lt hd
  have h_sum_le :
      ∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k) * (E K k / (8 : ℝ) ^ (k + 1)) ≤
        (∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k)) * m K := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left (hm_ub K hK_ge1 k hk) (by positivity)
  have h_geom_lt : ∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k) < 128 / 31 :=
    geom_sum_97_128_lt K hK_ge1
  have h_prod_le :
      (∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k)) * m K ≤ (128 / 31 : ℝ) * m K :=
    mul_le_mul_of_nonneg_right h_geom_lt.le (hm_nonneg K)
  have h_obs := hobs K hK_ge1
  have h_ineq : 1 - (128 / 31 : ℝ) * ε < (128 / 31 : ℝ) * m K := by linarith
  linarith

theorem complexity_height_sum_lb (p : ℕ) :
    ∑ m ∈ Finset.range p, (8 : ℝ) ^ m = ((8 : ℝ) ^ p - 1) / 7 := by
  have h := geom_sum_eq (x := (8 : ℝ)) (by norm_num) p
  rw [h]
  ring

theorem complexity_height_upper_bound (p K : ℕ) (C c : ℝ)
    (hp : 1 ≤ p) (hC : 0 < C) (hc : 0 < c)
    (hbound : (8 : ℝ) ^ (p - 1) ≤ C * c ^ K) :
    (p : ℝ) ≤ 1 + Real.log C / Real.log 8 + (K : ℝ) * (Real.log c / Real.log 8) := by
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hlog_le : Real.log ((8 : ℝ) ^ (p - 1)) ≤ Real.log (C * c ^ K) :=
    Real.log_le_log (by positivity) hbound
  rw [Real.log_pow, Real.log_mul hC.ne' (pow_ne_zero K hc.ne'), Real.log_pow] at hlog_le
  have hdiv : ((p - 1 : ℕ) : ℝ) ≤ (Real.log C + (K : ℝ) * Real.log c) / Real.log 8 :=
    (le_div_iff₀ hlog8).mpr hlog_le
  have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  have hrw : (Real.log C + (K : ℝ) * Real.log c) / Real.log 8 =
      Real.log C / Real.log 8 + (K : ℝ) * (Real.log c / Real.log 8) := by ring
  linarith

end CollectiveSurvivorObstruction
