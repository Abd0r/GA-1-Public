import GA1.Mahler32QuadraticDefects

namespace GA1.Mahler32FixedSeedWindows

open Finset
open GA1.Mahler32QuadraticDefects

local notation "ρ" => (2 / 3 : ℚ)
local notation "ρ₂" => (2 / 3 : ℚ_[2])

private theorem norm_r : ‖ρ₂‖ = (1 / 2 : ℝ) := by
  rw [norm_div, GA1.AdelicSubspace.norm_two_padic2, GA1.AdelicSubspace.norm_three_padic2]
  norm_num

private theorem index_le_exp {e : ℕ → ℕ} (he : StrictMono e) (i : ℕ) : i ≤ e i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hh := he (show i < i+1 by omega)
    omega

/-- The elementary adjacent-occurrence height ceiling for a fixed rational local sum. -/
theorem rational_occurrence_window_bound {e : ℕ → ℕ} (he : StrictMono e)
    (u v : ℤ) (hv : v ≠ 0)
    (hs : HasSum (fun i : ℕ => ρ₂^(e i)) ((u : ℚ_[2]) / (v : ℚ_[2])))
    (n : ℕ) :
    (2 : ℚ)^(e (n+1)) ≤ (3 : ℚ)^(e n)*(|(u : ℚ)|+3*|(v : ℚ)|) := by
  let R : ℚ := (u : ℚ) - (v : ℚ)*(∑ i ∈ range (n+1), ρ^(e i))
  have hU : Clears (e n) R := by
    have hu0 : Clears 0 (u : ℚ) := ⟨u,by simp⟩
    have hv0 : Clears 0 (v : ℚ) := ⟨v,by simp⟩
    have hS : Clears (e n) (∑ i ∈ range (n+1), ρ^(e i)) := by
      apply Clears.sum
      intro i hi
      exact Clears.rpow (he.monotone (by have := mem_range.mp hi; omega))
    exact (hu0.mono (Nat.zero_le _)).sub (by simpa only [zero_add] using hv0.mul hS)
  obtain ⟨U,hU⟩ := hU
  have hv₂ : (v : ℚ_[2]) ≠ 0 := by exact_mod_cast hv
  have htail := hs.summable.sum_add_tsum_nat_add (n+1)
  rw [hs.tsum_eq] at htail
  have hR : (R : ℚ_[2]) = (v : ℚ_[2]) * ∑' i : ℕ, ρ₂^(e (i+(n+1))) := by
    unfold R
    push_cast
    have hh := congrArg (fun z : ℚ_[2] => (v : ℚ_[2])*z) htail
    rw [mul_add, mul_div_cancel₀ _ hv₂] at hh
    linear_combination -hh
  have hs' := (summable_nat_add_iff (n+1)).mpr hs.summable
  have htn :
      ‖∑' i : ℕ, ρ₂^(e (i+(n+1)))‖ = (1 / 2 : ℝ)^(e (n+1)) := by
    have hlt : (1 : ℝ)/2 < 1 := by norm_num
    have hfirst : (1 / 2 : ℝ)^(e (n+1)+1) < ‖ρ₂^(e (0+(n+1)))‖ := by
      rw [zero_add,norm_pow,norm_r,pow_succ]
      exact mul_lt_of_lt_one_right (by positivity) hlt
    have hh (i : ℕ) : ‖ρ₂^(e (i+1+(n+1)))‖ ≤ (1 / 2 : ℝ)^(e (n+1)+1) := by
      rw [norm_pow,norm_r]
      have ht := he (show n+1 < i+1+(n+1) by omega)
      exact pow_le_pow_of_le_one (by norm_num) hlt.le (by omega)
    have heq := norm_tsum_eq_first_of_tail_le hs' (by positivity) hfirst hh
    simpa only [zero_add,norm_pow,norm_r] using heq
  have hU₂ := congrArg (fun r : ℚ => (r : ℚ_[2])) hU
  push_cast at hU₂
  have hN : ‖(U : ℚ_[2])‖ = ‖(v : ℚ_[2])‖ * (1 / 2 : ℝ)^(e (n+1)) := by
    rw [← hU₂,norm_mul,norm_pow, GA1.AdelicSubspace.norm_three_padic2,one_pow,one_mul,hR,norm_mul,htn]
  have hpos : 0 < ‖(v : ℚ_[2])‖ := norm_pos_iff.mpr hv₂
  have hUnz : U ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero,norm_zero] at hN
    exact (ne_of_gt (by positivity : 0 < ‖(v : ℚ_[2])‖*(1/2:ℝ)^(e (n+1)))) hN.symm
  have hlo := int_size_of_small_dyadic_norm hUnz (e (n+1))
    (by rw [hN]; exact mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _))
  have hSum : (∑ i ∈ range (n+1), ρ^(e i)) ≤ 3 := by
    calc
      _ ≤ ∑ i ∈ range (n+1), ρ^i := sum_le_sum fun i _ =>
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (index_le_exp he i)
      _ ≤ 3 := by
        rw [geom_sum_eq (by norm_num : ρ ≠ 1)]
        have hq : 0 ≤ ρ^(n+1) := by positivity
        calc
          _ = 3 - 3 * ρ^(n+1) := by ring
          _ ≤ _ := by linarith
  have hRabs : |R| ≤ |(u : ℚ)|+3*|(v : ℚ)| := by
    unfold R
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ∑ i ∈ range (n+1), ρ^(e i))]
    have hh := mul_le_mul_of_nonneg_left hSum (abs_nonneg (v : ℚ))
    linarith
  rw [← hU,abs_mul,abs_of_nonneg (by positivity : (0 : ℚ) ≤ 3^(e n))] at hlo
  exact hlo.trans (mul_le_mul_of_nonneg_left hRabs (by positivity))

end GA1.Mahler32FixedSeedWindows
