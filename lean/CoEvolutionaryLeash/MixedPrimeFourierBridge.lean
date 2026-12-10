import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Mixed-Prime Fourier Bridge (`FA-03` & `FA-06`)

Standalone zero-`sorry` Lean 4 formalization of:
1. `axis_v0_card_bound`: For `1 ≤ M3` and `V ≤ 2 * M3`,
   `{ ξ ∈ Ioo (-V) V | M3 ∣ ξ }.card ≤ 3` (and `≤ 5` if `V ≤ 3 * M3`).
2. `center_over_modulus_2j_cancellation`:
   `((1 + 81 / 16) / 2 * 2^j - 9 / 19) / (2^(j+4) * M3) = 97 / (512 * M3) - 9 / (19 * 2^(j+4) * M3)`.
3. `alpha_lt_1221`: `1 < α → α^4 = α + 1 → α < 1221 / 1000`.
4. `u0_axis_normalized_decay_bound`: exponential decay of `α^(j+ℓ) / 2^j` when `10 * ℓ ≤ 17 * j`.
5. `deep_shell_080_tail_bound`: `α^27 < 2^8` and `(27 / 10) * (log α / log 2) < 8 / 10`.
-/

namespace MixedPrimeFourierBridge

/-- 1. Cardinality bound on `3`-divisible frequencies in `(-V, V)`. -/
theorem axis_v0_card_bound (V M3 : ℕ) (hM3 : 1 ≤ M3) (hV : V ≤ 2 * M3) :
    ((Finset.Ioo (-(V : ℤ)) (V : ℤ)).filter (fun ξ => (M3 : ℤ) ∣ ξ)).card ≤ 3 := by
  have hsub : (Finset.Ioo (-(V : ℤ)) (V : ℤ)).filter (fun ξ => (M3 : ℤ) ∣ ξ) ⊆
      (Finset.Icc (-1 : ℤ) 1).image (fun k => (M3 : ℤ) * k) := by
    intro ξ hξ
    rw [Finset.mem_filter, Finset.mem_Ioo] at hξ
    rcases hξ with ⟨⟨hlo, hhi⟩, ⟨k, rfl⟩⟩
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · have hM_pos : (0 : ℤ) < M3 := by exact_mod_cast hM3
      have hV_le : (V : ℤ) ≤ 2 * (M3 : ℤ) := by exact_mod_cast hV
      nlinarith
    · have hM_pos : (0 : ℤ) < M3 := by exact_mod_cast hM3
      have hV_le : (V : ℤ) ≤ 2 * (M3 : ℤ) := by exact_mod_cast hV
      nlinarith
  have hle := Finset.card_le_card hsub
  have himg := Finset.card_image_le (s := Finset.Icc (-1 : ℤ) 1) (f := fun k => (M3 : ℤ) * k)
  have hcard : (Finset.Icc (-1 : ℤ) 1).card = 3 := by decide
  omega

/-- 1b. Cardinality bound `≤ 5` when `V ≤ 3 * M3`. -/
theorem axis_v0_card_bound_5 (V M3 : ℕ) (hM3 : 1 ≤ M3) (hV : V ≤ 3 * M3) :
    ((Finset.Ioo (-(V : ℤ)) (V : ℤ)).filter (fun ξ => (M3 : ℤ) ∣ ξ)).card ≤ 5 := by
  have hsub : (Finset.Ioo (-(V : ℤ)) (V : ℤ)).filter (fun ξ => (M3 : ℤ) ∣ ξ) ⊆
      (Finset.Icc (-2 : ℤ) 2).image (fun k => (M3 : ℤ) * k) := by
    intro ξ hξ
    rw [Finset.mem_filter, Finset.mem_Ioo] at hξ
    rcases hξ with ⟨⟨hlo, hhi⟩, ⟨k, rfl⟩⟩
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · have hM_pos : (0 : ℤ) < M3 := by exact_mod_cast hM3
      have hV_le : (V : ℤ) ≤ 3 * (M3 : ℤ) := by exact_mod_cast hV
      nlinarith
    · have hM_pos : (0 : ℤ) < M3 := by exact_mod_cast hM3
      have hV_le : (V : ℤ) ≤ 3 * (M3 : ℤ) := by exact_mod_cast hV
      nlinarith
  have hle := Finset.card_le_card hsub
  have himg := Finset.card_image_le (s := Finset.Icc (-2 : ℤ) 2) (f := fun k => (M3 : ℤ) * k)
  have hcard : (Finset.Icc (-2 : ℤ) 2).card = 5 := by decide
  omega

/-- 2. Exact `2^j` cancellation in `center / M_j`. -/
theorem center_over_modulus_2j_cancellation (j ℓ : ℕ) :
    let M2 : ℚ := (2 : ℚ) ^ (j + 4)
    let M3 : ℚ := (3 : ℚ) ^ (ℓ + 3)
    let Mj : ℚ := M2 * M3
    let center : ℚ := ((1 : ℚ) + 81 / 16) / 2 * (2 : ℚ) ^ j - 9 / 19
    center / Mj = 97 / (512 * M3) - 9 / (19 * M2 * M3) := by
  intro M2 M3 Mj center
  have hM2 : M2 = 16 * (2 : ℚ) ^ j := by
    dsimp [M2]
    rw [pow_add]
    norm_num
    ring
  dsimp [center, Mj]
  rw [hM2]
  have h2j : (2 : ℚ) ^ j ≠ 0 := by positivity
  have hM3 : M3 ≠ 0 := by dsimp [M3]; positivity
  field_simp
  ring

/-- 3. Tight upper bound `α < 1221 / 1000` for `1 < α`, `α^4 = α + 1`. -/
theorem alpha_lt_1221 {α : ℝ} (h1 : 1 < α) (h4 : α ^ 4 = α + 1) :
    α < 1221 / 1000 := by
  by_contra h
  push Not at h
  have hpoly : α ^ 4 - α - 1 =
      (α - 1221 / 1000) *
        (α ^ 3 + (1221 / 1000) * α ^ 2 + (1221 / 1000) ^ 2 * α + (1221 / 1000) ^ 3 - 1) +
        ((1221 / 1000 : ℝ) ^ 4 - 1221 / 1000 - 1) := by ring
  have hfac1 : 0 ≤ α - 1221 / 1000 := by linarith
  have hfac2 : 0 ≤ α ^ 3 + (1221 / 1000) * α ^ 2 +
      (1221 / 1000) ^ 2 * α + (1221 / 1000) ^ 3 - 1 := by nlinarith
  have hrem : (0 : ℝ) < (1221 / 1000 : ℝ) ^ 4 - 1221 / 1000 - 1 := by norm_num
  linarith [mul_nonneg hfac1 hfac2]

/-- 4. Exponential decay of `α^(j + ℓ) / 2^j` when `10 * ℓ ≤ 17 * j`. -/
theorem u0_axis_normalized_decay_bound {α : ℝ} (h1 : 1 < α) (h4 : α ^ 4 = α + 1)
    (j ℓ : ℕ) (hℓ : 10 * ℓ ≤ 17 * j) :
    (α ^ (j + ℓ) / (2 : ℝ) ^ j) ^ 10 ≤ (256 / 1024 : ℝ) ^ j := by
  have hα : α < 1221 / 1000 := alpha_lt_1221 h1 h4
  have hα_pos : 0 < α := by linarith
  have h27 : (1221 / 1000 : ℝ) ^ 27 < (2 : ℝ) ^ 8 := by norm_num
  have hα27 : α ^ 27 ≤ (256 : ℝ) := by
    have hpow : α ^ 27 ≤ (1221 / 1000 : ℝ) ^ 27 := pow_le_pow_left₀ hα_pos.le hα.le 27
    linarith
  have hexp : 10 * (j + ℓ) ≤ 27 * j := by omega
  have hα_mono : α ^ (10 * (j + ℓ)) ≤ α ^ (27 * j) :=
    pow_le_pow_right₀ h1.le hexp
  calc (α ^ (j + ℓ) / (2 : ℝ) ^ j) ^ 10
      = α ^ (10 * (j + ℓ)) / (2 : ℝ) ^ (10 * j) := by
          rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (j + ℓ) 10, mul_comm j 10]
    _ ≤ α ^ (27 * j) / (2 : ℝ) ^ (10 * j) :=
          div_le_div_of_nonneg_right hα_mono (by positivity)
    _ = (α ^ 27 / (1024 : ℝ)) ^ j := by
          rw [div_pow, ← pow_mul]
          congr 1
          rw [pow_mul]
          norm_num
    _ ≤ (256 / 1024 : ℝ) ^ j := by
          apply pow_le_pow_left₀ (by positivity)
          exact div_le_div_of_nonneg_right hα27 (by norm_num)

/-- 5. Deep-shell `0.80` tail bound: `α ^ 27 < 2 ^ 8` and `(27 / 10) * log_2 α < 8 / 10`. -/
theorem deep_shell_080_tail_bound {α : ℝ} (h1 : 1 < α) (h4 : α ^ 4 = α + 1) :
    α ^ 27 < (2 : ℝ) ^ 8 ∧
    (27 / 10 : ℝ) * (Real.log α / Real.log 2) < 8 / 10 := by
  have hα : α < 1221 / 1000 := alpha_lt_1221 h1 h4
  have hα_pos : 0 < α := by linarith
  have h27 : α ^ 27 < (2 : ℝ) ^ 8 := by
    have h1' : α ^ 27 < (1221 / 1000 : ℝ) ^ 27 :=
      pow_lt_pow_left₀ hα hα_pos.le (by norm_num)
    have h2' : (1221 / 1000 : ℝ) ^ 27 < (2 : ℝ) ^ 8 := by norm_num
    linarith
  refine ⟨h27, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_lt_log (by positivity) h27
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hdiv : Real.log α / Real.log 2 < 8 / 27 := by
    rw [div_lt_iff₀ hlog2]
    linarith
  linarith

end MixedPrimeFourierBridge
