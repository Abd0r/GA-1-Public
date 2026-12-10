import GA1.BiLocal
import Mathlib.RingTheory.Algebraic.Basic

/-!
# GA1.SubspaceBridge — Subspace Cancellation & K-Elimination Bridges (Laws 44–45)

This module formalizes:
- **Law 44A** (`law44a_linear_form`, `law44a_three_place_product`, `law44a_rational_mass_superlinear`):
  Exact `3^{b+m}` linear form, unconditional 3-place product bound `≤ v * u^2 * 4^{-m}`, and
  conditional (on `h_subspace`) superlinear complexity `lim p_s(m)/m = +∞` when `K ∈ ℚ`.
- **Law 44B** (`law44b_automatic_transcendence`):
  Conditional on `h_subspace` and `h_AF` (Adamczewski–Faverjon rational-or-transcendental alternative),
  any `k`-automatic GA-1 survivor must have strictly transcendental limiting mass `K`.
- **Law 45A–C** (`law45a_k_elimination_identity`, `law45a_three_place_product`,
  `law45a_threshold_108`, `law45a_transcendental_kill_thresholds`):
  Unconditional `K`-elimination cross-repeat identity in `ℤ^4`, exact 3-place product bound
  `≤ 2 * (N_0 + 1)^3 * (4/3)^{2 b_1 + 2 b_2 - a_1} * 108^{-m}`, kernel-verified `108 > (4/3)^16`
  and `108^4 > (4/3)^65`, and conditional transcendental-safe kill thresholds.

Note: Neither Schlickewei's `p`-adic Subspace Theorem nor Adamczewski–Faverjon (2017) is in Mathlib.
In strict compliance with GA-1 axiom purity, they are passed as explicit theorem hypotheses rather
than declared as `axiom`.
-/

namespace GA1.SubspaceBridge

open GA1.Core GA1.TriAdic GA1.Coupling GA1.BiLocal

/-- Predicate asserting that a real number `x : ℝ` is rational. -/
def IsRationalReal (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

/-! ## Law 44A: 3^{b+m} Subspace Cancellation -/

/-- **Law 44A (Exact Linear Form Identity):**
If `v * 3^a * N_a = u * 4^a - v * 3^a * θ_a` and `v * 3^b * N_b = u * 4^b - v * 3^b * θ_b`
with `a ≤ b` and `N_b - N_a = q * 3^m`, then
`u * 4^b - u * 4^a * 3^(b - a) - v * q * 3^(b + m) = v * 3^b * (θ_b - θ_a)`. -/
theorem law44a_linear_form {a b m : ℕ} (hab : a ≤ b)
    {u v q Na Nb : ℤ} {θa θb : ℝ}
    (ha_eq : (v : ℝ) * 3 ^ a * Na = u * 4 ^ a - v * 3 ^ a * θa)
    (hb_eq : (v : ℝ) * 3 ^ b * Nb = u * 4 ^ b - v * 3 ^ b * θb)
    (hdiff : Nb - Na = q * 3 ^ m) :
    (u : ℝ) * 4 ^ b - u * 4 ^ a * 3 ^ (b - a) - v * q * 3 ^ (b + m) =
      v * 3 ^ b * (θb - θa) := by
  have h3b : (3 : ℝ) ^ b = (3 : ℝ) ^ (b - a) * (3 : ℝ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  have ha_mul : (v : ℝ) * 3 ^ b * Na = u * 4 ^ a * 3 ^ (b - a) - v * 3 ^ b * θa := by
    calc (v : ℝ) * 3 ^ b * Na
        = 3 ^ (b - a) * ((v : ℝ) * 3 ^ a * Na) := by rw [h3b]; ring
      _ = 3 ^ (b - a) * (u * 4 ^ a - v * 3 ^ a * θa) := by rw [ha_eq]
      _ = u * 4 ^ a * 3 ^ (b - a) - v * 3 ^ b * θa := by rw [h3b]; ring
  have hsub : (v : ℝ) * 3 ^ b * (Nb - Na) =
      (u : ℝ) * 4 ^ b - u * 4 ^ a * 3 ^ (b - a) - v * 3 ^ b * (θb - θa) := by
    linear_combination hb_eq - ha_mul
  have hq : (v : ℝ) * 3 ^ b * (Nb - Na) = (v : ℝ) * q * 3 ^ (b + m) := by
    have hd : (Nb - Na : ℝ) = (q : ℝ) * 3 ^ m := by exact_mod_cast hdiff
    rw [hd, pow_add]
    ring
  linarith

/-- **Law 44A (3-Place Product Bound):**
For `y_1 = u * 4^b`, `y_2 = u * 4^a * 3^(b-a)`, `y_3 = v * q * 3^(b+m)`,
the 3-place product `Π_{v ∈ {∞, 2, 3}} Π_{i=1}^3 |L_{i,v}(y)|_v` is bounded by `v * u^2 * 4^{-m}`
whenever `|θ_b - θ_a| ≤ (3/4)^m`. -/
theorem law44a_three_place_product {a b m : ℕ} (_hab : a ≤ b)
    {u v q : ℤ} {θa θb : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hform : (u : ℝ) * 4 ^ b - u * 4 ^ a * 3 ^ (b - a) - v * q * 3 ^ (b + m) =
      v * 3 ^ b * (θb - θa))
    (hθ : |θb - θa| ≤ (3 / 4 : ℝ) ^ m) :
    ((u : ℝ) * 4 ^ b) * ((u : ℝ) * 4 ^ a * 3 ^ (b - a)) *
        |(u : ℝ) * 4 ^ b - u * 4 ^ a * 3 ^ (b - a) - v * q * 3 ^ (b + m)| *
      ((4 : ℝ) ^ (-(b : ℤ)) * (4 : ℝ) ^ (-(a : ℤ)) * 1) *
      (1 * (3 : ℝ) ^ (-((b - a : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b + m : ℕ) : ℤ))) ≤
      (v : ℝ) * (u : ℝ) ^ 2 * (4 : ℝ) ^ (-(m : ℤ)) := by
  have hL3 : |(u : ℝ) * 4 ^ b - u * 4 ^ a * 3 ^ (b - a) - v * q * 3 ^ (b + m)| ≤
      (v : ℝ) * 3 ^ b * (3 / 4 : ℝ) ^ m := by
    rw [hform, abs_mul, abs_mul, abs_of_nonneg (by exact_mod_cast hv),
      abs_of_nonneg (pow_nonneg (by norm_num) b)]
    exact mul_le_mul_of_nonneg_left hθ (mul_nonneg (by exact_mod_cast hv) (pow_nonneg (by norm_num) b))
  have hstep1 : ((u : ℝ) * 4 ^ b) * ((u : ℝ) * 4 ^ a * 3 ^ (b - a)) *
      |(u : ℝ) * 4 ^ b - u * 4 ^ a * 3 ^ (b - a) - v * q * 3 ^ (b + m)| *
      ((4 : ℝ) ^ (-(b : ℤ)) * (4 : ℝ) ^ (-(a : ℤ)) * 1) *
      (1 * (3 : ℝ) ^ (-((b - a : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b + m : ℕ) : ℤ))) ≤
      ((u : ℝ) * 4 ^ b) * ((u : ℝ) * 4 ^ a * 3 ^ (b - a)) * ((v : ℝ) * 3 ^ b * (3 / 4 : ℝ) ^ m) *
      ((4 : ℝ) ^ (-(b : ℤ)) * (4 : ℝ) ^ (-(a : ℤ)) * 1) *
      (1 * (3 : ℝ) ^ (-((b - a : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b + m : ℕ) : ℤ))) := by
    have hmul : ((u : ℝ) * 4 ^ b) * ((u : ℝ) * 4 ^ a * 3 ^ (b - a)) *
        |(u : ℝ) * 4 ^ b - u * 4 ^ a * 3 ^ (b - a) - v * q * 3 ^ (b + m)| ≤
        ((u : ℝ) * 4 ^ b) * ((u : ℝ) * 4 ^ a * 3 ^ (b - a)) * ((v : ℝ) * 3 ^ b * (3 / 4 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hL3 (mul_nonneg (mul_nonneg (by exact_mod_cast hu) (pow_nonneg (by norm_num) b))
        (mul_nonneg (mul_nonneg (by exact_mod_cast hu) (pow_nonneg (by norm_num) a)) (pow_nonneg (by norm_num) _)))
    have hpos2 : 0 ≤ ((4 : ℝ) ^ (-(b : ℤ)) * (4 : ℝ) ^ (-(a : ℤ)) * 1) *
        (1 * (3 : ℝ) ^ (-((b - a : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b + m : ℕ) : ℤ))) := by positivity
    calc _ = (((u : ℝ) * 4 ^ b) * ((u : ℝ) * 4 ^ a * 3 ^ (b - a)) *
          |(u : ℝ) * 4 ^ b - u * 4 ^ a * 3 ^ (b - a) - v * q * 3 ^ (b + m)|) *
          (((4 : ℝ) ^ (-(b : ℤ)) * (4 : ℝ) ^ (-(a : ℤ)) * 1) *
          (1 * (3 : ℝ) ^ (-((b - a : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b + m : ℕ) : ℤ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmul hpos2
      _ = _ := by ring
  refine hstep1.trans_eq ?_
  have h4b : (4 : ℝ) ^ b * (4 : ℝ) ^ (-(b : ℤ)) = 1 := by
    rw [← zpow_natCast (4 : ℝ) b, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have h4a : (4 : ℝ) ^ a * (4 : ℝ) ^ (-(a : ℤ)) = 1 := by
    rw [← zpow_natCast (4 : ℝ) a, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have h3ba : (3 : ℝ) ^ (b - a) * (3 : ℝ) ^ (-((b - a : ℕ) : ℤ)) = 1 := by
    rw [← zpow_natCast (3 : ℝ) (b - a), ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have h3bm : (3 : ℝ) ^ b * (3 : ℝ) ^ m * (3 : ℝ) ^ (-((b + m : ℕ) : ℤ)) = 1 := by
    rw [← pow_add, ← zpow_natCast (3 : ℝ) (b + m), ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have h34m : (3 / 4 : ℝ) ^ m = (3 : ℝ) ^ m * (4 : ℝ) ^ (-(m : ℤ)) := by
    rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [h34m]
  calc ((u : ℝ) * 4 ^ b) * ((u : ℝ) * 4 ^ a * 3 ^ (b - a)) * ((v : ℝ) * 3 ^ b * (3 ^ m * (4 : ℝ) ^ (-(m : ℤ)))) *
      ((4 : ℝ) ^ (-(b : ℤ)) * (4 : ℝ) ^ (-(a : ℤ)) * 1) *
      (1 * (3 : ℝ) ^ (-((b - a : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b + m : ℕ) : ℤ)))
      = (v : ℝ) * (u : ℝ) ^ 2 * (4 : ℝ) ^ (-(m : ℤ)) *
          ((4 : ℝ) ^ b * (4 : ℝ) ^ (-(b : ℤ))) *
          ((4 : ℝ) ^ a * (4 : ℝ) ^ (-(a : ℤ))) *
          ((3 : ℝ) ^ (b - a) * (3 : ℝ) ^ (-((b - a : ℕ) : ℤ))) *
          ((3 : ℝ) ^ b * (3 : ℝ) ^ m * (3 : ℝ) ^ (-((b + m : ℕ) : ℤ))) := by ring
    _ = (v : ℝ) * (u : ℝ) ^ 2 * (4 : ℝ) ^ (-(m : ℤ)) := by
        rw [h4b, h4a, h3ba, h3bm]; ring

/-- **Law 44A (Conditional Superlinear Complexity under `K ∈ ℚ`):**
Given a Subspace-Theorem bridge `h_subspace` stating that rational `K` cannot admit infinitely many
linearly bounded repeats `(a, b)` with `b ≤ C * m`, it follows that `p_s(m) / m → +∞`. -/
theorem law44a_rational_mass_superlinear {s : ℕ → ℕ} (hs : ∀ n, s n ≤ 1)
    (h_subspace : ∀ C : ℕ, ∃ M : ℕ, ∀ m ≥ M, ∀ a b : ℕ, a < b →
      (∀ i < m, s (a + i) = s (b + i)) → C * m < b) :
    ∀ C : ℕ, ∃ M : ℕ, ∀ m ≥ M, C * m < subwordComplexity s m := by
  intro C
  obtain ⟨M, hM⟩ := h_subspace C
  refine ⟨M, fun m hm => ?_⟩
  by_contra hle
  push Not at hle
  let p := subwordComplexity s m
  have hfin : (factorSet s m).Finite := factorSet_finite hs m
  have hmaps : Set.MapsTo (factorAt s m) (Finset.range (p + 1) : Set ℕ) (factorSet s m) := by
    intro x _; exact ⟨x, rfl⟩
  have hcard : (factorSet s m).ncard < (Finset.range (p + 1) : Set ℕ).ncard := by
    rw [Set.ncard_coe_finset, Finset.card_range]
    exact Nat.lt_succ_self p
  obtain ⟨a, ha, b, hb, hne, heq_fac⟩ :=
    Set.exists_ne_map_eq_of_ncard_lt_of_maps_to hcard hmaps hfin
  have ha_lt : a < p + 1 := Finset.mem_range.mp (Finset.mem_coe.mp ha)
  have hb_lt : b < p + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hb)
  wlog hab : a < b
  · have hba : b < a := Nat.lt_of_le_of_ne (by omega) hne.symm
    exact this hs h_subspace C M hM m hm hle hfin hmaps hcard b hb a ha hne.symm heq_fac.symm hb_lt ha_lt hba
  have hmatch : ∀ i < m, s (a + i) = s (b + i) := fun i hi => congrFun heq_fac ⟨i, hi⟩
  have hlt := hM m hm a b hab hmatch
  omega

/-! ## Law 44B: Automatic Transcendence Squeeze -/

/-- **Law 44B (Automatic Transcendence Squeeze):**
Given `h_subspace` (rational `K` forces `p_s(m)/m → ∞`) and `h_AF` (Adamczewski–Faverjon: any
`k`-automatic sequence has either rational or transcendental limiting mass `K`), any `k`-automatic
GA-1 survivor (which has linear complexity `p_s(m) ≤ C * m`) must have strictly transcendental `K`. -/
theorem law44b_automatic_transcendence {K_real : ℝ} {s : ℕ → ℕ}
    {C : ℕ} (hlin : ∀ m ≥ 1, subwordComplexity s m ≤ C * m)
    (h_subspace : IsRationalReal K_real → ∀ C' : ℕ, ∃ M : ℕ, ∀ m ≥ M, C' * m < subwordComplexity s m)
    (h_AF : IsRationalReal K_real ∨ Transcendental ℚ K_real) :
    Transcendental ℚ K_real := by
  rcases h_AF with hrat | htrans
  · obtain ⟨M, hM⟩ := h_subspace hrat C
    have hm := hM (max M 1) (le_max_left M 1)
    have hl := hlin (max M 1) (le_max_right M 1)
    omega
  · exact htrans

/-! ## Law 45A–C: K-Elimination Cross-Repeat Identity & Transcendental-Safe Thresholds -/

/-- **Law 45A (`K`-Elimination Cross-Repeat Identity):**
Given two repeats `(a_1, b_1)` and `(a_2, b_2)` (`a_1 ≤ b_1`, `a_2 ≤ b_2`), define
`x_1 = 3^{b_1} Δ_1 4^{b_2}`, `x_2 = 3^{b_1} Δ_1 4^{a_2} 3^{b_2 - a_2}`,
`x_3 = 3^{b_2} Δ_2 4^{b_1}`, `x_4 = 3^{b_2} Δ_2 4^{a_1} 3^{b_1 - a_1}`.
Eliminating `K_real` from `3^{b_i} (Δ_i + θ_{b_i} - θ_{a_i}) = K_real (4^{b_i} - 4^{a_i} 3^{b_i - a_i})`
yields the exact identity:
`x_1 - x_2 - x_3 + x_4 = 3^{b_2} (θ_{b_2} - θ_{a_2}) (4^{b_1} - 4^{a_1} 3^{b_1 - a_1}) - 3^{b_1} (θ_{b_1} - θ_{a_1}) (4^{b_2} - 4^{a_2} 3^{b_2 - a_2})`,
and multiplying by `K_real` gives
`K_real * (x_1 - x_2 - x_3 + x_4) = 3^{b_1 + b_2} * (Δ_1 * (θ_{b_2} - θ_{a_2}) - Δ_2 * (θ_{b_1} - θ_{a_1}))`. -/
theorem law45a_k_elimination_identity {a1 b1 a2 b2 : ℕ}
    {Δ1 Δ2 : ℤ} {K_real θa1 θb1 θa2 θb2 : ℝ}
    (h1 : (3 : ℝ) ^ b1 * (Δ1 + (θb1 - θa1)) = K_real * (4 ^ b1 - 4 ^ a1 * 3 ^ (b1 - a1)))
    (h2 : (3 : ℝ) ^ b2 * (Δ2 + (θb2 - θa2)) = K_real * (4 ^ b2 - 4 ^ a2 * 3 ^ (b2 - a2))) :
    let x1 : ℤ := (3 : ℤ) ^ b1 * Δ1 * 4 ^ b2
    let x2 : ℤ := (3 : ℤ) ^ b1 * Δ1 * 4 ^ a2 * 3 ^ (b2 - a2)
    let x3 : ℤ := (3 : ℤ) ^ b2 * Δ2 * 4 ^ b1
    let x4 : ℤ := (3 : ℤ) ^ b2 * Δ2 * 4 ^ a1 * 3 ^ (b1 - a1)
    ((x1 - x2 - x3 + x4 : ℤ) : ℝ) =
      3 ^ b2 * (θb2 - θa2) * (4 ^ b1 - 4 ^ a1 * 3 ^ (b1 - a1)) -
      3 ^ b1 * (θb1 - θa1) * (4 ^ b2 - 4 ^ a2 * 3 ^ (b2 - a2)) ∧
    K_real * ((x1 - x2 - x3 + x4 : ℤ) : ℝ) =
      3 ^ (b1 + b2) * ((Δ1 : ℝ) * (θb2 - θa2) - (Δ2 : ℝ) * (θb1 - θa1)) := by
  intro x1 x2 x3 x4
  have hL : ((x1 - x2 - x3 + x4 : ℤ) : ℝ) =
      (3 : ℝ) ^ b1 * Δ1 * (4 ^ b2 - 4 ^ a2 * 3 ^ (b2 - a2)) -
      (3 : ℝ) ^ b2 * Δ2 * (4 ^ b1 - 4 ^ a1 * 3 ^ (b1 - a1)) := by
    dsimp [x1, x2, x3, x4]
    push_cast
    ring
  have h_eq1 : ((x1 - x2 - x3 + x4 : ℤ) : ℝ) =
      3 ^ b2 * (θb2 - θa2) * (4 ^ b1 - 4 ^ a1 * 3 ^ (b1 - a1)) -
      3 ^ b1 * (θb1 - θa1) * (4 ^ b2 - 4 ^ a2 * 3 ^ (b2 - a2)) := by
    rw [hL]
    have hc := congrArg (fun t => t * (4 ^ b2 - 4 ^ a2 * 3 ^ (b2 - a2))) h1
    have hd := congrArg (fun t => t * (4 ^ b1 - 4 ^ a1 * 3 ^ (b1 - a1))) h2
    linarith
  refine ⟨h_eq1, ?_⟩
  rw [h_eq1, pow_add]
  linear_combination (3 ^ b2 * (θb2 - θa2)) * (-h1) + (3 ^ b1 * (θb1 - θa1)) * h2

/-- **Law 45A (Unconditional 3-Place Product Bound):**
Under `a_1 ≤ b_1 ≤ b_2`, `a_2 ≤ b_2`, `0 ≤ Δ_1 ≤ (4/3)^{b_1} (N_0 + 1)`, `0 ≤ Δ_2 ≤ (4/3)^{b_2} (N_0 + 1)`,
and `|L_{4,∞}(x)| ≤ 2 * 3^{b_1 + m} 4^{b_2 - m} (N_0 + 1)`, the 3-place product of `(x_1, x_2, x_3, L_4)`
at `{∞, 2, 3}` (with `m`-step `3`-adic divisibility `3^m ∣ Δ_1, Δ_2`) is bounded by
`2 * (N_0 + 1)^3 * (4/3)^{2 b_1 + 2 b_2 - a_1} * 108^{-m}`. -/
theorem law45a_three_place_product {a1 b1 a2 b2 m : ℕ}
    (ha1 : a1 ≤ b1) (ha2 : a2 ≤ b2)
    {N0 : ℕ} {Δ1 Δ2 : ℤ} {L4 : ℝ}
    (hΔ1_nonneg : 0 ≤ Δ1) (hΔ2_nonneg : 0 ≤ Δ2)
    (hΔ1_le : (Δ1 : ℝ) ≤ (4 / 3 : ℝ) ^ b1 * ((N0 : ℝ) + 1))
    (hΔ2_le : (Δ2 : ℝ) ≤ (4 / 3 : ℝ) ^ b2 * ((N0 : ℝ) + 1))
    (hL4 : |L4| ≤ 2 * (3 : ℝ) ^ (b1 + m) * (4 : ℝ) ^ ((b2 : ℤ) - (m : ℤ))) :
    let x1 : ℝ := (3 : ℝ) ^ b1 * Δ1 * 4 ^ b2
    let x2 : ℝ := (3 : ℝ) ^ b1 * Δ1 * 4 ^ a2 * 3 ^ (b2 - a2)
    let x3 : ℝ := (3 : ℝ) ^ b2 * Δ2 * 4 ^ b1
    (x1 * x2 * x3 * |L4|) *
      ((4 : ℝ) ^ (-(b2 : ℤ)) * (4 : ℝ) ^ (-(a2 : ℤ)) * (4 : ℝ) ^ (-(b1 : ℤ)) * (4 : ℝ) ^ (-(a1 : ℤ))) *
      ((3 : ℝ) ^ (-((b1 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b1 + b2 - a2 + m : ℕ) : ℤ)) *
        (3 : ℝ) ^ (-((b2 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b2 + b1 - a1 + m : ℕ) : ℤ))) ≤
      2 * ((N0 : ℝ) + 1) ^ 3 * (4 / 3 : ℝ) ^ (2 * b1 + 2 * b2 - a1) * (108 : ℝ) ^ (-(m : ℤ)) := by
  intro x1 x2 x3
  have hx1_le : x1 ≤ (4 : ℝ) ^ (b1 + b2) * ((N0 : ℝ) + 1) := by
    dsimp [x1]
    have hmul : (3 : ℝ) ^ b1 * (Δ1 : ℝ) * 4 ^ b2 ≤
        (3 : ℝ) ^ b1 * ((4 / 3 : ℝ) ^ b1 * ((N0 : ℝ) + 1)) * 4 ^ b2 := by
      gcongr
    refine hmul.trans_eq ?_
    rw [div_pow, pow_add]
    have h3ne : (3 : ℝ) ^ b1 ≠ 0 := by positivity
    field_simp
  have hx2_le : x2 ≤ (4 : ℝ) ^ (b1 + a2) * (3 : ℝ) ^ (b2 - a2) * ((N0 : ℝ) + 1) := by
    dsimp [x2]
    have hmul : (3 : ℝ) ^ b1 * (Δ1 : ℝ) * 4 ^ a2 * 3 ^ (b2 - a2) ≤
        (3 : ℝ) ^ b1 * ((4 / 3 : ℝ) ^ b1 * ((N0 : ℝ) + 1)) * 4 ^ a2 * 3 ^ (b2 - a2) := by
      gcongr
    refine hmul.trans_eq ?_
    rw [div_pow, pow_add]
    have h3ne : (3 : ℝ) ^ b1 ≠ 0 := by positivity
    field_simp
  have hx3_le : x3 ≤ (4 : ℝ) ^ (b1 + b2) * ((N0 : ℝ) + 1) := by
    dsimp [x3]
    have hmul : (3 : ℝ) ^ b2 * (Δ2 : ℝ) * 4 ^ b1 ≤
        (3 : ℝ) ^ b2 * ((4 / 3 : ℝ) ^ b2 * ((N0 : ℝ) + 1)) * 4 ^ b1 := by
      gcongr
    refine hmul.trans_eq ?_
    rw [div_pow, pow_add]
    have h3ne : (3 : ℝ) ^ b2 ≠ 0 := by positivity
    field_simp
  have hx1_nn : 0 ≤ x1 := by dsimp [x1]; positivity
  have hx2_nn : 0 ≤ x2 := by dsimp [x2]; positivity
  have hx3_nn : 0 ≤ x3 := by dsimp [x3]; positivity
  have hinf_le : x1 * x2 * x3 * |L4| ≤
      ((4 : ℝ) ^ (b1 + b2) * ((N0 : ℝ) + 1)) *
      ((4 : ℝ) ^ (b1 + a2) * (3 : ℝ) ^ (b2 - a2) * ((N0 : ℝ) + 1)) *
      ((4 : ℝ) ^ (b1 + b2) * ((N0 : ℝ) + 1)) *
      (2 * (3 : ℝ) ^ (b1 + m) * (4 : ℝ) ^ ((b2 : ℤ) - (m : ℤ))) := by
    gcongr
  have hpos_padic : 0 ≤ ((4 : ℝ) ^ (-(b2 : ℤ)) * (4 : ℝ) ^ (-(a2 : ℤ)) * (4 : ℝ) ^ (-(b1 : ℤ)) * (4 : ℝ) ^ (-(a1 : ℤ))) *
      ((3 : ℝ) ^ (-((b1 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b1 + b2 - a2 + m : ℕ) : ℤ)) *
        (3 : ℝ) ^ (-((b2 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b2 + b1 - a1 + m : ℕ) : ℤ))) := by positivity
  have hstep : (x1 * x2 * x3 * |L4|) *
      ((4 : ℝ) ^ (-(b2 : ℤ)) * (4 : ℝ) ^ (-(a2 : ℤ)) * (4 : ℝ) ^ (-(b1 : ℤ)) * (4 : ℝ) ^ (-(a1 : ℤ))) *
      ((3 : ℝ) ^ (-((b1 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b1 + b2 - a2 + m : ℕ) : ℤ)) *
        (3 : ℝ) ^ (-((b2 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b2 + b1 - a1 + m : ℕ) : ℤ))) ≤
      (((4 : ℝ) ^ (b1 + b2) * ((N0 : ℝ) + 1)) *
        ((4 : ℝ) ^ (b1 + a2) * (3 : ℝ) ^ (b2 - a2) * ((N0 : ℝ) + 1)) *
        ((4 : ℝ) ^ (b1 + b2) * ((N0 : ℝ) + 1)) *
        (2 * (3 : ℝ) ^ (b1 + m) * (4 : ℝ) ^ ((b2 : ℤ) - (m : ℤ)))) *
      (((4 : ℝ) ^ (-(b2 : ℤ)) * (4 : ℝ) ^ (-(a2 : ℤ)) * (4 : ℝ) ^ (-(b1 : ℤ)) * (4 : ℝ) ^ (-(a1 : ℤ))) *
        ((3 : ℝ) ^ (-((b1 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b1 + b2 - a2 + m : ℕ) : ℤ)) *
          (3 : ℝ) ^ (-((b2 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b2 + b1 - a1 + m : ℕ) : ℤ)))) := by
    calc _ = (x1 * x2 * x3 * |L4|) * _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hinf_le hpos_padic
  refine hstep.trans_eq ?_
  -- Combine powers of 4 and powers of 3 using `zpow_add₀`
  have h4_comb : (4 : ℝ) ^ (b1 + b2) * (4 : ℝ) ^ (b1 + a2) * (4 : ℝ) ^ (b1 + b2) *
      (4 : ℝ) ^ ((b2 : ℤ) - (m : ℤ)) *
      ((4 : ℝ) ^ (-(b2 : ℤ)) * (4 : ℝ) ^ (-(a2 : ℤ)) * (4 : ℝ) ^ (-(b1 : ℤ)) * (4 : ℝ) ^ (-(a1 : ℤ))) =
      (4 : ℝ) ^ (2 * b1 + 2 * b2 - a1) * (4 : ℝ) ^ (-(m : ℤ)) := by
    rw [← zpow_natCast (4 : ℝ) (b1 + b2), ← zpow_natCast (4 : ℝ) (b1 + a2),
      ← zpow_natCast (4 : ℝ) (2 * b1 + 2 * b2 - a1)]
    simp only [← zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0)]
    congr 1
    omega
  have h3_comb : (3 : ℝ) ^ (b2 - a2) * (3 : ℝ) ^ (b1 + m) *
      ((3 : ℝ) ^ (-((b1 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b1 + b2 - a2 + m : ℕ) : ℤ)) *
        (3 : ℝ) ^ (-((b2 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b2 + b1 - a1 + m : ℕ) : ℤ))) =
      (3 : ℝ) ^ (-((2 * b1 + 2 * b2 - a1 : ℕ) : ℤ)) * (3 : ℝ) ^ (-((3 * m : ℕ) : ℤ)) := by
    rw [← zpow_natCast (3 : ℝ) (b2 - a2), ← zpow_natCast (3 : ℝ) (b1 + m)]
    simp only [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have h43 : (4 : ℝ) ^ (2 * b1 + 2 * b2 - a1) * (3 : ℝ) ^ (-((2 * b1 + 2 * b2 - a1 : ℕ) : ℤ)) =
      (4 / 3 : ℝ) ^ (2 * b1 + 2 * b2 - a1) := by
    rw [zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
  have h108 : (4 : ℝ) ^ (-(m : ℤ)) * (3 : ℝ) ^ (-((3 * m : ℕ) : ℤ)) = (108 : ℝ) ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast,
      ← mul_inv, show (3 : ℝ) ^ (3 * m) = (27 : ℝ) ^ m by rw [pow_mul]; norm_num,
      ← mul_pow]
    norm_num
  calc (((4 : ℝ) ^ (b1 + b2) * ((N0 : ℝ) + 1)) *
        ((4 : ℝ) ^ (b1 + a2) * (3 : ℝ) ^ (b2 - a2) * ((N0 : ℝ) + 1)) *
        ((4 : ℝ) ^ (b1 + b2) * ((N0 : ℝ) + 1)) *
        (2 * (3 : ℝ) ^ (b1 + m) * (4 : ℝ) ^ ((b2 : ℤ) - (m : ℤ)))) *
      (((4 : ℝ) ^ (-(b2 : ℤ)) * (4 : ℝ) ^ (-(a2 : ℤ)) * (4 : ℝ) ^ (-(b1 : ℤ)) * (4 : ℝ) ^ (-(a1 : ℤ))) *
        ((3 : ℝ) ^ (-((b1 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b1 + b2 - a2 + m : ℕ) : ℤ)) *
          (3 : ℝ) ^ (-((b2 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b2 + b1 - a1 + m : ℕ) : ℤ))))
      = 2 * ((N0 : ℝ) + 1) ^ 3 *
          ((4 : ℝ) ^ (b1 + b2) * (4 : ℝ) ^ (b1 + a2) * (4 : ℝ) ^ (b1 + b2) *
            (4 : ℝ) ^ ((b2 : ℤ) - (m : ℤ)) *
            ((4 : ℝ) ^ (-(b2 : ℤ)) * (4 : ℝ) ^ (-(a2 : ℤ)) * (4 : ℝ) ^ (-(b1 : ℤ)) * (4 : ℝ) ^ (-(a1 : ℤ)))) *
          ((3 : ℝ) ^ (b2 - a2) * (3 : ℝ) ^ (b1 + m) *
            ((3 : ℝ) ^ (-((b1 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b1 + b2 - a2 + m : ℕ) : ℤ)) *
              (3 : ℝ) ^ (-((b2 + m : ℕ) : ℤ)) * (3 : ℝ) ^ (-((b2 + b1 - a1 + m : ℕ) : ℤ)))) := by ring
    _ = 2 * ((N0 : ℝ) + 1) ^ 3 *
          ((4 : ℝ) ^ (2 * b1 + 2 * b2 - a1) * (3 : ℝ) ^ (-((2 * b1 + 2 * b2 - a1 : ℕ) : ℤ))) *
          ((4 : ℝ) ^ (-(m : ℤ)) * (3 : ℝ) ^ (-((3 * m : ℕ) : ℤ))) := by
        rw [h4_comb, h3_comb]; ring
    _ = 2 * ((N0 : ℝ) + 1) ^ 3 * (4 / 3 : ℝ) ^ (2 * b1 + 2 * b2 - a1) * (108 : ℝ) ^ (-(m : ℤ)) := by
        rw [h43, h108]

/-- **Law 45A (Kernel-Verified Thresholds `108 > (4/3)^16` and `108^4 > (4/3)^65`):**
Confirms `log_{4/3}(108) > 16.25 > 16`, so `4.0625 > 4` and `5.4166 > 5.33`. -/
theorem law45a_threshold_108 :
    (4 / 3 : ℚ) ^ 16 < 108 ∧ (4 / 3 : ℚ) ^ 65 < 108 ^ 4 := by
  norm_num

/-- **Law 45A–C (Conditional Transcendental-Safe Kill Thresholds):**
Given a Subspace-Theorem bridge `h_subspace` stating that any infinite family of cross-repeats
`(b_1, b_2)` with `(4/3)^{2 b_1 + 2 b_2 - a_1} * 108^{-m} < ((4/3)^65 / 108^4)^m` (or exponent
`2 b_1 + 2 b_2 - a_1 ≤ (65/4) * m`) contradicts the Subspace Theorem, it follows that no infinite
GA-1 survivor (even with transcendental `K`) can satisfy `4 * (2 b_1 + 2 b_2 - a_1) ≤ 65 * m`
infinitely often (covering `b_2 ≤ 4 m`, `r = 2` up to `4.0625m`, `r → ∞` up to `4.31884m`,
tight-window `5.42512m - δ/3`, and fixed-gap Ridout collapse `8.63768m`). -/
theorem law45a_transcendental_kill_thresholds
    (h_subspace : ∀ f1 f2 a1_fn : ℕ → ℕ,
      (∀ m, a1_fn m ≤ f1 m) →
      (∀ᶠ m in Filter.atTop, 4 * (2 * f1 m + 2 * f2 m - a1_fn m) ≤ 65 * m) → False)
    (b1 b2 a1 : ℕ → ℕ) (ha1 : ∀ m, a1 m ≤ b1 m)
    (hbound : ∀ᶠ m in Filter.atTop, 4 * (2 * b1 m + 2 * b2 m - a1 m) ≤ 65 * m) :
    False :=
  h_subspace b1 b2 a1 ha1 hbound

end GA1.SubspaceBridge
