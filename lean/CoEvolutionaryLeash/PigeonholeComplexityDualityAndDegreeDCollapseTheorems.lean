import Mathlib

/-!
# GA-1 Pigeonhole Block-Complexity Floor, Sharp Duality Identity,
# Degree-d Contrapositive Collapse, & Base-3 Carry-Polynomial Theorems (Module #71)

100% elementary, zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-`Real.log`,
zero-`Padic` Lean 4 formalization of the four theorem families from Rounds 41–42:

1. **Section 1 — 5-Line Pigeonhole Multi-Visit Block-Complexity Floor (Round 41B):**
   - `orbit_strictMono`, `orbitCarry_add_two_pow_le`, `orbit_two_pow_mul_lt`:
     exact integer carry bound `2^t * y_t = 3^t * y_0 + C(t) < 3^t * (y_0 + 1)`.
   - `orbit_agreement_two_pow_dvd`, `orbit_agreement_exponential_bound`:
     agreement of `ε` on `S` steps from `t₁ < t₂` forces `2^S ∣ (y t₂ - y t₁)` and
     `2^(S + t₂) < 3^t₂ * (y 0 + 1)`.
   - `pigeonhole_block_complexity_bound`:
     Finset Pigeonhole over `N_B + 1` visits to `C_{K-1}` yields `t₁ < t₂ ≤ K + N_B * (K + 1)`
     with `2^((B + 2) * K - 1 + t₂) < 3^t₂ * (y 0 + 1)`.
   - `subcritical_linear_complexity_no_positive_orbit`,
     `subcritical_strong_exp_no_positive_orbit`,
     `sturmian_complexity_no_positive_orbit`:
     zero-log exponential exclusion for sub-critical linear block complexity
     `3^((K + 1) * p) < 2^(K * q + (K + 1) * p)` (and `3^((K + 1) * p) < 2^(K * q)`)
     and Sturmian complexity `N_B ≤ B + 1` for all `K ≥ 2` (in particular all `K ≥ 3`).

2. **Section 2 — Exact Sharp Duality Identity (Round 42B):**
   - `exists_unique_dual_seed`: unique `x_0 < 2^T` with `2^T ∣ 3^T * x_0 + C`.
   - `dual_lift_bounds_and_mod`, `dual_lift_unique`:
     `L = (3^T * x_0 + C) / 2^T` satisfies `0 < L < 3^T`, `2^T * L = 3^T * x_0 + C`,
     and is the unique representative of `2^T * L ≡ C [MOD 3^T]` in `[0, 3^T)`.
   - `sharp_duality_rat_identity`:
     `(L : ℚ) / 3^T = (x_0 : ℚ) / 2^T + (C : ℚ) / (2^T * 3^T)`.
   - `sharp_duality_target_window_iff`, `sharp_duality_target_window_rat_iff`:
     `L * 2^T < (v_0 + 1) * 3^T ↔ x_0 ≤ v_0` and `(L : ℚ) < (v_0 + 1) * (3/2)^T ↔ x_0 ≤ v_0`.
   - `meet_in_the_middle_divisibility`, `meet_in_the_middle_iff`, `meet_in_the_middle_seed_eq`:
     exact bidirectional meet-in-the-middle equivalence `L₁ = R₂ ⇒ 2^(T₁+T₂) ∣ 3^(T₁+T₂)*x₁ + (3^T₂*C₁ + 2^T₁*C₂)`
     and dual-seed equality `x_0(past · future) = x_0(past)`.

3. **Section 3 — Generalized Degree-`d` Module #55 Contrapositive Collapse &
   Quadratic Discriminant Non-Vanishing Certificate (Round 42A):**
   - `clearedEval`, `degreeDRemainder`, `abs_degreeDRemainder_le`.
   - `two_pow_dvd_collapse_zero`, `degree_d_contrapositive_collapse`:
     `2^V ∣ N` and `|N| < 2^V` (or `∑ |q_j| |3 y_0|^j < 2^V`) forces `N = 0`.
   - `quadratic_vanishing_discriminant_eq_sq`, `degreeDRemainder_two_eq`,
     `quadratic_degree2_contrapositive_obstruction`:
     `a * (-3 * y_0)^2 + b * (-3 * y_0) + c = 0 ⇒ b^2 - 4 * a * c = (b - 6 * a * y_0)^2`,
     and non-square discriminant forces `2^V ≤ ∑ |q_j| |3 y_0|^j` for all `y_0 : ℤ`.
   - `quadratic_non_square_discriminant_nonvanishing`,
     `quadratic_neg_discriminant_nonvanishing`,
     `quadratic_mod_non_residue_discriminant_nonvanishing`,
     `quadratic_mod3_eq2_discriminant_nonvanishing`,
     `quadratic_mod5_non_residue_discriminant_nonvanishing`,
     `quadratic_witness_mod3_nonvanishing`, `quadratic_witness_mod5_nonvanishing`:
     universal non-vanishing for all `y_0 : ℤ` simultaneously, with concrete kernel-verified witnesses.

4. **Section 4 — Exact Base-3 1-Step Digit-Sum & Carry-Polynomial Identity (Round 41C):**
   - `base3_eval_three`, `base3_carry_poly_dvd`, `base3_carry_poly_exists_unique`:
     `(3 - Y) ∣ (2 * Q_{t+1}(Y) - Y * Q_t(Y) - ε)` in `ℤ[Y]`.
   - `base3_digit_sum_identity`, `base3_canonical_digit_sum_identity`:
     `2 * Q_{t+1}(1) - Q_t(1) = 2 * C(1) + ε` and `2 * s_3(y_{t+1}) - s_3(y_t) = 2 * C(1) + ε`.
   - `base3_eval_two_identity`, `base3_eval_two_mono_of_carry_nonneg`:
     `2 * Q_{t+1}(2) - 2 * Q_t(2) = C(2) + ε`, hence `Q_t(2) ≤ Q_{t+1}(2)` when `0 ≤ C(2)`.
   - `base3Poly`, `base3Poly_eval_three`, `base3Poly_eval_one`,
     `base3_canonical_carry_coeff_mem_zero_one`, `base3_canonical_eval_two_mono`:
     canonical `Nat.digits 3` carries lie automatically in `{0, 1}`, giving unconditional
     monotonicity `(base3Poly y_t).eval 2 ≤ (base3Poly y_{t+1}).eval 2`.
-/

namespace PigeonholeComplexityDualityAndDegreeDCollapse

/-! ## Section 1: 5-Line Pigeonhole Multi-Visit Block-Complexity Floor -/

/-- Exact integer carry sequence `C(t)` in `2^t * y_t = 3^t * y_0 + C(t)`. -/
def orbitCarry (ε : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => 3 * orbitCarry ε t + 2 ^ t * ε t

/-- Any positive-integer `{0,1}`-bit orbit `2 y_{t+1} = 3 y_t + ε_t` with `y_0 ≥ 1`
is strictly increasing. -/
theorem orbit_strictMono {y ε : ℕ → ℕ}
    (hy0 : 1 ≤ y 0)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) :
    StrictMono y := by
  have hstep : ∀ t, 1 ≤ y t ∧ y t < y (t + 1) := by
    intro t
    induction t with
    | zero =>
      have h0 := hrec 0
      omega
    | succ t ih =>
      have ht := hrec (t + 1)
      omega
  exact strictMono_nat_of_lt_succ (fun t => (hstep t).2)

/-- Exact identity `2^t * y_t = 3^t * y_0 + orbitCarry ε t`. -/
theorem orbit_two_pow_mul_eq {y ε : ℕ → ℕ}
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) (t : ℕ) :
    2 ^ t * y t = 3 ^ t * y 0 + orbitCarry ε t := by
  induction t with
  | zero => simp [orbitCarry]
  | succ t ih =>
    calc
      2 ^ (t + 1) * y (t + 1)
          = 2 ^ t * (2 * y (t + 1)) := by ring
      _ = 2 ^ t * (3 * y t + ε t) := by rw [hrec t]
      _ = 3 * (2 ^ t * y t) + 2 ^ t * ε t := by ring
      _ = 3 * (3 ^ t * y 0 + orbitCarry ε t) + 2 ^ t * ε t := by rw [ih]
      _ = 3 ^ (t + 1) * y 0 + orbitCarry ε (t + 1) := by
          simp only [orbitCarry]
          ring

/-- Sharp carry bound `orbitCarry ε t + 2^t ≤ 3^t` for all `ε : ℕ → ℕ` with `ε t ≤ 1`. -/
theorem orbitCarry_add_two_pow_le {ε : ℕ → ℕ}
    (hε : ∀ t, ε t ≤ 1) (t : ℕ) :
    orbitCarry ε t + 2 ^ t ≤ 3 ^ t := by
  induction t with
  | zero => simp [orbitCarry]
  | succ t ih =>
    have hεt : ε t ≤ 1 := hε t
    have hmul : 2 ^ t * ε t ≤ 2 ^ t := by
      calc 2 ^ t * ε t ≤ 2 ^ t * 1 := Nat.mul_le_mul_left _ hεt
        _ = 2 ^ t := Nat.mul_one _
    calc
      orbitCarry ε (t + 1) + 2 ^ (t + 1)
          = 3 * orbitCarry ε t + 2 ^ t * ε t + 2 * 2 ^ t := by
              simp only [orbitCarry]
              ring
      _ ≤ 3 * orbitCarry ε t + 2 ^ t + 2 * 2 ^ t := by omega
      _ = 3 * (orbitCarry ε t + 2 ^ t) := by ring
      _ ≤ 3 * 3 ^ t := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (t + 1) := by ring

/-- Exact integer upper bound `2^t * y_t < 3^t * (y_0 + 1)` for all `t`. -/
theorem orbit_two_pow_mul_lt {y ε : ℕ → ℕ}
    (hε : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) (t : ℕ) :
    2 ^ t * y t < 3 ^ t * (y 0 + 1) := by
  have heq := orbit_two_pow_mul_eq hrec t
  have hcarry := orbitCarry_add_two_pow_le hε t
  have h2pos : 0 < 2 ^ t := by positivity
  have hclt : orbitCarry ε t < 3 ^ t := by omega
  calc
    2 ^ t * y t = 3 ^ t * y 0 + orbitCarry ε t := heq
    _ < 3 ^ t * y 0 + 3 ^ t := Nat.add_lt_add_left hclt _
    _ = 3 ^ t * (y 0 + 1) := by ring

/-- If two visit times `t₁ < t₂` agree on the next `S` bits `ε(t₁ + s) = ε(t₂ + s)`
for `0 ≤ s < S`, then `2^S ∣ (y t₂ - y t₁)`. -/
theorem orbit_agreement_two_pow_dvd {y ε : ℕ → ℕ}
    (hy0 : 1 ≤ y 0)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    {t₁ t₂ S : ℕ} (ht : t₁ < t₂)
    (hagree : ∀ s < S, ε (t₁ + s) = ε (t₂ + s)) :
    2 ^ S ∣ (y t₂ - y t₁) := by
  have hmono : StrictMono y := orbit_strictMono hy0 hrec
  have hrel : ∀ s ≤ S, 2 ^ s * (y (t₂ + s) - y (t₁ + s)) = 3 ^ s * (y t₂ - y t₁) := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      have hs' : s < S := Nat.lt_of_succ_le hs
      have h1 := hrec (t₁ + s)
      have h2 := hrec (t₂ + s)
      have heqε : ε (t₁ + s) = ε (t₂ + s) := hagree s hs'
      have hlt_s : y (t₁ + s) < y (t₂ + s) := hmono (by omega)
      have hlt_s1 : y (t₁ + s + 1) < y (t₂ + s + 1) := hmono (by omega)
      have hdiff : 2 * (y (t₂ + (s + 1)) - y (t₁ + (s + 1))) = 3 * (y (t₂ + s) - y (t₁ + s)) := by
        have h1' : 2 * y (t₁ + (s + 1)) = 3 * y (t₁ + s) + ε (t₁ + s) := by
          simpa [Nat.add_assoc] using h1
        have h2' : 2 * y (t₂ + (s + 1)) = 3 * y (t₂ + s) + ε (t₂ + s) := by
          simpa [Nat.add_assoc] using h2
        omega
      calc
        2 ^ (s + 1) * (y (t₂ + (s + 1)) - y (t₁ + (s + 1)))
            = 2 ^ s * (2 * (y (t₂ + (s + 1)) - y (t₁ + (s + 1)))) := by ring
        _ = 2 ^ s * (3 * (y (t₂ + s) - y (t₁ + s))) := by rw [hdiff]
        _ = 3 * (2 ^ s * (y (t₂ + s) - y (t₁ + s))) := by ring
        _ = 3 * (3 ^ s * (y t₂ - y t₁)) := by rw [ih (Nat.le_of_lt hs')]
        _ = 3 ^ (s + 1) * (y t₂ - y t₁) := by ring
  have hS := hrel S le_rfl
  have hdvd : 2 ^ S ∣ 3 ^ S * (y t₂ - y t₁) := ⟨y (t₂ + S) - y (t₁ + S), hS.symm⟩
  have hcop : Nat.Coprime (2 ^ S) (3 ^ S) := (by decide : Nat.Coprime 2 3).pow S S
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Exact integer Pigeonhole Multi-Visit Exponential Bound:
if `t₁ < t₂` agree on the next `S` bits, then `2^(S + t₂) < 3^t₂ * (y 0 + 1)`. -/
theorem orbit_agreement_exponential_bound {y ε : ℕ → ℕ}
    (hy0 : 1 ≤ y 0)
    (hε : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    {t₁ t₂ S : ℕ} (ht : t₁ < t₂)
    (hagree : ∀ s < S, ε (t₁ + s) = ε (t₂ + s)) :
    2 ^ (S + t₂) < 3 ^ t₂ * (y 0 + 1) := by
  have hmono : StrictMono y := orbit_strictMono hy0 hrec
  have hy1_pos : 0 < y t₁ := lt_of_lt_of_le (by omega) (hmono.monotone (Nat.zero_le t₁))
  have hy_lt : y t₁ < y t₂ := hmono ht
  have hdiff_pos : 0 < y t₂ - y t₁ := Nat.sub_pos_of_lt hy_lt
  have hdiff_lt : y t₂ - y t₁ < y t₂ := Nat.sub_lt (lt_trans hy1_pos hy_lt) hy1_pos
  have hdvd : 2 ^ S ∣ (y t₂ - y t₁) := orbit_agreement_two_pow_dvd hy0 hrec ht hagree
  have hle : 2 ^ S ≤ y t₂ - y t₁ := Nat.le_of_dvd hdiff_pos hdvd
  have hlt_y : 2 ^ S < y t₂ := lt_of_le_of_lt hle hdiff_lt
  have hupper := orbit_two_pow_mul_lt hε hrec t₂
  calc
    2 ^ (S + t₂) = 2 ^ t₂ * 2 ^ S := by rw [pow_add, mul_comm]
    _ < 2 ^ t₂ * y t₂ := Nat.mul_lt_mul_of_pos_left hlt_y (by positivity)
    _ < 3 ^ t₂ * (y 0 + 1) := hupper

/-- Monotonicity of the exponential bound in `t₂`: replacing `t₂` by any `M ≥ t₂`
gives `2^(S + M) < 3^M * (y 0 + 1)`. -/
theorem orbit_agreement_exponential_bound_of_le {S t₂ M y0 : ℕ}
    (h : 2 ^ (S + t₂) < 3 ^ t₂ * (y0 + 1)) (hM : t₂ ≤ M) :
    2 ^ (S + M) < 3 ^ M * (y0 + 1) := by
  have hpow_le : 2 ^ (M - t₂) ≤ 3 ^ (M - t₂) := Nat.pow_le_pow_left (by omega) (M - t₂)
  have h2pos : 0 < 2 ^ (M - t₂) := by positivity
  calc
    2 ^ (S + M) = 2 ^ (S + t₂) * 2 ^ (M - t₂) := by
      rw [← pow_add]
      congr 1
      omega
    _ < (3 ^ t₂ * (y0 + 1)) * 2 ^ (M - t₂) := Nat.mul_lt_mul_of_pos_right h h2pos
    _ ≤ (3 ^ t₂ * (y0 + 1)) * 3 ^ (M - t₂) := Nat.mul_le_mul_left _ hpow_le
    _ = 3 ^ M * (y0 + 1) := by
      calc
        3 ^ t₂ * (y0 + 1) * 3 ^ (M - t₂) = (3 ^ t₂ * 3 ^ (M - t₂)) * (y0 + 1) := by ring
        _ = 3 ^ (t₂ + (M - t₂)) * (y0 + 1) := by rw [← pow_add]
        _ = 3 ^ M * (y0 + 1) := by rw [Nat.add_sub_of_le hM]

/-- `{K, K+1}` visit structure for entry times `v : ℕ → ℕ` into `C_{K-1}`:
- `v 0 ≤ K`,
- consecutive entry times differ by `K` or `K + 1`,
- for `t ≥ v 0`, `ε t = 0 ↔ ∃ n, t = v n + (K - 1)` (the `K - 1` ones of `C_{K-1}`
  followed by a `0`). -/
structure IsKK1VisitSeq (K : ℕ) (ε v : ℕ → ℕ) : Prop where
  hK : 1 ≤ K
  hv0 : v 0 ≤ K
  hgap : ∀ n, v (n + 1) = v n + K ∨ v (n + 1) = v n + (K + 1)
  hzero : ∀ t, v 0 ≤ t → (ε t = 0 ↔ ∃ n, t = v n + (K - 1))

/-- Length-`B` gap subword starting at visit `n`. -/
def gapSubword (v : ℕ → ℕ) (B n : ℕ) : Fin B → ℕ :=
  fun j => v (n + j.1 + 1) - v (n + j.1)

/-- Non-vacuity witness: for every `K ≥ 1` (including `K = 1`), the periodic gap-`K`
sequence `v n = n * K` with `ε t = if t % K = K - 1 then 0 else 1` satisfies
`IsKK1VisitSeq K ε v`. -/
theorem IsKK1VisitSeq.periodic_witness {K : ℕ} (hK : 1 ≤ K) :
    IsKK1VisitSeq K (fun t => if t % K = K - 1 then 0 else 1) (fun n => n * K) where
  hK := hK
  hv0 := by simp
  hgap := fun n => Or.inl (by ring)
  hzero := by
    intro t _
    constructor
    · intro h
      have hmod : t % K = K - 1 := by
        by_contra hne
        simp [hne] at h
      refine ⟨t / K, ?_⟩
      have hdiv := Nat.div_add_mod t K
      rw [hmod, Nat.mul_comm] at hdiv
      omega
    · rintro ⟨n, rfl⟩
      have hmod : (n * K + (K - 1)) % K = K - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp [hmod]

/-- Upper bound `v n ≤ K + n * (K + 1)` for a `{K, K+1}` visit sequence. -/
theorem IsKK1VisitSeq.visit_le {K : ℕ} {ε v : ℕ → ℕ} (hv : IsKK1VisitSeq K ε v) (n : ℕ) :
    v n ≤ K + n * (K + 1) := by
  induction n with
  | zero => simpa using hv.hv0
  | succ n ih =>
    rcases hv.hgap n with h | h <;> linarith

/-- Lower bound on `B` consecutive gaps: `v n + B * K ≤ v (n + B)`. -/
theorem IsKK1VisitSeq.visit_add_ge {K : ℕ} {ε v : ℕ → ℕ} (hv : IsKK1VisitSeq K ε v) (n B : ℕ) :
    v n + B * K ≤ v (n + B) := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hstep := hv.hgap (n + B)
    rw [show n + (B + 1) = (n + B) + 1 by omega]
    rcases hstep with h | h <;> nlinarith

/-- Strict monotonicity of visit times `v`. -/
theorem IsKK1VisitSeq.strictMono {K : ℕ} {ε v : ℕ → ℕ} (hv : IsKK1VisitSeq K ε v) :
    StrictMono v := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hK := hv.hK
  rcases hv.hgap n with h | h <;> omega

/-- If two visits `n₁ < n₂` share the same next `B` gaps, then `ε` agrees on at least
`(B + 2) * K - 1` consecutive steps starting at `v n₁` and `v n₂`. -/
theorem IsKK1VisitSeq.agree_of_same_gapSubword {K : ℕ} {ε v : ℕ → ℕ}
    (hv : IsKK1VisitSeq K ε v) (hε : ∀ t, ε t ≤ 1)
    {B n₁ n₂ : ℕ} (hsub : gapSubword v B n₁ = gapSubword v B n₂) :
    ∀ s < (B + 2) * K - 1, ε (v n₁ + s) = ε (v n₂ + s) := by
  have hK := hv.hK
  have hmono := hv.strictMono
  have hshift : ∀ j ≤ B, v (n₁ + j) - v n₁ = v (n₂ + j) - v n₂ := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < B := Nat.lt_of_succ_le hj
      have hgap_eq : v (n₁ + j + 1) - v (n₁ + j) = v (n₂ + j + 1) - v (n₂ + j) :=
        congrFun hsub ⟨j, hj'⟩
      have h1 : v n₁ ≤ v (n₁ + j) := hmono.monotone (by omega)
      have h2 : v n₂ ≤ v (n₂ + j) := hmono.monotone (by omega)
      have h1' : v (n₁ + j) ≤ v (n₁ + j + 1) := hmono.monotone (by omega)
      have h2' : v (n₂ + j) ≤ v (n₂ + j + 1) := hmono.monotone (by omega)
      have hih := ih (Nat.le_of_lt hj')
      rw [show n₁ + (j + 1) = n₁ + j + 1 by omega, show n₂ + (j + 1) = n₂ + j + 1 by omega]
      omega
  set L : ℕ := v (n₁ + B) - v n₁ with hL_def
  have hL_eq : v (n₂ + B) - v n₂ = L := (hshift B le_rfl).symm
  have hL_ge : B * K ≤ L := by
    have := hv.visit_add_ge n₁ B
    omega
  intro s hs
  have hs_lt : s < L + 2 * K - 1 := by
    have : (B + 2) * K - 1 ≤ L + 2 * K - 1 := by
      have : (B + 2) * K = B * K + 2 * K := by ring
      omega
    omega
  have hv0_le1 : v 0 ≤ v n₁ + s := le_trans (hmono.monotone (Nat.zero_le n₁)) (Nat.le_add_right _ _)
  have hv0_le2 : v 0 ≤ v n₂ + s := le_trans (hmono.monotone (Nat.zero_le n₂)) (Nat.le_add_right _ _)
  -- Show ε (v n₁ + s) = 0 ↔ ε (v n₂ + s) = 0
  have hiff : ε (v n₁ + s) = 0 ↔ ε (v n₂ + s) = 0 := by
    rw [hv.hzero _ hv0_le1, hv.hzero _ hv0_le2]
    constructor
    · rintro ⟨m, hm⟩
      have hm_ge : n₁ ≤ m := by
        by_contra hlt
        push Not at hlt
        have hstep : v m + K ≤ v (m + 1) := by
          rcases hv.hgap m with h | h <;> omega
        have hle : v (m + 1) ≤ v n₁ := hmono.monotone hlt
        omega
      have hm_le : m ≤ n₁ + B := by
        by_contra hgt
        push Not at hgt
        have hstep : v (n₁ + B) + K ≤ v (n₁ + B + 1) := by
          rcases hv.hgap (n₁ + B) with h | h <;> omega
        have hle : v (n₁ + B + 1) ≤ v m := hmono.monotone hgt
        have h1 : v n₁ ≤ v (n₁ + B) := hmono.monotone (by omega)
        omega
      set j := m - n₁
      have hjB : j ≤ B := by omega
      have hm_eq : m = n₁ + j := by omega
      rw [hm_eq] at hm
      refine ⟨n₂ + j, ?_⟩
      have hsh := hshift j hjB
      have h1 : v n₁ ≤ v (n₁ + j) := hmono.monotone (by omega)
      have h2 : v n₂ ≤ v (n₂ + j) := hmono.monotone (by omega)
      omega
    · rintro ⟨m, hm⟩
      have hm_ge : n₂ ≤ m := by
        by_contra hlt
        push Not at hlt
        have hstep : v m + K ≤ v (m + 1) := by
          rcases hv.hgap m with h | h <;> omega
        have hle : v (m + 1) ≤ v n₂ := hmono.monotone hlt
        omega
      have hm_le : m ≤ n₂ + B := by
        by_contra hgt
        push Not at hgt
        have hstep : v (n₂ + B) + K ≤ v (n₂ + B + 1) := by
          rcases hv.hgap (n₂ + B) with h | h <;> omega
        have hle : v (n₂ + B + 1) ≤ v m := hmono.monotone hgt
        have h2 : v n₂ ≤ v (n₂ + B) := hmono.monotone (by omega)
        omega
      set j := m - n₂
      have hjB : j ≤ B := by omega
      have hm_eq : m = n₂ + j := by omega
      rw [hm_eq] at hm
      refine ⟨n₁ + j, ?_⟩
      have hsh := hshift j hjB
      have h1 : v n₁ ≤ v (n₁ + j) := hmono.monotone (by omega)
      have h2 : v n₂ ≤ v (n₂ + j) := hmono.monotone (by omega)
      omega
  have hle1 := hε (v n₁ + s)
  have hle2 := hε (v n₂ + s)
  omega

/-- **5-Line Pigeonhole Multi-Visit Block-Complexity Floor (Round 41B):**
If the first `N_B + 1` visits to `C_{K-1}` produce at most `N_B` distinct length-`B`
gap subwords, then there exist visit times `t₁ < t₂ ≤ K + N_B * (K + 1)` satisfying
`2^((B + 2) * K - 1 + t₂) < 3^t₂ * (y 0 + 1)`. -/
theorem pigeonhole_block_complexity_bound {K B N_B : ℕ} {y ε v : ℕ → ℕ}
    (hy0 : 1 ≤ y 0)
    (hε : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hv : IsKK1VisitSeq K ε v)
    (hcomp : ((Finset.range (N_B + 1)).image (gapSubword v B)).card ≤ N_B) :
    ∃ t₁ t₂ : ℕ,
      t₁ < t₂ ∧
      t₂ ≤ K + N_B * (K + 1) ∧
      2 ^ ((B + 2) * K - 1 + t₂) < 3 ^ t₂ * (y 0 + 1) := by
  have hlt_card :
      ((Finset.range (N_B + 1)).image (gapSubword v B)).card <
        (Finset.range (N_B + 1)).card := by
    rw [Finset.card_range]
    omega
  obtain ⟨n₁, hn₁, n₂, hn₂, hne, hsub⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card
      (fun n hn => Finset.mem_image_of_mem (gapSubword v B) hn)
  have hn₁_le : n₁ ≤ N_B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
  have hn₂_le : n₂ ≤ N_B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₂)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨v n₁, v n₂, hv.strictMono hlt, ?_, ?_⟩
    · exact le_trans (hv.visit_le n₂) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn₂_le) K)
    · exact orbit_agreement_exponential_bound hy0 hε hrec (hv.strictMono hlt)
        (hv.agree_of_same_gapSubword hε hsub)
  · refine ⟨v n₂, v n₁, hv.strictMono hgt, ?_, ?_⟩
    · exact le_trans (hv.visit_le n₁) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn₁_le) K)
    · exact orbit_agreement_exponential_bound hy0 hε hrec (hv.strictMono hgt)
        (hv.agree_of_same_gapSubword hε hsub.symm)

/-- Pure-`ℕ` Bernoulli lower bound: for `C ≥ 1` and `n ≥ 1`,
`C^n + n * C^(n - 1) ≤ (C + 1)^n`. -/
private theorem pow_succ_ge_linear (C n : ℕ) (hn : 1 ≤ n) :
    C ^ n + n * C ^ (n - 1) ≤ (C + 1) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_pos m
      have hih := ih hm
      have hmul : (C + 1) * (C ^ (m + 1) + (m + 1) * C ^ m) ≤ (C + 1) ^ (m + 2) := by
        calc
          (C + 1) * (C ^ (m + 1) + (m + 1) * C ^ m)
              ≤ (C + 1) * (C + 1) ^ (m + 1) := Nat.mul_le_mul_left _ hih
          _ = (C + 1) ^ (m + 2) := by ring
      have hexpand :
          C ^ (m + 2) + (m + 2) * C ^ (m + 1) ≤
            (C + 1) * (C ^ (m + 1) + (m + 1) * C ^ m) := by
        have : (C + 1) * (C ^ (m + 1) + (m + 1) * C ^ m) =
            C ^ (m + 2) + (m + 2) * C ^ (m + 1) + (m + 1) * C ^ m := by ring
        omega
      exact le_trans hexpand hmul

/-- Pure-`ℕ` exponential dominance: if `1 ≤ C < A`, then for every `D : ℕ` there exists
`n : ℕ` such that `D * C^n < A^n`. -/
private theorem exists_pow_gt_mul_pow {A C : ℕ} (hC : 1 ≤ C) (hCA : C < A) (D : ℕ) :
    ∃ n : ℕ, D * C ^ n < A ^ n := by
  refine ⟨D * C + 1, ?_⟩
  have h1 : C + 1 ≤ A := hCA
  have hpow : (C + 1) ^ (D * C + 1) ≤ A ^ (D * C + 1) := Nat.pow_le_pow_left h1 _
  have hbern := pow_succ_ge_linear C (D * C + 1) (Nat.succ_pos _)
  have hCpos : 0 < C ^ (D * C) := by positivity
  have hstep : D * C ^ (D * C + 1) < C ^ (D * C + 1) + (D * C + 1) * C ^ (D * C) := by
    have : C ^ (D * C + 1) + (D * C + 1) * C ^ (D * C) =
        D * C ^ (D * C + 1) + C ^ (D * C + 1) + C ^ (D * C) := by ring
    omega
  exact lt_of_lt_of_le hstep (le_trans hbern hpow)

/-- **Sub-Critical Linear Block-Complexity Exclusion (Exact Zero-Log Sharp Threshold):**
No positive-integer `{K, K+1}` orbit can satisfy `q * N_B ≤ p * B + q * r` for all `B`
whenever `3^((K + 1) * p) < 2^(K * q + (K + 1) * p)` (exact zero-log form of
`c = p/q < (K / (K + 1)) * log_{3/2}(2)`). -/
theorem subcritical_linear_complexity_no_positive_orbit
    {K p q r : ℕ} {y ε v : ℕ → ℕ}
    (hq : 1 ≤ q)
    (hcrit : 3 ^ ((K + 1) * p) < 2 ^ (K * q + (K + 1) * p))
    (hy0 : 1 ≤ y 0)
    (hε : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hv : IsKK1VisitSeq K ε v)
    (hlin : ∀ B, ∃ N_B : ℕ,
      q * N_B ≤ p * B + q * r ∧
      ((Finset.range (N_B + 1)).image (gapSubword v B)).card ≤ N_B) :
    False := by
  set A : ℕ := 2 ^ (K * q + (K + 1) * p)
  set C : ℕ := 3 ^ ((K + 1) * p)
  have hCpos : 1 ≤ C := Nat.one_le_pow _ _ (by omega)
  set M0 : ℕ := K + r * (K + 1)
  set D : ℕ := 3 ^ M0 * (y 0 + 1)
  obtain ⟨n, hn⟩ := exists_pow_gt_mul_pow hCpos hcrit D
  obtain ⟨N_B, hNB_le, hcomp⟩ := hlin (q * n)
  have hNB_bound : N_B ≤ p * n + r := by
    have hmul : q * N_B ≤ q * (p * n + r) := by
      calc q * N_B ≤ p * (q * n) + q * r := hNB_le
        _ = q * (p * n + r) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hq
  obtain ⟨t₁, t₂, _, ht₂_le, hbound⟩ :=
    pigeonhole_block_complexity_bound hy0 hε hrec hv hcomp
  set M : ℕ := M0 + n * ((K + 1) * p)
  have ht₂_le_M : t₂ ≤ M := by
    calc
      t₂ ≤ K + N_B * (K + 1) := ht₂_le
      _ ≤ K + (p * n + r) * (K + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hNB_bound) K
      _ = M := by simp only [M, M0]; ring
  have hM_bound := orbit_agreement_exponential_bound_of_le hbound ht₂_le_M
  have hK := hv.hK
  have hexp_ge : n * (K * q + (K + 1) * p) ≤ (q * n + 2) * K - 1 + M := by
    have h2K : 1 ≤ 2 * K := by omega
    have h1 : (q * n + 2) * K = n * (K * q) + 2 * K := by ring
    have h2 : M = M0 + n * ((K + 1) * p) := rfl
    have h3 : n * (K * q + (K + 1) * p) = n * (K * q) + n * ((K + 1) * p) := by ring
    omega
  have hLHS : A ^ n ≤ 2 ^ ((q * n + 2) * K - 1 + M) := by
    calc
      A ^ n = 2 ^ ((K * q + (K + 1) * p) * n) := by rw [← pow_mul]
      _ = 2 ^ (n * (K * q + (K + 1) * p)) := by rw [mul_comm]
      _ ≤ 2 ^ ((q * n + 2) * K - 1 + M) := Nat.pow_le_pow_right (by omega) hexp_ge
  have hRHS : 3 ^ M * (y 0 + 1) = D * C ^ n := by
    calc
      3 ^ M * (y 0 + 1) = 3 ^ (M0 + n * ((K + 1) * p)) * (y 0 + 1) := rfl
      _ = (3 ^ M0 * 3 ^ ((K + 1) * p * n)) * (y 0 + 1) := by rw [pow_add, mul_comm n]
      _ = (3 ^ M0 * (y 0 + 1)) * (3 ^ ((K + 1) * p)) ^ n := by rw [pow_mul]; ring
      _ = D * C ^ n := rfl
  omega

/-- Stronger-hypothesis zero-log exponential corollary: if `3^((K + 1) * p) < 2^(K * q)`,
then no positive-integer `{K, K+1}` orbit has linear complexity `q * N_B ≤ p * B + q * r`. -/
theorem subcritical_strong_exp_no_positive_orbit
    {K p q r : ℕ} {y ε v : ℕ → ℕ}
    (hq : 1 ≤ q)
    (hcrit : 3 ^ ((K + 1) * p) < 2 ^ (K * q))
    (hy0 : 1 ≤ y 0)
    (hε : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hv : IsKK1VisitSeq K ε v)
    (hlin : ∀ B, ∃ N_B : ℕ,
      q * N_B ≤ p * B + q * r ∧
      ((Finset.range (N_B + 1)).image (gapSubword v B)).card ≤ N_B) :
    False := by
  have hcrit' : 3 ^ ((K + 1) * p) < 2 ^ (K * q + (K + 1) * p) :=
    lt_of_lt_of_le hcrit (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  exact subcritical_linear_complexity_no_positive_orbit hq hcrit' hy0 hε hrec hv hlin

/-- Concrete Sturmian complexity (`N_B = B + 1`) exclusion for all `K ≥ 2`
(in particular for all `K ≥ 3`). -/
theorem sturmian_complexity_no_positive_orbit
    {K : ℕ} {y ε v : ℕ → ℕ}
    (hK : 2 ≤ K)
    (hy0 : 1 ≤ y 0)
    (hε : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hv : IsKK1VisitSeq K ε v)
    (hsturm : ∀ B, ((Finset.range (B + 2)).image (gapSubword v B)).card ≤ B + 1) :
    False := by
  have hcrit : 3 ^ ((K + 1) * 1) < 2 ^ (K * 1 + (K + 1) * 1) := by
    have haux : ∀ k, 2 ≤ k → 3 ^ (k + 1) < 2 ^ (2 * k + 1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ m _ ih =>
        calc
          3 ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) := by ring
          _ < 3 * 2 ^ (2 * m + 1) := Nat.mul_lt_mul_of_pos_left ih (by omega)
          _ ≤ 4 * 2 ^ (2 * m + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (2 * (m + 1) + 1) := by ring
    simpa [mul_one, show K + (K + 1) = 2 * K + 1 by omega] using haux K hK
  exact subcritical_linear_complexity_no_positive_orbit (p := 1) (q := 1) (r := 1)
    le_rfl hcrit hy0 hε hrec hv (fun B => ⟨B + 1, by omega, hsturm B⟩)


/-! ## Section 2: Exact Sharp Duality Identity (Round 42B) -/

/-- Existence and uniqueness of the dual seed `x_0 < 2^T` such that `2^T ∣ 3^T * x_0 + C`. -/
theorem exists_unique_dual_seed (T C : ℕ) :
    ∃! x0 : ℕ, x0 < 2 ^ T ∧ 2 ^ T ∣ 3 ^ T * x0 + C := by
  have h2pos : 0 < 2 ^ T := by positivity
  have hcop : Nat.Coprime (3 ^ T) (2 ^ T) := (by decide : Nat.Coprime 3 2).pow T T
  -- Construct inverse of 3^T mod 2^T via ZMod
  let u : ℕ := (Nat.gcdA (3 ^ T) (2 ^ T) % (2 ^ T : ℤ)).toNat
  have hu_mod : (3 ^ T * u) % 2 ^ T = 1 % 2 ^ T := by
    have hbez : (Nat.gcd (3 ^ T) (2 ^ T) : ℤ) =
        (3 ^ T : ℤ) * Nat.gcdA (3 ^ T) (2 ^ T) + (2 ^ T : ℤ) * Nat.gcdB (3 ^ T) (2 ^ T) :=
      Nat.gcd_eq_gcd_ab (3 ^ T) (2 ^ T)
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have h2posZ : (0 : ℤ) < (2 ^ T : ℤ) := by positivity
    have hnonneg : 0 ≤ Nat.gcdA (3 ^ T) (2 ^ T) % (2 ^ T : ℤ) :=
      Int.emod_nonneg _ (ne_of_gt h2posZ)
    have hu_cast : (u : ℤ) = Nat.gcdA (3 ^ T) (2 ^ T) % (2 ^ T : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    have hmodZ : ((3 ^ T * u : ℕ) : ℤ) % (2 ^ T : ℤ) = (1 : ℤ) % (2 ^ T : ℤ) := by
      push_cast
      rw [hu_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have h1 : (3 ^ T : ℤ) * Nat.gcdA (3 ^ T) (2 ^ T) =
          1 + (2 ^ T : ℤ) * (-Nat.gcdB (3 ^ T) (2 ^ T)) := by linarith
      rw [h1, Int.add_mul_emod_self_left]
    exact_mod_cast hmodZ
  let x0 : ℕ := (u * (2 ^ T - C % 2 ^ T)) % 2 ^ T
  have hx0_lt : x0 < 2 ^ T := Nat.mod_lt _ h2pos
  have hx0_dvd : 2 ^ T ∣ 3 ^ T * x0 + C := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hCmod_lt : C % 2 ^ T < 2 ^ T := Nat.mod_lt C h2pos
    calc
      (3 ^ T * x0 + C) % 2 ^ T
          = ((3 ^ T * x0) % 2 ^ T + C % 2 ^ T) % 2 ^ T := Nat.add_mod _ _ _
      _ = ((3 ^ T * (u * (2 ^ T - C % 2 ^ T))) % 2 ^ T + C % 2 ^ T) % 2 ^ T := by
            simp only [x0, Nat.mul_mod_mod]
      _ = ((((3 ^ T * u) % 2 ^ T) * ((2 ^ T - C % 2 ^ T) % 2 ^ T)) % 2 ^ T + C % 2 ^ T) % 2 ^ T := by
            rw [← mul_assoc, Nat.mul_mod]
      _ = (((1 % 2 ^ T) * ((2 ^ T - C % 2 ^ T) % 2 ^ T)) % 2 ^ T + C % 2 ^ T) % 2 ^ T := by
            rw [hu_mod]
      _ = ((2 ^ T - C % 2 ^ T) % 2 ^ T + C % 2 ^ T) % 2 ^ T := by
            rw [← Nat.mul_mod, one_mul]
      _ = ((2 ^ T - C % 2 ^ T) + C % 2 ^ T) % 2 ^ T := by
            rw [Nat.mod_add_mod]
      _ = (2 ^ T) % 2 ^ T := by rw [Nat.sub_add_cancel (le_of_lt hCmod_lt)]
      _ = 0 := Nat.mod_self _
  refine ⟨x0, ⟨hx0_lt, hx0_dvd⟩, ?_⟩
  · -- Uniqueness
    intro x' ⟨hx'_lt, hx'_dvd⟩
    have hcop' : Nat.Coprime (2 ^ T) (3 ^ T) := hcop.symm
    rcases le_total x0 x' with hle | hle
    · have hsub_dvd : 2 ^ T ∣ 3 ^ T * (x' - x0) := by
        have h1 : (3 ^ T * x' + C) - (3 ^ T * x0 + C) = 3 ^ T * (x' - x0) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [← h1]
        exact Nat.dvd_sub hx'_dvd hx0_dvd
      have hdvd_diff : 2 ^ T ∣ x' - x0 := hcop'.dvd_of_dvd_mul_left hsub_dvd
      have hdiff_lt : x' - x0 < 2 ^ T := by omega
      have hdiff_eq : x' - x0 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hdiff_lt
      omega
    · have hsub_dvd : 2 ^ T ∣ 3 ^ T * (x0 - x') := by
        have h1 : (3 ^ T * x0 + C) - (3 ^ T * x' + C) = 3 ^ T * (x0 - x') := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [← h1]
        exact Nat.dvd_sub hx0_dvd hx'_dvd
      have hdvd_diff : 2 ^ T ∣ x0 - x' := hcop'.dvd_of_dvd_mul_left hsub_dvd
      have hdiff_lt : x0 - x' < 2 ^ T := by omega
      have hdiff_eq : x0 - x' = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hdiff_lt
      omega

/-- Exact bounds and modular congruence for the dual lift `L = (3^T * x_0 + C) / 2^T`:
`0 < L < 3^T`, `2^T * L = 3^T * x_0 + C`, and `2^T * L ≡ C [MOD 3^T]`. -/
theorem dual_lift_bounds_and_mod {T C x0 : ℕ}
    (hC_pos : 0 < C) (hC_lt : C < 3 ^ T)
    (hx0_lt : x0 < 2 ^ T) (hdvd : 2 ^ T ∣ 3 ^ T * x0 + C) :
    let L := (3 ^ T * x0 + C) / 2 ^ T
    0 < L ∧ L < 3 ^ T ∧ 2 ^ T * L = 3 ^ T * x0 + C ∧ 2 ^ T * L ≡ C [MOD 3 ^ T] := by
  intro L
  have hmul : 2 ^ T * L = 3 ^ T * x0 + C := Nat.mul_div_cancel' hdvd
  have hL_pos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := Nat.eq_zero_of_not_pos h0
    rw [hL0, mul_zero] at hmul
    omega
  have hL_lt : L < 3 ^ T := by
    have h2L_lt : 2 ^ T * L < 2 ^ T * 3 ^ T := by
      calc
        2 ^ T * L = 3 ^ T * x0 + C := hmul
        _ < 3 ^ T * x0 + 3 ^ T := Nat.add_lt_add_left hC_lt _
        _ = 3 ^ T * (x0 + 1) := by ring
        _ ≤ 3 ^ T * 2 ^ T := Nat.mul_le_mul_left _ hx0_lt
        _ = 2 ^ T * 3 ^ T := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left h2L_lt
  have hmod : 2 ^ T * L ≡ C [MOD 3 ^ T] := by
    change (2 ^ T * L) % 3 ^ T = C % 3 ^ T
    rw [hmul, Nat.mul_add_mod]
  exact ⟨hL_pos, hL_lt, hmul, hmod⟩

/-- Uniqueness of `L` in `[0, 3^T)` solving `2^T * L ≡ C [MOD 3^T]`. -/
theorem dual_lift_unique {T C L L' : ℕ}
    (hL_lt : L < 3 ^ T) (hL'_lt : L' < 3 ^ T)
    (hL_mod : 2 ^ T * L ≡ C [MOD 3 ^ T])
    (hL'_mod : 2 ^ T * L' ≡ C [MOD 3 ^ T]) :
    L' = L := by
  have heq_mod : 2 ^ T * L' ≡ 2 ^ T * L [MOD 3 ^ T] := hL'_mod.trans hL_mod.symm
  have hcop : Nat.Coprime (2 ^ T) (3 ^ T) := (by decide : Nat.Coprime 2 3).pow T T
  have hLL' : L' ≡ L [MOD 3 ^ T] := Nat.ModEq.cancel_left_of_coprime hcop.symm heq_mod
  change L' % 3 ^ T = L % 3 ^ T at hLL'
  rwa [Nat.mod_eq_of_lt hL'_lt, Nat.mod_eq_of_lt hL_lt] at hLL'

/-- **Exact Sharp Duality Rational Identity:**
`(L : ℚ) / 3^T = (x_0 : ℚ) / 2^T + (C : ℚ) / (2^T * 3^T)`. -/
theorem sharp_duality_rat_identity {T C x0 L : ℕ}
    (hmul : 2 ^ T * L = 3 ^ T * x0 + C) :
    (L : ℚ) / (3 : ℚ) ^ T =
      (x0 : ℚ) / (2 : ℚ) ^ T + (C : ℚ) / ((2 : ℚ) ^ T * (3 : ℚ) ^ T) := by
  have h2ne : (2 : ℚ) ^ T ≠ 0 := by positivity
  have h3ne : (3 : ℚ) ^ T ≠ 0 := by positivity
  have hmulQ : (2 : ℚ) ^ T * (L : ℚ) = (3 : ℚ) ^ T * (x0 : ℚ) + (C : ℚ) := by
    exact_mod_cast hmul
  field_simp [h2ne, h3ne]
  linarith

/-- **Exact Target-Window Equivalence (`ℕ` form):**
`L * 2^T < (v_0 + 1) * 3^T ↔ x_0 ≤ v_0`. -/
theorem sharp_duality_target_window_iff {T C x0 L : ℕ} (v0 : ℕ)
    (hC_pos : 0 < C) (hC_lt : C < 3 ^ T)
    (hmul : 2 ^ T * L = 3 ^ T * x0 + C) :
    L * 2 ^ T < (v0 + 1) * 3 ^ T ↔ x0 ≤ v0 := by
  have hL2 : L * 2 ^ T = 3 ^ T * x0 + C := by linarith
  rw [hL2]
  constructor
  · intro hlt
    have hlt' : x0 * 3 ^ T < (v0 + 1) * 3 ^ T := by nlinarith
    have hx_lt : x0 < v0 + 1 := Nat.lt_of_mul_lt_mul_right hlt'
    omega
  · intro hle
    calc
      3 ^ T * x0 + C < 3 ^ T * x0 + 3 ^ T := Nat.add_lt_add_left hC_lt _
      _ = (x0 + 1) * 3 ^ T := by ring
      _ ≤ (v0 + 1) * 3 ^ T := Nat.mul_le_mul_right _ (Nat.add_le_add_right hle 1)

/-- **Exact Target-Window Equivalence (`ℚ` form):**
`(L : ℚ) < (v_0 + 1) * (3 / 2)^T ↔ x_0 ≤ v_0`. -/
theorem sharp_duality_target_window_rat_iff {T C x0 L : ℕ} (v0 : ℕ)
    (hC_pos : 0 < C) (hC_lt : C < 3 ^ T)
    (hmul : 2 ^ T * L = 3 ^ T * x0 + C) :
    (L : ℚ) < ((v0 : ℚ) + 1) * (3 / 2 : ℚ) ^ T ↔ x0 ≤ v0 := by
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ T := by positivity
  rw [div_pow, mul_div_assoc', lt_div_iff₀ h2pos]
  have hcast :
      (L : ℚ) * (2 : ℚ) ^ T < ((v0 : ℚ) + 1) * (3 : ℚ) ^ T ↔
        L * 2 ^ T < (v0 + 1) * 3 ^ T := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  exact sharp_duality_target_window_iff v0 hC_pos hC_lt hmul

/-- **Exact Bidirectional Meet-in-the-Middle Divisibility:**
for past `(T₁, C₁, x₁, L₁)` with `2^T₁ * L₁ = 3^T₁ * x₁ + C₁` and future `(T₂, C₂, R₂)`
with `2^T₂ ∣ 3^T₂ * R₂ + C₂`, matching `L₁ = R₂` forces
`2^(T₁ + T₂) ∣ 3^(T₁ + T₂) * x₁ + (3^T₂ * C₁ + 2^T₁ * C₂)`. -/
theorem meet_in_the_middle_divisibility {T₁ T₂ C₁ C₂ x₁ L₁ R₂ : ℕ}
    (hpast : 2 ^ T₁ * L₁ = 3 ^ T₁ * x₁ + C₁)
    (hfut : 2 ^ T₂ ∣ 3 ^ T₂ * R₂ + C₂)
    (hmatch : L₁ = R₂) :
    2 ^ (T₁ + T₂) ∣ 3 ^ (T₁ + T₂) * x₁ + (3 ^ T₂ * C₁ + 2 ^ T₁ * C₂) := by
  rcases hfut with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  calc
    3 ^ (T₁ + T₂) * x₁ + (3 ^ T₂ * C₁ + 2 ^ T₁ * C₂)
        = 3 ^ T₂ * (3 ^ T₁ * x₁ + C₁) + 2 ^ T₁ * C₂ := by rw [pow_add]; ring
    _ = 3 ^ T₂ * (2 ^ T₁ * L₁) + 2 ^ T₁ * C₂ := by rw [← hpast]
    _ = 2 ^ T₁ * (3 ^ T₂ * R₂ + C₂) := by rw [hmatch]; ring
    _ = 2 ^ T₁ * (2 ^ T₂ * M) := by rw [hM]
    _ = 2 ^ (T₁ + T₂) * M := by rw [pow_add]; ring

/-- **Exact Bidirectional Meet-in-the-Middle Equivalence:**
given `2^T₁ * L₁ = 3^T₁ * x₁ + C₁`, divisibility on the concatenated word
`2^(T₁ + T₂) ∣ 3^(T₁ + T₂) * x₁ + (3^T₂ * C₁ + 2^T₁ * C₂)` holds if and only if
`2^T₂ ∣ 3^T₂ * L₁ + C₂`. -/
theorem meet_in_the_middle_iff {T₁ T₂ C₁ C₂ x₁ L₁ : ℕ}
    (hpast : 2 ^ T₁ * L₁ = 3 ^ T₁ * x₁ + C₁) :
    2 ^ (T₁ + T₂) ∣ 3 ^ (T₁ + T₂) * x₁ + (3 ^ T₂ * C₁ + 2 ^ T₁ * C₂) ↔
      2 ^ T₂ ∣ 3 ^ T₂ * L₁ + C₂ := by
  have hid :
      3 ^ (T₁ + T₂) * x₁ + (3 ^ T₂ * C₁ + 2 ^ T₁ * C₂) =
        2 ^ T₁ * (3 ^ T₂ * L₁ + C₂) := by
    calc
      3 ^ (T₁ + T₂) * x₁ + (3 ^ T₂ * C₁ + 2 ^ T₁ * C₂)
          = 3 ^ T₂ * (3 ^ T₁ * x₁ + C₁) + 2 ^ T₁ * C₂ := by rw [pow_add]; ring
      _ = 3 ^ T₂ * (2 ^ T₁ * L₁) + 2 ^ T₁ * C₂ := by rw [← hpast]
      _ = 2 ^ T₁ * (3 ^ T₂ * L₁ + C₂) := by ring
  rw [hid, pow_add]
  exact mul_dvd_mul_iff_left (by positivity : 2 ^ T₁ ≠ 0)

/-- **Meet-in-the-Middle Dual-Seed Equality (`x_0(past · future) = x_0(past)`):**
if `x₁ < 2^T₁` has past lift `L₁` matching future seed `R₂`, then the unique dual seed
`x₁₂ < 2^(T₁ + T₂)` of the concatenated word `(T₁ + T₂, 3^T₂ * C₁ + 2^T₁ * C₂)` equals `x₁`. -/
theorem meet_in_the_middle_seed_eq {T₁ T₂ C₁ C₂ x₁ L₁ R₂ x₁₂ : ℕ}
    (hx₁_lt : x₁ < 2 ^ T₁)
    (hpast : 2 ^ T₁ * L₁ = 3 ^ T₁ * x₁ + C₁)
    (hfut : 2 ^ T₂ ∣ 3 ^ T₂ * R₂ + C₂)
    (hmatch : L₁ = R₂)
    (hx₁₂_lt : x₁₂ < 2 ^ (T₁ + T₂))
    (hx₁₂_dvd : 2 ^ (T₁ + T₂) ∣ 3 ^ (T₁ + T₂) * x₁₂ + (3 ^ T₂ * C₁ + 2 ^ T₁ * C₂)) :
    x₁₂ = x₁ := by
  have hx₁_lt' : x₁ < 2 ^ (T₁ + T₂) :=
    lt_of_lt_of_le hx₁_lt (Nat.pow_le_pow_right (by omega) (Nat.le_add_right T₁ T₂))
  have hx₁_dvd' := meet_in_the_middle_divisibility hpast hfut hmatch
  obtain ⟨u, _, hu⟩ := exists_unique_dual_seed (T₁ + T₂) (3 ^ T₂ * C₁ + 2 ^ T₁ * C₂)
  exact (hu x₁₂ ⟨hx₁₂_lt, hx₁₂_dvd⟩).trans (hu x₁ ⟨hx₁_lt', hx₁_dvd'⟩).symm


/-! ## Section 3: Generalized Degree-`d` Module #55 Contrapositive Collapse &
Quadratic Discriminant Non-Vanishing Certificate (Round 42A) -/

/-- Cleared integer evaluation `q_j = ∑_{k=0}^D Q(k) * 2^k * 3^{D - k} = 3^D * Q(2/3)`. -/
def clearedEval (D : ℕ) (Q : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.range (D + 1), Q k * (2 : ℤ) ^ k * (3 : ℤ) ^ (D - k)

/-- Degree-`d` cleared remainder `N = ∑_{j=0}^d q_j * (-3 * y_0)^j`. -/
def degreeDRemainder (d D : ℕ) (Q : Fin (d + 1) → ℕ → ℤ) (y0 : ℤ) : ℤ :=
  ∑ j : Fin (d + 1), clearedEval D (Q j) * (-3 * y0) ^ (j : ℕ)

/-- Triangle-inequality upper bound on `|degreeDRemainder d D Q y0|`. -/
theorem abs_degreeDRemainder_le (d D : ℕ) (Q : Fin (d + 1) → ℕ → ℤ) (y0 : ℤ) :
    |degreeDRemainder d D Q y0| ≤
      ∑ j : Fin (d + 1), |clearedEval D (Q j)| * |3 * y0| ^ (j : ℕ) := by
  unfold degreeDRemainder
  calc
    |∑ j : Fin (d + 1), clearedEval D (Q j) * (-3 * y0) ^ (j : ℕ)|
        ≤ ∑ j : Fin (d + 1), |clearedEval D (Q j) * (-3 * y0) ^ (j : ℕ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (d + 1), |clearedEval D (Q j)| * |3 * y0| ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_pow, show -3 * y0 = -(3 * y0) by ring, abs_neg]

/-- Fundamental integer collapse lemma: if `2^V ∣ N` and `|N| < 2^V`, then `N = 0`. -/
theorem two_pow_dvd_collapse_zero {V : ℕ} {N : ℤ}
    (hdvd : (2 : ℤ) ^ V ∣ N) (hlt : |N| < (2 : ℤ) ^ V) :
    N = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ V := by positivity
  by_cases hk : k = 0
  · simp [hk]
  · have hk_ge : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    have hge : (2 : ℤ) ^ V ≤ |(2 : ℤ) ^ V * k| := by
      rw [abs_mul, abs_of_pos h2pos]
      nlinarith
    linarith

/-- **Generalized Degree-`d` Module #55 Contrapositive Collapse (Round 42A):**
if `2^V ∣ N` and `∑_{j=0}^d |q_j| * |3 * y_0|^j < 2^V`, then `N = 0`
(every short kernel vector collapses into the codimension-1 hyperplane `H_{y_0}`). -/
theorem degree_d_contrapositive_collapse {d D V : ℕ}
    {Q : Fin (d + 1) → ℕ → ℤ} {y0 : ℤ}
    (hdvd : (2 : ℤ) ^ V ∣ degreeDRemainder d D Q y0)
    (hbound : ∑ j : Fin (d + 1), |clearedEval D (Q j)| * |3 * y0| ^ (j : ℕ) < (2 : ℤ) ^ V) :
    degreeDRemainder d D Q y0 = 0 :=
  two_pow_dvd_collapse_zero hdvd (lt_of_le_of_lt (abs_degreeDRemainder_le d D Q y0) hbound)

/-- **Quadratic (`d = 2`) Perfect-Square Discriminant Necessity:**
if `a * (-3 * y_0)^2 + b * (-3 * y_0) + c = 0`, then `b^2 - 4 * a * c = (b - 6 * a * y_0)^2`. -/
theorem quadratic_vanishing_discriminant_eq_sq {a b c y0 : ℤ}
    (h : a * (-3 * y0) ^ 2 + b * (-3 * y0) + c = 0) :
    b ^ 2 - 4 * a * c = (b - 6 * a * y0) ^ 2 := by
  linear_combination -4 * a * h

/-- **A Posteriori Universal Non-Vanishing Certificate:**
if the discriminant `b^2 - 4 * a * c` is not a perfect square in `ℤ`, then
`a * (-3 * y_0)^2 + b * (-3 * y_0) + c ≠ 0` for EVERY integer `y_0 : ℤ` simultaneously. -/
theorem quadratic_non_square_discriminant_nonvanishing {a b c : ℤ}
    (hnsq : ¬ ∃ m : ℤ, b ^ 2 - 4 * a * c = m ^ 2) :
    ∀ y0 : ℤ, a * (-3 * y0) ^ 2 + b * (-3 * y0) + c ≠ 0 := by
  intro y0 hzero
  exact hnsq ⟨b - 6 * a * y0, quadratic_vanishing_discriminant_eq_sq hzero⟩

/-- Negative discriminant universal non-vanishing certificate. -/
theorem quadratic_neg_discriminant_nonvanishing {a b c : ℤ}
    (hneg : b ^ 2 - 4 * a * c < 0) :
    ∀ y0 : ℤ, a * (-3 * y0) ^ 2 + b * (-3 * y0) + c ≠ 0 :=
  quadratic_non_square_discriminant_nonvanishing fun ⟨m, hm⟩ => by nlinarith [sq_nonneg m]

/-- Modulo-`p` quadratic non-residue discriminant certificate for an arbitrary modulus `p : ℤ`:
if `(b^2 - 4 * a * c) % p ≠ m^2 % p` for all `m : ℤ`, then the quadratic never vanishes on `ℤ`. -/
theorem quadratic_mod_non_residue_discriminant_nonvanishing {a b c p : ℤ}
    (hmod : ∀ m : ℤ, (b ^ 2 - 4 * a * c) % p ≠ m ^ 2 % p) :
    ∀ y0 : ℤ, a * (-3 * y0) ^ 2 + b * (-3 * y0) + c ≠ 0 :=
  quadratic_non_square_discriminant_nonvanishing fun ⟨m, hm⟩ => hmod m (by rw [hm])

/-- Modulo-3 quadratic non-residue discriminant certificate:
if `(b^2 - 4 * a * c) % 3 = 2`, then the quadratic never vanishes on `ℤ`. -/
theorem quadratic_mod3_eq2_discriminant_nonvanishing {a b c : ℤ}
    (hmod : (b ^ 2 - 4 * a * c) % 3 = 2) :
    ∀ y0 : ℤ, a * (-3 * y0) ^ 2 + b * (-3 * y0) + c ≠ 0 := by
  refine quadratic_mod_non_residue_discriminant_nonvanishing (p := 3) fun m heq => ?_
  have hm3 : m ^ 2 % 3 = 2 := by linarith
  have hr_nonneg : 0 ≤ m % 3 := Int.emod_nonneg m (by decide)
  have hr_lt : m % 3 < 3 := Int.emod_lt_of_pos m (by decide)
  have hsq_mod : m ^ 2 % 3 = (m % 3) ^ 2 % 3 := by
    rw [sq, Int.mul_emod, sq]
  rw [hsq_mod] at hm3
  have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hcases with h | h | h <;> rw [h] at hm3 <;> norm_num at hm3

/-- Modulo-5 quadratic non-residue discriminant certificate:
if `(b^2 - 4 * a * c) % 5 ∈ {2, 3}`, then the quadratic never vanishes on `ℤ`. -/
theorem quadratic_mod5_non_residue_discriminant_nonvanishing {a b c : ℤ}
    (hmod : (b ^ 2 - 4 * a * c) % 5 = 2 ∨ (b ^ 2 - 4 * a * c) % 5 = 3) :
    ∀ y0 : ℤ, a * (-3 * y0) ^ 2 + b * (-3 * y0) + c ≠ 0 := by
  refine quadratic_mod_non_residue_discriminant_nonvanishing (p := 5) fun m heq => ?_
  have hm5 : m ^ 2 % 5 = 2 ∨ m ^ 2 % 5 = 3 := by
    rcases hmod with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hr_nonneg : 0 ≤ m % 5 := Int.emod_nonneg m (by decide)
  have hr_lt : m % 5 < 5 := Int.emod_lt_of_pos m (by decide)
  have hsq_mod : m ^ 2 % 5 = (m % 5) ^ 2 % 5 := by
    rw [sq, Int.mul_emod, sq]
  rw [hsq_mod] at hm5
  have hcases : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] at hm5 <;> norm_num at hm5

/-- Explicit expansion of `degreeDRemainder 2 D Q y0` as a quadratic in `-3 * y_0`. -/
theorem degreeDRemainder_two_eq (D : ℕ) (Q : Fin 3 → ℕ → ℤ) (y0 : ℤ) :
    degreeDRemainder 2 D Q y0 =
      clearedEval D (Q 2) * (-3 * y0) ^ 2 +
        clearedEval D (Q 1) * (-3 * y0) +
        clearedEval D (Q 0) := by
  unfold degreeDRemainder
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- **Combined Degree-2 Contrapositive & Non-Square Discriminant Obstruction:**
if `q_1^2 - 4 * q_2 * q_0` is not a perfect square in `ℤ` and `2^V ∣ degreeDRemainder 2 D Q y0`,
then the valuation `2^V` cannot beat the archimedean bound for ANY integer `y_0 : ℤ`. -/
theorem quadratic_degree2_contrapositive_obstruction {D V : ℕ}
    {Q : Fin 3 → ℕ → ℤ} {y0 : ℤ}
    (hnsq : ¬ ∃ m : ℤ,
      clearedEval D (Q 1) ^ 2 - 4 * clearedEval D (Q 2) * clearedEval D (Q 0) = m ^ 2)
    (hdvd : (2 : ℤ) ^ V ∣ degreeDRemainder 2 D Q y0) :
    (2 : ℤ) ^ V ≤ ∑ j : Fin 3, |clearedEval D (Q j)| * |3 * y0| ^ (j : ℕ) := by
  by_contra hlt
  push Not at hlt
  have hzero := degree_d_contrapositive_collapse hdvd hlt
  rw [degreeDRemainder_two_eq] at hzero
  exact quadratic_non_square_discriminant_nonvanishing hnsq y0 hzero

/-- Concrete kernel-verified mod-3 non-square witness (`(a, b, c) = (1, 1, -1)`, `Δ = 5 ≡ 2 [MOD 3]`):
`1 * (-3 * y_0)^2 + 1 * (-3 * y_0) + (-1) ≠ 0` for every `y_0 : ℤ`. -/
theorem quadratic_witness_mod3_nonvanishing :
    ∀ y0 : ℤ, (1 : ℤ) * (-3 * y0) ^ 2 + 1 * (-3 * y0) + (-1) ≠ 0 :=
  quadratic_mod3_eq2_discriminant_nonvanishing (by decide)

/-- Concrete kernel-verified mod-5 non-square witness (`(a, b, c) = (1, 2, -1)`, `Δ = 8 ≡ 3 [MOD 5]`):
`1 * (-3 * y_0)^2 + 2 * (-3 * y_0) + (-1) ≠ 0` for every `y_0 : ℤ`. -/
theorem quadratic_witness_mod5_nonvanishing :
    ∀ y0 : ℤ, (1 : ℤ) * (-3 * y0) ^ 2 + 2 * (-3 * y0) + (-1) ≠ 0 :=
  quadratic_mod5_non_residue_discriminant_nonvanishing (Or.inr (by decide))


/-! ## Section 4: Exact Base-3 1-Step Digit-Sum & Carry-Polynomial Identity (Round 41C) -/

open Polynomial

/-- Evaluation at `Y = 3` recovers `2 * Q_{t+1}(3) - 3 * Q_t(3) = ε`. -/
theorem base3_eval_three {yt ynext ε : ℕ} {Qt Qnext : Polynomial ℤ}
    (hrec : 2 * ynext = 3 * yt + ε)
    (hQt : Qt.eval 3 = (yt : ℤ))
    (hQnext : Qnext.eval 3 = (ynext : ℤ)) :
    2 * Qnext.eval 3 - 3 * Qt.eval 3 = (ε : ℤ) := by
  have hrecZ : 2 * (ynext : ℤ) = 3 * (yt : ℤ) + (ε : ℤ) := by exact_mod_cast hrec
  rw [hQt, hQnext]
  omega

/-- **Exact Carry-Polynomial Factorization in `ℤ[Y]`:**
`(3 - Y) ∣ (2 * Q_{t+1}(Y) - Y * Q_t(Y) - ε)`. -/
theorem base3_carry_poly_dvd {yt ynext ε : ℕ} {Qt Qnext : Polynomial ℤ}
    (hrec : 2 * ynext = 3 * yt + ε)
    (hQt : Qt.eval 3 = (yt : ℤ))
    (hQnext : Qnext.eval 3 = (ynext : ℤ)) :
    (Polynomial.C (3 : ℤ) - Polynomial.X) ∣
      (2 * Qnext - Polynomial.X * Qt - Polynomial.C (ε : ℤ)) := by
  have hroot : (2 * Qnext - Polynomial.X * Qt - Polynomial.C (ε : ℤ)).IsRoot 3 := by
    rw [Polynomial.IsRoot.def]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_C]
    have h3 := base3_eval_three hrec hQt hQnext
    linarith
  have hdvd : (Polynomial.X - Polynomial.C (3 : ℤ)) ∣
      (2 * Qnext - Polynomial.X * Qt - Polynomial.C (ε : ℤ)) :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨P, hP⟩
  refine ⟨-P, ?_⟩
  rw [hP]
  ring

/-- Existence and uniqueness of the base-3 carry polynomial `Carry ∈ ℤ[Y]` satisfying
`2 * Q_{t+1}(Y) - Y * Q_t(Y) - ε = (3 - Y) * Carry(Y)`. -/
theorem base3_carry_poly_exists_unique {yt ynext ε : ℕ} {Qt Qnext : Polynomial ℤ}
    (hrec : 2 * ynext = 3 * yt + ε)
    (hQt : Qt.eval 3 = (yt : ℤ))
    (hQnext : Qnext.eval 3 = (ynext : ℤ)) :
    ∃! Carry : Polynomial ℤ,
      2 * Qnext - Polynomial.X * Qt - Polynomial.C (ε : ℤ) =
        (Polynomial.C (3 : ℤ) - Polynomial.X) * Carry := by
  obtain ⟨Carry, hCarry⟩ := base3_carry_poly_dvd hrec hQt hQnext
  refine ⟨Carry, hCarry, fun Carry' hCarry' => ?_⟩
  have hne : Polynomial.C (3 : ℤ) - Polynomial.X ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp at hev
  exact mul_left_cancel₀ hne (hCarry'.symm.trans hCarry)

/-- **Exact Base-3 1-Step Digit-Sum Identity (evaluation at `Y = 1`):**
`2 * Q_{t+1}(1) - Q_t(1) = 2 * Carry(1) + ε`. -/
theorem base3_digit_sum_identity {ε : ℕ} {Qt Qnext Carry : Polynomial ℤ}
    (hCarry : 2 * Qnext - Polynomial.X * Qt - Polynomial.C (ε : ℤ) =
      (Polynomial.C (3 : ℤ) - Polynomial.X) * Carry) :
    2 * Qnext.eval 1 - Qt.eval 1 = 2 * Carry.eval 1 + (ε : ℤ) := by
  have hev := congrArg (Polynomial.eval 1) hCarry
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_C] at hev
  linarith

/-- **Exact Base-3 Evaluation-at-2 Identity:**
`2 * Q_{t+1}(2) - 2 * Q_t(2) = Carry(2) + ε`. -/
theorem base3_eval_two_identity {ε : ℕ} {Qt Qnext Carry : Polynomial ℤ}
    (hCarry : 2 * Qnext - Polynomial.X * Qt - Polynomial.C (ε : ℤ) =
      (Polynomial.C (3 : ℤ) - Polynomial.X) * Carry) :
    2 * Qnext.eval 2 - 2 * Qt.eval 2 = Carry.eval 2 + (ε : ℤ) := by
  have hev := congrArg (Polynomial.eval 2) hCarry
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_C] at hev
  linarith

/-- Monotonicity of `Q_t(2)` whenever `Carry(2) ≥ 0`. -/
theorem base3_eval_two_mono_of_carry_nonneg {ε : ℕ} {Qt Qnext Carry : Polynomial ℤ}
    (hCarry : 2 * Qnext - Polynomial.X * Qt - Polynomial.C (ε : ℤ) =
      (Polynomial.C (3 : ℤ) - Polynomial.X) * Carry)
    (hC2 : 0 ≤ Carry.eval 2) :
    Qt.eval 2 ≤ Qnext.eval 2 := by
  have h2 := base3_eval_two_identity hCarry
  have hε0 : (0 : ℤ) ≤ (ε : ℤ) := Int.natCast_nonneg ε
  linarith

/-- Nonnegativity of `P.eval 2` when all coefficients of `P ∈ ℤ[Y]` are nonnegative. -/
theorem eval_two_nonneg_of_coeff_nonneg {P : Polynomial ℤ}
    (hcoeff : ∀ k, 0 ≤ P.coeff k) :
    0 ≤ P.eval 2 := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (hcoeff k) (by positivity)

/-- Polynomial built from a list of `ℕ` digits `d_0, d_1, ...`. -/
noncomputable def digitsPoly : List ℕ → Polynomial ℤ
  | [] => 0
  | d :: ds => Polynomial.C (d : ℤ) + Polynomial.X * digitsPoly ds

/-- Canonical base-3 digit polynomial of `n : ℕ`. -/
noncomputable def base3Poly (n : ℕ) : Polynomial ℤ :=
  digitsPoly (Nat.digits 3 n)

private theorem digitsPoly_eval_three (ds : List ℕ) :
    (digitsPoly ds).eval 3 = ((Nat.ofDigits 3 ds : ℕ) : ℤ) := by
  induction ds with
  | nil => simp [digitsPoly, Nat.ofDigits]
  | cons d ds ih =>
    simp only [digitsPoly, Nat.ofDigits, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, ih]
    push_cast
    ring

private theorem digitsPoly_eval_one (ds : List ℕ) :
    (digitsPoly ds).eval 1 = (ds.sum : ℤ) := by
  induction ds with
  | nil => simp [digitsPoly]
  | cons d ds ih =>
    simp only [digitsPoly, List.sum_cons, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, ih]
    push_cast
    ring

private theorem digitsPoly_coeff_bounds {ds : List ℕ} (hds : ∀ d ∈ ds, d < 3) (k : ℕ) :
    0 ≤ (digitsPoly ds).coeff k ∧ (digitsPoly ds).coeff k ≤ 2 := by
  induction ds generalizing k with
  | nil => simp [digitsPoly]
  | cons d ds ih =>
    have hd : d < 3 := hds d (List.mem_cons_self)
    have hds' : ∀ x ∈ ds, x < 3 := fun x hx => hds x (List.mem_cons_of_mem d hx)
    cases k with
    | zero =>
      simp only [digitsPoly, Polynomial.coeff_add, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, add_zero]
      omega
    | succ k =>
      simp only [digitsPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ,
        Polynomial.coeff_X_mul, zero_add]
      exact ih hds' k

/-- `(base3Poly n).eval 3 = n`. -/
theorem base3Poly_eval_three (n : ℕ) :
    (base3Poly n).eval 3 = (n : ℤ) := by
  rw [base3Poly, digitsPoly_eval_three, Nat.ofDigits_digits]

/-- `(base3Poly n).eval 1 = (Nat.digits 3 n).sum` (base-3 digit sum `s_3(n)`). -/
theorem base3Poly_eval_one (n : ℕ) :
    (base3Poly n).eval 1 = ((Nat.digits 3 n).sum : ℤ) := by
  rw [base3Poly, digitsPoly_eval_one]

/-- **Canonical Base-3 1-Step Digit-Sum Identity (`s_3`):**
`2 * s_3(y_{t+1}) - s_3(y_t) = 2 * Carry(1) + ε`. -/
theorem base3_canonical_digit_sum_identity {yt ynext ε : ℕ} {Carry : Polynomial ℤ}
    (hCarry : 2 * base3Poly ynext - Polynomial.X * base3Poly yt - Polynomial.C (ε : ℤ) =
      (Polynomial.C (3 : ℤ) - Polynomial.X) * Carry) :
    2 * ((Nat.digits 3 ynext).sum : ℤ) - ((Nat.digits 3 yt).sum : ℤ) =
      2 * Carry.eval 1 + (ε : ℤ) := by
  simpa only [base3Poly_eval_one] using base3_digit_sum_identity hCarry

/-- Automatic `{0, 1}` carry-coefficient bound for canonical base-3 digit polynomials
under any 1-step transition `2 * y_{t+1} = 3 * y_t + ε` with `ε ≤ 1`. -/
theorem base3_canonical_carry_coeff_mem_zero_one {yt ynext ε : ℕ} {Carry : Polynomial ℤ}
    (hε : ε ≤ 1)
    (hCarry : 2 * base3Poly ynext - Polynomial.X * base3Poly yt - Polynomial.C (ε : ℤ) =
      (Polynomial.C (3 : ℤ) - Polynomial.X) * Carry) :
    ∀ k, 0 ≤ Carry.coeff k ∧ Carry.coeff k ≤ 1 := by
  have hbt : ∀ k, 0 ≤ (base3Poly yt).coeff k ∧ (base3Poly yt).coeff k ≤ 2 :=
    digitsPoly_coeff_bounds (fun d hd => Nat.digits_lt_base (by omega) hd)
  have hbn : ∀ k, 0 ≤ (base3Poly ynext).coeff k ∧ (base3Poly ynext).coeff k ≤ 2 :=
    digitsPoly_coeff_bounds (fun d hd => Nat.digits_lt_base (by omega) hd)
  intro k
  induction k with
  | zero =>
    have hcoeff := congrArg (fun P : Polynomial ℤ => P.coeff 0) hCarry
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_zero, sub_mul,
      Polynomial.coeff_ofNat_mul, sub_zero] at hcoeff
    have h0 := hbn 0
    omega
  | succ k ih =>
    have hcoeff := congrArg (fun P : Polynomial ℤ => P.coeff (k + 1)) hCarry
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_succ, sub_mul, Polynomial.coeff_ofNat_mul, sub_zero] at hcoeff
    have h1 := hbn (k + 1)
    have h2 := hbt k
    omega

/-- **Unconditional Monotonicity of `Q_t(2)` for Canonical Base-3 Digit Polynomials:**
for any `2 * y_{t+1} = 3 * y_t + ε` with `ε ≤ 1`, `(base3Poly y_t).eval 2 ≤ (base3Poly y_{t+1}).eval 2`. -/
theorem base3_canonical_eval_two_mono {yt ynext ε : ℕ}
    (hε : ε ≤ 1) (hrec : 2 * ynext = 3 * yt + ε) :
    (base3Poly yt).eval 2 ≤ (base3Poly ynext).eval 2 := by
  obtain ⟨Carry, hCarry⟩ := base3_carry_poly_dvd hrec (base3Poly_eval_three yt)
    (base3Poly_eval_three ynext)
  have hcoeff := base3_canonical_carry_coeff_mem_zero_one hε hCarry
  exact base3_eval_two_mono_of_carry_nonneg hCarry
    (eval_two_nonneg_of_coeff_nonneg (fun k => (hcoeff k).1))

end PigeonholeComplexityDualityAndDegreeDCollapse
