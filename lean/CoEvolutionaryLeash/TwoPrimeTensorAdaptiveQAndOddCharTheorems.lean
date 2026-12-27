/-
  Module #92: TwoPrimeTensorAdaptiveQAndOddCharTheorems.lean
  Pure Lean 4.37.0-rc1 Kernel Formalization (zero Mathlib, zero sorry,
  zero admit, zero native_decide, zero custom axioms).

  Formalizes:
    1. Exact 6×6 Bijective Two-Prime Permutation Tensor:
         3 * x + s_in = 2 * s_out + x'  on Fin 2 × Fin 3,
       with explicit two-sided inverse and bijectivity proof.
    2. Exact Odd-Character Coordinate Transformation & Mod-8 Kronecker Transition:
         O_n = 2 Y_n + 1,  2 O_{n+1} = 3 O_n - χ_4(O_n),  χ_4(O_{n+1}) = (-2 / O_n),
       and exact surplus identity χ_4(O_n) = 1 - 2 d_n.
    3. Exact Triple-Shift Coupling & Mod-19 Confinement on {0, 100}^ℕ:
         S_n = y_n + y_{n+1} + y_{n+2}  ⟹  S_{n+1} = T(S_n),
         4 S_n = 19 y_n + 5 d_n + 2 d_{n+1},  S_n mod 19 ∈ {0, 6, 10}.
    4. Universal Positive-Resampling Minimax Obstruction:
         ∀ positive importance sampler Q, max_i (w_i / Q_i) ≥ ∑_i w_i.
    5. Exact Adaptive Survival Measure ℚ Radon-Nikodym Cell Identity:
         p(b) * (5/4)^{ΔF} * 4^{-ΔH} = 4^{-b} across all 4 free/forced regimes.
-/

namespace TwoPrimeTensorAdaptiveQAndOddChar

-- ============================================================================
-- Section 1: Exact 6×6 Bijective Two-Prime Permutation Tensor
-- ============================================================================

def perm6 (p : Fin 2 × Fin 3) : Fin 2 × Fin 3 :=
  let v := 3 * p.1.val + p.2.val
  (⟨v % 2, by omega⟩, ⟨v / 2, by have := p.1.isLt; have := p.2.isLt; omega⟩)

def perm6Inv (q : Fin 2 × Fin 3) : Fin 2 × Fin 3 :=
  let v := 2 * q.2.val + q.1.val
  (⟨v / 3, by have := q.1.isLt; have := q.2.isLt; omega⟩, ⟨v % 3, by omega⟩)

/-- Theorem 1.1 (Exact Two-Prime Conservation Law):
    3 * x + s_in = 2 * s_out + x' on every cell of Fin 2 × Fin 3. -/
theorem perm6_conservation (p : Fin 2 × Fin 3) :
    3 * p.1.val + p.2.val = 2 * (perm6 p).2.val + (perm6 p).1.val := by
  unfold perm6
  dsimp only
  omega

/-- Theorem 1.2 (Exact Left Inverse): perm6Inv (perm6 p) = p. -/
theorem perm6Inv_perm6 (p : Fin 2 × Fin 3) : perm6Inv (perm6 p) = p := by
  rcases p with ⟨⟨x, hx⟩, ⟨s, hs⟩⟩
  unfold perm6 perm6Inv
  ext <;> dsimp only <;> omega

/-- Theorem 1.3 (Exact Right Inverse): perm6 (perm6Inv q) = q. -/
theorem perm6_perm6Inv (q : Fin 2 × Fin 3) : perm6 (perm6Inv q) = q := by
  rcases q with ⟨⟨x, hx⟩, ⟨s, hs⟩⟩
  unfold perm6 perm6Inv
  ext <;> dsimp only <;> omega

-- ============================================================================
-- Section 2: Odd-Character Coordinate Transformation & Kronecker Transition
-- ============================================================================

def T (y : Nat) : Nat := (3 * y + y % 2) / 2

def chi4 (o : Nat) : Int := if o % 4 = 1 then 1 else -1

def chiNeg2 (o : Nat) : Int := if o % 8 = 1 ∨ o % 8 = 3 then 1 else -1

/-- Theorem 2.1 (Exact Odd-Character Recurrence):
    Setting O = 2y + 1 and O' = 2 T(y) + 1, identically 2 O' = 3 O - χ_4(O). -/
theorem odd_char_recurrence (y : Nat) :
    2 * ((2 * T y + 1 : Nat) : Int) = 3 * ((2 * y + 1 : Nat) : Int) - chi4 (2 * y + 1) := by
  unfold T chi4
  split <;> omega

/-- Theorem 2.2 (Exact Mod-8 Kronecker Character Transition):
    χ_4(2 T(y) + 1) = (-2 / (2y + 1)). -/
theorem odd_char_kronecker_transition (y : Nat) :
    chi4 (2 * T y + 1) = chiNeg2 (2 * y + 1) := by
  have h4 : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  unfold T chi4 chiNeg2
  rcases h4 with h | h | h | h <;> (split <;> split <;> omega)

/-- Theorem 2.3 (Exact Character-Surplus Identity):
    χ_4(2y + 1) = 1 - 2 * (y mod 2). -/
theorem odd_char_surplus_identity (y : Nat) :
    chi4 (2 * y + 1) = 1 - 2 * ((y % 2 : Nat) : Int) := by
  unfold chi4
  split <;> omega

-- ============================================================================
-- Section 3: Triple-Shift Coupling & Mod-19 Confinement on {0, 100}^ℕ
-- ============================================================================

theorem two_mul_T (y : Nat) : 2 * T y = 3 * y + y % 2 := by
  unfold T; omega

/-- Theorem 3.1 (Exact Triple-Shift Identity):
    For every y, 4 * (y + T y + T (T y)) = 19 * y + 5 * (y % 2) + 2 * (T y % 2). -/
theorem triple_shift_identity (y : Nat) :
    4 * (y + T y + T (T y)) = 19 * y + 5 * (y % 2) + 2 * (T y % 2) := by
  have h1 := two_mul_T y
  have h2 := two_mul_T (T y)
  omega

/-- Theorem 3.2 (Triple-Shift Coupling — Genuine Coupled Integer Trajectory):
    Whenever d_0 + d_1 + d_2 ≤ 1, S = y + T y + T(T y) satisfies
      T(S) = T y + T(T y) + T(T(T y)). -/
theorem triple_shift_exact_orbit (y : Nat)
    (hsep : y % 2 + T y % 2 + T (T y) % 2 ≤ 1) :
    T (y + T y + T (T y)) = T y + T (T y) + T (T (T y)) := by
  have h1 := two_mul_T y
  have h2 := two_mul_T (T y)
  have h3 := two_mul_T (T (T y))
  have hS := two_mul_T (y + T y + T (T y))
  have hmod : (y + T y + T (T y)) % 2 = y % 2 + T y % 2 + T (T y) % 2 := by omega
  omega

/-- Theorem 3.3 (Exact Mod-19 Confinement):
    Whenever d_0 + d_1 ≤ 1, S = y + T y + T(T y) satisfies S mod 19 ∈ {0, 6, 10}. -/
theorem triple_shift_mod19_confinement (y : Nat)
    (hsep : y % 2 + T y % 2 ≤ 1) :
    (y + T y + T (T y)) % 19 = 0 ∨
    (y + T y + T (T y)) % 19 = 6 ∨
    (y + T y + T (T y)) % 19 = 10 := by
  have hid := triple_shift_identity y
  let S := y + T y + T (T y)
  have hmod : (4 * S) % 19 = (5 * (y % 2) + 2 * (T y % 2)) % 19 := by
    have : 4 * S = 19 * y + (5 * (y % 2) + 2 * (T y % 2)) := by dsimp only [S]; omega
    rw [this, Nat.add_comm, Nat.add_mul_mod_self_left]
  have hS : S % 19 = (5 * (5 * (y % 2) + 2 * (T y % 2))) % 19 := by
    have hinv : (20 * S) % 19 = S % 19 := by
      have : 20 * S = S + 19 * S := by omega
      rw [this, Nat.add_mul_mod_self_left]
    have h20 : 20 * S = 5 * (4 * S) := by omega
    rw [← hinv, h20, Nat.mul_mod, hmod, ← Nat.mul_mod]
  change S % 19 = 0 ∨ S % 19 = 6 ∨ S % 19 = 10
  rw [hS]
  have hd : (y % 2 = 0 ∧ T y % 2 = 0) ∨ (y % 2 = 1 ∧ T y % 2 = 0) ∨ (y % 2 = 0 ∧ T y % 2 = 1) := by omega
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

-- ============================================================================
-- Section 4: Universal Positive-Resampling Minimax Obstruction
-- ============================================================================

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sum_le_of_pointwise_mul (D M : Nat) :
    ∀ (ws qs : List Nat), ws.length = qs.length →
      (∀ i (h1 : i < ws.length) (h2 : i < qs.length), D * ws[i] ≤ M * qs[i]) →
      D * sumList ws ≤ M * sumList qs := by
  intro ws
  induction ws with
  | nil =>
    intro qs hlen _
    cases qs with
    | nil => simp [sumList]
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    intro qs hlen hpt
    cases qs with
    | nil => simp at hlen
    | cons q qs =>
      simp only [List.length_cons] at hlen
      have h0 : D * w ≤ M * q := hpt 0 (by simp) (by simp)
      have hrest : D * sumList ws ≤ M * sumList qs :=
        ih qs (by omega) (fun i h1 h2 => hpt (i + 1) (by simp; omega) (by simp; omega))
      simp only [sumList, Nat.mul_add]
      omega

/-- Theorem 4.1 (Universal Positive-Resampling Minimax Obstruction):
    For any probability distribution q_i / D (with ∑ q_i = D > 0) and any nonnegative
    weights w_i, if D * w_i ≤ M * q_i for every i (i.e. max_i w_i / Q_i ≤ M),
    then ∑ w_i ≤ M. No positive importance sampler can beat L_n. -/
theorem positive_resampling_minimax {D M : Nat} (hD : 0 < D)
    (ws qs : List Nat) (hlen : ws.length = qs.length) (hsumq : sumList qs = D)
    (hbound : ∀ i (h1 : i < ws.length) (h2 : i < qs.length), D * ws[i] ≤ M * qs[i]) :
    sumList ws ≤ M := by
  have h := sum_le_of_pointwise_mul D M ws qs hlen hbound
  rw [hsumq, Nat.mul_comm M D] at h
  exact Nat.le_of_mul_le_mul_left h hD

-- ============================================================================
-- Section 5: Exact Adaptive Survival Measure ℚ Radon-Nikodym Cell Identity
-- ============================================================================

/-- Mode of a single adaptive-sampler step:
    - free (b ∈ {0, 1}): p(0) = 4/5, p(1) = 1/5, ΔF = 1, ΔH = 0
    - forced0 (b = 0):   p(0) = 1,   ΔF = 0, ΔH = 0
    - forced1 (b = 1):   p(1) = 1,   ΔF = 0, ΔH = 1 -/
inductive StepMode
  | free (b : Bool)
  | forced0
  | forced1

def stepBit : StepMode → Nat
  | .free false => 0
  | .free true  => 1
  | .forced0    => 0
  | .forced1    => 1

/-- Probability numerator/denominator (pNum / pDen) of the chosen step under ℚ. -/
def pNum : StepMode → Nat
  | .free false => 4
  | .free true  => 1
  | .forced0    => 1
  | .forced1    => 1

def pDen : StepMode → Nat
  | .free _  => 5
  | .forced0 => 1
  | .forced1 => 1

def deltaF : StepMode → Nat
  | .free _  => 1
  | .forced0 => 0
  | .forced1 => 0

def deltaH : StepMode → Nat
  | .free _  => 0
  | .forced0 => 0
  | .forced1 => 1

/-- Theorem 5.1 (Exact Adaptive ℚ Radon-Nikodym Identity):
    Across all 4 free/forced cases,
      (pNum / pDen) * (5 / 4)^ΔF * (1 / 4)^ΔH = (1 / 4)^b,
    written identically in exact integer cross-multiplied form:
      pNum * 5^ΔF * 4^b = pDen * 4^(ΔF + ΔH). -/
theorem adaptive_Q_radon_nikodym_exact (m : StepMode) :
    pNum m * 5 ^ deltaF m * 4 ^ stepBit m = pDen m * 4 ^ (deltaF m + deltaH m) := by
  cases m with
  | free b => cases b <;> decide
  | forced0 => decide
  | forced1 => decide

end TwoPrimeTensorAdaptiveQAndOddChar
