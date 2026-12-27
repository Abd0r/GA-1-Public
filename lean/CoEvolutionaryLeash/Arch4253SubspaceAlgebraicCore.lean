/-
  Arch 4253 / MS7-U13: Pure Lean 4.37.0-rc1 Kernel Formalization
  Exact Algebraic Core of the 3D p-adic Subspace Stammering Upgrade (0.585 → 0+)

  Zero external dependencies (pure Lean 4 Init only), zero sorry, zero admit,
  zero native_decide, standard axioms only.
-/

namespace Arch4253SubspaceAlgebraicCore

/-! ## Section 1: Finite Sums over `0 .. n-1` and `absInt` -/

def sumFin (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | n + 1 => sumFin n f + f n

theorem sumFin_succ (n : Nat) (f : Nat → Int) :
    sumFin (n + 1) f = sumFin n f + f n := rfl

theorem sumFin_zero_of (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → f i = 0) :
    sumFin n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    omega

theorem sumFin_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_le_sumFin (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumFin_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumFin n f := by
  have h0 : sumFin n (fun _ => (0 : Int)) = 0 := sumFin_zero_of n _ (fun _ _ => rfl)
  rw [← h0]
  exact sumFin_le_sumFin n (fun _ => 0) f h

/-- Absolute value on `Int` returning `Int`. -/
def absInt (z : Int) : Int :=
  if 0 ≤ z then z else -z

theorem absInt_nonneg (z : Int) : 0 ≤ absInt z := by
  unfold absInt
  split <;> omega

theorem absInt_le_of_bounds {z B : Int} (hlo : -B ≤ z) (hhi : z ≤ B) :
    absInt z ≤ B := by
  unfold absInt
  split <;> omega

theorem absInt_mul_nonneg {c z : Int} (hc : 0 ≤ c) :
    absInt (c * z) = c * absInt z := by
  unfold absInt
  by_cases hz : 0 ≤ z
  · have hcz : 0 ≤ c * z := Int.mul_nonneg hc hz
    simp [hz, hcz]
  · have hz' : z ≤ 0 := by omega
    have hcz' : c * z ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hc hz'
    by_cases hcz0 : 0 ≤ c * z
    · have h0 : c * z = 0 := by omega
      have hneg : c * (-z) = 0 := by rw [Int.mul_neg, h0]; rfl
      simp [hz, h0, hneg]
    · simp [hz, hcz0, Int.mul_neg]

/-! ## Section 2: Elementary Integer Power & Divisibility Helpers -/

theorem pow_add_int (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem two_pow_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

theorem three_pow_pos (k : Nat) : (0 : Int) < (3 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

theorem two_pow_lt_three_pow {p : Nat} (hp : 1 ≤ p) : (2 : Int) ^ p < (3 : Int) ^ p := by
  induction p with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => decide
    | succ p' =>
      have h1 : (2 : Int) ^ (p' + 1) < (3 : Int) ^ (p' + 1) := ih (Nat.succ_le_succ (Nat.zero_le p'))
      have hpos : (0 : Int) < (2 : Int) ^ (p' + 1) := two_pow_pos (p' + 1)
      rw [Int.pow_succ, Int.pow_succ]
      omega

theorem dvd_of_two_pow_dvd_three_mul (L : Nat) :
    ∀ x : Int, (2 : Int) ^ L ∣ 3 * x → (2 : Int) ^ L ∣ x := by
  induction L with
  | zero =>
    intro x _
    exact Int.one_dvd x
  | succ L ih =>
    intro x h
    rw [Int.pow_succ] at h ⊢
    have h2 : (2 : Int) ∣ 3 * x := Int.dvd_trans (Int.dvd_mul_left ((2 : Int) ^ L) 2) h
    have h2x : (2 : Int) ∣ x := by
      rcases h2 with ⟨k, hk⟩
      exact ⟨k - x, by omega⟩
    rcases h2x with ⟨x', hx'⟩
    subst hx'
    have h' : (2 : Int) ^ L ∣ 3 * x' := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have : 2 * (3 * x') = 2 * ((2 : Int) ^ L * k) := by
        calc 2 * (3 * x') = 3 * (2 * x') := by omega
          _ = (2 : Int) ^ L * 2 * k := hk
          _ = 2 * ((2 : Int) ^ L * k) := by
            rw [Int.mul_assoc, Int.mul_left_comm]
      omega
    rcases ih x' h' with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc 2 * x' = 2 * ((2 : Int) ^ L * k) := by rw [hk]
      _ = (2 : Int) ^ L * 2 * k := by
        rw [← Int.mul_assoc, Int.mul_comm 2 ((2 : Int) ^ L), Int.mul_assoc]

theorem dvd_of_two_pow_dvd_three_pow_mul (L K : Nat) :
    ∀ x : Int, (2 : Int) ^ L ∣ (3 : Int) ^ K * x → (2 : Int) ^ L ∣ x := by
  induction K with
  | zero =>
    intro x h
    simpa using h
  | succ K ih =>
    intro x h
    rw [Int.pow_succ] at h
    have h' : (2 : Int) ^ L ∣ 3 * ((3 : Int) ^ K * x) := by
      have heq : 3 * ((3 : Int) ^ K * x) = (3 : Int) ^ K * 3 * x := by
        rw [← Int.mul_assoc, Int.mul_comm 3 ((3 : Int) ^ K)]
      rw [heq]
      exact h
    exact ih x (dvd_of_two_pow_dvd_three_mul L _ h')

theorem dvd_of_three_pow_dvd_two_mul (L : Nat) :
    ∀ x : Int, (3 : Int) ^ L ∣ 2 * x → (3 : Int) ^ L ∣ x := by
  induction L with
  | zero =>
    intro x _
    exact Int.one_dvd x
  | succ L ih =>
    intro x h
    rw [Int.pow_succ] at h ⊢
    have h3 : (3 : Int) ∣ 2 * x := Int.dvd_trans (Int.dvd_mul_left ((3 : Int) ^ L) 3) h
    have h3x : (3 : Int) ∣ x := by
      rcases h3 with ⟨k, hk⟩
      exact ⟨x - k, by omega⟩
    rcases h3x with ⟨x', hx'⟩
    subst hx'
    have h' : (3 : Int) ^ L ∣ 2 * x' := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have : 3 * (2 * x') = 3 * ((3 : Int) ^ L * k) := by
        calc 3 * (2 * x') = 2 * (3 * x') := by omega
          _ = (3 : Int) ^ L * 3 * k := hk
          _ = 3 * ((3 : Int) ^ L * k) := by
            rw [Int.mul_assoc, Int.mul_left_comm]
      omega
    rcases ih x' h' with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc 3 * x' = 3 * ((3 : Int) ^ L * k) := by rw [hk]
      _ = (3 : Int) ^ L * 3 * k := by
        rw [← Int.mul_assoc, Int.mul_comm 3 ((3 : Int) ^ L), Int.mul_assoc]

theorem dvd_of_three_pow_dvd_two_pow_mul (L K : Nat) :
    ∀ x : Int, (3 : Int) ^ L ∣ (2 : Int) ^ K * x → (3 : Int) ^ L ∣ x := by
  induction K with
  | zero =>
    intro x h
    simpa using h
  | succ K ih =>
    intro x h
    rw [Int.pow_succ] at h
    have h' : (3 : Int) ^ L ∣ 2 * ((2 : Int) ^ K * x) := by
      have heq : 2 * ((2 : Int) ^ K * x) = (2 : Int) ^ K * 2 * x := by
        rw [← Int.mul_assoc, Int.mul_comm 2 ((2 : Int) ^ K)]
      rw [heq]
      exact h
    exact ih x (dvd_of_three_pow_dvd_two_mul L _ h')

theorem le_of_mul_le_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hsub : 0 < c * (a - b) := Int.mul_pos hc (by omega)
    rw [Int.mul_sub] at hsub
    omega

theorem eq_of_mul_eq_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a = c * b) : a = b := by
  have h1 : a ≤ b := le_of_mul_le_mul_left_pos hc (Int.le_of_eq h)
  have h2 : b ≤ a := le_of_mul_le_mul_left_pos hc (Int.le_of_eq h.symm)
  omega

/-! ## Section 3: Core Definitions for Binary `3/2`-Orbits and Periodic Shadow `(P, Q)` -/

/-- Exact binary `3/2`-orbit: `2 * y(n+1) = 3 * y(n) + eps(n)` for all `n`. -/
def IsOrbit (y eps : Nat → Int) : Prop :=
  ∀ n : Nat, 2 * y (n + 1) = 3 * y n + eps n

/-- Binary parity word: `0 ≤ eps n ≤ 1` for all `n`. -/
def IsBinary (eps : Nat → Int) : Prop :=
  ∀ n : Nat, 0 ≤ eps n ∧ eps n ≤ 1

/-- Positive integer binary `3/2`-orbit: `IsOrbit`, `IsBinary`, and `y 0 ≥ 1`. -/
def IsPositiveBinaryOrbit (y eps : Nat → Int) : Prop :=
  IsOrbit y eps ∧ IsBinary eps ∧ 1 ≤ y 0

/-- Period sum `S_p(eps, t) = ∑_{j<p} 2^j * 3^{p-1-j} * eps(t+j)`. -/
def periodSum (eps : Nat → Int) (t p : Nat) : Int :=
  sumFin p (fun j => (2 : Int) ^ j * (3 : Int) ^ (p - 1 - j) * eps (t + j))

/-- Periodic-shadow denominator `Q = 3^t * (3^p - 2^p)`. -/
def shadowQ (t p : Nat) : Int :=
  (3 : Int) ^ t * ((3 : Int) ^ p - (2 : Int) ^ p)

/-- Core shadow numerator factor `C_{t,p} = (3^p - 2^p) * y t + S_p(eps, t)`. -/
def shadowC (y eps : Nat → Int) (t p : Nat) : Int :=
  ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p

/-- Periodic-shadow numerator `P = 2^t * C_{t,p}`. -/
def shadowP (y eps : Nat → Int) (t p : Nat) : Int :=
  (2 : Int) ^ t * shadowC y eps t p

/-! ## Section 4: Orbit Step Identities & Geometric Bounds -/

theorem periodSum_succ (eps : Nat → Int) (t k : Nat) :
    periodSum eps t (k + 1) = 3 * periodSum eps t k + (2 : Int) ^ k * eps (t + k) := by
  unfold periodSum
  rw [sumFin_succ]
  have hlast : (2 : Int) ^ k * (3 : Int) ^ (k + 1 - 1 - k) * eps (t + k) =
      (2 : Int) ^ k * eps (t + k) := by
    have : k + 1 - 1 - k = 0 := by omega
    rw [this, Int.pow_zero, Int.mul_one]
  rw [hlast, ← sumFin_mul_left]
  have hcongr :
      sumFin k (fun j => (2 : Int) ^ j * (3 : Int) ^ (k + 1 - 1 - j) * eps (t + j)) =
      sumFin k (fun j => 3 * ((2 : Int) ^ j * (3 : Int) ^ (k - 1 - j) * eps (t + j))) := by
    apply sumFin_congr k
    intro j hj
    have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
    rw [hexp, Int.pow_succ]
    simp only [Int.mul_left_comm, Int.mul_comm]
  rw [hcongr]

/-- Exact multi-step orbit identity: `2^k * y(t + k) = 3^k * y t + S_k(eps, t)`. -/
theorem orbit_step_formula (y eps : Nat → Int) (horb : IsOrbit y eps) (t k : Nat) :
    (2 : Int) ^ k * y (t + k) = (3 : Int) ^ k * y t + periodSum eps t k := by
  induction k with
  | zero =>
    simp [periodSum, sumFin]
  | succ k ih =>
    have hstep : 2 * y (t + k + 1) = 3 * y (t + k) + eps (t + k) := horb (t + k)
    have hmul : (2 : Int) ^ (k + 1) * y (t + (k + 1)) =
        3 * ((2 : Int) ^ k * y (t + k)) + (2 : Int) ^ k * eps (t + k) := by
      have hadd : t + (k + 1) = t + k + 1 := by omega
      rw [hadd, Int.pow_succ]
      calc (2 : Int) ^ k * 2 * y (t + k + 1)
          = (2 : Int) ^ k * (2 * y (t + k + 1)) := by rw [Int.mul_assoc]
        _ = (2 : Int) ^ k * (3 * y (t + k) + eps (t + k)) := by rw [hstep]
        _ = (2 : Int) ^ k * (3 * y (t + k)) + (2 : Int) ^ k * eps (t + k) := by rw [Int.mul_add]
        _ = 3 * ((2 : Int) ^ k * y (t + k)) + (2 : Int) ^ k * eps (t + k) := by
            simp only [Int.mul_left_comm]
    rw [hmul, ih, periodSum_succ, Int.mul_add, Int.pow_succ]
    have h3 : 3 * ((3 : Int) ^ k * y t) = (3 : Int) ^ k * 3 * y t := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [h3]
    omega

theorem periodSum_nonneg (eps : Nat → Int) (hbin : IsBinary eps) (t p : Nat) :
    0 ≤ periodSum eps t p := by
  unfold periodSum
  apply sumFin_nonneg
  intro j _
  have h2 : (0 : Int) ≤ (2 : Int) ^ j := Int.le_of_lt (two_pow_pos j)
  have h3 : (0 : Int) ≤ (3 : Int) ^ (p - 1 - j) := Int.le_of_lt (three_pow_pos (p - 1 - j))
  have he : 0 ≤ eps (t + j) := (hbin (t + j)).1
  exact Int.mul_nonneg (Int.mul_nonneg h2 h3) he

theorem geometric_sum_three_two (k : Nat) :
    sumFin k (fun j => (2 : Int) ^ j * (3 : Int) ^ (k - 1 - j)) =
    (3 : Int) ^ k - (2 : Int) ^ k := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    rw [sumFin_succ]
    have hlast : (2 : Int) ^ k * (3 : Int) ^ (k + 1 - 1 - k) = (2 : Int) ^ k := by
      have : k + 1 - 1 - k = 0 := by omega
      rw [this, Int.pow_zero, Int.mul_one]
    rw [hlast]
    have hcongr :
        sumFin k (fun j => (2 : Int) ^ j * (3 : Int) ^ (k + 1 - 1 - j)) =
        3 * sumFin k (fun j => (2 : Int) ^ j * (3 : Int) ^ (k - 1 - j)) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr k
      intro j hj
      have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [hexp, Int.pow_succ]
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [hcongr, ih, Int.pow_succ (3 : Int) k, Int.pow_succ (2 : Int) k]
    omega

theorem periodSum_le (eps : Nat → Int) (hbin : IsBinary eps) (t p : Nat) :
    periodSum eps t p ≤ (3 : Int) ^ p - (2 : Int) ^ p := by
  rw [← geometric_sum_three_two p]
  unfold periodSum
  apply sumFin_le_sumFin
  intro j _
  have h23 : (0 : Int) ≤ (2 : Int) ^ j * (3 : Int) ^ (p - 1 - j) :=
    Int.mul_nonneg (Int.le_of_lt (two_pow_pos j)) (Int.le_of_lt (three_pow_pos (p - 1 - j)))
  have he : eps (t + j) ≤ 1 := (hbin (t + j)).2
  have := Int.mul_le_mul_of_nonneg_left he h23
  simpa using this

/-- Exact identity: `C_{t,p} = 2^p * (y(t+p) - y(t))`. -/
theorem shadowC_eq_diff (y eps : Nat → Int) (horb : IsOrbit y eps) (t p : Nat) :
    shadowC y eps t p = (2 : Int) ^ p * (y (t + p) - y t) := by
  unfold shadowC
  have hstep := orbit_step_formula y eps horb t p
  rw [Int.sub_mul, Int.mul_sub]
  omega

/-- Exact identity: `P = 2^(t+p) * (y(t+p) - y(t))`. -/
theorem shadowP_eq_diff (y eps : Nat → Int) (horb : IsOrbit y eps) (t p : Nat) :
    shadowP y eps t p = (2 : Int) ^ (t + p) * (y (t + p) - y t) := by
  unfold shadowP
  rw [shadowC_eq_diff y eps horb t p, pow_add_int, Int.mul_assoc]

/-- Exact `y 0`-expansion of `P`:
    `P = Q * y 0 + (3^p - 2^p) * S_t(eps, 0) + 2^t * S_p(eps, t)`. -/
theorem shadowP_eq_y0_form (y eps : Nat → Int) (horb : IsOrbit y eps) (t p : Nat) :
    shadowP y eps t p =
      shadowQ t p * y 0 + ((3 : Int) ^ p - (2 : Int) ^ p) * periodSum eps 0 t +
      (2 : Int) ^ t * periodSum eps t p := by
  unfold shadowP shadowC shadowQ
  have h0 := orbit_step_formula y eps horb 0 t
  simp only [Nat.zero_add] at h0
  rw [Int.mul_add]
  have h1 : (2 : Int) ^ t * (((3 : Int) ^ p - (2 : Int) ^ p) * y t) =
      ((3 : Int) ^ p - (2 : Int) ^ p) * ((2 : Int) ^ t * y t) := by
    simp only [Int.mul_left_comm]
  rw [h1, h0, Int.mul_add]
  have h2 : ((3 : Int) ^ p - (2 : Int) ^ p) * ((3 : Int) ^ t * y 0) =
      (3 : Int) ^ t * ((3 : Int) ^ p - (2 : Int) ^ p) * y 0 := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [h2]

theorem shadowQ_eq_sub (t p : Nat) :
    shadowQ t p = (3 : Int) ^ (t + p) - (3 : Int) ^ t * (2 : Int) ^ p := by
  unfold shadowQ
  rw [Int.mul_sub, pow_add_int]

theorem shadowQ_pos (t p : Nat) (hp : 1 ≤ p) : 0 < shadowQ t p := by
  unfold shadowQ
  have h3t : (0 : Int) < (3 : Int) ^ t := three_pow_pos t
  have h32 : (0 : Int) < (3 : Int) ^ p - (2 : Int) ^ p := by
    have := two_pow_lt_three_pow hp
    omega
  exact Int.mul_pos h3t h32

theorem shadowQ_le_three_pow (t p : Nat) : shadowQ t p ≤ (3 : Int) ^ (t + p) := by
  rw [shadowQ_eq_sub]
  have hpos : (0 : Int) < (3 : Int) ^ t * (2 : Int) ^ p :=
    Int.mul_pos (three_pow_pos t) (two_pow_pos p)
  omega

/-! ## Section 5: Theorem 1 & 2 — Exact 2-adic Divisibility of `P` and 3-adic Valuation of `Q` -/

/-- Along a stammering window `∀ j < s, eps (t + p + j) = eps (t + j)`,
    `2^k * (y(t+p+k) - y(t+k)) = 3^k * (y(t+p) - y(t))` for all `k ≤ s`. -/
theorem periodic_window_diff_formula (y eps : Nat → Int) (horb : IsOrbit y eps)
    (t p s : Nat) (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j)) :
    ∀ k, k ≤ s →
      (2 : Int) ^ k * (y (t + p + k) - y (t + k)) = (3 : Int) ^ k * (y (t + p) - y t) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ s := by omega
    have hklt : k < s := by omega
    have h1 := horb (t + p + k)
    have h2 := horb (t + k)
    have he := hper k hklt
    have hdiff : 2 * (y (t + p + (k + 1)) - y (t + (k + 1))) =
        3 * (y (t + p + k) - y (t + k)) := by
      have ha : t + p + (k + 1) = t + p + k + 1 := by omega
      have hb : t + (k + 1) = t + k + 1 := by omega
      rw [ha, hb]
      omega
    rw [Int.pow_succ (2 : Int) k, Int.pow_succ (3 : Int) k]
    calc (2 : Int) ^ k * 2 * (y (t + p + (k + 1)) - y (t + (k + 1)))
        = (2 : Int) ^ k * (2 * (y (t + p + (k + 1)) - y (t + (k + 1)))) := by rw [Int.mul_assoc]
      _ = (2 : Int) ^ k * (3 * (y (t + p + k) - y (t + k))) := by rw [hdiff]
      _ = 3 * ((2 : Int) ^ k * (y (t + p + k) - y (t + k))) := by
          simp only [Int.mul_left_comm]
      _ = 3 * ((3 : Int) ^ k * (y (t + p) - y t)) := by rw [ih hk']
      _ = (3 : Int) ^ k * 3 * (y (t + p) - y t) := by
          simp only [Int.mul_left_comm, Int.mul_comm]

/-- **Theorem 1 (`two_pow_dvd_P`)**:
    For any `3/2`-orbit with stammering window `(t, p, s)`, `2^(t + p + s) ∣ P`. -/
theorem two_pow_dvd_P (y eps : Nat → Int) (horb : IsOrbit y eps)
    (t p s : Nat) (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j)) :
    ((2 : Int) ^ (t + p + s)) ∣ shadowP y eps t p := by
  have hdiff := periodic_window_diff_formula y eps horb t p s hper s (Nat.le_refl s)
  have hdvd3 : ((2 : Int) ^ s) ∣ (3 : Int) ^ s * (y (t + p) - y t) :=
    ⟨y (t + p + s) - y (t + s), hdiff.symm⟩
  have hdvds : ((2 : Int) ^ s) ∣ (y (t + p) - y t) :=
    dvd_of_two_pow_dvd_three_pow_mul s s _ hdvd3
  rw [shadowP_eq_diff y eps horb t p, pow_add_int]
  rcases hdvds with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hk, Int.mul_assoc]

/-- **Theorem 2a (`three_pow_dvd_Q`)**:
    `3^t ∣ Q` and `¬ (3 ∣ (3^p - 2^p))` for all `p ≥ 1`. -/
theorem three_pow_dvd_Q (t p : Nat) (hp : 1 ≤ p) :
    ((3 : Int) ^ t ∣ shadowQ t p) ∧ ¬ ((3 : Int) ∣ ((3 : Int) ^ p - (2 : Int) ^ p)) := by
  refine ⟨Int.dvd_mul_right ((3 : Int) ^ t) ((3 : Int) ^ p - (2 : Int) ^ p), ?_⟩
  intro h3
  have h3p : (3 : Int) ∣ (3 : Int) ^ p := by
    have hp' : p = (p - 1) + 1 := by omega
    rw [hp', Int.pow_succ]
    exact Int.dvd_mul_left ((3 : Int) ^ (p - 1)) 3
  have h2p : (3 : Int) ∣ (2 : Int) ^ p := by
    rcases h3 with ⟨a, ha⟩
    rcases h3p with ⟨b, hb⟩
    exact ⟨b - a, by omega⟩
  have h2p1 : (3 : Int) ^ 1 ∣ (2 : Int) ^ p * 1 := by
    simpa using h2p
  have h1 : (3 : Int) ^ 1 ∣ (1 : Int) :=
    dvd_of_three_pow_dvd_two_pow_mul 1 p 1 h2p1
  rcases h1 with ⟨k, hk⟩
  simp only [Int.pow_one] at hk
  omega

/-- **Theorem 2b (`exact_three_adic_val_Q`)**:
    The exact 3-adic valuation of `Q` is `t`: `3^t ∣ Q` and `¬ (3^(t+1) ∣ Q)`.
    Moreover `Q` is odd (`¬ (2 ∣ Q)`). -/
theorem exact_three_adic_val_Q (t p : Nat) (hp : 1 ≤ p) :
    ((3 : Int) ^ t ∣ shadowQ t p) ∧
    ¬ ((3 : Int) ^ (t + 1) ∣ shadowQ t p) ∧
    ¬ ((2 : Int) ∣ shadowQ t p) := by
  have hbase := three_pow_dvd_Q t p hp
  refine ⟨hbase.1, ?_, ?_⟩
  · intro hdiv
    rcases hdiv with ⟨k, hk⟩
    unfold shadowQ at hk
    rw [Int.pow_succ, Int.mul_assoc] at hk
    have hcancel : (3 : Int) ^ p - (2 : Int) ^ p = 3 * k :=
      eq_of_mul_eq_mul_left_pos (three_pow_pos t) hk
    exact hbase.2 ⟨k, hcancel⟩
  · intro h2Q
    unfold shadowQ at h2Q
    have h2Q1 : (2 : Int) ^ 1 ∣ (3 : Int) ^ t * ((3 : Int) ^ p - (2 : Int) ^ p) := by
      simpa using h2Q
    have h2diff : (2 : Int) ∣ ((3 : Int) ^ p - (2 : Int) ^ p) := by
      have := dvd_of_two_pow_dvd_three_pow_mul 1 t _ h2Q1
      simpa using this
    have h2p : (2 : Int) ∣ (2 : Int) ^ p := by
      have hp' : p = (p - 1) + 1 := by omega
      rw [hp', Int.pow_succ]
      exact Int.dvd_mul_left ((2 : Int) ^ (p - 1)) 2
    have h2_3p : (2 : Int) ^ 1 ∣ (3 : Int) ^ p * 1 := by
      rcases h2diff with ⟨a, ha⟩
      rcases h2p with ⟨b, hb⟩
      have hdiv : (2 : Int) ∣ (3 : Int) ^ p := ⟨a + b, by omega⟩
      simpa using hdiv
    have h1 : (2 : Int) ^ 1 ∣ (1 : Int) :=
      dvd_of_two_pow_dvd_three_pow_mul 1 p 1 h2_3p
    rcases h1 with ⟨k, hk⟩
    simp only [Int.pow_one] at hk
    omega

/-! ## Section 6: Theorem 3 — Exact Archimedean Approximation Identity & Sharp Cleared Bound -/

/-- Exact identity at the window endpoint `M = t + p + s`:
    `Q * (2^M * y M) - P * 3^M = - (2^M * 3^t * S_p(eps, t + s))`. -/
theorem archimedean_approx_endpoint_identity (y eps : Nat → Int) (horb : IsOrbit y eps)
    (t p s : Nat) (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j)) :
    shadowQ t p * ((2 : Int) ^ (t + p + s) * y (t + p + s)) -
      shadowP y eps t p * (3 : Int) ^ (t + p + s) =
    - ((2 : Int) ^ (t + p + s) * (3 : Int) ^ t * periodSum eps (t + s) p) := by
  have hdiff := periodic_window_diff_formula y eps horb t p s hper s (Nat.le_refl s)
  -- `3^s * P = 2^(t+p+s) * (y(t+p+s) - y(t+s))`
  have hP3s : (3 : Int) ^ s * shadowP y eps t p =
      (2 : Int) ^ (t + p + s) * (y (t + p + s) - y (t + s)) := by
    rw [shadowP_eq_diff y eps horb t p, pow_add_int (2 : Int) (t + p) s]
    calc (3 : Int) ^ s * ((2 : Int) ^ (t + p) * (y (t + p) - y t))
        = (2 : Int) ^ (t + p) * ((3 : Int) ^ s * (y (t + p) - y t)) := by
            simp only [Int.mul_left_comm]
      _ = (2 : Int) ^ (t + p) * ((2 : Int) ^ s * (y (t + p + s) - y (t + s))) := by
            rw [← hdiff]
      _ = (2 : Int) ^ (t + p) * (2 : Int) ^ s * (y (t + p + s) - y (t + s)) := by
            rw [Int.mul_assoc]
  -- `P * 3^(t+p+s) = 3^(t+p) * 2^(t+p+s) * (y(t+p+s) - y(t+s))`
  have hP3M : shadowP y eps t p * (3 : Int) ^ (t + p + s) =
      (3 : Int) ^ (t + p) * ((2 : Int) ^ (t + p + s) * (y (t + p + s) - y (t + s))) := by
    rw [pow_add_int (3 : Int) (t + p) s]
    calc shadowP y eps t p * ((3 : Int) ^ (t + p) * (3 : Int) ^ s)
        = (3 : Int) ^ (t + p) * ((3 : Int) ^ s * shadowP y eps t p) := by
            simp only [Int.mul_assoc, Int.mul_comm]
      _ = (3 : Int) ^ (t + p) * ((2 : Int) ^ (t + p + s) * (y (t + p + s) - y (t + s))) := by
            rw [hP3s]
  -- Orbit step from `t + s` to `t + p + s`
  have hstep := orbit_step_formula y eps horb (t + s) p
  have hidx : t + s + p = t + p + s := by omega
  rw [hidx] at hstep
  -- Combine with `Q = 3^(t+p) - 3^t * 2^p`
  rw [hP3M, shadowQ_eq_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hrearr1 :
      (3 : Int) ^ t * (2 : Int) ^ p * ((2 : Int) ^ (t + p + s) * y (t + p + s)) =
      (2 : Int) ^ (t + p + s) * (3 : Int) ^ t * ((2 : Int) ^ p * y (t + p + s)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hrearr2 :
      (3 : Int) ^ (t + p) * ((2 : Int) ^ (t + p + s) * y (t + s)) =
      (2 : Int) ^ (t + p + s) * (3 : Int) ^ t * ((3 : Int) ^ p * y (t + s)) := by
    rw [pow_add_int (3 : Int) t p]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hrearr1, hrearr2, hstep, Int.mul_add]
  omega

/-- Exact identity for ANY `N ≥ t + p + s` (with `k = N - (t + p + s)`):
    `Q * (2^N * y N) - P * 3^N = 2^M * (Q * S_k(eps, M) - 3^k * 3^t * S_p(eps, t + s))`. -/
theorem archimedean_approx_identity (y eps : Nat → Int) (horb : IsOrbit y eps)
    (t p s N : Nat) (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j))
    (hN : t + p + s ≤ N) :
    shadowQ t p * ((2 : Int) ^ N * y N) - shadowP y eps t p * (3 : Int) ^ N =
      (2 : Int) ^ (t + p + s) *
        (shadowQ t p * periodSum eps (t + p + s) (N - (t + p + s)) -
          (3 : Int) ^ (N - (t + p + s)) * (3 : Int) ^ t * periodSum eps (t + s) p) := by
  let M : Nat := t + p + s
  let k : Nat := N - M
  have hMk : M + k = N := Nat.add_sub_of_le hN
  have hstep := orbit_step_formula y eps horb M k
  rw [hMk] at hstep
  have h2N : (2 : Int) ^ N * y N =
      (3 : Int) ^ k * ((2 : Int) ^ M * y M) + (2 : Int) ^ M * periodSum eps M k := by
    rw [← hMk, pow_add_int (2 : Int) M k]
    calc (2 : Int) ^ M * (2 : Int) ^ k * y (M + k)
        = (2 : Int) ^ M * ((2 : Int) ^ k * y (M + k)) := by rw [Int.mul_assoc]
      _ = (2 : Int) ^ M * ((3 : Int) ^ k * y M + periodSum eps M k) := by rw [hMk, hstep]
      _ = (2 : Int) ^ M * ((3 : Int) ^ k * y M) + (2 : Int) ^ M * periodSum eps M k := by
            rw [Int.mul_add]
      _ = (3 : Int) ^ k * ((2 : Int) ^ M * y M) + (2 : Int) ^ M * periodSum eps M k := by
            simp only [Int.mul_left_comm]
  have h3N : (3 : Int) ^ N = (3 : Int) ^ M * (3 : Int) ^ k := by
    rw [← hMk, pow_add_int]
  have hend := archimedean_approx_endpoint_identity y eps horb t p s hper
  rw [h2N, h3N, Int.mul_add]
  have hfactor :
      shadowQ t p * ((3 : Int) ^ k * ((2 : Int) ^ M * y M)) -
        shadowP y eps t p * ((3 : Int) ^ M * (3 : Int) ^ k) =
      (3 : Int) ^ k * (shadowQ t p * ((2 : Int) ^ M * y M) - shadowP y eps t p * (3 : Int) ^ M) := by
    rw [Int.mul_sub]
    have ha : shadowQ t p * ((3 : Int) ^ k * ((2 : Int) ^ M * y M)) =
        (3 : Int) ^ k * (shadowQ t p * ((2 : Int) ^ M * y M)) := by
      simp only [Int.mul_left_comm]
    have hb : shadowP y eps t p * ((3 : Int) ^ M * (3 : Int) ^ k) =
        (3 : Int) ^ k * (shadowP y eps t p * (3 : Int) ^ M) := by
      simp only [Int.mul_assoc, Int.mul_comm]
    rw [ha, hb]
  have hlin :
      shadowQ t p * ((3 : Int) ^ k * ((2 : Int) ^ M * y M)) +
        shadowQ t p * ((2 : Int) ^ M * periodSum eps M k) -
        shadowP y eps t p * ((3 : Int) ^ M * (3 : Int) ^ k) =
      (3 : Int) ^ k * (shadowQ t p * ((2 : Int) ^ M * y M) - shadowP y eps t p * (3 : Int) ^ M) +
        shadowQ t p * ((2 : Int) ^ M * periodSum eps M k) := by
    omega
  rw [hlin, hend]
  rw [Int.mul_sub]
  have ht1 : shadowQ t p * ((2 : Int) ^ M * periodSum eps M k) =
      (2 : Int) ^ M * (shadowQ t p * periodSum eps M k) := by
    simp only [Int.mul_left_comm]
  have ht2 : (3 : Int) ^ k * -((2 : Int) ^ M * (3 : Int) ^ t * periodSum eps (t + s) p) =
      - ((2 : Int) ^ M * ((3 : Int) ^ k * (3 : Int) ^ t * periodSum eps (t + s) p)) := by
    rw [Int.mul_neg]
    congr 1
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [ht1, ht2]
  dsimp only [M, k]
  omega

/-- **Theorem 3a (`archimedean_approx_bound`)**:
    Sharp cleared-denominator Archimedean error bound for every `N ≥ t + p + s`:
    `3^(t+p+s) * |Q * (2^N * y N) - P * 3^N| ≤ Q * 3^N * 2^(t+p+s)`. -/
theorem archimedean_approx_bound (y eps : Nat → Int) (horb : IsOrbit y eps) (hbin : IsBinary eps)
    (t p s N : Nat) (hp : 1 ≤ p)
    (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j))
    (hN : t + p + s ≤ N) :
    (3 : Int) ^ (t + p + s) *
        absInt (shadowQ t p * ((2 : Int) ^ N * y N) - shadowP y eps t p * (3 : Int) ^ N) ≤
      shadowQ t p * (3 : Int) ^ N * (2 : Int) ^ (t + p + s) := by
  let M : Nat := t + p + s
  let k : Nat := N - M
  have hMk : M + k = N := Nat.add_sub_of_le hN
  have hid := archimedean_approx_identity y eps horb t p s N hper hN
  have hQpos : 0 < shadowQ t p := shadowQ_pos t p hp
  have h3kpos : (0 : Int) < (3 : Int) ^ k := three_pow_pos k
  have h3tpos : (0 : Int) < (3 : Int) ^ t := three_pow_pos t
  have h2Mpos : (0 : Int) < (2 : Int) ^ M := two_pow_pos M
  have h3Mpos : (0 : Int) < (3 : Int) ^ M := three_pow_pos M
  -- Bounds on `U = Q * S_k(eps, M)` in `[0, Q * 3^k]`
  have hU_lo : 0 ≤ shadowQ t p * periodSum eps M k :=
    Int.mul_nonneg (Int.le_of_lt hQpos) (periodSum_nonneg eps hbin M k)
  have hU_hi : shadowQ t p * periodSum eps M k ≤ shadowQ t p * (3 : Int) ^ k := by
    have hSk : periodSum eps M k ≤ (3 : Int) ^ k := by
      have hle := periodSum_le eps hbin M k
      have h2k := two_pow_pos k
      omega
    exact Int.mul_le_mul_of_nonneg_left hSk (Int.le_of_lt hQpos)
  -- Bounds on `V = 3^k * 3^t * S_p(eps, t+s)` in `[0, Q * 3^k]`
  have hV_lo : 0 ≤ (3 : Int) ^ k * (3 : Int) ^ t * periodSum eps (t + s) p :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt h3kpos) (Int.le_of_lt h3tpos))
      (periodSum_nonneg eps hbin (t + s) p)
  have hV_hi : (3 : Int) ^ k * (3 : Int) ^ t * periodSum eps (t + s) p ≤
      shadowQ t p * (3 : Int) ^ k := by
    have hSp := periodSum_le eps hbin (t + s) p
    have hmul := Int.mul_le_mul_of_nonneg_left hSp
      (Int.mul_nonneg (Int.le_of_lt h3kpos) (Int.le_of_lt h3tpos))
    have heq : (3 : Int) ^ k * (3 : Int) ^ t * ((3 : Int) ^ p - (2 : Int) ^ p) =
        shadowQ t p * (3 : Int) ^ k := by
      unfold shadowQ
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  -- Hence `|U - V| ≤ Q * 3^k`
  have hUV : absInt (shadowQ t p * periodSum eps M k -
      (3 : Int) ^ k * (3 : Int) ^ t * periodSum eps (t + s) p) ≤
      shadowQ t p * (3 : Int) ^ k :=
    absInt_le_of_bounds (by omega) (by omega)
  -- Multiply by `2^M` and `3^M`
  have habs : absInt (shadowQ t p * ((2 : Int) ^ N * y N) - shadowP y eps t p * (3 : Int) ^ N) ≤
      (2 : Int) ^ M * (shadowQ t p * (3 : Int) ^ k) := by
    rw [hid, absInt_mul_nonneg (Int.le_of_lt h2Mpos)]
    exact Int.mul_le_mul_of_nonneg_left hUV (Int.le_of_lt h2Mpos)
  have hstep := Int.mul_le_mul_of_nonneg_left habs (Int.le_of_lt h3Mpos)
  have hrhs : (3 : Int) ^ M * ((2 : Int) ^ M * (shadowQ t p * (3 : Int) ^ k)) =
      shadowQ t p * (3 : Int) ^ N * (2 : Int) ^ M := by
    rw [← hMk, pow_add_int (3 : Int) M k]
    simp only [Int.mul_left_comm, Int.mul_comm]
  rw [hrhs] at hstep
  exact hstep

/-- **Theorem 3b (`archimedean_approx_bound_cancelled`)**:
    Cancelling `3^(t+p)` using `Q ≤ 3^(t+p)` gives the sharp form directly entering
    both 2D Ridout and the 3D Subspace Theorem:
    `3^s * |Q * (2^N * y N) - P * 3^N| ≤ 2^(t+p+s) * 3^N`. -/
theorem archimedean_approx_bound_cancelled (y eps : Nat → Int)
    (horb : IsOrbit y eps) (hbin : IsBinary eps)
    (t p s N : Nat) (hp : 1 ≤ p)
    (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j))
    (hN : t + p + s ≤ N) :
    (3 : Int) ^ s *
        absInt (shadowQ t p * ((2 : Int) ^ N * y N) - shadowP y eps t p * (3 : Int) ^ N) ≤
      (2 : Int) ^ (t + p + s) * (3 : Int) ^ N := by
  have h1 := archimedean_approx_bound y eps horb hbin t p s N hp hper hN
  have hQle : shadowQ t p ≤ (3 : Int) ^ (t + p) := shadowQ_le_three_pow t p
  have hpos : (0 : Int) ≤ (3 : Int) ^ N * (2 : Int) ^ (t + p + s) :=
    Int.mul_nonneg (Int.le_of_lt (three_pow_pos N)) (Int.le_of_lt (two_pow_pos (t + p + s)))
  have h2 : shadowQ t p * (3 : Int) ^ N * (2 : Int) ^ (t + p + s) ≤
      (3 : Int) ^ (t + p) * ((2 : Int) ^ (t + p + s) * (3 : Int) ^ N) := by
    have hm := Int.mul_le_mul_of_nonneg_right hQle hpos
    calc shadowQ t p * (3 : Int) ^ N * (2 : Int) ^ (t + p + s)
        = shadowQ t p * ((3 : Int) ^ N * (2 : Int) ^ (t + p + s)) := by rw [Int.mul_assoc]
      _ ≤ (3 : Int) ^ (t + p) * ((3 : Int) ^ N * (2 : Int) ^ (t + p + s)) := hm
      _ = (3 : Int) ^ (t + p) * ((2 : Int) ^ (t + p + s) * (3 : Int) ^ N) := by
            simp only [Int.mul_comm]
  have h3 : (3 : Int) ^ (t + p) *
      ((3 : Int) ^ s *
        absInt (shadowQ t p * ((2 : Int) ^ N * y N) - shadowP y eps t p * (3 : Int) ^ N)) ≤
      (3 : Int) ^ (t + p) * ((2 : Int) ^ (t + p + s) * (3 : Int) ^ N) := by
    rw [← Int.mul_assoc, ← pow_add_int (3 : Int) (t + p) s]
    exact Int.le_trans h1 h2
  exact le_of_mul_le_mul_left_pos (three_pow_pos (t + p)) h3

/-! ## Section 7: Theorem 4 — 3D Subspace Product Cancellation (and 2D Ridout Bonus) -/

/-- Exact 2-adic and 3-adic divisibilities of the 3D Subspace vector
    `(x1, x2, x3) = (3^(t+p), 3^t * 2^p, P)`:
    - `2^p ∣ x2` and `2^(t+p+s) ∣ x3` (total 2-adic denominator `2^(t + 2p + s)`),
    - `3^(t+p) ∣ x1` and `3^t ∣ x2` (total 3-adic denominator `3^(2t + p)`),
    - `x1 - x2 = Q`. -/
theorem subspace_3d_divisibilities (y eps : Nat → Int) (horb : IsOrbit y eps)
    (t p s : Nat) (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j)) :
    let x1 : Int := (3 : Int) ^ (t + p)
    let x2 : Int := (3 : Int) ^ t * (2 : Int) ^ p
    let x3 : Int := shadowP y eps t p
    ((2 : Int) ^ p ∣ x2) ∧
    ((2 : Int) ^ (t + p + s) ∣ x3) ∧
    ((3 : Int) ^ (t + p) ∣ x1) ∧
    ((3 : Int) ^ t ∣ x2) ∧
    (x1 - x2 = shadowQ t p) := by
  refine ⟨Int.dvd_mul_left ((3 : Int) ^ t) ((2 : Int) ^ p),
          two_pow_dvd_P y eps horb t p s hper,
          Int.dvd_refl _,
          Int.dvd_mul_right ((3 : Int) ^ t) ((2 : Int) ^ p),
          (shadowQ_eq_sub t p).symm⟩

/-- **Theorem 4 (`subspace_3d_product_cancellation`)**:
    On the 3D Subspace vector `(x1, x2, x3) = (3^(t+p), 3^t * 2^p, P)`, the cleared
    product over `S = {∞, 2, 3}` of:
    - Archimedean linear forms `|L_{∞,1}(x)| = |(x1 - x2) * (2^N y N) - x3 * 3^N|`,
      `L_{∞,2}(x) = x1`, `L_{∞,3}(x) = x2`,
    - 2-adic denominator `D_2 = 1 * 2^p * 2^(t+p+s) = 2^(t + 2*p + s)`,
    - 3-adic denominator `D_3 = 3^(t+p) * 3^t * 1 = 3^(2*t + p)`,
    cancels **BOTH `t` AND `p` IDENTICALLY**, leaving purely `3^(-s)`:
    `3^s * (|(x1 - x2) * (2^N * y N) - x3 * 3^N| * x1 * x2) ≤ 3^N * (2^(t + 2*p + s) * 3^(2*t + p))`. -/
theorem subspace_3d_product_cancellation (y eps : Nat → Int)
    (horb : IsOrbit y eps) (hbin : IsBinary eps)
    (t p s N : Nat) (hp : 1 ≤ p)
    (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j))
    (hN : t + p + s ≤ N) :
    let x1 : Int := (3 : Int) ^ (t + p)
    let x2 : Int := (3 : Int) ^ t * (2 : Int) ^ p
    let x3 : Int := shadowP y eps t p
    let D2 : Int := (2 : Int) ^ (t + 2 * p + s)
    let D3 : Int := (3 : Int) ^ (2 * t + p)
    (3 : Int) ^ s *
        (absInt ((x1 - x2) * ((2 : Int) ^ N * y N) - x3 * (3 : Int) ^ N) * x1 * x2) ≤
      (3 : Int) ^ N * (D2 * D3) := by
  intro x1 x2 x3 D2 D3
  have hx12 : x1 - x2 = shadowQ t p := (shadowQ_eq_sub t p).symm
  have harch := archimedean_approx_bound_cancelled y eps horb hbin t p s N hp hper hN
  have hx1x2_nonneg : 0 ≤ x1 * x2 :=
    Int.mul_nonneg (Int.le_of_lt (three_pow_pos (t + p)))
      (Int.mul_nonneg (Int.le_of_lt (three_pow_pos t)) (Int.le_of_lt (two_pow_pos p)))
  have hmul := Int.mul_le_mul_of_nonneg_right harch hx1x2_nonneg
  have hlhs :
      (3 : Int) ^ s *
          absInt (shadowQ t p * ((2 : Int) ^ N * y N) - shadowP y eps t p * (3 : Int) ^ N) *
          (x1 * x2) =
      (3 : Int) ^ s *
          (absInt ((x1 - x2) * ((2 : Int) ^ N * y N) - x3 * (3 : Int) ^ N) * x1 * x2) := by
    rw [hx12]
    simp only [Int.mul_assoc, x3]
  have hD2 : (2 : Int) ^ (t + p + s) * (2 : Int) ^ p = D2 := by
    change (2 : Int) ^ (t + p + s) * (2 : Int) ^ p = (2 : Int) ^ (t + 2 * p + s)
    rw [← pow_add_int]
    have hexp : t + p + s + p = t + 2 * p + s := by omega
    rw [hexp]
  have hD3 : (3 : Int) ^ (t + p) * (3 : Int) ^ t = D3 := by
    change (3 : Int) ^ (t + p) * (3 : Int) ^ t = (3 : Int) ^ (2 * t + p)
    rw [← pow_add_int]
    have hexp : t + p + t = 2 * t + p := by omega
    rw [hexp]
  have hrhs : (2 : Int) ^ (t + p + s) * (3 : Int) ^ N * (x1 * x2) =
      (3 : Int) ^ N * (D2 * D3) := by
    rw [← hD2, ← hD3]
    change (2 : Int) ^ (t + p + s) * (3 : Int) ^ N *
        ((3 : Int) ^ (t + p) * ((3 : Int) ^ t * (2 : Int) ^ p)) =
      (3 : Int) ^ N * (((2 : Int) ^ (t + p + s) * (2 : Int) ^ p) *
        ((3 : Int) ^ (t + p) * (3 : Int) ^ t))
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- **Bonus (`ridout_2d_product_cancellation`)**:
    Exact cleared 2D Ridout product bound over `S = {∞, 2, 3}` leaving `3^(p - s)`:
    `3^s * (|Q * (2^N * y N) - P * 3^N| * Q) ≤ 3^p * 3^N * (2^(t+p+s) * 3^t)`. -/
theorem ridout_2d_product_cancellation (y eps : Nat → Int)
    (horb : IsOrbit y eps) (hbin : IsBinary eps)
    (t p s N : Nat) (hp : 1 ≤ p)
    (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j))
    (hN : t + p + s ≤ N) :
    (3 : Int) ^ s *
        (absInt (shadowQ t p * ((2 : Int) ^ N * y N) - shadowP y eps t p * (3 : Int) ^ N) *
          shadowQ t p) ≤
      (3 : Int) ^ p * (3 : Int) ^ N * ((2 : Int) ^ (t + p + s) * (3 : Int) ^ t) := by
  have harch := archimedean_approx_bound_cancelled y eps horb hbin t p s N hp hper hN
  have hQpos : 0 ≤ shadowQ t p := Int.le_of_lt (shadowQ_pos t p hp)
  have hQle : shadowQ t p ≤ (3 : Int) ^ (t + p) := shadowQ_le_three_pow t p
  have h1 := Int.mul_le_mul_of_nonneg_right harch hQpos
  have h2 := Int.mul_le_mul_of_nonneg_left hQle
    (Int.mul_nonneg (Int.le_of_lt (two_pow_pos (t + p + s))) (Int.le_of_lt (three_pow_pos N)))
  have h3 := Int.le_trans h1 h2
  have hlhs :
      (3 : Int) ^ s *
          absInt (shadowQ t p * ((2 : Int) ^ N * y N) - shadowP y eps t p * (3 : Int) ^ N) *
          shadowQ t p =
      (3 : Int) ^ s *
          (absInt (shadowQ t p * ((2 : Int) ^ N * y N) - shadowP y eps t p * (3 : Int) ^ N) *
            shadowQ t p) := by
    rw [Int.mul_assoc]
  have hrhs : (2 : Int) ^ (t + p + s) * (3 : Int) ^ N * (3 : Int) ^ (t + p) =
      (3 : Int) ^ p * (3 : Int) ^ N * ((2 : Int) ^ (t + p + s) * (3 : Int) ^ t) := by
    rw [pow_add_int (3 : Int) t p]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hlhs, hrhs] at h3
  exact h3

end Arch4253SubspaceAlgebraicCore

#print axioms Arch4253SubspaceAlgebraicCore.shadowC_eq_diff
#print axioms Arch4253SubspaceAlgebraicCore.shadowP_eq_diff
#print axioms Arch4253SubspaceAlgebraicCore.shadowP_eq_y0_form
#print axioms Arch4253SubspaceAlgebraicCore.two_pow_dvd_P
#print axioms Arch4253SubspaceAlgebraicCore.three_pow_dvd_Q
#print axioms Arch4253SubspaceAlgebraicCore.exact_three_adic_val_Q
#print axioms Arch4253SubspaceAlgebraicCore.archimedean_approx_endpoint_identity
#print axioms Arch4253SubspaceAlgebraicCore.archimedean_approx_identity
#print axioms Arch4253SubspaceAlgebraicCore.archimedean_approx_bound
#print axioms Arch4253SubspaceAlgebraicCore.archimedean_approx_bound_cancelled
#print axioms Arch4253SubspaceAlgebraicCore.subspace_3d_divisibilities
#print axioms Arch4253SubspaceAlgebraicCore.subspace_3d_product_cancellation
#print axioms Arch4253SubspaceAlgebraicCore.ridout_2d_product_cancellation
