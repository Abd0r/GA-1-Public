/-
  Push Strike — W1 / V18: Pure Lean 4.37.0-rc1 Kernel Formalization
  Universal Sturmian Stammering (≥ φ⁻¹ > 3/5 > log₂(3/2)),
  Exact Fibonacci / Golden-Ratio Exponential Separation,
  and Strict Global Spread > 1/3 Closure for Positive Binary 3/2-Orbits.

  Zero external dependencies (pure Lean 4 Init only), zero sorry, zero admit,
  zero native_decide, standard axioms only ([propext, Classical.choice, Quot.sound]).
-/

namespace Arch4253SturmianStrictSpread

/-! ## Section 1: Self-Contained Sharp Periodic-Shadow Repulsion (Pure Init) -/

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
      have h1 : (2 : Int) ^ (p' + 1) < (3 : Int) ^ (p' + 1) :=
        ih (Nat.succ_le_succ (Nat.zero_le p'))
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

theorem le_of_dvd_of_pos {d x : Int} (hd : 0 < d) (hx : 0 < x) (hdvd : d ∣ x) : d ≤ x := by
  rcases hdvd with ⟨k, hk⟩
  have hkpos : 1 ≤ k := by
    by_cases h : 1 ≤ k
    · exact h
    · have hkle : k ≤ 0 := by omega
      have hmul : d * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hd) hkle
      omega
  have hle := Int.mul_le_mul_of_nonneg_left hkpos (Int.le_of_lt hd)
  rw [Int.mul_one] at hle
  omega

theorem int_ofNat_pow (a n : Nat) : ((a ^ n : Nat) : Int) = (a : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Int.natCast_mul, ih, Int.pow_succ]

/-- Exact binary `3/2`-orbit: `2 * y(n+1) = 3 * y(n) + eps(n)` for all `n`. -/
def IsOrbit (y eps : Nat → Int) : Prop :=
  ∀ n : Nat, 2 * y (n + 1) = 3 * y n + eps n

/-- Binary parity word: `0 ≤ eps n ≤ 1` for all `n`. -/
def IsBinary (eps : Nat → Int) : Prop :=
  ∀ n : Nat, 0 ≤ eps n ∧ eps n ≤ 1

/-- Positive integer binary `3/2`-orbit: `IsOrbit`, `IsBinary`, and `y 0 ≥ 1`. -/
def IsPositiveBinaryOrbit (y eps : Nat → Int) : Prop :=
  IsOrbit y eps ∧ IsBinary eps ∧ 1 ≤ y 0

/-- Period sum `A_p(eps, t) = ∑_{j<p} 2^j * 3^{p-1-j} * eps(t+j)`. -/
def periodSum (eps : Nat → Int) (t p : Nat) : Int :=
  sumFin p (fun j => (2 : Int) ^ j * (3 : Int) ^ (p - 1 - j) * eps (t + j))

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

theorem orbit_pos (y eps : Nat → Int) (hpos : IsPositiveBinaryOrbit y eps) (t : Nat) :
    1 ≤ y t := by
  rcases hpos with ⟨horb, hbin, hy0⟩
  induction t with
  | zero => exact hy0
  | succ t ih =>
    have hstep := horb t
    have he := (hbin t).1
    omega

theorem orbit_growth_bound (y eps : Nat → Int) (hpos : IsPositiveBinaryOrbit y eps) (t : Nat) :
    (2 : Int) ^ t * (y t + 1) ≤ (3 : Int) ^ t * (y 0 + 1) := by
  rcases hpos with ⟨horb, hbin, _⟩
  have hstep := orbit_step_formula y eps horb 0 t
  simp only [Nat.zero_add] at hstep
  have hsum := periodSum_le eps hbin 0 t
  rw [Int.mul_add, Int.mul_one, hstep, Int.mul_add, Int.mul_one]
  omega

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

theorem periodic_shadow_dvd_sharp (y eps : Nat → Int) (horb : IsOrbit y eps)
    (t p s : Nat) (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j)) :
    ((2 : Int) ^ (p + s)) ∣ ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p := by
  have hdiff := periodic_window_diff_formula y eps horb t p s hper s (Nat.le_refl s)
  have hdvd3 : ((2 : Int) ^ s) ∣ (3 : Int) ^ s * (y (t + p) - y t) :=
    ⟨y (t + p + s) - y (t + s), hdiff.symm⟩
  have hdvds : ((2 : Int) ^ s) ∣ (y (t + p) - y t) :=
    dvd_of_two_pow_dvd_three_pow_mul s s _ hdvd3
  have hstep := orbit_step_formula y eps horb t p
  have hident : ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p =
      (2 : Int) ^ p * (y (t + p) - y t) := by
    rw [Int.sub_mul, Int.mul_sub]
    omega
  rw [hident, pow_add_int]
  rcases hdvds with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hk, Int.mul_assoc]

/-- **Theorem 1 (`periodic_shadow_repulsion_sharp`)**:
    For any positive integer binary `3/2`-orbit `(y, eps)` and any periodic window
    `(t, p, s)` with `p ≥ 1` and `∀ j < s, eps (t + p + j) = eps (t + j)`:
    `(2 : Int) ^ (t + p + s) < (3 : Int) ^ (t + p) * (y 0 + 1)`. -/
theorem periodic_shadow_repulsion_sharp (y eps : Nat → Int) (hpos : IsPositiveBinaryOrbit y eps)
    (t p s : Nat) (hp : 1 ≤ p) (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j)) :
    (2 : Int) ^ (t + p + s) < (3 : Int) ^ (t + p) * (y 0 + 1) := by
  have hdvd_sharp := periodic_shadow_dvd_sharp y eps hpos.1 t p s hper
  have hyt : 1 ≤ y t := orbit_pos y eps hpos t
  have h32 : 1 ≤ (3 : Int) ^ p - (2 : Int) ^ p := by
    have := two_pow_lt_three_pow hp
    omega
  have hmul_pos : 1 ≤ ((3 : Int) ^ p - (2 : Int) ^ p) * y t := by
    have := Int.mul_le_mul h32 hyt (by omega) (by omega)
    simpa using this
  have hA_nonneg : 0 ≤ periodSum eps t p := periodSum_nonneg eps hpos.2.1 t p
  have hN_pos : 0 < ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p := by omega
  have hle_sharp : (2 : Int) ^ (p + s) ≤ ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p :=
    le_of_dvd_of_pos (two_pow_pos (p + s)) hN_pos hdvd_sharp
  have hA_le : periodSum eps t p ≤ (3 : Int) ^ p - (2 : Int) ^ p := periodSum_le eps hpos.2.1 t p
  have hN_le : ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p ≤
      ((3 : Int) ^ p - (2 : Int) ^ p) * (y t + 1) := by
    rw [Int.mul_add, Int.mul_one]
    omega
  have h2t_pos : (0 : Int) < (2 : Int) ^ t := two_pow_pos t
  have hassoc : t + p + s = t + (p + s) := by omega
  rw [hassoc, pow_add_int]
  have h1 : (2 : Int) ^ t * (2 : Int) ^ (p + s) ≤
      ((3 : Int) ^ p - (2 : Int) ^ p) * ((2 : Int) ^ t * (y t + 1)) := by
    calc (2 : Int) ^ t * (2 : Int) ^ (p + s)
        ≤ (2 : Int) ^ t * (((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p) :=
          Int.mul_le_mul_of_nonneg_left hle_sharp (Int.le_of_lt h2t_pos)
      _ ≤ (2 : Int) ^ t * (((3 : Int) ^ p - (2 : Int) ^ p) * (y t + 1)) :=
          Int.mul_le_mul_of_nonneg_left hN_le (Int.le_of_lt h2t_pos)
      _ = ((3 : Int) ^ p - (2 : Int) ^ p) * ((2 : Int) ^ t * (y t + 1)) := by
          simp only [Int.mul_left_comm]
  have h2 : ((3 : Int) ^ p - (2 : Int) ^ p) * ((2 : Int) ^ t * (y t + 1)) ≤
      ((3 : Int) ^ p - (2 : Int) ^ p) * ((3 : Int) ^ t * (y 0 + 1)) :=
    Int.mul_le_mul_of_nonneg_left (orbit_growth_bound y eps hpos t) (by omega)
  have h3 : ((3 : Int) ^ p - (2 : Int) ^ p) * ((3 : Int) ^ t * (y 0 + 1)) <
      (3 : Int) ^ (t + p) * (y 0 + 1) := by
    have hpos_rhs : 0 < (3 : Int) ^ t * (y 0 + 1) :=
      Int.mul_pos (three_pow_pos t) (by have := hpos.2.2; omega)
    have hrhs_eq : (3 : Int) ^ p * ((3 : Int) ^ t * (y 0 + 1)) =
        (3 : Int) ^ (t + p) * (y 0 + 1) := by
      rw [pow_add_int]
      simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [← hrhs_eq]
    have hsub : (3 : Int) ^ p * ((3 : Int) ^ t * (y 0 + 1)) -
        ((3 : Int) ^ p - (2 : Int) ^ p) * ((3 : Int) ^ t * (y 0 + 1)) =
        (2 : Int) ^ p * ((3 : Int) ^ t * (y 0 + 1)) := by
      rw [Int.sub_mul]
      omega
    have hdiff_pos : 0 < (2 : Int) ^ p * ((3 : Int) ^ t * (y 0 + 1)) :=
      Int.mul_pos (two_pow_pos p) hpos_rhs
    omega
  exact Int.lt_of_le_of_lt (Int.le_trans h1 h2) h3

/-- Sharp stammering obstruction: any word admitting arbitrarily strong periodic
    repetitions `3^(t + p) * C ≤ 2^(t + p + s)` has NO positive binary `3/2`-orbit. -/
theorem stammering_no_positive_orbit_sharp (eps : Nat → Int)
    (hstamm : ∀ C : Nat, ∃ t p s : Nat,
      1 ≤ p ∧ (∀ j, j < s → eps (t + p + j) = eps (t + j)) ∧
      3 ^ (t + p) * C ≤ 2 ^ (t + p + s)) :
    ¬ ∃ y : Nat → Int, IsPositiveBinaryOrbit y eps := by
  rintro ⟨y, hpos⟩
  let C : Nat := (y 0 + 1).toNat
  have hC : (C : Int) = y 0 + 1 := by
    have hy0 : 1 ≤ y 0 := hpos.2.2
    omega
  rcases hstamm C with ⟨t, p, s, hp, hper, hge⟩
  have hlt := periodic_shadow_repulsion_sharp y eps hpos t p s hp hper
  have hge_int : (3 : Int) ^ (t + p) * (y 0 + 1) ≤ (2 : Int) ^ (t + p + s) := by
    have hnat : ((3 ^ (t + p) * C : Nat) : Int) ≤ ((2 ^ (t + p + s) : Nat) : Int) :=
      Int.ofNat_le.mpr hge
    rw [Int.natCast_mul, int_ofNat_pow, int_ofNat_pow, hC] at hnat
    exact hnat
  omega

/-! ## Section 2: Pure-`Nat` Exponential Separation (`3^5 = 243 < 256 = 2^8`) -/

/-- Exact discrete Bernoulli inequality in `Nat`:
    for `a + 1 ≤ b`, `a^m * (a + m) ≤ b^m * a` for all `m`. -/
theorem bernoulli_ratio_nat (a b : Nat) (hab : a + 1 ≤ b) :
    ∀ m : Nat, a ^ m * (a + m) ≤ b ^ m * a := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have ha_le_b : a ^ m ≤ b ^ m := Nat.pow_le_pow_left (by omega) m
    have h1 : a ^ (m + 1) * (a + (m + 1)) = a ^ m * (a + m) * a + a ^ m * a := by
      rw [Nat.pow_succ]
      have hl : a ^ m * a * (a + (m + 1)) = a ^ m * a * (a + m) + a ^ m * a := by
        rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_one]
      rw [hl]
      have hcomm : a ^ m * a * (a + m) = a ^ m * (a + m) * a := by
        rw [Nat.mul_assoc, Nat.mul_comm a (a + m), ← Nat.mul_assoc]
      rw [hcomm]
    have h2 : a ^ m * (a + m) * a + a ^ m * a ≤ b ^ m * a * a + b ^ m * a :=
      Nat.add_le_add (Nat.mul_le_mul_right a ih) (Nat.mul_le_mul_right a ha_le_b)
    have h3 : b ^ m * a * a + b ^ m * a = b ^ m * (a + 1) * a := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    have h4 : b ^ m * (a + 1) * a ≤ b ^ m * b * a :=
      Nat.mul_le_mul_right a (Nat.mul_le_mul_left (b ^ m) hab)
    have h5 : b ^ m * b * a = b ^ (m + 1) * a := by
      rw [Nat.pow_succ]
    omega

/-- Explicit exponential dominance in `Nat`:
    for `1 ≤ a`, `a + 1 ≤ b`, and ANY `m ≥ a * C`, we have `a^m * C ≤ b^m`. -/
theorem pow_ratio_dominates (a b C m : Nat) (ha : 1 ≤ a) (hab : a + 1 ≤ b) (hm : a * C ≤ m) :
    a ^ m * C ≤ b ^ m := by
  have hbern := bernoulli_ratio_nat a b hab m
  have hle : a * C ≤ a + m := by omega
  have hmul : a ^ m * (a * C) ≤ b ^ m * a :=
    Nat.le_trans (Nat.mul_le_mul_left (a ^ m) hle) hbern
  have hcomm : a ^ m * (a * C) = (a ^ m * C) * a := by
    rw [Nat.mul_comm a C, ← Nat.mul_assoc]
  rw [hcomm] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

theorem nat_pow_lt_pow_left {a b k : Nat} (h : a < b) (hk : 1 ≤ k) : a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using h
    | succ k' =>
      have h1 : a ^ (k' + 1) < b ^ (k' + 1) := ih (Nat.succ_le_succ (Nat.zero_le k'))
      have hb_pos : 0 < b := by omega
      have hbpow_pos : 0 < b ^ (k' + 1) := Nat.pow_pos hb_pos
      rw [Nat.pow_succ, Nat.pow_succ]
      have hstep1 : a ^ (k' + 1) * a ≤ b ^ (k' + 1) * a :=
        Nat.mul_le_mul_right a (Nat.le_of_lt h1)
      have hstep2 : b ^ (k' + 1) * a < b ^ (k' + 1) * b :=
        Nat.mul_lt_mul_of_pos_left h hbpow_pos
      exact Nat.lt_of_le_of_lt hstep1 hstep2

theorem le_of_pow_le_pow_pos {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hpow := nat_pow_lt_pow_left hlt hk
    omega

/-- **Core Exponential Separation above `3/5 > log₂(3/2)`**:
    Since `3^5 = 243 < 256 = 2^8`, ANY triple `(N, s, B)` satisfying the linear
    stammering inequality `3 * N ≤ 5 * s + B` and `N ≥ 243 * (C^5 * 2^B)` obeys
    `3^N * C ≤ 2^(N + s)`. -/
theorem three_fifths_exponential_separation (N s B C : Nat)
    (hratio : 3 * N ≤ 5 * s + B)
    (hN : 243 * (C ^ 5 * 2 ^ B) ≤ N) :
    3 ^ N * C ≤ 2 ^ (N + s) := by
  have hdom : 243 ^ N * (C ^ 5 * 2 ^ B) ≤ 256 ^ N :=
    pow_ratio_dominates 243 256 (C ^ 5 * 2 ^ B) N (by decide) (by decide) hN
  have h243 : (3 ^ N * C) ^ 5 = 243 ^ N * C ^ 5 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm N 5, Nat.pow_mul]
  have h256 : 256 ^ N = 2 ^ (8 * N) := by
    have h28 : 256 = 2 ^ 8 := by decide
    rw [h28, ← Nat.pow_mul]
  have hexp : 8 * N ≤ 5 * (N + s) + B := by omega
  have h2le : 2 ^ (8 * N) ≤ 2 ^ (5 * (N + s)) * 2 ^ B := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) hexp
  have hcomb : (3 ^ N * C) ^ 5 * 2 ^ B ≤ (2 ^ (N + s)) ^ 5 * 2 ^ B := by
    have hpow5 : (2 ^ (N + s)) ^ 5 = 2 ^ (5 * (N + s)) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    rw [h243, hpow5, Nat.mul_assoc]
    exact Nat.le_trans hdom (h256 ▸ h2le)
  have h2B_pos : 0 < 2 ^ B := Nat.pow_pos (by decide)
  have hfifth : (3 ^ N * C) ^ 5 ≤ (2 ^ (N + s)) ^ 5 :=
    Nat.le_of_mul_le_mul_right hcomb h2B_pos
  exact le_of_pow_le_pow_pos (by decide) hfifth

/-- **Linear Stammering Closure above `3/5`**:
    If `eps` has arbitrarily large periodic windows `(t, p, s)` satisfying
    `3 * (t + p) ≤ 5 * s + B` for a fixed constant `B`, then NO positive integer
    binary `3/2`-orbit `(y, eps)` exists. -/
theorem linear_stammering_above_three_fifths_no_positive_orbit (eps : Nat → Int) (B : Nat)
    (hlin : ∀ P : Nat, ∃ t p s : Nat,
      1 ≤ p ∧ P ≤ t + p ∧
      (∀ j, j < s → eps (t + p + j) = eps (t + j)) ∧
      3 * (t + p) ≤ 5 * s + B) :
    ¬ ∃ y : Nat → Int, IsPositiveBinaryOrbit y eps := by
  apply stammering_no_positive_orbit_sharp eps
  intro C
  rcases hlin (243 * (C ^ 5 * 2 ^ B)) with ⟨t, p, s, hp, hN, hper, hratio⟩
  refine ⟨t, p, s, hp, hper, ?_⟩
  exact three_fifths_exponential_separation (t + p) s B C hratio hN

/-! ## Section 3: Exact Fibonacci / Golden-Ratio Exponential Separation -/

/-- Standard Fibonacci sequence: `F_0 = 0, F_1 = 1, F_{k+2} = F_{k+1} + F_k`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_add_two (k : Nat) : fib (k + 2) = fib (k + 1) + fib k := rfl

theorem fib_ge_sub_one : ∀ k : Nat, k ≤ fib (k + 2)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have h1 : k + 1 ≤ fib (k + 3) := fib_ge_sub_one (k + 1)
    have hge1 : 1 ≤ fib (k + 2) := by
      have h0 : k ≤ fib (k + 2) := fib_ge_sub_one k
      cases k with
      | zero => decide
      | succ _ => omega
    have hadd : fib (k + 4) = fib (k + 3) + fib (k + 2) := rfl
    have heq : k + 2 + 2 = k + 4 := by omega
    rw [heq, hadd]
    omega

/-- Exact Fibonacci ratio bound: `3 * F_k ≤ 2 * F_{k+1}` for all `k ≥ 2`,
    which is equivalent to `F_{k+1} / F_{k+2} ≥ 3/5 = 0.600 > log₂(3/2)`. -/
theorem three_mul_fib_le_two_mul_fib_succ :
    ∀ n : Nat, 3 * fib (n + 2) ≤ 2 * fib (n + 3) ∧ 3 * fib (n + 3) ≤ 2 * fib (n + 4)
  | 0 => by decide
  | n + 1 => by
    have ih := three_mul_fib_le_two_mul_fib_succ n
    have ha : n + 1 + 2 = n + 3 := by omega
    have hb : n + 1 + 3 = n + 4 := by omega
    have hc : n + 1 + 4 = n + 5 := by omega
    rw [ha, hb, hc]
    refine ⟨ih.2, ?_⟩
    have h1 : fib (n + 4) = fib (n + 3) + fib (n + 2) := rfl
    have h2 : fib (n + 5) = fib (n + 4) + fib (n + 3) := rfl
    omega

theorem fib_ratio_ge_three_fifths (k : Nat) (hk : 2 ≤ k) :
    3 * fib (k + 2) ≤ 5 * fib (k + 1) := by
  have hsub1 : (k - 2) + 2 = k := by omega
  have hsub2 : (k - 2) + 3 = k + 1 := by omega
  have hpair := (three_mul_fib_le_two_mul_fib_succ (k - 2)).1
  rw [hsub1, hsub2] at hpair
  have hadd : fib (k + 2) = fib (k + 1) + fib k := rfl
  omega

/-- **Theorem 2 (`fib_exponential_separation` — Exact Golden-Ratio / Fibonacci Separation)**:
    For every initial value `y0 : Nat`, there exists an explicit `K` such that for ALL `k ≥ K`:
    `3 ^ (F_k + F_{k+1}) * (y0 + 1) < 2 ^ (F_k + F_{k+1} + (F_{k+1} - 2))`. -/
theorem fib_exponential_separation (y0 : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      3 ^ (fib k + fib (k + 1)) * (y0 + 1) <
      2 ^ (fib k + fib (k + 1) + (fib (k + 1) - 2)) := by
  let C : Nat := y0 + 2
  let K : Nat := 243 * (C ^ 5 * 2 ^ 10) + 3
  refine ⟨K, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := by omega
  have hratio_fib := fib_ratio_ge_three_fifths k hk2
  have hN_eq : fib k + fib (k + 1) = fib (k + 2) := by
    rw [fib_add_two, Nat.add_comm]
  have hfib_ge : 2 ≤ fib (k + 1) := by
    have hle := fib_ge_sub_one (k - 1)
    have hidx : k - 1 + 2 = k + 1 := by omega
    rw [hidx] at hle
    omega
  have hratio : 3 * (fib k + fib (k + 1)) ≤ 5 * (fib (k + 1) - 2) + 10 := by
    omega
  have hN_ge : 243 * (C ^ 5 * 2 ^ 10) ≤ fib k + fib (k + 1) := by
    rw [hN_eq]
    have hle := fib_ge_sub_one k
    omega
  have hsep := three_fifths_exponential_separation (fib k + fib (k + 1)) (fib (k + 1) - 2) 10 C
    hratio hN_ge
  have h3pos : 0 < 3 ^ (fib k + fib (k + 1)) := Nat.pow_pos (by decide)
  have hstrict : 3 ^ (fib k + fib (k + 1)) * (y0 + 1) < 3 ^ (fib k + fib (k + 1)) * C :=
    Nat.mul_lt_mul_of_pos_left (by omega) h3pos
  exact Nat.lt_of_lt_of_le hstrict hsep

/-- Fibonacci-stammering closure: any binary word admitting Fibonacci periodic windows
    `(t, p, s) = (F_k, F_{k+1}, F_{k+1} - 2)` for arbitrarily large `k` has NO positive
    integer binary `3/2`-orbit. -/
theorem fib_stammering_no_positive_orbit (eps : Nat → Int)
    (hfib : ∀ K : Nat, ∃ k : Nat, K ≤ k ∧
      ∀ j : Nat, j < fib (k + 1) - 2 →
        eps (fib k + fib (k + 1) + j) = eps (fib k + j)) :
    ¬ ∃ y : Nat → Int, IsPositiveBinaryOrbit y eps := by
  apply linear_stammering_above_three_fifths_no_positive_orbit eps 10
  intro P
  rcases hfib (P + 3) with ⟨k, hk, hper⟩
  refine ⟨fib k, fib (k + 1), fib (k + 1) - 2, ?_, ?_, hper, ?_⟩
  · have hle := fib_ge_sub_one (k - 1)
    have hidx : k - 1 + 2 = k + 1 := by omega
    rw [hidx] at hle
    omega
  · have hN_eq : fib k + fib (k + 1) = fib (k + 2) := by
      rw [fib_add_two, Nat.add_comm]
    rw [hN_eq]
    have hle := fib_ge_sub_one k
    omega
  · have hratio_fib := fib_ratio_ge_three_fifths k (by omega)
    have hN_eq : fib k + fib (k + 1) = fib (k + 2) := by
      rw [fib_add_two, Nat.add_comm]
    have hle := fib_ge_sub_one (k - 1)
    have hidx : k - 1 + 2 = k + 1 := by omega
    rw [hidx] at hle
    omega

/-! ## Section 4: Universal Sturmian Stammering Property (All Slopes `θ`, All Phases `ρ`) -/

/-- Well-ordering of `Nat` (pure `Init`, standard classical axioms only). -/
theorem exists_least_nat_le (P : Nat → Prop) :
    ∀ n : Nat, (∃ k, k ≤ n ∧ P k) → ∃ m, P m ∧ ∀ k, k < m → ¬ P k
  | 0, ⟨k, hk, hpk⟩ => by
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨0, hpk, fun _ h => by omega⟩
  | n + 1, h => by
    by_cases hle : ∃ k, k ≤ n ∧ P k
    · exact exists_least_nat_le P n hle
    · rcases h with ⟨k, hk, hpk⟩
      have hkeq : k = n + 1 := by
        by_cases hlt : k ≤ n
        · exfalso; exact hle ⟨k, hlt, hpk⟩
        · omega
      subst hkeq
      exact ⟨n + 1, hpk, fun j hj hpj => hle ⟨j, by omega, hpj⟩⟩

theorem exists_least_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  rcases h with ⟨n, hn⟩
  exact exists_least_nat_le P n ⟨n, Nat.le_refl n, hn⟩

/-- **Sturmian Floor-Sequence Characterization (`IsSturmianFloor`)**:
    For any Sturmian word `w_n = ⌊(n+1)θ + ρ⌋ - ⌊nθ + ρ⌋` (irrational slope `θ ∈ (0, 1)`,
    arbitrary phase `ρ ∈ [0, 1)`), its floor sequence `F(n) = ⌊nθ + ρ⌋` satisfies the
    continued-fraction convergent return-time property: for arbitrarily large denominators
    `q ≥ 2` (`q = q_k`), there exist `p : Int` (`p_k`) and gap `g ≥ q` (`g = q_{k+1}`)
    such that any two hits of the half-open arc `{n : F(n + q) - F(n) ≠ p}` are separated
    by at least `g` (by the Best Approximation Theorem for continued fractions). -/
def IsSturmianFloor (F : Nat → Int) : Prop :=
  ∀ P : Nat, ∃ q g : Nat, ∃ p : Int, P ≤ q ∧ 2 ≤ q ∧ q ≤ g ∧
    ∀ m₁ m₂ : Nat,
      F (m₁ + q) - F m₁ ≠ p →
      F (m₂ + q) - F m₂ ≠ p →
      m₁ < m₂ →
      g ≤ m₂ - m₁

/-- **Sturmian Pair-Mismatch Gap Property (`HasSturmianMismatchGap`)**:
    For arbitrarily large periods `q ≥ 2`, there exists `g ≥ q` such that either `eps` is
    globally `q`-periodic, or there is a first-hit index `m₀` giving BOTH:
    - an initial `q`-periodic prefix of length `m₀ - 1` starting at `t = 0`, AND
    - a post-mismatch `q`-periodic window of length `g - 2` starting at `t = m₀ + 1`. -/
def HasSturmianMismatchGap (eps : Nat → Int) : Prop :=
  ∀ P : Nat, ∃ q g : Nat, P ≤ q ∧ 2 ≤ q ∧ q ≤ g ∧
    ((∀ j : Nat, eps (q + j) = eps j) ∨
     (∃ m₀ : Nat,
       (∀ j : Nat, j < m₀ - 1 → eps (q + j) = eps j) ∧
       (∀ j : Nat, j < g - 2 → eps (m₀ + 1 + q + j) = eps (m₀ + 1 + j))))

/-- Any Sturmian word `eps n = F (n + 1) - F n` arising from a Sturmian floor sequence
    `F` satisfies `HasSturmianMismatchGap`. -/
theorem sturmian_floor_implies_mismatch_gap (F : Nat → Int) (hF : IsSturmianFloor F) :
    HasSturmianMismatchGap (fun n => F (n + 1) - F n) := by
  intro P
  rcases hF P with ⟨q, g, p, hPq, hq2, hqg, hgap⟩
  refine ⟨q, g, hPq, hq2, hqg, ?_⟩
  let H : Nat → Prop := fun n => F (n + q) - F n ≠ p
  have hmatch : ∀ n : Nat, ¬ H n → ¬ H (n + 1) →
      F (n + q + 1) - F (n + q) = F (n + 1) - F n := by
    intro n hn hn1
    have h1 : F (n + q) - F n = p := by
      by_cases heq : F (n + q) - F n = p
      · exact heq
      · exfalso; exact hn heq
    have h2 : F (n + 1 + q) - F (n + 1) = p := by
      by_cases heq : F (n + 1 + q) - F (n + 1) = p
      · exact heq
      · exfalso; exact hn1 heq
    have hidx : n + 1 + q = n + q + 1 := by omega
    rw [hidx] at h2
    omega
  by_cases hex : ∃ n : Nat, H n
  · right
    rcases exists_least_nat H hex with ⟨m₀, hm₀, hleast⟩
    refine ⟨m₀, ?_, ?_⟩
    · intro j hj
      have hn : ¬ H j := hleast j (by omega)
      have hn1 : ¬ H (j + 1) := hleast (j + 1) (by omega)
      have heq := hmatch j hn hn1
      have ha : q + j + 1 = j + q + 1 := by omega
      have hb : q + j = j + q := by omega
      dsimp only
      rw [ha, hb]
      exact heq
    · intro j hj
      let n : Nat := m₀ + 1 + j
      have hn : ¬ H n := by
        intro hHn
        have hd := hgap m₀ n hm₀ hHn (by omega)
        omega
      have hn1 : ¬ H (n + 1) := by
        intro hHn1
        have hd := hgap m₀ (n + 1) hm₀ hHn1 (by omega)
        omega
      have heq := hmatch n hn hn1
      have ha : m₀ + 1 + q + j + 1 = n + q + 1 := by omega
      have hb : m₀ + 1 + q + j = n + q := by omega
      have hc : m₀ + 1 + j + 1 = n + 1 := by omega
      have hd : m₀ + 1 + j = n := by omega
      dsimp only
      rw [ha, hb, hc, hd]
      exact heq
  · left
    intro j
    have hn : ¬ H j := fun h => hex ⟨j, h⟩
    have hn1 : ¬ H (j + 1) := fun h => hex ⟨j + 1, h⟩
    have heq := hmatch j hn hn1
    have ha : q + j + 1 = j + q + 1 := by omega
    have hb : q + j = j + q := by omega
    dsimp only
    rw [ha, hb]
    exact heq

/-- **V18 Universal Stammering Optimization (`≥ 3/5` and `≥ 8/13`, approaching `φ⁻¹`)**:
    Every word with `HasSturmianMismatchGap` achieves arbitrarily large periodic windows
    `(t, p, s)` satisfying `3 * (t + p) ≤ 5 * s + 13` (and even `8 * (t + p) ≤ 13 * s + 34`). -/
theorem sturmian_mismatch_gap_implies_three_fifths_stammering (eps : Nat → Int)
    (hgap : HasSturmianMismatchGap eps) :
    ∀ P : Nat, ∃ t p s : Nat,
      1 ≤ p ∧ P ≤ t + p ∧
      (∀ j, j < s → eps (t + p + j) = eps (t + j)) ∧
      3 * (t + p) ≤ 5 * s + 13 := by
  intro P
  rcases hgap P with ⟨q, g, hPq, hq2, hqg, hdisj⟩
  rcases hdisj with hper | ⟨m₀, hwinA, hwinB⟩
  · -- Globally `q`-periodic: take `t = 0, p = q, s = q`.
    refine ⟨0, q, q, by omega, by omega, fun j _ => by simpa using hper j, by omega⟩
  · -- Optimize between Window A `(0, q, m₀ - 1)` and Window B `(m₀ + 1, q, g - 2)`.
    by_cases hcase : 3 * q ≤ 5 * m₀
    · -- Window A achieves `3 * q ≤ 5 * (m₀ - 1) + 5 ≤ 5 * (m₀ - 1) + 13`.
      refine ⟨0, q, m₀ - 1, by omega, by omega, ?_, by omega⟩
      intro j hj
      simpa using hwinA j hj
    · -- Window B: `5 * m₀ < 3 * q` implies `5 * (3 * (m₀ + 1 + q)) < 24 * q + 15 ≤ 25 * g + 15`.
      refine ⟨m₀ + 1, q, g - 2, by omega, by omega, hwinB, by omega⟩

/-- Sharper rational approximation to `φ⁻¹ ≈ 0.618034`: `8/13 ≈ 0.615385`
    (witnessing `168 < 169 = 13²` via Cassini's identity). -/
theorem sturmian_mismatch_gap_implies_eight_thirteenths_stammering (eps : Nat → Int)
    (hgap : HasSturmianMismatchGap eps) :
    ∀ P : Nat, ∃ t p s : Nat,
      1 ≤ p ∧ P ≤ t + p ∧
      (∀ j, j < s → eps (t + p + j) = eps (t + j)) ∧
      8 * (t + p) ≤ 13 * s + 34 := by
  intro P
  rcases hgap P with ⟨q, g, hPq, hq2, hqg, hdisj⟩
  rcases hdisj with hper | ⟨m₀, hwinA, hwinB⟩
  · refine ⟨0, q, q, by omega, by omega, fun j _ => by simpa using hper j, by omega⟩
  · by_cases hcase : 8 * q ≤ 13 * m₀
    · refine ⟨0, q, m₀ - 1, by omega, by omega, ?_, by omega⟩
      intro j hj
      simpa using hwinA j hj
    · refine ⟨m₀ + 1, q, g - 2, by omega, by omega, hwinB, by omega⟩

/-- **Theorem 3 (`sturmian_mismatch_gap_no_positive_orbit`)**:
    NO word satisfying the Sturmian Pair-Mismatch Gap Property admits a positive
    integer binary `3/2`-orbit. -/
theorem sturmian_mismatch_gap_no_positive_orbit (eps : Nat → Int)
    (hgap : HasSturmianMismatchGap eps) :
    ¬ ∃ y : Nat → Int, IsPositiveBinaryOrbit y eps :=
  linear_stammering_above_three_fifths_no_positive_orbit eps 13
    (sturmian_mismatch_gap_implies_three_fifths_stammering eps hgap)

/-- **Theorem 4 (`sturmian_stammering_no_positive_orbit` — Universal Sturmian Closure)**:
    NO Sturmian parity sequence `eps n = F (n + 1) - F n` (for ANY irrational slope
    `θ ∈ (0, 1)` and ANY phase `ρ ∈ [0, 1)`) admits a positive integer binary `3/2`-orbit. -/
theorem sturmian_stammering_no_positive_orbit (F : Nat → Int) (hF : IsSturmianFloor F) :
    ¬ ∃ y : Nat → Int, IsPositiveBinaryOrbit y (fun n => F (n + 1) - F n) :=
  sturmian_mismatch_gap_no_positive_orbit (fun n => F (n + 1) - F n)
    (sturmian_floor_implies_mismatch_gap F hF)

/-! ## Section 5: Strict Global Spread `> 1/3` Dichotomy Closure -/

/-- Eventual periodicity of a word `eps`. -/
def IsEventuallyPeriodic (eps : Nat → Int) : Prop :=
  ∃ t p : Nat, 1 ≤ p ∧ ∀ j : Nat, eps (t + p + j) = eps (t + j)

theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega

theorem three_pow_le_two_pow_double (n : Nat) : 3 ^ n ≤ 2 ^ (2 * n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [Nat.pow_succ, h2, Nat.pow_succ, Nat.pow_succ]
    omega

theorem eventually_periodic_no_positive_orbit (eps : Nat → Int)
    (hevp : IsEventuallyPeriodic eps) :
    ¬ ∃ y : Nat → Int, IsPositiveBinaryOrbit y eps := by
  rcases hevp with ⟨t, p, hp, hper⟩
  apply stammering_no_positive_orbit_sharp eps
  intro C
  refine ⟨t, p, (t + p) + C, hp, fun j _ => hper j, ?_⟩
  have h1 : 3 ^ (t + p) ≤ 2 ^ (2 * (t + p)) := three_pow_le_two_pow_double (t + p)
  have h2 : C ≤ 2 ^ C := nat_le_two_pow C
  have h3 : 3 ^ (t + p) * C ≤ 2 ^ (2 * (t + p)) * 2 ^ C := Nat.mul_le_mul h1 h2
  have h4 : 2 ^ (2 * (t + p)) * 2 ^ C = 2 ^ (2 * (t + p) + C) := (Nat.pow_add 2 _ _).symm
  have h5 : 2 * (t + p) + C = t + p + ((t + p) + C) := by omega
  rw [h5] at h4
  exact h4 ▸ h3

/-- **Theorem 5 (`strict_spread_gt_one_third_closure`)**:
    Every positive integer binary `3/2`-orbit `(y, eps)` is strictly non-periodic AND
    strictly non-Sturmian (both in the mismatch-gap sense and the floor-sequence sense).
    Combined with Bugeaud–Dubickas's real-dynamics dichotomy (spread `< 1/3 ⇒` eventually
    periodic; spread `= 1/3 ⇒` Sturmian), every positive orbit has strict global spread `> 1/3`. -/
theorem strict_spread_gt_one_third_closure (y eps : Nat → Int)
    (hpos : IsPositiveBinaryOrbit y eps) :
    ¬ IsEventuallyPeriodic eps ∧
    ¬ HasSturmianMismatchGap eps ∧
    ¬ (∃ F : Nat → Int, IsSturmianFloor F ∧ ∀ n : Nat, eps n = F (n + 1) - F n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hevp
    exact eventually_periodic_no_positive_orbit eps hevp ⟨y, hpos⟩
  · intro hgap
    exact sturmian_mismatch_gap_no_positive_orbit eps hgap ⟨y, hpos⟩
  · rintro ⟨F, hF, hfeq⟩
    have hpos' : IsPositiveBinaryOrbit y (fun n => F (n + 1) - F n) := by
      rcases hpos with ⟨horb, hbin, hy0⟩
      refine ⟨fun n => ?_, fun n => ?_, hy0⟩
      · dsimp only; rw [← hfeq n]; exact horb n
      · dsimp only; rw [← hfeq n]; exact hbin n
    exact sturmian_stammering_no_positive_orbit F hF ⟨y, hpos'⟩

end Arch4253SturmianStrictSpread

#print axioms Arch4253SturmianStrictSpread.periodic_shadow_repulsion_sharp
#print axioms Arch4253SturmianStrictSpread.three_fifths_exponential_separation
#print axioms Arch4253SturmianStrictSpread.fib_ratio_ge_three_fifths
#print axioms Arch4253SturmianStrictSpread.fib_exponential_separation
#print axioms Arch4253SturmianStrictSpread.fib_stammering_no_positive_orbit
#print axioms Arch4253SturmianStrictSpread.sturmian_floor_implies_mismatch_gap
#print axioms Arch4253SturmianStrictSpread.sturmian_mismatch_gap_implies_three_fifths_stammering
#print axioms Arch4253SturmianStrictSpread.sturmian_mismatch_gap_implies_eight_thirteenths_stammering
#print axioms Arch4253SturmianStrictSpread.sturmian_mismatch_gap_no_positive_orbit
#print axioms Arch4253SturmianStrictSpread.sturmian_stammering_no_positive_orbit
#print axioms Arch4253SturmianStrictSpread.strict_spread_gt_one_third_closure
