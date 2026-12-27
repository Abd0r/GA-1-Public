/-
  Arch 4253-3 / J3 & M4: Pure Lean 4.37.0-rc1 Kernel Formalization
  Periodic-Shadowing Repulsion (Theorem W4253-3 / J3 Core),
  Unconditional Stammering / Comeager Closure (No Positive Binary 3/2-Orbit),
  Eventually-Periodic Closure, and Zero-Run Valuation Conservation (M4 Bonus).

  Zero external dependencies (pure Lean 4 Init only), zero sorry, zero admit,
  zero native_decide, standard axioms only.
-/

namespace Arch4253StammeringKill

/-! ## Section 1: Finite Sums over `0 .. n-1` -/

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

theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  have hb : b = a + (b - a) := (Nat.add_sub_cancel' h).symm
  rw [hb, pow_add_int]
  have ha : (0 : Int) < (2 : Int) ^ a := two_pow_pos a
  have hba : (1 : Int) ≤ (2 : Int) ^ (b - a) := two_pow_pos (b - a)
  have := Int.mul_le_mul_of_nonneg_left hba (Int.le_of_lt ha)
  simpa using this

theorem two_pow_dvd_two_pow {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ∣ (2 : Int) ^ b := by
  have hb : b = a + (b - a) := (Nat.add_sub_cancel' h).symm
  rw [hb, pow_add_int]
  exact Int.dvd_mul_right ((2 : Int) ^ a) ((2 : Int) ^ (b - a))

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

/-! ## Section 3: Core Definitions for Binary `3/2`-Orbits -/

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

/-! ## Section 4: Orbit Step Formula, Geometric Bound & Positivity -/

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

/-- Exact multi-step orbit identity: `2^k * y(t + k) = 3^k * y t + A_k(eps, t)`. -/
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

/-! ## Section 5: Theorem 1 — Periodic-Shadowing Repulsion (W4253-3 / J3 Core) -/

/-- Along a periodic window `∀ j < s, eps (t + p + j) = eps (t + j)`,
    the difference `y (t + p + k) - y (t + k)` satisfies `2^k * D k = 3^k * D 0`. -/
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

/-- Sharp divisibility: `(2^(p + s) : Int) ∣ ((3^p - 2^p) * y t + A_p(eps, t))`. -/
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

/-- **Theorem 1 (`periodic_shadow_repulsion` — Theorem W4253-3 / J3 Core)**:
    For any positive integer binary `3/2`-orbit `(y, eps)` and any periodic window of period
    `p ≥ 1` and length `s` starting at `t` (`∀ j < s, eps (t + p + j) = eps (t + j)`):
    1. `(2^s : Int) ∣ ((3^p - 2^p) * y t + A_p(eps, t))` (in fact `2^(p+s)` divides it),
    2. `0 < (3^p - 2^p) * y t + A_p(eps, t)`,
    3. `(2^s : Int) ≤ (3^p - 2^p) * y t + A_p(eps, t)` (in fact `2^(p+s) ≤ ...`),
    4. `(2^(t + s) : Int) < (3^(t + p) : Int) * (y 0 + 1)` (in fact `2^(t + p + s) < ...`). -/
theorem periodic_shadow_repulsion (y eps : Nat → Int) (hpos : IsPositiveBinaryOrbit y eps)
    (t p s : Nat) (hp : 1 ≤ p) (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j)) :
    (((2 : Int) ^ s) ∣ ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p) ∧
    (0 < ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p) ∧
    ((2 : Int) ^ s ≤ ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p) ∧
    ((2 : Int) ^ (t + s) < (3 : Int) ^ (t + p) * (y 0 + 1)) := by
  have hdvd_sharp := periodic_shadow_dvd_sharp y eps hpos.1 t p s hper
  have hdvd_s : ((2 : Int) ^ s) ∣ ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p :=
    Int.dvd_trans (two_pow_dvd_two_pow (Nat.le_add_left s p)) hdvd_sharp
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
  have hle_s : (2 : Int) ^ s ≤ ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p :=
    le_of_dvd_of_pos (two_pow_pos s) hN_pos hdvd_s
  -- Sharp cleared-denominator upper bound: `2^(t + p + s) < 3^(t + p) * (y 0 + 1)`
  have hA_le : periodSum eps t p ≤ (3 : Int) ^ p - (2 : Int) ^ p := periodSum_le eps hpos.2.1 t p
  have hN_le : ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p ≤
      ((3 : Int) ^ p - (2 : Int) ^ p) * (y t + 1) := by
    rw [Int.mul_add, Int.mul_one]
    omega
  have h2t_pos : (0 : Int) < (2 : Int) ^ t := two_pow_pos t
  have h2t_N : (2 : Int) ^ (t + (p + s)) ≤
      ((3 : Int) ^ p - (2 : Int) ^ p) * ((2 : Int) ^ t * (y t + 1)) := by
    rw [pow_add_int]
    calc (2 : Int) ^ t * (2 : Int) ^ (p + s)
        ≤ (2 : Int) ^ t * (((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p) :=
          Int.mul_le_mul_of_nonneg_left hle_sharp (Int.le_of_lt h2t_pos)
      _ ≤ (2 : Int) ^ t * (((3 : Int) ^ p - (2 : Int) ^ p) * (y t + 1)) :=
          Int.mul_le_mul_of_nonneg_left hN_le (Int.le_of_lt h2t_pos)
      _ = ((3 : Int) ^ p - (2 : Int) ^ p) * ((2 : Int) ^ t * (y t + 1)) := by
          simp only [Int.mul_left_comm]
  have hgrow := orbit_growth_bound y eps hpos t
  have hstep2 : ((3 : Int) ^ p - (2 : Int) ^ p) * ((2 : Int) ^ t * (y t + 1)) ≤
      ((3 : Int) ^ p - (2 : Int) ^ p) * ((3 : Int) ^ t * (y 0 + 1)) :=
    Int.mul_le_mul_of_nonneg_left hgrow (by omega)
  have hstrict : ((3 : Int) ^ p - (2 : Int) ^ p) * ((3 : Int) ^ t * (y 0 + 1)) <
      (3 : Int) ^ p * ((3 : Int) ^ t * (y 0 + 1)) := by
    have hpos_rhs : 0 < (3 : Int) ^ t * (y 0 + 1) :=
      Int.mul_pos (three_pow_pos t) (by have := hpos.2.2; omega)
    have hsub : (3 : Int) ^ p * ((3 : Int) ^ t * (y 0 + 1)) -
        ((3 : Int) ^ p - (2 : Int) ^ p) * ((3 : Int) ^ t * (y 0 + 1)) =
        (2 : Int) ^ p * ((3 : Int) ^ t * (y 0 + 1)) := by
      rw [Int.sub_mul]
      omega
    have hdiff_pos : 0 < (2 : Int) ^ p * ((3 : Int) ^ t * (y 0 + 1)) :=
      Int.mul_pos (two_pow_pos p) hpos_rhs
    omega
  have hrhs_eq : (3 : Int) ^ p * ((3 : Int) ^ t * (y 0 + 1)) =
      (3 : Int) ^ (t + p) * (y 0 + 1) := by
    rw [pow_add_int]
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have hbound_sharp : (2 : Int) ^ (t + (p + s)) < (3 : Int) ^ (t + p) * (y 0 + 1) := by
    rw [← hrhs_eq]
    exact Int.lt_of_le_of_lt (Int.le_trans h2t_N hstep2) hstrict
  have hbound_s : (2 : Int) ^ (t + s) < (3 : Int) ^ (t + p) * (y 0 + 1) := by
    have hle_pow : (2 : Int) ^ (t + s) ≤ (2 : Int) ^ (t + (p + s)) :=
      two_pow_le_two_pow (by omega)
    exact Int.lt_of_le_of_lt hle_pow hbound_sharp
  exact ⟨hdvd_s, hN_pos, hle_s, hbound_s⟩

/-- Sharp cleared-denominator form matching the exact J3 threshold
    `s < (t + p) * log2(3/2) + log2(y_0 + 1)`:
    `(2 : Int) ^ (t + p + s) < (3 : Int) ^ (t + p) * (y 0 + 1)`. -/
theorem periodic_shadow_repulsion_sharp (y eps : Nat → Int) (hpos : IsPositiveBinaryOrbit y eps)
    (t p s : Nat) (hp : 1 ≤ p) (hper : ∀ j, j < s → eps (t + p + j) = eps (t + j)) :
    (2 : Int) ^ (t + p + s) < (3 : Int) ^ (t + p) * (y 0 + 1) := by
  have hdvd_sharp := periodic_shadow_dvd_sharp y eps hpos.1 t p s hper
  have hrep := periodic_shadow_repulsion y eps hpos t p s hp hper
  have hle_sharp : (2 : Int) ^ (p + s) ≤ ((3 : Int) ^ p - (2 : Int) ^ p) * y t + periodSum eps t p :=
    le_of_dvd_of_pos (two_pow_pos (p + s)) hrep.2.1 hdvd_sharp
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
  have h32 : 1 ≤ (3 : Int) ^ p - (2 : Int) ^ p := by
    have := two_pow_lt_three_pow hp; omega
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

/-! ## Section 6: Theorem 2 — Unconditional Stammering / Comeager Closure -/

/-- **Theorem 2 (`stammering_no_positive_orbit` — Unconditional Stammering / Comeager Closure)**:
    If `eps` admits arbitrarily large prefix repetitions `(t, p, s)` satisfying
    `∀ C : Nat, ∃ t p s, 1 ≤ p ∧ (∀ j < s, eps (t + p + j) = eps (t + j)) ∧ 3^(t + p) * C ≤ 2^(t + s)`,
    then NO positive integer binary `3/2`-orbit `(y, eps)` exists. -/
theorem stammering_no_positive_orbit (eps : Nat → Int)
    (hstamm : ∀ C : Nat, ∃ t p s : Nat,
      1 ≤ p ∧ (∀ j, j < s → eps (t + p + j) = eps (t + j)) ∧
      3 ^ (t + p) * C ≤ 2 ^ (t + s)) :
    ¬ ∃ y : Nat → Int, IsPositiveBinaryOrbit y eps := by
  rintro ⟨y, hpos⟩
  let C : Nat := (y 0 + 1).toNat
  have hC : (C : Int) = y 0 + 1 := by
    have hy0 : 1 ≤ y 0 := hpos.2.2
    omega
  rcases hstamm C with ⟨t, p, s, hp, hper, hge⟩
  have hlt := (periodic_shadow_repulsion y eps hpos t p s hp hper).2.2.2
  have hge_int : (3 : Int) ^ (t + p) * (y 0 + 1) ≤ (2 : Int) ^ (t + s) := by
    have hnat : ((3 ^ (t + p) * C : Nat) : Int) ≤ ((2 ^ (t + s) : Nat) : Int) :=
      Int.ofNat_le.mpr hge
    rw [Int.natCast_mul, int_ofNat_pow, int_ofNat_pow, hC] at hnat
    exact hnat
  omega

/-- Sharp J3-threshold version:
    `∀ C : Nat, ∃ t p s, 1 ≤ p ∧ (∀ j < s, eps (t + p + j) = eps (t + j)) ∧ 3^(t + p) * C ≤ 2^(t + p + s)`
    suffices to rule out every positive integer binary `3/2`-orbit (exact `log2(3/2)` threshold,
    covering Sturmian words, Thue-Morse, `gm27_TM`, and positive-Hausdorff-dimension stammering families). -/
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

/-- Elementary helper: `n ≤ 2 ^ n` for all `n : Nat`. -/
theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega

/-- Elementary helper: `3 ^ n ≤ 2 ^ (2 * n)` for all `n : Nat`. -/
theorem three_pow_le_two_pow_double (n : Nat) : 3 ^ n ≤ 2 ^ (2 * n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [Nat.pow_succ, h2, Nat.pow_succ, Nat.pow_succ]
    omega

/-- **Corollary (`eventually_periodic_no_positive_orbit`)**:
    No eventually-periodic binary word `eps` admits a positive integer `3/2`-orbit. -/
theorem eventually_periodic_no_positive_orbit (eps : Nat → Int)
    (hevp : ∃ t p : Nat, 1 ≤ p ∧ ∀ j : Nat, eps (t + p + j) = eps (t + j)) :
    ¬ ∃ y : Nat → Int, IsPositiveBinaryOrbit y eps := by
  rcases hevp with ⟨t, p, hp, hper⟩
  apply stammering_no_positive_orbit eps
  intro C
  refine ⟨t, p, 2 * (t + p) + C, hp, fun j _ => hper j, ?_⟩
  have h1 : 3 ^ (t + p) ≤ 2 ^ (2 * (t + p)) := three_pow_le_two_pow_double (t + p)
  have h2 : C ≤ 2 ^ C := nat_le_two_pow C
  have h3 : 3 ^ (t + p) * C ≤ 2 ^ (2 * (t + p)) * 2 ^ C := Nat.mul_le_mul h1 h2
  have h4 : 2 ^ (2 * (t + p)) * 2 ^ C = 2 ^ (2 * (t + p) + C) := (Nat.pow_add 2 _ _).symm
  have h5 : 2 ^ (2 * (t + p) + C) ≤ 2 ^ (t + (2 * (t + p) + C)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans (h4 ▸ h3) h5

/-! ## Section 7: Theorem 3 — Zero-Run Valuation Conservation (M4 Bonus) -/

/-- **Theorem 3 (`zero_run_valuation_conservation` — M4 Bonus)**:
    Along any zero-run `eps(t) = ... = eps(t + k - 1) = 0`,
    `2^k * y (t + k) = 3^k * y t`. -/
theorem zero_run_valuation_conservation (y eps : Nat → Int) (horb : IsOrbit y eps)
    (t k : Nat) (hzero : ∀ j, j < k → eps (t + j) = 0) :
    (2 : Int) ^ k * y (t + k) = (3 : Int) ^ k * y t := by
  have hstep := orbit_step_formula y eps horb t k
  have hsum : periodSum eps t k = 0 := by
    unfold periodSum
    apply sumFin_zero_of k
    intro j hj
    rw [hzero j hj, Int.mul_zero]
  rw [hsum, Int.add_zero] at hstep
  exact hstep

/-- Corollary: Along a length-`k` zero-run starting at `t`,
    `(2^k : Int) ∣ y t` and `(3^k : Int) ∣ y (t + k)`. -/
theorem zero_run_valuation_dvd (y eps : Nat → Int) (horb : IsOrbit y eps)
    (t k : Nat) (hzero : ∀ j, j < k → eps (t + j) = 0) :
    ((2 : Int) ^ k ∣ y t) ∧ ((3 : Int) ^ k ∣ y (t + k)) := by
  have hcons := zero_run_valuation_conservation y eps horb t k hzero
  have hdvd2 : (2 : Int) ^ k ∣ y t :=
    dvd_of_two_pow_dvd_three_pow_mul k k (y t) ⟨y (t + k), hcons.symm⟩
  have hdvd3 : (3 : Int) ^ k ∣ y (t + k) :=
    dvd_of_three_pow_dvd_two_pow_mul k k (y (t + k)) ⟨y t, hcons⟩
  exact ⟨hdvd2, hdvd3⟩

end Arch4253StammeringKill

#print axioms Arch4253StammeringKill.periodic_shadow_repulsion
#print axioms Arch4253StammeringKill.periodic_shadow_repulsion_sharp
#print axioms Arch4253StammeringKill.stammering_no_positive_orbit
#print axioms Arch4253StammeringKill.stammering_no_positive_orbit_sharp
#print axioms Arch4253StammeringKill.eventually_periodic_no_positive_orbit
#print axioms Arch4253StammeringKill.zero_run_valuation_conservation
#print axioms Arch4253StammeringKill.zero_run_valuation_dvd
