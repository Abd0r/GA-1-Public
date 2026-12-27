/-
  Arch 4253-3 (Z10): Pure Lean 4.37.0-rc1 Kernel Formalization
  Exact Integer / Polynomial Core of Bi-Local Carry-Shadow Invariance,
  Finite Telescoping Evaluation, d = 2 Casoratian y0-Cancellation,
  All-d Supercritical I5 & Reciprocal Conservation Laws, Quadratic
  Carry-Shadow Recurrence, Bilinear Orbit Convolution, Orbit Lattice
  Shadow Convergence, and Rational-r0 Perfect-Square Pole-Residue
  Factorization (Bridge A Forced 2^L-Divisibility).

  Zero external dependencies (pure Lean 4 Init only), zero sorry, zero admit,
  zero native_decide, zero custom axiom, standard axioms only.
-/

namespace Arch4253CarryShadowCore

/-! ## Section 1: Finite Sums over `0 .. n-1` & Elementary Arithmetic Helpers -/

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

theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_sub (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_neg (n : Nat) (f : Nat → Int) :
    sumFin n (fun i => -f i) = -(sumFin n f) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.add_mul]

theorem sumFin_telescope (n : Nat) (g : Nat → Int) :
    sumFin n (fun i => g (i + 1) - g i) = g n - g 0 := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_split (a b : Nat) (f : Nat → Int) :
    sumFin (a + b) f = sumFin a f + sumFin b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumFin]
  | succ b ih =>
    rw [Nat.add_succ, sumFin_succ, sumFin_succ, ih]
    omega

theorem sumFin_succ_shift (n : Nat) (f : Nat → Int) :
    sumFin (n + 1) f = f 0 + sumFin n (fun k => f (k + 1)) := by
  have h := sumFin_split 1 n f
  rw [Nat.add_comm 1 n] at h
  rw [h]
  simp only [sumFin, Int.zero_add]
  have hcongr : sumFin n (fun j => f (1 + j)) = sumFin n (fun k => f (k + 1)) :=
    sumFin_congr n _ _ (fun k _ => by rw [Nat.add_comm 1 k])
  rw [hcongr]

theorem pow_add_int (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem pow_mul_int (a : Int) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, pow_add_int, Int.pow_succ, ih]

theorem pow_pos_of_pos (a : Int) (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih ha

theorem pow_lt_pow_of_lt (a b : Int) (ha : 0 < a) (hab : a < b) :
    ∀ n : Nat, 0 < n → a ^ n < b ^ n := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero =>
      rw [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.pow_succ, Int.pow_zero, Int.one_mul]
      exact hab
    | succ k ih =>
      have hb : 0 < b := by omega
      have h1 : a ^ (k + 1) < b ^ (k + 1) := ih (Nat.succ_pos k)
      have hb_pow : 0 < b ^ (k + 1) := pow_pos_of_pos b hb (k + 1)
      rw [Int.pow_succ a (k + 1), Int.pow_succ b (k + 1)]
      have hstep1 : a ^ (k + 1) * a < b ^ (k + 1) * a := Int.mul_lt_mul_of_pos_right h1 ha
      have hstep2 : b ^ (k + 1) * a < b ^ (k + 1) * b := Int.mul_lt_mul_of_pos_left hab hb_pow
      exact Int.lt_trans hstep1 hstep2

theorem odd_eq_two_mul_add_one (c : Int) (hodd : c % 2 ≠ 0) :
    ∃ q : Int, c = 2 * q + 1 := by
  refine ⟨c / 2, ?_⟩
  omega

theorem odd_mul_odd (a b : Int) (ha : a % 2 ≠ 0) (hb : b % 2 ≠ 0) :
    (a * b) % 2 ≠ 0 := by
  rcases odd_eq_two_mul_add_one a ha with ⟨qa, rfl⟩
  rcases odd_eq_two_mul_add_one b hb with ⟨qb, rfl⟩
  have h : (2 * qa + 1) * (2 * qb + 1) = 2 * (2 * qa * qb + qa + qb) + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_add, Int.mul_add]
    have hq : 2 * qa * (2 * qb) = 2 * (2 * qa * qb) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    omega
  rw [h]
  omega

theorem odd_pow (a : Int) (ha : a % 2 ≠ 0) (k : Nat) : (a ^ k) % 2 ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ]
    exact odd_mul_odd (a ^ k) a ih ha

theorem dvd_of_two_pow_dvd_odd_mul (L : Nat) (c : Int) (hodd : c % 2 ≠ 0) :
    ∀ x : Int, (2 : Int) ^ L ∣ c * x → (2 : Int) ^ L ∣ x := by
  induction L with
  | zero =>
    intro x _
    exact Int.one_dvd x
  | succ L ih =>
    intro x h
    rw [Int.pow_succ] at h ⊢
    have h2 : (2 : Int) ∣ c * x := Int.dvd_trans (Int.dvd_mul_left ((2 : Int) ^ L) 2) h
    rcases odd_eq_two_mul_add_one c hodd with ⟨q, hq⟩
    have h2x : (2 : Int) ∣ x := by
      rcases h2 with ⟨k, hk⟩
      refine ⟨k - q * x, ?_⟩
      have h1 : (2 * q + 1) * x = 2 * (q * x) + x := by
        rw [Int.add_mul, Int.one_mul, Int.mul_assoc]
      rw [hq, h1] at hk
      omega
    rcases h2x with ⟨x', hx'⟩
    subst hx'
    have h' : (2 : Int) ^ L ∣ c * x' := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hmul : 2 * (c * x') = 2 * ((2 : Int) ^ L * k) := by
        calc 2 * (c * x') = c * (2 * x') := by
              rw [← Int.mul_assoc, Int.mul_comm 2 c, Int.mul_assoc]
          _ = (2 : Int) ^ L * 2 * k := hk
          _ = 2 * ((2 : Int) ^ L * k) := by
              rw [Int.mul_assoc, Int.mul_left_comm]
      omega
    rcases ih x' h' with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    calc 2 * x' = 2 * ((2 : Int) ^ L * m) := by rw [hm]
      _ = (2 : Int) ^ L * 2 * m := by
        rw [← Int.mul_assoc, Int.mul_comm 2 ((2 : Int) ^ L), Int.mul_assoc]

/-! ## Section 2: Core Algebraic Definitions -/

/-- Exact general `(p/q)`-orbit: `q * y(n + 1) = p * y(n) + eps(n)` for all `n`. -/
def IsPQOrbit (p q : Int) (y eps : Nat → Int) : Prop :=
  ∀ n : Nat, q * y (n + 1) = p * y n + eps n

/-- Exact integer-scaled `(p/q)`-shadow: `p * r(n) - q * r(n + 1) = D * eps(n)` for all `n`. -/
def IsScaledPQShadow (p q D : Int) (r eps : Nat → Int) : Prop :=
  ∀ n : Nat, p * r n - q * r (n + 1) = D * eps n

/-- Forward-shifted formal power series `f_+(n) = f(n + 1)`. -/
def shiftedSeries (f : Nat → Int) (n : Nat) : Int :=
  f (n + 1)

/-- Formal power-series multiplication by `(p*z - q)`:
    `[z^n] ((p*z - q) * f(z)) = (if n = 0 then 0 else p * f(n - 1)) - q * f(n)`. -/
def mulPzSubQ (p q : Int) (f : Nat → Int) (n : Nat) : Int :=
  (if n = 0 then 0 else p * f (n - 1)) - q * f n

/-- Degree strictly less than `m`: all coefficients at indices `k ≥ m` vanish. -/
def degLt (P : Nat → Int) (m : Nat) : Prop :=
  ∀ k : Nat, m ≤ k → P k = 0

/-- Cauchy convolution `(a * b)(n) = ∑_{i=0}^{n} a(i) * b(n - i)`. -/
def cauchy (a b : Nat → Int) (n : Nat) : Int :=
  sumFin (n + 1) (fun i => a i * b (n - i))

/-- Cleared evaluation of polynomial `P` of degree `< m` at `z = q/p`:
    `evalPQ P p q m = p^(m - 1) * P(q/p) = ∑_{k=0}^{m-1} P(k) * q^k * p^(m - 1 - k)`. -/
def evalPQ (P : Nat → Int) (p q : Int) (m : Nat) : Int :=
  sumFin m (fun k => P k * q ^ k * p ^ (m - 1 - k))

/-- Cleared `d = 2` Hermite-Pade evaluation at `z = q/p`, `F = -p * X`:
    `evalH_d2_pq Q0 Q1 Q2 p q M X = evalPQ Q0 - p*X * evalPQ Q1 + p^2*X^2 * evalPQ Q2`. -/
def evalH_d2_pq (Q0 Q1 Q2 : Nat → Int) (p q : Int) (M : Nat) (X : Int) : Int :=
  evalPQ Q0 p q M - p * X * evalPQ Q1 p q M + p ^ 2 * X ^ 2 * evalPQ Q2 p q M

/-- Quadratic carry-shadow potential `Psi_D(r) = r * (D - q * r)`. -/
def psiD (D q r : Int) : Int :=
  r * (D - q * r)

/-- Exact orbit lattice hyperplane `Λ_orb(L)`:
    `-p^L * x + q^L * y - A_L * z = 0`. -/
def InOrbitLattice (p q A_L : Int) (L : Nat) (x y z : Int) : Prop :=
  -(p ^ L) * x + q ^ L * y - A_L * z = 0

/-- Exact `d = 2` rational-`r_0` shear polynomial `Q_0(z)` corresponding to `r_0 = u / v`:
    `Q_0(z) = v^2 (pz - q)^2 A_0(z) - p u v (pz - q) A_1(z) + p^2 u^2 A_2(z)`. -/
def shearQ0 (p q u v : Int) (A0 A1 A2 : Nat → Int) (n : Nat) : Int :=
  v * v * mulPzSubQ p q (mulPzSubQ p q A0) n
    - p * u * v * mulPzSubQ p q A1 n
    + p * p * u * u * A2 n

/-- Exact `d = 2` rational-`r_0` shear polynomial `Q_1(z)`:
    `Q_1(z) = v^2 (pz - q) A_1(z) - 2 p u v A_2(z)`. -/
def shearQ1 (p q u v : Int) (A1 A2 : Nat → Int) (n : Nat) : Int :=
  v * v * mulPzSubQ p q A1 n - 2 * p * u * v * A2 n

/-- Exact `d = 2` rational-`r_0` shear polynomial `Q_2(z) = v^2 A_2(z)`. -/
def shearQ2 (v : Int) (A2 : Nat → Int) (n : Nat) : Int :=
  v * v * A2 n

/-! ## Section 3 (Pillar 1): Exact Bi-Local Shadow-Orbit Invariance & Generating-Series Identity -/

/-- One-step bi-local shadow-orbit invariance (`N6.s31 I1`, `Z3 Identity Z3.1`):
    `q * (D * y(n + 1) + r(n + 1)) = p * (D * y(n) + r(n))`. -/
theorem shadow_orbit_step_invariance
    (p q D : Int) (y r eps : Nat → Int)
    (horb : IsPQOrbit p q y eps) (hsh : IsScaledPQShadow p q D r eps)
    (n : Nat) :
    q * (D * y (n + 1) + r (n + 1)) = p * (D * y n + r n) := by
  have ho := horb n
  have hs := hsh n
  have h1 : q * (D * y (n + 1)) = D * (q * y (n + 1)) := by
    rw [← Int.mul_assoc, Int.mul_comm q D, Int.mul_assoc]
  rw [Int.mul_add, h1, ho, Int.mul_add]
  have h2 : D * (p * y n) = p * (D * y n) := by
    rw [← Int.mul_assoc, Int.mul_comm D p, Int.mul_assoc]
  rw [h2, Int.mul_add]
  omega

/-- Closed-form bi-local shadow-orbit invariance (`ξ_n = (p/q)^n ξ_0` in pure `Int`):
    `q^n * (D * y(n) + r(n)) = p^n * (D * y(0) + r(0))`. -/
theorem shadow_orbit_closed_form
    (p q D : Int) (y r eps : Nat → Int)
    (horb : IsPQOrbit p q y eps) (hsh : IsScaledPQShadow p q D r eps)
    (n : Nat) :
    q ^ n * (D * y n + r n) = p ^ n * (D * y 0 + r 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := shadow_orbit_step_invariance p q D y r eps horb hsh n
    calc q ^ (n + 1) * (D * y (n + 1) + r (n + 1))
        = q ^ n * (q * (D * y (n + 1) + r (n + 1))) := by
          rw [Int.pow_succ, Int.mul_assoc]
      _ = q ^ n * (p * (D * y n + r n)) := by rw [hstep]
      _ = p * (q ^ n * (D * y n + r n)) := by
          rw [← Int.mul_assoc, Int.mul_comm (q ^ n) p, Int.mul_assoc]
      _ = p * (p ^ n * (D * y 0 + r 0)) := by rw [ih]
      _ = p ^ (n + 1) * (D * y 0 + r 0) := by
          rw [Int.pow_succ, Int.mul_comm (p ^ n) p, Int.mul_assoc]

/-- Exact orbit generating-series identity:
    `[z^n] ((pz - q) * Y_+(z) + F_eps(z)) = if n = 0 then -p * y(0) else 0`. -/
theorem orbit_generating_series_identity
    (p q : Int) (y eps : Nat → Int) (horb : IsPQOrbit p q y eps) (n : Nat) :
    mulPzSubQ p q (shiftedSeries y) n + eps n =
      if n = 0 then -(p * y 0) else 0 := by
  cases n with
  | zero =>
    have h0 := horb 0
    simp only [mulPzSubQ, shiftedSeries, ↓reduceIte]
    omega
  | succ k =>
    have hk := horb (k + 1)
    simp only [mulPzSubQ, shiftedSeries, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel]
    omega

/-- Exact scaled-shadow generating-series identity:
    `[z^n] ((pz - q) * R_+(z) - D * F_eps(z)) = if n = 0 then -p * r(0) else 0`. -/
theorem shadow_generating_series_identity
    (p q D : Int) (r eps : Nat → Int) (hsh : IsScaledPQShadow p q D r eps) (n : Nat) :
    mulPzSubQ p q (shiftedSeries r) n - D * eps n =
      if n = 0 then -(p * r 0) else 0 := by
  cases n with
  | zero =>
    have h0 := hsh 0
    simp only [mulPzSubQ, shiftedSeries, ↓reduceIte]
    omega
  | succ k =>
    have hk := hsh (k + 1)
    simp only [mulPzSubQ, shiftedSeries, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel]
    omega

/-- Exact bi-local generating-series cancellation (`(pz - q) * (D * Y_+ + R_+) = -p * ξ` in `ℤ[[z]]`):
    `mulPzSubQ p q (fun n => D * Y_+ n + R_+ n) n = if n = 0 then -(p * (D * y 0 + r 0)) else 0`. -/
theorem bilocal_series_cancellation
    (p q D : Int) (y r eps : Nat → Int)
    (horb : IsPQOrbit p q y eps) (hsh : IsScaledPQShadow p q D r eps)
    (n : Nat) :
    mulPzSubQ p q (fun k => D * shiftedSeries y k + shiftedSeries r k) n =
      if n = 0 then -(p * (D * y 0 + r 0)) else 0 := by
  cases n with
  | zero =>
    have h0 := shadow_orbit_step_invariance p q D y r eps horb hsh 0
    simp only [mulPzSubQ, shiftedSeries, ↓reduceIte]
    omega
  | succ k =>
    have hk := shadow_orbit_step_invariance p q D y r eps horb hsh (k + 1)
    simp only [mulPzSubQ, shiftedSeries, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel]
    omega

/-! ## Section 4 (Pillar 2): Finite Telescoping Evaluation Identity & d = 2 Casoratian Cancellation -/

theorem evalPQ_congr (P Q : Nat → Int) (p q : Int) (m : Nat)
    (h : ∀ k, k < m → P k = Q k) :
    evalPQ P p q m = evalPQ Q p q m := by
  unfold evalPQ
  apply sumFin_congr m
  intro k hk
  rw [h k hk]

theorem evalPQ_add (P Q : Nat → Int) (p q : Int) (m : Nat) :
    evalPQ (fun k => P k + Q k) p q m = evalPQ P p q m + evalPQ Q p q m := by
  unfold evalPQ
  rw [← sumFin_add]
  apply sumFin_congr m
  intro k _
  simp only [Int.add_mul]

theorem evalPQ_sub (P Q : Nat → Int) (p q : Int) (m : Nat) :
    evalPQ (fun k => P k - Q k) p q m = evalPQ P p q m - evalPQ Q p q m := by
  unfold evalPQ
  rw [← sumFin_sub]
  apply sumFin_congr m
  intro k _
  simp only [Int.sub_mul]

theorem evalPQ_neg (P : Nat → Int) (p q : Int) (m : Nat) :
    evalPQ (fun k => -P k) p q m = -(evalPQ P p q m) := by
  unfold evalPQ
  rw [← sumFin_neg]
  apply sumFin_congr m
  intro k _
  simp only [Int.neg_mul]

theorem evalPQ_mul_left (c : Int) (P : Nat → Int) (p q : Int) (m : Nat) :
    evalPQ (fun k => c * P k) p q m = c * evalPQ P p q m := by
  unfold evalPQ
  rw [← sumFin_mul_left]
  apply sumFin_congr m
  intro k _
  simp only [Int.mul_assoc]

/-- Extending the degree window of `evalPQ` from `m` to `L ≥ m` for `degLt P m`
    multiplies by `p ^ (L - m)`. -/
theorem evalPQ_extend (P : Nat → Int) (p q : Int) (m L : Nat)
    (_hm : 0 < m) (hmL : m ≤ L) (hdeg : degLt P m) :
    evalPQ P p q L = p ^ (L - m) * evalPQ P p q m := by
  unfold evalPQ
  have hsplit : L = m + (L - m) := by omega
  have hLsum : sumFin L (fun k => P k * q ^ k * p ^ (L - 1 - k)) =
      sumFin (m + (L - m)) (fun k => P k * q ^ k * p ^ (L - 1 - k)) := by
    rw [← hsplit]
  rw [hLsum, sumFin_split m (L - m)]
  have htail : sumFin (L - m) (fun j => P (m + j) * q ^ (m + j) * p ^ (L - 1 - (m + j))) = 0 := by
    apply sumFin_zero_of
    intro j _
    have hge : m ≤ m + j := by omega
    rw [hdeg (m + j) hge]
    simp
  rw [htail, Int.add_zero, ← sumFin_mul_left]
  apply sumFin_congr m
  intro k hk
  have hexp : L - 1 - k = (L - m) + (m - 1 - k) := by omega
  rw [hexp, pow_add_int]
  calc P k * q ^ k * (p ^ (L - m) * p ^ (m - 1 - k))
      = P k * q ^ k * p ^ (L - m) * p ^ (m - 1 - k) := by rw [← Int.mul_assoc]
    _ = p ^ (L - m) * (P k * q ^ k) * p ^ (m - 1 - k) := by
        rw [Int.mul_comm (P k * q ^ k) (p ^ (L - m))]
    _ = p ^ (L - m) * (P k * q ^ k * p ^ (m - 1 - k)) := by rw [Int.mul_assoc]

/-- Exact finite telescoping evaluation of `(p*z - q) * B(z)` at `z = q/p`:
    `evalPQ (mulPzSubQ p q B) p q L = -(q ^ L * B (L - 1))` for all `0 < L`. -/
theorem evalPQ_mulPzSubQ (B : Nat → Int) (p q : Int) (L : Nat) (hL : 0 < L) :
    evalPQ (mulPzSubQ p q B) p q L = -(q ^ L * B (L - 1)) := by
  unfold evalPQ
  let g : Nat → Int := fun k => if k = 0 then 0 else q ^ k * p ^ (L - k) * B (k - 1)
  have hterm : ∀ n, n < L →
      mulPzSubQ p q B n * q ^ n * p ^ (L - 1 - n) = -(g (n + 1) - g n) := by
    intro n hn
    cases n with
    | zero =>
      simp only [mulPzSubQ, g, ↓reduceIte, Nat.one_ne_zero, Nat.zero_add,
        Nat.sub_zero, Int.zero_sub, Int.sub_zero, Int.pow_zero, Int.mul_one, Int.neg_mul]
      rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [Int.mul_assoc q (B 0), Int.mul_comm (B 0), ← Int.mul_assoc]
    | succ k =>
      simp only [mulPzSubQ, g, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel]
      have hexp1 : L - 1 - (k + 1) = L - (k + 1 + 1) := by omega
      have hexp2 : L - (k + 1) = (L - (k + 1 + 1)) + 1 := by omega
      have ht1 : p * B k * q ^ (k + 1) * p ^ (L - 1 - (k + 1)) =
          q ^ (k + 1) * p ^ (L - (k + 1)) * B k := by
        rw [hexp1, hexp2, Int.pow_succ p (L - (k + 1 + 1))]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have ht2 : q * B (k + 1) * q ^ (k + 1) * p ^ (L - 1 - (k + 1)) =
          q ^ (k + 1 + 1) * p ^ (L - (k + 1 + 1)) * B (k + 1) := by
        rw [hexp1, Int.pow_succ q (k + 1)]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [Int.sub_mul, Int.sub_mul, ht1, ht2]
      omega
  have hsum := sumFin_congr L
    (fun n => mulPzSubQ p q B n * q ^ n * p ^ (L - 1 - n))
    (fun n => -(g (n + 1) - g n))
    hterm
  rw [hsum, sumFin_neg, sumFin_telescope]
  have hL0 : L ≠ 0 := by omega
  simp only [g, hL0, ↓reduceIte, Nat.sub_self, Int.pow_zero, Int.mul_one, Int.sub_zero]

/-- Vanishing of `evalPQ (mulPzSubQ p q P) p q (m + 1)` whenever `degLt P m`. -/
theorem evalPQ_mulPzSubQ_zero_of_degLt (P : Nat → Int) (p q : Int) (m : Nat)
    (hdeg : degLt P m) :
    evalPQ (mulPzSubQ p q P) p q (m + 1) = 0 := by
  rw [evalPQ_mulPzSubQ P p q (m + 1) (Nat.succ_pos m)]
  have hpm : P m = 0 := hdeg m (Nat.le_refl m)
  simp [hpm]

/-- Exact Finite-Algebraic Telescoping Evaluation Identity (`Z4 Thm Z4.2`):
    For `0 < m ≤ L`, `degLt P m`, and any `B : Nat → Int` with
    `∀ n < L, P n + mulPzSubQ p q B n = 0`:
    `p ^ (L - m) * evalPQ P p q m = q ^ L * B (L - 1)`. -/
theorem finite_telescoping_eval_identity
    (P B : Nat → Int) (p q : Int) (m L : Nat)
    (hm : 0 < m) (hmL : m ≤ L) (hdeg : degLt P m)
    (hrel : ∀ n, n < L → P n + mulPzSubQ p q B n = 0) :
    p ^ (L - m) * evalPQ P p q m = q ^ L * B (L - 1) := by
  have hL : 0 < L := by omega
  rw [← evalPQ_extend P p q m L hm hmL hdeg]
  have hneg : evalPQ P p q L = evalPQ (fun n => -(mulPzSubQ p q B n)) p q L := by
    apply evalPQ_congr
    intro n hn
    have h0 := hrel n hn
    omega
  rw [hneg, evalPQ_neg, evalPQ_mulPzSubQ B p q L hL]
  omega

/-- Exact `d = 2` Casoratian `y_0`-invariance (`Z4 Thm Z4.3`):
    Replacing `A1_i` by `D1_i = A1_i - 2 * p * y0 * A2_i` leaves the 2×2
    Casoratian `D1_1 * A2_2 - D1_2 * A2_1 = A1_1 * A2_2 - A1_2 * A2_1` invariant. -/
theorem d2_casoratian_y0_invariance (p y0 A1_1 A2_1 A1_2 A2_2 : Int) :
    (A1_1 - 2 * p * y0 * A2_1) * A2_2 - (A1_2 - 2 * p * y0 * A2_2) * A2_1 =
    A1_1 * A2_2 - A1_2 * A2_1 := by
  rw [Int.sub_mul, Int.sub_mul]
  have hcancel : 2 * p * y0 * A2_1 * A2_2 = 2 * p * y0 * A2_2 * A2_1 := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  omega

/-- Exact `d = 2` 2-vector elimination of BOTH `(p * xi)^2` and `y_0` (`Z4 Thm Z4.3`):
    From `(p * xi) * D1_i + (p * xi)^2 * A2_i = C * b_i` (`i = 1, 2`),
    `C * (A2_2 * b_1 - A2_1 * b_2) = (p * xi) * (A1_1 * A2_2 - A1_2 * A2_1)`. -/
theorem d2_two_vector_elimination
    (p xi y0 C A1_1 A2_1 b1 A1_2 A2_2 b2 : Int)
    (h1 : (p * xi) * (A1_1 - 2 * p * y0 * A2_1) + (p * xi) ^ 2 * A2_1 = C * b1)
    (h2 : (p * xi) * (A1_2 - 2 * p * y0 * A2_2) + (p * xi) ^ 2 * A2_2 = C * b2) :
    C * (A2_2 * b1 - A2_1 * b2) = (p * xi) * (A1_1 * A2_2 - A1_2 * A2_1) := by
  have hcas := d2_casoratian_y0_invariance p y0 A1_1 A2_1 A1_2 A2_2
  let D1_1 := A1_1 - 2 * p * y0 * A2_1
  let D1_2 := A1_2 - 2 * p * y0 * A2_2
  calc C * (A2_2 * b1 - A2_1 * b2)
      = A2_2 * (C * b1) - A2_1 * (C * b2) := by
        rw [Int.mul_sub]
        have t1 : C * (A2_2 * b1) = A2_2 * (C * b1) := by
          rw [← Int.mul_assoc, Int.mul_comm C A2_2, Int.mul_assoc]
        have t2 : C * (A2_1 * b2) = A2_1 * (C * b2) := by
          rw [← Int.mul_assoc, Int.mul_comm C A2_1, Int.mul_assoc]
        rw [t1, t2]
    _ = A2_2 * ((p * xi) * D1_1 + (p * xi) ^ 2 * A2_1)
        - A2_1 * ((p * xi) * D1_2 + (p * xi) ^ 2 * A2_2) := by
        rw [← h1, ← h2]
    _ = (p * xi) * (D1_1 * A2_2 - D1_2 * A2_1) := by
        rw [Int.mul_add A2_2, Int.mul_add A2_1, Int.mul_sub (p * xi) (D1_1 * A2_2) (D1_2 * A2_1)]
        have s1 : A2_2 * ((p * xi) * D1_1) = (p * xi) * (D1_1 * A2_2) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have s2 : A2_1 * ((p * xi) * D1_2) = (p * xi) * (D1_2 * A2_1) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have s3 : A2_2 * ((p * xi) ^ 2 * A2_1) = A2_1 * ((p * xi) ^ 2 * A2_2) := by
          simp only [Int.mul_left_comm, Int.mul_comm]
        omega
    _ = (p * xi) * (A1_1 * A2_2 - A1_2 * A2_1) := by rw [hcas]

/-- Exact `d = 2` 3-vector Casoratian orthogonality (`Z4 Thm Z4.3`):
    For any 3 vectors satisfying `(p * xi) * D1_i + (p * xi)^2 * A2_i = C * b_i`
    with `W_ij = A1_i * A2_j - A1_j * A2_i`,
    `C * (W_23 * b_1 - W_13 * b_2 + W_12 * b_3) = 0`. -/
theorem d2_three_vector_orthogonality
    (p xi y0 C A1_1 A2_1 b1 A1_2 A2_2 b2 A1_3 A2_3 b3 : Int)
    (h1 : (p * xi) * (A1_1 - 2 * p * y0 * A2_1) + (p * xi) ^ 2 * A2_1 = C * b1)
    (h2 : (p * xi) * (A1_2 - 2 * p * y0 * A2_2) + (p * xi) ^ 2 * A2_2 = C * b2)
    (h3 : (p * xi) * (A1_3 - 2 * p * y0 * A2_3) + (p * xi) ^ 2 * A2_3 = C * b3) :
    C * ((A1_2 * A2_3 - A1_3 * A2_2) * b1
       - (A1_1 * A2_3 - A1_3 * A2_1) * b2
       + (A1_1 * A2_2 - A1_2 * A2_1) * b3) = 0 := by
  let D1_1 := A1_1 - 2 * p * y0 * A2_1
  let D1_2 := A1_2 - 2 * p * y0 * A2_2
  let D1_3 := A1_3 - 2 * p * y0 * A2_3
  let W23 := A1_2 * A2_3 - A1_3 * A2_2
  let W13 := A1_1 * A2_3 - A1_3 * A2_1
  let W12 := A1_1 * A2_2 - A1_2 * A2_1
  have hW23 : W23 = D1_2 * A2_3 - D1_3 * A2_2 :=
    (d2_casoratian_y0_invariance p y0 A1_2 A2_2 A1_3 A2_3).symm
  have hW13 : W13 = D1_1 * A2_3 - D1_3 * A2_1 :=
    (d2_casoratian_y0_invariance p y0 A1_1 A2_1 A1_3 A2_3).symm
  have hW12 : W12 = D1_1 * A2_2 - D1_2 * A2_1 :=
    (d2_casoratian_y0_invariance p y0 A1_1 A2_1 A1_2 A2_2).symm
  have hdetD : W23 * D1_1 - W13 * D1_2 + W12 * D1_3 = 0 := by
    rw [hW23, hW13, hW12]
    rw [Int.sub_mul (D1_2 * A2_3) (D1_3 * A2_2) D1_1,
        Int.sub_mul (D1_1 * A2_3) (D1_3 * A2_1) D1_2,
        Int.sub_mul (D1_1 * A2_2) (D1_2 * A2_1) D1_3]
    have t1 : D1_2 * A2_3 * D1_1 = D1_1 * A2_3 * D1_2 := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t2 : D1_3 * A2_2 * D1_1 = D1_1 * A2_2 * D1_3 := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t3 : D1_3 * A2_1 * D1_2 = D1_2 * A2_1 * D1_3 := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hdetA : W23 * A2_1 - W13 * A2_2 + W12 * A2_3 = 0 := by
    rw [hW23, hW13, hW12]
    rw [Int.sub_mul (D1_2 * A2_3) (D1_3 * A2_2) A2_1,
        Int.sub_mul (D1_1 * A2_3) (D1_3 * A2_1) A2_2,
        Int.sub_mul (D1_1 * A2_2) (D1_2 * A2_1) A2_3]
    have t1 : D1_2 * A2_3 * A2_1 = D1_2 * A2_1 * A2_3 := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    have t2 : D1_3 * A2_2 * A2_1 = D1_3 * A2_1 * A2_2 := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    have t3 : D1_1 * A2_3 * A2_2 = D1_1 * A2_2 * A2_3 := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    omega
  have hlin : C * (W23 * b1 - W13 * b2 + W12 * b3) =
      W23 * (C * b1) - W13 * (C * b2) + W12 * (C * b3) := by
    rw [Int.mul_add, Int.mul_sub]
    have e1 : C * (W23 * b1) = W23 * (C * b1) := by
      rw [← Int.mul_assoc, Int.mul_comm C W23, Int.mul_assoc]
    have e2 : C * (W13 * b2) = W13 * (C * b2) := by
      rw [← Int.mul_assoc, Int.mul_comm C W13, Int.mul_assoc]
    have e3 : C * (W12 * b3) = W12 * (C * b3) := by
      rw [← Int.mul_assoc, Int.mul_comm C W12, Int.mul_assoc]
    rw [e1, e2, e3]
  change C * (W23 * b1 - W13 * b2 + W12 * b3) = 0
  rw [hlin, ← h1, ← h2, ← h3]
  change W23 * ((p * xi) * D1_1 + (p * xi) ^ 2 * A2_1)
       - W13 * ((p * xi) * D1_2 + (p * xi) ^ 2 * A2_2)
       + W12 * ((p * xi) * D1_3 + (p * xi) ^ 2 * A2_3) = 0
  have hregroup :
      W23 * ((p * xi) * D1_1 + (p * xi) ^ 2 * A2_1)
      - W13 * ((p * xi) * D1_2 + (p * xi) ^ 2 * A2_2)
      + W12 * ((p * xi) * D1_3 + (p * xi) ^ 2 * A2_3) =
      (p * xi) * (W23 * D1_1 - W13 * D1_2 + W12 * D1_3)
      + (p * xi) ^ 2 * (W23 * A2_1 - W13 * A2_2 + W12 * A2_3) := by
    rw [Int.mul_add W23, Int.mul_add W13, Int.mul_add W12,
        Int.mul_add (p * xi) (W23 * D1_1 - W13 * D1_2) (W12 * D1_3),
        Int.mul_sub (p * xi) (W23 * D1_1) (W13 * D1_2),
        Int.mul_add ((p * xi) ^ 2) (W23 * A2_1 - W13 * A2_2) (W12 * A2_3),
        Int.mul_sub ((p * xi) ^ 2) (W23 * A2_1) (W13 * A2_2)]
    have a1 : W23 * ((p * xi) * D1_1) = (p * xi) * (W23 * D1_1) := by
      rw [← Int.mul_assoc, Int.mul_comm W23 (p * xi), Int.mul_assoc]
    have a2 : W13 * ((p * xi) * D1_2) = (p * xi) * (W13 * D1_2) := by
      rw [← Int.mul_assoc, Int.mul_comm W13 (p * xi), Int.mul_assoc]
    have a3 : W12 * ((p * xi) * D1_3) = (p * xi) * (W12 * D1_3) := by
      rw [← Int.mul_assoc, Int.mul_comm W12 (p * xi), Int.mul_assoc]
    have b1' : W23 * ((p * xi) ^ 2 * A2_1) = (p * xi) ^ 2 * (W23 * A2_1) := by
      rw [← Int.mul_assoc, Int.mul_comm W23 ((p * xi) ^ 2), Int.mul_assoc]
    have b2' : W13 * ((p * xi) ^ 2 * A2_2) = (p * xi) ^ 2 * (W13 * A2_2) := by
      rw [← Int.mul_assoc, Int.mul_comm W13 ((p * xi) ^ 2), Int.mul_assoc]
    have b3' : W12 * ((p * xi) ^ 2 * A2_3) = (p * xi) ^ 2 * (W12 * A2_3) := by
      rw [← Int.mul_assoc, Int.mul_comm W12 ((p * xi) ^ 2), Int.mul_assoc]
    omega
  rw [hregroup, hdetD, hdetA]
  simp

/-! ## Section 5 (Pillar 3): All-`d` Supercritical `I5` Scaling & Reciprocal Conservation Laws -/

/-- Exact all-`d` `I5` scaling identity (`Z4 Thm Z4.5`):
    For `L ≤ d * m`, `q ^ L * p ^ (d * m - L) * p ^ m = q ^ L * p ^ ((d + 1) * m - L)`. -/
theorem all_d_I5_scaling_identity (p q : Int) (d m L : Nat) (hL : L ≤ d * m) :
    q ^ L * p ^ (d * m - L) * p ^ m = q ^ L * p ^ ((d + 1) * m - L) := by
  rw [Int.mul_assoc, ← pow_add_int]
  have hexp : d * m - L + m = (d + 1) * m - L := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hexp]

/-- Exact supercritical `I5` exponent splitting (`Z4 Thm Z4.5`):
    For `d * m ≤ L ≤ (d + 1) * m`, `p ^ (L - d * m) * p ^ ((d + 1) * m - L) = p ^ m`. -/
theorem all_d_supercritical_exponent_identity (p : Int) (d m L : Nat)
    (hlo : d * m ≤ L) (hhi : L ≤ (d + 1) * m) :
    p ^ (L - d * m) * p ^ ((d + 1) * m - L) = p ^ m := by
  rw [← pow_add_int]
  have hexp : (L - d * m) + ((d + 1) * m - L) = m := by
    rw [Nat.add_mul, Nat.one_mul] at hhi ⊢
    omega
  rw [hexp]

/-- General reciprocal conservation law (`Z8 Thm Z8.2`) in the supercritical band `d * m ≤ L ≤ (d + 1) * m`:
    `(p ^ (L - d * m) * q ^ (d * m)) * (p ^ ((d + 1) * m - L) * q ^ (L - d * m)) = p ^ m * q ^ L`. -/
theorem reciprocal_conservation_general (p q : Int) (d m L : Nat)
    (hlo : d * m ≤ L) (hhi : L ≤ (d + 1) * m) :
    (p ^ (L - d * m) * q ^ (d * m)) * (p ^ ((d + 1) * m - L) * q ^ (L - d * m)) =
      p ^ m * q ^ L := by
  have hp := all_d_supercritical_exponent_identity p d m L hlo hhi
  have hq : q ^ (d * m) * q ^ (L - d * m) = q ^ L := by
    rw [← pow_add_int]
    have h : d * m + (L - d * m) = L := by omega
    rw [h]
  calc (p ^ (L - d * m) * q ^ (d * m)) * (p ^ ((d + 1) * m - L) * q ^ (L - d * m))
      = (p ^ (L - d * m) * p ^ ((d + 1) * m - L)) * (q ^ (d * m) * q ^ (L - d * m)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = p ^ m * q ^ L := by rw [hp, hq]

/-- Exact reciprocal conservation at critical degree ratio `L = (d + 1) * m` (`d ≥ 1`, `Z8 Thm Z8.2`):
    both `p ^ m * q ^ L = p ^ (L - d * m) * q ^ L` and
    `p ^ m * q ^ L * q ^ (d * m) = q ^ L * p ^ (L - d * m) * q ^ (d * m)`. -/
theorem reciprocal_conservation_at_critical_alpha (p q : Int) (d m L : Nat)
    (_hd : 1 ≤ d) (hL : L = (d + 1) * m) :
    p ^ m * q ^ L = p ^ (L - d * m) * q ^ L ∧
    (p ^ m) * (q ^ L) * (q ^ (d * m)) = (q ^ L) * (p ^ (L - d * m)) * (q ^ (d * m)) := by
  have hexp : L - d * m = m := by
    rw [hL, Nat.add_mul, Nat.one_mul]
    omega
  constructor
  · rw [hexp]
  · rw [hexp, Int.mul_comm (p ^ m) (q ^ L)]

/-- Exact `3/2` supercritical window witness (`log_2 3 < 8/5`): `3^5 < 2^8` (`243 < 256`). -/
theorem three_pow_five_lt_two_pow_eight : (3 : Int) ^ 5 < (2 : Int) ^ 8 := by decide

/-- Exact `3/2` lower exponent witness (`log_2 3 > 3/2`): `2^3 < 3^2` (`8 < 9`). -/
theorem two_pow_three_lt_three_pow_two : (2 : Int) ^ 3 < (3 : Int) ^ 2 := by decide

/-- Exact `3/2` subcritical `d = 1` margin (`q^2/p = 4/3 > 1`, `p^2 < q^4`): `3^2 < 2^4` (`9 < 16`). -/
theorem three_pow_two_lt_two_pow_four : (3 : Int) ^ 2 < (2 : Int) ^ 4 := by decide

/-- Exact `5/4` base growth witness: `4^3 < 5^3` (`64 < 125`). -/
theorem four_pow_three_lt_five_pow_three : (4 : Int) ^ 3 < (5 : Int) ^ 3 := by decide

/-- Exact `5/4` `q^2/p > 1` witness: `5 < 4^2` (`5 < 16`). -/
theorem five_lt_four_sq : (5 : Int) < (4 : Int) ^ 2 := by decide

/-- Exact scaled `d = 2` supercritical window inequality for all `k > 0`:
    `3 ^ (5 * k) < 2 ^ (8 * k)` (so `m = 5k, L = 8k` satisfies `3^m < 2^L` and `(2 + 1)m - L = 7k`). -/
theorem d2_supercritical_window_pow_ineq (k : Nat) (hk : 0 < k) :
    (3 : Int) ^ (5 * k) < (2 : Int) ^ (8 * k) := by
  rw [pow_mul_int 3 5 k, pow_mul_int 2 8 k]
  exact pow_lt_pow_of_lt ((3 : Int) ^ 5) ((2 : Int) ^ 8) (by decide)
    three_pow_five_lt_two_pow_eight k hk

/-! ## Section 6 (Pillar 4): Quadratic Carry-Shadow Recurrence, Bilinear Orbit Convolution & Orbit Lattice Identity -/

/-- Exact Quadratic Carry-Shadow Potential Recurrence (`Z7-1A`):
    With `Psi_D(D, q, r) = r * (D - q * r)`, under `p * r_t - q * r_next = D * eps_t`:
    `q * Psi_D(D, q, r_next) - p * Psi_D(D, q, r_t) =`
    `  2 * D * eps_t * (p * r_t - D * eps_t) - p * (p - q) * r_t * r_t + D * D * eps_t * (eps_t - 1)`. -/
theorem quadratic_carry_shadow_recurrence
    (p q D r_t r_next eps_t : Int)
    (hstep : p * r_t - q * r_next = D * eps_t) :
    q * psiD D q r_next - p * psiD D q r_t =
      2 * D * eps_t * (p * r_t - D * eps_t)
      - p * (p - q) * r_t * r_t
      + D * D * eps_t * (eps_t - 1) := by
  unfold psiD
  have hqr : q * r_next = p * r_t - D * eps_t := by omega
  have hlhs1 : q * (r_next * (D - q * r_next)) =
      (p * r_t - D * eps_t) * (D - (p * r_t - D * eps_t)) := by
    rw [← Int.mul_assoc, hqr]
  rw [hlhs1]
  have hA : (p * r_t - D * eps_t) * (D - (p * r_t - D * eps_t)) =
      p * r_t * D - p * r_t * (p * r_t) + p * r_t * (D * eps_t)
      - D * eps_t * D + D * eps_t * (p * r_t) - D * eps_t * (D * eps_t) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    omega
  have hB : p * (r_t * (D - q * r_t)) = p * r_t * D - p * q * (r_t * r_t) := by
    rw [Int.mul_sub, Int.mul_sub, ← Int.mul_assoc]
    have t1 : p * (r_t * (q * r_t)) = p * q * (r_t * r_t) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [t1]
  have hR1 : 2 * D * eps_t * (p * r_t - D * eps_t) =
      2 * (p * r_t * (D * eps_t)) - 2 * (D * eps_t * (D * eps_t)) := by
    rw [Int.mul_sub]
    have t1 : 2 * D * eps_t * (p * r_t) = 2 * (p * r_t * (D * eps_t)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have t2 : 2 * D * eps_t * (D * eps_t) = 2 * (D * eps_t * (D * eps_t)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [t1, t2]
  have hR2 : p * (p - q) * r_t * r_t = p * r_t * (p * r_t) - p * q * (r_t * r_t) := by
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
    have t1 : p * p * r_t * r_t = p * r_t * (p * r_t) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    have t2 : p * q * r_t * r_t = p * q * (r_t * r_t) := by
      simp only [Int.mul_assoc]
    rw [t1, t2]
  have hR3 : D * D * eps_t * (eps_t - 1) = D * eps_t * (D * eps_t) - D * eps_t * D := by
    rw [Int.mul_sub, Int.mul_one]
    have t1 : D * D * eps_t * eps_t = D * eps_t * (D * eps_t) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    have t2 : D * D * eps_t = D * eps_t * D := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [t1, t2]
  have hcomm : D * eps_t * (p * r_t) = p * r_t * (D * eps_t) := Int.mul_comm _ _
  rw [hA, hB, hR1, hR2, hR3, hcomm]
  omega

/-- Binary-digit specialization (`eps_t ∈ {0, 1}`) of the quadratic carry-shadow recurrence:
    the `D^2 * eps_t * (eps_t - 1)` term vanishes identically. -/
theorem quadratic_carry_shadow_recurrence_binary
    (p q D r_t r_next eps_t : Int)
    (hstep : p * r_t - q * r_next = D * eps_t)
    (hbin : eps_t = 0 ∨ eps_t = 1) :
    q * psiD D q r_next - p * psiD D q r_t =
      2 * D * eps_t * (p * r_t - D * eps_t) - p * (p - q) * r_t * r_t := by
  rw [quadratic_carry_shadow_recurrence p q D r_t r_next eps_t hstep]
  rcases hbin with rfl | rfl <;> simp

/-- Exact Bilinear Orbit Convolution Identity (`Z7-2A`):
    Under `IsPQOrbit p q y eps`, for every `k < L`:
    `q * (y k * y (L - k) - y (k + 1) * y (L - k - 1)) = y k * eps (L - 1 - k) - y (L - 1 - k) * eps k`. -/
theorem bilinear_orbit_convolution_identity
    (p q : Int) (y eps : Nat → Int) (horb : IsPQOrbit p q y eps)
    (L k : Nat) (hk : k < L) :
    q * (y k * y (L - k) - y (k + 1) * y (L - k - 1)) =
      y k * eps (L - 1 - k) - y (L - 1 - k) * eps k := by
  have hj1 : L - k = (L - 1 - k) + 1 := by omega
  have hj2 : L - k - 1 = L - 1 - k := by omega
  rw [hj2, hj1]
  have h1 := horb (L - 1 - k)
  have h2 := horb k
  rw [Int.mul_sub]
  have t1 : q * (y k * y ((L - 1 - k) + 1)) = y k * (q * y ((L - 1 - k) + 1)) := by
    rw [← Int.mul_assoc, Int.mul_comm q (y k), Int.mul_assoc]
  have t2 : q * (y (k + 1) * y (L - 1 - k)) = y (L - 1 - k) * (q * y (k + 1)) := by
    rw [Int.mul_comm (y (k + 1)) (y (L - 1 - k)), ← Int.mul_assoc,
        Int.mul_comm q (y (L - 1 - k)), Int.mul_assoc]
  rw [t1, t2, h1, h2, Int.mul_add, Int.mul_add]
  have hcancel : y k * (p * y (L - 1 - k)) = y (L - 1 - k) * (p * y k) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Partial telescoping sum of the bilinear orbit convolution identity for any `M ≤ L`:
    `q * (y 0 * y L - y M * y (L - M)) = ∑_{k=0}^{M-1} (y k * eps (L - 1 - k) - y (L - 1 - k) * eps k)`. -/
theorem bilinear_orbit_convolution_sum
    (p q : Int) (y eps : Nat → Int) (horb : IsPQOrbit p q y eps)
    (L M : Nat) (hML : M ≤ L) :
    q * (y 0 * y L - y M * y (L - M)) =
      sumFin M (fun k => y k * eps (L - 1 - k) - y (L - 1 - k) * eps k) := by
  let g : Nat → Int := fun k => y k * y (L - k)
  have hsum : sumFin M (fun k => y k * eps (L - 1 - k) - y (L - 1 - k) * eps k) =
      sumFin M (fun k => -(q * (g (k + 1) - g k))) := by
    apply sumFin_congr M
    intro k hk
    have hkL : k < L := by omega
    rw [← bilinear_orbit_convolution_identity p q y eps horb L k hkL]
    have hsub : L - (k + 1) = L - k - 1 := by omega
    simp only [g, hsub, Int.mul_sub]
    omega
  rw [hsum, sumFin_neg, sumFin_mul_left, sumFin_telescope]
  simp only [g, Nat.sub_zero, Int.mul_sub]
  omega

/-- Exact orbit closed-form residue formula:
    `q ^ L * y L = p ^ L * y 0 + ∑_{k=0}^{L-1} eps k * q ^ k * p ^ (L - 1 - k)`. -/
theorem orbit_closed_form_sum
    (p q : Int) (y eps : Nat → Int) (horb : IsPQOrbit p q y eps) (L : Nat) :
    q ^ L * y L = p ^ L * y 0 + evalPQ eps p q L := by
  induction L with
  | zero => simp [evalPQ, sumFin]
  | succ n ih =>
    have hn := horb n
    calc q ^ (n + 1) * y (n + 1)
        = q ^ n * (q * y (n + 1)) := by rw [Int.pow_succ, Int.mul_assoc]
      _ = q ^ n * (p * y n + eps n) := by rw [hn]
      _ = p * (q ^ n * y n) + eps n * q ^ n := by
          rw [Int.mul_add]
          have t1 : q ^ n * (p * y n) = p * (q ^ n * y n) := by
            rw [← Int.mul_assoc, Int.mul_comm (q ^ n) p, Int.mul_assoc]
          have t2 : q ^ n * eps n = eps n * q ^ n := Int.mul_comm _ _
          rw [t1, t2]
      _ = p * (p ^ n * y 0 + evalPQ eps p q n) + eps n * q ^ n := by rw [ih]
      _ = p ^ (n + 1) * y 0 + (p * evalPQ eps p q n + eps n * q ^ n) := by
          rw [Int.mul_add, Int.pow_succ, Int.mul_comm (p ^ n) p, Int.mul_assoc, Int.add_assoc]
      _ = p ^ (n + 1) * y 0 + evalPQ eps p q (n + 1) := by
          congr 1
          unfold evalPQ
          rw [sumFin_succ, ← sumFin_mul_left]
          have hlast : eps n * q ^ n * p ^ (n + 1 - 1 - n) = eps n * q ^ n := by
            have h0 : n + 1 - 1 - n = 0 := by omega
            rw [h0, Int.pow_zero, Int.mul_one]
          rw [hlast]
          congr 1
          apply sumFin_congr n
          intro k hk
          have hexp : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
          rw [hexp, Int.pow_succ]
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- Orbit lattice membership (`Z7-3.1` part (a)):
    Whenever `q ^ L * y L = p ^ L * y 0 + A_L`, the orbit vector `(y 0, y L, 1)`
    belongs to `Λ_orb(L)`, i.e. `-p^L * y 0 + q^L * y L - A_L * 1 = 0`. -/
theorem orbit_lattice_membership
    (p q A_L : Int) (y : Nat → Int) (L : Nat)
    (hAL : q ^ L * y L = p ^ L * y 0 + A_L) :
    InOrbitLattice p q A_L L (y 0) (y L) 1 := by
  unfold InOrbitLattice
  rw [Int.mul_one, Int.neg_mul]
  omega

/-- Exact orbit-lattice shadow identity from the closed-form shadow invariant:
    For ANY lattice point `(x2, y2, z2) ∈ Λ_orb(L)`,
    `p ^ L * (D * x2 + z2 * r 0) = q ^ L * (D * y2 + z2 * r L)`. -/
theorem orbit_lattice_shadow_identity_of_closed_form
    (p q D A_L x2 y2 z2 : Int) (y r : Nat → Int) (L : Nat)
    (hAL : q ^ L * y L = p ^ L * y 0 + A_L)
    (hlat : InOrbitLattice p q A_L L x2 y2 z2)
    (hshL : q ^ L * (D * y L + r L) = p ^ L * (D * y 0 + r 0)) :
    p ^ L * (D * x2 + z2 * r 0) = q ^ L * (D * y2 + z2 * r L) := by
  unfold InOrbitLattice at hlat
  have h1 : q ^ L * y2 - p ^ L * x2 = A_L * z2 := by
    rw [Int.neg_mul] at hlat
    omega
  have h2 : A_L = q ^ L * y L - p ^ L * y 0 := by omega
  rw [h2, Int.sub_mul] at h1
  have hD : D * (q ^ L * y2 - p ^ L * x2) = D * (q ^ L * y L * z2 - p ^ L * y 0 * z2) :=
    congrArg (D * ·) h1
  have hshz : z2 * (q ^ L * (D * y L + r L)) = z2 * (p ^ L * (D * y 0 + r 0)) :=
    congrArg (z2 * ·) hshL
  have e1 : D * (q ^ L * y2 - p ^ L * x2) = q ^ L * (D * y2) - p ^ L * (D * x2) := by
    rw [Int.mul_sub]
    have a : D * (q ^ L * y2) = q ^ L * (D * y2) := by
      rw [← Int.mul_assoc, Int.mul_comm D (q ^ L), Int.mul_assoc]
    have b : D * (p ^ L * x2) = p ^ L * (D * x2) := by
      rw [← Int.mul_assoc, Int.mul_comm D (p ^ L), Int.mul_assoc]
    rw [a, b]
  have e2 : D * (q ^ L * y L * z2 - p ^ L * y 0 * z2) =
      z2 * (q ^ L * (D * y L)) - z2 * (p ^ L * (D * y 0)) := by
    rw [Int.mul_sub]
    have a : D * (q ^ L * y L * z2) = z2 * (q ^ L * (D * y L)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have b : D * (p ^ L * y 0 * z2) = z2 * (p ^ L * (D * y 0)) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [a, b]
  have e3 : z2 * (q ^ L * (D * y L + r L)) =
      z2 * (q ^ L * (D * y L)) + q ^ L * (z2 * r L) := by
    rw [Int.mul_add, Int.mul_add]
    have b : z2 * (q ^ L * r L) = q ^ L * (z2 * r L) := by
      rw [← Int.mul_assoc, Int.mul_comm z2 (q ^ L), Int.mul_assoc]
    rw [b]
  have e4 : z2 * (p ^ L * (D * y 0 + r 0)) =
      z2 * (p ^ L * (D * y 0)) + p ^ L * (z2 * r 0) := by
    rw [Int.mul_add, Int.mul_add]
    have b : z2 * (p ^ L * r 0) = p ^ L * (z2 * r 0) := by
      rw [← Int.mul_assoc, Int.mul_comm z2 (p ^ L), Int.mul_assoc]
    rw [b]
  rw [e1, e2] at hD
  rw [e3, e4] at hshz
  rw [Int.mul_add, Int.mul_add]
  omega

/-- Exact Orbit-Lattice Second-Minimum Shadow Convergence Identity (`Z7-3.1` part (b)):
    Under `IsPQOrbit p q y eps` and `IsScaledPQShadow p q D r eps`, for ANY
    `(x2, y2, z2) ∈ Λ_orb(L)` (with `q^L * y L = p^L * y 0 + A_L`):
    `p ^ L * (D * x2 + z2 * r 0) = q ^ L * (D * y2 + z2 * r L)`. -/
theorem orbit_lattice_second_min_exact_identity
    (p q D A_L x2 y2 z2 : Int) (y r eps : Nat → Int) (L : Nat)
    (horb : IsPQOrbit p q y eps) (hsh : IsScaledPQShadow p q D r eps)
    (hAL : q ^ L * y L = p ^ L * y 0 + A_L)
    (hlat : InOrbitLattice p q A_L L x2 y2 z2) :
    p ^ L * (D * x2 + z2 * r 0) = q ^ L * (D * y2 + z2 * r L) :=
  orbit_lattice_shadow_identity_of_closed_form p q D A_L x2 y2 z2 y r L hAL hlat
    (shadow_orbit_closed_form p q D y r eps horb hsh L)

/-! ## Section 7 (Pillar 5): Rational-`r_0` Perfect-Square Pole-Residue Factorization & Bridge A -/

theorem degLt_mono (P : Nat → Int) (m n : Nat) (hmn : m ≤ n) (hdeg : degLt P m) :
    degLt P n := by
  intro k hk
  exact hdeg k (Nat.le_trans hmn hk)

theorem degLt_mulPzSubQ (P : Nat → Int) (p q : Int) (m : Nat) (hdeg : degLt P m) :
    degLt (mulPzSubQ p q P) (m + 1) := by
  intro k hk
  cases k with
  | zero => omega
  | succ r =>
    simp only [mulPzSubQ, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel]
    have hr : m ≤ r := by omega
    have hr1 : m ≤ r + 1 := by omega
    rw [hdeg r hr, hdeg (r + 1) hr1]
    simp

/-- Degree bounds for the `d = 2` rational-`r_0` shear polynomials:
    if `degLt A0 m`, `degLt A1 m`, `degLt A2 m`, then all three shear polynomials
    have degree `< m + 2`. -/
theorem shearQ_degLt (p q u v : Int) (A0 A1 A2 : Nat → Int) (m : Nat)
    (h0 : degLt A0 m) (h1 : degLt A1 m) (h2 : degLt A2 m) :
    degLt (shearQ0 p q u v A0 A1 A2) (m + 2) ∧
    degLt (shearQ1 p q u v A1 A2) (m + 2) ∧
    degLt (shearQ2 v A2) (m + 2) := by
  have hm0 : degLt (mulPzSubQ p q (mulPzSubQ p q A0)) (m + 2) :=
    degLt_mulPzSubQ _ p q (m + 1) (degLt_mulPzSubQ A0 p q m h0)
  have hm1 : degLt (mulPzSubQ p q A1) (m + 2) :=
    degLt_mono _ (m + 1) (m + 2) (Nat.le_succ _) (degLt_mulPzSubQ A1 p q m h1)
  have hm2 : degLt A2 (m + 2) :=
    degLt_mono A2 m (m + 2) (by omega) h2
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold shearQ0
    rw [hm0 k hk, hm1 k hk, hm2 k hk]
    simp
  · intro k hk
    unfold shearQ1
    rw [hm1 k hk, hm2 k hk]
    simp
  · intro k hk
    unfold shearQ2
    rw [hm2 k hk]
    simp

theorem cauchy_add_left (a b c : Nat → Int) (n : Nat) :
    cauchy (fun k => a k + b k) c n = cauchy a c n + cauchy b c n := by
  unfold cauchy
  rw [← sumFin_add]
  apply sumFin_congr (n + 1)
  intro i _
  exact Int.add_mul (a i) (b i) (c (n - i))

theorem cauchy_sub_left (a b c : Nat → Int) (n : Nat) :
    cauchy (fun k => a k - b k) c n = cauchy a c n - cauchy b c n := by
  unfold cauchy
  rw [← sumFin_sub]
  apply sumFin_congr (n + 1)
  intro i _
  exact Int.sub_mul (a i) (b i) (c (n - i))

theorem cauchy_add_right (a b c : Nat → Int) (n : Nat) :
    cauchy a (fun k => b k + c k) n = cauchy a b n + cauchy a c n := by
  unfold cauchy
  rw [← sumFin_add]
  apply sumFin_congr (n + 1)
  intro i _
  exact Int.mul_add (a i) (b (n - i)) (c (n - i))

theorem cauchy_mul_left (s : Int) (a b : Nat → Int) (n : Nat) :
    cauchy (fun k => s * a k) b n = s * cauchy a b n := by
  unfold cauchy
  rw [← sumFin_mul_left]
  apply sumFin_congr (n + 1)
  intro i _
  exact Int.mul_assoc s (a i) (b (n - i))

theorem cauchy_mul_right (s : Int) (a b : Nat → Int) (n : Nat) :
    cauchy a (fun k => s * b k) n = s * cauchy a b n := by
  unfold cauchy
  rw [← sumFin_mul_left]
  apply sumFin_congr (n + 1)
  intro i _
  rw [← Int.mul_assoc, Int.mul_comm (a i) s, Int.mul_assoc]

theorem cauchy_const_right (c : Int) (a : Nat → Int) (n : Nat) :
    cauchy a (fun k => if k = 0 then c else 0) n = c * a n := by
  unfold cauchy
  rw [sumFin_succ]
  have hzero : sumFin n (fun i => a i * (if n - i = 0 then c else 0)) = 0 := by
    apply sumFin_zero_of
    intro i hi
    have hne : n - i ≠ 0 := by omega
    simp [hne]
  rw [hzero, Int.zero_add]
  simp [Int.mul_comm]

theorem cauchy_const_left (c : Int) (b : Nat → Int) (n : Nat) :
    cauchy (fun k => if k = 0 then c else 0) b n = c * b n := by
  unfold cauchy
  rw [sumFin_succ_shift]
  have hzero : sumFin n (fun k => (if k + 1 = 0 then c else 0) * b (n - (k + 1))) = 0 := by
    apply sumFin_zero_of
    intro k _
    simp
  rw [hzero, Int.add_zero]
  simp

/-- Exact `d = 2` formal power-series shear identity (`Z3 Thm Z3.3`):
    If `F_s(z) = p * u + (p*z - q) * R_s(z)` (representing `v * F(z)` with `R_s = v * R`),
    then in `ℤ[[z]]`:
    `v^2 * Q_0(z) + v * Q_1(z) * F_s(z) + Q_2(z) * F_s(z)^2 =`
    `  v^2 * (v^2 * (pz - q)^2 A_0(z) + v * ((pz - q) A_1(z)) * ((pz - q) R_s(z)) + A_2(z) * ((pz - q) R_s(z))^2)`. -/
theorem rational_r0_shear_series_identity
    (p q u v : Int) (A0 A1 A2 R_s : Nat → Int) (n : Nat) :
    let F_s : Nat → Int := fun k => (if k = 0 then p * u else 0) + mulPzSubQ p q R_s k
    let M_R : Nat → Int := mulPzSubQ p q R_s
    let Q0 : Nat → Int := shearQ0 p q u v A0 A1 A2
    let Q1 : Nat → Int := shearQ1 p q u v A1 A2
    let Q2 : Nat → Int := shearQ2 v A2
    v * v * Q0 n + v * cauchy Q1 F_s n + cauchy Q2 (cauchy F_s F_s) n =
      v * v * (v * v * mulPzSubQ p q (mulPzSubQ p q A0) n
             + v * cauchy (mulPzSubQ p q A1) M_R n
             + cauchy A2 (cauchy M_R M_R) n) := by
  intro F_s M_R Q0 Q1 Q2
  have hFF : cauchy F_s F_s =
      fun k => (if k = 0 then p * u * (p * u) else 0)
             + 2 * (p * u) * M_R k + cauchy M_R M_R k := by
    funext k
    change cauchy (fun j => (if j = 0 then p * u else 0) + M_R j)
                  (fun j => (if j = 0 then p * u else 0) + M_R j) k = _
    rw [cauchy_add_left, cauchy_add_right, cauchy_add_right,
        cauchy_const_left, cauchy_const_left, cauchy_const_right]
    have h2 : p * u * M_R k + p * u * M_R k = 2 * (p * u) * M_R k := by
      rw [Int.mul_assoc 2 (p * u)]
      omega
    cases k with
    | zero =>
      simp only [↓reduceIte]
      omega
    | succ r =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Int.mul_zero, Int.zero_add]
      omega
  have hQ1F : cauchy Q1 F_s n =
      v * v * (p * u * mulPzSubQ p q A1 n)
      + v * v * cauchy (mulPzSubQ p q A1) M_R n
      - 2 * p * u * v * (p * u * A2 n)
      - 2 * p * u * v * cauchy A2 M_R n := by
    change cauchy (fun k => v * v * mulPzSubQ p q A1 k - 2 * p * u * v * A2 k)
                  (fun k => (if k = 0 then p * u else 0) + M_R k) n = _
    rw [cauchy_sub_left, cauchy_mul_left, cauchy_mul_left,
        cauchy_add_right, cauchy_add_right, cauchy_const_right, cauchy_const_right]
    rw [Int.mul_add, Int.mul_add]
    omega
  have hQ2FF : cauchy Q2 (cauchy F_s F_s) n =
      v * v * (p * u * (p * u) * A2 n
             + 2 * (p * u) * cauchy A2 M_R n
             + cauchy A2 (cauchy M_R M_R) n) := by
    change cauchy (fun k => v * v * A2 k) (cauchy F_s F_s) n = _
    rw [cauchy_mul_left, hFF, cauchy_add_right, cauchy_add_right,
        cauchy_const_right, cauchy_mul_right]
  rw [hQ1F, hQ2FF]
  dsimp only [Q0, shearQ0]
  rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add]
  have c1 : v * v * (p * u * v * mulPzSubQ p q A1 n) =
      v * (v * v * (p * u * mulPzSubQ p q A1 n)) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have c2 : v * v * (p * p * u * u * A2 n) =
      v * v * (p * u * (p * u) * A2 n) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have c3 : v * (2 * p * u * v * (p * u * A2 n)) =
      2 * (v * v * (p * u * (p * u) * A2 n)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have c4 : v * (2 * p * u * v * cauchy A2 M_R n) =
      v * v * (2 * (p * u) * cauchy A2 M_R n) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have c5 : v * (v * v * cauchy (mulPzSubQ p q A1) M_R n) =
      v * v * (v * cauchy (mulPzSubQ p q A1) M_R n) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  omega

/-- Equivalence between `evalH_d2_pq` and `evalPQ` of the linear combination
    `Q_0 - p*X * Q_1 + p^2*X^2 * Q_2`. -/
theorem evalH_d2_pq_eq_evalPQ_comb (Q0 Q1 Q2 : Nat → Int) (p q : Int) (M : Nat) (X : Int) :
    evalH_d2_pq Q0 Q1 Q2 p q M X =
      evalPQ (fun n => Q0 n - p * X * Q1 n + p ^ 2 * X ^ 2 * Q2 n) p q M := by
  unfold evalH_d2_pq
  rw [evalPQ_add, evalPQ_sub, evalPQ_mul_left, evalPQ_mul_left]

/-- Exact Rational-`r_0` Perfect-Square Pole-Residue Factorization (`Z3 Thm Z3.3`, `evalPQ` form):
    For `0 < m` and `degLt A0 m`, `degLt A1 m`, `degLt A2 m`:
    `evalPQ (Q_0 - p * X * Q_1 + p^2 * X^2 * Q_2) p q (m + 2) = p^4 * (v * X + u)^2 * evalPQ A2 p q m`. -/
theorem rational_r0_perfect_square_evalPQ
    (p q u v X : Int) (A0 A1 A2 : Nat → Int) (m : Nat)
    (hm : 0 < m) (h0 : degLt A0 m) (h1 : degLt A1 m) (h2 : degLt A2 m) :
    evalPQ (fun n =>
        shearQ0 p q u v A0 A1 A2 n
        - p * X * shearQ1 p q u v A1 A2 n
        + p ^ 2 * X ^ 2 * shearQ2 v A2 n) p q (m + 2) =
      p ^ 4 * (v * X + u) ^ 2 * evalPQ A2 p q m := by
  have hcomb : ∀ n,
      shearQ0 p q u v A0 A1 A2 n
      - p * X * shearQ1 p q u v A1 A2 n
      + p ^ 2 * X ^ 2 * shearQ2 v A2 n =
      v * v * mulPzSubQ p q (mulPzSubQ p q A0) n
      - p * v * (v * X + u) * mulPzSubQ p q A1 n
      + p ^ 2 * (v * X + u) ^ 2 * A2 n := by
    intro n
    unfold shearQ0 shearQ1 shearQ2
    have hp2 : p ^ 2 = p * p := by simp [Int.pow_succ]
    have hX2 : X ^ 2 = X * X := by simp [Int.pow_succ]
    have hsq : (v * X + u) ^ 2 = v * v * (X * X) + 2 * u * v * X + u * u := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul,
          Int.add_mul, Int.mul_add, Int.mul_add]
      have t1 : v * X * (v * X) = v * v * (X * X) := by
        simp only [Int.mul_left_comm, Int.mul_comm]
      have t2 : v * X * u = u * v * X := by
        simp only [Int.mul_left_comm, Int.mul_comm]
      have t3 : u * (v * X) = u * v * X := by
        simp only [Int.mul_left_comm, Int.mul_comm]
      have t4 : u * v * X + u * v * X = 2 * u * v * X := by
        rw [Int.mul_assoc 2 u, Int.mul_assoc 2 (u * v)]
        omega
      omega
    rw [hp2, hX2, hsq]
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul]
    have a1 : p * v * (v * X) * mulPzSubQ p q A1 n =
        p * X * (v * v * mulPzSubQ p q A1 n) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    have a2 : p * v * u * mulPzSubQ p q A1 n =
        p * u * v * mulPzSubQ p q A1 n := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    have b1 : p * p * (v * v * (X * X)) * A2 n =
        p * p * (X * X) * (v * v * A2 n) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    have b2 : p * p * (2 * u * v * X) * A2 n =
        p * X * (2 * p * u * v * A2 n) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have b3 : p * p * (u * u) * A2 n = p * p * u * u * A2 n := by
      simp only [Int.mul_assoc]
    omega
  rw [evalPQ_congr _ _ p q (m + 2) (fun n _ => hcomb n)]
  rw [evalPQ_add, evalPQ_sub, evalPQ_mul_left, evalPQ_mul_left, evalPQ_mul_left]
  have hev0 : evalPQ (mulPzSubQ p q (mulPzSubQ p q A0)) p q (m + 2) = 0 :=
    evalPQ_mulPzSubQ_zero_of_degLt (mulPzSubQ p q A0) p q (m + 1)
      (degLt_mulPzSubQ A0 p q m h0)
  have hev1 : evalPQ (mulPzSubQ p q A1) p q (m + 2) = 0 := by
    rw [evalPQ_mulPzSubQ A1 p q (m + 2) (Nat.succ_pos (m + 1))]
    have hA1 : A1 (m + 1) = 0 := h1 (m + 1) (by omega)
    simp [hA1]
  have hev2 : evalPQ A2 p q (m + 2) = p ^ 2 * evalPQ A2 p q m := by
    have h := evalPQ_extend A2 p q m (m + 2) hm (by omega) h2
    have hsub : m + 2 - m = 2 := by omega
    rw [hsub] at h
    exact h
  rw [hev0, hev1, hev2]
  simp only [Int.mul_zero, Int.sub_zero, Int.zero_add]
  have hp4 : p ^ 4 = p ^ 2 * p ^ 2 := by
    rw [← pow_add_int]
  rw [hp4]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- Exact Rational-`r_0` Perfect-Square Pole-Residue Factorization (`Z3 Thm Z3.3`, `evalH_d2_pq` form):
    `evalH_d2_pq (shearQ0 ...) (shearQ1 ...) (shearQ2 ...) p q (m + 2) X = p^4 * (v * X + u)^2 * evalPQ A2 p q m`. -/
theorem rational_r0_perfect_square_evalH
    (p q u v X : Int) (A0 A1 A2 : Nat → Int) (m : Nat)
    (hm : 0 < m) (h0 : degLt A0 m) (h1 : degLt A1 m) (h2 : degLt A2 m) :
    evalH_d2_pq
      (shearQ0 p q u v A0 A1 A2)
      (shearQ1 p q u v A1 A2)
      (shearQ2 v A2)
      p q (m + 2) X =
      p ^ 4 * (v * X + u) ^ 2 * evalPQ A2 p q m := by
  rw [evalH_d2_pq_eq_evalPQ_comb]
  exact rational_r0_perfect_square_evalPQ p q u v X A0 A1 A2 m hm h0 h1 h2

/-- General `Bridge A` forced `2^L`-divisibility:
    Whenever `p` is odd, `u` is odd, and `v` is even, `p^4 * (v * X + u)^2` is odd for EVERY `X : Int`;
    hence `2^L ∣ evalH_d2_pq Q p q (m + 2) X` forces `2^L ∣ evalPQ A2 p q m` unconditionally. -/
theorem bridgeA_forced_two_pow_divisibility_general
    (p q u v X : Int) (A0 A1 A2 : Nat → Int) (m L : Nat)
    (hm : 0 < m) (h0 : degLt A0 m) (h1 : degLt A1 m) (h2 : degLt A2 m)
    (hp_odd : p % 2 ≠ 0) (hu_odd : u % 2 ≠ 0) (hv_even : v % 2 = 0)
    (hdvd : (2 : Int) ^ L ∣
      evalPQ (fun n =>
        shearQ0 p q u v A0 A1 A2 n
        - p * X * shearQ1 p q u v A1 A2 n
        + p ^ 2 * X ^ 2 * shearQ2 v A2 n) p q (m + 2)) :
    (2 : Int) ^ L ∣ evalPQ A2 p q m := by
  rw [rational_r0_perfect_square_evalPQ p q u v X A0 A1 A2 m hm h0 h1 h2] at hdvd
  have hvx_u_odd : (v * X + u) % 2 ≠ 0 := by
    have hv_eq : v = 2 * (v / 2) := by omega
    rcases odd_eq_two_mul_add_one u hu_odd with ⟨qu, rfl⟩
    have hform : v * X + (2 * qu + 1) = 2 * ((v / 2) * X + qu) + 1 := by
      calc v * X + (2 * qu + 1)
          = (2 * (v / 2)) * X + (2 * qu + 1) := by rw [← hv_eq]
        _ = 2 * ((v / 2) * X + qu) + 1 := by
            rw [Int.mul_add, Int.mul_assoc]
            omega
    rw [hform]
    omega
  have hcoeff_odd : (p ^ 4 * (v * X + u) ^ 2) % 2 ≠ 0 :=
    odd_mul_odd (p ^ 4) ((v * X + u) ^ 2) (odd_pow p hp_odd 4) (odd_pow (v * X + u) hvx_u_odd 2)
  exact dvd_of_two_pow_dvd_odd_mul L (p ^ 4 * (v * X + u) ^ 2) hcoeff_odd (evalPQ A2 p q m) hdvd

/-- Exact `Bridge A` Forced `2^L`-Divisibility at `(p, q, u, v) = (3, 2, 1, 2)` (`r_0 = 1/2`):
    If `2^L ∣ evalPQ (Q_0 - 3 * X * Q_1 + 9 * X^2 * Q_2) 3 2 (m + 2)`, then
    `2^L ∣ evalPQ A2 3 2 m` unconditionally for EVERY `X : Int`! -/
theorem bridgeA_forced_two_pow_divisibility
    (X : Int) (A0 A1 A2 : Nat → Int) (m L : Nat)
    (hm : 0 < m) (h0 : degLt A0 m) (h1 : degLt A1 m) (h2 : degLt A2 m)
    (hdvd : (2 : Int) ^ L ∣
      evalPQ (fun n =>
        shearQ0 3 2 1 2 A0 A1 A2 n
        - 3 * X * shearQ1 3 2 1 2 A1 A2 n
        + 9 * X ^ 2 * shearQ2 2 A2 n) 3 2 (m + 2)) :
    (2 : Int) ^ L ∣ evalPQ A2 3 2 m := by
  exact bridgeA_forced_two_pow_divisibility_general 3 2 1 2 X A0 A1 A2 m L
    hm h0 h1 h2 (by decide) (by decide) (by decide) hdvd

end Arch4253CarryShadowCore

#print axioms Arch4253CarryShadowCore.shadow_orbit_step_invariance
#print axioms Arch4253CarryShadowCore.shadow_orbit_closed_form
#print axioms Arch4253CarryShadowCore.orbit_generating_series_identity
#print axioms Arch4253CarryShadowCore.shadow_generating_series_identity
#print axioms Arch4253CarryShadowCore.bilocal_series_cancellation
#print axioms Arch4253CarryShadowCore.evalPQ_extend
#print axioms Arch4253CarryShadowCore.evalPQ_mulPzSubQ
#print axioms Arch4253CarryShadowCore.evalPQ_mulPzSubQ_zero_of_degLt
#print axioms Arch4253CarryShadowCore.finite_telescoping_eval_identity
#print axioms Arch4253CarryShadowCore.d2_casoratian_y0_invariance
#print axioms Arch4253CarryShadowCore.d2_two_vector_elimination
#print axioms Arch4253CarryShadowCore.d2_three_vector_orthogonality
#print axioms Arch4253CarryShadowCore.all_d_I5_scaling_identity
#print axioms Arch4253CarryShadowCore.all_d_supercritical_exponent_identity
#print axioms Arch4253CarryShadowCore.reciprocal_conservation_general
#print axioms Arch4253CarryShadowCore.reciprocal_conservation_at_critical_alpha
#print axioms Arch4253CarryShadowCore.three_pow_five_lt_two_pow_eight
#print axioms Arch4253CarryShadowCore.two_pow_three_lt_three_pow_two
#print axioms Arch4253CarryShadowCore.three_pow_two_lt_two_pow_four
#print axioms Arch4253CarryShadowCore.four_pow_three_lt_five_pow_three
#print axioms Arch4253CarryShadowCore.five_lt_four_sq
#print axioms Arch4253CarryShadowCore.d2_supercritical_window_pow_ineq
#print axioms Arch4253CarryShadowCore.quadratic_carry_shadow_recurrence
#print axioms Arch4253CarryShadowCore.quadratic_carry_shadow_recurrence_binary
#print axioms Arch4253CarryShadowCore.bilinear_orbit_convolution_identity
#print axioms Arch4253CarryShadowCore.bilinear_orbit_convolution_sum
#print axioms Arch4253CarryShadowCore.orbit_closed_form_sum
#print axioms Arch4253CarryShadowCore.orbit_lattice_membership
#print axioms Arch4253CarryShadowCore.orbit_lattice_shadow_identity_of_closed_form
#print axioms Arch4253CarryShadowCore.orbit_lattice_second_min_exact_identity
#print axioms Arch4253CarryShadowCore.shearQ_degLt
#print axioms Arch4253CarryShadowCore.rational_r0_shear_series_identity
#print axioms Arch4253CarryShadowCore.evalH_d2_pq_eq_evalPQ_comb
#print axioms Arch4253CarryShadowCore.rational_r0_perfect_square_evalPQ
#print axioms Arch4253CarryShadowCore.rational_r0_perfect_square_evalH
#print axioms Arch4253CarryShadowCore.bridgeA_forced_two_pow_divisibility_general
#print axioms Arch4253CarryShadowCore.bridgeA_forced_two_pow_divisibility
