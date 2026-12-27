/-
  Arch 4253-3 (N6.s34 Recommendation #2): Pure Lean 4.37.0-rc1 Kernel Formalization
  Exact Integer / Polynomial Core of (3z - 2) Factorization, I5 Carry-Shadow
  Decomposition, and Drain Descent (d = 1, d = 2, and general d).

  Zero external dependencies (pure Lean 4 Init only), zero sorry, zero admit,
  zero native_decide, standard axioms only.
-/

namespace Arch4253DrainDescentCore

/-! ## Section 1: Finite Sums over `0 .. n-1` (Matching `Arch4253HermitePade`) -/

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

theorem sumFin_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero_of n _ (fun _ _ => rfl)
  | succ m ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

theorem sumFin_telescope (n : Nat) (g : Nat → Int) :
    sumFin n (fun i => g (i + 1) - g i) = g n - g 0 := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_ite_eq (n k : Nat) (hk : k < n) (f : Nat → Int) :
    sumFin n (fun j => if j = k then f j else 0) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumFin]
    by_cases hkn : k = n
    · subst hkn
      have h0 : sumFin k (fun j => if j = k then f j else 0) = 0 :=
        sumFin_zero_of k _ (fun j hj => by
          have : j ≠ k := by omega
          simp [this])
      simp [h0]
    · have hk' : k < n := by omega
      have hne : n ≠ k := by omega
      rw [ih hk']
      simp [hne]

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

/-! ## Section 2: Elementary Divisibility & Arithmetic Helpers -/

theorem pow_add_int (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem two_pow_pos (n : Nat) : (0 : Int) < (2 : Int) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ]
    omega

theorem two_pow_ne_zero (n : Nat) : (2 : Int) ^ n ≠ 0 := by
  have h := two_pow_pos n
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

/-! ## Section 3: Core Definitions (Compatible with `Arch4253HermitePade`) -/

/-- Exact binary `3/2`-orbit: `2 * y(t+1) = 3 * y(t) + eps(t)` for all `t`. -/
def IsOrbit (y : Nat → Int) (eps : Nat → Int) : Prop :=
  ∀ t : Nat, 2 * y (t + 1) = 3 * y t + eps t

/-- Exact integer-scaled fractional shadow: `3 * r(t) - 2 * r(t+1) = D * eps(t)` for all `t`. -/
def IsScaledShadow (D : Int) (r : Nat → Int) (eps : Nat → Int) : Prop :=
  ∀ t : Nat, 3 * r t - 2 * r (t + 1) = D * eps t

/-- Shifted series `Y_+(n) = y(n + 1)`. -/
def shiftedOrbit (y : Nat → Int) (n : Nat) : Int :=
  y (n + 1)

/-- Degree strictly less than `m`: all coefficients at indices `k ≥ m` vanish. -/
def degLt (P : Nat → Int) (m : Nat) : Prop :=
  ∀ k, m ≤ k → P k = 0

/-- Cauchy convolution `(a * b)(n) = ∑_{i=0}^{n} a(i) * b(n - i)`. -/
def cauchy (a b : Nat → Int) (n : Nat) : Int :=
  sumFin (n + 1) (fun i => a i * b (n - i))

/-- Exact integer coefficient `[z^n] F_eps(z)^j`. -/
def seriesPow (eps : Nat → Int) : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, n => cauchy (seriesPow eps j) eps n

/-- Padded coefficient sequence of polynomial `Q^{(j)}(z)` of degree `< m`. -/
def polyCoeff (Q : Nat → Nat → Int) (m j k : Nat) : Int :=
  if k < m then Q j k else 0

/-- Truncation of a single polynomial `P` to degree `< m`. -/
def truncPoly (P : Nat → Int) (m k : Nat) : Int :=
  if k < m then P k else 0

/-- Exact order-`L` Hermite-Pade vanishing:
    `[z^n] ∑_{j=0}^{d} Q^{(j)}(z) F_eps(z)^j = 0` for all `n < L`. -/
def IsHermitePade (eps : Nat → Int) (Q : Nat → Nat → Int) (d m L : Nat) : Prop :=
  ∀ n, n < L → sumFin (d + 1) (fun j => cauchy (polyCoeff Q m j) (seriesPow eps j) n) = 0

/-- Standalone `d = 1` Hermite-Pade relation for a pair `(Q0, Q1)` of degree `< m`:
    `[z^n] (Q0(z) + Q1(z) F_eps(z)) = 0` for all `n < L`. -/
def IsHermitePade1 (eps Q0 Q1 : Nat → Int) (m L : Nat) : Prop :=
  ∀ n, n < L → truncPoly Q0 m n + cauchy (truncPoly Q1 m) eps n = 0

/-- Cleared evaluation of a single polynomial `P` of degree `< m` at `z = 2/3`:
    `eval23 P m = 3^(m-1) * P(2/3) = ∑_{k=0}^{m-1} P(k) * 2^k * 3^(m-1-k)`. -/
def eval23 (P : Nat → Int) (m : Nat) : Int :=
  sumFin m (fun k => P k * (2 : Int) ^ k * (3 : Int) ^ (m - 1 - k))

/-- Cleared evaluation of `Q^{(j)}` at `z = 2/3` (matches `Arch4253HermitePade.evalPoly`). -/
def evalPoly (Q : Nat → Nat → Int) (m j : Nat) : Int :=
  eval23 (Q j) m

/-- Cleared Arch 4253-3 polynomial evaluation (matches `Arch4253HermitePade.evalH`). -/
def evalH (Q : Nat → Nat → Int) (d m : Nat) (X : Int) : Int :=
  sumFin (d + 1) (fun j => (-3 : Int) ^ j * X ^ j * evalPoly Q m j)

/-- Multiplication by `z` on formal power series: `(z * S)(n)`. -/
def shiftZ (S : Nat → Int) (n : Nat) : Int :=
  if n = 0 then 0 else S (n - 1)

/-- Multiplication by `(3z - 2)` on formal power series: `((3z - 2) * S)(n)`. -/
def mul3zSub2 (S : Nat → Int) (n : Nat) : Int :=
  (if n = 0 then 0 else 3 * S (n - 1)) - 2 * S n

/-- Multiplication by `(2 - 3z)` on formal power series: `((2 - 3z) * S)(n)`. -/
def mul2Sub3z (S : Nat → Int) (n : Nat) : Int :=
  2 * S n - (if n = 0 then 0 else 3 * S (n - 1))

/-- Explicit constructive quotient of `P` by `(3z - 2)` when `eval23 P m = 0`. -/
def quot3zSub2 (P : Nat → Int) (m n : Nat) : Int :=
  if n < m - 1 then -(eval23 P (n + 1) / (2 : Int) ^ (n + 1)) else 0

/-- General degree-`d` drain combination polynomial `∑_{j=0}^d (-3 X)^j Q^{(j)}(z)` (truncated `< m`). -/
def drainPoly (Q : Nat → Nat → Int) (d m : Nat) (X : Int) (k : Nat) : Int :=
  sumFin (d + 1) (fun j => (-3 : Int) ^ j * X ^ j * polyCoeff Q m j k)

/-- `d = 1` drain combination polynomial `Q_0(z) - 3 X Q_1(z)` (truncated `< m`). -/
def drainPoly1 (Q : Nat → Nat → Int) (m : Nat) (X : Int) (k : Nat) : Int :=
  polyCoeff Q m 0 k - 3 * X * polyCoeff Q m 1 k

/-- `d = 2` drain combination polynomial `Q_0(z) - 3 X Q_1(z) + 9 X^2 Q_2(z)` (truncated `< m`). -/
def drainPoly2 (Q : Nat → Nat → Int) (m : Nat) (X : Int) (k : Nat) : Int :=
  polyCoeff Q m 0 k - 3 * X * polyCoeff Q m 1 k + 9 * X ^ 2 * polyCoeff Q m 2 k

/-! ## Section 4: Formal Power Series & Convolution Algebra -/

theorem polyCoeff_degLt (Q : Nat → Nat → Int) (m j : Nat) :
    degLt (polyCoeff Q m j) m := by
  intro k hk
  unfold polyCoeff
  have : ¬ (k < m) := by omega
  simp [this]

theorem truncPoly_degLt (P : Nat → Int) (m : Nat) :
    degLt (truncPoly P m) m := by
  intro k hk
  unfold truncPoly
  have : ¬ (k < m) := by omega
  simp [this]

theorem truncPoly_eq_of_degLt {P : Nat → Int} {m : Nat} (h : degLt P m) (k : Nat) :
    truncPoly P m k = P k := by
  unfold truncPoly
  by_cases hk : k < m
  · simp [hk]
  · simp [hk, h k (by omega)]

theorem eval23_congr (P₁ P₂ : Nat → Int) (m : Nat) (h : ∀ k, k < m → P₁ k = P₂ k) :
    eval23 P₁ m = eval23 P₂ m := by
  unfold eval23
  apply sumFin_congr m
  intro k hk
  rw [h k hk]

theorem eval23_polyCoeff (Q : Nat → Nat → Int) (m j : Nat) :
    eval23 (polyCoeff Q m j) m = evalPoly Q m j :=
  eval23_congr _ _ m (fun k hk => by simp [polyCoeff, hk])

theorem eval23_add (P₁ P₂ : Nat → Int) (m : Nat) :
    eval23 (fun k => P₁ k + P₂ k) m = eval23 P₁ m + eval23 P₂ m := by
  unfold eval23
  rw [← sumFin_add]
  apply sumFin_congr m
  intro k _
  rw [Int.add_mul, Int.add_mul]

theorem eval23_sub (P₁ P₂ : Nat → Int) (m : Nat) :
    eval23 (fun k => P₁ k - P₂ k) m = eval23 P₁ m - eval23 P₂ m := by
  unfold eval23
  rw [← sumFin_sub]
  apply sumFin_congr m
  intro k _
  rw [Int.sub_mul, Int.sub_mul]

theorem eval23_mul_left (c : Int) (P : Nat → Int) (m : Nat) :
    eval23 (fun k => c * P k) m = c * eval23 P m := by
  unfold eval23
  rw [← sumFin_mul_left]
  apply sumFin_congr m
  intro k _
  simp only [Int.mul_assoc]

theorem mul2Sub3z_eq_neg_mul3zSub2 (S : Nat → Int) (n : Nat) :
    mul2Sub3z S n = -(mul3zSub2 S n) := by
  unfold mul2Sub3z mul3zSub2
  omega

theorem mul3zSub2_zero (n : Nat) : mul3zSub2 (fun _ => 0) n = 0 := by
  unfold mul3zSub2
  cases n <;> simp

theorem mul3zSub2_add (A B : Nat → Int) (n : Nat) :
    mul3zSub2 (fun k => A k + B k) n = mul3zSub2 A n + mul3zSub2 B n := by
  unfold mul3zSub2
  cases n <;> simp <;> omega

theorem mul3zSub2_sub (A B : Nat → Int) (n : Nat) :
    mul3zSub2 (fun k => A k - B k) n = mul3zSub2 A n - mul3zSub2 B n := by
  unfold mul3zSub2
  cases n <;> simp <;> omega

theorem mul3zSub2_neg (A : Nat → Int) (n : Nat) :
    mul3zSub2 (fun k => -A k) n = -(mul3zSub2 A n) := by
  unfold mul3zSub2
  cases n <;> simp <;> omega

theorem mul3zSub2_mul_const (c : Int) (A : Nat → Int) (n : Nat) :
    mul3zSub2 (fun k => c * A k) n = c * mul3zSub2 A n := by
  unfold mul3zSub2
  cases n with
  | zero =>
    simp only [↓reduceIte, Int.zero_sub, Int.mul_neg]
    simp only [Int.mul_left_comm]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Int.mul_sub]
    simp only [Int.mul_left_comm]

theorem mul3zSub2_sumFin (k : Nat) (F : Nat → Nat → Int) (n : Nat) :
    mul3zSub2 (fun r => sumFin k (fun j => F j r)) n =
    sumFin k (fun j => mul3zSub2 (F j) n) := by
  induction k with
  | zero =>
    simp only [sumFin]
    exact mul3zSub2_zero n
  | succ k ih =>
    simp only [sumFin]
    rw [mul3zSub2_add, ih]

theorem mul3zSub2_degLt {S : Nat → Int} {m : Nat} (hm : 0 < m) (hS : degLt S (m - 1)) :
    degLt (mul3zSub2 S) m := by
  intro k hk
  unfold mul3zSub2
  have h1 : S k = 0 := hS k (by omega)
  by_cases hk0 : k = 0
  · omega
  · have h2 : S (k - 1) = 0 := hS (k - 1) (by omega)
    simp [hk0, h1, h2]

theorem cauchy_congr (a₁ a₂ b₁ b₂ : Nat → Int) (n : Nat)
    (ha : ∀ i, i ≤ n → a₁ i = a₂ i) (hb : ∀ j, j ≤ n → b₁ j = b₂ j) :
    cauchy a₁ b₁ n = cauchy a₂ b₂ n := by
  unfold cauchy
  apply sumFin_congr (n + 1)
  intro i hi
  rw [ha i (by omega), hb (n - i) (by omega)]

theorem cauchy_add_left (a₁ a₂ b : Nat → Int) (n : Nat) :
    cauchy (fun k => a₁ k + a₂ k) b n = cauchy a₁ b n + cauchy a₂ b n := by
  unfold cauchy
  rw [← sumFin_add]
  apply sumFin_congr (n + 1)
  intro i _
  exact Int.add_mul (a₁ i) (a₂ i) (b (n - i))

theorem cauchy_add_right (a b₁ b₂ : Nat → Int) (n : Nat) :
    cauchy a (fun k => b₁ k + b₂ k) n = cauchy a b₁ n + cauchy a b₂ n := by
  unfold cauchy
  rw [← sumFin_add]
  apply sumFin_congr (n + 1)
  intro i _
  exact Int.mul_add (a i) (b₁ (n - i)) (b₂ (n - i))

theorem cauchy_sub_right (a b₁ b₂ : Nat → Int) (n : Nat) :
    cauchy a (fun k => b₁ k - b₂ k) n = cauchy a b₁ n - cauchy a b₂ n := by
  unfold cauchy
  rw [← sumFin_sub]
  apply sumFin_congr (n + 1)
  intro i _
  exact Int.mul_sub (a i) (b₁ (n - i)) (b₂ (n - i))

theorem cauchy_neg_right (a b : Nat → Int) (n : Nat) :
    cauchy a (fun k => -b k) n = -(cauchy a b n) := by
  unfold cauchy
  rw [← sumFin_neg]
  apply sumFin_congr (n + 1)
  intro i _
  exact Int.mul_neg (a i) (b (n - i))

theorem cauchy_mul_const_left (c : Int) (a b : Nat → Int) (n : Nat) :
    cauchy (fun k => c * a k) b n = c * cauchy a b n := by
  unfold cauchy
  rw [← sumFin_mul_left]
  apply sumFin_congr (n + 1)
  intro i _
  exact Int.mul_assoc c (a i) (b (n - i))

theorem cauchy_mul_const_right (c : Int) (a b : Nat → Int) (n : Nat) :
    cauchy a (fun k => c * b k) n = c * cauchy a b n := by
  unfold cauchy
  rw [← sumFin_mul_left]
  apply sumFin_congr (n + 1)
  intro i _
  simp only [Int.mul_left_comm]

theorem cauchy_delta0_right (a : Nat → Int) (c : Int) (n : Nat) :
    cauchy a (fun k => if k = 0 then c else 0) n = c * a n := by
  unfold cauchy
  have hcongr :
      sumFin (n + 1) (fun i => a i * (if n - i = 0 then c else 0)) =
      sumFin (n + 1) (fun i => if i = n then a i * c else 0) := by
    apply sumFin_congr (n + 1)
    intro i hi
    by_cases hin : i = n
    · subst hin; simp
    · have hne : n - i ≠ 0 := by omega
      simp [hin, hne]
  rw [hcongr, sumFin_ite_eq (n + 1) n (Nat.lt_succ_self n), Int.mul_comm]

theorem cauchy_delta0_left (c : Int) (b : Nat → Int) (n : Nat) :
    cauchy (fun k => if k = 0 then c else 0) b n = c * b n := by
  unfold cauchy
  have hcongr :
      sumFin (n + 1) (fun i => (if i = 0 then c else 0) * b (n - i)) =
      sumFin (n + 1) (fun i => if i = 0 then c * b (n - i) else 0) := by
    apply sumFin_congr (n + 1)
    intro i _
    by_cases hi : i = 0 <;> simp [hi]
  rw [hcongr, sumFin_ite_eq (n + 1) 0 (Nat.zero_lt_succ n)]
  simp

theorem cauchy_seriesPow_zero (a : Nat → Int) (n : Nat) :
    cauchy a (seriesPow (fun _ => 0) 0) n = a n := by
  have h : seriesPow (fun _ => 0) 0 = fun k => if k = 0 then 1 else 0 := by
    funext k; cases k <;> rfl
  rw [h, cauchy_delta0_right, Int.one_mul]

theorem seriesPow_zero_eq (eps : Nat → Int) (k : Nat) :
    seriesPow eps 0 k = if k = 0 then 1 else 0 := by
  cases k <;> rfl

theorem seriesPow_one_eq (eps : Nat → Int) (n : Nat) :
    seriesPow eps 1 n = eps n := by
  show cauchy (seriesPow eps 0) eps n = eps n
  have h : seriesPow eps 0 = fun k => if k = 0 then 1 else 0 := by
    funext k; exact seriesPow_zero_eq eps k
  rw [h, cauchy_delta0_left, Int.one_mul]

theorem cauchy_shiftZ_left_zero (a b : Nat → Int) :
    cauchy (shiftZ a) b 0 = 0 := by
  simp [cauchy, sumFin, shiftZ]

theorem cauchy_shiftZ_left_succ (a b : Nat → Int) (n : Nat) :
    cauchy (shiftZ a) b (n + 1) = cauchy a b n := by
  unfold cauchy
  rw [sumFin_succ_shift]
  simp only [shiftZ, ↓reduceIte, Int.zero_mul, Int.zero_add]
  apply sumFin_congr (n + 1)
  intro k _
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hsub : n + 1 - (k + 1) = n - k := by omega
  rw [hsub]

theorem cauchy_shiftZ_left (a b : Nat → Int) (n : Nat) :
    cauchy (shiftZ a) b n = shiftZ (cauchy a b) n := by
  cases n with
  | zero =>
    simp [cauchy_shiftZ_left_zero, shiftZ]
  | succ k =>
    simp [cauchy_shiftZ_left_succ, shiftZ]

theorem cauchy_shiftZ_right (a b : Nat → Int) (n : Nat) :
    cauchy a (shiftZ b) n = shiftZ (cauchy a b) n := by
  cases n with
  | zero =>
    simp [cauchy, sumFin, shiftZ]
  | succ k =>
    unfold cauchy
    rw [sumFin_succ]
    simp only [Nat.sub_self, shiftZ, ↓reduceIte, Int.mul_zero, Int.add_zero]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    apply sumFin_congr (k + 1)
    intro i hi
    have hne : k + 1 - i ≠ 0 := by omega
    have hsub : k + 1 - i - 1 = k - i := by omega
    simp [hne, hsub]

/-- `((3z - 2) * a) * b = (3z - 2) * (a * b)` in `ℤ[[z]]`. -/
theorem cauchy_mul3zSub2_left (a b : Nat → Int) (n : Nat) :
    cauchy (mul3zSub2 a) b n = mul3zSub2 (cauchy a b) n := by
  have hdef : mul3zSub2 a = fun k => 3 * shiftZ a k + (-2) * a k := by
    funext k
    unfold mul3zSub2 shiftZ
    cases k <;> simp <;> omega
  rw [hdef, cauchy_add_left, cauchy_mul_const_left, cauchy_mul_const_left, cauchy_shiftZ_left]
  unfold mul3zSub2 shiftZ
  cases n <;> simp <;> omega

/-- `a * ((3z - 2) * b) = (3z - 2) * (a * b)` in `ℤ[[z]]`. -/
theorem cauchy_mul3zSub2_right (a b : Nat → Int) (n : Nat) :
    cauchy a (mul3zSub2 b) n = mul3zSub2 (cauchy a b) n := by
  have hdef : mul3zSub2 b = fun k => 3 * shiftZ b k + (-2) * b k := by
    funext k
    unfold mul3zSub2 shiftZ
    cases k <;> simp <;> omega
  rw [hdef, cauchy_add_right, cauchy_mul_const_right, cauchy_mul_const_right, cauchy_shiftZ_right]
  unfold mul3zSub2 shiftZ
  cases n <;> simp <;> omega

/-- Explicit Cauchy-product form of `mul3zSub2`. -/
theorem mul3zSub2_eq_cauchy (S : Nat → Int) (n : Nat) :
    mul3zSub2 S n = cauchy (fun k => if k = 0 then -2 else if k = 1 then 3 else 0) S n := by
  have hlin : (fun k => if k = 0 then (-2 : Int) else if k = 1 then 3 else 0) =
      fun k => (-2) * (if k = 0 then (1 : Int) else 0) +
               3 * shiftZ (fun r => if r = 0 then (1 : Int) else 0) k := by
    funext k
    cases k with
    | zero => simp [shiftZ]
    | succ k' =>
      cases k' with
      | zero => simp [shiftZ]
      | succ k'' => simp [shiftZ]
  rw [hlin, cauchy_add_left, cauchy_mul_const_left, cauchy_mul_const_left,
      cauchy_delta0_left, cauchy_shiftZ_left]
  have hdelta : cauchy (fun r => if r = 0 then (1 : Int) else 0) S = S := by
    funext k
    rw [cauchy_delta0_left, Int.one_mul]
  rw [hdelta]
  unfold mul3zSub2 shiftZ
  cases n <;> simp <;> omega

/-- Commutativity of Cauchy product: `(a * b)(n) = (b * a)(n)`. -/
theorem cauchy_comm (a b : Nat → Int) (n : Nat) :
    cauchy a b n = cauchy b a n := by
  unfold cauchy
  have hrev : ∀ (k : Nat) (f : Nat → Int),
      sumFin k f = sumFin k (fun i => f (k - 1 - i)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro f
      rw [sumFin_succ]
      rw [sumFin_succ_shift]
      have h0 : k + 1 - 1 - 0 = k := by omega
      rw [h0]
      have hrest : sumFin k (fun r => f (k + 1 - 1 - (r + 1))) = sumFin k (fun r => f (k - 1 - r)) := by
        apply sumFin_congr k
        intro r _
        have : k + 1 - 1 - (r + 1) = k - 1 - r := by omega
        rw [this]
      rw [hrest, ← ih f, Int.add_comm]
  rw [hrev (n + 1)]
  apply sumFin_congr (n + 1)
  intro i hi
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, Int.mul_comm]

/-! ## Section 5: Exact `(3z - 2)` Euclidean Division & Gauss's Lemma in `ℤ[z]` -/

/-- Exact telescoping evaluation of `(3z - 2) * S(z)` at `z = 2/3` (cleared by `3^(m-1)`):
    `eval23 ((3z - 2) * S) m = -(if m = 0 then 0 else S (m - 1) * 2^m)`. -/
theorem eval23_mul3zSub2 (S : Nat → Int) (m : Nat) :
    eval23 (mul3zSub2 S) m = -(if m = 0 then 0 else S (m - 1) * (2 : Int) ^ m) := by
  cases m with
  | zero =>
    simp [eval23, sumFin]
  | succ m' =>
    unfold eval23
    let g : Nat → Int := fun k =>
      if k = 0 then 0 else S (k - 1) * (2 : Int) ^ k * (3 : Int) ^ (m' + 1 - k)
    have hcongr :
        sumFin (m' + 1) (fun k => mul3zSub2 S k * (2 : Int) ^ k * (3 : Int) ^ (m' + 1 - 1 - k)) =
        -(sumFin (m' + 1) (fun k => g (k + 1) - g k)) := by
      rw [← sumFin_neg]
      apply sumFin_congr (m' + 1)
      intro k hk
      have hsub1 : m' + 1 - 1 - k = m' - k := by omega
      rw [hsub1]
      dsimp only [g, mul3zSub2]
      have hgk1 : (if k + 1 = 0 then (0 : Int) else
          S (k + 1 - 1) * (2 : Int) ^ (k + 1) * (3 : Int) ^ (m' + 1 - (k + 1))) =
          2 * S k * (2 : Int) ^ k * (3 : Int) ^ (m' - k) := by
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have he : m' + 1 - (k + 1) = m' - k := by omega
        rw [he, Int.pow_succ (2 : Int) k]
        simp only [Int.mul_assoc, Int.mul_comm]
      rw [hgk1]
      cases k with
      | zero =>
        simp only [↓reduceIte, Int.zero_sub, Int.sub_zero, Int.neg_mul]
      | succ j =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have he2 : m' + 1 - (j + 1) = (m' - (j + 1)) + 1 := by omega
        rw [he2, Int.pow_succ (3 : Int) (m' - (j + 1))]
        rw [Int.sub_mul, Int.sub_mul]
        have h3 : S j * (2 : Int) ^ (j + 1) * ((3 : Int) ^ (m' - (j + 1)) * 3) =
                  3 * S j * (2 : Int) ^ (j + 1) * (3 : Int) ^ (m' - (j + 1)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        rw [h3]
        omega
    rw [hcongr, sumFin_telescope (m' + 1) g]
    dsimp only [g]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.sub_self, Int.pow_zero, Int.mul_one, Int.sub_zero]

/-- Recurrence for `eval23 P (n + 1)`:
    `eval23 P (n + 2) = 3 * eval23 P (n + 1) + P (n + 1) * 2^(n + 1)`. -/
theorem eval23_succ_succ (P : Nat → Int) (n : Nat) :
    eval23 P (n + 2) = 3 * eval23 P (n + 1) + P (n + 1) * (2 : Int) ^ (n + 1) := by
  unfold eval23
  rw [sumFin_succ]
  have hlast : n + 2 - 1 - (n + 1) = 0 := by omega
  rw [hlast, Int.pow_zero, Int.mul_one]
  rw [← sumFin_mul_left]
  have hcongr :
      sumFin (n + 1) (fun k => P k * (2 : Int) ^ k * (3 : Int) ^ (n + 2 - 1 - k)) =
      sumFin (n + 1) (fun k => 3 * (P k * (2 : Int) ^ k * (3 : Int) ^ (n + 1 - 1 - k))) := by
    apply sumFin_congr (n + 1)
    intro k hk
    have hexp : n + 2 - 1 - k = (n + 1 - 1 - k) + 1 := by omega
    rw [hexp, Int.pow_succ (3 : Int)]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hcongr]

/-- Split identity for `eval23 P m` at cut index `n + 1 ≤ m`:
    `eval23 P m = 3^(m - 1 - n) * eval23 P (n + 1) + 2^(n + 1) * tail`. -/
theorem eval23_split (P : Nat → Int) (m n : Nat) (hn : n < m) :
    eval23 P m =
      (3 : Int) ^ (m - 1 - n) * eval23 P (n + 1) +
      (2 : Int) ^ (n + 1) *
        sumFin (m - (n + 1)) (fun j =>
          P (n + 1 + j) * (2 : Int) ^ j * (3 : Int) ^ (m - 1 - (n + 1 + j))) := by
  have hm : m = (n + 1) + (m - (n + 1)) := by omega
  have hsplit := sumFin_split (n + 1) (m - (n + 1))
    (fun k => P k * (2 : Int) ^ k * (3 : Int) ^ (m - 1 - k))
  rw [← hm] at hsplit
  unfold eval23
  rw [hsplit]
  have hleft :
      sumFin (n + 1) (fun k => P k * (2 : Int) ^ k * (3 : Int) ^ (m - 1 - k)) =
      (3 : Int) ^ (m - 1 - n) *
        sumFin (n + 1) (fun k => P k * (2 : Int) ^ k * (3 : Int) ^ (n + 1 - 1 - k)) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr (n + 1)
    intro k hk
    have hexp : m - 1 - k = (m - 1 - n) + (n + 1 - 1 - k) := by omega
    rw [hexp, pow_add_int (3 : Int)]
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have hright :
      sumFin (m - (n + 1)) (fun j =>
        P (n + 1 + j) * (2 : Int) ^ (n + 1 + j) *
          (3 : Int) ^ (m - 1 - (n + 1 + j))) =
      (2 : Int) ^ (n + 1) *
        sumFin (m - (n + 1)) (fun j =>
          P (n + 1 + j) * (2 : Int) ^ j * (3 : Int) ^ (m - 1 - (n + 1 + j))) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr (m - (n + 1))
    intro j _
    rw [pow_add_int (2 : Int) (n + 1) j]
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [hleft, hright]

/-- Key Gauss-Lemma divisibility step: if `eval23 P m = 0` and `n < m`, then
    `2^(n + 1) ∣ eval23 P (n + 1)`. -/
theorem two_pow_dvd_eval23_prefix (P : Nat → Int) (m n : Nat) (hn : n < m)
    (hzero : eval23 P m = 0) :
    ((2 : Int) ^ (n + 1)) ∣ eval23 P (n + 1) := by
  have hsplit := eval23_split P m n hn
  rw [hzero] at hsplit
  let tail := sumFin (m - (n + 1)) (fun j =>
    P (n + 1 + j) * (2 : Int) ^ j * (3 : Int) ^ (m - 1 - (n + 1 + j)))
  have hmul : (3 : Int) ^ (m - 1 - n) * eval23 P (n + 1) = (2 : Int) ^ (n + 1) * (-tail) := by
    dsimp only [tail]
    rw [Int.mul_neg]
    omega
  have hdvd : ((2 : Int) ^ (n + 1)) ∣ (3 : Int) ^ (m - 1 - n) * eval23 P (n + 1) :=
    ⟨-tail, hmul⟩
  exact dvd_of_two_pow_dvd_three_pow_mul (n + 1) (m - 1 - n) (eval23 P (n + 1)) hdvd

/-- Explicit formula satisfied by `quot3zSub2 P m` whenever `eval23 P m = 0`. -/
theorem quot3zSub2_spec (P : Nat → Int) (m : Nat) (hdeg : degLt P m)
    (hzero : eval23 P m = 0) :
    degLt (quot3zSub2 P m) (m - 1) ∧ ∀ n, P n = mul3zSub2 (quot3zSub2 P m) n := by
  have hdegS : degLt (quot3zSub2 P m) (m - 1) := by
    intro k hk
    unfold quot3zSub2
    have : ¬ (k < m - 1) := by omega
    simp [this]
  refine ⟨hdegS, ?_⟩
  -- Auxiliary identity: for every n < m, `-(2^(n+1)) * quot3zSub2 P m n = eval23 P (n + 1)`
  have hkey : ∀ n, n < m → -((2 : Int) ^ (n + 1) * quot3zSub2 P m n) = eval23 P (n + 1) := by
    intro n hn
    by_cases hlt : n < m - 1
    · unfold quot3zSub2
      simp only [hlt, ↓reduceIte, Int.mul_neg, Int.neg_neg]
      have hdvd := two_pow_dvd_eval23_prefix P m n hn hzero
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Int.mul_ediv_cancel_left q (two_pow_ne_zero (n + 1))]
    · have heq : n + 1 = m := by omega
      unfold quot3zSub2
      simp only [hlt, ↓reduceIte, Int.mul_zero, Int.neg_zero]
      rw [heq, hzero]
  intro n
  by_cases hnm : n < m
  · cases n with
    | zero =>
      have h0 := hkey 0 hnm
      have hev : eval23 P 1 = P 0 := by
        simp [eval23, sumFin]
      rw [hev] at h0
      unfold mul3zSub2
      simp only [↓reduceIte, Int.zero_sub]
      rw [Int.pow_one] at h0
      omega
    | succ k =>
      have hk : k < m := by omega
      have h1 := hkey k hk
      have h2 := hkey (k + 1) hnm
      have hrec := eval23_succ_succ P k
      rw [← h1, ← h2] at hrec
      -- `-(2^(k+2) * S (k+1)) = 3 * (-(2^(k+1) * S k)) + P (k+1) * 2^(k+1)`
      have hpow : (2 : Int) ^ (k + 2) = (2 : Int) ^ (k + 1) * 2 := Int.pow_succ (2 : Int) (k + 1)
      rw [hpow] at hrec
      have hfac : (2 : Int) ^ (k + 1) * P (k + 1) =
          (2 : Int) ^ (k + 1) * (3 * quot3zSub2 P m k - 2 * quot3zSub2 P m (k + 1)) := by
        rw [Int.mul_sub]
        have ha : (2 : Int) ^ (k + 1) * (3 * quot3zSub2 P m k) =
            3 * ((2 : Int) ^ (k + 1) * quot3zSub2 P m k) := by
          simp only [Int.mul_left_comm]
        have hb : (2 : Int) ^ (k + 1) * (2 * quot3zSub2 P m (k + 1)) =
            (2 : Int) ^ (k + 1) * 2 * quot3zSub2 P m (k + 1) := by
          rw [Int.mul_assoc]
        have hc : (2 : Int) ^ (k + 1) * P (k + 1) = P (k + 1) * (2 : Int) ^ (k + 1) :=
          Int.mul_comm _ _
        rw [ha, hb, hc]
        omega
      have hcancel := Int.eq_of_mul_eq_mul_left (two_pow_ne_zero (k + 1)) hfac
      unfold mul3zSub2
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact hcancel
  · have hPn : P n = 0 := hdeg n (by omega)
    rw [hPn]
    cases m with
    | zero =>
      have hS0 : quot3zSub2 P 0 = fun _ => 0 := by
        funext r; simp [quot3zSub2]
      rw [hS0, mul3zSub2_zero]
    | succ m' =>
      symm
      exact mul3zSub2_degLt (Nat.zero_lt_succ m') hdegS n (by omega)

/-- **Theorem 1 (`factor_3z_sub_2_iff_eval23_zero` — Constructive Gauss's Lemma for `(3z - 2)`)**:
    For any integer polynomial `P` of degree `< m`, `eval23 P m = 0` (i.e. `P(2/3) = 0`)
    if and only if `(3z - 2) ∣ P(z)` in `ℤ[z]` with quotient `S` of degree `< m - 1`. -/
theorem factor_3z_sub_2_iff_eval23_zero (P : Nat → Int) (m : Nat) (hdeg : degLt P m) :
    eval23 P m = 0 ↔
    ∃ S : Nat → Int, degLt S (m - 1) ∧ ∀ n, P n = mul3zSub2 S n := by
  constructor
  · intro hzero
    exact ⟨quot3zSub2 P m, quot3zSub2_spec P m hdeg hzero⟩
  · rintro ⟨S, hdegS, hP⟩
    have hcongr : eval23 P m = eval23 (mul3zSub2 S) m :=
      eval23_congr P (mul3zSub2 S) m (fun k _ => hP k)
    rw [hcongr, eval23_mul3zSub2]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have h0 : S m' = 0 := hdegS m' (Nat.le_refl m')
      simp [h0]

/-- Order-`L` cancellation for `(3z - 2)` in `ℤ[[z]]`:
    `((3z - 2) * A)(n) = 0` for all `n < L` iff `A(n) = 0` for all `n < L`. -/
theorem mul3zSub2_vanish_iff (A : Nat → Int) (L : Nat) :
    (∀ n, n < L → mul3zSub2 A n = 0) ↔ (∀ n, n < L → A n = 0) := by
  constructor
  · intro h n hn
    induction n with
    | zero =>
      have h0 := h 0 hn
      unfold mul3zSub2 at h0
      simp only [↓reduceIte, Int.zero_sub] at h0
      omega
    | succ k ih =>
      have hk := ih (by omega)
      have hsucc := h (k + 1) hn
      unfold mul3zSub2 at hsucc
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hsucc
      rw [hk] at hsucc
      omega
  · intro h n hn
    unfold mul3zSub2
    cases n with
    | zero =>
      simp only [↓reduceIte, Int.zero_sub, h 0 hn, Int.mul_zero, Int.neg_zero]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [h k (by omega), h (k + 1) hn]
      omega

/-- Injectivity of multiplication by `(3z - 2)` on `ℤ[[z]]` (uniqueness of quotient). -/
theorem mul3zSub2_injective {S₁ S₂ : Nat → Int} (h : ∀ n, mul3zSub2 S₁ n = mul3zSub2 S₂ n) :
    ∀ n, S₁ n = S₂ n := by
  intro n
  have hdiff : ∀ k, k < n + 1 → mul3zSub2 (fun r => S₁ r - S₂ r) k = 0 := by
    intro k _
    rw [mul3zSub2_sub, h k, Int.sub_self]
  have h0 := (mul3zSub2_vanish_iff (fun r => S₁ r - S₂ r) (n + 1)).mp hdiff n (Nat.lt_succ_self n)
  omega

/-- **Theorem 2 (`euclidean_div_3z_sub_2_scaled` — Exact Scaled Euclidean Division in `ℤ[z]`)**:
    For EVERY integer polynomial `P` of degree `< m`, there exists a unique integer polynomial
    `Q` of degree `< m - 1` such that
    `3^(m - 1) * P(z) = (3z - 2) * Q(z) + eval23 P m`. -/
theorem euclidean_div_3z_sub_2_scaled (P : Nat → Int) (m : Nat) (hdeg : degLt P m) :
    ∃ Q : Nat → Int, degLt Q (m - 1) ∧
      ∀ n, (3 : Int) ^ (m - 1) * P n = mul3zSub2 Q n + (if n = 0 then eval23 P m else 0) := by
  let R : Nat → Int := fun n => (3 : Int) ^ (m - 1) * P n - (if n = 0 then eval23 P m else 0)
  have hdegR : degLt R m := by
    intro k hk
    dsimp only [R]
    rw [hdeg k hk, Int.mul_zero]
    cases m with
    | zero =>
      simp [eval23, sumFin]
    | succ m' =>
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
  have hevR : eval23 R m = 0 := by
    cases m with
    | zero => rfl
    | succ m' =>
      dsimp only [R]
      rw [eval23_sub, eval23_mul_left]
      have hconst : eval23 (fun n => if n = 0 then eval23 P (m' + 1) else 0) (m' + 1) =
          (3 : Int) ^ m' * eval23 P (m' + 1) := by
        show sumFin (m' + 1) (fun k =>
          (if k = 0 then eval23 P (m' + 1) else 0) * (2 : Int) ^ k *
            (3 : Int) ^ (m' + 1 - 1 - k)) = (3 : Int) ^ m' * eval23 P (m' + 1)
        have hcongr :
            sumFin (m' + 1) (fun k =>
              (if k = 0 then eval23 P (m' + 1) else 0) * (2 : Int) ^ k *
                (3 : Int) ^ (m' + 1 - 1 - k)) =
            sumFin (m' + 1) (fun k =>
              if k = 0 then eval23 P (m' + 1) * (3 : Int) ^ m' else 0) := by
          apply sumFin_congr (m' + 1)
          intro k _
          cases k with
          | zero => simp
          | succ j => simp
        rw [hcongr, sumFin_ite_eq (m' + 1) 0 (Nat.zero_lt_succ m'), Int.mul_comm]
      have hsub : m' + 1 - 1 = m' := by omega
      rw [hsub, hconst, Int.sub_self]
  rcases (factor_3z_sub_2_iff_eval23_zero R m hdegR).mp hevR with ⟨Q, hdegQ, hRQ⟩
  refine ⟨Q, hdegQ, fun n => ?_⟩
  have hn := hRQ n
  dsimp only [R] at hn
  omega

/-- Exact leading coefficient of `(3z - 2) * S(z)` when `deg S < m - 1` (`m ≥ 2`). -/
theorem lead_coeff_of_mul3zSub2 {P S : Nat → Int} {m : Nat} (hm : 2 ≤ m)
    (hdegS : degLt S (m - 1)) (hP : ∀ n, P n = mul3zSub2 S n) :
    P (m - 1) = 3 * S (m - 2) := by
  rw [hP (m - 1)]
  unfold mul3zSub2
  have hne : m - 1 ≠ 0 := by omega
  have hsub : m - 1 - 1 = m - 2 := by omega
  have hS0 : S (m - 1) = 0 := hdegS (m - 1) (Nat.le_refl (m - 1))
  simp [hne, hsub, hS0]

/-- **Theorem 3 (`factor_3z_sub_2_forces_lead_mod3_zero` — Algebraic Mod-3 Trap)**:
    If `(3z - 2) ∣ P(z)` in `ℤ[z]` with `deg P < m` (`0 < m`), then automatically
    `(3 : Int) ∣ P (m - 1)` and `P (m - 1) % 3 = 0`!
    This explains algebraically why every `(3z - 2)`-divisible drain vector lands
    inside the codimension-1 mod-3 trap `Q 0 (m - 1) % 3 = 0`. -/
theorem factor_3z_sub_2_forces_lead_mod3_zero (P S : Nat → Int) (m : Nat) (hm : 0 < m)
    (hdegS : degLt S (m - 1)) (hP : ∀ n, P n = mul3zSub2 S n) :
    (3 : Int) ∣ P (m - 1) ∧ P (m - 1) % 3 = 0 := by
  by_cases hm1 : m = 1
  · subst hm1
    have h0 : P 0 = 0 := by
      rw [hP 0]
      unfold mul3zSub2
      have hS0 : S 0 = 0 := hdegS 0 (Nat.le_refl 0)
      simp [hS0]
    simp [h0]
  · have hm2 : 2 ≤ m := by omega
    have hlead := lead_coeff_of_mul3zSub2 hm2 hdegS hP
    rw [hlead]
    exact ⟨Int.dvd_mul_right 3 (S (m - 2)), by omega⟩

/-- Constant term parity forced by `(3z - 2) ∣ P(z)`: `(2 : Int) ∣ P 0` and `P 0 % 2 = 0`. -/
theorem factor_3z_sub_2_forces_const_even (P S : Nat → Int) (hP : ∀ n, P n = mul3zSub2 S n) :
    (2 : Int) ∣ P 0 ∧ P 0 % 2 = 0 := by
  have h0 : P 0 = 2 * (-S 0) := by
    rw [hP 0]
    unfold mul3zSub2
    simp only [↓reduceIte, Int.zero_sub]
    omega
  rw [h0]
  exact ⟨Int.dvd_mul_right 2 (-S 0), by omega⟩

/-! ## Section 6: Exact Drain Polynomial Identities (`d = 1`, `d = 2`, and General `d`) -/

theorem drainPoly_degLt (Q : Nat → Nat → Int) (d m : Nat) (X : Int) :
    degLt (drainPoly Q d m X) m := by
  intro k hk
  unfold drainPoly
  apply sumFin_zero_of (d + 1)
  intro j _
  rw [polyCoeff_degLt Q m j k hk, Int.mul_zero]

/-- General degree-`d` drain identity: `evalH Q d m X = eval23 (drainPoly Q d m X) m`. -/
theorem evalH_eq_eval23_drainPoly (Q : Nat → Nat → Int) (d m : Nat) (X : Int) :
    evalH Q d m X = eval23 (drainPoly Q d m X) m := by
  unfold evalH eval23 drainPoly
  have h1 :
      sumFin (d + 1) (fun j => (-3 : Int) ^ j * X ^ j * evalPoly Q m j) =
      sumFin (d + 1) (fun j =>
        sumFin m (fun k =>
          (-3 : Int) ^ j * X ^ j * polyCoeff Q m j k * (2 : Int) ^ k * (3 : Int) ^ (m - 1 - k))) := by
    apply sumFin_congr (d + 1)
    intro j _
    rw [← eval23_polyCoeff Q m j]
    unfold eval23
    rw [← sumFin_mul_left]
    apply sumFin_congr m
    intro k _
    simp only [Int.mul_assoc]
  rw [h1, sumFin_swap]
  apply sumFin_congr m
  intro k _
  rw [← sumFin_mul_right, ← sumFin_mul_right]

/-- General degree-`d` drain vanishing factorization:
    `evalH Q d m y0 = 0 ↔ (3z - 2) ∣ drainPoly Q d m y0` with quotient of degree `< m - 1`. -/
theorem drain_zero_factors_general (Q : Nat → Nat → Int) (d m : Nat) (y0 : Int) :
    evalH Q d m y0 = 0 ↔
    ∃ S : Nat → Int, degLt S (m - 1) ∧ ∀ n, drainPoly Q d m y0 n = mul3zSub2 S n := by
  rw [evalH_eq_eval23_drainPoly]
  exact factor_3z_sub_2_iff_eval23_zero (drainPoly Q d m y0) m (drainPoly_degLt Q d m y0)

theorem drainPoly1_eq_drainPoly (Q : Nat → Nat → Int) (m : Nat) (X : Int) (k : Nat) :
    drainPoly1 Q m X k = drainPoly Q 1 m X k := by
  unfold drainPoly1 drainPoly
  simp only [sumFin, Int.pow_zero, Int.pow_one, Int.zero_add, Int.one_mul]
  rw [Int.neg_mul, Int.neg_mul]
  omega

/-- **Theorem 4 (`evalH_d1_eq_eval23_comb`)**:
    For `d = 1`, `evalH Q 1 m y0 = eval23 (drainPoly1 Q m y0) m`. -/
theorem evalH_d1_eq_eval23_comb (Q : Nat → Nat → Int) (m : Nat) (y0 : Int) :
    evalH Q 1 m y0 = eval23 (drainPoly1 Q m y0) m := by
  rw [evalH_eq_eval23_drainPoly]
  exact eval23_congr _ _ m (fun k _ => (drainPoly1_eq_drainPoly Q m y0 k).symm)

/-- **Theorem 5 (`drain_zero_factors_D_poly`)**:
    For `d = 1`, `evalH Q 1 m y0 = 0` iff `Q_0(z) - 3 y_0 Q_1(z) = (3z - 2) S(z)` in `ℤ[z]`
    with `deg S < m - 1`. -/
theorem drain_zero_factors_D_poly (Q : Nat → Nat → Int) (m : Nat) (y0 : Int) :
    evalH Q 1 m y0 = 0 ↔
    ∃ S : Nat → Int, degLt S (m - 1) ∧ ∀ n, drainPoly1 Q m y0 n = mul3zSub2 S n := by
  rw [drain_zero_factors_general Q 1 m y0]
  constructor <;> rintro ⟨S, hdegS, hS⟩ <;> refine ⟨S, hdegS, fun n => ?_⟩
  · rw [drainPoly1_eq_drainPoly]; exact hS n
  · rw [← drainPoly1_eq_drainPoly]; exact hS n

theorem drainPoly2_eq_drainPoly (Q : Nat → Nat → Int) (m : Nat) (X : Int) (k : Nat) :
    drainPoly2 Q m X k = drainPoly Q 2 m X k := by
  unfold drainPoly2 drainPoly
  simp only [sumFin, Int.pow_zero, Int.pow_one, Int.zero_add, Int.one_mul]
  have hneg3sq : (-3 : Int) ^ 2 = 9 := rfl
  rw [hneg3sq, Int.neg_mul, Int.neg_mul]
  omega

/-- **Theorem 6 (`evalH_d2_eq_eval23_comb`)**:
    For `d = 2`, `evalH Q 2 m y0 = eval23 (drainPoly2 Q m y0) m`. -/
theorem evalH_d2_eq_eval23_comb (Q : Nat → Nat → Int) (m : Nat) (y0 : Int) :
    evalH Q 2 m y0 = eval23 (drainPoly2 Q m y0) m := by
  rw [evalH_eq_eval23_drainPoly]
  exact eval23_congr _ _ m (fun k _ => (drainPoly2_eq_drainPoly Q m y0 k).symm)

/-- **Theorem 7 (`drain_zero_factors_d2`)**:
    For `d = 2`, `evalH Q 2 m y0 = 0` iff
    `Q_0(z) - 3 y_0 Q_1(z) + 9 y_0^2 Q_2(z) = (3z - 2) S(z)` in `ℤ[z]` with `deg S < m - 1`. -/
theorem drain_zero_factors_d2 (Q : Nat → Nat → Int) (m : Nat) (y0 : Int) :
    evalH Q 2 m y0 = 0 ↔
    ∃ S : Nat → Int, degLt S (m - 1) ∧ ∀ n, drainPoly2 Q m y0 n = mul3zSub2 S n := by
  rw [drain_zero_factors_general Q 2 m y0]
  constructor <;> rintro ⟨S, hdegS, hS⟩ <;> refine ⟨S, hdegS, fun n => ?_⟩
  · rw [drainPoly2_eq_drainPoly]; exact hS n
  · rw [← drainPoly2_eq_drainPoly]; exact hS n

/-! ## Section 7: Exact `I5` Carry-Shadow Algebraic Identities -/

/-- **Theorem 8 (`carry_series_identity`)**:
    For any binary `3/2`-orbit `2 * y(t+1) = 3 * y(t) + eps(t)` with shifted orbit series
    `Y_+(n) = y(n + 1)`, the exact formal power series identity holds coefficient-wise:
    `((2 - 3z) * Y_+)(n) - (if n = 0 then 3 * y 0 else 0) = eps(n)`. -/
theorem carry_series_identity (y eps : Nat → Int) (horb : IsOrbit y eps) (n : Nat) :
    mul2Sub3z (shiftedOrbit y) n - (if n = 0 then 3 * y 0 else 0) = eps n := by
  unfold mul2Sub3z shiftedOrbit
  cases n with
  | zero =>
    simp only [↓reduceIte, Int.sub_zero]
    have h0 := horb 0
    omega
  | succ k =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Int.sub_zero]
    have hk := horb (k + 1)
    omega

/-- Equivalent `(3z - 2)` form of `carry_series_identity`:
    `eps(n) = -(mul3zSub2 Y_+ n) - (if n = 0 then 3 * y 0 else 0)`. -/
theorem carry_series_identity_3zSub2 (y eps : Nat → Int) (horb : IsOrbit y eps) (n : Nat) :
    eps n = -(mul3zSub2 (shiftedOrbit y) n) - (if n = 0 then 3 * y 0 else 0) := by
  have h := carry_series_identity y eps horb n
  rw [mul2Sub3z_eq_neg_mul3zSub2] at h
  omega

/-- Exact scaled shadow power series identity:
    if `3 * r(t) - 2 * r(t+1) = D * eps(t)`, then
    `D * eps(n) = ((3z - 2) * R_+)(n) + (if n = 0 then 3 * r 0 else 0)`. -/
theorem shadow_series_identity (D : Int) (r eps : Nat → Int)
    (hsh : IsScaledShadow D r eps) (n : Nat) :
    D * eps n = mul3zSub2 (shiftedOrbit r) n + (if n = 0 then 3 * r 0 else 0) := by
  unfold mul3zSub2 shiftedOrbit
  cases n with
  | zero =>
    simp only [↓reduceIte, Int.zero_sub]
    have h0 := hsh 0
    omega
  | succ k =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Int.add_zero]
    have hk := hsh (k + 1)
    omega

/-- Unconditional `d = 1` integer carry decomposition (no `evalH = 0` hypothesis needed):
    `Q_0(n) + (Q_1 * F)(n) = (Q_0(n) - 3 y_0 Q_1(n)) - ((3z - 2) * (Q_1 * Y_+))(n)`. -/
theorem I5_orbit_unconditional (y eps : Nat → Int) (Q : Nat → Nat → Int) (m : Nat)
    (horb : IsOrbit y eps) (n : Nat) :
    sumFin 2 (fun j => cauchy (polyCoeff Q m j) (seriesPow eps j) n) =
    drainPoly1 Q m (y 0) n - mul3zSub2 (cauchy (polyCoeff Q m 1) (shiftedOrbit y)) n := by
  simp only [sumFin, Int.zero_add]
  have h0 : cauchy (polyCoeff Q m 0) (seriesPow eps 0) n = polyCoeff Q m 0 n := by
    have hs : seriesPow eps 0 = fun k => if k = 0 then 1 else 0 := by
      funext k; exact seriesPow_zero_eq eps k
    rw [hs, cauchy_delta0_right, Int.one_mul]
  have h1 : cauchy (polyCoeff Q m 1) (seriesPow eps 1) n = cauchy (polyCoeff Q m 1) eps n := by
    apply cauchy_congr _ _ _ _ n (fun _ _ => rfl)
    intro k _; exact seriesPow_one_eq eps k
  rw [h0, h1]
  have heps : eps = fun k => -(mul3zSub2 (shiftedOrbit y) k) - (if k = 0 then 3 * y 0 else 0) := by
    funext k; exact carry_series_identity_3zSub2 y eps horb k
  rw [heps, cauchy_sub_right, cauchy_neg_right, cauchy_mul3zSub2_right, cauchy_delta0_right]
  unfold drainPoly1
  omega

/-- **Theorem 9 (`I5_exact_decomp` — Exact `d = 1` Integer-Level `I5` Decomposition)**:
    When `evalH Q 1 m (y 0) = 0`, letting `S` be the exact integer quotient (`deg S < m - 1`,
    `Q_0 - 3 y_0 Q_1 = (3z - 2) * S`), the entire Hermite-Pade linear form factors as:
    `[z^n] (Q_0 + Q_1 F) = ((3z - 2) * (S - Q_1 * Y_+))(n)`. -/
theorem I5_exact_decomp (y eps : Nat → Int) (Q : Nat → Nat → Int) (m : Nat)
    (horb : IsOrbit y eps) (hzero : evalH Q 1 m (y 0) = 0) :
    ∃ S : Nat → Int, degLt S (m - 1) ∧
      (∀ n, drainPoly1 Q m (y 0) n = mul3zSub2 S n) ∧
      (∀ n, sumFin 2 (fun j => cauchy (polyCoeff Q m j) (seriesPow eps j) n) =
            mul3zSub2 (fun k => S k - cauchy (polyCoeff Q m 1) (shiftedOrbit y) k) n) := by
  rcases (drain_zero_factors_D_poly Q m (y 0)).mp hzero with ⟨S, hdegS, hS⟩
  refine ⟨S, hdegS, hS, fun n => ?_⟩
  rw [I5_orbit_unconditional y eps Q m horb n, hS n, ← mul3zSub2_sub]

/-- **Corollary (`I5_orbit_pade_equivalence`)**:
    Under `evalH Q 1 m (y 0) = 0` with quotient `Q_0 - 3 y_0 Q_1 = (3z - 2) * S`,
    the order-`L` Hermite-Pade condition `Q_0 + Q_1 F ≡ 0 (mod z^L)` is equivalent to
    exact order-`L` Pade approximation of the shifted orbit series `Y_+`:
    `S(n) = (Q_1 * Y_+)(n)` for all `n < L`. -/
theorem I5_orbit_pade_equivalence (y eps : Nat → Int) (Q : Nat → Nat → Int) (S : Nat → Int)
    (m L : Nat) (horb : IsOrbit y eps)
    (hS : ∀ n, drainPoly1 Q m (y 0) n = mul3zSub2 S n) :
    IsHermitePade eps Q 1 m L ↔
    ∀ n, n < L → S n = cauchy (polyCoeff Q m 1) (shiftedOrbit y) n := by
  unfold IsHermitePade
  have hrew : ∀ n,
      sumFin 2 (fun j => cauchy (polyCoeff Q m j) (seriesPow eps j) n) =
      mul3zSub2 (fun k => S k - cauchy (polyCoeff Q m 1) (shiftedOrbit y) k) n := by
    intro n
    rw [I5_orbit_unconditional y eps Q m horb n, hS n, ← mul3zSub2_sub]
  constructor
  · intro hhp n hn
    have hmul : ∀ k, k < L →
        mul3zSub2 (fun r => S r - cauchy (polyCoeff Q m 1) (shiftedOrbit y) r) k = 0 := by
      intro k hk
      rw [← hrew k]
      exact hhp k hk
    have h0 := (mul3zSub2_vanish_iff _ L).mp hmul n hn
    omega
  · intro hpade n hn
    rw [hrew n]
    refine (mul3zSub2_vanish_iff _ L).mpr ?_ n hn
    intro k hk
    rw [hpade k hk, Int.sub_self]

/-- **Theorem 10 (`I5_shadow_exact_decomp` — Exact Scaled `r_t` Shadow `I5` Identity)**:
    For any scaled shadow `3 * r(t) - 2 * r(t+1) = D * eps(t)` and any integer `y0` with
    `evalH Q 1 m y0 = 0` (`Q_0 - 3 y_0 Q_1 = (3z - 2) * S`), letting `Xi := D * y0 + r 0`
    (representing `D * ξ = D * (y_0 + r_0)`):
    `D * [z^n](Q_0 + Q_1 F) = ((3z - 2) * (D * S + Q_1 * R_+))(n) + 3 * Xi * Q_1(n)`. -/
theorem I5_shadow_exact_decomp (D : Int) (r eps : Nat → Int) (Q : Nat → Nat → Int)
    (m : Nat) (y0 : Int) (hsh : IsScaledShadow D r eps) (hzero : evalH Q 1 m y0 = 0) :
    ∃ S : Nat → Int, degLt S (m - 1) ∧
      (∀ n, drainPoly1 Q m y0 n = mul3zSub2 S n) ∧
      (∀ n, D * sumFin 2 (fun j => cauchy (polyCoeff Q m j) (seriesPow eps j) n) =
            mul3zSub2 (fun k => D * S k + cauchy (polyCoeff Q m 1) (shiftedOrbit r) k) n +
            3 * (D * y0 + r 0) * polyCoeff Q m 1 n) := by
  rcases (drain_zero_factors_D_poly Q m y0).mp hzero with ⟨S, hdegS, hS⟩
  refine ⟨S, hdegS, hS, fun n => ?_⟩
  simp only [sumFin, Int.zero_add]
  have h0 : cauchy (polyCoeff Q m 0) (seriesPow eps 0) n = polyCoeff Q m 0 n := by
    have hs : seriesPow eps 0 = fun k => if k = 0 then 1 else 0 := by
      funext k; exact seriesPow_zero_eq eps k
    rw [hs, cauchy_delta0_right, Int.one_mul]
  have h1 : cauchy (polyCoeff Q m 1) (seriesPow eps 1) n = cauchy (polyCoeff Q m 1) eps n := by
    apply cauchy_congr _ _ _ _ n (fun _ _ => rfl)
    intro k _; exact seriesPow_one_eq eps k
  rw [h0, h1, Int.mul_add, ← cauchy_mul_const_right]
  have hDeps : (fun k => D * eps k) =
      fun k => mul3zSub2 (shiftedOrbit r) k + (if k = 0 then 3 * r 0 else 0) := by
    funext k; exact shadow_series_identity D r eps hsh k
  rw [hDeps, cauchy_add_right, cauchy_mul3zSub2_right, cauchy_delta0_right]
  rw [mul3zSub2_add, mul3zSub2_mul_const, ← hS n]
  unfold drainPoly1
  rw [Int.mul_sub, Int.mul_add, Int.add_mul]
  have hterm1 : D * (3 * y0 * polyCoeff Q m 1 n) = 3 * (D * y0) * polyCoeff Q m 1 n := by
    simp only [Int.mul_assoc, Int.mul_comm]
  rw [hterm1]
  omega

/-- Exact `d = 2` square-of-series identity for a binary `3/2`-orbit:
    `(F^2)(n) = (if n = 0 then 9 * y_0^2 else 0)
              + ((3z - 2) * (6 * y_0 * Y_+ + (3z - 2) * (Y_+ * Y_+)))(n)`. -/
theorem carry_series_sq_identity (y eps : Nat → Int) (horb : IsOrbit y eps) (n : Nat) :
    seriesPow eps 2 n =
    (if n = 0 then 9 * (y 0) ^ 2 else 0) +
    mul3zSub2 (fun k =>
      6 * y 0 * shiftedOrbit y k +
      mul3zSub2 (cauchy (shiftedOrbit y) (shiftedOrbit y)) k) n := by
  have hsp2 : seriesPow eps 2 n = cauchy eps eps n := by
    show cauchy (seriesPow eps 1) eps n = cauchy eps eps n
    exact cauchy_congr _ _ _ _ n (fun k _ => seriesPow_one_eq eps k) (fun _ _ => rfl)
  rw [hsp2]
  let A : Nat → Int := fun k => -(mul3zSub2 (shiftedOrbit y) k)
  let B : Nat → Int := fun k => if k = 0 then -(3 * y 0) else 0
  have heps : eps = fun k => A k + B k := by
    funext k
    dsimp only [A, B]
    have h := carry_series_identity_3zSub2 y eps horb k
    by_cases hk : k = 0 <;> simp [hk] at h ⊢ <;> omega
  rw [heps, cauchy_add_left, cauchy_add_right, cauchy_add_right]
  -- Evaluate each of the 4 terms: AA, AB, BA, BB
  have hAA : cauchy A A n =
      mul3zSub2 (mul3zSub2 (cauchy (shiftedOrbit y) (shiftedOrbit y))) n := by
    dsimp only [A]
    have hneg : cauchy (fun k => -mul3zSub2 (shiftedOrbit y) k)
                       (fun k => -mul3zSub2 (shiftedOrbit y) k) n =
                cauchy (mul3zSub2 (shiftedOrbit y)) (mul3zSub2 (shiftedOrbit y)) n := by
      unfold cauchy
      apply sumFin_congr (n + 1)
      intro i _
      exact Int.neg_mul_neg _ _
    rw [hneg, cauchy_mul3zSub2_left]
    have hright : cauchy (shiftedOrbit y) (mul3zSub2 (shiftedOrbit y)) =
        mul3zSub2 (cauchy (shiftedOrbit y) (shiftedOrbit y)) := by
      funext k
      exact cauchy_mul3zSub2_right (shiftedOrbit y) (shiftedOrbit y) k
    rw [hright]
  have hAB : cauchy A B n = mul3zSub2 (fun k => 3 * y 0 * shiftedOrbit y k) n := by
    dsimp only [A, B]
    rw [cauchy_delta0_right, mul3zSub2_mul_const]
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hBA : cauchy B A n = mul3zSub2 (fun k => 3 * y 0 * shiftedOrbit y k) n := by
    rw [cauchy_comm B A n, hAB]
  have hBB : cauchy B B n = if n = 0 then 9 * (y 0) ^ 2 else 0 := by
    dsimp only [B]
    rw [cauchy_delta0_left]
    cases n with
    | zero =>
      simp only [↓reduceIte]
      have hsq : (y 0) ^ 2 = y 0 * y 0 := by rw [Int.pow_succ, Int.pow_one]
      rw [hsq, Int.neg_mul_neg]
      simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [← Int.mul_assoc]
      rfl
    | succ k =>
      simp
  rw [hAA, hAB, hBA, hBB]
  have hcomb :
      mul3zSub2 (fun k => 3 * y 0 * shiftedOrbit y k) n +
      mul3zSub2 (fun k => 3 * y 0 * shiftedOrbit y k) n =
      mul3zSub2 (fun k => 6 * y 0 * shiftedOrbit y k) n := by
    rw [← mul3zSub2_add]
    have hfun : (fun k => 3 * y 0 * shiftedOrbit y k + 3 * y 0 * shiftedOrbit y k) =
                (fun k => 6 * y 0 * shiftedOrbit y k) := by
      funext k
      rw [← Int.add_mul]
      have h6 : 3 * y 0 + 3 * y 0 = 6 * y 0 := by omega
      rw [h6]
    rw [hfun]
  rw [mul3zSub2_add]
  omega

/-- **Theorem 11 (`I5_exact_decomp_d2` — Supercritical `d = 2` Exact `I5` Orbit Decomposition)**:
    When `evalH Q 2 m (y 0) = 0`, letting `S` be the exact integer quotient (`deg S < m - 1`,
    `Q_0 - 3 y_0 Q_1 + 9 y_0^2 Q_2 = (3z - 2) * S`), the entire `d = 2` Hermite-Pade remainder
    factors exactly in `ℤ[[z]]` through `(3z - 2)`:
    `[z^n](Q_0 + Q_1 F + Q_2 F^2) = ((3z - 2) * (S - Q_1 Y_+ + Q_2 (6 y_0 Y_+ + (3z - 2) Y_+^2)))(n)`. -/
theorem I5_exact_decomp_d2 (y eps : Nat → Int) (Q : Nat → Nat → Int) (m : Nat)
    (horb : IsOrbit y eps) (hzero : evalH Q 2 m (y 0) = 0) :
    ∃ S : Nat → Int, degLt S (m - 1) ∧
      (∀ n, drainPoly2 Q m (y 0) n = mul3zSub2 S n) ∧
      (∀ n, sumFin 3 (fun j => cauchy (polyCoeff Q m j) (seriesPow eps j) n) =
            mul3zSub2 (fun k =>
              S k - cauchy (polyCoeff Q m 1) (shiftedOrbit y) k +
              cauchy (polyCoeff Q m 2)
                (fun r => 6 * y 0 * shiftedOrbit y r +
                          mul3zSub2 (cauchy (shiftedOrbit y) (shiftedOrbit y)) r) k) n) := by
  rcases (drain_zero_factors_d2 Q m (y 0)).mp hzero with ⟨S, hdegS, hS⟩
  refine ⟨S, hdegS, hS, fun n => ?_⟩
  rw [sumFin_succ 2]
  rw [I5_orbit_unconditional y eps Q m horb n]
  have hsp2 : seriesPow eps 2 = fun r =>
      (if r = 0 then 9 * (y 0) ^ 2 else 0) +
      mul3zSub2 (fun k =>
        6 * y 0 * shiftedOrbit y k +
        mul3zSub2 (cauchy (shiftedOrbit y) (shiftedOrbit y)) k) r := by
    funext r; exact carry_series_sq_identity y eps horb r
  rw [hsp2, cauchy_add_right, cauchy_delta0_right, cauchy_mul3zSub2_right]
  have hdp2 : drainPoly1 Q m (y 0) n + 9 * (y 0) ^ 2 * polyCoeff Q m 2 n =
      drainPoly2 Q m (y 0) n := by
    unfold drainPoly1 drainPoly2
    omega
  rw [mul3zSub2_add, mul3zSub2_sub, ← hS n, ← hdp2]
  omega

/-! ## Section 8: Exact Drain Descent Theorems (`(3z - 2)` Common-Factor & `z`-Factor) -/

/-- Monotonicity of `IsHermitePade` in contact order `L`. -/
theorem isHermitePade_mono_L {eps : Nat → Int} {Q : Nat → Nat → Int} {d m L₁ L₂ : Nat}
    (hL : L₁ ≤ L₂) (hhp : IsHermitePade eps Q d m L₂) :
    IsHermitePade eps Q d m L₁ :=
  fun n hn => hhp n (Nat.lt_of_lt_of_le hn hL)

/-- Equivalence between `IsHermitePade1` and `IsHermitePade` at `d = 1`. -/
theorem isHermitePade_d1_iff (eps : Nat → Int) (Q : Nat → Nat → Int) (m L : Nat) :
    IsHermitePade eps Q 1 m L ↔ IsHermitePade1 eps (Q 0) (Q 1) m L := by
  unfold IsHermitePade IsHermitePade1
  constructor <;> intro h n hn
  · have hn' := h n hn
    simp only [sumFin, Int.zero_add] at hn'
    have h0 : cauchy (polyCoeff Q m 0) (seriesPow eps 0) n = truncPoly (Q 0) m n := by
      have hs : seriesPow eps 0 = fun k => if k = 0 then 1 else 0 := by
        funext k; exact seriesPow_zero_eq eps k
      rw [hs, cauchy_delta0_right, Int.one_mul]; rfl
    have h1 : cauchy (polyCoeff Q m 1) (seriesPow eps 1) n = cauchy (truncPoly (Q 1) m) eps n :=
      cauchy_congr _ _ _ _ n (fun _ _ => rfl) (fun k _ => seriesPow_one_eq eps k)
    rw [← h0, ← h1]
    exact hn'
  · simp only [sumFin, Int.zero_add]
    have h0 : cauchy (polyCoeff Q m 0) (seriesPow eps 0) n = truncPoly (Q 0) m n := by
      have hs : seriesPow eps 0 = fun k => if k = 0 then 1 else 0 := by
        funext k; exact seriesPow_zero_eq eps k
      rw [hs, cauchy_delta0_right, Int.one_mul]; rfl
    have h1 : cauchy (polyCoeff Q m 1) (seriesPow eps 1) n = cauchy (truncPoly (Q 1) m) eps n :=
      cauchy_congr _ _ _ _ n (fun _ _ => rfl) (fun k _ => seriesPow_one_eq eps k)
    rw [h0, h1]
    exact h n hn

/-- **Theorem 12 (`drain_descent_general` — Full-Order `(3z - 2)` Common-Factor Descent, Arbitrary `d`)**:
    If `Q` satisfies `IsHermitePade eps Q d m L` and `(3z - 2)` divides every `Q^{(j)}`
    (`Q^{(j)} = (3z - 2) * S^{(j)}` with `deg S^{(j)} < m - 1`), then `S` satisfies
    `IsHermitePade eps S d (m - 1) L` — shrinking degree `m → m - 1` with **ZERO loss in `L`**! -/
theorem drain_descent_general (eps : Nat → Int) (Q S : Nat → Nat → Int) (d m L : Nat)
    (hdiv : ∀ j, j ≤ d → degLt (S j) (m - 1) ∧ ∀ n, polyCoeff Q m j n = mul3zSub2 (S j) n) :
    IsHermitePade eps Q d m L ↔ IsHermitePade eps S d (m - 1) L := by
  have hrew : ∀ n,
      sumFin (d + 1) (fun j => cauchy (polyCoeff Q m j) (seriesPow eps j) n) =
      mul3zSub2 (fun k =>
        sumFin (d + 1) (fun j => cauchy (polyCoeff S (m - 1) j) (seriesPow eps j) k)) n := by
    intro n
    rw [mul3zSub2_sumFin]
    apply sumFin_congr (d + 1)
    intro j hj
    have hj' : j ≤ d := by omega
    rcases hdiv j hj' with ⟨hdegSj, hQj⟩
    have hSj : polyCoeff S (m - 1) j = S j := by
      funext k
      exact truncPoly_eq_of_degLt hdegSj k
    rw [hSj, ← cauchy_mul3zSub2_left]
    exact cauchy_congr _ _ _ _ n (fun i _ => hQj i) (fun _ _ => rfl)
  unfold IsHermitePade
  constructor
  · intro hhp
    refine (mul3zSub2_vanish_iff _ L).mp ?_
    intro n hn
    rw [← hrew n]
    exact hhp n hn
  · intro hhpS n hn
    rw [hrew n]
    exact (mul3zSub2_vanish_iff _ L).mpr hhpS n hn

/-- **Theorem 13 (`drain_descent_m_L` — Exact `d = 1` `(3z - 2)` Common-Factor Descent)**:
    For `Q_0, Q_1` with `deg Q_0, Q_1 < m` and `Q_0 = (3z - 2) * S_0`, `Q_1 = (3z - 2) * S_1`
    (`deg S_0, S_1 < m - 1`), `IsHermitePade1 eps Q_0 Q_1 m L` implies BOTH full-order
    `IsHermitePade1 eps S_0 S_1 (m - 1) L` AND `IsHermitePade1 eps S_0 S_1 (m - 1) (L - 1)`,
    AND automatically forces `Q_0 (m - 1) % 3 = 0` (when `0 < m`). -/
theorem drain_descent_m_L (eps Q0 Q1 S0 S1 : Nat → Int) (m L : Nat)
    (hm : 0 < m)
    (hdegS0 : degLt S0 (m - 1)) (hdegS1 : degLt S1 (m - 1))
    (hQ0 : ∀ n, truncPoly Q0 m n = mul3zSub2 S0 n)
    (hQ1 : ∀ n, truncPoly Q1 m n = mul3zSub2 S1 n)
    (hhp : IsHermitePade1 eps Q0 Q1 m L) :
    IsHermitePade1 eps S0 S1 (m - 1) L ∧
    IsHermitePade1 eps S0 S1 (m - 1) (L - 1) ∧
    Q0 (m - 1) % 3 = 0 := by
  let Q : Nat → Nat → Int := fun j => if j = 0 then Q0 else Q1
  let S : Nat → Nat → Int := fun j => if j = 0 then S0 else S1
  have hhpQ : IsHermitePade eps Q 1 m L := (isHermitePade_d1_iff eps Q m L).mpr hhp
  have hdiv : ∀ j, j ≤ 1 → degLt (S j) (m - 1) ∧ ∀ n, polyCoeff Q m j n = mul3zSub2 (S j) n := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; exact ⟨hdegS0, hQ0⟩
    · have hj1 : j = 1 := by omega
      subst hj1; exact ⟨hdegS1, hQ1⟩
  have hhpS : IsHermitePade eps S 1 (m - 1) L := (drain_descent_general eps Q S 1 m L hdiv).mp hhpQ
  have hhpS1 : IsHermitePade1 eps S0 S1 (m - 1) L := (isHermitePade_d1_iff eps S (m - 1) L).mp hhpS
  have hhpS1' : IsHermitePade1 eps S0 S1 (m - 1) (L - 1) :=
    fun n hn => hhpS1 n (by omega)
  have hmod3 : Q0 (m - 1) % 3 = 0 := by
    have htrap := factor_3z_sub_2_forces_lead_mod3_zero (truncPoly Q0 m) S0 m hm hdegS0 hQ0
    have hlt : m - 1 < m := by omega
    have heq : truncPoly Q0 m (m - 1) = Q0 (m - 1) := by simp [truncPoly, hlt]
    rw [heq] at htrap
    exact htrap.2
  exact ⟨hhpS1, hhpS1', hmod3⟩

/-- **Theorem 14 (`drain_descent_d2` — Exact `d = 2` `(3z - 2)` Common-Factor Descent)**:
    If `Q` satisfies `IsHermitePade eps Q 2 m L` and `(3z - 2)` divides `Q_0, Q_1, Q_2`
    with quotients `S_0, S_1, S_2` of degree `< m - 1`, then `S` satisfies full-order
    `IsHermitePade eps S 2 (m - 1) L` (and `Q 0 (m - 1) % 3 = 0` when `0 < m`). -/
theorem drain_descent_d2 (eps : Nat → Int) (Q S : Nat → Nat → Int) (m L : Nat) (hm : 0 < m)
    (hdiv : ∀ j, j ≤ 2 → degLt (S j) (m - 1) ∧ ∀ n, polyCoeff Q m j n = mul3zSub2 (S j) n)
    (hhp : IsHermitePade eps Q 2 m L) :
    IsHermitePade eps S 2 (m - 1) L ∧ Q 0 (m - 1) % 3 = 0 := by
  have hhpS := (drain_descent_general eps Q S 2 m L hdiv).mp hhp
  rcases hdiv 0 (Nat.zero_le 2) with ⟨hdegS0, hQ0⟩
  have htrap := factor_3z_sub_2_forces_lead_mod3_zero (polyCoeff Q m 0) (S 0) m hm hdegS0 hQ0
  have hlt : m - 1 < m := by omega
  have heq : polyCoeff Q m 0 (m - 1) = Q 0 (m - 1) := by simp [polyCoeff, hlt]
  rw [heq] at htrap
  exact ⟨hhpS, htrap.2⟩

/-- **Theorem 15 (`drain_descent_of_all_evalPoly_zero`)**:
    Constructive automatic descent for arbitrary `d`: if `IsHermitePade eps Q d m L` and
    `evalPoly Q m j = 0` for all `j ≤ d`, then the explicit quotient tuple
    `S j := quot3zSub2 (polyCoeff Q m j) m` satisfies `IsHermitePade eps S d (m - 1) L`! -/
theorem drain_descent_of_all_evalPoly_zero (eps : Nat → Int) (Q : Nat → Nat → Int) (d m L : Nat)
    (hhp : IsHermitePade eps Q d m L)
    (heval : ∀ j, j ≤ d → evalPoly Q m j = 0) :
    let S : Nat → Nat → Int := fun j => quot3zSub2 (polyCoeff Q m j) m
    (∀ j, j ≤ d → degLt (S j) (m - 1) ∧ ∀ n, polyCoeff Q m j n = mul3zSub2 (S j) n) ∧
    IsHermitePade eps S d (m - 1) L := by
  intro S
  have hdiv : ∀ j, j ≤ d → degLt (S j) (m - 1) ∧ ∀ n, polyCoeff Q m j n = mul3zSub2 (S j) n := by
    intro j hj
    have hev : eval23 (polyCoeff Q m j) m = 0 := by
      rw [eval23_polyCoeff]
      exact heval j hj
    exact quot3zSub2_spec (polyCoeff Q m j) m (polyCoeff_degLt Q m j) hev
  exact ⟨hdiv, (drain_descent_general eps Q S d m L hdiv).mp hhp⟩

/-- **Theorem 16 (`z_factor_descent_general` — Exact `z`-Factor Contact Descent `(m, L) → (m - 1, L - 1)`)**:
    If `Q` satisfies `IsHermitePade eps Q d m L` (`1 ≤ m`) and every `Q^{(j)}` vanishes at
    `z = 0` (`∀ j ≤ d, Q j 0 = 0`), then `S j k := Q j (k + 1)` satisfies:
    1. `IsHermitePade eps S d (m - 1) (L - 1)`,
    2. `evalH Q d m X = 2 * evalH S d (m - 1) X` (for `2 ≤ m` and every `X : Int`), and
    3. `S 0 (m - 2) = Q 0 (m - 1)` (preserving the mod-3 non-triviality condition!). -/
theorem z_factor_descent_general (eps : Nat → Int) (Q : Nat → Nat → Int) (d m L : Nat)
    (hm : 2 ≤ m)
    (hhp : IsHermitePade eps Q d m L)
    (hconst : ∀ j, j ≤ d → Q j 0 = 0) :
    let S : Nat → Nat → Int := fun j k => Q j (k + 1)
    IsHermitePade eps S d (m - 1) (L - 1) ∧
    (∀ X : Int, evalH Q d m X = 2 * evalH S d (m - 1) X) ∧
    S 0 (m - 2) = Q 0 (m - 1) := by
  intro S
  have hshift : ∀ j, j ≤ d → ∀ k, polyCoeff Q m j k = shiftZ (polyCoeff S (m - 1) j) k := by
    intro j hj k
    cases k with
    | zero =>
      have h0m : 0 < m := by omega
      simp [polyCoeff, h0m, shiftZ, hconst j hj]
    | succ r =>
      unfold polyCoeff shiftZ
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hr : r < m - 1
      · have hr' : r + 1 < m := by omega
        simp [hr, hr', S]
      · have hr' : ¬ (r + 1 < m) := by omega
        simp [hr, hr']
  have hhpS : IsHermitePade eps S d (m - 1) (L - 1) := by
    intro n hn
    have hn1 : n + 1 < L := by omega
    have h0 := hhp (n + 1) hn1
    rw [← h0]
    apply sumFin_congr (d + 1)
    intro j hj
    have hj' : j ≤ d := by omega
    have hq : polyCoeff Q m j = shiftZ (polyCoeff S (m - 1) j) := by
      funext k; exact hshift j hj' k
    rw [hq, cauchy_shiftZ_left_succ]
  have heval : ∀ X : Int, evalH Q d m X = 2 * evalH S d (m - 1) X := by
    intro X
    unfold evalH
    rw [← sumFin_mul_left]
    apply sumFin_congr (d + 1)
    intro j hj
    have hj' : j ≤ d := by omega
    have hevPoly : evalPoly Q m j = 2 * evalPoly S (m - 1) j := by
      unfold evalPoly eval23
      cases m with
      | zero => omega
      | succ m' =>
        rw [sumFin_succ_shift]
        simp only [hconst j hj', Int.zero_mul, Int.zero_add]
        have hm' : m' + 1 - 1 = m' := by omega
        rw [hm', ← sumFin_mul_left]
        apply sumFin_congr m'
        intro k hk
        dsimp only [S]
        have hexp1 : m' - (k + 1) = m' - 1 - k := by omega
        rw [hexp1, Int.pow_succ (2 : Int) k]
        simp only [Int.mul_assoc, Int.mul_comm]
    rw [hevPoly]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hlead : S 0 (m - 2) = Q 0 (m - 1) := by
    dsimp only [S]
    have hidx : m - 2 + 1 = m - 1 := by omega
    rw [hidx]
  exact ⟨hhpS, heval, hlead⟩

end Arch4253DrainDescentCore

#print axioms Arch4253DrainDescentCore.factor_3z_sub_2_iff_eval23_zero
#print axioms Arch4253DrainDescentCore.euclidean_div_3z_sub_2_scaled
#print axioms Arch4253DrainDescentCore.factor_3z_sub_2_forces_lead_mod3_zero
#print axioms Arch4253DrainDescentCore.evalH_d1_eq_eval23_comb
#print axioms Arch4253DrainDescentCore.drain_zero_factors_D_poly
#print axioms Arch4253DrainDescentCore.evalH_d2_eq_eval23_comb
#print axioms Arch4253DrainDescentCore.drain_zero_factors_d2
#print axioms Arch4253DrainDescentCore.carry_series_identity
#print axioms Arch4253DrainDescentCore.I5_exact_decomp
#print axioms Arch4253DrainDescentCore.I5_orbit_pade_equivalence
#print axioms Arch4253DrainDescentCore.I5_shadow_exact_decomp
#print axioms Arch4253DrainDescentCore.I5_exact_decomp_d2
#print axioms Arch4253DrainDescentCore.drain_descent_general
#print axioms Arch4253DrainDescentCore.drain_descent_m_L
#print axioms Arch4253DrainDescentCore.drain_descent_d2
#print axioms Arch4253DrainDescentCore.drain_descent_of_all_evalPoly_zero
#print axioms Arch4253DrainDescentCore.z_factor_descent_general
