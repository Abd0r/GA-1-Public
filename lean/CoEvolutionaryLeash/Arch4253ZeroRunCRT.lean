/-
  Arch 4253-3 (Upgrade Module #74): Pure Lean 4.37.0-rc1 Kernel Formalization
  Zero-Run 3^{s+1} Amplification (Theorem B5.1 / C2-Shock),
  Zero-Run Instant Kill, and Bi-Local CRT Hyperplane Obstruction.

  Zero external dependencies (pure Lean 4 Init only), zero sorry, zero admit,
  zero native_decide, standard axioms only.
-/

namespace Arch4253ZeroRunCRT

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

theorem dvd_sumFin (d : Int) (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → d ∣ f i) :
    d ∣ sumFin n f := by
  induction n with
  | zero => exact Int.dvd_zero d
  | succ n ih =>
    simp only [sumFin]
    exact Int.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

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

theorem sumFin_triangle (L : Nat) (f : Nat → Nat → Int) :
    sumFin L (fun i => sumFin L (fun j => if i + j < L then f i j else 0)) =
    sumFin L (fun n => sumFin (n + 1) (fun i => f i (n - i))) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [sumFin_succ L (fun i => sumFin (L + 1) (fun j => if i + j < L + 1 then f i j else 0))]
    rw [sumFin_succ L (fun n => sumFin (n + 1) (fun i => f i (n - i)))]
    have hlast :
        sumFin (L + 1) (fun j => if L + j < L + 1 then f L j else 0) = f L 0 := by
      have hcongr :
          sumFin (L + 1) (fun j => if L + j < L + 1 then f L j else 0) =
          sumFin (L + 1) (fun j => if j = 0 then f L j else 0) :=
        sumFin_congr (L + 1) _ _ (fun j _ => by
          by_cases hj : j = 0
          · subst hj; simp
          · have h1 : ¬ (L + j < L + 1) := by omega
            simp [hj, h1])
      rw [hcongr, sumFin_ite_eq (L + 1) 0 (Nat.zero_lt_succ L)]
    rw [hlast]
    have hsplit :
        sumFin L (fun i => sumFin (L + 1) (fun j => if i + j < L + 1 then f i j else 0)) =
        sumFin L (fun i =>
          sumFin L (fun j => if i + j < L then f i j else 0) + f i (L - i)) := by
      apply sumFin_congr L
      intro i hi
      have hterm :
          sumFin (L + 1) (fun j => if i + j < L + 1 then f i j else 0) =
          sumFin (L + 1) (fun j =>
            (if i + j < L then f i j else 0) + (if j = L - i then f i j else 0)) := by
        apply sumFin_congr (L + 1)
        intro j _
        by_cases h1 : i + j < L
        · have h2 : i + j < L + 1 := by omega
          have h3 : j ≠ L - i := by omega
          simp [h1, h2, h3]
        · by_cases h2 : j = L - i
          · have h3 : i + j < L + 1 := by omega
            simp only [h1, h3, ↓reduceIte, Int.zero_add]
            simp [h2]
          · have h3 : ¬ (i + j < L + 1) := by omega
            simp [h1, h2, h3]
      rw [hterm, sumFin_add]
      have hlt : sumFin (L + 1) (fun j => if i + j < L then f i j else 0) =
                 sumFin L (fun j => if i + j < L then f i j else 0) := by
        rw [sumFin_succ]
        have hnot : ¬ (i + L < L) := by omega
        simp [hnot]
      have heq : sumFin (L + 1) (fun j => if j = L - i then f i j else 0) = f i (L - i) :=
        sumFin_ite_eq (L + 1) (L - i) (by omega) (fun j => f i j)
      rw [hlt, heq]
    rw [hsplit, sumFin_add, ih, sumFin_succ]
    have hsub0 : L - L = 0 := Nat.sub_self L
    rw [hsub0]
    omega

/-! ## Section 2: Elementary Divisibility & Power Helpers -/

theorem pow_add_int (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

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

theorem dvd_of_three_pow_dvd_two_mul (k : Nat) :
    ∀ x : Int, (3 : Int) ^ k ∣ 2 * x → (3 : Int) ^ k ∣ x := by
  induction k with
  | zero =>
    intro x _
    exact Int.one_dvd x
  | succ k ih =>
    intro x h
    rw [Int.pow_succ] at h ⊢
    have h3 : (3 : Int) ∣ 2 * x := Int.dvd_trans (Int.dvd_mul_left ((3 : Int) ^ k) 3) h
    have h3x : (3 : Int) ∣ x := by
      rcases h3 with ⟨q, hq⟩
      exact ⟨x - q, by omega⟩
    rcases h3x with ⟨x', hx'⟩
    subst hx'
    have h' : (3 : Int) ^ k ∣ 2 * x' := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have : 3 * (2 * x') = 3 * ((3 : Int) ^ k * q) := by
        calc 3 * (2 * x') = 2 * (3 * x') := by omega
          _ = (3 : Int) ^ k * 3 * q := hq
          _ = 3 * ((3 : Int) ^ k * q) := by
            rw [Int.mul_assoc, Int.mul_left_comm]
      omega
    rcases ih x' h' with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc 3 * x' = 3 * ((3 : Int) ^ k * q) := by rw [hq]
      _ = (3 : Int) ^ k * 3 * q := by
        rw [← Int.mul_assoc, Int.mul_comm 3 ((3 : Int) ^ k), Int.mul_assoc]

theorem dvd_trans_add_sub {d a b c : Int} (h1 : d ∣ a - b) (h2 : d ∣ b - c) :
    d ∣ a - c := by
  have heq : a - c = (a - b) + (b - c) := by omega
  rw [heq]
  exact Int.dvd_add h1 h2

theorem dvd_mul_sub_mul {d a b a' b' : Int} (h1 : d ∣ a - a') (h2 : d ∣ b - b') :
    d ∣ a * b - a' * b' := by
  have heq : a * b - a' * b' = (a - a') * b + a' * (b - b') := by
    rw [Int.sub_mul, Int.mul_sub]
    omega
  rw [heq]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left h1) (Int.dvd_mul_of_dvd_right h2)

theorem dvd_pow_sub_pow {d a b : Int} (h : d ∣ a - b) :
    ∀ k : Nat, d ∣ a ^ k - b ^ k := by
  intro k
  induction k with
  | zero =>
    simp only [Int.pow_zero, Int.sub_self]
    exact Int.dvd_zero d
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact dvd_mul_sub_mul ih h

theorem two_pow_natAbs (L : Nat) : ((2 : Int) ^ L).natAbs = 2 ^ L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]
    rfl

theorem two_pow_le_natAbs_of_dvd {L : Nat} {x : Int}
    (hdvd : ((2 : Int) ^ L) ∣ x) (hne : x ≠ 0) :
    2 ^ L ≤ x.natAbs := by
  rcases hdvd with ⟨k, hk⟩
  have hnat : x.natAbs = 2 ^ L * k.natAbs := by
    rw [hk, Int.natAbs_mul, two_pow_natAbs]
  have hkne : k.natAbs ≠ 0 := by
    intro hk0
    have : x.natAbs = 0 := by rw [hnat, hk0]; simp
    exact hne (Int.natAbs_eq_zero.mp this)
  have hkpos : 1 ≤ k.natAbs := by omega
  calc 2 ^ L = 2 ^ L * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ L * k.natAbs := Nat.mul_le_mul_left (2 ^ L) hkpos
    _ = x.natAbs := hnat.symm

/-! ## Section 3: Core Arch 4253-3 Definitions -/

/-- Exact binary `3/2`-orbit: `2 * y(t+1) = 3 * y(t) + eps(t)` for all `t`. -/
def IsOrbit (y : Nat → Int) (eps : Nat → Int) : Prop :=
  ∀ t : Nat, 2 * y (t + 1) = 3 * y t + eps t

/-- Orbit shift invariance: if `(y, eps)` is an orbit, so is `(y(t+·), eps(t+·))`. -/
theorem isOrbit_shift (y eps : Nat → Int) (t : Nat) (horb : IsOrbit y eps) :
    IsOrbit (fun n => y (t + n)) (fun n => eps (t + n)) := by
  intro n
  have h := horb (t + n)
  simpa [Nat.add_assoc] using h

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

/-- Exact order-`L` Hermite-Pade vanishing:
    `[z^n] ∑_{j=0}^{d} Q^{(j)}(z) F_eps(z)^j = 0` for all `n < L`. -/
def IsHermitePade (eps : Nat → Int) (Q : Nat → Nat → Int) (d m L : Nat) : Prop :=
  ∀ n, n < L → sumFin (d + 1) (fun j => cauchy (polyCoeff Q m j) (seriesPow eps j) n) = 0

/-- Cleared evaluation of polynomial `Q^{(j)}` at `z = 2/3`:
    `3^(m-1) * Q^{(j)}(2/3) = ∑_{k=0}^{m-1} Q(j, k) * 2^k * 3^(m-1-k)`. -/
def evalPoly (Q : Nat → Nat → Int) (m j : Nat) : Int :=
  sumFin m (fun k => Q j k * (2 : Int) ^ k * (3 : Int) ^ (m - 1 - k))

/-- Cleared Arch 4253-3 polynomial evaluation:
    `evalH Q d m X = 3^(m-1) * ∑_{j=0}^{d} (-3)^j * Q^{(j)}(2/3) * X^j`. -/
def evalH (Q : Nat → Nat → Int) (d m : Nat) (X : Int) : Int :=
  sumFin (d + 1) (fun j => (-3 : Int) ^ j * X ^ j * evalPoly Q m j)

/-- Cleared truncated series evaluation:
    `evalTrunc L N a = ∑_{n=0}^{L-1} a(n) * 2^n * 3^(N - n)`. -/
def evalTrunc (L N : Nat) (a : Nat → Int) : Int :=
  sumFin L (fun n => a n * (2 : Int) ^ n * (3 : Int) ^ (N - n))

/-! ## Section 4: `2^L` Divisibility of `evalH` on Orbits -/

theorem evalTrunc_add_weight (L N K : Nat) (hN : L ≤ N) (a : Nat → Int) :
    evalTrunc L (N + K) a = (3 : Int) ^ K * evalTrunc L N a := by
  unfold evalTrunc
  rw [← sumFin_mul_left]
  apply sumFin_congr L
  intro n hn
  have hsub : N + K - n = K + (N - n) := by omega
  rw [hsub, pow_add_int]
  simp only [Int.mul_assoc, Int.mul_left_comm]

theorem dvd_evalTrunc_mul_sub_cauchy (L N₁ N₂ : Nat) (hN₁ : L ≤ N₁) (hN₂ : L ≤ N₂)
    (a b : Nat → Int) :
    ((2 : Int) ^ L) ∣
      evalTrunc L N₁ a * evalTrunc L N₂ b - evalTrunc L (N₁ + N₂) (cauchy a b) := by
  let f : Nat → Nat → Int := fun i j =>
    a i * b j * (2 : Int) ^ (i + j) * (3 : Int) ^ (N₁ + N₂ - (i + j))
  have hprod :
      evalTrunc L N₁ a * evalTrunc L N₂ b =
      sumFin L (fun i => sumFin L (fun j => f i j)) := by
    unfold evalTrunc
    rw [← sumFin_mul_right]
    apply sumFin_congr L
    intro i hi
    rw [← sumFin_mul_left]
    apply sumFin_congr L
    intro j hj
    dsimp only [f]
    have hexp : N₁ - i + (N₂ - j) = N₁ + N₂ - (i + j) := by omega
    rw [pow_add_int (2 : Int) i j, ← hexp, pow_add_int (3 : Int) (N₁ - i) (N₂ - j)]
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have hcauchy :
      evalTrunc L (N₁ + N₂) (cauchy a b) =
      sumFin L (fun i => sumFin L (fun j => if i + j < L then f i j else 0)) := by
    rw [sumFin_triangle L f]
    unfold evalTrunc cauchy
    apply sumFin_congr L
    intro n hn
    rw [← sumFin_mul_right, ← sumFin_mul_right]
    apply sumFin_congr (n + 1)
    intro i hi
    dsimp only [f]
    have hadd : i + (n - i) = n := by omega
    rw [hadd]
  rw [hprod, hcauchy, ← sumFin_sub]
  apply dvd_sumFin ((2 : Int) ^ L) L
  intro i _
  rw [← sumFin_sub]
  apply dvd_sumFin ((2 : Int) ^ L) L
  intro j _
  by_cases hij : i + j < L
  · simp [hij]
  · simp only [hij, ↓reduceIte, Int.sub_zero]
    dsimp only [f]
    have hge : L ≤ i + j := by omega
    have hdvd : (2 : Int) ^ L ∣ (2 : Int) ^ (i + j) := two_pow_dvd_two_pow hge
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right hdvd)

theorem evalTrunc_eps_eq (L : Nat) (y eps : Nat → Int) (horb : IsOrbit y eps) :
    evalTrunc L L eps = 3 * (2 : Int) ^ L * y L - (3 : Int) ^ (L + 1) * y 0 := by
  unfold evalTrunc
  let g : Nat → Int := fun k => y k * (2 : Int) ^ k * (3 : Int) ^ (L + 1 - k)
  have hcongr :
      sumFin L (fun n => eps n * (2 : Int) ^ n * (3 : Int) ^ (L - n)) =
      sumFin L (fun n => g (n + 1) - g n) := by
    apply sumFin_congr L
    intro n hn
    have hstep : eps n = 2 * y (n + 1) - 3 * y n := by
      have := horb n; omega
    dsimp only [g]
    have he1 : L + 1 - (n + 1) = L - n := by omega
    have he2 : L + 1 - n = (L - n) + 1 := by omega
    rw [hstep, he1, he2, Int.pow_succ (2 : Int) n, Int.pow_succ (3 : Int) (L - n)]
    rw [Int.sub_mul, Int.sub_mul]
    have h1 : 2 * y (n + 1) * (2 : Int) ^ n * (3 : Int) ^ (L - n) =
              y (n + 1) * ((2 : Int) ^ n * 2) * (3 : Int) ^ (L - n) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have h2 : 3 * y n * (2 : Int) ^ n * (3 : Int) ^ (L - n) =
              y n * (2 : Int) ^ n * ((3 : Int) ^ (L - n) * 3) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [h1, h2]
  rw [hcongr, sumFin_telescope L g]
  dsimp only [g]
  have h1 : L + 1 - L = 1 := by omega
  have h2 : L + 1 - 0 = L + 1 := by omega
  rw [h1, h2, Int.pow_one]
  have hr1 : y L * (2 : Int) ^ L * 3 = 3 * (2 : Int) ^ L * y L := by
    simp only [Int.mul_assoc, Int.mul_comm]
  have hr2 : y 0 * (2 : Int) ^ 0 * (3 : Int) ^ (L + 1) = (3 : Int) ^ (L + 1) * y 0 := by
    rw [Int.pow_zero, Int.mul_one, Int.mul_comm]
  rw [hr1, hr2]

theorem dvd_evalTrunc_eps (L : Nat) (y eps : Nat → Int) (horb : IsOrbit y eps) :
    ((2 : Int) ^ L) ∣ evalTrunc L L eps - (-3 * y 0) * (3 : Int) ^ L := by
  rw [evalTrunc_eps_eq L y eps horb, Int.pow_succ (3 : Int) L]
  have heq :
      3 * (2 : Int) ^ L * y L - (3 : Int) ^ L * 3 * y 0 - (-3 * y 0) * (3 : Int) ^ L =
      (2 : Int) ^ L * (3 * y L) := by
    have h1 : (3 : Int) ^ L * 3 * y 0 = 3 * y 0 * (3 : Int) ^ L := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have h2 : (-3 * y 0) * (3 : Int) ^ L = -(3 * y 0 * (3 : Int) ^ L) := by
      rw [Int.neg_mul, Int.neg_mul]
    have h3 : 3 * (2 : Int) ^ L * y L = (2 : Int) ^ L * (3 * y L) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [h1, h2, h3]
    omega
  rw [heq]
  exact Int.dvd_mul_right ((2 : Int) ^ L) (3 * y L)

theorem dvd_evalTrunc_seriesPow (L : Nat) (hL : 0 < L) (y eps : Nat → Int)
    (horb : IsOrbit y eps) :
    ∀ j : Nat, ((2 : Int) ^ L) ∣
      evalTrunc L ((j + 1) * L) (seriesPow eps j) -
        (-3 * y 0) ^ j * (3 : Int) ^ ((j + 1) * L) := by
  intro j
  induction j with
  | zero =>
    simp only [Nat.zero_add, Nat.one_mul, Int.pow_zero, Int.one_mul]
    have h0 : evalTrunc L L (seriesPow eps 0) = (3 : Int) ^ L := by
      unfold evalTrunc
      have hcongr :
          sumFin L (fun n => seriesPow eps 0 n * (2 : Int) ^ n * (3 : Int) ^ (L - n)) =
          sumFin L (fun n => if n = 0 then (3 : Int) ^ L else 0) := by
        apply sumFin_congr L
        intro n _
        cases n with
        | zero => simp [seriesPow]
        | succ k => simp [seriesPow]
      rw [hcongr, sumFin_ite_eq L 0 hL (fun _ => (3 : Int) ^ L)]
    rw [h0, Int.sub_self]
    exact Int.dvd_zero _
  | succ j ih =>
    have hN1 : L ≤ (j + 1) * L := by
      have : 1 * L ≤ (j + 1) * L := Nat.mul_le_mul_right L (Nat.succ_le_succ (Nat.zero_le j))
      simpa using this
    have hprod :=
      dvd_evalTrunc_mul_sub_cauchy L ((j + 1) * L) L hN1 (Nat.le_refl L)
        (seriesPow eps j) eps
    have hmul := dvd_mul_sub_mul ih (dvd_evalTrunc_eps L y eps horb)
    have hCD : ((2 : Int) ^ L) ∣
        evalTrunc L ((j + 1) * L + L) (cauchy (seriesPow eps j) eps) -
        ((-3 * y 0) ^ j * (3 : Int) ^ ((j + 1) * L)) * ((-3 * y 0) * (3 : Int) ^ L) := by
      have hneg : ((2 : Int) ^ L) ∣
          evalTrunc L ((j + 1) * L + L) (cauchy (seriesPow eps j) eps) -
          evalTrunc L ((j + 1) * L) (seriesPow eps j) * evalTrunc L L eps := by
        have := Int.dvd_neg.mpr hprod
        simpa [Int.neg_sub] using this
      exact dvd_trans_add_sub hneg hmul
    have hexp : (j + 1 + 1) * L = (j + 1) * L + L := by
      rw [Nat.succ_mul]
    rw [hexp]
    have hseries : seriesPow eps (j + 1) = cauchy (seriesPow eps j) eps := by
      funext n; rfl
    rw [hseries]
    have hrhs :
        ((-3 * y 0) ^ j * (3 : Int) ^ ((j + 1) * L)) * ((-3 * y 0) * (3 : Int) ^ L) =
        (-3 * y 0) ^ (j + 1) * (3 : Int) ^ ((j + 1) * L + L) := by
      rw [Int.pow_succ (-3 * y 0) j, pow_add_int (3 : Int) ((j + 1) * L) L]
      simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [← hrhs]
    exact hCD

theorem dvd_evalTrunc_poly (Q : Nat → Nat → Int) (m L j : Nat) :
    ((2 : Int) ^ L) ∣
      evalTrunc L (m + L) (polyCoeff Q m j) - (3 : Int) ^ (L + 1) * evalPoly Q m j := by
  have hpoly :
      (3 : Int) ^ (L + 1) * evalPoly Q m j =
      sumFin m (fun k => Q j k * (2 : Int) ^ k * (3 : Int) ^ (m + L - k)) := by
    unfold evalPoly
    rw [← sumFin_mul_left]
    apply sumFin_congr m
    intro k hk
    have hexp : L + 1 + (m - 1 - k) = m + L - k := by omega
    rw [← hexp, pow_add_int (3 : Int) (L + 1) (m - 1 - k)]
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [hpoly]
  unfold evalTrunc polyCoeff
  let M := max L m
  have hpad : ∀ (A B : Nat) (hAB : A ≤ B) (f : Nat → Int),
      sumFin A f = sumFin B (fun k => if k < A then f k else 0) := by
    intro A B hAB f
    induction B with
    | zero =>
      have : A = 0 := by omega
      subst this; rfl
    | succ B ih =>
      by_cases hA : A ≤ B
      · simp only [sumFin]
        rw [ih hA]
        have : ¬ (B < A) := by omega
        simp [this]
      · have : A = B + 1 := by omega
        subst this
        apply sumFin_congr (B + 1)
        intro k hk
        simp [hk]
  have h1 :
      sumFin L (fun k => (if k < m then Q j k else 0) * (2 : Int) ^ k * (3 : Int) ^ (m + L - k)) =
      sumFin M (fun k => if k < L ∧ k < m then Q j k * (2 : Int) ^ k * (3 : Int) ^ (m + L - k) else 0) := by
    rw [hpad L M (Nat.le_max_left L m)]
    apply sumFin_congr M
    intro k _
    by_cases hkL : k < L <;> by_cases hkm : k < m <;> simp [hkL, hkm]
  have h2 :
      sumFin m (fun k => Q j k * (2 : Int) ^ k * (3 : Int) ^ (m + L - k)) =
      sumFin M (fun k => if k < m then Q j k * (2 : Int) ^ k * (3 : Int) ^ (m + L - k) else 0) :=
    hpad m M (Nat.le_max_right L m) _
  rw [h1, h2, ← sumFin_sub]
  apply dvd_sumFin ((2 : Int) ^ L) M
  intro k _
  by_cases hkm : k < m
  · by_cases hkL : k < L
    · simp [hkm, hkL]
    · simp only [hkm, hkL, false_and, ↓reduceIte, Int.zero_sub]
      apply Int.dvd_neg.mpr
      have hge : L ≤ k := by omega
      have hdvd : (2 : Int) ^ L ∣ (2 : Int) ^ k := two_pow_dvd_two_pow hge
      exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right hdvd)
  · simp [hkm]

theorem two_pow_dvd_evalH (y eps : Nat → Int) (Q : Nat → Nat → Int) (d m L : Nat)
    (horb : IsOrbit y eps) (hhp : IsHermitePade eps Q d m L) :
    ((2 : Int) ^ L) ∣ evalH Q d m (y 0) := by
  by_cases hL : L = 0
  · subst hL
    exact Int.one_dvd _
  have hLpos : 0 < L := by omega
  have hNd : L ≤ (d + 1) * L := by
    have : 1 * L ≤ (d + 1) * L := Nat.mul_le_mul_right L (Nat.succ_le_succ (Nat.zero_le d))
    simpa using this
  have hsum_zero :
      sumFin (d + 1) (fun j =>
        evalTrunc L (m + L + (d + 1) * L)
          (cauchy (polyCoeff Q m j) (seriesPow eps j))) = 0 := by
    unfold evalTrunc
    rw [sumFin_swap]
    apply sumFin_zero_of L
    intro n hn
    rw [sumFin_mul_right, sumFin_mul_right, hhp n hn]
    simp
  have hterm_dvd : ∀ j, j < d + 1 →
      ((2 : Int) ^ L) ∣
        evalTrunc L (m + L + (d + 1) * L) (cauchy (polyCoeff Q m j) (seriesPow eps j)) -
        (3 : Int) ^ ((d + 2) * L + 1) * ((-3 : Int) ^ j * (y 0) ^ j * evalPoly Q m j) := by
    intro j hj
    have hN1 : L ≤ m + L := Nat.le_add_left L m
    have hprod :=
      dvd_evalTrunc_mul_sub_cauchy L (m + L) ((d + 1) * L) hN1 hNd
        (polyCoeff Q m j) (seriesPow eps j)
    have hq := dvd_evalTrunc_poly Q m L j
    have hp_base := dvd_evalTrunc_seriesPow L hLpos y eps horb j
    have hNj : L ≤ (j + 1) * L := by
      have : 1 * L ≤ (j + 1) * L := Nat.mul_le_mul_right L (Nat.succ_le_succ (Nat.zero_le j))
      simpa using this
    have hlift_eq : (d + 1) * L = (j + 1) * L + (d - j) * L := by
      have hdj : d + 1 = (j + 1) + (d - j) := by omega
      rw [hdj, Nat.add_mul]
    have hp : ((2 : Int) ^ L) ∣
        evalTrunc L ((d + 1) * L) (seriesPow eps j) -
        (-3 * y 0) ^ j * (3 : Int) ^ ((d + 1) * L) := by
      rw [hlift_eq, evalTrunc_add_weight L ((j + 1) * L) ((d - j) * L) hNj]
      have h1 : ((2 : Int) ^ L) ∣
          (3 : Int) ^ ((d - j) * L) *
            (evalTrunc L ((j + 1) * L) (seriesPow eps j) -
              (-3 * y 0) ^ j * (3 : Int) ^ ((j + 1) * L)) :=
        Int.dvd_mul_of_dvd_right hp_base
      rw [Int.mul_sub] at h1
      have h2 :
          (3 : Int) ^ ((d - j) * L) * ((-3 * y 0) ^ j * (3 : Int) ^ ((j + 1) * L)) =
          (-3 * y 0) ^ j * (3 : Int) ^ ((j + 1) * L + (d - j) * L) := by
        rw [pow_add_int (3 : Int) ((j + 1) * L) ((d - j) * L)]
        simp only [Int.mul_left_comm, Int.mul_comm]
      rw [h2] at h1
      exact h1
    have hmul := dvd_mul_sub_mul hq hp
    have hneg : ((2 : Int) ^ L) ∣
        evalTrunc L (m + L + (d + 1) * L) (cauchy (polyCoeff Q m j) (seriesPow eps j)) -
        evalTrunc L (m + L) (polyCoeff Q m j) * evalTrunc L ((d + 1) * L) (seriesPow eps j) := by
      have := Int.dvd_neg.mpr hprod
      simpa [Int.neg_sub] using this
    have hcomb := dvd_trans_add_sub hneg hmul
    have hpow_mul : ∀ (a b : Int) (k : Nat), (a * b) ^ k = a ^ k * b ^ k := by
      intro a b k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hrhs :
        ((3 : Int) ^ (L + 1) * evalPoly Q m j) *
          ((-3 * y 0) ^ j * (3 : Int) ^ ((d + 1) * L)) =
        (3 : Int) ^ ((d + 2) * L + 1) * ((-3 : Int) ^ j * (y 0) ^ j * evalPoly Q m j) := by
      rw [hpow_mul (-3 : Int) (y 0) j]
      have hexp : (d + 2) * L + 1 = (L + 1) + (d + 1) * L := by
        have : (d + 2) * L = (d + 1) * L + L := by rw [Nat.succ_mul]
        omega
      rw [hexp, pow_add_int (3 : Int) (L + 1) ((d + 1) * L)]
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [← hrhs]
    exact hcomb
  have hsum_dvd :
      ((2 : Int) ^ L) ∣
        sumFin (d + 1) (fun j =>
          evalTrunc L (m + L + (d + 1) * L) (cauchy (polyCoeff Q m j) (seriesPow eps j))) -
        (3 : Int) ^ ((d + 2) * L + 1) * evalH Q d m (y 0) := by
    unfold evalH
    rw [← sumFin_mul_left, ← sumFin_sub]
    exact dvd_sumFin ((2 : Int) ^ L) (d + 1) _ hterm_dvd
  rw [hsum_zero, Int.zero_sub] at hsum_dvd
  have hpos : ((2 : Int) ^ L) ∣ (3 : Int) ^ ((d + 2) * L + 1) * evalH Q d m (y 0) :=
    Int.dvd_neg.mp hsum_dvd
  exact dvd_of_two_pow_dvd_three_pow_mul L ((d + 2) * L + 1) (evalH Q d m (y 0)) hpos

/-! ## Section 5: Zero-Run `3^s` Divisibility & Theorem B5.1 (`3^{s+1}` Amplification) -/

/-- **Theorem 1 (`zero_run_three_pow_dvd`)**:
    On any binary `3/2`-orbit `(y, eps)`, a zero-run of length `s` starting at `t`
    (`∀ j < s, eps (t + j) = 0`) forces `(3^s : Int) ∣ y (t + s)`. -/
theorem zero_run_three_pow_dvd (y eps : Nat → Int) (t s : Nat)
    (horb : IsOrbit y eps) (hzero : ∀ j, j < s → eps (t + j) = 0) :
    ((3 : Int) ^ s) ∣ y (t + s) := by
  induction s with
  | zero =>
    exact Int.one_dvd _
  | succ s ih =>
    have hprev : ((3 : Int) ^ s) ∣ y (t + s) :=
      ih (fun j hj => hzero j (Nat.lt_succ_of_lt hj))
    have heps : eps (t + s) = 0 := hzero s (Nat.lt_succ_self s)
    have hstep : 2 * y (t + (s + 1)) = 3 * y (t + s) := by
      have h := horb (t + s)
      rw [heps, Int.add_zero] at h
      simpa [Nat.add_assoc] using h
    have h3mul : ((3 : Int) ^ (s + 1)) ∣ 2 * y (t + (s + 1)) := by
      rw [hstep, Int.pow_succ]
      rcases hprev with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hq]
      simp only [Int.mul_left_comm, Int.mul_comm]
    exact dvd_of_three_pow_dvd_two_mul (s + 1) (y (t + (s + 1))) h3mul

/-- Helper: For any integer `X` divisible by `3^s`, every `j ≥ 1` term in `evalH Q d m X`
    carries a factor of `3^(s+1)`, leaving `evalPoly Q m 0` mod `3^(s+1)`. -/
theorem three_pow_dvd_evalH_sub_evalPoly0 (Q : Nat → Nat → Int) (d m s : Nat) (X : Int)
    (h3 : ((3 : Int) ^ s) ∣ X) :
    ((3 : Int) ^ (s + 1)) ∣ (evalH Q d m X - evalPoly Q m 0) := by
  unfold evalH
  induction d with
  | zero =>
    simp only [sumFin, Int.pow_zero, Int.one_mul, Int.zero_add, Int.sub_self]
    exact Int.dvd_zero _
  | succ d ih =>
    rw [sumFin_succ]
    have hterm :
        ((3 : Int) ^ (s + 1)) ∣
          (-3 : Int) ^ (d + 1) * X ^ (d + 1) * evalPoly Q m (d + 1) := by
      rw [Int.pow_succ (-3 : Int) d, Int.pow_succ X d, Int.pow_succ (3 : Int) s]
      rcases h3 with ⟨q, hq⟩
      have hXpow : X ^ d * X = X ^ d * ((3 : Int) ^ s * q) := by rw [← hq]
      refine ⟨-(((-3 : Int) ^ d) * (X ^ d) * q * evalPoly Q m (d + 1)), ?_⟩
      rw [hXpow]
      have h1 : (-3 : Int) = -(3 : Int) := rfl
      rw [h1, Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.mul_neg]
      congr 1
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have heq :
        sumFin (d + 1) (fun j => (-3 : Int) ^ j * X ^ j * evalPoly Q m j) +
          (-3 : Int) ^ (d + 1) * X ^ (d + 1) * evalPoly Q m (d + 1) -
          evalPoly Q m 0 =
        (sumFin (d + 1) (fun j => (-3 : Int) ^ j * X ^ j * evalPoly Q m j) -
          evalPoly Q m 0) +
          (-3 : Int) ^ (d + 1) * X ^ (d + 1) * evalPoly Q m (d + 1) := by omega
    rw [heq]
    exact Int.dvd_add ih hterm

/-- **Theorem 2 (`zero_run_evalH_mod_three_pow` — Theorem B5.1 / C2-Shock)**:
    Under a zero-run of length `s` ending at `t` (`(3^s : Int) ∣ y t`), for EVERY `Q, d, m`:
    `((3 : Int) ^ (s + 1)) ∣ (evalH Q d m (y t) - evalPoly Q m 0)`
    — completely independent of `y t` and `Q^{(1)}, ..., Q^{(d)}`. -/
theorem zero_run_evalH_mod_three_pow (Q : Nat → Nat → Int) (d m s : Nat)
    (y : Nat → Int) (t : Nat) (h3 : ((3 : Int) ^ s) ∣ y t) :
    ((3 : Int) ^ (s + 1)) ∣ (evalH Q d m (y t) - evalPoly Q m 0) :=
  three_pow_dvd_evalH_sub_evalPoly0 Q d m s (y t) h3

/-- **Theorem 3 (`short_zero_run_kills_orbit` — Zero-Run Instant Kill)**:
    If `(y, eps)` is a binary `3/2`-orbit, `(3^s : Int) ∣ y t`, `Q` satisfies the
    shifted order-`L` Hermite-Pade condition at `t`, `¬ ((3 : Int) ^ (s + 1) ∣ evalPoly Q m 0)`,
    and `(evalH Q d m (y t)).natAbs < 2 ^ L`, then `False`. -/
theorem short_zero_run_kills_orbit (y eps : Nat → Int) (Q : Nat → Nat → Int)
    (d m L t s : Nat)
    (horb : IsOrbit y eps)
    (h3 : ((3 : Int) ^ s) ∣ y t)
    (hhp : IsHermitePade (fun n => eps (t + n)) Q d m L)
    (hndvd : ¬ (((3 : Int) ^ (s + 1)) ∣ evalPoly Q m 0))
    (hshort : (evalH Q d m (y t)).natAbs < 2 ^ L) :
    False := by
  have hdvd2 : ((2 : Int) ^ L) ∣ evalH Q d m (y t) := by
    have hshift := isOrbit_shift y eps t horb
    have h := two_pow_dvd_evalH (fun n => y (t + n)) (fun n => eps (t + n)) Q d m L hshift hhp
    simpa [Nat.add_zero] using h
  have hne : evalH Q d m (y t) ≠ 0 := by
    intro hzero
    have h3sub := zero_run_evalH_mod_three_pow Q d m s y t h3
    rw [hzero, Int.zero_sub] at h3sub
    exact hndvd (Int.dvd_neg.mp h3sub)
  have hle : 2 ^ L ≤ (evalH Q d m (y t)).natAbs :=
    two_pow_le_natAbs_of_dvd hdvd2 hne
  omega

/-- **Corollary (`zero_run_bits_kill_orbit`)**:
    End-to-end combination of `zero_run_three_pow_dvd` and `short_zero_run_kills_orbit`:
    an explicit zero-run `∀ j < s, eps (t + j) = 0` followed by a short shifted Hermite-Pade
    vector at `t + s` with `3^(s+1) ∤ evalPoly Q m 0` kills the orbit. -/
theorem zero_run_bits_kill_orbit (y eps : Nat → Int) (Q : Nat → Nat → Int)
    (d m L t s : Nat)
    (horb : IsOrbit y eps)
    (hzero : ∀ j, j < s → eps (t + j) = 0)
    (hhp : IsHermitePade (fun n => eps (t + s + n)) Q d m L)
    (hndvd : ¬ (((3 : Int) ^ (s + 1)) ∣ evalPoly Q m 0))
    (hshort : (evalH Q d m (y (t + s))).natAbs < 2 ^ L) :
    False :=
  short_zero_run_kills_orbit y eps Q d m L (t + s) s horb
    (zero_run_three_pow_dvd y eps t s horb hzero) hhp hndvd hshort

/-! ## Section 6: Bi-Local CRT Hyperplane Congruence & Kill -/

/-- Polynomial congruence for `evalH`: if `M ∣ X - Y`, then `M ∣ evalH Q d m X - evalH Q d m Y`. -/
theorem dvd_evalH_sub_of_dvd_sub (M : Int) (Q : Nat → Nat → Int) (d m : Nat)
    (X Y : Int) (hXY : M ∣ X - Y) :
    M ∣ evalH Q d m X - evalH Q d m Y := by
  unfold evalH
  rw [← sumFin_sub]
  apply dvd_sumFin M (d + 1)
  intro j _
  have hpow : M ∣ X ^ j - Y ^ j := dvd_pow_sub_pow hXY j
  have heq :
      (-3 : Int) ^ j * X ^ j * evalPoly Q m j - (-3 : Int) ^ j * Y ^ j * evalPoly Q m j =
      ((-3 : Int) ^ j * evalPoly Q m j) * (X ^ j - Y ^ j) := by
    rw [Int.mul_sub]
    simp only [Int.mul_left_comm, Int.mul_comm]
  rw [heq]
  exact Int.dvd_mul_of_dvd_right hpow

/-- **Bi-Local CRT Hyperplane Kill (`bi_local_crt_kills_orbit`)**:
    Given a past-bit mod-`3^k` approximation `a` (`3^k ∣ y t - a`) and a future-bit
    mod-`2^(L+Δ)` approximation `b` (`2^(L+Δ) ∣ y t - b`), any short shifted
    Hermite-Pade vector outside the Bi-Local CRT hyperplane
    `¬ (3^k ∣ evalH Q d m a) ∨ ¬ (2^(L+Δ) ∣ evalH Q d m b)` kills the orbit. -/
theorem bi_local_crt_kills_orbit (y eps : Nat → Int) (Q : Nat → Nat → Int)
    (d m L t k delta : Nat) (a b : Int)
    (horb : IsOrbit y eps)
    (hhp : IsHermitePade (fun n => eps (t + n)) Q d m L)
    (hpast : ((3 : Int) ^ k) ∣ y t - a)
    (hfut : ((2 : Int) ^ (L + delta)) ∣ y t - b)
    (hmiss : ¬ (((3 : Int) ^ k) ∣ evalH Q d m a) ∨
             ¬ (((2 : Int) ^ (L + delta)) ∣ evalH Q d m b))
    (hshort : (evalH Q d m (y t)).natAbs < 2 ^ L) :
    False := by
  have hdvd2 : ((2 : Int) ^ L) ∣ evalH Q d m (y t) := by
    have hshift := isOrbit_shift y eps t horb
    have h := two_pow_dvd_evalH (fun n => y (t + n)) (fun n => eps (t + n)) Q d m L hshift hhp
    simpa [Nat.add_zero] using h
  have hne : evalH Q d m (y t) ≠ 0 := by
    intro hzero
    cases hmiss with
    | inl h3miss =>
      have hcong := dvd_evalH_sub_of_dvd_sub ((3 : Int) ^ k) Q d m (y t) a hpast
      rw [hzero, Int.zero_sub] at hcong
      exact h3miss (Int.dvd_neg.mp hcong)
    | inr h2miss =>
      have hcong := dvd_evalH_sub_of_dvd_sub ((2 : Int) ^ (L + delta)) Q d m (y t) b hfut
      rw [hzero, Int.zero_sub] at hcong
      exact h2miss (Int.dvd_neg.mp hcong)
  have hle : 2 ^ L ≤ (evalH Q d m (y t)).natAbs :=
    two_pow_le_natAbs_of_dvd hdvd2 hne
  omega

end Arch4253ZeroRunCRT

#print axioms Arch4253ZeroRunCRT.zero_run_three_pow_dvd
#print axioms Arch4253ZeroRunCRT.zero_run_evalH_mod_three_pow
#print axioms Arch4253ZeroRunCRT.short_zero_run_kills_orbit
#print axioms Arch4253ZeroRunCRT.zero_run_bits_kill_orbit
#print axioms Arch4253ZeroRunCRT.bi_local_crt_kills_orbit
