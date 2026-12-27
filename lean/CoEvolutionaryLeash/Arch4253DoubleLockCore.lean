/-
  Arch 4253 / MS11-S3-30: Pure Lean 4.37.0-rc1 Kernel Formalization
  Exact Algebraic Core of:
    1. D3b Exact y_0-Free Double-Sided Modular Lock & 2n-Congruence Equivalence (S3-19)
    2. Thm S3-13.1 Exact k-Fold Symbolic-Energy Collapse for k < p (S3-13)

  Zero external dependencies (pure Lean 4 Init only), zero sorry, zero admit,
  zero native_decide, zero custom axioms, standard axioms only.
-/

namespace Arch4253DoubleLockCore

/-! ## Section 1: Finite Sums over `0 .. n-1` and `Fin n` -/

def sumFin (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | n + 1 => sumFin n f + f n

def sumFinVec {n : Nat} (f : Fin n → Int) : Int :=
  sumFin n (fun i => if h : i < n then f ⟨i, h⟩ else 0)

theorem sumFin_succ (n : Nat) (f : Nat → Int) :
    sumFin (n + 1) f = sumFin n f + f n := rfl

theorem sumFin_succ_shift (n : Nat) (f : Nat → Int) :
    sumFin (n + 1) f = f 0 + sumFin n (fun j => f (j + 1)) := by
  induction n with
  | zero =>
    simp [sumFin]
  | succ n ih =>
    rw [sumFin_succ (n + 1), ih, sumFin_succ]
    omega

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

theorem sumFin_const (n : Nat) (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    have hnat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul]

theorem sumFin_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero_of n (fun _ => 0) (fun _ _ => rfl)).symm
  | succ m ih =>
    simp only [sumFin, ih]
    rw [← sumFin_add]

theorem sumFin_rev (n : Nat) (f : Nat → Int) :
    sumFin n (fun j => f (n - 1 - j)) = sumFin n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin_succ_shift, sumFin_succ]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hcongr :
        sumFin n (fun j => f (n + 1 - 1 - (j + 1))) =
        sumFin n (fun j => f (n - 1 - j)) := by
      apply sumFin_congr
      intro j hj
      have : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
      rw [this]
    rw [hcongr, ih]
    omega

theorem sumFin_split (m n : Nat) (f : Nat → Int) :
    sumFin (m + n) f = sumFin m f + sumFin n (fun j => f (m + j)) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [Nat.add_succ, sumFin_succ, sumFin_succ, ih]
    omega

theorem sumFinVec_bounds {k : Nat} (f : Fin k → Int) (h : ∀ i : Fin k, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ sumFinVec f ∧ sumFinVec f ≤ (k : Int) := by
  unfold sumFinVec
  refine ⟨?_, ?_⟩
  · apply sumFin_nonneg
    intro i hi
    simp [hi, (h ⟨i, hi⟩).1]
  · have h1 : sumFin k (fun _ => (1 : Int)) = (k : Int) := by
      rw [sumFin_const, Int.mul_one]
    rw [← h1]
    apply sumFin_le_sumFin
    intro i hi
    simp [hi, (h ⟨i, hi⟩).2]

/-! ## Section 2: Elementary Power, Coprimality, and Divisibility Helpers -/

theorem pow_add_int (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem pow_two_mul_int (a : Int) (n : Nat) : a ^ (2 * n) = a ^ n * a ^ n := by
  have h : 2 * n = n + n := by omega
  rw [h, pow_add_int]

theorem nat_pow_pos {a : Nat} (ha : 0 < a) (k : Nat) : (0 : Int) < (a : Int) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ]
    have ha' : (0 : Int) < (a : Int) := by omega
    exact Int.mul_pos ih ha'

theorem le_of_mul_le_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hsub : 0 < c * (a - b) := Int.mul_pos hc (by omega)
    rw [Int.mul_sub] at hsub
    omega

theorem eq_of_mul_eq_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a = c * b) : a = b := by
  have h1 : a ≤ b := le_of_mul_le_mul_left_pos hc (Int.le_of_eq h)
  have h2 : b ≤ a := le_of_mul_le_mul_left_pos hc (Int.le_of_eq h.symm)
  omega

theorem dvd_of_mul_dvd_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a ∣ c * b) : a ∣ b := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [Int.mul_assoc] at hk
  exact eq_of_mul_eq_mul_left_pos hc hk

theorem mul_dvd_mul_left_iff_pos {c a b : Int} (hc : 0 < c) : c * a ∣ c * b ↔ a ∣ b := by
  constructor
  · exact dvd_of_mul_dvd_mul_left_pos hc
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk, Int.mul_assoc]⟩

theorem eq_zero_of_dvd_of_lt {m z : Int} (hm : 0 < m) (hlo : -m < z) (hhi : z < m)
    (hdvd : m ∣ z) : z = 0 := by
  rcases hdvd with ⟨k, hk⟩
  have hk0 : k = 0 := by
    by_cases hpos : 0 < k
    · have hge : m * 1 ≤ m * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · by_cases hneg : k < 0
      · have hle : m * k ≤ m * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · omega
  rw [hk, hk0, Int.mul_zero]

theorem eq_of_dvd_sub_of_bounds {m u v : Int} (hu0 : 0 ≤ u) (hum : u < m)
    (hv0 : 0 ≤ v) (hvm : v < m) (hdvd : m ∣ u - v) : u = v := by
  have hm : 0 < m := by omega
  have hzero := eq_zero_of_dvd_of_lt hm (by omega) (by omega) hdvd
  omega

/-- Bézout's identity for `Nat.gcd` proved directly by strong induction on `b`. -/
theorem bezout_nat :
    ∀ b a : Nat, ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    cases b with
    | zero =>
      refine ⟨1, 0, ?_⟩
      simp [Nat.gcd_zero_right]
    | succ b' =>
      have hlt : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
      rcases ih (a % (b' + 1)) hlt (b' + 1) with ⟨x', y', hxy⟩
      have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hmod : ((a % (b' + 1) : Nat) : Int) =
          (a : Int) - ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) := by
        have hnat := Nat.div_add_mod a (b' + 1)
        omega
      refine ⟨y', x' - ((a / (b' + 1) : Nat) : Int) * y', ?_⟩
      rw [hgcd, ← hxy, hmod, Int.mul_sub, Int.sub_mul]
      have hassoc : ((b' + 1 : Nat) : Int) * (((a / (b' + 1) : Nat) : Int) * y') =
          ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) * y' := by
        rw [Int.mul_assoc]
      rw [hassoc]
      omega

/-- Euclid's Lemma: if `Nat.gcd a b = 1` and `a ∣ b * z`, then `a ∣ z`. -/
theorem coprime_dvd_of_dvd_mul {a b : Nat} (hcop : Nat.gcd a b = 1) {z : Int}
    (h : (a : Int) ∣ (b : Int) * z) : (a : Int) ∣ z := by
  rcases bezout_nat b a with ⟨x, y, hxy⟩
  rw [hcop] at hxy
  rcases h with ⟨k, hk⟩
  refine ⟨x * z + k * y, ?_⟩
  have h1 : ((a : Int) * x + (b : Int) * y) * z = z := by
    rw [hxy]
    exact Int.one_mul z
  rw [Int.add_mul] at h1
  have h2 : (b : Int) * y * z = (a : Int) * (k * y) := by
    calc (b : Int) * y * z = (b : Int) * z * y := Int.mul_right_comm (b : Int) y z
      _ = ((a : Int) * k) * y := by rw [hk]
      _ = (a : Int) * (k * y) := by rw [Int.mul_assoc]
  rw [Int.mul_assoc, h2, ← Int.mul_add] at h1
  exact h1.symm

/-- Coprime power cancellation on the right: `gcd(a, b) = 1 → a ∣ b^k * z → a ∣ z`. -/
theorem coprime_dvd_of_dvd_pow_mul {a b : Nat} (hcop : Nat.gcd a b = 1) (k : Nat) :
    ∀ z : Int, (a : Int) ∣ (b : Int) ^ k * z → (a : Int) ∣ z := by
  induction k with
  | zero =>
    intro z h
    simpa using h
  | succ k ih =>
    intro z h
    rw [Int.pow_succ] at h
    have h' : (a : Int) ∣ (b : Int) * ((b : Int) ^ k * z) := by
      have heq : (b : Int) * ((b : Int) ^ k * z) = (b : Int) ^ k * (b : Int) * z := by
        simp only [Int.mul_left_comm, Int.mul_comm]
      rw [heq]
      exact h
    exact ih z (coprime_dvd_of_dvd_mul hcop h')

/-- Coprime power cancellation on both sides: `gcd(a, b) = 1 → a^m ∣ b^k * z → a^m ∣ z`. -/
theorem coprime_pow_dvd_of_dvd_pow_mul {a b : Nat} (ha : 0 < a) (hcop : Nat.gcd a b = 1)
    (m k : Nat) :
    ∀ z : Int, (a : Int) ^ m ∣ (b : Int) ^ k * z → (a : Int) ^ m ∣ z := by
  induction m with
  | zero =>
    intro z _
    exact Int.one_dvd z
  | succ m ih =>
    intro z h
    rw [Int.pow_succ] at h ⊢
    have ha1 : (a : Int) ∣ (b : Int) ^ k * z :=
      Int.dvd_trans (Int.dvd_mul_left ((a : Int) ^ m) (a : Int)) h
    have haz : (a : Int) ∣ z := coprime_dvd_of_dvd_pow_mul hcop k z ha1
    rcases haz with ⟨z', hz'⟩
    subst hz'
    have hmul : (a : Int) * (a : Int) ^ m ∣ (a : Int) * ((b : Int) ^ k * z') := by
      have hL : (a : Int) * (a : Int) ^ m = (a : Int) ^ m * (a : Int) := Int.mul_comm _ _
      have hR : (a : Int) * ((b : Int) ^ k * z') = (b : Int) ^ k * ((a : Int) * z') := by
        simp only [Int.mul_left_comm]
      rw [hL, hR]
      exact h
    have hpos : (0 : Int) < (a : Int) := by omega
    have hm : (a : Int) ^ m ∣ (b : Int) ^ k * z' := dvd_of_mul_dvd_mul_left_pos hpos hmul
    rcases ih z' hm with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [hw]
    simp only [Int.mul_left_comm, Int.mul_comm]

/-! ## Section 3: Part 1 — `D3b` Exact `y_0`-Free Double-Sided Modular Lock & Equivalence -/

/-- Exact `(p, q)`-orbit: `q * y(k+1) = p * y(k) + eps(k)` for all `k`. -/
def IsPQOrbit (p q : Nat) (y eps : Nat → Int) : Prop :=
  ∀ k : Nat, (q : Int) * y (k + 1) = (p : Int) * y k + eps k

/-- Block sum `A_n(eps_{[t, t+n)}) = ∑_{j<n} p^{n-1-j} * q^j * eps(t+j)`. -/
def blockSum (p q : Nat) (eps : Nat → Int) (t n : Nat) : Int :=
  sumFin n (fun j => (p : Int) ^ (n - 1 - j) * (q : Int) ^ j * eps (t + j))

theorem blockSum_zero (p q : Nat) (eps : Nat → Int) (t : Nat) :
    blockSum p q eps t 0 = 0 := rfl

theorem blockSum_succ (p q : Nat) (eps : Nat → Int) (t n : Nat) :
    blockSum p q eps t (n + 1) =
      (p : Int) * blockSum p q eps t n + (q : Int) ^ n * eps (t + n) := by
  unfold blockSum
  rw [sumFin_succ]
  have hlast : (p : Int) ^ (n + 1 - 1 - n) * (q : Int) ^ n * eps (t + n) =
      (q : Int) ^ n * eps (t + n) := by
    have : n + 1 - 1 - n = 0 := by omega
    rw [this, Int.pow_zero, Int.one_mul]
  rw [hlast, ← sumFin_mul_left]
  have hcongr :
      sumFin n (fun j => (p : Int) ^ (n + 1 - 1 - j) * (q : Int) ^ j * eps (t + j)) =
      sumFin n (fun j => (p : Int) * ((p : Int) ^ (n - 1 - j) * (q : Int) ^ j * eps (t + j))) := by
    apply sumFin_congr
    intro j hj
    have hexp : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
    rw [hexp, Int.pow_succ]
    simp only [Int.mul_left_comm, Int.mul_comm]
  rw [hcongr]

/-- Exact block-splitting identity:
    `A_{m+n}(eps_{[t, t+m+n)}) = p^n * A_m(eps_{[t, t+m)}) + q^m * A_n(eps_{[t+m, t+m+n)})`. -/
theorem blockSum_add (p q : Nat) (eps : Nat → Int) (t m n : Nat) :
    blockSum p q eps t (m + n) =
      (p : Int) ^ n * blockSum p q eps t m + (q : Int) ^ m * blockSum p q eps (t + m) n := by
  unfold blockSum
  rw [sumFin_split, ← sumFin_mul_left, ← sumFin_mul_left]
  have hleft :
      sumFin m (fun j => (p : Int) ^ (m + n - 1 - j) * (q : Int) ^ j * eps (t + j)) =
      sumFin m (fun j => (p : Int) ^ n * ((p : Int) ^ (m - 1 - j) * (q : Int) ^ j * eps (t + j))) := by
    apply sumFin_congr
    intro j hj
    have hexp : m + n - 1 - j = n + (m - 1 - j) := by omega
    rw [hexp, pow_add_int]
    simp only [Int.mul_assoc]
  have hright :
      sumFin n (fun j => (p : Int) ^ (m + n - 1 - (m + j)) * (q : Int) ^ (m + j) * eps (t + (m + j))) =
      sumFin n (fun j => (q : Int) ^ m * ((p : Int) ^ (n - 1 - j) * (q : Int) ^ j * eps (t + m + j))) := by
    apply sumFin_congr
    intro j hj
    have hexp1 : m + n - 1 - (m + j) = n - 1 - j := by omega
    have hexp2 : t + (m + j) = t + m + j := by omega
    rw [hexp1, hexp2, pow_add_int]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hleft, hright]

/-- Specialized `2n` block-splitting identity:
    `A_{2n}(eps_{[0, 2n)}) = p^n * A_n(eps_{[0, n)}) + q^n * A_n(eps_{[n, 2n)})`. -/
theorem blockSum_double (p q : Nat) (eps : Nat → Int) (n : Nat) :
    blockSum p q eps 0 (2 * n) =
      (p : Int) ^ n * blockSum p q eps 0 n + (q : Int) ^ n * blockSum p q eps n n := by
  have h2 : 2 * n = n + n := by omega
  rw [h2, blockSum_add]
  simp only [Nat.zero_add]

/-- **Theorem 1a (`orbit_shifted_identity`)**:
    Exact multi-step orbit identity from any base index `t`:
    `q^n * y(t + n) = p^n * y(t) + A_n(eps_{[t, t+n)})`. -/
theorem orbit_shifted_identity (p q : Nat) (y eps : Nat → Int)
    (horb : IsPQOrbit p q y eps) (t n : Nat) :
    (q : Int) ^ n * y (t + n) = (p : Int) ^ n * y t + blockSum p q eps t n := by
  induction n with
  | zero =>
    simp [blockSum, sumFin]
  | succ n ih =>
    have hstep : (q : Int) * y (t + n + 1) = (p : Int) * y (t + n) + eps (t + n) := horb (t + n)
    have hmul : (q : Int) ^ (n + 1) * y (t + (n + 1)) =
        (p : Int) * ((q : Int) ^ n * y (t + n)) + (q : Int) ^ n * eps (t + n) := by
      have hadd : t + (n + 1) = t + n + 1 := by omega
      rw [hadd, Int.pow_succ]
      calc (q : Int) ^ n * (q : Int) * y (t + n + 1)
          = (q : Int) ^ n * ((q : Int) * y (t + n + 1)) := by rw [Int.mul_assoc]
        _ = (q : Int) ^ n * ((p : Int) * y (t + n) + eps (t + n)) := by rw [hstep]
        _ = (q : Int) ^ n * ((p : Int) * y (t + n)) + (q : Int) ^ n * eps (t + n) := by
              rw [Int.mul_add]
        _ = (p : Int) * ((q : Int) ^ n * y (t + n)) + (q : Int) ^ n * eps (t + n) := by
              simp only [Int.mul_left_comm]
    rw [hmul, ih, blockSum_succ, Int.mul_add, Int.pow_succ]
    have hp : (p : Int) * ((p : Int) ^ n * y t) = (p : Int) ^ n * (p : Int) * y t := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [hp]
    omega

/-- **Theorem 1b (`orbit_master_identity`)**:
    Exact master identity from `0` to `n`:
    `q^n * y(n) = p^n * y(0) + A_n(eps_{[0, n)})`. -/
theorem orbit_master_identity (p q : Nat) (y eps : Nat → Int)
    (horb : IsPQOrbit p q y eps) (n : Nat) :
    (q : Int) ^ n * y n = (p : Int) ^ n * y 0 + blockSum p q eps 0 n := by
  have h := orbit_shifted_identity p q y eps horb 0 n
  simpa only [Nat.zero_add] using h

/-- **Theorem 1c (`orbit_future_identity`)**:
    Exact shifted identity from `n` to `2n`:
    `q^n * y(2n) = p^n * y(n) + A_n(eps_{[n, 2n)})`. -/
theorem orbit_future_identity (p q : Nat) (y eps : Nat → Int)
    (horb : IsPQOrbit p q y eps) (n : Nat) :
    (q : Int) ^ n * y (2 * n) = (p : Int) ^ n * y n + blockSum p q eps n n := by
  have h := orbit_shifted_identity p q y eps horb n n
  have h2 : n + n = 2 * n := by omega
  rw [h2] at h
  exact h

/-- **Theorem 2a (`left_lock_unique`)**:
    When `0 ≤ y n < p^n`, `y n` is the unique `u ∈ [0, p^n)` satisfying
    `q^n * u ≡ A_n(eps_{[0, n)}) (mod p^n)`. -/
theorem left_lock_unique (p q : Nat) (hp : 2 ≤ p) (hcop : Nat.gcd p q = 1)
    (y eps : Nat → Int) (horb : IsPQOrbit p q y eps) (n : Nat)
    (hy0 : 0 ≤ y n) (hyp : y n < (p : Int) ^ n) :
    ((p : Int) ^ n ∣ (q : Int) ^ n * y n - blockSum p q eps 0 n) ∧
    ∀ u : Int, 0 ≤ u → u < (p : Int) ^ n →
      ((p : Int) ^ n ∣ (q : Int) ^ n * u - blockSum p q eps 0 n) →
      u = y n := by
  have hmaster := orbit_master_identity p q y eps horb n
  have hself : (p : Int) ^ n ∣ (q : Int) ^ n * y n - blockSum p q eps 0 n :=
    ⟨y 0, by omega⟩
  refine ⟨hself, ?_⟩
  intro u hu0 hup hu
  have hsub : (p : Int) ^ n ∣ (q : Int) ^ n * (u - y n) := by
    rcases hu with ⟨k1, hk1⟩
    rcases hself with ⟨k2, hk2⟩
    refine ⟨k1 - k2, ?_⟩
    rw [Int.mul_sub, Int.mul_sub]
    omega
  have hdvd : (p : Int) ^ n ∣ u - y n :=
    coprime_pow_dvd_of_dvd_pow_mul (by omega) hcop n n (u - y n) hsub
  exact eq_of_dvd_sub_of_bounds hu0 hup hy0 hyp hdvd

/-- **Theorem 2b (`right_lock_unique`)**:
    When `0 ≤ y n < q^n`, `y n` is the unique `v ∈ [0, q^n)` satisfying
    `p^n * v + A_n(eps_{[n, 2n)}) ≡ 0 (mod q^n)`. -/
theorem right_lock_unique (p q : Nat) (hq : 2 ≤ q) (hcop : Nat.gcd p q = 1)
    (y eps : Nat → Int) (horb : IsPQOrbit p q y eps) (n : Nat)
    (hy0 : 0 ≤ y n) (hyq : y n < (q : Int) ^ n) :
    ((q : Int) ^ n ∣ (p : Int) ^ n * y n + blockSum p q eps n n) ∧
    ∀ v : Int, 0 ≤ v → v < (q : Int) ^ n →
      ((q : Int) ^ n ∣ (p : Int) ^ n * v + blockSum p q eps n n) →
      v = y n := by
  have hfut := orbit_future_identity p q y eps horb n
  have hself : (q : Int) ^ n ∣ (p : Int) ^ n * y n + blockSum p q eps n n :=
    ⟨y (2 * n), by omega⟩
  refine ⟨hself, ?_⟩
  intro v hv0 hvq hv
  have hsub : (q : Int) ^ n ∣ (p : Int) ^ n * (v - y n) := by
    rcases hv with ⟨k1, hk1⟩
    rcases hself with ⟨k2, hk2⟩
    refine ⟨k1 - k2, ?_⟩
    rw [Int.mul_sub, Int.mul_sub]
    omega
  have hcop' : Nat.gcd q p = 1 := by rw [Nat.gcd_comm]; exact hcop
  have hdvd : (q : Int) ^ n ∣ v - y n :=
    coprime_pow_dvd_of_dvd_pow_mul (by omega) hcop' n n (v - y n) hsub
  exact eq_of_dvd_sub_of_bounds hv0 hvq hy0 hyq hdvd

/-- **Theorem 2c (`double_sided_modular_lock`)**:
    `D3b` Exact `y_0`-Free Double-Sided Modular Lock:
    Whenever `0 ≤ y n < min(p^n, q^n)`, `y n` is simultaneously the unique `u ∈ [0, p^n)`
    solving the Left Lock `q^n * u ≡ A_n(eps_{[0, n)}) (mod p^n)` AND the unique
    `v ∈ [0, q^n)` solving the Right Lock `p^n * v + A_n(eps_{[n, 2n)}) ≡ 0 (mod q^n)`.
    Hence any such `u` and `v` satisfy `u = y n = v`. -/
theorem double_sided_modular_lock (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.gcd p q = 1) (y eps : Nat → Int) (horb : IsPQOrbit p q y eps) (n : Nat)
    (hy0 : 0 ≤ y n) (hyp : y n < (p : Int) ^ n) (hyq : y n < (q : Int) ^ n) :
    ((p : Int) ^ n ∣ (q : Int) ^ n * y n - blockSum p q eps 0 n) ∧
    ((q : Int) ^ n ∣ (p : Int) ^ n * y n + blockSum p q eps n n) ∧
    ∀ u v : Int,
      0 ≤ u → u < (p : Int) ^ n →
      ((p : Int) ^ n ∣ (q : Int) ^ n * u - blockSum p q eps 0 n) →
      0 ≤ v → v < (q : Int) ^ n →
      ((q : Int) ^ n ∣ (p : Int) ^ n * v + blockSum p q eps n n) →
      u = y n ∧ v = y n ∧ u = v := by
  have hL := left_lock_unique p q hp hcop y eps horb n hy0 hyp
  have hR := right_lock_unique p q hq hcop y eps horb n hy0 hyq
  refine ⟨hL.1, hR.1, ?_⟩
  intro u v hu0 hup hu hv0 hvq hv
  have huy : u = y n := hL.2 u hu0 hup hu
  have hvy : v = y n := hR.2 v hv0 hvq hv
  exact ⟨huy, hvy, by rw [huy, hvy]⟩

/-- Exact algebraic bridge identity for the Double-Lock Equivalence:
    If `q^n * y_n = p^n * y_0 + A_n(eps_{[0, n)})`, then
    `q^n * (p^n * y_n + A_n(eps_{[n, 2n)})) = p^(2n) * y_0 + A_{2n}(eps_{[0, 2n)})`. -/
theorem double_lock_bridge_identity (p q : Nat) (eps : Nat → Int) (n : Nat)
    (y0 yn : Int) (hleft : (q : Int) ^ n * yn = (p : Int) ^ n * y0 + blockSum p q eps 0 n) :
    (q : Int) ^ n * ((p : Int) ^ n * yn + blockSum p q eps n n) =
      (p : Int) ^ (2 * n) * y0 + blockSum p q eps 0 (2 * n) := by
  rw [blockSum_double, pow_two_mul_int, Int.mul_add]
  have h1 : (q : Int) ^ n * ((p : Int) ^ n * yn) = (p : Int) ^ n * ((q : Int) ^ n * yn) := by
    simp only [Int.mul_left_comm]
  rw [h1, hleft, Int.mul_add]
  simp only [Int.mul_assoc]
  omega

/-- **Theorem 3a (`double_lock_iff_2n_congruence`)**:
    Exact Equivalence (given `q^n * y_n = p^n * y_0 + A_n(eps_{[0, n)})`):
    `p^n * y_n + A_n(eps_{[n, 2n)}) ≡ 0 (mod q^n)` iff
    `p^(2n) * y_0 + A_{2n}(eps_{[0, 2n)}) ≡ 0 (mod q^(2n))`. -/
theorem double_lock_iff_2n_congruence (p q : Nat) (hq : 2 ≤ q) (eps : Nat → Int) (n : Nat)
    (y0 yn : Int) (hleft : (q : Int) ^ n * yn = (p : Int) ^ n * y0 + blockSum p q eps 0 n) :
    ((q : Int) ^ n ∣ (p : Int) ^ n * yn + blockSum p q eps n n) ↔
    ((q : Int) ^ (2 * n) ∣ (p : Int) ^ (2 * n) * y0 + blockSum p q eps 0 (2 * n)) := by
  rw [← double_lock_bridge_identity p q eps n y0 yn hleft, pow_two_mul_int]
  exact (mul_dvd_mul_left_iff_pos (nat_pow_pos (by omega) n)).symm

/-- **Theorem 3b (`double_lock_exists_iff_2n_congruence`)**:
    Full Existential Equivalence (purely in terms of `y_0`):
    There exists an integer `y_n` satisfying BOTH `q^n * y_n = p^n * y_0 + A_n(eps_{[0, n)})`
    AND `p^n * y_n + A_n(eps_{[n, 2n)}) ≡ 0 (mod q^n)` iff
    `p^(2n) * y_0 + A_{2n}(eps_{[0, 2n)}) ≡ 0 (mod q^(2n))`. -/
theorem double_lock_exists_iff_2n_congruence (p q : Nat) (hq : 2 ≤ q)
    (hcop : Nat.gcd p q = 1) (eps : Nat → Int) (n : Nat) (y0 : Int) :
    (∃ yn : Int,
        (q : Int) ^ n * yn = (p : Int) ^ n * y0 + blockSum p q eps 0 n ∧
        ((q : Int) ^ n ∣ (p : Int) ^ n * yn + blockSum p q eps n n)) ↔
    ((q : Int) ^ (2 * n) ∣ (p : Int) ^ (2 * n) * y0 + blockSum p q eps 0 (2 * n)) := by
  constructor
  · rintro ⟨yn, hleft, hright⟩
    exact (double_lock_iff_2n_congruence p q hq eps n y0 yn hleft).mp hright
  · intro h2n
    have hqn : (q : Int) ^ n ∣ (p : Int) ^ (2 * n) * y0 + blockSum p q eps 0 (2 * n) := by
      rw [pow_two_mul_int] at h2n
      exact Int.dvd_trans (Int.dvd_mul_right ((q : Int) ^ n) ((q : Int) ^ n)) h2n
    rw [blockSum_double, pow_two_mul_int] at hqn
    have hrewrite :
        (p : Int) ^ n * (p : Int) ^ n * y0 +
          ((p : Int) ^ n * blockSum p q eps 0 n + (q : Int) ^ n * blockSum p q eps n n) =
        (p : Int) ^ n * ((p : Int) ^ n * y0 + blockSum p q eps 0 n) +
          (q : Int) ^ n * blockSum p q eps n n := by
      rw [Int.mul_add, Int.mul_assoc]
      omega
    rw [hrewrite] at hqn
    have hp_mul : (q : Int) ^ n ∣ (p : Int) ^ n * ((p : Int) ^ n * y0 + blockSum p q eps 0 n) := by
      rcases hqn with ⟨k, hk⟩
      refine ⟨k - blockSum p q eps n n, ?_⟩
      rw [Int.mul_sub]
      omega
    have hcop' : Nat.gcd q p = 1 := by rw [Nat.gcd_comm]; exact hcop
    have hdiv : (q : Int) ^ n ∣ (p : Int) ^ n * y0 + blockSum p q eps 0 n :=
      coprime_pow_dvd_of_dvd_pow_mul (by omega) hcop' n n _ hp_mul
    rcases hdiv with ⟨yn, hyn⟩
    refine ⟨yn, hyn.symm, ?_⟩
    exact (double_lock_iff_2n_congruence p q hq eps n y0 yn hyn.symm).mpr h2n

/-! ## Section 4: Part 2 — `Thm S3-13.1` Exact `k`-Fold Symbolic-Energy Collapse for `k < p` -/

/-- Base-`p` evaluation `∑_{j=0}^{N-1} a_j * p^j` for `a : Fin N → Int`. -/
def basePVal (p : Nat) {N : Nat} (a : Fin N → Int) : Int :=
  sumFinVec (fun j : Fin N => a j * (p : Int) ^ j.val)

/-- Weighted modular word `u_N(eps) = ∑_{j=0}^{N-1} eps_j * p^j * q^{N-1-j}`. -/
def uWord (p q : Nat) {N : Nat} (eps : Fin N → Int) : Int :=
  sumFinVec (fun j : Fin N => eps j * (p : Int) ^ j.val * (q : Int) ^ (N - 1 - j.val))

/-- Core zero-carry lemma in base `p`:
    If `|c_j| < p` for all `j < N`, then `p^N ∣ ∑_{j<N} c_j * p^j` iff `c_j = 0` for all `j < N`. -/
theorem base_p_zero_of_dvd_pow (p : Nat) (hp : 2 ≤ p) :
    ∀ (N : Nat) (c : Nat → Int),
      (∀ j, j < N → -(p : Int) < c j ∧ c j < (p : Int)) →
      ((p : Int) ^ N ∣ sumFin N (fun j => c j * (p : Int) ^ j)) →
      ∀ j, j < N → c j = 0 := by
  intro N
  induction N with
  | zero =>
    intro c _ _ j hj
    omega
  | succ N ih =>
    intro c hbound hdvd
    rw [sumFin_succ_shift] at hdvd
    have h0term : c 0 * (p : Int) ^ 0 = c 0 := by simp
    rw [h0term] at hdvd
    have hshift :
        sumFin N (fun j => c (j + 1) * (p : Int) ^ (j + 1)) =
        (p : Int) * sumFin N (fun j => c (j + 1) * (p : Int) ^ j) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro j _
      rw [Int.pow_succ]
      simp only [Int.mul_assoc, Int.mul_comm]
    rw [hshift] at hdvd
    have hp_dvd_pow : (p : Int) ∣ (p : Int) ^ (N + 1) := by
      rw [Int.pow_succ]
      exact Int.dvd_mul_left ((p : Int) ^ N) (p : Int)
    have hp_dvd_sum : (p : Int) ∣ c 0 + (p : Int) * sumFin N (fun j => c (j + 1) * (p : Int) ^ j) :=
      Int.dvd_trans hp_dvd_pow hdvd
    have hp_dvd_c0 : (p : Int) ∣ c 0 := by
      rcases hp_dvd_sum with ⟨k, hk⟩
      refine ⟨k - sumFin N (fun j => c (j + 1) * (p : Int) ^ j), ?_⟩
      rw [Int.mul_sub]
      omega
    have hc0_bounds := hbound 0 (Nat.succ_pos N)
    have hc0 : c 0 = 0 := eq_zero_of_dvd_of_lt (by omega) hc0_bounds.1 hc0_bounds.2 hp_dvd_c0
    rw [hc0, Int.zero_add, Int.pow_succ, Int.mul_comm ((p : Int) ^ N) (p : Int)] at hdvd
    have hdvd_tail : (p : Int) ^ N ∣ sumFin N (fun j => c (j + 1) * (p : Int) ^ j) :=
      dvd_of_mul_dvd_mul_left_pos (by omega) hdvd
    have htail := ih (fun j => c (j + 1))
      (fun j hj => hbound (j + 1) (Nat.succ_lt_succ hj)) hdvd_tail
    intro j hj
    cases j with
    | zero => exact hc0
    | succ j' => exact htail j' (Nat.lt_of_succ_lt_succ hj)

/-- **Theorem 4 (`base_p_digits_unique_mod_pow`)**:
    For any `p ≥ 2`, `N ≥ 1` (in fact any `N : Nat`), and `a, b : Fin N → Int` with
    `0 ≤ a_j, b_j ≤ p - 1` for all `j`:
    `∑_{j=0}^{N-1} a_j * p^j ≡ ∑_{j=0}^{N-1} b_j * p^j (mod p^N)` iff `∀ j, a_j = b_j`. -/
theorem base_p_digits_unique_mod_pow (p N : Nat) (hp : 2 ≤ p)
    (a b : Fin N → Int)
    (ha : ∀ j : Fin N, 0 ≤ a j ∧ a j ≤ (p : Int) - 1)
    (hb : ∀ j : Fin N, 0 ≤ b j ∧ b j ≤ (p : Int) - 1) :
    ((p : Int) ^ N ∣ basePVal p a - basePVal p b) ↔ (∀ j : Fin N, a j = b j) := by
  constructor
  · intro hdvd
    unfold basePVal sumFinVec at hdvd
    rw [← sumFin_sub] at hdvd
    let c : Nat → Int := fun j => if h : j < N then a ⟨j, h⟩ - b ⟨j, h⟩ else 0
    have hcongr :
        sumFin N (fun j =>
          (if h : j < N then a ⟨j, h⟩ * (p : Int) ^ j else 0) -
          (if h : j < N then b ⟨j, h⟩ * (p : Int) ^ j else 0)) =
        sumFin N (fun j => c j * (p : Int) ^ j) := by
      apply sumFin_congr
      intro j hj
      simp only [c, hj, ↓reduceDIte, Int.sub_mul]
    rw [hcongr] at hdvd
    have hbound : ∀ j, j < N → -(p : Int) < c j ∧ c j < (p : Int) := by
      intro j hj
      simp only [c, hj, ↓reduceDIte]
      have haj := ha ⟨j, hj⟩
      have hbj := hb ⟨j, hj⟩
      omega
    have hzero := base_p_zero_of_dvd_pow p hp N c hbound hdvd
    intro j
    rcases j with ⟨j, hj⟩
    have hj0 := hzero j hj
    simp only [c, hj, ↓reduceDIte] at hj0
    omega
  · intro heq
    unfold basePVal sumFinVec
    have hsame :
        sumFin N (fun i => if h : i < N then a ⟨i, h⟩ * (p : Int) ^ i else 0) =
        sumFin N (fun i => if h : i < N then b ⟨i, h⟩ * (p : Int) ^ i else 0) := by
      apply sumFin_congr
      intro i hi
      simp only [hi, ↓reduceDIte, heq ⟨i, hi⟩]
    rw [hsame, Int.sub_self]
    exact Int.dvd_zero _

/-- Core `q`-weighted zero-carry lemma:
    If `gcd(p, q) = 1` and `|c_j| < p` for all `j < N`, then
    `p^N ∣ ∑_{j<N} c_j * p^j * q^{N-1-j}` iff `c_j = 0` for all `j < N`. -/
theorem weighted_zero_of_dvd_pow (p q : Nat) (hp : 2 ≤ p) (hcop : Nat.gcd p q = 1) :
    ∀ (N : Nat) (c : Nat → Int),
      (∀ j, j < N → -(p : Int) < c j ∧ c j < (p : Int)) →
      ((p : Int) ^ N ∣ sumFin N (fun j => c j * (p : Int) ^ j * (q : Int) ^ (N - 1 - j))) →
      ∀ j, j < N → c j = 0 := by
  intro N
  induction N with
  | zero =>
    intro c _ _ j hj
    omega
  | succ N ih =>
    intro c hbound hdvd
    rw [sumFin_succ_shift] at hdvd
    have h0term : c 0 * (p : Int) ^ 0 * (q : Int) ^ (N + 1 - 1 - 0) =
        (q : Int) ^ N * c 0 := by
      have : N + 1 - 1 - 0 = N := by omega
      rw [this, Int.pow_zero, Int.mul_one, Int.mul_comm]
    rw [h0term] at hdvd
    have hshift :
        sumFin N (fun j => c (j + 1) * (p : Int) ^ (j + 1) * (q : Int) ^ (N + 1 - 1 - (j + 1))) =
        (p : Int) * sumFin N (fun j => c (j + 1) * (p : Int) ^ j * (q : Int) ^ (N - 1 - j)) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro j hj
      have hexp : N + 1 - 1 - (j + 1) = N - 1 - j := by omega
      rw [hexp, Int.pow_succ]
      simp only [Int.mul_assoc, Int.mul_comm]
    rw [hshift] at hdvd
    have hp_dvd_pow : (p : Int) ∣ (p : Int) ^ (N + 1) := by
      rw [Int.pow_succ]
      exact Int.dvd_mul_left ((p : Int) ^ N) (p : Int)
    have hp_dvd_sum :
        (p : Int) ∣ (q : Int) ^ N * c 0 +
          (p : Int) * sumFin N (fun j => c (j + 1) * (p : Int) ^ j * (q : Int) ^ (N - 1 - j)) :=
      Int.dvd_trans hp_dvd_pow hdvd
    have hp_dvd_qc0 : (p : Int) ∣ (q : Int) ^ N * c 0 := by
      rcases hp_dvd_sum with ⟨k, hk⟩
      refine ⟨k - sumFin N (fun j => c (j + 1) * (p : Int) ^ j * (q : Int) ^ (N - 1 - j)), ?_⟩
      rw [Int.mul_sub]
      omega
    have hp_dvd_c0 : (p : Int) ∣ c 0 := coprime_dvd_of_dvd_pow_mul hcop N (c 0) hp_dvd_qc0
    have hc0_bounds := hbound 0 (Nat.succ_pos N)
    have hc0 : c 0 = 0 := eq_zero_of_dvd_of_lt (by omega) hc0_bounds.1 hc0_bounds.2 hp_dvd_c0
    rw [hc0, Int.mul_zero, Int.zero_add, Int.pow_succ, Int.mul_comm ((p : Int) ^ N) (p : Int)] at hdvd
    have hdvd_tail :
        (p : Int) ^ N ∣ sumFin N (fun j => c (j + 1) * (p : Int) ^ j * (q : Int) ^ (N - 1 - j)) :=
      dvd_of_mul_dvd_mul_left_pos (by omega) hdvd
    have htail := ih (fun j => c (j + 1))
      (fun j hj => hbound (j + 1) (Nat.succ_lt_succ hj)) hdvd_tail
    intro j hj
    cases j with
    | zero => exact hc0
    | succ j' => exact htail j' (Nat.lt_of_succ_lt_succ hj)

/-- Reversing the index order identifies `uWord` with `blockSum`:
    `u_N(j ↦ eps(N - 1 - j)) = A_N(eps_{[0, N)})`. -/
theorem uWord_rev_eq_blockSum (p q N : Nat) (eps : Nat → Int) :
    uWord p q (fun j : Fin N => eps (N - 1 - j.val)) = blockSum p q eps 0 N := by
  unfold uWord sumFinVec blockSum
  rw [← sumFin_rev N (fun j => (p : Int) ^ (N - 1 - j) * (q : Int) ^ j * eps (0 + j))]
  apply sumFin_congr
  intro j hj
  simp only [hj, ↓reduceDIte, Nat.zero_add]
  have hexp : N - 1 - (N - 1 - j) = j := by omega
  rw [hexp]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- Linearity of `uWord` over a `k`-tuple sum:
    `∑_{i<k} u_N(eps^{(i)}) = ∑_{j<N} (∑_{i<k} eps^{(i)}_j) * p^j * q^{N-1-j}`. -/
theorem sum_uWord_eq_uWord_sum (p q N k : Nat) (eps : Fin k → Fin N → Int) :
    sumFinVec (fun i : Fin k => uWord p q (eps i)) =
      uWord p q (fun j : Fin N => sumFinVec (fun i : Fin k => eps i j)) := by
  unfold uWord sumFinVec
  have h1 :
      sumFin k (fun i => if hi : i < k then
        sumFin N (fun j => if hj : j < N then
          eps ⟨i, hi⟩ ⟨j, hj⟩ * (p : Int) ^ j * (q : Int) ^ (N - 1 - j) else 0) else 0) =
      sumFin k (fun i => sumFin N (fun j =>
        (if hi : i < k then if hj : j < N then eps ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) *
          ((p : Int) ^ j * (q : Int) ^ (N - 1 - j)))) := by
    apply sumFin_congr
    intro i hi
    simp only [hi, ↓reduceDIte]
    apply sumFin_congr
    intro j hj
    simp only [hj, ↓reduceDIte, Int.mul_assoc]
  rw [h1, sumFin_swap]
  apply sumFin_congr
  intro j hj
  simp only [hj, ↓reduceDIte, Int.mul_assoc]
  rw [← sumFin_mul_right]

/-- **Theorem 5 (`k_fold_symbolic_energy_collapse`, `Thm S3-13.1`)**:
    For any coprime `p, q` (`p ≥ 2`, `gcd(p, q) = 1`), any `N`, any `k < p`, and any
    `k`-tuples of binary words `eps, delta : Fin k → Fin N → {0, 1}`:
    `∑_{i=0}^{k-1} u_N(eps^{(i)}) ≡ ∑_{i=0}^{k-1} u_N(delta^{(i)}) (mod p^N)`
    holds **iff**
    `∀ j : Fin N, ∑_{i=0}^{k-1} eps^{(i)}_j = ∑_{i=0}^{k-1} delta^{(i)}_j`.
    Hence `k`-fold additive energy in `ℤ / p^N ℤ` equals `k`-fold symbolic additive energy
    in `ℤ^N` (100% carry-blind for all `k < p`). -/
theorem k_fold_symbolic_energy_collapse
    (p q N k : Nat) (hp : 2 ≤ p) (hcop : Nat.gcd p q = 1) (hk : k < p)
    (eps delta : Fin k → Fin N → Int)
    (heps : ∀ (i : Fin k) (j : Fin N), 0 ≤ eps i j ∧ eps i j ≤ 1)
    (hdelta : ∀ (i : Fin k) (j : Fin N), 0 ≤ delta i j ∧ delta i j ≤ 1) :
    ((p : Int) ^ N ∣
      (sumFinVec (fun i : Fin k => uWord p q (eps i)) -
       sumFinVec (fun i : Fin k => uWord p q (delta i)))) ↔
    (∀ j : Fin N,
      sumFinVec (fun i : Fin k => eps i j) =
      sumFinVec (fun i : Fin k => delta i j)) := by
  rw [sum_uWord_eq_uWord_sum, sum_uWord_eq_uWord_sum]
  let a : Fin N → Int := fun j => sumFinVec (fun i : Fin k => eps i j)
  let b : Fin N → Int := fun j => sumFinVec (fun i : Fin k => delta i j)
  change ((p : Int) ^ N ∣ uWord p q a - uWord p q b) ↔ (∀ j : Fin N, a j = b j)
  constructor
  · intro hdvd
    unfold uWord sumFinVec at hdvd
    rw [← sumFin_sub] at hdvd
    let c : Nat → Int := fun j => if h : j < N then a ⟨j, h⟩ - b ⟨j, h⟩ else 0
    have hcongr :
        sumFin N (fun j =>
          (if h : j < N then a ⟨j, h⟩ * (p : Int) ^ j * (q : Int) ^ (N - 1 - j) else 0) -
          (if h : j < N then b ⟨j, h⟩ * (p : Int) ^ j * (q : Int) ^ (N - 1 - j) else 0)) =
        sumFin N (fun j => c j * (p : Int) ^ j * (q : Int) ^ (N - 1 - j)) := by
      apply sumFin_congr
      intro j hj
      simp only [c, hj, ↓reduceDIte]
      rw [Int.sub_mul, Int.sub_mul]
    rw [hcongr] at hdvd
    have hbound : ∀ j, j < N → -(p : Int) < c j ∧ c j < (p : Int) := by
      intro j hj
      simp only [c, hj, ↓reduceDIte]
      have ha_b := sumFinVec_bounds (fun i : Fin k => eps i ⟨j, hj⟩) (fun i => heps i ⟨j, hj⟩)
      have hb_b := sumFinVec_bounds (fun i : Fin k => delta i ⟨j, hj⟩) (fun i => hdelta i ⟨j, hj⟩)
      dsimp only [a, b]
      omega
    have hzero := weighted_zero_of_dvd_pow p q hp hcop N c hbound hdvd
    intro j
    rcases j with ⟨j, hj⟩
    have hj0 := hzero j hj
    simp only [c, hj, ↓reduceDIte] at hj0
    omega
  · intro heq
    unfold uWord sumFinVec
    have hsame :
        sumFin N (fun j => if h : j < N then a ⟨j, h⟩ * (p : Int) ^ j * (q : Int) ^ (N - 1 - j) else 0) =
        sumFin N (fun j => if h : j < N then b ⟨j, h⟩ * (p : Int) ^ j * (q : Int) ^ (N - 1 - j) else 0) := by
      apply sumFin_congr
      intro j hj
      simp only [hj, ↓reduceDIte, heq ⟨j, hj⟩]
    rw [hsame, Int.sub_self]
    exact Int.dvd_zero _

end Arch4253DoubleLockCore

#print axioms Arch4253DoubleLockCore.blockSum_add
#print axioms Arch4253DoubleLockCore.blockSum_double
#print axioms Arch4253DoubleLockCore.orbit_shifted_identity
#print axioms Arch4253DoubleLockCore.orbit_master_identity
#print axioms Arch4253DoubleLockCore.orbit_future_identity
#print axioms Arch4253DoubleLockCore.left_lock_unique
#print axioms Arch4253DoubleLockCore.right_lock_unique
#print axioms Arch4253DoubleLockCore.double_sided_modular_lock
#print axioms Arch4253DoubleLockCore.double_lock_bridge_identity
#print axioms Arch4253DoubleLockCore.double_lock_iff_2n_congruence
#print axioms Arch4253DoubleLockCore.double_lock_exists_iff_2n_congruence
#print axioms Arch4253DoubleLockCore.base_p_digits_unique_mod_pow
#print axioms Arch4253DoubleLockCore.uWord_rev_eq_blockSum
#print axioms Arch4253DoubleLockCore.k_fold_symbolic_energy_collapse
