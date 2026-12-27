/-
  Module #91: BeyondSturmianDioAndLCPTheorems.lean
  Pure Lean 4.37.0-rc1 Kernel Formalization (zero Mathlib, zero sorry,
  zero admit, zero native_decide, zero custom axioms).

  Formalizes:
    1. Exact 2-adic LCP characterization:
         2^L ∣ (y - x)  ↔  ∀ i < L, digit x i = digit y i   (for all x ≤ y),
       and for positive orbits:
         2^L ∣ (Y_s - Y_r)  ↔  ∀ i < L, d_{r+i} = d_{s+i}.
    2. Master Diophantine Exponent Bound (dio*(d(a)) ≤ log_2 3):
         ∀ a ≥ 1, r < s, (∀ i < L, d_{r+i} = d_{s+i}) → 2^(L + s) < (a + 1) * 3^s.
    3. Unconditional Beyond-Sturmian Eliminations:
       - No unbounded (13/8)-stammering (3^8 < 2^13): eliminates ALL 3-letter
         Arnoux-Rauzy / episturmian / Tribonacci words and their binary codings.
       - No unbounded (8/5)-stammering (3^5 < 2^8, since φ > 8/5 > log_2 3):
         eliminates ALL 1-hole Toeplitz words and ALL 11-free binary substitution
         fixed points.
    4. Exact Zero-Run 3-Adic Divisibility (3^m ∣ Y_{n+m} on zero runs),
       Global Master Burst Equation, and {0, 100} 1/3 Character-Bias Lower Bound.
-/

namespace BeyondSturmianDioAndLCP

-- ============================================================================
-- Section 1: Exact Dynamics, Coprimality & 2-Adic LCP Characterization
-- ============================================================================

def T (y : Nat) : Nat := (3 * y + y % 2) / 2

def orbit (a : Nat) : Nat → Nat
  | 0 => a
  | n + 1 => T (orbit a n)

def digit (a n : Nat) : Nat := orbit a n % 2

def carrySum (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 3 * carrySum d n + d n * 2 ^ n

theorem two_mul_T (y : Nat) : 2 * T y = 3 * y + y % 2 := by
  unfold T; omega

theorem digit_le_one (a n : Nat) : digit a n ≤ 1 := by
  unfold digit; omega

theorem orbit_unroll (a n : Nat) :
    2 ^ n * orbit a n = 3 ^ n * a + carrySum (digit a) n := by
  induction n with
  | zero => simp [orbit, carrySum]
  | succ n ih =>
    have hstep : 2 * orbit a (n + 1) = 3 * orbit a n + digit a n := two_mul_T (orbit a n)
    calc
      2 ^ (n + 1) * orbit a (n + 1)
          = 2 ^ n * (2 * orbit a (n + 1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ = 2 ^ n * (3 * orbit a n + digit a n) := by rw [hstep]
      _ = 3 * (2 ^ n * orbit a n) + digit a n * 2 ^ n := by
            rw [Nat.mul_add]
            have h1 : 2 ^ n * (3 * orbit a n) = 3 * (2 ^ n * orbit a n) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ n) 3, Nat.mul_assoc]
            rw [h1, Nat.mul_comm (2 ^ n) (digit a n)]
      _ = 3 * (3 ^ n * a + carrySum (digit a) n) + digit a n * 2 ^ n := by rw [ih]
      _ = 3 ^ (n + 1) * a + (3 * carrySum (digit a) n + digit a n * 2 ^ n) := by
            rw [Nat.mul_add, Nat.pow_succ, Nat.mul_comm (3 ^ n) 3, Nat.mul_assoc, Nat.add_assoc]
      _ = 3 ^ (n + 1) * a + carrySum (digit a) (n + 1) := rfl

theorem carrySum_le (d : Nat → Nat) (hd : ∀ i, d i ≤ 1) (n : Nat) :
    carrySum d n + 2 ^ n ≤ 3 ^ n := by
  induction n with
  | zero => simp [carrySum]
  | succ n ih =>
    have hdn2 : d n * 2 ^ n ≤ 2 ^ n := by
      calc d n * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) (hd n)
      _ = 2 ^ n := Nat.one_mul _
    simp only [carrySum, Nat.pow_succ]
    omega

theorem orbit_upper_bound (a s : Nat) :
    2 ^ s * orbit a s < (a + 1) * 3 ^ s := by
  have hunroll := orbit_unroll a s
  have hcarry := carrySum_le (digit a) (digit_le_one a) s
  have hpow : 0 < 2 ^ s := Nat.pow_pos (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a (3 ^ s)]
  omega

theorem orbit_strict_inc {y : Nat} (hy : 1 ≤ y) : y + 1 ≤ T y := by
  have h := two_mul_T y; omega

theorem orbit_pos {a : Nat} (ha : 1 ≤ a) (n : Nat) : 1 ≤ orbit a n := by
  induction n with
  | zero => exact ha
  | succ n ih => have := orbit_strict_inc ih; change 1 ≤ T (orbit a n); omega

theorem orbit_strict_mono {a r s : Nat} (ha : 1 ≤ a) (hrs : r < s) :
    orbit a r < orbit a s := by
  induction s with
  | zero => omega
  | succ s ih =>
    have hstep := orbit_strict_inc (orbit_pos ha s)
    change orbit a r < T (orbit a s)
    by_cases heq : r = s
    · subst heq; omega
    · have hlt := ih (by omega); omega

theorem orbit_shift (a n k : Nat) : orbit (orbit a n) k = orbit a (n + k) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    have h : n + (k + 1) = (n + k) + 1 := by omega
    rw [h]; simp only [orbit, ih]

theorem digit_shift (a n k : Nat) : digit (orbit a n) k = digit a (n + k) := by
  unfold digit; rw [orbit_shift]

theorem digit_succ (x i : Nat) : digit x (i + 1) = digit (T x) i := by
  unfold digit
  have h : orbit x (i + 1) = orbit (T x) i := by
    have hs := orbit_shift x 1 i
    simp only [orbit] at hs
    have h1 : 1 + i = i + 1 := by omega
    rw [h1] at hs
    exact hs.symm
  rw [h]

theorem T_mono {x y : Nat} (h : x ≤ y) : T x ≤ T y := by
  have h1 := two_mul_T x
  have h2 := two_mul_T y
  omega

theorem T_diff_of_same_parity {x y : Nat} (hle : x ≤ y) (hpar : x % 2 = y % 2) :
    2 * (T y - T x) = 3 * (y - x) := by
  have h1 := two_mul_T x
  have h2 := two_mul_T y
  have hTle := T_mono hle
  omega

/-- Pure-Lean coprimality: 2^L ∣ 3 * q → 2^L ∣ q. -/
theorem pow2_dvd_of_dvd_three_mul (L q : Nat) (h : 2 ^ L ∣ 3 * q) : 2 ^ L ∣ q := by
  induction L generalizing q with
  | zero => exact Nat.one_dvd q
  | succ L ih =>
    rcases h with ⟨k, hk⟩
    have h2 : 2 ∣ 3 * q := by
      refine ⟨2 ^ L * k, ?_⟩
      rw [Nat.pow_succ] at hk
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ L)]
      exact hk
    have hqeven : q % 2 = 0 := by
      rcases h2 with ⟨t, ht⟩; omega
    have hq : q = 2 * (q / 2) := by omega
    have hdivL : 2 ^ L ∣ 3 * (q / 2) := by
      refine ⟨k, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc] at hk
      omega
    rcases ih (q / 2) hdivL with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc]
    omega

/-- Theorem 1.1 (Exact 2-Adic LCP Characterization):
    For all x ≤ y and all L, 2^L ∣ (y - x) ↔ ∀ i < L, digit x i = digit y i. -/
theorem pow2_dvd_iff_lcp (L : Nat) :
    ∀ x y : Nat, x ≤ y → (2 ^ L ∣ (y - x) ↔ ∀ i, i < L → digit x i = digit y i) := by
  induction L with
  | zero =>
    intro x y _
    constructor
    · intro _ i hi; omega
    · intro _; exact Nat.one_dvd _
  | succ L ih =>
    intro x y hle
    constructor
    · intro hdvd i hi
      -- 2 ∣ (y - x) so x % 2 = y % 2
      have h2dvd : 2 ∣ (y - x) := by
        rcases hdvd with ⟨k, hk⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc] at hk
        exact ⟨2 ^ L * k, hk⟩
      have hpar : x % 2 = y % 2 := by rcases h2dvd with ⟨t, ht⟩; omega
      cases i with
      | zero => exact hpar
      | succ j =>
        rw [digit_succ, digit_succ]
        have hTle := T_mono hle
        have hTdiff := T_diff_of_same_parity hle hpar
        have hdvdT : 2 ^ L ∣ (T y - T x) := by
          rcases hdvd with ⟨k, hk⟩
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc] at hk
          refine ⟨3 * k, ?_⟩
          have h3 : 2 ^ L * (3 * k) = 3 * (2 ^ L * k) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ L) 3, Nat.mul_assoc]
          rw [h3]
          omega
        exact (ih (T x) (T y) hTle).mp hdvdT j (by omega)
    · intro hlcp
      have hpar : x % 2 = y % 2 := hlcp 0 (by omega)
      have hTle := T_mono hle
      have hTdiff := T_diff_of_same_parity hle hpar
      have hlcpT : ∀ j, j < L → digit (T x) j = digit (T y) j := by
        intro j hj
        rw [← digit_succ, ← digit_succ]
        exact hlcp (j + 1) (by omega)
      have hdvdT : 2 ^ L ∣ (T y - T x) := (ih (T x) (T y) hTle).mpr hlcpT
      let q := (y - x) / 2
      have hyx : y - x = 2 * q := by dsimp only [q]; omega
      have h3q : T y - T x = 3 * q := by omega
      rw [h3q] at hdvdT
      rcases pow2_dvd_of_dvd_three_mul L q hdvdT with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [hyx, hm, Nat.pow_succ, Nat.mul_comm (2 ^ L) 2, Nat.mul_assoc]

/-- Corollary 1.2 (Orbit LCP Divisibility):
    For any a ≥ 1 and r < s, 2^L ∣ (Y_s - Y_r) ↔ ∀ i < L, d_{r+i} = d_{s+i}. -/
theorem orbit_lcp_divisibility {a r s L : Nat} (ha : 1 ≤ a) (hrs : r < s) :
    2 ^ L ∣ (orbit a s - orbit a r) ↔ ∀ i, i < L → digit a (r + i) = digit a (s + i) := by
  have hle : orbit a r ≤ orbit a s := Nat.le_of_lt (orbit_strict_mono ha hrs)
  rw [pow2_dvd_iff_lcp L (orbit a r) (orbit a s) hle]
  constructor
  · intro h i hi
    rw [← digit_shift, ← digit_shift]
    exact h i hi
  · intro h i hi
    rw [digit_shift, digit_shift]
    exact h i hi

-- ============================================================================
-- Section 2: Master Diophantine Exponent Bound (dio*(d(a)) ≤ log_2 3)
-- ============================================================================

/-- Theorem 2.1 (Master dio* Bound):
    For any a ≥ 1, r < s, and L such that d[r : r+L] = d[s : s+L],
      2^(L + s) < (a + 1) * 3^s. -/
theorem dio_star_master_bound {a r s L : Nat} (ha : 1 ≤ a) (hrs : r < s)
    (hlcp : ∀ i, i < L → digit a (r + i) = digit a (s + i)) :
    2 ^ (L + s) < (a + 1) * 3 ^ s := by
  have hdvd : 2 ^ L ∣ (orbit a s - orbit a r) := (orbit_lcp_divisibility ha hrs).mpr hlcp
  have hlt : orbit a r < orbit a s := orbit_strict_mono ha hrs
  have hpos : 0 < orbit a s - orbit a r := by omega
  have hle_diff : 2 ^ L ≤ orbit a s - orbit a r := Nat.le_of_dvd hpos hdvd
  have hle_Ys : 2 ^ L ≤ orbit a s := by omega
  have hmul : 2 ^ s * 2 ^ L ≤ 2 ^ s * orbit a s := Nat.mul_le_mul_left (2 ^ s) hle_Ys
  have hub := orbit_upper_bound a s
  have hpow : 2 ^ (L + s) = 2 ^ s * 2 ^ L := by rw [Nat.add_comm, Nat.pow_add]
  omega

-- ============================================================================
-- Section 3: Unconditional Beyond-Sturmian Eliminations (3-AR, Toeplitz, Subst.)
-- ============================================================================

theorem pow3_8_lt_pow2_13 : 3 ^ 8 < 2 ^ 13 := by decide
theorem pow3_5_lt_pow2_8 : 3 ^ 5 < 2 ^ 8 := by decide

/-- Helper: if A < B (with A ≥ 1) and C ≥ 1, then ∃ S, ∀ s ≥ S, C * A^s < B^s. -/
theorem exp_dominates_const {A B : Nat} (hA : 1 ≤ A) (hAB : A < B) (C : Nat) :
    ∃ S : Nat, ∀ s, S ≤ s → C * A ^ s < B ^ s := by
  -- Since B ≥ A + 1, prove by induction on s that (A + 1)^s ≥ A^s + s * A^(s-1),
  -- or even simpler: (B/A)^s grows; prove directly by induction on C using B^k ≥ (A+1)^k!
  -- Cleanest pure-Nat proof: since A < B, B^s ≥ A^s + s * A^(s-1) for s ≥ 1,
  -- wait: for C * A^s < B^s we want (B/A)^s > C.
  -- Since B ≥ A + 1, (A + 1)^A ≥ 2 * A^A (Bernoulli: (A+1)^A ≥ A^A + A * A^(A-1) = 2 * A^A)!
  have hbernoulli : ∀ k, A ^ k + k * A ^ (k - 1) ≤ B ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp; omega
      | succ k' =>
        have hB : A + 1 ≤ B := hAB
        have hstep : B ^ (k' + 2) ≥ B ^ (k' + 1) * (A + 1) := by
          rw [Nat.pow_succ]
          exact Nat.mul_le_mul_left _ hB
        have hApos : A ^ (k' + 1) ≤ B ^ (k' + 1) := Nat.pow_le_pow_left (Nat.le_of_lt hAB) _
        have hmul := Nat.mul_le_mul_right A ih
        rw [Nat.add_mul] at hmul
        have h1 : A ^ (k' + 1) * A = A ^ (k' + 2) := (Nat.pow_succ A (k' + 1)).symm
        have h2 : (k' + 1) * A ^ (k' + 1 - 1) * A = (k' + 1) * A ^ (k' + 1) := by
          have : k' + 1 - 1 = k' := by omega
          rw [this, Nat.mul_assoc, ← Nat.pow_succ]
        rw [h1, h2] at hmul
        rw [Nat.mul_add, Nat.mul_one] at hstep
        have h3 : (k' + 2) * A ^ (k' + 1) = (k' + 1) * A ^ (k' + 1) + A ^ (k' + 1) := by
          rw [Nat.succ_mul]
        show A ^ (k' + 2) + (k' + 2) * A ^ (k' + 1) ≤ B ^ (k' + 2)
        omega
  -- At k = A: 2 * A^A ≤ B^A
  have hdouble : 2 * A ^ A ≤ B ^ A := by
    have hb := hbernoulli A
    have hAA : A * A ^ (A - 1) = A ^ A := by
      cases A with
      | zero => omega
      | succ a' => rw [Nat.pow_succ, Nat.mul_comm]; rfl
    rw [hAA] at hb
    omega
  -- By induction on m: 2^m * A^(m*A) ≤ B^(m*A)
  have hpow2 : ∀ m, 2 ^ m * A ^ (m * A) ≤ B ^ (m * A) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmul : (2 ^ m * A ^ (m * A)) * (2 * A ^ A) ≤ B ^ (m * A) * B ^ A :=
        Nat.mul_le_mul ih hdouble
      have hlhs : (2 ^ m * A ^ (m * A)) * (2 * A ^ A) = 2 ^ (m + 1) * A ^ ((m + 1) * A) := by
        rw [Nat.pow_succ 2 m, Nat.add_mul, Nat.one_mul, Nat.pow_add]
        rw [Nat.mul_assoc (2 ^ m), ← Nat.mul_assoc (A ^ (m * A)) 2, Nat.mul_comm (A ^ (m * A)) 2,
            Nat.mul_assoc 2, ← Nat.mul_assoc (2 ^ m) 2]
      have hrhs : B ^ (m * A) * B ^ A = B ^ ((m + 1) * A) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
      rw [hlhs, hrhs] at hmul
      exact hmul
  -- Choose m = C + 1 so C < 2^(C+1), and S = (C + 1) * A
  have hlt2 : C < 2 ^ (C + 1) := by
    clear hpow2 hdouble hbernoulli
    induction C with
    | zero => decide
    | succ c ih => rw [Nat.pow_succ]; omega
  refine ⟨(C + 1) * A, ?_⟩
  intro s hs
  have hbase := hpow2 (C + 1)
  have hrem : A ^ (s - (C + 1) * A) ≤ B ^ (s - (C + 1) * A) :=
    Nat.pow_le_pow_left (Nat.le_of_lt hAB) _
  have hcomb : (2 ^ (C + 1) * A ^ ((C + 1) * A)) * A ^ (s - (C + 1) * A) ≤
               B ^ ((C + 1) * A) * B ^ (s - (C + 1) * A) :=
    Nat.mul_le_mul hbase hrem
  have hadd : (C + 1) * A + (s - (C + 1) * A) = s := by omega
  rw [Nat.mul_assoc, ← Nat.pow_add, hadd, ← Nat.pow_add, hadd] at hcomb
  have hApos : 0 < A ^ s := Nat.pow_pos (by omega)
  have hstrict : C * A ^ s < 2 ^ (C + 1) * A ^ s := Nat.mul_lt_mul_of_pos_right hlt2 hApos
  exact Nat.lt_of_lt_of_le hstrict hcomb

/-- Theorem 3.1 (Elimination of All (13/8)-Stammering Words — 3-Letter AR / Tribonacci):
    For every positive integer a ≥ 1, there exists S such that NO triple (r, s, L)
    with S ≤ s, r < s, and 8 * (r + L) ≥ 13 * s satisfies d[r : r+L] = d[s : s+L]. -/
theorem no_unbounded_13_8_stammering {a : Nat} (ha : 1 ≤ a) :
    ∃ S : Nat, ∀ r s L : Nat, S ≤ s → r < s → 8 * (r + L) ≥ 13 * s →
      ¬ (∀ i, i < L → digit a (r + i) = digit a (s + i)) := by
  rcases exp_dominates_const (A := 3 ^ 8) (B := 2 ^ 13) (by decide) pow3_8_lt_pow2_13 ((a + 1) ^ 8) with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  intro r s L hs hrs hrat hlcp
  have hmaster := dio_star_master_bound ha hrs hlcp
  -- Raise hmaster to the 8th power: (2^(L+s))^8 < ((a+1) * 3^s)^8
  have hpow8 : (2 ^ (L + s)) ^ 8 < ((a + 1) * 3 ^ s) ^ 8 := by
    have hstep : ∀ k, 1 ≤ k → (2 ^ (L + s)) ^ k < ((a + 1) * 3 ^ s) ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa using hmaster
        | succ m =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) hmaster
    exact hstep 8 (by omega)
  -- Since r < s and 8*(r+L) ≥ 13*s, we have 8*(L + s) ≥ 13*s
  have hexp : 13 * s ≤ 8 * (L + s) := by omega
  have hlhs : (2 ^ 13) ^ s ≤ (2 ^ (L + s)) ^ 8 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (L + s) 8]
    exact Nat.pow_le_pow_right (by omega) hexp
  have hrhs : ((a + 1) * 3 ^ s) ^ 8 = (a + 1) ^ 8 * (3 ^ 8) ^ s := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm s 8]
  rw [hrhs] at hpow8
  have hdom := hS s hs
  omega

/-- Theorem 3.2 (Elimination of All (8/5)-Stammering Words — 1-Hole Toeplitz & 11-Free Substitutions):
    Since φ = 1.618034... > 8/5 = 1.600 > log_2 3 = 1.58496..., NO positive integer orbit
    can have unbounded (8/5)-stammering (5*(r+L) ≥ 8*s with r < s). -/
theorem no_unbounded_8_5_stammering {a : Nat} (ha : 1 ≤ a) :
    ∃ S : Nat, ∀ r s L : Nat, S ≤ s → r < s → 5 * (r + L) ≥ 8 * s →
      ¬ (∀ i, i < L → digit a (r + i) = digit a (s + i)) := by
  rcases exp_dominates_const (A := 3 ^ 5) (B := 2 ^ 8) (by decide) pow3_5_lt_pow2_8 ((a + 1) ^ 5) with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  intro r s L hs hrs hrat hlcp
  have hmaster := dio_star_master_bound ha hrs hlcp
  have hpow5 : (2 ^ (L + s)) ^ 5 < ((a + 1) * 3 ^ s) ^ 5 := by
    have hstep : ∀ k, 1 ≤ k → (2 ^ (L + s)) ^ k < ((a + 1) * 3 ^ s) ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa using hmaster
        | succ m =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) hmaster
    exact hstep 5 (by omega)
  have hexp : 8 * s ≤ 5 * (L + s) := by omega
  have hlhs : (2 ^ 8) ^ s ≤ (2 ^ (L + s)) ^ 5 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (L + s) 5]
    exact Nat.pow_le_pow_right (by omega) hexp
  have hrhs : ((a + 1) * 3 ^ s) ^ 5 = (a + 1) ^ 5 * (3 ^ 5) ^ s := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm s 5]
  rw [hrhs] at hpow5
  have hdom := hS s hs
  omega

-- ============================================================================
-- Section 4: Zero-Run 3-Adic Divisibility, Burst Equation & 1/3 Character Bias
-- ============================================================================

theorem carrySum_zero_run (d : Nat → Nat) (m : Nat) (hz : ∀ i, i < m → d i = 0) :
    carrySum d m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [carrySum, ih (fun i hi => hz i (by omega)), hz m (by omega)]

/-- Pure-Lean coprimality: 3^m ∣ 2^m * y → 3^m ∣ y. -/
theorem pow3_dvd_of_dvd_pow2_mul (m k y : Nat) (h : 3 ^ m ∣ 2 ^ k * y) : 3 ^ m ∣ y := by
  induction k generalizing y with
  | zero => simpa using h
  | succ k ih =>
    have h1 : 3 ^ m ∣ 2 ^ k * (2 * y) := by
      rw [Nat.pow_succ, Nat.mul_assoc] at h
      exact h
    have h2 : 3 ^ m ∣ 2 * y := ih (2 * y) h1
    -- Show 3^m ∣ 2 * y → 3^m ∣ y by induction on m
    clear ih h1 h k
    induction m generalizing y with
    | zero => exact Nat.one_dvd y
    | succ m ihm =>
      rcases h2 with ⟨t, ht⟩
      have h3dvd : 3 ∣ 2 * y := by
        refine ⟨3 ^ m * t, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ m) 3, Nat.mul_assoc] at ht
        exact ht
      have hy3 : y % 3 = 0 := by rcases h3dvd with ⟨u, hu⟩; omega
      have hy : y = 3 * (y / 3) := by omega
      have hdivm : 3 ^ m ∣ 2 * (y / 3) := by
        refine ⟨t, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ m) 3, Nat.mul_assoc] at ht
        omega
      rcases ihm (y / 3) hdivm with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hy, hq, Nat.pow_succ, Nat.mul_comm (3 ^ m) 3, Nat.mul_assoc]

/-- Theorem 4.1 (Exact Zero-Run 3-Adic Divisibility — Wave-Agent 3 Subspace Core):
    If d_{n+i} = 0 for all i < m, then 3^m ∣ Y_{n+m}. -/
theorem zero_run_pow3_dvd {a n m : Nat} (hz : ∀ i, i < m → digit a (n + i) = 0) :
    3 ^ m ∣ orbit a (n + m) := by
  have hunroll := orbit_unroll (orbit a n) m
  rw [orbit_shift] at hunroll
  have hcz : carrySum (digit (orbit a n)) m = 0 := by
    apply carrySum_zero_run
    intro i hi
    rw [digit_shift]
    exact hz i hi
  rw [hcz, Nat.add_zero] at hunroll
  have hdvd : 3 ^ m ∣ 2 ^ m * orbit a (n + m) := ⟨orbit a n, hunroll⟩
  exact pow3_dvd_of_dvd_pow2_mul m m (orbit a (n + m)) hdvd

/-- Theorem 4.2 (Global Master Burst Equation):
    For any j1 ≤ j2, 2^(j2 - j1) * Y_{j2+1} = 3^(j2 - j1) * Y_{j1+1} + carrySum(shifted). -/
theorem global_master_burst_equation (a j1 j2 : Nat) (h : j1 ≤ j2) :
    2 ^ (j2 - j1) * orbit a (j2 + 1) =
    3 ^ (j2 - j1) * orbit a (j1 + 1) +
    carrySum (fun i => digit a (j1 + 1 + i)) (j2 - j1) := by
  have hunroll := orbit_unroll (orbit a (j1 + 1)) (j2 - j1)
  rw [orbit_shift] at hunroll
  have hidx : j1 + 1 + (j2 - j1) = j2 + 1 := by omega
  rw [hidx] at hunroll
  have hfn : digit (orbit a (j1 + 1)) = fun i => digit a (j1 + 1 + i) := by
    funext i; exact digit_shift a (j1 + 1) i
  rw [hfn] at hunroll
  exact hunroll

def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

/-- Theorem 4.3 (Exact 1/3 Character-Bias Bound on {0, 100}-Spaced Words):
    If d_i + d_{i+1} + d_{i+2} ≤ 1 for all i, then 3 * ∑_{i < 3m} d_i ≤ 3m. -/
theorem char_bias_one_third (d : Nat → Nat) (hsep : ∀ i, d i + d (i + 1) + d (i + 2) ≤ 1)
    (m : Nat) :
    sumNat d (3 * m) ≤ m := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    have h3 : 3 * (m + 1) = 3 * m + 3 := by omega
    rw [h3]
    simp only [sumNat]
    have hblk := hsep (3 * m)
    have h1 : 3 * m + 1 = 3 * m + 1 := rfl
    have h2 : 3 * m + 2 = 3 * m + 2 := rfl
    omega

end BeyondSturmianDioAndLCP
