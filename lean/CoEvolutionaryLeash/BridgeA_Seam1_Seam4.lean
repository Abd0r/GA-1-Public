/-
  BridgeA_Seam1_Seam4.lean
  Standalone pure Lean 4 formalization (no Mathlib, no sorry, no custom axioms)
  for GA-1 Bridge A:
    1. Canonical greedy z=1 orbit (r, d)
    2. Seam 1 Lemma 2: T-orbit / greedy-digit lock
    3. Seam 1 Lemma 3: d-word injectivity mod 2^m
    4. Seam 4 Mechanism 1: Inversion-free 3-adic dual orbit (W, c, Q)
    5. Seam 4 Mechanism 3: mod-3 congruence for r_n

  Conventions match GA1_CANONICAL_STATE.md:
    r 0 = 1
    d (n + 1) = (3 * r n) / 2^(n + 1)
    r (n + 1) = 3 * r n - d (n + 1) * 2^(n + 1)
-/

namespace BridgeA

/-- Function iteration for `Nat → Nat` (pure core Lean 4, no Mathlib). -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_succ_apply' (f : Nat → Nat) (n x : Nat) :
    iter f (n + 1) x = f (iter f n x) := rfl

theorem iter_succ_apply (f : Nat → Nat) : ∀ n x,
    iter f (n + 1) x = iter f n (f x)
  | 0, _ => rfl
  | n + 1, x => by
    rw [iter_succ_apply', iter_succ_apply f n x, iter_succ_apply']

-- ============================================================================
-- 1. Canonical greedy z=1 orbit (r, d)
-- ============================================================================

def r : Nat → Nat
  | 0 => 1
  | n + 1 =>
    let prev := r n
    let digit := (3 * prev) / 2 ^ (n + 1)
    3 * prev - digit * 2 ^ (n + 1)

def d : Nat → Nat
  | 0 => 0
  | n + 1 => (3 * r n) / 2 ^ (n + 1)

theorem r_succ (n : Nat) : r (n + 1) = 3 * r n - d (n + 1) * 2 ^ (n + 1) := rfl

theorem d_succ (n : Nat) : d (n + 1) = (3 * r n) / 2 ^ (n + 1) := rfl

theorem r_succ_eq_mod (n : Nat) : r (n + 1) = (3 * r n) % 2 ^ (n + 1) := by
  have h := Nat.div_add_mod (3 * r n) (2 ^ (n + 1))
  rw [Nat.mul_comm (2 ^ (n + 1))] at h
  rw [r_succ, d_succ]
  omega

theorem r_succ_add_d (n : Nat) : d (n + 1) * 2 ^ (n + 1) + r (n + 1) = 3 * r n := by
  rw [r_succ_eq_mod, d_succ, Nat.mul_comm]
  exact Nat.div_add_mod (3 * r n) (2 ^ (n + 1))

theorem r_lt_pow : ∀ n, n ≥ 1 → r n < 2 ^ n
  | 0, h => by omega
  | n + 1, _ => by
    rw [r_succ_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos (n + 1))

theorem r_lt_pow_succ (n : Nat) : r n < 2 ^ (n + 1) := by
  cases n with
  | zero => decide
  | succ k =>
    have h1 : r (k + 1) < 2 ^ (k + 1) := r_lt_pow (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have h2 : 2 ^ (k + 1) < 2 ^ (k + 2) := by
      have hp : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      have heq : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
      omega
    omega

theorem d_le_one : ∀ n, d (n + 1) ≤ 1
  | 0 => by decide
  | n + 1 => by
    rw [d_succ]
    have hr : r (n + 1) < 2 ^ (n + 1) := r_lt_pow (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := Nat.pow_succ 2 (n + 1)
    have hlt : 3 * r (n + 1) < 2 ^ (n + 2) * 2 := by omega
    have hdiv : (3 * r (n + 1)) / 2 ^ (n + 2) < 2 := Nat.div_lt_of_lt_mul hlt
    exact Nat.le_of_lt_succ hdiv

theorem d_eq_zero_or_one (n : Nat) : d (n + 1) = 0 ∨ d (n + 1) = 1 := by
  have h := d_le_one n
  omega

theorem r_odd : ∀ n, n ≥ 1 → r n % 2 = 1
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
    have ih : r (n + 1) % 2 = 1 := r_odd (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    have heq : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [r_succ_eq_mod, heq, Nat.mod_mul_right_mod]
    omega

theorem r_pos : ∀ n, 0 < r n
  | 0 => by decide
  | n + 1 => by
    have ho : r (n + 1) % 2 = 1 := r_odd (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    omega

-- ============================================================================
-- 2. Seam 1 Lemma 2: T-orbit / greedy-digit lock
-- ============================================================================

def T (K : Nat) : Nat := (3 * K + K % 2) / 2

def bit (n j : Nat) : Nat := (n / 2 ^ j) % 2

theorem two_mul_T (K : Nat) : 2 * T K = 3 * K + K % 2 := by
  unfold T
  omega

theorem seam1_step_identity (t M K : Nat) (h : 3 ^ t * M = 2 ^ (t + 1) * K + r t) :
    3 ^ (t + 1) * M = 2 ^ (t + 1) * (3 * K + d (t + 1)) + r (t + 1) := by
  have hpow : 3 ^ (t + 1) * M = 3 * (3 ^ t * M) := by
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ t) 3, Nat.mul_assoc]
  rw [hpow, h, Nat.mul_add, ← r_succ_add_d t]
  rw [Nat.mul_add (2 ^ (t + 1)), ← Nat.add_assoc]
  have h1 : 3 * (2 ^ (t + 1) * K) = 2 ^ (t + 1) * (3 * K) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ (t + 1)), Nat.mul_assoc]
  have h2 : d (t + 1) * 2 ^ (t + 1) = 2 ^ (t + 1) * d (t + 1) := Nat.mul_comm _ _
  rw [h1, h2]

theorem seam1_step_bit_iff (t M K : Nat) (h : 3 ^ t * M = 2 ^ (t + 1) * K + r t) :
    bit (3 ^ (t + 1) * M) (t + 1) = 0 ↔ K % 2 = d (t + 1) := by
  have hstep := seam1_step_identity t M K h
  unfold bit
  rw [hstep]
  have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
  have hlt : r (t + 1) < 2 ^ (t + 1) := r_lt_pow (t + 1) (Nat.succ_le_succ (Nat.zero_le t))
  rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hd := d_le_one t
  omega

theorem seam1_step_advance (t M K : Nat)
    (h : 3 ^ t * M = 2 ^ (t + 1) * K + r t)
    (heq : K % 2 = d (t + 1)) :
    3 ^ (t + 1) * M = 2 ^ (t + 2) * T K + r (t + 1) := by
  have hstep := seam1_step_identity t M K h
  rw [hstep, ← heq, ← two_mul_T K]
  have hpow : 2 ^ (t + 2) = 2 ^ (t + 1) * 2 := Nat.pow_succ 2 (t + 1)
  rw [hpow, Nat.mul_assoc]

theorem seam1_lemma2_invariant {M K0 N : Nat} (hM : M = 2 * K0 + 1)
    (hd : ∀ t, t < N → iter T t K0 % 2 = d (t + 1)) :
    ∀ t, t ≤ N → 3 ^ t * M = 2 ^ (t + 1) * iter T t K0 + r t := by
  intro t ht
  induction t with
  | zero =>
    simp [iter, r, hM]
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le ht)
    have hdig : iter T k K0 % 2 = d (k + 1) := hd k ht
    rw [iter_succ_apply']
    exact seam1_step_advance k M (iter T k K0) hprev hdig

theorem seam1_lemma2_equiv (M K0 N : Nat) (hM : M = 2 * K0 + 1) :
    (∀ t, 1 ≤ t → t ≤ N → bit (3 ^ t * M) t = 0) ↔
    (∀ t, t < N → iter T t K0 % 2 = d (t + 1)) := by
  constructor
  · intro hbits
    have hinv : ∀ t, t ≤ N → 3 ^ t * M = 2 ^ (t + 1) * iter T t K0 + r t := by
      intro t ht
      induction t with
      | zero => simp [iter, r, hM]
      | succ k ih =>
        have hprev := ih (Nat.le_of_succ_le ht)
        have hbit : bit (3 ^ (k + 1) * M) (k + 1) = 0 :=
          hbits (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) ht
        have hdig : iter T k K0 % 2 = d (k + 1) :=
          (seam1_step_bit_iff k M (iter T k K0) hprev).mp hbit
        rw [iter_succ_apply']
        exact seam1_step_advance k M (iter T k K0) hprev hdig
    intro t ht
    have hprev := hinv t (Nat.le_of_lt ht)
    have hbit : bit (3 ^ (t + 1) * M) (t + 1) = 0 :=
      hbits (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) ht
    exact (seam1_step_bit_iff t M (iter T t K0) hprev).mp hbit
  · intro hd
    have hinv := seam1_lemma2_invariant hM hd
    intro t ht1 htN
    cases t with
    | zero => omega
    | succ k =>
      have hprev := hinv k (Nat.le_of_succ_le htN)
      exact (seam1_step_bit_iff k M (iter T k K0) hprev).mpr (hd k htN)

-- ============================================================================
-- 3. Seam 1 Lemma 3: d-word injectivity mod 2^m
-- ============================================================================

private theorem mod_eq_of_add_mod_eq {a b c m : Nat} (h : (a + c) % m = (b + c) % m) :
    a % m = b % m := by
  by_cases hm : m = 0
  · subst hm; simpa using h
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    have hc := Nat.mod_lt c hpos
    have ha := Nat.mod_lt a hpos
    have hb := Nat.mod_lt b hpos
    rw [Nat.add_mod a c m, Nat.add_mod b c m] at h
    have hsplit : ∀ x, x < m → ((x + c % m) % m = if x + c % m < m then x + c % m else x + c % m - m) := by
      intro x hx
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · have hlt : x + c % m - m < m := by omega
        have heq : x + c % m = m + (x + c % m - m) := by omega
        have hstep : (x + c % m) % m = (m + (x + c % m - m)) % m := congrArg (· % m) heq
        rw [hstep, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt hlt
    rw [hsplit (a % m) ha, hsplit (b % m) hb] at h
    split at h <;> split at h <;> omega

private theorem decomp_two_mul_add_mod (x b m : Nat) (hb : b < 2) :
    (2 * x + b) % (2 * 2 ^ m) = 2 * (x % 2 ^ m) + b := by
  have hx := Nat.div_add_mod x (2 ^ m)
  have hxl : x % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  have heq : 2 * x + b = (2 * 2 ^ m) * (x / 2 ^ m) + (2 * (x % 2 ^ m) + b) := by
    have hmul : 2 * x = 2 * (2 ^ m * (x / 2 ^ m) + x % 2 ^ m) := congrArg (2 * ·) hx.symm
    rw [hmul, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  rw [heq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem mod_mul_two_eq_of_two_mul_add_mod {a b c m : Nat}
    (h : (2 * a + c) % 2 ^ (m + 1) = (2 * b + c) % 2 ^ (m + 1)) :
    a % 2 ^ m = b % 2 ^ m := by
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : (2 * a) % 2 ^ (m + 1) = (2 * b) % 2 ^ (m + 1) := mod_eq_of_add_mod_eq h
  rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1

private theorem mul_three_mod_pow2_inj : ∀ m q1 q2,
    (3 * q1) % 2 ^ m = (3 * q2) % 2 ^ m → q1 % 2 ^ m = q2 % 2 ^ m
  | 0, q1, q2, _ => by
    simp [Nat.mod_one]
  | m + 1, q1, q2, h => by
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : (3 * q1) % 2 = (3 * q2) % 2 := by
      have := congrArg (· % 2) h
      rw [hpow, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at this
      exact this
    have hq2 : q1 % 2 = q2 % 2 := by omega
    have h1 : 3 * q1 = 2 * (3 * (q1 / 2)) + 3 * (q1 % 2) := by omega
    have h2' : 3 * q2 = 2 * (3 * (q2 / 2)) + 3 * (q2 % 2) := by omega
    have hdiv : (3 * (q1 / 2)) % 2 ^ m = (3 * (q2 / 2)) % 2 ^ m := by
      rw [h1, h2', hq2] at h
      exact mod_mul_two_eq_of_two_mul_add_mod h
    have ih := mul_three_mod_pow2_inj m (q1 / 2) (q2 / 2) hdiv
    have hq1_eq : q1 = 2 * (q1 / 2) + q1 % 2 := (Nat.div_add_mod q1 2).symm
    have hq2_eq : q2 = 2 * (q2 / 2) + q2 % 2 := (Nat.div_add_mod q2 2).symm
    have hmod_le : q2 % 2 < 2 := Nat.mod_lt q2 (by decide : 0 < 2)
    rw [hq1_eq, hq2_eq, hq2, hpow]
    rw [decomp_two_mul_add_mod (q1 / 2) (q2 % 2) m hmod_le,
        decomp_two_mul_add_mod (q2 / 2) (q2 % 2) m hmod_le, ih]

theorem seam1_lemma3_injective : ∀ m K1 K2,
    (∀ j, j < m → iter T j K1 % 2 = iter T j K2 % 2) →
    K1 % 2 ^ m = K2 % 2 ^ m
  | 0, K1, K2, _ => by simp [Nat.mod_one]
  | m + 1, K1, K2, h => by
    have h0 : K1 % 2 = K2 % 2 := h 0 (Nat.succ_pos m)
    have htail : ∀ j, j < m → iter T j (T K1) % 2 = iter T j (T K2) % 2 := by
      intro j hj
      have := h (j + 1) (Nat.succ_lt_succ hj)
      rw [iter_succ_apply T j K1, iter_succ_apply T j K2] at this
      exact this
    have ih : T K1 % 2 ^ m = T K2 % 2 ^ m := seam1_lemma3_injective m (T K1) (T K2) htail
    have hT1 : T K1 = 3 * (K1 / 2) + 2 * (K1 % 2) := by unfold T; omega
    have hT2 : T K2 = 3 * (K2 / 2) + 2 * (K2 % 2) := by unfold T; omega
    have h3mod : (3 * (K1 / 2)) % 2 ^ m = (3 * (K2 / 2)) % 2 ^ m := by
      rw [hT1, hT2, h0] at ih
      exact mod_eq_of_add_mod_eq ih
    have hqmod : (K1 / 2) % 2 ^ m = (K2 / 2) % 2 ^ m :=
      mul_three_mod_pow2_inj m (K1 / 2) (K2 / 2) h3mod
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hK1_eq : K1 = 2 * (K1 / 2) + K1 % 2 := (Nat.div_add_mod K1 2).symm
    have hK2_eq : K2 = 2 * (K2 / 2) + K2 % 2 := (Nat.div_add_mod K2 2).symm
    have hmod_le : K2 % 2 < 2 := Nat.mod_lt K2 (by decide : 0 < 2)
    rw [hK1_eq, hK2_eq, h0, hpow]
    rw [decomp_two_mul_add_mod (K1 / 2) (K2 % 2) m hmod_le,
        decomp_two_mul_add_mod (K2 / 2) (K2 % 2) m hmod_le, hqmod]

-- ============================================================================
-- 4. Seam 4 Mechanism 1: Inversion-free 3-adic dual orbit (W, c, Q)
-- ============================================================================

def W (e : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let w := W e n
    let dig := d (e + n + 1)
    let cn := (w + dig) % 2
    (3 * w + dig + cn * 3 ^ (n + 1)) / 2

def c (e : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (W e n + d (e + n + 1)) % 2

def Q (e : Nat) : Nat → Nat
  | 0 => r e
  | n + 1 => Q e n + c e (n + 1) * 2 ^ (e + n + 1)

private theorem three_pow_mod_two : ∀ n, 3 ^ n % 2 = 1
  | 0 => by decide
  | n + 1 => by
    rw [Nat.pow_succ]
    have ih := three_pow_mod_two n
    omega

theorem c_le_one (e n : Nat) : c e (n + 1) ≤ 1 := by
  change (W e n + d (e + n + 1)) % 2 ≤ 1
  omega

theorem two_dvd_W_num (e n : Nat) :
    (3 * W e n + d (e + n + 1) + c e (n + 1) * 3 ^ (n + 1)) % 2 = 0 := by
  have hp : 3 ^ (n + 1) % 2 = 1 := three_pow_mod_two (n + 1)
  have hc : c e (n + 1) = (W e n + d (e + n + 1)) % 2 := rfl
  have hm : (c e (n + 1) * 3 ^ (n + 1)) % 2 = c e (n + 1) % 2 := by
    rw [Nat.mul_mod, hp, Nat.mul_one, Nat.mod_mod]
  omega

theorem two_mul_W_succ (e n : Nat) :
    2 * W e (n + 1) = 3 * W e n + d (e + n + 1) + c e (n + 1) * 3 ^ (n + 1) := by
  have hdvd := two_dvd_W_num e n
  change 2 * ((3 * W e n + d (e + n + 1) + c e (n + 1) * 3 ^ (n + 1)) / 2) =
    3 * W e n + d (e + n + 1) + c e (n + 1) * 3 ^ (n + 1)
  omega

theorem W_lt_pow3 (e : Nat) : ∀ n, W e n < 3 ^ n
  | 0 => by simp [W]
  | n + 1 => by
    have ih : W e n < 3 ^ n := W_lt_pow3 e n
    have hd : d (e + n + 1) ≤ 1 := d_le_one (e + n)
    have hc : c e (n + 1) ≤ 1 := c_le_one e n
    have hmul := two_mul_W_succ e n
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hcm : c e (n + 1) * 3 ^ (n + 1) ≤ 3 ^ (n + 1) := by
      have := Nat.mul_le_mul_right (3 ^ (n + 1)) hc
      simpa using this
    omega

theorem dual_identity (e : Nat) : ∀ n,
    2 ^ (e + n + 1) * W e n + r (e + n) = 3 ^ n * Q e n
  | 0 => by simp [W, Q]
  | n + 1 => by
    have ih : 2 ^ (e + n + 1) * W e n + r (e + n) = 3 ^ n * Q e n := dual_identity e n
    have h3 : 3 * (2 ^ (e + n + 1) * W e n + r (e + n)) = 3 * (3 ^ n * Q e n) :=
      congrArg (3 * ·) ih
    have hpow3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (e + n + 2) = 2 ^ (e + n + 1) * 2 := Nat.pow_succ 2 (e + n + 1)
    have hr : d (e + n + 1) * 2 ^ (e + n + 1) + r (e + n + 1) = 3 * r (e + n) :=
      r_succ_add_d (e + n)
    have hW := two_mul_W_succ e n
    change 2 ^ (e + n + 2) * W e (n + 1) + r (e + n + 1) =
      3 ^ (n + 1) * (Q e n + c e (n + 1) * 2 ^ (e + n + 1))
    have hlhs : 2 ^ (e + n + 2) * W e (n + 1) =
        2 ^ (e + n + 1) * (3 * W e n + d (e + n + 1) + c e (n + 1) * 3 ^ (n + 1)) := by
      rw [hpow2, Nat.mul_assoc, hW]
    rw [hlhs, Nat.mul_add (2 ^ (e + n + 1)), Nat.mul_add (2 ^ (e + n + 1))]
    rw [Nat.mul_add (3 ^ (n + 1))]
    have hrhs_term : 3 ^ (n + 1) * (c e (n + 1) * 2 ^ (e + n + 1)) =
        2 ^ (e + n + 1) * (c e (n + 1) * 3 ^ (n + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ (n + 1)) (c e (n + 1)), Nat.mul_assoc,
        Nat.mul_comm (3 ^ (n + 1)) (2 ^ (e + n + 1)), ← Nat.mul_assoc,
        Nat.mul_comm (c e (n + 1)) (2 ^ (e + n + 1)), Nat.mul_assoc]
    have hrhs_main : 3 ^ (n + 1) * Q e n = 3 * (3 ^ n * Q e n) := by
      rw [hpow3, Nat.mul_assoc]
    rw [hrhs_term, hrhs_main, ← h3, Nat.mul_add]
    have h_w : 3 * (2 ^ (e + n + 1) * W e n) = 2 ^ (e + n + 1) * (3 * W e n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ (e + n + 1)), Nat.mul_assoc]
    have h_d : 2 ^ (e + n + 1) * d (e + n + 1) = d (e + n + 1) * 2 ^ (e + n + 1) :=
      Nat.mul_comm _ _
    rw [h_w, h_d, ← hr]
    omega

theorem Q_pos_lt (e n : Nat) : 0 < Q e n ∧ Q e n < 2 ^ (e + n + 1) := by
  have hid := dual_identity e n
  have hrpos : 0 < r (e + n) := r_pos (e + n)
  have hrlt : r (e + n) < 2 ^ (e + n + 1) := r_lt_pow_succ (e + n)
  have hWlt : W e n < 3 ^ n := W_lt_pow3 e n
  have h3pos : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)
  constructor
  · have hpos : 0 < 3 ^ n * Q e n := by omega
    exact Nat.pos_of_mul_pos_left hpos
  · have hmul_le : 2 ^ (e + n + 1) * W e n ≤ 2 ^ (e + n + 1) * (3 ^ n - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsub : 2 ^ (e + n + 1) * (3 ^ n - 1) + 2 ^ (e + n + 1) = 3 ^ n * 2 ^ (e + n + 1) := by
      have hs := Nat.mul_succ (2 ^ (e + n + 1)) (3 ^ n - 1)
      have h1 : (3 ^ n - 1).succ = 3 ^ n := by omega
      rw [h1] at hs
      rw [← hs, Nat.mul_comm]
    have hlt : 3 ^ n * Q e n < 3 ^ n * 2 ^ (e + n + 1) := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt

-- ============================================================================
-- 5. Seam 4 Mechanism 3: mod-3 congruence for r_n
-- ============================================================================

private theorem two_pow_mod_three : ∀ n,
    2 ^ n % 3 = if n % 2 = 0 then 1 else 2
  | 0 => by decide
  | n + 1 => by
    have ih := two_pow_mod_three n
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : n % 2 = 1 := by omega
      have h2 : (n + 1) % 2 = 0 := by omega
      simp [h1, h2]

theorem r_mod_3 : ∀ n, n ≥ 1 →
    r n % 3 = if n % 2 = 1 then d n else (3 - d n) % 3
  | 0, h => by omega
  | k + 1, _ => by
    have hrel : d (k + 1) * 2 ^ (k + 1) + r (k + 1) = 3 * r k := r_succ_add_d k
    have hpow : 2 ^ (k + 1) % 3 = if (k + 1) % 2 = 0 then 1 else 2 := two_pow_mod_three (k + 1)
    have hd : d (k + 1) ≤ 1 := d_le_one k
    have hmod : (d (k + 1) * 2 ^ (k + 1) + r (k + 1)) % 3 = 0 := by
      rw [hrel]; omega
    rw [Nat.add_mod, Nat.mul_mod, hpow] at hmod
    by_cases hpar : (k + 1) % 2 = 1
    · simp [hpar] at hmod ⊢
      omega
    · have hev : (k + 1) % 2 = 0 := by omega
      simp [hev] at hmod ⊢
      omega

end BridgeA

-- Axiom verification
#print axioms BridgeA.d_le_one
#print axioms BridgeA.r_lt_pow
#print axioms BridgeA.r_pos
#print axioms BridgeA.r_odd
#print axioms BridgeA.seam1_step_identity
#print axioms BridgeA.seam1_step_bit_iff
#print axioms BridgeA.seam1_lemma2_invariant
#print axioms BridgeA.seam1_lemma2_equiv
#print axioms BridgeA.seam1_lemma3_injective
#print axioms BridgeA.two_dvd_W_num
#print axioms BridgeA.W_lt_pow3
#print axioms BridgeA.dual_identity
#print axioms BridgeA.Q_pos_lt
#print axioms BridgeA.r_mod_3
