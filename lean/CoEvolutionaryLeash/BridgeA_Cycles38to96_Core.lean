/-
  BridgeA_Cycles38to96_Core.lean
  Standalone pure Lean 4 (no Mathlib, no lake, no sorry, no custom axioms, no native_decide)
  Formalization of core Bridge A theorems from Cycles 38-42, Local 96-L, Seam 3.2, and Seam 4.1.
-/

namespace BridgeA

-- ============================================================================
-- Helper definitions & elementary number theory (pure Lean 4)
-- ============================================================================

/-- The `k`-th binary bit of a natural number `n`. -/
def bit (n k : Nat) : Nat := (n / 2^k) % 2

theorem pow_two_pos (n : Nat) : 0 < 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem pow_three_odd (n : Nat) : 3^n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem gcd_pow_three_two (a b : Nat) : Nat.gcd (3^a) (2^b) = 1 := by
  induction b with
  | zero => simp [Nat.gcd_one_right]
  | succ b ih =>
    rw [Nat.pow_succ]
    have hcop2 : Nat.Coprime (3^a) 2 := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm]
      have hmod : 3^a % 2 = 1 := pow_three_odd a
      have hstep : Nat.gcd 2 (3^a) = Nat.gcd (3^a % 2) 2 := Nat.gcd_rec 2 (3^a)
      rw [hstep, hmod]
      decide
    exact Nat.Coprime.mul_right ih hcop2

theorem gcd_pow_two_three (a b : Nat) : Nat.gcd (2^a) (3^b) = 1 := by
  rw [Nat.gcd_comm]
  exact gcd_pow_three_two b a

theorem mod_eq_of_dvd_sub {a b m : Nat} (hle : b ≤ a) (hdvd : m ∣ (a - b)) :
    a % m = b % m := by
  rcases hdvd with ⟨q, hq⟩
  have ha : a = b + m * q := by omega
  rw [ha, Nat.add_mul_mod_self_left]

theorem dvd_sub_of_mod_eq {a b m : Nat} (hle : b ≤ a) (hmod : a % m = b % m) :
    m ∣ (a - b) := by
  have h1 : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
  have h2 : b = m * (b / m) + b % m := (Nat.div_add_mod b m).symm
  have hdiv : b / m ≤ a / m := Nat.div_le_div_right hle
  refine ⟨a / m - b / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

-- ============================================================================
-- 1. Cycle 38–40 — Uniqueness of the 2-Adic Survivor Prefix (M_N)
-- ============================================================================

/-- Coprimality cancellation: multiplying by `3^N` is injective modulo `2^(N+1)`. -/
theorem mod_eq_of_mul_pow_three_mod_eq (M1 M2 N : Nat)
    (h : 3^N * M1 % 2^(N+1) = 3^N * M2 % 2^(N+1)) :
    M1 % 2^(N+1) = M2 % 2^(N+1) := by
  have hcop : Nat.Coprime (2^(N+1)) (3^N) := gcd_pow_two_three (N+1) N
  rcases Nat.le_total M2 M1 with hle | hle
  · have hmul_le : 3^N * M2 ≤ 3^N * M1 := Nat.mul_le_mul_left (3^N) hle
    have hdvd : 2^(N+1) ∣ (3^N * M1 - 3^N * M2) := dvd_sub_of_mod_eq hmul_le h
    rw [← Nat.mul_sub_left_distrib] at hdvd
    exact mod_eq_of_dvd_sub hle (hcop.dvd_of_dvd_mul_left hdvd)
  · have hmul_le : 3^N * M1 ≤ 3^N * M2 := Nat.mul_le_mul_left (3^N) hle
    have hdvd : 2^(N+1) ∣ (3^N * M2 - 3^N * M1) := dvd_sub_of_mod_eq hmul_le h.symm
    rw [← Nat.mul_sub_left_distrib] at hdvd
    exact (mod_eq_of_dvd_sub hle (hcop.dvd_of_dvd_mul_left hdvd)).symm

/-- Equivalence of congruence modulo `2^(N+1)` before and after multiplying by `3^N`. -/
theorem mul_pow_three_mod_eq_iff (M1 M2 N : Nat) :
    3^N * M1 % 2^(N+1) = 3^N * M2 % 2^(N+1) ↔ M1 % 2^(N+1) = M2 % 2^(N+1) := by
  constructor
  · exact mod_eq_of_mul_pow_three_mod_eq M1 M2 N
  · intro h
    rw [Nat.mul_mod, Nat.mul_mod (3^N) M2, h]

/-- Helper: parity of `3^t * M / 2^t` depends on `M / 2^t` and `M % 2^t`. -/
private theorem bit_pow_three_mul (M t : Nat) :
    bit (3^t * M) t = (M / 2^t + (3^t * (M % 2^t)) / 2^t) % 2 := by
  unfold bit
  have hM : M = 2^t * (M / 2^t) + M % 2^t := (Nat.div_add_mod M (2^t)).symm
  have hpos : 0 < 2^t := pow_two_pos t
  have hrew : 3^t * M = 3^t * (M % 2^t) + 2^t * (3^t * (M / 2^t)) := by
    calc 3^t * M
        = 3^t * (2^t * (M / 2^t) + M % 2^t) := by rw [← hM]
      _ = 3^t * (2^t * (M / 2^t)) + 3^t * (M % 2^t) := by rw [Nat.mul_add]
      _ = 2^t * (3^t * (M / 2^t)) + 3^t * (M % 2^t) := by
            congr 1
            rw [← Nat.mul_assoc, Nat.mul_comm (3^t) (2^t), Nat.mul_assoc]
      _ = 3^t * (M % 2^t) + 2^t * (3^t * (M / 2^t)) := Nat.add_comm _ _
  rw [hrew, Nat.add_mul_div_left _ _ hpos]
  have hodd : 3^t % 2 = 1 := pow_three_odd t
  rw [Nat.add_comm ((3^t * (M % 2^t)) / 2^t), Nat.add_mod, Nat.mul_mod, hodd, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]

/-- Helper: equal mod `2^t` and equal bit `t` implies equal mod `2^(t+1)`. -/
private theorem mod_pow_two_succ_eq {a b t : Nat}
    (hmod : a % 2^t = b % 2^t)
    (hbit : (a / 2^t) % 2 = (b / 2^t) % 2) :
    a % 2^(t+1) = b % 2^(t+1) := by
  have ha : a = 2^t * (a / 2^t) + a % 2^t := (Nat.div_add_mod a (2^t)).symm
  have hb : b = 2^t * (b / 2^t) + b % 2^t := (Nat.div_add_mod b (2^t)).symm
  have hqa : a / 2^t = 2 * ((a / 2^t) / 2) + (a / 2^t) % 2 := (Nat.div_add_mod (a / 2^t) 2).symm
  have hqb : b / 2^t = 2 * ((b / 2^t) / 2) + (b / 2^t) % 2 := (Nat.div_add_mod (b / 2^t) 2).symm
  have ha' : a = 2^(t+1) * ((a / 2^t) / 2) + (2^t * ((a / 2^t) % 2) + a % 2^t) := by
    rw [Nat.pow_succ]
    calc a = 2^t * (a / 2^t) + a % 2^t := ha
      _ = 2^t * (2 * ((a / 2^t) / 2) + (a / 2^t) % 2) + a % 2^t := by rw [← hqa]
      _ = 2^t * (2 * ((a / 2^t) / 2)) + 2^t * ((a / 2^t) % 2) + a % 2^t := by rw [Nat.mul_add]
      _ = 2^t * 2 * ((a / 2^t) / 2) + (2^t * ((a / 2^t) % 2) + a % 2^t) := by
            rw [← Nat.mul_assoc, Nat.add_assoc]
  have hb' : b = 2^(t+1) * ((b / 2^t) / 2) + (2^t * ((b / 2^t) % 2) + b % 2^t) := by
    rw [Nat.pow_succ]
    calc b = 2^t * (b / 2^t) + b % 2^t := hb
      _ = 2^t * (2 * ((b / 2^t) / 2) + (b / 2^t) % 2) + b % 2^t := by rw [← hqb]
      _ = 2^t * (2 * ((b / 2^t) / 2)) + 2^t * ((b / 2^t) % 2) + b % 2^t := by rw [Nat.mul_add]
      _ = 2^t * 2 * ((b / 2^t) / 2) + (2^t * ((b / 2^t) % 2) + b % 2^t) := by
            rw [← Nat.mul_assoc, Nat.add_assoc]
  rw [ha', hb', Nat.mul_add_mod, Nat.mul_add_mod, hmod, hbit]

/-- Cycle 38–40 Uniqueness Theorem: if two odd integers `M1, M2` satisfy
    `bit (3^t * M) t = 0` for all `1 ≤ t ≤ N`, then `M1 ≡ M2 (mod 2^(N+1))`. -/
theorem survivor_prefix_unique (M1 M2 N : Nat)
    (hodd1 : M1 % 2 = 1) (hodd2 : M2 % 2 = 1)
    (hbit1 : ∀ t, 1 ≤ t → t ≤ N → bit (3^t * M1) t = 0)
    (hbit2 : ∀ t, 1 ≤ t → t ≤ N → bit (3^t * M2) t = 0) :
    M1 % 2^(N+1) = M2 % 2^(N+1) := by
  induction N with
  | zero => simpa using hodd1.trans hodd2.symm
  | succ N ih =>
    have hprev : M1 % 2^(N+1) = M2 % 2^(N+1) :=
      ih (fun t h1 h2 => hbit1 t h1 (Nat.le_succ_of_le h2))
         (fun t h1 h2 => hbit2 t h1 (Nat.le_succ_of_le h2))
    have hb1 : bit (3^(N+1) * M1) (N+1) = 0 := hbit1 (N+1) (Nat.succ_pos N) (Nat.le_refl _)
    have hb2 : bit (3^(N+1) * M2) (N+1) = 0 := hbit2 (N+1) (Nat.succ_pos N) (Nat.le_refl _)
    rw [bit_pow_three_mul] at hb1 hb2
    rw [hprev] at hb1
    have hdiv_mod : (M1 / 2^(N+1)) % 2 = (M2 / 2^(N+1)) % 2 := by omega
    exact mod_pow_two_succ_eq hprev hdiv_mod

/-- Corollary: two odd survivor prefixes also agree on `3^N * M % 2^(N+1)`. -/
theorem survivor_state_unique (M1 M2 N : Nat)
    (hodd1 : M1 % 2 = 1) (hodd2 : M2 % 2 = 1)
    (hbit1 : ∀ t, 1 ≤ t → t ≤ N → bit (3^t * M1) t = 0)
    (hbit2 : ∀ t, 1 ≤ t → t ≤ N → bit (3^t * M2) t = 0) :
    3^N * M1 % 2^(N+1) = 3^N * M2 % 2^(N+1) :=
  (mul_pow_three_mod_eq_iff M1 M2 N).mpr (survivor_prefix_unique M1 M2 N hodd1 hodd2 hbit1 hbit2)

-- ============================================================================
-- 2. Cycle 42 — Exact Decoder Branching Bound
-- ============================================================================

/-- If `U1 = (3 * U0) % B0 + j * B0 < 2 * B0` with `B0 > 0`, then `j ≤ 1`. -/
theorem decoder_branch_bound_two (U0 U1 B0 j : Nat)
    (_hB0 : 0 < B0)
    (hU1 : U1 = (3 * U0) % B0 + j * B0)
    (hlt : U1 < 2 * B0) :
    j ≤ 1 := by
  apply Classical.byContradiction
  intro h
  have hj : 2 ≤ j := by omega
  have hmul : 2 * B0 ≤ j * B0 := Nat.mul_le_mul_right B0 hj
  omega

/-- For `B1 = 2 * B0`, fixing `j % 3` uniquely determines `j` (and thus `U1`). -/
theorem decoder_unique_of_mod3_two (U0 U1 U1' B0 j1 j2 : Nat)
    (hB0 : 0 < B0)
    (hU1 : U1 = (3 * U0) % B0 + j1 * B0) (hlt1 : U1 < 2 * B0)
    (hU1' : U1' = (3 * U0) % B0 + j2 * B0) (hlt2 : U1' < 2 * B0)
    (hmod : j1 % 3 = j2 % 3) :
    j1 = j2 ∧ U1 = U1' := by
  have hj1 : j1 ≤ 1 := decoder_branch_bound_two U0 U1 B0 j1 hB0 hU1 hlt1
  have hj2 : j2 ≤ 1 := decoder_branch_bound_two U0 U1' B0 j2 hB0 hU1' hlt2
  have heq : j1 = j2 := by omega
  exact ⟨heq, by rw [hU1, hU1', heq]⟩

/-- If `U1 = (3 * U0) % B0 + j * B0 < 4 * B0` with `B0 > 0`, then `j ≤ 3`. -/
theorem decoder_branch_bound_four (U0 U1 B0 j : Nat)
    (_hB0 : 0 < B0)
    (hU1 : U1 = (3 * U0) % B0 + j * B0)
    (hlt : U1 < 4 * B0) :
    j ≤ 3 := by
  apply Classical.byContradiction
  intro h
  have hj : 4 ≤ j := by omega
  have hmul : 4 * B0 ≤ j * B0 := Nat.mul_le_mul_right B0 hj
  omega

/-- For `B1 = 4 * B0`, two distinct `j1, j2 ≤ 3` with `j1 % 3 = j2 % 3` must be `{0, 3}`. -/
theorem decoder_pair_of_mod3_four (j1 j2 : Nat)
    (hj1 : j1 ≤ 3) (hj2 : j2 ≤ 3)
    (hmod : j1 % 3 = j2 % 3)
    (hne : j1 ≠ j2) :
    (j1 = 0 ∧ j2 = 3) ∨ (j1 = 3 ∧ j2 = 0) := by
  omega

-- ============================================================================
-- 3. Local 96-L Track 1 — Cumulative Carry Decomposition & Step-by-Step Carry
-- ============================================================================

/-- Cumulative carry quotient decomposition. -/
theorem cumulative_carry_div (t M Flow Fhigh : Nat)
    (h : 3^t * M = Flow + 2^t * Fhigh) :
    3^t * M / 2^t = Flow / 2^t + Fhigh := by
  rw [h, Nat.add_mul_div_left _ _ (pow_two_pos t)]

/-- Cumulative carry bit decomposition. -/
theorem cumulative_carry_bit (t M Flow Fhigh : Nat)
    (h : 3^t * M = Flow + 2^t * Fhigh) :
    bit (3^t * M) t = (Flow / 2^t + Fhigh) % 2 := by
  unfold bit
  rw [cumulative_carry_div t M Flow Fhigh h]

/-- Helper: splitting `X % 2^(t+1)` into its lower `t` bits and bit `t`. -/
private theorem mod_pow_two_succ_eq_add_bit (X t : Nat) :
    X % 2^(t+1) = X % 2^t + bit X t * 2^t := by
  unfold bit
  have hX : X = 2^t * (X / 2^t) + X % 2^t := (Nat.div_add_mod X (2^t)).symm
  have hq : X / 2^t = 2 * ((X / 2^t) / 2) + (X / 2^t) % 2 := (Nat.div_add_mod (X / 2^t) 2).symm
  have hX' : X = 2^(t+1) * ((X / 2^t) / 2) + (X % 2^t + (X / 2^t) % 2 * 2^t) := by
    rw [Nat.pow_succ]
    calc X = 2^t * (X / 2^t) + X % 2^t := hX
      _ = 2^t * (2 * ((X / 2^t) / 2) + (X / 2^t) % 2) + X % 2^t := by rw [← hq]
      _ = 2^t * 2 * ((X / 2^t) / 2) + (X % 2^t + (X / 2^t) % 2 * 2^t) := by
            rw [Nat.mul_add, ← Nat.mul_assoc]
            have hc : 2^t * ((X / 2^t) % 2) = (X / 2^t) % 2 * 2^t := Nat.mul_comm _ _
            rw [hc]
            omega
  have hlt : X % 2^t + (X / 2^t) % 2 * 2^t < 2^(t+1) := by
    have h1 : X % 2^t < 2^t := Nat.mod_lt X (pow_two_pos t)
    have h2 : (X / 2^t) % 2 ≤ 1 := by omega
    have h3 : (X / 2^t) % 2 * 2^t ≤ 2^t := by
      calc (X / 2^t) % 2 * 2^t ≤ 1 * 2^t := Nat.mul_le_mul_right _ h2
        _ = 2^t := Nat.one_mul _
    rw [Nat.pow_succ]
    omega
  conv => lhs; rw [hX', Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Helper: `(2 * X) % 2^(t+1) = 2 * (X % 2^t)`. -/
private theorem two_mul_mod_pow_two_succ (X t : Nat) :
    (2 * X) % 2^(t+1) = 2 * (X % 2^t) := by
  have h : 2^(t+1) = 2 * 2^t := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h, Nat.mul_mod_mul_left]

/-- Exact carry entering bit `t+1` in the addition `X + 2 * X`. -/
theorem step_carry_exact (X t : Nat) :
    ((X % 2^(t+1)) + (2 * X) % 2^(t+1)) / 2^(t+1) =
    (3 * (X % 2^t) + bit X t * 2^t) / 2^(t+1) := by
  rw [mod_pow_two_succ_eq_add_bit X t, two_mul_mod_pow_two_succ X t]
  have h : X % 2^t + bit X t * 2^t + 2 * (X % 2^t) = 3 * (X % 2^t) + bit X t * 2^t := by omega
  rw [h]

/-- When `bit X t = 0`, the carry entering bit `t+1` in `X + 2 * X` simplifies to
    `(3 * (X % 2^t)) / 2^(t+1)` and is at most `1`. -/
theorem step_carry_bit_zero (X t : Nat) (h0 : bit X t = 0) :
    ((X % 2^(t+1)) + (2 * X) % 2^(t+1)) / 2^(t+1) = (3 * (X % 2^t)) / 2^(t+1) ∧
    ((X % 2^(t+1)) + (2 * X) % 2^(t+1)) / 2^(t+1) ≤ 1 := by
  rw [step_carry_exact X t, h0, Nat.zero_mul, Nat.add_zero]
  refine ⟨rfl, ?_⟩
  have hlt : X % 2^t < 2^t := Nat.mod_lt X (pow_two_pos t)
  have h3lt : 3 * (X % 2^t) < 2 * 2^(t+1) := by
    rw [Nat.pow_succ]
    omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (pow_two_pos (t+1))).mpr (by simpa [Nat.mul_comm] using h3lt))

/-- When two consecutive bits `t` and `t+1` of `X` are `0`, the carry entering bit `t+2`
    in `X + 2 * X` is exactly `0`. -/
theorem step_carry_double_zero (X t : Nat)
    (h0 : bit X t = 0) (h1 : bit X (t+1) = 0) :
    ((X % 2^(t+2)) + (2 * X) % 2^(t+2)) / 2^(t+2) = 0 := by
  rw [(step_carry_bit_zero X (t+1) h1).1]
  have hmod : X % 2^(t+1) = X % 2^t := by
    rw [mod_pow_two_succ_eq_add_bit X t, h0, Nat.zero_mul, Nat.add_zero]
  rw [hmod]
  have hlt : X % 2^t < 2^t := Nat.mod_lt X (pow_two_pos t)
  have h3lt : 3 * (X % 2^t) < 2^(t+2) := by
    rw [Nat.pow_succ, Nat.pow_succ]
    omega
  exact Nat.div_eq_of_lt h3lt

/-- When `bit X t = 0`, bit `t+1` of `3 * X` is `bit X (t+1)` XOR the step carry. -/
theorem bit_three_mul_of_bit_zero (X t : Nat) (h0 : bit X t = 0) :
    bit (3 * X) (t+1) = (bit X (t+1) + (3 * (X % 2^t)) / 2^(t+1)) % 2 := by
  unfold bit
  have hX : X = 2^(t+1) * (X / 2^(t+1)) + X % 2^(t+1) := (Nat.div_add_mod X (2^(t+1))).symm
  have hmod : X % 2^(t+1) = X % 2^t := by
    rw [mod_pow_two_succ_eq_add_bit X t, h0, Nat.zero_mul, Nat.add_zero]
  have h3X : 3 * X = 3 * (X % 2^t) + 2^(t+1) * (3 * (X / 2^(t+1))) := by
    calc 3 * X
        = 3 * (2^(t+1) * (X / 2^(t+1)) + X % 2^t) := by rw [← hmod, ← hX]
      _ = 3 * (2^(t+1) * (X / 2^(t+1))) + 3 * (X % 2^t) := Nat.mul_add _ _ _
      _ = 2^(t+1) * (3 * (X / 2^(t+1))) + 3 * (X % 2^t) := by
            congr 1; rw [← Nat.mul_assoc, Nat.mul_comm 3 (2^(t+1)), Nat.mul_assoc]
      _ = 3 * (X % 2^t) + 2^(t+1) * (3 * (X / 2^(t+1))) := Nat.add_comm _ _
  rw [h3X, Nat.add_mul_div_left _ _ (pow_two_pos (t+1))]
  omega

-- ============================================================================
-- 4. Local 96-L Theorem B — Exact Shift-Difference Identity
-- ============================================================================

/-- Weighted carry sum `Vseq d s q`. -/
def Vseq (d : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => 3 * Vseq d s q + d (s + q + 1) * 2^q

/-- Exact `Nat` identity for the canonical greedy orbit `r` satisfying
    `r (n + 1) + d (n + 1) * 2^(n + 1) = 3 * r n`. -/
theorem shift_diff_nat (r d : Nat → Nat)
    (hrec : ∀ n, r (n + 1) + d (n + 1) * 2^(n + 1) = 3 * r n)
    (s q : Nat) :
    r (s + q) + 2^(s + 1) * Vseq d s q = 3^q * r s := by
  induction q with
  | zero => simp [Vseq]
  | succ q ih =>
    have hr : r (s + q + 1) + d (s + q + 1) * 2^(s + q + 1) = 3 * r (s + q) := hrec (s + q)
    have hpow : 2^(s + q + 1) = 2^(s + 1) * 2^q := by
      have hidx : s + q + 1 = (s + 1) + q := by omega
      rw [hidx, Nat.pow_add]
    have h3 : 3 * (r (s + q) + 2^(s + 1) * Vseq d s q) = 3^(q + 1) * r s := by
      rw [ih, Nat.pow_succ, Nat.mul_comm (3^q) 3, Nat.mul_assoc]
    calc r (s + (q + 1)) + 2^(s + 1) * Vseq d s (q + 1)
        = r (s + q + 1) + 2^(s + 1) * (3 * Vseq d s q + d (s + q + 1) * 2^q) := rfl
      _ = r (s + q + 1) + (2^(s + 1) * (3 * Vseq d s q) + 2^(s + 1) * (d (s + q + 1) * 2^q)) := by
            rw [Nat.mul_add]
      _ = (r (s + q + 1) + d (s + q + 1) * 2^(s + q + 1)) + 3 * (2^(s + 1) * Vseq d s q) := by
            rw [hpow]
            have h1 : 2^(s + 1) * (d (s + q + 1) * 2^q) = d (s + q + 1) * (2^(s + 1) * 2^q) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2^(s+1)) (d (s+q+1)), Nat.mul_assoc]
            have h2 : 2^(s + 1) * (3 * Vseq d s q) = 3 * (2^(s + 1) * Vseq d s q) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2^(s+1)) 3, Nat.mul_assoc]
            omega
      _ = 3 * r (s + q) + 3 * (2^(s + 1) * Vseq d s q) := by rw [hr]
      _ = 3 * (r (s + q) + 2^(s + 1) * Vseq d s q) := (Nat.mul_add 3 _ _).symm
      _ = 3^(q + 1) * r s := h3

/-- Local 96-L Theorem B over `Int`: Exact Shift-Difference Identity. -/
theorem shift_diff_int (r d : Nat → Nat)
    (hrec : ∀ n, r (n + 1) + d (n + 1) * 2^(n + 1) = 3 * r n)
    (s q : Nat) :
    (r (s + q) : Int) - (2 : Int)^q * (r s : Int) =
    ((3 : Int)^q - (2 : Int)^q) * (r s : Int) - (2 : Int)^(s + 1) * (Vseq d s q : Int) := by
  have hnat := shift_diff_nat r d hrec s q
  have hint : (r (s + q) : Int) + (2 : Int)^(s + 1) * (Vseq d s q : Int) = (3 : Int)^q * (r s : Int) := by
    exact_mod_cast hnat
  have hsub : ((3 : Int)^q - (2 : Int)^q) * (r s : Int) = (3 : Int)^q * (r s : Int) - (2 : Int)^q * (r s : Int) :=
    Int.sub_mul _ _ _
  rw [hsub]
  omega

-- ============================================================================
-- 5. Seam 3.2 — Repeat-Quotient Coupling (over Int)
-- ============================================================================

/-- If `K` satisfies matching digit steps on `[s, s+k)` and `[t, t+k)`,
    then `2^k * (K (t + k) - K (s + k)) = 3^k * (K t - K s)`. -/
theorem repeat_quotient_coupling_eq (K d : Nat → Int) (s t k : Nat)
    (hKs : ∀ j, j < k → 2 * K (s + j + 1) = 3 * K (s + j) + d (s + j + 1))
    (hKt : ∀ j, j < k → 2 * K (t + j + 1) = 3 * K (t + j) + d (t + j + 1))
    (hd : ∀ j, j < k → d (s + j + 1) = d (t + j + 1)) :
    (2 : Int)^k * (K (t + k) - K (s + k)) = (3 : Int)^k * (K t - K s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih
      (fun j hj => hKs j (Nat.lt_succ_of_lt hj))
      (fun j hj => hKt j (Nat.lt_succ_of_lt hj))
      (fun j hj => hd j (Nat.lt_succ_of_lt hj))
    have hs := hKs k (Nat.lt_succ_self k)
    have ht := hKt k (Nat.lt_succ_self k)
    have hdk := hd k (Nat.lt_succ_self k)
    have hstep : 2 * (K (t + k + 1) - K (s + k + 1)) = 3 * (K (t + k) - K (s + k)) := by
      omega
    calc (2 : Int)^(k + 1) * (K (t + (k + 1)) - K (s + (k + 1)))
        = (2 : Int)^k * (2 * (K (t + k + 1) - K (s + k + 1))) := by
            rw [Int.pow_succ, Int.mul_assoc]
            rfl
      _ = (2 : Int)^k * (3 * (K (t + k) - K (s + k))) := by rw [hstep]
      _ = 3 * ((2 : Int)^k * (K (t + k) - K (s + k))) := by
            rw [← Int.mul_assoc, Int.mul_comm ((2 : Int)^k) 3, Int.mul_assoc]
      _ = 3 * ((3 : Int)^k * (K t - K s)) := by rw [hprev]
      _ = (3 : Int)^(k + 1) * (K t - K s) := by
            rw [← Int.mul_assoc, Int.mul_comm 3 ((3 : Int)^k), ← Int.pow_succ]

/-- Helper: integer coprimality cancellation for powers of `2` and `3`. -/
private theorem int_pow_two_dvd_of_dvd_mul_pow_three (k : Nat) (x : Int)
    (h : (2 : Int)^k ∣ (3 : Int)^k * x) :
    (2 : Int)^k ∣ x := by
  rcases h with ⟨y, hy⟩
  have habs : (2^k) * y.natAbs = (3^k) * x.natAbs := by
    have h1 := congrArg Int.natAbs hy
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
    exact h1.symm
  have hdvd_nat : 2^k ∣ 3^k * x.natAbs := ⟨y.natAbs, habs.symm⟩
  have hcop : Nat.Coprime (2^k) (3^k) := gcd_pow_two_three k k
  have hdx : 2^k ∣ x.natAbs := hcop.dvd_of_dvd_mul_left hdvd_nat
  rcases hdx with ⟨q, hq⟩
  cases x with
  | ofNat n =>
    refine ⟨(q : Int), ?_⟩
    have hq' : n = 2^k * q := hq
    show (n : Int) = (2 : Int)^k * (q : Int)
    exact_mod_cast hq'
  | negSucc n =>
    refine ⟨-((q : Int)), ?_⟩
    simp only [Int.natAbs_negSucc] at hq
    have hcast : ((n + 1 : Nat) : Int) = (2 : Int)^k * (q : Int) := by exact_mod_cast hq
    have hneg : Int.negSucc n = -(((n + 1 : Nat) : Int)) := rfl
    rw [hneg, hcast, Int.mul_neg]

/-- Seam 3.2: existence of integer `Q` coupling the repeat quotients. -/
theorem repeat_quotient_coupling (K d : Nat → Int) (s t k : Nat)
    (hKs : ∀ j, j < k → 2 * K (s + j + 1) = 3 * K (s + j) + d (s + j + 1))
    (hKt : ∀ j, j < k → 2 * K (t + j + 1) = 3 * K (t + j) + d (t + j + 1))
    (hd : ∀ j, j < k → d (s + j + 1) = d (t + j + 1)) :
    ∃ Q : Int, K t - K s = (2 : Int)^k * Q ∧ K (t + k) - K (s + k) = (3 : Int)^k * Q := by
  have heq := repeat_quotient_coupling_eq K d s t k hKs hKt hd
  have hdvd : (2 : Int)^k ∣ (3 : Int)^k * (K t - K s) := ⟨K (t + k) - K (s + k), heq.symm⟩
  rcases int_pow_two_dvd_of_dvd_mul_pow_three k (K t - K s) hdvd with ⟨Q, hQ⟩
  refine ⟨Q, hQ, ?_⟩
  have hmul : (2 : Int)^k * (K (t + k) - K (s + k)) = (2 : Int)^k * ((3 : Int)^k * Q) := by
    rw [heq, hQ, ← Int.mul_assoc, Int.mul_comm ((3 : Int)^k) ((2 : Int)^k), Int.mul_assoc]
  have hne : (2 : Int)^k ≠ 0 := by
    intro hz
    have h0 : (2^k : Nat) = 0 := by exact_mod_cast hz
    exact absurd h0 (Nat.ne_of_gt (pow_two_pos k))
  exact Int.eq_of_mul_eq_mul_left hne hmul

/-- Seam 3.2 combined orbit equation. -/
theorem repeat_quotient_orbit_coupling (K r : Nat → Int) (M Q : Int) (s t k : Nat)
    (hst : s ≤ t)
    (ht : (2 : Int)^(t + 1) * K t + r t = (3 : Int)^t * M)
    (hs : (2 : Int)^(s + 1) * K s + r s = (3 : Int)^s * M)
    (hQ : K t - K s = (2 : Int)^k * Q) :
    (2 : Int)^(t + k + 1) * Q + (r t - (2 : Int)^(t - s) * r s) =
    (3 : Int)^s * ((3 : Int)^(t - s) - (2 : Int)^(t - s)) * M := by
  have hpow2 : (2 : Int)^(t + 1) = (2 : Int)^(t - s) * (2 : Int)^(s + 1) := by
    have hidx : t + 1 = (t - s) + (s + 1) := by omega
    rw [hidx, Int.pow_add]
  have hpow3 : (3 : Int)^t = (3 : Int)^s * (3 : Int)^(t - s) := by
    have hidx : t = s + (t - s) := by omega
    conv => lhs; rw [hidx]
    rw [Int.pow_add]
  have hs_scaled : (2 : Int)^(t + 1) * K s + (2 : Int)^(t - s) * r s =
      (2 : Int)^(t - s) * (3 : Int)^s * M := by
    calc (2 : Int)^(t + 1) * K s + (2 : Int)^(t - s) * r s
        = (2 : Int)^(t - s) * ((2 : Int)^(s + 1) * K s + r s) := by
            rw [Int.mul_add, hpow2, Int.mul_assoc]
      _ = (2 : Int)^(t - s) * ((3 : Int)^s * M) := by rw [hs]
      _ = (2 : Int)^(t - s) * (3 : Int)^s * M := (Int.mul_assoc _ _ _).symm
  have hdiff : (2 : Int)^(t + 1) * (K t - K s) + (r t - (2 : Int)^(t - s) * r s) =
      (3 : Int)^s * ((3 : Int)^(t - s) - (2 : Int)^(t - s)) * M := by
    have hlhs : (2 : Int)^(t + 1) * (K t - K s) = (2 : Int)^(t + 1) * K t - (2 : Int)^(t + 1) * K s :=
      Int.mul_sub _ _ _
    have hrhs : (3 : Int)^s * ((3 : Int)^(t - s) - (2 : Int)^(t - s)) * M =
        (3 : Int)^t * M - (2 : Int)^(t - s) * (3 : Int)^s * M := by
      rw [Int.mul_sub, Int.sub_mul, ← hpow3]
      congr 1
      rw [Int.mul_comm ((3 : Int)^s) ((2 : Int)^(t - s))]
    rw [hlhs, hrhs]
    omega
  have hQpow : (2 : Int)^(t + 1) * ((2 : Int)^k * Q) = (2 : Int)^(t + k + 1) * Q := by
    rw [← Int.mul_assoc, ← Int.pow_add]
    have hidx : t + 1 + k = t + k + 1 := by omega
    rw [hidx]
  rw [hQ, hQpow] at hdiff
  exact hdiff

-- ============================================================================
-- 6. Seam 4.1 — 0-Run Carry Lock (over Nat)
-- ============================================================================

/-- Seam 4 dual orbit `W e n`. -/
def Wseq (d : Nat → Nat) (e : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let w := Wseq d e n
    let dn := d (e + n + 1)
    let cn := (w + dn) % 2
    (3 * w + dn + cn * 3^(n + 1)) / 2

/-- Seam 4 carry digit `c e n` (`c e 0 = 0`). -/
def cseq (d : Nat → Nat) (e : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (Wseq d e n + d (e + n + 1)) % 2

/-- Accumulated carry sum `Csum e n L = ∑_{j=0}^{L-1} c e (n+j+1) * 2^j`. -/
def Csum (d : Nat → Nat) (e n : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => Csum d e n L + cseq d e (n + L + 1) * 2^L

/-- The numerator in `Wseq` is always even, giving the exact linear step relation. -/
theorem two_mul_Wseq_succ (d : Nat → Nat) (e n : Nat) :
    2 * Wseq d e (n + 1) =
    3 * Wseq d e n + d (e + n + 1) + cseq d e (n + 1) * 3^(n + 1) := by
  simp only [Wseq, cseq]
  have hodd : 3^(n + 1) % 2 = 1 := pow_three_odd (n + 1)
  have hmod_mul : ((Wseq d e n + d (e + n + 1)) % 2 * 3^(n + 1)) % 2 =
      (Wseq d e n + d (e + n + 1)) % 2 := by
    rw [Nat.mul_mod, hodd, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]
  have heven : (3 * Wseq d e n + d (e + n + 1) +
      (Wseq d e n + d (e + n + 1)) % 2 * 3^(n + 1)) % 2 = 0 := by
    omega
  omega

/-- Seam 4.1: `0`-Run Carry Lock identity. -/
theorem zero_run_carry_lock (d : Nat → Nat) (e n L : Nat)
    (hzero : ∀ j, j < L → d (e + n + j + 1) = 0) :
    2^L * Wseq d e (n + L) = 3^L * (Wseq d e n + 3^n * Csum d e n L) := by
  induction L with
  | zero => simp [Csum]
  | succ L ih =>
    have hprev := ih (fun j hj => hzero j (Nat.lt_succ_of_lt hj))
    have hdn : d (e + (n + L) + 1) = 0 := by
      have hidx : e + (n + L) + 1 = e + n + L + 1 := by omega
      rw [hidx]
      exact hzero L (Nat.lt_succ_self L)
    have hstep := two_mul_Wseq_succ d e (n + L)
    rw [hdn, Nat.add_zero] at hstep
    have hpow3 : 3^(n + L + 1) = 3^(L + 1) * 3^n := by
      have hidx : n + L + 1 = (L + 1) + n := by omega
      rw [hidx, Nat.pow_add]
    calc 2^(L + 1) * Wseq d e (n + (L + 1))
        = 2^L * (2 * Wseq d e (n + L + 1)) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
            rfl
      _ = 2^L * (3 * Wseq d e (n + L) + cseq d e (n + L + 1) * 3^(n + L + 1)) := by
            rw [hstep, Nat.add_zero]
      _ = 3 * (2^L * Wseq d e (n + L)) + 2^L * (cseq d e (n + L + 1) * 3^(n + L + 1)) := by
            rw [Nat.mul_add]
            congr 1
            rw [← Nat.mul_assoc, Nat.mul_comm (2^L) 3, Nat.mul_assoc]
      _ = 3 * (3^L * (Wseq d e n + 3^n * Csum d e n L)) +
          3^(L + 1) * 3^n * (cseq d e (n + L + 1) * 2^L) := by
            rw [hprev, hpow3]
            congr 1
            ac_rfl
      _ = 3^(L + 1) * (Wseq d e n + 3^n * Csum d e n L) +
          3^(L + 1) * (3^n * (cseq d e (n + L + 1) * 2^L)) := by
            rw [← Nat.mul_assoc 3 (3^L), Nat.mul_comm 3 (3^L), ← Nat.pow_succ]
            rw [Nat.mul_assoc (3^(L + 1)) (3^n)]
      _ = 3^(L + 1) * (Wseq d e n + 3^n * (Csum d e n L + cseq d e (n + L + 1) * 2^L)) := by
            rw [← Nat.mul_add]
            congr 1
            rw [Nat.mul_add]
            omega
      _ = 3^(L + 1) * (Wseq d e n + 3^n * Csum d e n (L + 1)) := rfl

/-- Corollary: `2^L ∣ Wseq d e n + 3^n * Csum d e n L` along any `0`-run of length `L`. -/
theorem zero_run_carry_dvd (d : Nat → Nat) (e n L : Nat)
    (hzero : ∀ j, j < L → d (e + n + j + 1) = 0) :
    2^L ∣ (Wseq d e n + 3^n * Csum d e n L) := by
  have hlock := zero_run_carry_lock d e n L hzero
  have hdvd : 2^L ∣ 3^L * (Wseq d e n + 3^n * Csum d e n L) := ⟨Wseq d e (n + L), hlock.symm⟩
  have hcop : Nat.Coprime (2^L) (3^L) := gcd_pow_two_three L L
  exact hcop.dvd_of_dvd_mul_left hdvd

end BridgeA

-- Axiom audit
#print axioms BridgeA.mod_eq_of_mul_pow_three_mod_eq
#print axioms BridgeA.mul_pow_three_mod_eq_iff
#print axioms BridgeA.survivor_prefix_unique
#print axioms BridgeA.survivor_state_unique
#print axioms BridgeA.decoder_branch_bound_two
#print axioms BridgeA.decoder_unique_of_mod3_two
#print axioms BridgeA.decoder_branch_bound_four
#print axioms BridgeA.decoder_pair_of_mod3_four
#print axioms BridgeA.cumulative_carry_div
#print axioms BridgeA.cumulative_carry_bit
#print axioms BridgeA.step_carry_exact
#print axioms BridgeA.step_carry_bit_zero
#print axioms BridgeA.step_carry_double_zero
#print axioms BridgeA.bit_three_mul_of_bit_zero
#print axioms BridgeA.shift_diff_nat
#print axioms BridgeA.shift_diff_int
#print axioms BridgeA.repeat_quotient_coupling_eq
#print axioms BridgeA.repeat_quotient_coupling
#print axioms BridgeA.repeat_quotient_orbit_coupling
#print axioms BridgeA.two_mul_Wseq_succ
#print axioms BridgeA.zero_run_carry_lock
#print axioms BridgeA.zero_run_carry_dvd
