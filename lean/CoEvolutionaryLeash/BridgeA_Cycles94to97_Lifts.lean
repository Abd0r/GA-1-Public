/-!
# Bridge A of GA-1: Cycles 94–97 Lifts and Phase 2 Theorem C1

Standalone pure Lean 4 formalization (no Mathlib, no `lake`, no `sorry`,
no custom axioms, no `native_decide`).

Sections:
1. Local 94-L Track 1: Quotient–Remainder Split, Base-3 Digit-Sum Parity,
   and Unit-Defect Chain.
2. Local 95-L Track 2: Floor Collision Transfer and coprime divisibility.
3. Local 97-L Track 1: Exact LTE Dyadic-Shift Recurrence.
4. Phase 2 Theorem C1 (1)–(4).
-/

namespace BridgeA_Cycles94to97_Lifts

/-! ## Section 1: Local 94-L Track 1 — Quotient–Remainder Split & Base-3 Digit-Sum Parity -/

/-- Quotient–remainder split recurrence (over `Int`). -/
theorem quotient_remainder_split
    (n : Nat) (k1 k2 m0 m1 Q0 Q1 δ c : Int)
    (h1 : k1 = (3 : Int) ^ n * m0 + Q0)
    (h2 : k2 = (3 : Int) ^ (n + 1) * m1 + Q1)
    (h3 : 2 * k2 = 3 * k1 + δ)
    (h4 : 2 * Q1 = 3 * Q0 + δ + c * (3 : Int) ^ (n + 1)) :
    m0 = 2 * m1 + c := by
  have hp_pos : (0 : Int) < (3 : Int) ^ (n + 1) := by
    clear h1 h2 h3 h4
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Int.pow_succ]
      exact Int.mul_pos ih (by decide)
  have hp_ne : (3 : Int) ^ (n + 1) ≠ 0 := by omega
  have hpow : (3 : Int) * (3 : Int) ^ n = (3 : Int) ^ (n + 1) := by
    rw [Int.pow_succ, Int.mul_comm]
  have hmul : (3 : Int) ^ (n + 1) * m0 = (3 : Int) ^ (n + 1) * (2 * m1 + c) := by
    have hsub : 2 * ((3 : Int) ^ (n + 1) * m1 + Q1) = 3 * ((3 : Int) ^ n * m0 + Q0) + δ := by
      rw [← h1, ← h2]
      exact h3
    calc
      (3 : Int) ^ (n + 1) * m0
        = 3 * ((3 : Int) ^ n * m0) := by rw [← Int.mul_assoc, hpow]
      _ = 2 * ((3 : Int) ^ (n + 1) * m1) + (2 * Q1 - 3 * Q0 - δ) := by omega
      _ = 2 * ((3 : Int) ^ (n + 1) * m1) + c * (3 : Int) ^ (n + 1) := by omega
      _ = (3 : Int) ^ (n + 1) * (2 * m1) + (3 : Int) ^ (n + 1) * c := by
            rw [Int.mul_left_comm 2, Int.mul_comm c]
      _ = (3 : Int) ^ (n + 1) * (2 * m1 + c) := by rw [← Int.mul_add]
  exact Int.eq_of_mul_eq_mul_left hp_ne hmul

private theorem three_pow_mod_two_int (k : Nat) : (3 : Int) ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have : (3 : Int) ^ (k + 1) = (3 : Int) ^ k * 3 := rfl
    rw [this]
    omega

/-- Parity determination of the carry bit `c` in the quotient–remainder split. -/
theorem quotient_remainder_carry_parity
    (n : Nat) (Q0 Q1 δ c : Int)
    (_hδ : δ = 0 ∨ δ = 1)
    (hc : c = 0 ∨ c = 1)
    (h4 : 2 * Q1 = 3 * Q0 + δ + c * (3 : Int) ^ (n + 1)) :
    c = (Q0 + δ) % 2 := by
  have hp : (3 : Int) ^ (n + 1) % 2 = 1 := three_pow_mod_two_int (n + 1)
  have hmul : (c * (3 : Int) ^ (n + 1)) % 2 = c % 2 := by
    rw [Int.mul_emod, hp]
    omega
  rcases hc with rfl | rfl <;> omega

/-- Combined local 94-L Track 1 quotient–remainder split theorem. -/
theorem local94L_qr_split
    (n : Nat) (k1 k2 m0 m1 Q0 Q1 δ c : Int)
    (hδ : δ = 0 ∨ δ = 1)
    (hc : c = 0 ∨ c = 1)
    (h1 : k1 = (3 : Int) ^ n * m0 + Q0)
    (h2 : k2 = (3 : Int) ^ (n + 1) * m1 + Q1)
    (h3 : 2 * k2 = 3 * k1 + δ)
    (h4 : 2 * Q1 = 3 * Q0 + δ + c * (3 : Int) ^ (n + 1)) :
    m0 = 2 * m1 + c ∧ c = (Q0 + δ) % 2 :=
  ⟨quotient_remainder_split n k1 k2 m0 m1 Q0 Q1 δ c h1 h2 h3 h4,
   quotient_remainder_carry_parity n Q0 Q1 δ c hδ hc h4⟩

/-- Base-3 digit sum. -/
def s3 (n : Nat) : Nat :=
  if h : n = 0 then 0
  else n % 3 + s3 (n / 3)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

/-- The base-3 digit sum preserves parity modulo 2. -/
theorem s3_mod_2 : ∀ n : Nat, s3 n % 2 = n % 2
  | 0 => by unfold s3; decide
  | n + 1 => by
    have hlt : (n + 1) / 3 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
    have ih : s3 ((n + 1) / 3) % 2 = ((n + 1) / 3) % 2 := s3_mod_2 ((n + 1) / 3)
    rw [s3]
    simp only [Nat.succ_ne_zero, ↓reduceDIte]
    omega
termination_by n => n

private theorem pow_pos_int (a : Int) (ha : 0 < a) (k : Nat) : (0 : Int) < a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih ha

private theorem pow_ge_one_int (a : Int) (ha : 1 ≤ a) (k : Nat) : (1 : Int) ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_le_mul ih ha (by decide) (by omega)

/-- Unit-defect chain modular residues: from `2^g2 * u2 - 3^g1 * u1 = 1` with `g1, g2 ≥ 1`. -/
theorem unit_defect_chain
    (g1 g2 : Nat) (u1 u2 : Int)
    (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2)
    (h : (2 : Int) ^ g2 * u2 - (3 : Int) ^ g1 * u1 = 1) :
    ((2 : Int) ^ g2 * u2) % ((3 : Int) ^ g1) = 1 ∧
    ((3 : Int) ^ g1 * u1) % ((2 : Int) ^ g2) = (2 : Int) ^ g2 - 1 := by
  have h3gt : (1 : Int) < (3 : Int) ^ g1 := by
    have h1 : (3 : Int) ^ 1 ≤ (3 : Int) ^ g1 := by
      cases g1 with
      | zero => omega
      | succ k =>
        rw [Int.pow_succ]
        have := pow_ge_one_int 3 (by decide) k
        omega
    omega
  have h2gt : (1 : Int) < (2 : Int) ^ g2 := by
    have h1 : (2 : Int) ^ 1 ≤ (2 : Int) ^ g2 := by
      cases g2 with
      | zero => omega
      | succ k =>
        rw [Int.pow_succ]
        have := pow_ge_one_int 2 (by decide) k
        omega
    omega
  constructor
  · have heq : (2 : Int) ^ g2 * u2 = 1 + (3 : Int) ^ g1 * u1 := by omega
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by decide) h3gt]
  · have heq : (3 : Int) ^ g1 * u1 = ((2 : Int) ^ g2 - 1) + (2 : Int) ^ g2 * (u2 - 1) := by
      rw [Int.mul_sub, Int.mul_one]
      omega
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Direct modular inverse characterization for `9 * u1 ≡ -1 (mod 64)`. -/
theorem unit_defect_g1_eq_2_mod64 (u1 : Int) (h : (9 * u1 + 1) % 64 = 0) :
    u1 % 64 = 7 := by
  omega

/-- Corollary of `unit_defect_chain` at `g1 = 2` and `g2 ≥ 6`. -/
theorem unit_defect_g1_eq_2_of_chain
    (g2 : Nat) (u1 u2 : Int)
    (hg2 : 6 ≤ g2)
    (h : (2 : Int) ^ g2 * u2 - 9 * u1 = 1) :
    u1 % 64 = 7 := by
  have hdvd : (64 : Int) ∣ (2 : Int) ^ g2 := by
    have hsplit : g2 = 6 + (g2 - 6) := by omega
    rw [hsplit, Int.pow_add]
    exact ⟨(2 : Int) ^ (g2 - 6), rfl⟩
  rcases hdvd with ⟨q, hq⟩
  have hmod : (9 * u1 + 1) % 64 = 0 := by
    have heq : 9 * u1 + 1 = 64 * (q * u2) := by
      rw [hq, Int.mul_assoc] at h
      omega
    omega
  exact unit_defect_g1_eq_2_mod64 u1 hmod

/-! ## Section 2: Local 95-L Track 2 — Floor Collision Transfer -/

/-- Exact scaling relation induced by matching defect sequences `e (s + j) = e (t + j)`. -/
theorem floor_collision_transfer
    (n e : Nat → Int)
    (he : ∀ j : Nat, 2 * n (j + 1) - 3 * n j = e j)
    (s t k : Nat)
    (hmatch : ∀ j : Nat, j < k → e (s + j) = e (t + j)) :
    (2 : Int) ^ k * (n (t + k) - n (s + k)) = (3 : Int) ^ k * (n t - n s) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have ih' := ih (fun j hj => hmatch j (Nat.lt_succ_of_lt hj))
    have hek : e (s + k) = e (t + k) := hmatch k (Nat.lt_succ_self k)
    have htk : 2 * n (t + k + 1) - 3 * n (t + k) = e (t + k) := he (t + k)
    have hsk : 2 * n (s + k + 1) - 3 * n (s + k) = e (s + k) := he (s + k)
    have hstep : 2 * (n (t + (k + 1)) - n (s + (k + 1))) = 3 * (n (t + k) - n (s + k)) := by
      have ha : t + (k + 1) = t + k + 1 := by omega
      have hb : s + (k + 1) = s + k + 1 := by omega
      rw [ha, hb]
      omega
    calc
      (2 : Int) ^ (k + 1) * (n (t + (k + 1)) - n (s + (k + 1)))
        = (2 : Int) ^ k * (2 * (n (t + (k + 1)) - n (s + (k + 1)))) := by
            rw [Int.pow_succ, Int.mul_assoc]
      _ = (2 : Int) ^ k * (3 * (n (t + k) - n (s + k))) := by rw [hstep]
      _ = 3 * ((2 : Int) ^ k * (n (t + k) - n (s + k))) := by
            rw [Int.mul_left_comm]
      _ = 3 * ((3 : Int) ^ k * (n t - n s)) := by rw [ih']
      _ = (3 : Int) ^ (k + 1) * (n t - n s) := by
            rw [← Int.mul_assoc, Int.pow_succ, Int.mul_comm 3 ((3 : Int) ^ k)]

private theorem two_pow_mod_three_nonzero (k : Nat) : (2 : Int) ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

private theorem two_dvd_of_two_dvd_three_pow_mul (k : Nat) (b : Int)
    (h : (2 : Int) ∣ (3 : Int) ^ k * b) : (2 : Int) ∣ b := by
  have hp : (3 : Int) ^ k % 2 = 1 := three_pow_mod_two_int k
  rcases h with ⟨q, hq⟩
  have hbm : b % 2 = 0 := by
    have : ((3 : Int) ^ k * b) % 2 = 0 := by omega
    rw [Int.mul_emod, hp] at this
    omega
  exact Int.dvd_of_emod_eq_zero hbm

private theorem two_pow_dvd_of_dvd_three_pow_mul (j k : Nat) (b : Int)
    (h : (2 : Int) ^ j ∣ (3 : Int) ^ k * b) : (2 : Int) ^ j ∣ b := by
  induction j generalizing b with
  | zero => exact ⟨b, by simp⟩
  | succ j ih =>
    have h2dvd : (2 : Int) ∣ (3 : Int) ^ k * b := by
      rcases h with ⟨q, hq⟩
      refine ⟨(2 : Int) ^ j * q, ?_⟩
      rw [hq, Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]
    rcases two_dvd_of_two_dvd_three_pow_mul k b h2dvd with ⟨b', rfl⟩
    have hred : (2 : Int) ^ j ∣ (3 : Int) ^ k * b' := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hne : (2 : Int) ≠ 0 := by decide
      apply Int.eq_of_mul_eq_mul_left hne
      calc
        2 * ((3 : Int) ^ k * b')
          = (3 : Int) ^ k * (2 * b') := by rw [Int.mul_left_comm]
        _ = (2 : Int) ^ (j + 1) * q := hq
        _ = 2 * ((2 : Int) ^ j * q) := by
              rw [Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]
    rcases ih b' hred with ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]

private theorem three_dvd_of_three_dvd_two_pow_mul (k : Nat) (a : Int)
    (h : (3 : Int) ∣ (2 : Int) ^ k * a) : (3 : Int) ∣ a := by
  have hp : (2 : Int) ^ k % 3 ≠ 0 := two_pow_mod_three_nonzero k
  rcases h with ⟨q, hq⟩
  have ham : a % 3 = 0 := by
    have h0 : ((2 : Int) ^ k * a) % 3 = 0 := by omega
    rw [Int.mul_emod] at h0
    have hcases : (2 : Int) ^ k % 3 = 1 ∨ (2 : Int) ^ k % 3 = 2 := by omega
    rcases hcases with h1 | h2 <;> simp_all <;> omega
  exact Int.dvd_of_emod_eq_zero ham

private theorem three_pow_dvd_of_dvd_two_pow_mul (j k : Nat) (a : Int)
    (h : (3 : Int) ^ j ∣ (2 : Int) ^ k * a) : (3 : Int) ^ j ∣ a := by
  induction j generalizing a with
  | zero => exact ⟨a, by simp⟩
  | succ j ih =>
    have h3dvd : (3 : Int) ∣ (2 : Int) ^ k * a := by
      rcases h with ⟨q, hq⟩
      refine ⟨(3 : Int) ^ j * q, ?_⟩
      rw [hq, Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]
    rcases three_dvd_of_three_dvd_two_pow_mul k a h3dvd with ⟨a', rfl⟩
    have hred : (3 : Int) ^ j ∣ (2 : Int) ^ k * a' := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hne : (3 : Int) ≠ 0 := by decide
      apply Int.eq_of_mul_eq_mul_left hne
      calc
        3 * ((2 : Int) ^ k * a')
          = (2 : Int) ^ k * (3 * a') := by rw [Int.mul_left_comm]
        _ = (3 : Int) ^ (j + 1) * q := hq
        _ = 3 * ((3 : Int) ^ j * q) := by
              rw [Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]
    rcases ih a' hred with ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]

/-- Coprime divisibility corollary for `2^k * a = 3^k * b`. -/
theorem coprime_pow_two_three_dvd (k : Nat) (a b : Int)
    (h : (2 : Int) ^ k * a = (3 : Int) ^ k * b) :
    (2 : Int) ^ k ∣ b ∧ (3 : Int) ^ k ∣ a :=
  ⟨two_pow_dvd_of_dvd_three_pow_mul k k b ⟨a, h.symm⟩,
   three_pow_dvd_of_dvd_two_pow_mul k k a ⟨b, h⟩⟩

/-- Divisibility consequence of floor collision transfer. -/
theorem floor_collision_divisibility
    (n e : Nat → Int)
    (he : ∀ j : Nat, 2 * n (j + 1) - 3 * n j = e j)
    (s t k : Nat)
    (hmatch : ∀ j : Nat, j < k → e (s + j) = e (t + j)) :
    (2 : Int) ^ k ∣ (n t - n s) ∧ (3 : Int) ^ k ∣ (n (t + k) - n (s + k)) :=
  coprime_pow_two_three_dvd k (n (t + k) - n (s + k)) (n t - n s)
    (floor_collision_transfer n e he s t k hmatch)

/-! ## Section 3: Local 97-L Track 1 — Exact LTE Dyadic-Shift Recurrence -/

/-- The 0-indexed odd cofactor sequence for `3^(2^(k+1)) = 1 + lteU k * 2^(k+3)`. -/
def lteU : Nat → Nat
  | 0 => 1
  | k + 1 => lteU k + lteU k * lteU k * 2 ^ (k + 2)

/-- Exact LTE identity `3^(2^(k+1)) = 1 + lteU k * 2^(k+3)` for all `k : Nat`. -/
theorem lte_exact (k : Nat) :
    3 ^ (2 ^ (k + 1)) = 1 + lteU k * 2 ^ (k + 3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hexp : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      omega
    rw [hexp, Nat.pow_add, ih]
    let u := lteU k
    have hp : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by
      rw [Nat.pow_succ]
      omega
    have hp2 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by
      rw [Nat.pow_succ]
      omega
    have hsq :
        (1 + u * 2 ^ (k + 3)) * (1 + u * 2 ^ (k + 3))
          = 1 + (u + u * u * 2 ^ (k + 2)) * 2 ^ (k + 4) := by
      calc
        (1 + u * 2 ^ (k + 3)) * (1 + u * 2 ^ (k + 3))
          = 1 + u * 2 ^ (k + 3) + u * 2 ^ (k + 3)
              + (u * 2 ^ (k + 3)) * (u * 2 ^ (k + 3)) := by
                rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one]
                omega
        _ = 1 + u * (2 * 2 ^ (k + 3))
              + (u * u * (2 ^ (k + 3) * 2 ^ (k + 3))) := by
                have h1 : u * 2 ^ (k + 3) + u * 2 ^ (k + 3) = u * (2 * 2 ^ (k + 3)) := by
                  rw [Nat.two_mul, Nat.mul_add]
                have h2 : (u * 2 ^ (k + 3)) * (u * 2 ^ (k + 3))
                    = u * u * (2 ^ (k + 3) * 2 ^ (k + 3)) := by
                  calc
                    (u * 2 ^ (k + 3)) * (u * 2 ^ (k + 3))
                      = u * (2 ^ (k + 3) * (u * 2 ^ (k + 3))) := by rw [Nat.mul_assoc]
                    _ = u * (u * (2 ^ (k + 3) * 2 ^ (k + 3))) := by
                          rw [Nat.mul_left_comm (2 ^ (k + 3)) u (2 ^ (k + 3))]
                    _ = u * u * (2 ^ (k + 3) * 2 ^ (k + 3)) := by rw [← Nat.mul_assoc]
                omega
        _ = 1 + u * 2 ^ (k + 4)
              + u * u * 2 ^ (k + 2) * 2 ^ (k + 4) := by
                rw [hp, hp2]
                have h3 : u * u * (2 * 2 ^ (k + 2) * (2 * 2 ^ (k + 2)))
                    = u * u * 2 ^ (k + 2) * (2 * (2 * 2 ^ (k + 2))) := by
                  calc
                    u * u * (2 * 2 ^ (k + 2) * (2 * 2 ^ (k + 2)))
                      = u * u * (2 ^ (k + 2) * (2 * (2 * 2 ^ (k + 2)))) := by
                          rw [Nat.mul_comm 2 (2 ^ (k + 2)), Nat.mul_assoc (2 ^ (k + 2)) 2]
                    _ = u * u * 2 ^ (k + 2) * (2 * (2 * 2 ^ (k + 2))) := by
                          rw [← Nat.mul_assoc]
                rw [h3]
        _ = 1 + (u + u * u * 2 ^ (k + 2)) * 2 ^ (k + 4) := by
                rw [Nat.add_mul, Nat.add_assoc]
    simpa [lteU, u] using hsq

/-- `lteU k ≡ 1 (mod 4)` for all `k : Nat`. -/
theorem lteU_mod_4 (k : Nat) : lteU k % 4 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hdvd4 : 4 ∣ 2 ^ (k + 2) := by
      have : 2 ^ (k + 2) = 2 ^ k * 4 := by
        rw [Nat.pow_add]
      exact ⟨2 ^ k, by rw [this, Nat.mul_comm]⟩
    rcases hdvd4 with ⟨q, hq⟩
    simp only [lteU]
    rw [hq, Nat.mul_left_comm (lteU k * lteU k) 4 q]
    omega

/-- In particular, `lteU k` is always odd. -/
theorem lteU_odd (k : Nat) : lteU k % 2 = 1 := by
  have := lteU_mod_4 k
  omega

/-! ## Section 4: Phase 2 Theorem C1 (1)–(4) -/

/-- Binary digit at position `k` of a natural number `n`. -/
def bit (n k : Nat) : Nat := (n / 2 ^ k) % 2

/-- Phase 2 Theorem C1(1): exact quotient recovery and bit extraction. -/
theorem C1_part1
    (t L M K r h u R ρ : Nat)
    (hh : h = t + L + 2)
    (hr : r < 2 ^ (t + 1))
    (hR : R < 2 ^ h)
    (hρ : ρ < 2 ^ (L + 1))
    (hK : 3 ^ t * M = 2 ^ (t + 1) * K + r)
    (hu : 3 ^ t * M = 2 ^ h * u + R)
    (hdecomp : R = 2 ^ (t + 1) * ρ + r) :
    K = 2 ^ (L + 1) * u + ρ ∧ bit K (L + 1) = u % 2 := by
  have _ := hr
  have _ := hR
  have hpow : 2 ^ h = 2 ^ (t + 1) * 2 ^ (L + 1) := by
    rw [hh]
    have hexp : t + L + 2 = (t + 1) + (L + 1) := by omega
    rw [hexp, Nat.pow_add]
  have hpos : 0 < 2 ^ (t + 1) := Nat.pos_of_ne_zero (by
    exact Nat.ne_of_gt (Nat.two_pow_pos (t + 1)))
  have hKeq : K = 2 ^ (L + 1) * u + ρ := by
    have hmul : 2 ^ (t + 1) * K = 2 ^ (t + 1) * (2 ^ (L + 1) * u + ρ) := by
      have : 2 ^ (t + 1) * K + r = 2 ^ (t + 1) * (2 ^ (L + 1) * u + ρ) + r := by
        rw [← hK, hu, hpow, hdecomp, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      omega
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  refine ⟨hKeq, ?_⟩
  unfold bit
  rw [hKeq]
  have hposL : 0 < 2 ^ (L + 1) := Nat.two_pow_pos (L + 1)
  have hdiv : (2 ^ (L + 1) * u + ρ) / 2 ^ (L + 1) = u := by
    rw [Nat.mul_add_div hposL, Nat.div_eq_of_lt hρ, Nat.add_zero]
  rw [hdiv]

/-- Phase 2 Theorem C1(2): flipping bit `h` preserves parity shift for an odd multiplier. -/
theorem C1_part2
    (a Q M c h : Nat)
    (_hQ : Q < 2 ^ h)
    (hM : M = Q + c * 2 ^ h)
    (hc : c = 0 ∨ c = 1)
    (ha : a % 2 = 1) :
    bit (a * M) h = (bit (a * Q) h + c) % 2 := by
  unfold bit
  have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
  have hdiv : (a * M) / 2 ^ h = (a * Q) / 2 ^ h + a * c := by
    rw [hM, Nat.mul_add, Nat.mul_left_comm a c (2 ^ h), ← Nat.mul_assoc c a (2 ^ h),
        Nat.mul_comm c a, Nat.add_mul_div_right _ _ hpos]
  rw [hdiv]
  rcases hc with rfl | rfl <;> omega

private theorem neg_one_pow_mod_three (k : Nat) :
    ((-1 : Int) ^ k) % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    split at ih <;> split <;> omega

private theorem two_pow_mod_three_eq_neg_one_pow (k : Nat) :
    ((2 : Int) ^ k) % 3 = ((-1 : Int) ^ k) % 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    omega

/-- Phase 2 Theorem C1(3): exact mod-3 congruence for `u`. -/
theorem C1_part3
    (t L : Nat) (M u ρ r d : Int)
    (ht : 1 ≤ t)
    (hd : d = 0 ∨ d = 1)
    (heq : (3 : Int) ^ t * M = (2 : Int) ^ (t + L + 2) * u + (2 : Int) ^ (t + 1) * ρ + r)
    (hr : r % 3 = (if t % 2 = 1 then d else (3 - d) % 3) % 3) :
    u % 3 = ((-1 : Int) ^ L * (ρ + d)) % 3 := by
  have hzero : ((3 : Int) ^ t * M) % 3 = 0 := by
    cases t with
    | zero => omega
    | succ k =>
      have : (3 : Int) ^ (k + 1) * M = 3 * ((3 : Int) ^ k * M) := by
        rw [Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]
      rw [this]
      omega
  have hp1 : ((2 : Int) ^ (t + L + 2)) % 3 = ((-1 : Int) ^ (t + L + 2)) % 3 :=
    two_pow_mod_three_eq_neg_one_pow (t + L + 2)
  have hp2 : ((2 : Int) ^ (t + 1)) % 3 = ((-1 : Int) ^ (t + 1)) % 3 :=
    two_pow_mod_three_eq_neg_one_pow (t + 1)
  have hs1 := neg_one_pow_mod_three (t + L + 2)
  have hs2 := neg_one_pow_mod_three (t + 1)
  have hsL := neg_one_pow_mod_three L
  have hmod :
      (((2 : Int) ^ (t + L + 2)) % 3 * (u % 3)
        + ((2 : Int) ^ (t + 1)) % 3 * (ρ % 3)
        + r % 3) % 3 = 0 := by
    have h0 : ((2 : Int) ^ (t + L + 2) * u + (2 : Int) ^ (t + 1) * ρ + r) % 3 = 0 := by
      rw [← heq]
      exact hzero
    rw [Int.add_emod ((2 : Int) ^ (t + L + 2) * u + (2 : Int) ^ (t + 1) * ρ) r 3] at h0
    rw [Int.add_emod ((2 : Int) ^ (t + L + 2) * u) ((2 : Int) ^ (t + 1) * ρ) 3] at h0
    rw [Int.mul_emod ((2 : Int) ^ (t + L + 2)) u 3, Int.mul_emod ((2 : Int) ^ (t + 1)) ρ 3] at h0
    omega
  rw [hp1, hp2, hs1, hs2, hr] at hmod
  rw [Int.mul_emod, hsL]
  have hp_add1 : (t + L + 2) % 2 = (t + L) % 2 := by omega
  rw [hp_add1] at hmod
  rcases hd with rfl | rfl <;>
    by_cases ht2 : t % 2 = 1 <;>
    by_cases hL2 : L % 2 = 0 <;>
    simp [ht2, hL2, show (t + 1) % 2 = 0 ↔ t % 2 = 1 by omega,
          show (t + L) % 2 = 0 ↔ (t % 2 = 1 ↔ L % 2 ≠ 0) by omega] at hmod ⊢ <;>
    omega

/-- Phase 2 Theorem C1(4): advancing the congruence modulo `2^h` by `L + 1` powers of `3`. -/
theorem C1_part4
    (t L h M R r_h : Nat)
    (hh : h = t + L + 2)
    (h1 : (3 ^ t * M) % 2 ^ h = R % 2 ^ h)
    (h2 : (3 ^ (h - 1) * M) % 2 ^ h = r_h % 2 ^ h) :
    (3 ^ (L + 1) * R) % 2 ^ h = r_h % 2 ^ h := by
  have hexp : h - 1 = (L + 1) + t := by omega
  calc
    (3 ^ (L + 1) * R) % 2 ^ h
      = (3 ^ (L + 1) % 2 ^ h * (R % 2 ^ h)) % 2 ^ h := by
          rw [Nat.mul_mod]
    _ = (3 ^ (L + 1) % 2 ^ h * ((3 ^ t * M) % 2 ^ h)) % 2 ^ h := by
          rw [h1]
    _ = (3 ^ (L + 1) * (3 ^ t * M)) % 2 ^ h := by
          rw [← Nat.mul_mod]
    _ = (3 ^ ((L + 1) + t) * M) % 2 ^ h := by
          rw [← Nat.mul_assoc, ← Nat.pow_add]
    _ = (3 ^ (h - 1) * M) % 2 ^ h := by
          rw [← hexp]
    _ = r_h % 2 ^ h := h2

end BridgeA_Cycles94to97_Lifts

-- Axiom audit for all primary theorems
#print axioms BridgeA_Cycles94to97_Lifts.quotient_remainder_split
#print axioms BridgeA_Cycles94to97_Lifts.quotient_remainder_carry_parity
#print axioms BridgeA_Cycles94to97_Lifts.local94L_qr_split
#print axioms BridgeA_Cycles94to97_Lifts.s3_mod_2
#print axioms BridgeA_Cycles94to97_Lifts.unit_defect_chain
#print axioms BridgeA_Cycles94to97_Lifts.unit_defect_g1_eq_2_mod64
#print axioms BridgeA_Cycles94to97_Lifts.unit_defect_g1_eq_2_of_chain
#print axioms BridgeA_Cycles94to97_Lifts.floor_collision_transfer
#print axioms BridgeA_Cycles94to97_Lifts.coprime_pow_two_three_dvd
#print axioms BridgeA_Cycles94to97_Lifts.floor_collision_divisibility
#print axioms BridgeA_Cycles94to97_Lifts.lte_exact
#print axioms BridgeA_Cycles94to97_Lifts.lteU_mod_4
#print axioms BridgeA_Cycles94to97_Lifts.lteU_odd
#print axioms BridgeA_Cycles94to97_Lifts.C1_part1
#print axioms BridgeA_Cycles94to97_Lifts.C1_part2
#print axioms BridgeA_Cycles94to97_Lifts.C1_part3
#print axioms BridgeA_Cycles94to97_Lifts.C1_part4
