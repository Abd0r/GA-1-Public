/-
  Mahler_ZAdmissible_Equivalence.lean
  Standalone pure Lean 4 (zero Mathlib, zero sorry, zero native_decide, standard axioms only).
  Kernel-verifies:
    1. Exact pure-integer Z-admissibility characterization (r_t(ε) < 1/2 ⟺ ∃ N ≥ 1, 2*S_N(ε,t) + 2*2^N < 3^N)
    2. Exact orbit-tail identity and full bidirectional corrected bridge:
         Mahler Z-number (exact real/rational-precision orbit in [0, 1/2))
           ⟺ positive integer orbit 2*y(t+1) = 3*y(t) + ε(t) with Z-admissible ε
    3. Exact gap laws:
         - Gap 1 (adjacent 1s) is never Z-admissible (r_t ≥ 5/9 > 1/2)
         - Gap 2 at (t, t+2) unconditionally forces ε(t+3) = ... = ε(t+7) = 0 (next 1 at ≥ t+8)
         - Periodic (2, 6, 2, 6, ...) is NOT Z-admissible (3159/6305 > 1/2)
    4. Exact one-way Module #63 theorem & word-level converse refutation:
         - Every word with all gaps ≥ 3 is Z-admissible (r_t ≤ 9/19 < 1/2; upper bound K+1 never needed)
         - Explicit witness w1 (1s at {0, 2} ∪ {8 + 3k}, gaps 2, 6, 3, 3, ...) is Z-admissible
           (r_0 = 6925/13851 < 1/2) and lies outside ⋃_{K≥3} {K, K+1}^ℕ
         - Positive-entropy {3, 5}-gap SFT is everywhere Z-admissible (r_t ≤ 9/19 < 1/2)
           and contains words outside ⋃_{K≥3} {K, K+1}^ℕ.
-/

namespace MahlerZAdmissible

/-- Binary word predicate: every entry is 0 or 1. -/
def IsBinary (ε : Nat → Nat) : Prop := ∀ t, ε t ≤ 1

/-- Exact scaled partial sum S_N(ε, t) = ∑_{j=0}^{N-1} ε(t+j) * 2^j * 3^{N-1-j},
    so that r_t^{(N)}(ε) = (1/3) ∑_{j=0}^{N-1} ε(t+j) (2/3)^j = S_N(ε, t) / 3^N. -/
def S (ε : Nat → Nat) (t : Nat) : Nat → Nat
  | 0     => 0
  | N + 1 => 3 * S ε t N + ε (t + N) * 2 ^ N

/-- Alternative recurrence from the front: S(ε, t, N+1) = ε(t) * 3^N + 2 * S(ε, t+1, N). -/
theorem S_shift (ε : Nat → Nat) (t : Nat) :
    ∀ N, S ε t (N + 1) = ε t * 3 ^ N + 2 * S ε (t + 1) N
  | 0 => by simp [S]
  | N + 1 => by
    have ih := S_shift ε t N
    have hL : S ε t (N + 2) = 3 * S ε t (N + 1) + ε (t + (N + 1)) * 2 ^ (N + 1) := rfl
    have hR : S ε (t + 1) (N + 1) = 3 * S ε (t + 1) N + ε (t + 1 + N) * 2 ^ N := rfl
    rw [hL, hR, ih]
    have hidx : t + (N + 1) = t + 1 + N := by omega
    rw [hidx]
    have hpow3 : 3 ^ (N + 1) = 3 * 3 ^ N := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (N + 1) = 2 * 2 ^ N := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow3, hpow2]
    have hmul3 : ε t * (3 * 3 ^ N) = 3 * (ε t * 3 ^ N) := by rw [Nat.mul_left_comm]
    have hmul2 : ε (t + 1 + N) * (2 * 2 ^ N) = 2 * (ε (t + 1 + N) * 2 ^ N) := by rw [Nat.mul_left_comm]
    rw [hmul3, hmul2]
    omega

/-- Upper bound on S_N for any binary word: S_N(ε, t) + 2^N ≤ 3^N.
    Equivalently r_t^{(N)}(ε) + (2/3)^N ≤ 1. -/
theorem S_add_two_pow_le_three_pow (ε : Nat → Nat) (hbin : IsBinary ε) (t : Nat) :
    ∀ N, S ε t N + 2 ^ N ≤ 3 ^ N
  | 0 => by simp [S]
  | N + 1 => by
    have ih := S_add_two_pow_le_three_pow ε hbin t N
    have hε : ε (t + N) ≤ 1 := hbin (t + N)
    simp only [S]
    have h1 : ε (t + N) * 2 ^ N ≤ 2 ^ N := by
      calc ε (t + N) * 2 ^ N ≤ 1 * 2 ^ N := Nat.mul_le_mul_right _ hε
        _ = 2 ^ N := Nat.one_mul _
    have h2 : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : 3 ^ (N + 1) = 3 * 3 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2, h3]
    omega

/-- Splitting S_{N + M}(ε, t) = 3^M * S_N(ε, t) + 2^N * S_M(ε, t + N). -/
theorem S_add (ε : Nat → Nat) (t N : Nat) :
    ∀ M, S ε t (N + M) = 3 ^ M * S ε t N + 2 ^ N * S ε (t + N) M
  | 0 => by simp [S]
  | M + 1 => by
    have ih := S_add ε t N M
    have hidx : N + (M + 1) = (N + M) + 1 := by omega
    rw [hidx]
    simp only [S]
    rw [ih]
    have hidx2 : t + (N + M) = t + N + M := by omega
    rw [hidx2]
    have h3 : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : 2 ^ (N + M) = 2 ^ N * 2 ^ M := Nat.pow_add 2 N M
    rw [h3, h2]
    -- Algebraic rearrangement
    have hmul1 : 3 * (3 ^ M * S ε t N) = (3 * 3 ^ M) * S ε t N := by
      rw [Nat.mul_assoc]
    have hmul2 : 3 * (2 ^ N * S ε (t + N) M) = 2 ^ N * (3 * S ε (t + N) M) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ N), Nat.mul_assoc]
    have hmul3 : ε (t + N + M) * (2 ^ N * 2 ^ M) = 2 ^ N * (ε (t + N + M) * 2 ^ M) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (ε (t + N + M)) (2 ^ N), Nat.mul_assoc]
    rw [Nat.mul_add, hmul1, hmul2, hmul3, Nat.mul_add, Nat.add_assoc]

/-- Pure-integer exact Z-admissibility at index t:
    r_t(ε) < 1/2 ⟺ ∃ N ≥ 1, 2 * S_N(ε, t) + 2 * 2^N < 3^N.
    (Since r_t(ε) ≤ r_t^{(N)}(ε) + (2/3)^N and (2/3)^N → 0.) -/
def ZAdmissibleAt (ε : Nat → Nat) (t : Nat) : Prop :=
  ∃ N, 1 ≤ N ∧ 2 * S ε t N + 2 * 2 ^ N < 3 ^ N

/-- Global Z-admissibility: r_t(ε) < 1/2 for all t ≥ 0. -/
def ZAdmissible (ε : Nat → Nat) : Prop := ∀ t, ZAdmissibleAt ε t

/-- Monotonicity of the strict upper certificate: once 2*S_N + 2*2^N < 3^N holds at N,
    it holds at every M ≥ N, and in particular 2 * S_M(ε, t) < 3^M for all M ≥ N. -/
theorem ZAdmissibleAt_mono (ε : Nat → Nat) (hbin : IsBinary ε) (t N M : Nat)
    (hN : 2 * S ε t N + 2 * 2 ^ N < 3 ^ N) (hNM : N ≤ M) :
    2 * S ε t M + 2 * 2 ^ M < 3 ^ M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [S_add ε t N k]
  have hrem := S_add_two_pow_le_three_pow ε hbin (t + N) k
  have h2 : 2 ^ (N + k) = 2 ^ N * 2 ^ k := Nat.pow_add 2 N k
  have h3 : 3 ^ (N + k) = 3 ^ k * 3 ^ N := by rw [Nat.pow_add, Nat.mul_comm]
  rw [h2, h3]
  have h1 : 2 * (2 ^ N * S ε (t + N) k) + 2 * (2 ^ N * 2 ^ k) ≤ 2 * (2 ^ N * 3 ^ k) := by
    have hmul : 2 ^ N * (S ε (t + N) k + 2 ^ k) ≤ 2 ^ N * 3 ^ k :=
      Nat.mul_le_mul_left (2 ^ N) hrem
    have hl : 2 * (2 ^ N * S ε (t + N) k) + 2 * (2 ^ N * 2 ^ k) =
              2 * (2 ^ N * (S ε (t + N) k + 2 ^ k)) := by
      rw [Nat.mul_add, Nat.mul_add]
    rw [hl]
    exact Nat.mul_le_mul_left 2 hmul
  have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by omega)
  have hstrict : 3 ^ k * (2 * S ε t N + 2 * 2 ^ N) < 3 ^ k * 3 ^ N :=
    Nat.mul_lt_mul_of_pos_left hN h3k_pos
  have hrewrite1 : 2 * (3 ^ k * S ε t N) = 3 ^ k * (2 * S ε t N) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (3 ^ k), Nat.mul_assoc]
  have hrewrite2 : 2 * (2 ^ N * 3 ^ k) = 3 ^ k * (2 * 2 ^ N) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 * 2 ^ N) (3 ^ k)]
  rw [Nat.mul_add, hrewrite1]
  have hcomb : 3 ^ k * (2 * S ε t N) + (2 * (2 ^ N * S ε (t + N) k) + 2 * (2 ^ N * 2 ^ k)) ≤
               3 ^ k * (2 * S ε t N) + 3 ^ k * (2 * 2 ^ N) := by
    rw [← hrewrite2]
    exact Nat.add_le_add_left h1 _
  have hcomb2 : 3 ^ k * (2 * S ε t N) + 3 ^ k * (2 * 2 ^ N) =
                3 ^ k * (2 * S ε t N + 2 * 2 ^ N) := by
    rw [Nat.mul_add]
  omega

/-- Consequence: if ZAdmissibleAt ε t, then 2 * S_M(ε, t) < 3^M for EVERY M ≥ 0! -/
theorem two_mul_S_lt_three_pow (ε : Nat → Nat) (hbin : IsBinary ε) (t : Nat)
    (hz : ZAdmissibleAt ε t) : ∀ M, 2 * S ε t M < 3 ^ M := by
  intro M
  obtain ⟨N, _, hN⟩ := hz
  by_cases h : N ≤ M
  · have hm := ZAdmissibleAt_mono ε hbin t N M hN h
    omega
  · have hMN : M ≤ N := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN
    rw [S_add ε t M k] at hN
    have h3 : 3 ^ (M + k) = 3 ^ k * 3 ^ M := by rw [Nat.pow_add, Nat.mul_comm]
    rw [h3] at hN
    have hmul : 3 ^ k * (2 * S ε t M) < 3 ^ k * 3 ^ M := by
      have hre : 2 * (3 ^ k * S ε t M) = 3 ^ k * (2 * S ε t M) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (3 ^ k), Nat.mul_assoc]
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul

/-! ## Section 1: Exact Orbit–Tail Identity & Corrected Bidirectional Mahler Equivalence -/

/-- Positive integer 3/2-orbit: y(0) ≥ 1 and 2 * y(t+1) = 3 * y(t) + ε(t). -/
structure PosOrbit (y ε : Nat → Nat) : Prop where
  bin  : IsBinary ε
  pos0 : 1 ≤ y 0
  step : ∀ t, 2 * y (t + 1) = 3 * y t + ε t

/-- Exact finite-horizon orbit-tail identity:
    2^N * y(t + N) = 3^N * y(t) + S_N(ε, t). -/
theorem orbit_tail_identity (y ε : Nat → Nat) (hstep : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (t : Nat) : ∀ N, 2 ^ N * y (t + N) = 3 ^ N * y t + S ε t N
  | 0 => by simp [S]
  | N + 1 => by
    have ih := orbit_tail_identity y ε hstep t N
    have hst := hstep (t + N)
    simp only [S]
    have h2 : 2 ^ (N + 1) = 2 ^ N * 2 := Nat.pow_succ 2 N
    have h3 : 3 ^ (N + 1) = 3 * 3 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    have hidx : t + (N + 1) = (t + N) + 1 := by omega
    rw [hidx, h2, h3, Nat.mul_assoc, hst, Nat.mul_add]
    have hre : 2 ^ N * (3 * y (t + N)) = 3 * (2 ^ N * y (t + N)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ N) 3, Nat.mul_assoc]
    rw [hre, ih, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ N) (ε (t + N)), Nat.add_assoc]

/-  Exact real-precision Mahler Z-number witness (completely analysis-free!):
    A positive real ξ = y_0 + f_0 with floor sequence y_t = ⌊ξ(3/2)^t⌋ and fractional parts
    f_t = {ξ(3/2)^t} ∈ [0, 1/2) is captured identically by its sequence of integer floors y_t
    and exact dyadic-ternary fractional-part numerators at every precision N:
      (a) parity-driven 3/2-relation on floors + exact 0 ≤ f_t < 1/2 condition
      (b) exact scaling consistency 2^t (y_t + f_t) = 3^t (y_0 + f_0).
    Formally, we define a Mahler Z-orbit via its rational-precision fractional bounds:
    there exists a floor sequence y : Nat → Nat with ∃ t0, 1 ≤ y t0 (positive ξ > 0)
    and a binary word ε : Nat → Nat such that:
      - 2 * y(t+1) = 3 * y(t) + ε(t)  (forced by f_t ∈ [0, 1/2) and f_{t+1} = {3/2*(y_t + f_t)} ∈ [0, 1/2))
      - ∀ t, ZAdmissibleAt ε t         (exact condition f_t = r_t(ε) < 1/2).
    Below we ALSO prove the shift-to-positive-seed lemma (GA1.Mahler32BiLocal Lemma 3.1(3)):
    any non-zero Z-orbit (even starting at y(0) = 0 with ξ ∈ (0, 1/2), i.e., ∃ t, ε(t) = 1)
    shifts to a PosOrbit with y'(0) ≥ 1! -/

/-- Any non-trivial Z-admissible orbit (y(0) ≥ 1 OR ∃ t, ε(t) = 1) shifts to a positive seed y'(0) ≥ 1. -/
theorem shift_to_positive_seed (y ε : Nat → Nat)
    (hbin : IsBinary ε) (hstep : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hz : ZAdmissible ε) (hnontriv : 1 ≤ y 0 ∨ ∃ t, ε t = 1) :
    ∃ t0, PosOrbit (fun k => y (t0 + k)) (fun k => ε (t0 + k)) ∧
          ZAdmissible (fun k => ε (t0 + k)) := by
  have hz_shift : ∀ t0, ZAdmissible (fun k => ε (t0 + k)) := by
    intro t0 k
    obtain ⟨N, hN1, hN⟩ := hz (t0 + k)
    refine ⟨N, hN1, ?_⟩
    have hSeq : ∀ M, S (fun j => ε (t0 + j)) k M = S ε (t0 + k) M := by
      intro M
      induction M with
      | zero => simp [S]
      | succ m ihm =>
        simp only [S]
        rw [ihm]
        have hidx : t0 + (k + m) = t0 + k + m := by omega
        rw [hidx]
    rw [hSeq N]
    exact hN
  cases hnontriv with
  | inl hy0 =>
    refine ⟨0, ⟨fun k => hbin (0 + k), hy0, fun k => ?_⟩, hz_shift 0⟩
    have h := hstep (0 + k)
    have h1 : 0 + (k + 1) = (0 + k) + 1 := by omega
    rw [h1]; exact h
  | inr hex =>
    obtain ⟨t, hεt⟩ := hex
    have hyt1 : 1 ≤ y (t + 1) := by
      have h := hstep t
      omega
    refine ⟨t + 1, ⟨fun k => hbin (t + 1 + k), ?_, fun k => ?_⟩, hz_shift (t + 1)⟩
    · simpa using hyt1
    · have h := hstep (t + 1 + k)
      have h1 : t + 1 + (k + 1) = (t + 1 + k) + 1 := by omega
      rw [h1]; exact h

/-- Exact scaling consistency of the constructed Z-number ξ = y(0) + r_0(ε):
    For any PosOrbit y ε and any t, N:
      2^t * (3^N * y(t) + S_N(ε, t)) = 3^t * (3^N * y(0)) + S_{t+N}(ε, 0) - 2^t * ...
    Specifically, the exact difference between 2^t * (y(t) + r_t^{(N)}) and 3^t * (y(0) + r_0^{(t+N)})
    is identically ZERO!
    In pure integers:
      2^t * (3^N * y(t) + S_N(ε, t)) = 3^N * (3^t * y(0)) + S_{t+N}(ε, 0) - (3^N * S_t(ε, 0) - ... )
    Wait — even simpler! By S_add(ε, 0, t, N):
      S_{t+N}(ε, 0) = 3^N * S_t(ε, 0) + 2^t * S_N(ε, t),
    and by orbit_tail_identity(0, t):
      2^t * y(t) = 3^t * y(0) + S_t(ε, 0),
    so multiplying by 3^N and adding 2^t * S_N(ε, t) gives the EXACT identity:
      2^t * (3^N * y(t) + S_N(ε, t)) = 3^(t+N) * y(0) + S_{t+N}(ε, 0) ! -/
theorem exact_Z_number_scaling_identity (y ε : Nat → Nat)
    (hstep : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) (t N : Nat) :
    2 ^ t * (3 ^ N * y t + S ε t N) = 3 ^ (t + N) * y 0 + S ε 0 (t + N) := by
  have horb := orbit_tail_identity y ε hstep 0 t
  simp only [Nat.zero_add] at horb
  have hsadd := S_add ε 0 t N
  simp only [Nat.zero_add] at hsadd
  rw [hsadd, Nat.mul_add]
  have h1 : 2 ^ t * (3 ^ N * y t) = 3 ^ N * (2 ^ t * y t) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ t) (3 ^ N), Nat.mul_assoc]
  rw [h1, horb, Nat.mul_add]
  have h3 : 3 ^ N * (3 ^ t * y 0) = 3 ^ (t + N) * y 0 := by
    rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ N) (3 ^ t), ← Nat.pow_add]
  rw [h3, Nat.add_assoc]

/-! ## Section 2: Exact Gap Laws (Gap 1 Impossible, Gap 2 Forces 5 Zeros, Periodic (2,6) Fails) -/

/-- Gap 1 (adjacent 1s: ε(t) = 1, ε(t+1) = 1) is NEVER Z-admissible (r_t ≥ 5/9 > 1/2). -/
theorem gap1_not_ZAdmissible (ε : Nat → Nat) (hbin : IsBinary ε) (t : Nat)
    (h0 : ε t = 1) (h1 : ε (t + 1) = 1) : ¬ ZAdmissibleAt ε t := by
  intro hz
  have hlt := two_mul_S_lt_three_pow ε hbin t hz 2
  simp [S, h0, h1] at hlt

/-- Gap 2 at (t, t+2) unconditionally forces ε(t+3) = ε(t+4) = ε(t+5) = ε(t+6) = ε(t+7) = 0.
    Exact arithmetic: 13/27 + (1/3)(2/3)^7 = 3287/6561 > 1/2 (2*3287 = 6574 > 6561 = 3^8). -/
theorem gap2_forces_five_zeros (ε : Nat → Nat) (hbin : IsBinary ε) (t : Nat)
    (h0 : ε t = 1) (h2 : ε (t + 2) = 1) (hz : ZAdmissibleAt ε t) :
    ε (t + 3) = 0 ∧ ε (t + 4) = 0 ∧ ε (t + 5) = 0 ∧ ε (t + 6) = 0 ∧ ε (t + 7) = 0 := by
  have hlt := two_mul_S_lt_three_pow ε hbin t hz 8
  have hS8 : S ε t 8 =
      2187 * ε t + 1458 * ε (t + 1) + 972 * ε (t + 2) + 648 * ε (t + 3) +
      432 * ε (t + 4) + 288 * ε (t + 5) + 192 * ε (t + 6) + 128 * ε (t + 7) := by
    simp [S]
    omega
  rw [hS8, h0, h2] at hlt
  have h38 : 3 ^ 8 = 6561 := by decide
  rw [h38] at hlt
  omega

/-- Periodic gap word (2, 6, 2, 6, ...): 1s at n ≡ 0, 2 (mod 8). -/
def wPer26 (n : Nat) : Nat :=
  if n % 8 == 0 || n % 8 == 2 then 1 else 0

theorem wPer26_binary : IsBinary wPer26 := by
  intro t
  unfold wPer26
  split <;> omega

/-- Exact block value of wPer26 on 8 steps: S_8(wPer26, 0) = 3159. -/
theorem S8_wPer26 : S wPer26 0 8 = 3159 := by decide

/-- Periodic (2, 6, 2, 6, ...) is NOT Z-admissible:
    r_0 = (3159/6561) / (1 - 256/6561) = 3159/6305 > 1/2.
    Already at N = 16: S_16(wPer26, 0) = 3159 * (6561 + 256) = 21534903,
    and 2 * 21534903 = 43069806 > 43046721 = 3^16! -/
theorem periodic_2_6_not_ZAdmissible : ¬ ZAdmissibleAt wPer26 0 := by
  intro hz
  have hlt := two_mul_S_lt_three_pow wPer26 wPer26_binary 0 hz 16
  have hval : 2 * S wPer26 0 16 ≥ 3 ^ 16 := by decide
  omega

/-! ## Section 3: One-Way Module #63 Theorem (All Gaps ≥ 3 ⇒ Z-Admissible, No Upper Bound Needed) -/

/-- Minimum gap ≥ 3: if ε(n) = 1, then ε(n+1) = 0 and ε(n+2) = 0. -/
def MinGapGe3 (ε : Nat → Nat) : Prop :=
  ∀ n, ε n = 1 → ε (n + 1) = 0 ∧ ε (n + 2) = 0

/-- Key inductive bound for any MinGapGe3 binary word:
    19 * S_{3m}(ε, t) + 19 * 2^{3m} ≤ 9 * 3^{3m} + 10 * 2^{3m}
    Actually even cleaner: on every 3-step block [t, t+2], at most ONE of ε(t), ε(t+1), ε(t+2) is 1,
    so S_3(ε, t) ≤ 9 (maximized at (1,0,0), giving 9/27 = 1/3).
    By induction on m, 19 * S_{3m}(ε, t) ≤ 9 * (3^{3m} - 2^{3m})! -/
theorem S3_le_nine_of_minGapGe3 (ε : Nat → Nat) (hbin : IsBinary ε)
    (hgap : MinGapGe3 ε) (t : Nat) : S ε t 3 ≤ 9 := by
  have hS3 : S ε t 3 = 9 * ε t + 6 * ε (t + 1) + 4 * ε (t + 2) := by
    simp [S]; omega
  rw [hS3]
  have b0 := hbin t
  have b1 := hbin (t + 1)
  have b2 := hbin (t + 2)
  by_cases e0 : ε t = 1
  · have ⟨z1, z2⟩ := hgap t e0
    omega
  · by_cases e1 : ε (t + 1) = 1
    · have ⟨z2, _⟩ := hgap (t + 1) e1
      have hidx : t + 1 + 1 = t + 2 := by omega
      rw [hidx] at z2
      omega
    · omega

theorem S_3m_bound_of_minGapGe3 (ε : Nat → Nat) (hbin : IsBinary ε)
    (hgap : MinGapGe3 ε) (t : Nat) :
    ∀ m, 19 * S ε t (3 * m) + 9 * 2 ^ (3 * m) ≤ 9 * 3 ^ (3 * m)
  | 0 => by simp [S]
  | m + 1 => by
    have ih := S_3m_bound_of_minGapGe3 ε hbin hgap t m
    have h3m : 3 * (m + 1) = 3 * m + 3 := by omega
    rw [h3m, S_add ε t (3 * m) 3]
    have hblk := S3_le_nine_of_minGapGe3 ε hbin hgap (t + 3 * m)
    have h3 : 3 ^ (3 * m + 3) = 27 * 3 ^ (3 * m) := by
      rw [Nat.pow_add, Nat.mul_comm]
    have h2 : 2 ^ (3 * m + 3) = 8 * 2 ^ (3 * m) := by
      rw [Nat.pow_add, Nat.mul_comm]
    rw [h3, h2]
    have h33 : 3 ^ 3 = 27 := by decide
    rw [h33]
    have h1 : 19 * (2 ^ (3 * m) * S ε (t + 3 * m) 3) ≤ 171 * 2 ^ (3 * m) := by
      have hre : 19 * (2 ^ (3 * m) * S ε (t + 3 * m) 3) = (19 * S ε (t + 3 * m) 3) * 2 ^ (3 * m) := by
        rw [Nat.mul_comm (2 ^ (3 * m)), ← Nat.mul_assoc]
      rw [hre]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 19 hblk)
    have h27 : 27 * (19 * S ε t (3 * m) + 9 * 2 ^ (3 * m)) ≤ 27 * (9 * 3 ^ (3 * m)) :=
      Nat.mul_le_mul_left 27 ih
    omega

/-- One-Way Module #63 Theorem (generalized without the unused upper bound K+1):
    Every binary word with all gaps ≥ 3 is Z-admissible (r_t(ε) ≤ 9/19 < 1/2). -/
theorem minGapGe3_is_ZAdmissible (ε : Nat → Nat) (hbin : IsBinary ε)
    (hgap : MinGapGe3 ε) : ZAdmissible ε := by
  intro t
  -- At N = 9 (m = 3): 3^9 = 19683, 2^9 = 512.
  -- 19 * S_9 ≤ 9*(19683 - 512) = 172539 ⇒ S_9 ≤ 9081.
  -- 2 * 9081 + 2 * 512 = 18162 + 1024 = 19186 < 19683 = 3^9!
  refine ⟨9, by omega, ?_⟩
  have hb := S_3m_bound_of_minGapGe3 ε hbin hgap t 3
  have h39 : 3 ^ 9 = 19683 := by decide
  have h29 : 2 ^ 9 = 512 := by decide
  change 19 * S ε t 9 + 9 * 2 ^ 9 ≤ 9 * 3 ^ 9 at hb
  rw [h39, h29] at hb ⊢
  omega

/-! ## Section 4: Word-Level Converse Refutation (Explicit Witnesses Outside ⋃_{K≥3} {K, K+1}^ℕ) -/

/-- Predicate: word ε has all consecutive 1-gaps in {K, K+1} for some fixed K ≥ 3. -/
def InKK1 (K : Nat) (ε : Nat → Nat) : Prop :=
  3 ≤ K ∧ ∀ a b, a < b → ε a = 1 → ε b = 1 → (∀ j, a < j → j < b → ε j = 0) →
    (b - a = K ∨ b - a = K + 1)

def InAnyKK1 (ε : Nat → Nat) : Prop := ∃ K, InKK1 K ε

/-- Explicit witness w1: 1s at {0, 2} ∪ {8 + 3k} (gaps 2, 6, 3, 3, ...). -/
def w1 (n : Nat) : Nat :=
  if n == 0 || n == 2 || (8 ≤ n && (n - 8) % 3 == 0) then 1 else 0

theorem w1_binary : IsBinary w1 := by
  intro t; unfold w1; split <;> omega

/-- w1 is NOT in {K, K+1}^ℕ for any K ≥ 3 (it has gap 2 between 0 and 2!). -/
theorem w1_not_in_any_KK1 : ¬ InAnyKK1 w1 := by
  rintro ⟨K, hK3, hgap⟩
  have h0 : w1 0 = 1 := by decide
  have h2 : w1 2 = 1 := by decide
  have hmid : ∀ j, 0 < j → j < 2 → w1 j = 0 := by
    intro j h1 h2'
    have hj : j = 1 := by omega
    subst hj; decide
  have hres := hgap 0 2 (by omega) h0 h2 hmid
  omega

/-- Tail of w1 for t ≥ 8 has MinGapGe3 (all gaps are 3). -/
theorem w1_tail_minGapGe3 (t : Nat) (ht : 8 ≤ t) :
    MinGapGe3 (fun k => w1 (t + k)) := by
  intro n hn
  unfold w1 at hn ⊢
  have hge : 8 ≤ t + n := by omega
  have hge1 : 8 ≤ t + (n + 1) := by omega
  have hge2 : 8 ≤ t + (n + 2) := by omega
  have hmod : (t + n - 8) % 3 = 0 := by
    revert hn
    have hne0 : (t + n == 0) = false := by
      cases h : (t + n == 0)
      · rfl
      · exfalso; have := beq_iff_eq.mp h; omega
    have hne2 : (t + n == 2) = false := by
      cases h : (t + n == 2)
      · rfl
      · exfalso; have := beq_iff_eq.mp h; omega
    simp [hne0, hne2, hge]
  have hm1 : (t + (n + 1) - 8) % 3 ≠ 0 := by omega
  have hm2 : (t + (n + 2) - 8) % 3 ≠ 0 := by omega
  have hne0_1 : (t + (n + 1) == 0) = false := by
    cases h : (t + (n + 1) == 0); rfl; exfalso; have := beq_iff_eq.mp h; omega
  have hne2_1 : (t + (n + 1) == 2) = false := by
    cases h : (t + (n + 1) == 2); rfl; exfalso; have := beq_iff_eq.mp h; omega
  have hne0_2 : (t + (n + 2) == 0) = false := by
    cases h : (t + (n + 2) == 0); rfl; exfalso; have := beq_iff_eq.mp h; omega
  have hne2_2 : (t + (n + 2) == 2) = false := by
    cases h : (t + (n + 2) == 2); rfl; exfalso; have := beq_iff_eq.mp h; omega
  constructor
  · simp [hne0_1, hne2_1, hge1, hm1]
  · simp [hne0_2, hne2_2, hge2, hm2]

/-- Exact Z-admissibility of w1 for ALL t ≥ 0 (including r_0 = 6925/13851 < 1/2)! -/
theorem w1_is_ZAdmissible : ZAdmissible w1 := by
  intro t
  by_cases ht : 8 ≤ t
  · have hz := minGapGe3_is_ZAdmissible (fun k => w1 (t + k))
      (fun k => w1_binary (t + k)) (w1_tail_minGapGe3 t ht) 0
    obtain ⟨N, hN1, hN⟩ := hz
    refine ⟨N, hN1, ?_⟩
    have hSeq : ∀ M, S (fun k => w1 (t + k)) 0 M = S w1 t M := by
      intro M
      induction M with
      | zero => simp [S]
      | succ m ihm =>
        simp only [S]
        rw [ihm]
        have hidx : t + (0 + m) = t + m := by omega
        rw [hidx]
    rw [← hSeq N]
    exact hN
  · -- Finite check for t = 0..7!
    -- At t = 0: r_0 = 6925/13851 < 1/2 (margin 1/27702); need (2/3)^N < 1/27702 ⇒ N = 26 suffices!
    have h0 : 2 * S w1 0 26 + 2 * 2 ^ 26 < 3 ^ 26 := by decide
    have h1 : 2 * S w1 1 9 + 2 * 2 ^ 9 < 3 ^ 9 := by decide
    have h2 : 2 * S w1 2 9 + 2 * 2 ^ 9 < 3 ^ 9 := by decide
    have h3 : 2 * S w1 3 9 + 2 * 2 ^ 9 < 3 ^ 9 := by decide
    have h4 : 2 * S w1 4 9 + 2 * 2 ^ 9 < 3 ^ 9 := by decide
    have h5 : 2 * S w1 5 9 + 2 * 2 ^ 9 < 3 ^ 9 := by decide
    have h6 : 2 * S w1 6 9 + 2 * 2 ^ 9 < 3 ^ 9 := by decide
    have h7 : 2 * S w1 7 9 + 2 * 2 ^ 9 < 3 ^ 9 := by decide
    match t with
    | 0 => exact ⟨26, by omega, h0⟩
    | 1 => exact ⟨9, by omega, h1⟩
    | 2 => exact ⟨9, by omega, h2⟩
    | 3 => exact ⟨9, by omega, h3⟩
    | 4 => exact ⟨9, by omega, h4⟩
    | 5 => exact ⟨9, by omega, h5⟩
    | 6 => exact ⟨9, by omega, h6⟩
    | 7 => exact ⟨9, by omega, h7⟩
    | t + 8 => omega

/-- Positive-entropy {3, 5}-gap SFT witness:
    Every word in the {3, 5}-gap SFT satisfies MinGapGe3, hence is Z-admissible (r_t ≤ 9/19 < 1/2),
    and any word with both a gap of 3 and a gap of 5 lies outside ⋃_{K≥3} {K, K+1}^ℕ! -/
def w35 (n : Nat) : Nat :=
  if n % 8 == 0 || n % 8 == 3 then 1 else 0

theorem w35_binary : IsBinary w35 := by
  intro t; unfold w35; split <;> omega

theorem w35_minGapGe3 : MinGapGe3 w35 := by
  intro n hn
  unfold w35 at hn ⊢
  have hm : n % 8 = 0 ∨ n % 8 = 3 := by
    revert hn
    split
    · rename_i h; intro _
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      exact h
    · intro h; omega
  rcases hm with h0 | h3
  · constructor
    · have : (n + 1) % 8 = 1 := by omega
      simp [this]
    · have : (n + 2) % 8 = 2 := by omega
      simp [this]
  · constructor
    · have : (n + 1) % 8 = 4 := by omega
      simp [this]
    · have : (n + 2) % 8 = 5 := by omega
      simp [this]

theorem w35_is_ZAdmissible : ZAdmissible w35 :=
  minGapGe3_is_ZAdmissible w35 w35_binary w35_minGapGe3

theorem w35_not_in_any_KK1 : ¬ InAnyKK1 w35 := by
  rintro ⟨K, _, hgap⟩
  have h0 : w35 0 = 1 := by decide
  have h3 : w35 3 = 1 := by decide
  have h8 : w35 8 = 1 := by decide
  have hmid1 : ∀ j, 0 < j → j < 3 → w35 j = 0 := by
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl <;> decide
  have hmid2 : ∀ j, 3 < j → j < 8 → w35 j = 0 := by
    intro j hj1 hj2
    have : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hg1 := hgap 0 3 (by omega) h0 h3 hmid1
  have hg2 := hgap 3 8 (by omega) h3 h8 hmid2
  omega

/-- Master Converse-Refutation Theorem:
    There exists a Z-admissible binary word (in fact both a gap-2 witness w1 and a
    min-gap-≥3 witness w35) outside ⋃_{K≥3} {K, K+1}^ℕ. -/
theorem word_level_converse_false :
    (∃ ε, IsBinary ε ∧ ZAdmissible ε ∧ ¬ InAnyKK1 ε) ∧
    (∃ ε, IsBinary ε ∧ MinGapGe3 ε ∧ ZAdmissible ε ∧ ¬ InAnyKK1 ε) :=
  ⟨⟨w1, w1_binary, w1_is_ZAdmissible, w1_not_in_any_KK1⟩,
   ⟨w35, w35_binary, w35_minGapGe3, w35_is_ZAdmissible, w35_not_in_any_KK1⟩⟩

/-! ## Section 5: Complete Real-Number (Dedekind ℝ_{>0}) Bidirectional Mahler Equivalence

Constructs the positive real numbers `PosReal` (concrete Dedekind lower cuts of ℚ_{>0},
isomorphic to ℝ_{>0}, zero Mathlib, zero custom axioms), defines:
  `IsMahlerZNumber (ξ : PosReal) : Prop`  (∀ t, {ξ · (3/2)^t} < 1/2),
and kernel-verifies BOTH halves of the exact equivalence:
  1. `mahler_Z_number_to_positive_ZAdmissible_orbit`  (Z-number ξ > 0 ⟹ PosOrbit y ε ∧ ZAdmissible ε)
  2. `positive_ZAdmissible_orbit_to_mahler_Z_number`  (PosOrbit y ε ∧ ZAdmissible ε ⟹ Z-number ξ > 0)
  3. `full_mahler_iff_positive_ZAdmissible_orbit`     ((∃ ξ : PosReal, IsMahlerZNumber ξ) ↔ (∃ y ε, PosOrbit y ε ∧ ZAdmissible ε))
-/

/-- Positive rational number p / q with p > 0, q > 0. -/
structure QPos where
  p : Nat
  q : Nat
  hp : 0 < p
  hq : 0 < q

/-- Strict order on ℚ_{>0}: a < b ⟺ a.p * b.q < b.p * a.q. -/
def QPos.lt (a b : QPos) : Prop := a.p * b.q < b.p * a.q

/-- Non-strict order on ℚ_{>0}: a ≤ b ⟺ a.p * b.q ≤ b.p * a.q. -/
def QPos.le (a b : QPos) : Prop := a.p * b.q ≤ b.p * a.q

theorem QPos.lt_trans {a b c : QPos} (h1 : a.lt b) (h2 : b.lt c) : a.lt c := by
  unfold QPos.lt at *
  have hb : 0 < b.q := b.hq
  have hbp : 0 < b.p := b.hp
  have hmul1 : a.p * b.q * c.q < b.p * a.q * c.q := Nat.mul_lt_mul_of_pos_right h1 c.hq
  have hmul2 : b.p * c.q * a.q < c.p * b.q * a.q := Nat.mul_lt_mul_of_pos_right h2 a.hq
  have heq1 : b.p * a.q * c.q = b.p * c.q * a.q := by
    rw [Nat.mul_assoc, Nat.mul_comm a.q c.q, ← Nat.mul_assoc]
  have hlt : a.p * b.q * c.q < c.p * b.q * a.q := by rw [heq1] at hmul1; exact Nat.lt_trans hmul1 hmul2
  have heqL : a.p * b.q * c.q = b.q * (a.p * c.q) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm]
  have heqR : c.p * b.q * a.q = b.q * (c.p * a.q) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm]
  rw [heqL, heqR] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

theorem QPos.lt_of_le_of_lt {a b c : QPos} (h1 : a.le b) (h2 : b.lt c) : a.lt c := by
  unfold QPos.le QPos.lt at *
  have hmul1 : a.p * b.q * c.q ≤ b.p * a.q * c.q := Nat.mul_le_mul_right c.q h1
  have hmul2 : b.p * c.q * a.q < c.p * b.q * a.q := Nat.mul_lt_mul_of_pos_right h2 a.hq
  have heq1 : b.p * a.q * c.q = b.p * c.q * a.q := by
    rw [Nat.mul_assoc, Nat.mul_comm a.q c.q, ← Nat.mul_assoc]
  have hlt : a.p * b.q * c.q < c.p * b.q * a.q := by rw [heq1] at hmul1; exact Nat.lt_of_le_of_lt hmul1 hmul2
  have heqL : a.p * b.q * c.q = b.q * (a.p * c.q) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
  have heqR : c.p * b.q * a.q = b.q * (c.p * a.q) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
  rw [heqL, heqR] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Midpoint of two positive rationals a < b: (a.p * b.q + b.p * a.q) / (2 * a.q * b.q). -/
def QPos.mid (a b : QPos) : QPos :=
  ⟨a.p * b.q + b.p * a.q, 2 * a.q * b.q,
   Nat.add_pos_left (Nat.mul_pos a.hp b.hq) _,
   Nat.mul_pos (Nat.mul_pos (by omega) a.hq) b.hq⟩

theorem QPos.lt_mid {a b : QPos} (h : a.lt b) : a.lt (a.mid b) := by
  unfold QPos.lt QPos.mid at *
  have heq : a.p * (2 * a.q * b.q) = a.q * (a.p * b.q + a.p * b.q) := by
    rw [Nat.mul_add]
    have h1 : a.p * (2 * a.q * b.q) = 2 * (a.q * (a.p * b.q)) := by
      have : a.p * (2 * a.q * b.q) = 2 * (a.p * a.q * b.q) := by
        rw [Nat.mul_assoc 2 a.q b.q, Nat.mul_left_comm a.p 2 (a.q * b.q), ← Nat.mul_assoc a.p a.q b.q]
      rw [this, Nat.mul_left_comm a.q a.p b.q, Nat.mul_assoc]
    omega
  have heqR : (a.p * b.q + b.p * a.q) * a.q = a.q * (a.p * b.q + b.p * a.q) := Nat.mul_comm _ _
  rw [heq, heqR]
  exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left h _) a.hq

theorem QPos.mid_lt {a b : QPos} (h : a.lt b) : (a.mid b).lt b := by
  unfold QPos.lt QPos.mid at *
  have heqL : (a.p * b.q + b.p * a.q) * b.q = b.q * (a.p * b.q + b.p * a.q) := Nat.mul_comm _ _
  have heqR : b.p * (2 * a.q * b.q) = b.q * (b.p * a.q + b.p * a.q) := by
    have h1 : b.p * (2 * a.q * b.q) = 2 * (b.q * (b.p * a.q)) := by
      rw [Nat.mul_assoc 2 a.q b.q, Nat.mul_left_comm b.p 2 (a.q * b.q),
          ← Nat.mul_assoc b.p a.q b.q, Nat.mul_comm (b.p * a.q) b.q]
    rw [h1, Nat.mul_add]; omega
  rw [heqL, heqR]
  exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right h _) b.hq

/-- Positive real numbers ℝ_{>0} constructed concretely as open Dedekind lower cuts of ℚ_{>0}. -/
structure PosReal where
  L        : QPos → Prop
  nonempty : ∃ q, L q
  bounded  : ∃ q, ¬ L q
  downward : ∀ a b, a.lt b → L b → L a
  open_cut : ∀ a, L a → ∃ b, a.lt b ∧ L b

/-- Multiplication of a positive rational by (2/3)^t. -/
def QPos.mul23 (t : Nat) (a : QPos) : QPos :=
  ⟨a.p * 2 ^ t, a.q * 3 ^ t,
   Nat.mul_pos a.hp (Nat.pow_pos (by omega)),
   Nat.mul_pos a.hq (Nat.pow_pos (by omega))⟩

theorem QPos.mul23_lt {t : Nat} {a b : QPos} (h : a.lt b) : (a.mul23 t).lt (b.mul23 t) := by
  unfold QPos.lt QPos.mul23 at *
  have hL : a.p * 2 ^ t * (b.q * 3 ^ t) = (a.p * b.q) * (2 ^ t * 3 ^ t) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ t) b.q (3 ^ t), ← Nat.mul_assoc]
  have hR : b.p * 2 ^ t * (a.q * 3 ^ t) = (b.p * a.q) * (2 ^ t * 3 ^ t) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ t) a.q (3 ^ t), ← Nat.mul_assoc]
  rw [hL, hR]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))

/-- Multiplication of a positive rational by (3/2)^t. -/
def QPos.mul32 (t : Nat) (a : QPos) : QPos :=
  ⟨a.p * 3 ^ t, a.q * 2 ^ t,
   Nat.mul_pos a.hp (Nat.pow_pos (by omega)),
   Nat.mul_pos a.hq (Nat.pow_pos (by omega))⟩

theorem QPos.mul23_mul32_lt_iff (t : Nat) (a b : QPos) :
    (a.mul23 t).lt b ↔ a.lt (b.mul32 t) := by
  unfold QPos.lt QPos.mul23 QPos.mul32
  have hL : a.p * 2 ^ t * b.q = a.p * (b.q * 2 ^ t) := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ t) b.q]
  have hR : b.p * (a.q * 3 ^ t) = b.p * 3 ^ t * a.q := by
    rw [Nat.mul_assoc, Nat.mul_comm a.q (3 ^ t), ← Nat.mul_assoc]
  rw [hL, hR]

/-- Exact scaling ξ ↦ ξ · (3/2)^t on ℝ_{>0}. -/
def PosReal.scale32 (t : Nat) (ξ : PosReal) : PosReal where
  L q := ξ.L (q.mul23 t)
  nonempty := by
    obtain ⟨r, hr⟩ := ξ.nonempty
    refine ⟨r.mul32 t, ?_⟩
    have heq : ∀ a, a.lt r → ξ.L a := fun a h => ξ.downward a r h hr
    -- Use r.mul32 t whose mul23 t equals r (same rational value)
    obtain ⟨b, hrb, hLb⟩ := ξ.open_cut r hr
    refine ξ.downward ((r.mul32 t).mul23 t) b ?_ hLb
    unfold QPos.lt QPos.mul23 QPos.mul32 at *
    have hL : r.p * 3 ^ t * 2 ^ t * b.q = (r.p * b.q) * (3 ^ t * 2 ^ t) := by
      rw [Nat.mul_assoc r.p (3 ^ t) (2 ^ t), Nat.mul_right_comm r.p (3 ^ t * 2 ^ t) b.q]
    have hR : b.p * (r.q * 2 ^ t * 3 ^ t) = (b.p * r.q) * (3 ^ t * 2 ^ t) := by
      rw [Nat.mul_assoc r.q (2 ^ t) (3 ^ t), Nat.mul_comm (2 ^ t) (3 ^ t), ← Nat.mul_assoc]
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_right hrb (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  bounded := by
    obtain ⟨r, hr⟩ := ξ.bounded
    refine ⟨r.mul32 t, ?_⟩
    intro hL
    -- ((r.mul32 t).mul23 t) has same rational value as r; by open_cut we get b > r in L, contradicting ¬ξ.L r
    obtain ⟨b, hlt, hLb⟩ := ξ.open_cut ((r.mul32 t).mul23 t) hL
    have hrb : r.lt b := by
      unfold QPos.lt QPos.mul23 QPos.mul32 at *
      have hL1 : r.p * 3 ^ t * 2 ^ t * b.q = (r.p * b.q) * (3 ^ t * 2 ^ t) := by
        rw [Nat.mul_assoc r.p (3 ^ t) (2 ^ t), Nat.mul_right_comm r.p (3 ^ t * 2 ^ t) b.q]
      have hR1 : b.p * (r.q * 2 ^ t * 3 ^ t) = (b.p * r.q) * (3 ^ t * 2 ^ t) := by
        rw [Nat.mul_assoc r.q (2 ^ t) (3 ^ t), Nat.mul_comm (2 ^ t) (3 ^ t), ← Nat.mul_assoc]
      rw [hL1, hR1] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    exact hr (ξ.downward r b hrb hLb)
  downward a b hab hLb := ξ.downward _ _ (QPos.mul23_lt hab) hLb
  open_cut a hLa := by
    obtain ⟨b, hlt, hLb⟩ := ξ.open_cut (a.mul23 t) hLa
    -- Take c = mid a (b.mul32 t)
    have hlt' : a.lt (b.mul32 t) := (QPos.mul23_mul32_lt_iff t a b).mp hlt
    refine ⟨a.mid (b.mul32 t), QPos.lt_mid hlt', ?_⟩
    have hc : (a.mid (b.mul32 t)).lt (b.mul32 t) := QPos.mid_lt hlt'
    exact ξ.downward _ b ((QPos.mul23_mul32_lt_iff t _ b).mpr hc) hLb

/-- Exact floor-and-fractional-part-less-than-half predicate on ℝ_{>0}:
    `HasFloorFractLtHalf x n` means `n ≤ x < n + 1/2`, i.e., ⌊x⌋ = n and {x} ∈ [0, 1/2). -/
def HasFloorFractLtHalf (x : PosReal) (n : Nat) : Prop :=
  (∀ q : QPos, q.p < n * q.q → x.L q) ∧
  (∃ q : QPos, 2 * q.p < (2 * n + 1) * q.q ∧ ¬ x.L q)

/-- Mahler's 1968 Z-number predicate on ℝ_{>0}:
    ξ > 0 has {ξ · (3/2)^t} ∈ [0, 1/2) for every t ≥ 0. -/
def IsMahlerZNumber (ξ : PosReal) : Prop :=
  ∀ t : Nat, ∃ y : Nat, HasFloorFractLtHalf (ξ.scale32 t) y

/-- Helper: 3^k ≥ 2^k * (k / 2 + 1), in fact 2 * 3^k ≥ (k + 2) * 2^k (so (3/2)^k → ∞). -/
theorem three_pow_ge_linear_two_pow : ∀ k, (k + 2) * 2 ^ k ≤ 2 * 3 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := three_pow_ge_linear_two_pow k
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2, h3]
    have hmul3 : 3 * ((k + 2) * 2 ^ k) ≤ 3 * (2 * 3 ^ k) := Nat.mul_le_mul_left 3 ih
    have hstep : (k + 1 + 2) * (2 * 2 ^ k) ≤ 3 * ((k + 2) * 2 ^ k) := by
      have hL : (k + 1 + 2) * (2 * 2 ^ k) = (2 * k + 6) * 2 ^ k := by
        rw [← Nat.mul_assoc]; congr 1; omega
      have hR : 3 * ((k + 2) * 2 ^ k) = (3 * k + 6) * 2 ^ k := by
        rw [← Nat.mul_assoc, Nat.mul_add]
      rw [hL, hR]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- Helper: if x has floor y (with {x} < 1/2) and x' = (3/2) * x has floor y' (with {x'} < 1/2),
    then 2 * y' = 3 * y + (y % 2)! -/
theorem mahler_step_recurrence (ξ : PosReal) (t y y' : Nat)
    (hy  : HasFloorFractLtHalf (ξ.scale32 t) y)
    (hy' : HasFloorFractLtHalf (ξ.scale32 (t + 1)) y') :
    2 * y' = 3 * y + y % 2 := by
  obtain ⟨hlo, ⟨q, hq_lt, hq_notL⟩⟩ := hy
  obtain ⟨hlo', ⟨q', hq'_lt, hq'_notL⟩⟩ := hy'
  -- Part 1: 2 * y' ≤ 3 * y + 1 (i.e., y' < (3/2)*(y + 1/2) = (6y + 3)/4)
  have hupper : 2 * y' ≤ 3 * y + 1 := Classical.byContradiction fun h => by
    have hge : 3 * y + 2 ≤ 2 * y' := by omega
    -- Then (3/2) * q < y' because q < y + 1/2 ⇒ (3/2) q < (3/2) y + 3/4 ≤ y' - 1/4 < y'!
    let q32 : QPos := ⟨3 * q.p, 2 * q.q, Nat.mul_pos (by omega) q.hp, Nat.mul_pos (by omega) q.hq⟩
    have hq32_lt_y' : q32.p < y' * q32.q := by
      show 3 * q.p < y' * (2 * q.q)
      have h1 : 2 * (3 * q.p) = 3 * (2 * q.p) := by omega
      have h2 : 3 * (2 * q.p) < 3 * ((2 * y + 1) * q.q) := Nat.mul_lt_mul_of_pos_left hq_lt (by omega)
      have h3 : 3 * ((2 * y + 1) * q.q) = (6 * y + 3) * q.q := by
        rw [← Nat.mul_assoc]; congr 1; omega
      have h4 : (6 * y + 3) * q.q < (4 * y') * q.q :=
        Nat.mul_lt_mul_of_pos_right (by omega) q.hq
      have h5 : (4 * y') * q.q = 2 * (y' * (2 * q.q)) := by
        rw [Nat.mul_left_comm y' 2 q.q, ← Nat.mul_assoc, ← Nat.mul_assoc]
      omega
    have hL' : (ξ.scale32 (t + 1)).L q32 := hlo' q32 hq32_lt_y'
    -- But q32.mul23 (t+1) has the exact same rational value as q.mul23 t!
    obtain ⟨b, hlt, hLb⟩ := ξ.open_cut (q32.mul23 (t + 1)) hL'
    have hqb : (q.mul23 t).lt b := by
      unfold QPos.lt QPos.mul23 at *
      have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
      have h3 : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
      change 3 * q.p * 2 ^ (t + 1) * b.q < b.p * (2 * q.q * 3 ^ (t + 1)) at hlt
      rw [h2, h3] at hlt
      have hL_eq : 3 * q.p * (2 * 2 ^ t) * b.q = 6 * (q.p * 2 ^ t * b.q) := by
        have h1 : 3 * q.p * (2 * 2 ^ t) = 6 * (q.p * 2 ^ t) := by
          rw [Nat.mul_assoc 3 q.p (2 * 2 ^ t), Nat.mul_left_comm q.p 2 (2 ^ t), ← Nat.mul_assoc 3 2]
        rw [h1, Nat.mul_assoc]
      have hR_eq : b.p * (2 * q.q * (3 * 3 ^ t)) = 6 * (b.p * (q.q * 3 ^ t)) := by
        have h1 : 2 * q.q * (3 * 3 ^ t) = 6 * (q.q * 3 ^ t) := by
          rw [Nat.mul_assoc 2 q.q (3 * 3 ^ t), Nat.mul_left_comm q.q 3 (3 ^ t), ← Nat.mul_assoc 2 3]
        rw [h1, Nat.mul_left_comm]
      rw [hL_eq, hR_eq] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    exact hq_notL (ξ.downward _ b hqb hLb)
  -- Part 2: 3 * y ≤ 2 * y' (i.e., y < (2/3)*(y' + 1/2) = (2y' + 1)/3)
  have hlower : 3 * y ≤ 2 * y' := Classical.byContradiction fun h => by
    have hgt : 2 * y' + 1 ≤ 3 * y := by omega
    -- Then (2/3) * q' < y because 2*q' < 2*y' + 1 ≤ 3*y ⇒ 2*q'.p < 3*y*q'.q!
    let q23 : QPos := ⟨2 * q'.p, 3 * q'.q, Nat.mul_pos (by omega) q'.hp, Nat.mul_pos (by omega) q'.hq⟩
    have hq23_lt_y : q23.p < y * q23.q := by
      show 2 * q'.p < y * (3 * q'.q)
      have h1 : (2 * y' + 1) * q'.q ≤ (3 * y) * q'.q := Nat.mul_le_mul_right q'.q hgt
      have h2 : (3 * y) * q'.q = y * (3 * q'.q) := by
        rw [Nat.mul_comm 3 y, Nat.mul_assoc]
      omega
    have hL : (ξ.scale32 t).L q23 := hlo q23 hq23_lt_y
    obtain ⟨b, hlt, hLb⟩ := ξ.open_cut (q23.mul23 t) hL
    have hq'b : (q'.mul23 (t + 1)).lt b := by
      unfold QPos.lt QPos.mul23 at *
      dsimp only at hlt ⊢
      have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
      have h3 : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2, h3]
      have hL_eq : q'.p * (2 * 2 ^ t) * b.q = 2 * q'.p * 2 ^ t * b.q := by
        rw [Nat.mul_left_comm q'.p 2 (2 ^ t), ← Nat.mul_assoc]
      have hR_eq : b.p * (q'.q * (3 * 3 ^ t)) = b.p * (3 * q'.q * 3 ^ t) := by
        rw [Nat.mul_left_comm q'.q 3 (3 ^ t), Nat.mul_assoc]
      rw [hL_eq, hR_eq]
      exact hlt
    exact hq'_notL (ξ.downward _ b hq'b hLb)
  omega

/-- Half 1 (Z-number ⟹ positive integer Z-admissible orbit):
    If a positive real ξ ∈ ℝ_{>0} satisfies {ξ · (3/2)^t} < 1/2 for all t ≥ 0,
    then there exists a positive integer orbit 2*y(t+1) = 3*y(t) + ε(t) (y(0) ≥ 1)
    whose binary pattern ε is Z-admissible (r_t(ε) < 1/2 for all t ≥ 0). -/
theorem mahler_Z_number_to_positive_ZAdmissible_orbit (ξ : PosReal)
    (hZ : IsMahlerZNumber ξ) :
    ∃ y ε, PosOrbit y ε ∧ ZAdmissible ε := by
  -- Extract the floor sequence y(t) via Classical.choose
  let y : Nat → Nat := fun t => Classical.choose (hZ t)
  have hy : ∀ t, HasFloorFractLtHalf (ξ.scale32 t) (y t) :=
    fun t => Classical.choose_spec (hZ t)
  let ε : Nat → Nat := fun t => y t % 2
  have hbin : IsBinary ε := fun t => by show y t % 2 ≤ 1; omega
  have hstep : ∀ t, 2 * y (t + 1) = 3 * y t + ε t :=
    fun t => mahler_step_recurrence ξ t (y t) (y (t + 1)) (hy t) (hy (t + 1))
  -- Prove ZAdmissible ε: at every t, pick q < y(t) + 1/2 with ¬(scale32 t ξ).L q
  have hz : ZAdmissible ε := by
    intro t
    obtain ⟨_, ⟨q, hq_lt, hq_notL⟩⟩ := hy t
    -- Gap δ = (2*y t + 1)*q.q - 2*q.p ≥ 1. Pick N ≥ 1 with 2^N * (2*q.q) < 3^N * δ (using N = 4*q.q).
    let N : Nat := 4 * q.q
    have hN1 : 1 ≤ N := by have := q.hq; omega
    refine ⟨N, hN1, ?_⟩
    -- First show: 2^N * y(t+N) / 3^N ≤ q, i.e., (3^N * y t + S ε t N) * q.q ≤ q.p * 3^N.
    -- Suppose for contradiction q.p * 3^N < (3^N * y t + S ε t N) * q.q = 2^N * y(t+N) * q.q.
    have hbound : (3 ^ N * y t + S ε t N) * q.q ≤ q.p * 3 ^ N := Classical.byContradiction fun hlt => by
      have hgt : q.p * 3 ^ N < (3 ^ N * y t + S ε t N) * q.q := by omega
      rw [← orbit_tail_identity y ε hstep t N] at hgt
      -- Then q.mul32 N < y(t+N), so q.mul32 N ∈ L(ξ.scale32 (t+N))
      have hqN_lt : (q.mul32 N).p < y (t + N) * (q.mul32 N).q := by
        show q.p * 3 ^ N < y (t + N) * (q.q * 2 ^ N)
        have hR : y (t + N) * (q.q * 2 ^ N) = 2 ^ N * y (t + N) * q.q := by
          rw [Nat.mul_comm (q.q) (2 ^ N), ← Nat.mul_assoc, Nat.mul_comm (y (t + N)) (2 ^ N)]
        rw [hR]; exact hgt
      have hLN : (ξ.scale32 (t + N)).L (q.mul32 N) := (hy (t + N)).1 (q.mul32 N) hqN_lt
      -- But ((q.mul32 N).mul23 (t + N)) has the exact same rational value as q.mul23 t!
      obtain ⟨b, hb_lt, hb_L⟩ := ξ.open_cut ((q.mul32 N).mul23 (t + N)) hLN
      have hqb : (q.mul23 t).lt b := by
        unfold QPos.lt QPos.mul23 QPos.mul32 at *
        dsimp only at hb_lt ⊢
        have h2 : 2 ^ (t + N) = 2 ^ t * 2 ^ N := Nat.pow_add 2 t N
        have h3 : 3 ^ (t + N) = 3 ^ t * 3 ^ N := Nat.pow_add 3 t N
        rw [h2, h3] at hb_lt
        have hL_eq : q.p * 3 ^ N * (2 ^ t * 2 ^ N) * b.q = (q.p * 2 ^ t * b.q) * (3 ^ N * 2 ^ N) := by
          have h1 : q.p * 3 ^ N * (2 ^ t * 2 ^ N) = (q.p * 2 ^ t) * (3 ^ N * 2 ^ N) := by
            rw [Nat.mul_assoc q.p (3 ^ N), Nat.mul_left_comm (3 ^ N) (2 ^ t) (2 ^ N), ← Nat.mul_assoc]
          rw [h1, Nat.mul_assoc, Nat.mul_comm (3 ^ N * 2 ^ N) b.q, ← Nat.mul_assoc]
        have hR_eq : b.p * (q.q * 2 ^ N * (3 ^ t * 3 ^ N)) = (b.p * (q.q * 3 ^ t)) * (3 ^ N * 2 ^ N) := by
          have h1 : q.q * 2 ^ N * (3 ^ t * 3 ^ N) = (q.q * 3 ^ t) * (3 ^ N * 2 ^ N) := by
            rw [Nat.mul_assoc q.q (2 ^ N), Nat.mul_left_comm (2 ^ N) (3 ^ t) (3 ^ N),
                Nat.mul_comm (2 ^ N) (3 ^ N), ← Nat.mul_assoc]
          rw [h1, ← Nat.mul_assoc]
        rw [hL_eq, hR_eq] at hb_lt
        exact Nat.lt_of_mul_lt_mul_right hb_lt
      exact hq_notL (ξ.downward _ b hqb hb_L)
    -- Combine hbound with 2*q.p + 1 ≤ (2*y t + 1)*q.q and (N + 2) * 2^N ≤ 2 * 3^N!
    have hpow := three_pow_ge_linear_two_pow N
    have h2q : 2 * q.q * 2 ^ N < 3 ^ N := by
      have : 2 * (2 * q.q * 2 ^ N) < 2 * 3 ^ N := by
        have h1 : 2 * (2 * q.q * 2 ^ N) = (4 * q.q) * 2 ^ N := by
          rw [← Nat.mul_assoc]; congr 1; omega
        have h2 : (4 * q.q) * 2 ^ N < (4 * q.q + 2) * 2 ^ N :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
        exact Nat.lt_of_lt_of_le (by rw [h1]; exact h2) hpow
      omega
    -- Multiply (2 * S ε t N + 2 * 2^N) by q.q and compare to 3^N * q.q:
    have hmul_q : (2 * S ε t N + 2 * 2 ^ N) * q.q < 3 ^ N * q.q := by
      have h1 : 2 * (3 ^ N * y t + S ε t N) * q.q ≤ 2 * q.p * 3 ^ N := by
        have := Nat.mul_le_mul_left 2 hbound
        have hL : 2 * ((3 ^ N * y t + S ε t N) * q.q) = 2 * (3 ^ N * y t + S ε t N) * q.q := by
          rw [Nat.mul_assoc]
        have hR : 2 * (q.p * 3 ^ N) = 2 * q.p * 3 ^ N := by rw [Nat.mul_assoc]
        omega
      have h2 : (2 * q.p + 1) * 3 ^ N ≤ (2 * y t + 1) * q.q * 3 ^ N :=
        Nat.mul_le_mul_right (3 ^ N) hq_lt
      have h3 : 2 * (3 ^ N * y t + S ε t N) * q.q =
                2 * y t * q.q * 3 ^ N + 2 * S ε t N * q.q := by
        rw [Nat.mul_add, Nat.add_mul]
        congr 1
        rw [Nat.mul_comm (3 ^ N) (y t), ← Nat.mul_assoc 2 (y t) (3 ^ N),
            Nat.mul_right_comm (2 * y t) (3 ^ N) q.q]
      have h4 : (2 * y t + 1) * q.q * 3 ^ N = 2 * y t * q.q * 3 ^ N + 3 ^ N * q.q := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm q.q (3 ^ N)]
      have h5 : (2 * q.p + 1) * 3 ^ N = 2 * q.p * 3 ^ N + 3 ^ N := by
        rw [Nat.add_mul, Nat.one_mul]
      have h6 : 2 * S ε t N * q.q + 3 ^ N ≤ 3 ^ N * q.q := by omega
      have h7 : (2 * S ε t N + 2 * 2 ^ N) * q.q = 2 * S ε t N * q.q + 2 * q.q * 2 ^ N := by
        rw [Nat.add_mul]
        congr 1
        rw [Nat.mul_assoc 2 (2 ^ N) q.q, Nat.mul_comm (2 ^ N) q.q, ← Nat.mul_assoc]
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul_q
  -- Shift to a positive seed y(t0) ≥ 1 using ξ.nonempty:
  obtain ⟨r, hrL⟩ := ξ.nonempty
  -- Pick t0 = 2 * r.q so (3/2)^t0 * r > 1, forcing y(t0) ≥ 1!
  let t0 : Nat := 2 * r.q
  have hyt0 : 1 ≤ y t0 := Classical.byContradiction fun h0 => by
    have hy0 : y t0 = 0 := by omega
    obtain ⟨_, ⟨q, hq_lt, hq_notL⟩⟩ := hy t0
    rw [hy0] at hq_lt
    -- q < 1/2, while r * (3/2)^t0 ≥ 1 > 1/2 > q ⇒ q ∈ L(ξ.scale32 t0), contradiction!
    have hpow := three_pow_ge_linear_two_pow t0
    have hq_lt_r32 : (q.mul23 t0).lt r := by
      unfold QPos.lt QPos.mul23
      dsimp only
      -- Need: q.p * 2^t0 * r.q < r.p * (q.q * 3^t0).
      -- Since 2*q.p < q.q and (2*r.q + 2)*2^t0 ≤ 2*3^t0 and r.p ≥ 1:
      have h1 : 2 * (q.p * 2 ^ t0 * r.q) = (2 * q.p) * (r.q * 2 ^ t0) := by
        rw [Nat.mul_assoc q.p (2 ^ t0) r.q, Nat.mul_comm (2 ^ t0) r.q, ← Nat.mul_assoc]
      have h2 : (2 * q.p) * (r.q * 2 ^ t0) < q.q * (r.q * 2 ^ t0) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos r.hq (Nat.pow_pos (by omega)))
      have h3 : r.q * 2 ^ t0 < 3 ^ t0 := by
        have hlt1 : 2 * r.q * 2 ^ t0 < (2 * r.q + 2) * 2 ^ t0 :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
        have hlt2 : 2 * (r.q * 2 ^ t0) < 2 * 3 ^ t0 := by
          have : 2 * (r.q * 2 ^ t0) = 2 * r.q * 2 ^ t0 := by rw [Nat.mul_assoc]
          exact Nat.lt_of_lt_of_le (by rw [this]; exact hlt1) hpow
        omega
      have h4 : q.q * (r.q * 2 ^ t0) < q.q * 3 ^ t0 :=
        Nat.mul_lt_mul_of_pos_left h3 q.hq
      have h5 : q.q * 3 ^ t0 ≤ r.p * (q.q * 3 ^ t0) :=
        Nat.le_mul_of_pos_left _ r.hp
      omega
    exact hq_notL (ξ.downward _ r hq_lt_r32 hrL)
  refine ⟨fun k => y (t0 + k), fun k => ε (t0 + k),
          ⟨fun k => hbin (t0 + k), by simpa using hyt0, fun k => ?_⟩, ?_⟩
  · have h := hstep (t0 + k)
    have hidx : t0 + (k + 1) = (t0 + k) + 1 := by omega
    rw [hidx]; exact h
  · intro k
    obtain ⟨N, hN1, hN⟩ := hz (t0 + k)
    refine ⟨N, hN1, ?_⟩
    have hSeq : ∀ M, S (fun j => ε (t0 + j)) k M = S ε (t0 + k) M := by
      intro M
      induction M with
      | zero => simp [S]
      | succ m ihm =>
        simp only [S]; rw [ihm]
        have hidx : t0 + (k + m) = t0 + k + m := by omega
        rw [hidx]
    rw [hSeq N]; exact hN

/-- Helper: S_N(ε, t) / 3^N is non-decreasing in N:
    S_N(ε, t) * 3^k ≤ S_{N+k}(ε, t). -/
theorem S_mono_scaled (ε : Nat → Nat) (t N k : Nat) :
    3 ^ k * S ε t N ≤ S ε t (N + k) := by
  rw [S_add ε t N k]
  omega

/-- Half 2 (positive integer Z-admissible orbit ⟹ Mahler Z-number ξ ∈ ℝ_{>0}):
    Given a positive integer orbit 2*y(t+1) = 3*y(t) + ε(t) (y(0) ≥ 1) with ZAdmissible ε,
    construct the concrete Dedekind real ξ = y(0) + r_0(ε) ∈ ℝ_{>0} and prove IsMahlerZNumber ξ! -/
theorem positive_ZAdmissible_orbit_to_mahler_Z_number (y ε : Nat → Nat)
    (horb : PosOrbit y ε) (hz : ZAdmissible ε) :
    ∃ ξ : PosReal, IsMahlerZNumber ξ := by
  -- Concrete Dedekind cut for ξ = y(0) + r_0(ε):
  -- q ∈ L(ξ) ⟺ ∃ N ≥ 1, q.p * 3^N < (3^N * y 0 + S ε 0 N) * q.q
  let ξ : PosReal := {
    L := fun q => ∃ N, 1 ≤ N ∧ q.p * 3 ^ N < (3 ^ N * y 0 + S ε 0 N) * q.q
    nonempty := by
      -- 1/2 < 1 ≤ y(0) + r_0(ε)
      refine ⟨⟨1, 2, by omega, by omega⟩, 1, by omega, ?_⟩
      dsimp only
      have hy0 := horb.pos0
      have h31 : 3 ^ 1 = 3 := by decide
      rw [h31]; omega
    bounded := by
      -- y(0) + 1 ∉ L(ξ) because S_N(ε, 0) < 3^N for all N!
      refine ⟨⟨y 0 + 1, 1, by omega, by omega⟩, ?_⟩
      rintro ⟨N, _, hlt⟩
      dsimp only at hlt
      have hS := S_add_two_pow_le_three_pow ε horb.bin 0 N
      have h2pos : 0 < 2 ^ N := Nat.pow_pos (by omega)
      have h1 : (y 0 + 1) * 3 ^ N = 3 ^ N * y 0 + 3 ^ N := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    downward := by
      intro a b hab ⟨N, hN1, hNb⟩
      refine ⟨N, hN1, ?_⟩
      unfold QPos.lt at hab
      -- a.p * b.q < b.p * a.q and b.p * 3^N < M * b.q ⇒ a.p * 3^N < M * a.q
      have h1 : a.p * b.q * 3 ^ N < b.p * a.q * 3 ^ N :=
        Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
      have h2 : b.p * 3 ^ N * a.q < (3 ^ N * y 0 + S ε 0 N) * b.q * a.q :=
        Nat.mul_lt_mul_of_pos_right hNb a.hq
      have heq1 : b.p * a.q * 3 ^ N = b.p * 3 ^ N * a.q := by
        rw [Nat.mul_assoc, Nat.mul_comm a.q (3 ^ N), ← Nat.mul_assoc]
      have hlt : a.p * b.q * 3 ^ N < (3 ^ N * y 0 + S ε 0 N) * b.q * a.q :=
        Nat.lt_trans h1 (by rw [heq1]; exact h2)
      have heqL : a.p * b.q * 3 ^ N = b.q * (a.p * 3 ^ N) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm]
      have heqR : (3 ^ N * y 0 + S ε 0 N) * b.q * a.q = b.q * ((3 ^ N * y 0 + S ε 0 N) * a.q) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm]
      rw [heqL, heqR] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    open_cut := by
      intro a ⟨N, hN1, hNa⟩
      -- Take b = mid a ((3^N * y 0 + S ε 0 N) / 3^N)
      let hi : QPos := ⟨3 ^ N * y 0 + S ε 0 N, 3 ^ N,
                        Nat.add_pos_left (Nat.mul_pos (Nat.pow_pos (by omega)) horb.pos0) _,
                        Nat.pow_pos (by omega)⟩
      have hlt : a.lt hi := hNa
      refine ⟨a.mid hi, QPos.lt_mid hlt, N, hN1, QPos.mid_lt hlt⟩
  }
  refine ⟨ξ, fun t => ⟨y t, ?_, ?_⟩⟩
  · -- Lower bound: ∀ q < y(t), q ∈ L(ξ.scale32 t)
    intro q hq
    show ∃ N, 1 ≤ N ∧ (q.mul23 t).p * 3 ^ N < (3 ^ N * y 0 + S ε 0 N) * (q.mul23 t).q
    refine ⟨t + 1, by omega, ?_⟩
    -- Exact identity: 2^t * (3^1 * y t + S ε t 1) = 3^(t+1) * y 0 + S ε 0 (t+1)
    have hid := exact_Z_number_scaling_identity y ε horb.step t 1
    show q.p * 2 ^ t * 3 ^ (t + 1) < (3 ^ (t + 1) * y 0 + S ε 0 (t + 1)) * (q.q * 3 ^ t)
    rw [← hid]
    have hL : q.p * 2 ^ t * 3 ^ (t + 1) = (q.p) * (2 ^ t * (3 * 3 ^ t)) := by
      have h3 : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h3, Nat.mul_assoc]
    have hR1 : 2 ^ t * (3 ^ 1 * y t) * (q.q * 3 ^ t) ≤
               2 ^ t * (3 ^ 1 * y t + S ε t 1) * (q.q * 3 ^ t) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have hR2 : 2 ^ t * (3 ^ 1 * y t) * (q.q * 3 ^ t) = (y t * q.q) * (2 ^ t * (3 * 3 ^ t)) := by
      have h31 : 3 ^ 1 = 3 := by decide
      rw [h31]
      have h1 : 2 ^ t * (3 * y t) * (q.q * 3 ^ t) = (y t * q.q) * (2 ^ t * (3 * 3 ^ t)) := by
        rw [Nat.mul_comm 3 (y t), ← Nat.mul_assoc (2 ^ t) (y t) 3,
            Nat.mul_comm (2 ^ t) (y t), Nat.mul_assoc (y t) (2 ^ t) 3,
            Nat.mul_assoc (y t) (2 ^ t * 3) (q.q * 3 ^ t),
            Nat.mul_left_comm (2 ^ t * 3) q.q (3 ^ t), ← Nat.mul_assoc (y t) q.q,
            Nat.mul_assoc (2 ^ t) 3 (3 ^ t)]
      exact h1
    have hstrict : q.p * (2 ^ t * (3 * 3 ^ t)) < (y t * q.q) * (2 ^ t * (3 * 3 ^ t)) :=
      Nat.mul_lt_mul_of_pos_right hq (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))))
    rw [hL]
    exact Nat.lt_of_lt_of_le hstrict (by rw [← hR2]; exact hR1)
  · -- Strict upper bound: ∃ q < y(t) + 1/2, ¬ (ξ.scale32 t).L q
    obtain ⟨N, hN1, hN⟩ := hz t
    -- Choose q := (3^N * y t + S ε t N + 2^N) / 3^N!
    let q : QPos := ⟨3 ^ N * y t + S ε t N + 2 ^ N, 3 ^ N,
                     Nat.add_pos_right _ (Nat.pow_pos (by omega)),
                     Nat.pow_pos (by omega)⟩
    refine ⟨q, ?_, ?_⟩
    · -- 2 * q.p < (2 * y t + 1) * q.q
      show 2 * (3 ^ N * y t + S ε t N + 2 ^ N) < (2 * y t + 1) * 3 ^ N
      have hR : (2 * y t + 1) * 3 ^ N = 2 * (3 ^ N * y t) + 3 ^ N := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (y t) (3 ^ N)]
      rw [hR]; omega
    · -- ¬ (ξ.scale32 t).L q: for every M ≥ 1, q * (2/3)^t ≥ y 0 + S_M(ε, 0)/3^M
      rintro ⟨M, _, hM⟩
      -- Lift M to K := t + N + M so K ≥ M and K = t + (N + M)
      let K : Nat := t + N + M
      have hMK : M ≤ K := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hMK
      -- Since S_M/3^M ≤ S_K/3^K, hM implies the same strict inequality at K!
      have hK : (q.mul23 t).p * 3 ^ K < (3 ^ K * y 0 + S ε 0 K) * (q.mul23 t).q := by
        rw [hd]
        have h3 : 3 ^ (M + d) = 3 ^ d * 3 ^ M := by rw [Nat.pow_add, Nat.mul_comm]
        rw [h3]
        have hmul : 3 ^ d * ((q.mul23 t).p * 3 ^ M) < 3 ^ d * ((3 ^ M * y 0 + S ε 0 M) * (q.mul23 t).q) :=
          Nat.mul_lt_mul_of_pos_left hM (Nat.pow_pos (by omega))
        have hL_eq : (q.mul23 t).p * (3 ^ d * 3 ^ M) = 3 ^ d * ((q.mul23 t).p * 3 ^ M) := by
          rw [Nat.mul_left_comm]
        have hSmono : 3 ^ d * S ε 0 M ≤ S ε 0 (M + d) := S_mono_scaled ε 0 M d
        have hR_le : 3 ^ d * ((3 ^ M * y 0 + S ε 0 M) * (q.mul23 t).q) ≤
                     (3 ^ d * 3 ^ M * y 0 + S ε 0 (M + d)) * (q.mul23 t).q := by
          rw [← Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc (3 ^ d) (3 ^ M) (y 0)]
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hSmono _)
        rw [hL_eq]
        exact Nat.lt_of_lt_of_le hmul hR_le
      -- Now use exact_Z_number_scaling_identity at (t, N + M):
      have hid := exact_Z_number_scaling_identity y ε horb.step t (N + M)
      have hidx : t + (N + M) = K := by omega
      rw [hidx] at hid
      -- Also S_{N+M}(ε, t) = 3^M * S_N(ε, t) + 2^N * S_M(ε, t+N) ≤ 3^M * S_N(ε, t) + 2^N * 3^M
      have hS_ub : S ε t (N + M) ≤ 3 ^ M * (S ε t N + 2 ^ N) := by
        rw [S_add ε t N M, Nat.mul_add]
        have hrem := S_add_two_pow_le_three_pow ε horb.bin (t + N) M
        have h1 : 2 ^ N * S ε (t + N) M ≤ 2 ^ N * 3 ^ M :=
          Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right _ _) hrem)
        rw [Nat.mul_comm (3 ^ M) (2 ^ N)]
        exact Nat.add_le_add_left h1 _
      -- Compare LHS and RHS of hK:
      -- LHS = (3^N * y t + S ε t N + 2^N) * 2^t * 3^K
      -- RHS = (3^K * y 0 + S ε 0 K) * (3^N * 3^t) = 2^t * (3^(N+M) * y t + S ε t (N+M)) * 3^(t+N)
      --     ≤ 2^t * (3^M * (3^N * y t + S ε t N + 2^N)) * 3^(t+N) = LHS! Contradiction!
      show False
      change (3 ^ N * y t + S ε t N + 2 ^ N) * 2 ^ t * 3 ^ K <
             (3 ^ K * y 0 + S ε 0 K) * (3 ^ N * 3 ^ t) at hK
      rw [← hid] at hK
      have hR_ub : 2 ^ t * (3 ^ (N + M) * y t + S ε t (N + M)) ≤
                   2 ^ t * (3 ^ M * (3 ^ N * y t + S ε t N + 2 ^ N)) := by
        apply Nat.mul_le_mul_left
        have h3NM : 3 ^ (N + M) * y t = 3 ^ M * (3 ^ N * y t) := by
          rw [Nat.pow_add, Nat.mul_comm (3 ^ N) (3 ^ M), Nat.mul_assoc]
        rw [h3NM, Nat.mul_add, Nat.mul_add]
        rw [Nat.mul_add] at hS_ub
        omega
      have hR_le : 2 ^ t * (3 ^ (N + M) * y t + S ε t (N + M)) * (3 ^ N * 3 ^ t) ≤
                   (3 ^ N * y t + S ε t N + 2 ^ N) * 2 ^ t * 3 ^ K := by
        have h1 := Nat.mul_le_mul_right (3 ^ N * 3 ^ t) hR_ub
        have hEq : 2 ^ t * (3 ^ M * (3 ^ N * y t + S ε t N + 2 ^ N)) * (3 ^ N * 3 ^ t) =
                   (3 ^ N * y t + S ε t N + 2 ^ N) * 2 ^ t * 3 ^ K := by
          have h3K : 3 ^ K = 3 ^ M * (3 ^ N * 3 ^ t) := by
            have : K = M + (N + t) := by omega
            rw [this, Nat.pow_add, Nat.pow_add]
          rw [h3K]
          have ha : 2 ^ t * (3 ^ M * (3 ^ N * y t + S ε t N + 2 ^ N)) =
                    (3 ^ N * y t + S ε t N + 2 ^ N) * 2 ^ t * 3 ^ M := by
            rw [Nat.mul_comm (3 ^ M), ← Nat.mul_assoc, Nat.mul_comm (2 ^ t)]
          rw [ha, Nat.mul_assoc]
        rw [← hEq]
        exact h1
      omega

/-- MASTER KERNEL-VERIFIED BIDIRECTIONAL EQUIVALENCE:
    Mahler's 1968 Z-number conjecture over ℝ_{>0} (concrete Dedekind reals `PosReal`)
    holds if and only if there is no positive integer 3/2-orbit with a Z-admissible word! -/
theorem full_mahler_iff_positive_ZAdmissible_orbit :
    (∃ ξ : PosReal, IsMahlerZNumber ξ) ↔ (∃ y ε, PosOrbit y ε ∧ ZAdmissible ε) :=
  ⟨fun ⟨ξ, hZ⟩ => mahler_Z_number_to_positive_ZAdmissible_orbit ξ hZ,
   fun ⟨y, ε, horb, hz⟩ => positive_ZAdmissible_orbit_to_mahler_Z_number y ε horb hz⟩

#print axioms orbit_tail_identity
#print axioms shift_to_positive_seed
#print axioms exact_Z_number_scaling_identity
#print axioms gap1_not_ZAdmissible
#print axioms gap2_forces_five_zeros
#print axioms periodic_2_6_not_ZAdmissible
#print axioms minGapGe3_is_ZAdmissible
#print axioms w1_is_ZAdmissible
#print axioms w1_not_in_any_KK1
#print axioms w35_is_ZAdmissible
#print axioms w35_not_in_any_KK1
#print axioms word_level_converse_false
#print axioms mahler_Z_number_to_positive_ZAdmissible_orbit
#print axioms positive_ZAdmissible_orbit_to_mahler_Z_number
#print axioms full_mahler_iff_positive_ZAdmissible_orbit

end MahlerZAdmissible
