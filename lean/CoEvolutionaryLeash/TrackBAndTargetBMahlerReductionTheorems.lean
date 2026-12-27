/-
  Module #93: TrackBAndTargetBMahlerReductionTheorems.lean
  Pure Lean 4.37.0-rc1 Kernel Formalization (zero Mathlib, zero sorry,
  zero admit, zero native_decide, zero custom axioms).

  Unconditional End-to-End Reductions to Full Mahler's Z-Number Conjecture
  (No Immortal Positive Integer Orbit):
    1. Track B Target 1 (I_K = ∅ for all K ≥ K0) ⟹ No immortal a ≥ 1.
    2. Track B Target 2 (I_K = ∅ for infinitely many K) ⟹ No immortal a ≥ 1.
    3. Track B Target 4 (No infinite T-orbit inside ⋃_K I_K) ⟹ No immortal a ≥ 1.
    4. Global Target B exact weighted-population transfer:
         2 * L_int (n + 1) = 15 * L_int n + 3 * D_int n   (for all n ≥ 1),
       global upper bound L_int n ≤ 5^(n - 1) * 2^n,
       immortal odd-seed window spike ∃ n_* ∈ [5N, 10N), 3 * 4^(s_2(a)) * L_int n_* > 2 * 8^n_*,
       and full Target B ⟹ No immortal a ≥ 1:
         (liminf_{N→∞} max_{N ≤ n ≤ 10N} D_n^{pop}(1/4) ≤ 0) ⟹ ¬ ∃ a ≥ 1, Immortal a.
-/

namespace TrackBAndTargetBMahlerReduction

-- ============================================================================
-- Section 1: Exact Mahler Dynamics, Unrolling & Integer-Scaled Reserve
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

theorem orbit_upper_bound (a n : Nat) :
    2 ^ n * orbit a n < (a + 1) * 3 ^ n := by
  have hunroll := orbit_unroll a n
  have hcarry := carrySum_le (digit a) (digit_le_one a) n
  have hpow : 0 < 2 ^ n := Nat.pow_pos (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a (3 ^ n)]
  omega

theorem orbit_strict_inc {y : Nat} (hy : 1 ≤ y) : y + 1 ≤ T y := by
  have h := two_mul_T y; omega

theorem orbit_pos {a : Nat} (ha : 1 ≤ a) (n : Nat) : 1 ≤ orbit a n := by
  induction n with
  | zero => exact ha
  | succ n ih => have := orbit_strict_inc ih; change 1 ≤ T (orbit a n); omega

theorem orbit_succ_lt_three_mul {a : Nat} (ha : 1 ≤ a) (n : Nat) :
    orbit a (n + 1) < 3 * orbit a n := by
  have h := two_mul_T (orbit a n)
  have hp := orbit_pos ha n
  change T (orbit a n) < 3 * orbit a n
  omega

theorem orbit_shift (a n k : Nat) : orbit (orbit a n) k = orbit a (n + k) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    have h : n + (k + 1) = (n + k) + 1 := by omega
    rw [h]; simp only [orbit, ih]

theorem digit_shift (a n k : Nat) : digit (orbit a n) k = digit a (n + k) := by
  unfold digit; rw [orbit_shift]

theorem T_add_two_mul (y u : Nat) : T (y + 2 * u) = T y + 3 * u := by
  have h1 := two_mul_T (y + 2 * u)
  have h2 := two_mul_T y
  have hmod : (y + 2 * u) % 2 = y % 2 := by omega
  omega

theorem orbit_lift (a u m : Nat) :
    orbit (a + 2 ^ m * u) m = orbit a m + 3 ^ m * u := by
  induction m generalizing u with
  | zero => simp [orbit]
  | succ m ih =>
    have hpow2 : a + 2 ^ (m + 1) * u = a + 2 ^ m * (2 * u) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    simp only [orbit]
    rw [hpow2, ih (2 * u)]
    have hmul : 3 ^ m * (2 * u) = 2 * (3 ^ m * u) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ m) 2, Nat.mul_assoc]
    rw [hmul, T_add_two_mul]
    have hpow3 : 3 * (3 ^ m * u) = 3 ^ (m + 1) * u := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ m) 3, Nat.mul_assoc]
    rw [hpow3]

theorem digit_lift_eq (a u m i : Nat) (hi : i < m) :
    digit (a + 2 ^ m * u) i = digit a i := by
  have hsplit : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by
    rw [← Nat.pow_add]
    have : i + (m - i) = m := by omega
    rw [this]
  have hrew : a + 2 ^ m * u = a + 2 ^ i * (2 ^ (m - i) * u) := by
    rw [hsplit, Nat.mul_assoc]
  unfold digit
  rw [hrew, orbit_lift]
  have heven : 2 ∣ 2 ^ (m - i) := by
    cases h : m - i with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; exact ⟨2 ^ k, by omega⟩
  rcases heven with ⟨q, hq⟩
  rw [hq]
  have : 3 ^ i * (2 * q * u) = 2 * (3 ^ i * q * u) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (3 ^ i) 2, Nat.mul_assoc, Nat.mul_assoc,
        ← Nat.mul_assoc (3 ^ i) q u]
  rw [this]
  omega

-- ============================================================================
-- Section 2: Scaled Reserve, Immortality & Odd-Seed Reduction
-- ============================================================================

def stepR (m r : Nat) (d : Bool) : Nat :=
  match d with
  | false => min (2 ^ (m + 1)) (3 * r)
  | true => if 3 * r > 2 ^ (m + 1) then 3 * r - 2 ^ (m + 1) else 0

def Rfold : Nat → Nat → List Bool → Nat
  | _, r, [] => r
  | m, r, d :: ds => Rfold (m + 1) (stepR m r d) ds

def Rword (w : List Bool) : Nat := Rfold 0 1 w

def prefixWord (a start : Nat) : Nat → List Bool
  | 0 => []
  | len + 1 => prefixWord a start len ++ [decide (digit a (start + len) = 1)]

def Immortal (a : Nat) : Prop := ∀ N, Rword (prefixWord a 0 N) > 0

theorem stepR_le_pow2 {m r : Nat} (hr : r ≤ 2 ^ m) (d : Bool) :
    stepR m r d ≤ 2 ^ (m + 1) := by
  cases d with
  | false => simp [stepR]; exact Nat.min_le_left _ _
  | true =>
    simp only [stepR]; split
    · rw [Nat.pow_succ]; omega
    · exact Nat.zero_le _

theorem stepR_mono {m r1 r2 : Nat} (h : r1 ≤ r2) (d : Bool) :
    stepR m r1 d ≤ stepR m r2 d := by
  cases d with
  | false => simp only [stepR]; omega
  | true => simp only [stepR]; split <;> split <;> omega

theorem stepR_zero (m : Nat) (d : Bool) : stepR m 0 d = 0 := by
  cases d <;> simp [stepR]

theorem Rfold_append (m r : Nat) (w1 w2 : List Bool) :
    Rfold m r (w1 ++ w2) = Rfold (m + w1.length) (Rfold m r w1) w2 := by
  induction w1 generalizing m r with
  | nil => simp [Rfold]
  | cons d ds ih =>
    simp only [List.cons_append, Rfold, List.length_cons]
    rw [ih (m + 1) (stepR m r d)]
    have hlen : m + 1 + ds.length = m + (ds.length + 1) := by omega
    rw [hlen]

theorem Rword_append_one (w : List Bool) (d : Bool) :
    Rword (w ++ [d]) = stepR w.length (Rword w) d := by
  unfold Rword; rw [Rfold_append]; simp [Rfold]

theorem Rfold_le_pow2 (m r : Nat) (w : List Bool) (hr : r ≤ 2 ^ m) :
    Rfold m r w ≤ 2 ^ (m + w.length) := by
  induction w generalizing m r with
  | nil => simp [Rfold, hr]
  | cons d ds ih =>
    simp only [Rfold, List.length_cons]
    have hres := ih (m + 1) (stepR m r d) (stepR_le_pow2 hr d)
    have hlen : m + 1 + ds.length = m + (ds.length + 1) := by omega
    rw [hlen] at hres; exact hres

theorem Rword_le_pow2 (w : List Bool) : Rword w ≤ 2 ^ w.length := by
  simpa [Rword] using Rfold_le_pow2 0 1 w (by simp)

theorem Rfold_mono (m r1 r2 : Nat) (w : List Bool) (h : r1 ≤ r2) :
    Rfold m r1 w ≤ Rfold m r2 w := by
  induction w generalizing m r1 r2 with
  | nil => exact h
  | cons d ds ih => exact ih (m + 1) _ _ (stepR_mono h d)

theorem Rfold_zero (m : Nat) (w : List Bool) : Rfold m 0 w = 0 := by
  induction w generalizing m with
  | nil => rfl
  | cons d ds ih => simp only [Rfold, stepR_zero]; exact ih (m + 1)

theorem Rfold_scale (m k r : Nat) (w : List Bool) :
    2 ^ k * Rfold m r w = Rfold (m + k) (2 ^ k * r) w := by
  induction w generalizing m r with
  | nil => rfl
  | cons d ds ih =>
    simp only [Rfold]
    have hstep : 2 ^ k * stepR m r d = stepR (m + k) (2 ^ k * r) d := by
      have hpow : 2 ^ (m + k + 1) = 2 ^ k * 2 ^ (m + 1) := by
        have : m + k + 1 = k + (m + 1) := by omega
        rw [this, Nat.pow_add]
      have hmul : 3 * (2 ^ k * r) = 2 ^ k * (3 * r) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ k), Nat.mul_assoc]
      cases d with
      | false =>
        simp only [stepR, hpow, hmul]
        by_cases hle : 2 ^ (m + 1) ≤ 3 * r
        · rw [Nat.min_eq_left hle, Nat.min_eq_left (Nat.mul_le_mul_left _ hle)]
        · have hlt : 3 * r ≤ 2 ^ (m + 1) := Nat.le_of_not_le hle
          rw [Nat.min_eq_right hlt, Nat.min_eq_right (Nat.mul_le_mul_left _ hlt)]
      | true =>
        simp only [stepR, hpow, hmul]
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        by_cases hgt : 3 * r > 2 ^ (m + 1)
        · have hgt' : 2 ^ k * (3 * r) > 2 ^ k * 2 ^ (m + 1) :=
            Nat.mul_lt_mul_of_pos_left hgt hpos
          simp [hgt, hgt', Nat.mul_sub_left_distrib]
        · have hle' : ¬ (2 ^ k * (3 * r) > 2 ^ k * 2 ^ (m + 1)) := by
            intro hc; exact hgt (Nat.lt_of_mul_lt_mul_left hc)
          simp [hgt, hle']
    rw [ih (m + 1) (stepR m r d)]
    have hadd : m + 1 + k = m + k + 1 := by omega
    rw [hadd, hstep]

theorem Rword_prefix_pos {w1 w2 : List Bool} (h : Rword (w1 ++ w2) > 0) :
    Rword w1 > 0 := by
  unfold Rword at h ⊢
  rw [Rfold_append] at h
  by_cases hz : Rfold 0 1 w1 = 0
  · rw [hz, Rfold_zero] at h; omega
  · omega

theorem Rword_suffix_pos {w1 w2 : List Bool} (h : Rword (w1 ++ w2) > 0) :
    Rword w2 > 0 := by
  unfold Rword at h ⊢
  rw [Rfold_append] at h
  have hmono := Rfold_mono (0 + w1.length) (Rfold 0 1 w1) (2 ^ w1.length) w2 (Rword_le_pow2 w1)
  have hscale := Rfold_scale 0 w1.length 1 w2
  rw [Nat.mul_one] at hscale
  have hpos : 0 < 2 ^ w1.length * Rfold 0 1 w2 := by omega
  exact Nat.pos_of_mul_pos_left hpos

theorem prefixWord_length (a start len : Nat) : (prefixWord a start len).length = len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [prefixWord, ih]

theorem prefixWord_append (a start m n : Nat) :
    prefixWord a start (m + n) = prefixWord a start m ++ prefixWord a (start + m) n := by
  induction n with
  | zero => simp [prefixWord]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [prefixWord, ih, List.append_assoc]
    have hidx : start + (m + n) = start + m + n := by omega
    rw [hidx]

theorem prefixWord_ext (a1 a2 s1 s2 len : Nat)
    (h : ∀ i, i < len → digit a1 (s1 + i) = digit a2 (s2 + i)) :
    prefixWord a1 s1 len = prefixWord a2 s2 len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [prefixWord]
    rw [ih (fun i hi => h i (by omega)), h len (by omega)]

theorem immortal_shift {a : Nat} (himm : Immortal a) (k : Nat) :
    Immortal (orbit a k) := by
  intro N
  have hlive := himm (k + N)
  have hsplit := prefixWord_append a 0 k N
  rw [Nat.zero_add] at hsplit
  rw [hsplit] at hlive
  have hsuf := Rword_suffix_pos hlive
  have heq : prefixWord (orbit a k) 0 N = prefixWord a k N :=
    prefixWord_ext _ _ 0 k N (fun i _ => by simpa using digit_shift a k i)
  rw [heq]
  exact hsuf

theorem carrySum_zero_run (d : Nat → Nat) (m : Nat) (hz : ∀ i, i < m → d i = 0) :
    carrySum d m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [carrySum, ih (fun i hi => hz i (by omega)), hz m (by omega)]

theorem pow2_dvd_of_dvd_pow3_mul (m k a : Nat) (h : 2 ^ m ∣ 3 ^ k * a) : 2 ^ m ∣ a := by
  induction k generalizing a with
  | zero => simpa using h
  | succ k ih =>
    have h1 : 2 ^ m ∣ 3 ^ k * (3 * a) := by
      rw [Nat.pow_succ, Nat.mul_assoc] at h; exact h
    have h2 : 2 ^ m ∣ 3 * a := ih (3 * a) h1
    clear ih h1 h k
    induction m generalizing a with
    | zero => exact Nat.one_dvd a
    | succ m ihm =>
      rcases h2 with ⟨t, ht⟩
      have h2dvd : 2 ∣ 3 * a := by
        refine ⟨2 ^ m * t, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc] at ht
        exact ht
      have ha2 : a % 2 = 0 := by rcases h2dvd with ⟨u, hu⟩; omega
      have ha : a = 2 * (a / 2) := by omega
      have hdivm : 2 ^ m ∣ 3 * (a / 2) := by
        refine ⟨t, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc] at ht
        omega
      rcases ihm (a / 2) hdivm with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [ha, hq, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]

/-- Every positive integer orbit eventually hits an odd state (cannot have an infinite zero run). -/
theorem exists_odd_state {a : Nat} (ha : 1 ≤ a) :
    ∃ k, orbit a k % 2 = 1 := by
  apply Classical.byContradiction
  intro hnone
  have hall0 : ∀ k, digit a k = 0 := by
    intro k
    have hne : orbit a k % 2 ≠ 1 := fun h1 => hnone ⟨k, h1⟩
    unfold digit; omega
  have hunroll := orbit_unroll a (a + 1)
  have hcz := carrySum_zero_run (digit a) (a + 1) (fun i _ => hall0 i)
  rw [hcz, Nat.add_zero] at hunroll
  have hdvd : 2 ^ (a + 1) ∣ 3 ^ (a + 1) * a := ⟨orbit a (a + 1), hunroll.symm⟩
  have hdvd_a : 2 ^ (a + 1) ∣ a := pow2_dvd_of_dvd_pow3_mul (a + 1) (a + 1) a hdvd
  have hle : 2 ^ (a + 1) ≤ a := Nat.le_of_dvd (by omega) hdvd_a
  have hlt : a < 2 ^ (a + 1) := by
    clear ha hnone hall0 hunroll hcz hdvd hdvd_a hle
    induction a with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  omega

-- ============================================================================
-- Section 3: Track B (Twisted Binary-Ternary Intersection) ⟹ Full Mahler
-- ============================================================================

def wordCarry : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 3 ^ bs.length + 2 * wordCarry bs

theorem wordCarry_append_one (w : List Bool) (d : Bool) :
    wordCarry (w ++ [d]) = 3 * wordCarry w + (if d then 1 else 0) * 2 ^ w.length := by
  induction w with
  | nil => cases d <;> simp [wordCarry]
  | cons b bs ih =>
    simp only [List.cons_append, wordCarry, List.length_append, List.length_cons,
               List.length_nil, ih]
    have hpow3 : 3 ^ (bs.length + 1) = 3 * 3 ^ bs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow3, hpow2]
    cases b <;> cases d <;> simp <;> omega

theorem wordCarry_prefixWord (a start len : Nat) :
    wordCarry (prefixWord a start len) = carrySum (fun i => digit a (start + i)) len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [prefixWord, wordCarry_append_one, ih, prefixWord_length, carrySum]
    have hd : digit a (start + len) ≤ 1 := digit_le_one a (start + len)
    by_cases h1 : digit a (start + len) = 1
    · simp [h1]
    · have h0 : digit a (start + len) = 0 := by omega
      simp [h0]

def InAK (K y : Nat) : Prop :=
  y < 3 ^ K ∧ ∃ w : List Bool, w.length = K ∧ Rword w > 0 ∧
    (2 ^ K * y) % (3 ^ K) = wordCarry w % (3 ^ K)

def InBL (L y : Nat) : Prop :=
  y < 2 ^ L ∧ ∃ w : List Bool, w.length = L ∧ Rword w > 0 ∧
    (3 ^ L * y + wordCarry w) % (2 ^ L) = 0

def InIK (K y : Nat) : Prop :=
  3 ^ (K - 1) ≤ y ∧ y < 3 ^ K ∧ InAK K y ∧
  ∀ L : Nat, 2 ^ (L - 1) ≤ y → y < 2 ^ L → InBL L y

theorem orbit_in_AK {a n K : Nat} (hKn : K ≤ n) (himm : Immortal a) (hy : orbit a n < 3 ^ K) :
    InAK K (orbit a n) := by
  refine ⟨hy, prefixWord a (n - K) K, prefixWord_length a (n - K) K, ?_, ?_⟩
  · have hlive := himm n
    have hsplit : prefixWord a 0 n = prefixWord a 0 (n - K) ++ prefixWord a (n - K) K := by
      have h := prefixWord_append a 0 (n - K) K
      have heq : (n - K) + K = n := by omega
      rw [heq, Nat.zero_add] at h; exact h
    rw [hsplit] at hlive
    exact Rword_suffix_pos hlive
  · have hunroll := orbit_unroll (orbit a (n - K)) K
    rw [orbit_shift] at hunroll
    have hadd : n - K + K = n := by omega
    rw [hadd] at hunroll
    have hcarry : carrySum (digit (orbit a (n - K))) K = wordCarry (prefixWord a (n - K) K) := by
      rw [wordCarry_prefixWord]
      have hfn : digit (orbit a (n - K)) = fun i => digit a (n - K + i) := by
        funext i; exact digit_shift a (n - K) i
      rw [hfn]
    rw [hunroll, hcarry, Nat.add_comm, Nat.add_mul_mod_self_left]

theorem orbit_in_BL {a n L : Nat} (himm : Immortal a) (hy : orbit a n < 2 ^ L) :
    InBL L (orbit a n) := by
  refine ⟨hy, prefixWord a n L, prefixWord_length a n L, ?_, ?_⟩
  · have hlive := himm (n + L)
    have hsplit : prefixWord a 0 (n + L) = prefixWord a 0 n ++ prefixWord a n L := by
      have h := prefixWord_append a 0 n L; rw [Nat.zero_add] at h; exact h
    rw [hsplit] at hlive
    exact Rword_suffix_pos hlive
  · have hunroll := orbit_unroll (orbit a n) L
    have hcarry : carrySum (digit (orbit a n)) L = wordCarry (prefixWord a n L) := by
      rw [wordCarry_prefixWord]
      have hfn : digit (orbit a n) = fun i => digit a (n + i) := by
        funext i; exact digit_shift a n i
      rw [hfn]
    rw [hcarry] at hunroll
    rw [← hunroll]
    exact Nat.mul_mod_right (2 ^ L) (orbit (orbit a n) L)

theorem two_sided_collapse {a n K : Nat} (himm : Immortal a) (hKn : K ≤ n)
    (hlo : 3 ^ (K - 1) ≤ orbit a n) (hhi : orbit a n < 3 ^ K) :
    InIK K (orbit a n) := by
  refine ⟨hlo, hhi, orbit_in_AK hKn himm hhi, ?_⟩
  intro L _ hLhi
  exact orbit_in_BL himm hLhi

theorem orbit_at_K_lt_pow3 {a K : Nat} (ha : a < 2 ^ K) : orbit a K < 3 ^ K := by
  have hunroll := orbit_unroll a K
  have hcarry := carrySum_le (digit a) (digit_le_one a) K
  have hmul : 3 ^ K * a + carrySum (digit a) K < 2 ^ K * 3 ^ K := by
    have h2 : 3 ^ K * (a + 1) ≤ 3 ^ K * 2 ^ K := Nat.mul_le_mul_left (3 ^ K) ha
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (3 ^ K) (2 ^ K)] at h2
    omega
  rw [← hunroll] at hmul
  exact Nat.lt_of_mul_lt_mul_left hmul

theorem orbit_hits_ternary_shell {a K : Nat} (ha1 : 1 ≤ a) (ha2 : a < 2 ^ K) (hK : 1 ≤ K) :
    ∃ n, K ≤ n ∧ 3 ^ (K - 1) ≤ orbit a n ∧ orbit a n < 3 ^ K := by
  have hstart : orbit a K < 3 ^ K := orbit_at_K_lt_pow3 ha2
  suffices ∀ d n, K ≤ n → orbit a n < 3 ^ K → 3 ^ K - orbit a n ≤ d →
      ∃ m, K ≤ m ∧ 3 ^ (K - 1) ≤ orbit a m ∧ orbit a m < 3 ^ K by
    exact this (3 ^ K) K (Nat.le_refl K) hstart (Nat.sub_le _ _)
  intro d
  induction d with
  | zero => intro n _ hlt hsub; omega
  | succ d ih =>
    intro n hKn hlt hsub
    by_cases hnext : orbit a (n + 1) < 3 ^ K
    · have hinc : orbit a n + 1 ≤ orbit a (n + 1) := orbit_strict_inc (orbit_pos ha1 n)
      exact ih (n + 1) (by omega) hnext (by omega)
    · have hge : 3 ^ K ≤ orbit a (n + 1) := Nat.le_of_not_lt hnext
      have h3 := orbit_succ_lt_three_mul ha1 n
      have hpow : 3 ^ K = 3 * 3 ^ (K - 1) := by
        cases K with
        | zero => omega
        | succ k => simp [Nat.pow_succ, Nat.mul_comm]
      exact ⟨n, hKn, by omega, hlt⟩

/-- Theorem 3.1 (Track B Target 2 ⟹ Full Mahler — Infinitely Many Empty Shells):
    If I_K = ∅ for infinitely many K, then NO positive integer a ≥ 1 is immortal. -/
theorem target2_implies_no_immortal_positive_orbit
    (hinf : ∀ K0 : Nat, ∃ K, K0 ≤ K ∧ ∀ y, ¬ InIK K y) :
    ¬ ∃ a : Nat, 1 ≤ a ∧ Immortal a := by
  rintro ⟨a, ha1, himm⟩
  have ha_lt : a < 2 ^ (a + 1) := by
    clear himm ha1
    induction a with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  rcases hinf (a + 1) with ⟨K, hKge, hempty⟩
  have hK1 : 1 ≤ K := by omega
  have ha2 : a < 2 ^ K := Nat.lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by omega) hKge)
  rcases orbit_hits_ternary_shell ha1 ha2 hK1 with ⟨n, hKn, hlo, hhi⟩
  exact hempty (orbit a n) (two_sided_collapse himm hKn hlo hhi)

/-- Theorem 3.2 (Track B Target 1 ⟹ Full Mahler — Eventually Empty Shells):
    If I_K = ∅ for all K ≥ K0, then NO positive integer a ≥ 1 is immortal. -/
theorem target1_implies_no_immortal_positive_orbit
    (hevent : ∃ K0 : Nat, ∀ K, K0 ≤ K → ∀ y, ¬ InIK K y) :
    ¬ ∃ a : Nat, 1 ≤ a ∧ Immortal a := by
  rcases hevent with ⟨K0, hK0⟩
  exact target2_implies_no_immortal_positive_orbit (fun M => ⟨max K0 M, Nat.le_max_right _ _, hK0 _ (Nat.le_max_left _ _)⟩)

theorem exists_ternary_shell_of_pos {y : Nat} (hy : 1 ≤ y) :
    ∃ K : Nat, 1 ≤ K ∧ 3 ^ (K - 1) ≤ y ∧ y < 3 ^ K := by
  have hy_lt : y < 3 ^ (y + 1) := by
    clear hy
    induction y with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  -- Find minimal K ≥ 1 with y < 3^K by induction on bound B
  suffices ∀ B, y < 3 ^ B → ∃ K, 1 ≤ K ∧ 3 ^ (K - 1) ≤ y ∧ y < 3 ^ K by
    exact this (y + 1) hy_lt
  intro B
  induction B with
  | zero => intro h; simp at h; omega
  | succ B ih =>
    intro hlt
    by_cases hprev : y < 3 ^ B
    · exact ih hprev
    · exact ⟨B + 1, by omega, Nat.le_of_not_lt hprev, hlt⟩

/-- Theorem 3.3 (Track B Target 4 ⟹ Full Mahler — No Infinite T-Orbit in ⋃_K I_K):
    If no positive integer y0 has its entire T-orbit inside ⋃_{K ≥ 1} I_K,
    then NO positive integer a ≥ 1 is immortal. -/
theorem target4_implies_no_immortal_positive_orbit
    (hno_orb : ¬ ∃ y0 : Nat, 1 ≤ y0 ∧ ∀ m : Nat, ∃ K : Nat, 1 ≤ K ∧ InIK K (orbit y0 m)) :
    ¬ ∃ a : Nat, 1 ≤ a ∧ Immortal a := by
  rintro ⟨a, ha1, himm⟩
  -- Pick N0 = a + 1 so a + 1 ≤ 2^n for all n ≥ N0, hence orbit a n < 3^n, so K_n ≤ n!
  have ha_le : a + 1 ≤ 2 ^ (a + 1) := by
    clear himm ha1
    induction a with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  apply hno_orb
  refine ⟨orbit a (a + 1), orbit_pos ha1 (a + 1), ?_⟩
  intro m
  rw [orbit_shift]
  let n := a + 1 + m
  rcases exists_ternary_shell_of_pos (orbit_pos ha1 n) with ⟨K, hK1, hlo, hhi⟩
  -- Show K ≤ n: since a + 1 ≤ 2^n, orbit a n < 3^n, so 3^(K-1) ≤ orbit a n < 3^n ⇒ K - 1 < n ⇒ K ≤ n
  have hn_lt : orbit a n < 3 ^ n := by
    have hub := orbit_upper_bound a n
    have hpow : a + 1 ≤ 2 ^ n :=
      Nat.le_trans ha_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : (a + 1) * 3 ^ n ≤ 2 ^ n * 3 ^ n := Nat.mul_le_mul_right (3 ^ n) hpow
    have hlt2 : 2 ^ n * orbit a n < 2 ^ n * 3 ^ n := Nat.lt_of_lt_of_le hub hmul
    exact Nat.lt_of_mul_lt_mul_left hlt2
  have hKn : K ≤ n := by
    cases Nat.lt_or_ge (K - 1) n with
    | inl hlt => omega
    | inr hge =>
      have hpow3 : 3 ^ n ≤ 3 ^ (K - 1) := Nat.pow_le_pow_right (by omega) hge
      omega
  exact ⟨K, hK1, two_sided_collapse himm hKn hlo hhi⟩

-- ============================================================================
-- Section 4: Global Target B Transfer, Window Spike & Target B ⟹ Full Mahler
-- ============================================================================

def popcount (n : Nat) : Nat :=
  if n = 0 then 0 else n % 2 + popcount (n / 2)
termination_by n

theorem popcount_zero : popcount 0 = 0 := by unfold popcount; rfl

theorem popcount_eq_rec {n : Nat} (hn : n ≠ 0) :
    popcount n = n % 2 + popcount (n / 2) := by
  conv => lhs; unfold popcount
  simp [hn]

theorem popcount_le_bits (n m : Nat) (h : n < 2 ^ m) : popcount n ≤ m := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by simp at h; omega
    subst this; rw [popcount_zero]; omega
  | succ m ih =>
    by_cases hn : n = 0
    · subst hn; rw [popcount_zero]; omega
    · rw [popcount_eq_rec hn]
      have hdiv : n / 2 < 2 ^ m := by rw [Nat.pow_succ] at h; omega
      have hih := ih (n / 2) hdiv
      omega

theorem popcount_add_pow2 (a n : Nat) (ha : a < 2 ^ n) :
    popcount (a + 2 ^ n) = popcount a + 1 := by
  induction n generalizing a with
  | zero =>
    have : a = 0 := by simp at ha; omega
    subst this
    rw [popcount_zero, Nat.zero_add, Nat.pow_zero]
    rw [popcount_eq_rec (by omega)]
    simp [popcount_zero]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hne : a + 2 ^ (n + 1) ≠ 0 := by
      have : 0 < 2 ^ (n + 1) := Nat.pow_pos (by omega)
      omega
    rw [popcount_eq_rec hne]
    have hmod : (a + 2 ^ (n + 1)) % 2 = a % 2 := by rw [hpow]; omega
    have hdiv : (a + 2 ^ (n + 1)) / 2 = a / 2 + 2 ^ n := by rw [hpow]; omega
    rw [hmod, hdiv, ih (a / 2) (by rw [hpow] at ha; omega)]
    by_cases ha0 : a = 0
    · subst ha0; simp [popcount_zero]
    · rw [popcount_eq_rec ha0]; omega

def phiScale (m r : Nat) : Nat := min (3 * r) (2 ^ (m + 2) - 3 * r)

theorem signed_child_diff {m r : Nat} (hr : r ≤ 2 ^ m) (d : Bool) :
    (stepR m r d : Int) - (stepR m r (!d) : Int) =
    (if d then -(phiScale m r : Int) else (phiScale m r : Int)) := by
  have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  unfold stepR phiScale
  rw [hpow, hpow2]
  generalize 2 ^ m = M at hr ⊢
  cases d with
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ite_false]
    by_cases hgt : 3 * r > 2 * M
    · simp only [hgt, ite_true, Nat.min_eq_left (Nat.le_of_lt hgt)]; omega
    · simp only [hgt, ite_false, Nat.min_eq_right (Nat.le_of_not_lt hgt)]; omega
  | true =>
    simp only [Bool.not_true, ite_true]
    by_cases hgt : 3 * r > 2 * M
    · simp only [hgt, ite_true, Nat.min_eq_left (Nat.le_of_lt hgt)]; omega
    · simp only [hgt, ite_false, Nat.min_eq_right (Nat.le_of_not_lt hgt)]; omega

theorem stepR_sum_int {m r : Nat} (d : Bool) :
    (stepR m r d : Int) + (stepR m r (!d) : Int) = 3 * (r : Int) := by
  have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  unfold stepR; rw [hpow2]
  generalize 2 ^ m = M
  cases d with
  | false =>
    simp only [Bool.not_false]
    by_cases hgt : 3 * r > 2 * M
    · simp only [hgt, ite_true, Nat.min_eq_left (Nat.le_of_lt hgt)]; omega
    · simp only [hgt, ite_false, Nat.min_eq_right (Nat.le_of_not_lt hgt)]; omega
  | true =>
    simp only [Bool.not_true]
    by_cases hgt : 3 * r > 2 * M
    · simp only [hgt, ite_true, Nat.min_eq_left (Nat.le_of_lt hgt)]; omega
    · simp only [hgt, ite_false, Nat.min_eq_right (Nat.le_of_not_lt hgt)]; omega

theorem targetB_cell_transfer {m r : Nat} (hr : r ≤ 2 ^ m) (d : Bool) :
    2 * (4 * (stepR m r d : Int) + (stepR m r (!d) : Int)) =
    15 * (r : Int) + 3 * (if d then -(phiScale m r : Int) else (phiScale m r : Int)) := by
  have hdiff := signed_child_diff hr d
  have hsum := stepR_sum_int (m := m) (r := r) d
  omega

-- Global integer-scaled weighted population L_int n (= 8^n * L_n) and D_int n (= 2 * 8^n * D_n)
def sumNatRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNatRange f n + f n

def sumIntRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumIntRange f n + f n

theorem sumNatRange_add (f : Nat → Nat) (A B : Nat) :
    sumNatRange f (A + B) = sumNatRange f A + sumNatRange (fun i => f (A + i)) B := by
  induction B with
  | zero => simp [sumNatRange]
  | succ B ih =>
    rw [Nat.add_succ]
    simp only [sumNatRange, ih, Nat.add_assoc]

theorem sumNatRange_congr (f g : Nat → Nat) (N : Nat) (h : ∀ i, i < N → f i = g i) :
    sumNatRange f N = sumNatRange g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumNatRange, ih (fun i hi => h i (by omega)), h N (by omega)]

theorem sumNatRange_le (f g : Nat → Nat) (N : Nat) (h : ∀ i, i < N → f i ≤ g i) :
    sumNatRange f N ≤ sumNatRange g N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ N ih =>
    simp only [sumNatRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h N (by omega)
    omega

theorem sumNatRange_mul_right (f : Nat → Nat) (c N : Nat) :
    sumNatRange (fun i => f i * c) N = sumNatRange f N * c := by
  induction N with
  | zero => simp [sumNatRange]
  | succ N ih => simp only [sumNatRange, ih, Nat.add_mul]

theorem sumNatRange_mul_left (c : Nat) (f : Nat → Nat) (N : Nat) :
    sumNatRange (fun i => c * f i) N = c * sumNatRange f N := by
  induction N with
  | zero => simp [sumNatRange]
  | succ N ih => simp only [sumNatRange, ih, Nat.mul_add]

theorem sumNatRange_term_le (f : Nat → Nat) (a N : Nat) (ha : a < N) :
    f a ≤ sumNatRange f N := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [sumNatRange]
    by_cases heq : a = N
    · subst heq; omega
    · have := ih (by omega); omega

theorem sumIntRange_add_fn (f g : Nat → Int) (N : Nat) :
    sumIntRange (fun i => f i + g i) N = sumIntRange f N + sumIntRange g N := by
  induction N with
  | zero => simp [sumIntRange]
  | succ N ih => simp only [sumIntRange, ih]; omega

theorem sumIntRange_mul_left (c : Int) (f : Nat → Int) (N : Nat) :
    sumIntRange (fun i => c * f i) N = c * sumIntRange f N := by
  induction N with
  | zero => simp [sumIntRange]
  | succ N ih => simp only [sumIntRange, ih, Int.mul_add]

theorem sumIntRange_congr (f g : Nat → Int) (N : Nat) (h : ∀ i, i < N → f i = g i) :
    sumIntRange f N = sumIntRange g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumIntRange, ih (fun i hi => h i (by omega)), h N (by omega)]

theorem sumNatRange_to_int (f : Nat → Nat) (N : Nat) :
    (sumNatRange f N : Int) = sumIntRange (fun i => (f i : Int)) N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumNatRange, sumIntRange, Int.natCast_add, ih]

def L_int (n : Nat) : Nat :=
  sumNatRange (fun a => if a % 2 = 1 then 4 ^ (n - popcount a) * Rword (prefixWord a 0 n) else 0) (2 ^ n)

def D_int (n : Nat) : Int :=
  sumIntRange (fun a =>
    if a % 2 = 1 then
      let r := Rword (prefixWord a 0 n)
      let sgn : Int := if digit a n = 1 then -1 else 1
      ((4 ^ (n - popcount a) : Nat) : Int) * sgn * (phiScale n r : Int)
    else 0) (2 ^ n)

def W_int (n : Nat) : Nat :=
  sumNatRange (fun a => if a % 2 = 1 then 4 ^ (n - popcount a) else 0) (2 ^ n)

theorem pow3_odd (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Theorem 4.1 (Global Exact Target B Transfer Identity):
    For every n ≥ 1, 2 * L_int (n + 1) = 15 * L_int n + 3 * D_int n. -/
theorem targetB_global_exact_transfer {n : Nat} (hn : 1 ≤ n) :
    2 * (L_int (n + 1) : Int) = 15 * (L_int n : Int) + 3 * D_int n := by
  unfold L_int D_int
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [hpow, sumNatRange_add]
  rw [Int.natCast_add, sumNatRange_to_int, sumNatRange_to_int, sumNatRange_to_int]
  rw [← sumIntRange_add_fn, ← sumIntRange_mul_left, ← sumIntRange_mul_left, ← sumIntRange_mul_left,
      ← sumIntRange_add_fn]
  apply sumIntRange_congr
  intro a ha
  have h2dvd : 2 ∣ 2 ^ n := by
    cases n with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; exact ⟨2 ^ k, by omega⟩
  have hmod_lift : (2 ^ n + a) % 2 = a % 2 := by
    rcases h2dvd with ⟨q, hq⟩; omega
  by_cases ha_odd : a % 2 = 1
  · have hlift_odd : (2 ^ n + a) % 2 = 1 := by omega
    simp only [ha_odd, hlift_odd, ite_true]
    have hpc_le : popcount a ≤ n := popcount_le_bits a n ha
    have hpc_lift : popcount (2 ^ n + a) = popcount a + 1 := by
      rw [Nat.add_comm]; exact popcount_add_pow2 a n ha
    have hw_lo : 4 ^ (n + 1 - popcount a) = 4 * 4 ^ (n - popcount a) := by
      have : n + 1 - popcount a = (n - popcount a) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hw_hi : 4 ^ (n + 1 - popcount (2 ^ n + a)) = 4 ^ (n - popcount a) := by
      rw [hpc_lift]
      have : n + 1 - (popcount a + 1) = n - popcount a := by omega
      rw [this]
    -- Prefix words up to n agree, and digit at n flips parity
    have hpref_eq : prefixWord (2 ^ n + a) 0 n = prefixWord a 0 n := by
      apply prefixWord_ext
      intro i hi
      have hcomm : 2 ^ n + a = a + 2 ^ n * 1 := by omega
      rw [hcomm, Nat.zero_add]
      exact digit_lift_eq a 1 n i hi
    have hdig_flip : decide (digit (2 ^ n + a) n = 1) = !decide (digit a n = 1) := by
      have hcomm : 2 ^ n + a = a + 2 ^ n * 1 := by omega
      unfold digit
      rw [hcomm, orbit_lift, Nat.mul_one]
      have h3 := pow3_odd n
      by_cases h1 : orbit a n % 2 = 1
      · have h0 : (orbit a n + 3 ^ n) % 2 = 0 := by omega
        simp [h1, h0]
      · have h0 : orbit a n % 2 = 0 := by omega
        have h1' : (orbit a n + 3 ^ n) % 2 = 1 := by omega
        simp [h0, h1']
    have hR_lo : Rword (prefixWord a 0 (n + 1)) =
        stepR n (Rword (prefixWord a 0 n)) (decide (digit a n = 1)) := by
      simp only [prefixWord, Nat.zero_add, Rword_append_one, prefixWord_length]
    have hR_hi : Rword (prefixWord (2 ^ n + a) 0 (n + 1)) =
        stepR n (Rword (prefixWord a 0 n)) (!decide (digit a n = 1)) := by
      simp only [prefixWord, Nat.zero_add, Rword_append_one, prefixWord_length, hpref_eq, hdig_flip]
    rw [hw_lo, hw_hi, hR_lo, hR_hi]
    have hr_le : Rword (prefixWord a 0 n) ≤ 2 ^ n := by
      have h := Rword_le_pow2 (prefixWord a 0 n)
      rw [prefixWord_length] at h; exact h
    have hcell := targetB_cell_transfer hr_le (decide (digit a n = 1))
    let W : Int := ((4 ^ (n - popcount a) : Nat) : Int)
    have hsign_eq :
        (if digit a n = 1 then (-1 : Int) else 1) * (phiScale n (Rword (prefixWord a 0 n)) : Int) =
        (if decide (digit a n = 1) then -(phiScale n (Rword (prefixWord a 0 n)) : Int)
         else (phiScale n (Rword (prefixWord a 0 n)) : Int)) := by
      by_cases hd : digit a n = 1 <;> simp [hd]
    -- Factor out W on both sides
    have hlhs : 2 * (((4 * 4 ^ (n - popcount a) * stepR n (Rword (prefixWord a 0 n)) (decide (digit a n = 1)) : Nat) : Int) +
                     ((4 ^ (n - popcount a) * stepR n (Rword (prefixWord a 0 n)) (!decide (digit a n = 1)) : Nat) : Int)) =
                W * (2 * (4 * (stepR n (Rword (prefixWord a 0 n)) (decide (digit a n = 1)) : Int) +
                          (stepR n (Rword (prefixWord a 0 n)) (!decide (digit a n = 1)) : Int))) := by
      dsimp only [W]
      simp only [Int.natCast_mul]
      have h4cast : ((4 : Nat) : Int) = 4 := rfl
      rw [h4cast]
      have h1 : (4 : Int) * ((4 ^ (n - popcount a) : Nat) : Int) * (stepR n (Rword (prefixWord a 0 n)) (decide (digit a n = 1)) : Int) =
                ((4 ^ (n - popcount a) : Nat) : Int) * (4 * (stepR n (Rword (prefixWord a 0 n)) (decide (digit a n = 1)) : Int)) := by
        rw [Int.mul_comm 4, Int.mul_assoc]
      rw [h1, ← Int.mul_add, ← Int.mul_assoc, Int.mul_comm 2, Int.mul_assoc]
    have hrhs : 15 * ((4 ^ (n - popcount a) * Rword (prefixWord a 0 n) : Nat) : Int) +
                3 * (((4 ^ (n - popcount a) : Nat) : Int) * (if digit a n = 1 then (-1 : Int) else 1) *
                     (phiScale n (Rword (prefixWord a 0 n)) : Int)) =
                W * (15 * (Rword (prefixWord a 0 n) : Int) +
                     3 * (if decide (digit a n = 1) then -(phiScale n (Rword (prefixWord a 0 n)) : Int)
                          else (phiScale n (Rword (prefixWord a 0 n)) : Int))) := by
      dsimp only [W]
      simp only [Int.natCast_mul]
      rw [Int.mul_assoc ((4 ^ (n - popcount a) : Nat) : Int), hsign_eq]
      have h1 : 15 * (((4 ^ (n - popcount a) : Nat) : Int) * (Rword (prefixWord a 0 n) : Int)) =
                ((4 ^ (n - popcount a) : Nat) : Int) * (15 * (Rword (prefixWord a 0 n) : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm 15, Int.mul_assoc]
      have h2 : 3 * (((4 ^ (n - popcount a) : Nat) : Int) *
                     (if decide (digit a n = 1) then -(phiScale n (Rword (prefixWord a 0 n)) : Int)
                      else (phiScale n (Rword (prefixWord a 0 n)) : Int))) =
                ((4 ^ (n - popcount a) : Nat) : Int) *
                (3 * (if decide (digit a n = 1) then -(phiScale n (Rword (prefixWord a 0 n)) : Int)
                      else (phiScale n (Rword (prefixWord a 0 n)) : Int))) := by
        rw [← Int.mul_assoc, Int.mul_comm 3, Int.mul_assoc]
      rw [h1, h2, ← Int.mul_add]
    rw [hlhs, hrhs, hcell]
  · have hlift_even : (2 ^ n + a) % 2 ≠ 1 := by omega
    simp [ha_odd, hlift_even]

theorem W_int_eq (n : Nat) (hn : 1 ≤ n) : W_int n = 5 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hpc1 : popcount 1 = 1 := by rw [popcount_eq_rec (by omega)]; simp [popcount_zero]
      simp [W_int, sumNatRange, hpc1]
    | succ k =>
      have hih := ih (by omega)
      unfold W_int
      have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [hpow, sumNatRange_add]
      have h2dvd : 2 ∣ 2 ^ (k + 1) := by rw [Nat.pow_succ]; exact ⟨2 ^ k, by omega⟩
      have hlo : sumNatRange (fun a => if a % 2 = 1 then 4 ^ (k + 2 - popcount a) else 0) (2 ^ (k + 1)) =
                 4 * W_int (k + 1) := by
        unfold W_int
        rw [← sumNatRange_mul_left]
        apply sumNatRange_congr
        intro a ha
        by_cases ha_odd : a % 2 = 1
        · simp only [ha_odd, ite_true]
          have hpc := popcount_le_bits a (k + 1) ha
          have : k + 2 - popcount a = (k + 1 - popcount a) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        · simp [ha_odd]
      have hhi : sumNatRange (fun a => if (2 ^ (k + 1) + a) % 2 = 1 then 4 ^ (k + 2 - popcount (2 ^ (k + 1) + a)) else 0) (2 ^ (k + 1)) =
                 W_int (k + 1) := by
        unfold W_int
        apply sumNatRange_congr
        intro a ha
        have hmod : (2 ^ (k + 1) + a) % 2 = a % 2 := by rcases h2dvd with ⟨q, hq⟩; omega
        rw [hmod]
        by_cases ha_odd : a % 2 = 1
        · simp only [ha_odd, ite_true]
          have hpc := popcount_add_pow2 a (k + 1) ha
          rw [Nat.add_comm (2 ^ (k + 1)) a, hpc]
          have : k + 2 - (popcount a + 1) = k + 1 - popcount a := by omega
          rw [this]
        · simp [ha_odd]
      rw [hlo, hhi, hih]
      have h5 : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsub : k + 1 + 1 - 1 = k + 1 := by omega
      have hsub' : k + 1 - 1 = k := by omega
      rw [hsub, hsub', h5]
      omega

/-- Theorem 4.2 (Global Upper Bound on L_int n):
    For all n ≥ 1, L_int n ≤ 5^(n - 1) * 2^n ≤ 10^n. -/
theorem targetB_global_upper_bound {n : Nat} (hn : 1 ≤ n) :
    L_int n ≤ 10 ^ n := by
  have hle : L_int n ≤ W_int n * 2 ^ n := by
    unfold L_int W_int
    rw [← sumNatRange_mul_right]
    apply sumNatRange_le
    intro a _
    by_cases ha_odd : a % 2 = 1
    · simp only [ha_odd, ite_true]
      have hR := Rword_le_pow2 (prefixWord a 0 n)
      rw [prefixWord_length] at hR
      exact Nat.mul_le_mul_left _ hR
    · simp [ha_odd]
  rw [W_int_eq n hn] at hle
  have h5 : 5 ^ (n - 1) ≤ 5 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have h10 : 5 ^ n * 2 ^ n = 10 ^ n := by rw [← Nat.mul_pow]
  calc L_int n ≤ 5 ^ (n - 1) * 2 ^ n := hle
    _ ≤ 5 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h5
    _ = 10 ^ n := h10

/-- Theorem 4.3 (Global Iterated Target B Transfer over ℤ):
    If ε_den * D_int (N + j) ≤ 2 * ε_num * 8^(N + j) for all j < h (with N ≥ 1), then
      ε_den * 2^h * L_int (N + h) ≤ ε_den * 15^h * L_int N + 6 * ε_num * 8^N * (16^h - 15^h). -/
theorem targetB_global_iterated {N h ε_num ε_den : Nat} (hN : 1 ≤ N)
    (hD : ∀ j, j < h → (ε_den : Int) * D_int (N + j) ≤ 2 * (ε_num : Int) * (8 : Int) ^ (N + j)) :
    (ε_den : Int) * (2 : Int) ^ h * (L_int (N + h) : Int) ≤
    (ε_den : Int) * (15 : Int) ^ h * (L_int N : Int) +
    6 * (ε_num : Int) * (8 : Int) ^ N * ((16 : Int) ^ h - (15 : Int) ^ h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hih := ih (fun j hj => hD j (by omega))
    have hstep := targetB_global_exact_transfer (n := N + h) (by omega)
    have hDh := hD h (by omega)
    have hnonneg : (0 : Int) ≤ 3 * (2 : Int) ^ h := by
      have : (2 : Int) ^ h = ((2 ^ h : Nat) : Int) := rfl
      rw [this]; have := Int.natCast_nonneg (2 ^ h); omega
    have htermD : 3 * (2 : Int) ^ h * ((ε_den : Int) * D_int (N + h)) ≤
                  3 * (2 : Int) ^ h * (2 * (ε_num : Int) * (8 : Int) ^ (N + h)) := by
      have hsub : 0 ≤ 3 * (2 : Int) ^ h * (2 * (ε_num : Int) * (8 : Int) ^ (N + h) - (ε_den : Int) * D_int (N + h)) :=
        Int.mul_nonneg hnonneg (by omega)
      rw [Int.mul_sub] at hsub; omega
    have h16term : 3 * (2 : Int) ^ h * (2 * (ε_num : Int) * (8 : Int) ^ (N + h)) =
                   6 * (ε_num : Int) * (8 : Int) ^ N * (16 : Int) ^ h := by
      rw [Int.pow_add]
      have h16 : (2 : Int) ^ h * (8 : Int) ^ h = (16 : Int) ^ h := by
        show ((2 ^ h : Nat) : Int) * ((8 ^ h : Nat) : Int) = ((16 ^ h : Nat) : Int)
        rw [← Int.natCast_mul, ← Nat.mul_pow]
      have hrearr : ∀ a b c d : Int, 3 * a * (2 * b * (c * d)) = 6 * b * c * (a * d) := by
        intro a b c d
        have h32 : (3 : Int) * 2 = 6 := rfl
        calc 3 * a * (2 * b * (c * d))
            = 3 * (a * (2 * (b * (c * d)))) := by simp only [Int.mul_assoc]
          _ = 3 * (2 * (a * (b * (c * d)))) := by rw [Int.mul_left_comm a 2]
          _ = 6 * (b * (a * (c * d))) := by rw [← Int.mul_assoc 3 2, h32, Int.mul_left_comm a b]
          _ = 6 * (b * (c * (a * d))) := by rw [Int.mul_left_comm a c]
          _ = 6 * b * c * (a * d) := by simp only [Int.mul_assoc]
      rw [hrearr, h16]
    have hlhs : (ε_den : Int) * (2 : Int) ^ (h + 1) * (L_int (N + (h + 1)) : Int) =
                15 * ((ε_den : Int) * (2 : Int) ^ h * (L_int (N + h) : Int)) +
                3 * (2 : Int) ^ h * ((ε_den : Int) * D_int (N + h)) := by
      have hidx : N + (h + 1) = (N + h) + 1 := by omega
      rw [hidx, Int.pow_succ]
      have h1 : (ε_den : Int) * ((2 : Int) ^ h * 2) * (L_int (N + h + 1) : Int) =
                (ε_den : Int) * (2 : Int) ^ h * (2 * (L_int (N + h + 1) : Int)) := by
        simp only [Int.mul_assoc]
      rw [h1, hstep, Int.mul_add]
      have h2 : (ε_den : Int) * (2 : Int) ^ h * (15 * (L_int (N + h) : Int)) =
                15 * ((ε_den : Int) * (2 : Int) ^ h * (L_int (N + h) : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm ((ε_den : Int) * (2 : Int) ^ h) 15, Int.mul_assoc]
      have h3 : (ε_den : Int) * (2 : Int) ^ h * (3 * D_int (N + h)) =
                3 * (2 : Int) ^ h * ((ε_den : Int) * D_int (N + h)) := by
        calc (ε_den : Int) * (2 : Int) ^ h * (3 * D_int (N + h))
            = (ε_den : Int) * (3 * ((2 : Int) ^ h * D_int (N + h))) := by
                rw [Int.mul_assoc, Int.mul_left_comm ((2 : Int) ^ h) 3]
          _ = 3 * ((ε_den : Int) * ((2 : Int) ^ h * D_int (N + h))) := by
                rw [Int.mul_left_comm (ε_den : Int) 3]
          _ = 3 * ((2 : Int) ^ h * ((ε_den : Int) * D_int (N + h))) := by
                rw [Int.mul_left_comm (ε_den : Int) ((2 : Int) ^ h)]
          _ = 3 * (2 : Int) ^ h * ((ε_den : Int) * D_int (N + h)) := by rw [Int.mul_assoc]
      rw [h2, h3]
    have hident :
        15 * ((ε_den : Int) * (15 : Int) ^ h * (L_int N : Int) +
              6 * (ε_num : Int) * (8 : Int) ^ N * ((16 : Int) ^ h - (15 : Int) ^ h)) +
        6 * (ε_num : Int) * (8 : Int) ^ N * (16 : Int) ^ h =
        (ε_den : Int) * (15 : Int) ^ (h + 1) * (L_int N : Int) +
        6 * (ε_num : Int) * (8 : Int) ^ N * ((16 : Int) ^ (h + 1) - (15 : Int) ^ (h + 1)) := by
      rw [Int.pow_succ 15 h, Int.pow_succ 16 h, Int.mul_add, Int.add_assoc]
      have hA : 15 * ((ε_den : Int) * (15 : Int) ^ h * (L_int N : Int)) =
                (ε_den : Int) * ((15 : Int) ^ h * 15) * (L_int N : Int) := by
        rw [← Int.mul_assoc 15, Int.mul_left_comm 15 (ε_den : Int), Int.mul_comm 15 ((15 : Int) ^ h)]
      have hB : ∀ C x y : Int, 15 * (C * (x - y)) + C * x = C * (x * 16 - y * 15) := by
        intro C x y
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have h1 : 15 * (C * x) = C * (x * 15) := by
          rw [Int.mul_left_comm 15 C, Int.mul_comm 15 x]
        have h2 : 15 * (C * y) = C * (y * 15) := by
          rw [Int.mul_left_comm 15 C, Int.mul_comm 15 y]
        have h3 : C * (x * 15) + C * x = C * (x * 16) := by
          rw [← Int.mul_add]
          have : x * 15 + x = x * 16 := by omega
          rw [this]
        rw [h1, h2]
        omega
      rw [hA, hB (6 * (ε_num : Int) * (8 : Int) ^ N) ((16 : Int) ^ h) ((15 : Int) ^ h)]
    omega

/-- Helper: if A < B (A ≥ 1), then ∃ N0, ∀ N ≥ N0, C * A^N < B^N. -/
theorem exp_dominates_const {A B : Nat} (hA : 1 ≤ A) (hAB : A < B) (C : Nat) :
    ∃ N0 : Nat, ∀ N, N0 ≤ N → C * A ^ N < B ^ N := by
  have hbernoulli : ∀ k, A ^ k + k * A ^ (k - 1) ≤ B ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp; omega
      | succ k' =>
        have hstep : B ^ (k' + 2) ≥ B ^ (k' + 1) * (A + 1) := by
          rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hAB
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
  have hdouble : 2 * A ^ A ≤ B ^ A := by
    have hb := hbernoulli A
    have hAA : A * A ^ (A - 1) = A ^ A := by
      cases A with
      | zero => omega
      | succ a' => rw [Nat.pow_succ, Nat.mul_comm]; rfl
    rw [hAA] at hb; omega
  have hpow2 : ∀ m, 2 ^ m * A ^ (m * A) ≤ B ^ (m * A) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmul := Nat.mul_le_mul ih hdouble
      have hlhs : (2 ^ m * A ^ (m * A)) * (2 * A ^ A) = 2 ^ (m + 1) * A ^ ((m + 1) * A) := by
        rw [Nat.pow_succ 2 m, Nat.add_mul, Nat.one_mul, Nat.pow_add]
        rw [Nat.mul_assoc (2 ^ m), ← Nat.mul_assoc (A ^ (m * A)) 2, Nat.mul_comm (A ^ (m * A)) 2,
            Nat.mul_assoc 2, ← Nat.mul_assoc (2 ^ m) 2]
      have hrhs : B ^ (m * A) * B ^ A = B ^ ((m + 1) * A) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
      rw [hlhs, hrhs] at hmul; exact hmul
  have hlt2 : C < 2 ^ (C + 1) := by
    clear hpow2 hdouble hbernoulli
    induction C with
    | zero => decide
    | succ c ih => rw [Nat.pow_succ]; omega
  refine ⟨(C + 1) * A, ?_⟩
  intro N hN
  have hbase := hpow2 (C + 1)
  have hrem : A ^ (N - (C + 1) * A) ≤ B ^ (N - (C + 1) * A) :=
    Nat.pow_le_pow_left (Nat.le_of_lt hAB) _
  have hcomb := Nat.mul_le_mul hbase hrem
  have hadd : (C + 1) * A + (N - (C + 1) * A) = N := by omega
  rw [Nat.mul_assoc, ← Nat.pow_add, hadd, ← Nat.pow_add, hadd] at hcomb
  have hstrict : C * A ^ N < 2 ^ (C + 1) * A ^ N :=
    Nat.mul_lt_mul_of_pos_right hlt2 (Nat.pow_pos (by omega))
  exact Nat.lt_of_lt_of_le hstrict hcomb

/-- Theorem 4.4 (Immortal Odd-Seed Window Spike):
    For any immortal odd integer a ≥ 1 and any N ≥ 1 with (a + 1) * 3^(5N) ≤ 4^(5N) and a < 2^(5N),
    there exists n_* ∈ [5N, 10N) such that 3 * 4^(popcount a) * L_int n_* > 2 * 8^n_*. -/
theorem immortal_odd_seed_window_spike {a N : Nat} (ha1 : 1 ≤ a) (ha_odd : a % 2 = 1)
    (himm : Immortal a) (ha_lt : a < 2 ^ (5 * N))
    (hN_large : (a + 1) * 3 ^ (5 * N) ≤ 4 ^ (5 * N)) :
    ∃ n : Nat, 5 * N ≤ n ∧ n < 10 * N ∧
      2 * 8 ^ n < 3 * 4 ^ popcount a * L_int n := by
  -- Cannot have digit a j = 0 for all j ∈ [5N, 10N), else 2^(5N) ∣ orbit a (5N) < (a+1)*(3/2)^(5N)
  have hex1 : ∃ j, j < 5 * N ∧ digit a (5 * N + j) = 1 := by
    apply Classical.byContradiction
    intro hnone
    have hall0 : ∀ j, j < 5 * N → digit a (5 * N + j) = 0 := by
      intro j hj
      have hne : digit a (5 * N + j) ≠ 1 := fun h1 => hnone ⟨j, hj, h1⟩
      have hle := digit_le_one a (5 * N + j)
      omega
    have hunroll := orbit_unroll (orbit a (5 * N)) (5 * N)
    have hcz : carrySum (digit (orbit a (5 * N))) (5 * N) = 0 := by
      apply carrySum_zero_run
      intro i hi; rw [digit_shift]; exact hall0 i hi
    rw [hcz, Nat.add_zero] at hunroll
    have hdvd : 2 ^ (5 * N) ∣ 3 ^ (5 * N) * orbit a (5 * N) := ⟨_, hunroll.symm⟩
    have hdvd_Y : 2 ^ (5 * N) ∣ orbit a (5 * N) := pow2_dvd_of_dvd_pow3_mul _ _ _ hdvd
    have hYpos := orbit_pos ha1 (5 * N)
    have hle : 2 ^ (5 * N) ≤ orbit a (5 * N) := Nat.le_of_dvd (by omega) hdvd_Y
    have hub := orbit_upper_bound a (5 * N)
    have h4 : 2 ^ (5 * N) * 2 ^ (5 * N) = 4 ^ (5 * N) := by rw [← Nat.mul_pow]
    have hmul := Nat.mul_le_mul_left (2 ^ (5 * N)) hle
    omega
  rcases hex1 with ⟨j, hj, hdig1⟩
  let n := 5 * N + j
  refine ⟨n, by omega, by omega, ?_⟩
  -- Since digit a n = 1 and Rword (prefixWord a 0 (n+1)) > 0, we have 3 * Rword (prefixWord a 0 n) > 2^(n+1)
  have hlive := himm (n + 1)
  have hstep : Rword (prefixWord a 0 (n + 1)) = stepR n (Rword (prefixWord a 0 n)) true := by
    simp only [prefixWord, Nat.zero_add, Rword_append_one, prefixWord_length]
    have hdig1' : digit a n = 1 := hdig1
    rw [hdig1']; rfl
  rw [hstep] at hlive
  unfold stepR at hlive
  have hRgt : 3 * Rword (prefixWord a 0 n) > 2 ^ (n + 1) := by
    by_cases h : 3 * Rword (prefixWord a 0 n) > 2 ^ (n + 1)
    · exact h
    · simp [h] at hlive
  -- Bound L_int n from below by the single term a < 2^(5N) ≤ 2^n
  have ha_ltn : a < 2 ^ n := Nat.lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by omega) (by omega))
  have hpc_le : popcount a ≤ n := popcount_le_bits a n ha_ltn
  have hterm : 4 ^ (n - popcount a) * Rword (prefixWord a 0 n) ≤ L_int n := by
    unfold L_int
    have h := sumNatRange_term_le
      (fun x => if x % 2 = 1 then 4 ^ (n - popcount x) * Rword (prefixWord x 0 n) else 0)
      a (2 ^ n) ha_ltn
    simpa [ha_odd] using h
  have h4pow : 4 ^ popcount a * 4 ^ (n - popcount a) = 4 ^ n := by
    rw [← Nat.pow_add]
    have hadd : popcount a + (n - popcount a) = n := by omega
    rw [hadd]
  have h8pow : 4 ^ n * 2 ^ (n + 1) = 2 * 8 ^ n := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_pow, Nat.mul_comm (8 ^ n) 2]
  have h1 : 3 * 4 ^ popcount a * (4 ^ (n - popcount a) * Rword (prefixWord a 0 n)) =
            4 ^ n * (3 * Rword (prefixWord a 0 n)) := by
    rw [← Nat.mul_assoc, Nat.mul_assoc 3, h4pow, Nat.mul_comm 3 (4 ^ n), Nat.mul_assoc]
  have h2 : 4 ^ n * 2 ^ (n + 1) < 4 ^ n * (3 * Rword (prefixWord a 0 n)) :=
    Nat.mul_lt_mul_of_pos_left hRgt (Nat.pow_pos (by omega))
  have h3 : 3 * 4 ^ popcount a * (4 ^ (n - popcount a) * Rword (prefixWord a 0 n)) ≤
            3 * 4 ^ popcount a * L_int n := Nat.mul_le_mul_left _ hterm
  omega

/-- Target B statement (liminf_{N→∞} max_{N ≤ n ≤ 10N} D_n^{pop}(1/4) ≤ 0)
    in exact integer-scaled form (since D_int n = 2 * 8^n * D_n). -/
def TargetB_Holds : Prop :=
  ∀ ε_num ε_den N0 : Nat, 0 < ε_num → 0 < ε_den →
    ∃ N : Nat, N0 ≤ N ∧
      ∀ n : Nat, N ≤ n → n ≤ 10 * N →
        (ε_den : Int) * D_int n ≤ 2 * (ε_num : Int) * (8 : Int) ^ n

/-- Theorem 4.5 (Target B ⟹ Full Mahler — Unconditional End-to-End Reduction):
    If Target B holds, then NO positive integer a ≥ 1 is immortal. -/
theorem targetB_implies_no_immortal_positive_orbit (hTB : TargetB_Holds) :
    ¬ ∃ a : Nat, 1 ≤ a ∧ Immortal a := by
  rintro ⟨a0, ha0_pos, himm0⟩
  -- Shift to an immortal odd seed a = orbit a0 k
  rcases exists_odd_state ha0_pos with ⟨k, hk_odd⟩
  let a := orbit a0 k
  have ha1 : 1 ≤ a := orbit_pos ha0_pos k
  have ha_odd : a % 2 = 1 := hk_odd
  have himm : Immortal a := immortal_shift himm0 k
  -- Choose threshold N0 large enough for:
  --   (1) N ≥ 1, (2) a < 2^(5N), (3) (a+1)*3^(5N) ≤ 4^(5N), (4) 3 * 4^(popcount a) * (5*15^4)^N < (4*16^4)^N
  rcases exp_dominates_const (A := 3) (B := 4) (by omega) (by omega) (a + 1) with ⟨M1, hM1⟩
  rcases exp_dominates_const (A := 5 * 15 ^ 4) (B := 4 * 16 ^ 4) (by decide) (by decide)
    (3 * 4 ^ popcount a) with ⟨M2, hM2⟩
  let N0 := max 1 (max (a + 1) (max M1 M2))
  -- Apply Target B with ε_num = 1, ε_den = 18 * 4^(popcount a)
  let ε_den := 18 * 4 ^ popcount a
  have hε_pos : 0 < ε_den := by
    dsimp only [ε_den]; have := Nat.pow_pos (a := 4) (n := popcount a) (by omega); omega
  rcases hTB 1 ε_den N0 (by omega) hε_pos with ⟨N, hN_ge, hD_win⟩
  have hN1 : 1 ≤ N := by dsimp only [N0] at hN_ge; omega
  have ha_lt : a < 2 ^ (5 * N) := by
    have hlt1 : a < 2 ^ (a + 1) := by
      clear ha1 ha_odd himm hM1 hM2 hN_ge hD_win hN1
      induction a with
      | zero => decide
      | succ m ih => rw [Nat.pow_succ]; omega
    have hle : a + 1 ≤ 5 * N := by dsimp only [N0] at hN_ge; omega
    exact Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hle)
  have hN_large : (a + 1) * 3 ^ (5 * N) ≤ 4 ^ (5 * N) :=
    Nat.le_of_lt (hM1 (5 * N) (by dsimp only [N0] at hN_ge; omega))
  -- Get window spike n = N + h with 4N ≤ h < 9N
  rcases immortal_odd_seed_window_spike ha1 ha_odd himm ha_lt hN_large with ⟨n, hn_lo, hn_hi, hspike⟩
  let h := n - N
  have hh_lo : 4 * N ≤ h := by dsimp only [h]; omega
  have hn_eq : N + h = n := by dsimp only [h]; omega
  -- Apply global iterated transfer from N to N + h
  have hiter := targetB_global_iterated (N := N) (h := h) (ε_num := 1) (ε_den := ε_den) hN1
    (fun j hj => hD_win (N + j) (by omega) (by omega))
  rw [hn_eq] at hiter
  -- Combine lower bound hspike with upper bound hiter
  have hL_ub := targetB_global_upper_bound hN1
  -- From hspike: 2 * 8^n < 3 * 4^k * L_int n
  -- Multiply by ε_den * 2^h: 2 * ε_den * 8^N * 16^h < 3 * 4^k * (ε_den * 2^h * L_int n)
  have h8n : 2 ^ h * 8 ^ n = 8 ^ N * 16 ^ h := by
    rw [← hn_eq, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ h) (8 ^ N), Nat.mul_assoc, ← Nat.mul_pow]
  have hspike_int : 2 * (ε_den : Int) * (8 : Int) ^ N * (16 : Int) ^ h <
      3 * ((4 ^ popcount a : Nat) : Int) * ((ε_den : Int) * (2 : Int) ^ h * (L_int n : Int)) := by
    have hnat : 2 * ε_den * (8 ^ N * 16 ^ h) < 3 * 4 ^ popcount a * (ε_den * 2 ^ h * L_int n) := by
      rw [← h8n]
      have h1 : 2 * ε_den * (2 ^ h * 8 ^ n) = (ε_den * 2 ^ h) * (2 * 8 ^ n) := by
        calc 2 * ε_den * (2 ^ h * 8 ^ n)
            = ε_den * (2 * (2 ^ h * 8 ^ n)) := by rw [Nat.mul_comm 2 ε_den, Nat.mul_assoc]
          _ = ε_den * (2 ^ h * (2 * 8 ^ n)) := by rw [Nat.mul_left_comm 2 (2 ^ h)]
          _ = (ε_den * 2 ^ h) * (2 * 8 ^ n) := by rw [← Nat.mul_assoc]
      have h2 : 3 * 4 ^ popcount a * (ε_den * 2 ^ h * L_int n) =
                (ε_den * 2 ^ h) * (3 * 4 ^ popcount a * L_int n) := by
        rw [← Nat.mul_assoc (3 * 4 ^ popcount a), Nat.mul_comm (3 * 4 ^ popcount a) (ε_den * 2 ^ h),
            Nat.mul_assoc (ε_den * 2 ^ h)]
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_left hspike (Nat.mul_pos hε_pos (Nat.pow_pos (by omega)))
    have hcast : ((2 * ε_den * (8 ^ N * 16 ^ h) : Nat) : Int) <
                 ((3 * 4 ^ popcount a * (ε_den * 2 ^ h * L_int n) : Nat) : Int) :=
      Int.ofNat_lt.mpr hnat
    have hL : ((2 * ε_den * (8 ^ N * 16 ^ h) : Nat) : Int) =
              2 * (ε_den : Int) * (8 : Int) ^ N * (16 : Int) ^ h := by
      simp only [Int.natCast_mul, Int.natCast_pow, Int.mul_assoc]; rfl
    have hR : ((3 * 4 ^ popcount a * (ε_den * 2 ^ h * L_int n) : Nat) : Int) =
              3 * ((4 ^ popcount a : Nat) : Int) * ((ε_den : Int) * (2 : Int) ^ h * (L_int n : Int)) := by
      simp only [Int.natCast_mul, Int.natCast_pow, Int.mul_assoc]; rfl
    rw [← hL, ← hR]; exact hcast
  -- Now multiply hiter by 3 * 4^(popcount a):
  have hcoef_pos : (0 : Int) ≤ 3 * ((4 ^ popcount a : Nat) : Int) := by
    have := Int.natCast_nonneg (4 ^ popcount a); omega
  have hiter_mul : 3 * ((4 ^ popcount a : Nat) : Int) * ((ε_den : Int) * (2 : Int) ^ h * (L_int n : Int)) ≤
      3 * ((4 ^ popcount a : Nat) : Int) * ((ε_den : Int) * (15 : Int) ^ h * (L_int N : Int) +
        6 * (1 : Int) * (8 : Int) ^ N * ((16 : Int) ^ h - (15 : Int) ^ h)) := by
    have h1cast : ((1 : Nat) : Int) = (1 : Int) := rfl
    rw [h1cast] at hiter
    have hsub := Int.mul_nonneg hcoef_pos (Int.sub_nonneg.mpr hiter)
    rw [Int.mul_sub] at hsub; omega
  -- Note 3 * 4^k * 6 * 1 = 18 * 4^k = ε_den, and (16^h - 15^h) ≤ 16^h!
  have h15nonneg : (0 : Int) ≤ (15 : Int) ^ h := by
    show (0 : Int) ≤ ((15 ^ h : Nat) : Int); exact Int.natCast_nonneg _
  have h8Nnonneg : (0 : Int) ≤ (8 : Int) ^ N := by
    show (0 : Int) ≤ ((8 ^ N : Nat) : Int); exact Int.natCast_nonneg _
  have hsecond : 3 * ((4 ^ popcount a : Nat) : Int) * (6 * (1 : Int) * (8 : Int) ^ N * ((16 : Int) ^ h - (15 : Int) ^ h)) ≤
                 (ε_den : Int) * (8 : Int) ^ N * (16 : Int) ^ h := by
    have h18 : 3 * ((4 ^ popcount a : Nat) : Int) * (6 * (1 : Int)) = (ε_den : Int) := by
      dsimp only [ε_den]; simp only [Int.natCast_mul]; omega
    have hrew : 3 * ((4 ^ popcount a : Nat) : Int) * (6 * (1 : Int) * (8 : Int) ^ N * ((16 : Int) ^ h - (15 : Int) ^ h)) =
                (ε_den : Int) * (8 : Int) ^ N * (16 : Int) ^ h - (ε_den : Int) * (8 : Int) ^ N * (15 : Int) ^ h := by
      rw [← Int.mul_assoc (3 * ((4 ^ popcount a : Nat) : Int)), ← Int.mul_assoc (3 * ((4 ^ popcount a : Nat) : Int)),
          h18, Int.mul_sub]
    rw [hrew]
    have hnn : 0 ≤ (ε_den : Int) * (8 : Int) ^ N * (15 : Int) ^ h :=
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) h8Nnonneg) h15nonneg
    omega
  -- Therefore: ε_den * 8^N * 16^h < 3 * 4^k * ε_den * 15^h * L_int N ≤ 3 * 4^k * ε_den * 15^h * 10^N
  have hcomb : (ε_den : Int) * (8 : Int) ^ N * (16 : Int) ^ h <
               3 * ((4 ^ popcount a : Nat) : Int) * ((ε_den : Int) * (15 : Int) ^ h * (L_int N : Int)) := by
    have h2eq : 2 * (ε_den : Int) * (8 : Int) ^ N * (16 : Int) ^ h =
                2 * ((ε_den : Int) * (8 : Int) ^ N * (16 : Int) ^ h) := by
      simp only [Int.mul_assoc]
    rw [Int.mul_add] at hiter_mul
    rw [h2eq] at hspike_int
    omega
  -- Convert back to Nat and cancel ε_den
  have hnat_comb : ε_den * (8 ^ N * 16 ^ h) < ε_den * (3 * 4 ^ popcount a * (15 ^ h * 10 ^ N)) := by
    have h1 : ((ε_den * (8 ^ N * 16 ^ h) : Nat) : Int) <
              ((3 * 4 ^ popcount a * (ε_den * 15 ^ h * L_int N) : Nat) : Int) := by
      have hL1 : ((ε_den * (8 ^ N * 16 ^ h) : Nat) : Int) = (ε_den : Int) * (8 : Int) ^ N * (16 : Int) ^ h := by
        simp only [Int.natCast_mul, Int.natCast_pow, Int.mul_assoc]; rfl
      have hR1 : ((3 * 4 ^ popcount a * (ε_den * 15 ^ h * L_int N) : Nat) : Int) =
                 3 * ((4 ^ popcount a : Nat) : Int) * ((ε_den : Int) * (15 : Int) ^ h * (L_int N : Int)) := by
        simp only [Int.natCast_mul, Int.natCast_pow, Int.mul_assoc]; rfl
      rw [hL1, hR1]
      exact hcomb
    have h2 : ε_den * (8 ^ N * 16 ^ h) < 3 * 4 ^ popcount a * (ε_den * 15 ^ h * L_int N) :=
      Int.ofNat_lt.mp h1
    have h3 : 3 * 4 ^ popcount a * (ε_den * 15 ^ h * L_int N) ≤
              ε_den * (3 * 4 ^ popcount a * (15 ^ h * 10 ^ N)) := by
      have hr : 3 * 4 ^ popcount a * (ε_den * 15 ^ h * L_int N) =
                ε_den * (3 * 4 ^ popcount a * (15 ^ h * L_int N)) := by
        rw [Nat.mul_assoc ε_den, ← Nat.mul_assoc (3 * 4 ^ popcount a),
            Nat.mul_comm (3 * 4 ^ popcount a) ε_den, Nat.mul_assoc]
      rw [hr]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL_ub))
    exact Nat.lt_of_lt_of_le h2 h3
  have hcancel : 8 ^ N * 16 ^ h < 3 * 4 ^ popcount a * (15 ^ h * 10 ^ N) :=
    Nat.lt_of_mul_lt_mul_left hnat_comb
  -- Use h ≥ 4N: 16^h * 15^(4N) ≥ 15^h * 16^(4N)
  have hmon : 15 ^ h * 16 ^ (4 * N) ≤ 16 ^ h * 15 ^ (4 * N) := by
    have hsplit : h = 4 * N + (h - 4 * N) := by omega
    conv => lhs; lhs; rw [hsplit]
    conv => rhs; lhs; rw [hsplit]
    rw [Nat.pow_add, Nat.pow_add]
    have h1 : 15 ^ (4 * N) * 15 ^ (h - 4 * N) * 16 ^ (4 * N) =
              (15 ^ (4 * N) * 16 ^ (4 * N)) * 15 ^ (h - 4 * N) := by
      rw [Nat.mul_assoc, Nat.mul_comm (15 ^ (h - 4 * N)), ← Nat.mul_assoc]
    have h2 : 16 ^ (4 * N) * 16 ^ (h - 4 * N) * 15 ^ (4 * N) =
              (15 ^ (4 * N) * 16 ^ (4 * N)) * 16 ^ (h - 4 * N) := by
      rw [Nat.mul_assoc, Nat.mul_comm (16 ^ (h - 4 * N)), ← Nat.mul_assoc, Nat.mul_comm (16 ^ (4 * N))]
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  -- Multiply hcancel by 15^(4N) and apply hmon, then cancel 15^h * 2^N:
  have hfinal : 15 ^ h * (2 ^ N * (4 * 16 ^ 4) ^ N) <
                15 ^ h * (2 ^ N * (3 * 4 ^ popcount a * (5 * 15 ^ 4) ^ N)) := by
    have hstep1 : 8 ^ N * (15 ^ h * 16 ^ (4 * N)) ≤ 8 ^ N * (16 ^ h * 15 ^ (4 * N)) :=
      Nat.mul_le_mul_left _ hmon
    have hstep2 : 8 ^ N * (16 ^ h * 15 ^ (4 * N)) <
                  3 * 4 ^ popcount a * (15 ^ h * 10 ^ N) * 15 ^ (4 * N) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hcancel (Nat.pow_pos (by omega))
    have hlt := Nat.lt_of_le_of_lt hstep1 hstep2
    have hL : 8 ^ N * (15 ^ h * 16 ^ (4 * N)) = 15 ^ h * (2 ^ N * (4 * 16 ^ 4) ^ N) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      have h8 : 8 ^ N = 2 ^ N * 4 ^ N := by rw [← Nat.mul_pow]
      rw [h8]
      have hrearr : ∀ a b c d : Nat, (a * b) * (c * d) = c * (a * (b * d)) := by
        intro a b c d
        calc (a * b) * (c * d)
            = a * (b * (c * d)) := by simp only [Nat.mul_assoc]
          _ = a * (c * (b * d)) := by rw [Nat.mul_left_comm b c]
          _ = c * (a * (b * d)) := by rw [Nat.mul_left_comm a c]
      exact hrearr (2 ^ N) (4 ^ N) (15 ^ h) (16 ^ (4 * N))
    have hR : 3 * 4 ^ popcount a * (15 ^ h * 10 ^ N) * 15 ^ (4 * N) =
              15 ^ h * (2 ^ N * (3 * 4 ^ popcount a * (5 * 15 ^ 4) ^ N)) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      have h10 : 10 ^ N = 2 ^ N * 5 ^ N := by rw [← Nat.mul_pow]
      rw [h10]
      have hrearr : ∀ c x y z w : Nat, c * (x * (y * z)) * w = x * (y * (c * (z * w))) := by
        intro c x y z w
        calc c * (x * (y * z)) * w
            = x * (c * (y * z)) * w := by rw [Nat.mul_left_comm c x]
          _ = x * (y * (c * z)) * w := by rw [Nat.mul_left_comm c y]
          _ = x * (y * (c * (z * w))) := by simp only [Nat.mul_assoc]
      exact hrearr (3 * 4 ^ popcount a) (15 ^ h) (2 ^ N) (5 ^ N) (15 ^ (4 * N))
    rw [← hL, ← hR]; exact hlt
  have hcontra : (4 * 16 ^ 4) ^ N < 3 * 4 ^ popcount a * (5 * 15 ^ 4) ^ N :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hfinal)
  have hdom := hM2 N (by dsimp only [N0] at hN_ge; omega)
  omega

end TrackBAndTargetBMahlerReduction
