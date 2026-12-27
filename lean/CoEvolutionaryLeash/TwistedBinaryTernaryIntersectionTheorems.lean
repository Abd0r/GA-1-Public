/-
  Module #89: TwistedBinaryTernaryIntersectionTheorems.lean
  Pure Lean 4.37.0-rc1 Kernel Formalization (zero Mathlib, zero sorry,
  zero admit, zero native_decide, zero custom axioms).

  Formalizes the Twisted Binary-Ternary Intersection Core:
    1. Exact Mahler 3/2-ceiling dynamics T(y) = (3y + y % 2)/2, unrolling
       identity 2^n * Y_n = 3^n * a + carrySum, strict growth, and unboundedness.
    2. Exact integer-scaled reserve R(w) = 2^m * t_m(w), exact reserve
       conservation ∑_{w ∈ W_m} R(w) = 3^m, and the 4-line exact live-word
       bounds (3/2)^m ≤ |W_m| ≤ 3(3/2)^m - 2 < 3(3/2)^m.
    3. Exact two-sided (2^L, 3^K) single-orbit collapse:
         Y_n(a) ∈ A(3^{K_n}) ∩ B(2^{L_n}) ∩ [3^{K_n-1}, 3^{K_n}).
    4. Exact sub-critical dimension gap (log_3(3/2) + log_2(3/2) < 1) via
       3^17 < 2^27 yielding explicit power saving (3^L)^289 * 2^(19K) < (2^(K+L))^289 * 2^160.
    5. Exact finite-scale elimination principle: I_K = ∅ → no immortal 1 ≤ a < 2^K.
    6. Exact telescoping S-unit identities over ℤ for 3^r 2^(K-1-r) and 3^(K-1-r) 2^r.
-/

namespace TwistedBinaryTernaryIntersection

-- ============================================================================
-- Section 1: Exact Mahler 3/2-Ceiling Dynamics & Unrolling Identities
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
  unfold T
  omega

theorem digit_le_one (a n : Nat) : digit a n ≤ 1 := by
  unfold digit
  omega

theorem orbit_unroll (a n : Nat) :
    2 ^ n * orbit a n = 3 ^ n * a + carrySum (digit a) n := by
  induction n with
  | zero =>
    simp [orbit, carrySum]
  | succ n ih =>
    have hstep : 2 * orbit a (n + 1) = 3 * orbit a n + digit a n := two_mul_T (orbit a n)
    calc
      2 ^ (n + 1) * orbit a (n + 1)
          = 2 ^ n * (2 * orbit a (n + 1)) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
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

theorem pow2_le_pow3 (n : Nat) : 2 ^ n ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    omega

theorem carrySum_le (d : Nat → Nat) (hd : ∀ i, d i ≤ 1) (n : Nat) :
    carrySum d n + 2 ^ n ≤ 3 ^ n := by
  induction n with
  | zero =>
    simp [carrySum]
  | succ n ih =>
    have hdn : d n ≤ 1 := hd n
    have hdn2 : d n * 2 ^ n ≤ 2 ^ n := by
      calc d n * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hdn
      _ = 2 ^ n := Nat.one_mul _
    simp only [carrySum, Nat.pow_succ]
    omega

theorem orbit_strict_inc {y : Nat} (hy : 1 ≤ y) : y + 1 ≤ T y := by
  have h := two_mul_T y
  omega

theorem orbit_ge_add {a : Nat} (ha : 1 ≤ a) (n : Nat) : a + n ≤ orbit a n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have hpos : 1 ≤ orbit a n := by omega
    have hinc := orbit_strict_inc hpos
    change a + (n + 1) ≤ T (orbit a n)
    omega

theorem orbit_pos {a : Nat} (ha : 1 ≤ a) (n : Nat) : 1 ≤ orbit a n := by
  have h := orbit_ge_add ha n
  omega

theorem orbit_lt_three_mul {y : Nat} (hy : 1 ≤ y) : T y < 3 * y := by
  have h := two_mul_T y
  omega

theorem orbit_succ_lt_three_mul {a : Nat} (ha : 1 ≤ a) (n : Nat) :
    orbit a (n + 1) < 3 * orbit a n :=
  orbit_lt_three_mul (orbit_pos ha n)

theorem orbit_at_K_lt_pow3 {a K : Nat} (ha : a < 2 ^ K) :
    orbit a K < 3 ^ K := by
  have hunroll := orbit_unroll a K
  have hcarry := carrySum_le (digit a) (digit_le_one a) K
  have hpow : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by omega)
  have hmul : 3 ^ K * a + carrySum (digit a) K < 2 ^ K * 3 ^ K := by
    have h1 : a + 1 ≤ 2 ^ K := ha
    have h2 : 3 ^ K * (a + 1) ≤ 3 ^ K * 2 ^ K := Nat.mul_le_mul_left (3 ^ K) h1
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (3 ^ K) (2 ^ K)] at h2
    omega
  rw [← hunroll] at hmul
  exact Nat.lt_of_mul_lt_mul_left hmul

theorem orbit_shift (a n k : Nat) : orbit (orbit a n) k = orbit a (n + k) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    have h : n + (k + 1) = (n + k) + 1 := by omega
    rw [h]
    simp only [orbit, ih]

theorem digit_shift (a n k : Nat) : digit (orbit a n) k = digit a (n + k) := by
  unfold digit
  rw [orbit_shift]

-- ============================================================================
-- Section 2: Exact Integer-Scaled Reserve & 4-Line Live-Word Bounds
-- ============================================================================

def stepR (m r : Nat) (d : Bool) : Nat :=
  match d with
  | false => min (2 ^ (m + 1)) (3 * r)
  | true => if 3 * r > 2 ^ (m + 1) then 3 * r - 2 ^ (m + 1) else 0

theorem stepR_le_pow2 {m r : Nat} (hr : r ≤ 2 ^ m) (d : Bool) :
    stepR m r d ≤ 2 ^ (m + 1) := by
  cases d with
  | false =>
    simp [stepR]
    exact Nat.min_le_left _ _
  | true =>
    simp only [stepR]
    split
    · rw [Nat.pow_succ]; omega
    · exact Nat.zero_le _

theorem stepR_sum {m r : Nat} (_hr : r ≤ 2 ^ m) :
    stepR m r false + stepR m r true = 3 * r := by
  simp only [stepR]
  by_cases h : 3 * r > 2 ^ (m + 1)
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
    omega
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

theorem stepR_mono {m r1 r2 : Nat} (h : r1 ≤ r2) (d : Bool) :
    stepR m r1 d ≤ stepR m r2 d := by
  cases d with
  | false =>
    simp only [stepR]
    omega
  | true =>
    simp only [stepR]
    split <;> split <;> omega

theorem stepR_zero (m : Nat) (d : Bool) : stepR m 0 d = 0 := by
  cases d <;> simp [stepR]

def Rfold : Nat → Nat → List Bool → Nat
  | _, r, [] => r
  | m, r, d :: ds => Rfold (m + 1) (stepR m r d) ds

def Rword (w : List Bool) : Nat := Rfold 0 1 w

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
  unfold Rword
  rw [Rfold_append]
  simp [Rfold]

theorem Rfold_le_pow2 (m r : Nat) (w : List Bool) (hr : r ≤ 2 ^ m) :
    Rfold m r w ≤ 2 ^ (m + w.length) := by
  induction w generalizing m r with
  | nil => simp [Rfold, hr]
  | cons d ds ih =>
    simp only [Rfold, List.length_cons]
    have hstep := stepR_le_pow2 hr d
    have hres := ih (m + 1) (stepR m r d) hstep
    have hlen : m + 1 + ds.length = m + (ds.length + 1) := by omega
    rw [hlen] at hres
    exact hres

theorem Rword_le_pow2 (w : List Bool) : Rword w ≤ 2 ^ w.length := by
  have h := Rfold_le_pow2 0 1 w (by simp)
  simpa [Rword] using h

theorem Rfold_mono (m r1 r2 : Nat) (w : List Bool) (h : r1 ≤ r2) :
    Rfold m r1 w ≤ Rfold m r2 w := by
  induction w generalizing m r1 r2 with
  | nil => exact h
  | cons d ds ih =>
    exact ih (m + 1) (stepR m r1 d) (stepR m r2 d) (stepR_mono h d)

theorem Rfold_zero (m : Nat) (w : List Bool) : Rfold m 0 w = 0 := by
  induction w generalizing m with
  | nil => rfl
  | cons d ds ih =>
    simp only [Rfold, stepR_zero]
    exact ih (m + 1)

theorem Rfold_scale (m k r : Nat) (w : List Bool) :
    2 ^ k * Rfold m r w = Rfold (m + k) (2 ^ k * r) w := by
  induction w generalizing m r with
  | nil => rfl
  | cons d ds ih =>
    simp only [Rfold]
    have hstep : 2 ^ k * stepR m r d = stepR (m + k) (2 ^ k * r) d := by
      cases d with
      | false =>
        simp only [stepR]
        have hpow : 2 ^ (m + k + 1) = 2 ^ k * 2 ^ (m + 1) := by
          have : m + k + 1 = k + (m + 1) := by omega
          rw [this, Nat.pow_add]
        have hmul : 3 * (2 ^ k * r) = 2 ^ k * (3 * r) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ k), Nat.mul_assoc]
        rw [hpow, hmul]
        by_cases hle : 2 ^ (m + 1) ≤ 3 * r
        · have hle' : 2 ^ k * 2 ^ (m + 1) ≤ 2 ^ k * (3 * r) := Nat.mul_le_mul_left _ hle
          rw [Nat.min_eq_left hle, Nat.min_eq_left hle']
        · have hlt : 3 * r ≤ 2 ^ (m + 1) := Nat.le_of_not_le hle
          have hlt' : 2 ^ k * (3 * r) ≤ 2 ^ k * 2 ^ (m + 1) := Nat.mul_le_mul_left _ hlt
          rw [Nat.min_eq_right hlt, Nat.min_eq_right hlt']
      | true =>
        simp only [stepR]
        have hpow : 2 ^ (m + k + 1) = 2 ^ k * 2 ^ (m + 1) := by
          have : m + k + 1 = k + (m + 1) := by omega
          rw [this, Nat.pow_add]
        have hmul : 3 * (2 ^ k * r) = 2 ^ k * (3 * r) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ k), Nat.mul_assoc]
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        rw [hpow, hmul]
        by_cases hgt : 3 * r > 2 ^ (m + 1)
        · have hgt' : 2 ^ k * (3 * r) > 2 ^ k * 2 ^ (m + 1) :=
            Nat.mul_lt_mul_of_pos_left hgt hpos
          simp [hgt, hgt', Nat.mul_sub_left_distrib]
        · have hle' : ¬ (2 ^ k * (3 * r) > 2 ^ k * 2 ^ (m + 1)) := by
            intro hc
            exact hgt (Nat.lt_of_mul_lt_mul_left hc)
          simp [hgt, hle']
    rw [ih (m + 1) (stepR m r d)]
    have hadd : m + 1 + k = m + k + 1 := by omega
    rw [hadd, hstep]

theorem Rword_suffix_pos {w1 w2 : List Bool} (h : Rword (w1 ++ w2) > 0) :
    Rword w2 > 0 := by
  unfold Rword at h ⊢
  rw [Rfold_append] at h
  have hle : Rfold 0 1 w1 ≤ 2 ^ w1.length := Rword_le_pow2 w1
  have hmono : Rfold (0 + w1.length) (Rfold 0 1 w1) w2 ≤
               Rfold (0 + w1.length) (2 ^ w1.length) w2 :=
    Rfold_mono _ _ _ w2 hle
  have hscale : 2 ^ w1.length * Rfold 0 1 w2 = Rfold (0 + w1.length) (2 ^ w1.length * 1) w2 :=
    Rfold_scale 0 w1.length 1 w2
  rw [Nat.mul_one] at hscale
  have hpos : 0 < 2 ^ w1.length * Rfold 0 1 w2 := by omega
  exact Nat.pos_of_mul_pos_left hpos

theorem Rword_prefix_pos {w1 w2 : List Bool} (h : Rword (w1 ++ w2) > 0) :
    Rword w1 > 0 := by
  unfold Rword at h ⊢
  rw [Rfold_append] at h
  by_cases hz : Rfold 0 1 w1 = 0
  · rw [hz, Rfold_zero] at h
    omega
  · omega

-- All binary words of length m
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allWords m).flatMap (fun w => [w ++ [false], w ++ [true]])

theorem allWords_length_mem (m : Nat) :
    ∀ w ∈ allWords m, w.length = m := by
  induction m with
  | zero =>
    intro w hw
    simp [allWords] at hw
    rw [hw]; rfl
  | succ m ih =>
    intro w hw
    simp only [allWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨u, hu, rfl | rfl⟩
    · simp [ih u hu]
    · simp [ih u hu]

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_append (l1 l2 : List Nat) :
    sumList (l1 ++ l2) = sumList l1 + sumList l2 := by
  induction l1 with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Nat.add_assoc]

def sumR (m : Nat) : Nat := sumList ((allWords m).map Rword)

def liveCount (m : Nat) : Nat :=
  ((allWords m).filter (fun w => decide (Rword w > 0))).length

def branchCount (m : Nat) : Nat :=
  ((allWords m).filter (fun w => decide (3 * Rword w > 2 ^ (m + 1)))).length

theorem sumR_step_aux (m : Nat) (ws : List (List Bool)) (hlen : ∀ w ∈ ws, w.length = m) :
    sumList ((ws.flatMap (fun w => [w ++ [false], w ++ [true]])).map Rword) =
    3 * sumList (ws.map Rword) := by
  induction ws with
  | nil => simp [sumList]
  | cons w ws ih =>
    have hw : w.length = m := hlen w (List.mem_cons_self ..)
    have hws : ∀ u ∈ ws, u.length = m := fun u hu => hlen u (List.mem_cons_of_mem w hu)
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
               sumList_append, sumList, Nat.add_zero]
    rw [ih hws, Rword_append_one, Rword_append_one, hw]
    have hle : Rword w ≤ 2 ^ m := by rw [← hw]; exact Rword_le_pow2 w
    have hsum : stepR m (Rword w) false + stepR m (Rword w) true = 3 * Rword w :=
      stepR_sum hle
    omega

/-- Theorem 2.1 (Exact Reserve Conservation): ∑_{w ∈ W_m} R(w) = 3^m. -/
theorem exact_reserve_conservation (m : Nat) : sumR m = 3 ^ m := by
  induction m with
  | zero =>
    simp [sumR, allWords, sumList, Rword, Rfold]
  | succ m ih =>
    unfold sumR
    simp only [allWords]
    rw [sumR_step_aux m (allWords m) (allWords_length_mem m)]
    change 3 * sumR m = 3 ^ (m + 1)
    rw [ih, Nat.pow_succ, Nat.mul_comm]

theorem sumList_le_filter_mul (m : Nat) (ws : List (List Bool))
    (hlen : ∀ w ∈ ws, w.length = m) :
    sumList (ws.map Rword) ≤
    (ws.filter (fun w => decide (Rword w > 0))).length * 2 ^ m := by
  induction ws with
  | nil => simp [sumList]
  | cons w ws ih =>
    have hw : w.length = m := hlen w (List.mem_cons_self ..)
    have hws : ∀ u ∈ ws, u.length = m := fun u hu => hlen u (List.mem_cons_of_mem w hu)
    have hih := ih hws
    have hle : Rword w ≤ 2 ^ m := by rw [← hw]; exact Rword_le_pow2 w
    simp only [List.map_cons, sumList, List.filter_cons]
    by_cases hpos : Rword w > 0
    · have hd : decide (Rword w > 0) = true := decide_eq_true hpos
      rw [hd]
      simp only [ite_true, List.length_cons, Nat.succ_mul]
      omega
    · have hz : Rword w = 0 := by omega
      have hd : decide (Rword w > 0) = false := decide_eq_false hpos
      rw [hd, hz]
      simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      exact hih

/-- Theorem 2.2 (Exact Live-Word Lower Bound): 3^m ≤ |W_m| * 2^m, i.e., (3/2)^m ≤ |W_m|. -/
theorem liveCount_lower_bound (m : Nat) : 3 ^ m ≤ liveCount m * 2 ^ m := by
  rw [← exact_reserve_conservation m]
  exact sumList_le_filter_mul m (allWords m) (allWords_length_mem m)

theorem liveCount_succ_aux (m : Nat) (ws : List (List Bool))
    (hlen : ∀ w ∈ ws, w.length = m) :
    ((ws.flatMap (fun w => [w ++ [false], w ++ [true]])).filter
      (fun w => decide (Rword w > 0))).length =
    (ws.filter (fun w => decide (Rword w > 0))).length +
    (ws.filter (fun w => decide (3 * Rword w > 2 ^ (m + 1)))).length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw : w.length = m := hlen w (List.mem_cons_self ..)
    have hws : ∀ u ∈ ws, u.length = m := fun u hu => hlen u (List.mem_cons_of_mem w hu)
    have hih := ih hws
    simp only [List.flatMap_cons, List.filter_append, List.length_append, hih]
    simp only [List.filter_cons, List.filter_nil, Rword_append_one, hw, stepR]
    have hpow : 0 < 2 ^ (m + 1) := Nat.pow_pos (by omega)
    by_cases hbr : 3 * Rword w > 2 ^ (m + 1)
    · have hpos : Rword w > 0 := by omega
      have hmin : min (2 ^ (m + 1)) (3 * Rword w) > 0 := by
        rw [Nat.min_eq_left (Nat.le_of_lt hbr)]; exact hpow
      have hsub : 3 * Rword w - 2 ^ (m + 1) > 0 := by omega
      simp [hbr, hpos, hmin, hsub]
      omega
    · by_cases hpos : Rword w > 0
      · have hmin : min (2 ^ (m + 1)) (3 * Rword w) > 0 := by
          rw [Nat.min_eq_right (Nat.le_of_not_lt hbr)]; omega
        simp [hbr, hpos, hmin]
        omega
      · have hz : Rword w = 0 := by omega
        simp [hz]

theorem liveCount_succ_eq (m : Nat) :
    liveCount (m + 1) = liveCount m + branchCount m := by
  unfold liveCount branchCount
  simp only [allWords]
  exact liveCount_succ_aux m (allWords m) (allWords_length_mem m)

theorem branchCount_bound_aux (m : Nat) (ws : List (List Bool)) :
    (ws.filter (fun w => decide (3 * Rword w > 2 ^ (m + 1)))).length * 2 ^ (m + 1) ≤
    3 * sumList (ws.map Rword) := by
  induction ws with
  | nil => simp [sumList]
  | cons w ws ih =>
    simp only [List.filter_cons, List.map_cons, sumList]
    by_cases hbr : 3 * Rword w > 2 ^ (m + 1)
    · have hd : decide (3 * Rword w > 2 ^ (m + 1)) = true := decide_eq_true hbr
      rw [hd]
      simp only [ite_true, List.length_cons]
      rw [Nat.succ_mul]
      omega
    · have hd : decide (3 * Rword w > 2 ^ (m + 1)) = false := decide_eq_false hbr
      rw [hd]
      simp only [Bool.false_eq_true, ite_false]
      omega

theorem branchCount_bound (m : Nat) :
    branchCount m * 2 ^ (m + 1) ≤ 3 ^ (m + 1) := by
  have h := branchCount_bound_aux m (allWords m)
  have hcons := exact_reserve_conservation m
  unfold sumR at hcons
  unfold branchCount
  rw [hcons] at h
  have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h3]
  exact h

/-- Theorem 2.3 (Exact Live-Word Upper Bound): |W_m| * 2^m ≤ 3 * 3^m - 2 * 2^m < 3 * 3^m. -/
theorem liveCount_upper_bound (m : Nat) :
    liveCount m * 2 ^ m + 2 * 2 ^ m ≤ 3 * 3 ^ m := by
  induction m with
  | zero =>
    simp [liveCount, allWords, Rword, Rfold]
  | succ m ih =>
    rw [liveCount_succ_eq, Nat.add_mul]
    have hbr := branchCount_bound m
    have h1 : liveCount m * 2 ^ (m + 1) = 2 * (liveCount m * 2 ^ m) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, ← Nat.mul_assoc, Nat.mul_comm (liveCount m) 2, Nat.mul_assoc]
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem liveCount_strict_upper_bound (m : Nat) :
    liveCount m * 2 ^ m < 3 * 3 ^ m := by
  have h := liveCount_upper_bound m
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  omega

-- ============================================================================
-- Section 3: Exact Two-Sided (2^L, 3^K) Single-Orbit Collapse
-- ============================================================================

def wordCarry : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 3 ^ bs.length + 2 * wordCarry bs

theorem wordCarry_append_one (w : List Bool) (d : Bool) :
    wordCarry (w ++ [d]) = 3 * wordCarry w + (if d then 1 else 0) * 2 ^ w.length := by
  induction w with
  | nil =>
    cases d <;> simp [wordCarry]
  | cons b bs ih =>
    simp only [List.cons_append, wordCarry, List.length_append, List.length_cons,
               List.length_nil, ih]
    have hpow3 : 3 ^ (bs.length + 1) = 3 * 3 ^ bs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow3, hpow2]
    cases b <;> cases d <;> simp <;> omega

def prefixWord (a start : Nat) : Nat → List Bool
  | 0 => []
  | len + 1 => prefixWord a start len ++ [decide (digit a (start + len) = 1)]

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

/-- Past 3-adic set A(3^K) ⊂ [0, 3^K). -/
def InAK (K y : Nat) : Prop :=
  y < 3 ^ K ∧ ∃ w : List Bool, w.length = K ∧ Rword w > 0 ∧
    (2 ^ K * y) % (3 ^ K) = wordCarry w % (3 ^ K)

/-- Future 2-adic set B(2^L) ⊂ [0, 2^L). -/
def InBL (L y : Nat) : Prop :=
  y < 2 ^ L ∧ ∃ w : List Bool, w.length = L ∧ Rword w > 0 ∧
    (3 ^ L * y + wordCarry w) % (2 ^ L) = 0

/-- Shell intersection I_K = {y ∈ [3^(K-1), 3^K) : y ∈ A_K ∧ y ∈ B_{⌊log_2 y⌋+1}}. -/
def InIK (K y : Nat) : Prop :=
  3 ^ (K - 1) ≤ y ∧ y < 3 ^ K ∧ InAK K y ∧
  ∀ L : Nat, 2 ^ (L - 1) ≤ y → y < 2 ^ L → InBL L y

theorem orbit_in_AK {a n K N : Nat} (hKn : K ≤ n) (hnN : n ≤ N)
    (hlive : Rword (prefixWord a 0 N) > 0) (hy : orbit a n < 3 ^ K) :
    InAK K (orbit a n) := by
  refine ⟨hy, prefixWord a (n - K) K, prefixWord_length a (n - K) K, ?_, ?_⟩
  · -- Extract suffix legality from prefixWord a 0 N
    have hsplit1 : prefixWord a 0 N = prefixWord a 0 n ++ prefixWord a n (N - n) := by
      have h := prefixWord_append a 0 n (N - n)
      have heq : n + (N - n) = N := by omega
      rw [heq, Nat.zero_add] at h
      exact h
    rw [hsplit1] at hlive
    have hlive_n : Rword (prefixWord a 0 n) > 0 := Rword_prefix_pos hlive
    have hsplit2 : prefixWord a 0 n = prefixWord a 0 (n - K) ++ prefixWord a (n - K) K := by
      have h := prefixWord_append a 0 (n - K) K
      have heq : (n - K) + K = n := by omega
      rw [heq, Nat.zero_add] at h
      exact h
    rw [hsplit2] at hlive_n
    exact Rword_suffix_pos hlive_n
  · -- Past 3-adic unrolling congruence mod 3^K
    have hunroll := orbit_unroll (orbit a (n - K)) K
    rw [orbit_shift] at hunroll
    have hadd : n - K + K = n := by omega
    rw [hadd] at hunroll
    have hcarry : carrySum (digit (orbit a (n - K))) K = wordCarry (prefixWord a (n - K) K) := by
      rw [wordCarry_prefixWord]
      have hfn : digit (orbit a (n - K)) = fun i => digit a (n - K + i) := by
        funext i; exact digit_shift a (n - K) i
      rw [hfn]
    rw [hunroll, hcarry]
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]

theorem orbit_in_BL {a n L N : Nat} (hnL : n + L ≤ N)
    (hlive : Rword (prefixWord a 0 N) > 0) (hy : orbit a n < 2 ^ L) :
    InBL L (orbit a n) := by
  refine ⟨hy, prefixWord a n L, prefixWord_length a n L, ?_, ?_⟩
  · have hsplit1 : prefixWord a 0 N = prefixWord a 0 (n + L) ++ prefixWord a (n + L) (N - (n + L)) := by
      have h := prefixWord_append a 0 (n + L) (N - (n + L))
      have heq : (n + L) + (N - (n + L)) = N := by omega
      rw [heq, Nat.zero_add] at h
      exact h
    rw [hsplit1] at hlive
    have hlive_nL : Rword (prefixWord a 0 (n + L)) > 0 := Rword_prefix_pos hlive
    have hsplit2 : prefixWord a 0 (n + L) = prefixWord a 0 n ++ prefixWord a n L := by
      have h := prefixWord_append a 0 n L
      rw [Nat.zero_add] at h
      exact h
    rw [hsplit2] at hlive_nL
    exact Rword_suffix_pos hlive_nL
  · have hunroll := orbit_unroll (orbit a n) L
    have hcarry : carrySum (digit (orbit a n)) L = wordCarry (prefixWord a n L) := by
      rw [wordCarry_prefixWord]
      have hfn : digit (orbit a n) = fun i => digit a (n + i) := by
        funext i; exact digit_shift a n i
      rw [hfn]
    rw [hcarry] at hunroll
    rw [← hunroll]
    exact Nat.mul_mod_right (2 ^ L) (orbit (orbit a n) L)

/-- Theorem 3.1 (Exact Two-Sided (2^L, 3^K) Single-Orbit Collapse):
    Any immortal positive integer orbit lands in I_K whenever 3^(K-1) ≤ Y_n < 3^K and K ≤ n. -/
theorem two_sided_single_orbit_collapse {a n K : Nat}
    (himm : ∀ N, Rword (prefixWord a 0 N) > 0)
    (hKn : K ≤ n)
    (hlo : 3 ^ (K - 1) ≤ orbit a n)
    (hhi : orbit a n < 3 ^ K) :
    InIK K (orbit a n) := by
  refine ⟨hlo, hhi, orbit_in_AK hKn (Nat.le_refl n) (himm n) hhi, ?_⟩
  intro L _ hLhi
  exact orbit_in_BL (Nat.le_refl (n + L)) (himm (n + L)) hLhi

-- ============================================================================
-- Section 4: Exact Sub-Critical Dimension Gap (Pure Integer Arithmetic)
-- ============================================================================

theorem pow3_17_lt_pow2_27 : 3 ^ 17 < 2 ^ 27 := by decide

/-- Theorem 4.1 (Exact Power-Saving Sub-Critical Dimension Gap):
    For all K, L ≥ 1 with 2^(L-1) < 3^K,
      (3^L)^289 * 2^(19*K) < (2^(K+L))^289 * 2^160,
    certifying dim_3(A_K) + dim_2(B_L) < 1 with explicit power saving 19/289. -/
theorem subcritical_dimension_gap {K L : Nat} (hL : 1 ≤ L) (hbound : 2 ^ (L - 1) < 3 ^ K) :
    (3 ^ L) ^ 289 * 2 ^ (19 * K) < (2 ^ (K + L)) ^ 289 * 2 ^ 160 := by
  -- Step 1: 17*(L-1) < 27*K from 2^(17*(L-1)) < 3^(17*K) < 2^(27*K)
  have h1 : (2 ^ (L - 1)) ^ 17 < (3 ^ K) ^ 17 := by
    have hpow : ∀ n, n ≥ 1 → (2 ^ (L - 1)) ^ n < (3 ^ K) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simpa using hbound
        | succ m =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) hbound
    exact hpow 17 (by omega)
  have h2 : (3 ^ K) ^ 17 ≤ (2 ^ 27) ^ K := by
    rw [← Nat.pow_mul, Nat.mul_comm K 17, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt pow3_17_lt_pow2_27) K
  have h3 : 2 ^ (17 * (L - 1)) < 2 ^ (27 * K) := by
    have hL1 : 2 ^ (17 * (L - 1)) = (2 ^ (L - 1)) ^ 17 := by
      rw [Nat.mul_comm 17 (L - 1), Nat.pow_mul]
    have hK1 : 2 ^ (27 * K) = (2 ^ 27) ^ K := by
      rw [Nat.pow_mul]
    rw [hL1, hK1]
    exact Nat.lt_of_lt_of_le h1 h2
  have hexp1 : 17 * (L - 1) < 27 * K := by
    cases Nat.lt_or_ge (17 * (L - 1)) (27 * K) with
    | inl hlt => exact hlt
    | inr hge =>
      have hpowle : 2 ^ (27 * K) ≤ 2 ^ (17 * (L - 1)) := Nat.pow_le_pow_right (by omega) hge
      omega
  -- Step 2: (3^L)^289 = (3^17)^(17*L) < (2^27)^(17*L) = 2^(459*L)
  have h3L : (3 ^ L) ^ 289 < 2 ^ (459 * L) := by
    have hpos : 1 ≤ 17 * L := by omega
    have hstep : ∀ n, 1 ≤ n → (3 ^ 17) ^ n < (2 ^ 27) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ m =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) pow3_17_lt_pow2_27
    have hlt := hstep (17 * L) hpos
    rw [← Nat.pow_mul, ← Nat.pow_mul] at hlt
    have he1 : 17 * (17 * L) = L * 289 := by omega
    have he2 : 27 * (17 * L) = 459 * L := by omega
    rw [he1, he2] at hlt
    rw [← Nat.pow_mul]
    exact hlt
  -- Step 3: 459*L + 19*K ≤ 289*(K + L) + 160
  have hexp2 : 459 * L + 19 * K ≤ 289 * (K + L) + 160 := by omega
  -- Step 4: combine
  have hmul : (3 ^ L) ^ 289 * 2 ^ (19 * K) < 2 ^ (459 * L) * 2 ^ (19 * K) :=
    Nat.mul_lt_mul_of_pos_right h3L (Nat.pow_pos (by omega))
  rw [← Nat.pow_add] at hmul
  have hle2 : 2 ^ (459 * L + 19 * K) ≤ 2 ^ (289 * (K + L) + 160) :=
    Nat.pow_le_pow_right (by omega) hexp2
  have hrhs : 2 ^ (289 * (K + L) + 160) = (2 ^ (K + L)) ^ 289 * 2 ^ 160 := by
    rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm (K + L) 289]
  rw [hrhs] at hle2
  exact Nat.lt_of_lt_of_le hmul hle2

-- ============================================================================
-- Section 5: Finite-Scale Elimination Principle (I_K = ∅ → No Immortal a < 2^K)
-- ============================================================================

theorem orbit_hits_ternary_shell {a K : Nat} (ha1 : 1 ≤ a) (ha2 : a < 2 ^ K) (hK : 1 ≤ K) :
    ∃ n, K ≤ n ∧ 3 ^ (K - 1) ≤ orbit a n ∧ orbit a n < 3 ^ K := by
  -- Orbit starts at n = K with orbit a K < 3^K and grows to ≥ 3^K by n = K + 3^K.
  -- Take the largest n ≥ K with orbit a n < 3^K; then orbit a (n+1) ≥ 3^K,
  -- and since orbit a (n+1) < 3 * orbit a n, we get 3^(K-1) ≤ orbit a n!
  have hstart : orbit a K < 3 ^ K := orbit_at_K_lt_pow3 ha2
  -- Find first step m ≥ 0 with orbit a (K + m) ≥ 3^K by well-founded descent on (3^K - orbit a (K + m))
  suffices ∀ d n, K ≤ n → orbit a n < 3 ^ K → 3 ^ K - orbit a n ≤ d →
      ∃ m, K ≤ m ∧ 3 ^ (K - 1) ≤ orbit a m ∧ orbit a m < 3 ^ K by
    exact this (3 ^ K) K (Nat.le_refl K) hstart (Nat.sub_le _ _)
  intro d
  induction d with
  | zero =>
    intro n _ hlt hsub
    omega
  | succ d ih =>
    intro n hKn hlt hsub
    by_cases hnext : orbit a (n + 1) < 3 ^ K
    · have hinc : orbit a n + 1 ≤ orbit a (n + 1) := orbit_strict_inc (orbit_pos ha1 n)
      exact ih (n + 1) (by omega) hnext (by omega)
    · -- orbit a (n + 1) ≥ 3^K while orbit a (n + 1) < 3 * orbit a n
      have hge : 3 ^ K ≤ orbit a (n + 1) := Nat.le_of_not_lt hnext
      have h3 : orbit a (n + 1) < 3 * orbit a n := orbit_succ_lt_three_mul ha1 n
      have hpow : 3 ^ K = 3 * 3 ^ (K - 1) := by
        cases K with
        | zero => omega
        | succ k => simp [Nat.pow_succ, Nat.mul_comm]
      have hlo : 3 ^ (K - 1) ≤ orbit a n := by omega
      exact ⟨n, hKn, hlo, hlt⟩

/-- Theorem 5.1 (Finite-Scale Elimination Principle):
    If I_K = ∅ for some K ≥ 1, then NO positive integer 1 ≤ a < 2^K is immortal. -/
theorem finite_scale_elimination {K : Nat} (hK : 1 ≤ K) (hempty : ∀ y, ¬ InIK K y)
    {a : Nat} (ha1 : 1 ≤ a) (ha2 : a < 2 ^ K) :
    ¬ (∀ N, Rword (prefixWord a 0 N) > 0) := by
  intro himm
  rcases orbit_hits_ternary_shell ha1 ha2 hK with ⟨n, hKn, hlo, hhi⟩
  exact hempty (orbit a n) (two_sided_single_orbit_collapse himm hKn hlo hhi)

-- ============================================================================
-- Section 6: Exact Telescoping S-Unit Identities over ℤ (Wave-Agent 1 Core)
-- ============================================================================

def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

/-- Exact forward telescoping identity:
    ∑_{r=0}^{K-1} 3^r * 2^(K-1-r) * (3 * b (r+1) - 2 * b r) = 3^K * b K - 2^K * b 0. -/
theorem telescoping_s_unit_forward (b : Nat → Int) (K : Nat) :
    sumInt (fun r => (3 : Int) ^ r * (2 : Int) ^ (K - 1 - r) * (3 * b (r + 1) - 2 * b r)) K =
    (3 : Int) ^ K * b K - (2 : Int) ^ K * b 0 := by
  induction K with
  | zero =>
    simp [sumInt]
  | succ K ih =>
    simp only [sumInt]
    have hlast : (3 : Int) ^ K * (2 : Int) ^ (K + 1 - 1 - K) * (3 * b (K + 1) - 2 * b K) =
                 (3 : Int) ^ (K + 1) * b (K + 1) - 2 * ((3 : Int) ^ K * b K) := by
      have h0 : K + 1 - 1 - K = 0 := by omega
      rw [h0, Int.pow_zero, Int.mul_one, Int.mul_sub, Int.pow_succ]
      have h1 : (3 : Int) ^ K * (3 * b (K + 1)) = (3 : Int) ^ K * 3 * b (K + 1) := by
        rw [Int.mul_assoc]
      have h2 : (3 : Int) ^ K * (2 * b K) = 2 * ((3 : Int) ^ K * b K) := by
        rw [← Int.mul_assoc, Int.mul_comm ((3 : Int) ^ K) 2, Int.mul_assoc]
      rw [h1, h2]
    have hshift :
        sumInt (fun r => (3 : Int) ^ r * (2 : Int) ^ (K + 1 - 1 - r) * (3 * b (r + 1) - 2 * b r)) K =
        2 * sumInt (fun r => (3 : Int) ^ r * (2 : Int) ^ (K - 1 - r) * (3 * b (r + 1) - 2 * b r)) K := by
      suffices ∀ m, m ≤ K →
          sumInt (fun r => (3 : Int) ^ r * (2 : Int) ^ (K + 1 - 1 - r) * (3 * b (r + 1) - 2 * b r)) m =
          2 * sumInt (fun r => (3 : Int) ^ r * (2 : Int) ^ (K - 1 - r) * (3 * b (r + 1) - 2 * b r)) m by
        exact this K (Nat.le_refl K)
      intro m hm
      induction m with
      | zero => simp [sumInt]
      | succ m ihm =>
        simp only [sumInt]
        rw [ihm (by omega)]
        have hexp : K + 1 - 1 - m = (K - 1 - m) + 1 := by omega
        rw [hexp, Int.pow_succ, Int.mul_add]
        have hterm : (3 : Int) ^ m * ((2 : Int) ^ (K - 1 - m) * 2) * (3 * b (m + 1) - 2 * b m) =
                     2 * ((3 : Int) ^ m * (2 : Int) ^ (K - 1 - m) * (3 * b (m + 1) - 2 * b m)) := by
          have ha : (3 : Int) ^ m * ((2 : Int) ^ (K - 1 - m) * 2) =
                    2 * ((3 : Int) ^ m * (2 : Int) ^ (K - 1 - m)) := by
            rw [← Int.mul_assoc, Int.mul_comm ((3 : Int) ^ m * (2 : Int) ^ (K - 1 - m)) 2]
          rw [ha, Int.mul_assoc]
        rw [hterm]
    rw [hshift, ih, hlast, Int.mul_sub]
    have h2K : 2 * ((2 : Int) ^ K * b 0) = (2 : Int) ^ (K + 1) * b 0 := by
      rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ K) 2, Int.mul_assoc]
    rw [h2K]
    omega

/-- Exact backward telescoping identity:
    ∑_{r=0}^{K-1} 3^(K-1-r) * 2^r * (2 * b (r+1) - 3 * b r) = 2^K * b K - 3^K * b 0. -/
theorem telescoping_s_unit_backward (b : Nat → Int) (K : Nat) :
    sumInt (fun r => (3 : Int) ^ (K - 1 - r) * (2 : Int) ^ r * (2 * b (r + 1) - 3 * b r)) K =
    (2 : Int) ^ K * b K - (3 : Int) ^ K * b 0 := by
  induction K with
  | zero =>
    simp [sumInt]
  | succ K ih =>
    simp only [sumInt]
    have hlast : (3 : Int) ^ (K + 1 - 1 - K) * (2 : Int) ^ K * (2 * b (K + 1) - 3 * b K) =
                 (2 : Int) ^ (K + 1) * b (K + 1) - 3 * ((2 : Int) ^ K * b K) := by
      have h0 : K + 1 - 1 - K = 0 := by omega
      rw [h0, Int.pow_zero, Int.one_mul, Int.mul_sub, Int.pow_succ]
      have h1 : (2 : Int) ^ K * (2 * b (K + 1)) = (2 : Int) ^ K * 2 * b (K + 1) := by
        rw [Int.mul_assoc]
      have h2 : (2 : Int) ^ K * (3 * b K) = 3 * ((2 : Int) ^ K * b K) := by
        rw [← Int.mul_assoc, Int.mul_comm ((2 : Int) ^ K) 3, Int.mul_assoc]
      rw [h1, h2]
    have hshift :
        sumInt (fun r => (3 : Int) ^ (K + 1 - 1 - r) * (2 : Int) ^ r * (2 * b (r + 1) - 3 * b r)) K =
        3 * sumInt (fun r => (3 : Int) ^ (K - 1 - r) * (2 : Int) ^ r * (2 * b (r + 1) - 3 * b r)) K := by
      suffices ∀ m, m ≤ K →
          sumInt (fun r => (3 : Int) ^ (K + 1 - 1 - r) * (2 : Int) ^ r * (2 * b (r + 1) - 3 * b r)) m =
          3 * sumInt (fun r => (3 : Int) ^ (K - 1 - r) * (2 : Int) ^ r * (2 * b (r + 1) - 3 * b r)) m by
        exact this K (Nat.le_refl K)
      intro m hm
      induction m with
      | zero => simp [sumInt]
      | succ m ihm =>
        simp only [sumInt]
        rw [ihm (by omega)]
        have hexp : K + 1 - 1 - m = (K - 1 - m) + 1 := by omega
        rw [hexp, Int.pow_succ, Int.mul_add]
        have hterm : (3 : Int) ^ (K - 1 - m) * 3 * (2 : Int) ^ m * (2 * b (m + 1) - 3 * b m) =
                     3 * ((3 : Int) ^ (K - 1 - m) * (2 : Int) ^ m * (2 * b (m + 1) - 3 * b m)) := by
          have ha : (3 : Int) ^ (K - 1 - m) * 3 * (2 : Int) ^ m =
                    3 * ((3 : Int) ^ (K - 1 - m) * (2 : Int) ^ m) := by
            rw [Int.mul_comm ((3 : Int) ^ (K - 1 - m)) 3, Int.mul_assoc]
          rw [ha, Int.mul_assoc]
        rw [hterm]
    rw [hshift, ih, hlast, Int.mul_sub]
    have h3K : 3 * ((3 : Int) ^ K * b 0) = (3 : Int) ^ (K + 1) * b 0 := by
      rw [Int.pow_succ, Int.mul_comm ((3 : Int) ^ K) 3, Int.mul_assoc]
    rw [h3K]
    omega

end TwistedBinaryTernaryIntersection
