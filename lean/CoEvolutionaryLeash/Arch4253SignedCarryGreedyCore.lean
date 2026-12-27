/-
  Arch 4253-11: Pure Lean 4.37.0-rc1 Kernel Formalization
  Exact Algebraic Core of Signed-Carry Greedy Dynamics, Time-Shift Collisions,
  4-Orbit & 4/5-Shift Dual Renormalization, Universal Two-Word Divisibility,
  and Unimodular Bézout Zig-Zag / 2×2 Matrix Cocycle + U-Scaling Foils (Cycles 1–11):

    1. Exact Ceiling Map T(y) = (3y + y % 2)/2, Lift Pairing Theorem T^n(a + 2^n) = T^n(a) + 3^n,
       and Pointwise Signed-Carry Tent Identity (scaled by 2^{n+1}).
    2. Exact Cycle 4 Simultaneous Time-Shift Parity Collision Lemma (even & odd offsets)
       and Simultaneous Intersection Theorem on [i - max(2, n-2), i].
    3. Exact Cycle 5 4-Orbit Coupling, Mod-19/152 Gate, Dual Floor Orbit U_n = S_n + 1,
       and Uniform Gap-≥2 Expansion Theorem (exact integer form of Δ_{m+1}-1 ≥ 3/2 (Δ_m-1)).
    4. Exact Cycle 7 Universal Two-Word Periodic-Transition Divisibility Identity
       (3^{ah_1} | D_1 y_t + C_1, 2^{bh_2} | D_2 y_t + C_2, and A - B = D_2 C_1 - D_1 C_2).
    5. Exact Cycle 7–9 L_{1,2} Base-2/Base-3 Digit Machine (4/5-branch affine maps,
       v_3 = 2 lock, sharp mod-243 split) and 4/5-Shift Dual Renormalization
       (V_n floor, W_n ceiling, 211 V_n - 130 W_n ∈ {24, 36}).
    6. Exact Cycle 10–11 Unimodular Bézout Zig-Zag, 1D n_k = (Z + 5)/81 Parametrization,
       Coupled 2×2 Cocycle Identities & Linear Invariant U, Prime/GCD Locks,
       and Exact Positive Integer U-Scaling Foil Witnesses (U = -65, -211, -19171).

  Zero external dependencies (pure Lean 4 Init only), zero sorry, zero admit,
  zero native_decide, zero custom axiom, standard axioms only.
-/

namespace Arch4253SignedCarryGreedyCore

/-! ## Section 0: Core Maps, Power Helpers & Elementary Coprimality -/

/-- Exact Mahler ceiling map `T(y) = ⌈3y/2⌉ = (3y + (y mod 2)) / 2`. -/
def T (y : Nat) : Nat :=
  (3 * y + y % 2) / 2

/-- Exact dual floor map `T_floor(y) = ⌊3y/2⌋ = (3y) / 2`. -/
def T_floor (y : Nat) : Nat :=
  (3 * y) / 2

/-- `n`-th iterate `T^n(y)` of the ceiling map. -/
def T_iter : Nat → Nat → Nat
  | 0, y => y
  | n + 1, y => T (T_iter n y)

/-- `n`-th parity digit `d_n(a) = T^n(a) mod 2`. -/
def digit (n a : Nat) : Nat :=
  T_iter n a % 2

theorem two_mul_T (y : Nat) : 2 * T y = 3 * y + y % 2 := by
  unfold T
  omega

theorem T_iter_zero (y : Nat) : T_iter 0 y = y := rfl

theorem T_iter_succ (n y : Nat) : T_iter (n + 1) y = T (T_iter n y) := rfl

theorem T_iter_add (m n y : Nat) : T_iter (m + n) y = T_iter m (T_iter n y) := by
  induction m with
  | zero =>
    rw [Nat.zero_add, T_iter_zero]
  | succ m ih =>
    rw [Nat.succ_add, T_iter_succ, ih, T_iter_succ]

theorem T_iter_succ_right (n y : Nat) : T_iter (n + 1) y = T_iter n (T y) := by
  simpa [T_iter] using T_iter_add n 1 y

theorem digit_shift (m n a : Nat) : digit m (T_iter n a) = digit (m + n) a := by
  unfold digit
  rw [T_iter_add]

theorem digit_le_one (n a : Nat) : digit n a ≤ 1 := by
  unfold digit
  omega

theorem pow_three_mod_two (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem pow_two_le_pow_three (n : Nat) : 2 ^ n ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    omega

theorem pow_two_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem pow_three_pos (n : Nat) : 0 < 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem nat_pow_add (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, Nat.mul_assoc]

theorem nat_pow_mul (a m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, nat_pow_add, Nat.pow_succ, ih]

theorem int_pow_add (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem int_pow_mul (a : Int) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, int_pow_add, Int.pow_succ, ih]

theorem nat_dvd_of_dvd_mul_two_pow (k m x : Nat) (h : 3 ^ k ∣ 2 ^ m * x) : 3 ^ k ∣ x := by
  induction m generalizing x with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    have h1 : 3 ^ k ∣ 2 * (2 ^ m * x) := by
      rw [Nat.pow_succ] at h
      have hcomm : 2 ^ m * 2 * x = 2 * (2 ^ m * x) := by grind
      rw [← hcomm]
      exact h
    rcases h1 with ⟨q, hq⟩
    have h3odd : 3 ^ k % 2 = 1 := pow_three_mod_two k
    have hmod : (3 ^ k * q) % 2 = 0 := by rw [← hq]; omega
    rw [Nat.mul_mod, h3odd] at hmod
    have hqeven : q % 2 = 0 := by omega
    have hq2 : q = 2 * (q / 2) := by omega
    refine ⟨q / 2, ?_⟩
    have hmul : 2 * (2 ^ m * x) = 2 * (3 ^ k * (q / 2)) := by
      calc
        2 * (2 ^ m * x) = 3 ^ k * q := hq
        _ = 3 ^ k * (2 * (q / 2)) := by rw [← hq2]
        _ = 2 * (3 ^ k * (q / 2)) := by grind
    omega

theorem nat_dvd_of_dvd_mul_three_pow (k m x : Nat) (h : 2 ^ k ∣ 3 ^ m * x) : 2 ^ k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have h2 : 2 ∣ 3 ^ m * x := by
      rcases h with ⟨q, hq⟩
      refine ⟨2 ^ k * q, ?_⟩
      rw [Nat.pow_succ] at hq
      grind
    have h3odd : 3 ^ m % 2 = 1 := pow_three_mod_two m
    have hxeven : x % 2 = 0 := by
      rcases h2 with ⟨r, hr⟩
      have hmod : (3 ^ m * x) % 2 = 0 := by rw [hr]; omega
      rw [Nat.mul_mod, h3odd] at hmod
      omega
    have hx : x = 2 * (x / 2) := by omega
    have h' : 2 ^ k ∣ 3 ^ m * (x / 2) := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_succ] at hq
      have hmul : 3 ^ m * x = 2 * (3 ^ m * (x / 2)) := by
        calc
          3 ^ m * x = 3 ^ m * (2 * (x / 2)) := by rw [← hx]
          _ = 2 * (3 ^ m * (x / 2)) := by grind
      have hmul2 : 2 ^ k * 2 * q = 2 * (2 ^ k * q) := by grind
      omega
    have hd := ih (x / 2) h'
    rcases hd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [Nat.pow_succ]
    grind

/-! ## Pillar 1: Exact Ceiling Map, Lift Pairing Theorem & Pointwise Signed-Carry Tent Identity -/

/-- One-step lift linearity: shifting by `2k` shifts `T` by `3k`. -/
theorem T_add_two_mul (a k : Nat) : T (a + 2 * k) = T a + 3 * k := by
  unfold T
  omega

/-- Clean direct proof of `T^n(a + k * 2^n) = T^n(a) + k * 3^n`. -/
theorem T_lift_mul_pow2 (n a k : Nat) :
    T_iter n (a + k * 2 ^ n) = T_iter n a + k * 3 ^ n := by
  induction n generalizing a k with
  | zero => simp [T_iter]
  | succ n ih =>
    rw [T_iter_succ, T_iter_succ]
    have harg : a + k * 2 ^ (n + 1) = a + (2 * k) * 2 ^ n := by
      rw [Nat.pow_succ]
      grind
    rw [harg, ih a (2 * k)]
    have h2 : T_iter n a + 2 * k * 3 ^ n = T_iter n a + 2 * (k * 3 ^ n) := by grind
    rw [h2, T_add_two_mul, Nat.pow_succ]
    grind

/-- **Lift Pairing Theorem (`T_lift_pow2`):** `T^n(a + 2^n) = T^n(a) + 3^n`. -/
theorem T_lift_pow2 (n a : Nat) : T_iter n (a + 2 ^ n) = T_iter n a + 3 ^ n := by
  simpa using T_lift_mul_pow2 n a 1

/-- Any multiple of `2^n` preserves the first `n` parity digits (`j < n`). -/
theorem digit_lift_mul_pow2_lt {j n : Nat} (hjn : j < n) (a k : Nat) :
    digit j (a + k * 2 ^ n) = digit j a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + (m + 1) := ⟨n - j - 1, by omega⟩
  have hpow : k * 2 ^ (j + (m + 1)) = (k * 2 ^ (m + 1)) * 2 ^ j := by
    rw [nat_pow_add]
    grind
  unfold digit
  rw [hpow, T_lift_mul_pow2]
  have heven : (k * 2 ^ (m + 1) * 3 ^ j) % 2 = 0 := by
    have h2 : k * 2 ^ (m + 1) * 3 ^ j = 2 * (k * 2 ^ m * 3 ^ j) := by
      rw [Nat.pow_succ]
      grind
    rw [h2]
    omega
  omega

/-- Adding `2^n` preserves all parity digits `j < n`. -/
theorem digit_lift_pow2_lt {j n : Nat} (hjn : j < n) (a : Nat) :
    digit j (a + 2 ^ n) = digit j a := by
  simpa using digit_lift_mul_pow2_lt hjn a 1

/-- Adding an odd multiple of `2^n` flips the `n`-th parity digit. -/
theorem digit_lift_odd_mul_pow2_eq (n a k : Nat) (hk : k % 2 = 1) :
    digit n (a + k * 2 ^ n) = 1 - digit n a := by
  unfold digit
  rw [T_lift_mul_pow2]
  have hodd : (k * 3 ^ n) % 2 = 1 := by
    rw [Nat.mul_mod, hk, pow_three_mod_two]
  omega

/-- Adding `2^n` flips the `n`-th parity digit: `d_n(a + 2^n) = 1 - d_n(a)`. -/
theorem digit_lift_pow2_eq (n a : Nat) : digit n (a + 2 ^ n) = 1 - digit n a := by
  simpa using digit_lift_odd_mul_pow2_eq n a 1 (by decide)

theorem digit_lift_pow2_sum (n a : Nat) : digit n (a + 2 ^ n) + digit n a = 1 := by
  have h := digit_lift_pow2_eq n a
  have hle := digit_le_one n a
  omega

/-- Scaled surviving interval children at scale `2^{n+1}` for `s = 2^n * t_n ∈ [0, 2^n]`:
    `s_0 = min(2^{n+1}, 3s)` and `s_1 = max(0, 3s - 2^{n+1})`. -/
def child0 (n s : Nat) : Nat :=
  min (2 ^ (n + 1)) (3 * s)

def child1 (n s : Nat) : Nat :=
  3 * s - 2 ^ (n + 1)

/-- Scaled surviving interval length `S_len n a = 2^n * t_n(a)`. -/
def S_len : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, a => if digit n a = 0 then child0 n (S_len n a) else child1 n (S_len n a)

theorem S_len_le_pow2 (n a : Nat) : S_len n a ≤ 2 ^ n := by
  induction n with
  | zero => simp [S_len]
  | succ n ih =>
    simp only [S_len]
    split
    · unfold child0
      exact Nat.min_le_left _ _
    · unfold child1
      rw [Nat.pow_succ]
      omega

/-- **Pointwise Signed-Carry Tent Sum:** `s_0 + s_1 = 3s`. -/
theorem tent_sum (n s : Nat) : child0 n s + child1 n s = 3 * s := by
  unfold child0 child1
  omega

/-- **Pointwise Signed-Carry Tent Difference:** for `0 ≤ s ≤ 2^n`,
    `s_0 - s_1 = min(3s, 2^{n+2} - 3s)`. -/
theorem tent_diff (n s : Nat) (hs : s ≤ 2 ^ n) :
    child0 n s - child1 n s = min (3 * s) (2 ^ (n + 2) - 3 * s) := by
  unfold child0 child1
  have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by
    rw [Nat.pow_succ]
    grind
  have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by
    rw [Nat.pow_succ]
    grind
  omega

/-- Exact integer form of the child bounds (`child1 = max(0, 3s - 2^{n+1})`). -/
theorem child1_int_eq_max (n s : Nat) :
    (child1 n s : Int) = max 0 (3 * (s : Int) - ((2 ^ (n + 1) : Nat) : Int)) := by
  unfold child1
  omega

/-- Exact integer pointwise tent recurrence:
    `2 s_0 = 3s + min(3s, 2^{n+2} - 3s)` and `2 s_1 = 3s - min(3s, 2^{n+2} - 3s)`. -/
theorem tent_pointwise_children_int (n s : Nat) (hs : s ≤ 2 ^ n) :
    2 * (child0 n s : Int) = 3 * (s : Int) + ((min (3 * s) (2 ^ (n + 2) - 3 * s) : Nat) : Int) ∧
    2 * (child1 n s : Int) = 3 * (s : Int) - ((min (3 * s) (2 ^ (n + 2) - 3 * s) : Nat) : Int) := by
  have hsum := tent_sum n s
  have hdiff := tent_diff n s hs
  have hge : child1 n s ≤ child0 n s := by
    unfold child0 child1
    have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; grind
    omega
  have hsumI : (child0 n s : Int) + (child1 n s : Int) = 3 * (s : Int) := by omega
  have hdiffI : (child0 n s : Int) - (child1 n s : Int) =
      ((min (3 * s) (2 ^ (n + 2) - 3 * s) : Nat) : Int) := by
    rw [← hdiff]
    omega
  constructor <;> omega

/-- Lift invariance of `S_len`: adding `2^n` leaves `S_len n` unchanged. -/
theorem S_len_lift_pow2_eq (n a : Nat) : S_len n (a + 2 ^ n) = S_len n a := by
  have hgen : ∀ k ≤ n, S_len k (a + 2 ^ n) = S_len k a := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < n := by omega
      simp only [S_len, digit_lift_pow2_lt hk' a, ih (by omega)]
  exact hgen n (Nat.le_refl n)

/-- **Exact Lift-Paired Tent Sum & Pointwise Signed-Carry Recurrence on `S_len`:**
    For every `n, a`:
    1. `S_len (n+1) a + S_len (n+1) (a + 2^n) = 3 * S_len n a`
       (scaled form of `t_{n+1}(a) + t_{n+1}(a + 2^n) = (3/2) t_n(a)`),
    2. `2 * S_len (n+1) a = 3 * S_len n a + (-1)^{d_n(a)} * min(3 * S_len n a, 2^{n+2} - 3 * S_len n a)`
       (exact integer form of `t_{n+1}(a) = (3/4) t_n(a) + ((-1)^{d_n}/2) min((3/2) t_n, 2 - (3/2) t_n)`). -/
theorem S_len_paired_signed_carry_tent (n a : Nat) :
    S_len (n + 1) a + S_len (n + 1) (a + 2 ^ n) = 3 * S_len n a ∧
    2 * (S_len (n + 1) a : Int) =
      3 * (S_len n a : Int) +
      (if digit n a = 0 then (1 : Int) else -1) *
        ((min (3 * S_len n a) (2 ^ (n + 2) - 3 * S_len n a) : Nat) : Int) := by
  have hle : S_len n a ≤ 2 ^ n := S_len_le_pow2 n a
  have htwin : S_len n (a + 2 ^ n) = S_len n a := S_len_lift_pow2_eq n a
  have hflip : digit n (a + 2 ^ n) = 1 - digit n a := digit_lift_pow2_eq n a
  have hd : digit n a = 0 ∨ digit n a = 1 := by
    have := digit_le_one n a
    omega
  have htent := tent_pointwise_children_int n (S_len n a) hle
  have hsum := tent_sum n (S_len n a)
  rcases hd with h0 | h1
  · have h1' : digit n (a + 2 ^ n) ≠ 0 := by omega
    simp only [S_len, h0, ↓reduceIte, h1', htwin]
    refine ⟨hsum, ?_⟩
    have hadd := htent.1
    omega
  · have h0' : digit n (a + 2 ^ n) = 0 := by omega
    have hne : digit n a ≠ 0 := by omega
    simp only [S_len, hne, ↓reduceIte, h0', htwin]
    refine ⟨by omega, ?_⟩
    have hsub := htent.2
    omega

/-- Once `S_len m a = 0`, it remains `0` for all `n ≥ m`. -/
theorem S_len_zero_monotone {m n a : Nat} (hmn : m ≤ n) (hz : S_len m a = 0) :
    S_len n a = 0 := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this
    exact hz
  | succ n ih =>
    by_cases hle : m ≤ n
    · have hn0 : S_len n a = 0 := ih hle
      simp only [S_len, hn0, child0, child1]
      split <;> simp
    · have : m = n + 1 := by omega
      subst this
      exact hz

/-- **Forbidden `11` Kill Lemma:** two consecutive `1` digits force `S_len (k + 2) a = 0`. -/
theorem S_len_zero_of_11 {k a : Nat} (h1 : digit k a = 1) (h2 : digit (k + 1) a = 1) :
    S_len (k + 2) a = 0 := by
  have hle : S_len k a ≤ 2 ^ k := S_len_le_pow2 k a
  have hne1 : digit k a ≠ 0 := by omega
  have hne2 : digit (k + 1) a ≠ 0 := by omega
  have hstep1 : S_len (k + 1) a = 3 * S_len k a - 2 ^ (k + 1) := by
    simp [S_len, hne1, child1]
  have hstep2 : S_len (k + 2) a = 3 * S_len (k + 1) a - 2 ^ (k + 2) := by
    simp [S_len, hne2, child1]
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; grind
  have hp2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, hp1]; grind
  omega

/-! ## Pillar 2: Exact Cycle 4 Simultaneous Time-Shift Parity Collision Lemma -/

/-- Exact 2-adic decomposition of any positive natural number: `c = (2q + 1) * 2^j`. -/
theorem nat_two_adic_decomp (c : Nat) (hc : 0 < c) :
    ∃ j q : Nat, c = (2 * q + 1) * 2 ^ j := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    by_cases hodd : c % 2 = 1
    · exact ⟨0, c / 2, by omega⟩
    · have hhalf_pos : 0 < c / 2 := by omega
      have hhalf_lt : c / 2 < c := by omega
      rcases ih (c / 2) hhalf_lt hhalf_pos with ⟨j, q, hq⟩
      refine ⟨j + 1, q, ?_⟩
      have hc2 : c = 2 * (c / 2) := by omega
      rw [hc2, hq, Nat.pow_succ]
      grind

/-- **Cycle 4 Even-Offset Collision Lemma:**
    If `c = (2q + 1) * 2^j` with `1 ≤ j ≤ n - 1` (so `v_2(c) = j ∈ [1, n - 1]`),
    and a state `y` has `digit (j - 1) y = 1` and `digit j y = 0` (`10`),
    then `y + c` preserves all digits `< j` and flips digit `j`, producing forbidden `11`
    at `(j - 1, j)` and killing `S_len n (y + c) = 0`. -/
theorem cycle4_even_offset_11_collision
    {n j q y : Nat}
    (hj1 : 1 ≤ j) (hjn : j < n)
    (hd0 : digit (j - 1) y = 1) (hd1 : digit j y = 0) :
    (∀ r < j, digit r (y + (2 * q + 1) * 2 ^ j) = digit r y) ∧
    digit (j - 1) (y + (2 * q + 1) * 2 ^ j) = 1 ∧
    digit j (y + (2 * q + 1) * 2 ^ j) = 1 ∧
    S_len n (y + (2 * q + 1) * 2 ^ j) = 0 := by
  have hpres : ∀ r < j, digit r (y + (2 * q + 1) * 2 ^ j) = digit r y :=
    fun r hr => digit_lift_mul_pow2_lt hr y (2 * q + 1)
  have hprev : digit (j - 1) (y + (2 * q + 1) * 2 ^ j) = 1 := by
    rw [hpres (j - 1) (by omega), hd0]
  have hflip : digit j (y + (2 * q + 1) * 2 ^ j) = 1 := by
    have hf := digit_lift_odd_mul_pow2_eq j y (2 * q + 1) (by omega)
    omega
  have hkill : S_len n (y + (2 * q + 1) * 2 ^ j) = 0 := by
    have hj_eq : (j - 1) + 1 = j := by omega
    have hkill2 : S_len ((j - 1) + 2) (y + (2 * q + 1) * 2 ^ j) = 0 :=
      S_len_zero_of_11 hprev (by rwa [hj_eq])
    exact S_len_zero_monotone (by omega) hkill2
  exact ⟨hpres, hprev, hflip, hkill⟩

/-- Exact odd-offset shift on an even state: `T(y + c) - T(y) = (3c + 1) / 2`. -/
theorem T_even_add_odd {y c : Nat} (hy : y % 2 = 0) (hc : c % 2 = 1) :
    T (y + c) = T y + (3 * c + 1) / 2 := by
  unfold T
  omega

/-- **Cycle 4 Odd-Offset Collision Lemma:**
    On two consecutive even states `y, y'` with opposite next bits (`digit 0 y = 0`,
    `digit 1 y = 0`, `digit 0 y' = 0`, `digit 1 y' = 1`), any odd offset `c` forces
    both shifted states to be odd with opposite second bits, so one shifted word begins `11`
    and dies (`S_len n = 0` for all `n ≥ 2`). -/
theorem cycle4_odd_offset_11_collision
    {n y y' c : Nat} (hn : 2 ≤ n) (hc : c % 2 = 1)
    (hy0 : digit 0 y = 0) (hy1 : digit 1 y = 0)
    (hy'0 : digit 0 y' = 0) (hy'1 : digit 1 y' = 1) :
    digit 0 (y + c) = 1 ∧ digit 0 (y' + c) = 1 ∧
    digit 1 (y + c) + digit 1 (y' + c) = 1 ∧
    ((digit 0 (y + c) = 1 ∧ digit 1 (y + c) = 1) ∨
     (digit 0 (y' + c) = 1 ∧ digit 1 (y' + c) = 1)) ∧
    (S_len n (y + c) = 0 ∨ S_len n (y' + c) = 0) := by
  unfold digit at hy0 hy1 hy'0 hy'1
  simp only [T_iter] at hy0 hy1 hy'0 hy'1
  have hTy : T (y + c) = T y + (3 * c + 1) / 2 := T_even_add_odd hy0 hc
  have hTy' : T (y' + c) = T y' + (3 * c + 1) / 2 := T_even_add_odd hy'0 hc
  have hd0 : digit 0 (y + c) = 1 := by unfold digit; simp [T_iter]; omega
  have hd0' : digit 0 (y' + c) = 1 := by unfold digit; simp [T_iter]; omega
  have hd1_eq : digit 1 (y + c) = ((3 * c + 1) / 2) % 2 := by
    unfold digit; simp [T_iter, hTy]; omega
  have hd1'_eq : digit 1 (y' + c) = 1 - ((3 * c + 1) / 2) % 2 := by
    unfold digit; simp [T_iter, hTy']; omega
  have hsum : digit 1 (y + c) + digit 1 (y' + c) = 1 := by omega
  have hor : (digit 0 (y + c) = 1 ∧ digit 1 (y + c) = 1) ∨
             (digit 0 (y' + c) = 1 ∧ digit 1 (y' + c) = 1) := by
    by_cases hbit : digit 1 (y + c) = 1
    · exact Or.inl ⟨hd0, hbit⟩
    · exact Or.inr ⟨hd0', by omega⟩
  have hkill : S_len n (y + c) = 0 ∨ S_len n (y' + c) = 0 := by
    rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl (S_len_zero_monotone hn (S_len_zero_of_11 ha hb))
    · exact Or.inr (S_len_zero_monotone hn (S_len_zero_of_11 ha hb))
  exact ⟨hd0, hd0', hsum, hor, hkill⟩

/-- **Cycle 4 Simultaneous Intersection Theorem (Window Version):**
    Suppose `n ≥ 3`, `i ≥ max 2 (n - 2)`, and the orbit of `a` exhibits `0010` at
    positions `(i - 2, i - 1, i, i + 1)`. Then every nonzero offset `0 < c < 2^n`
    is killed (`S_len n (T^m(a) + c) = 0`) at some start `m ∈ [i - max 2 (n - 2), i]`. -/
theorem cycle4_simultaneous_intersection
    {n i a c : Nat}
    (hn : 3 ≤ n) (hi : max 2 (n - 2) ≤ i)
    (hc_pos : 0 < c) (hc_lt : c < 2 ^ n)
    (hd_m2 : digit (i - 2) a = 0)
    (hd_m1 : digit (i - 1) a = 0)
    (hd_0 : digit i a = 1)
    (hd_p1 : digit (i + 1) a = 0) :
    ∃ m, i - max 2 (n - 2) ≤ m ∧ m ≤ i ∧ S_len n (T_iter m a + c) = 0 := by
  rcases nat_two_adic_decomp c hc_pos with ⟨j, q, rfl⟩
  have hj_lt : j < n := by
    by_cases hlt : j < n
    · exact hlt
    · exfalso
      have hle : n ≤ j := by omega
      have hpow_le : 2 ^ n ≤ 2 ^ j := by
        obtain ⟨d, rfl⟩ : ∃ d, j = n + d := ⟨j - n, by omega⟩
        rw [nat_pow_add]
        have hpos := pow_two_pos d
        have h1 : 2 ^ n * 1 ≤ 2 ^ n * 2 ^ d := Nat.mul_le_mul_left _ hpos
        simpa using h1
      have hmul_le : 2 ^ j ≤ (2 * q + 1) * 2 ^ j := by
        have := Nat.mul_le_mul_right (2 ^ j) (by omega : 1 ≤ 2 * q + 1)
        simpa using this
      omega
  by_cases hj0 : j = 0
  · subst hj0
    have hc_odd : ((2 * q + 1) * 2 ^ 0) % 2 = 1 := by
      rw [Nat.pow_zero, Nat.mul_one]
      omega
    have hy0 : digit 0 (T_iter (i - 2) a) = 0 := by rw [digit_shift]; simpa using hd_m2
    have hy1 : digit 1 (T_iter (i - 2) a) = 0 := by
      rw [digit_shift]; have : 1 + (i - 2) = i - 1 := by omega
      rw [this]; exact hd_m1
    have hy'0 : digit 0 (T_iter (i - 1) a) = 0 := by rw [digit_shift]; simpa using hd_m1
    have hy'1 : digit 1 (T_iter (i - 1) a) = 1 := by
      rw [digit_shift]; have : 1 + (i - 1) = i := by omega
      rw [this]; exact hd_0
    have hodd := cycle4_odd_offset_11_collision (by omega : 2 ≤ n) hc_odd hy0 hy1 hy'0 hy'1
    rcases hodd.2.2.2.2 with h1 | h2
    · exact ⟨i - 2, by omega, by omega, h1⟩
    · exact ⟨i - 1, by omega, by omega, h2⟩
  · have hj1 : 1 ≤ j := by omega
    let m := i + 1 - j
    have hm_lo : i - max 2 (n - 2) ≤ m := by omega
    have hm_hi : m ≤ i := by omega
    have hdm1 : digit (j - 1) (T_iter m a) = 1 := by
      rw [digit_shift]
      have : (j - 1) + m = i := by omega
      rw [this]; exact hd_0
    have hd_j : digit j (T_iter m a) = 0 := by
      rw [digit_shift]
      have : j + m = i + 1 := by omega
      rw [this]; exact hd_p1
    have hev := cycle4_even_offset_11_collision (q := q) hj1 hj_lt hdm1 hd_j
    exact ⟨m, hm_lo, hm_hi, hev.2.2.2⟩

/-! ## Pillar 3: Exact Cycle 5 4-Orbit Coupling, Mod-19/152 Gate, Dual Floor Orbit & Uniform Gap Expansion -/

/-- The coupled shift sums `A_n, B_n, S_n` and dual floor orbit `U_n = S_n + 1`. -/
def A_orb (n a : Nat) : Nat := T_iter n a + T_iter (n + 1) a
def B_orb (n a : Nat) : Nat := T_iter n a + T_iter (n + 2) a
def S_orb (n a : Nat) : Nat := T_iter n a + T_iter (n + 1) a + T_iter (n + 2) a
def U_orb (n a : Nat) : Nat := S_orb n a + 1

/-- Universal duality between ceiling `T` and floor `T_floor`:
    `T(S) + 1 = T_floor(S + 1) = (3(S + 1) - (1 - S % 2)) / 2`. -/
theorem T_add_one_eq_T_floor (S : Nat) :
    T S + 1 = T_floor (S + 1) ∧
    T S + 1 = (3 * (S + 1) - (1 - S % 2)) / 2 := by
  unfold T T_floor
  omega

/-- Unconditional 19-relation: `4 * S_n = 19 * y_n + 5 * d_n + 2 * d_{n+1}`. -/
theorem four_mul_S_orb_eq (n a : Nat) :
    4 * S_orb n a = 19 * T_iter n a + 5 * digit n a + 2 * digit (n + 1) a := by
  unfold S_orb digit
  have h1 : 2 * T_iter (n + 1) a = 3 * T_iter n a + T_iter n a % 2 := by
    rw [T_iter_succ]; exact two_mul_T _
  have h2 : 2 * T_iter (n + 2) a = 3 * T_iter (n + 1) a + T_iter (n + 1) a % 2 := by
    rw [T_iter_succ]; exact two_mul_T _
  omega

theorem T_odd3_mod8 (x : Nat) (h0 : x % 2 = 1) (h1 : T x % 2 = 1) (h2 : T (T x) % 2 = 1) :
    x % 8 = 7 := by
  unfold T at h1 h2
  omega

/-- **Cycle 5 Single-Step 4-Orbit Coupling, Mod-19 Gate & Dual Floor Orbit:**
    Whenever `d_n + d_{n+1} + d_{n+2} ≤ 1`:
    1. `S_{n+1} = T(S_n)`, `A_{n+1} = T(A_n)`, `B_{n+1} = T(B_n)`, `y_n + S_n = A_n + B_n`,
    2. `S_n % 2 = d_n + d_{n+1} + d_{n+2}`,
    3. `4 * S_n = 19 * y_n + 5 * d_n + 2 * d_{n+1}`,
    4. `S_n % 19 ∈ {0, 6, 10}`,
    5. `U_{n+1} = (3 * U_n - (1 - S_n % 2)) / 2 = T_floor(U_n)`. -/
theorem cycle5_four_orbit_step_and_mod19_gate
    {n a : Nat} (hsum : digit n a + digit (n + 1) a + digit (n + 2) a ≤ 1) :
    S_orb (n + 1) a = T (S_orb n a) ∧
    A_orb (n + 1) a = T (A_orb n a) ∧
    B_orb (n + 1) a = T (B_orb n a) ∧
    T_iter n a + S_orb n a = A_orb n a + B_orb n a ∧
    S_orb n a % 2 = digit n a + digit (n + 1) a + digit (n + 2) a ∧
    4 * S_orb n a = 19 * T_iter n a + 5 * digit n a + 2 * digit (n + 1) a ∧
    (S_orb n a % 19 = 0 ∨ S_orb n a % 19 = 6 ∨ S_orb n a % 19 = 10) ∧
    U_orb (n + 1) a = (3 * U_orb n a - (1 - S_orb n a % 2)) / 2 ∧
    U_orb (n + 1) a = T_floor (U_orb n a) := by
  have h4S := four_mul_S_orb_eq n a
  have hT1 : 2 * T_iter (n + 1) a = 3 * T_iter n a + digit n a := by
    unfold digit; rw [T_iter_succ]; exact two_mul_T _
  have hT2 : 2 * T_iter (n + 2) a = 3 * T_iter (n + 1) a + digit (n + 1) a := by
    unfold digit; rw [T_iter_succ]; exact two_mul_T _
  have hT3 : 2 * T_iter (n + 3) a = 3 * T_iter (n + 2) a + digit (n + 2) a := by
    unfold digit; rw [T_iter_succ]; exact two_mul_T _
  have h11 : n + 1 + 1 = n + 2 := by omega
  have h12 : n + 1 + 2 = n + 3 := by omega
  have hSstep : S_orb (n + 1) a = T (S_orb n a) := by
    unfold S_orb T
    rw [h11, h12]
    omega
  have hAstep : A_orb (n + 1) a = T (A_orb n a) := by
    unfold A_orb T
    rw [h11]
    omega
  have hBstep : B_orb (n + 1) a = T (B_orb n a) := by
    unfold B_orb T
    rw [h12]
    omega
  have hlin : T_iter n a + S_orb n a = A_orb n a + B_orb n a := by
    unfold S_orb A_orb B_orb
    omega
  have hSmod2 : S_orb n a % 2 = digit n a + digit (n + 1) a + digit (n + 2) a := by
    simp only [S_orb]
    omega
  have hmod19 : S_orb n a % 19 = 0 ∨ S_orb n a % 19 = 6 ∨ S_orb n a % 19 = 10 := by
    clear hT1 hT2 hT3 hSstep hAstep hBstep hlin hSmod2
    have hd0 : digit n a = 0 ∨ digit n a = 1 := by have := digit_le_one n a; omega
    have hd1 : digit (n + 1) a = 0 ∨ digit (n + 1) a = 1 := by have := digit_le_one (n + 1) a; omega
    rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> omega
  have hU := T_add_one_eq_T_floor (S_orb n a)
  have hU1 : U_orb (n + 1) a = (3 * U_orb n a - (1 - S_orb n a % 2)) / 2 := by
    unfold U_orb; rw [hSstep]; exact hU.2
  have hU2 : U_orb (n + 1) a = T_floor (U_orb n a) := by
    unfold U_orb; rw [hSstep]; exact hU.1
  exact ⟨hSstep, hAstep, hBstep, hlin, hSmod2, h4S, hmod19, hU1, hU2⟩

/-- **Cycle 5 Exact Mod-38 / Mod-152 Entry Gate:**
    At a `00` entry (`d_n = 0, d_{n+1} = 0`):
    - if `d_{n+2} = 0` (standalone `0`), then `S_n % 38 = 0`;
    - if `d_{n+2} = 1, d_{n+3} = 0, d_{n+4} = 0` (entry to `100` block), then `S_n % 152 = 95`. -/
theorem cycle5_mod152_entry_gate {n a : Nat}
    (h0 : digit n a = 0) (h1 : digit (n + 1) a = 0) :
    (digit (n + 2) a = 0 → S_orb n a % 38 = 0) ∧
    (digit (n + 2) a = 1 → digit (n + 3) a = 0 → digit (n + 4) a = 0 → S_orb n a % 152 = 95) := by
  have h4S := four_mul_S_orb_eq n a
  have h19 : S_orb n a % 19 = 0 := by omega
  constructor
  · intro h2
    have hstep := cycle5_four_orbit_step_and_mod19_gate (n := n) (a := a) (by omega)
    have hmod2 : S_orb n a % 2 = 0 := by
      have := hstep.2.2.2.2.1
      omega
    omega
  · intro h2 h3 h4
    have h11 : n + 1 + 1 = n + 2 := by omega
    have h12 : n + 1 + 2 = n + 3 := by omega
    have h21 : n + 2 + 1 = n + 3 := by omega
    have h22 : n + 2 + 2 = n + 4 := by omega
    have hsum0 : digit n a + digit (n + 1) a + digit (n + 2) a ≤ 1 := by omega
    have hsum1 : digit (n + 1) a + digit (n + 1 + 1) a + digit (n + 1 + 2) a ≤ 1 := by
      rw [h11, h12]; omega
    have hsum2 : digit (n + 2) a + digit (n + 2 + 1) a + digit (n + 2 + 2) a ≤ 1 := by
      rw [h21, h22]; omega
    have hs0 := cycle5_four_orbit_step_and_mod19_gate hsum0
    have hs1 := cycle5_four_orbit_step_and_mod19_gate hsum1
    have hs2 := cycle5_four_orbit_step_and_mod19_gate hsum2
    have hp0 : S_orb n a % 2 = 1 := by
      have h := hs0.2.2.2.2.1; clear hs0 hs1 hs2; omega
    have hp1 : T (S_orb n a) % 2 = 1 := by
      have h := hs1.2.2.2.2.1
      rw [← hs0.1]
      rw [h11, h12] at h
      clear hs0 hs1 hs2
      omega
    have hp2 : T (T (S_orb n a)) % 2 = 1 := by
      have h := hs2.2.2.2.2.1
      rw [← hs0.1, ← hs1.1, h11]
      rw [h21, h22] at h
      clear hs0 hs1 hs2
      omega
    have hmod8 : S_orb n a % 8 = 7 := T_odd3_mod8 (S_orb n a) hp0 hp1 hp2
    clear h4S hs0 hs1 hs2 hp0 hp1 hp2 hsum0 hsum1 hsum2
    omega

/-- **Cycle 5 Iterated 4-Orbit Lock from `y_0 = 4k`:**
    If `d_j + d_{j+1} + d_{j+2} ≤ 1` for all `j < n`, then
    `A_n = T^n(10k)`, `B_n = T^n(13k)`, `S_n = T^n(19k)`. -/
theorem cycle5_iterated_four_orbit_lock (k n : Nat)
    (h : ∀ j < n, digit j (4 * k) + digit (j + 1) (4 * k) + digit (j + 2) (4 * k) ≤ 1) :
    A_orb n (4 * k) = T_iter n (10 * k) ∧
    B_orb n (4 * k) = T_iter n (13 * k) ∧
    S_orb n (4 * k) = T_iter n (19 * k) := by
  induction n with
  | zero =>
    simp only [A_orb, B_orb, S_orb, T_iter, T]
    omega
  | succ n ih =>
    have hprev := ih (fun j hj => h j (by omega))
    have hstep := cycle5_four_orbit_step_and_mod19_gate (h n (by omega))
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep.2.1, hprev.1, T_iter_succ]
    · rw [hstep.2.2.1, hprev.2.1, T_iter_succ]
    · rw [hstep.1, hprev.2.2, T_iter_succ]

/-- **Uniform Gap-≥2 Expansion Theorem (1-step):**
    If `b ≥ a + 2`, then `T(b) - T(a) ≥ 2` (in fact `≥ 3`) and
    `2 * (T(b) - T(a) - 1) ≥ 3 * (b - a - 1)`. -/
theorem uniform_gap_ge2_step {a b : Nat} (h : a + 2 ≤ b) :
    T a + 2 ≤ T b ∧ 3 * (b - a - 1) ≤ 2 * (T b - T a - 1) := by
  unfold T
  omega

/-- **Uniform Gap-≥2 Expansion Theorem (m-step):**
    If `b ≥ a + 2`, then for all `m : Nat`, `T^m(b) ≥ T^m(a) + 2` and
    `3^m * (b - a - 1) ≤ 2^m * (T^m(b) - T^m(a) - 1)`. -/
theorem uniform_gap_ge2_iter (m : Nat) {a b : Nat} (h : a + 2 ≤ b) :
    T_iter m a + 2 ≤ T_iter m b ∧
    3 ^ m * (b - a - 1) ≤ 2 ^ m * (T_iter m b - T_iter m a - 1) := by
  induction m with
  | zero =>
    simp [T_iter]
    omega
  | succ m ih =>
    rcases ih with ⟨hgap, hexp⟩
    have hstep := uniform_gap_ge2_step hgap
    refine ⟨by rw [T_iter_succ, T_iter_succ]; exact hstep.1, ?_⟩
    rw [T_iter_succ, T_iter_succ, Nat.pow_succ, Nat.pow_succ]
    have h1 : 3 ^ m * (b - a - 1) * 3 ≤ 2 ^ m * (T_iter m b - T_iter m a - 1) * 3 :=
      Nat.mul_le_mul_right 3 hexp
    have h2 : 2 ^ m * (3 * (T_iter m b - T_iter m a - 1)) ≤
              2 ^ m * (2 * (T (T_iter m b) - T (T_iter m a) - 1)) :=
      Nat.mul_le_mul_left (2 ^ m) hstep.2
    grind

/-! ## Pillar 4: Exact Cycle 7 Universal Two-Word Periodic-Transition Divisibility Identity -/

/-- Binary digit `0` or `1` from `Bool`. -/
def bitVal (b : Bool) : Nat :=
  if b then 1 else 0

/-- Exact word constant `C_w = ∑_{j=0}^{h-1} w_j 2^j 3^{h-1-j}`. -/
def C_word : List Bool → Nat
  | [] => 0
  | b :: ws => bitVal b * 3 ^ ws.length + 2 * C_word ws

/-- Exact denominator `D_h = 3^h - 2^h`. -/
def D_len (h : Nat) : Nat :=
  3 ^ h - 2 ^ h

theorem D_len_add_pow2 (h : Nat) : D_len h + 2 ^ h = 3 ^ h := by
  unfold D_len
  have := pow_two_le_pow_three h
  omega

/-- Predicate asserting that the `T`-orbit starting at `y` emits the binary word `w`. -/
def FollowsWord (y : Nat) : List Bool → Prop
  | [] => True
  | b :: ws => y % 2 = bitVal b ∧ FollowsWord (T y) ws

/-- Predicate asserting that the `T`-orbit starting at `y` emits `w^a` (`a` repetitions of `w`). -/
def FollowsRepeat (y : Nat) (w : List Bool) : Nat → Prop
  | 0 => True
  | a + 1 => FollowsWord y w ∧ FollowsRepeat (T_iter w.length y) w a

/-- Exact affine transition formula for any word `w`:
    `2^{|w|} * T^{|w|}(y) = 3^{|w|} * y + C_w`. -/
theorem followsWord_affine (w : List Bool) (y : Nat) (hf : FollowsWord y w) :
    2 ^ w.length * T_iter w.length y = 3 ^ w.length * y + C_word w := by
  induction w generalizing y with
  | nil =>
    simp [T_iter, C_word]
  | cons b ws ih =>
    rcases hf with ⟨hb, hws⟩
    have hT : 2 * T y = 3 * y + bitVal b := by
      have := two_mul_T y
      omega
    have hrec := ih (T y) hws
    simp only [List.length_cons, C_word]
    rw [T_iter_succ_right, Nat.pow_succ, Nat.pow_succ]
    have h1 : 2 ^ ws.length * 2 * T_iter ws.length (T y) =
              2 * (2 ^ ws.length * T_iter ws.length (T y)) := by grind
    rw [h1, hrec]
    grind

/-- Exact 1-period `D_h`-shifted homogeneity:
    `2^h * (D_h * T^h(y) + C_w) = 3^h * (D_h * y + C_w)`. -/
theorem followsWord_D_step (w : List Bool) (y : Nat) (hf : FollowsWord y w) :
    2 ^ w.length * (D_len w.length * T_iter w.length y + C_word w) =
    3 ^ w.length * (D_len w.length * y + C_word w) := by
  have haff := followsWord_affine w y hf
  have hD := D_len_add_pow2 w.length
  calc
    2 ^ w.length * (D_len w.length * T_iter w.length y + C_word w)
      = D_len w.length * (2 ^ w.length * T_iter w.length y) + 2 ^ w.length * C_word w := by grind
    _ = D_len w.length * (3 ^ w.length * y + C_word w) + 2 ^ w.length * C_word w := by rw [haff]
    _ = 3 ^ w.length * D_len w.length * y + (D_len w.length + 2 ^ w.length) * C_word w := by grind
    _ = 3 ^ w.length * D_len w.length * y + 3 ^ w.length * C_word w := by rw [hD]
    _ = 3 ^ w.length * (D_len w.length * y + C_word w) := by grind

/-- **Exact `a`-Fold Periodic-Word Homogeneity:**
    If `y_s` follows `w^a`, then
    `2^{a h} * (D_h * T^{a h}(y_s) + C_w) = 3^{a h} * (D_h * y_s + C_w)`. -/
theorem followsRepeat_D_identity (w : List Bool) (a y_s : Nat) (hf : FollowsRepeat y_s w a) :
    2 ^ (a * w.length) * (D_len w.length * T_iter (a * w.length) y_s + C_word w) =
    3 ^ (a * w.length) * (D_len w.length * y_s + C_word w) := by
  induction a generalizing y_s with
  | zero =>
    simp [T_iter]
  | succ a ih =>
    rcases hf with ⟨h1, hrest⟩
    have hstep := followsWord_D_step w y_s h1
    have hrec := ih (T_iter w.length y_s) hrest
    have hiter : T_iter ((a + 1) * w.length) y_s =
                 T_iter (a * w.length) (T_iter w.length y_s) := by
      have : (a + 1) * w.length = a * w.length + w.length := by grind
      rw [this, T_iter_add]
    rw [hiter]
    have hp2 : 2 ^ ((a + 1) * w.length) = 2 ^ w.length * 2 ^ (a * w.length) := by
      have : (a + 1) * w.length = w.length + a * w.length := by grind
      rw [this, nat_pow_add]
    have hp3 : 3 ^ ((a + 1) * w.length) = 3 ^ w.length * 3 ^ (a * w.length) := by
      have : (a + 1) * w.length = w.length + a * w.length := by grind
      rw [this, nat_pow_add]
    rw [hp2, hp3]
    calc
      2 ^ w.length * 2 ^ (a * w.length) *
          (D_len w.length * T_iter (a * w.length) (T_iter w.length y_s) + C_word w)
        = 2 ^ w.length * (2 ^ (a * w.length) *
            (D_len w.length * T_iter (a * w.length) (T_iter w.length y_s) + C_word w)) := by grind
      _ = 2 ^ w.length * (3 ^ (a * w.length) *
            (D_len w.length * T_iter w.length y_s + C_word w)) := by rw [hrec]
      _ = 3 ^ (a * w.length) * (2 ^ w.length *
            (D_len w.length * T_iter w.length y_s + C_word w)) := by grind
      _ = 3 ^ (a * w.length) * (3 ^ w.length * (D_len w.length * y_s + C_word w)) := by rw [hstep]
      _ = 3 ^ w.length * 3 ^ (a * w.length) * (D_len w.length * y_s + C_word w) := by grind

/-- **Exact Cycle 7 Universal Two-Word Periodic-Transition Divisibility & Elimination Theorem:**
    If `y_s` follows `w1^a` ending at `y_t = T^{a h_1}(y_s)` and `y_t` follows `w2^b`:
    1. `3^{a h_1} ∣ (D_{h_1} * y_t + C_{w_1})`,
    2. `2^{b h_2} ∣ (D_{h_2} * y_t + C_{w_2})`,
    3. Setting `A = D_{h_2} (D_{h_1} y_t + C_{w_1})` and `B = D_{h_1} (D_{h_2} y_t + C_{w_2})`,
       we have `3^{a h_1} ∣ A`, `2^{b h_2} ∣ B`, and exact elimination
       `A - B = D_{h_2} * C_{w_1} - D_{h_1} * C_{w_2}`. -/
theorem cycle7_universal_two_word_transition
    (w1 w2 : List Bool) (a b y_s : Nat)
    (hf1 : FollowsRepeat y_s w1 a)
    (hf2 : FollowsRepeat (T_iter (a * w1.length) y_s) w2 b) :
    let y_t := T_iter (a * w1.length) y_s
    let h1 := w1.length
    let h2 := w2.length
    3 ^ (a * h1) ∣ (D_len h1 * y_t + C_word w1) ∧
    2 ^ (b * h2) ∣ (D_len h2 * y_t + C_word w2) ∧
    3 ^ (a * h1) ∣ (D_len h2 * (D_len h1 * y_t + C_word w1)) ∧
    2 ^ (b * h2) ∣ (D_len h1 * (D_len h2 * y_t + C_word w2)) ∧
    ((D_len h2 : Int) * ((D_len h1 : Int) * (y_t : Int) + (C_word w1 : Int)) -
     (D_len h1 : Int) * ((D_len h2 : Int) * (y_t : Int) + (C_word w2 : Int)) =
     (D_len h2 : Int) * (C_word w1 : Int) - (D_len h1 : Int) * (C_word w2 : Int)) := by
  intro y_t h1 h2
  have hid1 := followsRepeat_D_identity w1 a y_s hf1
  have hid2 := followsRepeat_D_identity w2 b y_t hf2
  have hdvd3 : 3 ^ (a * h1) ∣ (D_len h1 * y_t + C_word w1) := by
    apply nat_dvd_of_dvd_mul_two_pow (a * h1) (a * h1)
    exact ⟨D_len h1 * y_s + C_word w1, hid1⟩
  have hdvd2 : 2 ^ (b * h2) ∣ (D_len h2 * y_t + C_word w2) := by
    apply nat_dvd_of_dvd_mul_three_pow (b * h2) (b * h2)
    exact ⟨D_len h2 * T_iter (b * h2) y_t + C_word w2, hid2.symm⟩
  have hdvd3A : 3 ^ (a * h1) ∣ (D_len h2 * (D_len h1 * y_t + C_word w1)) := by
    rcases hdvd3 with ⟨q, hq⟩
    exact ⟨D_len h2 * q, by rw [hq]; grind⟩
  have hdvd2B : 2 ^ (b * h2) ∣ (D_len h1 * (D_len h2 * y_t + C_word w2)) := by
    rcases hdvd2 with ⟨q, hq⟩
    exact ⟨D_len h1 * q, by rw [hq]; grind⟩
  have helim :
      (D_len h2 : Int) * ((D_len h1 : Int) * (y_t : Int) + (C_word w1 : Int)) -
      (D_len h1 : Int) * ((D_len h2 : Int) * (y_t : Int) + (C_word w2 : Int)) =
      (D_len h2 : Int) * (C_word w1 : Int) - (D_len h1 : Int) * (C_word w2 : Int) := by
    grind
  exact ⟨hdvd3, hdvd2, hdvd3A, hdvd2B, helim⟩

/-! ## Pillar 5: Exact Cycle 7–9 `L_{1,2}` Digit Machine & 4/5-Shift Dual Renormalization -/

/-- Exact `L_{1,2}` block words `0100` and `00100`. -/
def w0100 : List Bool := [false, true, false, false]
def w00100 : List Bool := [false, false, true, false, false]

theorem C_word_L12_blocks :
    C_word w0100 = 18 ∧ D_len w0100.length = 65 ∧
    C_word w00100 = 36 ∧ D_len w00100.length = 211 := by
  decide

/-- **Cycle 7–9 `L_{1,2}` Base-2 / Base-3 Digit Machine (Branch 4: `0100`):**
    If `Z ≡ 15 (mod 16)`, then `16 ∣ (81 Z + 1)`, `(81 Z + 1)/16 = 81 (Z/16) + 76`,
    and the lifted state `Y = 18 Z` follows `0100` to `T^4(18 Z) = 18 * ((81 Z + 1)/16)`
    with exact `v_3 = 2` lock (`9 ∣ T^4(18 Z)` and `¬ 27 ∣ T^4(18 Z)`). -/
theorem L12_digit_machine_branch4 {Z : Nat} (hZ : Z % 16 = 15) :
    16 ∣ (81 * Z + 1) ∧
    (81 * Z + 1) / 16 = 81 * (Z / 16) + 76 ∧
    ((81 * Z + 1) / 16) % 81 = 76 ∧
    FollowsWord (18 * Z) w0100 ∧
    T_iter 4 (18 * Z) = 18 * ((81 * Z + 1) / 16) ∧
    9 ∣ T_iter 4 (18 * Z) ∧
    T_iter 4 (18 * Z) % 27 ≠ 0 := by
  let q := Z / 16
  have hZq : Z = 16 * q + 15 := by omega
  have hdvd : 16 ∣ (81 * Z + 1) := ⟨81 * q + 76, by omega⟩
  have hdiv : (81 * Z + 1) / 16 = 81 * q + 76 := by omega
  have hmod81 : ((81 * Z + 1) / 16) % 81 = 76 := by omega
  have hy0 : 18 * Z = 288 * q + 270 := by omega
  have hy1 : T (18 * Z) = 432 * q + 405 := by rw [hy0]; unfold T; omega
  have hy2 : T (T (18 * Z)) = 648 * q + 608 := by rw [hy1]; unfold T; omega
  have hy3 : T (T (T (18 * Z))) = 972 * q + 912 := by rw [hy2]; unfold T; omega
  have hy4 : T (T (T (T (18 * Z)))) = 1458 * q + 1368 := by rw [hy3]; unfold T; omega
  have hfol : FollowsWord (18 * Z) w0100 := by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · rw [hy0]; change (288 * q + 270) % 2 = 0; omega
    · rw [hy1]; change (432 * q + 405) % 2 = 1; omega
    · rw [hy2]; change (648 * q + 608) % 2 = 0; omega
    · rw [hy3]; change (972 * q + 912) % 2 = 0; omega
  have hT4 : T_iter 4 (18 * Z) = 18 * ((81 * Z + 1) / 16) := by
    change T (T (T (T (18 * Z)))) = 18 * ((81 * Z + 1) / 16)
    rw [hy4, hdiv]
    omega
  have hv3_9 : 9 ∣ T_iter 4 (18 * Z) := ⟨2 * ((81 * Z + 1) / 16), by omega⟩
  have hv3_27 : T_iter 4 (18 * Z) % 27 ≠ 0 := by rw [hT4, hdiv]; omega
  exact ⟨hdvd, hdiv, hmod81, hfol, hT4, hv3_9, hv3_27⟩

/-- **Cycle 7–9 `L_{1,2}` Base-2 / Base-3 Digit Machine (Branch 5: `00100`):**
    If `Z ≡ 10 (mod 32)`, then `32 ∣ (243 Z + 2)`, `(243 Z + 2)/32 = 243 (Z/32) + 76`,
    and the lifted state `Y = 18 Z` follows `00100` to `T^5(18 Z) = 18 * ((243 Z + 2)/32)`
    with exact `v_3 = 2` lock (`9 ∣ T^5(18 Z)` and `¬ 27 ∣ T^5(18 Z)`). -/
theorem L12_digit_machine_branch5 {Z : Nat} (hZ : Z % 32 = 10) :
    32 ∣ (243 * Z + 2) ∧
    (243 * Z + 2) / 32 = 243 * (Z / 32) + 76 ∧
    ((243 * Z + 2) / 32) % 243 = 76 ∧
    ((243 * Z + 2) / 32) % 81 = 76 ∧
    FollowsWord (18 * Z) w00100 ∧
    T_iter 5 (18 * Z) = 18 * ((243 * Z + 2) / 32) ∧
    9 ∣ T_iter 5 (18 * Z) ∧
    T_iter 5 (18 * Z) % 27 ≠ 0 := by
  let q := Z / 32
  have hZq : Z = 32 * q + 10 := by omega
  have hdvd : 32 ∣ (243 * Z + 2) := ⟨243 * q + 76, by omega⟩
  have hdiv : (243 * Z + 2) / 32 = 243 * q + 76 := by omega
  have hmod243 : ((243 * Z + 2) / 32) % 243 = 76 := by omega
  have hmod81 : ((243 * Z + 2) / 32) % 81 = 76 := by omega
  have hy0 : 18 * Z = 576 * q + 180 := by omega
  have hy1 : T (18 * Z) = 864 * q + 270 := by rw [hy0]; unfold T; omega
  have hy2 : T (T (18 * Z)) = 1296 * q + 405 := by rw [hy1]; unfold T; omega
  have hy3 : T (T (T (18 * Z))) = 1944 * q + 608 := by rw [hy2]; unfold T; omega
  have hy4 : T (T (T (T (18 * Z)))) = 2916 * q + 912 := by rw [hy3]; unfold T; omega
  have hy5 : T (T (T (T (T (18 * Z))))) = 4374 * q + 1368 := by rw [hy4]; unfold T; omega
  have hfol : FollowsWord (18 * Z) w00100 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · rw [hy0]; change (576 * q + 180) % 2 = 0; omega
    · rw [hy1]; change (864 * q + 270) % 2 = 0; omega
    · rw [hy2]; change (1296 * q + 405) % 2 = 1; omega
    · rw [hy3]; change (1944 * q + 608) % 2 = 0; omega
    · rw [hy4]; change (2916 * q + 912) % 2 = 0; omega
  have hT5 : T_iter 5 (18 * Z) = 18 * ((243 * Z + 2) / 32) := by
    change T (T (T (T (T (18 * Z))))) = 18 * ((243 * Z + 2) / 32)
    rw [hy5, hdiv]
    omega
  have hv3_9 : 9 ∣ T_iter 5 (18 * Z) := ⟨2 * ((243 * Z + 2) / 32), by omega⟩
  have hv3_27 : T_iter 5 (18 * Z) % 27 ≠ 0 := by rw [hT5, hdiv]; omega
  exact ⟨hdvd, hdiv, hmod243, hmod81, hfol, hT5, hv3_9, hv3_27⟩

/-- Sharp 3-adic trit split (Cycle 10 Thm 10.3(1)):
    When `Z ≡ 76 (mod 81)`, branch 4 lands in `157 mod 243` whereas branch 5 lands in `76 mod 243`. -/
theorem L12_sharp_mod243_split {Z : Nat} (hZ81 : Z % 81 = 76) :
    (Z % 16 = 15 → ((81 * Z + 1) / 16) % 243 = 157) ∧
    (Z % 32 = 10 → ((243 * Z + 2) / 32) % 243 = 76) := by
  constructor <;> intro h <;> omega

/-- Exact 4-shift floor orbit `V_n` and 5-shift ceiling orbit `W_n`. -/
def V_orb (n a : Nat) : Nat :=
  T_iter n a + T_iter (n + 1) a + T_iter (n + 2) a + T_iter (n + 3) a + 1

def W_orb (n a : Nat) : Nat :=
  T_iter n a + T_iter (n + 1) a + T_iter (n + 2) a + T_iter (n + 3) a + T_iter (n + 4) a + 1

theorem W_orb_eq_V_orb_add (n a : Nat) :
    W_orb n a = V_orb n a + T_iter (n + 4) a := by
  unfold W_orb V_orb
  omega

/-- Exact 4-shift and 5-shift linear expansions (unconditional). -/
theorem eight_mul_V_and_sixteen_mul_W (n a : Nat) :
    8 * V_orb n a =
      65 * T_iter n a + 19 * digit n a + 10 * digit (n + 1) a + 4 * digit (n + 2) a + 8 ∧
    16 * W_orb n a =
      211 * T_iter n a + 65 * digit n a + 38 * digit (n + 1) a +
      20 * digit (n + 2) a + 8 * digit (n + 3) a + 16 := by
  unfold V_orb W_orb digit
  have h1 : 2 * T_iter (n + 1) a = 3 * T_iter n a + T_iter n a % 2 := by
    rw [T_iter_succ]; exact two_mul_T _
  have h2 : 2 * T_iter (n + 2) a = 3 * T_iter (n + 1) a + T_iter (n + 1) a % 2 := by
    rw [T_iter_succ]; exact two_mul_T _
  have h3 : 2 * T_iter (n + 3) a = 3 * T_iter (n + 2) a + T_iter (n + 2) a % 2 := by
    rw [T_iter_succ]; exact two_mul_T _
  have h4 : 2 * T_iter (n + 4) a = 3 * T_iter (n + 3) a + T_iter (n + 3) a % 2 := by
    rw [T_iter_succ]; exact two_mul_T _
  omega

/-- **Exact Cycle 7 4/5-Shift Dual Renormalization Step:**
    - If `∑_{j=0}^3 d_{n+j} ≤ 1`, then `V_{n+1} = T_floor(V_n)`.
    - If `1 ≤ ∑_{j=0}^4 d_{n+j} ≤ 2`, then `W_{n+1} = T(W_n)`. -/
theorem cycle7_dual_renormalization_step (n a : Nat) :
    (digit n a + digit (n + 1) a + digit (n + 2) a + digit (n + 3) a ≤ 1 →
      V_orb (n + 1) a = T_floor (V_orb n a)) ∧
    (1 ≤ digit n a + digit (n + 1) a + digit (n + 2) a + digit (n + 3) a + digit (n + 4) a →
     digit n a + digit (n + 1) a + digit (n + 2) a + digit (n + 3) a + digit (n + 4) a ≤ 2 →
      W_orb (n + 1) a = T (W_orb n a)) := by
  have h1 : 2 * T_iter (n + 1) a = 3 * T_iter n a + digit n a := by
    unfold digit; rw [T_iter_succ]; exact two_mul_T _
  have h2 : 2 * T_iter (n + 2) a = 3 * T_iter (n + 1) a + digit (n + 1) a := by
    unfold digit; rw [T_iter_succ]; exact two_mul_T _
  have h3 : 2 * T_iter (n + 3) a = 3 * T_iter (n + 2) a + digit (n + 2) a := by
    unfold digit; rw [T_iter_succ]; exact two_mul_T _
  have h4 : 2 * T_iter (n + 4) a = 3 * T_iter (n + 3) a + digit (n + 3) a := by
    unfold digit; rw [T_iter_succ]; exact two_mul_T _
  have h5 : 2 * T_iter (n + 5) a = 3 * T_iter (n + 4) a + digit (n + 4) a := by
    unfold digit; rw [T_iter_succ]; exact two_mul_T _
  have h11 : n + 1 + 1 = n + 2 := by omega
  have h12 : n + 1 + 2 = n + 3 := by omega
  have h13 : n + 1 + 3 = n + 4 := by omega
  have h14 : n + 1 + 4 = n + 5 := by omega
  constructor
  · intro hsum4
    unfold V_orb T_floor
    rw [h11, h12, h13]
    omega
  · intro hlo hhi
    unfold W_orb T
    rw [h11, h12, h13, h14]
    omega

/-- **Exact Universal Boundary Elimination `211 V_n - 130 W_n`:**
    Unconditionally,
    `211 V_n - 130 W_n = 81 - 27 d_n - 45 d_{n+1} - 57 d_{n+2} - 65 d_{n+3}`,
    yielding `211 V_n - 130 W_n = 24` at `00100` boundaries and `= 36` at `0100` boundaries. -/
theorem cycle7_boundary_211V_sub_130W (n a : Nat) :
    211 * (V_orb n a : Int) - 130 * (W_orb n a : Int) =
      81 - 27 * (digit n a : Int) - 45 * (digit (n + 1) a : Int)
         - 57 * (digit (n + 2) a : Int) - 65 * (digit (n + 3) a : Int) := by
  have ⟨hV, hW⟩ := eight_mul_V_and_sixteen_mul_W n a
  have hVI : 8 * (V_orb n a : Int) =
      65 * (T_iter n a : Int) + 19 * (digit n a : Int) +
      10 * (digit (n + 1) a : Int) + 4 * (digit (n + 2) a : Int) + 8 := by omega
  have hWI : 16 * (W_orb n a : Int) =
      211 * (T_iter n a : Int) + 65 * (digit n a : Int) + 38 * (digit (n + 1) a : Int) +
      20 * (digit (n + 2) a : Int) + 8 * (digit (n + 3) a : Int) + 16 := by omega
  clear hV hW
  omega

theorem cycle7_boundary_211V_sub_130W_blocks (n a : Nat) :
    (digit n a = 0 → digit (n + 1) a = 0 → digit (n + 2) a = 1 → digit (n + 3) a = 0 →
      211 * (V_orb n a : Int) - 130 * (W_orb n a : Int) = 24) ∧
    (digit n a = 0 → digit (n + 1) a = 1 → digit (n + 2) a = 0 → digit (n + 3) a = 0 →
      211 * (V_orb n a : Int) - 130 * (W_orb n a : Int) = 36) := by
  have h := cycle7_boundary_211V_sub_130W n a
  constructor <;> (intro h0 h1 h2 h3; rw [h, h0, h1, h2, h3]; decide)

/-! ## Pillar 6: Exact Cycle 10–11 Unimodular Bézout Zig-Zag, 1D `n_k` Parametrization, Coupled 2×2 Cocycle & `U`-Scaling Foils -/

/-- **Cycle 10–11 Unimodular Bézout Identity & 1D `n_k = (Z + 5)/81` Parametrization:**
    Whenever `Z % 81 = 76`:
    - `81 ∣ (65 Z + 1)`, `81 ∣ (211 Z + 2)`, `81 ∣ (Z + 5)`,
    - Setting `a = (65 Z + 1)/81`, `b = (211 Z + 2)/81`, `n = (Z + 5)/81`:
      `211 a - 65 b = 1`, `a = 65 n - 4`, `b = 211 n - 13`. -/
theorem cycle10_11_bezout_and_nk_param {Z : Nat} (hZ : Z % 81 = 76) :
    81 ∣ (65 * Z + 1) ∧
    81 ∣ (211 * Z + 2) ∧
    81 ∣ (Z + 5) ∧
    let a := (65 * Z + 1) / 81
    let b := (211 * Z + 2) / 81
    let n := (Z + 5) / 81
    211 * (a : Int) - 65 * (b : Int) = 1 ∧
    a + 4 = 65 * n ∧
    b + 13 = 211 * n ∧
    1 ≤ n := by
  refine ⟨⟨65 * (Z / 81) + 61, by omega⟩,
          ⟨211 * (Z / 81) + 198, by omega⟩,
          ⟨Z / 81 + 1, by omega⟩, ?_⟩
  dsimp only
  omega

/-- **Cycle 11 Exact 1D `n_k` Recurrence & Pure Branch Scaling (`81/16` on `a`, `243/32` on `b`):** -/
theorem cycle11_nk_branch4_step {Z : Nat} (hZ81 : Z % 81 = 76) (hZ16 : Z % 16 = 15) :
    let n := (Z + 5) / 81
    let Z' := (81 * Z + 1) / 16
    let n' := (Z' + 5) / 81
    let a := (65 * Z + 1) / 81
    let a' := (65 * Z' + 1) / 81
    n % 16 = 4 ∧
    16 ∣ (81 * n - 4) ∧
    n' = (81 * n - 4) / 16 ∧
    16 * a' = 81 * a := by
  dsimp only
  refine ⟨by omega, ⟨81 * ((Z + 5) / 81 / 16) + 20, by omega⟩, by omega, by omega⟩

theorem cycle11_nk_branch5_step {Z : Nat} (hZ81 : Z % 81 = 76) (hZ32 : Z % 32 = 10) :
    let n := (Z + 5) / 81
    let Z' := (243 * Z + 2) / 32
    let n' := (Z' + 5) / 81
    let b := (211 * Z + 2) / 81
    let b' := (211 * Z' + 2) / 81
    n % 32 = 31 ∧
    32 ∣ (243 * n - 13) ∧
    n' = (243 * n - 13) / 32 ∧
    32 * b' = 243 * b := by
  dsimp only
  refine ⟨by omega, ⟨243 * ((Z + 5) / 81 / 32) + 235, by omega⟩, by omega, by omega⟩

/-- Exact integer geometric quotients `c(r) = (81^r - 16^r)/65` and `d(s) = (243^s - 32^s)/211`. -/
def c_geom : Nat → Int
  | 0 => 0
  | r + 1 => 81 * c_geom r + (16 : Int) ^ r

def d_geom : Nat → Int
  | 0 => 0
  | s + 1 => 243 * d_geom s + (32 : Int) ^ s

theorem sixtyfive_mul_c_geom (r : Nat) :
    65 * c_geom r = (3 : Int) ^ (4 * r) - (2 : Int) ^ (4 * r) := by
  induction r with
  | zero => simp [c_geom]
  | succ r ih =>
    have h3 : (3 : Int) ^ (4 * (r + 1)) = 81 * (3 : Int) ^ (4 * r) := by
      have : 4 * (r + 1) = 4 * r + 4 := by grind
      rw [this, int_pow_add]
      have : (3 : Int) ^ 4 = 81 := by decide
      rw [this]; grind
    have h2 : (2 : Int) ^ (4 * (r + 1)) = 16 * (2 : Int) ^ (4 * r) := by
      have : 4 * (r + 1) = 4 * r + 4 := by grind
      rw [this, int_pow_add]
      have : (2 : Int) ^ 4 = 16 := by decide
      rw [this]; grind
    have h16 : (16 : Int) ^ r = (2 : Int) ^ (4 * r) := by
      rw [int_pow_mul]
      have : (2 : Int) ^ 4 = 16 := by decide
      rw [this]
    simp only [c_geom]
    rw [h3, h2, h16]
    grind

theorem twoeleven_mul_d_geom (s : Nat) :
    211 * d_geom s = (3 : Int) ^ (5 * s) - (2 : Int) ^ (5 * s) := by
  induction s with
  | zero => simp [d_geom]
  | succ s ih =>
    have h3 : (3 : Int) ^ (5 * (s + 1)) = 243 * (3 : Int) ^ (5 * s) := by
      have : 5 * (s + 1) = 5 * s + 5 := by grind
      rw [this, int_pow_add]
      have : (3 : Int) ^ 5 = 243 := by decide
      rw [this]; grind
    have h2 : (2 : Int) ^ (5 * (s + 1)) = 32 * (2 : Int) ^ (5 * s) := by
      have : 5 * (s + 1) = 5 * s + 5 := by grind
      rw [this, int_pow_add]
      have : (2 : Int) ^ 5 = 32 := by decide
      rw [this]; grind
    have h32 : (32 : Int) ^ s = (2 : Int) ^ (5 * s) := by
      rw [int_pow_mul]
      have : (2 : Int) ^ 5 = 32 := by decide
      rw [this]
    simp only [d_geom]
    rw [h3, h2, h32]
    grind

theorem c_geom_d_geom_small :
    c_geom 1 = 1 ∧ c_geom 2 = 97 ∧ d_geom 1 = 1 ∧ d_geom 2 = 275 := by
  decide

/-- **Cycle 10–11 Forward Coupled 2×2 Cocycle & Pure Odd-Core Recurrences:**
    From three adjacent switch equations with arbitrary invariant `U : Int`, derive:
    1. `2^{4 r_j} u_j - 3^{4 r_{j-1}} u_{j-1} = 65 * d(s_{j-1}) * v_{j-1}`,
    2. `2^{5 s_j} v_j - 3^{5 s_{j-1}} v_{j-1} = 211 * c(r_j) * u_j`,
    3. `2^{4 r_j + 5 s_j} v_j - 3^{4 r_j + 5 s_{j-1}} v_{j-1} = c(r_j) * U`,
    4. `3^{4 r_{j-1} + 5 s_{j-1}} u_{j-1} - 2^{4 r_j + 5 s_{j-1}} u_j = d(s_{j-1}) * U`. -/
theorem cycle11_zigzag_to_coupled_cocycle
    (U u_prev v_prev u_j v_j : Int) (r_prev s_prev r_j s_j : Nat)
    (hsw1 : 211 * (3 : Int) ^ (4 * r_prev) * u_prev - 65 * (2 : Int) ^ (5 * s_prev) * v_prev = U)
    (hsw2 : 211 * (2 : Int) ^ (4 * r_j) * u_j - 65 * (3 : Int) ^ (5 * s_prev) * v_prev = U)
    (hsw3 : 211 * (3 : Int) ^ (4 * r_j) * u_j - 65 * (2 : Int) ^ (5 * s_j) * v_j = U) :
    (2 : Int) ^ (4 * r_j) * u_j - (3 : Int) ^ (4 * r_prev) * u_prev =
      65 * d_geom s_prev * v_prev ∧
    (2 : Int) ^ (5 * s_j) * v_j - (3 : Int) ^ (5 * s_prev) * v_prev =
      211 * c_geom r_j * u_j ∧
    (2 : Int) ^ (4 * r_j + 5 * s_j) * v_j - (3 : Int) ^ (4 * r_j + 5 * s_prev) * v_prev =
      c_geom r_j * U ∧
    (3 : Int) ^ (4 * r_prev + 5 * s_prev) * u_prev - (2 : Int) ^ (4 * r_j + 5 * s_prev) * u_j =
      d_geom s_prev * U := by
  have hc := sixtyfive_mul_c_geom r_j
  have hd := twoeleven_mul_d_geom s_prev
  have hp2v : (2 : Int) ^ (4 * r_j + 5 * s_j) = (2 : Int) ^ (4 * r_j) * (2 : Int) ^ (5 * s_j) :=
    int_pow_add 2 (4 * r_j) (5 * s_j)
  have hp3v : (3 : Int) ^ (4 * r_j + 5 * s_prev) = (3 : Int) ^ (4 * r_j) * (3 : Int) ^ (5 * s_prev) :=
    int_pow_add 3 (4 * r_j) (5 * s_prev)
  have hp3u : (3 : Int) ^ (4 * r_prev + 5 * s_prev) = (3 : Int) ^ (4 * r_prev) * (3 : Int) ^ (5 * s_prev) :=
    int_pow_add 3 (4 * r_prev) (5 * s_prev)
  have hp2u : (2 : Int) ^ (4 * r_j + 5 * s_prev) = (2 : Int) ^ (4 * r_j) * (2 : Int) ^ (5 * s_prev) :=
    int_pow_add 2 (4 * r_j) (5 * s_prev)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h211 : 211 * ((2 : Int) ^ (4 * r_j) * u_j - (3 : Int) ^ (4 * r_prev) * u_prev) =
                211 * (65 * d_geom s_prev * v_prev) := by grind
    omega
  · have h65 : 65 * ((2 : Int) ^ (5 * s_j) * v_j - (3 : Int) ^ (5 * s_prev) * v_prev) =
               65 * (211 * c_geom r_j * u_j) := by grind
    omega
  · rw [hp2v, hp3v]
    have h65 : 65 * ((2 : Int) ^ (4 * r_j) * (2 : Int) ^ (5 * s_j) * v_j -
                     (3 : Int) ^ (4 * r_j) * (3 : Int) ^ (5 * s_prev) * v_prev) =
               65 * (c_geom r_j * U) := by grind
    omega
  · rw [hp3u, hp2u]
    have h211 : 211 * ((3 : Int) ^ (4 * r_prev) * (3 : Int) ^ (5 * s_prev) * u_prev -
                       (2 : Int) ^ (4 * r_j) * (2 : Int) ^ (5 * s_prev) * u_j) =
                211 * (d_geom s_prev * U) := by grind
    omega

/-- **Cycle 11 Converse: Coupled 2×2 Cocycle Preserves the Linear Invariant `U` Identically:** -/
theorem cycle11_cocycle_preserves_invariant_U
    (U u_prev v_prev u_j v_j : Int) (r_prev s_prev r_j s_j : Nat)
    (hinv : 211 * (3 : Int) ^ (4 * r_prev) * u_prev - 65 * (2 : Int) ^ (5 * s_prev) * v_prev = U)
    (hcoc1 : (2 : Int) ^ (4 * r_j) * u_j - (3 : Int) ^ (4 * r_prev) * u_prev =
             65 * d_geom s_prev * v_prev)
    (hcoc2 : (2 : Int) ^ (5 * s_j) * v_j - (3 : Int) ^ (5 * s_prev) * v_prev =
             211 * c_geom r_j * u_j) :
    211 * (2 : Int) ^ (4 * r_j) * u_j - 65 * (3 : Int) ^ (5 * s_prev) * v_prev = U ∧
    211 * (3 : Int) ^ (4 * r_j) * u_j - 65 * (2 : Int) ^ (5 * s_j) * v_j = U := by
  have hc := sixtyfive_mul_c_geom r_j
  have hd := twoeleven_mul_d_geom s_prev
  constructor <;> grind

theorem two_pow_four_mul_mod_five (r : Nat) : (2 : Int) ^ (4 * r) % 5 = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have : 4 * (r + 1) = 4 * r + 4 := by grind
    rw [this, int_pow_add]
    have h4 : (2 : Int) ^ 4 = 16 := by decide
    rw [h4, Int.mul_emod, ih]
    decide

/-- **Cycle 11 Rigid Prime & Common-Divisor Locks (`U = 1`):**
    1. `u_j ≡ 1 (mod 5)`,
    2. `211 ∣ (65 * 2^{5 s_j} * v_j + 1)`,
    3. Any common divisor `g` of `v_j` and `v_{j-1}` divides `c(r_j)`. -/
theorem cycle11_rigid_prime_and_gcd_locks
    (u_j v_prev v_j : Int) (r_j s_prev s_j : Nat)
    (hsw2 : 211 * (2 : Int) ^ (4 * r_j) * u_j - 65 * (3 : Int) ^ (5 * s_prev) * v_prev = 1)
    (hsw3 : 211 * (3 : Int) ^ (4 * r_j) * u_j - 65 * (2 : Int) ^ (5 * s_j) * v_j = 1) :
    u_j % 5 = 1 ∧
    (211 : Int) ∣ (65 * (2 : Int) ^ (5 * s_j) * v_j + 1) ∧
    (∀ g : Int, g ∣ v_j → g ∣ v_prev → g ∣ c_geom r_j) := by
  have h16mod5 : (2 : Int) ^ (4 * r_j) % 5 = 1 := two_pow_four_mul_mod_five r_j
  have hu5 : u_j % 5 = 1 := by
    have hq : (2 : Int) ^ (4 * r_j) = 5 * ((2 : Int) ^ (4 * r_j) / 5) + 1 := by omega
    have h5dvd : u_j - 1 =
        5 * (13 * (3 : Int) ^ (5 * s_prev) * v_prev -
             (42 * (2 : Int) ^ (4 * r_j) + ((2 : Int) ^ (4 * r_j) / 5)) * u_j) := by
      grind
    omega
  have hv211 : (211 : Int) ∣ (65 * (2 : Int) ^ (5 * s_j) * v_j + 1) := by
    refine ⟨(3 : Int) ^ (4 * r_j) * u_j, ?_⟩
    grind
  have hgcd : ∀ g : Int, g ∣ v_j → g ∣ v_prev → g ∣ c_geom r_j := by
    intro g ⟨kv, hkv⟩ ⟨kp, hkp⟩
    have hc := sixtyfive_mul_c_geom r_j
    have hp2v : (2 : Int) ^ (4 * r_j + 5 * s_j) = (2 : Int) ^ (4 * r_j) * (2 : Int) ^ (5 * s_j) :=
      int_pow_add 2 (4 * r_j) (5 * s_j)
    have hp3v : (3 : Int) ^ (4 * r_j + 5 * s_prev) = (3 : Int) ^ (4 * r_j) * (3 : Int) ^ (5 * s_prev) :=
      int_pow_add 3 (4 * r_j) (5 * s_prev)
    have hrec : (2 : Int) ^ (4 * r_j + 5 * s_j) * v_j -
                (3 : Int) ^ (4 * r_j + 5 * s_prev) * v_prev = c_geom r_j := by
      rw [hp2v, hp3v]
      have h65 : 65 * ((2 : Int) ^ (4 * r_j) * (2 : Int) ^ (5 * s_j) * v_j -
                       (3 : Int) ^ (4 * r_j) * (3 : Int) ^ (5 * s_prev) * v_prev) =
                 65 * c_geom r_j := by grind
      omega
    refine ⟨(2 : Int) ^ (4 * r_j + 5 * s_j) * kv - (3 : Int) ^ (4 * r_j + 5 * s_prev) * kp, ?_⟩
    rw [← hrec, hkv, hkp]
    grind
  exact ⟨hu5, hv211, hgcd⟩

/-- Generalized `U`-scaled Bézout relation for any `Z, U, a, b : Int`. -/
theorem general_U_bezout_identity (U Z a b : Int)
    (ha : 81 * a = 65 * Z + U) (hb : 81 * b = 211 * Z + 2 * U) :
    211 * a - 65 * b = U := by
  omega

/-- **Cycle 11 Exact Kernel-Verified `U`-Scaling Positive Integer Foil Witnesses:**
    1. `U = -65`: `Z = 1 > 0` is an exact branch-4 fixed point with `(a, b) = (0, 1)`, `211a - 65b = -65`.
    2. `U = -211`: `Z = 2 > 0` is an exact branch-5 fixed point with `(a, b) = (-1, 0)`, `211a - 65b = -211`.
    3. `U = -19171 = -(3^9 - 2^9)`: `Z_0 = 275 ↔ Z_1 = 194` is an exact positive period-2 `(4, 5)` orbit
       with `(a_0, b_0) = (-16, 243)`, `(a_1, b_1) = (-81, 32)`, satisfying the exact coupled 2×2 cocycle
       at `(u, v) = (-1, 1), (r, s) = (1, 1)` with invariant `U = -19171`, and `gcd(65 * 211 * 19171, 6) = 1`. -/
theorem cycle11_U_scaling_positive_foil_witnesses :
    -- Foil 1: U = -65, Z = 1 fixed point on branch 4
    ((0 : Int) < 1 ∧ 81 * (1 : Int) + (-65) = 16 * 1 ∧
     81 * (0 : Int) = 65 * 1 + (-65) ∧ 81 * (1 : Int) = 211 * 1 + 2 * (-65) ∧
     211 * (0 : Int) - 65 * (1 : Int) = -65) ∧
    -- Foil 2: U = -211, Z = 2 fixed point on branch 5
    ((0 : Int) < 2 ∧ 243 * (2 : Int) + 2 * (-211) = 32 * 2 ∧
     81 * (-1 : Int) = 65 * 2 + (-211) ∧ 81 * (0 : Int) = 211 * 2 + 2 * (-211) ∧
     211 * (-1 : Int) - 65 * (0 : Int) = -211) ∧
    -- Foil 3: U = -19171 = -(3^9 - 2^9), Z_0 = 275 <-> Z_1 = 194 exact positive period-2 orbit
    (-(3 ^ 9 - 2 ^ 9 : Int) = -19171 ∧
     (0 : Int) < 275 ∧ (0 : Int) < 194 ∧
     81 * (275 : Int) + (-19171) = 16 * 194 ∧
     243 * (194 : Int) + 2 * (-19171) = 32 * 275 ∧
     81 * (-16 : Int) = 65 * 275 + (-19171) ∧ 81 * (243 : Int) = 211 * 275 + 2 * (-19171) ∧
     81 * (-81 : Int) = 65 * 194 + (-19171) ∧ 81 * (32 : Int) = 211 * 194 + 2 * (-19171) ∧
     211 * ((2 : Int) ^ (4 * 1)) * (-1) - 65 * ((3 : Int) ^ (5 * 1)) * 1 = -19171 ∧
     211 * ((3 : Int) ^ (4 * 1)) * (-1) - 65 * ((2 : Int) ^ (5 * 1)) * 1 = -19171 ∧
     (2 : Int) ^ (4 * 1) * (-1) - (3 : Int) ^ (4 * 1) * (-1) = 65 * d_geom 1 * 1 ∧
     (2 : Int) ^ (5 * 1) * 1 - (3 : Int) ^ (5 * 1) * 1 = 211 * c_geom 1 * (-1) ∧
     Nat.gcd (65 * 211 * 19171) 6 = 1) := by
  decide

end Arch4253SignedCarryGreedyCore

#print axioms Arch4253SignedCarryGreedyCore.T_lift_mul_pow2
#print axioms Arch4253SignedCarryGreedyCore.T_lift_pow2
#print axioms Arch4253SignedCarryGreedyCore.digit_lift_pow2_lt
#print axioms Arch4253SignedCarryGreedyCore.digit_lift_pow2_eq
#print axioms Arch4253SignedCarryGreedyCore.tent_sum
#print axioms Arch4253SignedCarryGreedyCore.tent_diff
#print axioms Arch4253SignedCarryGreedyCore.S_len_paired_signed_carry_tent
#print axioms Arch4253SignedCarryGreedyCore.S_len_zero_of_11
#print axioms Arch4253SignedCarryGreedyCore.cycle4_even_offset_11_collision
#print axioms Arch4253SignedCarryGreedyCore.cycle4_odd_offset_11_collision
#print axioms Arch4253SignedCarryGreedyCore.cycle4_simultaneous_intersection
#print axioms Arch4253SignedCarryGreedyCore.cycle5_four_orbit_step_and_mod19_gate
#print axioms Arch4253SignedCarryGreedyCore.cycle5_mod152_entry_gate
#print axioms Arch4253SignedCarryGreedyCore.cycle5_iterated_four_orbit_lock
#print axioms Arch4253SignedCarryGreedyCore.uniform_gap_ge2_step
#print axioms Arch4253SignedCarryGreedyCore.uniform_gap_ge2_iter
#print axioms Arch4253SignedCarryGreedyCore.followsWord_affine
#print axioms Arch4253SignedCarryGreedyCore.followsRepeat_D_identity
#print axioms Arch4253SignedCarryGreedyCore.cycle7_universal_two_word_transition
#print axioms Arch4253SignedCarryGreedyCore.L12_digit_machine_branch4
#print axioms Arch4253SignedCarryGreedyCore.L12_digit_machine_branch5
#print axioms Arch4253SignedCarryGreedyCore.L12_sharp_mod243_split
#print axioms Arch4253SignedCarryGreedyCore.cycle7_dual_renormalization_step
#print axioms Arch4253SignedCarryGreedyCore.cycle7_boundary_211V_sub_130W
#print axioms Arch4253SignedCarryGreedyCore.cycle7_boundary_211V_sub_130W_blocks
#print axioms Arch4253SignedCarryGreedyCore.cycle10_11_bezout_and_nk_param
#print axioms Arch4253SignedCarryGreedyCore.cycle11_nk_branch4_step
#print axioms Arch4253SignedCarryGreedyCore.cycle11_nk_branch5_step
#print axioms Arch4253SignedCarryGreedyCore.sixtyfive_mul_c_geom
#print axioms Arch4253SignedCarryGreedyCore.twoeleven_mul_d_geom
#print axioms Arch4253SignedCarryGreedyCore.cycle11_zigzag_to_coupled_cocycle
#print axioms Arch4253SignedCarryGreedyCore.cycle11_cocycle_preserves_invariant_U
#print axioms Arch4253SignedCarryGreedyCore.cycle11_rigid_prime_and_gcd_locks
#print axioms Arch4253SignedCarryGreedyCore.cycle11_U_scaling_positive_foil_witnesses
