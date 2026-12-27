/-
  BridgeA_Seam2_A98_A102.lean
  Standalone pure Lean 4 formalization (zero Mathlib, zero sorry, zero custom axioms,
  zero native_decide) of algebraic core identities for Bridge A of GA-1.

  Frozen canonical conventions (from GA1_CANONICAL_STATE.md):
    r_0 = 1,
    d_{n+1} = ⌊3 r_n / 2^{n+1}⌋ ∈ {0, 1},
    r_{n+1} = 3 r_n - d_{n+1} 2^{n+1}.

  Target toolchain: leanprover/lean4:v4.37.0-rc1
-/

namespace BridgeA

/-! ## Helper lemmas -/

private theorem int_pow_pos_two (n : Nat) : (0 : Int) < (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

private theorem int_pow_pos_three (n : Nat) : (0 : Int) < (3 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

private theorem int_pow_two_even (n : Nat) (hn : 1 ≤ n) : ((2 : Int) ^ n) % 2 = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Int.pow_succ]
    omega

private theorem nat_pow_two_even (n : Nat) (hn : 1 ≤ n) : (2 ^ n) % 2 = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ]
    omega

private theorem nat_pow_two_lt_imp_lt {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  exact Nat.lt_of_not_ge fun hge => by
    have hpow : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega

private theorem int_abs_nonneg (x : Int) : 0 ≤ (x.natAbs : Int) :=
  Int.natCast_nonneg x.natAbs

private theorem int_abs_mul (x y : Int) :
    ((x * y).natAbs : Int) = (x.natAbs : Int) * (y.natAbs : Int) := by
  rw [Int.natAbs_mul, Int.natCast_mul]

private theorem int_abs_pos_of_odd {x : Int} (h : x % 2 = 1) : (1 : Int) ≤ (x.natAbs : Int) := by
  have hne : x ≠ 0 := by
    intro h0
    subst h0
    simp at h
  have hnat : 0 < x.natAbs := Int.natAbs_pos.mpr hne
  omega

/-! ## 1. A98 Exact Bilinear & Precision-Doubling Algebraic Identities -/

/-- A98 exact bilinear identity over `Int`. -/
theorem a98_bilinear (i j : Nat) (m r_i r_j r_N L_i L_j : Int)
    (h_i : (3 : Int) ^ i * m - r_i = (2 : Int) ^ (i + 1) * L_i)
    (h_j : (3 : Int) ^ j * m - r_j = (2 : Int) ^ (j + 1) * L_j) :
    r_i * r_j + (2 : Int) ^ (i + 1) * r_j * L_i + (2 : Int) ^ (j + 1) * r_i * L_j - m * r_N
      = m * ((3 : Int) ^ (i + j) * m - r_N) - (2 : Int) ^ (i + j + 2) * L_i * L_j := by
  have h2 : (2 : Int) ^ (i + j + 2) = (2 : Int) ^ (i + 1) * (2 : Int) ^ (j + 1) := by
    have heq : i + j + 2 = (i + 1) + (j + 1) := by omega
    rw [heq, Int.pow_add]
  have h3 : (3 : Int) ^ (i + j) = (3 : Int) ^ i * (3 : Int) ^ j := by
    rw [Int.pow_add]
  have hmul :
      ((3 : Int) ^ i * m - r_i) * ((3 : Int) ^ j * m - r_j)
        = (2 : Int) ^ (i + 1) * L_i * ((2 : Int) ^ (j + 1) * L_j) := by
    rw [h_i, h_j]
  have hri : (2 : Int) ^ (i + 1) * r_j * L_i = r_j * ((3 : Int) ^ i * m - r_i) := by
    rw [h_i]
    ac_rfl
  have hrj : (2 : Int) ^ (j + 1) * r_i * L_j = r_i * ((3 : Int) ^ j * m - r_j) := by
    rw [h_j]
    ac_rfl
  rw [h2, h3, hri, hrj]
  have h2L :
      (2 : Int) ^ (i + 1) * (2 : Int) ^ (j + 1) * L_i * L_j
        = ((3 : Int) ^ i * m - r_i) * ((3 : Int) ^ j * m - r_j) := by
    rw [h_i, h_j]
    ac_rfl
  rw [h2L]
  have hexp :
      ((3 : Int) ^ i * m - r_i) * ((3 : Int) ^ j * m - r_j)
        = ((3 : Int) ^ i * m) * ((3 : Int) ^ j * m)
          - r_j * ((3 : Int) ^ i * m)
          - r_i * ((3 : Int) ^ j * m)
          + r_i * r_j := by
    simp only [Int.sub_mul, Int.mul_sub]
    have ha : (3 : Int) ^ i * m * r_j = r_j * ((3 : Int) ^ i * m) := by ac_rfl
    have hb : r_i * ((3 : Int) ^ j * m) = r_i * ((3 : Int) ^ j * m) := rfl
    rw [ha]
    omega
  have hm1 : r_j * ((3 : Int) ^ i * m - r_i) = r_j * ((3 : Int) ^ i * m) - r_i * r_j := by
    rw [Int.mul_sub]
    have : r_j * r_i = r_i * r_j := by ac_rfl
    rw [this]
  have hm2 : r_i * ((3 : Int) ^ j * m - r_j) = r_i * ((3 : Int) ^ j * m) - r_i * r_j := by
    rw [Int.mul_sub]
  have hmr : m * ((3 : Int) ^ i * (3 : Int) ^ j * m - r_N)
      = ((3 : Int) ^ i * m) * ((3 : Int) ^ j * m) - m * r_N := by
    rw [Int.mul_sub]
    have : m * ((3 : Int) ^ i * (3 : Int) ^ j * m) = ((3 : Int) ^ i * m) * ((3 : Int) ^ j * m) := by
      ac_rfl
    rw [this]
  rw [hexp, hm1, hm2, hmr]
  omega

/-- A98 exact precision-doubling identity over `Int`. -/
theorem a98_doubling (t : Nat) (m r_t r_2t : Int) :
    (2 * (3 : Int) ^ t * r_t - r_2t) * m - r_t ^ 2
      = m * ((3 : Int) ^ (2 * t) * m - r_2t) - ((3 : Int) ^ t * m - r_t) ^ 2 := by
  have h3 : (3 : Int) ^ (2 * t) = (3 : Int) ^ t * (3 : Int) ^ t := by
    have heq : 2 * t = t + t := by omega
    rw [heq, Int.pow_add]
  have hsq1 : r_t ^ 2 = r_t * r_t := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hsq2 : ((3 : Int) ^ t * m - r_t) ^ 2 = ((3 : Int) ^ t * m - r_t) * ((3 : Int) ^ t * m - r_t) := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [h3, hsq1, hsq2]
  have h1 : (2 * (3 : Int) ^ t * r_t - r_2t) * m = 2 * ((3 : Int) ^ t * r_t * m) - r_2t * m := by
    rw [Int.sub_mul]
    have : 2 * (3 : Int) ^ t * r_t * m = 2 * ((3 : Int) ^ t * r_t * m) := by ac_rfl
    rw [this]
  have h2 : m * ((3 : Int) ^ t * (3 : Int) ^ t * m - r_2t)
      = ((3 : Int) ^ t * m) * ((3 : Int) ^ t * m) - r_2t * m := by
    rw [Int.mul_sub]
    have ha : m * ((3 : Int) ^ t * (3 : Int) ^ t * m) = ((3 : Int) ^ t * m) * ((3 : Int) ^ t * m) := by
      ac_rfl
    have hb : m * r_2t = r_2t * m := by ac_rfl
    rw [ha, hb]
  have h3' : ((3 : Int) ^ t * m - r_t) * ((3 : Int) ^ t * m - r_t)
      = ((3 : Int) ^ t * m) * ((3 : Int) ^ t * m) - 2 * ((3 : Int) ^ t * r_t * m) + r_t * r_t := by
    simp only [Int.mul_sub, Int.sub_mul]
    have hc : (3 : Int) ^ t * m * r_t = (3 : Int) ^ t * r_t * m := by ac_rfl
    have hd : r_t * ((3 : Int) ^ t * m) = (3 : Int) ^ t * r_t * m := by ac_rfl
    rw [hc, hd]
    omega
  rw [h1, h2, h3']
  omega

/-- A98 denominator coefficient oddness: if `r_2t` is odd, then `2 * 3^t * r_t - r_2t` is odd. -/
theorem a98_coeff_odd (t : Nat) (r_t r_2t : Int) (h : r_2t % 2 = 1) :
    (2 * (3 : Int) ^ t * r_t - r_2t) % 2 = 1 := by
  have heq : 2 * (3 : Int) ^ t * r_t = 2 * ((3 : Int) ^ t * r_t) := by ac_rfl
  rw [heq]
  omega

/-! ## 2. A99 Equal-Time Product Difference Identity -/

/-- A99 equal-time product difference identity over `Int`. -/
theorem a99_product_diff (h : Nat) (K_ih K_i B_i K_jh K_j B_j : Int)
    (hi : (2 : Int) ^ h * K_ih = (3 : Int) ^ h * K_i + B_i)
    (hj : (2 : Int) ^ h * K_jh = (3 : Int) ^ h * K_j + B_j) :
    (2 : Int) ^ h * (K_ih * K_j - K_i * K_jh) = B_i * K_j - B_j * K_i := by
  calc
    (2 : Int) ^ h * (K_ih * K_j - K_i * K_jh)
        = ((2 : Int) ^ h * K_ih) * K_j - K_i * ((2 : Int) ^ h * K_jh) := by
          rw [Int.mul_sub]
          have ha : (2 : Int) ^ h * (K_ih * K_j) = ((2 : Int) ^ h * K_ih) * K_j := by ac_rfl
          have hb : (2 : Int) ^ h * (K_i * K_jh) = K_i * ((2 : Int) ^ h * K_jh) := by ac_rfl
          rw [ha, hb]
    _ = ((3 : Int) ^ h * K_i + B_i) * K_j - K_i * ((3 : Int) ^ h * K_j + B_j) := by
          rw [hi, hj]
    _ = B_i * K_j - B_j * K_i := by
          simp only [Int.add_mul, Int.mul_add]
          have hc : (3 : Int) ^ h * K_i * K_j = K_i * ((3 : Int) ^ h * K_j) := by ac_rfl
          have hd : K_i * B_j = B_j * K_i := by ac_rfl
          rw [hc, hd]
          omega

/-! ## 3. A100 Product-Deficit Recurrence Identity -/

/-- General A100 product-deficit recurrence identity over `Int` (holds for any `d : Int`). -/
theorem a100_product_deficit_general (t : Nat) (K1 K0 d r1 r0 : Int)
    (hK : 2 * K1 = 3 * K0 + d)
    (hr : r1 = 3 * r0 - (2 : Int) ^ (t + 1) * d) :
    2 * (K1 * r1) - 9 * (K0 * r0)
      = d * (3 * r0 - 3 * (2 : Int) ^ (t + 1) * K0 - (2 : Int) ^ (t + 1) * d) := by
  calc
    2 * (K1 * r1) - 9 * (K0 * r0)
        = (2 * K1) * r1 - 9 * (K0 * r0) := by
          have : 2 * (K1 * r1) = (2 * K1) * r1 := by ac_rfl
          rw [this]
    _ = (3 * K0 + d) * (3 * r0 - (2 : Int) ^ (t + 1) * d) - 9 * (K0 * r0) := by
          rw [hK, hr]
    _ = d * (3 * r0 - 3 * (2 : Int) ^ (t + 1) * K0 - (2 : Int) ^ (t + 1) * d) := by
          simp only [Int.add_mul, Int.mul_sub]
          have h1 : 3 * K0 * (3 * r0) = 9 * (K0 * r0) := by
            have : 3 * K0 * (3 * r0) = (3 * 3) * (K0 * r0) := by ac_rfl
            rw [this, show (3 : Int) * 3 = 9 from rfl]
          have h2 : 3 * K0 * ((2 : Int) ^ (t + 1) * d) = d * (3 * (2 : Int) ^ (t + 1) * K0) := by
            ac_rfl
          have h3 : d * (3 * r0) = d * (3 * r0) := rfl
          have h4 : d * ((2 : Int) ^ (t + 1) * d) = d * ((2 : Int) ^ (t + 1) * d) := rfl
          rw [h1, h2]
          omega

/-- A100 product-deficit recurrence identity specialized to binary digit `d ∈ {0, 1}`
(where `d * d = d`). -/
theorem a100_product_deficit (t : Nat) (K1 K0 d r1 r0 : Int)
    (hd : d = 0 ∨ d = 1)
    (hK : 2 * K1 = 3 * K0 + d)
    (hr : r1 = 3 * r0 - (2 : Int) ^ (t + 1) * d) :
    2 * (K1 * r1) - 9 * (K0 * r0)
      = d * (3 * r0 - 3 * (2 : Int) ^ (t + 1) * K0 - (2 : Int) ^ (t + 1)) := by
  rw [a100_product_deficit_general t K1 K0 d r1 r0 hK hr]
  rcases hd with rfl | rfl <;> simp

/-! ## 4. 95-L Theorem 2 Exact Repeat Contraction Identity -/

/-- Canonical greedy remainder sequence `r_n` (`r_0 = 1`, `r_{n+1} = 3 r_n - d_{n+1} 2^{n+1}`). -/
def greedyR : Nat → Nat
  | 0 => 1
  | n + 1 =>
    let rn := greedyR n
    let dn := (3 * rn) / 2 ^ (n + 1)
    3 * rn - dn * 2 ^ (n + 1)

/-- Canonical greedy digit sequence `d_{n+1} = ⌊3 r_n / 2^{n+1}⌋` (with `d_0 = 0`). -/
def greedyD : Nat → Nat
  | 0 => 0
  | n + 1 => (3 * greedyR n) / 2 ^ (n + 1)

private theorem greedyR_succ_int (n : Nat) :
    (greedyR (n + 1) : Int)
      = 3 * (greedyR n : Int) - (greedyD (n + 1) : Int) * (2 : Int) ^ (n + 1) := by
  have hle : ((3 * greedyR n) / 2 ^ (n + 1)) * 2 ^ (n + 1) ≤ 3 * greedyR n :=
    Nat.div_mul_le_self (3 * greedyR n) (2 ^ (n + 1))
  change ((3 * greedyR n - ((3 * greedyR n) / 2 ^ (n + 1)) * 2 ^ (n + 1) : Nat) : Int)
      = 3 * (greedyR n : Int) - (((3 * greedyR n) / 2 ^ (n + 1) : Nat) : Int) * (2 : Int) ^ (n + 1)
  rw [Int.ofNat_sub hle]
  push_cast
  rfl

/-- `greedyR n` is odd for every `n ≥ 1`. -/
theorem greedyR_odd (n : Nat) (hn : 1 ≤ n) : greedyR n % 2 = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hprev : greedyR (m + 1) % 2 = 1 := ih (by omega)
      have hle : greedyD (m + 2) * 2 ^ (m + 2) ≤ 3 * greedyR (m + 1) :=
        Nat.div_mul_le_self (3 * greedyR (m + 1)) (2 ^ (m + 2))
      have heven : (2 ^ (m + 2)) % 2 = 0 := nat_pow_two_even (m + 2) (by omega)
      have hterm : (greedyD (m + 2) * 2 ^ (m + 2)) % 2 = 0 := by
        rw [Nat.mul_mod, heven]
        simp
      change (3 * greedyR (m + 1) - greedyD (m + 2) * 2 ^ (m + 2)) % 2 = 1
      omega

/-- 95-L Theorem 2 exact repeat contraction identity over `Int`. -/
theorem repeat_contraction (s t k : Nat) (hst : s ≤ t)
    (hmatch : ∀ j < k, greedyD (s + j + 1) = greedyD (t + j + 1)) :
    (greedyR (t + k) : Int) - (2 : Int) ^ (t - s) * (greedyR (s + k) : Int)
      = (3 : Int) ^ k * ((greedyR t : Int) - (2 : Int) ^ (t - s) * (greedyR s : Int)) := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    have ihm := ih (fun j hj => hmatch j (by omega))
    have hdm : greedyD (s + m + 1) = greedyD (t + m + 1) := hmatch m (by omega)
    have hrt := greedyR_succ_int (t + m)
    have hrs := greedyR_succ_int (s + m)
    have hpow : (2 : Int) ^ (t - s) * (2 : Int) ^ (s + m + 1) = (2 : Int) ^ (t + m + 1) := by
      rw [← Int.pow_add]
      congr 1
      omega
    have hstep :
        (greedyR (t + (m + 1)) : Int) - (2 : Int) ^ (t - s) * (greedyR (s + (m + 1)) : Int)
          = 3 * ((greedyR (t + m) : Int) - (2 : Int) ^ (t - s) * (greedyR (s + m) : Int)) := by
      have ht_eq : t + (m + 1) = t + m + 1 := by omega
      have hs_eq : s + (m + 1) = s + m + 1 := by omega
      rw [ht_eq, hs_eq, hrt, hrs, hdm]
      simp only [Int.mul_sub]
      have hterm :
          (2 : Int) ^ (t - s) * ((greedyD (t + m + 1) : Int) * (2 : Int) ^ (s + m + 1))
            = (greedyD (t + m + 1) : Int) * (2 : Int) ^ (t + m + 1) := by
        rw [← hpow]
        ac_rfl
      rw [hterm]
      have h3m : (2 : Int) ^ (t - s) * (3 * (greedyR (s + m) : Int))
          = 3 * ((2 : Int) ^ (t - s) * (greedyR (s + m) : Int)) := by ac_rfl
      rw [h3m]
      omega
    rw [hstep, ihm, Int.pow_succ]
    ac_rfl

/-- For `1 ≤ s < t`, the repeat contraction seed `r_t - 2^{t-s} r_s` is odd. -/
theorem repeat_contraction_diff_odd (s t : Nat) (hs : 1 ≤ s) (hst : s < t) :
    ((greedyR t : Int) - (2 : Int) ^ (t - s) * (greedyR s : Int)) % 2 = 1 := by
  have ht_odd : (greedyR t : Int) % 2 = 1 := by
    have := greedyR_odd t (by omega)
    omega
  have heven : ((2 : Int) ^ (t - s)) % 2 = 0 := int_pow_two_even (t - s) (by omega)
  have hterm : ((2 : Int) ^ (t - s) * (greedyR s : Int)) % 2 = 0 := by
    rw [Int.mul_emod, heven]
    simp
  omega

/-- For `1 ≤ s < t`, the repeat contraction seed `r_t - 2^{t-s} r_s` is nonzero. -/
theorem repeat_contraction_diff_ne_zero (s t : Nat) (hs : 1 ≤ s) (hst : s < t) :
    (greedyR t : Int) - (2 : Int) ^ (t - s) * (greedyR s : Int) ≠ 0 := by
  have hodd := repeat_contraction_diff_odd s t hs hst
  intro h0
  rw [h0] at hodd
  simp at hodd

/-! ## 5. Seam 2 Theorem 3 (Exact Step-Carry CRT Law) -/

/-- Exact step-carry identity: `2^h * e = 3 * R0 - R1`. -/
theorem seam2_step_carry_eq (h dh : Nat) (u0 R0 u1 R1 : Int)
    (heq : 3 * ((2 : Int) ^ h * u0 + R0) = (2 : Int) ^ (h + dh) * u1 + R1) :
    (2 : Int) ^ h * ((2 : Int) ^ dh * u1 - 3 * u0) = 3 * R0 - R1 := by
  have hpow : (2 : Int) ^ (h + dh) = (2 : Int) ^ h * (2 : Int) ^ dh := by
    rw [Int.pow_add]
  rw [hpow] at heq
  have hl : (2 : Int) ^ h * ((2 : Int) ^ dh * u1 - 3 * u0)
      = (2 : Int) ^ h * (2 : Int) ^ dh * u1 - 3 * ((2 : Int) ^ h * u0) := by
    rw [Int.mul_sub]
    have ha : (2 : Int) ^ h * ((2 : Int) ^ dh * u1) = (2 : Int) ^ h * (2 : Int) ^ dh * u1 := by ac_rfl
    have hb : (2 : Int) ^ h * (3 * u0) = 3 * ((2 : Int) ^ h * u0) := by ac_rfl
    rw [ha, hb]
  rw [hl]
  rw [Int.mul_add] at heq
  omega

/-- Exact step-carry bounds: `-(2^dh - 1) ≤ e ≤ 2`. -/
theorem seam2_step_carry_bounds (h dh : Nat) (u0 R0 u1 R1 : Int)
    (heq : 3 * ((2 : Int) ^ h * u0 + R0) = (2 : Int) ^ (h + dh) * u1 + R1)
    (hR0_lo : 0 ≤ R0) (hR0_hi : R0 < (2 : Int) ^ h)
    (hR1_lo : 0 ≤ R1) (hR1_hi : R1 < (2 : Int) ^ (h + dh)) :
    -((2 : Int) ^ dh - 1) ≤ (2 : Int) ^ dh * u1 - 3 * u0
      ∧ (2 : Int) ^ dh * u1 - 3 * u0 ≤ 2 := by
  let e : Int := (2 : Int) ^ dh * u1 - 3 * u0
  have hce : (2 : Int) ^ h * e = 3 * R0 - R1 := seam2_step_carry_eq h dh u0 R0 u1 R1 heq
  have hpos : (0 : Int) < (2 : Int) ^ h := int_pow_pos_two h
  have hpow : (2 : Int) ^ (h + dh) = (2 : Int) ^ h * (2 : Int) ^ dh := by rw [Int.pow_add]
  have hupper : (2 : Int) ^ h * e < (2 : Int) ^ h * 3 := by
    rw [hce]
    omega
  have hlower : (2 : Int) ^ h * (-(2 : Int) ^ dh) < (2 : Int) ^ h * e := by
    rw [hce, Int.mul_neg, ← hpow]
    omega
  constructor
  · have hlt : -((2 : Int) ^ dh) < e := by
      exact (Int.mul_lt_mul_left hpos).mp hlower
    omega
  · have hlt : e < 3 := by
      exact (Int.mul_lt_mul_left hpos).mp hupper
    omega

/-- Step-carry mod 2 law: for `dh ≥ 1`, `e % 2 = u0 % 2`. -/
theorem seam2_step_carry_mod2 (dh : Nat) (u0 u1 : Int) (hdh : 1 ≤ dh) :
    ((2 : Int) ^ dh * u1 - 3 * u0) % 2 = u0 % 2 := by
  have heven : ((2 : Int) ^ dh) % 2 = 0 := int_pow_two_even dh hdh
  have hterm : ((2 : Int) ^ dh * u1) % 2 = 0 := by
    rw [Int.mul_emod, heven]
    simp
  omega

/-- Step-carry mod 3 law: `e % 3 = (2^dh * u1) % 3`. -/
theorem seam2_step_carry_mod3 (dh : Nat) (u0 u1 : Int) :
    ((2 : Int) ^ dh * u1 - 3 * u0) % 3 = ((2 : Int) ^ dh * u1) % 3 := by
  omega

/-- At `dh = 1`, the step-carry CRT law forbids `(u0 % 2, u1 % 3) = (0, 2)` and `(1, 0)`. -/
theorem seam2_step_carry_dh1_forbids (h : Nat) (u0 R0 u1 R1 : Int)
    (heq : 3 * ((2 : Int) ^ h * u0 + R0) = (2 : Int) ^ (h + 1) * u1 + R1)
    (hR0_lo : 0 ≤ R0) (hR0_hi : R0 < (2 : Int) ^ h)
    (hR1_lo : 0 ≤ R1) (hR1_hi : R1 < (2 : Int) ^ (h + 1)) :
    ¬(u0 % 2 = 0 ∧ u1 % 3 = 2) ∧ ¬(u0 % 2 = 1 ∧ u1 % 3 = 0) := by
  have hb := seam2_step_carry_bounds h 1 u0 R0 u1 R1 heq hR0_lo hR0_hi hR1_lo hR1_hi
  have hm2 := seam2_step_carry_mod2 1 u0 u1 (by decide)
  have hm3 := seam2_step_carry_mod3 1 u0 u1
  have h2 : (2 : Int) ^ 1 = 2 := rfl
  rw [h2] at hb hm2 hm3
  omega

/-! ## 6. A102 Rigid Separation of Distinct Integral Returns -/

/-- A102 rigid separation: if `V_s < V_t`, `V_t - V_s ≥ 2^N_s`, and `V_t < 2^(t+2)`,
then `t + 1 ≥ N_s`. -/
theorem a102_rigid_separation (V_s V_t N_s t : Nat)
    (hgap : 2 ^ N_s ≤ V_t - V_s)
    (hbound : V_t < 2 ^ (t + 2)) :
    N_s ≤ t + 1 := by
  have hlt : 2 ^ N_s < 2 ^ (t + 2) := by omega
  have hN : N_s < t + 2 := nat_pow_two_lt_imp_lt hlt
  omega

/-! ## 7. Seam 3.1 Periodic-Factor Bound (Algebraic Core over `Int`) -/

/-- Seam 3.1 periodic-factor bound:
`3^(k - p) ≤ 3^(k - p) * |Lambda| < 2^(s + k)`. -/
theorem seam3_periodic_factor_bound (s p k : Nat) (r_sp r_s r_sk r_skp Lambda : Int)
    (hLambda : r_sp - (2 : Int) ^ p * r_s = Lambda)
    (hodd : Lambda % 2 = 1)
    (hrec : r_sk - (2 : Int) ^ p * r_skp = (3 : Int) ^ (k - p) * Lambda)
    (hbound : ((r_sk - (2 : Int) ^ p * r_skp).natAbs : Int) < (2 : Int) ^ (s + k)) :
    (3 : Int) ^ (k - p) ≤ (3 : Int) ^ (k - p) * (Lambda.natAbs : Int)
      ∧ (3 : Int) ^ (k - p) * (Lambda.natAbs : Int) < (2 : Int) ^ (s + k) := by
  have _ := hLambda
  have h3pos : (0 : Int) < (3 : Int) ^ (k - p) := int_pow_pos_three (k - p)
  have hLge : (1 : Int) ≤ (Lambda.natAbs : Int) := int_abs_pos_of_odd hodd
  have h3abs : (((3 : Int) ^ (k - p)).natAbs : Int) = (3 : Int) ^ (k - p) := by
    have hnn : 0 ≤ (3 : Int) ^ (k - p) := by omega
    exact Int.natAbs_of_nonneg hnn
  constructor
  · calc
      (3 : Int) ^ (k - p) = (3 : Int) ^ (k - p) * 1 := by omega
      _ ≤ (3 : Int) ^ (k - p) * (Lambda.natAbs : Int) :=
        Int.mul_le_mul_of_nonneg_left hLge (by omega)
  · rw [hrec, int_abs_mul, h3abs] at hbound
    exact hbound

end BridgeA

/-! ## Axiom Verification -/

#print axioms BridgeA.a98_bilinear
#print axioms BridgeA.a98_doubling
#print axioms BridgeA.a98_coeff_odd
#print axioms BridgeA.a99_product_diff
#print axioms BridgeA.a100_product_deficit_general
#print axioms BridgeA.a100_product_deficit
#print axioms BridgeA.greedyR_odd
#print axioms BridgeA.repeat_contraction
#print axioms BridgeA.repeat_contraction_diff_odd
#print axioms BridgeA.repeat_contraction_diff_ne_zero
#print axioms BridgeA.seam2_step_carry_eq
#print axioms BridgeA.seam2_step_carry_bounds
#print axioms BridgeA.seam2_step_carry_mod2
#print axioms BridgeA.seam2_step_carry_mod3
#print axioms BridgeA.seam2_step_carry_dh1_forbids
#print axioms BridgeA.a102_rigid_separation
#print axioms BridgeA.seam3_periodic_factor_bound
