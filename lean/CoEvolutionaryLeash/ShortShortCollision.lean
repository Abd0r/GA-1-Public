import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Short-vs-Short Collision Identity & 2-adic / 3-adic Valuation Constraints

Standalone zero-`sorry` Lean 4 formalization of:
1. `short_short_predecessor_diff`: exact rational and cleared-integer identity for
   `FR W C r s Y = FR W C rt st Yt` with `s = st + 3 * m`, `rt = r + 4 * m`, `m ≥ 1`.
2. `short_short_2adic_3adic_constraints`:
   - `2 ^ (3 * r + 3) ∣ (Y - Yt)` unconditionally;
   - if `27 ∣ (Y - Yt)` (e.g. from `27 ∣ 16 * Y + C` and `27 ∣ 16 * Yt + C`), then
     `3 ^ (3 * rt + 3) ∣ 72 * W`, hence `3 ^ (3 * rt + 1) ∣ W`, so for `W ≠ 0`,
     `3 * rt + 1 ≤ v3 W` (and for `r ≥ 1, m ≥ 1`, `16 ≤ v3 W`).
-/

namespace ShortShortCollision

/-! ## Elementary 3-adic Valuation `v3` -/

def v3Nat : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if 3 ∣ n + 1 then
      have _ : (n + 1) / 3 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
      1 + v3Nat ((n + 1) / 3)
    else 0

def v3 (z : ℤ) : ℕ := v3Nat z.natAbs

private lemma three_pow_v3Nat_dvd (n : ℕ) : 3 ^ v3Nat n ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [v3Nat]
    | succ k =>
      rw [v3Nat]
      split_ifs with h
      · have hlt : (k + 1) / 3 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
        have hd := ih ((k + 1) / 3) hlt
        rw [pow_add, pow_one]
        have hmul : 3 * ((k + 1) / 3) = k + 1 := Nat.mul_div_cancel' h
        conv_rhs => rw [← hmul]
        exact Nat.mul_dvd_mul_left 3 hd
      · simp

private lemma not_three_dvd_div_v3Nat {n : ℕ} (hn : n ≠ 0) : ¬ (3 ∣ n / 3 ^ v3Nat n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact absurd rfl hn
    | succ k =>
      rw [v3Nat]
      split_ifs with h
      · have hlt : (k + 1) / 3 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
        have hpos : (k + 1) / 3 ≠ 0 := by
          rcases h with ⟨m, hm⟩
          have : m ≠ 0 := by intro hm0; subst hm0; simp at hm
          rw [hm, Nat.mul_div_right _ (by norm_num)]
          exact this
        have hih := ih ((k + 1) / 3) hlt hpos
        rw [pow_add, pow_one, ← Nat.div_div_eq_div_mul]
        exact hih
      · simpa using h

lemma v3_spec {z : ℤ} (hz : z ≠ 0) :
    ∃ z' : ℤ, z = (3 ^ v3 z : ℤ) * z' ∧ ¬ (3 ∣ z') := by
  have hna : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hd_nat : 3 ^ v3 z ∣ z.natAbs := three_pow_v3Nat_dvd z.natAbs
  have hd_int : (3 ^ v3 z : ℤ) ∣ z := by exact_mod_cast Int.natCast_dvd.mpr hd_nat
  rcases hd_int with ⟨z', hz'⟩
  refine ⟨z', hz', ?_⟩
  intro h3
  have hnat_eq : z.natAbs / 3 ^ v3Nat z.natAbs = z'.natAbs := by
    have hz_abs : z.natAbs = 3 ^ v3Nat z.natAbs * z'.natAbs := by
      have := congrArg Int.natAbs hz'
      simpa [v3, Int.natAbs_mul, Int.natAbs_natCast] using this
    conv_lhs => arg 1; rw [hz_abs]
    exact Nat.mul_div_cancel_left z'.natAbs (pow_pos (by norm_num : 0 < 3) _)
  have h3_nat : 3 ∣ z'.natAbs := Int.natCast_dvd.mp (by simpa using h3)
  rw [← hnat_eq] at h3_nat
  exact not_three_dvd_div_v3Nat hna h3_nat

lemma le_v3_of_pow_dvd {z : ℤ} {k : ℕ} (hz : z ≠ 0) (hdvd : (3 ^ k : ℤ) ∣ z) : k ≤ v3 z := by
  by_contra hlt
  have hk : v3 z + 1 ≤ k := by omega
  obtain ⟨z', hz', hnd⟩ := v3_spec hz
  rcases dvd_trans (pow_dvd_pow 3 hk) hdvd with ⟨m, hm⟩
  conv_lhs at hm => rw [hz']
  rw [pow_succ] at hm
  have hpow : (3 ^ v3 z : ℤ) ≠ 0 := by positivity
  have heq : (3 ^ v3 z : ℤ) * z' = (3 ^ v3 z : ℤ) * (3 * m) := by linarith
  exact hnd ⟨m, mul_left_cancel₀ hpow heq⟩

/-! ## First-Return Map & Short-vs-Short Collision -/

def f3 (W : ℤ) : ℚ := (9 * (W : ℚ)) / 19
def f4 (W : ℤ) : ℚ := (27 * (W : ℚ)) / 65
def A3 (W : ℤ) (y : ℚ) : ℚ := (27 * y - 9 * (W : ℚ)) / 8
def A4 (W : ℤ) (y : ℚ) : ℚ := (81 * y - 27 * (W : ℚ)) / 16
def FR (W C : ℤ) (r s : ℕ) (y : ℚ) : ℚ :=
  Nat.iterate (A4 W) s (Nat.iterate (A3 W) r y) - (C : ℚ) / 16

private lemma A3_iter_centered (W : ℤ) (r : ℕ) (y : ℚ) :
    Nat.iterate (A3 W) r y - f3 W = (27 / 8 : ℚ) ^ r * (y - f3 W) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hstep : A3 W (Nat.iterate (A3 W) r y) - f3 W =
        (27 / 8 : ℚ) * (Nat.iterate (A3 W) r y - f3 W) := by
      dsimp [A3, f3]; ring
    rw [hstep, ih, pow_succ']; ring

private lemma A4_iter_centered (W : ℤ) (s : ℕ) (z : ℚ) :
    Nat.iterate (A4 W) s z - f4 W = (81 / 16 : ℚ) ^ s * (z - f4 W) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    have hstep : A4 W (Nat.iterate (A4 W) s z) - f4 W =
        (81 / 16 : ℚ) * (Nat.iterate (A4 W) s z - f4 W) := by
      dsimp [A4, f4]; ring
    rw [hstep, ih, pow_succ']; ring

private lemma centered_first_return_identity (W C : ℤ) (r s : ℕ) (y : ℚ) :
    FR W C r s y + (C : ℚ) / 16 - f4 W =
      (81 / 16 : ℚ) ^ s * ((27 / 8 : ℚ) ^ r * (y - f3 W) + (72 * (W : ℚ)) / 1235) := by
  have h1 : FR W C r s y + (C : ℚ) / 16 - f4 W =
      Nat.iterate (A4 W) s (Nat.iterate (A3 W) r y) - f4 W := by
    dsimp [FR]; ring
  rw [h1, A4_iter_centered]
  have h2 : Nat.iterate (A3 W) r y - f4 W =
      (Nat.iterate (A3 W) r y - f3 W) + (f3 W - f4 W) := by ring
  rw [h2, A3_iter_centered]
  have hdiff : f3 W - f4 W = (72 * (W : ℚ)) / 1235 := by dsimp [f3, f4]; ring
  rw [hdiff]

/-- 1. Short-vs-Short predecessor difference identity:
For `s = st + 3 * m`, `rt = r + 4 * m`, `FR W C r s Y = FR W C rt st Yt` implies
`(Y - Yt : ℚ) = -(72 * W / 1235) * (2^(3*r) * (3^(12*m) - 2^(12*m)) / 3^(3*rt))`. -/
theorem short_short_predecessor_diff (W C Y Yt : ℤ) (r s rt st m : ℕ)
    (_hm : 1 ≤ m) (hs : s = st + 3 * m) (hrt : rt = r + 4 * m)
    (hFR : FR W C r s (Y : ℚ) = FR W C rt st (Yt : ℚ)) :
    ((Y - Yt : ℤ) : ℚ) =
      -(72 * (W : ℚ) / 1235) *
        ((2 : ℚ) ^ (3 * r) * ((3 : ℚ) ^ (12 * m) - (2 : ℚ) ^ (12 * m)) / (3 : ℚ) ^ (3 * rt)) := by
  have hc1 := centered_first_return_identity W C r s (Y : ℚ)
  have hc2 := centered_first_return_identity W C rt st (Yt : ℚ)
  have heq : (81 / 16 : ℚ) ^ s * ((27 / 8 : ℚ) ^ r * ((Y : ℚ) - f3 W) + 72 * (W : ℚ) / 1235) =
      (81 / 16 : ℚ) ^ st * ((27 / 8 : ℚ) ^ rt * ((Yt : ℚ) - f3 W) + 72 * (W : ℚ) / 1235) := by
    rw [← hc1, ← hc2, hFR]
  rw [hs, pow_add] at heq
  have h81st : (81 / 16 : ℚ) ^ st ≠ 0 := by positivity
  have heq2 : (81 / 16 : ℚ) ^ (3 * m) * ((27 / 8 : ℚ) ^ r * ((Y : ℚ) - f3 W) + 72 * (W : ℚ) / 1235) =
      (27 / 8 : ℚ) ^ rt * ((Yt : ℚ) - f3 W) + 72 * (W : ℚ) / 1235 := by
    have hmul : (81 / 16 : ℚ) ^ st *
        ((81 / 16 : ℚ) ^ (3 * m) * ((27 / 8 : ℚ) ^ r * ((Y : ℚ) - f3 W) + 72 * (W : ℚ) / 1235)) =
        (81 / 16 : ℚ) ^ st *
        ((27 / 8 : ℚ) ^ rt * ((Yt : ℚ) - f3 W) + 72 * (W : ℚ) / 1235) := by
      linarith
    exact mul_left_cancel₀ h81st hmul
  have h81_32 : (81 / 16 : ℚ) ^ (3 * m) = (3 / 2 : ℚ) ^ (12 * m) := by
    rw [show (81 / 16 : ℚ) = (3 / 2 : ℚ) ^ 4 by norm_num, ← pow_mul, show 4 * (3 * m) = 12 * m by omega]
  have h27_32 : (27 / 8 : ℚ) ^ (4 * m) = (3 / 2 : ℚ) ^ (12 * m) := by
    rw [show (27 / 8 : ℚ) = (3 / 2 : ℚ) ^ 3 by norm_num, ← pow_mul, show 3 * (4 * m) = 12 * m by omega]
  have hpow_rt : (81 / 16 : ℚ) ^ (3 * m) * (27 / 8 : ℚ) ^ r = (27 / 8 : ℚ) ^ rt := by
    rw [h81_32, ← h27_32, hrt, pow_add, mul_comm]
  have heq3 : (27 / 8 : ℚ) ^ rt * ((Y : ℚ) - (Yt : ℚ)) =
      -(72 * (W : ℚ) / 1235) * ((3 / 2 : ℚ) ^ (12 * m) - 1) := by
    calc (27 / 8 : ℚ) ^ rt * ((Y : ℚ) - (Yt : ℚ))
        = (27 / 8 : ℚ) ^ rt * ((Y : ℚ) - f3 W) - (27 / 8 : ℚ) ^ rt * ((Yt : ℚ) - f3 W) := by ring
      _ = ((81 / 16 : ℚ) ^ (3 * m) * (27 / 8 : ℚ) ^ r) * ((Y : ℚ) - f3 W) -
            (27 / 8 : ℚ) ^ rt * ((Yt : ℚ) - f3 W) := by rw [hpow_rt]
      _ = -(72 * (W : ℚ) / 1235) * ((81 / 16 : ℚ) ^ (3 * m) - 1) := by linarith
      _ = -(72 * (W : ℚ) / 1235) * ((3 / 2 : ℚ) ^ (12 * m) - 1) := by rw [h81_32]
  have h27_eq : (27 / 8 : ℚ) ^ rt = (3 : ℚ) ^ (3 * rt) / (2 : ℚ) ^ (3 * rt) := by
    rw [div_pow, show (27 : ℚ) = 3 ^ 3 by norm_num, show (8 : ℚ) = 2 ^ 3 by norm_num,
      ← pow_mul, ← pow_mul]
  have h32_eq : (3 / 2 : ℚ) ^ (12 * m) - 1 =
      ((3 : ℚ) ^ (12 * m) - (2 : ℚ) ^ (12 * m)) / (2 : ℚ) ^ (12 * m) := by
    rw [div_pow]
    field_simp
  have hpow2 : (2 : ℚ) ^ (3 * rt) = (2 : ℚ) ^ (3 * r) * (2 : ℚ) ^ (12 * m) := by
    rw [hrt, mul_add, pow_add, show 3 * (4 * m) = 12 * m by omega]
  rw [h27_eq, h32_eq] at heq3
  push_cast
  have h3ne : (3 : ℚ) ^ (3 * rt) ≠ 0 := by positivity
  have h2ne1 : (2 : ℚ) ^ (3 * rt) ≠ 0 := by positivity
  have h2ne2 : (2 : ℚ) ^ (12 * m) ≠ 0 := by positivity
  field_simp at heq3 ⊢
  rw [hpow2] at heq3
  have heq4 : (3 ^ (3 * rt) * ((Y : ℚ) - (Yt : ℚ)) * 1235) * (2 : ℚ) ^ (12 * m) =
      (-(72 * (W : ℚ) * ((3 : ℚ) ^ (12 * m) - (2 : ℚ) ^ (12 * m)) * (2 : ℚ) ^ (3 * r))) *
        (2 : ℚ) ^ (12 * m) := by linarith
  have heq5 := mul_right_cancel₀ h2ne2 heq4
  linarith

/-- Cleared integer identity for Short-vs-Short collisions. -/
theorem short_short_cleared_int (W C Y Yt : ℤ) (r s rt st m : ℕ)
    (hm : 1 ≤ m) (hs : s = st + 3 * m) (hrt : rt = r + 4 * m)
    (hFR : FR W C r s (Y : ℚ) = FR W C rt st (Yt : ℚ)) :
    1235 * (3 ^ (3 * rt) : ℤ) * (Y - Yt) =
      -72 * W * (2 ^ (3 * r) : ℤ) * ((3 ^ (12 * m) : ℤ) - (2 ^ (12 * m) : ℤ)) := by
  have hrat := short_short_predecessor_diff W C Y Yt r s rt st m hm hs hrt hFR
  have hq : ((1235 * (3 ^ (3 * rt) : ℤ) * (Y - Yt) : ℤ) : ℚ) =
      ((-72 * W * (2 ^ (3 * r) : ℤ) * ((3 ^ (12 * m) : ℤ) - (2 ^ (12 * m) : ℤ)) : ℤ) : ℚ) := by
    rw [Int.cast_sub] at hrat
    push_cast
    rw [hrat]
    have h3ne : (3 : ℚ) ^ (3 * rt) ≠ 0 := by positivity
    field_simp
  exact_mod_cast hq

/-- Congruence helper: `27 ∣ 16 * Y + C` and `27 ∣ 16 * Yt + C` implies `27 ∣ Y - Yt`. -/
lemma dvd27_diff_of_cong {C Y Yt : ℤ}
    (h1 : (27 : ℤ) ∣ 16 * Y + C) (h2 : (27 : ℤ) ∣ 16 * Yt + C) :
    (27 : ℤ) ∣ Y - Yt := by
  have hsub : (27 : ℤ) ∣ 16 * (Y - Yt) := by
    have : 16 * (Y - Yt) = (16 * Y + C) - (16 * Yt + C) := by ring
    rw [this]
    exact dvd_sub h1 h2
  have hcop : IsCoprime (27 : ℤ) 16 := ⟨3, -5, by norm_num⟩
  exact hcop.dvd_of_dvd_mul_left hsub

/-- 2. Short-vs-Short 2-adic and 3-adic valuation constraints:
- `2 ^ (3 * r + 3) ∣ Y - Yt` unconditionally;
- If `27 ∣ Y - Yt`, then `3 ^ (3 * rt + 3) ∣ 72 * W` and `3 ^ (3 * rt + 1) ∣ W`;
- Consequently, if `W ≠ 0` and `27 ∣ Y - Yt`, then `3 * rt + 1 ≤ v3 W`
  (and for `1 ≤ r`, `16 ≤ v3 W`). -/
theorem short_short_2adic_3adic_constraints (W C Y Yt : ℤ) (r s rt st m : ℕ)
    (hm : 1 ≤ m) (hs : s = st + 3 * m) (hrt : rt = r + 4 * m)
    (hFR : FR W C r s (Y : ℚ) = FR W C rt st (Yt : ℚ)) :
    ((2 ^ (3 * r + 3) : ℤ) ∣ Y - Yt) ∧
    ((27 : ℤ) ∣ Y - Yt →
      (3 ^ (3 * rt + 3) : ℤ) ∣ 72 * W ∧
      (3 ^ (3 * rt + 1) : ℤ) ∣ W ∧
      (W ≠ 0 → 3 * rt + 1 ≤ v3 W ∧ (1 ≤ r → 16 ≤ v3 W))) := by
  have hint := short_short_cleared_int W C Y Yt r s rt st m hm hs hrt hFR
  constructor
  · -- 2-adic: 2^(3*r+3) ∣ RHS, and gcd(2^(3*r+3), 1235 * 3^(3*rt)) = 1
    have hrhs : (2 ^ (3 * r + 3) : ℤ) ∣
        -72 * W * (2 ^ (3 * r) : ℤ) * ((3 ^ (12 * m) : ℤ) - (2 ^ (12 * m) : ℤ)) := by
      refine ⟨-9 * W * ((3 ^ (12 * m) : ℤ) - (2 ^ (12 * m) : ℤ)), ?_⟩
      rw [show 3 * r + 3 = 3 + 3 * r by omega, pow_add]
      norm_num
      ring
    rw [← hint] at hrhs
    have hcop1 : IsCoprime (2 : ℤ) 1235 := ⟨-617, 1, by norm_num⟩
    have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
    have hcop2 : IsCoprime (2 : ℤ) (3 ^ (3 * rt) : ℤ) := h23.pow_right
    have hcop : IsCoprime ((2 ^ (3 * r + 3) : ℤ)) (1235 * (3 ^ (3 * rt) : ℤ)) :=
      (hcop1.mul_right hcop2).pow_left
    exact hcop.dvd_of_dvd_mul_left hrhs
  · intro h27
    have hlhs : (3 ^ (3 * rt + 3) : ℤ) ∣ 1235 * (3 ^ (3 * rt) : ℤ) * (Y - Yt) := by
      rcases h27 with ⟨k, hk⟩
      refine ⟨1235 * k, ?_⟩
      rw [hk, show 3 * rt + 3 = 3 * rt + 3 by rfl, pow_add]
      norm_num
      ring
    rw [hint] at hlhs
    have hnd_2r : ¬ (3 ∣ (2 ^ (3 * r) : ℤ)) := fun h =>
      (by decide : ¬ (3 ∣ (2 : ℤ))) (Int.prime_three.dvd_of_dvd_pow h)
    have hnd_diff : ¬ (3 ∣ ((3 ^ (12 * m) : ℤ) - (2 ^ (12 * m) : ℤ))) := by
      intro h
      have h3m : (3 : ℤ) ∣ (3 ^ (12 * m) : ℤ) :=
        dvd_pow_self 3 (by omega : 12 * m ≠ 0)
      have h2m : (3 : ℤ) ∣ (2 ^ (12 * m) : ℤ) := by
        have := dvd_sub h3m h
        simpa using this
      exact (by decide : ¬ (3 ∣ (2 : ℤ))) (Int.prime_three.dvd_of_dvd_pow h2m)
    have hcop_2r : IsCoprime (3 : ℤ) (2 ^ (3 * r) : ℤ) :=
      Int.prime_three.coprime_iff_not_dvd.mpr hnd_2r
    have hcop_diff : IsCoprime (3 : ℤ) ((3 ^ (12 * m) : ℤ) - (2 ^ (12 * m) : ℤ)) :=
      Int.prime_three.coprime_iff_not_dvd.mpr hnd_diff
    have hcop : IsCoprime ((3 ^ (3 * rt + 3) : ℤ))
        ((2 ^ (3 * r) : ℤ) * ((3 ^ (12 * m) : ℤ) - (2 ^ (12 * m) : ℤ))) :=
      (hcop_2r.mul_right hcop_diff).pow_left
    have hlhs' : (3 ^ (3 * rt + 3) : ℤ) ∣
        ((2 ^ (3 * r) : ℤ) * ((3 ^ (12 * m) : ℤ) - (2 ^ (12 * m) : ℤ))) * (-72 * W) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hlhs
    have hdvd_neg72W : (3 ^ (3 * rt + 3) : ℤ) ∣ -72 * W := hcop.dvd_of_dvd_mul_left hlhs'
    have hdvd_72W : (3 ^ (3 * rt + 3) : ℤ) ∣ 72 * W := by
      simpa using dvd_neg.mpr hdvd_neg72W
    have hdvd_W : (3 ^ (3 * rt + 1) : ℤ) ∣ W := by
      have h9 : (3 ^ (3 * rt + 3) : ℤ) ∣ 9 * (8 * W) := by
        simpa [show (72 : ℤ) * W = 9 * (8 * W) by ring] using hdvd_72W
      rcases h9 with ⟨k, hk⟩
      have h8W : (3 ^ (3 * rt + 1) : ℤ) ∣ 8 * W := by
        refine ⟨k, ?_⟩
        rw [show 3 * rt + 3 = 2 + (3 * rt + 1) by omega, pow_add] at hk
        norm_num at hk
        linarith
      have h38 : IsCoprime (3 : ℤ) 8 := ⟨3, -1, by norm_num⟩
      have hcop8 : IsCoprime ((3 ^ (3 * rt + 1) : ℤ)) (8 : ℤ) := h38.pow_left
      exact hcop8.dvd_of_dvd_mul_left h8W
    refine ⟨hdvd_72W, hdvd_W, fun hW => ?_⟩
    have hv := le_v3_of_pow_dvd hW hdvd_W
    refine ⟨hv, fun hr => ?_⟩
    omega

end ShortShortCollision
