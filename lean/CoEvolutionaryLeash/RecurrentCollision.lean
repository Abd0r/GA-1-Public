import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Recurrent `43`-Landing Congruence (`2187`) & Short-vs-Short Collision (`v3 W ≥ 20`)

Standalone zero-`sorry` Lean 4 formalization of:
1. `recurrent_return_2187_dvd`: If `(Y : ℚ) = FR W C r_prev s_prev (Y_prev : ℚ)` with
   `W ≠ 0`, `1 ≤ v3 W`, `1 ≤ r_prev`, `1 ≤ s_prev`, then
   `2187 ∣ (1040 * Y + 65 * C - 432 * W)` (so `7 ≤ v3 (1040 * Y + 65 * C - 432 * W)`
   whenever nonzero).
2. `short_short_recurrent_w_ge_20`: If both `Y` and `Yt` satisfy the `2187` recurrent
   congruence and collide under a Short-vs-Short pair (`s = st + 3 * m`, `rt = r + 4 * m`,
   `1 ≤ m`, `1 ≤ r`), then `2187 ∣ (Y - Yt)`, `3 ^ (3 * rt + 5) ∣ W`, and `20 ≤ v3 W`.
-/

namespace RecurrentCollision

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

/-! ## First-Return Map & Centered Identity -/

def f3 (W : ℤ) : ℚ := (9 * (W : ℚ)) / 19
def f4 (W : ℤ) : ℚ := (27 * (W : ℚ)) / 65
def A3 (W : ℤ) (y : ℚ) : ℚ := (27 * y - 9 * (W : ℚ)) / 8
def A4 (W : ℤ) (y : ℚ) : ℚ := (81 * y - 27 * (W : ℚ)) / 16
def FR (W C : ℤ) (r s : ℕ) (y : ℚ) : ℚ :=
  Nat.iterate (A4 W) s (Nat.iterate (A3 W) r y) - (C : ℚ) / 16

def centeredNum (W : ℤ) (r s : ℕ) (Y : ℤ) : ℤ :=
  (3 ^ (4 * s) : ℤ) * ((3 ^ (3 * r) : ℤ) * (1235 * Y - 585 * W) + (8 ^ r : ℤ) * 72 * W)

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

private lemma centered_first_return_rat_eq (W C : ℤ) (r s : ℕ) (Y : ℤ) :
    FR W C r s (Y : ℚ) + (C : ℚ) / 16 - f4 W =
      (centeredNum W r s Y : ℚ) / ((16 ^ s * 8 ^ r * 1235 : ℤ) : ℚ) := by
  rw [centered_first_return_identity]
  dsimp [centeredNum, f3]
  push_cast
  have h81 : (81 : ℚ) ^ s = (3 : ℚ) ^ (4 * s) := by
    rw [show (81 : ℚ) = 3 ^ 4 by norm_num, ← pow_mul]
  have h27 : (27 : ℚ) ^ r = (3 : ℚ) ^ (3 * r) := by
    rw [show (27 : ℚ) = 3 ^ 3 by norm_num, ← pow_mul]
  rw [div_pow, div_pow, h81, h27]
  field_simp
  ring

/-- 1. Recurrent `43`-landing congruence (`2187 ∣ 1040 * Y + 65 * C - 432 * W`):
If `(Y : ℚ) = FR W C r_prev s_prev (Y_prev : ℚ)` with `W ≠ 0`, `1 ≤ v3 W`, `1 ≤ r_prev`,
`1 ≤ s_prev`, then `2187 ∣ (1040 * Y + 65 * C - 432 * W)` (and `7 ≤ v3 (...)` when nonzero). -/
theorem recurrent_return_2187_dvd {W C Y_prev Y : ℤ} (hW : W ≠ 0) (hw : 1 ≤ v3 W)
    {r_prev s_prev : ℕ} (hr : 1 ≤ r_prev) (hs : 1 ≤ s_prev)
    (hFR : (Y : ℚ) = FR W C r_prev s_prev (Y_prev : ℚ)) :
    ((2187 : ℤ) ∣ 1040 * Y + 65 * C - 432 * W) ∧
    (1040 * Y + 65 * C - 432 * W ≠ 0 → 7 ≤ v3 (1040 * Y + 65 * C - 432 * W)) := by
  obtain ⟨W', hW_eq, _⟩ := v3_spec hW
  have hdvd_num : (2187 : ℤ) ∣ centeredNum W r_prev s_prev Y_prev := by
    have h4s : 4 ≤ 4 * s_prev := by omega
    have h3r : 3 ≤ 3 * r_prev := by omega
    have hw2 : 3 ≤ v3 W + 2 := by omega
    have hd1 : (27 : ℤ) ∣ (3 ^ (3 * r_prev) : ℤ) * (1235 * Y_prev - 585 * W) :=
      dvd_mul_of_dvd_left (by simpa using pow_dvd_pow (3 : ℤ) h3r) _
    have hd2 : (27 : ℤ) ∣ (8 ^ r_prev : ℤ) * 72 * W := by
      refine ⟨(8 ^ r_prev : ℤ) * 8 * (3 ^ (v3 W - 1) : ℤ) * W', ?_⟩
      conv_lhs => rw [hW_eq, show v3 W = 1 + (v3 W - 1) by omega, pow_add]
      norm_num
      ring
    have hd_sum : (27 : ℤ) ∣
        ((3 ^ (3 * r_prev) : ℤ) * (1235 * Y_prev - 585 * W) + (8 ^ r_prev : ℤ) * 72 * W) :=
      dvd_add hd1 hd2
    have h81 : (81 : ℤ) ∣ (3 ^ (4 * s_prev) : ℤ) := by
      simpa using pow_dvd_pow (3 : ℤ) h4s
    simpa [centeredNum, show (2187 : ℤ) = 81 * 27 by norm_num] using mul_dvd_mul h81 hd_sum
  have hint_eq : (1040 * Y + 65 * C - 432 * W) * (16 ^ s_prev * 8 ^ r_prev * 1235) =
      1040 * centeredNum W r_prev s_prev Y_prev := by
    have hrat := centered_first_return_rat_eq W C r_prev s_prev Y_prev
    rw [← hFR] at hrat
    have hq : ((1040 * Y + 65 * C - 432 * W : ℤ) : ℚ) *
        ((16 ^ s_prev * 8 ^ r_prev * 1235 : ℤ) : ℚ) =
        ((1040 * centeredNum W r_prev s_prev Y_prev : ℤ) : ℚ) := by
      dsimp [f4] at hrat
      push_cast
      have hden : (16 : ℚ) ^ s_prev * (8 : ℚ) ^ r_prev * 1235 ≠ 0 := by positivity
      field_simp at hrat
      push_cast at hrat
      linarith
    exact_mod_cast hq
  have hdvd_prod : (2187 : ℤ) ∣
      (1040 * Y + 65 * C - 432 * W) * (16 ^ s_prev * 8 ^ r_prev * 1235) := by
    rw [hint_eq]
    exact dvd_mul_of_dvd_right hdvd_num 1040
  have hcop16 : IsCoprime (3 : ℤ) 16 := ⟨-5, 1, by norm_num⟩
  have hcop8 : IsCoprime (3 : ℤ) 8 := ⟨3, -1, by norm_num⟩
  have hcop1235 : IsCoprime (3 : ℤ) 1235 := ⟨412, -1, by norm_num⟩
  have hcop_den : IsCoprime (2187 : ℤ) (16 ^ s_prev * 8 ^ r_prev * 1235) := by
    have h1 : IsCoprime (3 : ℤ) (16 ^ s_prev * 8 ^ r_prev * 1235) :=
      (hcop16.pow_right.mul_right hcop8.pow_right).mul_right hcop1235
    simpa [show (2187 : ℤ) = 3 ^ 7 by norm_num] using h1.pow_left (m := 7)
  have hdvd2187 : (2187 : ℤ) ∣ 1040 * Y + 65 * C - 432 * W :=
    hcop_den.dvd_of_dvd_mul_right hdvd_prod
  refine ⟨hdvd2187, fun hnz => le_v3_of_pow_dvd hnz ?_⟩
  simpa [show (2187 : ℤ) = 3 ^ 7 by norm_num] using hdvd2187

private lemma short_short_cleared_int (W C Y Yt : ℤ) (r s rt st m : ℕ)
    (_hm : 1 ≤ m) (hs : s = st + 3 * m) (hrt : rt = r + 4 * m)
    (hFR : FR W C r s (Y : ℚ) = FR W C rt st (Yt : ℚ)) :
    1235 * (3 ^ (3 * rt) : ℤ) * (Y - Yt) =
      -72 * W * (2 ^ (3 * r) : ℤ) * ((3 ^ (12 * m) : ℤ) - (2 ^ (12 * m) : ℤ)) := by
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
        ((27 / 8 : ℚ) ^ rt * ((Yt : ℚ) - f3 W) + 72 * (W : ℚ) / 1235) := by linarith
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
    rw [div_pow]; field_simp
  have hpow2 : (2 : ℚ) ^ (3 * rt) = (2 : ℚ) ^ (3 * r) * (2 : ℚ) ^ (12 * m) := by
    rw [hrt, mul_add, pow_add, show 3 * (4 * m) = 12 * m by omega]
  rw [h27_eq, h32_eq] at heq3
  have h3ne : (3 : ℚ) ^ (3 * rt) ≠ 0 := by positivity
  have h2ne1 : (2 : ℚ) ^ (3 * rt) ≠ 0 := by positivity
  have h2ne2 : (2 : ℚ) ^ (12 * m) ≠ 0 := by positivity
  field_simp at heq3
  rw [hpow2] at heq3
  have heq4 : (3 ^ (3 * rt) * ((Y : ℚ) - (Yt : ℚ)) * 1235) * (2 : ℚ) ^ (12 * m) =
      (-(72 * (W : ℚ) * ((3 : ℚ) ^ (12 * m) - (2 : ℚ) ^ (12 * m)) * (2 : ℚ) ^ (3 * r))) *
        (2 : ℚ) ^ (12 * m) := by linarith
  have heq5 := mul_right_cancel₀ h2ne2 heq4
  have hq : ((1235 * (3 ^ (3 * rt) : ℤ) * (Y - Yt) : ℤ) : ℚ) =
      ((-72 * W * (2 ^ (3 * r) : ℤ) * ((3 ^ (12 * m) : ℤ) - (2 ^ (12 * m) : ℤ)) : ℤ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast hq

/-- 2. Recurrent Short-vs-Short Collision Theorem (`v3 W ≥ 20`):
If both `Y` and `Yt` satisfy `2187 ∣ 1040 * Y + 65 * C - 432 * W` and collide under
`s = st + 3 * m`, `rt = r + 4 * m` (`1 ≤ m`, `1 ≤ r`), then `2187 ∣ (Y - Yt)`,
`3 ^ (3 * rt + 5) ∣ W`, and (for `W ≠ 0`) `3 * rt + 5 ≤ v3 W` and `20 ≤ v3 W`. -/
theorem short_short_recurrent_w_ge_20 {W C Y Yt : ℤ} {r s rt st m : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : s = st + 3 * m) (hrt : rt = r + 4 * m)
    (h1 : (2187 : ℤ) ∣ 1040 * Y + 65 * C - 432 * W)
    (h2 : (2187 : ℤ) ∣ 1040 * Yt + 65 * C - 432 * W)
    (hFR : FR W C r s (Y : ℚ) = FR W C rt st (Yt : ℚ)) :
    ((2187 : ℤ) ∣ Y - Yt) ∧
    ((3 ^ (3 * rt + 5) : ℤ) ∣ W) ∧
    (W ≠ 0 → 3 * rt + 5 ≤ v3 W ∧ 20 ≤ v3 W) := by
  have hdvd_diff : (2187 : ℤ) ∣ Y - Yt := by
    have hsub : (2187 : ℤ) ∣ 1040 * (Y - Yt) := by
      have : 1040 * (Y - Yt) = (1040 * Y + 65 * C - 432 * W) - (1040 * Yt + 65 * C - 432 * W) := by
        ring
      rw [this]
      exact dvd_sub h1 h2
    have h3_1040 : IsCoprime (3 : ℤ) 1040 := ⟨347, -1, by norm_num⟩
    have hcop : IsCoprime (2187 : ℤ) 1040 := by
      simpa [show (2187 : ℤ) = 3 ^ 7 by norm_num] using h3_1040.pow_left (m := 7)
    exact hcop.dvd_of_dvd_mul_left hsub
  have hint := short_short_cleared_int W C Y Yt r s rt st m hm hs hrt hFR
  have hlhs : (3 ^ (3 * rt + 7) : ℤ) ∣ 1235 * (3 ^ (3 * rt) : ℤ) * (Y - Yt) := by
    rcases hdvd_diff with ⟨k, hk⟩
    refine ⟨1235 * k, ?_⟩
    rw [hk, show 3 * rt + 7 = 3 * rt + 7 by rfl, pow_add]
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
  have hcop : IsCoprime ((3 ^ (3 * rt + 7) : ℤ))
      ((2 ^ (3 * r) : ℤ) * ((3 ^ (12 * m) : ℤ) - (2 ^ (12 * m) : ℤ))) :=
    (hcop_2r.mul_right hcop_diff).pow_left
  have hlhs' : (3 ^ (3 * rt + 7) : ℤ) ∣
      ((2 ^ (3 * r) : ℤ) * ((3 ^ (12 * m) : ℤ) - (2 ^ (12 * m) : ℤ))) * (-72 * W) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hlhs
  have hdvd_72W : (3 ^ (3 * rt + 7) : ℤ) ∣ 72 * W := by
    simpa using dvd_neg.mpr (hcop.dvd_of_dvd_mul_left hlhs')
  have hdvd_W : (3 ^ (3 * rt + 5) : ℤ) ∣ W := by
    have h9 : (3 ^ (3 * rt + 7) : ℤ) ∣ 9 * (8 * W) := by
      simpa [show (72 : ℤ) * W = 9 * (8 * W) by ring] using hdvd_72W
    rcases h9 with ⟨k, hk⟩
    have h8W : (3 ^ (3 * rt + 5) : ℤ) ∣ 8 * W := by
      refine ⟨k, ?_⟩
      rw [show 3 * rt + 7 = 2 + (3 * rt + 5) by omega, pow_add] at hk
      norm_num at hk
      linarith
    have h38 : IsCoprime (3 : ℤ) 8 := ⟨3, -1, by norm_num⟩
    have hcop8 : IsCoprime ((3 ^ (3 * rt + 5) : ℤ)) (8 : ℤ) := h38.pow_left
    exact hcop8.dvd_of_dvd_mul_left h8W
  refine ⟨hdvd_diff, hdvd_W, fun hW => ?_⟩
  have hv := le_v3_of_pow_dvd hW hdvd_W
  refine ⟨hv, ?_⟩
  omega

end RecurrentCollision
