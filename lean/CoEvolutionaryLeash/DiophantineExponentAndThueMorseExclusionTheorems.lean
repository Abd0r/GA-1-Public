import Mathlib

/-!
# GA-1 Diophantine-Exponent Theorem & Thue–Morse Height-1 Padé Exclusion (Module #61)

100% elementary, zero-`sorry`, zero-logarithm, zero-Subspace-Theorem Lean 4 formalization of
Round 22's two zero-entropy (`h = 0`) breakthroughs:

1. **Section 1 — Breakthrough B: Unified Adamczewski–Bugeaud Diophantine-Exponent Theorem
   (`dio(ε) > log₂ 3`):**
   - `shifted_repetition_seed_lower_bound_nat` & `shifted_repetition_seed_lower_bound`:
     For any positive `3/2`-orbit (`2 * y (t + 1) = 3 * y t + ε t`, `ε t ≤ 1`, `1 ≤ y 0`) and
     any shifted repetition `∀ j < L, ε (t₀ + p + j) = ε (t₀ + j)` (`1 ≤ p`):
     `2 ^ (t₀ + p + L) ≤ 3 ^ (t₀ + p) * (y 0 + 1)`, i.e.,
     `(2 : ℝ) ^ L ≤ (3 / 2 : ℝ) ^ (t₀ + p) * ((y 0 : ℝ) + 1)`.
   - `diophantine_exponent_gt_log2_three_no_positive_orbit`:
     Zero-log unified exclusion: if `1 ≤ b`, `3 ^ b < 2 ^ a` (i.e. `a / b > log₂ 3`), and
     there exist shifted repetitions with `t₀ + p` arbitrarily large and
     `a * (t₀ + p) ≤ b * (t₀ + p + L)`, then NO positive `3/2`-orbit exists.
   - `prefix_repetition_gt_log2_three_no_positive_orbit`: `t₀ = 0` specialization.
   - **Concrete Instantiation 1 — Thue–Morse (`dio ≥ 5 / 3 > log₂ 3`, `3 ^ 3 = 27 < 32 = 2 ^ 5`):**
     `thueMorse_gap_word_dio_ge_five_thirds` and `thueMorse_gap_no_positive_orbit` for all `K ≥ 1`.
   - **Concrete Instantiation 2 — Tribonacci (`dio > 2 > log₂ 3`, `3 ^ 1 = 3 < 4 = 2 ^ 2`):**
     `tribWord_prefix_square`, `tribWord_prefix_gt_two`, `tribGap_word_dio_ge_two`, and
     `tribGap_no_positive_orbit` for every positive gap coding `g : Fin 3 → ℕ`.

2. **Section 2 — Breakthrough A: Height-1 Sub-Diagonal Padé Exclusion of Thue–Morse for ALL
   `K ≥ 1` and ALL `ℤ_{(2)}`-Rational Orbits:**
   - `tmProd_eq_tmPoly`: `∏ j ∈ Finset.range n, (1 - x ^ (2 ^ j)) = ∑ i ∈ Finset.range (2 ^ n), (-1) ^ (tmBit i) * x ^ i`.
   - `tmProd_pade_identity`: exact height-1 sub-diagonal Padé identity at `m = n + 2`,
     `(1 + x ^ (2 ^ n)) * tmProd (n + 2) x - tmProd n x = tmProd n x * x ^ (2 ^ (n + 1)) * (-2 + x ^ (2 ^ (n + 1)))`.
   - `tmGap_pair_sum_identity`: exact finite reduction of the Thue–Morse `{K, K + 1}` gap-word
     partial sum at `r = 2 * K + 1`, `w = (2 / 3) ^ r` to `tmProd m w`.
   - `thueMorse_product_2adic_irrational`: unconditional 2-adic irrationality of
     `∏_{j=0}^∞ (1 - w ^ (2 ^ j))` at `w = (2 / 3) ^ r` for every `r ≥ 1` (zero logarithms,
     pure `(4 / 3) ^ (r * 2 ^ n)` contradiction).
   - `thueMorse_gap_no_rational_orbit`: unconditional exclusion of `tmGapEps K` from ALL
     `ℤ_{(2)}`-rational orbits (`Odd q`) for EVERY `K ≥ 1`.
-/

namespace DiophantineExponentAndThueMorseExclusion

open scoped BigOperators

/-! ## Section 1: Breakthrough B — Unified Diophantine-Exponent Theorem -/

private lemma orbit_strictMono_and_pos {y ε : ℕ → ℕ}
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0) :
    (∀ t, 1 ≤ y t) ∧ (∀ t, y t < y (t + 1)) := by
  have hpos : ∀ t, 1 ≤ y t := by
    intro t
    induction t with
    | zero => exact hy0
    | succ t ih =>
      have h := hrec t
      omega
  refine ⟨hpos, fun t => ?_⟩
  have h := hrec t
  have hp := hpos t
  omega

private lemma orbit_lt_add_of_pos {y ε : ℕ → ℕ}
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0) {t₀ p : ℕ} (hp : 1 ≤ p) :
    y t₀ < y (t₀ + p) := by
  have hstep := (orbit_strictMono_and_pos hrec hy0).2
  induction p with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => simpa using hstep t₀
    | succ p' =>
      have h1 : y t₀ < y (t₀ + (p' + 1)) := ih (by omega)
      have h2 : y (t₀ + (p' + 1)) < y (t₀ + (p' + 1) + 1) := hstep (t₀ + (p' + 1))
      simpa [Nat.add_assoc] using lt_trans h1 h2

private lemma orbit_diff_pow_identity {y ε : ℕ → ℕ}
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0) {t₀ p L : ℕ} (hp : 1 ≤ p)
    (hrep : ∀ j < L, ε (t₀ + p + j) = ε (t₀ + j)) :
    ∀ k ≤ L, 2 ^ k * (y (t₀ + p + k) - y (t₀ + k)) = 3 ^ k * (y (t₀ + p) - y t₀) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkL : k < L := by omega
    have hlt1 : y (t₀ + k) < y (t₀ + k + p) := orbit_lt_add_of_pos hrec hy0 hp
    have hlt1' : y (t₀ + k) < y (t₀ + p + k) := by
      simpa [Nat.add_assoc, Nat.add_comm p k] using hlt1
    have hlt2 : y (t₀ + (k + 1)) < y (t₀ + (k + 1) + p) := orbit_lt_add_of_pos hrec hy0 hp
    have hlt2' : y (t₀ + (k + 1)) < y (t₀ + p + (k + 1)) := by
      simpa [Nat.add_assoc, Nat.add_comm p (k + 1)] using hlt2
    have hr1 : 2 * y (t₀ + p + (k + 1)) = 3 * y (t₀ + p + k) + ε (t₀ + p + k) := by
      simpa [Nat.add_assoc] using hrec (t₀ + p + k)
    have hr2 : 2 * y (t₀ + (k + 1)) = 3 * y (t₀ + k) + ε (t₀ + k) := by
      simpa [Nat.add_assoc] using hrec (t₀ + k)
    have heps_eq : ε (t₀ + p + k) = ε (t₀ + k) := hrep k hkL
    have hstep : 2 * (y (t₀ + p + (k + 1)) - y (t₀ + (k + 1))) =
        3 * (y (t₀ + p + k) - y (t₀ + k)) := by
      omega
    calc
      2 ^ (k + 1) * (y (t₀ + p + (k + 1)) - y (t₀ + (k + 1)))
          = 2 ^ k * (2 * (y (t₀ + p + (k + 1)) - y (t₀ + (k + 1)))) := by ring
      _ = 2 ^ k * (3 * (y (t₀ + p + k) - y (t₀ + k))) := by rw [hstep]
      _ = 3 * (2 ^ k * (y (t₀ + p + k) - y (t₀ + k))) := by ring
      _ = 3 * (3 ^ k * (y (t₀ + p) - y t₀)) := by rw [ih (by omega)]
      _ = 3 ^ (k + 1) * (y (t₀ + p) - y t₀) := by ring

private lemma orbit_upper_bound_nat {y ε : ℕ → ℕ}
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1) :
    ∀ t, 2 ^ t * (y t + 1) ≤ 3 ^ t * (y 0 + 1) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : 2 * (y (t + 1) + 1) ≤ 3 * (y t + 1) := by
      have hr := hrec t
      have he := heps t
      omega
    calc
      2 ^ (t + 1) * (y (t + 1) + 1)
          = 2 ^ t * (2 * (y (t + 1) + 1)) := by ring
      _ ≤ 2 ^ t * (3 * (y t + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 3 * (2 ^ t * (y t + 1)) := by ring
      _ ≤ 3 * (3 ^ t * (y 0 + 1)) := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (t + 1) * (y 0 + 1) := by ring

/-- **Shifted-Repetition Seed Lower Bound (Exact `ℕ` Form):**
For any positive `3/2`-orbit and any shifted repetition `∀ j < L, ε (t₀ + p + j) = ε (t₀ + j)`
with `1 ≤ p`, we have `2 ^ (t₀ + p + L) ≤ 3 ^ (t₀ + p) * (y 0 + 1)`. -/
theorem shifted_repetition_seed_lower_bound_nat {y ε : ℕ → ℕ}
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    {t₀ p L : ℕ} (hp : 1 ≤ p)
    (hrep : ∀ j < L, ε (t₀ + p + j) = ε (t₀ + j)) :
    2 ^ (t₀ + p + L) ≤ 3 ^ (t₀ + p) * (y 0 + 1) := by
  have hid := orbit_diff_pow_identity hrec hy0 hp hrep L le_rfl
  have hcop : Nat.Coprime (2 ^ L) (3 ^ L) :=
    Nat.Coprime.pow L L (by decide : Nat.Coprime 2 3)
  have hdvd : 2 ^ L ∣ y (t₀ + p) - y t₀ := by
    have h1 : 2 ^ L ∣ 3 ^ L * (y (t₀ + p) - y t₀) := ⟨y (t₀ + p + L) - y (t₀ + L), hid.symm⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hdiff_pos : 0 < y (t₀ + p) - y t₀ :=
    Nat.sub_pos_of_lt (orbit_lt_add_of_pos hrec hy0 hp)
  have h2L_le_diff : 2 ^ L ≤ y (t₀ + p) - y t₀ := Nat.le_of_dvd hdiff_pos hdvd
  have h2L_le_y : 2 ^ L ≤ y (t₀ + p) + 1 := by omega
  have hub := orbit_upper_bound_nat hrec heps (t₀ + p)
  calc
    2 ^ (t₀ + p + L) = 2 ^ (t₀ + p) * 2 ^ L := by rw [pow_add]
    _ ≤ 2 ^ (t₀ + p) * (y (t₀ + p) + 1) := Nat.mul_le_mul_left _ h2L_le_y
    _ ≤ 3 ^ (t₀ + p) * (y 0 + 1) := hub

/-- **Shifted-Repetition Seed Lower Bound (`ℝ` Form):**
`(2 : ℝ) ^ L ≤ (3 / 2 : ℝ) ^ (t₀ + p) * ((y 0 : ℝ) + 1)`. -/
theorem shifted_repetition_seed_lower_bound {y ε : ℕ → ℕ}
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    {t₀ p L : ℕ} (hp : 1 ≤ p)
    (hrep : ∀ j < L, ε (t₀ + p + j) = ε (t₀ + j)) :
    (2 : ℝ) ^ L ≤ (3 / 2 : ℝ) ^ (t₀ + p) * ((y 0 : ℝ) + 1) := by
  have hnat := shifted_repetition_seed_lower_bound_nat hrec heps hy0 hp hrep
  have hreal : (2 : ℝ) ^ (t₀ + p) * (2 : ℝ) ^ L ≤
      (3 : ℝ) ^ (t₀ + p) * ((y 0 : ℝ) + 1) := by
    have hcast : ((2 ^ (t₀ + p + L) : ℕ) : ℝ) ≤ ((3 ^ (t₀ + p) * (y 0 + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [pow_add] using hcast
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (t₀ + p) := by positivity
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h2pos]
  linarith

private lemma nat_exp_beats_const {A B C : ℕ} (hB : 1 ≤ B) (hBA : B < A) :
    ∃ N : ℕ, ∀ n ≥ N, B ^ n * C < A ^ n := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hBA_real : (B : ℝ) < (A : ℝ) := by exact_mod_cast hBA
  have hδ : (0 : ℝ) < (A : ℝ) / (B : ℝ) - 1 := by
    rw [sub_pos, one_lt_div hBpos]
    exact hBA_real
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / ((A : ℝ) / (B : ℝ) - 1))
  refine ⟨N, fun n hn => ?_⟩
  have hn_real : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC_lt : (C : ℝ) < (n : ℝ) * ((A : ℝ) / (B : ℝ) - 1) := by
    have h1 : (C : ℝ) < (N : ℝ) * ((A : ℝ) / (B : ℝ) - 1) := (div_lt_iff₀ hδ).mp hN
    have h2 : (N : ℝ) * ((A : ℝ) / (B : ℝ) - 1) ≤ (n : ℝ) * ((A : ℝ) / (B : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hn_real (le_of_lt hδ)
    exact lt_of_lt_of_le h1 h2
  have hbern : 1 + (n : ℝ) * ((A : ℝ) / (B : ℝ) - 1) ≤ (1 + ((A : ℝ) / (B : ℝ) - 1)) ^ n :=
    one_add_mul_le_pow (by linarith) n
  have hpow : (C : ℝ) < ((A : ℝ) / (B : ℝ)) ^ n := by
    have h1 : 1 + ((A : ℝ) / (B : ℝ) - 1) = (A : ℝ) / (B : ℝ) := by ring
    rw [h1] at hbern
    linarith
  rw [div_pow, lt_div_iff₀ (pow_pos hBpos n)] at hpow
  have hpow' : ((B ^ n * C : ℕ) : ℝ) < ((A ^ n : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hpow'

/-- **Unified Adamczewski–Bugeaud Diophantine-Exponent Theorem (`dio(ε) > log₂ 3`, Zero-Log Form):**
If `1 ≤ b`, `3 ^ b < 2 ^ a` (equivalently `a / b > log₂ 3`), and for arbitrarily large `N` there
exists a shifted repetition `∀ j < L, ε (t₀ + p + j) = ε (t₀ + j)` with `1 ≤ p`, `N ≤ t₀ + p`,
and `a * (t₀ + p) ≤ b * (t₀ + p + L)`, then NO positive `3/2`-orbit with itinerary `ε` exists. -/
theorem diophantine_exponent_gt_log2_three_no_positive_orbit {y ε : ℕ → ℕ}
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    {a b : ℕ} (hb : 1 ≤ b) (hlog : 3 ^ b < 2 ^ a)
    (hdio : ∀ N : ℕ, ∃ t₀ p L : ℕ,
      1 ≤ p ∧ N ≤ t₀ + p ∧ a * (t₀ + p) ≤ b * (t₀ + p + L) ∧
      ∀ j < L, ε (t₀ + p + j) = ε (t₀ + j)) :
    False := by
  have _ := hb
  have h3b_pos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by omega)
  obtain ⟨N, hN⟩ := nat_exp_beats_const (A := 2 ^ a) (B := 3 ^ b) (C := (y 0 + 1) ^ b) h3b_pos hlog
  obtain ⟨t₀, p, L, hp, hNp, hab, hrep⟩ := hdio N
  have hbase := shifted_repetition_seed_lower_bound_nat hrec heps hy0 hp hrep
  have hpow_b : (2 ^ (t₀ + p + L)) ^ b ≤ (3 ^ (t₀ + p) * (y 0 + 1)) ^ b :=
    Nat.pow_le_pow_left hbase b
  have hleft : (2 ^ a) ^ (t₀ + p) ≤ (2 ^ (t₀ + p + L)) ^ b := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (t₀ + p + L) b]
    exact Nat.pow_le_pow_right (by omega) hab
  have hright : (3 ^ (t₀ + p) * (y 0 + 1)) ^ b = (3 ^ b) ^ (t₀ + p) * (y 0 + 1) ^ b := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (t₀ + p) b]
  have hcontra : (2 ^ a) ^ (t₀ + p) ≤ (3 ^ b) ^ (t₀ + p) * (y 0 + 1) ^ b := by
    linarith [le_trans hleft hpow_b, hright]
  have hstrict := hN (t₀ + p) hNp
  omega

/-- **Prefix-Repetition Corollary (`t₀ = 0`):**
If `1 ≤ b`, `3 ^ b < 2 ^ a`, and for arbitrarily large `N` there exist `p ≥ max 1 N` and `L`
with `a * p ≤ b * (p + L)` and `∀ j < L, ε (p + j) = ε j`, then NO positive `3/2`-orbit exists. -/
theorem prefix_repetition_gt_log2_three_no_positive_orbit {y ε : ℕ → ℕ}
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    {a b : ℕ} (hb : 1 ≤ b) (hlog : 3 ^ b < 2 ^ a)
    (hdio : ∀ N : ℕ, ∃ p L : ℕ,
      1 ≤ p ∧ N ≤ p ∧ a * p ≤ b * (p + L) ∧
      ∀ j < L, ε (p + j) = ε j) :
    False := by
  refine diophantine_exponent_gt_log2_three_no_positive_orbit hrec heps hy0 hb hlog ?_
  intro N
  obtain ⟨p, L, hp, hNp, hab, hrep⟩ := hdio N
  exact ⟨0, p, L, hp, by simpa using hNp, by simpa using hab, fun j hj => by simpa using hrep j hj⟩

/-! ### Concrete Instantiation 1: Thue–Morse (`dio ≥ 5 / 3 > log₂ 3`) -/

/-- The Thue–Morse word `tmBit n ∈ {0, 1}` (binary digit-sum parity). -/
def tmBit : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then tmBit ((n + 1) / 2)
    else 1 - tmBit ((n + 1) / 2)

/-- Every Thue–Morse bit is `0` or `1`. -/
theorem tmBit_le_one (n : ℕ) : tmBit n ≤ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [tmBit]
    | succ m =>
      unfold tmBit
      split_ifs
      · exact ih ((m + 1) / 2) (by omega)
      · have h := ih ((m + 1) / 2) (by omega)
        omega

/-- `tmBit 0 = 0`. -/
theorem tmBit_zero : tmBit 0 = 0 := by rw [tmBit]

/-- `tmBit (2 * n) = tmBit n`. -/
theorem tmBit_two_mul (n : ℕ) : tmBit (2 * n) = tmBit n := by
  cases n with
  | zero => simp [tmBit_zero]
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1]
    conv_lhs => rw [tmBit]
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    simp [hmod, hdiv]

/-- `tmBit (2 * n + 1) = 1 - tmBit n`. -/
theorem tmBit_two_mul_add_one (n : ℕ) : tmBit (2 * n + 1) = 1 - tmBit n := by
  conv_lhs => rw [tmBit]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hdiv]

/-- Every aligned pair `(2 * i, 2 * i + 1)` has sum `1`. -/
theorem tmBit_pair_sum (i : ℕ) : tmBit (2 * i) + tmBit (2 * i + 1) = 1 := by
  rw [tmBit_two_mul, tmBit_two_mul_add_one]
  have h := tmBit_le_one i
  omega

/-- Block symmetry of the Thue–Morse word: for `j < 2 ^ m`,
`tmBit (k * 2 ^ m + j) = (tmBit k + tmBit j) % 2`. -/
theorem tmBit_mul_two_pow_add (m k : ℕ) :
    ∀ j < 2 ^ m, tmBit (k * 2 ^ m + j) = (tmBit k + tmBit j) % 2 := by
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hk := tmBit_le_one k
    simp [tmBit]
    omega
  | succ m ih =>
    intro j hj
    have hq : j / 2 < 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have hsplit : k * 2 ^ (m + 1) + j = 2 * (k * 2 ^ m + j / 2) + j % 2 := by
      have h2 : k * 2 ^ (m + 1) = 2 * (k * 2 ^ m) := by ring
      omega
    have hj_split : j = 2 * (j / 2) + j % 2 := by omega
    by_cases hpar : j % 2 = 0
    · rw [hsplit, hpar, Nat.add_zero, tmBit_two_mul, ih (j / 2) hq]
      have hj_eq : j = 2 * (j / 2) := by omega
      conv_rhs => rw [hj_eq, tmBit_two_mul]
    · have hpar1 : j % 2 = 1 := by omega
      rw [hsplit, hpar1, tmBit_two_mul_add_one, ih (j / 2) hq]
      have hj_eq : j = 2 * (j / 2) + 1 := by omega
      conv_rhs => rw [hj_eq, tmBit_two_mul_add_one]
      have hk := tmBit_le_one k
      have hq1 := tmBit_le_one (j / 2)
      omega

/-- Thue–Morse `5/3` prefix repetition: for every `m : ℕ` and `j < 2 * 2 ^ m`,
`tmBit (3 * 2 ^ m + j) = tmBit j`. -/
theorem tmBit_prefix_five_thirds (m j : ℕ) (hj : j < 2 * 2 ^ m) :
    tmBit (3 * 2 ^ m + j) = tmBit j := by
  have htm1 : tmBit 1 = 1 := by simpa [tmBit_zero] using tmBit_two_mul_add_one 0
  have htm3 : tmBit 3 = 0 := by simpa [htm1] using tmBit_two_mul_add_one 1
  have htm4 : tmBit 4 = 1 := by
    have h2 : tmBit 2 = 1 := by simpa [htm1] using tmBit_two_mul 1
    simpa [h2] using tmBit_two_mul 2
  by_cases hlt : j < 2 ^ m
  · rw [tmBit_mul_two_pow_add m 3 j hlt, htm3]
    have hj1 := tmBit_le_one j
    omega
  · have hj' : j - 2 ^ m < 2 ^ m := by omega
    have h1 : 3 * 2 ^ m + j = 4 * 2 ^ m + (j - 2 ^ m) := by omega
    have h2 : j = 1 * 2 ^ m + (j - 2 ^ m) := by omega
    rw [h1, tmBit_mul_two_pow_add m 4 (j - 2 ^ m) hj', htm4]
    conv_rhs => rw [h2, tmBit_mul_two_pow_add m 1 (j - 2 ^ m) hj', htm1]

/-- Cumulative hit times `tmGapT K n` of the Thue–Morse `{K, K + 1}` gap word. -/
def tmGapT (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tmGapT K n + K + tmBit n

/-- Binary itinerary `tmGapEps K t ∈ {0, 1}` of the Thue–Morse `{K, K + 1}` gap word. -/
def tmGapEps (K : ℕ) (t : ℕ) : ℕ :=
  if ∃ n < t + 1, tmGapT K n = t then 1 else 0

/-- `tmGapEps K t ≤ 1`. -/
theorem tmGapEps_le_one (K t : ℕ) : tmGapEps K t ≤ 1 := by
  unfold tmGapEps
  split_ifs <;> omega

/-- Even-index closed form: `tmGapT K (2 * i) = (2 * K + 1) * i`. -/
theorem tmGapT_even (K i : ℕ) : tmGapT K (2 * i) = (2 * K + 1) * i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
    rw [h1, tmGapT, tmGapT, ih]
    have hpair := tmBit_pair_sum i
    linarith

/-- Odd-index closed form: `tmGapT K (2 * i + 1) = (2 * K + 1) * i + K + tmBit i`. -/
theorem tmGapT_odd (K i : ℕ) : tmGapT K (2 * i + 1) = (2 * K + 1) * i + K + tmBit i := by
  rw [tmGapT, tmGapT_even, tmBit_two_mul]

private lemma tmGapT_strictMono {K : ℕ} (hK : 1 ≤ K) : StrictMono (tmGapT K) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  simp only [tmGapT]
  omega

private lemma tmGapT_ge_self {K : ℕ} (hK : 1 ≤ K) (n : ℕ) : n ≤ tmGapT K n := by
  induction n with
  | zero => simp [tmGapT]
  | succ n ih =>
    simp only [tmGapT]
    omega

private lemma tmGapEps_eq_one_iff {K : ℕ} (hK : 1 ≤ K) (t : ℕ) :
    tmGapEps K t = 1 ↔ ∃ n, tmGapT K n = t := by
  unfold tmGapEps
  constructor
  · intro h
    simp at h
    obtain ⟨n, _, hn⟩ := h
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    have hle := tmGapT_ge_self hK n
    simp
    exact ⟨n, by omega, hn⟩

private lemma tmGapT_shift_five_thirds (K m : ℕ) :
    ∀ n ≤ 2 * 2 ^ m, tmGapT K (3 * 2 ^ m + n) = tmGapT K (3 * 2 ^ m) + tmGapT K n := by
  intro n hn
  induction n with
  | zero => simp [tmGapT]
  | succ n ih =>
    have h1 : 3 * 2 ^ m + (n + 1) = (3 * 2 ^ m + n) + 1 := by omega
    rw [h1, tmGapT, tmGapT, ih (by omega), tmBit_prefix_five_thirds m n (by omega)]
    omega

/-- **Thue–Morse `{K, K + 1}` Gap Word Has Diophantine Exponent `≥ 5 / 3`:**
For every `K ≥ 1` and `m ≥ 1`, setting `p = tmGapT K (3 * 2 ^ m)` and `L = tmGapT K (2 * 2 ^ m)`,
we have `1 ≤ p`, `5 * p = 3 * (p + L)`, and `∀ j < L, tmGapEps K (p + j) = tmGapEps K j`. -/
theorem thueMorse_gap_word_dio_ge_five_thirds {K m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) :
    let p := tmGapT K (3 * 2 ^ m)
    let L := tmGapT K (2 * 2 ^ m)
    1 ≤ p ∧ 5 * p = 3 * (p + L) ∧ ∀ j < L, tmGapEps K (p + j) = tmGapEps K j := by
  intro p L
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    ring
  have hp_val : p = (2 * K + 1) * (3 * 2 ^ (m - 1)) := by
    show tmGapT K (3 * 2 ^ m) = _
    have h3 : 3 * 2 ^ m = 2 * (3 * 2 ^ (m - 1)) := by omega
    rw [h3, tmGapT_even]
  have hL_val : L = (2 * K + 1) * (2 * 2 ^ (m - 1)) := by
    show tmGapT K (2 * 2 ^ m) = _
    have h2 : 2 * 2 ^ m = 2 * (2 * 2 ^ (m - 1)) := by omega
    rw [h2, tmGapT_even]
  have hp_pos : 1 ≤ p := by
    rw [hp_val]
    have hpow : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hratio : 5 * p = 3 * (p + L) := by
    rw [hp_val, hL_val]
    ring
  refine ⟨hp_pos, hratio, fun j hj => ?_⟩
  have hsm := tmGapT_strictMono hK
  have hiff : (∃ n, tmGapT K n = p + j) ↔ (∃ n, tmGapT K n = j) := by
    constructor
    · rintro ⟨n', hn'⟩
      have hge : 3 * 2 ^ m ≤ n' := by
        by_contra hlt
        push Not at hlt
        have := hsm hlt
        change tmGapT K n' < p at this
        omega
      have hlt_top : n' < 3 * 2 ^ m + 2 * 2 ^ m := by
        by_contra hge_top
        push Not at hge_top
        have htop : tmGapT K (3 * 2 ^ m + 2 * 2 ^ m) = p + L :=
          tmGapT_shift_five_thirds K m (2 * 2 ^ m) le_rfl
        have := hsm.monotone hge_top
        omega
      refine ⟨n' - 3 * 2 ^ m, ?_⟩
      have hsub := tmGapT_shift_five_thirds K m (n' - 3 * 2 ^ m) (by omega)
      have heq : 3 * 2 ^ m + (n' - 3 * 2 ^ m) = n' := by omega
      rw [heq] at hsub
      change tmGapT K n' = p + tmGapT K (n' - 3 * 2 ^ m) at hsub
      omega
    · rintro ⟨n, hn⟩
      have hn_lt : n < 2 * 2 ^ m := by
        by_contra hge
        push Not at hge
        have := hsm.monotone hge
        change L ≤ tmGapT K n at this
        omega
      refine ⟨3 * 2 ^ m + n, ?_⟩
      rw [tmGapT_shift_five_thirds K m n (by omega)]
      change p + tmGapT K n = p + j
      omega
  have h1 := tmGapEps_eq_one_iff hK (p + j)
  have h2 := tmGapEps_eq_one_iff hK j
  have hle1 := tmGapEps_le_one K (p + j)
  have hle2 := tmGapEps_le_one K j
  by_cases hx : ∃ n, tmGapT K n = j
  · rw [h1.mpr (hiff.mpr hx), h2.mpr hx]
  · have hx' : ¬ ∃ n, tmGapT K n = p + j := fun h => hx (hiff.mp h)
    have hne1 : tmGapEps K (p + j) ≠ 1 := fun h => hx' (h1.mp h)
    have hne2 : tmGapEps K j ≠ 1 := fun h => hx (h2.mp h)
    omega

/-- **Unconditional Exclusion of Thue–Morse `{K, K + 1}` Gap Words from Positive `3/2`-Orbits:**
Immediate corollary of `prefix_repetition_gt_log2_three_no_positive_orbit` with `a = 5, b = 3`
(`3 ^ 3 = 27 < 32 = 2 ^ 5`). -/
theorem thueMorse_gap_no_positive_orbit {K : ℕ} (hK : 1 ≤ K) {y : ℕ → ℕ}
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + tmGapEps K t)
    (hy0 : 1 ≤ y 0) :
    False := by
  refine prefix_repetition_gt_log2_three_no_positive_orbit hrec (tmGapEps_le_one K) hy0
    (a := 5) (b := 3) (by omega) (by decide : 3 ^ 3 < 2 ^ 5) ?_
  intro N
  let m := N + 1
  have hm : 1 ≤ m := by omega
  obtain ⟨hp_pos, hratio, hrep⟩ := thueMorse_gap_word_dio_ge_five_thirds (K := K) (m := m) hK hm
  refine ⟨tmGapT K (3 * 2 ^ m), tmGapT K (2 * 2 ^ m), hp_pos, ?_, by omega, hrep⟩
  have h1 : 3 * 2 ^ m ≤ tmGapT K (3 * 2 ^ m) := tmGapT_ge_self hK (3 * 2 ^ m)
  have h2 : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
  omega

/-! ### Concrete Instantiation 2: Tribonacci (`dio ≥ 2 > log₂ 3`) -/

/-- Tribonacci prefix words `W_0 = [0]`, `W_1 = [0, 1]`, `W_2 = [0, 1, 0, 2]`,
`W_{n+3} = W_{n+2} ++ W_{n+1} ++ W_n`. -/
def tribPrefix : ℕ → List (Fin 3)
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 0, 2]
  | n + 3 => tribPrefix (n + 2) ++ tribPrefix (n + 1) ++ tribPrefix n

private lemma tribPrefix_length_gt (n : ℕ) : n < (tribPrefix n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      simp only [tribPrefix, List.length_append]
      have h2 := ih (m + 2) (by omega)
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      omega

private lemma tribPrefix_isPrefix_succ (n : ℕ) : tribPrefix n <+: tribPrefix (n + 1) := by
  match n with
  | 0 => exact ⟨[1], rfl⟩
  | 1 => exact ⟨[0, 2], rfl⟩
  | 2 => exact ⟨[0, 1, 0], rfl⟩
  | m + 3 =>
    simp only [tribPrefix]
    exact ⟨tribPrefix (m + 2) ++ tribPrefix (m + 1), by simp [List.append_assoc]⟩

private lemma tribPrefix_isPrefix_of_le {m n : ℕ} (h : m ≤ n) :
    tribPrefix m <+: tribPrefix n := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step k _ ih => exact ih.trans (tribPrefix_isPrefix_succ k)

/-- The infinite Tribonacci word `tribWord : ℕ → Fin 3`. -/
def tribWord (i : ℕ) : Fin 3 :=
  (tribPrefix i)[i]'(tribPrefix_length_gt i)

private lemma tribPrefix_getElem_eq_tribWord {n i : ℕ} (hi : i < (tribPrefix n).length) :
    (tribPrefix n)[i]'hi = tribWord i := by
  unfold tribWord
  rcases le_total n i with hni | hin
  · have hpref := tribPrefix_isPrefix_of_le hni
    exact hpref.getElem hi
  · have hpref := tribPrefix_isPrefix_of_le hin
    exact (hpref.getElem (tribPrefix_length_gt i)).symm

/-- **Tribonacci Prefix Square Property (`dio ≥ 2`):**
For every `n : ℕ`, `tribPrefix (n + 3) ++ tribPrefix (n + 3)` is a prefix of `tribPrefix (n + 5)`,
so `tribWord ((tribPrefix (n + 3)).length + j) = tribWord j` for all
`j < (tribPrefix (n + 3)).length`. -/
theorem tribWord_prefix_square (n : ℕ) :
    ∀ j < (tribPrefix (n + 3)).length,
      tribWord ((tribPrefix (n + 3)).length + j) = tribWord j := by
  -- W_{n+5} = (W_{n+3} ++ W_{n+2} ++ W_{n+1}) ++ W_{n+3} ++ W_{n+2}
  -- and W_n <+: W_{n+3}, so W_{n+3} ++ W_{n+3} <+: W_{n+5}!
  have hWn : tribPrefix n <+: tribPrefix (n + 3) := tribPrefix_isPrefix_of_le (by omega)
  obtain ⟨rest, hrest⟩ := hWn
  have hsq : tribPrefix (n + 3) ++ tribPrefix (n + 3) <+: tribPrefix (n + 5) := by
    refine ⟨rest ++ tribPrefix (n + 2), ?_⟩
    have h5 : tribPrefix (n + 5) =
        tribPrefix (n + 4) ++ tribPrefix (n + 3) ++ tribPrefix (n + 2) := rfl
    have h4 : tribPrefix (n + 4) =
        tribPrefix (n + 3) ++ tribPrefix (n + 2) ++ tribPrefix (n + 1) := rfl
    have h3 : tribPrefix (n + 3) =
        tribPrefix (n + 2) ++ tribPrefix (n + 1) ++ tribPrefix n := rfl
    calc
      tribPrefix (n + 3) ++ tribPrefix (n + 3) ++ (rest ++ tribPrefix (n + 2))
          = tribPrefix (n + 3) ++ (tribPrefix (n + 2) ++ tribPrefix (n + 1) ++ tribPrefix n) ++
              (rest ++ tribPrefix (n + 2)) := by
            conv_lhs => arg 1; arg 2; rw [h3]
      _ = (tribPrefix (n + 3) ++ tribPrefix (n + 2) ++ tribPrefix (n + 1)) ++
            (tribPrefix n ++ rest) ++ tribPrefix (n + 2) := by
          simp [List.append_assoc]
      _ = tribPrefix (n + 4) ++ tribPrefix (n + 3) ++ tribPrefix (n + 2) := by
          rw [← h4, hrest]
      _ = tribPrefix (n + 5) := h5.symm
  intro j hj
  have hlen_sq : (tribPrefix (n + 3)).length + j <
      (tribPrefix (n + 3) ++ tribPrefix (n + 3)).length := by
    simp only [List.length_append]
    omega
  have hlen5 : (tribPrefix (n + 3)).length + j < (tribPrefix (n + 5)).length :=
    lt_of_lt_of_le hlen_sq hsq.length_le
  have hget5 : (tribPrefix (n + 5))[(tribPrefix (n + 3)).length + j]'hlen5 =
      tribWord ((tribPrefix (n + 3)).length + j) :=
    tribPrefix_getElem_eq_tribWord hlen5
  have hget_sq : (tribPrefix (n + 3) ++ tribPrefix (n + 3))[(tribPrefix (n + 3)).length + j]'hlen_sq =
      (tribPrefix (n + 5))[(tribPrefix (n + 3)).length + j]'hlen5 :=
    hsq.getElem hlen_sq
  have hget_rhs : (tribPrefix (n + 3) ++ tribPrefix (n + 3))[(tribPrefix (n + 3)).length + j]'hlen_sq =
      (tribPrefix (n + 3))[j]'hj := by
    rw [List.getElem_append_right (by omega)]
    simp
  rw [← hget5, ← hget_sq, hget_rhs, tribPrefix_getElem_eq_tribWord hj]

/-- **Tribonacci Strict `> 2` Prefix Repetition (`dio > 2`):**
For every `n : ℕ`, `tribPrefix (n + 4) ++ tribPrefix (n + 4) ++ tribPrefix n` is a prefix of
`tribPrefix (n + 6)`, giving `tribWord ((tribPrefix (n + 4)).length + j) = tribWord j` for all
`j < (tribPrefix (n + 4)).length + (tribPrefix n).length` (ratio `2 + |W_n| / |W_{n+4}| > 2`). -/
theorem tribWord_prefix_gt_two (n : ℕ) :
    ∀ j < (tribPrefix (n + 4)).length + (tribPrefix n).length,
      tribWord ((tribPrefix (n + 4)).length + j) = tribWord j := by
  have h10 : tribPrefix (n + 1) ++ tribPrefix n <+: tribPrefix (n + 2) := by
    cases n with
    | zero => exact ⟨[2], rfl⟩
    | succ m => exact ⟨tribPrefix m, rfl⟩
  have hpref4 : tribPrefix (n + 1) ++ tribPrefix n <+: tribPrefix (n + 4) :=
    h10.trans (tribPrefix_isPrefix_of_le (by omega))
  obtain ⟨rest, hrest⟩ := hpref4
  have hcube : tribPrefix (n + 4) ++ tribPrefix (n + 4) ++ tribPrefix n <+: tribPrefix (n + 6) := by
    refine ⟨rest ++ tribPrefix (n + 3), ?_⟩
    have h6 : tribPrefix (n + 6) =
        tribPrefix (n + 5) ++ tribPrefix (n + 4) ++ tribPrefix (n + 3) := rfl
    have h5 : tribPrefix (n + 5) =
        tribPrefix (n + 4) ++ tribPrefix (n + 3) ++ tribPrefix (n + 2) := rfl
    have h4 : tribPrefix (n + 4) =
        tribPrefix (n + 3) ++ tribPrefix (n + 2) ++ tribPrefix (n + 1) := rfl
    calc
      tribPrefix (n + 4) ++ tribPrefix (n + 4) ++ tribPrefix n ++ (rest ++ tribPrefix (n + 3))
          = tribPrefix (n + 4) ++ (tribPrefix (n + 3) ++ tribPrefix (n + 2) ++ tribPrefix (n + 1)) ++
              tribPrefix n ++ (rest ++ tribPrefix (n + 3)) := by
            conv_lhs => arg 1; arg 1; arg 2; rw [h4]
      _ = (tribPrefix (n + 4) ++ tribPrefix (n + 3) ++ tribPrefix (n + 2)) ++
            ((tribPrefix (n + 1) ++ tribPrefix n) ++ rest) ++ tribPrefix (n + 3) := by
          simp [List.append_assoc]
      _ = tribPrefix (n + 5) ++ tribPrefix (n + 4) ++ tribPrefix (n + 3) := by
          rw [← h5, hrest]
      _ = tribPrefix (n + 6) := h6.symm
  intro j hj
  have hlen_c : (tribPrefix (n + 4)).length + j <
      (tribPrefix (n + 4) ++ tribPrefix (n + 4) ++ tribPrefix n).length := by
    simp only [List.length_append]
    omega
  have hlen6 : (tribPrefix (n + 4)).length + j < (tribPrefix (n + 6)).length :=
    lt_of_lt_of_le hlen_c hcube.length_le
  have hget6 : (tribPrefix (n + 6))[(tribPrefix (n + 4)).length + j]'hlen6 =
      tribWord ((tribPrefix (n + 4)).length + j) :=
    tribPrefix_getElem_eq_tribWord hlen6
  have hget_c : (tribPrefix (n + 4) ++ tribPrefix (n + 4) ++ tribPrefix n)[(tribPrefix (n + 4)).length + j]'hlen_c =
      (tribPrefix (n + 6))[(tribPrefix (n + 4)).length + j]'hlen6 :=
    hcube.getElem hlen_c
  rw [← hget6, ← hget_c]
  by_cases hj4 : j < (tribPrefix (n + 4)).length
  · have hlen_l : (tribPrefix (n + 4)).length + j <
        (tribPrefix (n + 4) ++ tribPrefix (n + 4)).length := by
      simp only [List.length_append]
      omega
    rw [List.getElem_append_left hlen_l, List.getElem_append_right (by omega)]
    simp [tribPrefix_getElem_eq_tribWord hj4]
  · have hj_sub : j - (tribPrefix (n + 4)).length < (tribPrefix n).length := by omega
    have hge_l : (tribPrefix (n + 4) ++ tribPrefix (n + 4)).length ≤
        (tribPrefix (n + 4)).length + j := by
      simp only [List.length_append]
      omega
    rw [List.getElem_append_right hge_l]
    have hidx : (tribPrefix (n + 4)).length + j -
        (tribPrefix (n + 4) ++ tribPrefix (n + 4)).length = j - (tribPrefix (n + 4)).length := by
      simp only [List.length_append]
      omega
    simp only [hidx, tribPrefix_getElem_eq_tribWord hj_sub]
    have hsq : tribWord ((tribPrefix (n + 4)).length + (j - (tribPrefix (n + 4)).length)) =
        tribWord (j - (tribPrefix (n + 4)).length) := by
      have hle : (tribPrefix n).length ≤ (tribPrefix (n + 4)).length :=
        (tribPrefix_isPrefix_of_le (by omega)).length_le
      have h4eq : n + 1 + 3 = n + 4 := by omega
      have h := tribWord_prefix_square (n + 1) (j - (tribPrefix (n + 4)).length)
      rw [h4eq] at h
      exact h (by omega)
    have heq : (tribPrefix (n + 4)).length + (j - (tribPrefix (n + 4)).length) = j := by omega
    rw [heq] at hsq
    exact hsq.symm

/-- Cumulative hit times `tribGapT g n` for any positive gap coding `g : Fin 3 → ℕ` of the
Tribonacci word. -/
def tribGapT (g : Fin 3 → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => tribGapT g n + g (tribWord n)

/-- Binary itinerary `tribGapEps g t ∈ {0, 1}` of the Tribonacci gap word. -/
def tribGapEps (g : Fin 3 → ℕ) (t : ℕ) : ℕ :=
  if ∃ n < t + 1, tribGapT g n = t then 1 else 0

private lemma tribGapEps_le_one (g : Fin 3 → ℕ) (t : ℕ) : tribGapEps g t ≤ 1 := by
  unfold tribGapEps
  split_ifs <;> omega

private lemma tribGapT_strictMono {g : Fin 3 → ℕ} (hg : ∀ c, 1 ≤ g c) :
    StrictMono (tribGapT g) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  simp only [tribGapT]
  have := hg (tribWord n)
  omega

private lemma tribGapT_ge_self {g : Fin 3 → ℕ} (hg : ∀ c, 1 ≤ g c) (n : ℕ) :
    n ≤ tribGapT g n := by
  induction n with
  | zero => simp [tribGapT]
  | succ n ih =>
    simp only [tribGapT]
    have := hg (tribWord n)
    omega

private lemma tribGapEps_eq_one_iff {g : Fin 3 → ℕ} (hg : ∀ c, 1 ≤ g c) (t : ℕ) :
    tribGapEps g t = 1 ↔ ∃ n, tribGapT g n = t := by
  unfold tribGapEps
  constructor
  · intro h
    simp at h
    obtain ⟨n, _, hn⟩ := h
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    have hle := tribGapT_ge_self hg n
    simp
    exact ⟨n, by omega, hn⟩

private lemma tribGapT_shift_square (g : Fin 3 → ℕ) (n : ℕ) :
    ∀ k ≤ (tribPrefix (n + 3)).length,
      tribGapT g ((tribPrefix (n + 3)).length + k) =
        tribGapT g (tribPrefix (n + 3)).length + tribGapT g k := by
  intro k hk
  induction k with
  | zero => simp [tribGapT]
  | succ k ih =>
    have h1 : (tribPrefix (n + 3)).length + (k + 1) =
        ((tribPrefix (n + 3)).length + k) + 1 := by omega
    rw [h1, tribGapT, tribGapT, ih (by omega), tribWord_prefix_square n k (by omega)]
    omega

/-- **Tribonacci Gap Word Has Diophantine Exponent `≥ 2`:**
For every positive gap coding `g : Fin 3 → ℕ` and every `n : ℕ`, setting
`p = tribGapT g (tribPrefix (n + 3)).length`, we have `1 ≤ p` and
`∀ j < p, tribGapEps g (p + j) = tribGapEps g j`. -/
theorem tribGap_word_dio_ge_two {g : Fin 3 → ℕ} (hg : ∀ c, 1 ≤ g c) (n : ℕ) :
    let p := tribGapT g (tribPrefix (n + 3)).length
    1 ≤ p ∧ ∀ j < p, tribGapEps g (p + j) = tribGapEps g j := by
  intro p
  have hlen_pos : 1 ≤ (tribPrefix (n + 3)).length := by
    have := tribPrefix_length_gt (n + 3)
    omega
  have hp_pos : 1 ≤ p := le_trans hlen_pos (tribGapT_ge_self hg _)
  refine ⟨hp_pos, fun j hj => ?_⟩
  have hsm := tribGapT_strictMono hg
  let M := (tribPrefix (n + 3)).length
  have hiff : (∃ k, tribGapT g k = p + j) ↔ (∃ k, tribGapT g k = j) := by
    constructor
    · rintro ⟨k', hk'⟩
      have hge : M ≤ k' := by
        by_contra hlt
        push Not at hlt
        have := hsm hlt
        change tribGapT g k' < p at this
        omega
      have hlt_top : k' < M + M := by
        by_contra hge_top
        push Not at hge_top
        have htop : tribGapT g (M + M) = p + p := tribGapT_shift_square g n M le_rfl
        have := hsm.monotone hge_top
        omega
      refine ⟨k' - M, ?_⟩
      have hsub := tribGapT_shift_square g n (k' - M) (by omega)
      have heq : M + (k' - M) = k' := by omega
      rw [heq] at hsub
      change tribGapT g k' = p + tribGapT g (k' - M) at hsub
      omega
    · rintro ⟨k, hk⟩
      have hk_lt : k < M := by
        by_contra hge
        push Not at hge
        have := hsm.monotone hge
        change p ≤ tribGapT g k at this
        omega
      refine ⟨M + k, ?_⟩
      rw [tribGapT_shift_square g n k (by omega)]
      change p + tribGapT g k = p + j
      omega
  have h1 := tribGapEps_eq_one_iff hg (p + j)
  have h2 := tribGapEps_eq_one_iff hg j
  have hle1 := tribGapEps_le_one g (p + j)
  have hle2 := tribGapEps_le_one g j
  by_cases hx : ∃ k, tribGapT g k = j
  · rw [h1.mpr (hiff.mpr hx), h2.mpr hx]
  · have hx' : ¬ ∃ k, tribGapT g k = p + j := fun h => hx (hiff.mp h)
    have hne1 : tribGapEps g (p + j) ≠ 1 := fun h => hx' (h1.mp h)
    have hne2 : tribGapEps g j ≠ 1 := fun h => hx (h2.mp h)
    omega

/-- **Unconditional Exclusion of ALL Positive Gap Codings of the Tribonacci Word from Positive
`3/2`-Orbits:** Immediate corollary of `prefix_repetition_gt_log2_three_no_positive_orbit` with
`a = 2, b = 1` (`3 ^ 1 = 3 < 4 = 2 ^ 2`). -/
theorem tribGap_no_positive_orbit {g : Fin 3 → ℕ} (hg : ∀ c, 1 ≤ g c) {y : ℕ → ℕ}
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + tribGapEps g t)
    (hy0 : 1 ≤ y 0) :
    False := by
  refine prefix_repetition_gt_log2_three_no_positive_orbit hrec (tribGapEps_le_one g) hy0
    (a := 2) (b := 1) (by omega) (by decide : 3 ^ 1 < 2 ^ 2) ?_
  intro N
  obtain ⟨hp_pos, hrep⟩ := tribGap_word_dio_ge_two hg N
  refine ⟨tribGapT g (tribPrefix (N + 3)).length, tribGapT g (tribPrefix (N + 3)).length,
    hp_pos, ?_, by omega, hrep⟩
  have h1 := tribPrefix_length_gt (N + 3)
  have h2 := tribGapT_ge_self hg (tribPrefix (N + 3)).length
  omega

/-! ## Section 2: Breakthrough A — Height-1 Sub-Diagonal Padé Exclusion of Thue–Morse -/

/-- The `n`-th Thue–Morse product `P_n(x) = ∏_{j=0}^{n-1} (1 - x ^ (2 ^ j))`. -/
def tmProd (n : ℕ) (x : ℚ) : ℚ :=
  ∏ j ∈ Finset.range n, (1 - x ^ (2 ^ j))

/-- The `n`-th Thue–Morse signed polynomial `∑_{i=0}^{2^n - 1} (-1)^(tmBit i) * x ^ i`. -/
def tmPoly (n : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.range (2 ^ n), (-1 : ℚ) ^ (tmBit i) * x ^ i

/-- **Exact Product-to-Polynomial Identity:** `tmProd n x = tmPoly n x` for all `n : ℕ` and `x : ℚ`. -/
theorem tmProd_eq_tmPoly (n : ℕ) (x : ℚ) : tmProd n x = tmPoly n x := by
  induction n with
  | zero =>
    simp [tmProd, tmPoly, tmBit]
  | succ n ih =>
    unfold tmProd at ih ⊢
    rw [Finset.prod_range_succ, ih]
    unfold tmPoly
    have hsplit : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [hsplit, Finset.sum_range_add]
    have hhi : ∑ i ∈ Finset.range (2 ^ n), (-1 : ℚ) ^ (tmBit (2 ^ n + i)) * x ^ (2 ^ n + i) =
        -(x ^ (2 ^ n) * ∑ i ∈ Finset.range (2 ^ n), (-1 : ℚ) ^ (tmBit i) * x ^ i) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' : i < 2 ^ n := Finset.mem_range.mp hi
      have hbit : tmBit (2 ^ n + i) = 1 - tmBit i := by
        have h := tmBit_mul_two_pow_add n 1 i hi'
        have htm1 : tmBit 1 = 1 := by simpa [tmBit_zero] using tmBit_two_mul_add_one 0
        have hle := tmBit_le_one i
        rw [one_mul] at h
        rw [h, htm1]
        omega
      have hsign : (-1 : ℚ) ^ (tmBit (2 ^ n + i)) = -((-1 : ℚ) ^ (tmBit i)) := by
        rw [hbit]
        have hle := tmBit_le_one i
        interval_cases (tmBit i) <;> norm_num
      rw [hsign, pow_add]
      ring
    rw [hhi]
    ring

/-- **Exact Height-1 Sub-Diagonal Padé Identity at `m = n + 2`:**
`(1 + x ^ (2 ^ n)) * tmProd (n + 2) x - tmProd n x = tmProd n x * x ^ (2 ^ (n + 1)) * (-2 + x ^ (2 ^ (n + 1)))`. -/
theorem tmProd_pade_identity (n : ℕ) (x : ℚ) :
    (1 + x ^ (2 ^ n)) * tmProd (n + 2) x - tmProd n x =
      tmProd n x * x ^ (2 ^ (n + 1)) * (-2 + x ^ (2 ^ (n + 1))) := by
  have hstep : tmProd (n + 2) x =
      tmProd n x * (1 - x ^ (2 ^ n)) * (1 - x ^ (2 ^ (n + 1))) := by
    unfold tmProd
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
  have hsq : x ^ (2 ^ n) * x ^ (2 ^ n) = x ^ (2 ^ (n + 1)) := by
    rw [← pow_add]
    congr 1
    ring
  rw [hstep]
  calc
    (1 + x ^ (2 ^ n)) * (tmProd n x * (1 - x ^ (2 ^ n)) * (1 - x ^ (2 ^ (n + 1)))) - tmProd n x
        = tmProd n x * ((1 - x ^ (2 ^ n) * x ^ (2 ^ n)) * (1 - x ^ (2 ^ (n + 1))) - 1) := by ring
    _ = tmProd n x * ((1 - x ^ (2 ^ (n + 1))) * (1 - x ^ (2 ^ (n + 1))) - 1) := by rw [hsq]
    _ = tmProd n x * x ^ (2 ^ (n + 1)) * (-2 + x ^ (2 ^ (n + 1))) := by ring

/-- Cleared integer form of `3 ^ (r * 2 ^ n) * tmProd n ((2 / 3) ^ r)`:
`tmProdInt r n = ∑_{i=0}^{2^n - 1} (-1)^(tmBit i) * 2^(r * i) * 3^(r * (2^n - i))`. -/
def tmProdInt (r n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2 ^ n), (-1 : ℤ) ^ (tmBit i) * (2 : ℤ) ^ (r * i) * (3 : ℤ) ^ (r * (2 ^ n - i))

/-- Cast specification of `tmProdInt`: `(tmProdInt r n : ℚ) = (3 : ℚ) ^ (r * 2 ^ n) * tmProd n ((2 / 3) ^ r)`. -/
theorem tmProdInt_spec (r n : ℕ) :
    (tmProdInt r n : ℚ) = (3 : ℚ) ^ (r * 2 ^ n) * tmProd n ((2 / 3 : ℚ) ^ r) := by
  rw [tmProd_eq_tmPoly]
  unfold tmProdInt tmPoly
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi_le : i ≤ 2 ^ n := le_of_lt (Finset.mem_range.mp hi)
  have h3split : (3 : ℚ) ^ (r * 2 ^ n) = (3 : ℚ) ^ (r * (2 ^ n - i)) * (3 : ℚ) ^ (r * i) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hi_le]
  have h3ne : (3 : ℚ) ^ (r * i) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← pow_mul, div_pow, h3split]
  field_simp [h3ne]

private lemma tmProdInt_odd {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : Odd (tmProdInt r n) := by
  unfold tmProdInt
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hsplit : Finset.range (2 ^ n) = insert 0 (Finset.Ico 1 (2 ^ n)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Ico 1 (2 ^ n) := by simp
  rw [hsplit, Finset.sum_insert h0_not_mem]
  have hterm0 : Odd ((-1 : ℤ) ^ (tmBit 0) * (2 : ℤ) ^ (r * 0) * (3 : ℤ) ^ (r * (2 ^ n - 0))) := by
    simp only [tmBit, pow_zero, mul_zero, one_mul, Nat.sub_zero]
    exact Odd.pow (by decide : Odd (3 : ℤ))
  have htail_even : Even (∑ i ∈ Finset.Ico 1 (2 ^ n),
      (-1 : ℤ) ^ (tmBit i) * (2 : ℤ) ^ (r * i) * (3 : ℤ) ^ (r * (2 ^ n - i))) := by
    rw [even_iff_two_dvd]
    refine Finset.dvd_sum ?_
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hri : 1 ≤ r * i := Nat.mul_pos hr hi1
    have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (r * i) := dvd_pow_self (2 : ℤ) (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2dvd _) _
  exact hterm0.add_even htail_even

private lemma tmProd_bounds {r : ℕ} (_hr : 1 ≤ r) (n : ℕ) :
    0 ≤ tmProd n ((2 / 3 : ℚ) ^ r) ∧ tmProd n ((2 / 3 : ℚ) ^ r) ≤ 1 := by
  have hw0 : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ r := by positivity
  have hw1 : (2 / 3 : ℚ) ^ r ≤ 1 := by
    have h : (2 / 3 : ℚ) ^ r ≤ 1 ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
    simpa using h
  induction n with
  | zero => simp [tmProd]
  | succ n ih =>
    unfold tmProd at ih ⊢
    rw [Finset.prod_range_succ]
    have hj0 : (0 : ℚ) ≤ ((2 / 3 : ℚ) ^ r) ^ (2 ^ n) := by positivity
    have hj1 : ((2 / 3 : ℚ) ^ r) ^ (2 ^ n) ≤ 1 := by
      have h : ((2 / 3 : ℚ) ^ r) ^ (2 ^ n) ≤ 1 ^ (2 ^ n) := pow_le_pow_left₀ hw0 hw1 _
      simpa using h
    constructor
    · nlinarith [ih.1]
    · nlinarith [ih.1, ih.2]

private lemma int_exists_two_pow_mul_odd {B : ℤ} (hB : B ≠ 0) :
    ∃ (v : ℕ) (B₀ : ℤ), Odd B₀ ∧ B = (2 : ℤ) ^ v * B₀ := by
  induction hn : B.natAbs using Nat.strongRecOn generalizing B with
  | ind m ih =>
    by_cases heven : (2 : ℤ) ∣ B
    · obtain ⟨B', hB'⟩ := heven
      have hB'_ne : B' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hB'
        exact hB hB'
      have hlt : B'.natAbs < m := by
        rw [← hn, hB', Int.natAbs_mul]
        have hpos : 0 < B'.natAbs := Int.natAbs_pos.mpr hB'_ne
        have h2 : (2 : ℤ).natAbs = 2 := rfl
        rw [h2]
        omega
      obtain ⟨v, B₀, hodd, hEq⟩ := ih B'.natAbs hlt hB'_ne rfl
      refine ⟨v + 1, B₀, hodd, ?_⟩
      rw [hB', hEq, pow_succ]
      ring
    · refine ⟨0, B, ?_, by simp⟩
      exact Int.not_even_iff_odd.mp (fun h => heven (even_iff_two_dvd.mp h))

private lemma int_isCoprime_two_pow_three_pow (a b : ℕ) :
    IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) := by
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  exact (h23.pow_left).pow_right

/-- **Unconditional 2-Adic Irrationality of the Thue–Morse Product `∏_{j=0}^∞ (1 - w ^ (2 ^ j))`:**
For EVERY `r ≥ 1` and EVERY `A B : ℤ` with `B ≠ 0`, there exists `m : ℕ` such that
`2 ^ (r * 2 ^ m)` does NOT divide `A * 3 ^ (r * 2 ^ m) + B * tmProdInt r m`. -/
theorem thueMorse_product_2adic_irrational {r : ℕ} (hr : 1 ≤ r) (A B : ℤ) (hB : B ≠ 0) :
    ∃ m : ℕ, ¬ ((2 : ℤ) ^ (r * 2 ^ m) ∣ (A * (3 : ℤ) ^ (r * 2 ^ m) + B * tmProdInt r m)) := by
  by_contra hall
  push Not at hall
  obtain ⟨v, B₀, hB₀_odd, hB_eq⟩ := int_exists_two_pow_mul_odd hB
  let C : ℕ := 2 * A.natAbs + B.natAbs
  obtain ⟨N₀, hN₀⟩ := nat_exp_beats_const (A := 4) (B := 3) (C := C) (by omega) (by omega)
  let n : ℕ := max N₀ (v + 2)
  have hpow_ge : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  have hN₀_le : N₀ ≤ r * 2 ^ n := by
    have h1 : N₀ ≤ n := le_max_left _ _
    have h2 : n ≤ 2 ^ n := hpow_ge
    have h3 : 2 ^ n ≤ r * 2 ^ n := Nat.le_mul_of_pos_left _ hr
    omega
  have hv_lt : v + 1 < 2 * (r * 2 ^ n) := by
    have h1 : v + 2 ≤ n := le_max_right _ _
    have h2 : n ≤ 2 ^ n := hpow_ge
    have h3 : 2 ^ n ≤ r * 2 ^ n := Nat.le_mul_of_pos_left _ hr
    omega
  -- Define the height-1 sub-diagonal Padé linear form M_n ∈ ℤ
  let E : ℕ := r * 2 ^ n
  let M_n : ℤ := A * ((3 : ℤ) ^ E + (2 : ℤ) ^ E) + B * tmProdInt r n
  -- Step 1: Exact integer identity connecting M_n to S_{n+2} := A * 3^(4E) + B * tmProdInt r (n+2)
  let S₂ : ℤ := A * (3 : ℤ) ^ (r * 2 ^ (n + 2)) + B * tmProdInt r (n + 2)
  have h4E : r * 2 ^ (n + 2) = 4 * E := by
    dsimp only [E]
    ring
  have h2E : r * 2 ^ (n + 1) = 2 * E := by
    dsimp only [E]
    ring
  have hident : (3 : ℤ) ^ (4 * E) * M_n =
      ((3 : ℤ) ^ E + (2 : ℤ) ^ E) * S₂ +
        B * tmProdInt r n * (2 : ℤ) ^ (2 * E) * (2 * (3 : ℤ) ^ (2 * E) - (2 : ℤ) ^ (2 * E)) := by
    have hq : ((3 : ℚ) ^ (4 * E)) * (M_n : ℚ) =
        (((3 : ℚ) ^ E + (2 : ℚ) ^ E)) * (S₂ : ℚ) +
          (B : ℚ) * (tmProdInt r n : ℚ) * (2 : ℚ) ^ (2 * E) *
            (2 * (3 : ℚ) ^ (2 * E) - (2 : ℚ) ^ (2 * E)) := by
      let w : ℚ := (2 / 3 : ℚ) ^ r
      have hpade := tmProd_pade_identity n w
      have hw1 : w ^ (2 ^ n) = (2 : ℚ) ^ E / (3 : ℚ) ^ E := by
        dsimp only [w, E]
        rw [← pow_mul, div_pow]
      have hw2 : w ^ (2 ^ (n + 1)) = (2 : ℚ) ^ (2 * E) / (3 : ℚ) ^ (2 * E) := by
        dsimp only [w]
        rw [← pow_mul, h2E, div_pow]
      have hM_cast : (M_n : ℚ) =
          (3 : ℚ) ^ E * ((A : ℚ) * (1 + w ^ (2 ^ n)) + (B : ℚ) * tmProd n w) := by
        dsimp only [M_n]
        push_cast
        rw [tmProdInt_spec r n, hw1]
        have h3ne : (3 : ℚ) ^ E ≠ 0 := pow_ne_zero _ (by norm_num)
        dsimp only [E, w] at h3ne ⊢
        field_simp [h3ne]
      have hS_cast : (S₂ : ℚ) =
          (3 : ℚ) ^ (4 * E) * ((A : ℚ) + (B : ℚ) * tmProd (n + 2) w) := by
        dsimp only [S₂]
        push_cast
        rw [tmProdInt_spec r (n + 2), h4E]
        ring
      rw [hM_cast, hS_cast, tmProdInt_spec r n]
      have h3E_ne : (3 : ℚ) ^ E ≠ 0 := pow_ne_zero _ (by norm_num)
      have h32E_ne : (3 : ℚ) ^ (2 * E) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h34E : (3 : ℚ) ^ (4 * E) = (3 : ℚ) ^ (2 * E) * (3 : ℚ) ^ (2 * E) := by
        rw [← pow_add]
        congr 1
        omega
      have h3E_add : (3 : ℚ) ^ E + (2 : ℚ) ^ E = (3 : ℚ) ^ E * (1 + w ^ (2 ^ n)) := by
        rw [hw1]
        field_simp [h3E_ne]
      rw [h3E_add]
      have hterm2 : (B : ℚ) * ((3 : ℚ) ^ E * tmProd n w) * (2 : ℚ) ^ (2 * E) *
            (2 * (3 : ℚ) ^ (2 * E) - (2 : ℚ) ^ (2 * E)) =
          -(3 : ℚ) ^ (4 * E) * (3 : ℚ) ^ E * (B : ℚ) *
            (tmProd n w * w ^ (2 ^ (n + 1)) * (-2 + w ^ (2 ^ (n + 1)))) := by
        rw [hw2, h34E]
        field_simp [h32E_ne]
        ring
      rw [hterm2, ← hpade]
      ring
    exact_mod_cast hq
  -- Step 2: Exact 2-adic valuation of the RHS proves M_n ≠ 0 and 2 ^ (v + 1 + 2 * E) ∣ M_n
  have hS₂_dvd : (2 : ℤ) ^ (4 * E) ∣ S₂ := by
    rw [← h4E]
    exact hall (n + 2)
  have hE_ge1 : 1 ≤ E := by
    dsimp only [E]
    exact Nat.mul_pos hr (Nat.two_pow_pos n)
  have hodd_factor : Odd ((3 : ℤ) ^ (2 * E) - (2 : ℤ) ^ (2 * E - 1)) := by
    have h3odd : Odd ((3 : ℤ) ^ (2 * E)) := Odd.pow (by decide : Odd (3 : ℤ))
    have h2even : Even ((2 : ℤ) ^ (2 * E - 1)) := by
      rw [even_iff_two_dvd]
      exact dvd_pow_self (2 : ℤ) (by omega)
    exact h3odd.sub_even h2even
  have hterm2_eq : B * tmProdInt r n * (2 : ℤ) ^ (2 * E) *
        (2 * (3 : ℤ) ^ (2 * E) - (2 : ℤ) ^ (2 * E)) =
      (2 : ℤ) ^ (v + 1 + 2 * E) *
        (B₀ * tmProdInt r n * ((3 : ℤ) ^ (2 * E) - (2 : ℤ) ^ (2 * E - 1))) := by
    have h2split : 2 * (3 : ℤ) ^ (2 * E) - (2 : ℤ) ^ (2 * E) =
        2 * ((3 : ℤ) ^ (2 * E) - (2 : ℤ) ^ (2 * E - 1)) := by
      have hp : (2 : ℤ) ^ (2 * E) = 2 * (2 : ℤ) ^ (2 * E - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * E), pow_succ]
        ring
      linarith
    rw [hB_eq, h2split]
    rw [pow_add, pow_add, pow_one]
    ring
  let U : ℤ := B₀ * tmProdInt r n * ((3 : ℤ) ^ (2 * E) - (2 : ℤ) ^ (2 * E - 1))
  have hU_odd : Odd U := (hB₀_odd.mul (tmProdInt_odd hr n)).mul hodd_factor
  have h1_dvd_hi : (2 : ℤ) ^ (v + 1 + 2 * E + 1) ∣ ((3 : ℤ) ^ E + (2 : ℤ) ^ E) * S₂ := by
    have hle : v + 1 + 2 * E + 1 ≤ 4 * E := by
      dsimp only [E]
      omega
    exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (2 : ℤ) hle) hS₂_dvd) _
  have h1_dvd : (2 : ℤ) ^ (v + 1 + 2 * E) ∣ ((3 : ℤ) ^ E + (2 : ℤ) ^ E) * S₂ :=
    dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h1_dvd_hi
  have h2_dvd : (2 : ℤ) ^ (v + 1 + 2 * E) ∣ (2 : ℤ) ^ (v + 1 + 2 * E) * U := dvd_mul_right _ _
  have hM_ne : M_n ≠ 0 := by
    intro h0
    rw [h0, mul_zero, hterm2_eq] at hident
    have hU_dvd : (2 : ℤ) ^ (v + 1 + 2 * E + 1) ∣ (2 : ℤ) ^ (v + 1 + 2 * E) * U := by
      have heq : (2 : ℤ) ^ (v + 1 + 2 * E) * U = -(((3 : ℤ) ^ E + (2 : ℤ) ^ E) * S₂) := by
        linarith
      rw [heq]
      exact dvd_neg.mpr h1_dvd_hi
    obtain ⟨k, hk⟩ := hU_dvd
    have h2ne : (2 : ℤ) ^ (v + 1 + 2 * E) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hU_even : U = 2 * k := by
      have hfac : (2 : ℤ) ^ (v + 1 + 2 * E) * U = (2 : ℤ) ^ (v + 1 + 2 * E) * (2 * k) := by
        rw [hk, pow_succ]
        ring
      exact mul_left_cancel₀ h2ne hfac
    have : Even U := even_iff_two_dvd.mpr ⟨k, hU_even⟩
    exact Int.not_even_iff_odd.mpr hU_odd this
  have hM_dvd : (2 : ℤ) ^ (v + 1 + 2 * E) ∣ M_n := by
    have h3M_dvd : (2 : ℤ) ^ (v + 1 + 2 * E) ∣ (3 : ℤ) ^ (4 * E) * M_n := by
      rw [hident, hterm2_eq]
      exact dvd_add h1_dvd h2_dvd
    exact (int_isCoprime_two_pow_three_pow (v + 1 + 2 * E) (4 * E)).dvd_of_dvd_mul_left h3M_dvd
  have hM_lower : 2 ^ (2 * E) ≤ M_n.natAbs := by
    have hdvd_nat : 2 ^ (v + 1 + 2 * E) ∣ M_n.natAbs := by
      have h1 : ((2 : ℤ) ^ (v + 1 + 2 * E)).natAbs ∣ M_n.natAbs := Int.natAbs_dvd_natAbs.mpr hM_dvd
      simpa using h1
    have hpos : 0 < M_n.natAbs := Int.natAbs_pos.mpr hM_ne
    have hle := Nat.le_of_dvd hpos hdvd_nat
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hle
  -- Step 3: Archimedean upper bound |M_n| ≤ C * 3 ^ E
  have hM_upper : M_n.natAbs ≤ 3 ^ E * C := by
    have htm_b := tmProd_bounds hr n
    have htm_abs : |tmProd n ((2 / 3 : ℚ) ^ r)| ≤ 1 := abs_le.mpr ⟨by linarith, htm_b.2⟩
    have hprod_abs : (tmProdInt r n).natAbs ≤ 3 ^ E := by
      have hq : |(tmProdInt r n : ℚ)| ≤ (3 : ℚ) ^ E := by
        rw [tmProdInt_spec r n, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ E)]
        nlinarith [htm_abs, (by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ E)]
      have hq' : ((|tmProdInt r n| : ℤ) : ℚ) ≤ (((3 : ℤ) ^ E : ℤ) : ℚ) := by
        rw [Int.cast_abs]
        simpa using hq
      have hint : |tmProdInt r n| ≤ (3 : ℤ) ^ E := by exact_mod_cast hq'
      have hnat : ((tmProdInt r n).natAbs : ℤ) ≤ ((3 ^ E : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]
        simpa using hint
      exact_mod_cast hnat
    have h23 : 2 ^ E ≤ 3 ^ E := Nat.pow_le_pow_left (by omega) E
    have h32_abs : ((3 : ℤ) ^ E + (2 : ℤ) ^ E).natAbs ≤ 2 * 3 ^ E := by
      have hpos : 0 ≤ (3 : ℤ) ^ E + (2 : ℤ) ^ E := by positivity
      have hcast : (((3 : ℤ) ^ E + (2 : ℤ) ^ E).natAbs : ℤ) = (3 : ℤ) ^ E + (2 : ℤ) ^ E :=
        Int.natAbs_of_nonneg hpos
      have hnat : ((3 : ℤ) ^ E + (2 : ℤ) ^ E).natAbs = 3 ^ E + 2 ^ E := by exact_mod_cast hcast
      omega
    calc
      M_n.natAbs ≤ (A * ((3 : ℤ) ^ E + (2 : ℤ) ^ E)).natAbs + (B * tmProdInt r n).natAbs :=
        Int.natAbs_add_le _ _
      _ = A.natAbs * ((3 : ℤ) ^ E + (2 : ℤ) ^ E).natAbs + B.natAbs * (tmProdInt r n).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
      _ ≤ A.natAbs * (2 * 3 ^ E) + B.natAbs * 3 ^ E :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h32_abs) (Nat.mul_le_mul_left _ hprod_abs)
      _ = 3 ^ E * C := by
        dsimp only [C]
        ring
  -- Step 4: Contradiction 4 ^ E ≤ 3 ^ E * C < 4 ^ E!
  have h4E_eq : 2 ^ (2 * E) = 4 ^ E := by
    rw [pow_mul]
    norm_num
  have hle : 4 ^ E ≤ 3 ^ E * C := by
    rw [← h4E_eq]
    exact le_trans hM_lower hM_upper
  have hlt : 3 ^ E * C < 4 ^ E := hN₀ E hN₀_le
  omega

/-- **Exact Finite Pair-Sum Identity for the Thue–Morse `{K, K + 1}` Gap Word:**
With `r = 2 * K + 1` and `w = (2 / 3) ^ r`,
`∑ j ∈ Finset.range (2 * 2 ^ m), (2 / 3) ^ (tmGapT K j) = (1 + (5 / 6) * (2 / 3) ^ K) * (∑ i ∈ Finset.range (2 ^ m), w ^ i) + ((1 / 6) * (2 / 3) ^ K) * tmProd m w`. -/
theorem tmGap_pair_sum_identity (K m : ℕ) :
    let w : ℚ := (2 / 3 : ℚ) ^ (2 * K + 1)
    ∑ j ∈ Finset.range (2 * 2 ^ m), (2 / 3 : ℚ) ^ (tmGapT K j) =
      (1 + (5 / 6 : ℚ) * (2 / 3 : ℚ) ^ K) * (∑ i ∈ Finset.range (2 ^ m), w ^ i) +
        ((1 / 6 : ℚ) * (2 / 3 : ℚ) ^ K) * tmProd m w := by
  intro w
  rw [tmProd_eq_tmPoly]
  unfold tmPoly
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  -- Pair up j = 2 * i and j = 2 * i + 1
  have hpair : ∀ M : ℕ, ∑ j ∈ Finset.range (2 * M), (2 / 3 : ℚ) ^ (tmGapT K j) =
      ∑ i ∈ Finset.range M, ((2 / 3 : ℚ) ^ (tmGapT K (2 * i)) + (2 / 3 : ℚ) ^ (tmGapT K (2 * i + 1))) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have h1 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  rw [hpair (2 ^ m)]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [tmGapT_even, tmGapT_odd]
  have hwi : (2 / 3 : ℚ) ^ ((2 * K + 1) * i) = w ^ i := by
    dsimp only [w]
    rw [← pow_mul]
  have hodd_pow : (2 / 3 : ℚ) ^ ((2 * K + 1) * i + K + tmBit i) =
      w ^ i * (2 / 3 : ℚ) ^ K * (2 / 3 : ℚ) ^ (tmBit i) := by
    rw [pow_add, pow_add, hwi]
  rw [hwi, hodd_pow]
  have hle := tmBit_le_one i
  interval_cases (tmBit i) <;> ring

private lemma orbit_rat_sum_identity {q : ℕ} {ε : ℕ → ℕ} {a : ℕ → ℤ}
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) (T : ℕ) :
    (2 / 3 : ℚ) ^ T * (a T : ℚ) - (a 0 : ℚ) =
      ((q : ℚ) / 3) * ∑ t ∈ Finset.range T, (2 / 3 : ℚ) ^ t * (ε t : ℚ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have hstep : (2 : ℚ) * (a (T + 1) : ℚ) = 3 * (a T : ℚ) + (q : ℚ) * (ε T : ℚ) := by
      exact_mod_cast horb T
    have h1 : (2 / 3 : ℚ) ^ (T + 1) * (a (T + 1) : ℚ) - (2 / 3 : ℚ) ^ T * (a T : ℚ) =
        ((2 / 3 : ℚ) ^ T / 3) * (2 * (a (T + 1) : ℚ) - 3 * (a T : ℚ)) := by
      rw [pow_succ]
      ring
    linear_combination h1 + ((2 / 3 : ℚ) ^ T / 3) * hstep

private lemma tmGapEps_sum_eq {K : ℕ} (hK : 1 ≤ K) (M : ℕ) :
    ∑ t ∈ Finset.range (tmGapT K M), (2 / 3 : ℚ) ^ t * (tmGapEps K t : ℚ) =
      ∑ j ∈ Finset.range M, (2 / 3 : ℚ) ^ (tmGapT K j) := by
  induction M with
  | zero => simp [tmGapT]
  | succ M ih =>
    have hle : tmGapT K M ≤ tmGapT K (M + 1) := le_of_lt (tmGapT_strictMono hK (Nat.lt_succ_self M))
    have hsplit : Finset.range (tmGapT K (M + 1)) =
        Finset.range (tmGapT K M) ∪ Finset.Ico (tmGapT K M) (tmGapT K (M + 1)) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (tmGapT K M)) (Finset.Ico (tmGapT K M) (tmGapT K (M + 1))) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
      omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
    congr 1
    have hmem : tmGapT K M ∈ Finset.Ico (tmGapT K M) (tmGapT K (M + 1)) := by
      rw [Finset.mem_Ico]
      exact ⟨le_rfl, tmGapT_strictMono hK (Nat.lt_succ_self M)⟩
    rw [Finset.sum_eq_single (tmGapT K M)]
    · have h1 : tmGapEps K (tmGapT K M) = 1 := (tmGapEps_eq_one_iff hK _).mpr ⟨M, rfl⟩
      rw [h1]
      simp
    · intro t ht hne
      have ht_ico := Finset.mem_Ico.mp ht
      have hno : ¬ ∃ n, tmGapT K n = t := by
        rintro ⟨n, hn⟩
        have hsm := tmGapT_strictMono hK
        rcases lt_trichotomy n M with hlt | rfl | hgt
        · have := hsm hlt
          omega
        · exact hne hn.symm
        · have hge : M + 1 ≤ n := hgt
          have := hsm.monotone hge
          omega
      have h0 : tmGapEps K t = 0 := by
        have hle1 := tmGapEps_le_one K t
        have hne1 : tmGapEps K t ≠ 1 := fun h => hno ((tmGapEps_eq_one_iff hK t).mp h)
        omega
      rw [h0]
      simp
    · intro habs
      exact absurd hmem habs

/-- **Unconditional Exclusion of Thue–Morse `{K, K + 1}` Gap Words from ALL `ℤ_{(2)}`-Rational
Orbits (`Odd q`) for EVERY `K ≥ 1`:**
No `a : ℕ → ℤ` satisfies `∀ t, 2 * a (t + 1) = 3 * a t + q * tmGapEps K t`. -/
theorem thueMorse_gap_no_rational_orbit {K q : ℕ} (hK : 1 ≤ K) (hq : Odd q)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (tmGapEps K t : ℤ)) :
    False := by
  let r : ℕ := 2 * K + 1
  have hr : 1 ≤ r := by omega
  have hq_pos : 1 ≤ q := by
    obtain ⟨k, hk⟩ := hq
    omega
  let w : ℚ := (2 / 3 : ℚ) ^ r
  have hw_lt1 : w < 1 := by
    dsimp only [w]
    have h : (2 / 3 : ℚ) ^ r < 1 ^ r := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    simpa using h
  have hw_ne1 : w ≠ 1 := ne_of_lt hw_lt1
  have h1w_ne : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne1.symm
  -- Constant integer coefficients A, B (cleared by D = 2 * 3 ^ (K + 2 + r))
  let D3r : ℤ := (3 : ℤ) ^ r - (2 : ℤ) ^ r
  let A : ℤ := 2 * (3 : ℤ) ^ (K + 1 + r) * (q : ℤ) +
      5 * (3 : ℤ) ^ r * (2 : ℤ) ^ K * (q : ℤ) +
      2 * (3 : ℤ) ^ (K + 2) * D3r * a 0
  let B : ℤ := (q : ℤ) * (2 : ℤ) ^ K * D3r
  have hD3r_pos : 0 < D3r := by
    dsimp only [D3r]
    have h : (2 : ℤ) ^ r < (3 : ℤ) ^ r := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    omega
  have hB_ne : B ≠ 0 := by
    dsimp only [B]
    have h1 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
    have h2 : (0 : ℤ) < (2 : ℤ) ^ K := by positivity
    positivity
  -- Show 2 ^ (r * 2 ^ m) ∣ A * 3 ^ (r * 2 ^ m) + B * tmProdInt r m for EVERY m : ℕ
  have hall : ∀ m : ℕ,
      (2 : ℤ) ^ (r * 2 ^ m) ∣ (A * (3 : ℤ) ^ (r * 2 ^ m) + B * tmProdInt r m) := by
    intro m
    let Zm : ℤ := 2 * (3 : ℤ) ^ (K + 2) * D3r * a (r * 2 ^ m) +
        2 * (3 : ℤ) ^ (K + 1 + r) * (q : ℤ) +
        5 * (3 : ℤ) ^ r * (2 : ℤ) ^ K * (q : ℤ)
    refine ⟨Zm, ?_⟩
    have horb_m := orbit_rat_sum_identity horb (tmGapT K (2 * 2 ^ m))
    rw [tmGapEps_sum_eq hK (2 * 2 ^ m), tmGapT_even] at horb_m
    have hpair_m := tmGap_pair_sum_identity K m
    rw [hpair_m] at horb_m
    have hgeom : (1 - w) * (∑ i ∈ Finset.range (2 ^ m), w ^ i) = 1 - w ^ (2 ^ m) := by
      have hg := geom_sum_eq hw_ne1 (2 ^ m)
      rw [hg]
      have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw_ne1
      field_simp [hne]
      ring
    have hrat : ((A : ℚ) * (3 : ℚ) ^ (r * 2 ^ m) + (B : ℚ) * (tmProdInt r m : ℚ)) =
        (2 : ℚ) ^ (r * 2 ^ m) * (Zm : ℚ) := by
      rw [tmProdInt_spec r m]
      have hmul := congrArg (fun z => (1 - w) * z) horb_m
      have hmul' : (1 - w) * (w ^ (2 ^ m) * (a (r * 2 ^ m) : ℚ) - (a 0 : ℚ)) =
          ((q : ℚ) / 3) * (1 + (5 / 6 : ℚ) * (2 / 3 : ℚ) ^ K) * (1 - w ^ (2 ^ m)) +
            ((q : ℚ) / 3) * ((1 / 6 : ℚ) * (2 / 3 : ℚ) ^ K) * (1 - w) * tmProd m w := by
        have hw_pow : (2 / 3 : ℚ) ^ ((2 * K + 1) * 2 ^ m) = w ^ (2 ^ m) := by
          dsimp only [w, r]
          rw [← pow_mul]
        rw [hw_pow] at hmul
        calc
          (1 - w) * (w ^ (2 ^ m) * (a (r * 2 ^ m) : ℚ) - (a 0 : ℚ))
              = ((q : ℚ) / 3) * ((1 + (5 / 6 : ℚ) * (2 / 3 : ℚ) ^ K) *
                  ((1 - w) * ∑ i ∈ Finset.range (2 ^ m), w ^ i) +
                  ((1 / 6 : ℚ) * (2 / 3 : ℚ) ^ K) * (1 - w) * tmProd m w) := by
                linear_combination hmul
          _ = ((q : ℚ) / 3) * (1 + (5 / 6 : ℚ) * (2 / 3 : ℚ) ^ K) * (1 - w ^ (2 ^ m)) +
                ((q : ℚ) / 3) * ((1 / 6 : ℚ) * (2 / 3 : ℚ) ^ K) * (1 - w) * tmProd m w := by
                rw [hgeom]
                ring
      -- Clear constant denominator D = 2 * 3 ^ (K + 2 + r)
      have h1w_eq : (1 - w) * (3 : ℚ) ^ r = (D3r : ℚ) := by
        dsimp only [w, D3r]
        push_cast
        rw [div_pow]
        have h3ne : (3 : ℚ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [h3ne]
      have hA_eq : (A : ℚ) = (2 * (3 : ℚ) ^ (K + 2 + r)) *
          (((q : ℚ) / 3) * (1 + (5 / 6 : ℚ) * (2 / 3 : ℚ) ^ K) + (1 - w) * (a 0 : ℚ)) := by
        dsimp only [A]
        push_cast
        have h3K1 : (3 : ℚ) ^ (K + 2 + r) = (3 : ℚ) ^ (K + 1 + r) * 3 := by
          rw [← pow_succ]
          congr 1
          omega
        have h3K2 : (3 : ℚ) ^ (K + 2 + r) = (3 : ℚ) ^ K * 9 * (3 : ℚ) ^ r := by
          have : (9 : ℚ) = (3 : ℚ) ^ 2 := by norm_num
          rw [this, ← pow_add, ← pow_add]
        have h3K3 : (3 : ℚ) ^ (K + 2 + r) = (3 : ℚ) ^ (K + 2) * (3 : ℚ) ^ r := by
          rw [← pow_add]
        have h3Kne : (3 : ℚ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [mul_add, mul_add]
        have t1 : (2 * (3 : ℚ) ^ (K + 2 + r)) * ((q : ℚ) / 3 * 1) =
            2 * (3 : ℚ) ^ (K + 1 + r) * (q : ℤ) := by
          rw [h3K1]
          push_cast
          ring
        have t2 : (2 * (3 : ℚ) ^ (K + 2 + r)) * ((q : ℚ) / 3 * (5 / 6 * (2 / 3 : ℚ) ^ K)) =
            5 * (3 : ℚ) ^ r * (2 : ℚ) ^ K * (q : ℤ) := by
          rw [h3K2, div_pow]
          push_cast
          field_simp [h3Kne]
          ring
        have t3 : (2 * (3 : ℚ) ^ (K + 2 + r)) * ((1 - w) * (a 0 : ℚ)) =
            2 * (3 : ℚ) ^ (K + 2) * (D3r : ℚ) * (a 0 : ℚ) := by
          rw [h3K3]
          calc
            2 * ((3 : ℚ) ^ (K + 2) * (3 : ℚ) ^ r) * ((1 - w) * (a 0 : ℚ))
                = 2 * (3 : ℚ) ^ (K + 2) * ((1 - w) * (3 : ℚ) ^ r) * (a 0 : ℚ) := by ring
            _ = 2 * (3 : ℚ) ^ (K + 2) * (D3r : ℚ) * (a 0 : ℚ) := by rw [h1w_eq]
        linear_combination -(t1 + t2 + t3)
      have hB_eq : (B : ℚ) = (2 * (3 : ℚ) ^ (K + 2 + r)) *
          (((q : ℚ) / 3) * ((1 / 6 : ℚ) * (2 / 3 : ℚ) ^ K) * (1 - w)) := by
        dsimp only [B]
        push_cast
        have h3K2 : (3 : ℚ) ^ (K + 2 + r) = (3 : ℚ) ^ K * 9 * (3 : ℚ) ^ r := by
          have : (9 : ℚ) = (3 : ℚ) ^ 2 := by norm_num
          rw [this, ← pow_add, ← pow_add]
        have h3Kne : (3 : ℚ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [h3K2, div_pow]
        calc
          (q : ℚ) * (2 : ℚ) ^ K * (D3r : ℚ)
              = (q : ℚ) * (2 : ℚ) ^ K * ((1 - w) * (3 : ℚ) ^ r) := by rw [h1w_eq]
          _ = 2 * ((3 : ℚ) ^ K * 9 * (3 : ℚ) ^ r) *
                ((q : ℚ) / 3 * (1 / 6 * ((2 : ℚ) ^ K / (3 : ℚ) ^ K)) * (1 - w)) := by
              field_simp [h3Kne]
              ring
      have hZ_eq : (Zm : ℚ) = (2 * (3 : ℚ) ^ (K + 2 + r)) *
          ((1 - w) * (a (r * 2 ^ m) : ℚ) +
            ((q : ℚ) / 3) * (1 + (5 / 6 : ℚ) * (2 / 3 : ℚ) ^ K)) := by
        dsimp only [Zm]
        push_cast
        have h3K1 : (3 : ℚ) ^ (K + 2 + r) = (3 : ℚ) ^ (K + 1 + r) * 3 := by
          rw [← pow_succ]
          congr 1
          omega
        have h3K2 : (3 : ℚ) ^ (K + 2 + r) = (3 : ℚ) ^ K * 9 * (3 : ℚ) ^ r := by
          have : (9 : ℚ) = (3 : ℚ) ^ 2 := by norm_num
          rw [this, ← pow_add, ← pow_add]
        have h3K3 : (3 : ℚ) ^ (K + 2 + r) = (3 : ℚ) ^ (K + 2) * (3 : ℚ) ^ r := by
          rw [← pow_add]
        have h3Kne : (3 : ℚ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
        have t1 : (2 * (3 : ℚ) ^ (K + 2 + r)) * ((1 - w) * (a (r * 2 ^ m) : ℚ)) =
            2 * (3 : ℚ) ^ (K + 2) * (D3r : ℚ) * (a (r * 2 ^ m) : ℚ) := by
          rw [h3K3]
          calc
            2 * ((3 : ℚ) ^ (K + 2) * (3 : ℚ) ^ r) * ((1 - w) * (a (r * 2 ^ m) : ℚ))
                = 2 * (3 : ℚ) ^ (K + 2) * ((1 - w) * (3 : ℚ) ^ r) * (a (r * 2 ^ m) : ℚ) := by ring
            _ = 2 * (3 : ℚ) ^ (K + 2) * (D3r : ℚ) * (a (r * 2 ^ m) : ℚ) := by rw [h1w_eq]
        have t2 : (2 * (3 : ℚ) ^ (K + 2 + r)) * ((q : ℚ) / 3 * 1) =
            2 * (3 : ℚ) ^ (K + 1 + r) * (q : ℚ) := by
          rw [h3K1]
          ring
        have t3 : (2 * (3 : ℚ) ^ (K + 2 + r)) * ((q : ℚ) / 3 * (5 / 6 * (2 / 3 : ℚ) ^ K)) =
            5 * (3 : ℚ) ^ r * (2 : ℚ) ^ K * (q : ℚ) := by
          rw [h3K2, div_pow]
          field_simp [h3Kne]
          ring
        linear_combination -(t1 + t2 + t3)
      have hwm : (3 : ℚ) ^ (r * 2 ^ m) * w ^ (2 ^ m) = (2 : ℚ) ^ (r * 2 ^ m) := by
        dsimp only [w]
        rw [← pow_mul, div_pow]
        have h3ne : (3 : ℚ) ^ (r * 2 ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [h3ne]
      rw [hA_eq, hB_eq, hZ_eq]
      calc
        2 * (3 : ℚ) ^ (K + 2 + r) * ((q : ℚ) / 3 * (1 + 5 / 6 * (2 / 3 : ℚ) ^ K) + (1 - w) * (a 0 : ℚ)) *
            (3 : ℚ) ^ (r * 2 ^ m) +
          2 * (3 : ℚ) ^ (K + 2 + r) * ((q : ℚ) / 3 * (1 / 6 * (2 / 3 : ℚ) ^ K) * (1 - w)) *
            ((3 : ℚ) ^ (r * 2 ^ m) * tmProd m w)
            = 2 * (3 : ℚ) ^ (K + 2 + r) * (3 : ℚ) ^ (r * 2 ^ m) *
                (w ^ (2 ^ m) * ((1 - w) * (a (r * 2 ^ m) : ℚ) +
                  (q : ℚ) / 3 * (1 + 5 / 6 * (2 / 3 : ℚ) ^ K))) := by
              linear_combination -(2 * (3 : ℚ) ^ (K + 2 + r) * (3 : ℚ) ^ (r * 2 ^ m)) * hmul'
        _ = ((3 : ℚ) ^ (r * 2 ^ m) * w ^ (2 ^ m)) *
              (2 * (3 : ℚ) ^ (K + 2 + r) *
                ((1 - w) * (a (r * 2 ^ m) : ℚ) + (q : ℚ) / 3 * (1 + 5 / 6 * (2 / 3 : ℚ) ^ K))) := by
              ring
        _ = (2 : ℚ) ^ (r * 2 ^ m) *
              (2 * (3 : ℚ) ^ (K + 2 + r) *
                ((1 - w) * (a (r * 2 ^ m) : ℚ) + (q : ℚ) / 3 * (1 + 5 / 6 * (2 / 3 : ℚ) ^ K))) := by
              rw [hwm]
    exact_mod_cast hrat
  obtain ⟨m, hm⟩ := thueMorse_product_2adic_irrational hr A B hB_ne
  exact hm (hall m)

end DiophantineExponentAndThueMorseExclusion
