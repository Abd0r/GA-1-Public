import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# Bilateral Arithmetic Exclusion (`BilateralGapClosure`)

Standalone zero-`sorry` Lean 4 formalization of:
1. `backward_step_v3`: `2^h * H = 3^h * G + 3^(h-1)` uniquely determines `v_3(H) = h - 1`.
2. `backward_word_congruence`: `2^t * H = 3^t * G + A → 2^t * H ≡ A [ZMOD 3^t]`.
3. `bilateral_orbit_hits_band`: any unbounded `X` with `X (n+1) ≤ (81/16) * X n` and
   `X (n+1) ≤ (3/2)^(h n) * X n` hits `[T, (81/16)*T)` with accumulated backward-step
   length `t n ≥ ℓ` whenever `(3/2)^ℓ * X 0 ≤ T`.
4. `unbounded_empty_bilateral_bands_contradicts_survivor`: empty bilateral bands
   `B(T_j; k_j, ℓ_j) = ∅` with `T_j → ∞` contradict any infinite survivor.
5. `crt_interval_count`: exact CRT count on `[L, U]` for coprime moduli `m1, m2 ≥ 1`.
-/

namespace BilateralGapClosure

/-- 1. Backward step 3-adic valuation recovery:
`2^h * H = 3^h * G + 3^(h-1)` with `1 ≤ h` implies `3^(h-1) ∣ H` and `¬ 3^h ∣ H`. -/
theorem backward_step_v3 {G H : ℤ} {h : ℕ} (hh : 1 ≤ h)
    (heq : (2 ^ h : ℤ) * H = (3 ^ h : ℤ) * G + (3 ^ (h - 1) : ℤ)) :
    (3 ^ (h - 1) : ℤ) ∣ H ∧ ¬ ((3 ^ h : ℤ) ∣ H) := by
  have hrhs : (3 ^ h : ℤ) * G + (3 ^ (h - 1) : ℤ) = (3 ^ (h - 1) : ℤ) * (3 * G + 1) := by
    conv_lhs => arg 1; arg 1; rw [show h = (h - 1) + 1 by omega, pow_add, pow_one]
    ring
  rw [hrhs] at heq
  have h23 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have hcop : IsCoprime ((3 ^ (h - 1) : ℤ)) (2 ^ h : ℤ) := h23.pow_left.pow_right
  have hdvd : (3 ^ (h - 1) : ℤ) ∣ H := hcop.dvd_of_dvd_mul_left ⟨3 * G + 1, heq⟩
  refine ⟨hdvd, ?_⟩
  intro ⟨K, hK⟩
  rw [hK] at heq
  have hdiv : (3 ^ (h - 1) : ℤ) * ((2 ^ h : ℤ) * 3 * K) =
      (3 ^ (h - 1) : ℤ) * (3 * G + 1) := by
    conv_lhs at heq => arg 2; arg 1; rw [show h = (h - 1) + 1 by omega, pow_add, pow_one]
    linarith
  have hpow_ne : (3 ^ (h - 1) : ℤ) ≠ 0 := by positivity
  have hcancel := mul_left_cancel₀ hpow_ne hdiv
  have h3 : (3 : ℤ) ∣ 1 := ⟨(2 ^ h : ℤ) * K - G, by linarith⟩
  norm_num at h3

/-- 2. Backward word congruence: `2^t * H = 3^t * G + A` implies `2^t * H ≡ A [ZMOD 3^t]`. -/
theorem backward_word_congruence {G H A : ℤ} {t : ℕ}
    (heq : (2 ^ t : ℤ) * H = (3 ^ t : ℤ) * G + A) :
    (2 ^ t : ℤ) * H ≡ A [ZMOD (3 ^ t : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-G, by linarith⟩

private lemma orbit_hits_every_band (X : ℕ → ℝ)
    (hup : ∀ n, X (n + 1) ≤ (81 / 16 : ℝ) * X n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B ≤ X n)
    {T : ℝ} (hT : X 0 < T) :
    ∃ n : ℕ, T ≤ X n ∧ X n < (81 / 16 : ℝ) * T := by
  classical
  let n := Nat.find (hunb T)
  have hn : T ≤ X n := Nat.find_spec (hunb T)
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn
    linarith
  have hm_lt : X (n - 1) < T := by
    by_contra hge
    push Not at hge
    exact Nat.find_min (hunb T) (by omega : n - 1 < n) hge
  have hstep : X n ≤ (81 / 16 : ℝ) * X (n - 1) := by
    have := hup (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this
  refine ⟨n, hn, ?_⟩
  have hmul : (81 / 16 : ℝ) * X (n - 1) < (81 / 16 : ℝ) * T := by linarith
  exact lt_of_le_of_lt hstep hmul

private lemma orbit_le_three_halves_pow (X : ℕ → ℝ) (h : ℕ → ℕ)
    (hstep : ∀ n, X (n + 1) ≤ (3 / 2 : ℝ) ^ (h n) * X n) (n : ℕ) :
    X n ≤ (3 / 2 : ℝ) ^ (∑ i ∈ Finset.range n, h i) * X 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_add, mul_comm ((3 / 2 : ℝ) ^ _)]
    calc X (n + 1) ≤ (3 / 2 : ℝ) ^ (h n) * X n := hstep n
      _ ≤ (3 / 2 : ℝ) ^ (h n) * ((3 / 2 : ℝ) ^ (∑ i ∈ Finset.range n, h i) * X 0) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((3 / 2 : ℝ) ^ (h n) * (3 / 2 : ℝ) ^ (∑ i ∈ Finset.range n, h i)) * X 0 := by ring

/-- 3. Bilateral band-hitting theorem:
If `X 0 > 0`, `X (n+1) ≤ (81/16) * X n`, `X (n+1) ≤ (3/2)^(h n) * X n`, and `X` is unbounded,
then for every `T > X 0` and `ℓ` with `(3/2)^ℓ * X 0 ≤ T`, there exists `n` such that
`T ≤ X n < (81/16) * T` and `ℓ ≤ ∑ i < n, h i`. -/
theorem bilateral_orbit_hits_band (X : ℕ → ℝ) (h : ℕ → ℕ)
    (hX0 : 0 < X 0)
    (hup : ∀ n, X (n + 1) ≤ (81 / 16 : ℝ) * X n)
    (hstep : ∀ n, X (n + 1) ≤ (3 / 2 : ℝ) ^ (h n) * X n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B ≤ X n)
    {T : ℝ} (hT : X 0 < T) {ℓ : ℕ} (hℓ : (3 / 2 : ℝ) ^ ℓ * X 0 ≤ T) :
    ∃ n : ℕ, T ≤ X n ∧ X n < (81 / 16 : ℝ) * T ∧ ℓ ≤ ∑ i ∈ Finset.range n, h i := by
  obtain ⟨n, hn1, hn2⟩ := orbit_hits_every_band X hup hunb hT
  have hpow_le : (3 / 2 : ℝ) ^ ℓ * X 0 ≤ (3 / 2 : ℝ) ^ (∑ i ∈ Finset.range n, h i) * X 0 :=
    le_trans hℓ (le_trans hn1 (orbit_le_three_halves_pow X h hstep n))
  have hpow_le' : (3 / 2 : ℝ) ^ ℓ ≤ (3 / 2 : ℝ) ^ (∑ i ∈ Finset.range n, h i) :=
    le_of_mul_le_mul_right hpow_le hX0
  have hℓ_le : ℓ ≤ ∑ i ∈ Finset.range n, h i := by
    by_contra hlt
    have hgt : ∑ i ∈ Finset.range n, h i < ℓ := by omega
    have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3 / 2) hgt
    linarith
  exact ⟨n, hn1, hn2, hℓ_le⟩

/-- 4. Empty bilateral bands contradict the existence of an infinite survivor. -/
theorem unbounded_empty_bilateral_bands_contradicts_survivor (X : ℕ → ℝ) (h : ℕ → ℕ)
    (hX0 : 0 < X 0)
    (hup : ∀ n, X (n + 1) ≤ (81 / 16 : ℝ) * X n)
    (hstep : ∀ n, X (n + 1) ≤ (3 / 2 : ℝ) ^ (h n) * X n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B ≤ X n)
    (SurvivesBilateral : ℝ → ℕ → ℕ → Prop)
    (hsurv : ∀ n k ℓ, ℓ ≤ ∑ i ∈ Finset.range n, h i → SurvivesBilateral (X n) k ℓ)
    (Tseq : ℕ → ℝ) (kseq ℓseq : ℕ → ℕ)
    (hT_unb : ∀ M : ℝ, ∃ j : ℕ, M < Tseq j)
    (hℓ_bound : ∀ j : ℕ, (3 / 2 : ℝ) ^ (ℓseq j) * X 0 ≤ Tseq j)
    (hempty : ∀ j : ℕ, ¬ ∃ x : ℝ, Tseq j ≤ x ∧ x < (81 / 16 : ℝ) * Tseq j ∧
      SurvivesBilateral x (kseq j) (ℓseq j)) :
    False := by
  obtain ⟨j, hj⟩ := hT_unb (X 0)
  obtain ⟨n, hn1, hn2, hn3⟩ := bilateral_orbit_hits_band X h hX0 hup hstep hunb hj (hℓ_bound j)
  exact hempty j ⟨X n, hn1, hn2, hsurv n (kseq j) (ℓseq j) hn3⟩

private lemma interval_residue_count (L U c m : ℤ) (hm : 1 ≤ m) :
    ((Finset.Icc L U).filter (fun G => G ≡ c [ZMOD m])).card =
      Int.toNat ((U - c) / m - (L - 1 - c) / m) := by
  let A : ℤ := (L - 1 - c) / m + 1
  let B : ℤ := (U - c) / m
  have hm_pos : 0 < m := by omega
  have hbij : (Finset.Icc L U).filter (fun G => G ≡ c [ZMOD m]) =
      (Finset.Icc A B).image (fun k => c + m * k) := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hLG, hGU⟩, hmod⟩
      have hdvd : m ∣ G - c := Int.modEq_iff_dvd.mp hmod.symm
      rcases hdvd with ⟨k, hk⟩
      have hG_eq : G = c + m * k := by linarith
      refine ⟨k, ⟨?_, ?_⟩, hG_eq.symm⟩
      · have hlt : L - 1 - c < m * k := by linarith
        have hdiv : (L - 1 - c) / m < k := (Int.ediv_lt_iff_lt_mul hm_pos).mpr (by linarith)
        omega
      · have hle : m * k ≤ U - c := by linarith
        exact (Int.le_ediv_iff_mul_le hm_pos).mpr (by linarith)
    · rintro ⟨k, ⟨hkA, hkB⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hdiv : (L - 1 - c) / m < k := by omega
        have hlt : L - 1 - c < m * k := by
          have := (Int.ediv_lt_iff_lt_mul hm_pos).mp hdiv
          linarith
        linarith
      · have hmul : k * m ≤ U - c := (Int.le_ediv_iff_mul_le hm_pos).mp hkB
        linarith
      · rw [Int.modEq_iff_dvd]
        exact ⟨-k, by ring⟩
  rw [hbij, Finset.card_image_of_injective _ (fun k1 k2 h => by
    have : m * k1 = m * k2 := by linarith
    exact mul_left_cancel₀ (by omega : m ≠ 0) this)]
  rw [Int.card_Icc]
  congr 1
  dsimp [A, B]
  ring

/-- 5. CRT interval count:
For coprime `m1, m2 ≥ 1`, there exists `c : ℤ` with `c ≡ a [ZMOD m1]` and `c ≡ b [ZMOD m2]`
such that the number of `G ∈ [L, U]` satisfying `G ≡ a [ZMOD m1] ∧ G ≡ b [ZMOD m2]` equals
`Int.toNat ((U - c) / (m1 * m2) - (L - 1 - c) / (m1 * m2))`. -/
theorem crt_interval_count (L U a b m1 m2 : ℤ) (_hLU : L ≤ U) (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2)
    (hgcd : Int.gcd m1 m2 = 1) :
    ∃ c : ℤ, c ≡ a [ZMOD m1] ∧ c ≡ b [ZMOD m2] ∧
      ((Finset.Icc L U).filter (fun G => G ≡ a [ZMOD m1] ∧ G ≡ b [ZMOD m2])).card =
        Int.toNat ((U - c) / (m1 * m2) - (L - 1 - c) / (m1 * m2)) := by
  have hbez : Int.gcdA m1 m2 * m1 + Int.gcdB m1 m2 * m2 = 1 := by
    have h := Int.gcd_eq_gcd_ab m1 m2
    rw [hgcd] at h
    norm_num at h
    linarith
  have hcop : IsCoprime m1 m2 := ⟨Int.gcdA m1 m2, Int.gcdB m1 m2, hbez⟩
  let c : ℤ := b * (Int.gcdA m1 m2 * m1) + a * (Int.gcdB m1 m2 * m2)
  have hca : c ≡ a [ZMOD m1] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨Int.gcdA m1 m2 * (a - b), ?_⟩
    have h1 : Int.gcdB m1 m2 * m2 = 1 - Int.gcdA m1 m2 * m1 := by linarith
    dsimp [c]
    rw [h1]
    ring
  have hcb : c ≡ b [ZMOD m2] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨Int.gcdB m1 m2 * (b - a), ?_⟩
    have h1 : Int.gcdA m1 m2 * m1 = 1 - Int.gcdB m1 m2 * m2 := by linarith
    dsimp [c]
    rw [h1]
    ring
  refine ⟨c, hca, hcb, ?_⟩
  have hfilt : (Finset.Icc L U).filter (fun G => G ≡ a [ZMOD m1] ∧ G ≡ b [ZMOD m2]) =
      (Finset.Icc L U).filter (fun G => G ≡ c [ZMOD (m1 * m2)]) := by
    ext G
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨ha, hb⟩
      have hd1' : m1 ∣ c - G := Int.modEq_iff_dvd.mp (ha.trans hca.symm)
      have hd2' : m2 ∣ c - G := Int.modEq_iff_dvd.mp (hb.trans hcb.symm)
      rw [Int.modEq_iff_dvd]
      exact hcop.mul_dvd hd1' hd2'
    · intro hc
      have hd : m1 * m2 ∣ c - G := Int.modEq_iff_dvd.mp hc
      refine ⟨?_, ?_⟩
      · have h1 : G ≡ c [ZMOD m1] := Int.modEq_iff_dvd.mpr (dvd_trans (dvd_mul_right m1 m2) hd)
        exact h1.trans hca
      · have h2 : G ≡ c [ZMOD m2] := Int.modEq_iff_dvd.mpr (dvd_trans (dvd_mul_left m2 m1) hd)
        exact h2.trans hcb
  rw [hfilt]
  exact interval_residue_count L U c (m1 * m2) (by nlinarith)

end BilateralGapClosure
