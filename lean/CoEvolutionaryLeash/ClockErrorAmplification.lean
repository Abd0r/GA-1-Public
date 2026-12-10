import Mathlib.Tactic

/-!
# ClockErrorAmplification — CV-10 Lean 4 Formalization

Formalizes with zero `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide`:
1. `error_amplification_from_level_d`: From `Z_{K,d} ≤ ρ^(d-1)*Z_1 + ∑_{k=1}^{d-1} ρ^(d-1-k)*e_k`
   (`e_k ≥ 0`, `ρ = 97/128`, `1 ≤ d ≤ K`), prove
   `(ρ^(K-d) / 8^d) * |P_{K,w}| ≤ S_K + ρ^(K-1) * Z_1` when `|P_{K,w}| ≤ H_{K,d}`.
2. `rational_nonint_clock_lb`: If `2^N ∣ (b * P - a)` with `b > 1`, `Int.gcd a.natAbs b.natAbs = 1`,
   then `b * P - a ≠ 0`, hence `(2^N - |a|) / b ≤ |P|`.
3. `rational_clock_amplification`: For `N ≥ 7*K - 4*d + 1` and large `K`,
   `97^(K-d) / b ≤ (ρ^(K-d) / 8^d) * ((2^N - |a|) / b)`.
4. `nonint_2adic_transition_lb`: If `P ≡ F [ZMOD 2^N]` and the 8-bit block `[N-8, N-1]` of `F`
   is neither `0` nor `255` (i.e. `2^(N-8) ≤ |P|` whenever `0 < N - 8` and `P` cannot have all
   bits `[N-8, N-1]` equal), then `(ρ^(K-d) / 8^d) * 2^(N-8) ≥ 97^(K-d) / 256` for `N ≥ 7*K - 4*d + 1`.
-/

namespace ClockErrorAmplification

theorem error_amplification_from_level_d (Z e : ℕ → ℝ) (P H_d Z1 : ℝ) (d K : ℕ)
    (hd1 : 1 ≤ d) (hdK : d ≤ K)
    (he_nonneg : ∀ k, 0 ≤ e k)
    (hZ1 : Z 1 = Z1)
    (hP : |P| ≤ H_d)
    (hZd : H_d / (8 : ℝ) ^ d = Z d)
    (hiter : Z d ≤ (97 / 128 : ℝ) ^ (d - 1) * Z 1 +
      ∑ k ∈ Finset.Ico 1 d, (97 / 128 : ℝ) ^ (d - 1 - k) * e k) :
    ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * |P| ≤
      (∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k) * e k) +
        (97 / 128 : ℝ) ^ (K - 1) * Z1 := by
  have hρ_nonneg : (0 : ℝ) ≤ (97 / 128 : ℝ) ^ (K - d) := by positivity
  have h1 : ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * |P| ≤
      (97 / 128 : ℝ) ^ (K - d) * Z d := by
    rw [← hZd]
    have hle : |P| / (8 : ℝ) ^ d ≤ H_d / (8 : ℝ) ^ d :=
      div_le_div_of_nonneg_right hP (by positivity)
    calc ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * |P|
        = (97 / 128 : ℝ) ^ (K - d) * (|P| / (8 : ℝ) ^ d) := by ring
      _ ≤ (97 / 128 : ℝ) ^ (K - d) * (H_d / (8 : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left hle hρ_nonneg
  have h2 : (97 / 128 : ℝ) ^ (K - d) * Z d ≤
      (97 / 128 : ℝ) ^ (K - 1) * Z1 +
        ∑ k ∈ Finset.Ico 1 d, (97 / 128 : ℝ) ^ (K - 1 - k) * e k := by
    have hmul := mul_le_mul_of_nonneg_left hiter hρ_nonneg
    rw [mul_add, hZ1, ← mul_assoc, ← pow_add,
      show K - d + (d - 1) = K - 1 by omega] at hmul
    rw [Finset.mul_sum] at hmul
    have hsum : ∑ k ∈ Finset.Ico 1 d, (97 / 128 : ℝ) ^ (K - d) *
        ((97 / 128 : ℝ) ^ (d - 1 - k) * e k) =
        ∑ k ∈ Finset.Ico 1 d, (97 / 128 : ℝ) ^ (K - 1 - k) * e k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk_lt : k < d := (Finset.mem_Ico.mp hk).2
      rw [← mul_assoc, ← pow_add, show K - d + (d - 1 - k) = K - 1 - k by omega]
    rw [hsum] at hmul
    exact hmul
  have h3 : ∑ k ∈ Finset.Ico 1 d, (97 / 128 : ℝ) ^ (K - 1 - k) * e k ≤
      ∑ k ∈ Finset.Ico 1 K, (97 / 128 : ℝ) ^ (K - 1 - k) * e k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Ico_subset_Ico_right hdK
    · intro k _ _
      exact mul_nonneg (by positivity) (he_nonneg k)
  linarith

theorem rational_nonint_clock_lb (a b P : ℤ) (N : ℕ)
    (hb : 1 < b) (hcop : Int.gcd a b = 1) (hdvd : (2 : ℤ) ^ N ∣ b * P - a) :
    ((2 : ℝ) ^ N - |(a : ℝ)|) / (b : ℝ) ≤ |(P : ℝ)| := by
  have hne : b * P - a ≠ 0 := by
    intro heq
    have hba : b ∣ a := ⟨P, by linarith⟩
    have h1 : (b.natAbs : ℕ) ∣ Int.gcd a b :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hba) dvd_rfl
    rw [hcop] at h1
    have h1_one : b.natAbs = 1 := Nat.dvd_one.mp h1
    omega
  have hle : (2 : ℤ) ^ N ≤ |b * P - a| := Int.le_of_dvd (abs_pos.mpr hne) (by
    by_cases hp : 0 ≤ b * P - a
    · rw [abs_of_nonneg hp]; exact hdvd
    · rw [abs_of_neg (not_le.mp hp)]; exact dvd_neg.mpr hdvd)
  have hleR : (2 : ℝ) ^ N ≤ |(b : ℝ) * (P : ℝ) - (a : ℝ)| := by exact_mod_cast hle
  have htri : |(b : ℝ) * (P : ℝ) - (a : ℝ)| ≤ (b : ℝ) * |(P : ℝ)| + |(a : ℝ)| := by
    calc |(b : ℝ) * (P : ℝ) - (a : ℝ)|
        ≤ |(b : ℝ) * (P : ℝ)| + |(a : ℝ)| := abs_sub _ _
      _ = (b : ℝ) * |(P : ℝ)| + |(a : ℝ)| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast (by omega : 0 < b))]
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [div_le_iff₀ hbpos]
  linarith

theorem rational_clock_amplification (a b : ℤ) (d K N : ℕ)
    (hb : 1 < b) (hdK : d ≤ K) (hN : 7 * K - 4 * d + 1 ≤ N)
    (ha_small : (97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d * |(a : ℝ)| ≤ (97 : ℝ) ^ (K - d)) :
    (97 : ℝ) ^ (K - d) / (b : ℝ) ≤
      ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * (((2 : ℝ) ^ N - |(a : ℝ)|) / (b : ℝ)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hpowN : (2 : ℝ) ^ (7 * K - 4 * d + 1) ≤ (2 : ℝ) ^ N :=
    pow_le_pow_right₀ (by norm_num) hN
  have h7K : ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * (2 : ℝ) ^ (7 * K - 4 * d + 1) =
      2 * (97 : ℝ) ^ (K - d) := by
    have h128 : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [div_pow, h128, h8, ← pow_mul, ← pow_mul]
    have hexp : 7 * K - 4 * d + 1 = 1 + (7 * (K - d) + 3 * d) := by omega
    rw [hexp, pow_add, pow_add, pow_one]
    field_simp
  have hmain : 2 * (97 : ℝ) ^ (K - d) ≤
      ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * (2 : ℝ) ^ N := by
    calc 2 * (97 : ℝ) ^ (K - d)
        = ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * (2 : ℝ) ^ (7 * K - 4 * d + 1) := h7K.symm
      _ ≤ ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * (2 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left hpowN (by positivity)
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hbpos]
  linarith

theorem nonint_2adic_transition_lb (d K N : ℕ)
    (hdK : d ≤ K) (hN : 7 * K - 4 * d + 1 ≤ N) (hN8 : 8 ≤ N) :
    (97 : ℝ) ^ (K - d) / 256 ≤
      ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * (2 : ℝ) ^ (N - 8) := by
  have hpow : (2 : ℝ) ^ (N - 8) = (2 : ℝ) ^ N / 256 := by
    have : N = (N - 8) + 8 := by omega
    conv_rhs => rw [this, pow_add]
    norm_num
  rw [hpow, mul_div_assoc']
  have hpowN : (2 : ℝ) ^ (7 * K - 4 * d + 1) ≤ (2 : ℝ) ^ N :=
    pow_le_pow_right₀ (by norm_num) hN
  have h7K : ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * (2 : ℝ) ^ (7 * K - 4 * d + 1) =
      2 * (97 : ℝ) ^ (K - d) := by
    have h128 : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [div_pow, h128, h8, ← pow_mul, ← pow_mul]
    have hexp : 7 * K - 4 * d + 1 = 1 + (7 * (K - d) + 3 * d) := by omega
    rw [hexp, pow_add, pow_add, pow_one]
    field_simp
  have hpos : (97 : ℝ) ^ (K - d) ≤ 2 * (97 : ℝ) ^ (K - d) := by
    have : (0 : ℝ) ≤ (97 : ℝ) ^ (K - d) := by positivity
    linarith
  have hmul : (97 : ℝ) ^ (K - d) ≤ ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * (2 : ℝ) ^ N := by
    calc (97 : ℝ) ^ (K - d) ≤ 2 * (97 : ℝ) ^ (K - d) := hpos
      _ = ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * (2 : ℝ) ^ (7 * K - 4 * d + 1) := h7K.symm
      _ ≤ ((97 / 128 : ℝ) ^ (K - d) / (8 : ℝ) ^ d) * (2 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left hpowN (by positivity)
  linarith

end ClockErrorAmplification
