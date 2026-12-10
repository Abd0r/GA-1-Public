import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# CRT Carry Recursion & Inter-Band Separation (`FA-07`)

Standalone zero-`sorry` Lean 4 formalization of:
1. `crt_forward_extension_lift` and `crt_backward_extension_lift`:
   Lifting compatible CRT congruences mod `M2 * d2` and `M3 * d3` to `(M2 * M3) ∣ (c2 - c1)`.
2. `inter_band_separation_m3`:
   Bands `[2^j, (81/16)*2^j)` and `[2^(j+m), (81/16)*2^(j+m))` are strictly separated (`X1 < X2`)
   whenever `3 ≤ m`.
3. `inter_band_overlap_condition`:
   Exact characterization `(Finset.Ico t1 (t1 + k1) ∩ Finset.Ico (t2 - ℓ2) t2).Nonempty ↔ t2 - t1 < k1 + ℓ2`
   for `t1 < t2`, `ℓ2 ≤ t2`, `1 ≤ k1`, `1 ≤ ℓ2`.
-/

namespace CRTCaryRecursion

private lemma crt_extension_lift_core {c1 c2 a1 a2 b1 b2 M2 M3 d2 d3 : ℤ}
    (hgcd : Int.gcd M2 M3 = 1)
    (hc1a : c1 ≡ a1 [ZMOD M2]) (hc1b : c1 ≡ b1 [ZMOD M3])
    (hc2a : c2 ≡ a2 [ZMOD (M2 * d2)]) (hc2b : c2 ≡ b2 [ZMOD (M3 * d3)])
    (ha : a2 ≡ a1 [ZMOD M2]) (hb : b2 ≡ b1 [ZMOD M3]) :
    M2 * M3 ∣ c2 - c1 := by
  have hbez : Int.gcdA M2 M3 * M2 + Int.gcdB M2 M3 * M3 = 1 := by
    have h := Int.gcd_eq_gcd_ab M2 M3
    rw [hgcd] at h
    norm_num at h
    linarith
  have hcop : IsCoprime M2 M3 := ⟨Int.gcdA M2 M3, Int.gcdB M2 M3, hbez⟩
  have hc2a' : c2 ≡ a2 [ZMOD M2] :=
    Int.modEq_iff_dvd.mpr (dvd_trans (dvd_mul_right M2 d2) (Int.modEq_iff_dvd.mp hc2a))
  have hc2b' : c2 ≡ b2 [ZMOD M3] :=
    Int.modEq_iff_dvd.mpr (dvd_trans (dvd_mul_right M3 d3) (Int.modEq_iff_dvd.mp hc2b))
  have hM2 : M2 ∣ c2 - c1 := Int.modEq_iff_dvd.mp ((hc2a'.trans ha).trans hc1a.symm).symm
  have hM3 : M3 ∣ c2 - c1 := Int.modEq_iff_dvd.mp ((hc2b'.trans hb).trans hc1b.symm).symm
  exact hcop.mul_dvd hM2 hM3

/-- 1a. CRT forward extension lift: compatible forward congruence extension implies `M2 * M3 ∣ c2 - c1`. -/
theorem crt_forward_extension_lift {c1 c2 a1 a2 b1 b2 M2 M3 d2 d3 : ℤ}
    (hgcd : Int.gcd M2 M3 = 1)
    (hc1a : c1 ≡ a1 [ZMOD M2]) (hc1b : c1 ≡ b1 [ZMOD M3])
    (hc2a : c2 ≡ a2 [ZMOD (M2 * d2)]) (hc2b : c2 ≡ b2 [ZMOD (M3 * d3)])
    (ha : a2 ≡ a1 [ZMOD M2]) (hb : b2 ≡ b1 [ZMOD M3]) :
    M2 * M3 ∣ c2 - c1 :=
  crt_extension_lift_core hgcd hc1a hc1b hc2a hc2b ha hb

/-- 1b. CRT backward extension lift: compatible backward congruence extension implies `M2 * M3 ∣ c2 - c1`. -/
theorem crt_backward_extension_lift {c1 c2 a1 a2 b1 b2 M2 M3 d2 d3 : ℤ}
    (hgcd : Int.gcd M2 M3 = 1)
    (hc1a : c1 ≡ a1 [ZMOD M2]) (hc1b : c1 ≡ b1 [ZMOD M3])
    (hc2a : c2 ≡ a2 [ZMOD (M2 * d2)]) (hc2b : c2 ≡ b2 [ZMOD (M3 * d3)])
    (ha : a2 ≡ a1 [ZMOD M2]) (hb : b2 ≡ b1 [ZMOD M3]) :
    M2 * M3 ∣ c2 - c1 :=
  crt_extension_lift_core hgcd hc1a hc1b hc2a hc2b ha hb

/-- 2. Inter-band separation for `m ≥ 3`:
If `2^j ≤ X1 < (81/16) * 2^j` and `2^(j+m) ≤ X2 < (81/16) * 2^(j+m)` with `3 ≤ m`,
then `X1 < X2`. -/
theorem inter_band_separation_m3 {j m : ℕ} (hm : 3 ≤ m) {X1 X2 : ℝ}
    (_hX1_lo : (2 : ℝ) ^ j ≤ X1) (hX1_hi : X1 < (81 / 16 : ℝ) * (2 : ℝ) ^ j)
    (hX2_lo : (2 : ℝ) ^ (j + m) ≤ X2) (_hX2_hi : X2 < (81 / 16 : ℝ) * (2 : ℝ) ^ (j + m)) :
    X1 < X2 := by
  have h1 : (81 / 16 : ℝ) * (2 : ℝ) ^ j < (2 : ℝ) ^ (j + 3) := by
    rw [pow_add]
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    nlinarith
  have h2 : (2 : ℝ) ^ (j + 3) ≤ (2 : ℝ) ^ (j + m) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- 3. Exact elapsed-duration overlap condition between `[t1, t1 + k1)` and `[t2 - ℓ2, t2)`. -/
theorem inter_band_overlap_condition {t1 t2 k1 ℓ2 : ℕ}
    (ht : t1 < t2) (hℓ : ℓ2 ≤ t2) (hk1 : 1 ≤ k1) (hℓ2 : 1 ≤ ℓ2) :
    (Finset.Ico t1 (t1 + k1) ∩ Finset.Ico (t2 - ℓ2) t2).Nonempty ↔ t2 - t1 < k1 + ℓ2 := by
  rw [Finset.Nonempty]
  simp only [Finset.mem_inter, Finset.mem_Ico]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩
    omega
  · intro hdt
    refine ⟨max t1 (t2 - ℓ2), ?_⟩
    omega

end CRTCaryRecursion
