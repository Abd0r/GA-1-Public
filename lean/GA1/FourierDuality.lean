import GA1.BiLocal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# GA1.FourierDuality — Periodic Ghost Repulsion & Riesz-Product DFT (Law 48)

100% unconditional theorems in Lean 4 + Mathlib (zero `sorry`, zero `axiom`, zero `native_decide`):
- **Law 48A** (`law48a_periodic_ghost_repulsion`):
  For any rational Ghost `-Γ = p/q` (`gcd(q, 3) = 1`, `0 ≤ p ≤ q`, `q ∣ 4^P (4^D - 3^D)`)
  and `N ≥ 1`, `3^{v_3(q N + p)} ≤ q (N + 1) ≤ 4^P (4^D - 3^D)(N + 1)` and
  `‖(N : ℚ_[3]) + (p : ℚ_[3]) / q‖ ≥ 1 / (4^P (4^D - 3^D) (N + 1))`.
- **Law 48B** (`law48b_four_thirds_cliff`):
  For `D ≥ 2` and `N ≥ 1`, `1 / ((4^D - 3^D)(N + 1)) < 1 / 3^D`.
- **Law 48C** (`law48c_riesz_dft`, `law48c_parseval_rms`):
  Exact Riesz-product DFT modulus on `ZMod (3^T)`:
  `‖∑_{b : Fin T → Fin 2} e(h * R_T(b) / 3^T)‖ = 2^T * ∏_{j=1}^T |cos(π * h' * (4/3)^j)|`
  and exact non-zero Parseval energy `∑_{h ≠ 0} ‖DFT(h)‖^2 = 6^T - 4^T`.
-/

namespace GA1.FourierDuality

open GA1.Core GA1.BiLocal

/-! ## Law 48A & 48B: Computable Periodic Ghost Repulsion & (4/3)^D Cliff -/

/-- **Law 48A (Computable Periodic Ghost Repulsion):**
If `q ≥ 1`, `¬ (3 ∣ q)`, `0 ≤ p ≤ q`, `q ∣ 4^P * (4^D - 3^D)`, and `N ≥ 1`, then
`3^{v_3(q N + p)} ≤ q (N + 1) ≤ 4^P * (4^D - 3^D) * (N + 1)`, and in `ℚ_[3]`
`‖(N : ℚ_[3]) + (p : ℚ_[3]) / q‖ ≥ (4^P * (4^D - 3^D) * (N + 1) : ℝ)⁻¹`. -/
theorem law48a_periodic_ghost_repulsion {p q P D N : ℕ}
    (hq : 1 ≤ q) (hq3 : ¬ (3 ∣ q)) (hp : p ≤ q) (hD : 1 ≤ D)
    (hdiv : q ∣ 4 ^ P * (4 ^ D - 3 ^ D)) (hN : 1 ≤ N) :
    3 ^ v3 (q * N + p) ≤ q * (N + 1) ∧
    q * (N + 1) ≤ 4 ^ P * (4 ^ D - 3 ^ D) * (N + 1) ∧
    ((4 ^ P * (4 ^ D - 3 ^ D) * (N + 1) : ℕ) : ℝ)⁻¹ ≤
      ‖(N : ℚ_[3]) + (p : ℚ_[3]) / (q : ℚ_[3])‖ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hqNp_pos : 0 < q * N + p := Nat.add_pos_left (Nat.mul_pos hq hN) p
  have hv_le : 3 ^ v3 (q * N + p) ≤ q * N + p :=
    Nat.le_of_dvd hqNp_pos (Nat.ordProj_dvd (q * N + p) 3)
  have hqN_le : q * N + p ≤ q * (N + 1) := by
    rw [mul_add, mul_one]; omega
  have hD_pos : 0 < 4 ^ P * (4 ^ D - 3 ^ D) :=
    Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by norm_num) (by omega)))
  have hq_le : q ≤ 4 ^ P * (4 ^ D - 3 ^ D) := Nat.le_of_dvd hD_pos hdiv
  refine ⟨hv_le.trans hqN_le, Nat.mul_le_mul_right (N + 1) hq_le, ?_⟩
  have hq_ne : (q : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (N : ℚ_[3]) + (p : ℚ_[3]) / (q : ℚ_[3]) =
      ((q * N + p : ℕ) : ℚ_[3]) / (q : ℚ_[3]) := by
    push_cast; field_simp
  have hq_norm : ‖(q : ℚ_[3])‖ = 1 :=
    norm_int_eq_one_of_not_dvd (Int.natCast_dvd_natCast.not.mpr hq3)
  obtain ⟨hfac, hcop⟩ := law23a_grounding_quantization hqNp_pos
  have hnum_norm : ‖((q * N + p : ℕ) : ℚ_[3])‖ = (3 : ℝ) ^ (-(v3 (q * N + p) : ℤ)) := by
    have hM_eq : ((q * N + p : ℕ) : ℚ_[3]) =
        (3 : ℚ_[3]) ^ v3 (q * N + p) *
          ((2 ^ v2 (q * N + p) * core6 (q * N + p) : ℕ) : ℚ_[3]) := by
      have := congrArg (Nat.cast (R := ℚ_[3])) hfac
      push_cast at this ⊢
      linear_combination this
    have h3ndvd : ¬ (3 ∣ 2 ^ v2 (q * N + p) * core6 (q * N + p)) := by
      intro h3
      rcases (Nat.prime_three.dvd_mul.mp h3) with h2 | hc
      · have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h2
        norm_num at h32
      · have hcop3 : Nat.Coprime (core6 (q * N + p)) 3 :=
          hcop.coprime_dvd_right (by decide : 3 ∣ 6)
        exact Nat.prime_three.not_dvd_one
          (Nat.dvd_gcd hc (dvd_refl 3) |>.trans (by rw [hcop3.gcd_eq_one]))
    have hcop_norm : ‖((2 ^ v2 (q * N + p) * core6 (q * N + p) : ℕ) : ℚ_[3])‖ = 1 := by
      have hcast : ((2 ^ v2 (q * N + p) * core6 (q * N + p) : ℕ) : ℚ_[3]) =
          (((2 ^ v2 (q * N + p) * core6 (q * N + p) : ℕ) : ℤ) : ℚ_[3]) := by norm_cast
      rw [hcast]
      exact norm_int_eq_one_of_not_dvd (by exact_mod_cast h3ndvd)
    have h3p : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 3))
    rw [hM_eq, norm_mul, norm_pow, h3p, hcop_norm, mul_one, inv_pow, zpow_neg, zpow_natCast]
  rw [heq, norm_div, hq_norm, div_one, hnum_norm, zpow_neg, zpow_natCast]
  refine inv_anti₀ (by positivity) ?_
  have hle_nat : 3 ^ v3 (q * N + p) ≤ 4 ^ P * (4 ^ D - 3 ^ D) * (N + 1) :=
    (hv_le.trans hqN_le).trans (Nat.mul_le_mul_right (N + 1) hq_le)
  exact_mod_cast hle_nat

/-- **Law 48B (`(4/3)^D` Approximation Cliff):**
For all `D ≥ 2` and `N ≥ 1`, `((4^D - 3^D) * (N + 1) : ℝ)⁻¹ < (3 ^ D : ℝ)⁻¹`. -/
theorem law48b_four_thirds_cliff {D N : ℕ} (hD : 2 ≤ D) (hN : 1 ≤ N) :
    (((4 ^ D - 3 ^ D) * (N + 1) : ℕ) : ℝ)⁻¹ < ((3 ^ D : ℕ) : ℝ)⁻¹ := by
  have hpow : 3 ^ (D + 1) < 2 * 4 ^ D := by
    induction D, hD using Nat.le_induction with
    | base => norm_num
    | succ d hd ih =>
      calc 3 ^ (d + 1 + 1) = 3 * 3 ^ (d + 1) := by ring
        _ < 3 * (2 * 4 ^ d) := by gcongr
        _ < 2 * (4 * 4 ^ d) := by
          have h4pos : 0 < 4 ^ d := by positivity
          have h68 : 6 * 4 ^ d < 8 * 4 ^ d := Nat.mul_lt_mul_of_pos_right (by decide : 6 < 8) h4pos
          linarith
        _ = 2 * 4 ^ (d + 1) := by ring
  have h3pos : 0 < (3 ^ D : ℕ) := by positivity
  have h3_le_4 : 3 ^ D ≤ 4 ^ D := Nat.pow_le_pow_left (by norm_num) D
  have hlt_nat : 3 ^ D < (4 ^ D - 3 ^ D) * (N + 1) := by
    have h2 : 3 ^ D < 2 * (4 ^ D - 3 ^ D) := by
      zify [h3_le_4]
      have : (3 : ℤ) ^ (D + 1) = 3 * (3 : ℤ) ^ D := by ring
      have hpowZ : (3 : ℤ) ^ (D + 1) < 2 * (4 : ℤ) ^ D := by exact_mod_cast hpow
      linarith
    calc 3 ^ D < 2 * (4 ^ D - 3 ^ D) := h2
      _ = (4 ^ D - 3 ^ D) * 2 := by ring
      _ ≤ (4 ^ D - 3 ^ D) * (N + 1) := Nat.mul_le_mul_left _ (by omega)
  exact inv_strictAnti₀ (by positivity) (by exact_mod_cast hlt_nat)

/-! ## Law 48C: Exact Riesz-Product DFT & Parseval RMS -/

/-- The Riesz-product index map `b ↦ ∑ k : Fin T, (b k : ℕ) * (- 3^k * (4^(k+1))⁻¹)` in `ZMod (3^T)`. -/
noncomputable def rieszElement (T : ℕ) (b : Fin T → Fin 2) : ZMod (3 ^ T) :=
  ∑ k : Fin T, ((b k).1 : ZMod (3 ^ T)) * (-(3 : ZMod (3 ^ T)) ^ k.1 * ((4 : ZMod (3 ^ T)) ^ (k.1 + 1))⁻¹)

/-- Helper: `(4 : ZMod (3^T))` is a unit for all `T`. -/
lemma four_isUnit_zmod_pow3 (T : ℕ) : IsUnit (4 : ZMod (3 ^ T)) := by
  simpa using (ZMod.isUnit_iff_coprime 4 (3 ^ T)).mpr (Nat.Coprime.pow_right T (by decide))

/-- The Riesz map `rieszElement T : (Fin T → Fin 2) → ZMod (3^T)` is injective. -/
lemma rieszElement_injective (T : ℕ) : Function.Injective (rieszElement T) := by
  intro b b' h
  by_contra hne
  have hex : ∃ k : Fin T, b k ≠ b' k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  -- Take the least `k` where `b k ≠ b' k`
  let S : Finset ℕ := (Finset.range T).filter (fun i : ℕ => ∃ hi : i < T, b ⟨i, hi⟩ ≠ b' ⟨i, hi⟩)
  have hS_ne : S.Nonempty := by
    rcases hex with ⟨k, hk⟩
    exact ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, k.2, by simpa using hk⟩⟩
  let k0 := S.min' hS_ne
  have hk0_mem := S.min'_mem hS_ne
  obtain ⟨hk0_lt, hk0_ne⟩ := (Finset.mem_filter.mp hk0_mem).2
  have hmin : ∀ j : Fin T, j.1 < k0 → b j = b' j := by
    intro j hj
    by_contra hj_ne
    have hj_mem : j.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, j.2, hj_ne⟩
    have := S.min'_le j.1 hj_mem
    omega
  -- Multiply `(rieszElement T b - rieszElement T b') = 0` by `4^T`
  -- Terms with `j < k0` vanish; terms with `j > k0` are divisible by `3^(k0 + 1)`;
  -- term `j = k0` is `± 3^k0 * 4^(T - k0 - 1)`, which is NOT divisible by `3^(k0 + 1)`!
  have hdiff0 : rieszElement T b - rieszElement T b' = 0 := sub_eq_zero.mpr h
  have h4u := four_isUnit_zmod_pow3 T
  have h4T : IsUnit ((4 : ZMod (3 ^ T)) ^ T) := h4u.pow T
  -- Work in `ℤ` via `ZMod.intCast_zmod_eq_zero_iff_dvd`
  let diffZ : ℤ := ∑ j : Fin T,
    (((b j).1 : ℤ) - ((b' j).1 : ℤ)) * (-(3 : ℤ) ^ j.1 * (4 : ℤ) ^ (T - (j.1 + 1)))
  have hcast : (diffZ : ZMod (3 ^ T)) = (4 : ZMod (3 ^ T)) ^ T * (rieszElement T b - rieszElement T b') := by
    dsimp [diffZ, rieszElement]
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hjT : j.1 + 1 ≤ T := j.2
    have h4pow : (4 : ZMod (3 ^ T)) ^ T =
        (4 : ZMod (3 ^ T)) ^ (T - (j.1 + 1)) * (4 : ZMod (3 ^ T)) ^ (j.1 + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hjT]
    have hinv : (4 : ZMod (3 ^ T)) ^ (j.1 + 1) * ((4 : ZMod (3 ^ T)) ^ (j.1 + 1))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (h4u.pow (j.1 + 1))
    calc (((b j).1 : ZMod (3 ^ T)) - ((b' j).1 : ZMod (3 ^ T))) *
          (-(3 : ZMod (3 ^ T)) ^ j.1 * (4 : ZMod (3 ^ T)) ^ (T - (j.1 + 1)))
        = (((b j).1 : ZMod (3 ^ T)) - ((b' j).1 : ZMod (3 ^ T))) *
          (-(3 : ZMod (3 ^ T)) ^ j.1 * (4 : ZMod (3 ^ T)) ^ (T - (j.1 + 1)) * 1) := by ring
      _ = (((b j).1 : ZMod (3 ^ T)) - ((b' j).1 : ZMod (3 ^ T))) *
          (-(3 : ZMod (3 ^ T)) ^ j.1 * ((4 : ZMod (3 ^ T)) ^ (T - (j.1 + 1)) *
            (4 : ZMod (3 ^ T)) ^ (j.1 + 1)) * ((4 : ZMod (3 ^ T)) ^ (j.1 + 1))⁻¹) := by
            rw [← hinv]; ring
      _ = (4 : ZMod (3 ^ T)) ^ T *
          ((b j).1 * (-(3 : ZMod (3 ^ T)) ^ j.1 * ((4 : ZMod (3 ^ T)) ^ (j.1 + 1))⁻¹) -
           (b' j).1 * (-(3 : ZMod (3 ^ T)) ^ j.1 * ((4 : ZMod (3 ^ T)) ^ (j.1 + 1))⁻¹)) := by
            rw [← h4pow]; ring
  rw [hdiff0, mul_zero] at hcast
  have hdvd_T : ((3 ^ T : ℕ) : ℤ) ∣ diffZ := (ZMod.intCast_zmod_eq_zero_iff_dvd diffZ (3 ^ T)).mp hcast
  have hdvd_k1 : (3 : ℤ) ^ (k0 + 1) ∣ diffZ :=
    (pow_dvd_pow (3 : ℤ) hk0_lt).trans (by exact_mod_cast hdvd_T)
  -- Split `diffZ` into `j = ⟨k0, hk0_lt⟩` plus `j > k0`
  have hsplit_sum : diffZ =
      (((b ⟨k0, hk0_lt⟩).1 : ℤ) - ((b' ⟨k0, hk0_lt⟩).1 : ℤ)) *
        (-(3 : ℤ) ^ k0 * (4 : ℤ) ^ (T - (k0 + 1))) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin T => k0 < j.1),
        (((b j).1 : ℤ) - ((b' j).1 : ℤ)) * (-(3 : ℤ) ^ j.1 * (4 : ℤ) ^ (T - (j.1 + 1))) := by
    have hlt_zero : ∀ j : Fin T, j.1 < k0 →
        (((b j).1 : ℤ) - ((b' j).1 : ℤ)) * (-(3 : ℤ) ^ j.1 * (4 : ℤ) ^ (T - (j.1 + 1))) = 0 := by
      intro j hj
      rw [hmin j hj, sub_self, zero_mul]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin T))
      (fun j : Fin T => j.1 ≤ k0)
      (fun j : Fin T => (((b j).1 : ℤ) - ((b' j).1 : ℤ)) * (-(3 : ℤ) ^ j.1 * (4 : ℤ) ^ (T - (j.1 + 1))))
    have hle_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 ≤ k0),
        (((b j).1 : ℤ) - ((b' j).1 : ℤ)) * (-(3 : ℤ) ^ j.1 * (4 : ℤ) ^ (T - (j.1 + 1))) =
        (((b ⟨k0, hk0_lt⟩).1 : ℤ) - ((b' ⟨k0, hk0_lt⟩).1 : ℤ)) *
          (-(3 : ℤ) ^ k0 * (4 : ℤ) ^ (T - (k0 + 1))) := by
      rw [Finset.sum_eq_single ⟨k0, hk0_lt⟩]
      · intro j hj hne_j
        have hj_le : j.1 ≤ k0 := (Finset.mem_filter.mp hj).2
        have hj_lt : j.1 < k0 := Nat.lt_of_le_of_ne hj_le (fun heq => hne_j (Fin.ext heq))
        exact hlt_zero j hj_lt
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hnot
    have hgt_eq : Finset.univ.filter (fun j : Fin T => ¬ j.1 ≤ k0) =
        Finset.univ.filter (fun j : Fin T => k0 < j.1) := by
      ext j; simp [not_le]
    dsimp [diffZ]
    rw [← hpart, hle_eq, hgt_eq]
  have htail_dvd : (3 : ℤ) ^ (k0 + 1) ∣
      ∑ j ∈ Finset.univ.filter (fun j : Fin T => k0 < j.1),
        (((b j).1 : ℤ) - ((b' j).1 : ℤ)) * (-(3 : ℤ) ^ j.1 * (4 : ℤ) ^ (T - (j.1 + 1))) := by
    refine Finset.dvd_sum ?_
    intro j hj
    have hj_gt : k0 < j.1 := (Finset.mem_filter.mp hj).2
    refine dvd_mul_of_dvd_right ?_ _
    refine dvd_mul_of_dvd_left ?_ _
    exact dvd_neg.mpr (pow_dvd_pow (3 : ℤ) hj_gt)
  have hterm_dvd : (3 : ℤ) ^ (k0 + 1) ∣
      (((b ⟨k0, hk0_lt⟩).1 : ℤ) - ((b' ⟨k0, hk0_lt⟩).1 : ℤ)) *
        (-(3 : ℤ) ^ k0 * (4 : ℤ) ^ (T - (k0 + 1))) := by
    rw [hsplit_sum] at hdvd_k1
    exact (Int.dvd_add_left htail_dvd).mp hdvd_k1
  have h3_dvd : (3 : ℤ) ∣
      (((b ⟨k0, hk0_lt⟩).1 : ℤ) - ((b' ⟨k0, hk0_lt⟩).1 : ℤ)) * (4 : ℤ) ^ (T - (k0 + 1)) := by
    rcases hterm_dvd with ⟨q, hq⟩
    have h3k0 : (3 : ℤ) ^ k0 ≠ 0 := by positivity
    have hmul : (3 : ℤ) ^ k0 * ((((b ⟨k0, hk0_lt⟩).1 : ℤ) - ((b' ⟨k0, hk0_lt⟩).1 : ℤ)) *
        (4 : ℤ) ^ (T - (k0 + 1))) = (3 : ℤ) ^ k0 * (- (3 * q)) := by
      have : (3 : ℤ) ^ (k0 + 1) * q = (3 : ℤ) ^ k0 * (3 * q) := by rw [pow_succ']; ring
      linarith
    exact ⟨-q, by have := mul_left_cancel₀ h3k0 hmul; linarith⟩
  have hprime3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases hprime3.dvd_or_dvd h3_dvd with hd1 | hd2
  · have hb1 := (b ⟨k0, hk0_lt⟩).2
    have hb2 := (b' ⟨k0, hk0_lt⟩).2
    have : ((b ⟨k0, hk0_lt⟩).1 : ℤ) - ((b' ⟨k0, hk0_lt⟩).1 : ℤ) = 1 ∨
        ((b ⟨k0, hk0_lt⟩).1 : ℤ) - ((b' ⟨k0, hk0_lt⟩).1 : ℤ) = -1 := by
      have hne1 : (b ⟨k0, hk0_lt⟩).1 ≠ (b' ⟨k0, hk0_lt⟩).1 := fun heq => hk0_ne (Fin.ext heq)
      omega
    rcases this with h1 | h1 <;> rw [h1] at hd1 <;> norm_num at hd1
  · have h3_4 : (3 : ℤ) ∣ 4 := hprime3.dvd_of_dvd_pow hd2
    norm_num at h3_4

/-- Riesz-product DFT on `ZMod (3^T)`:
`rieszDFT T h = ∑ b : Fin T → Fin 2, Complex.exp (2 * π * I * (h * (rieszElement T b).val) / 3^T)`. -/
noncomputable def rieszDFT (T : ℕ) (h : ZMod (3 ^ T)) : ℂ :=
  ∑ b : Fin T → Fin 2,
    Complex.exp (2 * Real.pi * Complex.I * ((h * rieszElement T b).val : ℂ) / (3 ^ T : ℂ))

private lemma riesz_term (T : ℕ) (h h' : ZMod (3 ^ T))
    (hh : (4 : ZMod (3 ^ T)) ^ (T + 1) * h' = h) (b : Fin T → Fin 2) :
    Complex.exp (2 * Real.pi * Complex.I * ((h * rieszElement T b).val : ℂ) / (3 ^ T : ℂ)) =
      ∏ k : Fin T, if (b k).1 = 0 then (1 : ℂ) else
        Complex.exp (2 * Real.pi * Complex.I *
          (-(((h'.val : ℂ) * (4 : ℂ) ^ (T - k.1)) / (3 : ℂ) ^ (T - k.1)))) := by
  let phase (k : Fin T) : ℂ :=
    2 * Real.pi * Complex.I *
      (-(((h'.val : ℂ) * (4 : ℂ) ^ (T - k.1)) / (3 : ℂ) ^ (T - k.1)))
  change Complex.exp (2 * Real.pi * Complex.I * ((h * rieszElement T b).val : ℂ) / (3 ^ T : ℂ)) =
    ∏ k : Fin T, if (b k).1 = 0 then (1 : ℂ) else Complex.exp (phase k)
  have hsum_exp : (∏ k : Fin T, if (b k).1 = 0 then (1 : ℂ) else Complex.exp (phase k)) =
      Complex.exp (∑ k : Fin T, if (b k).1 = 0 then 0 else phase k) := by
    have hite : ∀ k : Fin T,
        (if (b k).1 = 0 then (1 : ℂ) else Complex.exp (phase k)) =
        Complex.exp (if (b k).1 = 0 then 0 else phase k) := by
      intro k; split_ifs <;> simp
    simp_rw [hite, ← Complex.exp_sum]
  rw [hsum_exp, Complex.exp_eq_exp_iff_exists_int]
  have hdiff_mod : ∃ m : ℤ,
      ((h * rieszElement T b).val : ℤ) -
        ∑ k : Fin T, (if (b k).1 = 0 then (0 : ℤ) else -((h'.val : ℤ) * 4 ^ (T - k.1) * 3 ^ k.1)) =
        m * (3 ^ T : ℤ) := by
    rw [← dvd_iff_exists_eq_mul_left,
      show (3 : ℤ) ^ T = ((3 ^ T : ℕ) : ℤ) by push_cast; rfl,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ← hh]
    dsimp [rieszElement]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero ?_
    intro k _
    have hkT : k.1 + 1 ≤ T := k.2
    have h4pow : (4 : ZMod (3 ^ T)) ^ (T + 1) =
        (4 : ZMod (3 ^ T)) ^ (T - k.1) * (4 : ZMod (3 ^ T)) ^ (k.1 + 1) := by
      rw [← pow_add, show T - k.1 + (k.1 + 1) = T + 1 by omega]
    have h4inv := ZMod.mul_inv_of_unit _ ((four_isUnit_zmod_pow3 T).pow (k.1 + 1))
    have hb01 : (b k).1 = 0 ∨ (b k).1 = 1 := by have := (b k).2; omega
    rcases hb01 with hb0 | hb1
    · simp [hb0]
    · simp only [hb1, one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul, ZMod.natCast_zmod_val]
      rw [h4pow]
      calc (4 : ZMod (3 ^ T)) ^ (T - k.1) * (4 : ZMod (3 ^ T)) ^ (k.1 + 1) * h' *
            (-(3 : ZMod (3 ^ T)) ^ k.1 * ((4 : ZMod (3 ^ T)) ^ (k.1 + 1))⁻¹) -
            -(h' * (4 : ZMod (3 ^ T)) ^ (T - k.1) * (3 : ZMod (3 ^ T)) ^ k.1)
          = -(h' * (4 : ZMod (3 ^ T)) ^ (T - k.1) * (3 : ZMod (3 ^ T)) ^ k.1) *
              ((4 : ZMod (3 ^ T)) ^ (k.1 + 1) * ((4 : ZMod (3 ^ T)) ^ (k.1 + 1))⁻¹) +
              h' * (4 : ZMod (3 ^ T)) ^ (T - k.1) * (3 : ZMod (3 ^ T)) ^ k.1 := by ring
        _ = 0 := by rw [h4inv]; ring
  rcases hdiff_mod with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hmC : (((h * rieszElement T b).val : ℂ) -
      ∑ k : Fin T, (if (b k).1 = 0 then (0 : ℂ) else -((h'.val : ℂ) * 4 ^ (T - k.1) * 3 ^ k.1))) =
      (m : ℂ) * (3 ^ T : ℂ) := by
    exact_mod_cast hm
  have hphase_sum : (∑ k : Fin T, if (b k).1 = 0 then (0 : ℂ) else phase k) =
      2 * Real.pi * Complex.I *
        (∑ k : Fin T, if (b k).1 = 0 then (0 : ℂ) else
          -((h'.val : ℂ) * 4 ^ (T - k.1) * 3 ^ k.1)) / (3 ^ T : ℂ) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro k _
    split_ifs with h0
    · simp [mul_div_assoc]
    · dsimp [phase]
      have hkT : k.1 ≤ T := le_of_lt k.2
      have h3pow : (3 : ℂ) ^ T = (3 : ℂ) ^ (T - k.1) * (3 : ℂ) ^ k.1 := by
        rw [← pow_add, Nat.sub_add_cancel hkT]
      have h3ne : (3 : ℂ) ^ (T - k.1) ≠ 0 := by positivity
      have h3Tne : (3 : ℂ) ^ T ≠ 0 := by positivity
      rw [h3pow]
      field_simp
  rw [hphase_sum]
  have h3Tne : (3 : ℂ) ^ T ≠ 0 := by positivity
  calc 2 * Real.pi * Complex.I * ((h * rieszElement T b).val : ℂ) / (3 ^ T : ℂ)
      = 2 * Real.pi * Complex.I *
          (∑ k : Fin T, if (b k).1 = 0 then (0 : ℂ) else
            -((h'.val : ℂ) * 4 ^ (T - k.1) * 3 ^ k.1)) / (3 ^ T : ℂ) +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
          have h1 : ((h * rieszElement T b).val : ℂ) =
              (∑ k : Fin T, if (b k).1 = 0 then (0 : ℂ) else
                -((h'.val : ℂ) * 4 ^ (T - k.1) * 3 ^ k.1)) + (m : ℂ) * (3 ^ T : ℂ) := by
            linear_combination hmC
          rw [h1]
          field_simp

/-- **Law 48C (Exact Riesz-Product DFT Modulus):**
If `4^(T + 1) * h' ≡ h` in `ZMod (3^T)`, then
`‖rieszDFT T h‖ = 2^T * ∏ j ∈ Finset.Icc 1 T, |Real.cos (Real.pi * h'.val * (4 / 3 : ℝ) ^ j)|`. -/
theorem law48c_riesz_dft (T : ℕ) (h h' : ZMod (3 ^ T))
    (hh : (4 : ZMod (3 ^ T)) ^ (T + 1) * h' = h) :
    ‖rieszDFT T h‖ =
      (2 : ℝ) ^ T * ∏ j ∈ Finset.Icc 1 T, |Real.cos (Real.pi * (h'.val : ℝ) * (4 / 3 : ℝ) ^ j)| := by
  let phase (k : Fin T) : ℂ :=
    2 * Real.pi * Complex.I *
      (-(((h'.val : ℂ) * (4 : ℂ) ^ (T - k.1)) / (3 : ℂ) ^ (T - k.1)))
  have hprod : rieszDFT T h = ∏ k : Fin T, (1 + Complex.exp (phase k)) := by
    have hsum_eq : rieszDFT T h =
        ∑ b : Fin T → Fin 2, ∏ k : Fin T, (if (b k).1 = 0 then (1 : ℂ) else Complex.exp (phase k)) := by
      dsimp [rieszDFT]
      refine Finset.sum_congr rfl fun b _ => riesz_term T h h' hh b
    rw [hsum_eq, ← Fintype.prod_sum (fun (k : Fin T) (x : Fin 2) => if x.1 = 0 then (1 : ℂ) else Complex.exp (phase k))]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_two]
    simp
  rw [hprod, Complex.norm_prod]
  -- Compute `‖1 + exp(2πi * (-α))‖ = 2 * |cos(π * α)|` for each `k : Fin T`
  have hfactor : ∀ k : Fin T,
      ‖1 + Complex.exp (phase k)‖ = 2 * |Real.cos (Real.pi * (h'.val : ℝ) * (4 / 3 : ℝ) ^ (T - k.1))| := by
    intro k
    let α : ℝ := (h'.val : ℝ) * (4 / 3 : ℝ) ^ (T - k.1)
    have hphase_eq : phase k = (-2 * Real.pi * α : ℝ) * Complex.I := by
      dsimp [phase, α]
      push_cast
      rw [div_pow]
      ring
    rw [hphase_eq]
    -- `1 + exp(-2πi α) = exp(-πi α) * (exp(πi α) + exp(-πi α)) = exp(-πi α) * (2 * cos(πα))`
    have heq : (1 : ℂ) + Complex.exp ((-2 * Real.pi * α : ℝ) * Complex.I) =
        Complex.exp ((-Real.pi * α : ℝ) * Complex.I) * ((2 * Real.cos (Real.pi * α) : ℝ) : ℂ) := by
      have hcos : Complex.cos ((Real.pi * α : ℝ) : ℂ) =
          (Complex.exp ((Real.pi * α : ℝ) * Complex.I) + Complex.exp (-(Real.pi * α : ℝ) * Complex.I)) / 2 := by
        rw [Complex.exp_mul_I, show (-(Real.pi * α : ℝ) : ℂ) * Complex.I = ((-(Real.pi * α) : ℝ) : ℂ) * Complex.I by push_cast; rfl,
          Complex.exp_mul_I]
        push_cast
        simp only [Complex.cos_neg, Complex.sin_neg]
        ring
      rw [show ((-Real.pi * α : ℝ) : ℂ) = -((Real.pi * α : ℝ) : ℂ) by push_cast; ring]
      push_cast
      push_cast at hcos
      rw [hcos]
      have hadd : Complex.exp (-(↑Real.pi * ↑α) * Complex.I) *
          Complex.exp ((↑Real.pi * ↑α) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      have hadd2 : Complex.exp (-(↑Real.pi * ↑α) * Complex.I) *
          Complex.exp (-(↑Real.pi * ↑α) * Complex.I) =
          Complex.exp ((-2 * ↑Real.pi * ↑α) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      symm
      calc Complex.exp (-(↑Real.pi * ↑α) * Complex.I) *
            (2 * ((Complex.exp (↑Real.pi * ↑α * Complex.I) + Complex.exp (-(↑Real.pi * ↑α) * Complex.I)) / 2))
          = Complex.exp (-(↑Real.pi * ↑α) * Complex.I) * Complex.exp (↑Real.pi * ↑α * Complex.I) +
              Complex.exp (-(↑Real.pi * ↑α) * Complex.I) * Complex.exp (-(↑Real.pi * ↑α) * Complex.I) := by ring
        _ = 1 + Complex.exp ((-2 * ↑Real.pi * ↑α) * Complex.I) := by rw [hadd, hadd2]
    rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [α, mul_assoc]
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  -- Reindex `k : Fin T` to `j = T - k ∈ Icc 1 T`
  refine Finset.prod_bij (fun k _ => T - k.1) ?_ ?_ ?_ ?_
  · intro k _; simp only [Finset.mem_Icc]; omega
  · intro k1 _ k2 _ heq; ext; omega
  · intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hjT := (Finset.mem_Icc.mp hj).2
    refine ⟨⟨T - j, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro k _; rfl

/-- **Law 48C (Exact Non-Zero Parseval Energy):**
`∑_{h ≠ 0} ‖rieszDFT T h‖^2 = 6^T - 4^T`. -/
theorem law48c_parseval_rms (T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : ZMod (3 ^ T) => h ≠ 0), ‖rieszDFT T h‖ ^ 2 =
      (6 : ℝ) ^ T - (4 : ℝ) ^ T := by
  have h3Tpos : 0 < 3 ^ T := by positivity
  haveI : NeZero (3 ^ T) := ⟨h3Tpos.ne'⟩
  -- Compute `∑_{h : ZMod (3^T)} ‖rieszDFT T h‖^2 = 3^T * 2^T = 6^T` via orthogonality of characters
  have hfull : ∑ h : ZMod (3 ^ T), ‖rieszDFT T h‖ ^ 2 = (6 : ℝ) ^ T := by
    have hsq : ∀ h : ZMod (3 ^ T), (‖rieszDFT T h‖ ^ 2 : ℂ) =
        rieszDFT T h * starRingEnd ℂ (rieszDFT T h) := by
      intro h
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    have hsumC : ∑ h : ZMod (3 ^ T), (‖rieszDFT T h‖ ^ 2 : ℂ) = ((6 : ℝ) ^ T : ℂ) := by
      simp_rw [hsq]
      dsimp [rieszDFT]
      simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ b1 : Fin T → Fin 2, ∑ h : ZMod (3 ^ T), ∑ b2 : Fin T → Fin 2,
            Complex.exp (2 * Real.pi * Complex.I * ((h * rieszElement T b1).val : ℂ) / (3 ^ T : ℂ)) *
              starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((h * rieszElement T b2).val : ℂ) / (3 ^ T : ℂ)))
          = ∑ b1 : Fin T → Fin 2, ∑ b2 : Fin T → Fin 2, ∑ h : ZMod (3 ^ T),
              Complex.exp (2 * Real.pi * Complex.I * ((h * (rieszElement T b1 - rieszElement T b2)).val : ℂ) / (3 ^ T : ℂ)) := by
              refine Finset.sum_congr rfl (fun b1 _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun b2 _ => ?_)
              refine Finset.sum_congr rfl (fun h _ => ?_)
              rw [← Complex.exp_conj, map_div₀, map_mul, map_mul, map_mul]
              simp only [Complex.conj_ofReal, Complex.conj_I, map_natCast, Complex.conj_ofNat]
              rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
              -- `((h*r1).val - (h*r2).val) ≡ (h*(r1-r2)).val` mod `3^T`
              have hmod : ∃ m : ℤ, ((h * rieszElement T b1).val : ℤ) - ((h * rieszElement T b2).val : ℤ) -
                  ((h * (rieszElement T b1 - rieszElement T b2)).val : ℤ) = m * (3 ^ T : ℤ) := by
                rw [← dvd_iff_exists_eq_mul_left,
                  show (3 : ℤ) ^ T = ((3 ^ T : ℕ) : ℤ) by push_cast; rfl,
                  ← ZMod.intCast_zmod_eq_zero_iff_dvd]
                push_cast
                simp only [ZMod.natCast_zmod_val]
                ring
              rcases hmod with ⟨m, hm⟩
              refine ⟨m, ?_⟩
              have hmC : (((h * rieszElement T b1).val : ℂ) - ((h * rieszElement T b2).val : ℂ) -
                  ((h * (rieszElement T b1 - rieszElement T b2)).val : ℂ)) = (m : ℂ) * (3 ^ T : ℂ) := by
                exact_mod_cast hm
              have h3Tne : (3 : ℂ) ^ T ≠ 0 := by positivity
              have hstar3 : (starRingEnd ℂ) ((3 : ℂ) ^ T) = (3 : ℂ) ^ T := by
                rw [map_pow, map_ofNat]
              rw [hstar3]
              calc 2 * Real.pi * Complex.I * ((h * rieszElement T b1).val : ℂ) / (3 ^ T : ℂ) +
                    2 * Real.pi * (-Complex.I) * ((h * rieszElement T b2).val : ℂ) / (3 ^ T : ℂ)
                  = 2 * Real.pi * Complex.I * (((h * rieszElement T b1).val : ℂ) -
                      ((h * rieszElement T b2).val : ℂ)) / (3 ^ T : ℂ) := by ring
                _ = 2 * Real.pi * Complex.I * ((h * (rieszElement T b1 - rieszElement T b2)).val : ℂ) / (3 ^ T : ℂ) +
                      (m : ℂ) * (2 * Real.pi * Complex.I) := by
                        have h1 : (((h * rieszElement T b1).val : ℂ) - ((h * rieszElement T b2).val : ℂ)) =
                            ((h * (rieszElement T b1 - rieszElement T b2)).val : ℂ) + (m : ℂ) * (3 ^ T : ℂ) := by
                          linear_combination hmC
                        rw [h1]; field_simp
        _ = ∑ b1 : Fin T → Fin 2, (3 ^ T : ℂ) := by
              refine Finset.sum_congr rfl (fun b1 _ => ?_)
              rw [Finset.sum_eq_single b1]
              · simp [sub_self]
              · intro b2 _ hne
                have hdiff_ne : rieszElement T b1 - rieszElement T b2 ≠ 0 :=
                  sub_ne_zero.mpr (fun heq => hne (rieszElement_injective T heq).symm)
                -- Character sum over `ZMod (3^T)` for nonzero element vanishes
                let d := rieszElement T b1 - rieszElement T b2
                have hzero : ∑ h : ZMod (3 ^ T),
                    Complex.exp (2 * Real.pi * Complex.I * ((h * d).val : ℂ) / (3 ^ T : ℂ)) = 0 := by
                  -- Multiply by `exp(2πi d.val / 3^T) - 1 ≠ 0`: shifting `h ↦ h + 1` leaves sum invariant!
                  let ω := Complex.exp (2 * Real.pi * Complex.I * (d.val : ℂ) / (3 ^ T : ℂ))
                  have hω_ne : ω ≠ 1 := by
                    intro h1
                    rw [Complex.exp_eq_one_iff] at h1
                    rcases h1 with ⟨m, hm⟩
                    have h3Tne : (3 : ℂ) ^ T ≠ 0 := by positivity
                    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
                      simp [Real.pi_ne_zero, Complex.I_ne_zero]
                    have hm' : (d.val : ℂ) = (m : ℂ) * (3 ^ T : ℂ) := by
                      have hm'' : 2 * Real.pi * Complex.I * (d.val : ℂ) =
                          2 * Real.pi * Complex.I * ((m : ℂ) * (3 ^ T : ℂ)) := by
                        calc 2 * Real.pi * Complex.I * (d.val : ℂ)
                            = (2 * Real.pi * Complex.I * (d.val : ℂ) / (3 ^ T : ℂ)) * (3 ^ T : ℂ) := by field_simp
                          _ = (m * (2 * Real.pi * Complex.I)) * (3 ^ T : ℂ) := by rw [hm]
                          _ = 2 * Real.pi * Complex.I * ((m : ℂ) * (3 ^ T : ℂ)) := by ring
                      exact mul_left_cancel₀ h2pi hm''
                    have hmZ : (d.val : ℤ) = m * (3 ^ T : ℤ) := by exact_mod_cast hm'
                    have hdvd : ((3 ^ T : ℕ) : ℤ) ∣ (d.val : ℤ) := ⟨m, by push_cast; rw [hmZ, mul_comm]⟩
                    have hd0 : d = 0 := by
                      rw [← ZMod.natCast_zmod_val d, ZMod.natCast_eq_zero_iff]
                      exact Int.natCast_dvd_natCast.mp hdvd
                    exact hdiff_ne hd0
                  have hshift : ω * (∑ h : ZMod (3 ^ T),
                      Complex.exp (2 * Real.pi * Complex.I * ((h * d).val : ℂ) / (3 ^ T : ℂ))) =
                      ∑ h : ZMod (3 ^ T),
                        Complex.exp (2 * Real.pi * Complex.I * ((h * d).val : ℂ) / (3 ^ T : ℂ)) := by
                    rw [Finset.mul_sum]
                    have hbij : ∑ h : ZMod (3 ^ T), ω *
                        Complex.exp (2 * Real.pi * Complex.I * ((h * d).val : ℂ) / (3 ^ T : ℂ)) =
                        ∑ h : ZMod (3 ^ T),
                          Complex.exp (2 * Real.pi * Complex.I * (((h + 1) * d).val : ℂ) / (3 ^ T : ℂ)) := by
                      refine Finset.sum_congr rfl (fun h _ => ?_)
                      dsimp [ω]
                      rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
                      have hmod : ∃ m : ℤ, (d.val : ℤ) + ((h * d).val : ℤ) - (((h + 1) * d).val : ℤ) =
                          m * (3 ^ T : ℤ) := by
                        rw [← dvd_iff_exists_eq_mul_left,
                          show (3 : ℤ) ^ T = ((3 ^ T : ℕ) : ℤ) by push_cast; rfl,
                          ← ZMod.intCast_zmod_eq_zero_iff_dvd]
                        push_cast
                        simp only [ZMod.natCast_zmod_val]
                        ring
                      rcases hmod with ⟨m, hm⟩
                      refine ⟨m, ?_⟩
                      have hmC : ((d.val : ℂ) + ((h * d).val : ℂ) - (((h + 1) * d).val : ℂ)) =
                          (m : ℂ) * (3 ^ T : ℂ) := by exact_mod_cast hm
                      have h3Tne : (3 : ℂ) ^ T ≠ 0 := by positivity
                      have h1 : (d.val : ℂ) + ((h * d).val : ℂ) =
                          (((h + 1) * d).val : ℂ) + (m : ℂ) * (3 ^ T : ℂ) := by linear_combination hmC
                      calc 2 * Real.pi * Complex.I * (d.val : ℂ) / (3 ^ T : ℂ) +
                            2 * Real.pi * Complex.I * ((h * d).val : ℂ) / (3 ^ T : ℂ)
                          = 2 * Real.pi * Complex.I * ((d.val : ℂ) + ((h * d).val : ℂ)) / (3 ^ T : ℂ) := by ring
                        _ = 2 * Real.pi * Complex.I * (((h + 1) * d).val : ℂ) / (3 ^ T : ℂ) +
                              (m : ℂ) * (2 * Real.pi * Complex.I) := by rw [h1]; field_simp
                    rw [hbij]
                    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod (3 ^ T)))
                      (fun x : ZMod (3 ^ T) => Complex.exp (2 * Real.pi * Complex.I * ((x * d).val : ℂ) / (3 ^ T : ℂ)))
                  have hmul0 : (ω - 1) * (∑ h : ZMod (3 ^ T),
                      Complex.exp (2 * Real.pi * Complex.I * ((h * d).val : ℂ) / (3 ^ T : ℂ))) = 0 := by
                    linear_combination hshift
                  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hω_ne)
                exact hzero
              · intro hnot; exact absurd (Finset.mem_univ b1) hnot
        _ = ((6 : ℝ) ^ T : ℂ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
              simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, nsmul_eq_mul]
              push_cast
              rw [← mul_pow]
              norm_num
    exact_mod_cast hsumC
  have h0_val : ‖rieszDFT T 0‖ ^ 2 = (4 : ℝ) ^ T := by
    have h0 : rieszDFT T 0 = (2 : ℂ) ^ T := by
      dsimp [rieszDFT]
      simp only [zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, nsmul_eq_mul, mul_one]
      push_cast; rfl
    rw [h0, norm_pow, Complex.norm_ofNat]
    rw [← pow_mul, mul_comm T 2, pow_mul]
    norm_num
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (3 ^ T)))
    (fun h : ZMod (3 ^ T) => h ≠ 0) (fun h => ‖rieszDFT T h‖ ^ 2)
  have hzero_term : ∑ h ∈ Finset.univ.filter (fun h : ZMod (3 ^ T) => ¬ h ≠ 0), ‖rieszDFT T h‖ ^ 2 =
      ‖rieszDFT T 0‖ ^ 2 := by
    rw [Finset.sum_eq_single 0]
    · intro h hh hne
      simp only [Finset.mem_filter, not_not] at hh
      exact absurd hh.2 hne
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hnot
  rw [hfull] at hsplit
  rw [hzero_term, h0_val] at hsplit
  linarith

end GA1.FourierDuality
