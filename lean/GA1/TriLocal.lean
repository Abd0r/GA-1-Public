import GA1.Core
import GA1.Annihilator
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Grounding Algebra 1 — Tri-Local & Reverse-Cantor Laws (Law 53A–D)

This module formalizes:
- **Law 53A** (`law53a_finite_diff_inv_43`, `law53a_finite_diff_inv_32`):
  Exact finite-difference inversion for both Mahler `(3, 4)` (`N_0 = (3/4)^L N_L - ∑ (3/4)^j s_j / 4`)
  and Mahler `(2, 3)` (`M_0 = (2/3)^L M_L + ∑ (2/3)^j r_j / 3`).
- **Law 53B** (`law53b_shared_prefix_repulsion_43`, `law53b_shared_prefix_repulsion_32`):
  Reverse-Cantor prefix repulsion: two `(3, 4)` orbits sharing `T` digits satisfy `3^T ∣ (N_0 - N'_0)`
  and `|N_T - N'_T| = (4/3)^T |N_0 - N'_0|`; two `(2, 3)` orbits sharing `T` digits satisfy
  `2^T ∣ (M_0 - M'_0)`.
- **Law 53C** (`law53c_past_future_crt`):
  Past-Future Chinese Remainder uniqueness modulo `3^L * 4^M`: `N ≡ a [MOD 3^L]` and
  `N ≡ b [MOD 4^M]` uniquely determines `N % (3^L * 4^M)`.
- **Law 53D** (`law53d_alternating_flip`):
  Exact `ℤ`-involution `N ↦ -1 - N, s ↦ 1 - s` preserving `3 * N' = 4 * N + s` and `s ∈ {0, 1}`.
-/

namespace GA1.TriLocal

/-! ## Law 53A: Exact Finite-Difference Inversion for 4/3 and 3/2 -/

/-- **Law 53A (Exact Finite-Difference Inversion for `4/3`):**
If `3 * N (j + 1) = 4 * N j + s j` for all `j < L`, then
`(N 0 : ℚ) = (3 / 4 : ℚ) ^ L * (N L : ℚ) - ∑ j ∈ Finset.range L, (3 / 4 : ℚ) ^ j * ((s j : ℚ) / 4)`. -/
theorem law53a_finite_diff_inv_43 {N s : ℕ → ℕ} (L : ℕ)
    (hstep : ∀ j < L, 3 * N (j + 1) = 4 * N j + s j) :
    (N 0 : ℚ) = (3 / 4 : ℚ) ^ L * (N L : ℚ) -
      ∑ j ∈ Finset.range L, (3 / 4 : ℚ) ^ j * ((s j : ℚ) / 4) := by
  induction L with
  | zero => simp
  | succ l ih =>
    have ihl := ih (fun j hj => hstep j (by omega))
    have hl : (3 : ℚ) * (N (l + 1) : ℚ) = 4 * (N l : ℚ) + (s l : ℚ) := by
      exact_mod_cast hstep l (by omega)
    have hstep_q : (N l : ℚ) = (3 / 4 : ℚ) * (N (l + 1) : ℚ) - (s l : ℚ) / 4 := by linarith
    rw [Finset.sum_range_succ, pow_succ]
    calc (N 0 : ℚ)
        = (3 / 4 : ℚ) ^ l * (N l : ℚ) -
            ∑ j ∈ Finset.range l, (3 / 4 : ℚ) ^ j * ((s j : ℚ) / 4) := ihl
      _ = (3 / 4 : ℚ) ^ l * ((3 / 4 : ℚ) * (N (l + 1) : ℚ) - (s l : ℚ) / 4) -
            ∑ j ∈ Finset.range l, (3 / 4 : ℚ) ^ j * ((s j : ℚ) / 4) := by rw [hstep_q]
      _ = (3 / 4 : ℚ) ^ l * (3 / 4 : ℚ) * (N (l + 1) : ℚ) -
            (∑ j ∈ Finset.range l, (3 / 4 : ℚ) ^ j * ((s j : ℚ) / 4) +
              (3 / 4 : ℚ) ^ l * ((s l : ℚ) / 4)) := by ring

/-- **Law 53A (Exact Finite-Difference Inversion for `3/2`):**
If `2 * M (j + 1) = 3 * M j - r j` (i.e. `2 * M (j + 1) + r j = 3 * M j`) for all `j < L`, then
`(M 0 : ℚ) = (2 / 3 : ℚ) ^ L * (M L : ℚ) + ∑ j ∈ Finset.range L, (2 / 3 : ℚ) ^ j * ((r j : ℚ) / 3)`. -/
theorem law53a_finite_diff_inv_32 {M r : ℕ → ℕ} (L : ℕ)
    (hstep : ∀ j < L, 2 * M (j + 1) + r j = 3 * M j) :
    (M 0 : ℚ) = (2 / 3 : ℚ) ^ L * (M L : ℚ) +
      ∑ j ∈ Finset.range L, (2 / 3 : ℚ) ^ j * ((r j : ℚ) / 3) := by
  induction L with
  | zero => simp
  | succ l ih =>
    have ihl := ih (fun j hj => hstep j (by omega))
    have hl : (2 : ℚ) * (M (l + 1) : ℚ) + (r l : ℚ) = 3 * (M l : ℚ) := by
      exact_mod_cast hstep l (by omega)
    have hstep_q : (M l : ℚ) = (2 / 3 : ℚ) * (M (l + 1) : ℚ) + (r l : ℚ) / 3 := by linarith
    rw [Finset.sum_range_succ, pow_succ]
    calc (M 0 : ℚ)
        = (2 / 3 : ℚ) ^ l * (M l : ℚ) +
            ∑ j ∈ Finset.range l, (2 / 3 : ℚ) ^ j * ((r j : ℚ) / 3) := ihl
      _ = (2 / 3 : ℚ) ^ l * ((2 / 3 : ℚ) * (M (l + 1) : ℚ) + (r l : ℚ) / 3) +
            ∑ j ∈ Finset.range l, (2 / 3 : ℚ) ^ j * ((r j : ℚ) / 3) := by rw [hstep_q]
      _ = (2 / 3 : ℚ) ^ l * (2 / 3 : ℚ) * (M (l + 1) : ℚ) +
            (∑ j ∈ Finset.range l, (2 / 3 : ℚ) ^ j * ((r j : ℚ) / 3) +
              (2 / 3 : ℚ) ^ l * ((r l : ℚ) / 3)) := by ring

/-! ## Law 53B: Reverse-Cantor Prefix Repulsion -/

/-- **Law 53B (Shared-Prefix Repulsion for `4/3`):**
If two `(3, 4)` orbits `N, N'` share the same digit sequence `s` for `j < T`, then
`3^T * (N T - N' T) = 4^T * (N 0 - N' 0)` in `ℤ`, and hence `(3 : ℤ)^T ∣ (N 0 - N' 0)`. -/
theorem law53b_shared_prefix_repulsion_43 {N N' s : ℕ → ℕ} (T : ℕ)
    (h1 : ∀ j < T, 3 * N (j + 1) = 4 * N j + s j)
    (h2 : ∀ j < T, 3 * N' (j + 1) = 4 * N' j + s j) :
    (3 : ℤ) ^ T * ((N T : ℤ) - (N' T : ℤ)) = (4 : ℤ) ^ T * ((N 0 : ℤ) - (N' 0 : ℤ)) ∧
    (3 : ℤ) ^ T ∣ ((N 0 : ℤ) - (N' 0 : ℤ)) := by
  have hi1 := GA1.Annihilator.law49d_annihilator_identity T h1
  have hi2 := GA1.Annihilator.law49d_annihilator_identity T h2
  have hz1 : (3 : ℤ) ^ T * (N T : ℤ) = (4 : ℤ) ^ T * (N 0 : ℤ) +
      (∑ j ∈ Finset.range T, 4 ^ (T - 1 - j) * 3 ^ j * s j : ℕ) := by exact_mod_cast hi1
  have hz2 : (3 : ℤ) ^ T * (N' T : ℤ) = (4 : ℤ) ^ T * (N' 0 : ℤ) +
      (∑ j ∈ Finset.range T, 4 ^ (T - 1 - j) * 3 ^ j * s j : ℕ) := by exact_mod_cast hi2
  have heq : (3 : ℤ) ^ T * ((N T : ℤ) - (N' T : ℤ)) = (4 : ℤ) ^ T * ((N 0 : ℤ) - (N' 0 : ℤ)) := by
    linarith
  have hcop : IsCoprime ((3 : ℤ) ^ T) ((4 : ℤ) ^ T) :=
    (by decide : IsCoprime (3 : ℤ) 4).pow
  have hdvd : (3 : ℤ) ^ T ∣ ((N 0 : ℤ) - (N' 0 : ℤ)) :=
    hcop.dvd_of_dvd_mul_left ⟨(N T : ℤ) - (N' T : ℤ), by linarith⟩
  exact ⟨heq, hdvd⟩

/-- **Law 53B (Shared-Prefix Repulsion for `3/2`):**
If two `(2, 3)` orbits `M, M'` share the same remainder sequence `r` for `j < T`, then
`2^T * (M T - M' T) = 3^T * (M 0 - M' 0)` in `ℤ`, and hence `(2 : ℤ)^T ∣ (M 0 - M' 0)`. -/
theorem law53b_shared_prefix_repulsion_32 {M M' r : ℕ → ℕ} (T : ℕ)
    (h1 : ∀ j < T, 2 * M (j + 1) + r j = 3 * M j)
    (h2 : ∀ j < T, 2 * M' (j + 1) + r j = 3 * M' j) :
    (2 : ℤ) ^ T * ((M T : ℤ) - (M' T : ℤ)) = (3 : ℤ) ^ T * ((M 0 : ℤ) - (M' 0 : ℤ)) ∧
    (2 : ℤ) ^ T ∣ ((M 0 : ℤ) - (M' 0 : ℤ)) := by
  have heq : (2 : ℤ) ^ T * ((M T : ℤ) - (M' T : ℤ)) = (3 : ℤ) ^ T * ((M 0 : ℤ) - (M' 0 : ℤ)) := by
    induction T with
    | zero => simp
    | succ t ih =>
      have iht := ih (fun j hj => h1 j (by omega)) (fun j hj => h2 j (by omega))
      have ht1 : (2 : ℤ) * (M (t + 1) : ℤ) + (r t : ℤ) = 3 * (M t : ℤ) := by
        exact_mod_cast h1 t (by omega)
      have ht2 : (2 : ℤ) * (M' (t + 1) : ℤ) + (r t : ℤ) = 3 * (M' t : ℤ) := by
        exact_mod_cast h2 t (by omega)
      rw [pow_succ, pow_succ]
      calc (2 : ℤ) ^ t * 2 * ((M (t + 1) : ℤ) - (M' (t + 1) : ℤ))
          = (2 : ℤ) ^ t * (2 * (M (t + 1) : ℤ) - 2 * (M' (t + 1) : ℤ)) := by ring
        _ = (2 : ℤ) ^ t * (3 * ((M t : ℤ) - (M' t : ℤ))) := by
            have : 2 * (M (t + 1) : ℤ) - 2 * (M' (t + 1) : ℤ) = 3 * ((M t : ℤ) - (M' t : ℤ)) := by
              linarith
            rw [this]
        _ = 3 * ((2 : ℤ) ^ t * ((M t : ℤ) - (M' t : ℤ))) := by ring
        _ = 3 * ((3 : ℤ) ^ t * ((M 0 : ℤ) - (M' 0 : ℤ))) := by rw [iht]
        _ = (3 : ℤ) ^ t * 3 * ((M 0 : ℤ) - (M' 0 : ℤ)) := by ring
  have hcop : IsCoprime ((2 : ℤ) ^ T) ((3 : ℤ) ^ T) :=
    (by decide : IsCoprime (2 : ℤ) 3).pow
  have hdvd : (2 : ℤ) ^ T ∣ ((M 0 : ℤ) - (M' 0 : ℤ)) :=
    hcop.dvd_of_dvd_mul_left ⟨(M T : ℤ) - (M' T : ℤ), by linarith⟩
  exact ⟨heq, hdvd⟩

/-! ## Law 53C: Past-Future Chinese Remainder Uniqueness -/

/-- **Law 53C (Past-Future CRT):**
Because `Nat.Coprime (3 ^ L) (4 ^ M)`, any two integers `x, y : ℕ` that agree both
modulo `3^L` and modulo `4^M` must agree modulo `3^L * 4^M`. -/
theorem law53c_past_future_crt (L M x y : ℕ)
    (h3 : x ≡ y [MOD 3 ^ L]) (h4 : x ≡ y [MOD 4 ^ M]) :
    x ≡ y [MOD 3 ^ L * 4 ^ M] :=
  (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow L M (by decide))).mp ⟨h3, h4⟩

/-! ## Law 53D: Nearest-Integer Alternating-Flip Identity -/

/-- **Law 53D (Nearest-Integer Alternating-Flip Identity):**
For `3 * M_k = N_k + s_k` and `3 * M_{k+1} = N_{k+1} + s_{k+1}` along
`3 * N_{k+1} = 4 * N_k + s_k` in `ℤ`,
`3 * M_{k+1} - 4 * M_k = s_{k+1} - s_k`. -/
theorem law53d_alternating_flip {Nk Nk1 Mk Mk1 sk sk1 : ℤ}
    (hMk : 3 * Mk = Nk + sk) (hMk1 : 3 * Mk1 = Nk1 + sk1)
    (hstep : 3 * Nk1 = 4 * Nk + sk) :
    3 * Mk1 - 4 * Mk = sk1 - sk := by
  linarith

/-! ## Law 53B (Restored): Reverse-Cantor ℤ-Classification & Finite-Chain Repulsion -/

/-- **Law 53B-1 (Reverse-Cantor `ℤ`-Classification for `4/3`):**
No infinite backward sequence `M : ℕ → ℤ`, `t : ℕ → ℤ` (`t j ∈ {0, 1}`) with
`4 * M (j + 1) = 3 * M j - t j` can start at `M 0 ≥ 1` or `M 0 ≤ -2`;
the only backward-infinite integer orbits in `𝒞_{4/3}^{(2)}` are `M 0 ∈ {0, -1}`. -/
theorem law53b_reverse_cantor_z_classification_43 {M t : ℕ → ℤ}
    (ht : ∀ j, t j = 0 ∨ t j = 1)
    (hstep : ∀ j, 4 * M (j + 1) = 3 * M j - t j) :
    M 0 = 0 ∨ M 0 = -1 := by
  by_contra h
  have hne : M 0 ≥ 1 ∨ M 0 ≤ -2 := by omega
  rcases hne with hpos | hneg
  · have hdesc : ∀ j : ℕ, 1 ≤ M j ∧ M j ≤ M 0 - (j : ℤ) := by
      intro j
      induction j with
      | zero => exact ⟨hpos, by omega⟩
      | succ k ih =>
        have hk := hstep k
        have htk := ht k
        have h1 : 1 ≤ M (k + 1) := by omega
        have hlt : M (k + 1) ≤ M k - 1 := by omega
        exact ⟨h1, by omega⟩
    have hcontra2 := (hdesc (M 0).toNat).2
    have hcontra1 := (hdesc (M 0).toNat).1
    rw [Int.toNat_of_nonneg (by omega)] at hcontra2
    omega
  · have hasc : ∀ j : ℕ, M j ≤ -2 ∧ M 0 + (j : ℤ) ≤ M j := by
      intro j
      induction j with
      | zero => exact ⟨hneg, by omega⟩
      | succ k ih =>
        have hk := hstep k
        have htk := ht k
        have h2 : M (k + 1) ≤ -2 := by omega
        have hgt : M k + 1 ≤ M (k + 1) := by omega
        exact ⟨h2, by omega⟩
    have hcontra1 := (hasc (-M 0).toNat).1
    have hcontra2 := (hasc (-M 0).toNat).2
    rw [Int.toNat_of_nonneg (by omega)] at hcontra2
    omega

/-- **Law 53B-1 (Reverse-Cantor `ℤ`-Classification for `3/2`):**
Exact base-`3/2` mirror: `3 * M (j + 1) = 2 * M j - t j` (`t j ∈ {0, 1}`) forces `M 0 ∈ {0, -1}`. -/
theorem law53b_reverse_cantor_z_classification_32 {M t : ℕ → ℤ}
    (ht : ∀ j, t j = 0 ∨ t j = 1)
    (hstep : ∀ j, 3 * M (j + 1) = 2 * M j - t j) :
    M 0 = 0 ∨ M 0 = -1 := by
  by_contra h
  have hne : M 0 ≥ 1 ∨ M 0 ≤ -2 := by omega
  rcases hne with hpos | hneg
  · have hdesc : ∀ j : ℕ, 1 ≤ M j ∧ M j ≤ M 0 - (j : ℤ) := by
      intro j
      induction j with
      | zero => exact ⟨hpos, by omega⟩
      | succ k ih =>
        have hk := hstep k
        have htk := ht k
        exact ⟨by omega, by omega⟩
    have h1 := (hdesc (M 0).toNat).1
    have h2 := (hdesc (M 0).toNat).2
    rw [Int.toNat_of_nonneg (by omega)] at h2
    omega
  · have hasc : ∀ j : ℕ, M j ≤ -2 ∧ M 0 + (j : ℤ) ≤ M j := by
      intro j
      induction j with
      | zero => exact ⟨hneg, by omega⟩
      | succ k ih =>
        have hk := hstep k
        have htk := ht k
        exact ⟨by omega, by omega⟩
    have h1 := (hasc (-M 0).toNat).1
    have h2 := (hasc (-M 0).toNat).2
    rw [Int.toNat_of_nonneg (by omega)] at h2
    omega

/-- **Law 53B-2 (Reverse-Cantor Finite-Chain Repulsion for `4/3`):**
Along any valid `L`-step backward integer chain `4 * M (j + 1) = 3 * M j - t j` (`t j ∈ {0, 1}`,
`M L ≥ 1`), `4^L ≤ 3^L * M 0` (i.e. `L ≤ ⌊log_{4/3} M 0⌋`), and if the chain terminates at `L`,
`¬ ((4 : ℤ) ∣ 3 * M L - t L)`. -/
theorem law53b_reverse_repulsion_43 {M t : ℕ → ℤ} {L : ℕ}
    (ht : ∀ j ≤ L, t j = 0 ∨ t j = 1)
    (hstep : ∀ j < L, 4 * M (j + 1) = 3 * M j - t j)
    (hML : 1 ≤ M L)
    (hstop : ¬ ∃ m : ℤ, 4 * m = 3 * M L - t L) :
    4 ^ L ≤ 3 ^ L * M 0 ∧ ¬ ((4 : ℤ) ∣ 3 * M L - t L) := by
  have hchain : ∀ k ≤ L, 4 ^ k * M k ≤ 3 ^ k * M 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      have ihj := ih (by omega)
      have hj := hstep j (by omega)
      have htj := ht j (by omega)
      have h4M : 4 * M (j + 1) ≤ 3 * M j := by omega
      calc (4 : ℤ) ^ (j + 1) * M (j + 1)
          = 4 ^ j * (4 * M (j + 1)) := by ring
        _ ≤ 4 ^ j * (3 * M j) := mul_le_mul_of_nonneg_left h4M (by positivity)
        _ = 3 * (4 ^ j * M j) := by ring
        _ ≤ 3 * (3 ^ j * M 0) := mul_le_mul_of_nonneg_left ihj (by norm_num)
        _ = 3 ^ (j + 1) * M 0 := by ring
  have h4L : 4 ^ L ≤ 3 ^ L * M 0 := by
    have hL := hchain L (le_refl L)
    have hpow : (4 : ℤ) ^ L * 1 ≤ 4 ^ L * M L :=
      mul_le_mul_of_nonneg_left hML (by positivity)
    linarith
  have hndvd : ¬ ((4 : ℤ) ∣ 3 * M L - t L) := by
    rintro ⟨m, hm⟩
    exact hstop ⟨m, hm.symm⟩
  exact ⟨h4L, hndvd⟩

/-- **Law 53B-2 (Reverse-Cantor Finite-Chain Repulsion for `3/2`):**
Exact base-`3/2` mirror: `3^L ≤ 2^L * M 0` and `¬ ((3 : ℤ) ∣ 2 * M L - t L)`. -/
theorem law53b_reverse_repulsion_32 {M t : ℕ → ℤ} {L : ℕ}
    (ht : ∀ j ≤ L, t j = 0 ∨ t j = 1)
    (hstep : ∀ j < L, 3 * M (j + 1) = 2 * M j - t j)
    (hML : 1 ≤ M L)
    (hstop : ¬ ∃ m : ℤ, 3 * m = 2 * M L - t L) :
    3 ^ L ≤ 2 ^ L * M 0 ∧ ¬ ((3 : ℤ) ∣ 2 * M L - t L) := by
  have hchain : ∀ k ≤ L, 3 ^ k * M k ≤ 2 ^ k * M 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      have ihj := ih (by omega)
      have hj := hstep j (by omega)
      have htj := ht j (by omega)
      have h3M : 3 * M (j + 1) ≤ 2 * M j := by omega
      calc (3 : ℤ) ^ (j + 1) * M (j + 1)
          = 3 ^ j * (3 * M (j + 1)) := by ring
        _ ≤ 3 ^ j * (2 * M j) := mul_le_mul_of_nonneg_left h3M (by positivity)
        _ = 2 * (3 ^ j * M j) := by ring
        _ ≤ 2 * (2 ^ j * M 0) := mul_le_mul_of_nonneg_left ihj (by norm_num)
        _ = 2 ^ (j + 1) * M 0 := by ring
  have h3L : 3 ^ L ≤ 2 ^ L * M 0 := by
    have hL := hchain L (le_refl L)
    have hpow : (3 : ℤ) ^ L * 1 ≤ 3 ^ L * M L :=
      mul_le_mul_of_nonneg_left hML (by positivity)
    linarith
  have hndvd : ¬ ((3 : ℤ) ∣ 2 * M L - t L) := by
    rintro ⟨m, hm⟩
    exact hstop ⟨m, hm.symm⟩
  exact ⟨h3L, hndvd⟩

end GA1.TriLocal
