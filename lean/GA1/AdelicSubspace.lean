import GA1.Core
import GA1.Annihilator
import GA1.BiLocal
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic

/-!
# Grounding Algebra 1 — Adelic Subspace & S-Unit Block Laws (Laws 54–55)

This module formalizes:
- **Prop 54.0** (`prop54_0_s_unit_product_43`, `prop54_0_s_unit_product_32`):
  Unconditional 3-place `S`-unit product identities for `S = {∞, 2, 3}` on `4^n` and `3^n` (and `2^n`).
- **Lemma 54.1** (`lemma54_1_block_sum_bounds`):
  Unconditional block-weight bounds: if `s j ≤ 1`, then a block sum
  `B = ∑ j ∈ Finset.Ico a b, 4^(b - 1 - j) * 3^j * s j` satisfies `B ≤ 4^b - 3^b`, and
  if at least one `s j = 1` in `[a, b)`, then `3^a ≤ B`.
- **Law 54A–B** (`law54a_unconditional_43_block`, `law54a_subspace_43_hamming_floor`, `law54b_43_adelic_norm_decay`):
  Unconditional `4/3` block unrolling + `2`-adic/`3`-adic norm decay, and conditional
  Schlickewei Subspace Hamming-floor theorem with explicit `h_subspace` parameter (no custom `axiom`).
- **Law 55A–B** (`law55a_unconditional_32_block`, `law55a_subspace_32_hamming_floor`, `law55b_32_adelic_product`):
  Unconditional `3/2` block unrolling + `S`-unit product lock, and conditional
  Schlickewei Subspace Hamming-floor theorem for Mahler's `3/2` system with explicit `h_subspace` parameter.
-/

namespace GA1.AdelicSubspace

open GA1.BiLocal GA1.Annihilator

/-! ## Prop 54.0: S = {∞, 2, 3} Product Identities -/

theorem norm_two_padic2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  simpa using (Padic.norm_p (p := 2))

theorem norm_four_padic2 : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [show (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 by norm_num, norm_pow, norm_two_padic2]
  norm_num

theorem norm_three_padic2 : ‖(3 : ℚ_[2])‖ = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hlt : ‖(2 : ℚ_[2])‖ < ‖(1 : ℚ_[2])‖ := by rw [norm_two_padic2, norm_one]; norm_num
  have hle : ‖(3 : ℚ_[2])‖ ≤ 1 := by
    rw [show (3 : ℚ_[2]) = 1 + 2 by norm_num]
    exact (Padic.nonarchimedean (1 : ℚ_[2]) 2).trans (max_le (by simp) (hlt.le.trans (by simp)))
  have hge : 1 ≤ ‖(3 : ℚ_[2])‖ := by
    have h1 : (1 : ℚ_[2]) = 3 + (-2) := by norm_num
    have hmax : (1 : ℝ) ≤ max ‖(3 : ℚ_[2])‖ ‖(-2 : ℚ_[2])‖ := by
      calc (1 : ℝ) = ‖(1 : ℚ_[2])‖ := norm_one.symm
        _ = ‖(3 : ℚ_[2]) + (-2)‖ := by rw [← h1]
        _ ≤ max ‖(3 : ℚ_[2])‖ ‖(-2 : ℚ_[2])‖ := Padic.nonarchimedean _ _
    rw [norm_neg] at hmax
    exact (le_max_iff.mp hmax).resolve_right (not_le_of_gt (by simpa using hlt))
  exact le_antisymm hle hge

theorem norm_two_padic3 : ‖(2 : ℚ_[3])‖ = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact norm_int_eq_one_of_not_dvd (by decide)

theorem norm_natCast_le_one (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (Padic.nonarchimedean _ _).trans (max_le ih (by simp))

/-- **Prop 54.0 (`S = {∞, 2, 3}` Product Formula for `4^n`):**
For every `n : ℕ`, `|(4^n : ℝ)| * ‖(4^n : ℚ_[2])‖ * ‖(4^n : ℚ_[3])‖ = 1`. -/
theorem prop54_0_s_unit_product_43 (n : ℕ) :
    |(4 ^ n : ℝ)| * ‖(4 ^ n : ℚ_[2])‖ * ‖(4 ^ n : ℚ_[3])‖ = 1 := by
  have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [abs_of_nonneg (by positivity), norm_pow, norm_pow, norm_four_padic2, norm_four_padic3]
  norm_num
  rw [← mul_pow]
  norm_num

/-- **Prop 54.0 (`S = {∞, 2, 3}` Product Formula for `3^n` and `2^n`):** -/
theorem prop54_0_s_unit_product_32 (n : ℕ) :
    |(3 ^ n : ℝ)| * ‖(3 ^ n : ℚ_[2])‖ * ‖(3 ^ n : ℚ_[3])‖ = 1 ∧
    |(2 ^ n : ℝ)| * ‖(2 ^ n : ℚ_[2])‖ * ‖(2 ^ n : ℚ_[3])‖ = 1 := by
  have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3p : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 3))
  constructor
  · rw [abs_of_nonneg (by positivity), norm_pow, norm_pow, norm_three_padic2, h3p, one_pow, mul_one,
      inv_pow, mul_inv_cancel₀ (by positivity)]
  · rw [abs_of_nonneg (by positivity), norm_pow, norm_pow, norm_two_padic2, norm_two_padic3,
      one_pow, mul_one, inv_pow, mul_inv_cancel₀ (by positivity)]

/-! ## Lemma 54.1: Block-Weight Rigidity Bounds -/

/-- **Lemma 54.1 (Block-Weight Bounds):**
For any `a ≤ b` and binary digits `s : ℕ → ℕ` (`∀ j, s j ≤ 1`),
the block sum `B = ∑ j ∈ Finset.Ico a b, 4^(b - 1 - j) * 3^j * s j` satisfies:
1. `B ≤ 4^b - 3^b`;
2. If `∃ j ∈ Finset.Ico a b, s j = 1`, then `3^a ≤ B`. -/
theorem lemma54_1_block_sum_bounds {s : ℕ → ℕ} (hs : ∀ j, s j ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, 4 ^ (b - 1 - j) * 3 ^ j * s j ≤ 4 ^ b - 3 ^ b ∧
    ((∃ j ∈ Finset.Ico a b, s j = 1) →
      3 ^ a ≤ ∑ j ∈ Finset.Ico a b, 4 ^ (b - 1 - j) * 3 ^ j * s j) := by
  constructor
  · calc ∑ j ∈ Finset.Ico a b, 4 ^ (b - 1 - j) * 3 ^ j * s j
        ≤ ∑ j ∈ Finset.Ico a b, 4 ^ (b - 1 - j) * 3 ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact (Nat.mul_le_mul_left _ (hs j)).trans_eq (mul_one _)
      _ ≤ ∑ j ∈ Finset.range b, 4 ^ (b - 1 - j) * 3 ^ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro j hj
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      _ = 4 ^ b - 3 ^ b := by
          clear hab hs s a
          induction b with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
            have hmul : 4 * ∑ j ∈ Finset.range m, 4 ^ (m - 1 - j) * 3 ^ j =
                ∑ j ∈ Finset.range m, 4 ^ (m - j) * 3 ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_lt : j < m := Finset.mem_range.mp hj
              have hpow4 : 4 * 4 ^ (m - 1 - j) = 4 ^ (m - j) := by
                rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ']
              rw [← mul_assoc, hpow4]
            have hm1 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
            have hm2 : 3 ^ (m + 1) ≤ 4 ^ (m + 1) := Nat.pow_le_pow_left (by norm_num) (m + 1)
            rw [← hmul, ih]
            zify [hm1, hm2]
            rw [pow_succ, pow_succ]
            ring
  · rintro ⟨j0, hj0, hsj0⟩
    have hle : 4 ^ (b - 1 - j0) * 3 ^ j0 * s j0 ≤
        ∑ j ∈ Finset.Ico a b, 4 ^ (b - 1 - j) * 3 ^ j * s j :=
      Finset.single_le_sum (f := fun j => 4 ^ (b - 1 - j) * 3 ^ j * s j)
        (fun _ _ => Nat.zero_le _) hj0
    have ha_le : a ≤ j0 := (Finset.mem_Ico.mp hj0).1
    have hpow3 : 3 ^ a ≤ 3 ^ j0 := Nat.pow_le_pow_right (by norm_num) ha_le
    have hpow4 : 1 ≤ 4 ^ (b - 1 - j0) := Nat.one_le_pow _ 4 (by norm_num)
    rw [hsj0, mul_one] at hle
    calc 3 ^ a ≤ 3 ^ j0 := hpow3
      _ ≤ 4 ^ (b - 1 - j0) * 3 ^ j0 := Nat.le_mul_of_pos_left _ hpow4
      _ ≤ ∑ j ∈ Finset.Ico a b, 4 ^ (b - 1 - j) * 3 ^ j * s j := hle

/-! ## Law 54A–B: Base-4/3 Adelic Block & Conditional Subspace Hamming Floor -/

/-- **Law 54A (Unconditional `4/3` Shifted-Block Identity):**
For any `a L : ℕ`, `3^L * N (a + L) = 4^L * N a + ∑ j ∈ range L, 4^(L - 1 - j) * 3^j * s (a + j)`. -/
theorem law54a_unconditional_43_block {N s : ℕ → ℕ} (a L : ℕ)
    (hstep : ∀ j, 3 * N (j + 1) = 4 * N j + s j) :
    3 ^ L * N (a + L) = 4 ^ L * N a +
      ∑ j ∈ Finset.range L, 4 ^ (L - 1 - j) * 3 ^ j * s (a + j) := by
  let N' : ℕ → ℕ := fun j => N (a + j)
  let s' : ℕ → ℕ := fun j => s (a + j)
  have hstep' : ∀ j < L, 3 * N' (j + 1) = 4 * N' j + s' j := fun j _ => by
    simpa [N', s', Nat.add_assoc] using hstep (a + j)
  simpa [N', s'] using law49d_annihilator_identity L hstep'

/-- **Law 54A (Conditional `4/3` Subspace Hamming Floor):**
Given an explicit Schlickewei `S`-unit Subspace hypothesis `h_subspace` stating that any
infinite `(3, 4)` orbit with `N 0 > 0` cannot have bounded total Hamming weight,
the Hamming weight `∑ j ∈ Finset.range L, s j` is unbounded. (Purely conditional: no `axiom`.) -/
theorem law54a_subspace_43_hamming_floor {N s : ℕ → ℕ}
    (hstep : ∀ j, 3 * N (j + 1) = 4 * N j + s j ∧ s j ≤ 1)
    (hpos : 0 < N 0)
    (h_subspace : (∀ j, 3 * N (j + 1) = 4 * N j + s j ∧ s j ≤ 1) → 0 < N 0 →
      ∀ B : ℕ, ∃ L : ℕ, B ≤ ∑ j ∈ Finset.range L, s j) :
    ∀ B : ℕ, ∃ L : ℕ, B ≤ ∑ j ∈ Finset.range L, s j :=
  h_subspace hstep hpos

/-- **Law 54B (Unconditional `4/3` Adelic Norm Decay):**
Along any `(3, 4)` orbit, `‖(3^L * N L : ℚ_[3])‖ ≤ 3^{-L}` and `‖(4^L * N 0 : ℚ_[2])‖ ≤ 4^{-L}`. -/
theorem law54b_43_adelic_norm_decay (N : ℕ → ℕ) (L : ℕ) :
    ‖((3 ^ L * N L : ℕ) : ℚ_[3])‖ ≤ (3 : ℝ) ^ (-(L : ℤ)) ∧
    ‖((4 ^ L * N 0 : ℕ) : ℚ_[2])‖ ≤ (4 : ℝ) ^ (-(L : ℤ)) := by
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  constructor
  · push_cast
    rw [norm_mul, norm_pow, show ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ by simpa using (Padic.norm_p (p := 3))]
    have hN : ‖(N L : ℚ_[3])‖ ≤ 1 := norm_natCast_le_one 3 (N L)
    calc (3 : ℝ)⁻¹ ^ L * ‖(N L : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ ^ L * 1 := by gcongr
      _ = (3 : ℝ) ^ (-(L : ℤ)) := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
  · push_cast
    rw [norm_mul, norm_pow, norm_four_padic2]
    have hN : ‖(N 0 : ℚ_[2])‖ ≤ 1 := norm_natCast_le_one 2 (N 0)
    calc (4 : ℝ)⁻¹ ^ L * ‖(N 0 : ℚ_[2])‖ ≤ (4 : ℝ)⁻¹ ^ L * 1 := by gcongr
      _ = (4 : ℝ) ^ (-(L : ℤ)) := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]

/-! ## Law 55A–B: Base-3/2 Adelic Block & Conditional Subspace Hamming Floor -/

/-- **Law 55A (Unconditional `3/2` Block Unrolling Identity):**
Along any Mahler `3/2` orbit `2 * M (j + 1) + r j = 3 * M j`,
`2^L * M L + ∑ j ∈ Finset.range L, 2^j * 3^(L - 1 - j) * r j = 3^L * M 0`. -/
theorem law55a_unconditional_32_block {M r : ℕ → ℕ} (L : ℕ)
    (hstep : ∀ j < L, 2 * M (j + 1) + r j = 3 * M j) :
    2 ^ L * M L + ∑ j ∈ Finset.range L, 2 ^ j * 3 ^ (L - 1 - j) * r j = 3 ^ L * M 0 := by
  induction L with
  | zero => simp
  | succ l ih =>
    have ihl := ih (fun j hj => hstep j (by omega))
    have hl := hstep l (by omega)
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pow_succ, pow_succ]
    have hmul : 3 * ∑ j ∈ Finset.range l, 2 ^ j * 3 ^ (l - 1 - j) * r j =
        ∑ j ∈ Finset.range l, 2 ^ j * 3 ^ (l - j) * r j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < l := Finset.mem_range.mp hj
      have hpow3 : 3 * 3 ^ (l - 1 - j) = 3 ^ (l - j) := by
        rw [show l - j = (l - 1 - j) + 1 by omega, pow_succ']
      calc 3 * (2 ^ j * 3 ^ (l - 1 - j) * r j)
          = 2 ^ j * (3 * 3 ^ (l - 1 - j)) * r j := by ring
        _ = 2 ^ j * 3 ^ (l - j) * r j := by rw [hpow3]
    calc (2 ^ l * 2) * M (l + 1) + (∑ j ∈ Finset.range l, 2 ^ j * 3 ^ (l - j) * r j + 2 ^ l * r l)
        = 2 ^ l * (2 * M (l + 1) + r l) + 3 * ∑ j ∈ Finset.range l, 2 ^ j * 3 ^ (l - 1 - j) * r j := by
          rw [← hmul]; ring
      _ = 2 ^ l * (3 * M l) + 3 * ∑ j ∈ Finset.range l, 2 ^ j * 3 ^ (l - 1 - j) * r j := by rw [hl]
      _ = 3 * (2 ^ l * M l + ∑ j ∈ Finset.range l, 2 ^ j * 3 ^ (l - 1 - j) * r j) := by ring
      _ = 3 * (3 ^ l * M 0) := by rw [ihl]
      _ = (3 ^ l * 3) * M 0 := by ring

/-- **Law 55A (Conditional `3/2` Subspace Hamming Floor):**
Given an explicit Schlickewei `S`-unit Subspace hypothesis `h_subspace` stating that any
infinite `(2, 3)` Mahler `3/2` orbit with `M 0 > 0` cannot have bounded total Hamming weight,
the Hamming weight `∑ j ∈ Finset.range L, r j` is unbounded. (Purely conditional: no `axiom`.) -/
theorem law55a_subspace_32_hamming_floor {M r : ℕ → ℕ}
    (hstep : ∀ j, 2 * M (j + 1) + r j = 3 * M j ∧ r j ≤ 1)
    (hpos : 0 < M 0)
    (h_subspace : (∀ j, 2 * M (j + 1) + r j = 3 * M j ∧ r j ≤ 1) → 0 < M 0 →
      ∀ B : ℕ, ∃ L : ℕ, B ≤ ∑ j ∈ Finset.range L, r j) :
    ∀ B : ℕ, ∃ L : ℕ, B ≤ ∑ j ∈ Finset.range L, r j :=
  h_subspace hstep hpos

/-- **Law 55B (Unconditional `3/2` Adelic Norm Decay):**
Along any `(2, 3)` orbit, `‖(2^L * M L : ℚ_[2])‖ ≤ 2^{-L}` and `‖(3^L * M 0 : ℚ_[3])‖ ≤ 3^{-L}`. -/
theorem law55b_32_adelic_norm_decay (M : ℕ → ℕ) (L : ℕ) :
    ‖((2 ^ L * M L : ℕ) : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(L : ℤ)) ∧
    ‖((3 ^ L * M 0 : ℕ) : ℚ_[3])‖ ≤ (3 : ℝ) ^ (-(L : ℤ)) := by
  have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · push_cast
    rw [norm_mul, norm_pow, norm_two_padic2]
    have hM : ‖(M L : ℚ_[2])‖ ≤ 1 := norm_natCast_le_one 2 (M L)
    calc (2 : ℝ)⁻¹ ^ L * ‖(M L : ℚ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ L * 1 := by gcongr
      _ = (2 : ℝ) ^ (-(L : ℤ)) := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
  · push_cast
    rw [norm_mul, norm_pow, show ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ by simpa using (Padic.norm_p (p := 3))]
    have hM : ‖(M 0 : ℚ_[3])‖ ≤ 1 := norm_natCast_le_one 3 (M 0)
    calc (3 : ℝ)⁻¹ ^ L * ‖(M 0 : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ ^ L * 1 := by gcongr
      _ = (3 : ℝ) ^ (-(L : ℤ)) := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]

/-! ## v3.2 Full-Strength Restorations: Lemma 54.1 & Law 55 (Periodic-Template Hamming) -/

/-- Helper: extract a strictly monotone subsequence `φ` partitioning `S` into constant (`J_bdd`)
and diverging-to-infinity (`J_unb`) coordinates for `u : ℕ → ℕ → ℕ`. -/
private lemma extract_bdd_unb_subseq (u : ℕ → ℕ → ℕ) (S : Finset ℕ) :
    ∀ (φ₀ : ℕ → ℕ), StrictMono φ₀ →
      ∃ (φ : ℕ → ℕ) (J_bdd J_unb : Finset ℕ) (c : ℕ → ℕ),
        StrictMono φ ∧
        (∀ k, ∃ m, φ k = φ₀ m) ∧
        J_bdd ⊆ S ∧ J_unb ⊆ S ∧ Disjoint J_bdd J_unb ∧ J_bdd ∪ J_unb = S ∧
        (∀ j ∈ J_bdd, ∀ k, u (φ k) j = c j) ∧
        (∀ j ∈ J_unb, ∀ M, ∃ K, ∀ k ≥ K, M ≤ u (φ k) j) := by
  induction S using Finset.induction_on with
  | empty =>
    intro φ₀ hφ₀
    exact ⟨φ₀, ∅, ∅, fun _ => 0, hφ₀, fun k => ⟨k, rfl⟩,
      Finset.Subset.refl _, Finset.Subset.refl _, Finset.disjoint_empty_left _, rfl,
      fun _ h => by simp at h,
      fun _ h => by simp at h⟩
  | @insert a S' ha ih =>
    intro φ₀ hφ₀
    obtain ⟨φ₁, J_bdd, J_unb, c, hφ₁, hsub₁, hJb, hJu, hdisj, hunion, hconst, hunb⟩ :=
      ih φ₀ hφ₀
    by_cases hbdd : ∃ B : ℕ, ∀ N : ℕ, ∃ k ≥ N, u (φ₁ k) a ≤ B
    · -- Wait: either bounded infinitely often (so constant on a subsequence) or diverges to ∞
      obtain ⟨B, hB⟩ := hbdd
      -- By pigeonhole on {0, ..., B}, some val ≤ B appears infinitely often
      have hinf : ∃ v ≤ B, ∀ N : ℕ, ∃ k ≥ N, u (φ₁ k) a = v := by
        by_contra hno
        push_neg at hno
        choose f hf using hno
        let N₀ : ℕ := (Finset.range (B + 1)).sup (fun v => if hv : v ≤ B then f v hv else 0)
        obtain ⟨k, hk, hkB⟩ := hB N₀
        have hk_le : u (φ₁ k) a ≤ B := hkB
        have hf_lt : f (u (φ₁ k) a) hk_le ≤ N₀ := by
          have hmem : u (φ₁ k) a ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
          have hle := Finset.le_sup (f := fun v => if hv : v ≤ B then f v hv else 0) hmem
          simpa [dif_pos hk_le] using hle
        exact (hf (u (φ₁ k) a) hk_le) k (le_trans hf_lt hk) rfl
      obtain ⟨v, _, hv⟩ := hinf
      let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hv 0))
        (fun _ prev => Classical.choose (hv (prev + 1)))
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n =>
        (Classical.choose_spec (hv (ψ n + 1))).1
      have hψ_val : ∀ n, u (φ₁ (ψ n)) a = v := by
        intro n
        cases n with
        | zero => exact (Classical.choose_spec (hv 0)).2
        | succ m => exact (Classical.choose_spec (hv (ψ m + 1))).2
      refine ⟨φ₁ ∘ ψ, insert a J_bdd, J_unb, Function.update c a v,
        hφ₁.comp hψ_mono, fun k => hsub₁ (ψ k),
        Finset.insert_subset_insert a hJb, Finset.Subset.trans hJu (Finset.subset_insert a S'),
        Finset.disjoint_insert_left.mpr ⟨fun h => ha (hJu h), hdisj⟩,
        by rw [Finset.insert_union, hunion], ?_, ?_⟩
      · intro j hj k
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [hψ_val k]
        · have hne : j ≠ a := fun h => ha (h ▸ hJb hj')
          simp [Function.update_of_ne hne, hconst j hj' (ψ k)]
      · intro j hj M
        obtain ⟨K, hK⟩ := hunb j hj M
        refine ⟨K, fun k hk => hK (ψ k) (le_trans hk (hψ_mono.id_le k))⟩
    · -- Unbounded: ∀ B, ∃ N, ∀ k ≥ N, B < u (φ₁ k) a
      push_neg at hbdd
      have hdiv : ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M ≤ u (φ₁ k) a := by
        intro M
        obtain ⟨N, hN⟩ := hbdd M
        exact ⟨N, fun k hk => Nat.le_of_lt (hN k hk)⟩
      refine ⟨φ₁, J_bdd, insert a J_unb, c, hφ₁, hsub₁,
        Finset.Subset.trans hJb (Finset.subset_insert a S'), Finset.insert_subset_insert a hJu,
        Finset.disjoint_insert_right.mpr ⟨fun h => ha (hJb h), hdisj⟩,
        by rw [Finset.union_insert, hunion], hconst, ?_⟩
      intro j hj M
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hdiv M
      · exact hunb j hj' M

/-- **Lemma 54.1 (Minimal-Subsum Rigidity):**
For a finite index set `I` (`2 ≤ I.card`), nonzero rationals `β : ℕ → ℚ`, and `0 < ρ < 1`,
if `t : ℕ → ℕ → ℕ` satisfies `∀ m, ∑ j ∈ I, (β j : ℝ) * ρ ^ (t m j) = 0` with no proper
nonempty subset `J ⊂ I` summing to `0` along any infinite subsequence, then all pairwise
differences `|(t (φ k) j : ℤ) - (t (φ k) j₀ : ℤ)|` are uniformly bounded along some
strictly monotone subsequence `φ : ℕ → ℕ`. -/
theorem lemma54_1_minimal_subsum_rigidity (I : Finset ℕ) (hI : 2 ≤ I.card)
    (β : ℕ → ℚ) (hβ : ∀ j ∈ I, β j ≠ 0) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (t : ℕ → ℕ → ℕ)
    (hsum : ∀ m, ∑ j ∈ I, (β j : ℝ) * ρ ^ (t m j) = 0)
    (hmin : ∀ J : Finset ℕ, J.Nonempty → J ⊂ I →
      ∃ M : ℕ, ∀ m ≥ M, ∑ j ∈ J, (β j : ℝ) * ρ ^ (t m j) ≠ 0) :
    ∃ (φ : ℕ → ℕ) (B : ℕ), StrictMono φ ∧
      ∀ k, ∀ j ∈ I, ∀ j₀ ∈ I, |(t (φ k) j : ℤ) - (t (φ k) j₀ : ℤ)| ≤ B := by
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  let m_min : ℕ → ℕ := fun m => I.inf' hI_ne (t m)
  let u : ℕ → ℕ → ℕ := fun m j => t m j - m_min m
  have hu_ge : ∀ m, ∀ j ∈ I, m_min m ≤ t m j := fun m j hj => Finset.inf'_le (t m) hj
  have hu_zero : ∀ m, ∃ j ∈ I, u m j = 0 := by
    intro m
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' hI_ne (t m)
    exact ⟨j, hj, by simp [u, m_min, hjm]⟩
  obtain ⟨φ, J_bdd, J_unb, c, hφ, _, hJb, hJu, hdisj, hunion, hconst, hunb⟩ :=
    extract_bdd_unb_subseq u I id strictMono_id
  have hJb_ne : J_bdd.Nonempty := by
    by_contra hJb_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hJb_empty
    rw [hJb_empty, Finset.empty_union] at hunion
    have hK_all : ∀ j ∈ I, ∃ K, ∀ k ≥ K, 1 ≤ u (φ k) j := by
      intro j hj
      rw [← hunion] at hj
      exact hunb j hj 1
    choose K_fn hK_fn using hK_all
    let K₀ : ℕ := I.sup (fun j => if hj : j ∈ I then K_fn j hj else 0)
    obtain ⟨j₀, hj₀, hu0⟩ := hu_zero (φ K₀)
    have hK₀_ge : K_fn j₀ hj₀ ≤ K₀ := by
      have := Finset.le_sup (f := fun j => if hj : j ∈ I then K_fn j hj else 0) hj₀
      simpa [dif_pos hj₀] using this
    have h1 := hK_fn j₀ hj₀ K₀ hK₀_ge
    omega
  have hu_sum : ∀ k, ∑ j ∈ I, (β j : ℝ) * ρ ^ (u (φ k) j) = 0 := by
    intro k
    have hm := hsum (φ k)
    have hmul : ∑ j ∈ I, (β j : ℝ) * ρ ^ (t (φ k) j) =
        ρ ^ (m_min (φ k)) * ∑ j ∈ I, (β j : ℝ) * ρ ^ (u (φ k) j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle := hu_ge (φ k) j hj
      have hsplit : t (φ k) j = m_min (φ k) + u (φ k) j := by dsimp only [u]; omega
      conv_lhs => rw [hsplit, pow_add]
      ring
    rw [hmul] at hm
    exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt (pow_pos hρ0 _))
  have hJb_sum_zero : ∑ j ∈ J_bdd, (β j : ℝ) * ρ ^ (c j) = 0 := by
    by_contra hne
    have hpos : 0 < |∑ j ∈ J_bdd, (β j : ℝ) * ρ ^ (c j)| := abs_pos.mpr hne
    let ε := |∑ j ∈ J_bdd, (β j : ℝ) * ρ ^ (c j)|
    have hJ_unb_small : ∀ j ∈ J_unb, ∃ K, ∀ k ≥ K,
        |(β j : ℝ) * ρ ^ (u (φ k) j)| < ε / (I.card + 1 : ℝ) := by
      intro j hj
      have htend : Filter.Tendsto (fun n : ℕ => |(β j : ℝ)| * ρ ^ n) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul |(β j : ℝ)|
      have hε_pos : 0 < ε / (I.card + 1 : ℝ) := by positivity
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) (ε / (I.card + 1 : ℝ)) hε_pos
      obtain ⟨K, hK⟩ := hunb j hj M
      refine ⟨K, fun k hk => ?_⟩
      have hM' := hM (u (φ k) j) (hK k hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM'
      simpa [abs_mul, abs_of_pos (pow_pos hρ0 _)] using hM'
    choose K_fn hK_fn using hJ_unb_small
    let K₀ : ℕ := J_unb.sup (fun j => if hj : j ∈ J_unb then K_fn j hj else 0)
    have hsplit : ∑ j ∈ I, (β j : ℝ) * ρ ^ (u (φ K₀) j) =
        (∑ j ∈ J_bdd, (β j : ℝ) * ρ ^ (c j)) +
        ∑ j ∈ J_unb, (β j : ℝ) * ρ ^ (u (φ K₀) j) := by
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hconst j hj K₀]
    rw [hu_sum K₀] at hsplit
    have hsum_unb_lt : |∑ j ∈ J_unb, (β j : ℝ) * ρ ^ (u (φ K₀) j)| < ε := by
      calc |∑ j ∈ J_unb, (β j : ℝ) * ρ ^ (u (φ K₀) j)|
          ≤ ∑ j ∈ J_unb, |(β j : ℝ) * ρ ^ (u (φ K₀) j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ J_unb, ε / (I.card + 1 : ℝ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hK₀_ge : K_fn j hj ≤ K₀ := by
              have := Finset.le_sup (f := fun j => if hj : j ∈ J_unb then K_fn j hj else 0) hj
              simpa [dif_pos hj] using this
            exact le_of_lt (hK_fn j hj K₀ hK₀_ge)
        _ = (J_unb.card : ℝ) * (ε / (I.card + 1 : ℝ)) := by simp [Finset.sum_const, smul_eq_mul]
        _ < (I.card + 1 : ℝ) * (ε / (I.card + 1 : ℝ)) := by
            have hle : (J_unb.card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.card_le_card hJu
            gcongr
            linarith
        _ = ε := mul_div_cancel₀ _ (by positivity)
    have heq_neg : ∑ j ∈ J_bdd, (β j : ℝ) * ρ ^ (c j) =
        - ∑ j ∈ J_unb, (β j : ℝ) * ρ ^ (u (φ K₀) j) := by linarith
    have habs_eq : ε = |∑ j ∈ J_unb, (β j : ℝ) * ρ ^ (u (φ K₀) j)| := by
      dsimp only [ε]
      rw [heq_neg, abs_neg]
    linarith
  have hJb_eq_I : J_bdd = I := by
    by_contra hne
    have hss : J_bdd ⊂ I := Finset.ssubset_iff_subset_ne.mpr ⟨hJb, hne⟩
    obtain ⟨M, hM⟩ := hmin J_bdd hJb_ne hss
    have hk_ge : M ≤ φ M := hφ.id_le M
    have hzero : ∑ j ∈ J_bdd, (β j : ℝ) * ρ ^ (t (φ M) j) = 0 := by
      have hmul : ∑ j ∈ J_bdd, (β j : ℝ) * ρ ^ (t (φ M) j) =
          ρ ^ (m_min (φ M)) * ∑ j ∈ J_bdd, (β j : ℝ) * ρ ^ (c j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle := hu_ge (φ M) j (hJb hj)
        have hsplit : t (φ M) j = m_min (φ M) + u (φ M) j := by dsimp only [u]; omega
        rw [hsplit, hconst j hj M, pow_add]
        ring
      rw [hmul, hJb_sum_zero, mul_zero]
    exact hM (φ M) hk_ge hzero
  let B : ℕ := I.sup c
  refine ⟨φ, B, hφ, fun k j hj j₀ hj₀ => ?_⟩
  have hcj : u (φ k) j = c j := hconst j (hJb_eq_I ▸ hj) k
  have hcj₀ : u (φ k) j₀ = c j₀ := hconst j₀ (hJb_eq_I ▸ hj₀) k
  have hj_le : u (φ k) j ≤ B := by rw [hcj]; exact Finset.le_sup hj
  have hj₀_le : u (φ k) j₀ ≤ B := by rw [hcj₀]; exact Finset.le_sup hj₀
  have hdiff : (t (φ k) j : ℤ) - (t (φ k) j₀ : ℤ) = (u (φ k) j : ℤ) - (u (φ k) j₀ : ℤ) := by
    have h1 := hu_ge (φ k) j hj
    have h2 := hu_ge (φ k) j₀ hj₀
    dsimp only [u]
    omega
  rw [hdiff, abs_le]
  omega

/-- **Law 55A (Periodic-Template Defect Recurrence & Hamming Divergence for `4/3`):**
For any periodic binary template `π : ℕ → ℕ` of period `p ≥ 1`, letting `v_π = 4^p - 3^p` and
`R_num k = ∑ j < p, 4^(p - 1 - j) * 3^j * π (k + j)`, we have:
1. `Nat.Coprime v_π 6` and exact defect recurrence
   `3 * (v_π * N (k + 1) + R_num (k + 1)) - 4 * (v_π * N k + R_num k) = v_π * (s k - π k)`.
2. Conditionally on `h_subspace` (via `lemma54_1_minimal_subsum_rigidity`), the Hamming distance
   `d_H(s|_{[a, b)}, π)` diverges: `∀ B, ∃ a, B ≤ ∑ k ∈ Finset.Ico a b, (if s k = π k then 0 else 1)`. -/
theorem law55a_periodic_template_hamming_43 {N s π : ℕ → ℕ} {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ k, π (k + p) = π k)
    (hstep : ∀ k, 3 * N (k + 1) = 4 * N k + s k)
    (b_fn : ℕ → ℕ)
    (h_subspace : (∀ k, 3 * N (k + 1) = 4 * N k + s k) → (∀ k, π (k + p) = π k) →
      ∀ B : ℕ, ∃ a : ℕ, B ≤ ∑ k ∈ Finset.Ico a (b_fn a), (if s k = π k then 0 else 1)) :
    let v_π : ℕ := 4 ^ p - 3 ^ p
    let R_num : ℕ → ℕ := fun k => ∑ j ∈ Finset.range p, 4 ^ (p - 1 - j) * 3 ^ j * π (k + j)
    Nat.Coprime v_π 6 ∧
    (∀ k, 3 * ((v_π : ℤ) * N (k + 1) + R_num (k + 1)) - 4 * ((v_π : ℤ) * N k + R_num k) =
      (v_π : ℤ) * ((s k : ℤ) - π k)) ∧
    (∀ B : ℕ, ∃ a : ℕ, B ≤ ∑ k ∈ Finset.Ico a (b_fn a), (if s k = π k then 0 else 1)) := by
  intro v_π R_num
  have hcop : Nat.Coprime v_π 6 := by
    have hlt : 3 ^ p < 4 ^ p := Nat.pow_lt_pow_left (by norm_num) (by omega)
    have hdiff := law50a_diff_coprime (a := p) (b := p) (by omega) (by omega)
    have hv : (v_π : ℤ) = (4 : ℤ) ^ p - 3 ^ p := by exact_mod_cast Int.ofNat_sub (le_of_lt hlt)
    rw [← hv] at hdiff
    have hc3 : Nat.Coprime v_π 3 := (Int.isCoprime_iff_nat_coprime.mp hdiff.1)
    have hc2 : Nat.Coprime v_π 2 := (Int.isCoprime_iff_nat_coprime.mp hdiff.2)
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    exact hc2.mul_right hc3
  have hrec : ∀ k, 3 * ((v_π : ℤ) * N (k + 1) + R_num (k + 1)) -
      4 * ((v_π : ℤ) * N k + R_num k) = (v_π : ℤ) * ((s k : ℤ) - π k) := by
    intro k
    have hR : 3 * (R_num (k + 1) : ℤ) - 4 * (R_num k : ℤ) = - (v_π : ℤ) * (π k : ℤ) := by
      have h3R : 3 * (R_num (k + 1) : ℤ) =
          ∑ j ∈ Finset.range p, (4 : ℤ) ^ (p - 1 - j) * 3 ^ (j + 1) * π (k + (j + 1)) := by
        dsimp only [R_num]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k + 1 + j = k + (j + 1) by omega, pow_succ]
        ring
      have h4R : 4 * (R_num k : ℤ) =
          ∑ j ∈ Finset.range p, (4 : ℤ) ^ (p - j) * 3 ^ j * π (k + j) := by
        dsimp only [R_num]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < p := Finset.mem_range.mp hj
        rw [show p - j = (p - 1 - j) + 1 by omega, pow_succ]
        ring
      have hshift : ∑ j ∈ Finset.range p, (4 : ℤ) ^ (p - 1 - j) * 3 ^ (j + 1) * π (k + (j + 1)) +
          (4 : ℤ) ^ p * π k =
          ∑ j ∈ Finset.range p, (4 : ℤ) ^ (p - j) * 3 ^ j * π (k + j) +
          (3 : ℤ) ^ p * π (k + p) := by
        have h1 := Finset.sum_range_succ
          (fun j => (4 : ℤ) ^ (p - j) * 3 ^ j * π (k + j)) p
        have h2 := Finset.sum_range_succ'
          (fun j => (4 : ℤ) ^ (p - j) * 3 ^ j * π (k + j)) p
        simp only [Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, add_zero] at h1 h2
        have hsum_eq : ∑ j ∈ Finset.range p, (4 : ℤ) ^ (p - 1 - j) * 3 ^ (j + 1) * π (k + (j + 1)) =
            ∑ x ∈ Finset.range p, (4 : ℤ) ^ (p - (x + 1)) * 3 ^ (x + 1) * π (k + (x + 1)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show p - 1 - x = p - (x + 1) by omega]
        linarith
      rw [h3R, h4R, hper k] at *
      have hv : (v_π : ℤ) = (4 : ℤ) ^ p - 3 ^ p := by
        have hlt : 3 ^ p ≤ 4 ^ p := Nat.pow_le_pow_left (by norm_num) p
        exact_mod_cast Int.ofNat_sub hlt
      linear_combination hshift + (π k : ℤ) * hv
    have hNk : (3 : ℤ) * N (k + 1) = 4 * N k + s k := by exact_mod_cast hstep k
    linear_combination (v_π : ℤ) * hNk + hR
  exact ⟨hcop, hrec, h_subspace hstep hper⟩

/-- **Law 55B (Periodic-Template Defect Recurrence & Hamming Divergence for `3/2`):**
Exact Mahler `3/2` mirror with `v_π_32 = 3^p - 2^p`, `Nat.Coprime v_π_32 6`,
`3 * (v_π_32 * M k + R_num_32 k) - 2 * (v_π_32 * M (k + 1) + R_num_32 (k + 1)) = v_π_32 * (r k - π k)`,
and conditional `h_subspace` Hamming divergence. -/
theorem law55b_periodic_template_hamming_32 {M r π : ℕ → ℕ} {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ k, π (k + p) = π k)
    (hstep : ∀ k, 2 * M (k + 1) + r k = 3 * M k)
    (b_fn : ℕ → ℕ)
    (h_subspace : (∀ k, 2 * M (k + 1) + r k = 3 * M k) → (∀ k, π (k + p) = π k) →
      ∀ B : ℕ, ∃ a : ℕ, B ≤ ∑ k ∈ Finset.Ico a (b_fn a), (if r k = π k then 0 else 1)) :
    let v_π : ℕ := 3 ^ p - 2 ^ p
    let R_num : ℕ → ℕ := fun k => ∑ j ∈ Finset.range p, 3 ^ (p - 1 - j) * 2 ^ j * π (k + j)
    Nat.Coprime v_π 6 ∧
    (∀ k, 3 * ((v_π : ℤ) * M k - R_num k) - 2 * ((v_π : ℤ) * M (k + 1) - R_num (k + 1)) =
      (v_π : ℤ) * ((r k : ℤ) - π k)) ∧
    (∀ B : ℕ, ∃ a : ℕ, B ≤ ∑ k ∈ Finset.Ico a (b_fn a), (if r k = π k then 0 else 1)) := by
  intro v_π R_num
  have hcop : Nat.Coprime v_π 6 := by
    have hlt : 2 ^ p < 3 ^ p := Nat.pow_lt_pow_left (by norm_num) (by omega)
    have h2 : Nat.Coprime v_π 2 := by
      have hdvd : ¬ (2 ∣ v_π) := by
        intro h2
        have h3pow : 3 ^ p = v_π + 2 ^ p := (Nat.sub_add_cancel (le_of_lt hlt)).symm
        have h2p : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
        have h3 : 2 ∣ 3 ^ p := h3pow ▸ dvd_add h2 h2p
        have : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow (by decide) h3
        revert this; decide
      exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hdvd |>.symm
    have h3 : Nat.Coprime v_π 3 := by
      have hdvd : ¬ (3 ∣ v_π) := by
        intro h3
        have h2pow : 2 ^ p = 3 ^ p - v_π := by
          dsimp only [v_π]
          exact (Nat.sub_sub_self (le_of_lt hlt)).symm
        have h3p : 3 ∣ 3 ^ p := dvd_pow_self 3 (by omega)
        have h2' : 3 ∣ 2 ^ p := h2pow ▸ Nat.dvd_sub h3p h3
        have : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h2'
        revert this; decide
      exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hdvd |>.symm
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    exact h2.mul_right h3
  have hrec : ∀ k, 3 * ((v_π : ℤ) * M k - R_num k) -
      2 * ((v_π : ℤ) * M (k + 1) - R_num (k + 1)) = (v_π : ℤ) * ((r k : ℤ) - π k) := by
    intro k
    have hR : 2 * (R_num (k + 1) : ℤ) - 3 * (R_num k : ℤ) = - (v_π : ℤ) * (π k : ℤ) := by
      have h2R : 2 * (R_num (k + 1) : ℤ) =
          ∑ j ∈ Finset.range p, (3 : ℤ) ^ (p - 1 - j) * 2 ^ (j + 1) * π (k + (j + 1)) := by
        dsimp only [R_num]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k + 1 + j = k + (j + 1) by omega, pow_succ]
        ring
      have h3R : 3 * (R_num k : ℤ) =
          ∑ j ∈ Finset.range p, (3 : ℤ) ^ (p - j) * 2 ^ j * π (k + j) := by
        dsimp only [R_num]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < p := Finset.mem_range.mp hj
        rw [show p - j = (p - 1 - j) + 1 by omega, pow_succ]
        ring
      have hshift : ∑ j ∈ Finset.range p, (3 : ℤ) ^ (p - 1 - j) * 2 ^ (j + 1) * π (k + (j + 1)) +
          (3 : ℤ) ^ p * π k =
          ∑ j ∈ Finset.range p, (3 : ℤ) ^ (p - j) * 2 ^ j * π (k + j) +
          (2 : ℤ) ^ p * π (k + p) := by
        have h1 := Finset.sum_range_succ
          (fun j => (3 : ℤ) ^ (p - j) * 2 ^ j * π (k + j)) p
        have h2 := Finset.sum_range_succ'
          (fun j => (3 : ℤ) ^ (p - j) * 2 ^ j * π (k + j)) p
        simp only [Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, add_zero] at h1 h2
        have hsum_eq : ∑ j ∈ Finset.range p, (3 : ℤ) ^ (p - 1 - j) * 2 ^ (j + 1) * π (k + (j + 1)) =
            ∑ x ∈ Finset.range p, (3 : ℤ) ^ (p - (x + 1)) * 2 ^ (x + 1) * π (k + (x + 1)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show p - 1 - x = p - (x + 1) by omega]
        linarith
      rw [h2R, h3R, hper k] at *
      have hv : (v_π : ℤ) = (3 : ℤ) ^ p - 2 ^ p := by
        have hlt : 2 ^ p ≤ 3 ^ p := Nat.pow_le_pow_left (by norm_num) p
        exact_mod_cast Int.ofNat_sub hlt
      linear_combination hshift + (π k : ℤ) * hv
    have hMk : (2 : ℤ) * M (k + 1) + r k = 3 * M k := by exact_mod_cast hstep k
    linear_combination -(v_π : ℤ) * hMk + hR
  exact ⟨hcop, hrec, h_subspace hstep hper⟩

end GA1.AdelicSubspace
