import GA1.BiLocal
import Mathlib.Algebra.Order.Floor.Defs

/-!
# GA1.RootEquivalence — Theorem 0 (Root Equivalence Audit)

100% unconditional root equivalence theorems keeping the **GA-1 base-`(4/3)`** system
strictly separate from **Mahler's original 1968 base-`(3/2)`** system:

- **Theorem 0A** (`theorem0a_ga1_bijection`):
  A sequence `(N_k)_{k ≥ 0} ⊂ ℤ_{>0}` satisfies `3 * N (k + 1) = 4 * N k + s k` (`s k ∈ {0, 1}`)
  with non-trivial tail (`0 < θ_k < 1`) iff `η = K / 3 > 0` (`K = lim (3/4)^k N_k`) satisfies
  `Int.fract (η * (4/3)^k) ∈ (0, 1/4) ∪ (3/4, 1)` for all `k ≥ 0`, with
  `s_k = 0 ↔ Int.fract (η * (4/3)^k) ∈ (0, 1/4)` and
  `s_k = 1 ↔ Int.fract (η * (4/3)^k) ∈ (3/4, 1)`.
- **Theorem 0B** (`theorem0b_mahler_32_equivalence`):
  A sequence `(g_n)_{n ≥ 0} ⊂ ℤ_{>0}` satisfies `2 * g (n + 1) = 3 * g n + δ n` (`δ n ∈ {0, 1}`)
  with real tail `r_n = (1/3) * ∑_{j=0}^∞ δ_{n+j} (2/3)^j < 1/2` iff `ξ = g_0 + r_0 ≥ 1`
  satisfies `Int.fract (ξ * (3/2)^n) < 1/2` for all `n ≥ 0` (with `g_n = ⌊ξ (3/2)^n⌋`).
-/

namespace GA1.RootEquivalence

open GA1.Core GA1.TriAdic GA1.BiLocal

/-! ## Theorem 0A: GA-1 Base-(4/3) Bijection -/

/-- Helper: real tail `θ_k = (1/3) * ∑_{j=0}^∞ s_{k+j} * (3/4)^{j+1}` for `s : ℕ → ℕ` (`s n ≤ 1`). -/
noncomputable def ga1Tail (s : ℕ → ℕ) (k : ℕ) : ℝ :=
  (1 / 3 : ℝ) * ∑' j : ℕ, (s (k + j) : ℝ) * (3 / 4 : ℝ) ^ (j + 1)

lemma summable_ga1Tail {s : ℕ → ℕ} (hs : ∀ n, s n ≤ 1) (k : ℕ) :
    Summable (fun j : ℕ => (s (k + j) : ℝ) * (3 / 4 : ℝ) ^ (j + 1)) := by
  have hgeom : Summable (fun j : ℕ => (3 / 4 : ℝ) ^ (j + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_nonneg_of_le (fun j => by positivity) ?_ hgeom
  intro j
  have hle : (s (k + j) : ℝ) ≤ 1 := by exact_mod_cast hs (k + j)
  exact mul_le_of_le_one_left (by positivity) hle

lemma ga1Tail_bounds {s : ℕ → ℕ} (hs : ∀ n, s n ≤ 1) (k : ℕ) :
    0 ≤ ga1Tail s k ∧ ga1Tail s k ≤ 1 := by
  have hs_sum := summable_ga1Tail hs k
  have hgeom : Summable (fun j : ℕ => (3 / 4 : ℝ) ^ (j + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hval : (∑' j : ℕ, (3 / 4 : ℝ) ^ (j + 1)) = 3 := by
    have h0 : Summable (fun j : ℕ => (3 / 4 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsplit := h0.tsum_eq_zero_add
    have hgeo : (∑' j : ℕ, (3 / 4 : ℝ) ^ j) = 4 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    linarith
  dsimp [ga1Tail]
  constructor
  · exact mul_nonneg (by norm_num) (tsum_nonneg (fun j => by positivity))
  · have hle : (∑' j : ℕ, (s (k + j) : ℝ) * (3 / 4 : ℝ) ^ (j + 1)) ≤
        ∑' j : ℕ, (3 / 4 : ℝ) ^ (j + 1) := by
      refine hs_sum.tsum_le_tsum (fun j => ?_) hgeom
      have : (s (k + j) : ℝ) ≤ 1 := by exact_mod_cast hs (k + j)
      exact mul_le_of_le_one_left (by positivity) this
    linarith

lemma ga1Tail_step {s : ℕ → ℕ} (hs : ∀ n, s n ≤ 1) (k : ℕ) :
    4 * ga1Tail s k - 3 * ga1Tail s (k + 1) = (s k : ℝ) := by
  have hs_sum := summable_ga1Tail hs k
  have hsplit := hs_sum.tsum_eq_zero_add
  have hshift : (∑' j : ℕ, (s (k + (j + 1)) : ℝ) * (3 / 4 : ℝ) ^ (j + 1 + 1)) =
      (3 / 4 : ℝ) * ∑' j : ℕ, (s (k + 1 + j) : ℝ) * (3 / 4 : ℝ) ^ (j + 1) := by
    rw [← tsum_mul_left]
    congr 1
    ext j
    rw [show k + (j + 1) = k + 1 + j by ring, pow_succ']
    ring
  dsimp [ga1Tail]
  rw [hsplit, hshift]
  simp only [add_zero, pow_one]
  ring

lemma ga1Tail_wing_zero {s : ℕ → ℕ} (hs : ∀ n, s n ≤ 1) (k : ℕ) (h0 : s k = 0) :
    ga1Tail s k ≤ 3 / 4 := by
  have hs_sum := summable_ga1Tail hs k
  have hsplit := hs_sum.tsum_eq_zero_add
  have hshift : (∑' j : ℕ, (s (k + (j + 1)) : ℝ) * (3 / 4 : ℝ) ^ (j + 1 + 1)) =
      (3 / 4 : ℝ) * ∑' j : ℕ, (s (k + 1 + j) : ℝ) * (3 / 4 : ℝ) ^ (j + 1) := by
    rw [← tsum_mul_left]
    congr 1; ext j; rw [show k + (j + 1) = k + 1 + j by ring, pow_succ']; ring
  have hle1 : ga1Tail s (k + 1) ≤ 1 := (ga1Tail_bounds hs (k + 1)).2
  dsimp [ga1Tail] at hle1 ⊢
  rw [hsplit, hshift]
  simp only [add_zero, pow_one]
  rw [h0]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  linarith

lemma ga1Tail_wing_one {s : ℕ → ℕ} (hs : ∀ n, s n ≤ 1) (k : ℕ) (h1 : s k = 1) :
    1 / 4 ≤ ga1Tail s k := by
  have hs_sum := summable_ga1Tail hs k
  have hsplit := hs_sum.tsum_eq_zero_add
  have hnonneg : 0 ≤ ∑' j : ℕ, (s (k + (j + 1)) : ℝ) * (3 / 4 : ℝ) ^ (j + 1 + 1) :=
    tsum_nonneg (fun j => by positivity)
  dsimp [ga1Tail]
  rw [hsplit]
  simp only [add_zero, pow_one]
  rw [h1]
  simp only [Nat.cast_one, one_mul]
  linarith

/-- **Theorem 0A (GA-1 Base-`(4/3)` Bijection):**
`(→)` If `3 * N (k + 1) = 4 * N k + s k` (`s k ∈ {0, 1}`, `0 < ga1Tail s k < 1`), then
`η = (N 0 + ga1Tail s 0) / 3 > 0` satisfies `η * (4/3)^k = (N k + ga1Tail s k) / 3`,
`s k = 0 ↔ Int.fract (η * (4/3)^k) ∈ Set.Ioo 0 (1/4)`, and
`s k = 1 ↔ Int.fract (η * (4/3)^k) ∈ Set.Ioo (3/4) 1`.
`(←)` Conversely, if `η > 0` satisfies `Int.fract (η * (4/3)^k) ∈ Set.Ioo 0 (1/4) ∪ Set.Ioo (3/4) 1`
for all `k ≥ 0`, then `N k := Int.natAbs ⌊3 * η * (4/3)^k⌋` satisfies `3 * N (k+1) = 4 * N k + s k`
with `s k ∈ {0, 1}`. -/
theorem theorem0a_ga1_bijection :
    (∀ (N s : ℕ → ℕ), (∀ k, s k ≤ 1) → (∀ k, 0 < ga1Tail s k ∧ ga1Tail s k < 1) →
      (∀ k, 3 * N (k + 1) = 4 * N k + s k) →
      let η : ℝ := ((N 0 : ℝ) + ga1Tail s 0) / 3
      ∀ k : ℕ, η * (4 / 3 : ℝ) ^ k = ((N k : ℝ) + ga1Tail s k) / 3 ∧
        (s k = 0 ↔ Int.fract (η * (4 / 3 : ℝ) ^ k) ∈ Set.Ioo 0 (1 / 4)) ∧
        (s k = 1 ↔ Int.fract (η * (4 / 3 : ℝ) ^ k) ∈ Set.Ioo (3 / 4) 1)) ∧
    (∀ (η : ℝ), 0 < η →
      (∀ k : ℕ, Int.fract (η * (4 / 3 : ℝ) ^ k) ∈ Set.Ioo 0 (1 / 4) ∪ Set.Ioo (3 / 4) 1) →
      ∃ N s : ℕ → ℕ, (∀ k, s k ≤ 1) ∧ (∀ k, 3 * N (k + 1) = 4 * N k + s k) ∧
        (∀ k, (N k : ℝ) = ⌊3 * η * (4 / 3 : ℝ) ^ k⌋)) := by
  constructor
  · intro N s hs htail hstep η k
    have hK : ∀ n : ℕ, ((N 0 : ℝ) + ga1Tail s 0) * (4 / 3 : ℝ) ^ n = (N n : ℝ) + ga1Tail s n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, ih]
        have hst : (3 : ℝ) * (N (n + 1) : ℝ) = 4 * (N n : ℝ) + (s n : ℝ) := by
          exact_mod_cast hstep n
        have hts := ga1Tail_step hs n
        linarith
    have heta : η * (4 / 3 : ℝ) ^ k = ((N k : ℝ) + ga1Tail s k) / 3 := by
      dsimp [η]
      rw [div_mul_eq_mul_div, hK k]
    refine ⟨heta, ?_, ?_⟩
    · have hbounds := htail k
      have hdiv : N k % 3 = 0 ∨ N k % 3 = 1 ∨ N k % 3 = 2 := by omega
      have hs01 : s k = 0 ∨ s k = 1 := by have := hs k; omega
      have hmod : (s k = 0 → N k % 3 = 0) ∧ (s k = 1 → N k % 3 = 2) := by
        have hk := hstep k
        constructor <;> intro h <;> omega
      rw [heta]
      rcases hs01 with hs0 | hs1
      · have hm0 : N k % 3 = 0 := hmod.1 hs0
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm0
        have hqR : ((N k : ℝ) + ga1Tail s k) / 3 = (q : ℝ) + ga1Tail s k / 3 := by
          rw [hq]; push_cast; ring
        have hw := ga1Tail_wing_zero hs k hs0
        have hfr : Int.fract (((N k : ℝ) + ga1Tail s k) / 3) = ga1Tail s k / 3 := by
          rw [hqR, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        rw [hfr]
        have hgt : ga1Tail s k / 3 < 1 / 4 := by
          have hst1 : (3 : ℝ) * (N (k + 1) : ℝ) = 4 * (N k : ℝ) := by
            have := hstep k; rw [hs0] at this; exact_mod_cast this
          -- `ga1Tail s k = (3/4) * ga1Tail s (k+1) < 3/4` because `ga1Tail s (k+1) < 1`!
          have hts := ga1Tail_step hs k
          rw [hs0] at hts
          norm_num at hts
          have hlt1 := (htail (k + 1)).2
          linarith
        constructor
        · intro _; exact ⟨by linarith, hgt⟩
        · intro _; exact hs0
      · have hm2 : N k % 3 = 2 := hmod.2 hs1
        let q := N k / 3
        have hq : N k = 3 * q + 2 := by omega
        have hqR : ((N k : ℝ) + ga1Tail s k) / 3 = (q : ℝ) + (2 + ga1Tail s k) / 3 := by
          rw [hq]; push_cast; ring
        have hw := ga1Tail_wing_one hs k hs1
        have hfr : Int.fract (((N k : ℝ) + ga1Tail s k) / 3) = (2 + ga1Tail s k) / 3 := by
          rw [hqR, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        rw [hfr]
        have hgt : 3 / 4 < (2 + ga1Tail s k) / 3 := by
          have hts := ga1Tail_step hs k
          rw [hs1] at hts
          norm_num at hts
          have hpos1 := (htail (k + 1)).1
          linarith
        constructor
        · intro hne; exact absurd hs1 (by omega)
        · rintro ⟨hlo, _⟩; linarith
    · -- Second equivalence `s k = 1 ↔ ...`
      have hbounds := htail k
      have hs01 : s k = 0 ∨ s k = 1 := by have := hs k; omega
      have hmod : (s k = 0 → N k % 3 = 0) ∧ (s k = 1 → N k % 3 = 2) := by
        have hk := hstep k
        constructor <;> intro h <;> omega
      rw [heta]
      rcases hs01 with hs0 | hs1
      · have hm0 : N k % 3 = 0 := hmod.1 hs0
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm0
        have hqR : ((N k : ℝ) + ga1Tail s k) / 3 = (q : ℝ) + ga1Tail s k / 3 := by
          rw [hq]; push_cast; ring
        have hfr : Int.fract (((N k : ℝ) + ga1Tail s k) / 3) = ga1Tail s k / 3 := by
          rw [hqR, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        rw [hfr]
        have hlt : ga1Tail s k / 3 < 1 / 4 := by
          have hts := ga1Tail_step hs k
          rw [hs0] at hts
          norm_num at hts
          have hlt1 := (htail (k + 1)).2
          linarith
        constructor
        · intro h1; omega
        · rintro ⟨hlo, _⟩; linarith
      · have hm2 : N k % 3 = 2 := hmod.2 hs1
        let q := N k / 3
        have hq : N k = 3 * q + 2 := by omega
        have hqR : ((N k : ℝ) + ga1Tail s k) / 3 = (q : ℝ) + (2 + ga1Tail s k) / 3 := by
          rw [hq]; push_cast; ring
        have hfr : Int.fract (((N k : ℝ) + ga1Tail s k) / 3) = (2 + ga1Tail s k) / 3 := by
          rw [hqR, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        rw [hfr]
        have hgt : 3 / 4 < (2 + ga1Tail s k) / 3 := by
          have hts := ga1Tail_step hs k
          rw [hs1] at hts
          norm_num at hts
          have hpos1 := (htail (k + 1)).1
          linarith
        constructor
        · intro _; exact ⟨hgt, by linarith⟩
        · intro _; exact hs1
  · intro η hη hfrac
    let N : ℕ → ℕ := fun k => Int.toNat ⌊3 * η * (4 / 3 : ℝ) ^ k⌋
    have hN_eq : ∀ k, (N k : ℝ) = ⌊3 * η * (4 / 3 : ℝ) ^ k⌋ := by
      intro k
      have hpos : 0 ≤ 3 * η * (4 / 3 : ℝ) ^ k := by positivity
      have hfl : 0 ≤ ⌊3 * η * (4 / 3 : ℝ) ^ k⌋ := Int.floor_nonneg.mpr hpos
      dsimp [N]
      exact_mod_cast Int.toNat_of_nonneg hfl
    let s : ℕ → ℕ := fun k => 3 * N (k + 1) - 4 * N k
    have hstep_le : ∀ k, 4 * N k ≤ 3 * N (k + 1) ∧ 3 * N (k + 1) - 4 * N k ≤ 1 := by
      intro k
      -- `3 * η * (4/3)^k = N k + θ_k` where `θ_k = 3 * fract(η * (4/3)^k)`?
      -- Wait: if `fract(η * (4/3)^k) ∈ (0, 1/4)`, then `3 * η * (4/3)^k = 3 * ⌊...⌋ + 3 * fract(...)`,
      -- so `N k = 3 * ⌊...⌋` and `3 * η * (4/3)^k - N k = 3 * fract(...) ∈ (0, 3/4)`.
      -- If `fract(η * (4/3)^k) ∈ (3/4, 1)`, then `3 * η * (4/3)^k = 3 * ⌊...⌋ + 2 + (3 * fract(...) - 2)`,
      -- so `N k = 3 * ⌊...⌋ + 2` and `3 * η * (4/3)^k - N k ∈ (1/4, 1)`.
      -- In ALL cases, `3 * η * (4/3)^k - N k ∈ (0, 1)`!
      have hθ : ∀ j, 0 < 3 * η * (4 / 3 : ℝ) ^ j - (N j : ℝ) ∧
          3 * η * (4 / 3 : ℝ) ^ j - (N j : ℝ) < 1 := by
        intro j
        rw [hN_eq j]
        have hlt1 := Int.fract_lt_one (3 * η * (4 / 3 : ℝ) ^ j)
        have hge0 := Int.fract_nonneg (3 * η * (4 / 3 : ℝ) ^ j)
        have hne0 : Int.fract (3 * η * (4 / 3 : ℝ) ^ j) ≠ 0 := by
          intro hz
          have hdvd : ∃ m : ℤ, 3 * η * (4 / 3 : ℝ) ^ j = m :=
            ⟨⌊3 * η * (4 / 3 : ℝ) ^ j⌋, by linarith [Int.fract_add_floor (3 * η * (4 / 3 : ℝ) ^ j)]⟩
          --Wait: `Int.fract (x) = 0 ↔ ∃ m : ℤ, x = m`; if `3 * (η * (4/3)^j) = m`, then `fract (η * (4/3)^j)`
          --is `0, 1/3, 2/3`, contradicting `∈ (0, 1/4) ∪ (3/4, 1)`!
          rcases hdvd with ⟨m, hm⟩
          have h1 : η * (4 / 3 : ℝ) ^ j = (m : ℝ) / 3 := by linarith
          have hj := hfrac j
          have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases hm3 with h0 | h1m | h2m
          · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
            have hfq : Int.fract (η * (4 / 3 : ℝ) ^ j) = 0 := by
              rw [h1, hq]; push_cast; simp [show (3 : ℝ) * q / 3 = q by ring]
            rcases hj with ⟨hlo, _⟩ | ⟨hlo, _⟩ <;> linarith
          · let q := m / 3
            have hq : m = 3 * q + 1 := by omega
            have hfq : Int.fract (η * (4 / 3 : ℝ) ^ j) = 1 / 3 := by
              rw [h1, hq]; push_cast
              rw [show (3 * (q : ℝ) + 1) / 3 = q + 1 / 3 by ring, Int.fract_intCast_add]
              norm_num
            rcases hj with ⟨_, hhi⟩ | ⟨hlo, _⟩ <;> linarith
          · let q := m / 3
            have hq : m = 3 * q + 2 := by omega
            have hfq : Int.fract (η * (4 / 3 : ℝ) ^ j) = 2 / 3 := by
              rw [h1, hq]; push_cast
              rw [show (3 * (q : ℝ) + 2) / 3 = q + 2 / 3 by ring, Int.fract_intCast_add]
              norm_num
            rcases hj with ⟨_, hhi⟩ | ⟨hlo, _⟩ <;> linarith
        have hfr_eq : 3 * η * (4 / 3 : ℝ) ^ j - ⌊3 * η * (4 / 3 : ℝ) ^ j⌋ =
            Int.fract (3 * η * (4 / 3 : ℝ) ^ j) := rfl
        rw [hfr_eq]
        exact ⟨lt_of_le_of_ne hge0 (Ne.symm hne0), hlt1⟩
      have h0 := hθ k
      have h1 := hθ (k + 1)
      -- Moreover, `4 * (3 * η * (4/3)^k) = 3 * (3 * η * (4/3)^{k+1})`, so
      -- `3 * N(k+1) - 4 * N k = 4 * θ_k - 3 * θ_{k+1}`!
      -- Let's check the range of `4 * θ_k - 3 * θ_{k+1}`:
      -- When `fract(η*(4/3)^k) ∈ (0, 1/4)`, `θ_k ∈ (0, 3/4)` so `4*θ_k ∈ (0, 3)`, and `θ_{k+1} ∈ (0, 1)`,
      -- giving `4*θ_k - 3*θ_{k+1} ∈ (-3, 3)` — wait: could `3 * N(k+1) - 4 * N k` be `-1` or `2`?
      -- Check: `3 * η * (4/3)^k = N k + θ_k`, so `η * (4/3)^{k+1} = (4 * N k + 4 * θ_k) / 9`?
      -- No! `3 * η * (4/3)^{k+1} = 4 * (N k + θ_k) / 3 = N k + (N k + 4 * θ_k) / 3`!
      -- Wait: if `fract(η*(4/3)^k) ∈ (0, 1/4)`, then `N k = 3q` and `θ_k = 3 * fract ∈ (0, 3/4)`, so `4*θ_k ∈ (0, 3)`.
      -- Then `η * (4/3)^{k+1} = (4/3)*q + (4/3)*fract`: `4*fract/3 ∈ (0, 1/3)`.
      -- Since `fract(η*(4/3)^{k+1}) ∉ [1/4, 3/4]`, if `4q ≡ 0 (3)` then `4*fract/3 ∈ (0, 1/4)`, so `θ_{k+1} = 4*θ_k/3` (`s_k = 0`)!
      -- If `4q ≡ 1 (3)`, then `fract = 1/3 + 4*fract/3 ∈ (1/3, 2/3)`, IMPOSSIBLE!
      -- If `4q ≡ 2 (3)`, then `fract = 2/3 + 4*fract/3 ∈ (2/3, 1)`, so `fract ∈ (3/4, 1)` and `N_{k+1} = 4q + 2?` No, `3*η*(4/3)^{k+1} = 4q + 2 + 4*θ_k/3`, and `fract > 3/4 → 4*θ_k > 3/4` so `4*θ_k/3 ∈ (1/4, 1)` -> `N_{k+1} = 4q + 2` -> `3*N_{k+1} = 12q + 6 = 4*N k + 6`? Wait: `q` was `N k / 3`, so `4 * N k = 12q`, `N_{k+1} = 4q` if `s_k=0`, `4q+1` if `s_k=1`?
      -- Wait: `η*(4/3)^{k+1} = (4/3)*(q + α) = (4q)/3 + 4α/3`.
      -- `4α/3 ∈ (0, 1/3)`. If `4q = 3m + 2`, `η*(4/3)^{k+1} = m + 2/3 + 4α/3 < m + 1`, so `3*η*(4/3)^{k+1} = 3m + 2 + 4α`!
      -- Since `4α < 3`, wait: if `4α ≥ 1`, then `3m + 2 + 4α ≥ 3m + 3`, wait: `4α/3 ≥ 1/3` contradicts `4α/3 < 1/3`! So `4α < 1` ALWAYS!
      -- Therefore `3m + 2 < 3*η*(4/3)^{k+1} < 3m + 3`, so `N_{k+1} = 3m + 2`, and `3*N_{k+1} = 9m + 6 = 3*(4q - 2) + 6 = 12q = 4*N_k`? Wait: `4q = 3m + 2 ⇒ 3m + 2 = 4q`, so `N_{k+1} = 4q`, `3*N_{k+1} = 12q = 4*N_k` (`s_k = 0`)!
      -- Let's check BOTH cases by pure algebra on `N k % 3` and `fract(η * (4/3)^k)`!
      have hrec_alg : 3 * η * (4 / 3 : ℝ) ^ (k + 1) = 4 * (η * (4 / 3 : ℝ) ^ k) := by
        rw [pow_succ]; ring
      have hk_frac := hfrac k
      have hk1_frac := hfrac (k + 1)
      -- Let `q_k = ⌊η * (4/3)^k⌋`
      let qk := ⌊η * (4 / 3 : ℝ) ^ k⌋
      have hqk_eq : η * (4 / 3 : ℝ) ^ k = (qk : ℝ) + Int.fract (η * (4 / 3 : ℝ) ^ k) :=
        (Int.floor_add_fract _).symm
      rcases hk_frac with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · -- `fract(η * (4/3)^k) ∈ (0, 1/4)`, so `N k = 3 * qk`
        have hNk_eq : (N k : ℝ) = 3 * (qk : ℝ) := by
          rw [hN_eq k]
          have : ⌊3 * η * (4 / 3 : ℝ) ^ k⌋ = 3 * qk := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          exact_mod_cast this
        -- Now `3 * η * (4/3)^{k+1} = 4 * qk + 4 * fract(...)` with `4 * fract(...) ∈ (0, 1)`!
        have hfl1 : ⌊3 * η * (4 / 3 : ℝ) ^ (k + 1)⌋ = 4 * qk := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hNk1_eq : (N (k + 1) : ℝ) = 4 * (qk : ℝ) := by
          rw [hN_eq (k + 1)]; exact_mod_cast hfl1
        have hdiff : (3 * N (k + 1) : ℤ) - 4 * N k = 0 := by
          have : (3 * (N (k + 1) : ℝ) - 4 * (N k : ℝ)) = 0 := by rw [hNk_eq, hNk1_eq]; ring
          exact_mod_cast this
        omega
      · -- `fract(η * (4/3)^k) ∈ (3/4, 1)`, so `N k = 3 * qk + 2`
        have hNk_eq : (N k : ℝ) = 3 * (qk : ℝ) + 2 := by
          rw [hN_eq k]
          have : ⌊3 * η * (4 / 3 : ℝ) ^ k⌋ = 3 * qk + 2 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor <;> linarith
          exact_mod_cast this
        -- `3 * η * (4/3)^{k+1} = 4 * qk + 4 * fract(...)` with `4 * fract(...) ∈ (3, 4)`!
        have hfl1 : ⌊3 * η * (4 / 3 : ℝ) ^ (k + 1)⌋ = 4 * qk + 3 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hNk1_eq : (N (k + 1) : ℝ) = 4 * (qk : ℝ) + 3 := by
          rw [hN_eq (k + 1)]; exact_mod_cast hfl1
        have hdiff : (3 * N (k + 1) : ℤ) - 4 * N k = 1 := by
          have : (3 * (N (k + 1) : ℝ) - 4 * (N k : ℝ)) = 1 := by rw [hNk_eq, hNk1_eq]; ring
          exact_mod_cast this
        omega
    refine ⟨N, s, fun k => (hstep_le k).2, fun k => ?_, hN_eq⟩
    have := (hstep_le k).1
    dsimp [s]
    omega

/-! ## Theorem 0B: Mahler's Original 1968 Base-(3/2) Formulation -/

/-- Mahler-`3/2` real tail `r_n = (1/3) * ∑_{j=0}^∞ δ_{n+j} * (2/3)^j` for `δ : ℕ → ℕ` (`δ n ≤ 1`). -/
noncomputable def mahler32Tail (δ : ℕ → ℕ) (n : ℕ) : ℝ :=
  (1 / 3 : ℝ) * ∑' j : ℕ, (δ (n + j) : ℝ) * (2 / 3 : ℝ) ^ j

lemma summable_mahler32Tail {δ : ℕ → ℕ} (hδ : ∀ n, δ n ≤ 1) (n : ℕ) :
    Summable (fun j : ℕ => (δ (n + j) : ℝ) * (2 / 3 : ℝ) ^ j) := by
  have hgeom : Summable (fun j : ℕ => (2 / 3 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun j => by positivity) ?_ hgeom
  intro j
  have hle : (δ (n + j) : ℝ) ≤ 1 := by exact_mod_cast hδ (n + j)
  exact mul_le_of_le_one_left (by positivity) hle

lemma mahler32Tail_step {δ : ℕ → ℕ} (hδ : ∀ n, δ n ≤ 1) (n : ℕ) :
    3 * mahler32Tail δ n - 2 * mahler32Tail δ (n + 1) = (δ n : ℝ) := by
  have hs_sum := summable_mahler32Tail hδ n
  have hsplit := hs_sum.tsum_eq_zero_add
  have hshift : (∑' j : ℕ, (δ (n + (j + 1)) : ℝ) * (2 / 3 : ℝ) ^ (j + 1)) =
      (2 / 3 : ℝ) * ∑' j : ℕ, (δ (n + 1 + j) : ℝ) * (2 / 3 : ℝ) ^ j := by
    rw [← tsum_mul_left]
    congr 1; ext j; rw [show n + (j + 1) = n + 1 + j by ring, pow_succ']; ring
  dsimp [mahler32Tail]
  rw [hsplit, hshift]
  simp only [pow_zero, mul_one, add_zero]
  ring

/-- **Theorem 0B (Mahler `3/2` Equivalence):**
`(→)` If `2 * g (n + 1) = 3 * g n + δ n` (`δ n ∈ {0, 1}`) and `mahler32Tail δ n < 1 / 2` for all `n`,
then `ξ = g 0 + mahler32Tail δ 0` satisfies `ξ * (3/2)^n = g n + mahler32Tail δ n` and
`Int.fract (ξ * (3/2)^n) < 1 / 2` for all `n ≥ 0`.
`(←)` Conversely, if `ξ ≥ 1` satisfies `Int.fract (ξ * (3/2)^n) < 1 / 2` for all `n ≥ 0`, then
`g n := Int.toNat ⌊ξ * (3/2)^n⌋` satisfies `2 * g (n + 1) = 3 * g n + δ n` with `δ n ∈ {0, 1}`. -/
theorem theorem0b_mahler_32_equivalence :
    (∀ (g δ : ℕ → ℕ), (∀ n, δ n ≤ 1) → (∀ n, mahler32Tail δ n < 1 / 2) →
      (∀ n, 2 * g (n + 1) = 3 * g n + δ n) →
      let ξ : ℝ := (g 0 : ℝ) + mahler32Tail δ 0
      ∀ n : ℕ, ξ * (3 / 2 : ℝ) ^ n = (g n : ℝ) + mahler32Tail δ n ∧
        Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2) ∧
    (∀ (ξ : ℝ), 1 ≤ ξ → (∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2) →
      ∃ g δ : ℕ → ℕ, (∀ n, δ n ≤ 1) ∧ (∀ n, 2 * g (n + 1) = 3 * g n + δ n) ∧
        (∀ n, (g n : ℝ) = ⌊ξ * (3 / 2 : ℝ) ^ n⌋)) := by
  constructor
  · intro g δ hδ hlt hstep ξ n
    have hxi : ξ * (3 / 2 : ℝ) ^ n = (g n : ℝ) + mahler32Tail δ n := by
      dsimp [ξ]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, ih]
        have hst : (2 : ℝ) * (g (n + 1) : ℝ) = 3 * (g n : ℝ) + (δ n : ℝ) := by
          exact_mod_cast hstep n
        have hts := mahler32Tail_step hδ n
        linarith
    refine ⟨hxi, ?_⟩
    rw [hxi, Int.fract_natCast_add]
    have hnn : 0 ≤ mahler32Tail δ n := by
      dsimp [mahler32Tail]
      exact mul_nonneg (by norm_num) (tsum_nonneg (fun j => by positivity))
    rw [Int.fract_eq_self.mpr ⟨hnn, by linarith [hlt n]⟩]
    exact hlt n
  · intro ξ hξ hfrac
    let g : ℕ → ℕ := fun n => Int.toNat ⌊ξ * (3 / 2 : ℝ) ^ n⌋
    have hg_eq : ∀ n, (g n : ℝ) = ⌊ξ * (3 / 2 : ℝ) ^ n⌋ := by
      intro n
      have hpos : 0 ≤ ξ * (3 / 2 : ℝ) ^ n := by positivity
      dsimp [g]
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hpos)
    let δ : ℕ → ℕ := fun n => 2 * g (n + 1) - 3 * g n
    have hstep_le : ∀ n, 3 * g n ≤ 2 * g (n + 1) ∧ 2 * g (n + 1) - 3 * g n ≤ 1 := by
      intro n
      let rn := Int.fract (ξ * (3 / 2 : ℝ) ^ n)
      let rn1 := Int.fract (ξ * (3 / 2 : ℝ) ^ (n + 1))
      have hrn_nn : 0 ≤ rn := Int.fract_nonneg _
      have hrn1_nn : 0 ≤ rn1 := Int.fract_nonneg _
      have hrn_lt : rn < 1 / 2 := hfrac n
      have hrn1_lt : rn1 < 1 / 2 := hfrac (n + 1)
      have hrec : 2 * ((g (n + 1) : ℝ) + rn1) = 3 * ((g n : ℝ) + rn) := by
        rw [hg_eq (n + 1), hg_eq n]
        dsimp [rn, rn1]
        rw [Int.floor_add_fract, Int.floor_add_fract, pow_succ]
        ring
      have hdiff_R : (2 * (g (n + 1) : ℝ) - 3 * (g n : ℝ)) = 3 * rn - 2 * rn1 := by linarith
      have hdiff_Z : (-1 : ℝ) < (2 * (g (n + 1) : ℤ) - 3 * (g n : ℤ) : ℤ) ∧
          ((2 * (g (n + 1) : ℤ) - 3 * (g n : ℤ) : ℤ) : ℝ) < 3 / 2 := by
        push_cast
        constructor <;> linarith
      have h01 : (2 * (g (n + 1) : ℤ) - 3 * (g n : ℤ)) = 0 ∨
          (2 * (g (n + 1) : ℤ) - 3 * (g n : ℤ)) = 1 := by
        have hgt : (-1 : ℤ) < 2 * (g (n + 1) : ℤ) - 3 * (g n : ℤ) := by exact_mod_cast hdiff_Z.1
        have hlt2 : 2 * (g (n + 1) : ℤ) - 3 * (g n : ℤ) < 2 := by
          have : ((2 * (g (n + 1) : ℤ) - 3 * (g n : ℤ) : ℤ) : ℝ) < 2 := by linarith [hdiff_Z.2]
          exact_mod_cast this
        omega
      omega
    refine ⟨g, δ, fun n => (hstep_le n).2, fun n => ?_, hg_eq⟩
    have := (hstep_le n).1
    dsimp [δ]
    omega

end GA1.RootEquivalence
