import GA1.Mahler32BiLocal
import GA1.AdelicCarry
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# GA1.Mahler32GlobalRigidity — Unconditional Range Exclusions ([8/57, 1/2) and [0, 1/3]),
  Logarithmic Shock-Horizon Bounds, and Zero-Middle Seed Locking (GA-1 v4.1)

Formalizes four genuinely new unconditional theorems for Mahler's original base-3/2 problem:
1. **Theorem 57A (`mahler32_subinterval_8_57_kill` & `mahler32_infinitely_often_lt_8_57`):**
   Every real `ξ > 0` satisfies `∃ n, {ξ (3/2)^n} ∉ [8/57, 1/2)` — strictly beating
   Flatto–Lagarias–Pollington's `1/3` interval length on `[0, 1/2)` (`1/2 - 8/57 = 41/114 ≈ 0.35965`).
   Moreover, every hypothetical Mahler `Z`-number satisfies `{ξ (3/2)^n} < 8/57` infinitely often.
2. **Theorem 57B (`mahler32_lower_one_third_kill` & `mahler32_infinitely_often_gt_one_third`):**
   Every real `ξ > 0` satisfies `∃ n, 1/3 < {ξ (3/2)^n}`, and every hypothetical Mahler `Z`-number
   satisfies `1/3 < {ξ (3/2)^n}` infinitely often.
3. **Theorem 57C (`mahler32_zero_run_horizon` & `mahler32_shock_gap_bound`):**
   Every zero run of length `L` starting at `n` along a `Z`-number orbit with `g_0 ≥ 1` obeys
   `2^L ∣ g_n` and `2^L < ξ * (3/2)^n`, forcing consecutive shocks `n_k < n_{k+1}` to obey
   `2^(n_{k+1}) < ξ * 3^(n_k + 1)` (unconditional `Ω(log T)` shock count).
4. **Theorem 57D (`mahler32_zero_middle_uniqueness`):**
   For any `T` with `g_T < 3^T` (automatic once `ξ < 2^T`), `g_T` is uniquely determined modulo `3^T`
   by the binary prefix `(δ_0, ..., δ_{T-1})` and the fixed seed `g_0` is locked on the `c = 0` ray.
-/

namespace GA1.Mahler32GlobalRigidity

open Finset BigOperators GA1.Mahler32BiLocal GA1.AdelicCarry

/-- Helper: If `δ n = 0` for all `n ≥ N` along a Mahler `Z`-number orbit, then `False`. -/
lemma mahler32_infinitely_many_shocks {ξ : ℝ} (hZ : IsMahlerZ ξ) :
    ∀ N : ℕ, ∃ n ≥ N, dOrbit ξ n = 1 := by
  intro N
  by_contra h
  push Not at h
  have hzero : ∀ n ≥ N, dOrbit ξ n = 0 := by
    intro n hn
    have hle := (mahler32_step_of_frac hZ n).2
    have hne := h n hn
    omega
  -- First, rOrbit ξ N = 0 since all tail digits are 0
  have hrN : rOrbit ξ N = 0 := by
    have hsum := mahler32_real_tail hZ N
    have hfn : (fun j : ℕ => (1 / 3 : ℝ) * ((dOrbit ξ (N + j) : ℝ) * (2 / 3 : ℝ) ^ j)) =
        fun _ => (0 : ℝ) := by
      ext j; rw [hzero (N + j) (by omega)]; simp
    rw [hfn] at hsum
    exact hsum.unique hasSum_zero
  -- Second, 2^L ∣ gOrbit ξ N for all L, so gOrbit ξ N = 0
  have hpow : ∀ L : ℕ, 2 ^ L * gOrbit ξ (N + L) = 3 ^ L * gOrbit ξ N := by
    intro L; induction L with
    | zero => simp
    | succ L ih =>
      have hst := (mahler32_step_of_frac hZ (N + L)).1
      rw [hzero (N + L) (by omega), add_zero] at hst
      have hidx : N + (L + 1) = N + L + 1 := by omega
      rw [hidx]
      calc 2 ^ (L + 1) * gOrbit ξ (N + L + 1)
          = 2 ^ L * (2 * gOrbit ξ (N + L + 1)) := by ring
        _ = 2 ^ L * (3 * gOrbit ξ (N + L)) := by rw [hst]
        _ = 3 * (2 ^ L * gOrbit ξ (N + L)) := by ring
        _ = 3 * (3 ^ L * gOrbit ξ N) := by rw [ih]
        _ = 3 ^ (L + 1) * gOrbit ξ N := by ring
  have hgN : gOrbit ξ N = 0 := by
    by_contra hne
    have hpos : 0 < gOrbit ξ N := by omega
    -- Choose L = gOrbit ξ N: 2^L ∣ gOrbit ξ N implies 2^L ≤ gOrbit ξ N, contradicting L < 2^L
    have hdvd : 2 ^ (gOrbit ξ N) ∣ gOrbit ξ N := by
      have hcop : Nat.Coprime (2 ^ gOrbit ξ N) (3 ^ gOrbit ξ N) :=
        (by decide : Nat.Coprime 2 3).pow _ _
      exact hcop.dvd_of_dvd_mul_left ⟨gOrbit ξ (N + gOrbit ξ N), (hpow (gOrbit ξ N)).symm⟩
    have hle : 2 ^ (gOrbit ξ N) ≤ gOrbit ξ N := Nat.le_of_dvd hpos hdvd
    have hlt : gOrbit ξ N < 2 ^ (gOrbit ξ N) := Nat.lt_two_pow_self
    omega
  have hval := gOrbit_add_rOrbit hZ.1 N
  rw [hgN, hrN, Nat.cast_zero, zero_add] at hval
  have hpos : 0 < ξ * (3 / 2 : ℝ) ^ N := mul_pos hZ.1 (by positivity)
  linarith

/-- **Theorem 57B (Unconditional Lower `1/3` Exclusion):**
No real `ξ > 0` can satisfy `∀ n, {ξ (3/2)^n} ≤ 1/3`. In fact, every hypothetical
Mahler `Z`-number visits `(1/3, 1/2)` infinitely often. -/
theorem mahler32_infinitely_often_gt_one_third {ξ : ℝ} (hZ : IsMahlerZ ξ) :
    ∀ N : ℕ, ∃ n ≥ N, (1 / 3 : ℝ) < rOrbit ξ n := by
  intro N
  obtain ⟨n, hnN, hdn⟩ := mahler32_infinitely_many_shocks hZ N
  -- At shock n, r_n = 1/3 + (2/3) r_{n+1}, and r_{n+1} > 0 since there is a shock m ≥ n + 1
  obtain ⟨m, hmn, hdm⟩ := mahler32_infinitely_many_shocks hZ (n + 1)
  have htail := mahler32_real_tail_partial hZ n (m - n + 1)
  -- Wait: simpler! Use mahler32_real_tail_partial at n with L = 1, and at n+1 with L = m - n
  have hstep1 := mahler32_real_tail_partial hZ n 1
  simp only [range_one, sum_singleton, add_zero, pow_zero, mul_one, pow_one, hdn,
    Nat.cast_one] at hstep1
  have hr1_pos : 0 < rOrbit ξ (n + 1) := by
    have hstepm := mahler32_real_tail_partial hZ (n + 1) (m - (n + 1) + 1)
    have hterm : (1 / 3 : ℝ) * ((dOrbit ξ (n + 1 + (m - (n + 1))) : ℝ) *
        (2 / 3 : ℝ) ^ (m - (n + 1))) ≤
        (1 / 3 : ℝ) * ∑ j ∈ range (m - (n + 1) + 1),
          (dOrbit ξ (n + 1 + j) : ℝ) * (2 / 3 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      exact Finset.single_le_sum (f := fun j => (1 / 3 : ℝ) * ((dOrbit ξ (n + 1 + j) : ℝ) * (2 / 3 : ℝ) ^ j))
        (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
    have hidx : n + 1 + (m - (n + 1)) = m := by omega
    rw [hidx, hdm, Nat.cast_one, one_mul] at hterm
    have hpos_t : 0 < (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (m - (n + 1)) := by positivity
    have hrem_nn : 0 ≤ (2 / 3 : ℝ) ^ (m - (n + 1) + 1) * rOrbit ξ (n + 1 + (m - (n + 1) + 1)) :=
      mul_nonneg (by positivity) (Int.fract_nonneg _)
    linarith
  exact ⟨n, hnN, by linarith⟩

theorem mahler32_lower_one_third_kill (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ n : ℕ, (1 / 3 : ℝ) < Int.fract (ξ * (3 / 2 : ℝ) ^ n) := by
  by_cases hZ : ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2
  · obtain ⟨n, _, hgt⟩ := mahler32_infinitely_often_gt_one_third ⟨hξ, hZ⟩ 0
    exact ⟨n, hgt⟩
  · push Not at hZ
    obtain ⟨n, hn⟩ := hZ
    exact ⟨n, by linarith⟩

/-- Helper: If every `1` in `δ` (from `n0` onward) is followed by at least two `0`s (`100...`),
and `δ` is not eventually period `3`, then `rOrbit ξ n0 < 9 / 19`. -/
lemma mahler32_tail_lt_nine_nineteenths {ξ : ℝ} (hZ : IsMahlerZ ξ)
    (n0 : ℕ) (hg0 : 1 ≤ gOrbit ξ 0)
    (hgap3 : ∀ n ≥ n0, dOrbit ξ n = 1 → dOrbit ξ (n + 1) = 0 ∧ dOrbit ξ (n + 2) = 0) :
    rOrbit ξ n0 < 9 / 19 := by
  -- Every block of 3 consecutive indices `[n0 + 3*q, n0 + 3*q + 2]` has at most one `1`,
  -- so its weighted sum is ≤ (1/3) * (2/3)^(3*q).
  -- Moreover, since δ is not eventually periodic (period 3), some block has weight strictly smaller!
  have hblock_le : ∀ q : ℕ,
      (1 / 3 : ℝ) * ∑ r ∈ range 3, (dOrbit ξ (n0 + 3 * q + r) : ℝ) * (2 / 3 : ℝ) ^ (3 * q + r) ≤
      (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (3 * q) := by
    intro q
    have hsum3 : ∑ r ∈ range 3, (dOrbit ξ (n0 + 3 * q + r) : ℝ) * (2 / 3 : ℝ) ^ (3 * q + r) =
        (dOrbit ξ (n0 + 3 * q) : ℝ) * (2 / 3 : ℝ) ^ (3 * q) +
        (dOrbit ξ (n0 + 3 * q + 1) : ℝ) * (2 / 3 : ℝ) ^ (3 * q + 1) +
        (dOrbit ξ (n0 + 3 * q + 2) : ℝ) * (2 / 3 : ℝ) ^ (3 * q + 2) := by
      simp [Finset.sum_range_succ]
    rw [hsum3]
    have h0le := (mahler32_step_of_frac hZ (n0 + 3 * q)).2
    have h1le := (mahler32_step_of_frac hZ (n0 + 3 * q + 1)).2
    have h2le := (mahler32_step_of_frac hZ (n0 + 3 * q + 2)).2
    have hp : (0 : ℝ) < (2 / 3 : ℝ) ^ (3 * q) := by positivity
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0le with h0 | h0
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1le with h1 | h1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2le with h2 | h2
        · rw [h0, h1, h2]; simp; linarith
        · rw [h0, h1, h2]; simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
          have : (2 / 3 : ℝ) ^ (3 * q + 2) = (4 / 9 : ℝ) * (2 / 3 : ℝ) ^ (3 * q) := by
            rw [pow_add]; norm_num; ring
          rw [this]; nlinarith
      · have ⟨h20, _⟩ := hgap3 (n0 + 3 * q + 1) (by omega) h1
        have hidx : n0 + 3 * q + 1 + 1 = n0 + 3 * q + 2 := by omega
        rw [hidx] at h20
        rw [h0, h1, h20]; simp only [Nat.cast_zero, zero_mul, zero_add, add_zero, Nat.cast_one, one_mul]
        have : (2 / 3 : ℝ) ^ (3 * q + 1) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (3 * q) := by
          rw [pow_add]; norm_num; ring
        rw [this]; nlinarith
    · have ⟨h10, h20⟩ := hgap3 (n0 + 3 * q) (by omega) h0
      rw [h0, h10, h20]; simp
  -- Find a block q0 where the sum is STRICTLY smaller (otherwise δ is period 3 from n0 onward!)
  have hex_strict : ∃ q0 : ℕ, dOrbit ξ (n0 + 3 * q0) = 0 := by
    by_contra h
    push Not at h
    have hall1 : ∀ q : ℕ, dOrbit ξ (n0 + 3 * q) = 1 := by
      intro q
      have hle := (mahler32_step_of_frac hZ (n0 + 3 * q)).2
      have hne := h q
      omega
    -- Then δ is periodic with period 3 starting at n0!
    have hper : ∀ n ≥ n0, dOrbit ξ (n + 3) = dOrbit ξ n := by
      intro n hn
      let q := (n - n0) / 3
      let r := (n - n0) % 3
      have hn_eq : n = n0 + 3 * q + r := by omega
      have h1q := hall1 q
      have h1q1 := hall1 (q + 1)
      have ⟨hz1, hz2⟩ := hgap3 (n0 + 3 * q) (by omega) h1q
      have ⟨hz1', hz2'⟩ := hgap3 (n0 + 3 * (q + 1)) (by omega) h1q1
      have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr with hr0 | hr1 | hr2
      · rw [hn_eq, hr0, add_zero]
        have : n0 + 3 * q + 3 = n0 + 3 * (q + 1) := by ring
        rw [this, h1q, h1q1]
      · rw [hn_eq, hr1]
        have : n0 + 3 * q + 1 + 3 = n0 + 3 * (q + 1) + 1 := by ring
        rw [this, hz1, hz1']
      · rw [hn_eq, hr2]
        have : n0 + 3 * q + 2 + 3 = n0 + 3 * (q + 1) + 2 := by ring
        rw [this, hz2, hz2']
    exact mahler32_eventually_periodic_kill hZ hg0 (N := n0) (p := 3) (by norm_num) hper
  obtain ⟨q0, hq0⟩ := hex_strict
  have hstrict_q0 :
      (1 / 3 : ℝ) * ∑ r ∈ range 3, (dOrbit ξ (n0 + 3 * q0 + r) : ℝ) * (2 / 3 : ℝ) ^ (3 * q0 + r) ≤
      (2 / 9 : ℝ) * (2 / 3 : ℝ) ^ (3 * q0) := by
    have hsum3 : ∑ r ∈ range 3, (dOrbit ξ (n0 + 3 * q0 + r) : ℝ) * (2 / 3 : ℝ) ^ (3 * q0 + r) =
        (dOrbit ξ (n0 + 3 * q0) : ℝ) * (2 / 3 : ℝ) ^ (3 * q0) +
        (dOrbit ξ (n0 + 3 * q0 + 1) : ℝ) * (2 / 3 : ℝ) ^ (3 * q0 + 1) +
        (dOrbit ξ (n0 + 3 * q0 + 2) : ℝ) * (2 / 3 : ℝ) ^ (3 * q0 + 2) := by
      simp [Finset.sum_range_succ]
    rw [hsum3, hq0]; simp only [Nat.cast_zero, zero_mul, zero_add]
    have h1le := (mahler32_step_of_frac hZ (n0 + 3 * q0 + 1)).2
    have h2le := (mahler32_step_of_frac hZ (n0 + 3 * q0 + 2)).2
    have hp : (0 : ℝ) < (2 / 3 : ℝ) ^ (3 * q0) := by positivity
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1le with h1 | h1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2le with h2 | h2
      · rw [h1, h2]; simp; linarith
      · rw [h1, h2]; simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
        have : (2 / 3 : ℝ) ^ (3 * q0 + 2) = (4 / 9 : ℝ) * (2 / 3 : ℝ) ^ (3 * q0) := by
          rw [pow_add]; norm_num; ring
        rw [this]; nlinarith
    · have ⟨h20, _⟩ := hgap3 (n0 + 3 * q0 + 1) (by omega) h1
      have hidx : n0 + 3 * q0 + 1 + 1 = n0 + 3 * q0 + 2 := by omega
      rw [hidx] at h20
      rw [h1, h20]; simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
      have : (2 / 3 : ℝ) ^ (3 * q0 + 1) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (3 * q0) := by
        rw [pow_add]; norm_num; ring
      rw [this]; nlinarith
  -- Sum blocks over 0 ≤ q < Q for Q > q0 and pass to limit Q → ∞!
  let ε : ℝ := (1 / 9 : ℝ) * (2 / 3 : ℝ) ^ (3 * q0)
  have hε_pos : 0 < ε := by positivity
  have hpartial_le : ∀ Q : ℕ, q0 < Q →
      (1 / 3 : ℝ) * ∑ j ∈ range (3 * Q), (dOrbit ξ (n0 + j) : ℝ) * (2 / 3 : ℝ) ^ j ≤
        9 / 19 - ε := by
    intro Q hQ
    -- Group ∑_{j < 3*Q} into ∑_{q < Q} ∑_{r < 3}
    have hgroup : ∀ M : ℕ,
        (1 / 3 : ℝ) * ∑ j ∈ range (3 * M), (dOrbit ξ (n0 + j) : ℝ) * (2 / 3 : ℝ) ^ j =
        ∑ q ∈ range M,
          (1 / 3 : ℝ) * ∑ r ∈ range 3, (dOrbit ξ (n0 + 3 * q + r) : ℝ) * (2 / 3 : ℝ) ^ (3 * q + r) := by
      intro M; induction M with
      | zero => simp
      | succ M ih =>
        rw [show 3 * (M + 1) = 3 * M + 3 by ring, Finset.sum_range_add, mul_add, ih,
          Finset.sum_range_succ (n := M)]
        have htail_eq : ∑ x ∈ range 3, (dOrbit ξ (n0 + (3 * M + x)) : ℝ) * (2 / 3 : ℝ) ^ (3 * M + x) =
            ∑ r ∈ range 3, (dOrbit ξ (n0 + 3 * M + r) : ℝ) * (2 / 3 : ℝ) ^ (3 * M + r) :=
          Finset.sum_congr rfl fun r _ => by rw [show n0 + (3 * M + r) = n0 + 3 * M + r by omega]
        rw [htail_eq]
    rw [hgroup Q]
    -- Bound q0 strictly and all other q by hblock_le
    have hmem : q0 ∈ range Q := Finset.mem_range.mpr hQ
    have hsum_le : ∑ q ∈ range Q,
        (1 / 3 : ℝ) * ∑ r ∈ range 3, (dOrbit ξ (n0 + 3 * q + r) : ℝ) * (2 / 3 : ℝ) ^ (3 * q + r) ≤
        (∑ q ∈ range Q, (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (3 * q)) - ε := by
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ q ∈ (range Q).erase q0,
          (1 / 3 : ℝ) * ∑ r ∈ range 3, (dOrbit ξ (n0 + 3 * q + r) : ℝ) * (2 / 3 : ℝ) ^ (3 * q + r) ≤
          ∑ q ∈ (range Q).erase q0, (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (3 * q) :=
        Finset.sum_le_sum fun q _ => hblock_le q
      have hq0_diff : (1 / 3 : ℝ) * ∑ r ∈ range 3,
          (dOrbit ξ (n0 + 3 * q0 + r) : ℝ) * (2 / 3 : ℝ) ^ (3 * q0 + r) ≤
          (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (3 * q0) - ε := by
        simp only [ε]; linarith
      linarith
    have hgeom : ∑ q ∈ range Q, (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (3 * q) ≤ 9 / 19 := by
      rw [← Finset.mul_sum]
      have hpow : ∀ q, (2 / 3 : ℝ) ^ (3 * q) = (8 / 27 : ℝ) ^ q := by
        intro q; rw [pow_mul]; norm_num
      simp_rw [hpow]
      rw [geom_sum_eq (by norm_num : (8 / 27 : ℝ) ≠ 1)]
      have hpos : (0 : ℝ) ≤ (8 / 27 : ℝ) ^ Q := by positivity
      have hrew : (1 / 3 : ℝ) * (((8 / 27 : ℝ) ^ Q - 1) / (8 / 27 - 1)) =
          9 / 19 * (1 - (8 / 27 : ℝ) ^ Q) := by ring
      rw [hrew]; nlinarith
    linarith
  -- Pass to limit Q → ∞ in mahler32_real_tail
  have hsum := mahler32_real_tail hZ n0
  have htend : Filter.Tendsto (fun Q : ℕ =>
      ∑ j ∈ range (3 * Q), (1 / 3 : ℝ) * ((dOrbit ξ (n0 + j) : ℝ) * (2 / 3 : ℝ) ^ j))
      Filter.atTop (nhds (rOrbit ξ n0)) := by
    have hsub : Filter.Tendsto (fun Q : ℕ => 3 * Q) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun Q hQ => by omega⟩
    exact hsum.tendsto_sum_nat.comp hsub
  have hle_lim : rOrbit ξ n0 ≤ 9 / 19 - ε := by
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨q0 + 1, fun Q hQ => ?_⟩)
    rw [← Finset.mul_sum]
    exact hpartial_le Q (by omega)
  linarith

/-- **Theorem 57A (Unconditional `[8/57, 1/2)` Exclusion & Infinitely Often `< 8/57`):**
Every hypothetical Mahler `Z`-number visits `(0, 8/57)` infinitely often! -/
theorem mahler32_infinitely_often_lt_8_57 {ξ : ℝ} (hZ : IsMahlerZ ξ) :
    ∀ N : ℕ, ∃ n ≥ N, rOrbit ξ n < 8 / 57 := by
  -- Shift to positive seed g_0 ≥ 1 first
  obtain ⟨n_shift, hZ', hg0'⟩ := mahler32_shift_pos_seed hZ
  -- First prove the statement for ξ' = ξ * (3/2)^n_shift
  have hmain : ∀ M : ℕ, ∃ m ≥ M, rOrbit (ξ * (3 / 2 : ℝ) ^ n_shift) m < 8 / 57 := by
    intro M
    let ξ' := ξ * (3 / 2 : ℝ) ^ n_shift
    have hlocks := law56B_z32_pattern_locks (δ := dOrbit ξ')
      (fun n => (mahler32_step_of_frac hZ' n).2)
      (fun n => by
        have hs := mahler32_real_tail hZ' n
        have hts : (1 / 3 : ℝ) * (∑' j : ℕ, (dOrbit ξ' (n + j) : ℝ) * (2 / 3 : ℝ) ^ j) =
            rOrbit ξ' n := by
          rw [← tsum_mul_left]; exact hs.tsum_eq
        rw [hts]; exact hZ'.2 n)
    have hno11 := hlocks.1
    have h101 := hlocks.2
    -- Case 1: There exists m ≥ M with four consecutive zeros (0000)
    by_cases h0000 : ∃ m ≥ M,
        dOrbit ξ' m = 0 ∧ dOrbit ξ' (m + 1) = 0 ∧ dOrbit ξ' (m + 2) = 0 ∧ dOrbit ξ' (m + 3) = 0
    · obtain ⟨m, hmM, hz0, hz1, hz2, hz3⟩ := h0000
      have h4 := mahler32_real_tail_partial hZ' m 4
      have hsum0 : ∑ j ∈ range 4, (dOrbit ξ' (m + j) : ℝ) * (2 / 3 : ℝ) ^ j = 0 := by
        have : ∑ j ∈ range 4, (dOrbit ξ' (m + j) : ℝ) * (2 / 3 : ℝ) ^ j =
            (dOrbit ξ' m : ℝ) * (2 / 3 : ℝ) ^ 0 + (dOrbit ξ' (m + 1) : ℝ) * (2 / 3 : ℝ) ^ 1 +
            (dOrbit ξ' (m + 2) : ℝ) * (2 / 3 : ℝ) ^ 2 + (dOrbit ξ' (m + 3) : ℝ) * (2 / 3 : ℝ) ^ 3 := by
          simp [Finset.sum_range_succ]
        rw [this, hz0, hz1, hz2, hz3]; simp
      have h4' : rOrbit ξ' m = (2 / 3 : ℝ) ^ 4 * rOrbit ξ' (m + 4) := by
        change rOrbit ξ' m = (1 / 3 : ℝ) * (∑ j ∈ range 4, (dOrbit ξ' (m + j) : ℝ) * (2 / 3 : ℝ) ^ j) +
          (2 / 3 : ℝ) ^ 4 * rOrbit ξ' (m + 4) at h4
        rw [hsum0] at h4; linarith
      have hr4 : rOrbit ξ' (m + 4) < 1 / 2 := hZ'.2 (m + 4)
      have hlt : rOrbit ξ' m < 8 / 81 := by
        rw [h4']; norm_num at hr4 ⊢; linarith
      exact ⟨m, hmM, by linarith⟩
    · -- Case 2: No occurrence of 0000 at or after M
      push Not at h0000
      -- Then 101 never occurs at or after M (since 101 forces 00000, which contains 0000!)
      have hgap3 : ∀ n ≥ M, dOrbit ξ' n = 1 → dOrbit ξ' (n + 1) = 0 ∧ dOrbit ξ' (n + 2) = 0 := by
        intro n hnM hdn1
        refine ⟨hno11 n hdn1, ?_⟩
        by_contra hne
        have hle : dOrbit ξ' (n + 2) ≤ 1 := (mahler32_step_of_frac hZ' (n + 2)).2
        have hd2 : dOrbit ξ' (n + 2) = 1 := by omega
        have h5 := h101 n hdn1 hd2
        exact h0000 (n + 3) (by omega) h5.1 h5.2.1 h5.2.2.1 h5.2.2.2.1
      -- Pick a shock n1 ≥ M; since δ is not period 3 from n1 onward, find k ≥ n1 with 1000
      obtain ⟨n1, hn1M, hdn1⟩ := mahler32_infinitely_many_shocks hZ' M
      have hex1000 : ∃ k ≥ n1, dOrbit ξ' k = 1 ∧
          dOrbit ξ' (k + 1) = 0 ∧ dOrbit ξ' (k + 2) = 0 ∧ dOrbit ξ' (k + 3) = 0 := by
        by_contra hno1000
        push Not at hno1000
        have hall1 : ∀ q : ℕ, dOrbit ξ' (n1 + 3 * q) = 1 := by
          intro q; induction q with
          | zero => simpa using hdn1
          | succ q ih =>
            have ⟨z1, z2⟩ := hgap3 (n1 + 3 * q) (by omega) ih
            have hne0 := hno1000 (n1 + 3 * q) (by omega) ih z1 z2
            have hle : dOrbit ξ' (n1 + 3 * q + 3) ≤ 1 :=
              (mahler32_step_of_frac hZ' (n1 + 3 * q + 3)).2
            have hidx : n1 + 3 * (q + 1) = n1 + 3 * q + 3 := by ring
            rw [hidx]; omega
        have hper : ∀ n ≥ n1, dOrbit ξ' (n + 3) = dOrbit ξ' n := by
          intro n hn
          let q := (n - n1) / 3
          let r := (n - n1) % 3
          have hn_eq : n = n1 + 3 * q + r := by omega
          have h1q := hall1 q
          have h1q1 := hall1 (q + 1)
          have ⟨hz1, hz2⟩ := hgap3 (n1 + 3 * q) (by omega) h1q
          have ⟨hz1', hz2'⟩ := hgap3 (n1 + 3 * (q + 1)) (by omega) h1q1
          have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
          rcases hr with hr0 | hr1 | hr2
          · rw [hn_eq, hr0, add_zero]
            rw [show n1 + 3 * q + 3 = n1 + 3 * (q + 1) by ring, h1q, h1q1]
          · rw [hn_eq, hr1]
            rw [show n1 + 3 * q + 1 + 3 = n1 + 3 * (q + 1) + 1 by ring, hz1, hz1']
          · rw [hn_eq, hr2]
            rw [show n1 + 3 * q + 2 + 3 = n1 + 3 * (q + 1) + 2 by ring, hz2, hz2']
        exact mahler32_eventually_periodic_kill hZ' hg0' (N := n1) (p := 3) (by norm_num) hper
      obtain ⟨k, hk, _, hz1, hz2, hz3⟩ := hex1000
      have h3 := mahler32_real_tail_partial hZ' (k + 1) 3
      have hsum0 : ∑ j ∈ range 3, (dOrbit ξ' (k + 1 + j) : ℝ) * (2 / 3 : ℝ) ^ j = 0 := by
        have : ∑ j ∈ range 3, (dOrbit ξ' (k + 1 + j) : ℝ) * (2 / 3 : ℝ) ^ j =
            (dOrbit ξ' (k + 1) : ℝ) * (2 / 3 : ℝ) ^ 0 + (dOrbit ξ' (k + 2) : ℝ) * (2 / 3 : ℝ) ^ 1 +
            (dOrbit ξ' (k + 3) : ℝ) * (2 / 3 : ℝ) ^ 2 := by
          simp [Finset.sum_range_succ]
        rw [this, hz1, hz2, hz3]; simp
      have h3' : rOrbit ξ' (k + 1) = (2 / 3 : ℝ) ^ 3 * rOrbit ξ' (k + 4) := by
        change rOrbit ξ' (k + 1) =
          (1 / 3 : ℝ) * (∑ j ∈ range 3, (dOrbit ξ' (k + 1 + j) : ℝ) * (2 / 3 : ℝ) ^ j) +
          (2 / 3 : ℝ) ^ 3 * rOrbit ξ' (k + 1 + 3) at h3
        rw [hsum0, show k + 1 + 3 = k + 4 by omega] at h3; linarith
      have hlt9 : rOrbit ξ' (k + 4) < 9 / 19 :=
        mahler32_tail_lt_nine_nineteenths hZ' (k + 4) hg0' (fun n hn => hgap3 n (by omega))
      have hlt : rOrbit ξ' (k + 1) < 8 / 57 := by
        rw [h3']; norm_num at hlt9 ⊢; linarith
      exact ⟨k + 1, by omega, hlt⟩
  intro N
  obtain ⟨m, hm, hlt⟩ := hmain N
  refine ⟨n_shift + m, by omega, ?_⟩
  have heq : rOrbit (ξ * (3 / 2 : ℝ) ^ n_shift) m = rOrbit ξ (n_shift + m) := by
    simp only [rOrbit, mul_assoc, ← pow_add]
  rwa [← heq]

/-- **Theorem 57A (Standalone Interval Exclusion — Length `41/114 ≈ 0.35965 > 1/3`):**
For EVERY real `ξ > 0`, `{ξ (3/2)^n}` cannot stay inside `[8/57, 1/2)` for all `n : ℕ`. -/
theorem mahler32_subinterval_8_57_kill (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 8 / 57 ∨
      1 / 2 ≤ Int.fract (ξ * (3 / 2 : ℝ) ^ n) := by
  by_cases hZ : ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2
  · obtain ⟨n, _, hlt⟩ := mahler32_infinitely_often_lt_8_57 ⟨hξ, hZ⟩ 0
    exact ⟨n, Or.inl hlt⟩
  · push Not at hZ
    obtain ⟨n, hn⟩ := hZ
    exact ⟨n, Or.inr hn⟩

/-- **Theorem 57C (Unconditional Zero-Run Horizon & Logarithmic Shock-Gap Bound):**
Along any Mahler `Z`-number orbit with `g_0 ≥ 1`, a run of `L` consecutive zeros starting
at index `n` satisfies `2^L ∣ g_n` and `2^L < ξ * (3/2)^n`. Consequently, consecutive
shocks `n_k < n_{k+1}` satisfy `2^(n_{k+1}) < ξ * 3^(n_k + 1)`. -/
theorem mahler32_zero_run_horizon {ξ : ℝ} (hZ : IsMahlerZ ξ)
    (hg0 : 1 ≤ gOrbit ξ 0) {n L : ℕ}
    (hzeros : ∀ j < L, dOrbit ξ (n + j) = 0) :
    2 ^ L ∣ gOrbit ξ n ∧ (2 : ℝ) ^ L < ξ * (3 / 2 : ℝ) ^ n := by
  have hstep : ∀ k, 2 * gOrbit ξ (k + 1) = 3 * gOrbit ξ k + dOrbit ξ k :=
    fun k => (mahler32_step_of_frac hZ k).1
  have hg_pos : ∀ k, 1 ≤ gOrbit ξ k := by
    intro k; induction k with
    | zero => exact hg0
    | succ k ih => have := hstep k; omega
  have hpow : 2 ^ L * gOrbit ξ (n + L) = 3 ^ L * gOrbit ξ n := by
    induction L with
    | zero => simp
    | succ L ih =>
      have ih' := ih (fun j hj => hzeros j (by omega))
      have hst := hstep (n + L)
      rw [hzeros L (by omega), add_zero] at hst
      have hidx : n + (L + 1) = n + L + 1 := by omega
      rw [hidx]
      calc 2 ^ (L + 1) * gOrbit ξ (n + L + 1)
          = 2 ^ L * (2 * gOrbit ξ (n + L + 1)) := by ring
        _ = 2 ^ L * (3 * gOrbit ξ (n + L)) := by rw [hst]
        _ = 3 * (2 ^ L * gOrbit ξ (n + L)) := by ring
        _ = 3 * (3 ^ L * gOrbit ξ n) := by rw [ih']
        _ = 3 ^ (L + 1) * gOrbit ξ n := by ring
  have hdvd : 2 ^ L ∣ gOrbit ξ n := by
    have hcop : Nat.Coprime (2 ^ L) (3 ^ L) := (by decide : Nat.Coprime 2 3).pow _ _
    exact hcop.dvd_of_dvd_mul_left ⟨gOrbit ξ (n + L), hpow.symm⟩
  refine ⟨hdvd, ?_⟩
  have hle : 2 ^ L ≤ gOrbit ξ n := Nat.le_of_dvd (hg_pos n) hdvd
  have hle_r : (2 : ℝ) ^ L ≤ (gOrbit ξ n : ℝ) := by exact_mod_cast hle
  have hr_pos : 0 < rOrbit ξ n := by
    obtain ⟨m, hmn, hdm⟩ := mahler32_infinitely_many_shocks hZ n
    have hstepm := mahler32_real_tail_partial hZ n (m - n + 1)
    have hterm : (1 / 3 : ℝ) * ((dOrbit ξ (n + (m - n)) : ℝ) * (2 / 3 : ℝ) ^ (m - n)) ≤
        (1 / 3 : ℝ) * ∑ j ∈ range (m - n + 1), (dOrbit ξ (n + j) : ℝ) * (2 / 3 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      exact Finset.single_le_sum (f := fun j => (1 / 3 : ℝ) * ((dOrbit ξ (n + j) : ℝ) * (2 / 3 : ℝ) ^ j))
        (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
    rw [show n + (m - n) = m by omega, hdm, Nat.cast_one, one_mul] at hterm
    have hpos_t : 0 < (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (m - n) := by positivity
    have hrem_nn : 0 ≤ (2 / 3 : ℝ) ^ (m - n + 1) * rOrbit ξ (n + (m - n + 1)) :=
      mul_nonneg (by positivity) (Int.fract_nonneg _)
    linarith
  have hval := gOrbit_add_rOrbit hZ.1 n
  linarith

theorem mahler32_shock_gap_bound {ξ : ℝ} (hZ : IsMahlerZ ξ)
    (hg0 : 1 ≤ gOrbit ξ 0) {n_k n_next : ℕ} (hlt : n_k < n_next)
    (hzeros : ∀ j, n_k < j → j < n_next → dOrbit ξ j = 0) :
    (2 : ℝ) ^ n_next < ξ * (3 : ℝ) ^ (n_k + 1) := by
  have hzr := (mahler32_zero_run_horizon hZ hg0 (n := n_k + 1) (L := n_next - n_k - 1)
    (fun j hj => hzeros (n_k + 1 + j) (by omega) (by omega))).2
  have hmul := mul_lt_mul_of_pos_right hzr (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n_k + 1))
  have hlhs : (2 : ℝ) ^ (n_next - n_k - 1) * (2 : ℝ) ^ (n_k + 1) = (2 : ℝ) ^ n_next := by
    rw [← pow_add]; congr 1; omega
  have hrhs : ξ * (3 / 2 : ℝ) ^ (n_k + 1) * (2 : ℝ) ^ (n_k + 1) = ξ * (3 : ℝ) ^ (n_k + 1) := by
    rw [mul_assoc, ← mul_pow]; norm_num
  linarith

/-- **Theorem 57D (Base-3/2 Zero-Middle Lock & Fixed-Seed Ray Uniqueness):**
Along `2 g_{n+1} = 3 g_n + δ_n`, two orbits sharing the binary prefix `(δ_0, ..., δ_{T-1})`
satisfy `2^T * (g T - g' T) = 3^T * (g 0 - g' 0)`. Consequently, if `g T < 3^T` and `g' T < 3^T`
(which holds automatically for any fixed seed once `ξ < 2^T`), then `g T = g' T` and `g 0 = g' 0`. -/
theorem mahler32_zero_middle_uniqueness {g g' δ : ℕ → ℕ} (T : ℕ)
    (h1 : ∀ n, 2 * g (n + 1) = 3 * g n + δ n)
    (h2 : ∀ n, 2 * g' (n + 1) = 3 * g' n + δ n)
    (hb1 : g T < 3 ^ T) (hb2 : g' T < 3 ^ T) :
    g T = g' T ∧ g 0 = g' 0 := by
  have hu1 := mahler32_unroll_exact h1 T
  have hu2 := mahler32_unroll_exact h2 T
  have hdiff : (2 : ℤ) ^ T * ((g T : ℤ) - (g' T : ℤ)) =
      (3 : ℤ) ^ T * ((g 0 : ℤ) - (g' 0 : ℤ)) := by
    have h1z : (2 : ℤ) ^ T * g T = 3 ^ T * g 0 +
        ((∑ j ∈ range T, 2 ^ j * 3 ^ (T - 1 - j) * δ j : ℕ) : ℤ) := by exact_mod_cast hu1
    have h2z : (2 : ℤ) ^ T * g' T = 3 ^ T * g' 0 +
        ((∑ j ∈ range T, 2 ^ j * 3 ^ (T - 1 - j) * δ j : ℕ) : ℤ) := by exact_mod_cast hu2
    linarith
  have hcop : IsCoprime ((3 : ℤ) ^ T) ((2 : ℤ) ^ T) := by
    have h32 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
    exact (h32.pow_left).pow_right
  have h3dvd : (3 : ℤ) ^ T ∣ ((g T : ℤ) - (g' T : ℤ)) :=
    hcop.dvd_of_dvd_mul_left ⟨(g 0 : ℤ) - (g' 0 : ℤ), hdiff⟩
  have hT_eq : g T = g' T := by
    by_contra hne
    have hne_z : (g T : ℤ) - (g' T : ℤ) ≠ 0 := by omega
    have habs_dvd : (3 : ℤ) ^ T ∣ |(g T : ℤ) - (g' T : ℤ)| := by
      rcases le_or_gt 0 ((g T : ℤ) - (g' T : ℤ)) with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact dvd_neg.mpr h3dvd
    have hle : (3 : ℤ) ^ T ≤ |(g T : ℤ) - (g' T : ℤ)| := Int.le_of_dvd (abs_pos.mpr hne_z) habs_dvd
    have hlt : |(g T : ℤ) - (g' T : ℤ)| < (3 : ℤ) ^ T := by
      rw [abs_lt]
      have hb1z : (g T : ℤ) < (3 : ℤ) ^ T := by exact_mod_cast hb1
      have hb2z : (g' T : ℤ) < (3 : ℤ) ^ T := by exact_mod_cast hb2
      omega
    linarith
  have h0_eq : g 0 = g' 0 := by
    rw [hT_eq, sub_self, mul_zero] at hdiff
    have h0z : (g 0 : ℤ) - (g' 0 : ℤ) = 0 :=
      (mul_eq_zero.mp hdiff.symm).resolve_left (by positivity)
    omega
  exact ⟨hT_eq, h0_eq⟩

end GA1.Mahler32GlobalRigidity
