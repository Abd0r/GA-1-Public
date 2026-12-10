import GA1.Mahler32BiLocal
import GA1.Mahler32AnnihilatorAndSubspace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort

namespace GA1.Mahler32QuadraticDefects

open Finset

/-- The triangular exponent in the Tschakaloff series. -/
def triangle : ℕ → ℕ
  | 0 => 0
  | n + 1 => triangle n + n

@[simp] theorem triangle_zero : triangle 0 = 0 := rfl

@[simp] theorem triangle_succ (n : ℕ) : triangle (n + 1) = triangle n + n := rfl

theorem triangle_add (i j : ℕ) :
    triangle (i + j) = triangle i + triangle j + i * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, triangle_succ, triangle_succ, ih, Nat.mul_succ]
    omega

theorem triangle_twice (n : ℕ) : 2 * triangle n = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    induction n with
    | zero => decide
    | succ n ih =>
      rw [triangle_succ, Nat.mul_add, ih]
      simp only [Nat.add_sub_cancel]
      ring

section Field

variable {K : Type*} [Field K]

/-- Sum indexed by subsets of the roots of the auxiliary Padé polynomial. -/
def padeConvolution (q : K) (m k : ℕ) : K :=
  ∑ s ∈ (Ico m (2 * m)).powerset,
    (-1 : K) ^ s.card *
      q ^ ((∑ i ∈ s, (i : ℤ)) - (triangle (s.card + 1) : ℤ)) *
      q ^ triangle (k - s.card)

/-- For degrees at least m, the convolution can be evaluated at q⁻ᵏ. -/
theorem padeConvolution_factor {q : K} (hq : q ≠ 0) {m k : ℕ} (hk : m ≤ k) :
    padeConvolution q m k =
      q ^ triangle k * ∏ i ∈ Ico m (2 * m), (1 - q ^ ((i : ℤ) - k)) := by
  unfold padeConvolution
  rw [Finset.prod_sub (fun _ => (1 : K)) (fun i : ℕ => q ^ ((i : ℤ) - k)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsub := Finset.mem_powerset.mp hs
  have hcard := Finset.card_le_card hsub
  have hI : (Ico m (2 * m)).card = m := by rw [Nat.card_Ico]; omega
  have hj : s.card ≤ k := by omega
  have htri := triangle_add (k - s.card) s.card
  rw [Nat.sub_add_cancel hj] at htri
  have hc : ((s.card : ℤ) * (k : ℤ)) =
      (s.card : ℤ) * ((k - s.card : ℕ) : ℤ) + (s.card : ℤ) * (s.card : ℤ) := by
    rw [Nat.cast_sub hj]
    ring
  have hsq := triangle_twice s.card
  have htrieq : (triangle (k - s.card) : ℤ) - (triangle (s.card + 1) : ℤ) =
      (triangle k : ℤ) - (s.card : ℤ) * (k : ℤ) := by
    have htriz : (triangle k : ℤ) = (triangle (k - s.card) : ℤ) +
        (triangle s.card : ℤ) + ((k - s.card : ℕ) : ℤ) * (s.card : ℤ) := by
      exact_mod_cast htri
    have hsqz : 2 * (triangle s.card : ℤ) + s.card = (s.card : ℤ) * s.card := by
      rcases Nat.eq_zero_or_pos s.card with h | h
      · simp [h]
      · have hh : (2 : ℤ) * triangle s.card = (s.card : ℤ) * (s.card - 1 : ℕ) := by
          exact_mod_cast hsq
        rw [Nat.cast_sub (by omega : 1 ≤ s.card)] at hh
        push_cast at hh
        linarith
    rw [triangle_succ, Nat.cast_add]
    linarith [mul_comm (s.card : ℤ) ((k - s.card : ℕ) : ℤ)]
  simp only [Finset.prod_const_one, mul_one]
  have hp : ∏ i ∈ s, q ^ ((i : ℤ) - k) = q ^ (∑ i ∈ s, ((i : ℤ) - k)) := by
    clear hs hsub hcard hj htri hc hsq htrieq
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hq]
  rw [hp, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  simp only [← zpow_natCast q]
  calc
    _ = (-1 : K) ^ s.card *
          q ^ ((∑ i ∈ s, (i : ℤ)) - (triangle (s.card + 1) : ℤ) +
            (triangle (k - s.card) : ℤ)) := by rw [zpow_add₀ hq]; ring
    _ = (-1 : K) ^ s.card *
          q ^ ((triangle k : ℤ) + ((∑ i ∈ s, (i : ℤ)) - (s.card : ℤ) * k)) := by
      congr 2
      linarith
    _ = _ := by rw [zpow_add₀ hq]; ring


/-- Exactly the m degrees from m through 2m-1 cancel. -/
theorem padeConvolution_zero {q : K} (hq : q ≠ 0) {m k : ℕ} (hk : m ≤ k)
    (hlt : k < 2 * m) : padeConvolution q m k = 0 := by
  rw [padeConvolution_factor hq hk]
  have hz : (1 : K) - q ^ ((k : ℤ) - (k : ℤ)) = 0 := by simp
  rw [Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hk, hlt⟩) hz, mul_zero]

theorem padeConvolution_first_ne_zero {q : K} (hq : q ≠ 0)
    (hpow : ∀ j : ℤ, q ^ j = 1 → j = 0) {m : ℕ} :
    padeConvolution q m (2 * m) ≠ 0 := by
  rw [padeConvolution_factor hq (by omega)]
  refine mul_ne_zero (pow_ne_zero _ hq) (Finset.prod_ne_zero_iff.mpr fun i hi h => ?_)
  have hzero := hpow _ (by linear_combination -h)
  have hilt := (Finset.mem_Ico.mp hi).2
  omega

end Field


section NormedField

variable {K : Type*} [NormedField K] [CompleteSpace K]

noncomputable def tschakaloff (q t : K) : K := ∑' n : ℕ, q ^ triangle n * t ^ n

theorem tschakaloff_summable {q : K} (hq : ‖q‖ < 1) (t : K) :
    Summable (fun n : ℕ => q ^ triangle n * t ^ n) := by
  have hp : Filter.Tendsto (fun n : ℕ => ‖q‖ ^ n * ‖t‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖t‖
  have he : ∀ᶠ n in Filter.atTop, ‖q‖ ^ n * ‖t‖ < (1 / 2 : ℝ) :=
    hp.eventually (eventually_lt_nhds (by norm_num))
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [he] with n hn
  rw [triangle_succ, pow_add, pow_succ t, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_pow q n]
  calc
    _ = (‖q‖ ^ n * ‖t‖) * (‖q ^ triangle n‖ * ‖t ^ n‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn.le (by positivity)

/-- A value at a scaled argument is recovered by removing the finite prefix. -/
theorem tschakaloff_transport {q : K} (hq : ‖q‖ < 1) (t : K) (h : ℕ) :
    tschakaloff q t - (∑ i ∈ range h, q ^ triangle i * t ^ i) =
      (t ^ h * q ^ triangle h) * tschakaloff q (t * q ^ h) := by
  have hp := (tschakaloff_summable hq t).sum_add_tsum_nat_add h
  have hterm (n : ℕ) : q ^ triangle (n + h) * t ^ (n + h) =
      (t ^ h * q ^ triangle h) * (q ^ triangle n * (t * q ^ h) ^ n) := by
    rw [triangle_add n h, pow_add t, pow_add q, pow_add q, mul_pow, ← pow_mul, Nat.mul_comm n h]
    ring
  simp only [hterm, tsum_mul_left] at hp
  unfold tschakaloff
  rw [← hp]
  ring

end NormedField

section HeightGain

/-- The archimedean and dyadic exponents for m = 2s. -/
def heightExponent (s d B : ℕ) : ℕ := d * (13 * triangle s + 4 * s) + 3 * B * s

def valuationExponent (s d B : ℕ) : ℕ := d * (21 * triangle s + 7 * s) + 5 * B * s

/-- Exact height gain, with constants independent of the initial gap B and increment d. -/
theorem height_gain_ratio (s d B : ℕ) :
    (2 : ℚ) ^ valuationExponent s d B / (3 : ℚ) ^ heightExponent s d B =
      (2 ^ 21 / 3 ^ 13 : ℚ) ^ (d * triangle s) *
      (2 ^ 7 / 3 ^ 4 : ℚ) ^ (d * s) * (32 / 27 : ℚ) ^ (B * s) := by
  have v : valuationExponent s d B =
      21 * (d * triangle s) + 7 * (d * s) + 5 * (B * s) := by
    unfold valuationExponent
    ring
  have a : heightExponent s d B =
      13 * (d * triangle s) + 4 * (d * s) + 3 * (B * s) := by
    unfold heightExponent
    ring
  rw [v, a]
  simp only [pow_add, pow_mul, div_pow]
  norm_num
  ring

theorem valuationExponent_before_shock (s d B : ℕ) (hs : 0 < s) (hd : 0 < d) :
    valuationExponent s d B < B * (5 * s) + d * triangle (5 * s) := by
  have h₅ : triangle (5 * s) = 5 * triangle s + 10 * (s * s) := by
    have ha : 5 * s = s + s + s + s + s := by omega
    rw [ha]
    simp only [triangle_add]
    ring
  have hv : 21 * triangle s + 7 * s < triangle (5 * s) := by
    have h₀ := triangle_twice s
    have h₁ : s * (s - 1) + s = s * s := by
      calc
        _ = s * ((s - 1) + 1) := by ring
        _ = s * s := by rw [Nat.sub_add_cancel (by omega)]
    have hss : 0 < s * s := Nat.mul_pos hs hs
    rw [h₅]
    omega
  have hmul := Nat.mul_lt_mul_of_pos_left hv hd
  unfold valuationExponent
  convert Nat.add_lt_add_right hmul (5 * B * s) using 1; ring

end HeightGain



section CoefficientBounds

theorem sum_indices_lower (s : Finset ℕ) (lo : ℕ) (h : ∀ i ∈ s, lo ≤ i) :
    lo * s.card + triangle s.card ≤ ∑ i ∈ s, i := by
  induction s using Finset.strongInduction generalizing lo with
  | H s ih =>
    by_cases hn : s.Nonempty
    · let i := s.min' hn
      have hi : i ∈ s := s.min'_mem hn
      let u := s.erase i
      have hcard : u.card + 1 = s.card := by simpa [u] using Finset.card_erase_add_one hi
      have hsum : (∑ j ∈ u, j) + i = ∑ j ∈ s, j := by
        simpa [u] using Finset.sum_erase_add s (fun j => j) hi
      have hlo : ∀ j ∈ u, lo + 1 ≤ j := by
        intro j hj
        have hm := Finset.mem_erase.mp hj
        have hl := s.min'_le j hm.2
        change i ≤ j at hl
        have := h i hi
        omega
      have hb := ih u (Finset.erase_ssubset hi) (lo + 1) hlo
      have hli := h i hi
      rw [← hsum, ← hcard, triangle_succ, Nat.mul_succ, Nat.add_mul] at *
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem sum_indices_upper (s : Finset ℕ) (hi : ℕ) (h : ∀ i ∈ s, i ≤ hi) :
    (∑ i ∈ s, i) + triangle s.card ≤ hi * s.card := by
  induction s using Finset.strongInduction generalizing hi with
  | H s ih =>
    by_cases hn : s.Nonempty
    · let i := s.max' hn
      have hi_mem : i ∈ s := s.max'_mem hn
      let u := s.erase i
      have hcard : u.card + 1 = s.card := by simpa [u] using Finset.card_erase_add_one hi_mem
      have hsum : (∑ j ∈ u, j) + i = ∑ j ∈ s, j := by
        simpa [u] using Finset.sum_erase_add s (fun j => j) hi_mem
      have hh : ∀ j ∈ u, j + 1 ≤ hi := by
        intro j hj
        have hm := Finset.mem_erase.mp hj
        have hl := s.le_max' j hm.2
        change j ≤ i at hl
        have := h i hi_mem
        omega
      have hb := ih u (Finset.erase_ssubset hi_mem) (hi - 1) (fun j hj => by have := hh j hj; omega)
      rw [← hsum, ← hcard, triangle_succ, Nat.mul_succ]
      cases hi with
      | zero =>
        have hzero : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by
          intro he
          obtain ⟨j, hj⟩ := he
          have := hh j hj
          omega)
        have := h i hi_mem
        simp [hzero, show i = 0 by omega]
      | succ hi =>
        have hle := h i hi_mem
        simp only [Nat.add_sub_cancel, Nat.add_mul, one_mul] at *
        omega

    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]


/-- The subset exponents defining the Padé denominator are nonnegative and bounded. -/
theorem pade_exponent_bounds {m : ℕ} (hm : 0 < m) {s : Finset ℕ}
    (hs : s ⊆ Ico m (2 * m)) :
    (0 : ℤ) ≤ (∑ i ∈ s, (i : ℤ)) - (triangle (s.card + 1) : ℤ) ∧
      (∑ i ∈ s, (i : ℤ)) - (triangle (s.card + 1) : ℤ) ≤ (m : ℤ) * (m - 1) := by
  have hl := sum_indices_lower s m (fun i hi => (mem_Ico.mp (hs hi)).1)
  have hu := sum_indices_upper s (2 * m - 1) (fun i hi => by
    have := (mem_Ico.mp (hs hi)).2
    omega)
  have hcard := card_le_card hs
  rw [Nat.card_Ico, show 2 * m - m = m by omega] at hcard
  have hsq := triangle_twice s.card
  have hsqz : (2 : ℤ) * triangle s.card + s.card = (s.card : ℤ) ^ 2 := by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · simp [h]
    · have hh : (2 : ℤ) * triangle s.card = (s.card : ℤ) * (s.card - 1 : ℕ) := by
        exact_mod_cast hsq
      rw [Nat.cast_sub (by omega : 1 ≤ s.card)] at hh
      push_cast at hh
      nlinarith
  have hcast : ((∑ i ∈ s, i : ℕ) : ℤ) = ∑ i ∈ s, (i : ℤ) := by push_cast; rfl
  have hlz : (m : ℤ) * s.card + triangle s.card ≤ ∑ i ∈ s, (i : ℤ) := by
    rw [← hcast]
    exact_mod_cast hl
  have huz : (∑ i ∈ s, (i : ℤ)) + triangle s.card ≤
      ((2 * m - 1 : ℕ) : ℤ) * s.card := by
    rw [← hcast]
    exact_mod_cast hu
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)] at huz
  push_cast at huz
  have hdiff : 0 ≤ ((m : ℤ) - s.card) * ((m : ℤ) - s.card - 1) := by
    by_cases he : s.card = m
    · simp [he]
    · have hlt : (s.card : ℤ) < m := by exact_mod_cast (show s.card < m by omega)
      exact mul_nonneg (by omega) (by omega)
  have hmz : (1 : ℤ) ≤ m := by exact_mod_cast hm
  rw [triangle_succ, Nat.cast_add]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hmz) (by positivity : (0 : ℤ) ≤ s.card)]
  · nlinarith



/-- The coefficients of the truncated numerator fit in the same q-degree budget. -/
theorem pade_numerator_exponent_bounds {m k : ℕ} (hk : k < m) {s : Finset ℕ}
    (hs : s ⊆ Ico m (2 * m)) (hj : s.card ≤ k) :
    (0 : ℤ) ≤ ((∑ i ∈ s, (i : ℤ)) - (triangle (s.card + 1) : ℤ)) +
      (triangle (k - s.card) : ℤ) ∧
    ((∑ i ∈ s, (i : ℤ)) - (triangle (s.card + 1) : ℤ)) +
      (triangle (k - s.card) : ℤ) ≤ (m : ℤ) * (m - 1) := by
  refine ⟨by
    have he := (pade_exponent_bounds (by omega : 0 < m) hs).1
    positivity, ?_⟩
  have hu := sum_indices_upper s (2 * m - 1) (fun i hi => by
    have := (mem_Ico.mp (hs hi)).2
    omega)
  have hcast : ((∑ i ∈ s, i : ℕ) : ℤ) = ∑ i ∈ s, (i : ℤ) := by push_cast; rfl
  have huz : (∑ i ∈ s, (i : ℤ)) + triangle s.card ≤
      ((2 * m - 1 : ℕ) : ℤ) * s.card := by
    rw [← hcast]
    exact_mod_cast hu
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)] at huz
  push_cast at huz
  have hsq (n : ℕ) : 2 * (triangle n : ℤ) + n = (n : ℤ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have hh : (2 : ℤ) * triangle n = (n : ℤ) * (n - 1 : ℕ) := by
        exact_mod_cast triangle_twice n
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at hh
      push_cast at hh
      nlinarith
  let v : ℤ := (m : ℤ) - s.card
  let n : ℤ := (k - s.card : ℕ)
  have hv : 1 ≤ v := by dsimp [v]; omega
  have hn : 0 ≤ n := by positivity
  have hnv : n + 1 ≤ v := by dsimp [n, v]; omega
  have hprod : 0 ≤ (v - n - 1) * (v + n) := mul_nonneg (by linarith) (by linarith)
  have hvprod : 0 ≤ v * (v - 1) := mul_nonneg (by linarith) (by linarith)
  have h₂ := hsq (k - s.card)
  have h₁ := hsq s.card
  dsimp [v, n] at *
  nlinarith

end CoefficientBounds



section PadicRemainder

variable {p : ℕ} [Fact p.Prime]

private theorem norm_add_of_norm_lt {x y : ℚ_[p]} (h : ‖y‖ < ‖x‖) :
    ‖x + y‖ = ‖x‖ := by
  refine le_antisymm ((Padic.nonarchimedean x y).trans (max_le le_rfl h.le)) ?_
  have hh := Padic.nonarchimedean (x + y) (-y)
  rw [add_neg_cancel_right, norm_neg] at hh
  rcases le_max_iff.mp hh with hh | hh
  · exact hh
  · exact False.elim (not_le_of_gt h hh)

/-- A separated first term retains its exact norm in the convergent local sum. -/
theorem norm_tsum_eq_first_of_tail_le {f : ℕ → ℚ_[p]} (hf : Summable f)
    {C : ℝ} (hC : 0 ≤ C) (hsmall : C < ‖f 0‖)
    (hh : ∀ n, ‖f (n + 1)‖ ≤ C) :
    ‖∑' n, f n‖ = ‖f 0‖ := by
  have hshift := (summable_nat_add_iff 1).mpr hf
  have hfin (N : ℕ) : ‖∑ n ∈ range N, f (n + 1)‖ ≤ C := by
    induction N with
    | zero => simpa using hC
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (Padic.nonarchimedean _ _).trans (max_le ih (hh k))
  have htail : ‖∑' n, f (n + 1)‖ ≤ C := by
    apply le_of_tendsto hshift.hasSum.tendsto_sum_nat.norm
    exact Filter.Eventually.of_forall hfin
  rw [← hf.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one]
  exact norm_add_of_norm_lt (htail.trans_lt hsmall)

end PadicRemainder

/-- Clearing the denominator from any rational-base monomial under the exponent budget. -/
theorem clear_monomial_denominator (e D : ℕ) (he : e ≤ D) :
    (3 : ℚ) ^ D * (2 / 3 : ℚ) ^ e = ((3 ^ (D - e) * 2 ^ e : ℕ) : ℚ) := by
  have hD : D - e + e = D := Nat.sub_add_cancel he
  conv_lhs => rw [← hD, pow_add, div_pow]
  push_cast
  have hz : (3 : ℚ) ^ e ≠ 0 := by positivity
  field_simp



section PadicCoefficient

variable {p : ℕ} [Fact p.Prime]

private theorem norm_one_sub_zpow {q : ℚ_[p]} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {i : ℤ} (hi : i < 0) : ‖1 - q ^ i‖ = ‖q‖ ^ i := by
  have hp : (1 : ℝ) < ‖q‖ ^ i := by
    simpa using zpow_lt_zpow_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq1 hi
  rw [sub_eq_add_neg, add_comm, norm_add_of_norm_lt (x := -(q ^ i)) (y := 1)]
  · rw [norm_neg, norm_zpow]
  · simpa only [norm_neg, norm_zpow, norm_one] using hp

def remainderExponent (m k : ℕ) : ℤ :=
  (triangle k : ℤ) + ∑ i ∈ Ico m (2 * m), ((i : ℤ) - k)

/-- Exact local norm of each nonzero Padé coefficient. -/
theorem padic_padeConvolution_norm {q : ℚ_[p]} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {m k : ℕ} (hk : 2 * m ≤ k) :
    ‖padeConvolution q m k‖ = ‖q‖ ^ remainderExponent m k := by
  rw [padeConvolution_factor hq0 (by omega), norm_mul, norm_pow, norm_prod]
  have hp : ∀ i ∈ Ico m (2 * m), ‖(1 : ℚ_[p]) - q ^ ((i : ℤ) - k)‖ =
      ‖q‖ ^ ((i : ℤ) - k) := by
    intro i hi
    have hh := (mem_Ico.mp hi).2
    exact norm_one_sub_zpow hq0 hq1 (by omega)
  rw [Finset.prod_congr rfl hp]
  have combine (s : Finset ℕ) :
      ∏ i ∈ s, ‖q‖ ^ ((i : ℤ) - k) = ‖q‖ ^ (∑ i ∈ s, ((i : ℤ) - k)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (by positivity)]
  rw [combine, remainderExponent, zpow_add₀ (by positivity), zpow_natCast]

theorem remainderExponent_succ (m k : ℕ) :
    remainderExponent m (k + 1) = remainderExponent m k + (k : ℤ) - m := by
  have hcard : (Ico m (2 * m)).card = m := by rw [Nat.card_Ico]; omega
  simp only [remainderExponent, triangle_succ, Nat.cast_add, Nat.cast_one]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  ring

/-- The exact ratio between consecutive nonzero terms of the evaluated remainder. -/
theorem padic_padeTerm_norm_succ {q : ℚ_[p]} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (z : ℚ_[p]) {m k : ℕ} (hk : 2 * m ≤ k) :
    ‖padeConvolution q m (k + 1) * z ^ (k + 1)‖ =
      (‖q‖ ^ (k - m) * ‖z‖) * ‖padeConvolution q m k * z ^ k‖ := by
  rw [norm_mul, norm_mul, padic_padeConvolution_norm hq0 hq1 (by omega),
    padic_padeConvolution_norm hq0 hq1 hk, remainderExponent_succ]
  have hs : remainderExponent m k + (k : ℤ) - m =
      remainderExponent m k + ((k - m : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : m ≤ k)]
    ring
  rw [hs, zpow_add₀ (by positivity), zpow_natCast, norm_pow, norm_pow, pow_succ]
  ring

end PadicCoefficient



section RemainderIdentity

variable {K : Type*} [NormedField K] [CompleteSpace K]

def subsetWeight (q : K) (s : Finset ℕ) : K :=
  (-1 : K) ^ s.card * q ^ ((∑ i ∈ s, (i : ℤ)) - (triangle (s.card + 1) : ℤ))

def padeDenominator (q z : K) (m : ℕ) : K :=
  ∑ s ∈ (Ico m (2 * m)).powerset, subsetWeight q s * z ^ s.card

def padeTerm (q z : K) (s : Finset ℕ) (k : ℕ) : K :=
  if s.card ≤ k then subsetWeight q s * q ^ triangle (k - s.card) * z ^ k else 0

def padeNumerator (q z : K) (m : ℕ) : K :=
  ∑ k ∈ range m, ∑ s ∈ (Ico m (2 * m)).powerset, padeTerm q z s k

omit [CompleteSpace K] in
private theorem padeTerm_shift (q z : K) (s : Finset ℕ) (n : ℕ) :
    padeTerm q z s (n + s.card) =
      (subsetWeight q s * z ^ s.card) * (q ^ triangle n * z ^ n) := by
  simp only [padeTerm, show s.card ≤ n + s.card by omega, ite_true, Nat.add_sub_cancel_right,
    pow_add]
  ring

private theorem padeTerm_summable {q : K} (hq : ‖q‖ < 1) (z : K) (s : Finset ℕ) :
    Summable (padeTerm q z s) := by
  rw [← summable_nat_add_iff s.card]
  simp only [padeTerm_shift]
  exact (tschakaloff_summable hq z).mul_left _

private theorem padeTerm_tsum {q : K} (hq : ‖q‖ < 1) (z : K) (s : Finset ℕ) :
    (∑' n, padeTerm q z s n) = (subsetWeight q s * z ^ s.card) * tschakaloff q z := by
  have he := (padeTerm_summable hq z s).sum_add_tsum_nat_add s.card
  rw [← he]
  have hz : ∑ n ∈ range s.card, padeTerm q z s n = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    simp [padeTerm, Nat.not_le_of_lt (Finset.mem_range.mp hn)]
  rw [hz, zero_add]
  simp [padeTerm_shift, tsum_mul_left, tschakaloff]

omit [CompleteSpace K] in
private theorem padeTerm_sum_eq {q z : K} {m k : ℕ} (hk : m ≤ k) :
    (∑ s ∈ (Ico m (2 * m)).powerset, padeTerm q z s k) =
      padeConvolution q m k * z ^ k := by
  rw [padeConvolution, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hc := card_le_card (mem_powerset.mp hs)
  rw [Nat.card_Ico, show 2 * m - m = m by omega] at hc
  simp [padeTerm, subsetWeight, hc.trans hk]

/-- The evaluated remainder starts at degree 2m with the factored coefficients. -/
theorem pade_remainder_identity {q : K} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (z : K) (m : ℕ) :
    padeDenominator q z m * tschakaloff q z - padeNumerator q z m =
      ∑' n : ℕ, padeConvolution q m (n + 2 * m) * z ^ (n + 2 * m) := by
  let f : ℕ → K := fun n => ∑ s ∈ (Ico m (2 * m)).powerset, padeTerm q z s n
  have hsum : Summable f := by
    unfold f
    generalize (Ico m (2 * m)).powerset = u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert s u hs ih =>
      simp only [Finset.sum_insert hs]
      exact (padeTerm_summable hq z s).add ih
  have he : (∑' n, f n) = padeDenominator q z m * tschakaloff q z := by
    unfold f padeDenominator
    rw [Summable.tsum_finsetSum (fun s _ => padeTerm_summable hq z s), Finset.sum_mul]
    simp only [padeTerm_tsum hq z]
  have hprefix : ∑ n ∈ range (2 * m), f n = padeNumerator q z m := by
    have hm : 2 * m = m + m := by omega
    rw [hm, Finset.sum_range_add]
    change padeNumerator q z m + (∑ n ∈ range m, f (m + n)) = padeNumerator q z m
    have hz : ∑ n ∈ range m, f (m + n) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      unfold f
      rw [padeTerm_sum_eq (by omega : m ≤ m + n),
        padeConvolution_zero hq0 (by omega : m ≤ m + n) (by have := Finset.mem_range.mp hn; omega : m + n < 2 * m), zero_mul]
    rw [hz, add_zero]
  have ht := hsum.sum_add_tsum_nat_add (2 * m)
  rw [he, hprefix] at ht
  have htail (n : ℕ) : f (n + 2 * m) =
      padeConvolution q m (n + 2 * m) * z ^ (n + 2 * m) :=
    padeTerm_sum_eq (by omega)
  simp_rw [htail] at ht
  linear_combination -ht

end RemainderIdentity



section ExactLocalRemainder

variable {p : ℕ} [Fact p.Prime]

/-- With a contracting ratio, the evaluated Padé remainder has its first term's exact norm. -/
theorem padic_pade_remainder_norm {q z : ℚ_[p]} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hz : z ≠ 0) {m : ℕ} (hc : ‖q‖ ^ m * ‖z‖ < 1) :
    ‖padeDenominator q z m * tschakaloff q z - padeNumerator q z m‖ =
      ‖q‖ ^ remainderExponent m (2 * m) * ‖z‖ ^ (2 * m) := by
  rw [pade_remainder_identity hq0 hq1]
  let f : ℕ → ℚ_[p] := fun n => padeConvolution q m (n + 2 * m) * z ^ (n + 2 * m)
  let c : ℝ := ‖q‖ ^ m * ‖z‖
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hstep (n : ℕ) : ‖f (n + 1)‖ ≤ c * ‖f n‖ := by
    have hindex : n + 1 + 2 * m = (n + 2 * m) + 1 := by omega
    dsimp [f, c]
    rw [hindex, padic_padeTerm_norm_succ hq0 hq1 z (by omega)]
    have hpow : ‖q‖ ^ (n + 2 * m - m) ≤ ‖q‖ ^ m :=
      pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
    gcongr
  have hsum : Summable f :=
    summable_of_ratio_norm_eventually_le hc (Filter.Eventually.of_forall hstep)
  have hbase : ‖f 0‖ = ‖q‖ ^ remainderExponent m (2 * m) * ‖z‖ ^ (2 * m) := by
    simp only [f, zero_add, norm_mul, norm_pow, padic_padeConvolution_norm hq0 hq1 le_rfl]
  have hbasepos : 0 < ‖f 0‖ := by rw [hbase]; positivity
  have htail (n : ℕ) : ‖f (n + 1)‖ ≤ c * ‖f 0‖ := by
    induction n with
    | zero => exact hstep 0
    | succ n ih =>
      exact (hstep (n + 1)).trans ((mul_le_mul_of_nonneg_left ih hc0).trans
        (mul_le_of_le_one_left (by positivity) hc.le))
  rw [← hbase]
  exact norm_tsum_eq_first_of_tail_le hsum (by positivity)
    (mul_lt_of_lt_one_left hbasepos hc) htail

end ExactLocalRemainder



section RationalDenominators

/-- A power of 3 clears a rational denominator. -/
def Clears (D : ℕ) (x : ℚ) : Prop := ∃ U : ℤ, (3 : ℚ) ^ D * x = U

theorem Clears.mono {D E : ℕ} {x : ℚ} (h : Clears D x) (hle : D ≤ E) :
    Clears E x := by
  obtain ⟨U, hU⟩ := h
  refine ⟨(3 : ℤ) ^ (E - D) * U, ?_⟩
  calc
    _ = (3 : ℚ) ^ (E - D) * ((3 : ℚ) ^ D * x) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    _ = _ := by rw [hU]; push_cast; rfl

theorem Clears.add {D : ℕ} {x y : ℚ} (hx : Clears D x) (hy : Clears D y) :
    Clears D (x + y) := by
  obtain ⟨X, hX⟩ := hx
  obtain ⟨Y, hY⟩ := hy
  exact ⟨X + Y, by simp [mul_add, hX, hY]⟩

theorem Clears.sub {D : ℕ} {x y : ℚ} (hx : Clears D x) (hy : Clears D y) :
    Clears D (x - y) := by
  obtain ⟨X, hX⟩ := hx
  obtain ⟨Y, hY⟩ := hy
  exact ⟨X - Y, by simp [mul_sub, hX, hY]⟩

theorem Clears.mul {D E : ℕ} {x y : ℚ} (hx : Clears D x) (hy : Clears E y) :
    Clears (D + E) (x * y) := by
  obtain ⟨X, hX⟩ := hx
  obtain ⟨Y, hY⟩ := hy
  refine ⟨X * Y, ?_⟩
  rw [pow_add]
  calc
    _ = ((3 : ℚ) ^ D * x) * ((3 : ℚ) ^ E * y) := by ring
    _ = _ := by simp [hX, hY]

theorem Clears.sum {ι : Type*} {D : ℕ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, Clears D (f i)) : Clears D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem Clears.rpow {D e : ℕ} (he : e ≤ D) : Clears D ((2 / 3 : ℚ) ^ e) := by
  exact ⟨(3 ^ (D - e) * 2 ^ e : ℕ), by
    simpa using clear_monomial_denominator e D he⟩

end RationalDenominators



section PadeDenominatorBudget

local notation "ρ" => (2 / 3 : ℚ)

private theorem cast_exp_nat {e : ℤ} (he : 0 ≤ e) : ((e.toNat : ℕ) : ℤ) = e :=
  Int.toNat_of_nonneg he

theorem padeDenominator_clears (m d b : ℕ) (hm : 0 < m) :
    Clears (d * (m * (m - 1)) + b * m) (padeDenominator (ρ ^ d) (ρ ^ b) m) := by
  refine Clears.sum _ _ fun s hs => ?_
  have hz := pade_exponent_bounds hm (mem_powerset.mp hs)
  have hj := card_le_card (mem_powerset.mp hs)
  rw [Nat.card_Ico, show 2 * m - m = m by omega] at hj
  let e : ℤ := (∑ i ∈ s, (i : ℤ)) - (triangle (s.card + 1) : ℤ)
  have het : (e.toNat : ℤ) = e := cast_exp_nat hz.1
  have hen : e.toNat ≤ m * (m - 1) := by
    have hh : (e.toNat : ℤ) ≤ ((m * (m - 1) : ℕ) : ℤ) := by
      rw [het, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)]
      exact hz.2
    exact_mod_cast hh
  have hsign : Clears 0 ((-1 : ℚ) ^ s.card) := ⟨(-1 : ℤ) ^ s.card, by simp⟩
  have h₁ : Clears (d * (m * (m - 1))) ((ρ ^ d) ^ e) := by
    rw [← het, zpow_natCast, ← pow_mul]
    exact Clears.rpow (Nat.mul_le_mul_left d hen)
  have h₂ : Clears (b * m) ((ρ ^ b) ^ s.card) := by
    rw [← pow_mul]
    exact Clears.rpow (Nat.mul_le_mul_left b hj)
  have htotal := (hsign.mul h₁).mul h₂
  simpa only [zero_add, subsetWeight, e] using htotal

theorem padeNumerator_clears (m d b : ℕ) :
    Clears (d * (m * (m - 1)) + b * m) (padeNumerator (ρ ^ d) (ρ ^ b) m) := by
  refine Clears.sum _ _ fun k hk => Clears.sum _ _ fun s hs => ?_
  have hk' := mem_range.mp hk
  by_cases hj : s.card ≤ k
  · have hz := pade_numerator_exponent_bounds hk' (mem_powerset.mp hs) hj
    let es : ℤ := (∑ i ∈ s, (i : ℤ)) - (triangle (s.card + 1) : ℤ)
    let e : ℤ := es + (triangle (k - s.card) : ℤ)
    have het : (e.toNat : ℤ) = e := cast_exp_nat hz.1
    have hen : e.toNat ≤ m * (m - 1) := by
      have hh : (e.toNat : ℤ) ≤ ((m * (m - 1) : ℕ) : ℤ) := by
        rw [het, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)]
        exact hz.2
      exact_mod_cast hh
    have hsign : Clears 0 ((-1 : ℚ) ^ s.card) := ⟨(-1 : ℤ) ^ s.card, by simp⟩
    have h₁ : Clears (d * (m * (m - 1))) ((ρ ^ d) ^ e) := by
      rw [← het, zpow_natCast, ← pow_mul]
      exact Clears.rpow (Nat.mul_le_mul_left d hen)
    have h₂ : Clears (b * m) ((ρ ^ b) ^ k) := by
      rw [← pow_mul]
      exact Clears.rpow (Nat.mul_le_mul_left b hk'.le)
    have htotal := (hsign.mul h₁).mul h₂
    simpa only [padeTerm, hj, ite_true, subsetWeight, e, zpow_add₀ (by positivity : ρ ^ d ≠ 0),
      zpow_natCast, mul_assoc, zero_add, es] using htotal
  · simp only [padeTerm, hj, ite_false]
    exact ⟨0, by simp⟩

end PadeDenominatorBudget



section RealHeightBounds

private theorem abs_subsetWeight_le {q : ℚ} (hq : 0 < q) (hq1 : q ≤ 1)
    {m : ℕ} (hm : 0 < m) {s : Finset ℕ} (hs : s ⊆ Ico m (2 * m)) :
    |subsetWeight q s| ≤ 1 := by
  let e : ℤ := (∑ i ∈ s, (i : ℤ)) - (triangle (s.card + 1) : ℤ)
  have he : 0 ≤ e := (pade_exponent_bounds hm hs).1
  have ht : |q ^ e| ≤ 1 := by
    rw [← Int.toNat_of_nonneg he, zpow_natCast, abs_pow, abs_of_pos hq]
    exact pow_le_one₀ hq.le hq1
  simpa [subsetWeight, e, abs_mul, abs_pow] using ht

private theorem abs_padeTerm_le {q z : ℚ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) {m : ℕ} (hm : 0 < m) {s : Finset ℕ}
    (hs : s ⊆ Ico m (2 * m)) (k : ℕ) : |padeTerm q z s k| ≤ 1 := by
  unfold padeTerm
  split_ifs with hh
  · rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hq, abs_of_nonneg hz]
    calc
      _ ≤ (1 : ℚ) * 1 * 1 := by
        exact mul_le_mul
          (mul_le_mul (abs_subsetWeight_le hq hq1 hm hs) (pow_le_one₀ hq.le hq1 : q ^ triangle (k - s.card) ≤ 1)
            (by positivity) (by norm_num))
          (pow_le_one₀ hz hz1 : z ^ k ≤ 1) (by positivity) (by norm_num)
      _ = _ := by norm_num
  · norm_num

theorem abs_padeDenominator_le {q z : ℚ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) {m : ℕ} (hm : 0 < m) :
    |padeDenominator q z m| ≤ 2 ^ m := by
  unfold padeDenominator
  have hc : ((Ico m (2 * m)).powerset).card = 2 ^ m := by
    rw [Finset.card_powerset, Nat.card_Ico, show 2 * m - m = m by omega]
  calc
    _ ≤ ∑ s ∈ (Ico m (2 * m)).powerset, |subsetWeight q s * z ^ s.card| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ (Ico m (2 * m)).powerset, (1 : ℚ) := by
      refine Finset.sum_le_sum fun s hs => ?_
      rw [abs_mul, abs_pow, abs_of_nonneg hz]
      calc
        _ ≤ (1 : ℚ) * 1 := by
          exact mul_le_mul (abs_subsetWeight_le hq hq1 hm (mem_powerset.mp hs))
            (pow_le_one₀ hz hz1 : z ^ s.card ≤ 1) (by positivity) (by norm_num)
        _ = _ := by norm_num
    _ = _ := by simp [hc]

theorem abs_padeNumerator_le {q z : ℚ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) {m : ℕ} (hm : 0 < m) :
    |padeNumerator q z m| ≤ m * 2 ^ m := by
  unfold padeNumerator
  have hc : ((Ico m (2 * m)).powerset).card = 2 ^ m := by
    rw [Finset.card_powerset, Nat.card_Ico, show 2 * m - m = m by omega]
  calc
    _ ≤ ∑ k ∈ range m, |∑ s ∈ (Ico m (2 * m)).powerset, padeTerm q z s k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range m, (2 : ℚ) ^ m := by
      refine Finset.sum_le_sum fun k _ => ?_
      calc
        _ ≤ ∑ s ∈ (Ico m (2 * m)).powerset, |padeTerm q z s k| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ (Ico m (2 * m)).powerset, (1 : ℚ) :=
          Finset.sum_le_sum fun s hs => abs_padeTerm_le hq hq1 hz hz1 hm (mem_powerset.mp hs) k
        _ = _ := by simp [hc]
    _ = _ := by simp

end RealHeightBounds



section FirstRemainderExponent

private theorem sum_range_eq_triangle (m : ℕ) : (∑ i ∈ range m, i) = triangle m := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, triangle_succ, ih]

theorem remainderExponent_first (m : ℕ) :
    remainderExponent m (2 * m) = (3 : ℤ) * triangle m := by
  unfold remainderExponent
  rw [Finset.sum_Ico_eq_sum_range]
  have hr : 2 * m - m = m := by omega
  rw [hr]
  push_cast
  have hf : ∀ i : ℕ, (↑m + ↑i : ℤ) - 2 * ↑m = (i : ℤ) - m := by intro i; ring
  simp_rw [hf, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  have hcast : (∑ i ∈ range m, (i : ℤ)) = (triangle m : ℤ) := by
    rw [← sum_range_eq_triangle]
    push_cast
    rfl
  rw [hcast, show 2 * m = m + m by omega, triangle_add]
  push_cast
  ring

theorem int_size_of_small_dyadic_norm {U : ℤ} (hU : U ≠ 0) (N : ℕ)
    (hn : ‖(U : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ N) :
    (2 : ℚ) ^ N ≤ |(U : ℚ)| := by
  have hp : (1 / 2 : ℝ) ^ N = (2 : ℝ) ^ (-(N : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [hp] at hn
  have hd := (Padic.norm_int_le_pow_iff_dvd (p := 2) U N).mp hn
  obtain ⟨c, hc⟩ := hd
  have hcn : c ≠ 0 := by intro hz; subst c; simp at hc; exact hU hc
  have hca : (1 : ℤ) ≤ |c| := by
    have hh : 0 < |c| := abs_pos.mpr hcn
    omega
  have hcq : (U : ℚ) = (2 : ℚ) ^ N * c := by exact_mod_cast hc
  rw [hcq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℚ) ^ N)]
  have hca' : (1 : ℚ) ≤ |(c : ℚ)| := by exact_mod_cast hca
  simpa using mul_le_mul_of_nonneg_left hca' (by positivity : 0 ≤ (2 : ℚ) ^ N)

end FirstRemainderExponent



section LinearForm

def padeLinearForm {K : Type*} [NormedField K] (q t : K) (m h : ℕ) (a b : K) : K :=
  let z := t * q ^ h
  padeDenominator q z m * (a - b * ∑ i ∈ range h, q ^ triangle i * t ^ i) -
    b * (t ^ h * q ^ triangle h) * padeNumerator q z m

private theorem cast_linearForm {K : Type*} [NormedField K] [CharZero K]
    (q t a b : ℚ) (m h : ℕ) :
    ((padeLinearForm q t m h a b : ℚ) : K) = padeLinearForm (q : K) (t : K) m h (a : K) b := by
  simp only [padeLinearForm, padeDenominator, padeNumerator, padeTerm, subsetWeight]
  push_cast
  congr 2; simp [apply_ite]

local notation "ρ" => (2 / 3 : ℚ)

theorem padeLinearForm_clears (m h d B : ℕ) (hm : 0 < m) (a b : ℤ) :
    Clears (d * (m * (m - 1)) + (B + d * h) * m + B * h + d * triangle h)
      (padeLinearForm (ρ ^ d) (ρ ^ B) m h a b) := by
  have ha : Clears 0 (a : ℚ) := ⟨a, by simp⟩
  have hb : Clears 0 (b : ℚ) := ⟨b, by simp⟩
  have hz : ρ ^ B * (ρ ^ d) ^ h = ρ ^ (B + d * h) := by rw [← pow_mul, ← pow_add]
  have hS : Clears (B * h + d * triangle h)
      (∑ i ∈ range h, (ρ ^ d) ^ triangle i * (ρ ^ B) ^ i) := by
    refine Clears.sum _ _ fun i hi => ?_
    have hi' := mem_range.mp hi
    have ht (x y : ℕ) (hxy : x ≤ y) : triangle x ≤ triangle y := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hxy
      rw [triangle_add]
      omega
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Clears.rpow (by
      have h₁ := Nat.mul_le_mul_left d (ht i h hi'.le)
      have h₂ := Nat.mul_le_mul_left B hi'.le
      omega)
  have hp : Clears (B * h + d * triangle h) ((ρ ^ B) ^ h * (ρ ^ d) ^ triangle h) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Clears.rpow le_rfl
  have hab : Clears (B * h + d * triangle h)
      ((a : ℚ) - (b : ℚ) * ∑ i ∈ range h, (ρ ^ d) ^ triangle i * (ρ ^ B) ^ i) :=
    (ha.mono (Nat.zero_le _)).sub (by simpa only [zero_add] using hb.mul hS)
  have hprod := (padeDenominator_clears m d (B + d * h) hm).mul hab
  have hprod' := (padeNumerator_clears m d (B + d * h)).mul (hb.mul hp)
  have hs : d * (m * (m - 1)) + (B + d * h) * m + B * h + d * triangle h =
      (d * (m * (m - 1)) + (B + d * h) * m) + (B * h + d * triangle h) := by ring
  rw [hs, padeLinearForm, hz]
  refine hprod.sub ?_
  simpa only [zero_add, mul_comm, mul_left_comm, mul_assoc] using hprod'

end LinearForm



section LinearFormSize

theorem abs_padeLinearForm_le {q t : ℚ} (hq : 0 < q) (hq1 : q ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) {m h : ℕ} (hm : 0 < m) (a b : ℤ) :
    |padeLinearForm q t m h a b| ≤ 2 ^ m * (|(a : ℚ)| + |(b : ℚ)| * (h + m)) := by
  let z := t * q ^ h
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := by
    dsimp [z]
    simpa using mul_le_mul ht1 (pow_le_one₀ hq.le hq1 : q ^ h ≤ 1)
      (by positivity) (by norm_num : (0 : ℚ) ≤ 1)
  have hS : |∑ i ∈ range h, q ^ triangle i * t ^ i| ≤ (h : ℚ) := by
    calc
      _ ≤ ∑ i ∈ range h, |q ^ triangle i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range h, (1 : ℚ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_of_nonneg (by positivity)]
        simpa using mul_le_mul (pow_le_one₀ hq.le hq1 : q ^ triangle i ≤ 1)
          (pow_le_one₀ ht ht1 : t ^ i ≤ 1) (by positivity) (by norm_num : (0 : ℚ) ≤ 1)
      _ = _ := by simp
  have hw : |t ^ h * q ^ triangle h| ≤ (1 : ℚ) := by
    rw [abs_of_nonneg (by positivity)]
    simpa using mul_le_mul (pow_le_one₀ ht ht1 : t ^ h ≤ 1)
      (pow_le_one₀ hq.le hq1 : q ^ triangle h ≤ 1) (by positivity) (by norm_num : (0 : ℚ) ≤ 1)
  have ha' : |(a : ℚ) - (b : ℚ) * ∑ i ∈ range h, q ^ triangle i * t ^ i| ≤
      |(a : ℚ)| + |(b : ℚ)| * h := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    gcongr
  unfold padeLinearForm
  calc
    _ ≤ |padeDenominator q z m * ((a : ℚ) - (b : ℚ) * ∑ i ∈ range h, q ^ triangle i * t ^ i)| +
        |(b : ℚ) * (t ^ h * q ^ triangle h) * padeNumerator q z m| := abs_sub _ _
    _ ≤ (2 : ℚ) ^ m * (|(a : ℚ)| + |(b : ℚ)| * h) +
        (|(b : ℚ)| * 1) * (m * 2 ^ m) := by
      simp only [abs_mul]
      apply add_le_add
      · exact mul_le_mul (abs_padeDenominator_le hq hq1 hz hz1 hm) ha' (abs_nonneg _) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (by simpa only [abs_mul] using hw) (abs_nonneg _))
          (abs_padeNumerator_le hq hq1 hz hz1 hm) (abs_nonneg _) (by positivity)
    _ = _ := by ring

end LinearFormSize



section LinearFormNorm

local notation "ρ₂" => (2 / 3 : ℚ_[2])

private theorem norm_base_two_thirds : ‖ρ₂‖ = (1 / 2 : ℝ) := by
  rw [norm_div, GA1.AdelicSubspace.norm_two_padic2, GA1.AdelicSubspace.norm_three_padic2]
  norm_num

theorem padic_padeLinearForm_norm (m h d B : ℕ) (hd : 0 < d) (hm : 0 < m)
    {a b : ℚ_[2]} (hab : a = b * tschakaloff (ρ₂ ^ d) (ρ₂ ^ B)) :
    ‖padeLinearForm (ρ₂ ^ d) (ρ₂ ^ B) m h a b‖ =
      ‖b‖ * (1 / 2 : ℝ) ^ (d * (3 * triangle m + triangle h + h * (2 * m)) + B * (h + 2 * m)) := by
  let q : ℚ_[2] := ρ₂ ^ d
  let t : ℚ_[2] := ρ₂ ^ B
  let z : ℚ_[2] := t * q ^ h
  have hq0 : q ≠ 0 := by dsimp [q]; positivity
  have hqn : ‖q‖ = (1 / 2 : ℝ) ^ d := by
    change ‖ρ₂ ^ d‖ = _
    rw [norm_pow, norm_base_two_thirds]
  have htn : ‖t‖ = (1 / 2 : ℝ) ^ B := by
    change ‖ρ₂ ^ B‖ = _
    rw [norm_pow, norm_base_two_thirds]
  have hzn : ‖z‖ = (1 / 2 : ℝ) ^ (B + d * h) := by
    change ‖t * q ^ h‖ = _
    rw [norm_mul, htn, norm_pow, hqn, ← pow_mul, ← pow_add]
  have hq1 : ‖q‖ < 1 := by
    rw [hqn]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hz0 : z ≠ 0 := by dsimp [z, t]; positivity
  have hz1 : ‖z‖ ≤ 1 := by rw [hzn]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hc : ‖q‖ ^ m * ‖z‖ < 1 := by
    calc
      _ ≤ ‖q‖ ^ m * 1 := mul_le_mul_of_nonneg_left hz1 (by positivity)
      _ < _ := by rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) hq1 (by omega)
  have he : padeLinearForm q t m h a b =
      (b * (t ^ h * q ^ triangle h)) *
        (padeDenominator q z m * tschakaloff q z - padeNumerator q z m) := by
    have ht := tschakaloff_transport hq1 t h
    change tschakaloff q t - (∑ i ∈ range h, q ^ triangle i * t ^ i) =
      (t ^ h * q ^ triangle h) * tschakaloff q z at ht
    change a = b * tschakaloff q t at hab
    unfold padeLinearForm
    rw [hab, ← mul_sub, ht]
    ring
  change ‖padeLinearForm q t m h a b‖ = _
  rw [he, norm_mul, padic_pade_remainder_norm hq0 hq1 hz0 hc, remainderExponent_first]
  have hcast : (3 : ℤ) * triangle m = ((3 * triangle m : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, zpow_natCast]
  simp only [norm_mul, norm_pow, htn, hqn, hzn, ← pow_mul]
  rw [mul_assoc, ← pow_add, ← pow_add, ← pow_add]
  congr 2
  ring

end LinearFormNorm



section Irrationality

local notation "ρ" => (2 / 3 : ℚ)
local notation "ρ₂" => (2 / 3 : ℚ_[2])

private theorem exponent_specialize (s d B : ℕ) (hs : 0 < s) :
    d * ((2 * s) * (2 * s - 1)) + (B + d * s) * (2 * s) + B * s + d * triangle s =
      heightExponent s d B ∧
    d * (3 * triangle (2 * s) + triangle s + s * (2 * (2 * s))) + B * (s + 2 * (2 * s)) =
      valuationExponent s d B := by
  have h₁ : (2 * s) * (2 * s - 1) + 2 * s * s =
      13 * triangle s + 4 * s - triangle s := by
    have hh := triangle_twice s
    have hf : s * (s - 1) + s = s * s := by
      calc
        _ = s * ((s - 1) + 1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel hs]
    have hg : (2 * s) * (2 * s - 1) + 2 * s = 4 * (s * s) := by
      calc
        _ = (2 * s) * ((2 * s - 1) + 1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega)]; ring
    have h2 : 2 * s * s = 2 * (s * s) := by ring
    omega
  have hh : s * s = 2 * triangle s + s := by
    rw [triangle_twice]
    calc
      _ = s * ((s - 1) + 1) := by rw [Nat.sub_add_cancel hs]
      _ = _ := by ring
  have ht : triangle (2 * s) = 2 * triangle s + s * s := by
    rw [show 2 * s = s + s by omega, triangle_add]
    ring
  constructor
  · have he : (2 * s) * (2 * s - 1) + 2 * s * s + triangle s =
        13 * triangle s + 4 * s := by omega
    unfold heightExponent
    rw [← he]
    ring
  · unfold valuationExponent
    rw [ht]
    have he : 3 * (2 * triangle s + s * s) + triangle s + s * (2 * (2 * s)) =
        21 * triangle s + 7 * s := by
      calc
        _ = 7 * triangle s + 7 * (s * s) := by ring
        _ = _ := by rw [hh]; ring
    rw [he]
    ring

theorem pade_rational_height_constraint (s d B : ℕ) (hs : 0 < s) (hd : 0 < d)
    (a b : ℤ) (hb : b ≠ 0)
    (hab : (a : ℚ_[2]) = (b : ℚ_[2]) * tschakaloff (ρ₂ ^ d) (ρ₂ ^ B)) :
    (2 : ℚ) ^ valuationExponent s d B / (3 : ℚ) ^ heightExponent s d B ≤
      2 ^ (2 * s) * (|(a : ℚ)| + |(b : ℚ)| * (3 * s)) := by
  let R := padeLinearForm (ρ ^ d) (ρ ^ B) (2 * s) s (a : ℚ) b
  have he := exponent_specialize s d B hs
  obtain ⟨U, hU⟩ := padeLinearForm_clears (2 * s) s d B (by omega) a b
  rw [he.1] at hU
  change (3 : ℚ) ^ heightExponent s d B * R = (U : ℚ) at hU
  have hcast : (R : ℚ_[2]) = padeLinearForm (ρ₂ ^ d) (ρ₂ ^ B) (2 * s) s (a : ℚ_[2]) b := by
    unfold R
    calc
      ((padeLinearForm (ρ ^ d) (ρ ^ B) (2 * s) s (a : ℚ) b : ℚ) : ℚ_[2]) =
          padeLinearForm (((ρ ^ d : ℚ) : ℚ_[2])) (((ρ ^ B : ℚ) : ℚ_[2])) (2 * s) s
            (((a : ℚ) : ℚ_[2])) (((b : ℚ) : ℚ_[2])) :=
        cast_linearForm (K := ℚ_[2]) (ρ ^ d) (ρ ^ B) (a : ℚ) b (2 * s) s
      _ = padeLinearForm (ρ₂ ^ d) (ρ₂ ^ B) (2 * s) s (a : ℚ_[2]) b := by push_cast; rfl
  have hp := padic_padeLinearForm_norm (2 * s) s d B hd (by omega) hab
  rw [he.2] at hp
  have hRnorm : ‖(R : ℚ_[2])‖ = ‖(b : ℚ_[2])‖ * (1 / 2 : ℝ) ^ valuationExponent s d B :=
    hcast ▸ hp
  have heq := congrArg (fun x : ℚ => (x : ℚ_[2])) hU
  push_cast at heq
  have hUnorm : ‖(U : ℚ_[2])‖ = ‖(R : ℚ_[2])‖ := by
    rw [← heq, norm_mul, norm_pow, GA1.AdelicSubspace.norm_three_padic2, one_pow, one_mul]
  have hnz : U ≠ 0 := by
    intro huz
    have hbnz : (b : ℚ_[2]) ≠ 0 := by exact_mod_cast hb
    have hpos : 0 < ‖(b : ℚ_[2])‖ := norm_pos_iff.mpr hbnz
    rw [huz, Int.cast_zero, norm_zero, hRnorm] at hUnorm
    exact (ne_of_gt (by positivity : 0 < ‖(b : ℚ_[2])‖ * (1 / 2 : ℝ) ^ valuationExponent s d B)) hUnorm.symm
  have hdiv : (2 : ℚ) ^ valuationExponent s d B ≤ |(U : ℚ)| := by
    apply int_size_of_small_dyadic_norm hnz
    rw [hUnorm, hRnorm]
    exact mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _)
  have hbound : |R| ≤ 2 ^ (2 * s) * (|(a : ℚ)| + |(b : ℚ)| * (3 * s)) := by
    have h := abs_padeLinearForm_le (q := ρ ^ d) (t := ρ ^ B)
      (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (m := 2 * s) (h := s) (by omega) a b
    change |R| ≤ _ at h
    rwa [show (s : ℚ) + (2 * s : ℕ) = 3 * (s : ℚ) by push_cast; ring] at h
  apply (div_le_iff₀ (by positivity)).mpr
  rw [← hU, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℚ) ^ heightExponent s d B)] at hdiv
  have h3 : (0 : ℚ) ≤ (3 : ℚ) ^ heightExponent s d B := by positivity
  exact hdiv.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hbound h3)

end Irrationality



section HeightContradiction

local notation "ρ₂" => (2 / 3 : ℚ_[2])

private theorem sq_le_two_pow (s : ℕ) (hs : 4 ≤ s) :
    s * s ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ]
    have h : (s + 1) * (s + 1) ≤ s * s * 2 := by
      nlinarith [Nat.zero_le (s * (s - 4)), Nat.sub_add_cancel hs]
    exact h.trans (Nat.mul_le_mul_right _ ih)

private theorem height_gain_large {s d B : ℕ} (hs : 17 ≤ s) (hd : 0 < d) :
    (8 : ℚ) ^ s ≤ (2 : ℚ) ^ valuationExponent s d B / (3 : ℚ) ^ heightExponent s d B := by
  rw [height_gain_ratio]
  let c : ℚ := 2 ^ 21 / 3 ^ 13
  have hc : (1 : ℚ) ≤ c := by norm_num [c]
  have ht := triangle_twice s
  have h16 : 16 ≤ s - 1 := by omega
  have hh : 16 * s ≤ s * (s - 1) := by simpa [mul_comm] using Nat.mul_le_mul_left s h16
  have hf : 8 * s ≤ triangle s := by omega
  have hf' : 8 * s ≤ d * triangle s := hf.trans (Nat.le_mul_of_pos_left _ hd)
  have hc8 : (8 : ℚ) ≤ c ^ 8 := by norm_num [c]
  have hp₁ : (1 : ℚ) ≤ (2 ^ 7 / 3 ^ 4 : ℚ) ^ (d * s) := one_le_pow₀ (by norm_num)
  have hp₂ : (1 : ℚ) ≤ (32 / 27 : ℚ) ^ (B * s) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (c ^ 8) ^ s := by gcongr
    _ = c ^ (8 * s) := by rw [pow_mul]
    _ ≤ c ^ (d * triangle s) := pow_le_pow_right₀ hc hf'
    _ ≤ _ := by
      change _ ≤ c ^ (d * triangle s) * _ * _
      have hbase : 0 ≤ c ^ (d * triangle s) := by positivity
      have h₁ := mul_le_mul_of_nonneg_left hp₁ hbase
      have h₂ := mul_le_mul_of_nonneg_left hp₂
        (by positivity : 0 ≤ c ^ (d * triangle s) * (2 ^ 7 / 3 ^ 4 : ℚ) ^ (d * s))
      simpa only [mul_one] using h₁.trans (by simpa only [mul_one] using h₂)

theorem tschakaloff_two_thirds_no_integer_relation {d B : ℕ} (hd : 0 < d)
    (a b : ℤ) (hb : b ≠ 0) :
    (a : ℚ_[2]) ≠ (b : ℚ_[2]) * tschakaloff (ρ₂ ^ d) (ρ₂ ^ B) := by
  intro hab
  let s := a.natAbs + 3 * b.natAbs + 18
  have hs : 17 ≤ s := by dsimp [s]; omega
  have hpow : (s : ℚ) * s ≤ (2 : ℚ) ^ s := by
    exact_mod_cast sq_le_two_pow s (by omega)
  have hsmall : |(a : ℚ)| + |(b : ℚ)| * (3 * s) < (s : ℚ) * s := by
    have hsa : (s : ℚ) = |(a : ℚ)| + 3 * |(b : ℚ)| + 18 := by
      dsimp [s]
      push_cast
      simp
    have hs' : (1 : ℚ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have hn := mul_nonneg (abs_nonneg (a : ℚ)) (sub_nonneg.mpr hs')
    nlinarith
  have hhi := pade_rational_height_constraint s d B (by omega) hd a b hb hab
  have hlo := height_gain_large (B := B) hs hd
  have hor : (8 : ℚ) ^ s = (2 : ℚ) ^ (2 * s) * (2 : ℚ) ^ s := by
    rw [pow_mul, ← mul_pow]
    norm_num
  rw [hor] at hlo
  exact (not_le_of_gt (mul_lt_mul_of_pos_left (hsmall.trans_le hpow) (by positivity))) (hlo.trans hhi)

theorem tschakaloff_two_thirds_irrational {d B : ℕ} (hd : 0 < d) (y : ℚ) :
    (y : ℚ_[2]) ≠ tschakaloff (ρ₂ ^ d) (ρ₂ ^ B) := by
  intro he
  have hb : (y.den : ℤ) ≠ 0 := by exact_mod_cast y.den_nz
  apply tschakaloff_two_thirds_no_integer_relation hd y.num y.den hb
  rw [← he]
  have hh := Rat.num_divInt_den y
  rw [Rat.divInt_eq_div] at hh
  have hcast := congrArg (fun z : ℚ => (z : ℚ_[2])) hh
  push_cast at hcast ⊢
  exact (div_eq_iff (by exact_mod_cast y.den_nz)).mp hcast |>.trans (mul_comm _ _)

end HeightContradiction



section QuadraticPatterns

local notation "ρ₂" => (2 / 3 : ℚ_[2])

def quadraticIndex (c B d j : ℕ) : ℕ := c + B * j + d * triangle j

theorem quadraticIndex_strictMono (c B d : ℕ) (hB : 0 < B) :
    StrictMono (quadraticIndex c B d) := by
  apply strictMono_nat_of_lt_succ
  intro j
  unfold quadraticIndex
  rw [triangle_succ, Nat.mul_succ, Nat.mul_add]
  omega

private theorem weighted_digits_summable (δ : ℕ → ℕ) :
    Summable (fun n => (δ n : ℚ_[2]) * ρ₂ ^ n) := by
  have hbound (n : ℕ) : ‖(δ n : ℚ_[2]) * ρ₂ ^ n‖ ≤ (1 / 2 : ℝ) ^ n := by
    rw [norm_mul, norm_pow, norm_base_two_thirds]
    exact mul_le_of_le_one_left (by positivity) (GA1.AdelicSubspace.norm_natCast_le_one 2 (δ n))
  exact Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hbound

theorem periodic_digits_rational {π : ℕ → ℕ} {p : ℕ}
    (hp : 0 < p) (hper : ∀ n, π (n + p) = π n) :
    ∃ y : ℚ, HasSum (fun n => (π n : ℚ_[2]) * ρ₂ ^ n) (y : ℚ_[2]) := by
  let S : ℚ := ∑ n ∈ range p, (π n : ℚ) * (2 / 3 : ℚ) ^ n
  let y : ℚ := S / (1 - (2 / 3 : ℚ) ^ p)
  let f : ℕ → ℚ_[2] := fun n => (π n : ℚ_[2]) * ρ₂ ^ n
  have hf : Summable f := weighted_digits_summable π
  have hshift (n : ℕ) : f (n + p) = ρ₂ ^ p * f n := by
    dsimp [f]
    rw [hper, pow_add]
    ring
  have he := hf.sum_add_tsum_nat_add p
  simp_rw [hshift, tsum_mul_left] at he
  have hz : (1 : ℚ_[2]) - ρ₂ ^ p ≠ 0 := by
    have hn : ‖ρ₂ ^ p‖ < 1 := by
      rw [norm_pow, norm_base_two_thirds]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    intro he
    have hh : ρ₂ ^ p = 1 := (sub_eq_zero.mp he).symm
    rw [hh, norm_one] at hn
    exact lt_irrefl 1 hn
  refine ⟨y, ?_⟩
  convert hf.hasSum using 1
  change ((S / (1 - (2 / 3 : ℚ) ^ p) : ℚ) : ℚ_[2]) = _
  push_cast
  apply (div_eq_iff hz).mpr
  have hS : (S : ℚ_[2]) = ∑ n ∈ range p, f n := by
    unfold S f
    push_cast
    rfl
  rw [hS]
  linear_combination he

open Classical in
/-- The signed copy of coefficient ε(i) at offset i from each quadratic index. -/
noncomputable def quadraticDefect (c B d L : ℕ) (ε : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range L, Function.extend (fun j => quadraticIndex c B d j + i) (fun _ => ε i) 0 n

private theorem quadraticDefect_offset (c B d i : ℕ) (hB : 0 < B) (hd : 0 < d) (e : ℤ) :
    HasSum (fun n =>
        (Function.extend (fun j => quadraticIndex c B d j + i) (fun _ => e) 0 n : ℤ) *
          ρ₂ ^ n)
      (((e : ℚ_[2]) * ρ₂ ^ (c + i)) * tschakaloff (ρ₂ ^ d) (ρ₂ ^ B)) := by
  let pos : ℕ → ℕ := fun j => quadraticIndex c B d j + i
  have hp : Function.Injective pos := by
    intro x y h
    apply (quadraticIndex_strictMono c B d hB).injective
    exact Nat.add_right_cancel h
  have hq : ‖ρ₂ ^ d‖ < 1 := by
    rw [norm_pow, norm_base_two_thirds]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hmodel := ((tschakaloff_summable hq (ρ₂ ^ B)).hasSum.mul_left
    ((e : ℚ_[2]) * ρ₂ ^ (c + i)))
  have hmodel' : HasSum (fun j : ℕ => (e : ℚ_[2]) * ρ₂ ^ pos j)
      (((e : ℚ_[2]) * ρ₂ ^ (c + i)) * tschakaloff (ρ₂ ^ d) (ρ₂ ^ B)) := by
    convert hmodel using 1
    · funext j
      have hx : pos j = (c + i) + d * triangle j + B * j := by dsimp [pos, quadraticIndex]; omega
      rw [hx, pow_add, pow_add, pow_mul, pow_mul]
      ring
    · rfl
  have hext := (hasSum_extend_zero hp).mpr hmodel'
  convert hext using 1
  funext n
  by_cases hn : n ∈ Set.range pos
  · obtain ⟨j, rfl⟩ := hn
    rw [hp.extend_apply, hp.extend_apply]
  · rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn]
    simp

end QuadraticPatterns



section Exclusion

local notation "ρ" => (2 / 3 : ℚ)
local notation "ρ₂" => (2 / 3 : ℚ_[2])

private theorem signed_block_nonzero {L : ℕ} {ε : ℕ → ℤ}
    (hε : ∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1)
    (hne : ∃ j < L, ε j ≠ 0) :
    (∑ j ∈ range L, (ε j : ℚ) * ρ ^ j) ≠ 0 := by
  have ht : ∃ j ∈ Ico 0 L, ε j ≠ 0 := by
    obtain ⟨j, hj, hz⟩ := hne
    exact ⟨j, mem_Ico.mpr ⟨Nat.zero_le _, hj⟩, hz⟩
  have hn := GA1.Mahler32AnnihilatorAndSubspace.mahler32_defect_sum_nonzero_2adic hε ht
  rw [Nat.Ico_zero_eq_range] at hn
  have hscale : (3 : ℚ) ^ (L - 1) * ∑ j ∈ range L, (ε j : ℚ) * ρ ^ j =
      ((∑ j ∈ range L, ε j * (2 : ℤ) ^ j * (3 : ℤ) ^ (L - 1 - j) : ℤ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have he := mem_range.mp hj
    have hx : L - 1 = (L - 1 - j) + j := by omega
    rw [hx, pow_add, div_pow]
    have hz : (3 : ℚ) ^ j ≠ 0 := by positivity
    field_simp
    simp only [Nat.add_sub_cancel_right]
    ring
  intro hh
  rw [hh, mul_zero] at hscale
  exact hn (by exact_mod_cast hscale.symm)

/-- The complete exclusion of fixed signed quadratic defect blocks over a periodic background. -/
theorem quadratic_defect_exclusion {g δ π : ℕ → ℕ} {c B d L p : ℕ} {ε : ℕ → ℤ}
    (hstep : ∀ n, 2 * g (n + 1) = 3 * g n + δ n)
    (hp : 0 < p) (hper : ∀ n, π (n + p) = π n)
    (hB : 0 < B) (hd : 0 < d)
    (hε : ∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1)
    (hne : ∃ j < L, ε j ≠ 0)
    (hdef : ∀ n, (δ n : ℤ) - π n = quadraticDefect c B d L ε n) : False := by
  let F := tschakaloff (ρ₂ ^ d) (ρ₂ ^ B)
  let C : ℚ := ρ ^ c * ∑ i ∈ range L, (ε i : ℚ) * ρ ^ i
  have hC : C ≠ 0 := mul_ne_zero (by positivity) (signed_block_nonzero hε hne)
  obtain ⟨Y, hY⟩ := periodic_digits_rational hp hper
  have hδsum : HasSum (fun n => (δ n : ℚ_[2]) * ρ₂ ^ n) (-(3 : ℚ_[2]) * g 0) := by
    have hs := (GA1.Mahler32BiLocal.mahler32_padic_cantor hstep).mul_left (3 : ℚ_[2])
    convert hs using 1
    · funext n
      ring
    · ring
  have hactual := hδsum.sub hY
  have hmodel :
      HasSum (fun n => (quadraticDefect c B d L ε n : ℚ_[2]) * ρ₂ ^ n) ((C : ℚ_[2]) * F) := by
    let terms := fun (i n : ℕ) =>
      (Function.extend (fun j => quadraticIndex c B d j + i) (fun _ => ε i) 0 n : ℤ) * ρ₂ ^ n
    let values := fun i : ℕ => ((ε i : ℚ_[2]) * ρ₂ ^ (c + i)) * F
    have hf (s : Finset ℕ) : HasSum (fun n => ∑ i ∈ s, terms i n) (∑ i ∈ s, values i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simpa only [Finset.sum_insert hi] using (quadraticDefect_offset c B d i hB hd (ε i)).add ih
    have hh := hf (range L)
    convert hh using 1
    · funext n
      simp only [quadraticDefect, terms, Int.cast_sum, Finset.sum_mul]
    · dsimp [C, values]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]
      ring
  have hs : (-(3 : ℚ_[2]) * g 0 - (Y : ℚ_[2])) = (C : ℚ_[2]) * F := by
    apply HasSum.unique _ hmodel
    convert hactual using 1
    funext n
    rw [← hdef]
    push_cast
    ring
  apply tschakaloff_two_thirds_irrational (B := B) hd ((-(3 : ℚ) * g 0 - Y) / C)
  push_cast
  apply (div_eq_iff (by exact_mod_cast hC)).mpr
  change _ = F * (C : ℚ_[2])
  linear_combination hs

end Exclusion



/-- The original sparse-square benchmark, stated directly as local irrationality. -/
theorem sparse_square_value_irrational (y : ℚ) :
    (y : ℚ_[2]) ≠ -(1 / 3 : ℚ_[2]) * ∑' j : ℕ, (2 / 3 : ℚ_[2]) ^ ((j + 3) ^ 2) := by
  let r : ℚ_[2] := 2 / 3
  let C : ℚ := -(1 / 3 : ℚ) * (2 / 3 : ℚ) ^ 9
  have hC : C ≠ 0 := by norm_num [C]
  have hx (j : ℕ) : (j + 3) ^ 2 = 9 + 2 * triangle j + 7 * j := by
    have hh : 2 * triangle j + j = j * j := by
      rw [triangle_twice]
      cases j with
      | zero => simp
      | succ j =>
        rw [Nat.add_sub_cancel]
        ring
    calc
      _ = 9 + j * j + 6 * j := by ring
      _ = _ := by rw [← hh]; ring
  have hr : (∑' j : ℕ, r ^ ((j + 3) ^ 2)) = r ^ 9 * tschakaloff (r ^ 2) (r ^ 7) := by
    unfold tschakaloff
    simp_rw [hx, pow_add, pow_mul]
    rw [← tsum_mul_left]
    congr 1
    funext j
    ring
  intro he
  apply tschakaloff_two_thirds_irrational (d := 2) (B := 7) (by decide) (y / C)
  push_cast
  apply (div_eq_iff (by exact_mod_cast hC)).mpr
  change (y : ℚ_[2]) = tschakaloff (r ^ 2) (r ^ 7) * (C : ℚ_[2])
  change (y : ℚ_[2]) = -(1 / 3 : ℚ_[2]) * ∑' j : ℕ, r ^ ((j + 3) ^ 2) at he
  rw [he, hr]
  dsimp [C, r]
  push_cast
  ring

end GA1.Mahler32QuadraticDefects
