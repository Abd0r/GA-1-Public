import GA1.Mahler32QuadraticDefects

namespace GA1.Mahler32VariableMotifs

open Finset Filter
open scoped Topology
open GA1.Mahler32QuadraticDefects

local notation "ρ" => (2 / 3 : ℚ)
local notation "ρ₂" => (2 / 3 : ℚ_[2])

def duration (D E : ℕ) (b : Bool) : ℕ := if b then E else D

def clock (D E : ℕ) (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => clock D E b n + duration D E (b n)

def fixedOffset (D A : ℕ) : ℚ := (A : ℚ) / ((3 : ℚ) ^ D - (2 : ℚ) ^ D)

def defectWeight (D E A₀ A₁ : ℕ) : ℚ :=
  ((A₁ : ℚ) - ((3 : ℚ) ^ E - (2 : ℚ) ^ E) * fixedOffset D A₀) / (3 : ℚ) ^ E

private theorem offset_mul (D A : ℕ) (hD : 0 < D) :
    ((3 : ℚ) ^ D - (2 : ℚ) ^ D) * fixedOffset D A = A := by
  have hh : (2 : ℚ) ^ D < (3 : ℚ) ^ D :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  unfold fixedOffset
  field_simp [sub_ne_zero.mpr hh.ne']

private theorem rational_scaled_step {G G' L A : ℕ} (z : ℚ)
    (hstep : 2 ^ L * G' = 3 ^ L * G + A) :
    ρ ^ L * ((G' : ℚ) + z) =
      (G : ℚ) + z + ((A : ℚ) - ((3 : ℚ) ^ L - (2 : ℚ) ^ L) * z) / (3 : ℚ) ^ L := by
  have hq : (2 : ℚ) ^ L * (G' : ℚ) = (3 : ℚ) ^ L * (G : ℚ) + A := by
    exact_mod_cast hstep
  rw [div_pow]
  field_simp
  nlinarith

private theorem norm_r : ‖ρ₂‖ = (1 / 2 : ℝ) := by
  rw [norm_div, GA1.AdelicSubspace.norm_two_padic2, GA1.AdelicSubspace.norm_three_padic2]
  norm_num

private theorem clock_ge (D E : ℕ) (b : ℕ → Bool) (hD : 0 < D) (hE : 0 < E) (n : ℕ) :
    n ≤ clock D E b n := by
  induction n with
  | zero => simp [clock]
  | succ n ih =>
    rw [clock, duration]
    cases b n <;> simp_all <;> omega

/-- Removing the affine offset of the ordinary motif isolates the exceptional clock. -/
theorem exceptional_clock_sum {D E A₀ A₁ : ℕ} {b : ℕ → Bool} {G : ℕ → ℕ}
    (hD : 0 < D) (hE : 0 < E) (hw : defectWeight D E A₀ A₁ ≠ 0)
    (hstep : ∀ n, 2 ^ duration D E (b n) * G (n + 1) =
      3 ^ duration D E (b n) * G n + (if b n then A₁ else A₀)) :
    HasSum (fun n => if b n then ρ₂ ^ clock D E b n else 0)
      (((-((G 0 : ℚ) + fixedOffset D A₀) / defectWeight D E A₀ A₁ : ℚ)) : ℚ_[2]) := by
  let z := fixedOffset D A₀
  let w := defectWeight D E A₀ A₁
  let f : ℕ → ℚ_[2] := fun n => if b n then ρ₂ ^ clock D E b n else 0
  let u : ℕ → ℚ_[2] := fun n => ρ₂ ^ clock D E b n * ((G n : ℚ_[2]) + (z : ℚ_[2]))
  have hw' : (w : ℚ_[2]) ≠ 0 := by exact_mod_cast hw
  have hstep' (n : ℕ) : u (n + 1) = u n + (w : ℚ_[2]) * f n := by
    have hreal := hstep n
    cases hb : b n with
    | false =>
      simp only [hb, duration, Bool.false_eq_true, ite_false] at hreal
      have hh := rational_scaled_step z hreal
      have hz : ((3 : ℚ) ^ D - (2 : ℚ) ^ D) * z = A₀ := offset_mul D A₀ hD
      rw [hz, sub_self, zero_div, add_zero] at hh
      have hh' := congrArg (fun x : ℚ => (x : ℚ_[2])) hh
      push_cast at hh'
      simp only [u, f, clock, duration, hb, Bool.false_eq_true, ite_false, mul_zero, add_zero]
      rw [pow_add, mul_assoc, hh']
    | true =>
      simp only [hb, duration, ite_true] at hreal
      have hh := rational_scaled_step z hreal
      change ρ ^ E * ((G (n + 1) : ℚ) + z) = (G n : ℚ) + z + w at hh
      have hh' := congrArg (fun x : ℚ => (x : ℚ_[2])) hh
      push_cast at hh'
      simp only [u, f, clock, duration, hb, ite_true]
      rw [pow_add, mul_assoc, hh', mul_add]
      ring
  have hprefix (n : ℕ) : (∑ j ∈ range n, f j) = (u n - u 0) / (w : ℚ_[2]) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, hstep']
      field_simp
      ring
  have hu : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C : ℝ := max 1 ‖(z : ℚ_[2])‖
    have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
    have hbound (n : ℕ) : ‖u n‖ ≤ (1 / 2 : ℝ) ^ n * C := by
      have hsum : ‖(G n : ℚ_[2]) + (z : ℚ_[2])‖ ≤ C :=
        (Padic.nonarchimedean _ _).trans
          (max_le_max (GA1.AdelicSubspace.norm_natCast_le_one 2 (G n)) le_rfl)
      have he := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (clock_ge D E b hD hE n)
      simpa only [u, norm_mul, norm_pow, norm_r] using
        mul_le_mul he hsum (norm_nonneg _) (by positivity : (0 : ℝ) ≤ (1 / 2) ^ n)
    refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const C
  change HasSum f _
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · simp_rw [hprefix]
    have v : Tendsto (fun n => (u n - u 0) / (w : ℚ_[2])) atTop
        (𝓝 ((0 - u 0) / (w : ℚ_[2]))) :=
      (hu.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => u 0) atTop (𝓝 (u 0)))).div_const _
    simpa only [u, clock, pow_zero, one_mul, zero_sub, Rat.cast_div, Rat.cast_neg,
      Rat.cast_add, Rat.cast_natCast, z, w] using v
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
    dsimp [f]
    split_ifs
    · rw [norm_pow, norm_r]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (clock_ge D E b hD hE n)
    · simp


def exceptionCount (b : ℕ → Bool) (n : ℕ) : ℕ :=
  ((range n).filter fun k => b k = true).card

private theorem clock_count (D E : ℕ) (b : ℕ → Bool) (n : ℕ) :
    clock D E b n + D * exceptionCount b n = D * n + E * exceptionCount b n := by
  induction n with
  | zero => simp [clock, exceptionCount]
  | succ n ih =>
    cases hb : b n <;>
      simp [clock, duration, exceptionCount, range_add_one, filter_insert,
        hb, Nat.mul_succ] at * <;> omega

private theorem quadratic_count {b : ℕ → Bool} {c B d : ℕ} (hB : 0 < B)
    (hpattern : ∀ n, b n = true ↔ ∃ j, quadraticIndex c B d j = n) (j : ℕ) :
    exceptionCount b (quadraticIndex c B d j) = j := by
  let u := quadraticIndex c B d
  have hu : StrictMono u := quadraticIndex_strictMono c B d hB
  have heq : ((range (u j)).filter fun n => b n = true) = (range j).image u := by
    ext n
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hlt, hb⟩
      obtain ⟨k, hk⟩ := (hpattern n).mp hb
      change u k = n at hk
      exact ⟨k, hu.lt_iff_lt.mp (hk ▸ hlt), hk⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hu hk, (hpattern (u k)).mpr ⟨k, rfl⟩⟩
  change ((range (u j)).filter fun n => b n = true).card = j
  rw [heq, card_image_of_injective _ hu.injective, card_range]

theorem quadratic_exception_clock {b : ℕ → Bool} {D E c B d : ℕ} (hB : 0 < B)
    (hpattern : ∀ n, b n = true ↔ ∃ j, quadraticIndex c B d j = n) (j : ℕ) :
    clock D E b (quadraticIndex c B d j) =
      quadraticIndex (D * c) (D * (B - 1) + E) (D * d) j := by
  have hh := clock_count D E b (quadraticIndex c B d j)
  rw [quadratic_count hB hpattern] at hh
  have hB' : B = B - 1 + 1 := by omega
  have hpoly : D * quadraticIndex c B d j + E * j =
      quadraticIndex (D * c) (D * (B - 1) + E) (D * d) j + D * j := by
    unfold quadraticIndex
    conv_lhs => rw [hB']
    ring
  rw [hpoly] at hh
  exact Nat.add_right_cancel hh

/-- Aperiodic switches at quadratic motif indices cannot have an integer lift. -/
theorem quadratic_motif_exception_exclusion {D E A₀ A₁ c B d : ℕ} {b : ℕ → Bool}
    {G : ℕ → ℕ} (hD : 0 < D) (hE : 0 < E) (hB : 0 < B) (hd : 0 < d)
    (hw : defectWeight D E A₀ A₁ ≠ 0)
    (hpattern : ∀ n, b n = true ↔ ∃ j, quadraticIndex c B d j = n)
    (hstep : ∀ n, 2 ^ duration D E (b n) * G (n + 1) =
      3 ^ duration D E (b n) * G n + (if b n then A₁ else A₀)) : False := by
  let u := quadraticIndex c B d
  let f : ℕ → ℚ_[2] := fun n => if b n then ρ₂ ^ clock D E b n else 0
  let y : ℚ := -((G 0 : ℚ) + fixedOffset D A₀) / defectWeight D E A₀ A₁
  let T := tschakaloff (ρ₂ ^ (D * d)) (ρ₂ ^ (D * (B - 1) + E))
  have hu : Function.Injective u := (quadraticIndex_strictMono c B d hB).injective
  have hzero : ∀ n ∉ Set.range u, f n = 0 := by
    intro n hn
    have hb : b n ≠ true := fun he => hn ((hpattern n).mp he)
    simp [f, hb]
  have hsum : HasSum (f ∘ u) (y : ℚ_[2]) :=
    (hu.hasSum_iff hzero).mpr (exceptional_clock_sum hD hE hw hstep)
  have hmodel : HasSum (f ∘ u) (ρ₂ ^ (D * c) * T) := by
    have hq : ‖ρ₂ ^ (D * d)‖ < 1 := by
      rw [norm_pow, norm_r]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (Nat.mul_pos hD hd))
    apply ((tschakaloff_summable hq (ρ₂ ^ (D * (B - 1) + E))).hasSum.mul_left
      (ρ₂ ^ (D * c))).congr_fun
    intro j
    have hj : b (u j) = true := (hpattern _).mpr ⟨j, rfl⟩
    simp only [Function.comp_apply, f, hj, ite_true]
    change ρ₂ ^ clock D E b (quadraticIndex c B d j) = _
    rw [quadratic_exception_clock hB hpattern]
    unfold quadraticIndex
    simp only [pow_add, pow_mul]
    ring
  have he := hsum.unique hmodel
  have hn : (ρ ^ (D * c) : ℚ) ≠ 0 := by positivity
  have hn₂ : (ρ₂ ^ (D * c) : ℚ_[2]) ≠ 0 := by positivity
  apply tschakaloff_two_thirds_irrational
    (B := D * (B - 1) + E) (Nat.mul_pos hD hd) (y / ρ ^ (D * c))
  push_cast
  apply (div_eq_iff hn₂).mpr
  change _ = T * _
  rw [mul_comm]
  exact he


private theorem shock_block {g δ : ℕ → ℕ} (hstep : ∀ n, 2 * g (n + 1) = 3 * g n + δ n)
    (t L : ℕ) (hone : δ t = 1) (hzero : ∀ j < L, δ (t + (j + 1)) = 0) :
    2 ^ (L + 1) * g (t + (L + 1)) = 3 ^ (L + 1) * g t + 3 ^ L := by
  induction L with
  | zero =>
    simpa [hone] using hstep t
  | succ L ih =>
    have hi := ih fun j hj => hzero j (by omega)
    have hz := hstep (t + (L + 1))
    rw [hzero L (by omega), add_zero] at hz
    rw [Nat.add_assoc t (L + 1) 1] at hz
    calc
      2 ^ (L + 1 + 1) * g (t + (L + 1 + 1)) =
          2 ^ (L + 1) * (2 * g (t + (L + 1 + 1))) := by rw [pow_succ]; ring
      _ = 3 * (2 ^ (L + 1) * g (t + (L + 1))) := by rw [hz]; ring
      _ = _ := by rw [hi, pow_succ 3 (L + 1), pow_succ 3 L]; ring

/-- Partial Benchmark B exclusion, for quadratic positions of either gap type. -/
theorem benchmarkB_quadratic_switch_exclusion {g δ pos : ℕ → ℕ} {b : ℕ → Bool}
    {D E c B d : ℕ} (hDE : (D = 3 ∧ E = 4) ∨ (D = 4 ∧ E = 3))
    (hB : 0 < B) (hd : 0 < d)
    (hstep : ∀ n, 2 * g (n + 1) = 3 * g n + δ n)
    (hpos : ∀ n, pos (n + 1) = pos n + duration D E (b n))
    (hone : ∀ n, δ (pos n) = 1)
    (hzero : ∀ n j, 0 < j → j < duration D E (b n) → δ (pos n + j) = 0)
    (hpattern : ∀ n, b n = true ↔ ∃ j, quadraticIndex c B d j = n) : False := by
  have hD : 0 < D := by rcases hDE with h | h <;> omega
  have hE : 0 < E := by rcases hDE with h | h <;> omega
  have hw : defectWeight D E (3 ^ (D - 1)) (3 ^ (E - 1)) ≠ 0 := by
    rcases hDE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [defectWeight, fixedOffset]
  apply quadratic_motif_exception_exclusion (G := fun n => g (pos n)) hD hE hB hd hw hpattern
  intro n
  let L := duration D E (b n)
  have hL : 0 < L := by dsimp [L, duration]; split <;> assumption
  have hL' : L - 1 + 1 = L := Nat.sub_add_cancel hL
  have hh := shock_block hstep (pos n) (L - 1) (hone n)
    (fun j hj => hzero n (j + 1) (by omega) (by change j + 1 < L; omega))
  rw [hL', ← hpos n] at hh
  have hA : 3 ^ (L - 1) = (if b n then 3 ^ (E - 1) else 3 ^ (D - 1)) := by
    simp only [L, duration]
    split <;> rfl
  rwa [hA] at hh

end GA1.Mahler32VariableMotifs
