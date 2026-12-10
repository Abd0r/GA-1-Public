import GA1.Mahler32GlobalRigidity

namespace GA1.Mahler32LimitBands

/-- The invariant shock-value interval for gap codes in `{3,4}`. -/
theorem shock_interval {d : ℕ → ℕ} {x : ℕ → ℝ}
    (gaps : ∀ i, d i = 3 ∨ d i = 4)
    (bounds : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / 2)
    (step : ∀ i, x i = 1 / 3 + (2 / 3 : ℝ) ^ d i * x (i + 1)) :
    ∀ i, 27 / 65 ≤ x i ∧ x i ≤ 9 / 19 := by
  let S := sSup (Set.range x)
  let I := sInf (Set.range x)
  have hS : BddAbove (Set.range x) := ⟨1 / 2, by rintro _ ⟨i, rfl⟩; exact (bounds i).2⟩
  have hI : BddBelow (Set.range x) := ⟨0, by rintro _ ⟨i, rfl⟩; exact (bounds i).1⟩
  have leS (i : ℕ) : x i ≤ S := le_csSup hS ⟨i, rfl⟩
  have Ile (i : ℕ) : I ≤ x i := csInf_le hI ⟨i, rfl⟩
  have hSi : S ≤ 1 / 3 + (8 / 27 : ℝ) * S := by
    refine csSup_le (Set.range_nonempty x) ?_
    rintro _ ⟨i, rfl⟩
    have hs := step i
    rcases gaps i with h | h <;> rw [h] at hs <;> norm_num at hs <;>
      linarith [(bounds (i + 1)).1, leS (i + 1)]
  have hIi : 1 / 3 + (16 / 81 : ℝ) * I ≤ I := by
    refine le_csInf (Set.range_nonempty x) ?_
    rintro _ ⟨i, rfl⟩
    have hs := step i
    rcases gaps i with h | h <;> rw [h] at hs <;> norm_num at hs <;>
      linarith [(bounds (i + 1)).1, Ile (i + 1)]
  intro i
  constructor <;> linarith [Ile i, leS i]

/-- A run of gap 3 multiplies the shock deficit by one power of (8/27) per gap. -/
theorem deficit_run {d : ℕ → ℕ} {x : ℕ → ℝ}
    (step : ∀ i, x i = 1 / 3 + (2 / 3 : ℝ) ^ d i * x (i + 1))
    {i k : ℕ} (run : ∀ j < k, d (i + j) = 3) :
    9 / 19 - x i = (8 / 27 : ℝ) ^ k * (9 / 19 - x (i + k)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hi : d i = 3 := by simpa using run 0 (by omega)
    have hn : ∀ j < k, d (i + 1 + j) = 3 := by
      intro j hj
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using run (j + 1) (by omega)
    have ht := ih hn
    have hs := step i
    rw [hi] at hs
    norm_num at hs
    rw [pow_succ, show i + (k + 1) = i + 1 + k by omega]
    linarith only [hs, congrArg ((8 / 27 : ℝ) * ·) ht]

/-- A terminating gap 4 gives a nonzero deficit whose band separates adjacent run lengths. -/
theorem deficit_band {d : ℕ → ℕ} {x : ℕ → ℝ}
    (bounds : ∀ i, 27 / 65 ≤ x i ∧ x i ≤ 9 / 19)
    (step : ∀ i, x i = 1 / 3 + (2 / 3 : ℝ) ^ d i * x (i + 1))
    {i k : ℕ} (run : ∀ j < k, d (i + j) = 3) (hit : d (i + k) = 4) :
    (8 / 27 : ℝ) ^ k * (8 / 171) ≤ 9 / 19 - x i ∧
      9 / 19 - x i ≤ (8 / 27 : ℝ) ^ k * (72 / 1235) := by
  rw [deficit_run step run]
  have hs := step (i + k)
  rw [hit] at hs
  norm_num at hs
  have hp : 0 ≤ (8 / 27 : ℝ) ^ k := by positivity
  constructor
  · apply mul_le_mul_of_nonneg_left _ hp
    linarith [(bounds (i + k + 1)).2]
  · apply mul_le_mul_of_nonneg_left _ hp
    linarith [(bounds (i + k)).1]

/-- The real shock value decides whether more than (K) gap-3 steps remain. -/
theorem deficit_threshold {d : ℕ → ℕ} {x : ℕ → ℝ}
    (bounds : ∀ i, 27 / 65 ≤ x i ∧ x i ≤ 9 / 19)
    (step : ∀ i, x i = 1 / 3 + (2 / 3 : ℝ) ^ d i * x (i + 1))
    {i k : ℕ} (run : ∀ j < k, d (i + j) = 3) (hit : d (i + k) = 4) (K : ℕ) :
    9 / 19 - x i < (8 / 27 : ℝ) ^ K * (8 / 171) ↔ K < k := by
  obtain ⟨hl, hu⟩ := deficit_band bounds step run hit
  constructor
  · intro h
    by_contra! hk
    have hpow : (8 / 27 : ℝ) ^ K ≤ (8 / 27 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hle := mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 8 / 171)
    linarith
  · intro hk
    have hpow : (8 / 27 : ℝ) ^ k ≤ (8 / 27 : ℝ) ^ (K + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hle := mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 72 / 1235)
    have hlt : (8 / 27 : ℝ) ^ (K + 1) * (72 / 1235) <
        (8 / 27 : ℝ) ^ K * (8 / 171) := by
      rw [pow_succ, mul_assoc]
      exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)
    exact hu.trans_lt (hle.trans_lt hlt)


private def shifted (G : ℕ → ℕ) (i : ℕ) : ℕ := 19 * G i + 9

private theorem shifted_step {G d : ℕ → ℕ}
    (step : ∀ i, 2 ^ d i * G (i + 1) = 3 ^ d i * G i + 3 ^ (d i - 1)) (i : ℕ) :
    (d i = 3 → 8 * shifted G (i + 1) = 27 * shifted G i) ∧
      (d i = 4 → 16 * shifted G (i + 1) + 72 = 81 * shifted G i) := by
  constructor <;> intro hd <;> have hs := step i <;>
    rw [hd] at hs <;> norm_num at hs <;> dsimp [shifted] <;> omega

/-- An exceptional gap-4 state, after at least one shock transition, has exactly
three factors of 2 in its shifted state, and is divisible by 9. -/
theorem exceptional_state_core {G d : ℕ → ℕ}
    (gap : ∀ i, d i = 3 ∨ d i = 4)
    (step : ∀ i, 2 ^ d i * G (i + 1) = 3 ^ d i * G i + 3 ^ (d i - 1))
    {i : ℕ} (hi : d (i + 1) = 4) :
    ∃ V, 19 * G (i + 1) + 9 = 72 * V ∧ V % 2 = 1 := by
  have hpre := step i
  have h9 : 9 ∣ shifted G (i + 1) := by
    rcases gap i with h | h <;> rw [h] at hpre <;> norm_num at hpre <;>
      rw [Nat.dvd_iff_mod_eq_zero] <;> dsimp [shifted] <;> omega
  have hs := (shifted_step step (i + 1)).2 hi
  have h8 : 8 ∣ shifted G (i + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hprod : 72 ∣ shifted G (i + 1) :=
    (by decide : Nat.Coprime 8 9).mul_dvd_of_dvd_of_dvd h8 h9
  obtain ⟨V, hV⟩ := hprod
  exact ⟨V, hV, by omega⟩

private theorem shifted_run {G d : ℕ → ℕ}
    (step : ∀ i, 2 ^ d i * G (i + 1) = 3 ^ d i * G i + 3 ^ (d i - 1))
    {i k : ℕ} (run : ∀ j < k, d (i + j) = 3) :
    8 ^ k * shifted G (i + k) = 27 ^ k * shifted G i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := ih (fun j hj => run j (by omega))
    have hs := (shifted_step step (i + k)).1 (run k (by omega))
    rw [pow_succ, pow_succ, ← Nat.add_assoc, mul_assoc, hs]
    calc
      _ = 27 * (8 ^ k * shifted G (i + k)) := by ring
      _ = _ := by rw [ht]; ring

/-- Renormalization across one exceptional gap and a variable length run of
gap 3, with the forced ternary power divided out at the next exceptional state. -/
theorem exceptional_return {G d : ℕ → ℕ}
    (step : ∀ i, 2 ^ d i * G (i + 1) = 3 ^ d i * G i + 3 ^ (d i - 1))
    {i k V W : ℕ} (hit : d i = 4)
    (run : ∀ j < k, d (i + 1 + j) = 3)
    (hV : 19 * G i + 9 = 72 * V) (hW : 19 * G (i + 1 + k) + 9 = 72 * W) :
    ∃ U, W = (27 : ℕ) ^ k * U ∧ ¬ (3 ∣ U) ∧
      16 * (8 : ℕ) ^ k * U + 1 = 81 * V := by
  have hp := (shifted_step step i).2 hit
  have hr := shifted_run step run
  change shifted G i = 72 * V at hV
  change shifted G (i + 1 + k) = 72 * W at hW
  rw [hV] at hp
  rw [hW] at hr
  have he : 16 * 8 ^ k * W + 27 ^ k = 81 * 27 ^ k * V := by
    zify at hp hr ⊢
    apply mul_left_cancel₀ (show (72 : ℤ) ≠ 0 by decide)
    linear_combination (27 : ℤ) ^ k * hp + 16 * hr
  have hd : (27 : ℕ) ^ k ∣ (16 * 8 ^ k) * W := by
    have h₁ : (27 : ℕ) ^ k ∣ (16 * 8 ^ k) * W + 27 ^ k := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact (Nat.dvd_add_iff_left dvd_rfl).mpr h₁
  have hc₁ : Nat.Coprime ((27 : ℕ) ^ k) 16 :=
    (by decide : Nat.Coprime 27 16).pow_left _
  have hc₂ : Nat.Coprime ((27 : ℕ) ^ k) ((8 : ℕ) ^ k) :=
    (by decide : Nat.Coprime 27 8).pow _ _
  obtain ⟨U, hU⟩ := (hc₁.mul_right hc₂).dvd_of_dvd_mul_left hd
  have heq : 16 * 8 ^ k * U + 1 = 81 * V := by
    rw [hU] at he
    apply Nat.mul_left_cancel (n := 27 ^ k) (by positivity)
    calc
      _ = 16 * 8 ^ k * (27 ^ k * U) + 27 ^ k := by ring
      _ = _ := by rw [he]; ring
  refine ⟨U, hU, ?_, heq⟩
  rintro ⟨u, rfl⟩
  have hn : 81 * V = 3 * (27 * V) := by ring
  rw [hn] at heq
  have heq' : 3 * (16 * 8 ^ k * u) + 1 = 3 * (27 * V) := by
    rw [← heq]; ring
  omega


open Filter Topology in
/-- Convergence to the all-gap-3 shock value is equivalent to an unbounded
eventual distance to the next gap 4 along the sampled cuts. -/
theorem tendsto_shock_top_iff {d : ℕ → ℕ} {x : ℕ → ℝ} {i k : ℕ → ℕ}
    (bounds : ∀ j, 27 / 65 ≤ x j ∧ x j ≤ 9 / 19)
    (step : ∀ j, x j = 1 / 3 + (2 / 3 : ℝ) ^ d j * x (j + 1))
    (run : ∀ n j, j < k n → d (i n + j) = 3)
    (hit : ∀ n, d (i n + k n) = 4) :
    Tendsto (fun n => x (i n)) atTop (𝓝 (9 / 19)) ↔ Tendsto k atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.2 fun K => ?_
    have hp : 0 < (8 / 27 : ℝ) ^ K * (8 / 171) := by positivity
    have he : ∀ᶠ n in atTop, 9 / 19 - (8 / 27 : ℝ) ^ K * (8 / 171) < x (i n) :=
      (tendsto_order.1 h).1 _ (by linarith)
    filter_upwards [he] with n hn
    exact (deficit_threshold bounds step (run n) (hit n) K).mp (by linarith) |>.le
  · intro h
    have hp : Tendsto (fun n : ℕ => (8 / 27 : ℝ) ^ n * (72 / 1235)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 8 / 27) (by norm_num : (8 / 27 : ℝ) < 1)).mul_const
          (72 / 1235 : ℝ)
    have hz := squeeze_zero
      (fun n => sub_nonneg.mpr (bounds (i n)).2)
      (fun n => (deficit_band bounds step (run n) (hit n)).2) (hp.comp h)
    have ht : Tendsto (fun n => (9 / 19 : ℝ) - (9 / 19 - x (i n))) atTop
        (𝓝 ((9 / 19 : ℝ) - 0)) := tendsto_const_nhds.sub hz
    simpa using ht

/-- Express the return in consecutive core coordinates. -/
theorem exceptional_core_recurrence {G d : ℕ → ℕ}
    (step : ∀ i, 2 ^ d i * G (i + 1) = 3 ^ d i * G i + 3 ^ (d i - 1))
    {i j k U W : ℕ} (hit : d i = 4)
    (run : ∀ s < k, d (i + 1 + s) = 3)
    (hU : 19 * G i + 9 = 72 * (27 ^ j * U))
    (hW : 19 * G (i + 1 + k) + 9 = 72 * W) :
    ∃ U', W = 27 ^ k * U' ∧ ¬ (3 ∣ U') ∧
      2 ^ (3 * k + 4) * U' + 1 = 3 ^ (3 * j + 4) * U := by
  obtain ⟨U', hU', hprime, he⟩ := exceptional_return step hit run hU hW
  refine ⟨U', hU', hprime, ?_⟩
  rw [pow_add, pow_add, pow_mul, pow_mul]
  norm_num at *
  simpa [mul_comm, mul_left_comm, mul_assoc] using he

/-- The additive unit forces adjacent cores to be coprime. -/
theorem adjacent_cores_coprime {p q U V : ℕ}
    (step : 2 ^ p * V + 1 = 3 ^ q * U) : Nat.Coprime U V := by
  let g := Nat.gcd U V
  have hl : g ∣ 2 ^ p * V := dvd_mul_of_dvd_right (Nat.gcd_dvd_right U V) _
  have hr : g ∣ 3 ^ q * U := dvd_mul_of_dvd_right (Nat.gcd_dvd_left U V) _
  rw [← step] at hr
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right hl).mpr hr)


open Finset GA1.Mahler32BiLocal GA1.AdelicCarry in
/-- An eventual fractional lower bound of (8/81) forces the late shock gaps
of a Mahler survivor to belong to ({3,4}). -/
theorem mahler32_high_tail_gap34 {ξ : ℝ} (hZ : IsMahlerZ ξ) {N : ℕ}
    (hfloor : ∀ n ≥ N, 8 / 81 ≤ rOrbit ξ n)
    {n : ℕ} (hn : N ≤ n) (hit : dOrbit ξ n = 1) :
    dOrbit ξ (n + 1) = 0 ∧ dOrbit ξ (n + 2) = 0 ∧
      (dOrbit ξ (n + 3) = 1 ∨ (dOrbit ξ (n + 3) = 0 ∧ dOrbit ξ (n + 4) = 1)) := by
  have block (m : ℕ) (hm : N ≤ m) (zeros : ∀ j < 4, dOrbit ξ (m + j) = 0) : False := by
    have hzero : ∑ j ∈ range 4, (dOrbit ξ (m + j) : ℝ) * (2 / 3 : ℝ) ^ j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [zeros j (Finset.mem_range.mp hj)]; simp
    have ht := mahler32_real_tail_partial hZ m 4
    rw [hzero] at ht
    norm_num at ht
    have hr : rOrbit ξ (m + 4) < 1 / 2 := hZ.2 (m + 4)
    linarith only [hfloor m hm, ht, hr]
  have bits (i : ℕ) : dOrbit ξ i ≤ 1 := (mahler32_step_of_frac hZ i).2
  have locks := law56B_z32_pattern_locks (δ := dOrbit ξ) bits
    (fun m => by
      have hs := mahler32_real_tail hZ m
      have ht : (1 / 3 : ℝ) * (∑' j : ℕ, (dOrbit ξ (m + j) : ℝ) * (2 / 3 : ℝ) ^ j) =
          rOrbit ξ m := by
        rw [← tsum_mul_left]
        exact hs.tsum_eq
      rw [ht]
      exact hZ.2 m)
  have z₁ := locks.1 n hit
  have z₂ : dOrbit ξ (n + 2) = 0 := by
    by_contra hz
    have ho : dOrbit ξ (n + 2) = 1 := by have := bits (n + 2); omega
    obtain ⟨a, b, c, d, _⟩ := locks.2 n hit ho
    apply block (n + 3) (by omega)
    intro j hj
    interval_cases j <;> simpa [Nat.add_assoc] using ‹_›
  refine ⟨z₁, z₂, ?_⟩
  by_cases hz : dOrbit ξ (n + 3) = 1
  · exact Or.inl hz
  · have z₃ : dOrbit ξ (n + 3) = 0 := by have := bits (n + 3); omega
    refine Or.inr ⟨z₃, ?_⟩
    by_contra h₄
    have z₄ : dOrbit ξ (n + 4) = 0 := by have := bits (n + 4); omega
    apply block (n + 1) (by omega)
    intro j hj
    interval_cases j <;> simpa [Nat.add_assoc] using ‹_›

private theorem gap_four_mod19 {a b : ℕ}
    (h : 16 * b + 72 = 81 * a) (ha : a % 19 = 9) : b % 19 = 9 := by omega

private theorem gap_three_mod19 {a b : ℕ}
    (h : 8 * b = 27 * a) (ha : a % 19 = 9) : b % 19 = 9 := by omega

private theorem core_mod19 {v : ℕ} (h : v % 19 = 12) : (72 * v) % 19 = 9 := by omega

/-- A single normalized return reconstructs a gap 4 followed by a run of gaps
3, with both shifted integer endpoints fixed. -/
theorem reconstruct_exceptional_segment {k U V : ℕ}
    (relation : 16 * 8 ^ k * U + 1 = 81 * V) (residue : V % 19 = 12) :
    ∃ G : ℕ → ℕ, 19 * G 0 + 9 = 72 * V ∧
      16 * G 1 = 81 * G 0 + 27 ∧
      (∀ h < k, 8 * G (h + 2) = 27 * G (h + 1) + 9) ∧
      19 * G (k + 1) + 9 = 72 * 27 ^ k * U := by
  let Z (h : ℕ) := 72 * 8 ^ (k - h) * 27 ^ h * U
  have he₄ : 16 * Z 0 + 72 = 81 * (72 * V) := by
    dsimp [Z]
    simp only [mul_one]
    have hh := congrArg (72 * ·) relation
    nlinarith only [hh]
  have he₃ {h : ℕ} (hh : h < k) : 8 * Z (h + 1) = 27 * Z h := by
    dsimp [Z]
    rw [show k - h = k - (h + 1) + 1 by omega, pow_succ (8 : ℕ), pow_succ (27 : ℕ)]
    ring
  have hv : (72 * V) % 19 = 9 := core_mod19 residue
  have hmod (h : ℕ) (hh : h ≤ k) : Z h % 19 = 9 := by
    induction h with
    | zero => exact gap_four_mod19 he₄ hv
    | succ h ih => exact gap_three_mod19 (he₃ hh) (ih (Nat.le_of_succ_le hh))
  let G : ℕ → ℕ
    | 0 => (72 * V - 9) / 19
    | h + 1 => (Z h - 9) / 19
  have recover {z : ℕ} (hz : z % 19 = 9) : 19 * ((z - 9) / 19) + 9 = z := by
    have hd := Nat.mod_add_div z 19
    omega
  have hstart : 19 * G 0 + 9 = 72 * V := recover hv
  have hend (h : ℕ) (hh : h ≤ k) : 19 * G (h + 1) + 9 = Z h := recover (hmod h hh)
  refine ⟨G, hstart, ?_, ?_, ?_⟩
  · rw [← hend 0 (Nat.zero_le _), ← hstart] at he₄
    linarith only [he₄]
  · intro h hh
    have he := he₃ hh
    rw [← hend _ (Nat.succ_le_of_lt hh), ← hend h hh.le] at he
    linarith only [he]
  · simpa [Z] using hend k le_rfl

end GA1.Mahler32LimitBands
