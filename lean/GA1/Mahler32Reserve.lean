import GA1.RootEquivalence
import GA1.Mahler32BiLocal

namespace GA1.Mahler32Reserve

open GA1.RootEquivalence GA1.Mahler32BiLocal Filter Topology

/-- The integer dynamics forced by strict Mahler confinement. -/
def nextSeed (g : ℕ) : ℕ := (3 * g + g % 2) / 2

def seedOrbit (G : ℕ) : ℕ → ℕ
  | 0 => G
  | n + 1 => nextSeed (seedOrbit G n)

theorem seed_step (G n : ℕ) :
    2 * seedOrbit G (n + 1) = 3 * seedOrbit G n + seedOrbit G n % 2 := by
  simp only [seedOrbit, nextSeed]
  omega

/-- A signed integer reserve, with negative values certifying escape. -/
def reserve (d : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => min (3 * reserve d n - (2 : ℤ) ^ (n + 1) * d n) (2 ^ (n + 1))

/-- The reserve equals the distance to one controlling upper endpoint, at the
current exponential scale. The endpoints include the current cut. -/
theorem reserve_minimum {g d : ℕ → ℕ}
    (step : ∀ n, 2 * g (n + 1) = 3 * g n + d n) (n : ℕ) :
    (∀ a ≤ n, reserve d n + (2 : ℤ) ^ (n + 1) * g n ≤
      3 ^ (n - a) * 2 ^ a * (2 * (g a : ℤ) + 1)) ∧
    (∃ a ≤ n, reserve d n + (2 : ℤ) ^ (n + 1) * g n =
      3 ^ (n - a) * 2 ^ a * (2 * (g a : ℤ) + 1)) := by
  induction n with
  | zero =>
    constructor
    · intro a ha
      have h : a = 0 := by omega
      subst a
      simp [reserve]
      linarith
    · exact ⟨0, le_rfl, by simp [reserve]; ring⟩
  | succ n ih =>
    have hs : (2 : ℤ) * g (n + 1) = 3 * g n + d n := by exact_mod_cast step n
    let J (n : ℕ) : ℤ := (2 : ℤ) ^ (n + 1) * g n
    have hj : J (n + 1) = 3 * J n + (2 : ℤ) ^ (n + 1) * d n := by
      dsimp [J]
      rw [pow_succ _ (n + 1)]
      linear_combination (2 : ℤ) ^ (n + 1) * hs
    have he : reserve d (n + 1) + J (n + 1) =
        min (3 * (reserve d n + J n)) (2 ^ (n + 1) + J (n + 1)) := by
      rw [reserve, ← min_add_add_right]
      congr 1
      rw [hj]
      ring
    have hlast : (2 : ℤ) ^ (n + 1) + J (n + 1) =
        3 ^ (n + 1 - (n + 1)) * 2 ^ (n + 1) * (2 * (g (n + 1) : ℤ) + 1) := by
      dsimp [J]
      rw [Nat.sub_self, pow_zero, one_mul, pow_succ _ (n + 1)]
      ring
    have hold (a : ℕ) (ha : a ≤ n) :
        (3 : ℤ) ^ (n + 1 - a) * 2 ^ a * (2 * (g a : ℤ) + 1) =
        3 * (3 ^ (n - a) * 2 ^ a * (2 * (g a : ℤ) + 1)) := by
      rw [show n + 1 - a = (n - a) + 1 by omega, pow_succ]
      ring
    change (∀ a ≤ n + 1, reserve d (n + 1) + J (n + 1) ≤ _) ∧
      (∃ a ≤ n + 1, reserve d (n + 1) + J (n + 1) = _)
    rw [he]
    constructor
    · intro a ha
      rcases lt_or_eq_of_le ha with ha | rfl
      · rw [hold a (by omega)]
        exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (ih.1 a (by omega)) (by decide))
      · exact (min_le_right _ _).trans_eq hlast
    · obtain ⟨a, ha, hj'⟩ := ih.2
      rcases min_choice (3 * (reserve d n + J n)) (2 ^ (n + 1) + J (n + 1)) with h | h
      · refine ⟨a, by omega, h.trans ?_⟩
        rw [hold a ha, ← hj']
      · exact ⟨n + 1, le_rfl, h.trans hlast⟩

/-- The single-state scan is exactly equivalent to the integer window
certificate ending at the current cut. -/
theorem reserve_neg_iff {g d : ℕ → ℕ}
    (step : ∀ n, 2 * g (n + 1) = 3 * g n + d n) (n : ℕ) :
    reserve d n < 0 ↔ ∃ a < n,
      3 ^ (n - a) * (2 : ℤ) ^ a * (2 * (g a : ℤ) + 1) <
        2 ^ (n + 1) * g n := by
  rcases reserve_minimum step n with ⟨low, a, ha, he⟩
  constructor
  · intro h
    have hl : a < n := by
      by_contra! hna
      have hn : a = n := by omega
      subst a
      rw [Nat.sub_self, pow_zero, one_mul, pow_succ] at he
      have hp : 0 < (2 : ℤ) ^ n := by positivity
      linarith
    exact ⟨a, hl, by linarith only [he, h]⟩
  · rintro ⟨u, hu, h⟩
    linarith only [low u hu.le, h]

private theorem tail_nonneg {d : ℕ → ℕ} (n : ℕ) : 0 ≤ mahler32Tail d n := by
  unfold mahler32Tail
  exact mul_nonneg (by norm_num) (tsum_nonneg (fun j => by positivity))

private theorem tail_le_one {d : ℕ → ℕ} (bits : ∀ j, d j ≤ 1) (n : ℕ) :
    mahler32Tail d n ≤ 1 := by
  have hgeom := summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
  have hp := (summable_mahler32Tail bits n).tsum_le_tsum
    (fun j => by
      have hh : (d (n + j) : ℝ) ≤ 1 := by exact_mod_cast bits (n + j)
      simpa using mul_le_mul_of_nonneg_right hh (show 0 ≤ (2 / 3 : ℝ) ^ j by positivity))
    hgeom
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hp
  unfold mahler32Tail
  linarith

private theorem orbit_shadow {g d : ℕ → ℕ}
    (step : ∀ n, 2 * g (n + 1) = 3 * g n + d n) (bits : ∀ j, d j ≤ 1) (n : ℕ) :
    ((g 0 : ℝ) + mahler32Tail d 0) * (3 / 2 : ℝ) ^ n =
      (g n : ℝ) + mahler32Tail d n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih]
    have h : (2 : ℝ) * g (n + 1) = 3 * g n + d n := by exact_mod_cast step n
    linarith only [h, mahler32Tail_step bits n]

/-- A nonterminating finite-window scan forces every real tail to lie in the
closed half interval. -/
theorem reserve_nonneg_tail {g d : ℕ → ℕ}
    (step : ∀ n, 2 * g (n + 1) = 3 * g n + d n) (bits : ∀ j, d j ≤ 1)
    (stay : ∀ n, 0 ≤ reserve d n) (a : ℕ) :
    mahler32Tail d a ≤ 1 / 2 := by
  let ξ : ℝ := (g 0 : ℝ) + mahler32Tail d 0
  have hs (n : ℕ) :
      (2 / 3 : ℝ) ^ n * g n = ξ - (2 / 3 : ℝ) ^ n * mahler32Tail d n := by
    have h := orbit_shadow step bits n
    change ξ * (3 / 2 : ℝ) ^ n = _ at h
    have hp : (2 / 3 : ℝ) ^ n * (3 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc
      _ = (2 / 3 : ℝ) ^ n * ((g n : ℝ) + mahler32Tail d n) -
          (2 / 3 : ℝ) ^ n * mahler32Tail d n := by ring
      _ = _ := by rw [← h]; rw [mul_left_comm, hp, mul_one]
  have hzero : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n * mahler32Tail d n) atTop (𝓝 0) := by
    apply squeeze_zero
      (fun n => mul_nonneg (by positivity) (tail_nonneg n))
      (fun n => by simpa using mul_le_mul_of_nonneg_left (tail_le_one bits n) (by positivity : 0 ≤ (2 / 3 : ℝ) ^ n))
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n * g n) atTop (𝓝 ξ) := by
    simp_rw [hs]
    simpa using tendsto_const_nhds.sub hzero
  have hle : ξ ≤ (2 / 3 : ℝ) ^ a * ((g a : ℝ) + 1 / 2) := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop a] with n hn
    have hh := (reserve_minimum step n).1 a hn
    have hz : (2 : ℤ) ^ (n + 1) * g n ≤ 3 ^ (n - a) * 2 ^ a * (2 * (g a : ℤ) + 1) := by
      linarith only [hh, stay n]
    have hr : (2 : ℝ) ^ (n + 1) * g n ≤ 3 ^ (n - a) * 2 ^ a * (2 * (g a : ℝ) + 1) := by
      exact_mod_cast hz
    have h3 : (3 : ℝ) ^ n = 3 ^ (n - a) * 3 ^ a := by rw [← pow_add, Nat.sub_add_cancel hn]
    have hp : 0 < (3 : ℝ) ^ a := by positivity
    have hq : 0 < (3 : ℝ) ^ (n - a) := by positivity
    rw [div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ n) hp).2
    rw [h3]
    have hm := mul_le_mul_of_nonneg_right hr ((show (0 : ℝ) ≤ 3 ^ a by positivity))
    rw [pow_succ] at hm
    nlinarith only [hm]
  have hξ : ξ = (2 / 3 : ℝ) ^ a * ((g a : ℝ) + mahler32Tail d a) := by
    rw [mul_add, hs]
    ring
  rw [hξ] at hle
  have hlo := le_of_mul_le_mul_left hle (show 0 < (2 / 3 : ℝ) ^ a by positivity)
  linarith


/-- A trajectory may hit the half boundary only once. -/
theorem half_hit_once {ξ : ℝ} {a b : ℕ} (hab : a < b)
    (ha : rOrbit ξ a = 1 / 2) (hb : rOrbit ξ b = 1 / 2) : False := by
  let u := ⌊ξ * (3 / 2 : ℝ) ^ a⌋
  let v := ⌊ξ * (3 / 2 : ℝ) ^ b⌋
  let k := b - a
  have hk : 0 < k := by dsimp [k]; omega
  have ha' : ξ * (3 / 2 : ℝ) ^ a = (u : ℝ) + 1 / 2 := by
    have h := Int.floor_add_fract (ξ * (3 / 2 : ℝ) ^ a)
    change (u : ℝ) + rOrbit ξ a = _ at h
    rw [ha] at h
    exact h.symm
  have hb' : ξ * (3 / 2 : ℝ) ^ b = (v : ℝ) + 1 / 2 := by
    have h := Int.floor_add_fract (ξ * (3 / 2 : ℝ) ^ b)
    change (v : ℝ) + rOrbit ξ b = _ at h
    rw [hb] at h
    exact h.symm
  have hpow : (3 / 2 : ℝ) ^ b = (3 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hab.le]
  rw [hpow, ← mul_assoc, ha', div_pow] at hb'
  have hreal : (2 * (u : ℝ) + 1) * 3 ^ k = (2 * (v : ℝ) + 1) * 2 ^ k := by
    have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp at hb'
    linear_combination hb'
  have h : (2 * u + 1) * 3 ^ k = (2 * v + 1) * 2 ^ k := by exact_mod_cast hreal
  have hl : ¬ (2 : ℤ) ∣ (2 * u + 1) * 3 ^ k := by
    have ho : Odd (2 * u + 1) := ⟨u, by ring⟩
    have hw : Odd ((2 * u + 1) * (3 : ℤ) ^ k) := ho.mul ((by decide : Odd (3 : ℤ)).pow)
    obtain ⟨w, hw⟩ := hw
    rintro ⟨z, hz⟩
    omega
  apply hl
  rw [h]
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hl, pow_succ, ← mul_assoc]
  exact dvd_mul_left _ _

/-- Any positive closed survivor has a strictly confined positive shift. -/
theorem closed_survivor_has_strict_shift {ξ : ℝ} (hξ : 0 < ξ)
    (hc : ∀ n, rOrbit ξ n ≤ 1 / 2) :
    ∃ a : ℕ, IsMahlerZ (ξ * (3 / 2 : ℝ) ^ a) := by
  by_cases he : ∃ n, rOrbit ξ n = 1 / 2
  · obtain ⟨n, hn⟩ := he
    refine ⟨n + 1, by positivity, fun j => ?_⟩
    have hne : rOrbit ξ (n + 1 + j) ≠ 1 / 2 :=
      fun hf => half_hit_once (by omega) hn hf
    simpa [rOrbit, pow_add, mul_assoc] using lt_of_le_of_ne (hc (n + 1 + j)) hne
  · refine ⟨0, by simpa using hξ, fun n => ?_⟩
    simpa [rOrbit] using lt_of_le_of_ne (hc n) (fun h => he ⟨n, h⟩)

/-- The full conjecture is exactly universal termination of the integer
reserve scan on positive seeds. -/
theorem mahler_iff_reserve_escape :
    (∀ ξ : ℝ, 0 < ξ → ∃ n : ℕ, 1 / 2 ≤ Int.fract (ξ * (3 / 2 : ℝ) ^ n)) ↔
    (∀ G : ℕ, 0 < G → ∃ n, reserve (fun j => seedOrbit G j % 2) n < 0) := by
  constructor
  · intro escape G hG
    by_contra! h
    let g := seedOrbit G
    let d := fun j => g j % 2
    have step : ∀ n, 2 * g (n + 1) = 3 * g n + d n := seed_step G
    have bits : ∀ j, d j ≤ 1 := by intro j; dsimp [d]; omega
    let ξ := (g 0 : ℝ) + mahler32Tail d 0
    have hξ : 0 < ξ := add_pos_of_pos_of_nonneg
      (by exact_mod_cast hG) (tail_nonneg 0)
    have hc (n : ℕ) : rOrbit ξ n ≤ 1 / 2 := by
      have ht := reserve_nonneg_tail step bits h n
      have he : ξ * (3 / 2 : ℝ) ^ n = (g n : ℝ) + mahler32Tail d n :=
        orbit_shadow step bits n
      unfold rOrbit
      rw [he, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨tail_nonneg n, by linarith⟩]
      exact ht
    obtain ⟨a, hz⟩ := closed_survivor_has_strict_shift hξ hc
    obtain ⟨n, hn⟩ := escape _ hz.1
    exact (not_le_of_gt (hz.2 n)) hn
  · intro h ξ hξ
    by_contra! he
    obtain ⟨a, hz, hG⟩ := mahler32_shift_pos_seed (show IsMahlerZ ξ from ⟨hξ, he⟩)
    let s := ξ * (3 / 2 : ℝ) ^ a
    let G := gOrbit s 0
    change IsMahlerZ s at hz
    change 1 ≤ G at hG
    have hs : ∀ n, seedOrbit G n = gOrbit s n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hh := (mahler32_step_of_frac hz n).1
        rw [seedOrbit, nextSeed, ih]
        unfold dOrbit at hh
        omega
    obtain ⟨n, hn⟩ := h G (by omega)
    have hd : (fun j => seedOrbit G j % 2) = dOrbit s := by
      funext j
      simp [hs, dOrbit]
    rw [hd] at hn
    obtain ⟨j, hj, hbad⟩ := (reserve_neg_iff (fun n => (mahler32_step_of_frac hz n).1) n).mp hn
    have hz1 := gOrbit_add_rOrbit hz.1 j
    have hz2 := gOrbit_add_rOrbit hz.1 n
    have hpow : (3 / 2 : ℝ) ^ n = (3 / 2 : ℝ) ^ j * (3 / 2 : ℝ) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj.le]
    have hdom : (gOrbit s n : ℝ) < (3 / 2 : ℝ) ^ (n - j) * ((gOrbit s j : ℝ) + 1 / 2) := by
      have hh : rOrbit s j < 1 / 2 := hz.2 j
      have hh' : (0 : ℝ) ≤ rOrbit s n := Int.fract_nonneg _
      rw [hpow, ← mul_assoc, ← hz1] at hz2
      have hp := mul_lt_mul_of_pos_right hh (show 0 < (3 / 2 : ℝ) ^ (n - j) by positivity)
      nlinarith only [hz2, hp, hh']
    have hb : (3 : ℝ) ^ (n - j) * 2 ^ j * (2 * (gOrbit s j : ℝ) + 1) <
        2 ^ (n + 1) * gOrbit s n := by exact_mod_cast hbad
    have h2 : (2 : ℝ) ^ (n + 1) = 2 ^ (n - j) * 2 ^ j * 2 := by
      rw [← pow_add, Nat.sub_add_cancel hj.le, pow_succ]
    rw [div_pow, div_mul_eq_mul_div] at hdom
    have hm := (lt_div_iff₀ (show 0 < (2 : ℝ) ^ (n - j) by positivity)).mp hdom
    rw [h2] at hb
    have hl := mul_lt_mul_of_pos_right hm (show 0 < (2 : ℝ) ^ j * 2 by positivity)
    nlinarith only [hb, hl]


/-- The reserve scan produces exactly the original denominator-cleared
certificate for some start cut. -/
theorem seed_window_certificate (G n : ℕ) :
    reserve (fun j => seedOrbit G j % 2) n < 0 ↔ ∃ a < n,
      3 ^ (n - a) * (2 * (seedOrbit G a : ℤ) + 1) <
        (2 : ℤ) ^ (n - a + 1) * seedOrbit G n := by
  rw [reserve_neg_iff (seed_step G)]
  have equiv (a : ℕ) (ha : a < n) :
      3 ^ (n - a) * (2 : ℤ) ^ a * (2 * (seedOrbit G a : ℤ) + 1) <
        2 ^ (n + 1) * seedOrbit G n ↔
      3 ^ (n - a) * (2 * (seedOrbit G a : ℤ) + 1) <
        (2 : ℤ) ^ (n - a + 1) * seedOrbit G n := by
    have hp : (2 : ℤ) ^ (n + 1) = 2 ^ a * 2 ^ (n - a + 1) := by
      rw [← pow_add, show a + (n - a + 1) = n + 1 by omega]
    rw [hp]
    have hpL : (3 : ℤ) ^ (n - a) * 2 ^ a * (2 * (seedOrbit G a : ℤ) + 1) =
        2 ^ a * (3 ^ (n - a) * (2 * (seedOrbit G a : ℤ) + 1)) := by ring
    rw [hpL, mul_assoc (2 ^ a : ℤ)]
    have hpos : (0 : ℤ) < 2 ^ a := by positivity
    constructor
    · intro h
      by_contra! hbad
      exact (not_le_of_gt h) (mul_le_mul_of_nonneg_left hbad hpos.le)
    · intro h
      exact mul_lt_mul_of_pos_left h hpos
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, (equiv a ha).mp h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, (equiv a ha).mpr h⟩

/-- Finite feasibility has no ambiguous zero-reserve case. -/
theorem reserve_ne_zero {g d : ℕ → ℕ}
    (step : ∀ n, 2 * g (n + 1) = 3 * g n + d n) (n : ℕ) :
    reserve d n ≠ 0 := by
  intro hz
  obtain ⟨a, ha, he⟩ := (reserve_minimum step n).2
  rw [hz, zero_add] at he
  have hp : (2 : ℤ) ^ (n + 1) = 2 ^ a * (2 ^ (n - a) * 2) := by
    rw [← pow_succ, ← pow_add, show a + (n - a + 1) = n + 1 by omega]
  rw [hp] at he
  have hh : (2 : ℤ) ^ (n - a) * 2 * g n = 3 ^ (n - a) * (2 * (g a : ℤ) + 1) := by
    apply mul_left_cancel₀ (show (2 : ℤ) ^ a ≠ 0 by positivity)
    linear_combination he
  have hodd : Odd ((3 : ℤ) ^ (n - a) * (2 * (g a : ℤ) + 1)) :=
    ((by decide : Odd (3 : ℤ)).pow).mul ⟨(g a : ℤ), rfl⟩
  obtain ⟨u, hu⟩ := hodd
  have h2 : (2 : ℤ) * (2 ^ (n - a) * g n) = 2 * u + 1 := by
    rw [← hu, ← hh]
    ring
  omega


/-- At a positive feasible reserve the greedy digit is the only interior
continuation. The other digit either resets to full reserve or certifies escape. -/
theorem reserve_branch (d : ℕ → ℕ) (n : ℕ)
    (hbit : d n ≤ 1) (hpos : 0 < reserve d n) (hcap : reserve d n ≤ 2 ^ n) :
    (3 * reserve d n < (2 : ℤ) ^ (n + 1) ∧
      ((d n = 1 ∧ reserve d (n + 1) < 0) ∨
       (d n = 0 ∧ 0 < reserve d (n + 1) ∧ reserve d (n + 1) < 2 ^ (n + 1)))) ∨
    ((2 : ℤ) ^ (n + 1) < 3 * reserve d n ∧
      ((d n = 0 ∧ reserve d (n + 1) = 2 ^ (n + 1)) ∨
       (d n = 1 ∧ 0 < reserve d (n + 1) ∧ reserve d (n + 1) < 2 ^ (n + 1)))) := by
  let T : ℤ := 2 ^ (n + 1)
  have ht : 0 < T := by dsimp [T]; positivity
  have hmax : 3 * reserve d n < 2 * T := by
    dsimp [T]
    rw [pow_succ]
    linarith [show 0 < (2 : ℤ) ^ n by positivity]
  have hne : 3 * reserve d n ≠ T := by
    intro h
    have hc : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
    have hc' : IsCoprime (3 : ℤ) T := hc.pow_right
    obtain ⟨x, y, hxy⟩ := hc'
    rw [← h] at hxy
    have hmul : (3 : ℤ) * (x + y * reserve d n) = 1 := by
      linear_combination hxy
    omega
  have hb : d n = 0 ∨ d n = 1 := by omega
  rcases lt_or_gt_of_ne hne with hl | hr
  · left
    refine ⟨hl, ?_⟩
    rcases hb with h | h
    · right
      refine ⟨h, ?_⟩
      rw [reserve, h]
      change 0 < min (3 * reserve d n - T * (0 : ℤ)) T ∧
        min (3 * reserve d n - T * (0 : ℤ)) T < T
      rw [mul_zero, sub_zero, min_eq_left hl.le]
      exact ⟨by omega, hl⟩
    · left
      refine ⟨h, ?_⟩
      rw [reserve, h]
      change min (3 * reserve d n - T * (1 : ℤ)) T < 0
      rw [mul_one]
      exact (min_le_left _ _).trans_lt (by omega)
  · right
    refine ⟨hr, ?_⟩
    rcases hb with h | h
    · left
      refine ⟨h, ?_⟩
      rw [reserve, h]
      change min (3 * reserve d n - T * (0 : ℤ)) T = T
      rw [mul_zero, sub_zero, min_eq_right hr.le]
    · right
      refine ⟨h, ?_⟩
      rw [reserve, h]
      change 0 < min (3 * reserve d n - T * (1 : ℤ)) T ∧
        min (3 * reserve d n - T * (1 : ℤ)) T < T
      rw [mul_one, min_eq_left (by omega)]
      omega


/-- Every strictly confined trajectory has arbitrarily late cuts at which the
current upper endpoint is the least one so far. -/
theorem strict_survivor_unbounded_resets {ξ : ℝ} (hz : IsMahlerZ ξ) (N : ℕ) :
    ∃ n > N, reserve (dOrbit ξ) n = (2 : ℤ) ^ n := by
  let U (n : ℕ) := (2 / 3 : ℝ) ^ n * ((gOrbit ξ n : ℝ) + 1 / 2)
  have hU (n : ℕ) : U n = ξ + (2 / 3 : ℝ) ^ n * (1 / 2 - rOrbit ξ n) := by
    have hr := gOrbit_add_rOrbit hz.1 n
    have hp : (2 / 3 : ℝ) ^ n * (3 / 2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    have hm := congrArg (fun x : ℝ => (2 / 3 : ℝ) ^ n * x) hr
    change (2 / 3 : ℝ) ^ n * ((gOrbit ξ n : ℝ) + rOrbit ξ n) =
      (2 / 3 : ℝ) ^ n * (ξ * (3 / 2 : ℝ) ^ n) at hm
    rw [mul_left_comm, hp, mul_one] at hm
    dsimp [U]
    linear_combination hm
  have hpos (n : ℕ) : ξ < U n := by
    rw [hU]
    have hlt : rOrbit ξ n < 1 / 2 := hz.2 n
    exact lt_add_of_pos_right _ (mul_pos (by positivity) (sub_pos.mpr hlt))
  have hbound (n : ℕ) : U n ≤ ξ + (2 / 3 : ℝ) ^ n * (1 / 2) := by
    rw [hU]
    gcongr
    exact sub_le_self _ (show 0 ≤ rOrbit ξ n from Int.fract_nonneg _)
  have he : ∃ v : ℝ, ξ < v ∧ ∀ j ≤ N, v ≤ U j := by
    induction N with
    | zero => exact ⟨U 0, hpos 0, fun j hj => by simp [Nat.eq_zero_of_le_zero hj]⟩
    | succ N ih =>
      obtain ⟨v, hv, hmin⟩ := ih
      refine ⟨min v (U (N + 1)), lt_min hv (hpos _), fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le hj with hj' | rfl
      · exact (min_le_left _ _).trans (hmin j (by omega))
      · exact min_le_right _ _
  obtain ⟨v, hv, hmin⟩ := he
  have ht : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n * (1 / 2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (2 / 3 : ℝ) < 1 by norm_num)).mul_const (1 / 2)
  have hex : ∃ n, U n < v := by
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hv))).exists
    exact ⟨n, (hbound n).trans_lt (by linarith only [hn])⟩
  let n := Nat.find hex
  have hn : U n < v := Nat.find_spec hex
  have hN : N < n := by
    by_contra! h
    exact (not_le_of_gt hn) (hmin n h)
  have hnew (j : ℕ) (hj : j ≤ n) : U n ≤ U j := by
    rcases Nat.lt_or_eq_of_le hj with hj' | rfl
    · exact hn.le.trans (not_lt.mp (Nat.find_min hex hj'))
    · exact le_rfl
  obtain ⟨j, hj, hc⟩ := (reserve_minimum (fun m => (mahler32_step_of_frac hz m).1) n).2
  have hscale (i : ℕ) (hi : i ≤ n) :
      U i * (2 * (3 : ℝ) ^ n) = (3 : ℝ) ^ (n - i) * 2 ^ i *
        (2 * (gOrbit ξ i : ℝ) + 1) := by
    have hp : (3 : ℝ) ^ n = 3 ^ i * 3 ^ (n-i) := by
      rw [← pow_add, Nat.add_sub_of_le hi]
    dsimp [U]
    rw [div_pow, hp]
    field_simp
  have hm := mul_le_mul_of_nonneg_right (hnew j hj) (show (0 : ℝ) ≤ 2 * 3 ^ n by positivity)
  rw [hscale n le_rfl, hscale j hj, Nat.sub_self, pow_zero, one_mul] at hm
  have hc' : (reserve (dOrbit ξ) n : ℝ) + 2 ^ (n+1) * gOrbit ξ n =
      (3 : ℝ) ^ (n-j) * 2 ^ j * (2 * (gOrbit ξ j : ℝ) + 1) := by exact_mod_cast hc
  have hl : (2 : ℝ) ^ n ≤ reserve (dOrbit ξ) n := by
    rw [← hc', pow_succ] at hm
    linarith only [hm]
  have hu : reserve (dOrbit ξ) n ≤ (2 : ℤ) ^ n := by
    cases n with
    | zero => simp [reserve]
    | succ m => exact min_le_right _ _
  have hl' : (2 : ℤ) ^ n ≤ reserve (dOrbit ξ) n := by exact_mod_cast hl
  exact ⟨n, hN, le_antisymm hu hl'⟩


/-- Mahler nonexistence is equivalent to bounded reset times for each
positive seed, with no separate boundary-agreement obligation. -/
theorem mahler_iff_bounded_resets :
    (∀ ξ : ℝ, 0 < ξ → ∃ n : ℕ, 1 / 2 ≤ Int.fract (ξ * (3 / 2 : ℝ) ^ n)) ↔
    (∀ G : ℕ, 0 < G → ∃ N : ℕ, ∀ n > N,
      reserve (fun j => seedOrbit G j % 2) n ≠ (2 : ℤ) ^ n) := by
  constructor
  · intro escape G hG
    let d := fun j => seedOrbit G j % 2
    obtain ⟨N, hN⟩ := mahler_iff_reserve_escape.mp escape G hG
    change reserve d N < 0 at hN
    have persist (k : ℕ) : reserve d (N + k) < 0 := by
      induction k with
      | zero => simpa using hN
      | succ k ih =>
        rw [Nat.add_succ, reserve]
        apply (min_le_left _ _).trans_lt
        have hnonneg : 0 ≤ (2 : ℤ) ^ (N + k + 1) * d (N + k) := by positivity
        linarith only [hnonneg, ih]
    refine ⟨N, fun n hn => ?_⟩
    have hlt := persist (n - N)
    rw [Nat.add_sub_of_le hn.le] at hlt
    exact ne_of_lt (hlt.trans (by positivity))
  · intro h ξ hξ
    by_contra! he
    obtain ⟨a, hz, hG⟩ := mahler32_shift_pos_seed (show IsMahlerZ ξ from ⟨hξ, he⟩)
    let s := ξ * (3 / 2 : ℝ) ^ a
    let G := gOrbit s 0
    change IsMahlerZ s at hz
    change 1 ≤ G at hG
    have hs : ∀ n, seedOrbit G n = gOrbit s n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hh := (mahler32_step_of_frac hz n).1
        rw [seedOrbit, nextSeed, ih]
        unfold dOrbit at hh
        omega
    obtain ⟨N, hN⟩ := h G (by omega)
    obtain ⟨n, hn, hreset⟩ := strict_survivor_unbounded_resets hz N
    have hd : (fun j => seedOrbit G j % 2) = dOrbit s := by
      funext j
      simp [hs, dOrbit]
    exact hN n hn (hd ▸ hreset)

end GA1.Mahler32Reserve
