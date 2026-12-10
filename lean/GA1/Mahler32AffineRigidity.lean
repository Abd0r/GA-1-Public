import GA1.Mahler32BiLocal

namespace GA1.Mahler32AffineRigidity

def Prefix (N : ℕ) (x : ℝ) : Prop :=
  0 < x ∧ ∀ n ≤ N, Int.fract (x * (3 / 2 : ℝ) ^ n) < 1 / 2

private theorem fract_of_interval {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    Int.fract x = x := by
  have h : ⌊x⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by simpa using And.intro hx hx')
  simp [Int.fract, h]

theorem prefix_add_stride {N : ℕ} {x : ℝ} (hx : Prefix N x) (m : ℕ) :
    Prefix N (x + (2 : ℝ) ^ N * m) := by
  refine ⟨by have := hx.1; positivity, ?_⟩
  intro n hn
  have hpow : (2 : ℝ) ^ N * (3 / 2 : ℝ) ^ n = 2 ^ (N - n) * 3 ^ n := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, div_pow]
    have ht : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have heq : (x + (2 : ℝ) ^ N * m) * (3 / 2 : ℝ) ^ n =
      x * (3 / 2 : ℝ) ^ n + ((2 ^ (N - n) * 3 ^ n * m : ℕ) : ℝ) := by
    push_cast
    linear_combination (m : ℝ) * hpow
  rw [heq, Int.fract_add_natCast]
  exact hx.2 n hn

private theorem four_pow_mod_three (n : ℕ) : 4 ^ n % 3 = 1 := by
  induction n with
  | zero => decide
  | succ n hn => rw [pow_succ, Nat.mul_mod, hn]

/-- Every real fractional coordinate below one half has arbitrarily long
positive integer lifts with that exact real fractional coordinate. -/
theorem finite_fraction_projection (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hhalf : x < 1 / 2) :
    ∃ g : ℕ, 0 < g ∧ Prefix N ((g : ℝ) + x) := by
  induction N generalizing x with
  | zero =>
    refine ⟨1, by decide, by positivity, ?_⟩
    intro n hn
    have : n = 0 := by omega
    subst n
    norm_num
    rw [fract_of_interval hx (by linarith)]
    exact hhalf
  | succ N ih =>
    let d : ℕ := if x < 1 / 3 then 0 else 1
    let y : ℝ := (3 / 2 : ℝ) * x - (d : ℝ) / 2
    have hy : 0 ≤ y ∧ y < 1 / 2 := by
      dsimp [y, d]
      split_ifs with h
      · constructor <;> linarith
      · constructor <;> linarith
    obtain ⟨g₁, hg₁, hprefix⟩ := ih hy.1 hy.2
    let m := (2 * g₁ - d) % 3
    let G := g₁ + 4 ^ N * m
    have hd : d ≤ 1 := by simp only [d]; split_ifs <;> decide
    have hm := four_pow_mod_three N
    have hG : 2 * G = 3 * ((2 * G - d) / 3) + d := by
      have hk : 2 * G - d = (2 * g₁ - d) + 2 * (4 ^ N * m) := by
        dsimp [G]; omega
      have hz : (2 * G - d) % 3 = 0 := by
        rw [hk, Nat.add_mod, Nat.mul_mod 2, Nat.mul_mod (4 ^ N), hm, one_mul]
        dsimp [m]
        omega
      have hdiv := Nat.mod_add_div (2 * G - d) 3
      have hp : g₁ ≤ G := Nat.le_add_right _ _
      omega
    let g := (2 * G - d) / 3
    have hG' : 2 * G = 3 * g + d := hG
    have hshift : (3 / 2 : ℝ) * ((g : ℝ) + x) = G + y := by
      have hz : (2 : ℝ) * G = 3 * g + d := by exact_mod_cast hG'
      dsimp [y]; linarith
    have hGp : Prefix N ((G : ℝ) + y) := by
      have ht := prefix_add_stride hprefix (2 ^ N * m)
      have hf : (4 : ℝ) ^ N = (2 : ℝ) ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
      convert ht using 1
      dsimp [G]; push_cast; rw [hf]; ring
    have hgn : 0 < g := by
      have hp : g₁ ≤ G := Nat.le_add_right _ _
      omega
    refine ⟨g, hgn, by positivity, ?_⟩
    intro n hn
    cases n with
    | zero =>
      simp only [pow_zero, mul_one]
      rw [add_comm, Int.fract_add_natCast, fract_of_interval hx (by linarith)]
      exact hhalf
    | succ n =>
      have hpow : ((g : ℝ) + x) * (3 / 2 : ℝ) ^ (n + 1) = ((G : ℝ) + y) * (3 / 2 : ℝ) ^ n := by
        rw [pow_succ, mul_comm ((3 / 2 : ℝ) ^ n), ← mul_assoc, mul_comm ((g : ℝ) + x), hshift]
      rw [hpow]
      exact hGp.2 n (by omega)

private theorem fract_add_fract_left (x y : ℝ) :
    Int.fract (Int.fract x + y) = Int.fract (x + y) := by
  have hx : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
  rw [hx, show x - (⌊x⌋ : ℝ) + y = x + y - (⌊x⌋ : ℝ) by ring,
    Int.fract_sub_intCast]

/-- Two one-sided approaches to antipodal points pin the translation phase. -/
theorem antipodal_phase {t e : ℝ} (he : 0 < e)
    (left : ∀ z, 0 < z → z < e → Int.fract (t - z) < 1 / 2)
    (right : ∀ z, 0 < z → z < e → Int.fract (t + 1 / 2 + z) < 1 / 2) :
    Int.fract t = 1 / 2 := by
  let u := Int.fract t
  have hu₀ : 0 ≤ u := Int.fract_nonneg t
  have hu₁ : u < 1 := Int.fract_lt_one t
  have hl (z : ℝ) : Int.fract (u - z) = Int.fract (t - z) := by
    simp [u, sub_eq_add_neg]
  have hr (z : ℝ) : Int.fract (u + 1 / 2 + z) = Int.fract (t + 1 / 2 + z) := by
    simp [u, add_assoc]
  rcases lt_trichotomy u (1 / 2) with h | h | h
  · obtain ⟨z, hz, hzm⟩ := exists_between
      (show 0 < min e (1 / 2 - u) from lt_min he (sub_pos.mpr h))
    have hze := hzm.trans_le (min_le_left _ _)
    have hzu := hzm.trans_le (min_le_right _ _)
    have hc := right z hz hze
    rw [← hr, fract_of_interval (by linarith) (by linarith)] at hc
    linarith
  · exact h
  · obtain ⟨z, hz, hzm⟩ := exists_between
      (show 0 < min e (u - 1 / 2) from lt_min he (sub_pos.mpr h))
    have hze := hzm.trans_le (min_le_left _ _)
    have hzu := hzm.trans_le (min_le_right _ _)
    have hc := left z hz hze
    rw [← hl, fract_of_interval (by linarith) (by linarith)] at hc
    linarith

/-- A fixed translation cannot pin the same nonzero phase at consecutive cuts. -/
theorem consecutive_equal_phase {x q : ℝ}
    (h₀ : Int.fract x = q) (h₁ : Int.fract ((3 / 2 : ℝ) * x) = q) : q = 0 := by
  let k : ℤ := 2 * ⌊(3 / 2 : ℝ) * x⌋ - 3 * ⌊x⌋
  have hk : (k : ℝ) = q := by
    dsimp [k]
    push_cast
    rw [Int.fract] at h₀ h₁
    linarith
  have hq₀ : 0 ≤ q := h₀ ▸ Int.fract_nonneg x
  have hq₁ : q < 1 := h₀ ▸ Int.fract_lt_one x
  have hkn : 0 ≤ k := by exact_mod_cast (hk ▸ hq₀ : 0 ≤ (k : ℝ))
  have hkl : k < 1 := by exact_mod_cast (hk ▸ hq₁ : (k : ℝ) < 1)
  have hkz : k = 0 := by omega
  simpa [hkz] using hk.symm

/-- An arithmetic progression confined to a half-open semicircle has integral step. -/
theorem half_progression_integral (a b : ℝ)
    (h : ∀ m : ℕ, Int.fract (b + m * a) < 1 / 2) :
    Int.fract a = 0 := by
  let c := Int.fract a
  let f (m : ℕ) := Int.fract (b + m * a)
  have hc₀ : 0 ≤ c := Int.fract_nonneg a
  have hc₁ : c < 1 := Int.fract_lt_one a
  have hf₀ (m : ℕ) : 0 ≤ f m := Int.fract_nonneg _
  have hf₁ (m : ℕ) : f m < 1 / 2 := h m
  have hs (m : ℕ) : f (m + 1) = Int.fract (f m + c) := by
    dsimp [f, c]
    rw [fract_add_fract_left, add_comm (b + (m : ℝ) * a), fract_add_fract_left]
    congr 1
    push_cast
    ring
  by_cases hhalf : c ≤ 1 / 2
  · have hstep (m : ℕ) : f (m + 1) = f m + c := by
      rw [hs, fract_of_interval (by linarith [hf₀ m]) (by linarith [hf₁ m])]
    have hv (m : ℕ) : f m = f 0 + m * c := by
      induction m with
      | zero => simp
      | succ m ih => rw [hstep, ih]; push_cast; ring
    by_contra hc
    have hcpos : 0 < c := lt_of_le_of_ne hc₀ (Ne.symm hc)
    obtain ⟨m, hm⟩ := exists_nat_gt ((1 / 2 : ℝ) / c)
    have hm' := (div_lt_iff₀ hcpos).mp hm
    linarith only [hv m, hf₁ m, hf₀ 0, hm']
  · have hstep (m : ℕ) : f (m + 1) = f m + c - 1 := by
      have hge : 1 ≤ f m + c := by
        by_contra! hlt
        have ht := hf₁ (m + 1)
        rw [hs, fract_of_interval (by linarith [hf₀ m]) hlt] at ht
        linarith [hf₀ m]
      have he : Int.fract (f m + c - 1) = Int.fract (f m + c) := by
        simp
      rw [hs, ← he, fract_of_interval (by linarith) (by linarith [hf₁ m])]
    have hv (m : ℕ) : f m = f 0 - m * (1 - c) := by
      induction m with
      | zero => simp
      | succ m ih => rw [hstep, ih]; push_cast; ring
    have hcpos : 0 < 1 - c := by linarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((1 / 2 : ℝ) / (1 - c))
    have hm' := (div_lt_iff₀ hcpos).mp hm
    linarith only [hv m, hf₀ m, hf₁ 0, hm']

/-- A universal finite-prefix affine transfer has a dyadic linear coefficient. -/
theorem affine_transfer_dyadic {N : ℕ} {a b : ℝ}
    (h : ∀ x, Prefix N x → Int.fract (a * x + b) < 1 / 2) :
    ∃ m : ℤ, a * (2 : ℝ) ^ N = m := by
  let z : ℝ := (2 : ℝ) ^ N
  have hz : Prefix N z := by
    refine ⟨by dsimp [z]; positivity, ?_⟩
    intro j hj
    have he : z * (3 / 2 : ℝ) ^ j = ((2 ^ (N - j) * 3 ^ j : ℕ) : ℝ) := by
      push_cast
      dsimp [z]
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_add, div_pow]
      have ht : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp
    rw [he, Int.fract_natCast]
    norm_num
  have hf (m : ℕ) : Int.fract ((a * z + b) + m * (a * z)) < 1 / 2 := by
    have hs := h _ (prefix_add_stride hz m)
    convert hs using 2
    dsimp [z]; ring
  have ha := half_progression_integral (a * z) (a * z + b) hf
  change a * z - (⌊a * z⌋ : ℝ) = 0 at ha
  exact ⟨⌊a * z⌋, sub_eq_zero.mp ha⟩

private theorem dyadic_step_fract (j q : ℕ) (x : ℝ) :
    Int.fract (((2 : ℝ) ^ j * q + x) * (3 / 2 : ℝ) ^ (j + 1)) =
      Int.fract (x * (3 / 2 : ℝ) ^ (j + 1) + (q % 2 : ℕ) / (2 : ℝ)) := by
  have hpow : (2 : ℝ) ^ j * (3 / 2 : ℝ) ^ (j + 1) = (3 : ℝ) ^ (j + 1) / 2 := by
    rw [pow_succ (3 / 2 : ℝ), div_pow, pow_succ (3 : ℝ)]
    have hne : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
  let m := 3 ^ (j + 1) * q
  have hm : m % 2 = q % 2 := by
    dsimp [m]
    rw [Nat.mul_mod, Nat.pow_mod]
    simp
  have he : ((m : ℝ) / 2) = (m / 2 : ℕ) + (q % 2 : ℕ) / (2 : ℝ) := by
    have hh := Nat.mod_add_div m 2
    rw [hm] at hh
    have hh' : ((q % 2 : ℕ) : ℝ) + 2 * ((m / 2 : ℕ) : ℝ) = m := by
      exact_mod_cast hh
    linarith
  have heq : ((2 : ℝ) ^ j * q + x) * (3 / 2 : ℝ) ^ (j + 1) =
      (x * (3 / 2 : ℝ) ^ (j + 1) + (q % 2 : ℕ) / (2 : ℝ)) + (m / 2 : ℕ) := by
    have hh : ((m : ℝ) / 2) = ((3 : ℝ) ^ (j + 1) / 2) * q := by
      dsimp [m]; push_cast; ring
    linear_combination (q : ℝ) * hpow - hh + he
  rw [heq, Int.fract_add_natCast]

/-- Below the zero-digit boundary, a confined prefix forces the integer residue zero. -/
theorem prefix_zero_residue {N g : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (small : ∀ j ≤ N, x * (3 / 2 : ℝ) ^ j < 1 / 2)
    (hprefix : Prefix N ((g : ℝ) + x)) :
    2 ^ N ∣ g := by
  induction N with
  | zero => simp
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (fun j hj => small j (by omega))
      ⟨hprefix.1, fun j hj => hprefix.2 j (by omega)⟩
    have hq' : (g : ℝ) = (2 : ℝ) ^ n * q := by exact_mod_cast hq
    have hf := hprefix.2 (n + 1) le_rfl
    rw [hq', dyadic_step_fract] at hf
    have hh := small (n + 1) le_rfl
    have hy : 0 ≤ x * (3 / 2 : ℝ) ^ (n + 1) := by positivity
    have hqeven : q % 2 = 0 := by
      by_contra! h
      have he : q % 2 = 1 := by omega
      rw [he, Nat.cast_one, fract_of_interval (by linarith) (by linarith)] at hf
      linarith
    obtain ⟨p, hp⟩ := Nat.dvd_of_mod_eq_zero hqeven
    exact ⟨p, by rw [hq, hp, pow_succ]; ring⟩

/-- The adjacent cylinder has residue (2^n) modulo (2^{n+1}). -/
theorem prefix_shock_residue {n g : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (small : ∀ j ≤ n, x * (3 / 2 : ℝ) ^ j < 1 / 2)
    (hl : 1 / 2 ≤ x * (3 / 2 : ℝ) ^ (n + 1))
    (hu : x * (3 / 2 : ℝ) ^ (n + 1) < 1)
    (hprefix : Prefix (n + 1) ((g : ℝ) + x)) :
    ∃ p : ℕ, g = 2 ^ (n + 1) * p + 2 ^ n := by
  obtain ⟨q, hq⟩ := prefix_zero_residue hx small
    ⟨hprefix.1, fun j hj => hprefix.2 j (by omega)⟩
  have hq' : (g : ℝ) = (2 : ℝ) ^ n * q := by exact_mod_cast hq
  have hf := hprefix.2 (n + 1) le_rfl
  rw [hq', dyadic_step_fract] at hf
  have hqodd : q % 2 = 1 := by
    by_contra! h
    have he : q % 2 = 0 := by omega
    rw [he, Nat.cast_zero, zero_div, add_zero, fract_of_interval (by linarith) hu] at hf
    linarith
  have hh := Nat.mod_add_div q 2
  rw [hqodd] at hh
  refine ⟨q / 2, ?_⟩
  calc
    g = 2 ^ n * q := hq
    _ = 2 ^ n * (1 + 2 * (q / 2)) := congrArg (2 ^ n * ·) hh.symm
    _ = _ := by rw [pow_succ]; ring


private theorem half_translate_zero {t : ℝ}
    (h : ∀ y : ℝ, 0 ≤ y → y < 1 / 2 → Int.fract (t + y) < 1 / 2) :
    Int.fract t = 0 := by
  have hq := Int.fract_nonneg t
  have hq' : Int.fract t < 1 / 2 := by simpa using h 0 (by norm_num) (by norm_num)
  by_contra hne
  have hpos := lt_of_le_of_ne hq (Ne.symm hne)
  have hc := h (1 / 2 - Int.fract t) (by linarith) (by linarith)
  rw [← fract_add_fract_left, add_sub_cancel] at hc
  norm_num [fract_of_interval] at hc

private theorem antipodal_not_both {t : ℝ}
    (h : Int.fract t < 1 / 2) : ¬ Int.fract (t + 1 / 2) < 1 / 2 := by
  intro hc
  rw [← fract_add_fract_left, fract_of_interval
    (by linarith [Int.fract_nonneg t]) (by linarith)] at hc
  linarith [Int.fract_nonneg t]

private theorem observe_zero {k N m : ℕ} {a t : ℝ}
    (hk : k ≤ N) (ha : a * (2 : ℝ) ^ k = m)
    (h : ∀ X, Prefix N X → Int.fract (a * X + t) < 1 / 2)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1 / 2) :
    Int.fract (t + (a / (3 / 2 : ℝ) ^ k) * y) < 1 / 2 := by
  let x := y / (3 / 2 : ℝ) ^ k
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hscale : x * (3 / 2 : ℝ) ^ k = y := by
    dsimp [x]
    field_simp
  have hsmall (j : ℕ) (hj : j ≤ k) : x * (3 / 2 : ℝ) ^ j < 1 / 2 := by
    have hpow : (3 / 2 : ℝ) ^ j ≤ (3 / 2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hj
    exact (mul_le_mul_of_nonneg_left hpow hx).trans_lt (hscale ▸ hy')
  obtain ⟨g, _, hprefix⟩ := finite_fraction_projection N hx (by simpa using hsmall 0 (Nat.zero_le _))
  obtain ⟨q, hq⟩ := prefix_zero_residue hx hsmall
    ⟨hprefix.1, fun j hj => hprefix.2 j (hj.trans hk)⟩
  have hq' : (g : ℝ) = (2 : ℝ) ^ k * q := by exact_mod_cast hq
  have he : a * ((g : ℝ) + x) + t =
      (t + (a / (3 / 2 : ℝ) ^ k) * y) + ((m * q : ℕ) : ℝ) := by
    rw [hq']; push_cast; dsimp [x]
    linear_combination (q : ℝ) * ha
  have hh := h _ hprefix
  rwa [he, Int.fract_add_natCast] at hh

private theorem observe_shock {n N m : ℕ} {a t : ℝ}
    (hk : n + 1 ≤ N) (ha : a * (2 : ℝ) ^ (n + 1) = m) (hm : m % 2 = 1)
    (h : ∀ X, Prefix N X → Int.fract (a * X + t) < 1 / 2)
    {y : ℝ} (hy : 1 / 2 ≤ y) (hy' : y < 3 / 4) :
    Int.fract (t + 1 / 2 + (a / (3 / 2 : ℝ) ^ (n + 1)) * y) < 1 / 2 := by
  let x := y / (3 / 2 : ℝ) ^ (n + 1)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hscale : x * (3 / 2 : ℝ) ^ (n + 1) = y := by
    dsimp [x]
    field_simp
  have hsmall (j : ℕ) (hj : j ≤ n) : x * (3 / 2 : ℝ) ^ j < 1 / 2 := by
    have hpow : (3 / 2 : ℝ) ^ j ≤ (3 / 2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hj
    have he : x * (3 / 2 : ℝ) ^ n * (3 / 2 : ℝ) = y := by rw [mul_assoc, ← pow_succ, hscale]
    linarith [mul_le_mul_of_nonneg_left hpow hx]
  obtain ⟨g, _, hprefix⟩ := finite_fraction_projection N hx (by simpa using hsmall 0 (Nat.zero_le _))
  obtain ⟨q, hq⟩ := prefix_shock_residue hx hsmall
    (hscale ▸ hy) (by rw [hscale]; linarith)
    ⟨hprefix.1, fun j hj => hprefix.2 j (hj.trans hk)⟩
  have hq' : (g : ℝ) = (2 : ℝ) ^ (n + 1) * q + (2 : ℝ) ^ n := by exact_mod_cast hq
  have hm₂ : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
    have he := Nat.mod_add_div m 2
    rw [hm] at he
    exact_mod_cast he.symm.trans (Nat.add_comm _ _)
  have ha' : a * (2 : ℝ) ^ n = (m : ℝ) / 2 := by
    rw [pow_succ] at ha
    linarith
  have he : a * ((g : ℝ) + x) + t =
      (t + 1 / 2 + (a / (3 / 2 : ℝ) ^ (n + 1)) * y) + ((m * q + m / 2 : ℕ) : ℝ) := by
    rw [hq']; push_cast; dsimp [x]
    linear_combination (q : ℝ) * ha + ha' + hm₂ / 2
  have hh := h _ hprefix
  rwa [he, Int.fract_add_natCast] at hh

/-- All first-cut tests pin the phase of a positive dyadic affine transfer. -/
theorem dyadic_transfer_phase {a t : ℝ} {k N m : ℕ}
    (ha₀ : 0 < a) (hk : k ≤ N) (ha : a * (2 : ℝ) ^ k = m)
    (hm : k = 0 ∨ m % 2 = 1)
    (h : ∀ X, Prefix N X → Int.fract (a * X + t) < 1 / 2) :
    (a = (3 / 2 : ℝ) ^ k ∧ Int.fract t = 0) ∨
      (a < (3 / 2 : ℝ) ^ k ∧ Int.fract t = 1 / 2 - a / (3 / 2 : ℝ) ^ k / 2) := by
  let w := a / (3 / 2 : ℝ) ^ k
  have hp : 0 < (3 / 2 : ℝ) ^ k := by positivity
  have hw : 0 < w := div_pos ha₀ hp
  have hz {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1 / 2) :
      Int.fract (t + w * y) < 1 / 2 := observe_zero hk ha h hy hy'
  have hwle : w ≤ 1 := by
    by_contra! ht
    have hh : (1 / 2 : ℝ) / w < 1 / 2 := (div_lt_iff₀ hw).mpr (by linarith)
    have htest := hz (div_nonneg (by norm_num) hw.le) hh
    have he : w * ((1 / 2 : ℝ) / w) = 1 / 2 := by field_simp
    rw [he] at htest
    exact antipodal_not_both (by simpa using hz (y := 0) (by norm_num) (by norm_num)) htest
  by_cases he : w = 1
  · left
    refine ⟨(div_eq_iff hp.ne').mp he |>.trans (one_mul _), half_translate_zero ?_⟩
    intro y hy hy'
    simpa [he] using hz hy hy'
  · have hlt : w < 1 := lt_of_le_of_ne hwle he
    have halt : a < (3 / 2 : ℝ) ^ k := by have ht := (div_lt_iff₀ hp).mp hlt; simpa using ht
    cases k with
    | zero =>
      simp at ha halt
      have hmpos : 0 < m := by exact_mod_cast (ha ▸ ha₀ : (0 : ℝ) < m)
      have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
      linarith
    | succ n =>
      have hmod : m % 2 = 1 := hm.resolve_left (Nat.succ_ne_zero _)
      have hshock {y : ℝ} (hy : 1 / 2 ≤ y) (hy' : y < 3 / 4) :
          Int.fract (t + 1 / 2 + w * y) < 1 / 2 := observe_shock hk ha hmod h hy hy'
      have hphase : Int.fract (t + w / 2) = 1 / 2 := by
        apply antipodal_phase (e := w / 4) (by positivity)
        · intro z hzpos hzlt
          have hc : z / w < 1 / 4 := (div_lt_iff₀ hw).mpr (by linarith)
          have ht := hz (y := 1 / 2 - z / w) (by linarith) (by linarith [div_pos hzpos hw])
          convert ht using 2
          field_simp
          ring
        · intro z hzpos hzlt
          have hc : z / w < 1 / 4 := (div_lt_iff₀ hw).mpr (by linarith)
          have ht := hshock (y := 1 / 2 + z / w) (by linarith [div_pos hzpos hw]) (by linarith)
          convert ht using 2
          field_simp
          ring
      have ht' : t = (1 / 2 - w / 2) + (⌊t + w / 2⌋ : ℝ) := by
        unfold Int.fract at hphase
        linarith
      refine Or.inr ⟨halt, ?_⟩
      rw [ht', Int.fract_add_intCast, fract_of_interval (by linarith) (by linarith)]


private theorem reduce_dyadic {a : ℝ} {N m : ℕ}
    (ha : a * (2 : ℝ) ^ N = m) :
    ∃ k ≤ N, ∃ p : ℕ, a * (2 : ℝ) ^ k = p ∧ (k = 0 ∨ p % 2 = 1) := by
  induction N generalizing m with
  | zero => exact ⟨0, le_rfl, m, ha, Or.inl rfl⟩
  | succ n ih =>
    by_cases h : m % 2 = 0
    · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
      have hq' : (m : ℝ) = 2 * q := by exact_mod_cast hq
      rw [pow_succ, hq'] at ha
      obtain ⟨k, hk, p, hp, hs⟩ := ih (m := q) (by linarith)
      exact ⟨k, hk.trans (Nat.le_succ _), p, hp, hs⟩
    · exact ⟨n + 1, le_rfl, m, ha, Or.inr (by omega)⟩

private theorem second_cut_transfer {N : ℕ} {a b : ℝ} {m : ℤ}
    (ha : a * (2 : ℝ) ^ N = m)
    (h : ∀ X, Prefix N X → Int.fract ((3 / 2 : ℝ) * (a * X + b)) < 1 / 2) :
    ∀ X, Prefix N X → Int.fract (a * X + (3 / 2 : ℝ) * b) < 1 / 2 := by
  intro X hX
  let g := ⌊X⌋.toNat
  let x := Int.fract X
  have hg : (g : ℤ) = ⌊X⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hX.1.le)
  have he : X = (g : ℝ) + x := by
    dsimp [x]
    rw [← Int.cast_natCast, hg, Int.fract]
    ring
  let j := (3 - g % 3) % 3
  let G := g + 4 ^ N * j
  have hmod : G % 3 = 0 := by
    dsimp [G]
    rw [Nat.add_mod, Nat.mul_mod (4 ^ N), four_pow_mod_three, one_mul]
    dsimp [j]
    omega
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  let Y := X + (2 : ℝ) ^ N * ((2 ^ N * j : ℕ) : ℝ)
  have hY : Prefix N Y := prefix_add_stride hX _
  have hYeq : Y = (3 : ℝ) * q + x := by
    have hG : (G : ℝ) = (3 : ℝ) * q := by exact_mod_cast hq
    dsimp only [Y]
    rw [he]
    dsimp [G] at hG
    push_cast at *
    have hf : (4 : ℝ) ^ N = (2 : ℝ) ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
    rw [hf] at hG
    linarith
  let U := (2 / 3 : ℝ) * Y
  have hU : Prefix N U := by
    refine ⟨by dsimp [U]; have := hY.1; positivity, ?_⟩
    intro k hk
    cases k with
    | zero =>
      have hUeq : U = (2 / 3 : ℝ) * x + ((2 * q : ℕ) : ℝ) := by
        dsimp [U]; rw [hYeq]; push_cast; ring
      simp only [pow_zero, mul_one]
      rw [hUeq, Int.fract_add_natCast, fract_of_interval]
      · have hx : x < 1 / 2 := by simpa [x] using hX.2 0 (Nat.zero_le _)
        linarith
      · dsimp [x]; positivity
      · have hx : x < 1 / 2 := by simpa [x] using hX.2 0 (Nat.zero_le _)
        linarith
    | succ k =>
      have hUeq : U * (3 / 2 : ℝ) ^ (k + 1) = Y * (3 / 2 : ℝ) ^ k := by
        dsimp [U]; rw [pow_succ]; ring
      rw [hUeq]
      exact hY.2 k (by omega)
  have hUeq : (3 / 2 : ℝ) * (a * U + b) =
      (a * X + (3 / 2 : ℝ) * b) + ((m * ((2 ^ N * j : ℕ) : ℤ) : ℤ) : ℝ) := by
    dsimp only [U, Y]
    rw [Int.cast_mul, Int.cast_natCast]
    linear_combination (((2 ^ N * j : ℕ) : ℝ)) * ha
  have htest := h U hU
  rwa [hUeq, Int.fract_add_intCast] at htest

/-- The only affine maps of positive slope whose first two output cuts can be
certified uniformly by finite input lookahead are forward shifts with even
integer translation. -/
theorem affine_two_cut_rigidity {a b : ℝ} (ha₀ : 0 < a) :
    (∃ N, ∀ X, Prefix N X →
      Int.fract (a * X + b) < 1 / 2 ∧ Int.fract ((3 / 2 : ℝ) * (a * X + b)) < 1 / 2) ↔
      ∃ k : ℕ, ∃ t : ℤ, a = (3 / 2 : ℝ) ^ k ∧ b = 2 * t := by
  constructor
  · rintro ⟨N, hf⟩
    have h₀ (X : ℝ) (hp : Prefix N X) := (hf X hp).1
    obtain ⟨m, hm⟩ := affine_transfer_dyadic h₀
    have hmpos : 0 < m := by
      have hp : (0 : ℝ) < a * 2 ^ N := by positivity
      exact_mod_cast hm ▸ hp
    have hmn : a * (2 : ℝ) ^ N = m.toNat := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hmpos.le, hm]
    obtain ⟨k, hk, p, hp, hpodd⟩ := reduce_dyadic hmn
    have h₁ := second_cut_transfer hm (fun X hX => (hf X hX).2)
    have phase₀ := dyadic_transfer_phase ha₀ hk hp hpodd h₀
    have phase₁ := dyadic_transfer_phase ha₀ hk hp hpodd h₁
    rcases phase₀ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hb' : Int.fract ((3 / 2 : ℝ) * b) = 0 := by
        rcases phase₁ with h₁' | h₁'
        · exact h₁'.2
        · linarith [h₁'.1]
      use k, ⌊(3 / 2 : ℝ) * b⌋ - ⌊b⌋
      refine ⟨ha, ?_⟩
      push_cast
      unfold Int.fract at hb hb'
      linarith
    · have hb' : Int.fract ((3 / 2 : ℝ) * b) = 1 / 2 - a / (3 / 2 : ℝ) ^ k / 2 := by
        rcases phase₁ with h₁' | h₁'
        · linarith [h₁'.1]
        · exact h₁'.2
      have hn := consecutive_equal_phase hb hb'
      have ht : a / (3 / 2 : ℝ) ^ k < 1 := (div_lt_iff₀ (by positivity)).mpr (by simpa using ha)
      linarith
  · rintro ⟨k, t, rfl, rfl⟩
    refine ⟨k + 1, fun X hX => ⟨?_, ?_⟩⟩
    · have he : (3 / 2 : ℝ) ^ k * X + 2 * (t : ℝ) =
          X * (3 / 2 : ℝ) ^ k + ((2 * t : ℤ) : ℝ) := by push_cast; ring
      rw [he, Int.fract_add_intCast]
      exact hX.2 k (Nat.le_succ _)
    · have he : (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * X + 2 * (t : ℝ)) =
          X * (3 / 2 : ℝ) ^ (k + 1) + ((3 * t : ℤ) : ℝ) := by
        rw [pow_succ]; push_cast; ring
      rw [he, Int.fract_add_intCast]
      exact hX.2 (k + 1) le_rfl


/-- Uniform finite certification of every output prefix leaves exactly the
forward shifts. In particular, this class of affine rules cannot descend. -/
theorem affine_all_cut_rigidity {a b : ℝ} (ha : 0 < a) :
    (∀ M : ℕ, ∃ N : ℕ, ∀ X, Prefix N X → ∀ j ≤ M,
      Int.fract ((a * X + b) * (3 / 2 : ℝ) ^ j) < 1 / 2) ↔
      ∃ k : ℕ, a = (3 / 2 : ℝ) ^ k ∧ b = 0 := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := h 1
    have htwo := (affine_two_cut_rigidity (b := b) ha).mp
      ⟨N, fun X hX => ⟨by simpa using hN X hX 0 (by decide),
        by simpa [mul_comm] using hN X hX 1 le_rfl⟩⟩
    obtain ⟨k, t, hka, htb⟩ := htwo
    have hz (j : ℕ) : Int.fract (b * (3 / 2 : ℝ) ^ j) = 0 := by
      obtain ⟨N', hN'⟩ := h j
      let L := max N' (k + j)
      have htest (X : ℝ) (hX : Prefix L X) :
          Int.fract ((3 / 2 : ℝ) ^ (k + j) * X + b * (3 / 2 : ℝ) ^ j) < 1 / 2 := by
        have hp := hN' X ⟨hX.1, fun l hl => hX.2 l (hl.trans (le_max_left _ _))⟩ j le_rfl
        rw [hka] at hp
        convert hp using 2
        rw [pow_add]
        ring
      have hcoef : (3 / 2 : ℝ) ^ (k + j) * 2 ^ (k + j) = ((3 ^ (k + j) : ℕ) : ℝ) := by
        push_cast
        rw [← mul_pow]
        norm_num
      apply half_translate_zero
      intro y hy hy'
      have hw := observe_zero (le_max_right N' (k + j)) hcoef htest hy hy'
      simpa using hw
    refine ⟨k, hka, ?_⟩
    by_contra hb
    have ht : t ≠ 0 := by
      intro hh
      apply hb
      simp [htb, hh]
    let u := (2 * t).natAbs
    have hu : 1 ≤ u := by
      have ht' : 2 * t ≠ 0 := mul_ne_zero (by decide) ht
      exact Nat.one_le_iff_ne_zero.mpr (by simpa [u] using ht')
    have hui : (u : ℝ) = |b| := by
      rw [htb]
      have hv : (u : ℤ) = |2 * t| := Int.natCast_natAbs (2 * t)
      exact_mod_cast hv
    apply GA1.Mahler32BiLocal.mahler32_pos_int_kill hu
    refine ⟨by exact_mod_cast (show 0 < u by omega), ?_⟩
    intro j
    rw [hui]
    have hz' := hz j
    rcases le_total 0 b with hbp | hbn
    · rw [abs_of_nonneg hbp, hz']
      norm_num
    · rw [abs_of_nonpos hbn, neg_mul, Int.fract_neg_eq_zero.mpr hz']
      norm_num
  · rintro ⟨k, rfl, rfl⟩ M
    refine ⟨k + M, fun X hX j hj => ?_⟩
    have he : ((3 / 2 : ℝ) ^ k * X + 0) * (3 / 2 : ℝ) ^ j = X * (3 / 2 : ℝ) ^ (k + j) := by
      rw [pow_add]; ring
    rw [he]
    exact hX.2 (k + j) (by omega)

end GA1.Mahler32AffineRigidity
