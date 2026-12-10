import GA1.Mahler32BilateralReturns

namespace GA1.Mahler32PrimeTargets

open GA1.Mahler32BiLocal GA1.Mahler32GlobalCoupling

/-- The denominator-cleared difference between a word image of a target and the target. -/
def targetNumerator (d : ℕ → ℕ) (n h : ℕ) (a b : ℤ) : ℤ :=
  ((3 : ℤ) ^ h - 2 ^ h) * a + b * (futureSum d n h : ℤ)

/-- Cross-multiplying two visits to a rational target removes the orbit state. -/
theorem rational_target_return {g d : ℕ → ℕ}
    (step : ∀ n, 2 * g (n + 1) = 3 * g n + d n) (n h : ℕ) (a b : ℤ) :
    (2 : ℤ) ^ h * (b * (g (n + h) : ℤ) - a) -
      3 ^ h * (b * (g n : ℤ) - a) = targetNumerator d n h a b := by
  have hu : 2 ^ h * g (n + h) = 3 ^ h * g n + futureSum d n h :=
    mahler32_unroll_exact (g := fun j => g (n + j)) (δ := fun j => d (n + j))
      (fun j => by simpa [Nat.add_assoc] using step (n + j)) h
  have hz : (2 : ℤ) ^ h * g (n + h) = 3 ^ h * g n + futureSum d n h := by
    exact_mod_cast hu
  unfold targetNumerator
  linear_combination b * hz

private theorem word_bound {d : ℕ → ℕ} (digits : ∀ n, d n ≤ 1) (n h : ℕ) :
    (futureSum d n h : ℤ) ≤ 3 ^ h - 2 ^ h := by
  have hu : futureSum d n h + 2 ^ h ≤ 3 ^ h :=
    pastSum_le_pow3_sub_pow2 (δ := fun j => d (n + j)) (fun j => digits (n + j)) h
  have hz : (futureSum d n h : ℤ) + 2 ^ h ≤ 3 ^ h := by exact_mod_cast hu
  omega

/-- Simultaneous divisibility at two visits forces a short word numerator
to vanish, or forces the elapsed gap to pay for the common divisor. -/
theorem rational_target_spacing {g d : ℕ → ℕ}
    (step : ∀ n, 2 * g (n + 1) = 3 * g n + d n) (digits : ∀ n, d n ≤ 1)
    {n h M : ℕ} {a b : ℤ} (hb : 0 ≤ b) (hM : 0 < M)
    (h₁ : (M : ℤ) ∣ b * (g n : ℤ) - a) (h₂ : (M : ℤ) ∣ b * (g (n + h) : ℤ) - a) :
    targetNumerator d n h a b = 0 ∨
      (M : ℤ) ≤ (|a| + b) * ((3 : ℤ) ^ h - 2 ^ h) := by
  by_cases hz : targetNumerator d n h a b = 0
  · exact Or.inl hz
  · right
    have hd : (M : ℤ) ∣ targetNumerator d n h a b := by
      rw [← rational_target_return step]
      exact dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₁ _)
    obtain ⟨z, hr⟩ := hd
    have hz' : z ≠ 0 := by
      intro he
      exact hz (by simp [hr, he])
    have hM' : 0 ≤ (M : ℤ) := by positivity
    have hs : (M : ℤ) ≤ |targetNumerator d n h a b| := by
      rw [hr, abs_mul, abs_of_nonneg hM']
      simpa using mul_le_mul_of_nonneg_left (Int.one_le_abs hz') hM'
    have hp : (2 : ℤ) ^ h ≤ 3 ^ h := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hu := word_bound digits n h
    have hA : 0 ≤ (futureSum d n h : ℤ) := by positivity
    apply hs.trans
    unfold targetNumerator
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp), abs_of_nonneg hb,
      abs_of_nonneg hA, add_mul, mul_comm |a|]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hb)

/-- A target outside the real interval ([-1,0]) is no binary-word return. -/
theorem rational_target_outside_ne {d : ℕ → ℕ} (digits : ∀ n, d n ≤ 1)
    {n h : ℕ} (hh : 0 < h) {a b : ℤ} (hb : 0 ≤ b) (outside : 0 < a ∨ a + b < 0) :
    targetNumerator d n h a b ≠ 0 := by
  have hp : (2 : ℤ) ^ h < 3 ^ h := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have hD := sub_pos.mpr hp
  have hA : 0 ≤ (futureSum d n h : ℤ) := by positivity
  unfold targetNumerator
  rcases outside with ha | ha
  · exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hD ha) (mul_nonneg hb hA))
  · apply ne_of_lt
    calc
      _ ≤ (3 ^ h - 2 ^ h : ℤ) * a + b * (3 ^ h - 2 ^ h) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (word_bound digits n h) hb)
      _ = (3 ^ h - 2 ^ h : ℤ) * (a + b) := by ring
      _ < 0 := mul_neg_of_pos_of_neg hD ha

/-- A nonzero first coordinate coefficient in a rational hyperplane would
have to absorb the growing dyadic scale. -/
theorem hyperplane_dyadic_divisor {n : ℕ} {A B C G : ℤ}
    (zero : A * 3 ^ n + B * 2 ^ n + C * (2 ^ n * G) = 0) :
    (2 : ℤ) ^ n ∣ A := by
  have ha : A * 3 ^ n = 2 ^ n * (-B - C * G) := by linear_combination zero
  have hc : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  apply (hc.pow : IsCoprime ((2 : ℤ) ^ n) (3 ^ n)).dvd_of_dvd_mul_left
  rw [mul_comm, ha]
  exact dvd_mul_right _ _

/-- Unless all coefficients vanish, large ternary-dyadic orbit vectors lie
outside the fixed hyperplane. No algebraicity of their limiting ratio is needed. -/
theorem fixed_hyperplane_escape {n G : ℕ} {A B C : ℤ}
    (hn : A.natAbs < 2 ^ n) (hG : B.natAbs < G)
    (coeff : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    A * (3 : ℤ) ^ n + B * 2 ^ n + C * (2 ^ n * (G : ℤ)) ≠ 0 := by
  intro hz
  have hd := hyperplane_dyadic_divisor hz
  have hA : A = 0 := by
    by_contra h
    obtain ⟨q, hq⟩ := hd
    have hq' : q ≠ 0 := by
      intro hzq
      exact h (by simp [hq, hzq])
    have hnq : 0 < q.natAbs := Int.natAbs_pos.mpr hq'
    have habs := congrArg Int.natAbs hq
    norm_num [Int.natAbs_mul, Int.natAbs_pow] at habs
    rw [habs] at hn
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ hnq)) hn
  rw [hA, zero_mul, zero_add, show B * (2 : ℤ) ^ n + C * (2 ^ n * (G : ℤ)) =
    (2 : ℤ) ^ n * (B + C * G) by ring] at hz
  have hb : B + C * (G : ℤ) = 0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
  have hC : C = 0 := by
    by_contra h
    have habs := congrArg Int.natAbs (show B = -(C * (G : ℤ)) by linarith)
    simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at habs
    have hp : 0 < C.natAbs := Int.natAbs_pos.mpr h
    rw [habs] at hG
    exact (not_lt_of_ge (Nat.le_mul_of_pos_left _ hp)) hG
  simp [hA, hC, show B = 0 by simpa [hC] using hb] at coeff

/-- The archimedean row after multiplying by the dyadic denominator. -/
theorem mahler32_archimedean_row {ξ : ℝ} (hZ : IsMahlerZ ξ) (n : ℕ) :
    |(2 : ℝ) ^ n * gOrbit ξ n - ξ * 3 ^ n| < (2 : ℝ) ^ n / 2 := by
  have he := gOrbit_add_rOrbit hZ.1 n
  have hr : 0 ≤ rOrbit ξ n := Int.fract_nonneg _
  have hhalf : rOrbit ξ n < 1 / 2 := hZ.2 n
  rw [div_pow] at he
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hmul : (2 : ℝ) ^ n * ((gOrbit ξ n : ℝ) + rOrbit ξ n) = ξ * 3 ^ n := by
    rw [he]
    field_simp
  have hw : (2 : ℝ) ^ n * gOrbit ξ n - ξ * 3 ^ n = -((2 : ℝ) ^ n * rOrbit ξ n) := by
    rw [← hmul]
    ring
  rw [hw, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hr)]
  simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left hhalf (show 0 < (2 : ℝ) ^ n by positivity)


/-- A deep dyadic match to a rational-state trajectory with an odd common
denominator fixes its future digits up to that depth. -/
theorem dyadic_target_future {u v : ℕ → ℤ} {d e : ℕ → ℕ} {b : ℤ}
    (hb : ¬ (2 : ℤ) ∣ b)
    (du : ∀ n, d n ≤ 1) (dv : ∀ n, e n ≤ 1)
    (hu : ∀ n, 2 * u (n + 1) = 3 * u n + b * d n)
    (hv : ∀ n, 2 * v (n + 1) = 3 * v n + b * e n)
    {n L : ℕ} (close : (2 : ℤ) ^ L ∣ u n - v n) :
    ∀ j < L, d (n + j) = e (n + j) := by
  induction L generalizing n with
  | zero => omega
  | succ L ih =>
    have he : (2 : ℤ) * (u (n + 1) - v (n + 1)) =
        3 * (u n - v n) + b * ((d n : ℤ) - e n) := by
      linear_combination hu n - hv n
    have h₂ : (2 : ℤ) ∣ u n - v n :=
      (show (2 : ℤ) ∣ 2 ^ (L + 1) by rw [pow_succ']; exact dvd_mul_right _ _).trans close
    have hd' : (2 : ℤ) ∣ b * ((d n : ℤ) - e n) := by
      have hh := dvd_sub (dvd_mul_right (2 : ℤ) (u (n + 1) - v (n + 1)))
        (dvd_mul_of_dvd_right h₂ 3)
      rwa [he, add_sub_cancel_left] at hh
    have ht : ((d n : ℤ) - e n) = 0 := by
      have ha : d n = 0 ∨ d n = 1 := by have := du n; omega
      have hb' : e n = 0 ∨ e n = 1 := by have := dv n; omega
      rcases ha with ha | ha <;> rcases hb' with hb' | hb' <;> simp [ha, hb', hb, dvd_neg] at *
    have hd : d n = e n := by exact_mod_cast sub_eq_zero.mp ht
    rw [ht, mul_zero, add_zero] at he
    obtain ⟨q, hq⟩ := close
    have hn : (2 : ℤ) ^ L ∣ u (n + 1) - v (n + 1) := by
      refine ⟨3 * q, ?_⟩
      have hf : 2 * (u (n + 1) - v (n + 1)) = 2 * (2 ^ L * (3 * q)) := by
        rw [he, hq, pow_succ]
        ring
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hf
    intro j hj
    cases j with
    | zero => simpa using hd
    | succ j =>
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih hn j (by omega)

/-- A deep ternary match to a rational-state trajectory with denominator prime
to 3 fixes its past digits up to that depth. -/
theorem ternary_target_past {u v : ℕ → ℤ} {d e : ℕ → ℕ} {b : ℤ}
    (hb : ¬ (3 : ℤ) ∣ b)
    (du : ∀ n, d n ≤ 1) (dv : ∀ n, e n ≤ 1)
    (hu : ∀ n, 2 * u (n + 1) = 3 * u n + b * d n)
    (hv : ∀ n, 2 * v (n + 1) = 3 * v n + b * e n)
    {n L : ℕ} (close : (3 : ℤ) ^ L ∣ u (n + L) - v (n + L)) :
    ∀ j < L, d (n + j) = e (n + j) := by
  induction L with
  | zero => omega
  | succ L ih =>
    have hnL : n + (L + 1) = n + L + 1 := by omega
    rw [hnL] at close
    have he : (2 : ℤ) * (u (n + L + 1) - v (n + L + 1)) =
        3 * (u (n + L) - v (n + L)) + b * ((d (n + L) : ℤ) - e (n + L)) := by
      linear_combination hu (n + L) - hv (n + L)
    have h₃ : (3 : ℤ) ∣ u (n + L + 1) - v (n + L + 1) :=
      (show (3 : ℤ) ∣ 3 ^ (L + 1) by rw [pow_succ']; exact dvd_mul_right _ _).trans close
    have hd' : (3 : ℤ) ∣ b * ((d (n + L) : ℤ) - e (n + L)) := by
      have hh := dvd_sub (dvd_mul_of_dvd_right h₃ 2)
        (dvd_mul_right (3 : ℤ) (u (n + L) - v (n + L)))
      rwa [he, add_sub_cancel_left] at hh
    have ht : ((d (n + L) : ℤ) - e (n + L)) = 0 := by
      have ha : d (n + L) = 0 ∨ d (n + L) = 1 := by have := du (n + L); omega
      have hb' : e (n + L) = 0 ∨ e (n + L) = 1 := by have := dv (n + L); omega
      rcases ha with ha | ha <;> rcases hb' with hb' | hb' <;> simp [ha, hb', hb, dvd_neg] at *
    have hd : d (n + L) = e (n + L) := by exact_mod_cast sub_eq_zero.mp ht
    rw [ht, mul_zero, add_zero] at he
    obtain ⟨q, hq⟩ := close
    have hp : (3 : ℤ) ^ L ∣ u (n + L) - v (n + L) := by
      refine ⟨2 * q, ?_⟩
      have hf : 3 * (u (n + L) - v (n + L)) = 3 * (3 ^ L * (2 * q)) := by
        rw [← he, hq, pow_succ]
        ring
      exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) hf
    intro j hj
    rcases lt_or_eq_of_le (show j ≤ L by omega) with hlt | rfl
    · exact ih hp j hlt
    · exact hd


/-- Fixed-coefficient subtraction of two rounded orbit rows cancels the real
parameter, including when that parameter is transcendental. -/
theorem mahler32_compare_archimedean_rows {ξ : ℝ} (hZ : IsMahlerZ ξ) {m n : ℕ}
    (hmn : m ≤ n) (u : ℝ) :
    (3 : ℝ) ^ (n - m) * 2 ^ m * ((gOrbit ξ m : ℝ) - u) -
        2 ^ n * gOrbit ξ n =
      2 ^ n * rOrbit ξ n - 3 ^ (n - m) * 2 ^ m * (rOrbit ξ m + u) := by
  have scale (l : ℕ) :
      (2 : ℝ) ^ l * ((gOrbit ξ l : ℝ) + rOrbit ξ l) = ξ * 3 ^ l := by
    rw [gOrbit_add_rOrbit hZ.1 l, div_pow]
    field_simp
  have ht := scale m
  have hternary : (3 : ℝ) ^ (n - m) * 3 ^ m = 3 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have he := scale n
  rw [← hternary] at he
  linear_combination (3 : ℝ) ^ (n - m) * ht - he

end GA1.Mahler32PrimeTargets
