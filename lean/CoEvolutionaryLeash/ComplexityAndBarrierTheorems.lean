import Mathlib

/-!
# Unconditional Complexity Bounds, Periodic Elimination, and Exact Barrier Theorems for Benchmark B

Formalizes the unconditional theorems and exact barrier identities discovered in Rounds 2–3:
1. `benchmark_b_u_recurrence`: Exact reduction of Benchmark B to `2^{k_{m+1}} u_{m+1} = 3^{k_m} u_m + 1`.
2. `mahler_orbit_step_diff` & `mahler_orbit_divisibility`: Equal length-`L` future words at `m₁ < m₂`
   force `2^L ∣ (y m₂ - y m₁)`.
3. `mahler_orbit_strict_mono` & `mahler_orbit_upper_bound`: `y m₁ < y m₂` and `2^t (y t + 1) ≤ 3^t (y 0 + 1)`.
4. `theorem_A_factor_repetition_bound`: Any length-`L` factor repeat at `m₁ < m₂` forces
   `2^(L + m₂) < 3^m₂ * (y 0 + 1)` (yielding `dio(ε) ≤ log₂ 3 ≈ 1.5849625`).
5. `theorem_B_subword_complexity_bound`: If the length-`L` factors at `{0, ..., M}` have cardinality `≤ M`,
   then `2^(L + M) < 3^M * (y 0 + 1)` (yielding `liminf p_ε(L)/L ≥ 1/(log₂ 3 - 1) ≈ 1.70951129`).
6. `no_ultimately_periodic_itinerary`: Unconditional elimination of all ultimately periodic itineraries.
7. `diam_SK_exact_excess`: For all `K ≥ 1`,
   `diam(S_K) - 1/3 = (1/9) * (4/9)^K / ((1 - (2/3)^K) * (1 - (2/3)^(K+1))) > 0`.
8. `pade_product_formula_duality`: For all `N ≤ D_A + D_B`,
   `(3^D_A / 2^N) * (3^D_B * (2/3)^N) = 3^(D_A + D_B - N) ≥ 1`, proving 2-adic and Archimedean
   vanishing in the Siegel-lemma Padé regime are strictly mutually exclusive.
-/

namespace ComplexityAndBarrierTheorems

/-- Exact reduction of a Benchmark B step `3*G_m + 1 = 2^k * u_m`, `G_{m+1} = 3^(k-1) * u_m`
to the bare-metal recurrence `2^{k'} u_{m+1} = 3^k u_m + 1`. -/
theorem benchmark_b_u_recurrence (G_m G_next u_m u_next k k_next : ℕ)
    (hk : 1 ≤ k)
    (h1 : 3 * G_m + 1 = 2 ^ k * u_m)
    (h2 : G_next = 3 ^ (k - 1) * u_m)
    (h3 : 3 * G_next + 1 = 2 ^ k_next * u_next) :
    2 ^ k * G_next = 3 ^ k * G_m + 3 ^ (k - 1) ∧
    2 ^ k_next * u_next = 3 ^ k * u_m + 1 := by
  have h3k : 3 * 3 ^ (k - 1) = 3 ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  constructor
  · calc 2 ^ k * G_next = 3 ^ (k - 1) * (2 ^ k * u_m) := by rw [h2]; ring
      _ = 3 ^ (k - 1) * (3 * G_m + 1) := by rw [← h1]
      _ = (3 * 3 ^ (k - 1)) * G_m + 3 ^ (k - 1) := by ring
      _ = 3 ^ k * G_m + 3 ^ (k - 1) := by rw [h3k]
  · calc 2 ^ k_next * u_next = 3 * G_next + 1 := h3.symm
      _ = (3 * 3 ^ (k - 1)) * u_m + 1 := by rw [h2]; ring
      _ = 3 ^ k * u_m + 1 := by rw [h3k]

/-- Single-step Mahler orbit identity: if `2 * y (t + 1) = 3 * y t + ε t` and two positions
`m₁, m₂` share the same length-`L` future word, then `2^L * (y (m₂ + L) - y (m₁ + L)) = 3^L * (y m₂ - y m₁)`. -/
theorem mahler_orbit_step_diff (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (m₁ m₂ L : ℕ)
    (hmatch : ∀ j < L, ε (m₁ + j) = ε (m₂ + j)) :
    2 ^ L * ((y (m₂ + L) : ℤ) - y (m₁ + L)) = 3 ^ L * ((y m₂ : ℤ) - y m₁) := by
  induction L with
  | zero => simp
  | succ k ih =>
    have hmatch_k : ∀ j < k, ε (m₁ + j) = ε (m₂ + j) := fun j hj => hmatch j (Nat.lt_succ_of_lt hj)
    have ih' := ih hmatch_k
    have hstep1 : (2 : ℤ) * y (m₁ + k + 1) = 3 * y (m₁ + k) + ε (m₁ + k) := by
      exact_mod_cast hrec (m₁ + k)
    have hstep2 : (2 : ℤ) * y (m₂ + k + 1) = 3 * y (m₂ + k) + ε (m₂ + k) := by
      exact_mod_cast hrec (m₂ + k)
    have heps : (ε (m₁ + k) : ℤ) = ε (m₂ + k) := by
      exact_mod_cast hmatch k (Nat.lt_succ_self k)
    have hdiff : (2 : ℤ) * ((y (m₂ + k + 1) : ℤ) - y (m₁ + k + 1)) =
        3 * ((y (m₂ + k) : ℤ) - y (m₁ + k)) := by
      linarith
    calc (2 : ℤ) ^ (k + 1) * ((y (m₂ + (k + 1)) : ℤ) - y (m₁ + (k + 1)))
        = 2 ^ k * (2 * ((y (m₂ + k + 1) : ℤ) - y (m₁ + k + 1))) := by
          rw [pow_succ, ← add_assoc, ← add_assoc]; ring
      _ = 2 ^ k * (3 * ((y (m₂ + k) : ℤ) - y (m₁ + k))) := by rw [hdiff]
      _ = 3 * (2 ^ k * ((y (m₂ + k) : ℤ) - y (m₁ + k))) := by ring
      _ = 3 * (3 ^ k * ((y m₂ : ℤ) - y m₁)) := by rw [ih']
      _ = 3 ^ (k + 1) * ((y m₂ : ℤ) - y m₁) := by rw [pow_succ]; ring

/-- Divisibility consequence: equal length-`L` future words at `m₁, m₂` force `2^L ∣ (y m₂ - y m₁)`. -/
theorem mahler_orbit_divisibility (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (m₁ m₂ L : ℕ)
    (hmatch : ∀ j < L, ε (m₁ + j) = ε (m₂ + j)) :
    (2 : ℤ) ^ L ∣ ((y m₂ : ℤ) - y m₁) := by
  have h := mahler_orbit_step_diff y ε hrec m₁ m₂ L hmatch
  have hdvd : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ L * ((y m₂ : ℤ) - y m₁) := ⟨_, h.symm⟩
  have hcop : IsCoprime ((2 : ℤ) ^ L) ((3 : ℤ) ^ L) := by
    have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
    exact h23.pow
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Strict monotonicity of the positive Mahler orbit (`y 0 ≥ 1`). -/
theorem mahler_orbit_strict_mono (y ε : ℕ → ℕ)
    (hy0 : 1 ≤ y 0)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) :
    StrictMono y := by
  have hpos : ∀ t, 1 ≤ y t := by
    intro t
    induction t with
    | zero => exact hy0
    | succ k ih =>
      have hk := hrec k
      omega
  refine strictMono_nat_of_lt_succ (fun t => ?_)
  have ht := hrec t
  have hp := hpos t
  omega

/-- Exact exponential upper bound `2^t * (y t + 1) ≤ 3^t * (y 0 + 1)` when `ε t ≤ 1`. -/
theorem mahler_orbit_upper_bound (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) :
    ∀ t, 2 ^ t * (y t + 1) ≤ 3 ^ t * (y 0 + 1) := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    have hk := hrec k
    have he := heps k
    have hstep : 2 * (y (k + 1) + 1) ≤ 3 * (y k + 1) := by omega
    calc 2 ^ (k + 1) * (y (k + 1) + 1)
        = 2 ^ k * (2 * (y (k + 1) + 1)) := by rw [pow_succ]; ring
      _ ≤ 2 ^ k * (3 * (y k + 1)) := Nat.mul_le_mul_left (2 ^ k) hstep
      _ = 3 * (2 ^ k * (y k + 1)) := by ring
      _ ≤ 3 * (3 ^ k * (y 0 + 1)) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (k + 1) * (y 0 + 1) := by rw [pow_succ]; ring

/-- **Theorem A (Unified Factor-Repetition Bound):**
Any length-`L` factor repeat at `m₁ < m₂` forces `2^(L + m₂) < 3^m₂ * (y 0 + 1)`. -/
theorem theorem_A_factor_repetition_bound (y ε : ℕ → ℕ)
    (hy0 : 1 ≤ y 0)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (m₁ m₂ L : ℕ) (h12 : m₁ < m₂)
    (hmatch : ∀ j < L, ε (m₁ + j) = ε (m₂ + j)) :
    2 ^ (L + m₂) < 3 ^ m₂ * (y 0 + 1) := by
  have hmono := mahler_orbit_strict_mono y ε hy0 hrec
  have hlt : y m₁ < y m₂ := hmono h12
  have hdvd := mahler_orbit_divisibility y ε hrec m₁ m₂ L hmatch
  have hpos_diff : (0 : ℤ) < (y m₂ : ℤ) - y m₁ := by omega
  have hle_diff : (2 : ℤ) ^ L ≤ (y m₂ : ℤ) - y m₁ := Int.le_of_dvd hpos_diff hdvd
  have hlt_y : 2 ^ L < y m₂ + 1 := by
    have : (2 : ℤ) ^ L < (y m₂ : ℤ) + 1 := by linarith
    exact_mod_cast this
  have hub := mahler_orbit_upper_bound y ε heps hrec m₂
  calc 2 ^ (L + m₂) = 2 ^ m₂ * 2 ^ L := by rw [pow_add, mul_comm]
    _ < 2 ^ m₂ * (y m₂ + 1) := Nat.mul_lt_mul_of_pos_left hlt_y (by positivity)
    _ ≤ 3 ^ m₂ * (y 0 + 1) := hub

/-- **Theorem B (Subword Complexity Lower Bound):**
If the map `m ↦ (j : Fin L ↦ ε (m + j))` sends `{0, ..., M}` into a finite set `S` of cardinality `≤ M`,
then `2^(L + M) < 3^M * (y 0 + 1)`. -/
theorem theorem_B_subword_complexity_bound (y ε : ℕ → ℕ)
    (hy0 : 1 ≤ y 0)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L M : ℕ) (S : Finset (Fin L → ℕ))
    (hmaps : ∀ m ∈ Finset.range (M + 1), (fun j : Fin L => ε (m + j.val)) ∈ S)
    (hcard : S.card ≤ M) :
    2 ^ (L + M) < 3 ^ M * (y 0 + 1) := by
  have hlt_card : S.card < (Finset.range (M + 1)).card := by
    rw [Finset.card_range]; omega
  obtain ⟨a, ha, b, hb, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
  rw [Finset.mem_range] at ha hb
  have hpair : ∃ m₁ m₂, m₁ < m₂ ∧ m₂ ≤ M ∧ ∀ j < L, ε (m₁ + j) = ε (m₂ + j) := by
    rcases lt_or_gt_of_ne hne with hab | hba
    · refine ⟨a, b, hab, by omega, fun j hj => ?_⟩
      exact congr_fun heq ⟨j, hj⟩
    · refine ⟨b, a, hba, by omega, fun j hj => ?_⟩
      exact (congr_fun heq ⟨j, hj⟩).symm
  obtain ⟨m₁, m₂, h12, hm2, hmatch⟩ := hpair
  have hA := theorem_A_factor_repetition_bound y ε hy0 heps hrec m₁ m₂ L h12 hmatch
  have h23 : 2 ^ (M - m₂) ≤ 3 ^ (M - m₂) := Nat.pow_le_pow_left (by norm_num) _
  have hmul : 2 ^ (M - m₂) * 2 ^ (L + m₂) < 3 ^ (M - m₂) * (3 ^ m₂ * (y 0 + 1)) := by
    calc 2 ^ (M - m₂) * 2 ^ (L + m₂)
        < 2 ^ (M - m₂) * (3 ^ m₂ * (y 0 + 1)) :=
          Nat.mul_lt_mul_of_pos_left hA (by positivity)
      _ ≤ 3 ^ (M - m₂) * (3 ^ m₂ * (y 0 + 1)) :=
          Nat.mul_le_mul_right _ h23
  have hexp2 : 2 ^ (M - m₂) * 2 ^ (L + m₂) = 2 ^ (L + M) := by
    rw [← pow_add]
    congr 1; omega
  have hexp3 : 3 ^ (M - m₂) * (3 ^ m₂ * (y 0 + 1)) = 3 ^ M * (y 0 + 1) := by
    rw [← mul_assoc, ← pow_add]
    congr 2; omega
  rwa [hexp2, hexp3] at hmul

/-- **Corollary:** No positive Mahler orbit with `ε t ∈ {0, 1}` can have an ultimately periodic
parity sequence. -/
theorem no_ultimately_periodic_itinerary (y ε : ℕ → ℕ)
    (hy0 : 1 ≤ y 0)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (N₀ P : ℕ) (hP : 1 ≤ P)
    (hper : ∀ n, N₀ ≤ n → ε (n + P) = ε n) : False := by
  have hmatch : ∀ L j, j < L → ε (N₀ + j) = ε ((N₀ + P) + j) := by
    intro L j _
    have : (N₀ + P) + j = (N₀ + j) + P := by omega
    rw [this, hper (N₀ + j) (by omega)]
  set L := 3 ^ (N₀ + P) * (y 0 + 1) with hL_def
  have hA := theorem_A_factor_repetition_bound y ε hy0 heps hrec N₀ (N₀ + P) L
    (by omega) (hmatch L)
  have h2L : L < 2 ^ L := Nat.lt_two_pow_self
  have hle : 2 ^ L ≤ 2 ^ (L + (N₀ + P)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Exact `{K, K+1}` Diameter Excess Above FLP's `1/3` Barrier:**
For every `K ≥ 1`, `diam(S_K) - 1/3 = (1/9) * (4/9)^K / ((1 - (2/3)^K) * (1 - (2/3)^(K+1))) > 0`. -/
theorem diam_SK_exact_excess (K : ℕ) (hK : 1 ≤ K) :
    (1 : ℝ) / (3 * (1 - (2 / 3 : ℝ) ^ K)) -
      (2 / 3 : ℝ) ^ K / (3 * (1 - (2 / 3 : ℝ) ^ (K + 1))) - 1 / 3 =
    (1 / 9 : ℝ) * (4 / 9 : ℝ) ^ K /
      ((1 - (2 / 3 : ℝ) ^ K) * (1 - (2 / 3 : ℝ) ^ (K + 1))) ∧
    0 < (1 / 9 : ℝ) * (4 / 9 : ℝ) ^ K /
      ((1 - (2 / 3 : ℝ) ^ K) * (1 - (2 / 3 : ℝ) ^ (K + 1))) := by
  have h23K : (2 / 3 : ℝ) ^ K < 1 := by
    calc (2 / 3 : ℝ) ^ K ≤ (2 / 3 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
      _ < 1 := by norm_num
  have h23K1 : (2 / 3 : ℝ) ^ (K + 1) < 1 := by
    calc (2 / 3 : ℝ) ^ (K + 1) ≤ (2 / 3 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < 1 := by norm_num
  have hd1 : (0 : ℝ) < 1 - (2 / 3 : ℝ) ^ K := by linarith
  have hd2 : (0 : ℝ) < 1 - (2 / 3 : ℝ) ^ (K + 1) := by linarith
  have h49 : ((2 / 3 : ℝ) ^ K) ^ 2 = (4 / 9 : ℝ) ^ K := by
    rw [← pow_mul, mul_comm K 2, pow_mul]
    norm_num
  constructor
  · field_simp [hd1.ne', hd2.ne']
    rw [pow_succ]
    nlinarith [h49]
  · positivity

/-- **Exact Padé Product-Formula Duality (Siegel Regime `N ≤ D_A + D_B`):**
The product of the 2-adic vanishing factor `3^D_A / 2^N` and the Archimedean vanishing factor
`3^D_B * (2/3)^N` equals `3^(D_A + D_B - N) ≥ 1`, so both cannot be `< 1` simultaneously. -/
theorem pade_product_formula_duality (D_A D_B N : ℕ) (hN : N ≤ D_A + D_B) :
    ((3 : ℝ) ^ D_A / (2 : ℝ) ^ N) * ((3 : ℝ) ^ D_B * (2 / 3 : ℝ) ^ N) =
      (3 : ℝ) ^ (D_A + D_B - N) ∧
    ¬ (((3 : ℝ) ^ D_A / (2 : ℝ) ^ N < 1) ∧ ((3 : ℝ) ^ D_B * (2 / 3 : ℝ) ^ N < 1)) := by
  have hprod : ((3 : ℝ) ^ D_A / (2 : ℝ) ^ N) * ((3 : ℝ) ^ D_B * (2 / 3 : ℝ) ^ N) =
      (3 : ℝ) ^ (D_A + D_B - N) := by
    have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
    have h3 : (3 : ℝ) ^ N ≠ 0 := by positivity
    rw [div_pow]
    have h3sum : (3 : ℝ) ^ D_A * (3 : ℝ) ^ D_B = (3 : ℝ) ^ (D_A + D_B - N) * (3 : ℝ) ^ N := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    field_simp [h2, h3]
    linarith [h3sum]
  refine ⟨hprod, ?_⟩
  rintro ⟨h1, h2⟩
  have h1pos : 0 ≤ (3 : ℝ) ^ D_A / (2 : ℝ) ^ N := by positivity
  have h2pos : 0 ≤ (3 : ℝ) ^ D_B * (2 / 3 : ℝ) ^ N := by positivity
  have hlt1 : ((3 : ℝ) ^ D_A / (2 : ℝ) ^ N) * ((3 : ℝ) ^ D_B * (2 / 3 : ℝ) ^ N) < 1 := by
    nlinarith
  have hge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (D_A + D_B - N) := one_le_pow₀ (by norm_num)
  linarith

#print axioms benchmark_b_u_recurrence
#print axioms mahler_orbit_divisibility
#print axioms theorem_A_factor_repetition_bound
#print axioms theorem_B_subword_complexity_bound
#print axioms no_ultimately_periodic_itinerary
#print axioms diam_SK_exact_excess
#print axioms pade_product_formula_duality

end ComplexityAndBarrierTheorems
