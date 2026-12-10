import Mathlib

/-!
# GA-1 Generalized Periodic-Run Exclusion, Rank-Based Pigeonhole & Wide Unclustered Hankel Theorems (Module #51)

Kernel-verified Lean 4 formalization of the three Round 10 breakthroughs for Benchmark B
(`2 y_{t+1} = 3 y_t + ε_t`, `ε_t ≤ 1`, `1 ≤ y_0`):

1. **Section 1 — Generalized Periodic-Run Seed Lower Bound & Subcritical Variation Impossibility:**
   - `IsPeriodicRunOn`, `periodic_gap_run_imp_isPeriodicRunOn`: Periodic-run predicate and bridge
     from `q`-periodic gap runs (`T (n + q) = T n + Δ`) to bit-level periodicity of `ε`.
   - `periodic_run_seed_lower_bound`: Exact `2^{T b - T (a + q)}` divisibility, strict orbit
     monotonicity, and seed lower bound
     `(2 : ℝ) ^ (T b - T (a + q)) ≤ (3 / 2 : ℝ) ^ (T (a + q)) * ((y 0 : ℝ) + 1)`.
   - `geometric_block_run_no_positive_orbit`: Zero-log impossibility for arbitrarily supercritical
     periodic runs (e.g. `geom r` with `r > log₂ 3`).
   - `constant_ratio_periodic_runs_no_positive_orbit`: Explicit zero-log exclusion when arbitrarily
     late periodic runs satisfy `5 * T b ≥ 8 * T (a + q)` (`8/5 = 1.6 > log₂ 3`).
   - `subcritical_variation_no_positive_orbit`: Exact asymptotic variation exclusion via Round 10's
     corrected threshold-splitting pigeonhole argument (`r ≤ (1 - δ) * log(x r) / log(log₂ 3)`).

2. **Section 2 — Rank-Based Row-Sum Pigeonhole Upgrade:**
   - `pigeonhole_short_kernel_vector_rank_row_sum`,
     `pigeonhole_short_kernel_vector_rank_row_sum_of_span`, &
     `pigeonhole_short_kernel_vector_of_matrix_rank_row_sum`: Selecting a spanning subset `I` of
     `r` rows (or directly assuming `(Matrix.of W_ℚ).rank ≤ r`) preserves the row-sum `≤ C` bound
     with zero Bombieri–Vaaler overhead, yielding a nonzero integer kernel vector `v` with
     `‖v‖_∞ ≤ B` whenever `(C * B + 1) ^ r < (B + 1) ^ N`.

3. **Section 3 — Wide Unclustered Hankel Matrix: Global `(2S - 3I)`-Descent & Unconditional `Z_0`
   Non-Vanishing:**
   - `IsTwoSSubThreeProduct`, `isTwoSSubThreeProduct_of_polynomial_eq`,
     `global_two_S_sub_three_descent_linf_bound`: Global `(2S - 3I)` factorization
     `P_v(X) = (2X - 3) P_u(X)` over `ℤ[X]` satisfies `‖u‖_∞ ≤ B` whenever `‖v‖_∞ ≤ B`, with
     zero height blowup and zero clustering.
   - `wide_hankel_y_not_in_rowspace`, `wide_hankel_Z0_nonvanishing`: 5-line unconditional proof
     that full row rank of `W_{L+1, M-1}` forces `y_{[0, M)} ∉ RowSpace_ℚ(W_{L, M})` and hence
     existence of an integer kernel vector `v ∈ ker(W_{L, M})` with `Z_0(v) = ∑ y_j v_j ≠ 0`.
-/

namespace PeriodicRunAndWideHankelTheorems

/-! ## Section 1: Generalized Periodic-Run Seed Lower Bound & Subcritical Variation Impossibility -/

/-- A `q`-periodic run on `[a, b]` for the 1-position sequence `T` and binary sequence `ε`:
`T a < T (a + q) ≤ T b` and `ε` repeats with shift `T (a + q) - T a` across the entire overlap
`[T (a + q), T b)`. -/
def IsPeriodicRunOn (a b q : ℕ) (T ε : ℕ → ℕ) : Prop :=
  T a < T (a + q) ∧
  T (a + q) ≤ T b ∧
  ∀ i < T b - T (a + q), ε (T (a + q) + i) = ε (T a + i)

/-- **Bridge Lemma (`periodic_gap_run_imp_isPeriodicRunOn`):**
If `T` is strictly increasing on `[a, b]`, `1 ≤ q`, `a + q ≤ b`, `T (n + q) = T n + Δ` for all
`a ≤ n ≤ b - q`, and `ε` is the `{0, 1}` indicator of `{T n : a ≤ n < b}` on `[T a, T b)`,
then `IsPeriodicRunOn a b q T ε`. -/
theorem periodic_gap_run_imp_isPeriodicRunOn (a b q Δ : ℕ) (T ε : ℕ → ℕ)
    (hq : 1 ≤ q) (hab : a + q ≤ b)
    (hT_strict : ∀ m n, a ≤ m → m < n → n ≤ b → T m < T n)
    (hT_per : ∀ n, a ≤ n → n + q ≤ b → T (n + q) = T n + Δ)
    (heps_le : ∀ t, T a ≤ t → t < T b → ε t ≤ 1)
    (heps_iff : ∀ t, T a ≤ t → t < T b → (ε t = 1 ↔ ∃ n, a ≤ n ∧ n < b ∧ T n = t)) :
    IsPeriodicRunOn a b q T ε := by
  have hTa_lt : T a < T (a + q) := hT_strict a (a + q) le_rfl (by omega) hab
  have hTaq_le : T (a + q) ≤ T b := by
    by_cases h : a + q = b
    · rw [h]
    · exact le_of_lt (hT_strict (a + q) b (by omega) (by omega) le_rfl)
  refine ⟨hTa_lt, hTaq_le, ?_⟩
  intro i hi
  have hΔ : T (a + q) = T a + Δ := hT_per a le_rfl hab
  have ht1_lo : T a ≤ T a + i := Nat.le_add_right _ _
  have ht1_hi : T a + i < T b := by omega
  have ht2_lo : T a ≤ T (a + q) + i := by omega
  have ht2_hi : T (a + q) + i < T b := by omega
  have hle1 : ε (T a + i) ≤ 1 := heps_le (T a + i) ht1_lo ht1_hi
  have hle2 : ε (T (a + q) + i) ≤ 1 := heps_le (T (a + q) + i) ht2_lo ht2_hi
  have hiff : ε (T (a + q) + i) = 1 ↔ ε (T a + i) = 1 := by
    rw [heps_iff (T (a + q) + i) ht2_lo ht2_hi, heps_iff (T a + i) ht1_lo ht1_hi]
    constructor
    · rintro ⟨m, hma, hmb, hm⟩
      have hma_q : a + q ≤ m := by
        by_contra hlt
        push Not at hlt
        have hTlt : T m < T (a + q) := hT_strict m (a + q) hma hlt hab
        omega
      refine ⟨m - q, by omega, by omega, ?_⟩
      have hmq : m - q + q = m := by omega
      have hper_m : T m = T (m - q) + Δ := by
        have := hT_per (m - q) (by omega) (by omega)
        rwa [hmq] at this
      omega
    · rintro ⟨n, hna, hnb, hn⟩
      have hnq_lt : n + q < b := by
        by_contra hge
        push Not at hge
        have hbq_le : b - q ≤ n := by omega
        have hT_le : T (b - q) ≤ T n := by
          by_cases heq : b - q = n
          · rw [heq]
          · exact le_of_lt (hT_strict (b - q) n (by omega) (by omega) (by omega))
        have hper_bq : T b = T (b - q) + Δ := by
          have := hT_per (b - q) (by omega) (by omega)
          have hsub : b - q + q = b := by omega
          rwa [hsub] at this
        omega
      refine ⟨n + q, by omega, hnq_lt, ?_⟩
      have hper_n : T (n + q) = T n + Δ := hT_per n hna (by omega)
      omega
  omega

/-- Strict monotonicity of any positive `3/2`-orbit. -/
private lemma orbit_strictMono (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) (hy0 : 1 ≤ y 0) :
    StrictMono y := by
  have hpos : ∀ t, 1 ≤ y t := by
    intro t
    induction t with
    | zero => exact hy0
    | succ k ih =>
      have hk := hrec k
      omega
  exact strictMono_nat_of_lt_succ (fun t => by
    have hk := hrec t
    have hpt := hpos t
    omega)

/-- Elementary Archimedean upper bound `y t + 1 ≤ (3/2)^t * (y 0 + 1)` for any `3/2`-orbit. -/
private lemma orbit_upper_bound (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) (heps : ∀ t, ε t ≤ 1) :
    ∀ t, (y t : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ t * ((y 0 : ℝ) + 1) := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    have hstep : (y (k + 1) : ℝ) + 1 ≤ (3 / 2 : ℝ) * ((y k : ℝ) + 1) := by
      have hr : (2 : ℝ) * (y (k + 1) : ℝ) = 3 * (y k : ℝ) + (ε k : ℝ) := by
        exact_mod_cast hrec k
      have he : (ε k : ℝ) ≤ 1 := by exact_mod_cast heps k
      linarith
    calc (y (k + 1) : ℝ) + 1
        ≤ (3 / 2 : ℝ) * ((y k : ℝ) + 1) := hstep
      _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * ((y 0 : ℝ) + 1)) := by
          gcongr
      _ = (3 / 2 : ℝ) ^ (k + 1) * ((y 0 : ℝ) + 1) := by
          rw [pow_succ]; ring

/-- Direct `2^L` divisibility for any bit-level periodic match `ε (t + i) = ε (s + i)` (`i < L`). -/
private lemma periodic_match_dvd_two_pow (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (s t L : ℕ) (hmatch : ∀ i < L, ε (t + i) = ε (s + i)) :
    (2 : ℤ) ^ L ∣ ((y t : ℤ) - (y s : ℤ)) := by
  have hmain : ∀ k ≤ L,
      (2 : ℤ) ^ k * ((y (t + k) : ℤ) - (y (s + k) : ℤ)) =
        (3 : ℤ) ^ k * ((y t : ℤ) - (y s : ℤ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < L := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hm)
      have hrt : (2 : ℤ) * (y (t + m + 1) : ℤ) = 3 * (y (t + m) : ℤ) + (ε (t + m) : ℤ) := by
        exact_mod_cast hrec (t + m)
      have hrs : (2 : ℤ) * (y (s + m + 1) : ℤ) = 3 * (y (s + m) : ℤ) + (ε (s + m) : ℤ) := by
        exact_mod_cast hrec (s + m)
      have hmeq : (ε (t + m) : ℤ) = (ε (s + m) : ℤ) := by exact_mod_cast hmatch m hm
      have hstep : (2 : ℤ) * ((y (t + (m + 1)) : ℤ) - (y (s + (m + 1)) : ℤ)) =
          3 * ((y (t + m) : ℤ) - (y (s + m) : ℤ)) := by
        have ht1 : t + (m + 1) = t + m + 1 := by omega
        have hs1 : s + (m + 1) = s + m + 1 := by omega
        rw [ht1, hs1]
        linarith
      calc (2 : ℤ) ^ (m + 1) * ((y (t + (m + 1)) : ℤ) - (y (s + (m + 1)) : ℤ))
          = (2 : ℤ) ^ m * ((2 : ℤ) * ((y (t + (m + 1)) : ℤ) - (y (s + (m + 1)) : ℤ))) := by
            rw [pow_succ]; ring
        _ = (2 : ℤ) ^ m * (3 * ((y (t + m) : ℤ) - (y (s + m) : ℤ))) := by rw [hstep]
        _ = 3 * ((2 : ℤ) ^ m * ((y (t + m) : ℤ) - (y (s + m) : ℤ))) := by ring
        _ = 3 * ((3 : ℤ) ^ m * ((y t : ℤ) - (y s : ℤ))) := by rw [ih']
        _ = (3 : ℤ) ^ (m + 1) * ((y t : ℤ) - (y s : ℤ)) := by rw [pow_succ]; ring
  have hdvd : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ L * ((y t : ℤ) - (y s : ℤ)) := ⟨_, (hmain L le_rfl).symm⟩
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  have hcop : IsCoprime ((2 : ℤ) ^ L) ((3 : ℤ) ^ L) :=
    (h23.pow_left (m := L)).pow_right (n := L)
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- **Generalized Periodic-Run Seed Lower Bound (`periodic_run_seed_lower_bound`):**
For any positive `3/2`-orbit (`2 y_{t+1} = 3 y_t + ε_t`, `ε_t ≤ 1`, `1 ≤ y_0`) and any periodic
run `IsPeriodicRunOn a b q T ε`:
1. `2 ^ (T b - T (a + q)) ∣ (y (T (a + q)) - y (T a))`,
2. `y (T a) < y (T (a + q))`, and
3. `(2 : ℝ) ^ (T b - T (a + q)) ≤ (3 / 2 : ℝ) ^ (T (a + q)) * ((y 0 : ℝ) + 1)`. -/
theorem periodic_run_seed_lower_bound (y ε T : ℕ → ℕ) (a b q : ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (hrun : IsPeriodicRunOn a b q T ε) :
    (2 : ℤ) ^ (T b - T (a + q)) ∣ ((y (T (a + q)) : ℤ) - (y (T a) : ℤ)) ∧
    y (T a) < y (T (a + q)) ∧
    (2 : ℝ) ^ (T b - T (a + q)) ≤ (3 / 2 : ℝ) ^ (T (a + q)) * ((y 0 : ℝ) + 1) := by
  rcases hrun with ⟨hTa_lt, _, hmatch⟩
  have hdvd : (2 : ℤ) ^ (T b - T (a + q)) ∣ ((y (T (a + q)) : ℤ) - (y (T a) : ℤ)) :=
    periodic_match_dvd_two_pow y ε hrec (T a) (T (a + q)) (T b - T (a + q)) hmatch
  have hylt : y (T a) < y (T (a + q)) := orbit_strictMono y ε hrec hy0 hTa_lt
  refine ⟨hdvd, hylt, ?_⟩
  have hpos : (0 : ℤ) < (y (T (a + q)) : ℤ) - (y (T a) : ℤ) := by omega
  have hle_int : (2 : ℤ) ^ (T b - T (a + q)) ≤ (y (T (a + q)) : ℤ) - (y (T a) : ℤ) :=
    Int.le_of_dvd hpos hdvd
  have hle_real : (2 : ℝ) ^ (T b - T (a + q)) ≤ (y (T (a + q)) : ℝ) + 1 := by
    have h1 : ((2 : ℤ) ^ (T b - T (a + q)) : ℝ) ≤ ((y (T (a + q)) : ℤ) - (y (T a) : ℤ) : ℝ) := by
      exact_mod_cast hle_int
    push_cast at h1
    have hya_nonneg : (0 : ℝ) ≤ (y (T a) : ℝ) := Nat.cast_nonneg _
    linarith
  exact le_trans hle_real (orbit_upper_bound y ε hrec heps (T (a + q)))

/-- **Geometric-Block / Supercritical Periodic-Run Impossibility (`geometric_block_run_no_positive_orbit`):**
If an itinerary admits periodic runs `(a, b, q)` for which `(2 : ℝ) ^ (T b - T (a + q))` exceeds
`(3 / 2 : ℝ) ^ (T (a + q)) * C` for arbitrarily large `C : ℕ` (e.g., geometric block runs
`geom r` with `r > log₂ 3`), then no positive integer `3/2`-orbit exists. -/
theorem geometric_block_run_no_positive_orbit (y ε T : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (hsuper : ∀ C : ℕ, ∃ a b q : ℕ,
      IsPeriodicRunOn a b q T ε ∧
      (3 / 2 : ℝ) ^ (T (a + q)) * (C : ℝ) < (2 : ℝ) ^ (T b - T (a + q))) :
    False := by
  obtain ⟨a, b, q, hrun, hlt⟩ := hsuper (y 0 + 1)
  have hbd := (periodic_run_seed_lower_bound y ε T a b q hrec heps hy0 hrun).2.2
  push_cast at hlt
  linarith

/-- **Explicit Constant-Ratio Periodic-Run Impossibility (`constant_ratio_periodic_runs_no_positive_orbit`):**
Zero-log corollary: if arbitrarily late periodic runs satisfy `5 * T b ≥ 8 * T (a + q)`
(ratio `8/5 = 1.6 > log₂ 3 ≈ 1.58496`), then no positive integer `3/2`-orbit exists. -/
theorem constant_ratio_periodic_runs_no_positive_orbit (y ε T : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (hratio : ∀ M_min : ℕ, ∃ a b q : ℕ,
      IsPeriodicRunOn a b q T ε ∧ M_min ≤ T (a + q) ∧ 8 * T (a + q) ≤ 5 * T b) :
    False := by
  -- Since (256 / 243) > 1, choose M_min large enough that (256 / 243)^M_min > (y 0 + 1)^5.
  obtain ⟨M_min, hM_all⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 256 / 243)))
      (((y 0 : ℝ) + 1) ^ 5 + 1))
  have hM : ((y 0 : ℝ) + 1) ^ 5 < (256 / 243 : ℝ) ^ M_min := by
    have := hM_all M_min le_rfl
    linarith
  obtain ⟨a, b, q, hrun, hge, h85⟩ := hratio M_min
  have hbd := (periodic_run_seed_lower_bound y ε T a b q hrec heps hy0 hrun).2.2
  have hpow5 : ((2 : ℝ) ^ (T b - T (a + q))) ^ 5 ≤
      ((3 / 2 : ℝ) ^ (T (a + q)) * ((y 0 : ℝ) + 1)) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hbd 5
  have h5diff : 3 * T (a + q) ≤ 5 * (T b - T (a + q)) := by omega
  have hLHS : (8 : ℝ) ^ (T (a + q)) ≤ ((2 : ℝ) ^ (T b - T (a + q))) ^ 5 := by
    calc (8 : ℝ) ^ (T (a + q))
        = (2 : ℝ) ^ (3 * T (a + q)) := by rw [pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (5 * (T b - T (a + q))) :=
          pow_le_pow_right₀ (by norm_num) h5diff
      _ = ((2 : ℝ) ^ (T b - T (a + q))) ^ 5 := by rw [← pow_mul, mul_comm]
  have hRHS_eq : ((3 / 2 : ℝ) ^ (T (a + q)) * ((y 0 : ℝ) + 1)) ^ 5 =
      (243 / 32 : ℝ) ^ (T (a + q)) * ((y 0 : ℝ) + 1) ^ 5 := by
    rw [mul_pow, ← pow_mul, mul_comm (T (a + q)) 5, pow_mul]
    norm_num
  have hchain : (8 : ℝ) ^ (T (a + q)) ≤ (243 / 32 : ℝ) ^ (T (a + q)) * ((y 0 : ℝ) + 1) ^ 5 := by
    linarith [hLHS, hpow5, hRHS_eq]
  have hdiv : (256 / 243 : ℝ) ^ (T (a + q)) ≤ ((y 0 : ℝ) + 1) ^ 5 := by
    have hpos : (0 : ℝ) < (243 / 32 : ℝ) ^ (T (a + q)) := by positivity
    rw [show (256 / 243 : ℝ) = 8 / (243 / 32) by norm_num, div_pow, div_le_iff₀ hpos]
    linarith
  have hmono : (256 / 243 : ℝ) ^ M_min ≤ (256 / 243 : ℝ) ^ (T (a + q)) :=
    pow_le_pow_right₀ (by norm_num) hge
  linarith

/-- **Subcritical Variation Impossibility (`subcritical_variation_no_positive_orbit`):**
Round 10's corrected variation-counting pigeonhole theorem: if a strictly increasing sequence of
run endpoints `n : ℕ → ℕ` (`T (n 0) = 0`) decomposes the orbit into periodic runs
`IsPeriodicRunOn (n j) (n (j + 1)) (q j) T ε` with bounded period step `T (n j + q j) ≤ T (n j) + C_step`,
and there exists `δ ∈ (0, 1)` such that for arbitrarily large `N_0` there is a run count `r ≥ 1`
with `T (n r) ≥ N_0` and
`r ≤ (1 - δ) * (Real.log (T (n r)) / Real.log (Real.log 3 / Real.log 2))`,
then no positive integer `3/2`-orbit exists. -/
theorem subcritical_variation_no_positive_orbit (y ε T n q : ℕ → ℕ) (C_step : ℕ) (δ : ℝ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (heps : ∀ t, ε t ≤ 1)
    (hy0 : 1 ≤ y 0)
    (hT0 : T (n 0) = 0)
    (hT_strict : StrictMono (fun j => T (n j)))
    (hruns : ∀ j, IsPeriodicRunOn (n j) (n (j + 1)) (q j) T ε)
    (hstep : ∀ j, T (n j + q j) ≤ T (n j) + C_step)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hvar : ∀ N₀ : ℕ, ∃ r : ℕ, 1 ≤ r ∧ N₀ ≤ T (n r) ∧
      (r : ℝ) ≤ (1 - δ) * (Real.log (T (n r) : ℝ) / Real.log (Real.log 3 / Real.log 2))) :
    False := by
  let x : ℕ → ℕ := fun j => T (n j)
  have hx0 : x 0 = 0 := hT0
  have hx_strict : StrictMono x := hT_strict
  let L₃ : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hL3_gt1 : 1 < L₃ := by
    dsimp only [L₃]
    rw [one_lt_div hlog2_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlogL3_pos : 0 < Real.log L₃ := Real.log_pos hL3_gt1
  have hL3_id : (L₃ - 1) * Real.log 2 = Real.log (3 / 2) := by
    dsimp only [L₃]
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hlog2_pos), one_mul, Real.log_div (by norm_num) (by norm_num)]
  -- Threshold exponents 0 < γ < γ' < δ < 1
  let γ : ℝ := δ / 3
  let γ' : ℝ := 2 * δ / 3
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hγ_lt_γ' : γ < γ' := by dsimp only [γ, γ']; linarith
  have hγ'_lt_δ : γ' < δ := by dsimp only [γ']; linarith
  have hγ'_lt1 : γ' < 1 := by linarith
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hexp_gt1 : 1 < (1 - γ') / (1 - δ) := by
    rw [one_lt_div h1mδ_pos]; linarith
  let ρ : ℝ := L₃ ^ ((1 - γ') / (1 - δ))
  have hρ_gt_L3 : L₃ < ρ := by
    dsimp only [ρ]
    calc L₃ = L₃ ^ (1 : ℝ) := (Real.rpow_one L₃).symm
      _ < L₃ ^ ((1 - γ') / (1 - δ)) := Real.rpow_lt_rpow_of_exponent_lt hL3_gt1 hexp_gt1
  let ρ' : ℝ := (ρ + L₃) / 2
  have hL3_lt_ρ' : L₃ < ρ' := by dsimp only [ρ']; linarith
  have hρ'_lt_ρ : ρ' < ρ := by dsimp only [ρ']; linarith
  have hρ'_pos : 0 < ρ' := by linarith
  let c₀ : ℝ := (ρ' - L₃) * Real.log 2
  have hc0_pos : 0 < c₀ := mul_pos (by linarith) hlog2_pos
  -- Choose a sufficiently large threshold N₀ so that both Case A and Case B contradict the seed bound.
  have hdiff_pos : 0 < γ' - γ := by linarith
  have hA1 : ∃ M₁ : ℝ, ∀ t : ℝ, M₁ ≤ t →
      (Real.log ((y 0 : ℝ) + 1) + (C_step : ℝ) * Real.log 3) + t ^ γ * Real.log 3 <
        t ^ γ' * Real.log 2 := by
    -- t^(γ' - γ) → ∞ as t → ∞
    have htend : Filter.Tendsto (fun t : ℝ => t ^ (γ' - γ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop hdiff_pos
    have hconst : Filter.Tendsto (fun t : ℝ => t ^ γ) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop hγ_pos
    let Aconst : ℝ := Real.log ((y 0 : ℝ) + 1) + (C_step : ℝ) * Real.log 3
    let K_req : ℝ := (max Aconst 0 + Real.log 3 + 1) / Real.log 2
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp htend) K_req)
    obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hconst) 1)
    refine ⟨max (max M₁ M₂) 1, fun t ht => ?_⟩
    have ht_ge1 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have ht_pos : 0 < t := by linarith
    have ht_M1 : K_req ≤ t ^ (γ' - γ) := hM₁ t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht)
    have ht_M2 : 1 ≤ t ^ γ := hM₂ t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
    have hsplit : t ^ γ' = t ^ γ * t ^ (γ' - γ) := by
      rw [← Real.rpow_add ht_pos]; ring_nf
    rw [hsplit]
    have h1 : (max Aconst 0 + Real.log 3 + 1) ≤ t ^ (γ' - γ) * Real.log 2 := by
      rwa [div_le_iff₀ hlog2_pos] at ht_M1
    have h2 : Aconst + Real.log 3 < t ^ (γ' - γ) * Real.log 2 := by
      have : Aconst ≤ max Aconst 0 := le_max_left _ _
      linarith
    have h3 : (Aconst + Real.log 3) * t ^ γ < (t ^ (γ' - γ) * Real.log 2) * t ^ γ :=
      mul_lt_mul_of_pos_right h2 (by linarith)
    have hA_le : Aconst ≤ Aconst * t ^ γ ∨ Aconst < 0 := by
      by_cases hA : 0 ≤ Aconst
      · left; nlinarith
      · right; linarith
    rcases hA_le with hA | hA
    · nlinarith
    · have : 0 < Real.log 3 * t ^ γ := mul_pos hlog3_pos (by linarith)
      have : Real.log 3 * t ^ γ < (t ^ (γ' - γ) * Real.log 2) * t ^ γ := by
        have hpos_r : Real.log 3 < t ^ (γ' - γ) * Real.log 2 := by
          have : 0 ≤ max Aconst 0 := le_max_right _ _
          linarith
        exact mul_lt_mul_of_pos_right hpos_r (by linarith)
      linarith
  have hB1 : ∃ M₂ : ℝ, ∀ t : ℝ, M₂ ≤ t →
      (C_step : ℝ) ≤ ((ρ / ρ') - 1) * t ^ γ ∧
      Real.log ((y 0 : ℝ) + 1) < c₀ * t ^ γ := by
    have hratio_pos : 0 < (ρ / ρ') - 1 := by
      rw [sub_pos, one_lt_div hρ'_pos]; exact hρ'_lt_ρ
    have htend : Filter.Tendsto (fun t : ℝ => t ^ γ) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop hγ_pos
    let K₁ : ℝ := (C_step : ℝ) / ((ρ / ρ') - 1)
    let K₂ : ℝ := (Real.log ((y 0 : ℝ) + 1) + 1) / c₀
    obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp htend) (max K₁ K₂))
    refine ⟨M₂, fun t ht => ?_⟩
    have htg := hM₂ t ht
    constructor
    · have h1 : K₁ ≤ t ^ γ := le_trans (le_max_left _ _) htg
      dsimp only [K₁] at h1
      rw [div_le_iff₀ hratio_pos] at h1
      linarith
    · have h2 : K₂ ≤ t ^ γ := le_trans (le_max_right _ _) htg
      dsimp only [K₂] at h2
      rw [div_le_iff₀ hc0_pos] at h2
      linarith
  obtain ⟨M₁, hM₁⟩ := hA1
  obtain ⟨M₂, hM₂⟩ := hB1
  let N₀ : ℕ := max 2 (Nat.ceil (max M₁ M₂))
  obtain ⟨r, hr1, hxr_ge, hr_le⟩ := hvar N₀
  have hxr_ge2 : 2 ≤ x r := le_trans (le_max_left _ _) hxr_ge
  have hxr_real_ge2 : (2 : ℝ) ≤ (x r : ℝ) := by exact_mod_cast hxr_ge2
  have hxr_pos : (0 : ℝ) < (x r : ℝ) := by linarith
  have hxr_ge_M1 : M₁ ≤ (x r : ℝ) := by
    have h1 : (Nat.ceil (max M₁ M₂) : ℝ) ≤ (x r : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hxr_ge
    exact le_trans (le_max_left _ _) (le_trans (Nat.le_ceil _) h1)
  have hxr_ge_M2 : M₂ ≤ (x r : ℝ) := by
    have h1 : (Nat.ceil (max M₁ M₂) : ℝ) ≤ (x r : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hxr_ge
    exact le_trans (le_max_right _ _) (le_trans (Nat.le_ceil _) h1)
  -- Helper: from a single run j with (x (j+1) - T(n j + q j)) * log 2 - T(n j + q j) * log(3/2) > log(y 0 + 1),
  -- we contradict periodic_run_seed_lower_bound.
  have hcontra_of_run : ∀ j : ℕ,
      Real.log ((y 0 : ℝ) + 1) <
        ((x (j + 1) - T (n j + q j) : ℕ) : ℝ) * Real.log 2 -
        (T (n j + q j) : ℝ) * Real.log (3 / 2) → False := by
    intro j hlog_lt
    have hbd := (periodic_run_seed_lower_bound y ε T (n j) (n (j + 1)) (q j) hrec heps hy0 (hruns j)).2.2
    have hbd_log : Real.log ((2 : ℝ) ^ (x (j + 1) - T (n j + q j))) ≤
        Real.log ((3 / 2 : ℝ) ^ (T (n j + q j)) * ((y 0 : ℝ) + 1)) :=
      Real.log_le_log (by positivity) hbd
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hbd_log
    linarith
  -- Find the largest index j₀ ≤ r with (x j₀ : ℝ) ≤ (x r : ℝ) ^ γ.
  let S_low : Finset ℕ := (Finset.range (r + 1)).filter (fun j => (x j : ℝ) ≤ (x r : ℝ) ^ γ)
  have h0_mem : 0 ∈ S_low := by
    simp only [S_low, Finset.mem_filter, Finset.mem_range, hx0, Nat.cast_zero]
    exact ⟨Nat.succ_pos r, Real.rpow_nonneg (le_of_lt hxr_pos) γ⟩
  let j₀ : ℕ := S_low.max' ⟨0, h0_mem⟩
  have hj0_mem : j₀ ∈ S_low := Finset.max'_mem S_low ⟨0, h0_mem⟩
  have hj0_le_r : j₀ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1)
  have hxj0_le : (x j₀ : ℝ) ≤ (x r : ℝ) ^ γ := (Finset.mem_filter.mp hj0_mem).2
  have hxr_gt_powγ : (x r : ℝ) ^ γ < (x r : ℝ) := by
    calc (x r : ℝ) ^ γ < (x r : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      _ = (x r : ℝ) := Real.rpow_one _
  have hj0_lt_r : j₀ < r := by
    by_contra hge
    have heq : j₀ = r := by omega
    rw [heq] at hxj0_le
    linarith
  have hxj0_succ_gt : (x r : ℝ) ^ γ < (x (j₀ + 1) : ℝ) := by
    by_contra hle
    push Not at hle
    have hmem : j₀ + 1 ∈ S_low := by
      simp only [S_low, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hle⟩
    have hmax := Finset.le_max' S_low (j₀ + 1) hmem
    omega
  -- Split into Case A (large jump across the threshold) and Case B (pigeonhole above threshold).
  by_cases hCaseA : (x r : ℝ) ^ γ' ≤ (x (j₀ + 1) : ℝ)
  · -- Case A: the single run j₀ crosses from ≤ (x r)^γ to ≥ (x r)^γ'.
    apply hcontra_of_run j₀
    have hstep0 : (T (n j₀ + q j₀) : ℝ) ≤ (x j₀ : ℝ) + (C_step : ℝ) := by
      exact_mod_cast hstep j₀
    have hTle : T (n j₀ + q j₀) ≤ x (j₀ + 1) := (hruns j₀).2.1
    have hsub_cast : ((x (j₀ + 1) - T (n j₀ + q j₀) : ℕ) : ℝ) =
        (x (j₀ + 1) : ℝ) - (T (n j₀ + q j₀) : ℝ) := Nat.cast_sub hTle
    rw [hsub_cast]
    have hlog32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    have hA_ineq := hM₁ (x r : ℝ) hxr_ge_M1
    have hT_ub : (T (n j₀ + q j₀) : ℝ) ≤ (x r : ℝ) ^ γ + (C_step : ℝ) := by linarith
    have h1 : (T (n j₀ + q j₀) : ℝ) * Real.log 3 ≤ ((x r : ℝ) ^ γ + (C_step : ℝ)) * Real.log 3 :=
      mul_le_mul_of_nonneg_right hT_ub (le_of_lt hlog3_pos)
    have h2 : (x r : ℝ) ^ γ' * Real.log 2 ≤ (x (j₀ + 1) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hCaseA (le_of_lt hlog2_pos)
    rw [hlog32]
    linarith
  · -- Case B: (x (j₀ + 1) : ℝ) < (x r : ℝ) ^ γ', so pigeonhole finds a supercritical run in [j₀+1, r).
    push Not at hCaseA
    have hxr_gt_powγ' : (x r : ℝ) ^ γ' < (x r : ℝ) := by
      calc (x r : ℝ) ^ γ' < (x r : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by linarith) hγ'_lt1
        _ = (x r : ℝ) := Real.rpow_one _
    have hj0_succ_lt_r : j₀ + 1 < r := by
      by_contra hge
      have heq : j₀ + 1 = r := by omega
      rw [heq] at hCaseA
      linarith
    -- Show ∃ j ∈ [j₀ + 1, r) with ρ * x j ≤ x (j + 1).
    have hex_super : ∃ j, j₀ + 1 ≤ j ∧ j < r ∧ ρ * (x j : ℝ) ≤ (x (j + 1) : ℝ) := by
      by_contra hno
      push Not at hno
      -- Telescoping upper bound: x r ≤ ρ^(r - (j₀ + 1)) * x (j₀ + 1)
      have htele : ∀ k, j₀ + 1 + k ≤ r →
          (x (j₀ + 1 + k) : ℝ) ≤ ρ ^ k * (x (j₀ + 1) : ℝ) := by
        intro k hk
        induction k with
        | zero => simp
        | succ m ih =>
          have hm : j₀ + 1 + m < r := by omega
          have hstep_m : (x (j₀ + 1 + m + 1) : ℝ) < ρ * (x (j₀ + 1 + m) : ℝ) :=
            hno (j₀ + 1 + m) (by omega) hm
          have hih := ih (by omega)
          have hρ_nonneg : 0 ≤ ρ := by linarith
          calc (x (j₀ + 1 + (m + 1)) : ℝ)
              = (x (j₀ + 1 + m + 1) : ℝ) := by ring_nf
            _ ≤ ρ * (x (j₀ + 1 + m) : ℝ) := le_of_lt hstep_m
            _ ≤ ρ * (ρ ^ m * (x (j₀ + 1) : ℝ)) := mul_le_mul_of_nonneg_left hih hρ_nonneg
            _ = ρ ^ (m + 1) * (x (j₀ + 1) : ℝ) := by rw [pow_succ]; ring
      have hxr_le : (x r : ℝ) ≤ ρ ^ (r - (j₀ + 1)) * (x (j₀ + 1) : ℝ) := by
        have h1 := htele (r - (j₀ + 1)) (by omega)
        have h2 : j₀ + 1 + (r - (j₀ + 1)) = r := by omega
        rwa [h2] at h1
      have hρ_ge1 : 1 ≤ ρ := by linarith
      have hpow_le : ρ ^ (r - (j₀ + 1)) ≤ ρ ^ r :=
        pow_le_pow_right₀ hρ_ge1 (Nat.sub_le _ _)
      have hxj0s_pos : (0 : ℝ) < (x (j₀ + 1) : ℝ) := by
        have : (0 : ℝ) < (x r : ℝ) ^ γ := Real.rpow_pos_of_pos hxr_pos γ
        linarith
      have hxr_lt : (x r : ℝ) < ρ ^ r * (x r : ℝ) ^ γ' := by
        calc (x r : ℝ) ≤ ρ ^ (r - (j₀ + 1)) * (x (j₀ + 1) : ℝ) := hxr_le
          _ ≤ ρ ^ r * (x (j₀ + 1) : ℝ) := mul_le_mul_of_nonneg_right hpow_le (le_of_lt hxj0s_pos)
          _ < ρ ^ r * (x r : ℝ) ^ γ' := mul_lt_mul_of_pos_left hCaseA (by positivity)
      -- Take logarithms: (1 - γ') * log(x r) < r * log(ρ) = r * ((1 - γ')/(1 - δ)) * log(L₃),
      -- contradicting hr_le!
      have hlog_lt : Real.log (x r : ℝ) < Real.log (ρ ^ r * (x r : ℝ) ^ γ') :=
        Real.log_lt_log hxr_pos hxr_lt
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_rpow hxr_pos] at hlog_lt
      have hlog_ρ : Real.log ρ = ((1 - γ') / (1 - δ)) * Real.log L₃ := by
        dsimp only [ρ]
        rw [Real.log_rpow (by linarith)]
      rw [hlog_ρ] at hlog_lt
      have hr_mul : (r : ℝ) * (((1 - γ') / (1 - δ)) * Real.log L₃) ≤
          (1 - γ') * Real.log (x r : ℝ) := by
        have hfac_nonneg : 0 ≤ ((1 - γ') / (1 - δ)) * Real.log L₃ := by positivity
        calc (r : ℝ) * (((1 - γ') / (1 - δ)) * Real.log L₃)
            ≤ ((1 - δ) * (Real.log (x r : ℝ) / Real.log L₃)) *
                (((1 - γ') / (1 - δ)) * Real.log L₃) :=
              mul_le_mul_of_nonneg_right hr_le hfac_nonneg
          _ = (1 - γ') * Real.log (x r : ℝ) := by
              field_simp [ne_of_gt h1mδ_pos, ne_of_gt hlogL3_pos]
      linarith
    obtain ⟨j, hj_lo, _, hρ_xj⟩ := hex_super
    apply hcontra_of_run j
    have hxj_ge : (x r : ℝ) ^ γ ≤ (x j : ℝ) := by
      have hmono : x (j₀ + 1) ≤ x j := hx_strict.monotone hj_lo
      have hmono_r : (x (j₀ + 1) : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hmono
      linarith
    have hB_both := hM₂ (x r : ℝ) hxr_ge_M2
    have hC_le : (C_step : ℝ) ≤ ((ρ / ρ') - 1) * (x j : ℝ) := by
      have hratio_nonneg : 0 ≤ (ρ / ρ') - 1 := by
        rw [sub_nonneg, one_le_div hρ'_pos]; exact le_of_lt hρ'_lt_ρ
      exact le_trans hB_both.1 (mul_le_mul_of_nonneg_left hxj_ge hratio_nonneg)
    have hstep_j : (T (n j + q j) : ℝ) ≤ (x j : ℝ) + (C_step : ℝ) := by
      exact_mod_cast hstep j
    have hT_le_ratio : (T (n j + q j) : ℝ) ≤ (ρ / ρ') * (x j : ℝ) := by linarith
    have hxj1_ge_ρ' : ρ' * (T (n j + q j) : ℝ) ≤ (x (j + 1) : ℝ) := by
      calc ρ' * (T (n j + q j) : ℝ)
          ≤ ρ' * ((ρ / ρ') * (x j : ℝ)) := mul_le_mul_of_nonneg_left hT_le_ratio (le_of_lt hρ'_pos)
        _ = ρ * (x j : ℝ) := by field_simp [ne_of_gt hρ'_pos]
        _ ≤ (x (j + 1) : ℝ) := hρ_xj
    have hT_ge_xj : (x j : ℝ) ≤ (T (n j + q j) : ℝ) := by
      exact_mod_cast le_of_lt (hruns j).1
    have hT_le_xj1 : T (n j + q j) ≤ x (j + 1) := (hruns j).2.1
    have hsub_cast : ((x (j + 1) - T (n j + q j) : ℕ) : ℝ) =
        (x (j + 1) : ℝ) - (T (n j + q j) : ℝ) := Nat.cast_sub hT_le_xj1
    rw [hsub_cast]
    have hdiff_lb : (ρ' - 1) * (T (n j + q j) : ℝ) ≤ (x (j + 1) : ℝ) - (T (n j + q j) : ℝ) := by
      linarith
    have hmain_lb : c₀ * (T (n j + q j) : ℝ) ≤
        ((x (j + 1) : ℝ) - (T (n j + q j) : ℝ)) * Real.log 2 -
        (T (n j + q j) : ℝ) * Real.log (3 / 2) := by
      have h1 : (ρ' - 1) * (T (n j + q j) : ℝ) * Real.log 2 ≤
          ((x (j + 1) : ℝ) - (T (n j + q j) : ℝ)) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hdiff_lb (le_of_lt hlog2_pos)
      have h2 : c₀ * (T (n j + q j) : ℝ) =
          (ρ' - 1) * (T (n j + q j) : ℝ) * Real.log 2 -
          (T (n j + q j) : ℝ) * Real.log (3 / 2) := by
        dsimp only [c₀]
        rw [← hL3_id]
        ring
      linarith
    have hT_ge_powγ : (x r : ℝ) ^ γ ≤ (T (n j + q j) : ℝ) := le_trans hxj_ge hT_ge_xj
    have hlast : c₀ * (x r : ℝ) ^ γ ≤ c₀ * (T (n j + q j) : ℝ) :=
      mul_le_mul_of_nonneg_left hT_ge_powγ (le_of_lt hc0_pos)
    linarith

/-! ## Section 2: Rank-Based Row-Sum Pigeonhole Upgrade -/

/-- **Rank-Based Row-Sum Pigeonhole / Siegel Kernel Lemma (`pigeonhole_short_kernel_vector_rank_row_sum`):**
Given a nonneg integer matrix `W : Fin L → Fin N → ℕ` whose every row sums to `≤ C`, if there
exists a subset `I : Finset (Fin L)` of cardinality `≤ r` spanning every row of `W` over `ℚ`
(i.e. `rank_ℚ(W) ≤ r`), and `(C * B + 1) ^ r < (B + 1) ^ N`, then there exists a nonzero
`v : Fin N → ℤ` with `∀ j, |v j| ≤ B` and `∀ i : Fin L, ∑ j, (W i j : ℤ) * v j = 0`.
Selecting `r` spanning rows preserves the row-sum `≤ C` hypothesis with zero Bombieri–Vaaler
overhead. -/
theorem pigeonhole_short_kernel_vector_rank_row_sum {L N B C r : ℕ}
    (W : Fin L → Fin N → ℕ)
    (hW_sum : ∀ i : Fin L, ∑ j : Fin N, W i j ≤ C)
    (I : Finset (Fin L)) (hI_card : I.card ≤ r)
    (hspan : ∀ i : Fin L, ∃ α : I → ℚ, ∀ j : Fin N,
      (W i j : ℚ) = ∑ k : I, α k * (W k.1 j : ℚ))
    (hpig : (C * B + 1) ^ r < (B + 1) ^ N) :
    ∃ v : Fin N → ℤ,
      v ≠ 0 ∧
      (∀ j : Fin N, |v j| ≤ (B : ℤ)) ∧
      (∀ i : Fin L, ∑ j : Fin N, (W i j : ℤ) * v j = 0) := by
  let F : (Fin N → Fin (B + 1)) → (I → Fin (C * B + 1)) := fun x k =>
    ⟨∑ j : Fin N, (x j).val * W k.1 j, by
      have hle : ∑ j : Fin N, (x j).val * W k.1 j ≤ C * B := by
        calc ∑ j : Fin N, (x j).val * W k.1 j
            ≤ ∑ j : Fin N, B * W k.1 j :=
              Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right (W k.1 j) (Nat.le_of_lt_succ (x j).isLt))
          _ = B * ∑ j : Fin N, W k.1 j := (Finset.mul_sum _ _ _).symm
          _ ≤ B * C := Nat.mul_le_mul_left B (hW_sum k.1)
          _ = C * B := mul_comm B C
      omega⟩
  have hcard : (Finset.univ : Finset (I → Fin (C * B + 1))).card <
      (Finset.univ : Finset (Fin N → Fin (B + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hpow_le : (C * B + 1) ^ I.card ≤ (C * B + 1) ^ r :=
      Nat.pow_le_pow_right (Nat.succ_pos _) hI_card
    exact lt_of_le_of_lt hpow_le hpig
  obtain ⟨x₁, _, x₂, _, hne, hFeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun _ _ => Finset.mem_univ _)
  let v : Fin N → ℤ := fun j => ((x₁ j).val : ℤ) - ((x₂ j).val : ℤ)
  have hv_ker_I : ∀ k : I, ∑ j : Fin N, (W k.1 j : ℤ) * v j = 0 := by
    intro k
    have hFk : (F x₁ k).val = (F x₂ k).val := congrArg Fin.val (congr_fun hFeq k)
    dsimp only [F] at hFk
    have hFk_int : (∑ j : Fin N, ((x₁ j).val : ℤ) * (W k.1 j : ℤ)) =
        (∑ j : Fin N, ((x₂ j).val : ℤ) * (W k.1 j : ℤ)) := by
      exact_mod_cast hFk
    calc ∑ j : Fin N, (W k.1 j : ℤ) * v j
        = ∑ j : Fin N, (((x₁ j).val : ℤ) * (W k.1 j : ℤ) - ((x₂ j).val : ℤ) * (W k.1 j : ℤ)) := by
          refine Finset.sum_congr rfl (fun j _ => by dsimp only [v]; ring)
      _ = (∑ j : Fin N, ((x₁ j).val : ℤ) * (W k.1 j : ℤ)) -
            (∑ j : Fin N, ((x₂ j).val : ℤ) * (W k.1 j : ℤ)) := Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hFk_int
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hv0
    apply hne
    ext j
    have hj := congr_fun hv0 j
    dsimp only [v, Pi.zero_apply] at hj
    omega
  · intro j
    dsimp only [v]
    have h1 := (x₁ j).isLt
    have h2 := (x₂ j).isLt
    rw [abs_le]
    omega
  · intro i
    obtain ⟨α, hα⟩ := hspan i
    have hq : ((∑ j : Fin N, (W i j : ℤ) * v j : ℤ) : ℚ) = 0 := by
      push_cast
      calc ∑ j : Fin N, (W i j : ℚ) * (v j : ℚ)
          = ∑ j : Fin N, (∑ k : I, α k * (W k.1 j : ℚ)) * (v j : ℚ) := by
            refine Finset.sum_congr rfl (fun j _ => by rw [hα j])
        _ = ∑ j : Fin N, ∑ k : I, α k * ((W k.1 j : ℚ) * (v j : ℚ)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k _ => by ring)
        _ = ∑ k : I, α k * (∑ j : Fin N, (W k.1 j : ℚ) * (v j : ℚ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
        _ = ∑ k : I, α k * 0 := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            have hk_q : (∑ j : Fin N, (W k.1 j : ℚ) * (v j : ℚ)) = 0 := by
              exact_mod_cast hv_ker_I k
            rw [hk_q]
        _ = 0 := by simp
    exact_mod_cast hq

/-- `Submodule.span ℚ` formulation of `pigeonhole_short_kernel_vector_rank_row_sum`. -/
theorem pigeonhole_short_kernel_vector_rank_row_sum_of_span {L N B C r : ℕ}
    (W : Fin L → Fin N → ℕ)
    (hW_sum : ∀ i : Fin L, ∑ j : Fin N, W i j ≤ C)
    (I : Finset (Fin L)) (hI_card : I.card ≤ r)
    (hspan : ∀ i : Fin L,
      (fun j : Fin N => (W i j : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun k : I => fun j : Fin N => (W k.1 j : ℚ))))
    (hpig : (C * B + 1) ^ r < (B + 1) ^ N) :
    ∃ v : Fin N → ℤ,
      v ≠ 0 ∧
      (∀ j : Fin N, |v j| ≤ (B : ℤ)) ∧
      (∀ i : Fin L, ∑ j : Fin N, (W i j : ℤ) * v j = 0) := by
  refine pigeonhole_short_kernel_vector_rank_row_sum W hW_sum I hI_card ?_ hpig
  intro i
  obtain ⟨α, hα⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (hspan i)
  refine ⟨fun k => α k, fun j => ?_⟩
  have hj := congr_fun hα.symm j
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
  rw [hj]
  refine Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => ?_)
  simp [Finsupp.notMem_support_iff.mp hk]

/-- **`Matrix.rank` Formulation of Rank-Based Row-Sum Pigeonhole (`pigeonhole_short_kernel_vector_of_matrix_rank_row_sum`):**
Directly takes `(Matrix.of (fun i j => (W i j : ℚ))).rank ≤ r` without requiring the caller to
supply an explicit spanning row subset `I`, extracting a basis of the row space of size `≤ r`
automatically. -/
theorem pigeonhole_short_kernel_vector_of_matrix_rank_row_sum {L N B C r : ℕ}
    (W : Fin L → Fin N → ℕ)
    (hW_sum : ∀ i : Fin L, ∑ j : Fin N, W i j ≤ C)
    (hW_rank : (Matrix.of (fun i : Fin L => fun j : Fin N => (W i j : ℚ))).rank ≤ r)
    (hpig : (C * B + 1) ^ r < (B + 1) ^ N) :
    ∃ v : Fin N → ℤ,
      v ≠ 0 ∧
      (∀ j : Fin N, |v j| ≤ (B : ℤ)) ∧
      (∀ i : Fin L, ∑ j : Fin N, (W i j : ℤ) * v j = 0) := by
  classical
  let M : Matrix (Fin L) (Fin N) ℚ := Matrix.of (fun i j => (W i j : ℚ))
  let row : Fin L → (Fin N → ℚ) := M.row
  -- Extract a maximal linearly independent subset of row indices via `exists_linearIndependent`.
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℚ (Set.range row)
  -- Pick one index `i : Fin L` for each vector `u ∈ s`.
  have hpick : ∀ u : s, ∃ i : Fin L, row i = u.1 := fun u => hs_sub u.2
  let idx : s → Fin L := fun u => Classical.choose (hpick u)
  have hidx_eq : ∀ u : s, row (idx u) = u.1 := fun u => Classical.choose_spec (hpick u)
  have hidx_inj : Function.Injective idx := by
    intro u₁ u₂ h
    ext
    rw [← hidx_eq u₁, ← hidx_eq u₂, h]
  have hs_fin : s.Finite := (Set.finite_range row).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  let I : Finset (Fin L) := Finset.univ.image idx
  have hI_card_eq : I.card = Fintype.card s := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ]
  -- Relate `Fintype.card s` to `M.rank = Module.finrank ℚ (Submodule.span ℚ (Set.range M.row))`.
  have hrank_eq : Module.finrank ℚ (Submodule.span ℚ (Set.range row)) = M.rank :=
    Matrix.finrank_span_range_row M
  have hcard_le_rank : Fintype.card s ≤ M.rank := by
    rw [← hrank_eq]
    have hli : LinearIndependent ℚ (fun u : s => (⟨u.1, Submodule.subset_span (hs_sub u.2)⟩ :
        Submodule.span ℚ (Set.range row))) := by
      rw [Fintype.linearIndependent_iff] at hs_ind ⊢
      intro g hg
      apply hs_ind g
      have := congrArg Subtype.val hg
      simpa using this
    exact hli.fintype_card_le_finrank
  have hI_card : I.card ≤ r := by
    rw [hI_card_eq]
    exact le_trans hcard_le_rank hW_rank
  refine pigeonhole_short_kernel_vector_rank_row_sum_of_span W hW_sum I hI_card ?_ hpig
  intro i
  have hmem_s : row i ∈ Submodule.span ℚ s := by
    rw [hs_span]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hs_sub_I : s ⊆ Set.range (fun k : I => row k.1) := by
    intro u hu
    refine ⟨⟨idx ⟨u, hu⟩, Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩⟩, ?_⟩
    exact hidx_eq ⟨u, hu⟩
  exact Submodule.span_mono hs_sub_I hmem_s

/-! ## Section 3: Wide Unclustered Hankel Matrix — Global `(2S - 3I)`-Descent & Unconditional `Z_0` Non-Vanishing -/

/-- Exact coefficient-level relation `P_v(X) = (2X - 3) * P_u(X)` for `v : Fin M → ℤ` and
`u : Fin (M - 1) → ℤ` (`2 ≤ M`). -/
def IsTwoSSubThreeProduct {M : ℕ} (hM : 2 ≤ M) (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ) : Prop :=
  v ⟨0, by omega⟩ = -3 * u ⟨0, by omega⟩ ∧
  (∀ i : ℕ, (hi : i + 1 < M - 1) →
    v ⟨i + 1, by omega⟩ = 2 * u ⟨i, by omega⟩ - 3 * u ⟨i + 1, hi⟩) ∧
  v ⟨M - 1, by omega⟩ = 2 * u ⟨M - 2, by omega⟩

/-- **Polynomial Bridge (`isTwoSSubThreeProduct_of_polynomial_eq`):**
Any polynomial factorization `P_v(X) = (2X - 3) * P_u(X)` over `ℤ[X]` satisfies the exact
coefficient relation `IsTwoSSubThreeProduct hM v u`. -/
theorem isTwoSSubThreeProduct_of_polynomial_eq {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ)
    (hpoly : (∑ i : Fin M, Polynomial.C (v i) * Polynomial.X ^ i.1) =
      (2 * Polynomial.X - 3) * (∑ i : Fin (M - 1), Polynomial.C (u i) * Polynomial.X ^ i.1)) :
    IsTwoSSubThreeProduct hM v u := by
  have hcoeff_v : ∀ k : ℕ, (hk : k < M) →
      (∑ i : Fin M, Polynomial.C (v i) * Polynomial.X ^ i.1).coeff k = v ⟨k, hk⟩ := by
    intro k hk
    change Polynomial.lcoeff ℤ k (∑ i : Fin M, Polynomial.C (v i) * Polynomial.X ^ i.1) = _
    rw [map_sum]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      have hne' : k ≠ i.1 := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcoeff_u : ∀ k : ℕ,
      (∑ i : Fin (M - 1), Polynomial.C (u i) * Polynomial.X ^ i.1).coeff k =
        if h : k < M - 1 then u ⟨k, h⟩ else 0 := by
    intro k
    change Polynomial.lcoeff ℤ k (∑ i : Fin (M - 1), Polynomial.C (u i) * Polynomial.X ^ i.1) = _
    rw [map_sum]
    by_cases hk : k < M - 1
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hne
        have hne' : k ≠ i.1 := fun h => hne (Fin.ext h.symm)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hne' : k ≠ i.1 := by omega
      simp [hne']
  have hcoeff_rhs : ∀ k : ℕ,
      ((2 * Polynomial.X - 3) * (∑ i : Fin (M - 1), Polynomial.C (u i) * Polynomial.X ^ i.1)).coeff k =
        (if k = 0 then 0 else 2 * (if h : k - 1 < M - 1 then u ⟨k - 1, h⟩ else 0)) -
        3 * (if h : k < M - 1 then u ⟨k, h⟩ else 0) := by
    intro k
    let Pu : Polynomial ℤ := ∑ i : Fin (M - 1), Polynomial.C (u i) * Polynomial.X ^ i.1
    change ((2 * Polynomial.X - 3) * Pu).coeff k = _
    rw [sub_mul, Polynomial.coeff_sub, mul_assoc,
      show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl,
      show (3 : Polynomial ℤ) = Polynomial.C 3 from rfl,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hcoeff_u k]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.coeff_X_mul]
      dsimp only [Pu]
      rw [hcoeff_u m]
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congrArg (fun p => p.coeff 0) hpoly
    rw [hcoeff_v 0 (by omega), hcoeff_rhs 0] at h0
    have hlt : 0 < M - 1 := by omega
    simp only [↓reduceIte, hlt, ↓reduceDIte, zero_sub] at h0
    linarith
  · intro i hi
    have h1 := congrArg (fun p => p.coeff (i + 1)) hpoly
    rw [hcoeff_v (i + 1) (by omega), hcoeff_rhs (i + 1)] at h1
    have hlt0 : i < M - 1 := by omega
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hlt0, hi, ↓reduceDIte] at h1
    exact h1
  · have hlast := congrArg (fun p => p.coeff (M - 1)) hpoly
    rw [hcoeff_v (M - 1) (by omega), hcoeff_rhs (M - 1)] at hlast
    have hne0 : M - 1 ≠ 0 := by omega
    have hlt2 : M - 1 - 1 < M - 1 := by omega
    have hsub : M - 1 - 1 = M - 2 := by omega
    simp only [hne0, ↓reduceIte, hlt2, lt_irrefl, ↓reduceDIte, mul_zero, sub_zero] at hlast
    simpa [hsub] using hlast

/-- **Global `(2S - 3I)`-Descent `ℓ_∞` Bound (`global_two_S_sub_three_descent_linf_bound`):**
If `P_v(X) = (2X - 3) * P_u(X)` over `ℤ[X]` and `∀ i, |v i| ≤ B`, then `∀ i, |u i| ≤ B` globally
with **zero** height blowup and **zero** clustering. -/
theorem global_two_S_sub_three_descent_linf_bound {M : ℕ} (hM : 2 ≤ M)
    (v : Fin M → ℤ) (u : Fin (M - 1) → ℤ) (B : ℕ)
    (hprod : IsTwoSSubThreeProduct hM v u)
    (hv : ∀ i : Fin M, |v i| ≤ (B : ℤ)) :
    ∀ i : Fin (M - 1), |u i| ≤ (B : ℤ) := by
  rcases hprod with ⟨h0, hmid, _⟩
  have haux : ∀ k : ℕ, (hk : k < M - 1) → |u ⟨k, hk⟩| ≤ (B : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hv0 : |v ⟨0, by omega⟩| ≤ (B : ℤ) := hv ⟨0, by omega⟩
      rw [h0] at hv0
      rw [abs_le] at hv0 ⊢
      omega
    | succ m ih =>
      intro hmk
      have ihm : |u ⟨m, by omega⟩| ≤ (B : ℤ) := ih (by omega)
      have hvm : |v ⟨m + 1, by omega⟩| ≤ (B : ℤ) := hv ⟨m + 1, by omega⟩
      have heq := hmid m hmk
      rw [heq] at hvm
      rw [abs_le] at ihm hvm ⊢
      omega
  intro i
  exact haux i.1 i.2

/-- **5-Line Unconditional Row-Space Exclusion (`wide_hankel_y_not_in_rowspace`):**
For any `3/2`-orbit (`∀ t, 2 * y (t + 1) = 3 * y t + ε t`) and `2 ≤ M`, if the `L + 1` rows of
`W_{L+1, M-1}` are linearly independent over `ℚ`, then `y_{[0, M)}` does NOT lie in the `ℚ`-row
space of `W_{L, M}`. -/
theorem wide_hankel_y_not_in_rowspace (y ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hind : LinearIndependent ℚ
      (fun i : Fin (L + 1) => fun j : Fin (M - 1) => (ε (i.1 + j.1) : ℚ))) :
    (fun j : Fin M => (y j.1 : ℚ)) ∉
      Submodule.span ℚ (Set.range (fun i : Fin L => fun j : Fin M => (ε (i.1 + j.1) : ℚ))) := by
  intro hmem
  obtain ⟨c_supp, hc_eq⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hmem
  let c : Fin L → ℚ := fun i => c_supp i
  have hy_eq : ∀ j : Fin M, (y j.1 : ℚ) = ∑ i : Fin L, c i * (ε (i.1 + j.1) : ℚ) := by
    intro j
    have hj := congr_fun hc_eq.symm j
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [hj]
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    simp [Finsupp.notMem_support_iff.mp hi]
  let c_ext : ℕ → ℚ := fun k => if h : k < L then c ⟨k, h⟩ else 0
  let d : Fin (L + 1) → ℚ := fun k =>
    (if k.1 = 0 then (-1 : ℚ) else 2 * c_ext (k.1 - 1)) - 3 * c_ext k.1
  have hd_zero : ∀ k : Fin (L + 1), d k = 0 := by
    apply Fintype.linearIndependent_iff.mp hind d
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hsplit : ∑ k : Fin (L + 1), d k * (ε (k.1 + j.1) : ℚ) =
        (∑ k : Fin (L + 1), (if k.1 = 0 then (-1 : ℚ) else 2 * c_ext (k.1 - 1)) * (ε (k.1 + j.1) : ℚ)) -
        (∑ k : Fin (L + 1), (3 * c_ext k.1) * (ε (k.1 + j.1) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by dsimp only [d]; ring)
    rw [hsplit]
    have hsum1 : ∑ k : Fin (L + 1), (if k.1 = 0 then (-1 : ℚ) else 2 * c_ext (k.1 - 1)) * (ε (k.1 + j.1) : ℚ) =
        -(ε j.1 : ℚ) + 2 * (y (j.1 + 1) : ℚ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, zero_add, neg_one_mul, Fin.val_succ,
        Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hy1 : (y (j.1 + 1) : ℚ) = ∑ i : Fin L, c i * (ε (i.1 + (j.1 + 1)) : ℚ) :=
        hy_eq ⟨j.1 + 1, by omega⟩
      rw [hy1, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hce : c_ext i.1 = c i := by simp only [c_ext, i.2, ↓reduceDIte]
      have hidx : i.1 + 1 + j.1 = i.1 + (j.1 + 1) := by omega
      rw [hce, hidx]
      ring
    have hsum2 : ∑ k : Fin (L + 1), (3 * c_ext k.1) * (ε (k.1 + j.1) : ℚ) =
        3 * (y j.1 : ℚ) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : c_ext L = 0 := by simp only [c_ext, lt_irrefl, ↓reduceDIte]
      simp only [Fin.val_last, hlast, mul_zero, zero_mul, add_zero, Fin.val_castSucc]
      have hy0 : (y j.1 : ℚ) = ∑ i : Fin L, c i * (ε (i.1 + j.1) : ℚ) :=
        hy_eq ⟨j.1, by omega⟩
      rw [hy0, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hce : c_ext i.1 = c i := by simp only [c_ext, i.2, ↓reduceDIte]
      rw [hce]
      ring
    rw [hsum1, hsum2]
    have hr : (2 : ℚ) * (y (j.1 + 1) : ℚ) = 3 * (y j.1 : ℚ) + (ε j.1 : ℚ) := by
      exact_mod_cast hrec j.1
    linarith
  have hc_ext_zero : ∀ t ≤ L, c_ext (L - t) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.sub_zero, c_ext, lt_irrefl, ↓reduceDIte]
    | succ m ih =>
      intro hm
      have hih : c_ext (L - m) = 0 := ih (by omega)
      have hdk : d ⟨L - m, by omega⟩ = 0 := hd_zero ⟨L - m, by omega⟩
      have hne0 : L - m ≠ 0 := by omega
      dsimp only [d] at hdk
      simp only [hne0, ↓reduceIte, hih, mul_zero, sub_zero] at hdk
      have hsub : L - m - 1 = L - (m + 1) := by omega
      rw [hsub] at hdk
      linarith
  have hc0 : c_ext 0 = 0 := by
    have := hc_ext_zero L le_rfl
    simpa using this
  have hd0 : d ⟨0, Nat.succ_pos L⟩ = 0 := hd_zero ⟨0, Nat.succ_pos L⟩
  dsimp only [d] at hd0
  simp only [↓reduceIte, hc0, mul_zero, sub_zero] at hd0
  norm_num at hd0

/-- **Unconditional Wide-Hankel `Z_0` Non-Vanishing Theorem (`wide_hankel_Z0_nonvanishing`):**
For any `3/2`-orbit (`∀ t, 2 * y (t + 1) = 3 * y t + ε t`) and `2 ≤ M`, if the `L + 1` rows of
`W_{L+1, M-1}` are linearly independent over `ℚ`, then:
1. `y_{[0, M)} ∉ RowSpace_ℚ(W_{L, M})`, and
2. there exists an integer vector `v : Fin M → ℤ` in `ker(W_{L, M})` (`∀ i : Fin L, ∑ j, ε(i+j) v_j = 0`)
   with `Z_0(v) = ∑ j : Fin M, (y j : ℤ) * v j ≠ 0`. -/
theorem wide_hankel_Z0_nonvanishing (y ε : ℕ → ℕ) (L M : ℕ) (hM : 2 ≤ M)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hind : LinearIndependent ℚ
      (fun i : Fin (L + 1) => fun j : Fin (M - 1) => (ε (i.1 + j.1) : ℚ))) :
    (fun j : Fin M => (y j.1 : ℚ)) ∉
      Submodule.span ℚ (Set.range (fun i : Fin L => fun j : Fin M => (ε (i.1 + j.1) : ℚ))) ∧
    ∃ v : Fin M → ℤ,
      (∀ i : Fin L, ∑ j : Fin M, (ε (i.1 + j.1) : ℤ) * v j = 0) ∧
      ∑ j : Fin M, (y j.1 : ℤ) * v j ≠ 0 := by
  have hnotmem := wide_hankel_y_not_in_rowspace y ε L M hM hrec hind
  refine ⟨hnotmem, ?_⟩
  let S : Submodule ℚ (Fin M → ℚ) :=
    Submodule.span ℚ (Set.range (fun i : Fin L => fun j : Fin M => (ε (i.1 + j.1) : ℚ)))
  let y_vec : Fin M → ℚ := fun j => (y j.1 : ℚ)
  have hq_ne : S.mkQ y_vec ≠ 0 := by
    intro h0
    exact hnotmem ((Submodule.Quotient.mk_eq_zero S).mp h0)
  -- Construct a linear functional on (Fin M → ℚ) ⧸ S that does not vanish on S.mkQ y_vec.
  let b := Module.Basis.ofVectorSpace ℚ ((Fin M → ℚ) ⧸ S)
  have hcoord : ∃ idx, b.repr (S.mkQ y_vec) idx ≠ 0 := by
    by_contra h
    push Not at h
    apply hq_ne
    apply b.repr.injective
    ext idx
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact h idx
  obtain ⟨idx, hidx⟩ := hcoord
  let ψ : ((Fin M → ℚ) ⧸ S) →ₗ[ℚ] ℚ := b.coord idx
  have hψ : ψ (S.mkQ y_vec) ≠ 0 := hidx
  let φ : (Fin M → ℚ) →ₗ[ℚ] ℚ := ψ.comp S.mkQ
  let w : Fin M → ℚ := fun j => φ (Pi.single j (1 : ℚ))
  have hφ_eq : ∀ x : Fin M → ℚ, φ x = ∑ j : Fin M, x j * w j := by
    intro x
    have hx : x = ∑ j : Fin M, x j • Pi.single j (1 : ℚ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, smul_eq_mul, w]
  have hw_ker : ∀ i : Fin L, ∑ j : Fin M, (ε (i.1 + j.1) : ℚ) * w j = 0 := by
    intro i
    rw [← hφ_eq]
    change ψ (S.mkQ (fun j : Fin M => (ε (i.1 + j.1) : ℚ))) = 0
    have hmem_i : (fun j : Fin M => (ε (i.1 + j.1) : ℚ)) ∈ S :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hmem_i, map_zero]
  have hw_y : ∑ j : Fin M, (y j.1 : ℚ) * w j ≠ 0 := by
    rw [← hφ_eq]
    exact hψ
  -- Clear denominators of w : Fin M → ℚ to obtain an integer vector v : Fin M → ℤ.
  let D : ℕ := ∏ j : Fin M, (w j).den
  have hD_pos : 0 < D := Finset.prod_pos (fun j _ => (w j).pos)
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  let v : Fin M → ℤ := fun j => (w j).num * ((D / (w j).den : ℕ) : ℤ)
  have hv_cast : ∀ j : Fin M, (v j : ℚ) = (D : ℚ) * w j := by
    intro j
    dsimp only [v]
    have hdvd : (w j).den ∣ D := Finset.dvd_prod_of_mem (fun k => (w k).den) (Finset.mem_univ j)
    have hD_eq : ((D / (w j).den : ℕ) : ℚ) * ((w j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((w j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w j).den_nz
    calc (v j : ℚ)
        = ((w j).num : ℚ) * ((D / (w j).den : ℕ) : ℚ) := by dsimp only [v]; push_cast; rfl
      _ = ((w j).num : ℚ) * ((D : ℚ) / ((w j).den : ℚ)) := by
          congr 1
          rw [eq_div_iff hden_ne]
          exact hD_eq
      _ = (D : ℚ) * (((w j).num : ℚ) / ((w j).den : ℚ)) := by ring
      _ = (D : ℚ) * w j := by rw [Rat.num_div_den]
  refine ⟨v, ?_, ?_⟩
  · intro i
    have hq : ((∑ j : Fin M, (ε (i.1 + j.1) : ℤ) * v j : ℤ) : ℚ) = 0 := by
      push_cast
      calc ∑ j : Fin M, (ε (i.1 + j.1) : ℚ) * (v j : ℚ)
          = ∑ j : Fin M, (ε (i.1 + j.1) : ℚ) * ((D : ℚ) * w j) := by
            refine Finset.sum_congr rfl (fun j _ => by rw [hv_cast j])
        _ = (D : ℚ) * ∑ j : Fin M, (ε (i.1 + j.1) : ℚ) * w j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = (D : ℚ) * 0 := by rw [hw_ker i]
        _ = 0 := mul_zero _
    exact_mod_cast hq
  · intro h0
    have hq : ((∑ j : Fin M, (y j.1 : ℤ) * v j : ℤ) : ℚ) = 0 := by exact_mod_cast h0
    push_cast at hq
    have hmul : (D : ℚ) * ∑ j : Fin M, (y j.1 : ℚ) * w j = 0 := by
      calc (D : ℚ) * ∑ j : Fin M, (y j.1 : ℚ) * w j
          = ∑ j : Fin M, (y j.1 : ℚ) * ((D : ℚ) * w j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ j : Fin M, (y j.1 : ℚ) * (v j : ℚ) := by
            refine Finset.sum_congr rfl (fun j _ => by rw [hv_cast j])
        _ = 0 := hq
    exact hw_y ((mul_eq_zero.mp hmul).resolve_left hD_ne)

#print axioms periodic_gap_run_imp_isPeriodicRunOn
#print axioms periodic_run_seed_lower_bound
#print axioms geometric_block_run_no_positive_orbit
#print axioms constant_ratio_periodic_runs_no_positive_orbit
#print axioms subcritical_variation_no_positive_orbit
#print axioms pigeonhole_short_kernel_vector_rank_row_sum
#print axioms pigeonhole_short_kernel_vector_rank_row_sum_of_span
#print axioms pigeonhole_short_kernel_vector_of_matrix_rank_row_sum
#print axioms isTwoSSubThreeProduct_of_polynomial_eq
#print axioms global_two_S_sub_three_descent_linf_bound
#print axioms wide_hankel_y_not_in_rowspace
#print axioms wide_hankel_Z0_nonvanishing

end PeriodicRunAndWideHankelTheorems
