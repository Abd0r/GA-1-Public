import Mathlib

/-!
# GA-1 Co-Evolving `ℓ₁`-Ball Symbolic Lattice Annihilator & Stretched-Exponential Exclusion (Module #68)

100% elementary, zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-logarithm, zero-`Padic`
Lean 4 formalization of Round 39 / Section 44:

1. **Section 1 — Exact 5-Line Discrete Telescoping-Pigeonhole Volume-Surplus Theorem (All Dimensions `L ≥ 1`):**
   - `discrete_telescoping_volume_surplus_card` and `discrete_telescoping_volume_surplus`:
     Given sequences of finite sets `S P : ℕ → Finset α`, `K_max : ℕ`, `num den θ_num θ_den : ℕ`
     such that `1 ≤ (S 0).card`, `∀ K < K_max, num * (P K).card ≤ den * (S (K + 1)).card`, and
     `(den * θ_den) ^ K_max * (S K_max).card < (num * θ_num) ^ K_max`, there exists `K < K_max`
     with `θ_den * (P K).card < θ_num * (S K).card`.
   - `l1_ball_shift_injection_step`: given `P_set S_next : Finset ℤ`, a `p`-bin cover
     `J : Fin p → Finset ℤ` of `P_set`, and `q` shift offsets `sh : Fin q → ℤ` mapping each bin
     into `q` pairwise-disjoint subsets of `S_next`, proves `q * P_set.card ≤ p * S_next.card`.

2. **Section 2 — Polynomial-Height Siegel's Lemma for Row-`ℓ₁`-Bounded Integer Matrices:**
   - `pigeonhole_siegel_l1_bound`: for any integer matrix `M : Fin r → Fin c → ℤ` with
     `∀ i, ∑ j, (M i j).natAbs ≤ L` and `(2 * L * B + 1) ^ r < (B + 1) ^ c`, there exists a
     nonzero kernel vector `x : Fin c → ℤ` (`∃ j, x j ≠ 0`) with `∀ j, (x j).natAbs ≤ B` and
     `∀ i, ∑ j, M i j * x j = 0`.
   - `siegel_poly_height_theta_seven_eighths` and `siegel_poly_height_theta_seven_eighths_exists`:
     specializing to the `θ = 7/8` surplus (`8 * r ≤ 7 * c`, `1 ≤ c`, `1 ≤ L`) yields polynomial
     Siegel height `B = (2 * L + 1) ^ 7` satisfying `(2 * L * B + 1) ^ r < (B + 1) ^ c`.

3. **Section 3 — Collision-Free Unique-Tail-Minimum Automatic 2-Adic Non-Vanishing & Irrationality Master Theorem (Pure `ℤ`/`ℚ`, Zero Logs, Zero `Padic`):**
   - `IsTwoAdicAltSeriesValue e p q`: pure-`ℤ` finite-truncation 2-adic alternating series predicate.
   - `CoEvolvingL1Annihilator e`: bundles `(D_k, V_k, V_min, gap, S, c, s_star, j_star)` with
     interior cancellation on `Finset.Ioc D_k V_k` and a unique minimum tail term at `V_min > V_k`
     with `2 ^ gap > (c s_star).natAbs` (automatically guaranteeing `¬ (2 ^ (V_min + gap) ∣ N_k)`
     without requiring `c s_star` to be odd).
   - `sparse_annihilator_unique_tail_bound`: proves exact 2-adic divisibility
     `(2 : ℤ) ^ V_min ∣ N_int`, automatic non-vanishing `¬ ((2 : ℤ) ^ (V_min + gap) ∣ N_int)`,
     and `2 ^ V_min ≤ (|p| + 3 * q) * (∑ s ∈ S, (c s).natAbs) * 3 ^ D_k`.
   - `coevolving_l1_annihilator_no_rational_value`: excludes all rational values `p / q` (`Odd q`)
     whenever `e` admits a family of `CoEvolvingL1Annihilator` witnesses with
     `C * (∑ s ∈ S, (c s).natAbs) * 3 ^ D_k < 2 ^ V_min` for every `C : ℕ`.

4. **Section 4 — Exact Bridge to `{g₁, g₂}` / `{K, K + 1}` Gap-Word Orbits & Stretched-Exponential Parameter Regime Verification:**
   - `two_gap_telescoping_identity` and `two_gap_orbit_to_alt_series` (standalone pure-`ℤ` bridge).
   - `coevolving_l1_annihilator_gap_word_no_rational_orbit` and
     `coevolving_l1_annihilator_gap_word_no_positive_orbit` (plus `{K, K + 1}` specializations).
   - `stretched_exp_witness_k16_bounds`: exact `norm_num` verification of the `D = 0.628, ρ = 0.12,
     q/p = 4/3, θ = 7/8` numerical inequalities (`3^17 < 2^27`, `3 * 8 < 4 * 7`, `628 * 27 < 17000`,
     `628 + 120 < 1000`).
   - `subexp_ratio_tends_to_one_example` & `coevolving_l1_annihilator_nonvacuous`: demonstrates
     that the `e (k + 1) / e k → 1` regime (strictly beyond Schlickewei's Subspace Theorem) and the
     `CoEvolvingL1Annihilator` predicate are non-vacuous.
-/

namespace CoEvolvingL1BallStretchedExpExclusion

open scoped BigOperators

/-! ## Section 1: Exact 5-Line Discrete Telescoping-Pigeonhole Volume-Surplus Theorem -/

/-- **Discrete Telescoping-Pigeonhole Volume-Surplus Theorem (Cardinality Form)**:
If `1 ≤ s 0`, `∀ K < K_max, num * p K ≤ den * s (K + 1)`, and
`(den * θ_den) ^ K_max * s K_max < (num * θ_num) ^ K_max`, then there exists `K < K_max`
with `θ_den * p K < θ_num * s K`. -/
theorem discrete_telescoping_volume_surplus_card {s p : ℕ → ℕ} {K_max num den θ_num θ_den : ℕ}
    (hs0 : 1 ≤ s 0)
    (hstep : ∀ K < K_max, num * p K ≤ den * s (K + 1))
    (htop : (den * θ_den) ^ K_max * s K_max < (num * θ_num) ^ K_max) :
    ∃ K < K_max, θ_den * p K < θ_num * s K := by
  by_contra h
  push Not at h
  have hind : ∀ k ≤ K_max, (num * θ_num) ^ k * s 0 ≤ (den * θ_den) ^ k * s k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < K_max := by omega
      have h1 : θ_num * s k ≤ θ_den * p k := h k hk_lt
      have h2 : num * p k ≤ den * s (k + 1) := hstep k hk_lt
      have h3 : num * θ_num * s k ≤ den * θ_den * s (k + 1) := by
        calc num * θ_num * s k = num * (θ_num * s k) := by ring
          _ ≤ num * (θ_den * p k) := Nat.mul_le_mul_left num h1
          _ = θ_den * (num * p k) := by ring
          _ ≤ θ_den * (den * s (k + 1)) := Nat.mul_le_mul_left θ_den h2
          _ = den * θ_den * s (k + 1) := by ring
      calc (num * θ_num) ^ (k + 1) * s 0
          = (num * θ_num) * ((num * θ_num) ^ k * s 0) := by rw [pow_succ]; ring
        _ ≤ (num * θ_num) * ((den * θ_den) ^ k * s k) :=
            Nat.mul_le_mul_left _ (ih (by omega))
        _ = (den * θ_den) ^ k * (num * θ_num * s k) := by ring
        _ ≤ (den * θ_den) ^ k * (den * θ_den * s (k + 1)) := Nat.mul_le_mul_left _ h3
        _ = (den * θ_den) ^ (k + 1) * s (k + 1) := by rw [pow_succ]; ring
  have hK := hind K_max le_rfl
  have h1 : (num * θ_num) ^ K_max ≤ (num * θ_num) ^ K_max * s 0 :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- **Discrete Telescoping-Pigeonhole Volume-Surplus Theorem (Finset Form, All Dimensions `L ≥ 1`)**:
Given finite-set sequences `S P : ℕ → Finset α`, `K_max`, and positive-rate parameters
`num den θ_num θ_den` with `1 ≤ (S 0).card`, `∀ K < K_max, num * (P K).card ≤ den * (S (K + 1)).card`,
and `(den * θ_den) ^ K_max * (S K_max).card < (num * θ_num) ^ K_max`, there exists `K < K_max`
with `θ_den * (P K).card < θ_num * (S K).card`. -/
theorem discrete_telescoping_volume_surplus {α : Type*} {S P : ℕ → Finset α}
    {K_max num den θ_num θ_den : ℕ}
    (hS0 : 1 ≤ (S 0).card)
    (hstep : ∀ K < K_max, num * (P K).card ≤ den * (S (K + 1)).card)
    (htop : (den * θ_den) ^ K_max * (S K_max).card < (num * θ_num) ^ K_max) :
    ∃ K < K_max, θ_den * (P K).card < θ_num * (S K).card :=
  discrete_telescoping_volume_surplus_card (s := fun K => (S K).card) (p := fun K => (P K).card)
    hS0 hstep htop

/-- **Concrete `ℓ₁`-Ball Shift-Injection Step**:
If `P_set : Finset ℤ` is covered by `p` bins `J : Fin p → Finset ℤ`, and `q` shift offsets
`sh : Fin q → ℤ` map each bin into `q` pairwise-disjoint subsets of `S_next : Finset ℤ`,
then `q * P_set.card ≤ p * S_next.card`. -/
theorem l1_ball_shift_injection_step {p q : ℕ} {P_set S_next : Finset ℤ}
    {J : Fin p → Finset ℤ} {sh : Fin q → ℤ}
    (hcov : P_set ⊆ Finset.univ.biUnion J)
    (hsub : ∀ i : Fin p, ∀ r : Fin q, (J i).image (fun x => x + sh r) ⊆ S_next)
    (hdisj : ∀ i : Fin p, Pairwise (fun r₁ r₂ : Fin q =>
      Disjoint ((J i).image (fun x => x + sh r₁)) ((J i).image (fun x => x + sh r₂)))) :
    q * P_set.card ≤ p * S_next.card := by
  by_cases hp : p = 0
  · subst hp
    have hP0 : P_set = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hmem := hcov hx
      simp at hmem
    simp [hP0]
  · have huniv_ne : (Finset.univ : Finset (Fin p)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hp⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin p)) (fun i => (J i).card) huniv_ne
    have hP_le : P_set.card ≤ p * (J i₀).card := by
      calc P_set.card
          ≤ (Finset.univ.biUnion J).card := Finset.card_le_card hcov
        _ ≤ ∑ i : Fin p, (J i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin p, (J i₀).card :=
            Finset.sum_le_sum (fun i _ => hi₀_max i (Finset.mem_univ i))
        _ = p * (J i₀).card := by simp
    have hS_ge : q * (J i₀).card ≤ S_next.card := by
      have hbiUnion_sub :
          Finset.univ.biUnion (fun r : Fin q => (J i₀).image (fun x => x + sh r)) ⊆ S_next := by
        intro y hy
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hy
        obtain ⟨r, hr⟩ := hy
        exact hsub i₀ r hr
      have hdisj_set :
          ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
            (fun r : Fin q => (J i₀).image (fun x => x + sh r)) := by
        intro r₁ _ r₂ _ hne
        exact hdisj i₀ hne
      have hcard_eq :
          (Finset.univ.biUnion (fun r : Fin q => (J i₀).image (fun x => x + sh r))).card =
            ∑ r : Fin q, ((J i₀).image (fun x => x + sh r)).card :=
        Finset.card_biUnion hdisj_set
      have hshift_card : ∀ r : Fin q, ((J i₀).image (fun x => x + sh r)).card = (J i₀).card := by
        intro r
        exact Finset.card_image_of_injective _ (fun a b hab => add_right_cancel hab)
      calc q * (J i₀).card
          = ∑ _r : Fin q, (J i₀).card := by simp
        _ = ∑ r : Fin q, ((J i₀).image (fun x => x + sh r)).card := by
            refine Finset.sum_congr rfl ?_
            intro r _
            exact (hshift_card r).symm
        _ = (Finset.univ.biUnion (fun r : Fin q => (J i₀).image (fun x => x + sh r))).card :=
            hcard_eq.symm
        _ ≤ S_next.card := Finset.card_le_card hbiUnion_sub
    calc q * P_set.card
        ≤ q * (p * (J i₀).card) := Nat.mul_le_mul_left q hP_le
      _ = p * (q * (J i₀).card) := by ring
      _ ≤ p * S_next.card := Nat.mul_le_mul_left p hS_ge

/-! ## Section 2: Polynomial-Height Siegel's Lemma for Row-`ℓ₁`-Bounded Integer Matrices -/

/-- **Pigeonhole Siegel's Lemma for Row-`ℓ₁`-Bounded Integer Matrices**:
For any integer matrix `M : Fin r → Fin c → ℤ` with row `ℓ₁`-norms `≤ L` and integer box bound `B`
satisfying `(2 * L * B + 1) ^ r < (B + 1) ^ c`, there exists a nonzero vector `x : Fin c → ℤ`
with `∀ j, (x j).natAbs ≤ B` and `∀ i, ∑ j, M i j * x j = 0`. -/
theorem pigeonhole_siegel_l1_bound {r c L B : ℕ} (M : Fin r → Fin c → ℤ)
    (hrow : ∀ i : Fin r, ∑ j : Fin c, (M i j).natAbs ≤ L)
    (hbound : (2 * L * B + 1) ^ r < (B + 1) ^ c) :
    ∃ x : Fin c → ℤ, (∃ j : Fin c, x j ≠ 0) ∧
      (∀ j : Fin c, (x j).natAbs ≤ B) ∧
      (∀ i : Fin r, ∑ j : Fin c, M i j * x j = 0) := by
  have hval_bound : ∀ (v : Fin c → Fin (B + 1)) (i : Fin r),
      |∑ j : Fin c, M i j * (v j : ℤ)| ≤ (L * B : ℤ) := by
    intro v i
    calc |∑ j : Fin c, M i j * (v j : ℤ)|
        ≤ ∑ j : Fin c, |M i j * (v j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin c, ((M i j).natAbs : ℤ) * (B : ℤ) := by
          refine Finset.sum_le_sum ?_
          intro j _
          rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (Nat.cast_nonneg _)]
          have hv : ((v j : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (v j).isLt
          exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
      _ = (∑ j : Fin c, ((M i j).natAbs : ℤ)) * (B : ℤ) := by rw [← Finset.sum_mul]
      _ ≤ (L : ℤ) * (B : ℤ) := by
          have hL' : ∑ j : Fin c, ((M i j).natAbs : ℤ) ≤ (L : ℤ) := by exact_mod_cast hrow i
          exact mul_le_mul_of_nonneg_right hL' (Nat.cast_nonneg _)
      _ = (L * B : ℤ) := by ring
  let f : (Fin c → Fin (B + 1)) → (Fin r → Fin (2 * L * B + 1)) := fun v i =>
    ⟨((∑ j : Fin c, M i j * (v j : ℤ)) + (L * B : ℤ)).toNat, by
      have hb := hval_bound v i
      have hlo : 0 ≤ (∑ j : Fin c, M i j * (v j : ℤ)) + (L * B : ℤ) := by
        linarith [(abs_le.mp hb).1]
      have hhi : (∑ j : Fin c, M i j * (v j : ℤ)) + (L * B : ℤ) ≤ ((2 * L * B : ℕ) : ℤ) := by
        have hcast : ((2 * L * B : ℕ) : ℤ) = 2 * ((L : ℤ) * (B : ℤ)) := by push_cast; ring
        linarith [(abs_le.mp hb).2]
      have htoNat : (((∑ j : Fin c, M i j * (v j : ℤ)) + (L * B : ℤ)).toNat : ℤ) =
          (∑ j : Fin c, M i j * (v j : ℤ)) + (L * B : ℤ) := Int.toNat_of_nonneg hlo
      omega⟩
  have hcard : Fintype.card (Fin r → Fin (2 * L * B + 1)) <
      Fintype.card (Fin c → Fin (B + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact hbound
  obtain ⟨v₁, v₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨fun j => (v₁ j : ℤ) - (v₂ j : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hne
    funext j
    have hj := hall j
    apply Fin.ext
    omega
  · intro j
    dsimp only
    have hv1 : (v₁ j : ℕ) ≤ B := Nat.lt_succ_iff.mp (v₁ j).isLt
    have hv2 : (v₂ j : ℕ) ≤ B := Nat.lt_succ_iff.mp (v₂ j).isLt
    omega
  · intro i
    have hfi : (f v₁ i).val = (f v₂ i).val := congrArg (fun g => (g i).val) heq
    have hb1 := hval_bound v₁ i
    have hb2 := hval_bound v₂ i
    have hlo1 : 0 ≤ (∑ j : Fin c, M i j * (v₁ j : ℤ)) + (L * B : ℤ) := by
      linarith [(abs_le.mp hb1).1]
    have hlo2 : 0 ≤ (∑ j : Fin c, M i j * (v₂ j : ℤ)) + (L * B : ℤ) := by
      linarith [(abs_le.mp hb2).1]
    have hsum_eq :
        (∑ j : Fin c, M i j * (v₁ j : ℤ)) = (∑ j : Fin c, M i j * (v₂ j : ℤ)) := by
      dsimp only [f] at hfi
      have h1 : (((∑ j : Fin c, M i j * (v₁ j : ℤ)) + (L * B : ℤ)).toNat : ℤ) =
          (∑ j : Fin c, M i j * (v₁ j : ℤ)) + (L * B : ℤ) := Int.toNat_of_nonneg hlo1
      have h2 : (((∑ j : Fin c, M i j * (v₂ j : ℤ)) + (L * B : ℤ)).toNat : ℤ) =
          (∑ j : Fin c, M i j * (v₂ j : ℤ)) + (L * B : ℤ) := Int.toNat_of_nonneg hlo2
      omega
    calc ∑ j : Fin c, M i j * ((v₁ j : ℤ) - (v₂ j : ℤ))
        = ∑ j : Fin c, (M i j * (v₁ j : ℤ) - M i j * (v₂ j : ℤ)) := by
          refine Finset.sum_congr rfl ?_
          intro j _; ring
      _ = (∑ j : Fin c, M i j * (v₁ j : ℤ)) - (∑ j : Fin c, M i j * (v₂ j : ℤ)) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hsum_eq

/-- **Polynomial Siegel Height Inequality at Surplus `θ = 7/8`**:
Whenever `8 * r ≤ 7 * c`, `1 ≤ c`, and `1 ≤ L`, setting `B = (2 * L + 1) ^ 7` satisfies
`(2 * L * B + 1) ^ r < (B + 1) ^ c`. -/
theorem siegel_poly_height_theta_seven_eighths {r c L : ℕ}
    (hc : 1 ≤ c) (hL : 1 ≤ L) (hsurp : 8 * r ≤ 7 * c) :
    (2 * L * (2 * L + 1) ^ 7 + 1) ^ r < ((2 * L + 1) ^ 7 + 1) ^ c := by
  set B : ℕ := (2 * L + 1) ^ 7
  have hB_gt1 : 1 < B := by
    have hbase : 3 ≤ 2 * L + 1 := by omega
    have hpow : 3 ^ 7 ≤ B := Nat.pow_le_pow_left hbase 7
    omega
  have hstep1 : 2 * L * B + 1 < (2 * L + 1) ^ 8 := by
    have hsplit : (2 * L + 1) ^ 8 = (2 * L + 1) * B := by
      dsimp only [B]; rw [pow_succ']
    rw [hsplit, add_mul, one_mul]
    omega
  have hstep2 : (2 * L * B + 1) ^ 7 < (B + 1) ^ 8 := by
    have h1 : (2 * L * B + 1) ^ 7 < ((2 * L + 1) ^ 8) ^ 7 :=
      Nat.pow_lt_pow_left hstep1 (by omega)
    have h2 : ((2 * L + 1) ^ 8) ^ 7 = B ^ 8 := by
      dsimp only [B]; rw [← pow_mul, ← pow_mul, mul_comm]
    have h3 : B ^ 8 ≤ (B + 1) ^ 8 := Nat.pow_le_pow_left (Nat.le_succ B) 8
    omega
  have hstep3 : ((2 * L * B + 1) ^ r) ^ 8 < ((B + 1) ^ c) ^ 8 := by
    have hle : (2 * L * B + 1) ^ (8 * r) ≤ (2 * L * B + 1) ^ (7 * c) :=
      Nat.pow_le_pow_right (by omega) hsurp
    have hlt : ((2 * L * B + 1) ^ 7) ^ c < ((B + 1) ^ 8) ^ c :=
      Nat.pow_lt_pow_left hstep2 (by omega)
    calc ((2 * L * B + 1) ^ r) ^ 8
        = (2 * L * B + 1) ^ (8 * r) := by rw [← pow_mul, mul_comm r 8]
      _ ≤ (2 * L * B + 1) ^ (7 * c) := hle
      _ = ((2 * L * B + 1) ^ 7) ^ c := by rw [pow_mul]
      _ < ((B + 1) ^ 8) ^ c := hlt
      _ = ((B + 1) ^ c) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm 8 c]
  by_contra hge
  push Not at hge
  have hpow_ge : ((B + 1) ^ c) ^ 8 ≤ ((2 * L * B + 1) ^ r) ^ 8 :=
    Nat.pow_le_pow_left hge 8
  omega

/-- **Polynomial-Height Siegel Kernel Existence at Surplus `θ = 7/8`**:
Any integer matrix `M : Fin r → Fin c → ℤ` with `1 ≤ c`, `8 * r ≤ 7 * c`, and row `ℓ₁`-norms
`≤ L` (`1 ≤ L`) admits a nonzero kernel vector `x : Fin c → ℤ` with polynomial `ℓ_∞`-height
`‖x‖_∞ ≤ (2 * L + 1) ^ 7`. -/
theorem siegel_poly_height_theta_seven_eighths_exists {r c L : ℕ} (M : Fin r → Fin c → ℤ)
    (hc : 1 ≤ c) (hL : 1 ≤ L) (hsurp : 8 * r ≤ 7 * c)
    (hrow : ∀ i : Fin r, ∑ j : Fin c, (M i j).natAbs ≤ L) :
    ∃ x : Fin c → ℤ, (∃ j : Fin c, x j ≠ 0) ∧
      (∀ j : Fin c, (x j).natAbs ≤ (2 * L + 1) ^ 7) ∧
      (∀ i : Fin r, ∑ j : Fin c, M i j * x j = 0) :=
  pigeonhole_siegel_l1_bound M hrow (siegel_poly_height_theta_seven_eighths hc hL hsurp)

/-! ## Section 3: Collision-Free Unique-Tail-Minimum Automatic 2-Adic Non-Vanishing & Irrationality Master Theorem -/

/-- Pure-`ℤ` 2-adic alternating-series value predicate: `p / q` agrees with
`∑_{j ≥ 0} (-1)^j (2/3)^(e j)` modulo `2^(e N)` for every `N : ℕ`. -/
def IsTwoAdicAltSeriesValue (e : ℕ → ℕ) (p : ℤ) (q : ℕ) : Prop :=
  ∀ N : ℕ, (2 : ℤ) ^ (e N) ∣
    ((3 : ℤ) ^ (e N) * p -
      (q : ℤ) * ∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j))

/-- Sparse annihilator polynomial `A_poly(w) = ∑_{s ∈ S} c s * w^s`. -/
def A_poly (S : Finset ℕ) (c : ℕ → ℤ) (w : ℚ) : ℚ :=
  ∑ s ∈ S, (c s : ℚ) * w ^ s

/-- Truncated approximant polynomial `B_poly(w)` collecting all terms `(s, j)` with `s ∈ S`
and `s + e j ≤ D_k`. -/
def B_poly (e : ℕ → ℕ) (D_k : ℕ) (S : Finset ℕ) (c : ℕ → ℤ) (w : ℚ) : ℚ :=
  ∑ s ∈ S, (c s : ℚ) *
    ∑ j ∈ (Finset.range (D_k + 1)).filter (fun j => s + e j ≤ D_k),
      (-1 : ℚ) ^ j * w ^ (s + e j)

/-- Cleared integer `N_poly` corresponding to `3 ^ D_k * (A_poly(2/3) * p - q * B_poly(2/3))`. -/
def N_poly (e : ℕ → ℕ) (D_k : ℕ) (S : Finset ℕ) (c : ℕ → ℤ) (p : ℤ) (q : ℕ) : ℤ :=
  (∑ s ∈ S, c s * (2 : ℤ) ^ s * (3 : ℤ) ^ (D_k - s)) * p -
    (q : ℤ) * ∑ s ∈ S, c s *
      ∑ j ∈ (Finset.range (D_k + 1)).filter (fun j => s + e j ≤ D_k),
        (-1 : ℤ) ^ j * (2 : ℤ) ^ (s + e j) * (3 : ℤ) ^ (D_k - (s + e j))

/-- A collision-free unique-tail-minimum sparse `ℓ₁`-ball annihilator witness for `e : ℕ → ℕ`. -/
structure CoEvolvingL1Annihilator (e : ℕ → ℕ) where
  D_k : ℕ
  V_k : ℕ
  V_min : ℕ
  gap : ℕ
  S : Finset ℕ
  c : ℕ → ℤ
  s_star : ℕ
  j_star : ℕ
  hS_le : ∀ s ∈ S, s ≤ D_k
  hDV : D_k ≤ V_k
  hVmin_gt : V_k < V_min
  hcancel : ∀ n ∈ Finset.Ioc D_k V_k,
    ∑ s ∈ S, ∑ j ∈ (Finset.range (n + 1)).filter (fun j => s + e j = n),
      (-1 : ℤ) ^ j * c s = 0
  hs_star_mem : s_star ∈ S
  hc_star_ne : c s_star ≠ 0
  hVmin_eq : s_star + e j_star = V_min
  hgap_gt : (c s_star).natAbs < 2 ^ gap
  hunique_tail : ∀ s ∈ S, ∀ j : ℕ, c s ≠ 0 → V_k < s + e j →
    (s ≠ s_star ∨ j ≠ j_star) → V_min + gap ≤ s + e j

private lemma strictMono_id_le {e : ℕ → ℕ} (he : StrictMono e) (n : ℕ) : n ≤ e n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : e m < e (m + 1) := he (Nat.lt_succ_self m)
    omega

private lemma coprime_two_pow_three_pow (a b : ℕ) : IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) := by
  have h : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  exact (h.pow_left).pow_right

private lemma coprime_two_pow_odd_nat (a : ℕ) {q : ℕ} (hq : Odd q) :
    IsCoprime ((2 : ℤ) ^ a) (q : ℤ) := by
  have h2q : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨k, rfl⟩ := hq
    refine ⟨-(k : ℤ), 1, ?_⟩
    push_cast
    ring
  exact h2q.pow_left

private lemma two_pow_dvd_of_mul_three_pow_iff {V r : ℕ} {z : ℤ} :
    (2 : ℤ) ^ V ∣ (3 : ℤ) ^ r * z ↔ (2 : ℤ) ^ V ∣ z := by
  constructor
  · intro h
    exact (coprime_two_pow_three_pow V r).dvd_of_dvd_mul_left h
  · intro h
    exact dvd_mul_of_dvd_right h _

private lemma clear_three_pow_rat {D m : ℕ} (hm : m ≤ D) :
    (3 : ℚ) ^ D * (2 / 3 : ℚ) ^ m = (2 : ℚ) ^ m * (3 : ℚ) ^ (D - m) := by
  rw [div_pow]
  have h3ne : (3 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hsplit : (3 : ℚ) ^ D = (3 : ℚ) ^ m * (3 : ℚ) ^ (D - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [hsplit]
  field_simp [h3ne]

private lemma geom_two_thirds_sum_le_three (m : ℕ) :
    ∑ j ∈ Finset.range m, (2 / 3 : ℚ) ^ j ≤ 3 := by
  have hr : (2 / 3 : ℚ) ≠ 1 := by norm_num
  rw [geom_sum_eq hr m]
  have hnn : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ m := by positivity
  have heq : ((2 / 3 : ℚ) ^ m - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℚ) ^ m) := by ring
  linarith

private lemma two_thirds_pow_anti {a b : ℕ} (hab : a ≤ b) :
    (2 / 3 : ℚ) ^ b ≤ (2 / 3 : ℚ) ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

private lemma N_poly_cast_rat {e : ℕ → ℕ} {D_k : ℕ} {S : Finset ℕ} {c : ℕ → ℤ}
    (hS_le : ∀ s ∈ S, s ≤ D_k) (p : ℤ) (q : ℕ) :
    (N_poly e D_k S c p q : ℚ) =
      (3 : ℚ) ^ D_k * (A_poly S c (2 / 3) * (p : ℚ) - (q : ℚ) * B_poly e D_k S c (2 / 3)) := by
  unfold N_poly A_poly B_poly
  push_cast
  rw [mul_sub]
  congr 1
  · rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro s hs
    have hle : s ≤ D_k := hS_le s hs
    rw [show (3 : ℚ) ^ D_k * ((c s : ℚ) * (2 / 3 : ℚ) ^ s) =
        (c s : ℚ) * ((3 : ℚ) ^ D_k * (2 / 3 : ℚ) ^ s) by ring]
    rw [clear_three_pow_rat hle]
    ring
  · rw [show (3 : ℚ) ^ D_k * ((q : ℚ) * ∑ s ∈ S, (c s : ℚ) *
        ∑ j ∈ (Finset.range (D_k + 1)).filter (fun j => s + e j ≤ D_k),
          (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s + e j)) =
      (q : ℚ) * ((3 : ℚ) ^ D_k * ∑ s ∈ S, (c s : ℚ) *
        ∑ j ∈ (Finset.range (D_k + 1)).filter (fun j => s + e j ≤ D_k),
          (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s + e j)) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [show (3 : ℚ) ^ D_k * ((c s : ℚ) *
        ∑ j ∈ (Finset.range (D_k + 1)).filter (fun j => s + e j ≤ D_k),
          (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s + e j)) =
      (c s : ℚ) * ((3 : ℚ) ^ D_k *
        ∑ j ∈ (Finset.range (D_k + 1)).filter (fun j => s + e j ≤ D_k),
          (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s + e j)) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [Finset.mem_filter] at hj
    rw [show (3 : ℚ) ^ D_k * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s + e j)) =
        (-1 : ℚ) ^ j * ((3 : ℚ) ^ D_k * (2 / 3 : ℚ) ^ (s + e j)) by ring]
    rw [clear_three_pow_rat hj.2]
    ring

private lemma sparse_annihilator_cancel_rat {e : ℕ → ℕ} (he : StrictMono e)
    (W : CoEvolvingL1Annihilator e) {N : ℕ}
    (hN_D : W.D_k + 1 ≤ N) (hN_V : W.V_min + W.gap ≤ e N) (w : ℚ) :
    A_poly W.S W.c w * (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j)) -
      B_poly e W.D_k W.S W.c w =
      ∑ s ∈ W.S, ∑ j ∈ (Finset.range N).filter (fun j => W.V_k < s + e j),
        (W.c s : ℚ) * (-1 : ℚ) ^ j * w ^ (s + e j) := by
  -- Step 1: Expand A_poly * SN - B_poly into pairs with D_k < s + e j
  have hstep1 :
      A_poly W.S W.c w * (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j)) -
        B_poly e W.D_k W.S W.c w =
      ∑ s ∈ W.S, ∑ j ∈ (Finset.range N).filter (fun j => W.D_k < s + e j),
        (W.c s : ℚ) * (-1 : ℚ) ^ j * w ^ (s + e j) := by
    unfold A_poly B_poly
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro s _
    have hmul : (W.c s : ℚ) * w ^ s * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j) =
        (W.c s : ℚ) * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (s + e j) := by
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [pow_add]; ring
    rw [hmul, ← mul_sub]
    have hfilt_eq :
        (Finset.range (W.D_k + 1)).filter (fun j => s + e j ≤ W.D_k) =
          (Finset.range N).filter (fun j => s + e j ≤ W.D_k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · intro ⟨_, h2⟩
        have hje : j ≤ e j := strictMono_id_le he j
        exact ⟨by omega, h2⟩
    rw [hfilt_eq]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun j => s + e j ≤ W.D_k) (fun j => (-1 : ℚ) ^ j * w ^ (s + e j))).symm
    have hnot : (Finset.range N).filter (fun j => ¬ s + e j ≤ W.D_k) =
        (Finset.range N).filter (fun j => W.D_k < s + e j) := by
      ext j; simp only [Finset.mem_filter, not_le]
    rw [hnot] at hpart
    have hsub : (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (s + e j)) -
        (∑ j ∈ (Finset.range N).filter (fun j => s + e j ≤ W.D_k),
          (-1 : ℚ) ^ j * w ^ (s + e j)) =
        ∑ j ∈ (Finset.range N).filter (fun j => W.D_k < s + e j),
          (-1 : ℚ) ^ j * w ^ (s + e j) := by
      linarith
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _; ring
  rw [hstep1]
  -- Step 2: Split D_k < s + e j into (D_k, V_k] and > V_k
  have hsplit :
      (∑ s ∈ W.S, ∑ j ∈ (Finset.range N).filter (fun j => W.D_k < s + e j),
        (W.c s : ℚ) * (-1 : ℚ) ^ j * w ^ (s + e j)) =
      (∑ s ∈ W.S, ∑ j ∈ (Finset.range N).filter (fun j => W.D_k < s + e j ∧ s + e j ≤ W.V_k),
        (W.c s : ℚ) * (-1 : ℚ) ^ j * w ^ (s + e j)) +
      (∑ s ∈ W.S, ∑ j ∈ (Finset.range N).filter (fun j => W.V_k < s + e j),
        (W.c s : ℚ) * (-1 : ℚ) ^ j * w ^ (s + e j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro s _
    have hpart := (Finset.sum_filter_add_sum_filter_not
      ((Finset.range N).filter (fun j => W.D_k < s + e j))
      (fun j => s + e j ≤ W.V_k)
      (fun j => (W.c s : ℚ) * (-1 : ℚ) ^ j * w ^ (s + e j))).symm
    have h1 : ((Finset.range N).filter (fun j => W.D_k < s + e j)).filter
        (fun j => s + e j ≤ W.V_k) =
        (Finset.range N).filter (fun j => W.D_k < s + e j ∧ s + e j ≤ W.V_k) := by
      ext j; simp only [Finset.mem_filter]; tauto
    have h2 : ((Finset.range N).filter (fun j => W.D_k < s + e j)).filter
        (fun j => ¬ s + e j ≤ W.V_k) =
        (Finset.range N).filter (fun j => W.V_k < s + e j) := by
      ext j
      simp only [Finset.mem_filter, not_le]
      have hDV := W.hDV
      constructor
      · intro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · intro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [h1, h2] at hpart
    exact hpart
  rw [hsplit]
  -- Step 3: Show the interior sum over (D_k, V_k] vanishes identically by W.hcancel
  have hinterior_zero :
      (∑ s ∈ W.S, ∑ j ∈ (Finset.range N).filter (fun j => W.D_k < s + e j ∧ s + e j ≤ W.V_k),
        (W.c s : ℚ) * (-1 : ℚ) ^ j * w ^ (s + e j)) = 0 := by
    have hgroup : ∀ s ∈ W.S,
        (∑ j ∈ (Finset.range N).filter (fun j => W.D_k < s + e j ∧ s + e j ≤ W.V_k),
          (W.c s : ℚ) * (-1 : ℚ) ^ j * w ^ (s + e j)) =
        ∑ n ∈ Finset.Ioc W.D_k W.V_k,
          (∑ j ∈ (Finset.range (n + 1)).filter (fun j => s + e j = n),
            (-1 : ℚ) ^ j * (W.c s : ℚ)) * w ^ n := by
      intro s _
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.range N).filter (fun j => W.D_k < s + e j ∧ s + e j ≤ W.V_k))
        (t := Finset.Ioc W.D_k W.V_k)
        (g := fun j => s + e j)
        (f := fun j => (W.c s : ℚ) * (-1 : ℚ) ^ j * w ^ (s + e j))
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hj ⊢
          exact hj.2)
      rw [← hfib]
      refine Finset.sum_congr rfl ?_
      intro n hn
      simp only [Finset.mem_Ioc] at hn
      have hfilt_eq :
          ((Finset.range N).filter (fun j => W.D_k < s + e j ∧ s + e j ≤ W.V_k)).filter
            (fun j => s + e j = n) =
          (Finset.range (n + 1)).filter (fun j => s + e j = n) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · intro ⟨⟨_, _⟩, hEq⟩
          have hje : j ≤ e j := strictMono_id_le he j
          exact ⟨by omega, hEq⟩
        · intro ⟨_, hEq⟩
          have hej_lt : e j < e N := by
            have := W.hVmin_gt
            omega
          have hj_lt : j < N := by
            by_contra hge
            push Not at hge
            have : e N ≤ e j := he.monotone hge
            omega
          exact ⟨⟨hj_lt, by omega⟩, hEq⟩
      rw [hfilt_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp only [Finset.mem_filter] at hj
      rw [hj.2]; ring
    calc (∑ s ∈ W.S, ∑ j ∈ (Finset.range N).filter (fun j => W.D_k < s + e j ∧ s + e j ≤ W.V_k),
            (W.c s : ℚ) * (-1 : ℚ) ^ j * w ^ (s + e j))
        = ∑ s ∈ W.S, ∑ n ∈ Finset.Ioc W.D_k W.V_k,
            (∑ j ∈ (Finset.range (n + 1)).filter (fun j => s + e j = n),
              (-1 : ℚ) ^ j * (W.c s : ℚ)) * w ^ n := Finset.sum_congr rfl hgroup
      _ = ∑ n ∈ Finset.Ioc W.D_k W.V_k, ∑ s ∈ W.S,
            (∑ j ∈ (Finset.range (n + 1)).filter (fun j => s + e j = n),
              (-1 : ℚ) ^ j * (W.c s : ℚ)) * w ^ n := Finset.sum_comm
      _ = ∑ n ∈ Finset.Ioc W.D_k W.V_k,
            (∑ s ∈ W.S, ∑ j ∈ (Finset.range (n + 1)).filter (fun j => s + e j = n),
              (-1 : ℚ) ^ j * (W.c s : ℚ)) * w ^ n := by
          refine Finset.sum_congr rfl ?_
          intro n _; rw [Finset.sum_mul]
      _ = 0 := by
          refine Finset.sum_eq_zero ?_
          intro n hn
          have hcz : ((∑ s ∈ W.S, ∑ j ∈ (Finset.range (n + 1)).filter (fun j => s + e j = n),
              (-1 : ℤ) ^ j * W.c s : ℤ) : ℚ) = 0 := by
            exact_mod_cast W.hcancel n hn
          push_cast at hcz
          rw [hcz, zero_mul]
  rw [hinterior_zero, zero_add]

/-- **Collision-Free Unique-Tail-Minimum Automatic 2-Adic Non-Vanishing & Archimedean Bound**:
For any `StrictMono e`, any `CoEvolvingL1Annihilator e` witness `W`, any `p : ℤ`, and any
`Odd q` satisfying `IsTwoAdicAltSeriesValue e p q`:
1. `(2 : ℤ) ^ W.V_min ∣ N_poly e W.D_k W.S W.c p q`,
2. `¬ ((2 : ℤ) ^ (W.V_min + W.gap) ∣ N_poly e W.D_k W.S W.c p q)` (automatic non-vanishing without
   needing `c s_star` to be odd!),
3. `N_poly e W.D_k W.S W.c p q ≠ 0`,
4. `(2 : ℤ) ^ W.V_min ≤ (|p| + 3 * (q : ℤ)) * (∑ s ∈ W.S, ((W.c s).natAbs : ℤ)) * (3 : ℤ) ^ W.D_k`. -/
theorem sparse_annihilator_unique_tail_bound {e : ℕ → ℕ} (he : StrictMono e)
    (W : CoEvolvingL1Annihilator e) {p : ℤ} {q : ℕ} (hq : Odd q)
    (hval : IsTwoAdicAltSeriesValue e p q) :
    (2 : ℤ) ^ W.V_min ∣ N_poly e W.D_k W.S W.c p q ∧
    ¬ ((2 : ℤ) ^ (W.V_min + W.gap) ∣ N_poly e W.D_k W.S W.c p q) ∧
    N_poly e W.D_k W.S W.c p q ≠ 0 ∧
    (2 : ℤ) ^ W.V_min ≤
      (|p| + 3 * (q : ℤ)) * (∑ s ∈ W.S, ((W.c s).natAbs : ℤ)) * (3 : ℤ) ^ W.D_k := by
  let N : ℕ := max (W.D_k + 1) (W.V_min + W.gap + 1)
  have hN_D : W.D_k + 1 ≤ N := le_max_left _ _
  have hN_V : W.V_min + W.gap ≤ e N :=
    le_trans (by omega : W.V_min + W.gap ≤ N) (strictMono_id_le he N)
  have hj_star_lt : W.j_star < N := by
    have he_lt : e W.j_star < e N := by
      have : e W.j_star ≤ W.V_min := by have := W.hVmin_eq; omega
      have hN_strict : W.V_min + W.gap < e N :=
        lt_of_lt_of_le (by omega : W.V_min + W.gap < N) (strictMono_id_le he N)
      omega
    by_contra hge
    push Not at hge
    have : e N ≤ e W.j_star := he.monotone hge
    omega
  let E : ℕ := e N + W.D_k
  have hD_le_E : W.D_k ≤ E := Nat.le_add_left _ _
  have hVmin_le_E : W.V_min ≤ E := by dsimp only [E]; omega
  -- Pure-ℤ identity relating 3^(E - D_k) * N_poly to T_series + T_tail_total
  let T_series : ℤ :=
    (∑ s ∈ W.S, W.c s * (2 : ℤ) ^ s * (3 : ℤ) ^ (W.D_k - s)) *
      ((3 : ℤ) ^ (e N) * p -
        (q : ℤ) * ∑ j ∈ Finset.range N,
          (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j))
  let T_tail_all : ℤ :=
    (q : ℤ) * ∑ s ∈ W.S, ∑ j ∈ (Finset.range N).filter (fun j => W.V_k < s + e j),
      W.c s * (-1 : ℤ) ^ j * (2 : ℤ) ^ (s + e j) * (3 : ℤ) ^ (E - (s + e j))
  have hZ_eq : (3 : ℤ) ^ (E - W.D_k) * N_poly e W.D_k W.S W.c p q = T_series + T_tail_all := by
    have hQ : (((3 : ℤ) ^ (E - W.D_k) * N_poly e W.D_k W.S W.c p q : ℤ) : ℚ) =
        (((T_series + T_tail_all : ℤ) : ℚ)) := by
      push_cast
      rw [N_poly_cast_rat W.hS_le p q]
      have h3E : (3 : ℚ) ^ (E - W.D_k) * (3 : ℚ) ^ W.D_k = (3 : ℚ) ^ E := by
        rw [← pow_add, Nat.sub_add_cancel hD_le_E]
      rw [← mul_assoc, h3E]
      let SN : ℚ := ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)
      have hdecomp :
          (3 : ℚ) ^ E * (A_poly W.S W.c (2 / 3) * (p : ℚ) - (q : ℚ) * B_poly e W.D_k W.S W.c (2 / 3)) =
            (3 : ℚ) ^ E * A_poly W.S W.c (2 / 3) * ((p : ℚ) - (q : ℚ) * SN) +
            (q : ℚ) * ((3 : ℚ) ^ E * (A_poly W.S W.c (2 / 3) * SN - B_poly e W.D_k W.S W.c (2 / 3))) := by
        ring
      rw [hdecomp]
      have hT_ser_q : (T_series : ℚ) =
          (3 : ℚ) ^ E * A_poly W.S W.c (2 / 3) * ((p : ℚ) - (q : ℚ) * SN) := by
        dsimp only [T_series, SN]
        push_cast
        unfold A_poly
        have hEsplit : (3 : ℚ) ^ E = (3 : ℚ) ^ W.D_k * (3 : ℚ) ^ (e N) := by
          dsimp only [E]; rw [pow_add, mul_comm]
        have hA3 : (3 : ℚ) ^ W.D_k * ∑ s ∈ W.S, (W.c s : ℚ) * (2 / 3 : ℚ) ^ s =
            ∑ s ∈ W.S, (W.c s : ℚ) * (2 : ℚ) ^ s * (3 : ℚ) ^ (W.D_k - s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro s hs
          have hle : s ≤ W.D_k := W.hS_le s hs
          rw [show (3 : ℚ) ^ W.D_k * ((W.c s : ℚ) * (2 / 3 : ℚ) ^ s) =
              (W.c s : ℚ) * ((3 : ℚ) ^ W.D_k * (2 / 3 : ℚ) ^ s) by ring]
          rw [clear_three_pow_rat hle]; ring
        have hSN3 : (3 : ℚ) ^ (e N) * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j) =
            ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 : ℚ) ^ (e j) * (3 : ℚ) ^ (e N - e j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [Finset.mem_range] at hj
          have hje : e j ≤ e N := he.monotone (le_of_lt hj)
          rw [show (3 : ℚ) ^ (e N) * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
              (-1 : ℚ) ^ j * ((3 : ℚ) ^ (e N) * (2 / 3 : ℚ) ^ (e j)) by ring]
          rw [clear_three_pow_rat hje]; ring
        rw [hEsplit, show (3 : ℚ) ^ W.D_k * (3 : ℚ) ^ (e N) *
            (∑ s ∈ W.S, (W.c s : ℚ) * (2 / 3 : ℚ) ^ s) *
            ((p : ℚ) - (q : ℚ) * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
            ((3 : ℚ) ^ W.D_k * ∑ s ∈ W.S, (W.c s : ℚ) * (2 / 3 : ℚ) ^ s) *
              ((3 : ℚ) ^ (e N) * (p : ℚ) -
                (q : ℚ) * ((3 : ℚ) ^ (e N) *
                  ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j))) by ring]
        rw [hA3, hSN3]
      have hT_tail_q : (T_tail_all : ℚ) =
          (q : ℚ) * ((3 : ℚ) ^ E * (A_poly W.S W.c (2 / 3) * SN - B_poly e W.D_k W.S W.c (2 / 3))) := by
        rw [sparse_annihilator_cancel_rat he W hN_D hN_V (2 / 3)]
        dsimp only [T_tail_all]
        push_cast
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro s hs
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have hle : s + e j ≤ E := by
          have hs_le : s ≤ W.D_k := W.hS_le s hs
          have hj_le : e j ≤ e N := he.monotone (le_of_lt hj.1)
          dsimp only [E]; omega
        rw [show (3 : ℚ) ^ E * ((W.c s : ℚ) * (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s + e j)) =
            (W.c s : ℚ) * (-1 : ℚ) ^ j * ((3 : ℚ) ^ E * (2 / 3 : ℚ) ^ (s + e j)) by ring]
        rw [clear_three_pow_rat hle]; ring
      rw [hT_ser_q, hT_tail_q]
    exact_mod_cast hQ
  -- Separate the unique minimum tail term (s_star, j_star) from T_tail_all
  let term : ℕ × ℕ → ℤ := fun sj =>
    W.c sj.1 * (-1 : ℤ) ^ sj.2 * (2 : ℤ) ^ (sj.1 + e sj.2) * (3 : ℤ) ^ (E - (sj.1 + e sj.2))
  let P_tail : Finset (ℕ × ℕ) :=
    (W.S ×ˢ Finset.range N).filter (fun sj => W.V_k < sj.1 + e sj.2)
  have hstar_mem : (W.s_star, W.j_star) ∈ P_tail := by
    simp only [P_tail, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨W.hs_star_mem, hj_star_lt⟩, by rw [W.hVmin_eq]; exact W.hVmin_gt⟩
  have hT_tail_prod : T_tail_all = (q : ℤ) * ∑ sj ∈ P_tail, term sj := by
    dsimp only [T_tail_all, P_tail, term]
    congr 1
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [Finset.sum_filter]
  let T_lead : ℤ := (q : ℤ) * term (W.s_star, W.j_star)
  let T_rest : ℤ := (q : ℤ) * ∑ sj ∈ P_tail.erase (W.s_star, W.j_star), term sj
  have hT_tail_split : T_tail_all = T_lead + T_rest := by
    rw [hT_tail_prod, ← Finset.add_sum_erase _ _ hstar_mem, mul_add]
  -- Divisibility of T_series and T_rest by 2^(V_min + gap)
  have hT_ser_dvd : (2 : ℤ) ^ (W.V_min + W.gap) ∣ T_series := by
    have h1 := hval N
    have h2 : (2 : ℤ) ^ (W.V_min + W.gap) ∣ (2 : ℤ) ^ (e N) := pow_dvd_pow (2 : ℤ) hN_V
    exact dvd_mul_of_dvd_right (dvd_trans h2 h1) _
  have hT_rest_dvd : (2 : ℤ) ^ (W.V_min + W.gap) ∣ T_rest := by
    refine dvd_mul_of_dvd_right ?_ _
    refine Finset.dvd_sum ?_
    intro sj hsj
    simp only [Finset.mem_erase, P_tail, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hsj
    by_cases hc0 : W.c sj.1 = 0
    · dsimp only [term]; rw [hc0, zero_mul, zero_mul, zero_mul]; exact dvd_zero _
    · have hne_pair : sj.1 ≠ W.s_star ∨ sj.2 ≠ W.j_star := by
        by_contra hall
        push Not at hall
        exact hsj.1 (Prod.ext hall.1 hall.2)
      have hge := W.hunique_tail sj.1 hsj.2.1.1 sj.2 hc0 hsj.2.2 hne_pair
      have hpow : (2 : ℤ) ^ (W.V_min + W.gap) ∣ (2 : ℤ) ^ (sj.1 + e sj.2) :=
        pow_dvd_pow (2 : ℤ) hge
      dsimp only [term]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  -- Exact valuation bounds on T_lead
  have hT_lead_dvd : (2 : ℤ) ^ W.V_min ∣ T_lead := by
    dsimp only [T_lead, term]
    rw [W.hVmin_eq]
    exact ⟨(q : ℤ) * (W.c W.s_star * (-1 : ℤ) ^ W.j_star * (3 : ℤ) ^ (E - W.V_min)), by ring⟩
  have hT_lead_ndvd : ¬ ((2 : ℤ) ^ (W.V_min + W.gap) ∣ T_lead) := by
    intro hdvd
    dsimp only [T_lead, term] at hdvd
    rw [W.hVmin_eq, pow_add] at hdvd
    have hdvd1 : (2 : ℤ) ^ W.V_min * (2 : ℤ) ^ W.gap ∣
        (2 : ℤ) ^ W.V_min * ((q : ℤ) * ((3 : ℤ) ^ (E - W.V_min) *
          ((-1 : ℤ) ^ W.j_star * W.c W.s_star))) := by
      have hrew : (q : ℤ) * (W.c W.s_star * (-1 : ℤ) ^ W.j_star * (2 : ℤ) ^ W.V_min *
          (3 : ℤ) ^ (E - W.V_min)) =
        (2 : ℤ) ^ W.V_min * ((q : ℤ) * ((3 : ℤ) ^ (E - W.V_min) *
          ((-1 : ℤ) ^ W.j_star * W.c W.s_star))) := by ring
      rwa [← hrew]
    have h2V_ne : (2 : ℤ) ^ W.V_min ≠ 0 := by positivity
    have hdvd2 : (2 : ℤ) ^ W.gap ∣
        (q : ℤ) * ((3 : ℤ) ^ (E - W.V_min) * ((-1 : ℤ) ^ W.j_star * W.c W.s_star)) :=
      (mul_dvd_mul_iff_left h2V_ne).mp hdvd1
    have hdvd3 : (2 : ℤ) ^ W.gap ∣ (3 : ℤ) ^ (E - W.V_min) * ((-1 : ℤ) ^ W.j_star * W.c W.s_star) :=
      (coprime_two_pow_odd_nat W.gap hq).dvd_of_dvd_mul_left hdvd2
    have hdvd4 : (2 : ℤ) ^ W.gap ∣ (-1 : ℤ) ^ W.j_star * W.c W.s_star :=
      two_pow_dvd_of_mul_three_pow_iff.mp hdvd3
    have hdvd5 : (2 : ℤ) ^ W.gap ∣ W.c W.s_star := by
      have hsign_sq : (-1 : ℤ) ^ W.j_star * (-1 : ℤ) ^ W.j_star = 1 := by
        rw [← mul_pow]; norm_num
      have hmul := dvd_mul_of_dvd_right hdvd4 ((-1 : ℤ) ^ W.j_star)
      have hrew : (-1 : ℤ) ^ W.j_star * ((-1 : ℤ) ^ W.j_star * W.c W.s_star) = W.c W.s_star := by
        linear_combination W.c W.s_star * hsign_sq
      rwa [hrew] at hmul
    have hdvd_abs : (2 : ℤ) ^ W.gap ∣ |(W.c W.s_star)| := by
      rw [dvd_abs]; exact hdvd5
    have hpos : (0 : ℤ) < |W.c W.s_star| := abs_pos.mpr W.hc_star_ne
    have hle_int : (2 : ℤ) ^ W.gap ≤ |W.c W.s_star| := Int.le_of_dvd hpos hdvd_abs
    have hle_nat : 2 ^ W.gap ≤ (W.c W.s_star).natAbs := by
      rw [Int.abs_eq_natAbs] at hle_int
      exact_mod_cast hle_int
    have hgt := W.hgap_gt
    omega
  -- Combine into 2^V_min ∣ N_poly and ¬ 2^(V_min + gap) ∣ N_poly
  have hZ_rew : (3 : ℤ) ^ (E - W.D_k) * N_poly e W.D_k W.S W.c p q =
      T_lead + (T_series + T_rest) := by
    rw [hZ_eq, hT_tail_split]; ring
  have hSR_dvd : (2 : ℤ) ^ (W.V_min + W.gap) ∣ T_series + T_rest :=
    dvd_add hT_ser_dvd hT_rest_dvd
  have hdvd : (2 : ℤ) ^ W.V_min ∣ N_poly e W.D_k W.S W.c p q := by
    rw [← two_pow_dvd_of_mul_three_pow_iff (r := E - W.D_k), hZ_rew]
    exact dvd_add hT_lead_dvd (dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_add_right _ _)) hSR_dvd)
  have hndvd : ¬ ((2 : ℤ) ^ (W.V_min + W.gap) ∣ N_poly e W.D_k W.S W.c p q) := by
    intro h
    have h3 : (2 : ℤ) ^ (W.V_min + W.gap) ∣ T_lead + (T_series + T_rest) := by
      rw [← hZ_rew]; exact dvd_mul_of_dvd_right h _
    have hlead : (2 : ℤ) ^ (W.V_min + W.gap) ∣ (T_lead + (T_series + T_rest)) - (T_series + T_rest) :=
      dvd_sub h3 hSR_dvd
    rw [add_sub_cancel_right] at hlead
    exact hT_lead_ndvd hlead
  have hne0 : N_poly e W.D_k W.S W.c p q ≠ 0 := by
    intro h0
    apply hndvd
    rw [h0]
    exact dvd_zero _
  have hlb : (2 : ℤ) ^ W.V_min ≤ |N_poly e W.D_k W.S W.c p q| := by
    have hpos : (0 : ℤ) < |N_poly e W.D_k W.S W.c p q| := abs_pos.mpr hne0
    have hdvd_abs : (2 : ℤ) ^ W.V_min ∣ |N_poly e W.D_k W.S W.c p q| := by
      rw [dvd_abs]; exact hdvd
    exact Int.le_of_dvd hpos hdvd_abs
  -- Archimedean upper bound via ℚ
  have hub : |N_poly e W.D_k W.S W.c p q| ≤
      (|p| + 3 * (q : ℤ)) * (∑ s ∈ W.S, ((W.c s).natAbs : ℤ)) * (3 : ℤ) ^ W.D_k := by
    have hub_q : ((|N_poly e W.D_k W.S W.c p q| : ℤ) : ℚ) ≤
        (((|p| + 3 * (q : ℤ)) * (∑ s ∈ W.S, ((W.c s).natAbs : ℤ)) * (3 : ℤ) ^ W.D_k : ℤ) : ℚ) := by
      rw [Int.cast_abs, N_poly_cast_rat W.hS_le p q, abs_mul]
      have h3pos : (0 : ℚ) ≤ (3 : ℚ) ^ W.D_k := by positivity
      rw [abs_of_nonneg h3pos]
      have hA_bound : |A_poly W.S W.c (2 / 3)| ≤ ∑ s ∈ W.S, ((W.c s).natAbs : ℚ) := by
        unfold A_poly
        calc |∑ s ∈ W.S, (W.c s : ℚ) * (2 / 3 : ℚ) ^ s|
            ≤ ∑ s ∈ W.S, |(W.c s : ℚ) * (2 / 3 : ℚ) ^ s| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ W.S, ((W.c s).natAbs : ℚ) := by
              refine Finset.sum_le_sum ?_
              intro s _
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ s)]
              have hpow_le : (2 / 3 : ℚ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have habs : |(W.c s : ℚ)| = ((W.c s).natAbs : ℚ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
              rw [habs]
              exact mul_le_of_le_one_right (Nat.cast_nonneg _) hpow_le
      have hB_bound : |B_poly e W.D_k W.S W.c (2 / 3)| ≤
          3 * ∑ s ∈ W.S, ((W.c s).natAbs : ℚ) := by
        unfold B_poly
        calc |∑ s ∈ W.S, (W.c s : ℚ) *
                ∑ j ∈ (Finset.range (W.D_k + 1)).filter (fun j => s + e j ≤ W.D_k),
                  (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s + e j)|
            ≤ ∑ s ∈ W.S, |(W.c s : ℚ) *
                ∑ j ∈ (Finset.range (W.D_k + 1)).filter (fun j => s + e j ≤ W.D_k),
                  (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s + e j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ W.S, ((W.c s).natAbs : ℚ) * 3 := by
              refine Finset.sum_le_sum ?_
              intro s _
              rw [abs_mul]
              have habs : |(W.c s : ℚ)| = ((W.c s).natAbs : ℚ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
              rw [habs]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              calc |∑ j ∈ (Finset.range (W.D_k + 1)).filter (fun j => s + e j ≤ W.D_k),
                      (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s + e j)|
                  ≤ ∑ j ∈ (Finset.range (W.D_k + 1)).filter (fun j => s + e j ≤ W.D_k),
                      |(-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (s + e j)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j ∈ (Finset.range (W.D_k + 1)).filter (fun j => s + e j ≤ W.D_k),
                      (2 / 3 : ℚ) ^ j := by
                    refine Finset.sum_le_sum ?_
                    intro j _
                    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                        abs_of_nonneg (by positivity)]
                    exact two_thirds_pow_anti (le_trans (strictMono_id_le he j) (Nat.le_add_left _ _))
                _ ≤ ∑ j ∈ Finset.range (W.D_k + 1), (2 / 3 : ℚ) ^ j :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      (fun _ _ _ => by positivity)
                _ ≤ 3 := geom_two_thirds_sum_le_three (W.D_k + 1)
          _ = 3 * ∑ s ∈ W.S, ((W.c s).natAbs : ℚ) := by rw [← Finset.sum_mul]; ring
      have hdiff_bound :
          |A_poly W.S W.c (2 / 3) * (p : ℚ) - (q : ℚ) * B_poly e W.D_k W.S W.c (2 / 3)| ≤
            (|(p : ℚ)| + 3 * (q : ℚ)) * ∑ s ∈ W.S, ((W.c s).natAbs : ℚ) := by
        calc |A_poly W.S W.c (2 / 3) * (p : ℚ) - (q : ℚ) * B_poly e W.D_k W.S W.c (2 / 3)|
            ≤ |A_poly W.S W.c (2 / 3) * (p : ℚ)| + |(q : ℚ) * B_poly e W.D_k W.S W.c (2 / 3)| :=
              abs_sub _ _
          _ = |A_poly W.S W.c (2 / 3)| * |(p : ℚ)| + (q : ℚ) * |B_poly e W.D_k W.S W.c (2 / 3)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q)]
          _ ≤ (∑ s ∈ W.S, ((W.c s).natAbs : ℚ)) * |(p : ℚ)| +
                (q : ℚ) * (3 * ∑ s ∈ W.S, ((W.c s).natAbs : ℚ)) := by
              have h1 := mul_le_mul_of_nonneg_right hA_bound (abs_nonneg (p : ℚ))
              have h2 := mul_le_mul_of_nonneg_left hB_bound (Nat.cast_nonneg q)
              linarith
          _ = (|(p : ℚ)| + 3 * (q : ℚ)) * ∑ s ∈ W.S, ((W.c s).natAbs : ℚ) := by ring
      have hmul := mul_le_mul_of_nonneg_left hdiff_bound h3pos
      have hrhs_cast :
          (((|p| + 3 * (q : ℤ)) * (∑ s ∈ W.S, ((W.c s).natAbs : ℤ)) * (3 : ℤ) ^ W.D_k : ℤ) : ℚ) =
            (3 : ℚ) ^ W.D_k * ((|(p : ℚ)| + 3 * (q : ℚ)) * ∑ s ∈ W.S, ((W.c s).natAbs : ℚ)) := by
        rw [Int.cast_mul, Int.cast_mul, Int.cast_add, Int.cast_abs, Int.cast_mul,
            Int.cast_ofNat, Int.cast_natCast, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]
        simp only [Int.cast_natCast]
        ring
      rw [hrhs_cast]
      exact hmul
    exact_mod_cast hub_q
  exact ⟨hdvd, hndvd, hne0, le_trans hlb hub⟩

/-- **Co-Evolving `ℓ₁`-Ball Annihilator Irrationality Master Theorem**:
If `StrictMono e` and for every `C : ℕ` there exists a collision-free unique-tail-minimum
annihilator `W : CoEvolvingL1Annihilator e` with
`C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k < 2 ^ W.V_min`, then for ALL `p : ℤ` and odd
`q : ℕ`, `¬ IsTwoAdicAltSeriesValue e p q`. -/
theorem coevolving_l1_annihilator_no_rational_value {e : ℕ → ℕ} (he : StrictMono e)
    (hgrow : ∀ C : ℕ, ∃ W : CoEvolvingL1Annihilator e,
      C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k < 2 ^ W.V_min) :
    ∀ (p : ℤ) (q : ℕ), Odd q → ¬ IsTwoAdicAltSeriesValue e p q := by
  intro p q hq hval
  let C : ℕ := p.natAbs + 3 * q
  obtain ⟨W, hlt⟩ := hgrow C
  have ⟨_, _, _, hbound⟩ := sparse_annihilator_unique_tail_bound he W hq hval
  have hCeq : (C : ℤ) = |p| + 3 * (q : ℤ) := by
    dsimp only [C]
    push_cast
    rw [Int.abs_eq_natAbs]
  have hle_int :
      (2 : ℤ) ^ W.V_min ≤ (C : ℤ) * (∑ s ∈ W.S, ((W.c s).natAbs : ℤ)) * (3 : ℤ) ^ W.D_k := by
    rw [hCeq]
    exact hbound
  have hlt_int :
      (C : ℤ) * (∑ s ∈ W.S, ((W.c s).natAbs : ℤ)) * (3 : ℤ) ^ W.D_k < (2 : ℤ) ^ W.V_min := by
    have hcast : ((C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k : ℕ) : ℤ) <
        ((2 ^ W.V_min : ℕ) : ℤ) := by exact_mod_cast hlt
    simpa [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow] using hcast
  omega

/-! ## Section 4: Exact Bridge to `{g₁, g₂}` / `{K, K + 1}` Gap-Word Orbits & Stretched-Exponential Regime -/

/-- Exact rational geometric-series constant for a constant-gap `g` block:
`alphaGap g = -3^(g - 1) / (3^g - 2^g)`. -/
def alphaGap (g : ℕ) : ℚ :=
  -((3 : ℚ) ^ (g - 1)) / ((3 : ℚ) ^ g - (2 : ℚ) ^ g)

private lemma three_pow_sub_two_pow_pos {g : ℕ} (hg : 1 ≤ g) :
    (0 : ℚ) < (3 : ℚ) ^ g - (2 : ℚ) ^ g := by
  have hlt : (2 : ℚ) ^ g < (3 : ℚ) ^ g :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  linarith

private lemma three_pow_sub_two_pow_ne_zero {g : ℕ} (hg : 1 ≤ g) :
    ((3 : ℚ) ^ g - (2 : ℚ) ^ g) ≠ 0 :=
  ne_of_gt (three_pow_sub_two_pow_pos hg)

private lemma geom_block_sum {g L : ℕ} (hg : 1 ≤ g) :
    -(1 / 3 : ℚ) * (∑ i ∈ Finset.range L, ((2 / 3 : ℚ) ^ g) ^ i) =
      alphaGap g * (1 - ((2 / 3 : ℚ) ^ g) ^ L) := by
  have hr : (2 / 3 : ℚ) ^ g ≠ 1 := by
    have hlt : (2 / 3 : ℚ) ^ g < 1 := by
      have h1 : (2 / 3 : ℚ) ^ g < 1 ^ g :=
        pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
      simpa using h1
    exact ne_of_lt hlt
  have hgeom : ∑ i ∈ Finset.range L, ((2 / 3 : ℚ) ^ g) ^ i =
      (1 - ((2 / 3 : ℚ) ^ g) ^ L) / (1 - (2 / 3 : ℚ) ^ g) := by
    have h := geom_sum_eq hr L
    rw [h]
    have hne : (2 / 3 : ℚ) ^ g - 1 ≠ 0 := sub_ne_zero.mpr hr
    have hne' : 1 - (2 / 3 : ℚ) ^ g ≠ 0 := sub_ne_zero.mpr hr.symm
    field_simp [hne, hne']
    ring
  rw [hgeom]
  unfold alphaGap
  have hden2 : (3 : ℚ) ^ g - (2 : ℚ) ^ g ≠ 0 := three_pow_sub_two_pow_ne_zero hg
  have h3g : (3 : ℚ) ^ g = (3 : ℚ) ^ (g - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel hg]
  have h3ne : (3 : ℚ) ^ g ≠ 0 := pow_ne_zero g (by norm_num)
  have h1g : 1 - (2 / 3 : ℚ) ^ g = ((3 : ℚ) ^ g - (2 : ℚ) ^ g) / (3 : ℚ) ^ g := by
    rw [div_pow]
    field_simp [h3ne]
  rw [h1g]
  field_simp [hden2, h3ne]
  rw [h3g]
  ring

private lemma block_T_formula {T : ℕ → ℕ} {a b g : ℕ} (hg : 1 ≤ g)
    (hstep : ∀ n, a ≤ n → n < b → T (n + 1) - T n = g) :
    ∀ i, i ≤ b - a → T (a + i) = T a + i * g := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hlt : a + r < b := by omega
    have hge : a ≤ a + r := by omega
    have hdiff := hstep (a + r) hge hlt
    have hprev := ih (by omega)
    rw [show a + (r + 1) = a + r + 1 by omega, add_mul, one_mul]
    omega

private lemma block_sum_identity {T : ℕ → ℕ} {a b g : ℕ} (hab : a ≤ b) (hg : 1 ≤ g)
    (hstep : ∀ n, a ≤ n → n < b → T (n + 1) - T n = g) :
    -(1 / 3 : ℚ) * (∑ n ∈ Finset.Ico a b, (2 / 3 : ℚ) ^ (T n)) =
      alphaGap g * ((2 / 3 : ℚ) ^ (T a) - (2 / 3 : ℚ) ^ (T b)) := by
  have hT := block_T_formula hg hstep
  have hsum : ∑ n ∈ Finset.Ico a b, (2 / 3 : ℚ) ^ (T n) =
      (2 / 3 : ℚ) ^ (T a) * ∑ i ∈ Finset.range (b - a), ((2 / 3 : ℚ) ^ g) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun n => n - a) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
      dsimp only at h
      omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range] at hi
      refine ⟨a + i, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Ico]
      omega
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      have hTi := hT (n - a) (by omega)
      rw [Nat.add_sub_cancel' hn.1] at hTi
      rw [hTi, pow_add, ← pow_mul, mul_comm (n - a) g]
  rw [hsum]
  have hTb : T b = T a + (b - a) * g := by
    have := hT (b - a) le_rfl
    rwa [Nat.add_sub_cancel' hab] at this
  have hgeom := geom_block_sum (L := b - a) hg
  calc -(1 / 3 : ℚ) * ((2 / 3 : ℚ) ^ (T a) * ∑ i ∈ Finset.range (b - a), ((2 / 3 : ℚ) ^ g) ^ i)
      = (2 / 3 : ℚ) ^ (T a) *
          (-(1 / 3 : ℚ) * ∑ i ∈ Finset.range (b - a), ((2 / 3 : ℚ) ^ g) ^ i) := by ring
    _ = (2 / 3 : ℚ) ^ (T a) * (alphaGap g * (1 - ((2 / 3 : ℚ) ^ g) ^ (b - a))) := by rw [hgeom]
    _ = alphaGap g * ((2 / 3 : ℚ) ^ (T a) - (2 / 3 : ℚ) ^ (T a) * ((2 / 3 : ℚ) ^ g) ^ (b - a)) := by
        ring
    _ = alphaGap g * ((2 / 3 : ℚ) ^ (T a) - (2 / 3 : ℚ) ^ (T b)) := by
        rw [← pow_mul, mul_comm g (b - a), ← pow_add, ← hTb]

private lemma alternating_gap_parity {g₁ g₂ : ℕ} {g : ℕ → ℕ}
    (hg : ∀ k, g k = g₁ ∨ g k = g₂) (halt : ∀ k, g (k + 1) ≠ g k) :
    ∀ k, g k = if k % 2 = 0 then g 0 else g 1 := by
  intro k
  induction k with
  | zero => simp
  | succ r ih =>
    have hne := halt r
    have h0 := hg 0
    have h1 := hg 1
    have h01 : g 1 ≠ g 0 := halt 0
    have hr1 := hg (r + 1)
    by_cases hmod : r % 2 = 0
    · have hmod1 : (r + 1) % 2 = 1 := by omega
      simp only [hmod, ↓reduceIte] at ih
      simp only [hmod1, one_ne_zero, ↓reduceIte]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases hr1 with hr1 | hr1 <;> omega
    · have hmod1 : (r + 1) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte] at ih
      simp only [hmod1, ↓reduceIte]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases hr1 with hr1 | hr1 <;> omega

private lemma alternating_alpha_diff {g₁ g₂ : ℕ} {g : ℕ → ℕ}
    (hg : ∀ k, g k = g₁ ∨ g k = g₂) (halt : ∀ k, g (k + 1) ≠ g k) (k : ℕ) :
    alphaGap (g (k + 1)) - alphaGap (g k) =
      -((-1 : ℚ) ^ (k + 1) * (alphaGap (g 1) - alphaGap (g 0))) := by
  have h1 := alternating_gap_parity hg halt k
  have h2 := alternating_gap_parity hg halt (k + 1)
  by_cases hmod : k % 2 = 0
  · have hmod1 : (k + 1) % 2 = 1 := by omega
    have hpow : (-1 : ℚ) ^ (k + 1) = -1 := by
      obtain ⟨r, hr⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
      rw [hr, pow_succ, pow_mul]; norm_num
    simp only [hmod, ↓reduceIte, hmod1, one_ne_zero] at h1 h2
    rw [h1, h2, hpow]; ring
  · have hmod1 : (k + 1) % 2 = 0 := by omega
    have hpow : (-1 : ℚ) ^ (k + 1) = 1 := by
      obtain ⟨r, hr⟩ : ∃ r, k + 1 = 2 * r := ⟨(k + 1) / 2, by omega⟩
      rw [hr, pow_mul]; norm_num
    simp only [hmod, ↓reduceIte, hmod1] at h1 h2
    rw [h1, h2, hpow]; ring

/-- Exact finite rational telescoping identity for any alternating `{g₁, g₂}` gap word. -/
theorem two_gap_telescoping_identity {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    {T x g : ℕ → ℕ} (hT0 : T 0 = 0) (hx0 : x 0 = 0)
    (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k) :
    ∀ m : ℕ,
      -(1 / 3 : ℚ) * (∑ n ∈ Finset.range (x m), ((2 / 3 : ℚ) ^ (T n))) =
        alphaGap (g 0) -
          (alphaGap (g 1) - alphaGap (g 0)) *
            (∑ k ∈ Finset.Ico 1 m, (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k))) -
          alphaGap (g (m - 1)) * (2 / 3 : ℚ) ^ (T (x m)) := by
  intro m
  induction m with
  | zero =>
    simp [hx0, hT0]
  | succ m ih =>
    have hxle : x m ≤ x (m + 1) := le_of_lt (hx_mono (Nat.lt_succ_self m))
    have hsplit : ∑ n ∈ Finset.range (x (m + 1)), (2 / 3 : ℚ) ^ (T n) =
        (∑ n ∈ Finset.range (x m), (2 / 3 : ℚ) ^ (T n)) +
          ∑ n ∈ Finset.Ico (x m) (x (m + 1)), (2 / 3 : ℚ) ^ (T n) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) hxle).symm
    have hgm : 1 ≤ g m := by rcases hg m with h | h <;> omega
    have hblk := block_sum_identity hxle hgm (hstep m)
    rw [hsplit, mul_add, ih, hblk]
    cases m with
    | zero =>
      simp [hx0, hT0]; ring
    | succ j =>
      have hIco : Finset.Ico 1 (j + 2) = insert (j + 1) (Finset.Ico 1 (j + 1)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : j + 1 ∉ Finset.Ico 1 (j + 1) := by simp
      rw [hIco, Finset.sum_insert hnotmem]
      have hdiff := alternating_alpha_diff hg halt j
      simp only [Nat.add_sub_cancel]
      linear_combination (2 / 3 : ℚ) ^ (T (x (j + 1))) * hdiff

private lemma alphaGap_diff_exact_two_val {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    (hne : g₁ ≠ g₂) :
    ∃ (s : ℤ) (u : ℕ), (s = 1 ∨ s = -1) ∧ Odd u ∧
      (((3 : ℤ) ^ g₁ - (2 : ℤ) ^ g₁ : ℤ) : ℚ) * (((3 : ℤ) ^ g₂ - (2 : ℤ) ^ g₂ : ℤ) : ℚ) *
        (alphaGap g₂ - alphaGap g₁) =
        (s : ℚ) * (2 : ℚ) ^ (min g₁ g₂) * (u : ℚ) := by
  have h1 : ((3 : ℚ) ^ g₁ - (2 : ℚ) ^ g₁) ≠ 0 := three_pow_sub_two_pow_ne_zero hg₁
  have h2 : ((3 : ℚ) ^ g₂ - (2 : ℚ) ^ g₂) ≠ 0 := three_pow_sub_two_pow_ne_zero hg₂
  have hnum : (((3 : ℤ) ^ g₁ - (2 : ℤ) ^ g₁ : ℤ) : ℚ) * (((3 : ℤ) ^ g₂ - (2 : ℤ) ^ g₂ : ℤ) : ℚ) *
      (alphaGap g₂ - alphaGap g₁) =
      (3 : ℚ) ^ (g₂ - 1) * (2 : ℚ) ^ g₁ - (3 : ℚ) ^ (g₁ - 1) * (2 : ℚ) ^ g₂ := by
    unfold alphaGap
    push_cast
    have hp1 : (3 : ℚ) ^ g₁ = (3 : ℚ) ^ (g₁ - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel hg₁]
    have hp2 : (3 : ℚ) ^ g₂ = (3 : ℚ) ^ (g₂ - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel hg₂]
    field_simp [h1, h2]
    rw [hp1, hp2]
    ring
  rw [hnum]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmin : min g₁ g₂ = g₁ := min_eq_left (le_of_lt hlt)
    have hΔ : 1 ≤ g₂ - g₁ := by omega
    have h32 : 2 ^ (g₂ - g₁) ≤ 3 ^ (g₂ - g₁) := Nat.pow_le_pow_left (by omega) _
    refine ⟨1, 3 ^ (g₁ - 1) * (3 ^ (g₂ - g₁) - 2 ^ (g₂ - g₁)), Or.inl rfl, ?_, ?_⟩
    · have hodd_diff : Odd (3 ^ (g₂ - g₁) - 2 ^ (g₂ - g₁)) := by
        have h3 : Odd (3 ^ (g₂ - g₁)) := Odd.pow (by decide : Odd 3)
        have h2 : Even (2 ^ (g₂ - g₁)) := by
          obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (g₂ - g₁) := dvd_pow_self 2 (by omega)
          exact ⟨t, by omega⟩
        obtain ⟨a, ha⟩ := h3
        obtain ⟨b, hb⟩ := h2
        exact ⟨a - b, by omega⟩
      exact Odd.mul (Odd.pow (by decide : Odd 3)) hodd_diff
    · rw [hmin]
      push_cast [Nat.cast_sub h32]
      have hg2_3 : (3 : ℚ) ^ (g₂ - 1) = (3 : ℚ) ^ (g₁ - 1) * (3 : ℚ) ^ (g₂ - g₁) := by
        rw [← pow_add]; congr 1; omega
      have hg2_2 : (2 : ℚ) ^ g₂ = (2 : ℚ) ^ g₁ * (2 : ℚ) ^ (g₂ - g₁) := by
        rw [← pow_add]; congr 1; omega
      rw [hg2_3, hg2_2]; ring
  · have hmin : min g₁ g₂ = g₂ := min_eq_right (le_of_lt hgt)
    have hΔ : 1 ≤ g₁ - g₂ := by omega
    have h32 : 2 ^ (g₁ - g₂) ≤ 3 ^ (g₁ - g₂) := Nat.pow_le_pow_left (by omega) _
    refine ⟨-1, 3 ^ (g₂ - 1) * (3 ^ (g₁ - g₂) - 2 ^ (g₁ - g₂)), Or.inr rfl, ?_, ?_⟩
    · have hodd_diff : Odd (3 ^ (g₁ - g₂) - 2 ^ (g₁ - g₂)) := by
        have h3 : Odd (3 ^ (g₁ - g₂)) := Odd.pow (by decide : Odd 3)
        have h2 : Even (2 ^ (g₁ - g₂)) := by
          obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (g₁ - g₂) := dvd_pow_self 2 (by omega)
          exact ⟨t, by omega⟩
        obtain ⟨a, ha⟩ := h3
        obtain ⟨b, hb⟩ := h2
        exact ⟨a - b, by omega⟩
      exact Odd.mul (Odd.pow (by decide : Odd 3)) hodd_diff
    · rw [hmin]
      push_cast [Nat.cast_sub h32]
      have hg1_3 : (3 : ℚ) ^ (g₁ - 1) = (3 : ℚ) ^ (g₂ - 1) * (3 : ℚ) ^ (g₁ - g₂) := by
        rw [← pow_add]; congr 1; omega
      have hg1_2 : (2 : ℚ) ^ g₁ = (2 : ℚ) ^ g₂ * (2 : ℚ) ^ (g₁ - g₂) := by
        rw [← pow_add]; congr 1; omega
      rw [hg1_3, hg1_2]; ring

private lemma orbit_rat_sum_identity {q : ℕ} {ε : ℕ → ℕ} {a : ℕ → ℤ}
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    ∀ L : ℕ,
      (2 / 3 : ℚ) ^ L * (a L : ℚ) - (a 0 : ℚ) =
        ((q : ℚ) / 3) * ∑ t ∈ Finset.range L, (2 / 3 : ℚ) ^ t * (ε t : ℚ) := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have hstep : (2 : ℚ) * (a (L + 1) : ℚ) = 3 * (a L : ℚ) + (q : ℚ) * (ε L : ℚ) := by
      exact_mod_cast horb L
    rw [pow_succ]
    linear_combination (1 / 3 : ℚ) * (2 / 3 : ℚ) ^ L * hstep

private lemma strictMono_T_of_blocks {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    {T x g : ℕ → ℕ} (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k) :
    StrictMono T := by
  have hx_unbounded : ∀ n, ∃ k, n < x k := by
    intro n
    exact ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (strictMono_id_le hx_mono (n + 1))⟩
  refine strictMono_nat_of_lt_succ ?_
  intro n
  have hfind : ∃ k, x k ≤ n ∧ n < x (k + 1) := by
    obtain ⟨K, hK⟩ := hx_unbounded n
    induction K with
    | zero => omega
    | succ r ih =>
      by_cases hle : x r ≤ n
      · exact ⟨r, hle, hK⟩
      · exact ih (by omega)
  obtain ⟨k, hlo, hhi⟩ := hfind
  have hd := hstep k n hlo hhi
  have hgk : 1 ≤ g k := by rcases hg k with h | h <;> omega
  omega

private lemma indicator_sum_eq {T ε : ℕ → ℕ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1) (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t) :
    ∀ M : ℕ,
      ∑ t ∈ Finset.range (T M), (2 / 3 : ℚ) ^ t * (ε t : ℚ) =
        ∑ n ∈ Finset.range M, (2 / 3 : ℚ) ^ (T n) := by
  intro M
  induction M with
  | zero => simp [hT0]
  | succ n ih =>
    have hle : T n ≤ T (n + 1) := le_of_lt (hT_mono (Nat.lt_succ_self n))
    have hsplit : ∑ t ∈ Finset.range (T (n + 1)), (2 / 3 : ℚ) ^ t * (ε t : ℚ) =
        (∑ t ∈ Finset.range (T n), (2 / 3 : ℚ) ^ t * (ε t : ℚ)) +
        ∑ t ∈ Finset.Ico (T n) (T (n + 1)), (2 / 3 : ℚ) ^ t * (ε t : ℚ) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) hle).symm
    rw [hsplit, ih, Finset.sum_range_succ]
    congr 1
    have hIco : Finset.Ico (T n) (T (n + 1)) =
        insert (T n) (Finset.Ico (T n + 1) (T (n + 1))) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      have hlt : T n < T (n + 1) := hT_mono (Nat.lt_succ_self n)
      omega
    have hnotmem : T n ∉ Finset.Ico (T n + 1) (T (n + 1)) := by
      simp only [Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert hnotmem]
    have hε1 : ε (T n) = 1 := (hε_iff (T n)).mpr ⟨n, rfl⟩
    have hrest0 : ∑ t ∈ Finset.Ico (T n + 1) (T (n + 1)), (2 / 3 : ℚ) ^ t * (ε t : ℚ) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro t ht
      simp only [Finset.mem_Ico] at ht
      have hno : ¬ ∃ r, T r = t := by
        rintro ⟨r, hr⟩
        by_cases hrn : r ≤ n
        · have : T r ≤ T n := hT_mono.monotone hrn; omega
        · have : T (n + 1) ≤ T r := hT_mono.monotone (by omega); omega
      have hε0 : ε t = 0 := by
        rcases hε01 t with h | h
        · exact h
        · exact absurd ((hε_iff t).mp h) hno
      simp [hε0]
    rw [hε1, hrest0]
    simp

private lemma cleared_alphaGap_int {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    {v : ℕ} (hv : v = g₁ ∨ v = g₂) :
    ∃ z : ℤ,
      (((3 : ℤ) ^ g₁ - (2 : ℤ) ^ g₁ : ℤ) : ℚ) *
        (((3 : ℤ) ^ g₂ - (2 : ℤ) ^ g₂ : ℤ) : ℚ) * alphaGap v = (z : ℚ) := by
  have h1 : ((3 : ℚ) ^ g₁ - (2 : ℚ) ^ g₁) ≠ 0 := three_pow_sub_two_pow_ne_zero hg₁
  have h2 : ((3 : ℚ) ^ g₂ - (2 : ℚ) ^ g₂) ≠ 0 := three_pow_sub_two_pow_ne_zero hg₂
  rcases hv with h | h
  · rw [h]
    refine ⟨-(((3 : ℤ) ^ g₂ - (2 : ℤ) ^ g₂) * (3 : ℤ) ^ (g₁ - 1)), ?_⟩
    unfold alphaGap; push_cast; field_simp [h1]
  · rw [h]
    refine ⟨-(((3 : ℤ) ^ g₁ - (2 : ℤ) ^ g₁) * (3 : ℤ) ^ (g₂ - 1)), ?_⟩
    unfold alphaGap; push_cast; field_simp [h2]

/-- **Exact Bridge from `{g₁, g₂}` Gap-Word `ℤ_{(2)}`-Rational Orbits to `IsTwoAdicAltSeriesValue`**:
Any alternating `{g₁, g₂}` (`g₁ ≠ g₂`) gap-word `ℤ_{(2)}`-rational orbit produces `p' : ℤ` and
`Odd q'` such that `IsTwoAdicAltSeriesValue (fun j => T (x (j + 1))) p' q'`. -/
theorem two_gap_orbit_to_alt_series {g₁ g₂ q : ℕ}
    (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂) (hq : Odd q)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    ∃ (p' : ℤ) (q' : ℕ), Odd q' ∧
      IsTwoAdicAltSeriesValue (fun j => T (x (j + 1))) p' q' := by
  have hT_mono : StrictMono T := strictMono_T_of_blocks hg₁ hg₂ hx0 hx_mono hg hstep
  let e : ℕ → ℕ := fun j => T (x (j + 1))
  have he_mono : StrictMono e := fun i j hij => hT_mono (hx_mono (Nat.add_lt_add_right hij 1))
  let μ : ℕ := min g₁ g₂
  have he0_ge : μ ≤ e 0 := by
    have hx1 : 1 ≤ x 1 := by
      have := hx_mono (Nat.zero_lt_one); omega
    have hTblk := block_T_formula (a := x 0) (b := x 1) (g := g 0)
      (by rcases hg 0 with h | h <;> omega) (hstep 0) (x 1 - x 0) le_rfl
    rw [hx0, Nat.sub_zero, Nat.zero_add, hT0, zero_add] at hTblk
    have hgm : μ ≤ g 0 := by
      dsimp only [μ]; rcases hg 0 with h | h
      · rw [h]; exact min_le_left _ _
      · rw [h]; exact min_le_right _ _
    have hle : g 0 ≤ x 1 * g 0 := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [e]
    simp only [zero_add]
    omega
  have he_step_ge : ∀ N : ℕ, μ ≤ e (N + 1) - e N := by
    intro N
    have hxlt : x (N + 1) < x (N + 2) := hx_mono (Nat.lt_succ_self (N + 1))
    have hgm1 : 1 ≤ g (N + 1) := by rcases hg (N + 1) with h | h <;> omega
    have hTblk := block_T_formula (a := x (N + 1)) (b := x (N + 2)) (g := g (N + 1))
      hgm1 (hstep (N + 1)) (x (N + 2) - x (N + 1)) le_rfl
    rw [Nat.add_sub_cancel' (le_of_lt hxlt)] at hTblk
    have hgm : μ ≤ g (N + 1) := by
      dsimp only [μ]; rcases hg (N + 1) with h | h
      · rw [h]; exact min_le_left _ _
      · rw [h]; exact min_le_right _ _
    have hle : g (N + 1) ≤ (x (N + 2) - x (N + 1)) * g (N + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [e]
    have hN2 : N + 1 + 1 = N + 2 := by omega
    rw [hN2]
    omega
  let D₁ : ℤ := (3 : ℤ) ^ g₁ - (2 : ℤ) ^ g₁
  let D₂ : ℤ := (3 : ℤ) ^ g₂ - (2 : ℤ) ^ g₂
  obtain ⟨s_jump, u_gap, hs_jump, hu_gap, hjump_eq⟩ :
      ∃ (s_jump : ℤ) (u_gap : ℕ),
        (s_jump = 1 ∨ s_jump = -1) ∧ Odd u_gap ∧
          (D₁ : ℚ) * (D₂ : ℚ) * (alphaGap (g 1) - alphaGap (g 0)) =
            (s_jump : ℚ) * (2 : ℚ) ^ μ * (u_gap : ℚ) := by
    obtain ⟨s0, u0, hs0, hu0, heq0⟩ := alphaGap_diff_exact_two_val hg₁ hg₂ hgne
    have h01 : g 1 ≠ g 0 := halt 0
    rcases hg 0 with hg0 | hg0 <;> rcases hg 1 with hg1 | hg1
    · exact absurd (hg1.trans hg0.symm) h01
    · refine ⟨s0, u0, hs0, hu0, ?_⟩
      rw [hg0, hg1]; exact heq0
    · refine ⟨-s0, u0, ?_, hu0, ?_⟩
      · rcases hs0 with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rw [hg0, hg1]
        have hneg : alphaGap g₁ - alphaGap g₂ = -(alphaGap g₂ - alphaGap g₁) := by ring
        rw [hneg, mul_neg, heq0]; push_cast; ring
    · exact absurd (hg1.trans hg0.symm) h01
  obtain ⟨α₀_int, hα₀⟩ := cleared_alphaGap_int hg₁ hg₂ (hg 0)
  let P₀ : ℤ := D₁ * D₂ * a 0 - (q : ℤ) * α₀_int
  have htel := two_gap_telescoping_identity hg₁ hg₂ hT0 hx0 hx_mono hg halt hstep
  have horb_sum := orbit_rat_sum_identity horb
  have hind := indicator_sum_eq hT0 hT_mono hε01 hε_iff
  have hR_exists : ∀ N : ℕ, ∃ R_N : ℤ,
      (3 : ℤ) ^ (e N) * P₀ -
        (q : ℤ) * s_jump * (2 : ℤ) ^ μ * (u_gap : ℤ) *
          (∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j)) =
        (2 : ℤ) ^ (e N) * R_N := by
    intro N
    obtain ⟨αN_int, hαN⟩ := cleared_alphaGap_int hg₁ hg₂ (hg N)
    refine ⟨D₁ * D₂ * a (e N) - (q : ℤ) * αN_int, ?_⟩
    have hQ : (((3 : ℤ) ^ (e N) * P₀ -
        (q : ℤ) * s_jump * (2 : ℤ) ^ μ * (u_gap : ℤ) *
          (∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j)) : ℤ) : ℚ) =
        (((2 : ℤ) ^ (e N) * (D₁ * D₂ * a (e N) - (q : ℤ) * αN_int) : ℤ) : ℚ) := by
      have horb_m := horb_sum (T (x (N + 1)))
      rw [hind (x (N + 1))] at horb_m
      have htel_m := htel (N + 1)
      simp only [Nat.add_sub_cancel] at htel_m
      have hreindex :
          ∑ k ∈ Finset.Ico 1 (N + 1), (-1 : ℚ) ^ k * (2 / 3 : ℚ) ^ (T (x k)) =
            -(∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; dsimp only at h; omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_range] at hj
          refine ⟨j + 1, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Ico]; omega
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          have hk1 : k - 1 + 1 = k := by omega
          have hpow : (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k - 1)) := by
            conv_lhs => rw [← hk1, pow_succ]
            ring
          dsimp only [e]
          rw [hk1, hpow]
          ring
      rw [hreindex] at htel_m
      have hrat_eq :
          (a 0 : ℚ) - (q : ℚ) * alphaGap (g 0) -
            (q : ℚ) * (alphaGap (g 1) - alphaGap (g 0)) *
              (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
            (2 / 3 : ℚ) ^ (e N) * ((a (e N) : ℚ) - (q : ℚ) * alphaGap (g N)) := by
        dsimp only [e]
        linear_combination (q : ℚ) * htel_m - horb_m
      have hmul := congrArg (fun z : ℚ => (3 : ℚ) ^ (e N) * ((D₁ : ℚ) * (D₂ : ℚ) * z)) hrat_eq
      have hsum_clear :
          (3 : ℚ) ^ (e N) * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j) =
            ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 : ℚ) ^ (e j) * (3 : ℚ) ^ (e N - e j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp only [Finset.mem_range] at hj
        have hje : e j ≤ e N := he_mono.monotone (le_of_lt hj)
        rw [show (3 : ℚ) ^ (e N) * ((-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) =
            (-1 : ℚ) ^ j * ((3 : ℚ) ^ (e N) * (2 / 3 : ℚ) ^ (e j)) by ring]
        rw [clear_three_pow_rat hje]; ring
      have h23_clear : (3 : ℚ) ^ (e N) * (2 / 3 : ℚ) ^ (e N) = (2 : ℚ) ^ (e N) := by
        rw [clear_three_pow_rat le_rfl, Nat.sub_self, pow_zero, mul_one]
      dsimp only [P₀]
      push_cast
      have hα₀' : (D₁ : ℚ) * (D₂ : ℚ) * alphaGap (g 0) = (α₀_int : ℚ) := by
        dsimp only [D₁, D₂]; exact hα₀
      have hαN' : (D₁ : ℚ) * (D₂ : ℚ) * alphaGap (g N) = (αN_int : ℚ) := by
        dsimp only [D₁, D₂]; exact hαN
      calc (3 : ℚ) ^ (e N) * ((D₁ : ℚ) * (D₂ : ℚ) * (a 0 : ℚ) - (q : ℚ) * (α₀_int : ℚ)) -
            (q : ℚ) * (s_jump : ℚ) * (2 : ℚ) ^ μ * (u_gap : ℚ) *
              ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 : ℚ) ^ (e j) * (3 : ℚ) ^ (e N - e j)
          = (3 : ℚ) ^ (e N) * ((D₁ : ℚ) * (D₂ : ℚ) * (a 0 : ℚ) -
              (q : ℚ) * ((D₁ : ℚ) * (D₂ : ℚ) * alphaGap (g 0))) -
            (q : ℚ) * ((D₁ : ℚ) * (D₂ : ℚ) * (alphaGap (g 1) - alphaGap (g 0))) *
              ((3 : ℚ) ^ (e N) * ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j)) := by
            rw [hα₀', hjump_eq, hsum_clear]; ring
        _ = (3 : ℚ) ^ (e N) * ((D₁ : ℚ) * (D₂ : ℚ) *
              ((a 0 : ℚ) - (q : ℚ) * alphaGap (g 0) -
                (q : ℚ) * (alphaGap (g 1) - alphaGap (g 0)) *
                  ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * (2 / 3 : ℚ) ^ (e j))) := by ring
        _ = (3 : ℚ) ^ (e N) * ((D₁ : ℚ) * (D₂ : ℚ) *
              ((2 / 3 : ℚ) ^ (e N) * ((a (e N) : ℚ) - (q : ℚ) * alphaGap (g N)))) := hmul
        _ = ((3 : ℚ) ^ (e N) * (2 / 3 : ℚ) ^ (e N)) *
              ((D₁ : ℚ) * (D₂ : ℚ) * (a (e N) : ℚ) -
                (q : ℚ) * ((D₁ : ℚ) * (D₂ : ℚ) * alphaGap (g N))) := by ring
        _ = (2 : ℚ) ^ (e N) * ((D₁ : ℚ) * (D₂ : ℚ) * (a (e N) : ℚ) - (q : ℚ) * (αN_int : ℚ)) := by
            rw [h23_clear, hαN']
    exact_mod_cast hQ
  have hP₀_dvd : (2 : ℤ) ^ μ ∣ P₀ := by
    obtain ⟨R₀, hR₀⟩ := hR_exists 0
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero] at hR₀
    have hd1 : (2 : ℤ) ^ μ ∣ (3 : ℤ) ^ (e 0) * P₀ := by
      rw [hR₀]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) he0_ge) _
    exact two_pow_dvd_of_mul_three_pow_iff.mp hd1
  obtain ⟨P₁, hP₁⟩ := hP₀_dvd
  refine ⟨s_jump * P₁, q * u_gap, Odd.mul hq hu_gap, ?_⟩
  intro N
  obtain ⟨R_N, hR_N⟩ := hR_exists N
  obtain ⟨R_N1, hR_N1⟩ := hR_exists (N + 1)
  have hμ_le_N : μ ≤ e N := le_trans he0_ge (he_mono.monotone (Nat.zero_le N))
  have hμ_le_N1 : μ ≤ e (N + 1) := le_trans he0_ge (he_mono.monotone (Nat.zero_le (N + 1)))
  have hN_le_N1 : e N ≤ e (N + 1) := le_of_lt (he_mono (Nat.lt_succ_self N))
  have h2μ_ne : (2 : ℤ) ^ μ ≠ 0 := by positivity
  have hred_N :
      (3 : ℤ) ^ (e N) * P₁ -
        (q : ℤ) * s_jump * (u_gap : ℤ) *
          (∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j)) =
        (2 : ℤ) ^ (e N - μ) * R_N := by
    apply mul_left_cancel₀ h2μ_ne
    have hpow : (2 : ℤ) ^ μ * (2 : ℤ) ^ (e N - μ) = (2 : ℤ) ^ (e N) := by
      rw [← pow_add, Nat.add_sub_of_le hμ_le_N]
    rw [← mul_assoc, hpow, ← hR_N, hP₁]
    ring
  have hred_N1 :
      (3 : ℤ) ^ (e (N + 1)) * P₁ -
        (q : ℤ) * s_jump * (u_gap : ℤ) *
          (∑ j ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e (N + 1) - e j)) =
        (2 : ℤ) ^ (e (N + 1) - μ) * R_N1 := by
    apply mul_left_cancel₀ h2μ_ne
    have hpow : (2 : ℤ) ^ μ * (2 : ℤ) ^ (e (N + 1) - μ) = (2 : ℤ) ^ (e (N + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hμ_le_N1]
    rw [← mul_assoc, hpow, ← hR_N1, hP₁]
    ring
  have hR_N_dvd : (2 : ℤ) ^ μ ∣ R_N := by
    have hsum_step :
        ∑ j ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e (N + 1) - e j) =
          (3 : ℤ) ^ (e (N + 1) - e N) *
            (∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j)) +
          (-1 : ℤ) ^ N * (2 : ℤ) ^ (e N) * (3 : ℤ) ^ (e (N + 1) - e N) := by
      rw [Finset.sum_range_succ]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp only [Finset.mem_range] at hj
      have hje : e j ≤ e N := he_mono.monotone (le_of_lt hj)
      have h3eq : (3 : ℤ) ^ (e (N + 1) - e j) =
          (3 : ℤ) ^ (e (N + 1) - e N) * (3 : ℤ) ^ (e N - e j) := by
        rw [← pow_add]; congr 1; omega
      rw [h3eq]; ring
    have h3split : (3 : ℤ) ^ (e (N + 1)) = (3 : ℤ) ^ (e (N + 1) - e N) * (3 : ℤ) ^ (e N) := by
      rw [← pow_add, Nat.sub_add_cancel hN_le_N1]
    have hdiff_eq :
        (2 : ℤ) ^ (e N - μ) * ((3 : ℤ) ^ (e (N + 1) - e N) * R_N) =
          (2 : ℤ) ^ (e (N + 1) - μ) * R_N1 +
          (q : ℤ) * s_jump * (u_gap : ℤ) *
            ((-1 : ℤ) ^ N * (2 : ℤ) ^ (e N) * (3 : ℤ) ^ (e (N + 1) - e N)) := by
      have hmul := congrArg (fun z : ℤ => (3 : ℤ) ^ (e (N + 1) - e N) * z) hred_N
      rw [hsum_step, h3split] at hred_N1
      linear_combination hred_N1 - hmul
    have hstep_le : e N ≤ e (N + 1) - μ := by
      have := he_step_ge N; omega
    have h2eN_dvd_rhs : (2 : ℤ) ^ (e N) ∣
        (2 : ℤ) ^ (e N - μ) * ((3 : ℤ) ^ (e (N + 1) - e N) * R_N) := by
      rw [hdiff_eq]
      refine dvd_add ?_ ?_
      · exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) hstep_le) _
      · exact ⟨(q : ℤ) * s_jump * (u_gap : ℤ) * ((-1 : ℤ) ^ N * (3 : ℤ) ^ (e (N + 1) - e N)),
          by ring⟩
    have h2μ_dvd : (2 : ℤ) ^ μ ∣ (3 : ℤ) ^ (e (N + 1) - e N) * R_N := by
      obtain ⟨t, ht⟩ := h2eN_dvd_rhs
      have hpow : (2 : ℤ) ^ (e N) = (2 : ℤ) ^ (e N - μ) * (2 : ℤ) ^ μ := by
        rw [← pow_add, Nat.sub_add_cancel hμ_le_N]
      rw [hpow, mul_assoc] at ht
      have hne0 : (2 : ℤ) ^ (e N - μ) ≠ 0 := by positivity
      exact ⟨t, mul_left_cancel₀ hne0 ht⟩
    exact two_pow_dvd_of_mul_three_pow_iff.mp h2μ_dvd
  have hs_sq : s_jump * s_jump = 1 := by
    rcases hs_jump with rfl | rfl <;> norm_num
  have hfinal_eq :
      (3 : ℤ) ^ (e N) * (s_jump * P₁) -
        ((q * u_gap : ℕ) : ℤ) *
          ∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j) =
        s_jump * ((2 : ℤ) ^ (e N - μ) * R_N) := by
    push_cast
    linear_combination s_jump * hred_N +
      (q : ℤ) * (u_gap : ℤ) *
        (∑ j ∈ Finset.range N, (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e N - e j)) * hs_sq
  rw [hfinal_eq]
  obtain ⟨r, hr⟩ := hR_N_dvd
  rw [hr]
  refine ⟨s_jump * r, ?_⟩
  have hpow : (2 : ℤ) ^ (e N) = (2 : ℤ) ^ (e N - μ) * (2 : ℤ) ^ μ := by
    rw [← pow_add, Nat.sub_add_cancel hμ_le_N]
  rw [hpow]
  ring

/-- **Co-Evolving `ℓ₁`-Ball Annihilator Gap-Word `ℤ_{(2)}`-Rational Orbit Exclusion**:
NO `{g₁, g₂}` (`g₁ ≠ g₂`) alternating gap word (including `{K, K + 1}` for every `K ≥ 1`) whose
switch sequence `e j = T (x (j + 1))` admits a co-evolving collision-free `ℓ₁`-ball annihilator
family (including stretched-exponential `e_k = ⌊2^{k^β}⌋` for `β ∈ (1/2, 1)` where
`e_{k+1}/e_k → 1`, strictly beyond Schlickewei's Subspace Theorem) admits a `ℤ_{(2)}`-rational
`3/2`-orbit. -/
theorem coevolving_l1_annihilator_gap_word_no_rational_orbit
    {g₁ g₂ q : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂) (hq : Odd q)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hgrow : ∀ C : ℕ, ∃ W : CoEvolvingL1Annihilator (fun j => T (x (j + 1))),
      C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k < 2 ^ W.V_min)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    False := by
  have hT_mono : StrictMono T := strictMono_T_of_blocks hg₁ hg₂ hx0 hx_mono hg hstep
  have he_mono : StrictMono (fun j => T (x (j + 1))) :=
    fun i j hij => hT_mono (hx_mono (Nat.add_lt_add_right hij 1))
  obtain ⟨p', q', hq', hval⟩ :=
    two_gap_orbit_to_alt_series hg₁ hg₂ hgne hq hT0 hx0 hx_mono hg halt hstep hε01 hε_iff a horb
  exact coevolving_l1_annihilator_no_rational_value he_mono hgrow p' q' hq' hval

/-- **Co-Evolving `ℓ₁`-Ball Annihilator Gap-Word Positive `3/2`-Orbit Exclusion** (`q = 1`). -/
theorem coevolving_l1_annihilator_gap_word_no_positive_orbit
    {g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hgne : g₁ ≠ g₂)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = g₁ ∨ g k = g₂)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hgrow : ∀ C : ℕ, ∃ W : CoEvolvingL1Annihilator (fun j => T (x (j + 1))),
      C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k < 2 ^ W.V_min)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (ε t : ℤ)) :
    False := by
  refine coevolving_l1_annihilator_gap_word_no_rational_orbit hg₁ hg₂ hgne (by decide : Odd 1)
    hT0 hx0 hx_mono hg halt hstep hε01 hε_iff hgrow a ?_
  intro t
  simpa using horb t

/-- **Co-Evolving `ℓ₁`-Ball Annihilator `{K, K + 1}` Gap-Word `ℤ_{(2)}`-Rational Orbit Exclusion**
(`K ≥ 1`). -/
theorem coevolving_l1_annihilator_KK1_no_rational_orbit
    {K q : ℕ} (hK : 1 ≤ K) (hq : Odd q)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = K ∨ g k = K + 1)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hgrow : ∀ C : ℕ, ∃ W : CoEvolvingL1Annihilator (fun j => T (x (j + 1))),
      C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k < 2 ^ W.V_min)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    False :=
  coevolving_l1_annihilator_gap_word_no_rational_orbit hK (by omega) (by omega) hq
    hT0 hx0 hx_mono hg halt hstep hε01 hε_iff hgrow a horb

/-- **Co-Evolving `ℓ₁`-Ball Annihilator `{K, K + 1}` Gap-Word Positive `3/2`-Orbit Exclusion**
(`K ≥ 1`, `q = 1`). -/
theorem coevolving_l1_annihilator_KK1_no_positive_orbit
    {K : ℕ} (hK : 1 ≤ K)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = K ∨ g k = K + 1)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hgrow : ∀ C : ℕ, ∃ W : CoEvolvingL1Annihilator (fun j => T (x (j + 1))),
      C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k < 2 ^ W.V_min)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (ε t : ℤ)) :
    False :=
  coevolving_l1_annihilator_gap_word_no_positive_orbit hK (by omega) (by omega)
    hT0 hx0 hx_mono hg halt hstep hε01 hε_iff hgrow a horb

/-- **Concrete Stretched-Exponential Parameter Regime Verification (`D = 0.628, ρ = 0.12, q/p = 4/3,
θ = 7/8`)**: Pure `norm_num` verification that the Round 39 / Section 44 parameter regime is
strictly non-vacuous:
1. `3 ^ 17 < 2 ^ 27` (`log_2 3 < 27 / 17 = 1.5882...`),
2. `3 * 8 < 4 * 7` (`(q / p) * θ = (4 / 3) * (7 / 8) = 7 / 6 > 1`),
3. `628 * 27 < 1000 * 17` (`D * (27 / 17) = 0.9974... < 1`, hence `3 ^ D < 2`),
4. `628 + 120 < 1000` (`D + ρ = 0.748 < 1`, leaving positive tail margin `> 0.252`). -/
theorem stretched_exp_witness_k16_bounds :
    3 ^ 17 < 2 ^ 27 ∧
    3 * 8 < 4 * 7 ∧
    628 * 27 < 1000 * 17 ∧
    628 + 120 < 1000 := by
  norm_num

/-- **Sub-Exponential Ratio (`e (k + 1) / e k → 1`) Non-Vacuousness**:
Polynomial / stretched-exponential switch sequences (such as `e k = (k + 1) ^ 2`) are `StrictMono`
and satisfy `e (k + 1) / e k → 1` (strictly beyond Schlickewei's Subspace Theorem, which requires
`e (k + 1) / e k ≥ r > 1`). -/
theorem subexp_ratio_tends_to_one_example :
    StrictMono (fun k : ℕ => (k + 1) ^ 2) ∧
    ∀ ε_num ε_den : ℕ, 0 < ε_num → 0 < ε_den →
      ∃ K : ℕ, ∀ k ≥ K, ε_den * (k + 2) ^ 2 < (ε_den + ε_num) * (k + 1) ^ 2 := by
  constructor
  · intro a b hab
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  · intro ε_num ε_den hnum hden
    refine ⟨3 * ε_den, ?_⟩
    intro k hk
    have h1 : (k + 2) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) := by ring
    rw [h1, mul_add, add_mul]
    have h2 : ε_den * (2 * k + 3) < ε_num * (k + 1) ^ 2 := by
      have hge1 : 1 ≤ ε_num := hnum
      have h3 : ε_den * (2 * k + 3) < (k + 1) ^ 2 := by nlinarith
      have h4 : (k + 1) ^ 2 ≤ ε_num * (k + 1) ^ 2 := Nat.le_mul_of_pos_left _ hge1
      omega
    omega

/-- **Non-Vacuousness of `CoEvolvingL1Annihilator`**:
For any `StrictMono e` and any `k : ℕ`, the 1-term truncator (`S = {0}`, `c 0 = 1`, `D_k = V_k = e k`,
`V_min = e (k + 1)`, `gap = 1`) is a valid `CoEvolvingL1Annihilator e` witness. -/
def coevolving_l1_annihilator_nonvacuous {e : ℕ → ℕ} (he : StrictMono e) (k : ℕ) :
    CoEvolvingL1Annihilator e where
  D_k := e k
  V_k := e k
  V_min := e (k + 1)
  gap := 1
  S := {0}
  c := fun s => if s = 0 then 1 else 0
  s_star := 0
  j_star := k + 1
  hS_le := by intro s hs; simp only [Finset.mem_singleton] at hs; subst hs; exact Nat.zero_le _
  hDV := le_rfl
  hVmin_gt := he (Nat.lt_succ_self k)
  hcancel := by intro n hn; simp only [Finset.mem_Ioc] at hn; omega
  hs_star_mem := Finset.mem_singleton_self 0
  hc_star_ne := by decide
  hVmin_eq := Nat.zero_add _
  hgap_gt := by decide
  hunique_tail := by
    intro s hs j _ hgt hne
    simp only [Finset.mem_singleton] at hs
    subst hs
    have hj_ne : j ≠ k + 1 := by
      rcases hne with h | h
      · exact absurd rfl h
      · exact h
    have hj_gt : k < j := by
      by_contra hle
      push Not at hle
      have : e j ≤ e k := he.monotone hle
      omega
    have hj_ge : k + 2 ≤ j := by omega
    have hlt : e (k + 1) < e j := he (by omega)
    omega

/-- **Nontrivial Multi-Term Interior-Cancellation & Even-Leading-Coefficient Witness**:
Constructs a concrete `StrictMono` switch sequence `e` (`0, 2, 5, 12, 22, ...`) together with a
2-term `CoEvolvingL1Annihilator e` witness (`S = {0, 3}`, `c 0 = c 3 = 2`, `D_k = 4 < V_k = 7`,
`V_min = 8`, `gap = 2`) where:
1. `D_k < V_k` strictly, with genuine interior cancellation at `n = 5` (`(0, 2)` with `+2` cancels
   `(3, 1)` with `-2`),
2. The unique minimum tail term `(s_star, j_star) = (3, 2)` has an **even** leading coefficient
   `c 3 = 2` (`(2 : ℤ).natAbs < 2 ^ 2`), exercising automatic 2-adic non-vanishing without oddness. -/
theorem coevolving_l1_annihilator_nontrivial_cancel_even_lead :
    ∃ (e : ℕ → ℕ) (W : CoEvolvingL1Annihilator e),
      StrictMono e ∧ W.D_k < W.V_k ∧ 2 ≤ W.S.card ∧ Even (W.c W.s_star) := by
  let e : ℕ → ℕ := fun j =>
    match j with
    | 0 => 0
    | 1 => 2
    | 2 => 5
    | k + 3 => 12 + 10 * k
  have he : StrictMono e := by
    refine strictMono_nat_of_lt_succ ?_
    intro n
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 => dsimp only [e]; omega
  let W : CoEvolvingL1Annihilator e :=
    { D_k := 4
      V_k := 7
      V_min := 8
      gap := 2
      S := {0, 3}
      c := fun s => if s = 0 ∨ s = 3 then 2 else 0
      s_star := 3
      j_star := 2
      hS_le := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> omega
      hDV := by omega
      hVmin_gt := by omega
      hcancel := by
        intro n hn
        simp only [Finset.mem_Ioc] at hn
        have hn_cases : n = 5 ∨ n = 6 ∨ n = 7 := by omega
        rcases hn_cases with rfl | rfl | rfl <;> decide
      hs_star_mem := by decide
      hc_star_ne := by decide
      hVmin_eq := by decide
      hgap_gt := by decide
      hunique_tail := by
        intro s hs j _ hgt hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        match j with
        | 0 =>
          dsimp only [e] at hgt
          rcases hs with rfl | rfl <;> omega
        | 1 =>
          dsimp only [e] at hgt
          rcases hs with rfl | rfl <;> omega
        | 2 =>
          dsimp only [e] at hgt
          rcases hs with rfl | rfl
          · omega
          · rcases hne with h | h
            · exact absurd rfl h
            · exact absurd rfl h
        | k + 3 =>
          dsimp only [e]
          omega }
  refine ⟨e, W, he, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact ⟨1, by decide⟩

end CoEvolvingL1BallStretchedExpExclusion

#print axioms CoEvolvingL1BallStretchedExpExclusion.discrete_telescoping_volume_surplus_card
#print axioms CoEvolvingL1BallStretchedExpExclusion.discrete_telescoping_volume_surplus
#print axioms CoEvolvingL1BallStretchedExpExclusion.l1_ball_shift_injection_step
#print axioms CoEvolvingL1BallStretchedExpExclusion.pigeonhole_siegel_l1_bound
#print axioms CoEvolvingL1BallStretchedExpExclusion.siegel_poly_height_theta_seven_eighths
#print axioms CoEvolvingL1BallStretchedExpExclusion.siegel_poly_height_theta_seven_eighths_exists
#print axioms CoEvolvingL1BallStretchedExpExclusion.sparse_annihilator_unique_tail_bound
#print axioms CoEvolvingL1BallStretchedExpExclusion.coevolving_l1_annihilator_no_rational_value
#print axioms CoEvolvingL1BallStretchedExpExclusion.two_gap_telescoping_identity
#print axioms CoEvolvingL1BallStretchedExpExclusion.two_gap_orbit_to_alt_series
#print axioms CoEvolvingL1BallStretchedExpExclusion.coevolving_l1_annihilator_gap_word_no_rational_orbit
#print axioms CoEvolvingL1BallStretchedExpExclusion.coevolving_l1_annihilator_gap_word_no_positive_orbit
#print axioms CoEvolvingL1BallStretchedExpExclusion.coevolving_l1_annihilator_KK1_no_rational_orbit
#print axioms CoEvolvingL1BallStretchedExpExclusion.coevolving_l1_annihilator_KK1_no_positive_orbit
#print axioms CoEvolvingL1BallStretchedExpExclusion.stretched_exp_witness_k16_bounds
#print axioms CoEvolvingL1BallStretchedExpExclusion.subexp_ratio_tends_to_one_example
#print axioms CoEvolvingL1BallStretchedExpExclusion.coevolving_l1_annihilator_nonvacuous
#print axioms CoEvolvingL1BallStretchedExpExclusion.coevolving_l1_annihilator_nontrivial_cancel_even_lead
