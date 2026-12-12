import Mathlib

/-!
# GA-1 Unconditional (Zero-`hgrow`) End-to-End Stretched-Exponential Exclusion Beyond Schlickewei (1977) (Module #72)

100% elementary, self-contained, zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-logarithm,
zero-`Padic`, **zero-`hgrow`** Lean 4 formalization closing the end-to-end stretched-exponential
exclusion beyond Schlickewei's 1977 `p`-adic Subspace Theorem:

1. **Section 1 — Discrete Telescoping-Pigeonhole Volume Surplus & Pure-`ℕ` Shift-Injection Step:**
   - `discrete_telescoping_volume_surplus_card` & `discrete_telescoping_volume_surplus`
   - `nat_bin_shift_injection_step`: pure-`ℕ` `p`-bin / `q`-shift injection step proving
     `q * P_set.card ≤ p * S_next.card` with bin-dependent shifts `sh : Fin p → Fin q → ℕ`.

2. **Section 2 — Polynomial-Height Siegel's Lemma (`θ = 7/8`, `B = (2 * L + 1) ^ 7`):**
   - `pigeonhole_siegel_l1_bound`, `siegel_poly_height_theta_seven_eighths`,
     `siegel_poly_height_theta_seven_eighths_exists`.

3. **Section 3 — Grouped-Tail Automatic 2-Adic Non-Vanishing, Irrationality Master Theorem & Scaling Lemma:**
   - `IsTwoAdicAltSeriesValue`, `remCoeff`, `GroupedL1Annihilator`
   - `sparse_annihilator_grouped_tail_bound`: proves exact 2-adic divisibility `(2 : ℤ) ^ W.V_min ∣ N_poly`,
     automatic non-vanishing `¬ ((2 : ℤ) ^ (W.V_min + W.gap) ∣ N_poly)`, `N_poly ≠ 0`, and
     `(2 : ℤ) ^ W.V_min ≤ (|p| + 3 * q) * (∑ s ∈ W.S, |W.c s|) * 3 ^ W.D_k`.
   - `grouped_l1_annihilator_no_rational_value` & `grouped_l1_annihilator_scale`: lifts any
     annihilator family for `e` to `fun j => scale * e j` for every `scale ≥ 1`.

4. **Section 4 — Concrete Pure-`ℕ` Strictly Convex Stretched-Exponential Sequence `e_stretched` (`β = 3/4`):**
   - `blockIdx k := Nat.sqrt (Nat.sqrt k)` (blocks `[m^4, (m+1)^4)` of length `≥ 4 m^3`).
   - `e_pair` / `e_stretched : ℕ → ℕ`: multiplicative-plus-dyadic rounding with exact `2^m` divisibility
     on `j ≥ m^4`, global strict convexity, stretched-exponential lower bound `e((m+1)^4) ≥ 2^(m^2) * e(m^4)`,
     exponential upper bound `e(k) ≤ 16 * 3^k`, and `e(k + 1) / e(k) → 1`.
   - Public theorems:
     - `e_stretched_strictMono`
     - `e_stretched_strictConvex` (proving `e_stretched` is genuinely non-arithmetic!)
     - `e_stretched_ratio_tendsto_one` (strictly beyond Schlickewei 1977!)

5. **Section 5 — Complete Internal Discharge of `hgrow` & Unconditional Irrationality Theorem (ZERO `hgrow`!):**
   - Runs Section 1 (3-bin / 4-shift discrete telescoping-pigeonhole volume surplus with `q/p = 4/3`,
     `θ = 7/8`) + Section 2 (Siegel polynomial height `B = (2 * (V_k + 1) + 1)^7`) + Section 3
     (automatic `2^m`-spaced 2-adic tail non-vanishing) completely inside Lean 4.
   - Public theorems:
     - `e_stretched_discharges_annihilator`
     - `e_stretched_unconditional_no_rational_value` (ZERO `hgrow`!)

6. **Section 6 — Standalone `{K, K + 1}` Gap-Word Bridge, Constructive Non-Vacuity Witness & Unconditional Orbit Exclusions (ZERO `hgrow`!):**
   - `two_gap_telescoping_identity`, `two_gap_orbit_to_alt_series`
   - `e_stretched_KK1_witness_exists`: constructively builds an explicit `{K, K + 1}` alternating gap
     word `(T, x, g, ε)` with switch sequence `T (x (j + 1)) = K * (K + 1) * e_stretched j` for every `K ≥ 1`.
   - `e_stretched_KK1_unconditional_no_rational_orbit` (ZERO `hgrow`!)
   - `e_stretched_KK1_unconditional_no_positive_orbit` (ZERO `hgrow`!)
-/

namespace UnconditionalStretchedExpEndToEnd

open scoped BigOperators

/-! ## Section 1: Discrete Telescoping-Pigeonhole Volume Surplus & Pure-`ℕ` Shift-Injection Step -/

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

/-- **Discrete Telescoping-Pigeonhole Volume-Surplus Theorem (Finset Form)**. -/
theorem discrete_telescoping_volume_surplus {α : Type*} {S P : ℕ → Finset α}
    {K_max num den θ_num θ_den : ℕ}
    (hS0 : 1 ≤ (S 0).card)
    (hstep : ∀ K < K_max, num * (P K).card ≤ den * (S (K + 1)).card)
    (htop : (den * θ_den) ^ K_max * (S K_max).card < (num * θ_num) ^ K_max) :
    ∃ K < K_max, θ_den * (P K).card < θ_num * (S K).card :=
  discrete_telescoping_volume_surplus_card (s := fun K => (S K).card) (p := fun K => (P K).card)
    hS0 hstep htop

/-- **Pure-`ℕ` `p`-Bin / `q`-Shift Injection Step (Bin-Dependent Shifts)**:
If `P_set : Finset ℕ` is covered by `p` bins `J : Fin p → Finset ℕ`, and for each bin `i`, `q`
shifts `sh i : Fin q → ℕ` satisfy `sh i r ≤ x` and `x - sh i r ∈ S_next` for all `x ∈ J i` with
pairwise-disjoint shifted images, then `q * P_set.card ≤ p * S_next.card`. -/
theorem nat_bin_shift_injection_step {p q : ℕ} {P_set S_next : Finset ℕ}
    {J : Fin p → Finset ℕ} {sh : Fin p → Fin q → ℕ}
    (hcov : P_set ⊆ Finset.univ.biUnion J)
    (hle : ∀ i : Fin p, ∀ r : Fin q, ∀ x ∈ J i, sh i r ≤ x)
    (hsub : ∀ i : Fin p, ∀ r : Fin q, (J i).image (fun x => x - sh i r) ⊆ S_next)
    (hdisj : ∀ i : Fin p, Pairwise (fun r₁ r₂ : Fin q =>
      Disjoint ((J i).image (fun x => x - sh i r₁)) ((J i).image (fun x => x - sh i r₂)))) :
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
          Finset.univ.biUnion (fun r : Fin q => (J i₀).image (fun x => x - sh i₀ r)) ⊆ S_next := by
        intro y hy
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hy
        obtain ⟨r, hr⟩ := hy
        exact hsub i₀ r hr
      have hdisj_set :
          ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
            (fun r : Fin q => (J i₀).image (fun x => x - sh i₀ r)) := by
        intro r₁ _ r₂ _ hne
        exact hdisj i₀ hne
      have hcard_eq :
          (Finset.univ.biUnion (fun r : Fin q => (J i₀).image (fun x => x - sh i₀ r))).card =
            ∑ r : Fin q, ((J i₀).image (fun x => x - sh i₀ r)).card :=
        Finset.card_biUnion hdisj_set
      have hshift_card : ∀ r : Fin q, ((J i₀).image (fun x => x - sh i₀ r)).card = (J i₀).card := by
        intro r
        refine Finset.card_image_of_injOn ?_
        intro a ha b hb hab
        have ha' : sh i₀ r ≤ a := hle i₀ r a ha
        have hb' : sh i₀ r ≤ b := hle i₀ r b hb
        dsimp only at hab
        omega
      calc q * (J i₀).card
          = ∑ _r : Fin q, (J i₀).card := by simp
        _ = ∑ r : Fin q, ((J i₀).image (fun x => x - sh i₀ r)).card := by
            refine Finset.sum_congr rfl ?_
            intro r _
            exact (hshift_card r).symm
        _ = (Finset.univ.biUnion (fun r : Fin q => (J i₀).image (fun x => x - sh i₀ r))).card :=
            hcard_eq.symm
        _ ≤ S_next.card := Finset.card_le_card hbiUnion_sub
    calc q * P_set.card
        ≤ q * (p * (J i₀).card) := Nat.mul_le_mul_left q hP_le
      _ = p * (q * (J i₀).card) := by ring
      _ ≤ p * S_next.card := Nat.mul_le_mul_left p hS_ge

/-! ## Section 2: Polynomial-Height Siegel's Lemma (`θ = 7/8`, `B = (2 * L + 1) ^ 7`) -/

/-- **Pigeonhole Siegel's Lemma for Row-`ℓ₁`-Bounded Integer Matrices**. -/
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

/-- **Polynomial Siegel Height Inequality at Surplus `θ = 7/8`**. -/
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

/-- **Polynomial-Height Siegel Kernel Existence at Surplus `θ = 7/8`**. -/
theorem siegel_poly_height_theta_seven_eighths_exists {r c L : ℕ} (M : Fin r → Fin c → ℤ)
    (hc : 1 ≤ c) (hL : 1 ≤ L) (hsurp : 8 * r ≤ 7 * c)
    (hrow : ∀ i : Fin r, ∑ j : Fin c, (M i j).natAbs ≤ L) :
    ∃ x : Fin c → ℤ, (∃ j : Fin c, x j ≠ 0) ∧
      (∀ j : Fin c, (x j).natAbs ≤ (2 * L + 1) ^ 7) ∧
      (∀ i : Fin r, ∑ j : Fin c, M i j * x j = 0) :=
  pigeonhole_siegel_l1_bound M hrow (siegel_poly_height_theta_seven_eighths hc hL hsurp)

/-! ## Section 3: Grouped-Tail Automatic 2-Adic Non-Vanishing, Irrationality Master Theorem & Scaling -/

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

/-- Total remainder coefficient at exponent `n`:
`remCoeff e S c n = ∑_{s ∈ S} ∑_{j ≤ n, s + e j = n} (-1)^j * c s`. -/
def remCoeff (e : ℕ → ℕ) (S : Finset ℕ) (c : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ s ∈ S, ∑ j ∈ (Finset.range (n + 1)).filter (fun j => s + e j = n),
    (-1 : ℤ) ^ j * c s

/-- A grouped-tail sparse `ℓ₁`-ball annihilator witness for `e : ℕ → ℕ`:
kills every interior exponent `n ∈ (D_k, V_k]` and has a nonzero minimum tail coefficient
`remCoeff e S c V_min` separated from the next nonzero tail exponent by `gap` with
`(remCoeff e S c V_min).natAbs < 2 ^ gap` (automatic 2-adic non-vanishing without oddness). -/
structure GroupedL1Annihilator (e : ℕ → ℕ) where
  D_k : ℕ
  V_k : ℕ
  V_min : ℕ
  gap : ℕ
  S : Finset ℕ
  c : ℕ → ℤ
  hS_le : ∀ s ∈ S, s ≤ D_k
  hDV : D_k ≤ V_k
  hVmin_gt : V_k < V_min
  hcancel : ∀ n ∈ Finset.Ioc D_k V_k, remCoeff e S c n = 0
  hlead_ne : remCoeff e S c V_min ≠ 0
  hgap_gt : (remCoeff e S c V_min).natAbs < 2 ^ gap
  htail_zero : ∀ n, V_k < n → n < V_min + gap → n ≠ V_min → remCoeff e S c n = 0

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

private lemma grouped_annihilator_cancel_rat {e : ℕ → ℕ} (he : StrictMono e)
    (W : GroupedL1Annihilator e) {N : ℕ}
    (hN_D : W.D_k + 1 ≤ N) (hN_V : W.V_min + W.gap ≤ e N) (w : ℚ) :
    A_poly W.S W.c w * (∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * w ^ (e j)) -
      B_poly e W.D_k W.S W.c w =
      ∑ s ∈ W.S, ∑ j ∈ (Finset.range N).filter (fun j => W.V_k < s + e j),
        (W.c s : ℚ) * (-1 : ℚ) ^ j * w ^ (s + e j) := by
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
          have hcz : ((remCoeff e W.S W.c n : ℤ) : ℚ) = 0 := by
            exact_mod_cast W.hcancel n hn
          unfold remCoeff at hcz
          push_cast at hcz
          rw [hcz, zero_mul]
  rw [hinterior_zero, zero_add]

/-- **Grouped-Tail Automatic 2-Adic Non-Vanishing & Archimedean Bound**:
For any `StrictMono e`, any `GroupedL1Annihilator e` witness `W`, any `p : ℤ`, and any
`Odd q` satisfying `IsTwoAdicAltSeriesValue e p q`:
1. `(2 : ℤ) ^ W.V_min ∣ N_poly e W.D_k W.S W.c p q`,
2. `¬ ((2 : ℤ) ^ (W.V_min + W.gap) ∣ N_poly e W.D_k W.S W.c p q)`,
3. `N_poly e W.D_k W.S W.c p q ≠ 0`,
4. `(2 : ℤ) ^ W.V_min ≤ (|p| + 3 * (q : ℤ)) * (∑ s ∈ W.S, ((W.c s).natAbs : ℤ)) * (3 : ℤ) ^ W.D_k`. -/
theorem sparse_annihilator_grouped_tail_bound {e : ℕ → ℕ} (he : StrictMono e)
    (W : GroupedL1Annihilator e) {p : ℤ} {q : ℕ} (hq : Odd q)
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
  let E : ℕ := e N + W.D_k
  have hD_le_E : W.D_k ≤ E := Nat.le_add_left _ _
  have hVmin_le_E : W.V_min ≤ E := by dsimp only [E]; omega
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
        rw [grouped_annihilator_cancel_rat he W hN_D hN_V (2 / 3)]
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
  -- Split T_tail_all into s + e j < V_min + gap (grouped by n) and s + e j ≥ V_min + gap
  let T_mid : ℤ :=
    (q : ℤ) * ∑ s ∈ W.S,
      ∑ j ∈ (Finset.range N).filter (fun j => W.V_k < s + e j ∧ s + e j < W.V_min + W.gap),
        W.c s * (-1 : ℤ) ^ j * (2 : ℤ) ^ (s + e j) * (3 : ℤ) ^ (E - (s + e j))
  let T_hi : ℤ :=
    (q : ℤ) * ∑ s ∈ W.S,
      ∑ j ∈ (Finset.range N).filter (fun j => W.V_min + W.gap ≤ s + e j),
        W.c s * (-1 : ℤ) ^ j * (2 : ℤ) ^ (s + e j) * (3 : ℤ) ^ (E - (s + e j))
  have hT_tail_split : T_tail_all = T_mid + T_hi := by
    dsimp only [T_tail_all, T_mid, T_hi]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro s _
    have hpart := (Finset.sum_filter_add_sum_filter_not
      ((Finset.range N).filter (fun j => W.V_k < s + e j))
      (fun j => s + e j < W.V_min + W.gap)
      (fun j => W.c s * (-1 : ℤ) ^ j * (2 : ℤ) ^ (s + e j) * (3 : ℤ) ^ (E - (s + e j)))).symm
    have h1 : ((Finset.range N).filter (fun j => W.V_k < s + e j)).filter
        (fun j => s + e j < W.V_min + W.gap) =
        (Finset.range N).filter (fun j => W.V_k < s + e j ∧ s + e j < W.V_min + W.gap) := by
      ext j; simp only [Finset.mem_filter]; tauto
    have h2 : ((Finset.range N).filter (fun j => W.V_k < s + e j)).filter
        (fun j => ¬ s + e j < W.V_min + W.gap) =
        (Finset.range N).filter (fun j => W.V_min + W.gap ≤ s + e j) := by
      ext j
      simp only [Finset.mem_filter, not_lt]
      have hV := W.hVmin_gt
      constructor
      · intro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · intro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [h1, h2] at hpart
    exact hpart
  -- Group T_mid by n = s + e j ∈ Ico (W.V_k + 1) (W.V_min + W.gap); only n = W.V_min survives!
  let T_lead : ℤ :=
    (q : ℤ) * (remCoeff e W.S W.c W.V_min * (2 : ℤ) ^ W.V_min * (3 : ℤ) ^ (E - W.V_min))
  have hT_mid_eq : T_mid = T_lead := by
    dsimp only [T_mid, T_lead]
    congr 1
    have hgroup : ∀ s ∈ W.S,
        (∑ j ∈ (Finset.range N).filter (fun j => W.V_k < s + e j ∧ s + e j < W.V_min + W.gap),
          W.c s * (-1 : ℤ) ^ j * (2 : ℤ) ^ (s + e j) * (3 : ℤ) ^ (E - (s + e j))) =
        ∑ n ∈ Finset.Ico (W.V_k + 1) (W.V_min + W.gap),
          (∑ j ∈ (Finset.range (n + 1)).filter (fun j => s + e j = n),
            (-1 : ℤ) ^ j * W.c s) * (2 : ℤ) ^ n * (3 : ℤ) ^ (E - n) := by
      intro s _
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.range N).filter (fun j => W.V_k < s + e j ∧ s + e j < W.V_min + W.gap))
        (t := Finset.Ico (W.V_k + 1) (W.V_min + W.gap))
        (g := fun j => s + e j)
        (f := fun j => W.c s * (-1 : ℤ) ^ j * (2 : ℤ) ^ (s + e j) * (3 : ℤ) ^ (E - (s + e j)))
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
          omega)
      rw [← hfib]
      refine Finset.sum_congr rfl ?_
      intro n hn
      simp only [Finset.mem_Ico] at hn
      have hfilt_eq :
          ((Finset.range N).filter (fun j => W.V_k < s + e j ∧ s + e j < W.V_min + W.gap)).filter
            (fun j => s + e j = n) =
          (Finset.range (n + 1)).filter (fun j => s + e j = n) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · intro ⟨⟨_, _⟩, hEq⟩
          have hje : j ≤ e j := strictMono_id_le he j
          exact ⟨by omega, hEq⟩
        · intro ⟨_, hEq⟩
          have hej_lt : e j < e N := by omega
          have hj_lt : j < N := by
            by_contra hge
            push Not at hge
            have : e N ≤ e j := he.monotone hge
            omega
          exact ⟨⟨hj_lt, by omega⟩, hEq⟩
      rw [hfilt_eq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp only [Finset.mem_filter] at hj
      rw [hj.2]; ring
    calc (∑ s ∈ W.S, ∑ j ∈ (Finset.range N).filter
            (fun j => W.V_k < s + e j ∧ s + e j < W.V_min + W.gap),
            W.c s * (-1 : ℤ) ^ j * (2 : ℤ) ^ (s + e j) * (3 : ℤ) ^ (E - (s + e j)))
        = ∑ s ∈ W.S, ∑ n ∈ Finset.Ico (W.V_k + 1) (W.V_min + W.gap),
            (∑ j ∈ (Finset.range (n + 1)).filter (fun j => s + e j = n),
              (-1 : ℤ) ^ j * W.c s) * (2 : ℤ) ^ n * (3 : ℤ) ^ (E - n) :=
          Finset.sum_congr rfl hgroup
      _ = ∑ n ∈ Finset.Ico (W.V_k + 1) (W.V_min + W.gap), ∑ s ∈ W.S,
            (∑ j ∈ (Finset.range (n + 1)).filter (fun j => s + e j = n),
              (-1 : ℤ) ^ j * W.c s) * (2 : ℤ) ^ n * (3 : ℤ) ^ (E - n) := Finset.sum_comm
      _ = ∑ n ∈ Finset.Ico (W.V_k + 1) (W.V_min + W.gap),
            remCoeff e W.S W.c n * (2 : ℤ) ^ n * (3 : ℤ) ^ (E - n) := by
          refine Finset.sum_congr rfl ?_
          intro n _
          unfold remCoeff
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = remCoeff e W.S W.c W.V_min * (2 : ℤ) ^ W.V_min * (3 : ℤ) ^ (E - W.V_min) := by
          have hgap_pos : 0 < W.gap := by
            by_contra h0
            have hg0 : W.gap = 0 := by omega
            have hgt := W.hgap_gt
            rw [hg0, pow_zero] at hgt
            have hne := W.hlead_ne
            have hpos : 0 < (remCoeff e W.S W.c W.V_min).natAbs := Int.natAbs_pos.mpr hne
            omega
          have hmem : W.V_min ∈ Finset.Ico (W.V_k + 1) (W.V_min + W.gap) := by
            simp only [Finset.mem_Ico]
            have := W.hVmin_gt
            omega
          refine Finset.sum_eq_single W.V_min ?_ ?_
          · intro n hn hne
            simp only [Finset.mem_Ico] at hn
            have h0 := W.htail_zero n (by omega) hn.2 hne
            rw [h0, zero_mul, zero_mul]
          · intro hnot; exact absurd hmem hnot
  -- Divisibility of T_series and T_hi by 2^(V_min + gap)
  have hT_ser_dvd : (2 : ℤ) ^ (W.V_min + W.gap) ∣ T_series := by
    have h1 := hval N
    have h2 : (2 : ℤ) ^ (W.V_min + W.gap) ∣ (2 : ℤ) ^ (e N) := pow_dvd_pow (2 : ℤ) hN_V
    exact dvd_mul_of_dvd_right (dvd_trans h2 h1) _
  have hT_hi_dvd : (2 : ℤ) ^ (W.V_min + W.gap) ∣ T_hi := by
    refine dvd_mul_of_dvd_right ?_ _
    refine Finset.dvd_sum ?_
    intro s _
    refine Finset.dvd_sum ?_
    intro j hj
    simp only [Finset.mem_filter] at hj
    have hpow : (2 : ℤ) ^ (W.V_min + W.gap) ∣ (2 : ℤ) ^ (s + e j) :=
      pow_dvd_pow (2 : ℤ) hj.2
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  -- Exact valuation bounds on T_lead
  have hT_lead_dvd : (2 : ℤ) ^ W.V_min ∣ T_lead := by
    dsimp only [T_lead]
    exact ⟨(q : ℤ) * (remCoeff e W.S W.c W.V_min * (3 : ℤ) ^ (E - W.V_min)), by ring⟩
  have hT_lead_ndvd : ¬ ((2 : ℤ) ^ (W.V_min + W.gap) ∣ T_lead) := by
    intro hdvd
    dsimp only [T_lead] at hdvd
    rw [pow_add] at hdvd
    have hdvd1 : (2 : ℤ) ^ W.V_min * (2 : ℤ) ^ W.gap ∣
        (2 : ℤ) ^ W.V_min * ((q : ℤ) * ((3 : ℤ) ^ (E - W.V_min) * remCoeff e W.S W.c W.V_min)) := by
      have hrew : (q : ℤ) * (remCoeff e W.S W.c W.V_min * (2 : ℤ) ^ W.V_min * (3 : ℤ) ^ (E - W.V_min)) =
          (2 : ℤ) ^ W.V_min * ((q : ℤ) * ((3 : ℤ) ^ (E - W.V_min) * remCoeff e W.S W.c W.V_min)) := by
        ring
      rwa [← hrew]
    have h2V_ne : (2 : ℤ) ^ W.V_min ≠ 0 := by positivity
    have hdvd2 : (2 : ℤ) ^ W.gap ∣
        (q : ℤ) * ((3 : ℤ) ^ (E - W.V_min) * remCoeff e W.S W.c W.V_min) :=
      (mul_dvd_mul_iff_left h2V_ne).mp hdvd1
    have hdvd3 : (2 : ℤ) ^ W.gap ∣ (3 : ℤ) ^ (E - W.V_min) * remCoeff e W.S W.c W.V_min :=
      (coprime_two_pow_odd_nat W.gap hq).dvd_of_dvd_mul_left hdvd2
    have hdvd4 : (2 : ℤ) ^ W.gap ∣ remCoeff e W.S W.c W.V_min :=
      two_pow_dvd_of_mul_three_pow_iff.mp hdvd3
    have hdvd_abs : (2 : ℤ) ^ W.gap ∣ |remCoeff e W.S W.c W.V_min| := by
      rw [dvd_abs]; exact hdvd4
    have hpos : (0 : ℤ) < |remCoeff e W.S W.c W.V_min| := abs_pos.mpr W.hlead_ne
    have hle_int : (2 : ℤ) ^ W.gap ≤ |remCoeff e W.S W.c W.V_min| := Int.le_of_dvd hpos hdvd_abs
    have hle_nat : 2 ^ W.gap ≤ (remCoeff e W.S W.c W.V_min).natAbs := by
      rw [Int.abs_eq_natAbs] at hle_int
      exact_mod_cast hle_int
    have hgt := W.hgap_gt
    omega
  have hZ_rew : (3 : ℤ) ^ (E - W.D_k) * N_poly e W.D_k W.S W.c p q =
      T_lead + (T_series + T_hi) := by
    rw [hZ_eq, hT_tail_split, hT_mid_eq]; ring
  have hSR_dvd : (2 : ℤ) ^ (W.V_min + W.gap) ∣ T_series + T_hi :=
    dvd_add hT_ser_dvd hT_hi_dvd
  have hdvd : (2 : ℤ) ^ W.V_min ∣ N_poly e W.D_k W.S W.c p q := by
    rw [← two_pow_dvd_of_mul_three_pow_iff (r := E - W.D_k), hZ_rew]
    exact dvd_add hT_lead_dvd (dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_add_right _ _)) hSR_dvd)
  have hndvd : ¬ ((2 : ℤ) ^ (W.V_min + W.gap) ∣ N_poly e W.D_k W.S W.c p q) := by
    intro h
    have h3 : (2 : ℤ) ^ (W.V_min + W.gap) ∣ T_lead + (T_series + T_hi) := by
      rw [← hZ_rew]; exact dvd_mul_of_dvd_right h _
    have hlead : (2 : ℤ) ^ (W.V_min + W.gap) ∣ (T_lead + (T_series + T_hi)) - (T_series + T_hi) :=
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

/-- **Grouped-Tail Annihilator Irrationality Master Theorem**. -/
theorem grouped_l1_annihilator_no_rational_value {e : ℕ → ℕ} (he : StrictMono e)
    (hgrow : ∀ C : ℕ, ∃ W : GroupedL1Annihilator e,
      C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k < 2 ^ W.V_min) :
    ∀ (p : ℤ) (q : ℕ), Odd q → ¬ IsTwoAdicAltSeriesValue e p q := by
  intro p q hq hval
  let C : ℕ := p.natAbs + 3 * q
  obtain ⟨W, hlt⟩ := hgrow C
  have ⟨_, _, _, hbound⟩ := sparse_annihilator_grouped_tail_bound he W hq hval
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

/-- **Scaling Lemma for `GroupedL1Annihilator`**:
Scaling `e` by any positive integer `scale ≥ 1` lifts any `GroupedL1Annihilator e` witness to a
`GroupedL1Annihilator (fun j => scale * e j)` witness preserving `∑ |c s|` and preserving the
exponential domination `C * (∑ |c s|) * 3 ^ D_k < 2 ^ V_min`. -/
theorem grouped_l1_annihilator_scale {e : ℕ → ℕ} (he : StrictMono e)
    {scale : ℕ} (hscale : 1 ≤ scale)
    (hgrow : ∀ C : ℕ, ∃ W : GroupedL1Annihilator e,
      C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k < 2 ^ W.V_min) :
    ∀ C : ℕ, ∃ W' : GroupedL1Annihilator (fun j => scale * e j),
      C * (∑ s ∈ W'.S, (W'.c s).natAbs) * 3 ^ W'.D_k < 2 ^ W'.V_min := by
  intro C
  obtain ⟨W, hlt⟩ := hgrow (max C 1)
  have hmul_inj : Function.Injective (fun s : ℕ => scale * s) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (by omega) hab
  let S' : Finset ℕ := W.S.image (fun s => scale * s)
  let c' : ℕ → ℤ := fun t => if scale ∣ t then W.c (t / scale) else 0
  have hc'_mul : ∀ s, c' (scale * s) = W.c s := by
    intro s
    dsimp only [c']
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨s, rfl⟩ h), Nat.mul_div_right s (by omega)]
  have hrem_div : ∀ m : ℕ, remCoeff (fun j => scale * e j) S' c' (scale * m) = remCoeff e W.S W.c m := by
    intro m
    unfold remCoeff
    dsimp only [S']
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h)]
    refine Finset.sum_congr rfl ?_
    intro s _
    have hfilt :
        (Finset.range (scale * m + 1)).filter (fun j => scale * s + scale * e j = scale * m) =
          (Finset.range (m + 1)).filter (fun j => s + e j = m) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨_, hEq⟩
        have hEq' : s + e j = m := by
          have : scale * (s + e j) = scale * m := by linarith
          exact hmul_inj this
        have hje : j ≤ e j := strictMono_id_le he j
        exact ⟨by omega, hEq'⟩
      · intro ⟨hj, hEq⟩
        have hm_le : m ≤ scale * m := Nat.le_mul_of_pos_left m (by omega)
        exact ⟨by omega, by rw [← mul_add, hEq]⟩
    rw [hfilt]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hc'_mul s]
  have hrem_ndiv : ∀ n : ℕ, ¬ (scale ∣ n) → remCoeff (fun j => scale * e j) S' c' n = 0 := by
    intro n hndiv
    unfold remCoeff
    refine Finset.sum_eq_zero ?_
    intro s' hs'
    simp only [S', Finset.mem_image] at hs'
    obtain ⟨s, _, rfl⟩ := hs'
    refine Finset.sum_eq_zero ?_
    intro j hj
    simp only [Finset.mem_filter] at hj
    exfalso
    apply hndiv
    exact ⟨s + e j, by linarith [hj.2]⟩
  let W' : GroupedL1Annihilator (fun j => scale * e j) :=
    { D_k := scale * W.D_k
      V_k := scale * W.V_k
      V_min := scale * W.V_min
      gap := scale * W.gap
      S := S'
      c := c'
      hS_le := by
        intro s' hs'
        simp only [S', Finset.mem_image] at hs'
        obtain ⟨s, hs, rfl⟩ := hs'
        exact Nat.mul_le_mul_left scale (W.hS_le s hs)
      hDV := Nat.mul_le_mul_left scale W.hDV
      hVmin_gt := Nat.mul_lt_mul_of_pos_left W.hVmin_gt (by omega)
      hcancel := by
        intro n hn
        simp only [Finset.mem_Ioc] at hn
        by_cases hd : scale ∣ n
        · obtain ⟨m, rfl⟩ := hd
          rw [hrem_div m]
          refine W.hcancel m ?_
          simp only [Finset.mem_Ioc]
          have h1 : W.D_k < m := Nat.lt_of_mul_lt_mul_left hn.1
          have h2 : m ≤ W.V_k := Nat.le_of_mul_le_mul_left hn.2 (by omega)
          exact ⟨h1, h2⟩
        · exact hrem_ndiv n hd
      hlead_ne := by
        rw [hrem_div W.V_min]
        exact W.hlead_ne
      hgap_gt := by
        rw [hrem_div W.V_min]
        have hle : W.gap ≤ scale * W.gap := Nat.le_mul_of_pos_left W.gap (by omega)
        exact lt_of_lt_of_le W.hgap_gt (Nat.pow_le_pow_right (by omega) hle)
      htail_zero := by
        intro n hlo hhi hne
        by_cases hd : scale ∣ n
        · obtain ⟨m, rfl⟩ := hd
          rw [hrem_div m]
          have hm_lo : W.V_k < m := Nat.lt_of_mul_lt_mul_left hlo
          have hm_hi : m < W.V_min + W.gap := by
            have : scale * m < scale * (W.V_min + W.gap) := by linarith
            exact Nat.lt_of_mul_lt_mul_left this
          have hm_ne : m ≠ W.V_min := fun h => hne (by rw [h])
          exact W.htail_zero m hm_lo hm_hi hm_ne
        · exact hrem_ndiv n hd }
  refine ⟨W', ?_⟩
  have hsum_eq : ∑ s ∈ W'.S, (W'.c s).natAbs = ∑ s ∈ W.S, (W.c s).natAbs := by
    dsimp only [W', S']
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h)]
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [hc'_mul s]
  rw [hsum_eq]
  dsimp only [W']
  have hL1_pos : 1 ≤ ∑ s ∈ W.S, (W.c s).natAbs := by
    by_contra h0
    have hsum0 : ∑ s ∈ W.S, (W.c s).natAbs = 0 := by omega
    have hall0 : ∀ s ∈ W.S, W.c s = 0 := by
      intro s hs
      have hle : (W.c s).natAbs ≤ ∑ t ∈ W.S, (W.c t).natAbs :=
        Finset.single_le_sum (f := fun t => (W.c t).natAbs) (fun _ _ => Nat.zero_le _) hs
      have habs0 : (W.c s).natAbs = 0 := by omega
      exact Int.natAbs_eq_zero.mp habs0
    have hrem0 : remCoeff e W.S W.c W.V_min = 0 := by
      unfold remCoeff
      refine Finset.sum_eq_zero ?_
      intro s hs
      refine Finset.sum_eq_zero ?_
      intro j _
      rw [hall0 s hs, mul_zero]
    exact W.hlead_ne hrem0
  have h3lt2 : 3 ^ W.D_k < 2 ^ W.V_min := by
    have h1 : 1 ≤ max C 1 := le_max_right C 1
    have h2 : 3 ^ W.D_k ≤ max C 1 * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k := by
      have hm1 : 1 ≤ max C 1 * ∑ s ∈ W.S, (W.c s).natAbs := Nat.mul_pos h1 hL1_pos
      calc 3 ^ W.D_k = 1 * 3 ^ W.D_k := (one_mul _).symm
        _ ≤ (max C 1 * ∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k :=
            Nat.mul_le_mul_right _ hm1
    omega
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hstep1 : C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k < 2 ^ W.V_min := by
    have hle : C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k ≤
        max C 1 * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC_le)
    omega
  have hpow3 : 3 ^ (scale * W.D_k) = 3 ^ W.D_k * (3 ^ W.D_k) ^ (scale - 1) := by
    rw [mul_comm scale W.D_k, pow_mul]
    conv_lhs => rw [← Nat.sub_add_cancel hscale, pow_succ']
  have hpow2 : 2 ^ (scale * W.V_min) = 2 ^ W.V_min * (2 ^ W.V_min) ^ (scale - 1) := by
    rw [mul_comm scale W.V_min, pow_mul]
    conv_lhs => rw [← Nat.sub_add_cancel hscale, pow_succ']
  rw [hpow3, hpow2]
  have h3pow_le : (3 ^ W.D_k) ^ (scale - 1) ≤ (2 ^ W.V_min) ^ (scale - 1) :=
    Nat.pow_le_pow_left (le_of_lt h3lt2) (scale - 1)
  have h2pow_pos : 0 < (2 ^ W.V_min) ^ (scale - 1) := by positivity
  calc C * (∑ s ∈ W.S, (W.c s).natAbs) * (3 ^ W.D_k * (3 ^ W.D_k) ^ (scale - 1))
      = (C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k) * (3 ^ W.D_k) ^ (scale - 1) := by ring
    _ ≤ (C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k) * (2 ^ W.V_min) ^ (scale - 1) :=
        Nat.mul_le_mul_left _ h3pow_le
    _ < 2 ^ W.V_min * (2 ^ W.V_min) ^ (scale - 1) :=
        Nat.mul_lt_mul_of_pos_right hstep1 h2pow_pos

/-! ## Section 4: Concrete Pure-`ℕ` Strictly Convex Stretched-Exponential Sequence `e_stretched` -/

/-- Block index `blockIdx k = ⌊k^(1/4)⌋`: block `m` is `[m^4, (m + 1)^4)` of length `≥ 4 m^3`. -/
def blockIdx (k : ℕ) : ℕ := Nat.sqrt (Nat.sqrt k)

/-- Simultaneous state `(e_k, d_k)` for the stretched-exponential staircase `e_stretched`:
at step `k → k + 1`, we advance by at least `max (d_k) (⌊e_k / (blockIdx k + 2)⌋)` and round up
strictly to the next multiple of `2 ^ (blockIdx (k + 1))`. -/
def e_pair : ℕ → ℕ × ℕ
  | 0 => (16, 1)
  | k + 1 =>
      let p := e_pair k
      let e := p.1
      let d := p.2
      let M := 2 ^ (blockIdx (k + 1))
      let target := max (e + d) (e + e / (blockIdx k + 2))
      let e' := (target / M + 1) * M
      (e', e' - e)

/-- Concrete pure-`ℕ` strictly convex stretched-exponential switch sequence `e_stretched : ℕ → ℕ`
with `e_stretched((m + 1)^4) ≥ 2^(m^2) * e_stretched(m^4)` (`β = 3/4 ∈ (1/2, 1)`),
`e_stretched(k + 1) / e_stretched(k) → 1`, and automatic `2^m`-divisibility on `j ≥ m^4`. -/
def e_stretched (k : ℕ) : ℕ := (e_pair k).1

private lemma blockIdx_mono : Monotone blockIdx := by
  intro a b hab
  exact Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hab)

private lemma blockIdx_ge_of_pow4 {m k : ℕ} (hk : m ^ 4 ≤ k) : m ≤ blockIdx k := by
  unfold blockIdx
  have h1 : m ^ 2 ≤ Nat.sqrt k := by
    rw [Nat.le_sqrt]
    calc m ^ 2 * m ^ 2 = m ^ 4 := by ring
      _ ≤ k := hk
  rw [Nat.le_sqrt]
  calc m * m = m ^ 2 := by ring
    _ ≤ Nat.sqrt k := h1

private lemma blockIdx_eq_of_range {m k : ℕ} (hlo : m ^ 4 ≤ k) (hhi : k < (m + 1) ^ 4) :
    blockIdx k = m := by
  have hge : m ≤ blockIdx k := blockIdx_ge_of_pow4 hlo
  have hlt : blockIdx k < m + 1 := by
    by_contra h
    push Not at h
    unfold blockIdx at h
    have h1 : (m + 1) * (m + 1) ≤ Nat.sqrt k := Nat.le_sqrt.mp h
    have h2 : ((m + 1) * (m + 1)) * ((m + 1) * (m + 1)) ≤ k := Nat.le_sqrt.mp h1
    have h3 : ((m + 1) * (m + 1)) * ((m + 1) * (m + 1)) = (m + 1) ^ 4 := by ring
    omega
  omega

private lemma blockIdx_le_self (k : ℕ) : blockIdx k ≤ k :=
  le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)

private lemma roundUp_strict_gt (x M : ℕ) (hM : 0 < M) : x < (x / M + 1) * M := by
  have h := Nat.div_add_mod x M
  have hmod : x % M < M := Nat.mod_lt x hM
  rw [add_mul, one_mul, mul_comm (x / M) M]
  omega

private lemma roundUp_le_add (x M : ℕ) : (x / M + 1) * M ≤ x + M := by
  have h : (x / M) * M ≤ x := Nat.div_mul_le_self x M
  rw [add_mul, one_mul]
  omega

private lemma e_stretched_succ_gt (k : ℕ) :
    max (e_stretched k + (e_pair k).2) (e_stretched k + e_stretched k / (blockIdx k + 2)) <
      e_stretched (k + 1) := by
  dsimp only [e_stretched, e_pair]
  exact roundUp_strict_gt _ _ (by positivity)

private lemma e_stretched_succ_le (k : ℕ) :
    e_stretched (k + 1) ≤
      max (e_stretched k + (e_pair k).2) (e_stretched k + e_stretched k / (blockIdx k + 2)) +
        2 ^ (blockIdx (k + 1)) := by
  dsimp only [e_stretched, e_pair]
  exact roundUp_le_add _ _

private lemma e_pair_snd_succ (k : ℕ) :
    (e_pair (k + 1)).2 = e_stretched (k + 1) - e_stretched k := rfl

/-- **`e_stretched` is Strictly Monotone**. -/
theorem e_stretched_strictMono : StrictMono e_stretched := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  have h := e_stretched_succ_gt k
  have h1 : e_stretched k ≤ max (e_stretched k + (e_pair k).2)
      (e_stretched k + e_stretched k / (blockIdx k + 2)) :=
    le_trans (Nat.le_add_right _ _) (le_max_left _ _)
  omega

/-- **`e_stretched` is Globally Strictly Convex** (`Δ(k) < Δ(k + 1)` for EVERY `k : ℕ`),
proving it is genuinely non-arithmetic (no 2-term arithmetic cancellation `1 + w^d` can kill
any block). -/
theorem e_stretched_strictConvex :
    ∀ k : ℕ, e_stretched (k + 1) - e_stretched k < e_stretched (k + 2) - e_stretched (k + 1) := by
  intro k
  have hgt := e_stretched_succ_gt (k + 1)
  rw [e_pair_snd_succ k] at hgt
  have hle : e_stretched (k + 1) + (e_stretched (k + 1) - e_stretched k) ≤
      max (e_stretched (k + 1) + (e_stretched (k + 1) - e_stretched k))
        (e_stretched (k + 1) + e_stretched (k + 1) / (blockIdx (k + 1) + 2)) :=
    le_max_left _ _
  have hrew : k + 1 + 1 = k + 2 := by omega
  rw [hrew] at hgt
  have h1 : e_stretched k < e_stretched (k + 1) := e_stretched_strictMono (Nat.lt_succ_self k)
  have h2 : e_stretched (k + 1) < e_stretched (k + 2) := e_stretched_strictMono (by omega)
  omega

private lemma e_stretched_pos (k : ℕ) : 16 ≤ e_stretched k := by
  have h : e_stretched 0 ≤ e_stretched k := e_stretched_strictMono.monotone (Nat.zero_le k)
  simpa [e_stretched, e_pair] using h

private lemma e_stretched_dvd_block (m j : ℕ) (hj : m ^ 4 ≤ j) (hj1 : 1 ≤ j) :
    2 ^ m ∣ e_stretched j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hpow : 2 ^ m ∣ 2 ^ (blockIdx (k + 1)) :=
    pow_dvd_pow 2 (blockIdx_ge_of_pow4 hj)
  have hdvd : 2 ^ (blockIdx (k + 1)) ∣ e_stretched (k + 1) := by
    dsimp only [e_stretched, e_pair]
    exact dvd_mul_left _ _
  exact dvd_trans hpow hdvd

private lemma e_stretched_step_lower (k : ℕ) :
    e_stretched k + e_stretched k / (blockIdx k + 2) + 1 ≤ e_stretched (k + 1) := by
  have hgt := e_stretched_succ_gt k
  have hle : e_stretched k + e_stretched k / (blockIdx k + 2) ≤
      max (e_stretched k + (e_pair k).2) (e_stretched k + e_stretched k / (blockIdx k + 2)) :=
    le_max_right _ _
  omega

private lemma e_stretched_block_linear_lower {m a : ℕ} (ha : m ^ 4 ≤ a) :
    ∀ r : ℕ, a + r ≤ (m + 1) ^ 4 →
      e_stretched a + r * (e_stretched a / (m + 2) + 1) ≤ e_stretched (a + r) := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hih := ih (by omega)
    have hidx : blockIdx (a + r) = m := blockIdx_eq_of_range (by omega) (by omega)
    have hstep := e_stretched_step_lower (a + r)
    rw [hidx] at hstep
    have hmono : e_stretched a ≤ e_stretched (a + r) :=
      e_stretched_strictMono.monotone (Nat.le_add_right a r)
    have hdiv : e_stretched a / (m + 2) ≤ e_stretched (a + r) / (m + 2) :=
      Nat.div_le_div_right hmono
    rw [show a + (r + 1) = (a + r) + 1 by omega, add_mul, one_mul]
    omega

private lemma e_stretched_block_double {m a : ℕ} (ha : m ^ 4 ≤ a)
    (hhi : a + (m + 2) ≤ (m + 1) ^ 4) :
    2 * e_stretched a ≤ e_stretched (a + (m + 2)) := by
  have h := e_stretched_block_linear_lower ha (m + 2) hhi
  have hdiv : e_stretched a < (m + 2) * (e_stretched a / (m + 2) + 1) := by
    have hmod := Nat.div_add_mod (e_stretched a) (m + 2)
    have hlt := Nat.mod_lt (e_stretched a) (by omega : 0 < m + 2)
    rw [mul_add, mul_one]
    omega
  omega

private lemma e_stretched_block_pow2 {m a : ℕ} (ha : m ^ 4 ≤ a) :
    ∀ t : ℕ, a + t * (m + 2) ≤ (m + 1) ^ 4 →
      2 ^ t * e_stretched a ≤ e_stretched (a + t * (m + 2)) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have hih := ih (by nlinarith)
    have hdbl := e_stretched_block_double (m := m) (a := a + t * (m + 2))
      (by omega) (by rw [add_mul, one_mul] at ht; omega)
    have hrew : a + (t + 1) * (m + 2) = a + t * (m + 2) + (m + 2) := by ring
    rw [hrew, pow_succ']
    calc 2 * 2 ^ t * e_stretched a = 2 * (2 ^ t * e_stretched a) := by ring
      _ ≤ 2 * e_stretched (a + t * (m + 2)) := Nat.mul_le_mul_left 2 hih
      _ ≤ e_stretched (a + t * (m + 2) + (m + 2)) := hdbl

private lemma e_stretched_block_jump {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (m ^ 2) * e_stretched (m ^ 4) ≤ e_stretched ((m + 1) ^ 4) := by
  have hlen : m ^ 4 + m ^ 2 * (m + 2) ≤ (m + 1) ^ 4 := by
    have h1 : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
    have h2 : m ^ 2 * (m + 2) = m ^ 3 + 2 * m ^ 2 := by ring
    nlinarith
  have h1 := e_stretched_block_pow2 (m := m) (a := m ^ 4) le_rfl (m ^ 2) hlen
  have h2 : e_stretched (m ^ 4 + m ^ 2 * (m + 2)) ≤ e_stretched ((m + 1) ^ 4) :=
    e_stretched_strictMono.monotone hlen
  omega

private lemma e_stretched_pow4_lower {m : ℕ} (hm : 3 ≤ m) :
    2 ^ ((m - 1) ^ 2) ≤ e_stretched (m ^ 4) := by
  have hjump := e_stretched_block_jump (m := m - 1) (by omega)
  have hsub : m - 1 + 1 = m := by omega
  rw [hsub] at hjump
  have hpos : 1 ≤ e_stretched ((m - 1) ^ 4) := by
    have := e_stretched_pos ((m - 1) ^ 4); omega
  calc 2 ^ ((m - 1) ^ 2) = 2 ^ ((m - 1) ^ 2) * 1 := (mul_one _).symm
    _ ≤ 2 ^ ((m - 1) ^ 2) * e_stretched ((m - 1) ^ 4) := Nat.mul_le_mul_left _ hpos
    _ ≤ e_stretched (m ^ 4) := hjump

private lemma e_pair_snd_le_fst (k : ℕ) : (e_pair k).2 ≤ e_stretched k := by
  cases k with
  | zero => dsimp only [e_stretched, e_pair]; omega
  | succ k => rw [e_pair_snd_succ]; exact Nat.sub_le _ _

private lemma e_stretched_upper_exp (k : ℕ) : e_stretched k ≤ 16 * 3 ^ k := by
  induction k with
  | zero => dsimp only [e_stretched, e_pair]; norm_num
  | succ k ih =>
    have hle := e_stretched_succ_le k
    have hd_le : (e_pair k).2 ≤ e_stretched k := e_pair_snd_le_fst k
    have hdiv_le : e_stretched k / (blockIdx k + 2) ≤ e_stretched k := Nat.div_le_self _ _
    have hmax_le : max (e_stretched k + (e_pair k).2)
        (e_stretched k + e_stretched k / (blockIdx k + 2)) ≤ 2 * e_stretched k := by
      apply max_le <;> omega
    have h2_le : 2 ^ (blockIdx (k + 1)) ≤ 16 * 3 ^ k := by
      have h1 : 2 ^ (blockIdx (k + 1)) ≤ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by omega) (blockIdx_le_self (k + 1))
      have h2 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
      rw [pow_succ'] at h1
      omega
    rw [pow_succ']
    omega

private lemma e_pair_snd_bound_from (M₀ : ℕ) :
    ∀ k : ℕ, M₀ ^ 4 ≤ k →
      (e_pair k).2 ≤ (e_pair (M₀ ^ 4)).2 + e_stretched k / (M₀ + 2) + k * 2 ^ (blockIdx k) := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction r with
  | zero =>
    simp only [Nat.add_zero]
    exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | succ r ih =>
    have hstep_le : (e_pair (M₀ ^ 4 + r + 1)).2 ≤
        max (e_pair (M₀ ^ 4 + r)).2 (e_stretched (M₀ ^ 4 + r) / (blockIdx (M₀ ^ 4 + r) + 2)) +
          2 ^ (blockIdx (M₀ ^ 4 + r + 1)) := by
      have h := e_stretched_succ_le (M₀ ^ 4 + r)
      rw [e_pair_snd_succ]
      have hmax : max (e_stretched (M₀ ^ 4 + r) + (e_pair (M₀ ^ 4 + r)).2)
          (e_stretched (M₀ ^ 4 + r) + e_stretched (M₀ ^ 4 + r) / (blockIdx (M₀ ^ 4 + r) + 2)) =
          e_stretched (M₀ ^ 4 + r) +
            max (e_pair (M₀ ^ 4 + r)).2 (e_stretched (M₀ ^ 4 + r) / (blockIdx (M₀ ^ 4 + r) + 2)) := by
        exact (add_max (e_stretched (M₀ ^ 4 + r)) _ _).symm
      rw [hmax] at h
      exact Nat.sub_le_of_le_add (by linarith)
    have he_mono : e_stretched (M₀ ^ 4 + r) ≤ e_stretched (M₀ ^ 4 + r + 1) :=
      le_of_lt (e_stretched_strictMono (Nat.lt_succ_self _))
    have hidx_mono : blockIdx (M₀ ^ 4 + r) ≤ blockIdx (M₀ ^ 4 + r + 1) :=
      blockIdx_mono (Nat.le_succ _)
    have h2_mono : 2 ^ blockIdx (M₀ ^ 4 + r) ≤ 2 ^ blockIdx (M₀ ^ 4 + r + 1) :=
      Nat.pow_le_pow_right (by omega) hidx_mono
    have hdiv_mono : e_stretched (M₀ ^ 4 + r) / (M₀ + 2) ≤
        e_stretched (M₀ ^ 4 + r + 1) / (M₀ + 2) := Nat.div_le_div_right he_mono
    have hM0_le : M₀ ≤ blockIdx (M₀ ^ 4 + r) := blockIdx_ge_of_pow4 (Nat.le_add_right _ _)
    have hdiv_M0 : e_stretched (M₀ ^ 4 + r) / (blockIdx (M₀ ^ 4 + r) + 2) ≤
        e_stretched (M₀ ^ 4 + r) / (M₀ + 2) :=
      Nat.div_le_div_left (by omega) (by omega)
    have hmul_step : (M₀ ^ 4 + r) * 2 ^ blockIdx (M₀ ^ 4 + r) + 2 ^ blockIdx (M₀ ^ 4 + r + 1) ≤
        (M₀ ^ 4 + r + 1) * 2 ^ blockIdx (M₀ ^ 4 + r + 1) := by
      have h1 : (M₀ ^ 4 + r) * 2 ^ blockIdx (M₀ ^ 4 + r) ≤
          (M₀ ^ 4 + r) * 2 ^ blockIdx (M₀ ^ 4 + r + 1) := Nat.mul_le_mul_left _ h2_mono
      calc (M₀ ^ 4 + r) * 2 ^ blockIdx (M₀ ^ 4 + r) + 2 ^ blockIdx (M₀ ^ 4 + r + 1)
          ≤ (M₀ ^ 4 + r) * 2 ^ blockIdx (M₀ ^ 4 + r + 1) + 2 ^ blockIdx (M₀ ^ 4 + r + 1) := by omega
        _ = (M₀ ^ 4 + r + 1) * 2 ^ blockIdx (M₀ ^ 4 + r + 1) := by ring
    have h1_le : 2 ^ blockIdx (M₀ ^ 4 + r + 1) ≤
        (M₀ ^ 4 + r + 1) * 2 ^ blockIdx (M₀ ^ 4 + r + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [show M₀ ^ 4 + (r + 1) = M₀ ^ 4 + r + 1 by omega]
    rcases le_total (e_pair (M₀ ^ 4 + r)).2
        (e_stretched (M₀ ^ 4 + r) / (blockIdx (M₀ ^ 4 + r) + 2)) with hle | hle
    · rw [max_eq_right hle] at hstep_le
      omega
    · rw [max_eq_left hle] at hstep_le
      omega

private lemma add_two_lt_two_pow {m : ℕ} (hm : 3 ≤ m) : m + 2 < 2 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [show 3 + (r + 1) = (3 + r) + 1 by omega, pow_succ']
    omega

/-- **`e_stretched (k + 1) / e_stretched k → 1` (Strictly Beyond Schlickewei 1977)**:
For every positive rational tolerance `ε_num / ε_den > 0`, eventually
`e_stretched (k + 1) < (1 + ε_num / ε_den) * e_stretched k`. -/
theorem e_stretched_ratio_tendsto_one :
    ∀ ε_num ε_den : ℕ, 0 < ε_num → 0 < ε_den →
      ∃ K : ℕ, ∀ k ≥ K, ε_den * e_stretched (k + 1) < (ε_den + ε_num) * e_stretched k := by
  intro ε_num ε_den hnum hden
  let M₀ : ℕ := 4 * ε_den + 20
  let C₀ : ℕ := (e_pair (M₀ ^ 4)).2
  let M₁ : ℕ := max M₀ (4 * ε_den * C₀ + 20)
  refine ⟨M₁ ^ 4, ?_⟩
  intro k hk
  have hk_M0 : M₀ ^ 4 ≤ k + 1 := by
    have hle : M₀ ^ 4 ≤ M₁ ^ 4 := Nat.pow_le_pow_left (le_max_left _ _) 4
    omega
  have hd_ub := e_pair_snd_bound_from M₀ (k + 1) hk_M0
  rw [e_pair_snd_succ] at hd_ub
  let m : ℕ := blockIdx k
  have hm_ge : M₁ ≤ m := blockIdx_ge_of_pow4 hk
  have hm20 : 20 ≤ m := by omega
  have hpow4_le : m ^ 4 ≤ k := by
    dsimp only [m, blockIdx]
    have h1 : (Nat.sqrt (Nat.sqrt k)) ^ 2 ≤ Nat.sqrt k := by
      rw [sq]; exact Nat.sqrt_le _
    have h2 : (Nat.sqrt k) ^ 2 ≤ k := by
      rw [sq]; exact Nat.sqrt_le _
    calc (Nat.sqrt (Nat.sqrt k)) ^ 4 = ((Nat.sqrt (Nat.sqrt k)) ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt k) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ k := h2
  have hk_lt : k < (m + 1) ^ 4 := by
    by_contra h
    push Not at h
    have hge : m + 1 ≤ blockIdx k := blockIdx_ge_of_pow4 h
    dsimp only [m] at hge
    omega
  have hidx1_le : blockIdx (k + 1) ≤ m + 1 := by
    have hlt : k + 1 < (m + 2) ^ 4 := by
      have : (m + 1) ^ 4 + 1 ≤ (m + 2) ^ 4 := by
        have h1 : (m + 1) ^ 4 < (m + 2) ^ 4 := Nat.pow_lt_pow_left (by omega) (by omega)
        omega
      omega
    by_contra h
    push Not at h
    have hge : m + 2 ≤ blockIdx (k + 1) := by omega
    have h1 : (m + 2) ^ 2 ≤ Nat.sqrt (k + 1) := by
      rw [sq]
      exact Nat.le_sqrt.mp hge
    have h2 : (m + 2) ^ 4 ≤ k + 1 := by
      calc (m + 2) ^ 4 = (m + 2) ^ 2 * (m + 2) ^ 2 := by ring
        _ ≤ Nat.sqrt (k + 1) * Nat.sqrt (k + 1) := Nat.mul_le_mul h1 h1
        _ ≤ k + 1 := Nat.sqrt_le _
    omega
  have he_ge : 2 ^ ((m - 1) ^ 2) ≤ e_stretched k :=
    le_trans (e_stretched_pow4_lower (by omega)) (e_stretched_strictMono.monotone hpow4_le)
  have hC0_le : 4 * ε_den * C₀ < e_stretched k := by
    have h1 : 4 * ε_den * C₀ < m := by omega
    have h2 : m ≤ (m - 1) ^ 2 := by
      have hsub : m - 1 + 1 = m := by omega
      nlinarith
    have h3 : (m - 1) ^ 2 < 2 ^ ((m - 1) ^ 2) := Nat.lt_two_pow_self
    omega
  have hdiv_term : 4 * ε_den * (e_stretched (k + 1) / (M₀ + 2)) ≤ e_stretched (k + 1) := by
    have h1 : (M₀ + 2) * (e_stretched (k + 1) / (M₀ + 2)) ≤ e_stretched (k + 1) :=
      Nat.mul_div_le _ _
    have h2 : 4 * ε_den ≤ M₀ + 2 := by omega
    exact le_trans (Nat.mul_le_mul_right _ h2) h1
  have hterm3_eps : 4 * ε_den * ((k + 1) * 2 ^ (blockIdx (k + 1))) < e_stretched k := by
    have h1 : 4 * ε_den ≤ m := by omega
    have h2 : (k + 1) * 2 ^ (blockIdx (k + 1)) ≤ (m + 2) ^ 4 * 2 ^ (m + 1) := by
      have ha : k + 1 ≤ (m + 2) ^ 4 := by
        have : (m + 1) ^ 4 ≤ (m + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        omega
      have hb : 2 ^ (blockIdx (k + 1)) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) hidx1_le
      exact Nat.mul_le_mul ha hb
    have hpow5 : m * (m + 2) ^ 4 < 2 ^ (5 * m) := by
      have hlin1 : m < 2 ^ m := Nat.lt_two_pow_self
      have hlin2 : m + 2 < 2 ^ m := add_two_lt_two_pow (by omega)
      calc m * (m + 2) ^ 4 < 2 ^ m * (2 ^ m) ^ 4 :=
            Nat.mul_lt_mul_of_lt_of_lt hlin1 (Nat.pow_lt_pow_left hlin2 (by omega))
        _ = 2 ^ (5 * m) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hexp : 5 * m + (m + 1) ≤ (m - 1) ^ 2 := by
      have hsub : (m - 1) ^ 2 + 2 * m = m ^ 2 + 1 := by
        have h1 : m - 1 + 1 = m := by omega
        nlinarith
      nlinarith
    calc 4 * ε_den * ((k + 1) * 2 ^ (blockIdx (k + 1)))
        ≤ m * ((m + 2) ^ 4 * 2 ^ (m + 1)) := Nat.mul_le_mul h1 h2
      _ = (m * (m + 2) ^ 4) * 2 ^ (m + 1) := by ring
      _ < 2 ^ (5 * m) * 2 ^ (m + 1) := Nat.mul_lt_mul_of_pos_right hpow5 (by positivity)
      _ = 2 ^ (5 * m + (m + 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((m - 1) ^ 2) := Nat.pow_le_pow_right (by omega) hexp
      _ ≤ e_stretched k := he_ge
  have hcomb : 4 * ε_den * (e_stretched (k + 1) - e_stretched k) <
      2 * e_stretched k + e_stretched (k + 1) := by
    have hmul := Nat.mul_le_mul_left (4 * ε_den) hd_ub
    rw [mul_add, mul_add] at hmul
    dsimp only [C₀] at hC0_le
    omega
  have he_le : e_stretched k ≤ e_stretched (k + 1) :=
    le_of_lt (e_stretched_strictMono (Nat.lt_succ_self k))
  have hmul_sub : 4 * ε_den * (e_stretched (k + 1) - e_stretched k) =
      4 * ε_den * e_stretched (k + 1) - 4 * ε_den * e_stretched k :=
    Nat.mul_sub_left_distrib _ _ _
  rw [hmul_sub] at hcomb
  have hbound : (4 * ε_den - 1) * e_stretched (k + 1) < (4 * ε_den + 2) * e_stretched k := by
    have hge : 4 * ε_den * e_stretched k ≤ 4 * ε_den * e_stretched (k + 1) :=
      Nat.mul_le_mul_left _ he_le
    have hexp1 : (4 * ε_den + 2) * e_stretched k = 4 * ε_den * e_stretched k + 2 * e_stretched k := by
      ring
    have h2 : (4 * ε_den - 1) * e_stretched (k + 1) + e_stretched (k + 1) =
        4 * ε_den * e_stretched (k + 1) := by
      have : 4 * ε_den - 1 + 1 = 4 * ε_den := by omega
      calc (4 * ε_den - 1) * e_stretched (k + 1) + e_stretched (k + 1)
          = (4 * ε_den - 1 + 1) * e_stretched (k + 1) := by ring
        _ = 4 * ε_den * e_stretched (k + 1) := by rw [this]
    omega
  -- Since (4*ε_den - 1) * (ε_den + 1) = 4*ε_den^2 + 3*ε_den - 1 ≥ 4*ε_den^2 + 2*ε_den = ε_den * (4*ε_den + 2):
  have hcross : (4 * ε_den - 1) * (ε_den * e_stretched (k + 1)) <
      (4 * ε_den - 1) * ((ε_den + ε_num) * e_stretched k) := by
    have h1 : ε_den * ((4 * ε_den - 1) * e_stretched (k + 1)) <
        ε_den * ((4 * ε_den + 2) * e_stretched k) :=
      Nat.mul_lt_mul_of_pos_left hbound hden
    have h2 : ε_den * (4 * ε_den + 2) ≤ (4 * ε_den - 1) * (ε_den + 1) := by
      have hsub : 4 * ε_den - 1 + 1 = 4 * ε_den := by omega
      nlinarith
    have h3 : (4 * ε_den - 1) * (ε_den + 1) ≤ (4 * ε_den - 1) * (ε_den + ε_num) :=
      Nat.mul_le_mul_left _ (by omega)
    calc (4 * ε_den - 1) * (ε_den * e_stretched (k + 1))
        = ε_den * ((4 * ε_den - 1) * e_stretched (k + 1)) := by ring
      _ < ε_den * ((4 * ε_den + 2) * e_stretched k) := h1
      _ = (ε_den * (4 * ε_den + 2)) * e_stretched k := by ring
      _ ≤ ((4 * ε_den - 1) * (ε_den + ε_num)) * e_stretched k :=
          Nat.mul_le_mul_right _ (le_trans h2 h3)
      _ = (4 * ε_den - 1) * ((ε_den + ε_num) * e_stretched k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hcross

/-! ## Section 5: Complete Internal Discharge of `hgrow` & Unconditional Irrationality Theorem (ZERO `hgrow`!) -/

/-- Discrete intermediate-value lemma for any `StrictMono` sequence `e : ℕ → ℕ`:
if `e a ≤ A`, `B ≤ e b`, and every step in `[a, b)` has size `≤ B - A`, then some `j ∈ [a, b]`
hits `[A, B]`. -/
private lemma discrete_ivt {e : ℕ → ℕ} {a b A B : ℕ}
    (hab : a ≤ b) (hA : e a ≤ A) (hB : B ≤ e b) (hAB : A ≤ B)
    (hstep : ∀ j, a ≤ j → j < b → e (j + 1) - e j ≤ B - A) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ A ≤ e j ∧ e j ≤ B := by
  have hex : ∃ t, A ≤ e (a + t) := ⟨b - a, by rw [Nat.add_sub_cancel' hab]; omega⟩
  let t₀ := Nat.find hex
  have ht₀ : A ≤ e (a + t₀) := Nat.find_spec hex
  have ht₀_le : t₀ ≤ b - a := Nat.find_min' hex (by rw [Nat.add_sub_cancel' hab]; omega)
  refine ⟨a + t₀, Nat.le_add_right a t₀, by omega, ht₀, ?_⟩
  cases ht_eq : t₀ with
  | zero =>
    simp only [Nat.add_zero] at ht₀ ⊢
    omega
  | succ r =>
    have hlt_find : r < Nat.find hex := by
      change r < t₀
      omega
    have hprev : ¬ (A ≤ e (a + r)) := Nat.find_min hex hlt_find
    have hlt_b : a + r < b := by omega
    have hs := hstep (a + r) (Nat.le_add_right a r) hlt_b
    rw [show a + (r + 1) = (a + r) + 1 by omega]
    omega

/-- Auxiliary exponential-beats-quartic bound for `m ≥ 25`: `32 * m^4 + 56 < 2 ^ m`. -/
private lemma quartic_lt_two_pow {m : ℕ} (hm : 25 ≤ m) :
    32 * m ^ 4 + 56 < 2 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction r with
  | zero => norm_num
  | succ r ih =>
    set n := 25 + r
    have hn : 25 ≤ n := by omega
    have h2 : 25 * n ≤ n ^ 2 := by nlinarith
    have h3 : 25 * n ^ 2 ≤ n ^ 3 := by nlinarith
    have h4 : 25 * n ^ 3 ≤ n ^ 4 := by nlinarith
    have h1 : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
      have hexp : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
      omega
    have hstep : 32 * (n + 1) ^ 4 + 56 ≤ 2 * (32 * n ^ 4 + 56) := by omega
    have hrew : 25 + (r + 1) = n + 1 := by omega
    rw [hrew, pow_succ' 2 n]
    omega

private lemma succ_sq_lt_two_pow {t : ℕ} (ht : 10 ≤ t) : (t + 1) ^ 2 < 2 ^ t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction r with
  | zero => norm_num
  | succ r ih =>
    set n := 10 + r
    have hn : 10 ≤ n := by omega
    have h1 : (n + 1 + 1) ^ 2 ≤ 2 * (n + 1) ^ 2 := by nlinarith
    have hrew : 10 + (r + 1) = n + 1 := by omega
    rw [hrew, pow_succ' 2 n]
    omega

/-- Auxiliary exponential-beats-degree-9-polynomial bound:
for every `A : ℕ`, there exists `V₀ : ℕ` such that for all `V ≥ V₀`,
`(A * (V + 1) * (2 * (V + 1) + 1) ^ 7) ^ 17 < 2 ^ (44 * V / 1000)`. -/
private lemma poly_lt_two_pow_linear (A : ℕ) :
    ∃ V₀ : ℕ, ∀ V ≥ V₀,
      (A * (V + 1) * (2 * (V + 1) + 1) ^ 7) ^ 17 < 2 ^ (44 * V / 1000) := by
  let B : ℕ := (A + 1) * 4 ^ 8
  let T₀ : ℕ := 2 * (40001 * B + 100)
  refine ⟨40000 * T₀, ?_⟩
  intro V hV
  set t : ℕ := V / 40000
  have ht_ge : T₀ ≤ t := by
    dsimp only [t]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 40000)).mpr (by rw [mul_comm]; exact hV)
  have hV_le : V + 1 ≤ 40000 * (t + 1) := by
    have h := Nat.div_add_mod V 40000
    have hm := Nat.mod_lt V (by decide : 0 < 40000)
    dsimp only [t]
    linarith
  have hexp_le : 136 * t ≤ 44 * V / 1000 := by
    have h1 : 40000 * t ≤ V := Nat.mul_div_le V 40000
    have h2 : 136 * t * 1000 ≤ 44 * V := by linarith
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr h2
  have hsq_lt : (t + 1) ^ 2 < 2 ^ t := succ_sq_lt_two_pow (by omega)
  have hB_lt : 40000 * B < t + 1 := by omega
  have hBV_lt : B * (V + 1) < 2 ^ t := by
    calc B * (V + 1) ≤ B * (40000 * (t + 1)) := Nat.mul_le_mul_left B hV_le
      _ = (40000 * B) * (t + 1) := by ring
      _ < (t + 1) * (t + 1) := Nat.mul_lt_mul_of_pos_right hB_lt (by omega)
      _ = (t + 1) ^ 2 := by ring
      _ < 2 ^ t := hsq_lt
  have hbase_le : A * (V + 1) * (2 * (V + 1) + 1) ^ 7 ≤ (B * (V + 1)) ^ 8 := by
    have h2v : 2 * (V + 1) + 1 ≤ 4 * (V + 1) := by omega
    have h7 : (2 * (V + 1) + 1) ^ 7 ≤ (4 * (V + 1)) ^ 7 := Nat.pow_le_pow_left h2v 7
    have hA : A ≤ A + 1 := Nat.le_succ A
    have hBpow : B ≤ B ^ 8 := Nat.le_self_pow (by omega) B
    calc A * (V + 1) * (2 * (V + 1) + 1) ^ 7
        ≤ (A + 1) * (V + 1) * (4 * (V + 1)) ^ 7 := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hA) h7
      _ = (A + 1) * 4 ^ 7 * (V + 1) ^ 8 := by ring
      _ ≤ (A + 1) * 4 ^ 8 * (V + 1) ^ 8 := by
          have : 4 ^ 7 ≤ 4 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      _ = B * (V + 1) ^ 8 := rfl
      _ ≤ B ^ 8 * (V + 1) ^ 8 := Nat.mul_le_mul_right _ hBpow
      _ = (B * (V + 1)) ^ 8 := (mul_pow B (V + 1) 8).symm
  calc (A * (V + 1) * (2 * (V + 1) + 1) ^ 7) ^ 17
      ≤ ((B * (V + 1)) ^ 8) ^ 17 := Nat.pow_le_pow_left hbase_le 17
    _ = (B * (V + 1)) ^ 136 := by rw [← pow_mul]
    _ < (2 ^ t) ^ 136 := Nat.pow_lt_pow_left hBV_lt (by omega)
    _ = 2 ^ (136 * t) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (44 * V / 1000) := Nat.pow_le_pow_right (by omega) hexp_le

/-- **Complete Internal Discharge of `hgrow` for `e_stretched` (ZERO Unproven Hypotheses!)**:
Constructs, for every `C : ℕ`, a concrete `GroupedL1Annihilator e_stretched` witness `W` with
`C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k < 2 ^ W.V_min` by running:
1. Section 1 (`nat_bin_shift_injection_step` + `discrete_telescoping_volume_surplus`, `q/p = 4/3`, `θ = 7/8`),
2. Section 2 (`siegel_poly_height_theta_seven_eighths_exists`, `B = (2 * (V_k + 1) + 1)^7`),
3. Automatic `2^m`-spaced 2-adic tail non-vanishing (`remCoeff e_stretched S c V_min ≠ 0`,
   `2^m ∣ V_min`, `(remCoeff).natAbs < 2^(2^m)`). -/
theorem e_stretched_discharges_annihilator :
    ∀ C : ℕ, ∃ W : GroupedL1Annihilator e_stretched,
      C * (∑ s ∈ W.S, (W.c s).natAbs) * 3 ^ W.D_k < 2 ^ W.V_min := by
  intro C
  -- Obtain threshold where e_stretched(j+1) - e_stretched(j) ≤ e_stretched(j) / 200
  obtain ⟨K_ratio, hK_ratio⟩ := e_stretched_ratio_tendsto_one 1 200 (by omega) (by omega)
  -- Obtain threshold where (C * (V+1) * (2*(V+1)+1)^7)^17 < 2^(44*V/1000)
  obtain ⟨V_dom, hV_dom⟩ := poly_lt_two_pow_linear C
  -- Choose block index m large enough for all bounds simultaneously
  let m : ℕ := max 25 (max K_ratio (V_dom + 1000))
  have hm25 : 25 ≤ m := le_max_left _ _
  have hmK : K_ratio ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmV : V_dom + 1000 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  let j_min : ℕ := m ^ 4
  let k_m : ℕ := m ^ 4 + 7 * (m + 2)
  have hk_m_lt : k_m < (m + 1) ^ 4 := by
    dsimp only [k_m]
    have h1 : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
    nlinarith
  have hj_min_pos : 1 ≤ j_min := by dsimp only [j_min]; nlinarith
  let V_k : ℕ := e_stretched k_m
  let D_k : ℕ := 628 * V_k / 1000
  let M : ℕ := 2 ^ m
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  -- Key properties of V_k, D_k, e_stretched j_min:
  have hVk_ge_128 : 128 * e_stretched j_min ≤ V_k := by
    have h := e_stretched_block_pow2 (m := m) (a := j_min) le_rfl 7 (le_of_lt hk_m_lt)
    simpa [V_k, k_m, j_min] using h
  have hVk_ge_m : V_dom + 1000 ≤ V_k := by
    have h1 : k_m ≤ V_k := strictMono_id_le e_stretched_strictMono k_m
    have h2 : m ≤ k_m := by dsimp only [k_m]; nlinarith
    omega
  have he_jmin_le : 100 * e_stretched j_min ≤ V_k := by omega
  have hDV : D_k ≤ V_k := by dsimp only [D_k]; omega
  let D_k' : ℕ := D_k - e_stretched j_min
  have hDk'_add : D_k' + e_stretched j_min = D_k := by
    dsimp only [D_k', D_k]; omega
  -- Divisibility: ∀ j ≥ j_min, M ∣ e_stretched j
  have hM_dvd_e : ∀ j, j_min ≤ j → M ∣ e_stretched j := by
    intro j hj
    exact e_stretched_dvd_block m j hj (by omega)
  -- Small step size on [j_min, k_m): e(j+1) - e(j) ≤ V_k / 200
  have hstep_small : ∀ j, j_min ≤ j → j < k_m → e_stretched (j + 1) - e_stretched j ≤ V_k / 200 := by
    intro j hj hj_lt
    have hjK : K_ratio ≤ j := by
      have : m ≤ j_min := by dsimp only [j_min]; nlinarith
      omega
    have hr := hK_ratio j hjK
    have hej_le : e_stretched j ≤ V_k := e_stretched_strictMono.monotone (le_of_lt hj_lt)
    omega
  -- Define recursive finset sequences S P : ℕ → Finset ℕ
  let P_of : Finset ℕ → Finset ℕ := fun S_cur =>
    (S_cur.biUnion (fun s => (Finset.range (V_k + 1)).image (fun j => s + e_stretched j))).filter
      (fun n => D_k < n ∧ n ≤ V_k)
  let S_seq : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) ({0} : Finset ℕ) (fun _ S_cur =>
    S_cur ∪ (((P_of S_cur).biUnion (fun x =>
      (Finset.range (V_k + 1)).image (fun j => x - e_stretched j))).filter
        (fun t => t ≤ D_k' ∧ M ∣ t)))
  let P_seq : ℕ → Finset ℕ := fun K => P_of (S_seq K)
  -- Invariant: ∀ K, 0 ∈ S_seq K ∧ (∀ s ∈ S_seq K, s ≤ D_k' ∧ M ∣ s)
  have hS0_eq : S_seq 0 = {0} := rfl
  have hS_inv : ∀ K, 0 ∈ S_seq K ∧ (∀ s ∈ S_seq K, s ≤ D_k' ∧ M ∣ s) := by
    intro K
    induction K with
    | zero =>
      rw [hS0_eq]
      refine ⟨Finset.mem_singleton_self 0, ?_⟩
      intro s hs
      rw [Finset.mem_singleton] at hs
      subst hs
      exact ⟨Nat.zero_le _, dvd_zero M⟩
    | succ K ih =>
      constructor
      · exact Finset.mem_union_left _ ih.1
      · intro s hs
        change s ∈ S_seq K ∪ (((P_of (S_seq K)).biUnion (fun x =>
          (Finset.range (V_k + 1)).image (fun j => x - e_stretched j))).filter
            (fun t => t ≤ D_k' ∧ M ∣ t)) at hs
        simp only [Finset.mem_union, Finset.mem_filter] at hs
        rcases hs with h1 | ⟨_, h2, h3⟩
        · exact ih.2 s h1
        · exact ⟨h2, h3⟩
  -- Every x ∈ P_seq K is divisible by M (since s ≤ D_k' implies e j > e j_min, hence j > j_min, hence M ∣ e j)
  have hP_dvd : ∀ K, ∀ x ∈ P_seq K, M ∣ x := by
    intro K x hx
    simp only [P_seq, P_of, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range] at hx
    obtain ⟨⟨s, hs, j, _, hsj⟩, hx_gt, _⟩ := hx
    obtain ⟨hs_le, hs_dvd⟩ := (hS_inv K).2 s hs
    have hej_gt : e_stretched j_min < e_stretched j := by omega
    have hj_ge : j_min ≤ j := by
      by_contra hlt
      push Not at hlt
      have : e_stretched j ≤ e_stretched j_min := e_stretched_strictMono.monotone (le_of_lt hlt)
      omega
    have hej_dvd : M ∣ e_stretched j := hM_dvd_e j hj_ge
    rw [← hsj]
    exact dvd_add hs_dvd hej_dvd
  -- Growth step via Section 1: ∀ K, 4 * (P_seq K).card ≤ 3 * (S_seq (K + 1)).card
  let W_bin : ℕ := V_k / 8
  have h3W_cov : V_k ≤ D_k + 3 * W_bin := by
    dsimp only [D_k, W_bin]; omega
  -- For each bin b : Fin 3 and each slot r : Fin 4, pick a shift index j_{b, r} ∈ [j_min, k_m]
  have hshifts_exist : ∀ b : Fin 3, ∃ sh : Fin 4 → ℕ,
      (∀ r : Fin 4, ∃ j, j_min ≤ j ∧ j ≤ k_m ∧ sh r = e_stretched j ∧
        (b.val + 1) * W_bin + e_stretched j_min ≤ sh r ∧
        sh r ≤ D_k + b.val * W_bin) ∧
      (∀ r₁ r₂ : Fin 4, r₁.val < r₂.val → sh r₁ + W_bin < sh r₂) := by
    intro b
    let L_b : ℕ := (b.val + 1) * W_bin + e_stretched j_min
    have hslot : ∀ r : Fin 4, ∃ j, j_min ≤ j ∧ j ≤ k_m ∧
        L_b + r.val * (150 * V_k / 1000) ≤ e_stretched j ∧
        e_stretched j ≤ L_b + r.val * (150 * V_k / 1000) + 20 * V_k / 1000 := by
      intro r
      let A := L_b + r.val * (150 * V_k / 1000)
      let B := A + 20 * V_k / 1000
      have hA_ge : e_stretched j_min ≤ A := by dsimp only [A, L_b]; omega
      have hB_le : B ≤ V_k := by
        have hb_mul : (b.val + 1) * W_bin ≤ 3 * W_bin :=
          Nat.mul_le_mul_right W_bin (by omega)
        have hr_mul : r.val * (150 * V_k / 1000) ≤ 3 * (150 * V_k / 1000) :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only [B, A, L_b]
        have hW : W_bin = V_k / 8 := rfl
        omega
      have hgap_ge : V_k / 200 ≤ B - A := by
        have hsub : B - A = 20 * V_k / 1000 := Nat.add_sub_cancel_left A _
        omega
      exact discrete_ivt (by dsimp only [j_min, k_m]; omega)
        hA_ge hB_le (Nat.le_add_right A _)
        (fun j hj1 hj2 => le_trans (hstep_small j hj1 hj2) hgap_ge)
    choose j_fn hj_lo hj_hi hA_fn hB_fn using hslot
    refine ⟨fun r => e_stretched (j_fn r), ?_, ?_⟩
    · intro r
      refine ⟨j_fn r, hj_lo r, hj_hi r, rfl, ?_, ?_⟩
      · have h1 := hA_fn r
        dsimp only [L_b] at h1
        exact le_trans (Nat.le_add_right _ _) h1
      · have h2 := hB_fn r
        have hLb_eq : (b.val + 1) * W_bin = b.val * W_bin + W_bin := by ring
        have hr_mul : r.val * (150 * V_k / 1000) ≤ 3 * (150 * V_k / 1000) :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only [L_b] at h2
        rw [hLb_eq] at h2
        have hW : W_bin = V_k / 8 := rfl
        have hD : D_k = 628 * V_k / 1000 := rfl
        dsimp only
        omega
    · intro r₁ r₂ hlt
      have h1 := hB_fn r₁
      have h2 := hA_fn r₂
      have hdiff : (r₁.val + 1) * (150 * V_k / 1000) ≤ r₂.val * (150 * V_k / 1000) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at hdiff
      have hW : W_bin = V_k / 8 := rfl
      dsimp only
      omega
  choose sh_fn hsh_prop hsh_sep using hshifts_exist
  have hstep_card : ∀ K : ℕ, 4 * (P_seq K).card ≤ 3 * (S_seq (K + 1)).card := by
    intro K
    let J : Fin 3 → Finset ℕ := fun b =>
      (P_seq K).filter (fun x => D_k + b.val * W_bin < x ∧ x ≤ D_k + (b.val + 1) * W_bin)
    refine nat_bin_shift_injection_step (J := J) (sh := sh_fn) ?_ ?_ ?_ ?_
    · intro x hx
      have hx_ioc : D_k < x ∧ x ≤ V_k := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      by_cases h0 : x ≤ D_k + W_bin
      · exact ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨hx, by simp; omega⟩⟩
      · by_cases h1 : x ≤ D_k + 2 * W_bin
        · exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨hx, by simp; omega⟩⟩
        · exact ⟨⟨2, by omega⟩, Finset.mem_filter.mpr ⟨hx, by simp; omega⟩⟩
    · intro b r x hx
      simp only [J, Finset.mem_filter] at hx
      obtain ⟨_, _, _, _, _, hsh_hi⟩ := hsh_prop b r
      omega
    · intro b r y hy
      simp only [Finset.mem_image, J, Finset.mem_filter] at hy
      obtain ⟨x, ⟨hxP, hx_lo, hx_hi⟩, rfl⟩ := hy
      obtain ⟨j, hj_lo, hj_hi, hsh_eq, hsh_lo, hsh_hi⟩ := hsh_prop b r
      change x - sh_fn b r ∈ S_seq K ∪ (((P_of (S_seq K)).biUnion (fun x =>
        (Finset.range (V_k + 1)).image (fun j => x - e_stretched j))).filter
          (fun t => t ≤ D_k' ∧ M ∣ t))
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_range]
      right
      have hM_x : M ∣ x := hP_dvd K x hxP
      have hM_sh : M ∣ sh_fn b r := by rw [hsh_eq]; exact hM_dvd_e j hj_lo
      have hM_sub : M ∣ x - sh_fn b r := Nat.dvd_sub hM_x hM_sh
      have hle_Dk' : x - sh_fn b r ≤ D_k' := by omega
      have hj_lt : j < V_k + 1 := by
        have : j ≤ e_stretched j := strictMono_id_le e_stretched_strictMono j
        have : e_stretched j ≤ V_k := e_stretched_strictMono.monotone hj_hi
        omega
      exact ⟨⟨x, hxP, j, hj_lt, by rw [← hsh_eq]⟩, hle_Dk', hM_sub⟩
    · intro b r₁ r₂ hne
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      simp only [Finset.mem_image, J, Finset.mem_filter] at hy₁ hy₂
      obtain ⟨x₁, ⟨_, hx₁_lo, hx₁_hi⟩, hy₁_eq⟩ := hy₁
      obtain ⟨x₂, ⟨_, hx₂_lo, hx₂_hi⟩, hy₂_eq⟩ := hy₂
      obtain ⟨_, _, _, _, _, hsh₁_hi⟩ := hsh_prop b r₁
      obtain ⟨_, _, _, _, _, hsh₂_hi⟩ := hsh_prop b r₂
      have hwid : (b.val + 1) * W_bin = b.val * W_bin + W_bin := by ring
      rw [hwid] at hx₁_hi hx₂_hi
      have hval_ne : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hsep := hsh_sep b r₁ r₂ hlt
        omega
      · have hsep := hsh_sep b r₂ r₁ hgt
        omega
  -- Apply Section 1 discrete_telescoping_volume_surplus with K_max = 6 * (V_k + 1)
  let K_max : ℕ := 6 * (V_k + 1)
  have htop : (3 * 8) ^ K_max * (S_seq K_max).card < (4 * 7) ^ K_max := by
    have hS_card_le : (S_seq K_max).card ≤ V_k + 1 := by
      have hsub : S_seq K_max ⊆ Finset.range (D_k' + 1) := by
        intro s hs
        simp only [Finset.mem_range]
        have := ((hS_inv K_max).2 s hs).1
        omega
      calc (S_seq K_max).card ≤ (Finset.range (D_k' + 1)).card := Finset.card_le_card hsub
        _ = D_k' + 1 := Finset.card_range _
        _ ≤ V_k + 1 := by omega
    have h24_28 : 2 * 24 ^ 6 ≤ 28 ^ 6 := by norm_num
    have hpow_le : 2 ^ (V_k + 1) * (24 ^ 6) ^ (V_k + 1) ≤ (28 ^ 6) ^ (V_k + 1) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h24_28 (V_k + 1)
    have hlt2 : V_k + 1 < 2 ^ (V_k + 1) := Nat.lt_two_pow_self
    calc (3 * 8) ^ K_max * (S_seq K_max).card
        = 24 ^ (6 * (V_k + 1)) * (S_seq K_max).card := by rfl
      _ ≤ 24 ^ (6 * (V_k + 1)) * (V_k + 1) := Nat.mul_le_mul_left _ hS_card_le
      _ < 24 ^ (6 * (V_k + 1)) * 2 ^ (V_k + 1) := Nat.mul_lt_mul_of_pos_left hlt2 (by positivity)
      _ = 2 ^ (V_k + 1) * (24 ^ 6) ^ (V_k + 1) := by rw [pow_mul, mul_comm]
      _ ≤ (28 ^ 6) ^ (V_k + 1) := hpow_le
      _ = (4 * 7) ^ K_max := by rw [← pow_mul]
  have hS0_pos : 1 ≤ (S_seq 0).card := by simp [S_seq]
  obtain ⟨K_star, _, hsurp_lt⟩ :=
    discrete_telescoping_volume_surplus hS0_pos (fun K _ => hstep_card K) htop
  -- Section 2: Construct the Siegel kernel vector on S = S_seq K_star killing P = P_seq K_star
  let S : Finset ℕ := S_seq K_star
  let P : Finset ℕ := P_seq K_star
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, (hS_inv K_star).1⟩
  have hS_le_Vk : S.card ≤ V_k + 1 := by
    have hsub : S ⊆ Finset.range (D_k' + 1) := by
      intro s hs; simp only [Finset.mem_range]; have := ((hS_inv K_star).2 s hs).1; omega
    calc S.card ≤ (Finset.range (D_k' + 1)).card := Finset.card_le_card hsub
      _ = D_k' + 1 := Finset.card_range _
      _ ≤ V_k + 1 := by omega
  let eP : Fin P.card ≃ { n // n ∈ P } := P.equivFin.symm
  let eS : Fin S.card ≃ { s // s ∈ S } := S.equivFin.symm
  let M_mat : Fin P.card → Fin S.card → ℤ := fun i j =>
    ∑ r ∈ (Finset.range ((eP i).val + 1)).filter (fun r => (eS j).val + e_stretched r = (eP i).val),
      (-1 : ℤ) ^ r
  have hrow_L : ∀ i : Fin P.card, ∑ j : Fin S.card, (M_mat i j).natAbs ≤ V_k + 1 := by
    intro i
    have hentry : ∀ j : Fin S.card, (M_mat i j).natAbs ≤ 1 := by
      intro j
      set F := (Finset.range ((eP i).val + 1)).filter
        (fun r => (eS j).val + e_stretched r = (eP i).val)
      have hcard_le : F.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro r₁ hr₁ r₂ hr₂
        simp only [F, Finset.mem_filter] at hr₁ hr₂
        have heq : e_stretched r₁ = e_stretched r₂ := by omega
        exact e_stretched_strictMono.injective heq
      have habs_le : |(∑ r ∈ F, (-1 : ℤ) ^ r)| ≤ (F.card : ℤ) := by
        calc |(∑ r ∈ F, (-1 : ℤ) ^ r)|
            ≤ ∑ r ∈ F, |(-1 : ℤ) ^ r| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ _r ∈ F, (1 : ℤ) := by
              refine Finset.sum_congr rfl ?_
              intro r _
              rw [abs_pow, abs_neg, abs_one, one_pow]
          _ = (F.card : ℤ) := by simp
      rw [Int.abs_eq_natAbs] at habs_le
      have hnat : (M_mat i j).natAbs ≤ F.card := by exact_mod_cast habs_le
      omega
    calc ∑ j : Fin S.card, (M_mat i j).natAbs
        ≤ ∑ _j : Fin S.card, 1 := Finset.sum_le_sum (fun j _ => hentry j)
      _ = S.card := by simp
      _ ≤ V_k + 1 := hS_le_Vk
  obtain ⟨x_vec, ⟨j₀, hj₀_ne⟩, hx_bound, hx_ker⟩ :=
    siegel_poly_height_theta_seven_eighths_exists M_mat hS_pos (by omega : 1 ≤ V_k + 1)
      (le_of_lt hsurp_lt) hrow_L
  let c : ℕ → ℤ := fun s => ∑ j : Fin S.card, if (eS j).val = s then x_vec j else 0
  have hc_eval : ∀ j : Fin S.card, c (eS j).val = x_vec j := by
    intro j
    dsimp only [c]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      have hval_ne : (eS j').val ≠ (eS j).val := fun h => hne (eS.injective (Subtype.ext h))
      simp [hval_ne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hc_sum_bound : ∑ s ∈ S, (c s).natAbs ≤ (V_k + 1) * (2 * (V_k + 1) + 1) ^ 7 := by
    calc ∑ s ∈ S, (c s).natAbs
        ≤ ∑ _s ∈ S, (2 * (V_k + 1) + 1) ^ 7 := by
          refine Finset.sum_le_sum ?_
          intro s hs
          let j : Fin S.card := eS.symm ⟨s, hs⟩
          have hj_val : (eS j).val = s := by simp [j]
          rw [← hj_val, hc_eval j]
          exact hx_bound j
      _ = S.card * (2 * (V_k + 1) + 1) ^ 7 := by simp
      _ ≤ (V_k + 1) * (2 * (V_k + 1) + 1) ^ 7 := Nat.mul_le_mul_right _ hS_le_Vk
  -- Verify interior cancellation on Finset.Ioc D_k V_k
  have hcancel : ∀ n ∈ Finset.Ioc D_k V_k, remCoeff e_stretched S c n = 0 := by
    intro n hn
    by_cases hnP : n ∈ P
    · let i : Fin P.card := eP.symm ⟨n, hnP⟩
      have hi_val : (eP i).val = n := by simp [i]
      have hker := hx_ker i
      have hsum_eq : remCoeff e_stretched S c n = ∑ j : Fin S.card, M_mat i j * x_vec j := by
        unfold remCoeff
        refine Finset.sum_bij (fun s hs => eS.symm ⟨s, hs⟩) ?_ ?_ ?_ ?_
        · intro s _; exact Finset.mem_univ _
        · intro s₁ hs₁ s₂ hs₂ h
          have hsub : (⟨s₁, hs₁⟩ : { s // s ∈ S }) = ⟨s₂, hs₂⟩ := eS.symm.injective h
          exact congrArg Subtype.val hsub
        · intro j _
          exact ⟨(eS j).val, (eS j).property, eS.symm_apply_apply j⟩
        · intro s hs
          dsimp only [M_mat]
          simp only [hi_val, Equiv.apply_symm_apply]
          have hcs : c s = x_vec (eS.symm ⟨s, hs⟩) := by
            have h1 := hc_eval (eS.symm ⟨s, hs⟩)
            simpa using h1
          rw [hcs, Finset.sum_mul]
      rw [hsum_eq, hker]
    · unfold remCoeff
      refine Finset.sum_eq_zero ?_
      intro s hs
      refine Finset.sum_eq_zero ?_
      intro j hj
      exfalso
      simp only [Finset.mem_filter] at hj
      simp only [Finset.mem_Ioc] at hn
      apply hnP
      simp only [P, P_seq, P_of, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_range]
      have hje : j ≤ e_stretched j := strictMono_id_le e_stretched_strictMono j
      exact ⟨⟨s, hs, j, by omega, hj.2⟩, hn⟩
  -- Prove existence of a nonzero tail coefficient remCoeff e_stretched S c n for some n > V_k
  let s₀ : ℕ := (eS j₀).val
  have hs₀_mem : s₀ ∈ S := (eS j₀).property
  have hc_s₀_ne : c s₀ ≠ 0 := by
    dsimp only [s₀]
    rw [hc_eval j₀]
    exact hj₀_ne
  have htail_exists : ∃ n, V_k < n ∧ remCoeff e_stretched S c n ≠ 0 := by
    -- By strict convexity, e_stretched (r + 1) - e_stretched r ≥ r for all r
    have hdiff_ge : ∀ r : ℕ, r ≤ e_stretched (r + 1) - e_stretched r := by
      intro r
      induction r with
      | zero => omega
      | succ r ih =>
        have hconv := e_stretched_strictConvex r
        have hrew : r + 1 + 1 = r + 2 := by omega
        rw [hrew]
        omega
    let j_big : ℕ := V_k + D_k + 2
    refine ⟨s₀ + e_stretched j_big, ?_, ?_⟩
    · have hj_le : j_big ≤ e_stretched j_big := strictMono_id_le e_stretched_strictMono j_big
      omega
    · -- Show ONLY (s₀, j_big) satisfies s + e_stretched j = s₀ + e_stretched j_big for s ∈ S
      have hrem_eq : remCoeff e_stretched S c (s₀ + e_stretched j_big) = (-1 : ℤ) ^ j_big * c s₀ := by
        unfold remCoeff
        rw [Finset.sum_eq_single s₀]
        · have hfilt : (Finset.range (s₀ + e_stretched j_big + 1)).filter
              (fun j => s₀ + e_stretched j = s₀ + e_stretched j_big) = {j_big} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            constructor
            · intro ⟨_, hEq⟩
              exact e_stretched_strictMono.injective (by omega)
            · rintro rfl
              have := strictMono_id_le e_stretched_strictMono j_big
              exact ⟨by omega, rfl⟩
          rw [hfilt, Finset.sum_singleton]
        · intro s hs hne
          refine Finset.sum_eq_zero ?_
          intro j hj
          exfalso
          simp only [Finset.mem_filter] at hj
          have hs_le : s ≤ D_k := le_trans ((hS_inv K_star).2 s hs).1 (by omega)
          have hs₀_le : s₀ ≤ D_k := le_trans ((hS_inv K_star).2 s₀ hs₀_mem).1 (by omega)
          by_cases hj_eq : j = j_big
          · subst hj_eq; exact hne (by omega)
          · rcases lt_or_gt_of_ne hj_eq with hlt | hgt
            · have h1 : e_stretched j ≤ e_stretched (j_big - 1) :=
                e_stretched_strictMono.monotone (by omega)
              have h2 := hdiff_ge (j_big - 1)
              have hsub : j_big - 1 + 1 = j_big := by omega
              rw [hsub] at h2
              omega
            · have h1 : e_stretched (j_big + 1) ≤ e_stretched j :=
                e_stretched_strictMono.monotone (by omega)
              have h2 := hdiff_ge j_big
              omega
        · intro hnot; exact absurd hs₀_mem hnot
      rw [hrem_eq]
      exact mul_ne_zero (by positivity : (-1 : ℤ) ^ j_big ≠ 0) hc_s₀_ne
  -- Take V_min = Nat.find htail_exists
  let V_min : ℕ := Nat.find htail_exists
  have hVmin_spec : V_k < V_min ∧ remCoeff e_stretched S c V_min ≠ 0 := Nat.find_spec htail_exists
  -- Every n > V_k with remCoeff e_stretched S c n ≠ 0 is divisible by M
  have htail_dvd : ∀ n, V_k < n → remCoeff e_stretched S c n ≠ 0 → M ∣ n := by
    intro n hn hne
    by_contra hndiv
    apply hne
    unfold remCoeff
    refine Finset.sum_eq_zero ?_
    intro s hs
    refine Finset.sum_eq_zero ?_
    intro j hj
    exfalso
    simp only [Finset.mem_filter] at hj
    obtain ⟨hs_le, hs_dvd⟩ := (hS_inv K_star).2 s hs
    have hej_gt : e_stretched j_min < e_stretched j := by omega
    have hj_ge : j_min ≤ j := by
      by_contra hlt
      push Not at hlt
      have : e_stretched j ≤ e_stretched j_min := e_stretched_strictMono.monotone (le_of_lt hlt)
      omega
    have hej_dvd : M ∣ e_stretched j := hM_dvd_e j hj_ge
    apply hndiv
    rw [← hj.2]
    exact dvd_add hs_dvd hej_dvd
  have hM_dvd_Vmin : M ∣ V_min := htail_dvd V_min hVmin_spec.1 hVmin_spec.2
  -- Bound |remCoeff e_stretched S c V_min| ≤ ∑ s ∈ S, |c s| < 2 ^ M
  have hlead_abs_le : (remCoeff e_stretched S c V_min).natAbs ≤ ∑ s ∈ S, (c s).natAbs := by
    have hint : |remCoeff e_stretched S c V_min| ≤ ∑ s ∈ S, ((c s).natAbs : ℤ) := by
      unfold remCoeff
      calc |∑ s ∈ S, ∑ j ∈ (Finset.range (V_min + 1)).filter (fun j => s + e_stretched j = V_min),
              (-1 : ℤ) ^ j * c s|
          ≤ ∑ s ∈ S, |∑ j ∈ (Finset.range (V_min + 1)).filter (fun j => s + e_stretched j = V_min),
              (-1 : ℤ) ^ j * c s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ S, ((c s).natAbs : ℤ) := by
            refine Finset.sum_le_sum ?_
            intro s _
            set F := (Finset.range (V_min + 1)).filter (fun j => s + e_stretched j = V_min)
            have hcard_le : F.card ≤ 1 := by
              refine Finset.card_le_one.mpr ?_
              intro j₁ hj₁ j₂ hj₂
              simp only [F, Finset.mem_filter] at hj₁ hj₂
              exact e_stretched_strictMono.injective (by omega)
            calc |∑ j ∈ F, (-1 : ℤ) ^ j * c s|
                ≤ ∑ j ∈ F, |(-1 : ℤ) ^ j * c s| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ _j ∈ F, ((c s).natAbs : ℤ) := by
                  refine Finset.sum_congr rfl ?_
                  intro j _
                  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Int.abs_eq_natAbs]
              _ = (F.card : ℤ) * ((c s).natAbs : ℤ) := by simp
              _ ≤ 1 * ((c s).natAbs : ℤ) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
              _ = ((c s).natAbs : ℤ) := one_mul _
    rw [Int.abs_eq_natAbs] at hint
    exact_mod_cast hint
  have hsum_lt_2M : (V_k + 1) * (2 * (V_k + 1) + 1) ^ 7 < 2 ^ M := by
    have hkm_le : k_m ≤ 2 * m ^ 4 := by
      dsimp only [k_m]
      have h2 : 25 * m ≤ m ^ 2 := by nlinarith
      have h3 : 25 * m ^ 2 ≤ m ^ 3 := by nlinarith
      have h4 : 25 * m ^ 3 ≤ m ^ 4 := by nlinarith
      omega
    have hVk_ub : V_k ≤ 16 * 3 ^ (2 * m ^ 4) :=
      le_trans (e_stretched_upper_exp k_m) (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) hkm_le))
    have h3_lt_4 : 3 ^ (2 * m ^ 4) ≤ 2 ^ (4 * m ^ 4) := by
      calc 3 ^ (2 * m ^ 4) ≤ 4 ^ (2 * m ^ 4) := Nat.pow_le_pow_left (by omega) _
        _ = (2 ^ 2) ^ (2 * m ^ 4) := by norm_num
        _ = 2 ^ (4 * m ^ 4) := by rw [← pow_mul]; congr 1; ring
    have hVk1_lt : 4 * (V_k + 1) ≤ 2 ^ (4 * m ^ 4 + 7) := by
      have : 2 ^ 7 = 128 := by norm_num
      rw [pow_add, this]
      have hpos : 0 < 2 ^ (4 * m ^ 4) := by positivity
      omega
    have hprod_le : (V_k + 1) * (2 * (V_k + 1) + 1) ^ 7 ≤ (4 * (V_k + 1)) ^ 8 := by
      have h1 : 2 * (V_k + 1) + 1 ≤ 4 * (V_k + 1) := by omega
      have h2 : V_k + 1 ≤ 4 * (V_k + 1) := by omega
      calc (V_k + 1) * (2 * (V_k + 1) + 1) ^ 7
          ≤ (4 * (V_k + 1)) * (4 * (V_k + 1)) ^ 7 :=
            Nat.mul_le_mul h2 (Nat.pow_le_pow_left h1 7)
        _ = (4 * (V_k + 1)) ^ 8 := (pow_succ' _ 7).symm
    have h8_le : (4 * (V_k + 1)) ^ 8 ≤ 2 ^ (32 * m ^ 4 + 56) := by
      calc (4 * (V_k + 1)) ^ 8 ≤ (2 ^ (4 * m ^ 4 + 7)) ^ 8 := Nat.pow_le_pow_left hVk1_lt 8
        _ = 2 ^ (32 * m ^ 4 + 56) := by rw [← pow_mul]; congr 1; ring
    have hexp_lt : 32 * m ^ 4 + 56 < M := quartic_lt_two_pow hm25
    calc (V_k + 1) * (2 * (V_k + 1) + 1) ^ 7
        ≤ (4 * (V_k + 1)) ^ 8 := hprod_le
      _ ≤ 2 ^ (32 * m ^ 4 + 56) := h8_le
      _ < 2 ^ M := Nat.pow_lt_pow_right (by omega) hexp_lt
  -- Package the GroupedL1Annihilator e_stretched witness
  let W : GroupedL1Annihilator e_stretched :=
    { D_k := D_k
      V_k := V_k
      V_min := V_min
      gap := M
      S := S
      c := c
      hS_le := fun s hs => le_trans ((hS_inv K_star).2 s hs).1 (by omega)
      hDV := hDV
      hVmin_gt := hVmin_spec.1
      hcancel := hcancel
      hlead_ne := hVmin_spec.2
      hgap_gt := lt_of_le_of_lt (le_trans hlead_abs_le hc_sum_bound) hsum_lt_2M
      htail_zero := by
        intro n hlo hhi hne
        by_cases hlt : n < V_min
        · by_contra hnz
          exact Nat.find_min htail_exists hlt ⟨hlo, hnz⟩
        · by_contra hnz
          have hMn : M ∣ n := htail_dvd n hlo hnz
          obtain ⟨a, ha⟩ := hM_dvd_Vmin
          obtain ⟨b, hb⟩ := hMn
          have hab : a < b := by
            by_contra hge
            push Not at hge
            have : M * b ≤ M * a := Nat.mul_le_mul_left M hge
            omega
          have hge_add : V_min + M ≤ n := by
            rw [ha, hb]
            have : M * (a + 1) ≤ M * b := Nat.mul_le_mul_left M (by omega)
            linarith
          omega }
  refine ⟨W, ?_⟩
  -- Final Archimedean domination: C * (∑ |c s|) * 3^D_k < 2^V_k < 2^V_min
  have h3pow17 : (3 ^ D_k) ^ 17 * 2 ^ (44 * V_k / 1000) ≤ (2 ^ V_k) ^ 17 := by
    have h3_2 : 3 ^ 17 ≤ 2 ^ 27 := by norm_num
    have h1 : (3 ^ D_k) ^ 17 ≤ 2 ^ (27 * D_k) := by
      calc (3 ^ D_k) ^ 17 = (3 ^ 17) ^ D_k := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (2 ^ 27) ^ D_k := Nat.pow_le_pow_left h3_2 D_k
        _ = 2 ^ (27 * D_k) := by rw [← pow_mul]
    have hexp : 27 * D_k + 44 * V_k / 1000 ≤ 17 * V_k := by
      have hD : 1000 * D_k ≤ 628 * V_k := Nat.mul_div_le (628 * V_k) 1000
      have h44 : 1000 * (44 * V_k / 1000) ≤ 44 * V_k := Nat.mul_div_le (44 * V_k) 1000
      omega
    calc (3 ^ D_k) ^ 17 * 2 ^ (44 * V_k / 1000)
        ≤ 2 ^ (27 * D_k) * 2 ^ (44 * V_k / 1000) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (27 * D_k + 44 * V_k / 1000) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (17 * V_k) := Nat.pow_le_pow_right (by omega) hexp
      _ = (2 ^ V_k) ^ 17 := by rw [← pow_mul, mul_comm]
  have hdom := hV_dom V_k (by omega)
  have hpow17_lt : (C * (∑ s ∈ S, (c s).natAbs) * 3 ^ D_k) ^ 17 < (2 ^ V_k) ^ 17 := by
    have h1 : C * (∑ s ∈ S, (c s).natAbs) ≤ C * (V_k + 1) * (2 * (V_k + 1) + 1) ^ 7 := by
      calc C * (∑ s ∈ S, (c s).natAbs)
          ≤ C * ((V_k + 1) * (2 * (V_k + 1) + 1) ^ 7) := Nat.mul_le_mul_left C hc_sum_bound
        _ = C * (V_k + 1) * (2 * (V_k + 1) + 1) ^ 7 := by ring
    calc (C * (∑ s ∈ S, (c s).natAbs) * 3 ^ D_k) ^ 17
        = (C * (∑ s ∈ S, (c s).natAbs)) ^ 17 * (3 ^ D_k) ^ 17 := mul_pow _ _ 17
      _ ≤ (C * (V_k + 1) * (2 * (V_k + 1) + 1) ^ 7) ^ 17 * (3 ^ D_k) ^ 17 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 17)
      _ < 2 ^ (44 * V_k / 1000) * (3 ^ D_k) ^ 17 :=
          Nat.mul_lt_mul_of_pos_right hdom (by positivity)
      _ = (3 ^ D_k) ^ 17 * 2 ^ (44 * V_k / 1000) := mul_comm _ _
      _ ≤ (2 ^ V_k) ^ 17 := h3pow17
  have hlt_Vk : C * (∑ s ∈ S, (c s).natAbs) * 3 ^ D_k < 2 ^ V_k := by
    by_contra hge
    push Not at hge
    have : (2 ^ V_k) ^ 17 ≤ (C * (∑ s ∈ S, (c s).natAbs) * 3 ^ D_k) ^ 17 :=
      Nat.pow_le_pow_left hge 17
    omega
  have hVk_lt_Vmin : 2 ^ V_k < 2 ^ V_min := Nat.pow_lt_pow_right (by omega) hVmin_spec.1
  exact lt_trans hlt_Vk hVk_lt_Vmin

/-- **100% UNCONDITIONAL (ZERO-`hgrow`) Stretched-Exponential Irrationality Theorem Beyond
Schlickewei (1977)**:
For our explicit strictly convex stretched-exponential sequence `e_stretched` (with
`e_stretched(k + 1) / e_stretched(k) → 1`), NO rational number `p / q` (`Odd q`) is the 2-adic
value of `∑_{j ≥ 0} (-1)^j (2/3)^(e_stretched j)`. Zero `hgrow` hypothesis! -/
theorem e_stretched_unconditional_no_rational_value :
    ∀ (p : ℤ) (q : ℕ), Odd q → ¬ IsTwoAdicAltSeriesValue e_stretched p q :=
  grouped_l1_annihilator_no_rational_value e_stretched_strictMono e_stretched_discharges_annihilator

/-! ## Section 6: Standalone `{K, K + 1}` Gap-Word Bridge, Constructive Non-Vacuity Witness & Unconditional Orbit Exclusions (ZERO `hgrow`!) -/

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
    · intro n hn; simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂; dsimp only at h; omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range] at hi
      refine ⟨a + i, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Ico]; omega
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
  | zero => simp [hx0, hT0]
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
    | zero => simp [hx0, hT0]; ring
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

/-- **Exact Bridge from `{g₁, g₂}` Gap-Word `ℤ_{(2)}`-Rational Orbits to `IsTwoAdicAltSeriesValue`**. -/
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
    have hx1 : 1 ≤ x 1 := by have := hx_mono (Nat.zero_lt_one); omega
    have hTblk := block_T_formula (a := x 0) (b := x 1) (g := g 0)
      (by rcases hg 0 with h | h <;> omega) (hstep 0) (x 1 - x 0) le_rfl
    rw [hx0, Nat.sub_zero, Nat.zero_add, hT0, zero_add] at hTblk
    have hgm : μ ≤ g 0 := by
      dsimp only [μ]; rcases hg 0 with h | h
      · rw [h]; exact min_le_left _ _
      · rw [h]; exact min_le_right _ _
    have hle : g 0 ≤ x 1 * g 0 := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [e]; simp only [zero_add]; omega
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
    rw [hN2]; omega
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
          rw [hk1, hpow]; ring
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
    rw [← mul_assoc, hpow, ← hR_N, hP₁]; ring
  have hred_N1 :
      (3 : ℤ) ^ (e (N + 1)) * P₁ -
        (q : ℤ) * s_jump * (u_gap : ℤ) *
          (∑ j ∈ Finset.range (N + 1),
            (-1 : ℤ) ^ j * (2 : ℤ) ^ (e j) * (3 : ℤ) ^ (e (N + 1) - e j)) =
        (2 : ℤ) ^ (e (N + 1) - μ) * R_N1 := by
    apply mul_left_cancel₀ h2μ_ne
    have hpow : (2 : ℤ) ^ μ * (2 : ℤ) ^ (e (N + 1) - μ) = (2 : ℤ) ^ (e (N + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hμ_le_N1]
    rw [← mul_assoc, hpow, ← hR_N1, hP₁]; ring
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
  rw [hpow]; ring

/-- **Constructive `{K, K + 1}` Gap-Word Existence Witness for `K * (K + 1) * e_stretched`**:
For EVERY `K ≥ 1`, there explicitly exists an alternating `{K, K + 1}` gap word `(T, x, g, ε)`
whose switch sequence is `T (x (j + 1)) = K * (K + 1) * e_stretched j`, proving that the
unconditional `{K, K + 1}` orbit exclusion theorems below are 100% non-vacuous! -/
theorem e_stretched_KK1_witness_exists {K : ℕ} (hK : 1 ≤ K) :
    ∃ (T x g ε : ℕ → ℕ),
      T 0 = 0 ∧ x 0 = 0 ∧ StrictMono x ∧
      (∀ k, g k = K ∨ g k = K + 1) ∧
      (∀ k, g (k + 1) ≠ g k) ∧
      (∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k) ∧
      (∀ t, ε t = 0 ∨ ε t = 1) ∧
      (∀ t, ε t = 1 ↔ ∃ n, T n = t) ∧
      (∀ j, T (x (j + 1)) = K * (K + 1) * e_stretched j) := by
  let g : ℕ → ℕ := fun k => if k % 2 = 0 then K else K + 1
  let dx : ℕ → ℕ := fun j =>
    (if j % 2 = 0 then K + 1 else K) *
      (if j = 0 then e_stretched 0 else e_stretched j - e_stretched (j - 1))
  let x : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc + dx j)
  have hdx_pos : ∀ j, 1 ≤ dx j := by
    intro j
    dsimp only [dx]
    have h1 : 1 ≤ (if j % 2 = 0 then K + 1 else K) := by split_ifs <;> omega
    have h2 : 1 ≤ (if j = 0 then e_stretched 0 else e_stretched j - e_stretched (j - 1)) := by
      split_ifs with h0
      · have := e_stretched_pos 0; omega
      · have hlt := e_stretched_strictMono (show j - 1 < j by omega)
        omega
    exact Nat.mul_pos h1 h2
  have hx_mono : StrictMono x := by
    refine strictMono_nat_of_lt_succ ?_
    intro j
    have h := hdx_pos j
    change x j < x j + dx j
    omega
  have hx_block : ∀ n, ∃ k, x k ≤ n ∧ n < x (k + 1) := by
    intro n
    have hlt : n < x (n + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self n) (strictMono_id_le hx_mono (n + 1))
    have aux : ∀ K₀, n < x K₀ → ∃ k, x k ≤ n ∧ n < x (k + 1) := by
      intro K₀
      induction K₀ with
      | zero => intro h; change n < 0 at h; omega
      | succ m ih =>
        intro hm
        rcases le_or_gt (x m) n with hle | hgt
        · exact ⟨m, hle, hm⟩
        · exact ih hgt
    exact aux (n + 1) hlt
  let blk : ℕ → ℕ := fun n => Classical.choose (hx_block n)
  have hblk_unique : ∀ k n, x k ≤ n → n < x (k + 1) → blk n = k := by
    intro k n hlo hhi
    have hspec : x (blk n) ≤ n ∧ n < x (blk n + 1) := Classical.choose_spec (hx_block n)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : x (blk n + 1) ≤ x k := hx_mono.monotone (show blk n + 1 ≤ k by omega)
      omega
    · have : x (k + 1) ≤ x (blk n) := hx_mono.monotone (show k + 1 ≤ blk n by omega)
      omega
  let T : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun n acc => acc + g (blk n))
  have hT_step : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k := by
    intro k n hlo hhi
    change T n + g (blk n) - T n = g k
    rw [hblk_unique k n hlo hhi]
    omega
  have hT_mono : StrictMono T :=
    strictMono_T_of_blocks hK (by omega : 1 ≤ K + 1) rfl hx_mono
      (fun k => by dsimp only [g]; split_ifs <;> simp) hT_step
  let ε : ℕ → ℕ := fun (t : ℕ) =>
    if t ∈ (Finset.range (t + 1)).image T then 1 else 0
  refine ⟨T, x, g, ε, rfl, rfl, hx_mono, ?_, ?_, hT_step, ?_, ?_, ?_⟩
  · intro k; dsimp only [g]; split_ifs <;> simp
  · intro k; dsimp only [g]
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (k + 1) % 2 = 0 := by omega
      simp [h, h1]
  · intro t; dsimp only [ε]; split_ifs <;> simp
  · intro t
    dsimp only [ε]
    split_ifs with h
    · constructor
      · intro _
        simp only [Finset.mem_image, Finset.mem_range] at h
        obtain ⟨n, _, hn⟩ := h
        exact ⟨n, hn⟩
      · intro _; rfl
    · constructor
      · intro h0; simp at h0
      · intro ⟨n, hn⟩
        exfalso
        apply h
        simp only [Finset.mem_image, Finset.mem_range]
        have := strictMono_id_le hT_mono n
        exact ⟨n, by omega, hn⟩
  · intro j
    induction j with
    | zero =>
      have hblk := block_T_formula (T := T) (a := x 0) (b := x 1) (g := g 0)
        (by dsimp only [g]; simp; omega) (hT_step 0) (x 1 - x 0) le_rfl
      have hx0 : x 0 = 0 := rfl
      have hT0 : T 0 = 0 := rfl
      rw [hx0, Nat.sub_zero, Nat.zero_add, hT0, zero_add] at hblk
      rw [Nat.zero_add, hblk]
      have hx1 : x 1 = dx 0 := by simp [x]
      rw [hx1]
      dsimp only [dx, g]
      simp only [Nat.zero_mod, ↓reduceIte]
      ring
    | succ j ih =>
      have hx_le : x (j + 1) ≤ x (j + 2) := le_of_lt (hx_mono (Nat.lt_succ_self (j + 1)))
      have hg_pos : 1 ≤ g (j + 1) := by dsimp only [g]; split_ifs <;> omega
      have hblk := block_T_formula (T := T) (a := x (j + 1)) (b := x (j + 2)) (g := g (j + 1))
        hg_pos (hT_step (j + 1)) (x (j + 2) - x (j + 1)) le_rfl
      rw [Nat.add_sub_cancel' hx_le] at hblk
      rw [hblk, ih]
      have hdiff_x : x (j + 2) - x (j + 1) = dx (j + 1) := by
        change x (j + 1) + dx (j + 1) - x (j + 1) = dx (j + 1)
        omega
      rw [hdiff_x]
      have hmul_eq : dx (j + 1) * g (j + 1) =
          K * (K + 1) * (e_stretched (j + 1) - e_stretched j) := by
        dsimp only [dx, g]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        split_ifs <;> ring
      rw [hmul_eq, ← mul_add]
      have hmono : e_stretched j ≤ e_stretched (j + 1) :=
        le_of_lt (e_stretched_strictMono (Nat.lt_succ_self j))
      rw [Nat.add_sub_cancel' hmono]

/-- **100% UNCONDITIONAL (ZERO-`hgrow`) `{K, K + 1}` Gap-Word `ℤ_{(2)}`-Rational Orbit Exclusion**:
For EVERY `K ≥ 1`, EVERY `scale ≥ 1` (including `scale = K * (K + 1)`, constructively realized by
`e_stretched_KK1_witness_exists`), and EVERY odd denominator `q`, NO alternating `{K, K + 1}`
gap word with stretched-exponential switch sequence `T (x (j + 1)) = scale * e_stretched j`
admits a `ℤ_{(2)}`-rational `3/2`-orbit! Zero `hgrow` hypothesis! -/
theorem e_stretched_KK1_unconditional_no_rational_orbit
    {K scale q : ℕ} (hK : 1 ≤ K) (hscale : 1 ≤ scale) (hq : Odd q)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = K ∨ g k = K + 1)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hswitch : ∀ j, T (x (j + 1)) = scale * e_stretched j)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) :
    False := by
  obtain ⟨p', q', hq', hval⟩ :=
    two_gap_orbit_to_alt_series hK (by omega : 1 ≤ K + 1) (by omega) hq
      hT0 hx0 hx_mono hg halt hstep hε01 hε_iff a horb
  have hfun_eq : (fun j => T (x (j + 1))) = (fun j => scale * e_stretched j) := funext hswitch
  rw [hfun_eq] at hval
  have he_scaled_mono : StrictMono (fun j => scale * e_stretched j) :=
    fun i j hij => Nat.mul_lt_mul_of_pos_left (e_stretched_strictMono hij) (by omega)
  have hgrow_scaled :=
    grouped_l1_annihilator_scale e_stretched_strictMono hscale e_stretched_discharges_annihilator
  exact grouped_l1_annihilator_no_rational_value he_scaled_mono hgrow_scaled p' q' hq' hval

/-- **100% UNCONDITIONAL (ZERO-`hgrow`) `{K, K + 1}` Gap-Word Positive `3/2`-Orbit Exclusion**
(`q = 1`, ZERO `hgrow` hypothesis!). -/
theorem e_stretched_KK1_unconditional_no_positive_orbit
    {K scale : ℕ} (hK : 1 ≤ K) (hscale : 1 ≤ scale)
    {T x g ε : ℕ → ℕ}
    (hT0 : T 0 = 0) (hx0 : x 0 = 0) (hx_mono : StrictMono x)
    (hg : ∀ k, g k = K ∨ g k = K + 1)
    (halt : ∀ k, g (k + 1) ≠ g k)
    (hstep : ∀ k n, x k ≤ n → n < x (k + 1) → T (n + 1) - T n = g k)
    (hε01 : ∀ t, ε t = 0 ∨ ε t = 1)
    (hε_iff : ∀ t, ε t = 1 ↔ ∃ n, T n = t)
    (hswitch : ∀ j, T (x (j + 1)) = scale * e_stretched j)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (ε t : ℤ)) :
    False := by
  refine e_stretched_KK1_unconditional_no_rational_orbit hK hscale (by decide : Odd 1)
    hT0 hx0 hx_mono hg halt hstep hε01 hε_iff hswitch a ?_
  intro t
  simpa using horb t

end UnconditionalStretchedExpEndToEnd

#print axioms UnconditionalStretchedExpEndToEnd.discrete_telescoping_volume_surplus_card
#print axioms UnconditionalStretchedExpEndToEnd.discrete_telescoping_volume_surplus
#print axioms UnconditionalStretchedExpEndToEnd.nat_bin_shift_injection_step
#print axioms UnconditionalStretchedExpEndToEnd.pigeonhole_siegel_l1_bound
#print axioms UnconditionalStretchedExpEndToEnd.siegel_poly_height_theta_seven_eighths
#print axioms UnconditionalStretchedExpEndToEnd.siegel_poly_height_theta_seven_eighths_exists
#print axioms UnconditionalStretchedExpEndToEnd.sparse_annihilator_grouped_tail_bound
#print axioms UnconditionalStretchedExpEndToEnd.grouped_l1_annihilator_no_rational_value
#print axioms UnconditionalStretchedExpEndToEnd.grouped_l1_annihilator_scale
#print axioms UnconditionalStretchedExpEndToEnd.e_stretched_strictMono
#print axioms UnconditionalStretchedExpEndToEnd.e_stretched_strictConvex
#print axioms UnconditionalStretchedExpEndToEnd.e_stretched_ratio_tendsto_one
#print axioms UnconditionalStretchedExpEndToEnd.e_stretched_discharges_annihilator
#print axioms UnconditionalStretchedExpEndToEnd.e_stretched_unconditional_no_rational_value
#print axioms UnconditionalStretchedExpEndToEnd.two_gap_telescoping_identity
#print axioms UnconditionalStretchedExpEndToEnd.two_gap_orbit_to_alt_series
#print axioms UnconditionalStretchedExpEndToEnd.e_stretched_KK1_witness_exists
#print axioms UnconditionalStretchedExpEndToEnd.e_stretched_KK1_unconditional_no_rational_orbit
#print axioms UnconditionalStretchedExpEndToEnd.e_stretched_KK1_unconditional_no_positive_orbit
