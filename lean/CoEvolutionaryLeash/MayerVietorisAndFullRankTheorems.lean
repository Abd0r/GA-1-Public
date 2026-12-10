import Mathlib

/-!
# GA-1 Mayer–Vietoris Codimension-1 & Full-Rank Hankel Theorems (Module #45)

Kernel-verified Lean 4 formalization of the four Round 3 theorem groups established for
Benchmark B (`2 y_{t+1} = 3 y_t + ε_t`):

1. **Target 1 (`gap_word_window_sum_eq_one` & `unconditional_ones_perp_V_beta` — Theorem 1B):**
   For any `{K, K+1}` gap word `ε : ℕ → ℕ` (`K ≥ 1`, `1`s at `T m` with `T 0 = 0`,
   `K ≤ T (m + 1) - T m ≤ K + 1`) and any `β : ℕ`, if `ε (i + β) = 0`, then
   `∑ j ∈ Finset.Icc 1 K, ε (i + β + j) = 1`. Consequently, for any `Pa` with `β < a` and
   `a + K ≤ Pa` and any `v : Fin r → ℤ` in `V_β`, we have `∑ i, v i = 0`
   (`1_r ⊥ V_β` unconditionally).

2. **Target 2 (`full_rank_W_L_plus_2_from_square_minor` &
   `codim_one_rowspace_impossible_at_nonsingular_minor` — Theorem 3C):**
   If `det(W_{d, d}) ≠ 0` and `L + 2 ≤ d ≤ r - 2`, then there is no nonzero
   `γ : Fin (L + 2) → ℚ` annihilating `ε (i + j)` for all `i < r - 2`. Combined with
   codimension-1 rowspace exclusion (Theorem A2), for `2 y_{t+1} = 3 y_t + ε_t` (`L ≥ 1`,
   `L + 2 ≤ d ≤ r - 2`, `det(W_{d, d}) ≠ 0`), `y` cannot lie in `rowspace(W_{L, r}) + ℚ · 1_r`.

3. **Target 3 (`frobenius_hankel_persistence` &
   `orbit_infinitely_many_nonsingular_hankel` — Theorems 3A–3B):**
   - `frobenius_hankel_persistence`: If `det(W_{d₀, d₀}) ≠ 0` and `∀ d > d₀, det(W_{d, d}) = 0`,
     then `∃ α : Fin d₀ → ℚ, ∀ m, ε (m + d₀) = ∑ j : Fin d₀, α j * ε (m + j.val)`
     (proved via explicit unit lower-triangular elimination `L_mat ∈ SL_{m+1}(ℚ)` and
     block-triangular determinant factorization at the minimal discrepancy index `m`).
   - `orbit_infinitely_many_nonsingular_hankel`: For every positive orbit
     `2 y_{t+1} = 3 y_t + ε_t` (`y 0 ≥ 1`, `ε t ≤ 1`), `∀ N, ∃ d ≥ N, det(W_{d, d}) ≠ 0`
     (clearing denominators of `α` contradicts Two-Branch Sharpened Theorem C as `L → ∞`).

4. **Target 4 (`pair_balanced_codim_le_one` — Theorem 2, 3-Window Proof):**
   For pair-balanced `{K, K+1}` words (`K ≥ 3`, `a = 2K + 1`, `S = {0, K, K+1}`, bit-word `b`)
   under affine non-degeneracy `(ND)` (`rank([H_b^(0); 1_Q^T]) = P + 1` and
   `rank([H_b^(1); 1_Q^T]) = P + 1`), the three windows `β ∈ {K, 1, 2}` already force
   `⋂_{β ∈ {K, 1, 2}} V_β^⊥ ⊆ rowspace(W_{Pa, Qa}) + ℚ · 1_r` (hence `codim(∑_β V_β) ≤ 1`).
-/

namespace MayerVietorisAndFullRankTheorems

/-- The `d × d` rational Hankel matrix `W_{d, d}[i, j] = ε (i + j)`. -/
def hankelMat (ε : ℕ → ℕ) (d : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of (fun i j => (ε (i.val + j.val) : ℚ))

/-! ## Target 1: Unconditional `1_r ⊥ V_β` for `{K, K+1}` Gap Words (Theorem 1B) -/

/-- **Target 1a (`gap_word_window_sum_eq_one`):**
For any `{K, K+1}` gap word `ε : ℕ → ℕ` (`K ≥ 1`, `1`s at `T m` with `T 0 = 0`,
`K ≤ T (m + 1) - T m ≤ K + 1`, `ε n = 1 ↔ ∃ m, T m = n`, `ε n ≤ 1`) and any `i, β : ℕ`,
if `ε (i + β) = 0`, then `∑ j ∈ Finset.Icc 1 K, ε (i + β + j) = 1`. -/
theorem gap_word_window_sum_eq_one (K : ℕ) (_hK : 1 ≤ K) (T ε : ℕ → ℕ)
    (hT0 : T 0 = 0)
    (hTgap_lo : ∀ m, K ≤ T (m + 1) - T m)
    (hTgap_hi : ∀ m, T (m + 1) - T m ≤ K + 1)
    (hTmono : ∀ m, T m < T (m + 1))
    (heps_iff : ∀ n, ε n = 1 ↔ ∃ m, T m = n)
    (heps_le : ∀ n, ε n ≤ 1)
    (i β : ℕ) (hzero : ε (i + β) = 0) :
    ∑ j ∈ Finset.Icc 1 K, ε (i + β + j) = 1 := by
  set n := i + β
  have hT_strict : StrictMono T := strictMono_nat_of_lt_succ hTmono
  have hT_ge : ∀ m, m ≤ T m := by
    intro m
    induction m with
    | zero => omega
    | succ k ih =>
      have h1 := hTmono k
      omega
  have hex : ∃ k, n < T k := ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hT_ge (n + 1))⟩
  let k₀ := Nat.find hex
  have hk₀_gt : n < T k₀ := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have h0' : k₀ = 0 := by omega
    rw [h0', hT0] at hk₀_gt
    omega
  set m := k₀ - 1
  have hm_succ : m + 1 = k₀ := by omega
  have hTm_le : T m ≤ n := by
    have hlt : m < k₀ := by omega
    have hnot := Nat.find_min hex hlt
    omega
  have hTm_lt : T m < n := by
    rcases eq_or_lt_of_le hTm_le with heq | hlt
    · exfalso
      have h1 : ε n = 1 := (heps_iff n).mpr ⟨m, heq⟩
      omega
    · exact hlt
  have hTm1_gt : n < T (m + 1) := by rwa [hm_succ]
  have hTm1_le : T (m + 1) ≤ n + K := by
    have hhi := hTgap_hi m
    have hltm := hTmono m
    omega
  set j₀ := T (m + 1) - n
  have hj₀_mem : j₀ ∈ Finset.Icc 1 K := by
    rw [Finset.mem_Icc]
    omega
  have hj₀_eq : n + j₀ = T (m + 1) := by omega
  rw [Finset.sum_eq_single j₀]
  · exact (heps_iff (n + j₀)).mpr ⟨m + 1, hj₀_eq.symm⟩
  · intro j hj hne
    rw [Finset.mem_Icc] at hj
    have hle := heps_le (n + j)
    by_contra hnz
    have heq1 : ε (n + j) = 1 := by omega
    obtain ⟨r, hr⟩ := (heps_iff (n + j)).mp heq1
    have hmr : m < r := by
      by_contra hle_r
      have hrm : r ≤ m := by omega
      have hTr_le : T r ≤ T m := hT_strict.monotone hrm
      omega
    have hr_eq : r = m + 1 := by
      by_contra hne_r
      have hge : m + 2 ≤ r := by omega
      have hTr_ge : T (m + 2) ≤ T r := hT_strict.monotone hge
      have hgap2 : K ≤ T (m + 2) - T (m + 1) := hTgap_lo (m + 1)
      have hlt2 : T (m + 1) < T (m + 2) := hTmono (m + 1)
      omega
    subst hr_eq
    omega
  · intro hnot
    exact absurd hj₀_mem hnot

/-- **Target 1b (`unconditional_ones_perp_V_beta` — Theorem 1B):**
For any `{K, K+1}` gap word `ε : ℕ → ℕ` (`K ≥ 1`), any `β, a, Pa, r : ℕ` with `β < a` and
`a + K ≤ Pa`, and any `v : Fin r → ℤ` in `V_β` (supported on `{i | ε (i + β) = 0}` and
orthogonal to the first `Pa` rows of `W`), we have `∑ i : Fin r, v i = 0` (`1_r ⊥ V_β`). -/
theorem unconditional_ones_perp_V_beta (K : ℕ) (hK : 1 ≤ K) (T ε : ℕ → ℕ)
    (hT0 : T 0 = 0)
    (hTgap_lo : ∀ m, K ≤ T (m + 1) - T m)
    (hTgap_hi : ∀ m, T (m + 1) - T m ≤ K + 1)
    (hTmono : ∀ m, T m < T (m + 1))
    (heps_iff : ∀ n, ε n = 1 ↔ ∃ m, T m = n)
    (heps_le : ∀ n, ε n ≤ 1)
    (a Pa r β : ℕ) (hβ : β < a) (hPa : a + K ≤ Pa)
    (v : Fin r → ℤ)
    (hsupp : ∀ i : Fin r, ε (i.val + β) ≠ 0 → v i = 0)
    (hker : ∀ j < Pa, ∑ i : Fin r, v i * (ε (i.val + j) : ℤ) = 0) :
    ∑ i : Fin r, v i = 0 := by
  have hrewrite : ∑ i : Fin r, v i =
      ∑ i : Fin r, v i * ∑ j ∈ Finset.Icc 1 K, (ε (i.val + β + j) : ℤ) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h0 : ε (i.val + β) = 0
    · have hsum := gap_word_window_sum_eq_one K hK T ε hT0 hTgap_lo hTgap_hi hTmono
        heps_iff heps_le i.val β h0
      have hsumZ : ∑ j ∈ Finset.Icc 1 K, (ε (i.val + β + j) : ℤ) = 1 := by
        exact_mod_cast hsum
      rw [hsumZ, mul_one]
    · rw [hsupp i h0, zero_mul]
  rw [hrewrite]
  have hswap : ∑ i : Fin r, v i * ∑ j ∈ Finset.Icc 1 K, (ε (i.val + β + j) : ℤ) =
      ∑ j ∈ Finset.Icc 1 K, ∑ i : Fin r, v i * (ε (i.val + (β + j)) : ℤ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [Nat.add_assoc]
  rw [hswap]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  rw [Finset.mem_Icc] at hj
  exact hker (β + j) (by omega)

/-! ## Target 2: Full-Rank `W_{L+2, r-2}` & Codimension-1 Rowspace Impossibility (Theorem 3C) -/

/-- **Target 2a (`full_rank_W_L_plus_2_from_square_minor` — Theorem 3C):**
If `det(W_{d, d}) ≠ 0`, `L + 2 ≤ d`, and `d ≤ r - 2`, then there is no nonzero
`γ : Fin (L + 2) → ℚ` with `∑ j, γ j * ε (i + j) = 0` for all `i < r - 2`. -/
theorem full_rank_W_L_plus_2_from_square_minor (ε : ℕ → ℕ) (L d r : ℕ)
    (hdet : (hankelMat ε d).det ≠ 0)
    (hLd : L + 2 ≤ d)
    (hdr : d ≤ r - 2)
    (γ : Fin (L + 2) → ℚ)
    (hker : ∀ i < r - 2, ∑ j : Fin (L + 2), γ j * (ε (i + j.val) : ℚ) = 0) :
    γ = 0 := by
  let γ_pad : Fin d → ℚ := fun j => if h : j.val < L + 2 then γ ⟨j.val, h⟩ else 0
  have hmul : (hankelMat ε d).mulVec γ_pad = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hankelMat, Matrix.of_apply, Pi.zero_apply]
    have hsplit : ∑ j : Fin d, (ε (i.val + j.val) : ℚ) * γ_pad j =
        ∑ j : Fin (L + 2), γ j * (ε (i.val + j.val) : ℚ) := by
      have hsub : ∑ j : Fin d, (ε (i.val + j.val) : ℚ) * γ_pad j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < L + 2),
            (ε (i.val + j.val) : ℚ) * γ_pad j := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => ?_)).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [γ_pad, hj]
      rw [hsub]
      refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (congr_arg (Fin.val : Fin (L + 2) → ℕ) heq)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hLd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        simp only [γ_pad, hlt, ↓reduceDIte]
        ring
    rw [hsplit]
    exact hker i.val (lt_of_lt_of_le i.isLt hdr)
  have hpad0 : γ_pad = 0 := by
    by_contra hne
    exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M := hankelMat ε d)).mp ⟨γ_pad, hne, hmul⟩)
  ext j
  have h0 := congr_fun hpad0 ⟨j.val, lt_of_lt_of_le j.isLt hLd⟩
  simpa only [γ_pad, j.isLt, ↓reduceDIte, Fin.eta, Pi.zero_apply] using h0

/-- Private mirror of `CoEvolutionaryLeashTheorems.codim_one_rowspace_exclusion_nonzero`
for standalone kernel compilation. -/
private lemma codim_one_rowspace_exclusion_aux (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L r : ℕ) (_hL : 1 ≤ L) (c₀ : ℚ) (α : ℕ → ℚ)
    (hrow : ∀ i < r, (y i : ℚ) = c₀ + ∑ j ∈ Finset.range L, α j * (ε (i + j) : ℚ)) :
    ∃ γ : Fin (L + 2) → ℚ,
      γ ≠ 0 ∧
      (∀ i, i + 2 < r → ∑ j : Fin (L + 2), γ j * (ε (i + j.val) : ℚ) = 0) := by
  let α' : ℕ → ℚ := fun k => if k < L then α k else 0
  let γf : ℕ → ℚ := fun j =>
    (if 2 ≤ j then 2 * α' (j - 2) else 0) -
    (if 1 ≤ j then 5 * α' (j - 1) else 0) +
    3 * α' j +
    (if j = 0 then 1 else 0) -
    (if j = 1 then 1 else 0)
  have hsplit : ∀ f : ℕ → ℚ,
      ∑ j ∈ Finset.range (L + 2), γf j * f j =
        2 * (∑ j ∈ Finset.range L, α j * f (j + 2)) -
        5 * (∑ j ∈ Finset.range L, α j * f (j + 1)) +
        3 * (∑ j ∈ Finset.range L, α j * f j) + f 0 - f 1 := by
    intro f
    have hlin : ∑ j ∈ Finset.range (L + 2), γf j * f j =
        (∑ j ∈ Finset.range (L + 2), (if 2 ≤ j then 2 * α' (j - 2) * f j else 0)) -
        (∑ j ∈ Finset.range (L + 2), (if 1 ≤ j then 5 * α' (j - 1) * f j else 0)) +
        (∑ j ∈ Finset.range (L + 2), 3 * α' j * f j) +
        (∑ j ∈ Finset.range (L + 2), (if j = 0 then f j else 0)) -
        (∑ j ∈ Finset.range (L + 2), (if j = 1 then f j else 0)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [γf]
      split_ifs <;> ring
    rw [hlin]
    have h2 : ∑ j ∈ Finset.range (L + 2), (if 2 ≤ j then 2 * α' (j - 2) * f j else 0) =
        2 * ∑ j ∈ Finset.range L, α j * f (j + 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have hge : 2 ≤ j + 1 + 1 := by omega
      have hsub : j + 1 + 1 - 2 = j := by omega
      simp only [hge, ↓reduceIte, hsub, α', hj]; ring
    have h5 : ∑ j ∈ Finset.range (L + 2), (if 1 ≤ j then 5 * α' (j - 1) * f j else 0) =
        5 * ∑ j ∈ Finset.range L, α j * f (j + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [show ¬ (1 ≤ 0) by omega, show (1 : ℕ) ≤ L + 1 by omega, ↓reduceIte, add_zero,
        Nat.add_sub_cancel, α', lt_self_iff_false, mul_zero, zero_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have hge : 1 ≤ j + 1 := by omega
      simp only [hge, ↓reduceIte, hj]; ring
    have h3 : ∑ j ∈ Finset.range (L + 2), 3 * α' j * f j =
        3 * ∑ j ∈ Finset.range L, α j * f j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [α', show ¬ (L + 1 < L) by omega, lt_self_iff_false, ↓reduceIte, mul_zero,
        zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      simp only [hj, ↓reduceIte]; ring
    have hf0 : ∑ j ∈ Finset.range (L + 2), (if j = 0 then f j else 0) = f 0 := by
      rw [Finset.sum_ite_eq' (Finset.range (L + 2)) 0 f]; simp
    have hf1 : ∑ j ∈ Finset.range (L + 2), (if j = 1 then f j else 0) = f 1 := by
      rw [Finset.sum_ite_eq' (Finset.range (L + 2)) 1 f]; simp [show 1 < L + 2 by omega]
    rw [h2, h5, h3, hf0, hf1]
  have heval : ∑ j ∈ Finset.range (L + 2), γf j * (3 / 2 : ℚ) ^ j = -(1 / 2) := by
    rw [hsplit (fun t => (3 / 2 : ℚ) ^ t)]
    have hcancel : 2 * (∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ (j + 2)) -
        5 * (∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ (j + 1)) +
        3 * (∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ j) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [pow_succ, pow_succ]; ring
    linarith [hcancel, show ((3 / 2 : ℚ) ^ 0 - (3 / 2 : ℚ) ^ 1 = -(1 / 2)) by norm_num]
  refine ⟨fun j => γf j.val, ?_, ?_⟩
  · intro h0
    have hzero : ∑ j ∈ Finset.range (L + 2), γf j * (3 / 2 : ℚ) ^ j = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hj := congr_fun h0 j
      simp only [Pi.zero_apply] at hj
      rw [hj, zero_mul]
    linarith
  · intro i hi
    rw [Fin.sum_univ_eq_sum_range (fun j => γf j * (ε (i + j) : ℚ)) (L + 2)]
    rw [hsplit (fun t => (ε (i + t) : ℚ))]
    have hy0 := hrow i (by omega)
    have hy1 := hrow (i + 1) (by omega)
    have hy2 := hrow (i + 2) hi
    have hs1 : ∑ j ∈ Finset.range L, α j * (ε (i + (j + 1)) : ℚ) =
        ∑ j ∈ Finset.range L, α j * (ε (i + 1 + j) : ℚ) :=
      Finset.sum_congr rfl (fun j _ => by rw [show i + (j + 1) = i + 1 + j by omega])
    have hs2 : ∑ j ∈ Finset.range L, α j * (ε (i + (j + 2)) : ℚ) =
        ∑ j ∈ Finset.range L, α j * (ε (i + 2 + j) : ℚ) :=
      Finset.sum_congr rfl (fun j _ => by rw [show i + (j + 2) = i + 2 + j by omega])
    rw [hs1, hs2]
    have hr0 : (2 : ℚ) * y (i + 1) = 3 * y i + ε i := by exact_mod_cast hrec i
    have hr1 : (2 : ℚ) * y (i + 2) = 3 * y (i + 1) + ε (i + 1) := by exact_mod_cast hrec (i + 1)
    simp only [add_zero]
    linarith

/-- **Target 2b (`codim_one_rowspace_impossible_at_nonsingular_minor` — Theorem 3C):**
For any orbit `2 y_{t+1} = 3 y_t + ε_t` with `1 ≤ L`, `L + 2 ≤ d ≤ r - 2`, and
`det(W_{d, d}) ≠ 0`, `y` cannot lie in `rowspace(W_{L, r}) + ℚ · 1_r`. -/
theorem codim_one_rowspace_impossible_at_nonsingular_minor (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L d r : ℕ) (hL : 1 ≤ L) (hLd : L + 2 ≤ d) (hdr : d ≤ r - 2)
    (hdet : (hankelMat ε d).det ≠ 0) :
    ¬ ∃ (c₀ : ℚ) (α : ℕ → ℚ),
        ∀ i < r, (y i : ℚ) = c₀ + ∑ j ∈ Finset.range L, α j * (ε (i + j) : ℚ) := by
  rintro ⟨c₀, α, hrow⟩
  obtain ⟨γ, hγ_ne, hγ_ker⟩ := codim_one_rowspace_exclusion_aux y ε hrec L r hL c₀ α hrow
  have hγ0 := full_rank_W_L_plus_2_from_square_minor ε L d r hdet hLd hdr γ
    (fun i hi => hγ_ker i (by omega))
  exact hγ_ne hγ0

/-! ## Target 3: Frobenius Hankel Persistence & Infinitely Many Nonsingular Minors (Theorems 3A–3B) -/

/-- **Target 3a (`frobenius_hankel_persistence` — Theorem 3A):**
If `det(W_{d₀, d₀}) ≠ 0` and `∀ d > d₀, det(W_{d, d}) = 0`, then `ε` satisfies a global
order-`d₀` linear recurrence over `ℚ`:
`∃ α : Fin d₀ → ℚ, ∀ m, (ε (m + d₀) : ℚ) = ∑ j : Fin d₀, α j * (ε (m + j.val) : ℚ)`. -/
theorem frobenius_hankel_persistence (ε : ℕ → ℕ) (d₀ : ℕ)
    (hdet0 : (hankelMat ε d₀).det ≠ 0)
    (hdet_gt : ∀ d > d₀, (hankelMat ε d).det = 0) :
    ∃ α : Fin d₀ → ℚ, ∀ m : ℕ,
      (ε (m + d₀) : ℚ) = ∑ j : Fin d₀, α j * (ε (m + j.val) : ℚ) := by
  let H₀ := hankelMat ε d₀
  have hunit : IsUnit H₀.det := isUnit_iff_ne_zero.mpr hdet0
  let v : Fin d₀ → ℚ := fun i => (ε (i.val + d₀) : ℚ)
  let α : Fin d₀ → ℚ := H₀⁻¹.mulVec v
  have hα_init : ∀ m < d₀, (ε (m + d₀) : ℚ) = ∑ j : Fin d₀, α j * (ε (m + j.val) : ℚ) := by
    intro m hm
    have hmul : H₀.mulVec α = v := by
      dsimp only [α]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H₀ hunit, Matrix.one_mulVec]
    have hi := congr_fun hmul ⟨m, hm⟩
    simp only [Matrix.mulVec, dotProduct, H₀, hankelMat, Matrix.of_apply, v] at hi
    rw [← hi]
    refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  refine ⟨α, ?_⟩
  by_contra hnot
  push Not at hnot
  let m := Nat.find hnot
  have hm_ne : (ε (m + d₀) : ℚ) ≠ ∑ j : Fin d₀, α j * (ε (m + j.val) : ℚ) := Nat.find_spec hnot
  have hm_min : ∀ t < m, (ε (t + d₀) : ℚ) = ∑ j : Fin d₀, α j * (ε (t + j.val) : ℚ) := by
    intro t ht
    have hlt := Nat.find_min hnot ht
    push Not at hlt
    exact hlt
  have hd₀_le : d₀ ≤ m := by
    by_contra hlt
    exact hm_ne (hα_init m (by omega))
  let Δ : ℚ := (ε (m + d₀) : ℚ) - ∑ j : Fin d₀, α j * (ε (m + j.val) : ℚ)
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hm_ne
  let H := hankelMat ε (m + 1)
  have hH_det : H.det = 0 := hdet_gt (m + 1) (by omega)
  -- Explicit unit lower-triangular matrix L_mat ∈ SL_{m+1}(ℚ)
  let L_mat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    Matrix.of (fun k r =>
      if k.val = r.val then 1
      else if h : d₀ ≤ k.val ∧ k.val - d₀ ≤ r.val ∧ r.val < k.val then
        -α ⟨r.val - (k.val - d₀), by omega⟩
      else 0)
  have hL_tri : L_mat.BlockTriangular OrderDual.toDual := by
    intro k r hkr
    have hlt : k.val < r.val := hkr
    simp only [L_mat, Matrix.of_apply]
    have hne : k.val ≠ r.val := by omega
    have hnot_cond : ¬ (d₀ ≤ k.val ∧ k.val - d₀ ≤ r.val ∧ r.val < k.val) := by omega
    simp only [hne, hnot_cond, ↓reduceIte, ↓reduceDIte]
  have hL_det : L_mat.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L_mat hL_tri]
    refine Finset.prod_eq_one (fun k _ => ?_)
    simp [L_mat]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := L_mat * H
  have hM_det_zero : M.det = 0 := by
    rw [Matrix.det_mul, hL_det, one_mul, hH_det]
  have hM_top : ∀ (k c : Fin (m + 1)), k.val < d₀ → M k c = (ε (k.val + c.val) : ℚ) := by
    intro k c hk
    simp only [M, Matrix.mul_apply, L_mat, H, hankelMat, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hr
      have hne : k.val ≠ r.val := fun h => hr (Fin.ext h.symm)
      have hnot_cond : ¬ (d₀ ≤ k.val ∧ k.val - d₀ ≤ r.val ∧ r.val < k.val) := by omega
      simp only [hne, hnot_cond, ↓reduceIte, ↓reduceDIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hM_bot : ∀ (k c : Fin (m + 1)), d₀ ≤ k.val →
      M k c = (ε (k.val + c.val) : ℚ) -
        ∑ j : Fin d₀, α j * (ε ((k.val - d₀ + c.val) + j.val) : ℚ) := by
    intro k c hk
    simp only [M, Matrix.mul_apply, L_mat, H, hankelMat, Matrix.of_apply]
    have hsplit : ∑ r : Fin (m + 1),
        (if k.val = r.val then (1 : ℚ)
         else if h : d₀ ≤ k.val ∧ k.val - d₀ ≤ r.val ∧ r.val < k.val then
           -α ⟨r.val - (k.val - d₀), by omega⟩
         else 0) * (ε (r.val + c.val) : ℚ) =
        (ε (k.val + c.val) : ℚ) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => k.val - d₀ ≤ r.val ∧ r.val < k.val),
          if h : k.val - d₀ ≤ r.val ∧ r.val < k.val then
            -(α ⟨r.val - (k.val - d₀), by omega⟩ * (ε (r.val + c.val) : ℚ))
          else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hdiag : (if k.val = k.val then (1 : ℚ)
          else if h : d₀ ≤ k.val ∧ k.val - d₀ ≤ k.val ∧ k.val < k.val then
            -α ⟨k.val - (k.val - d₀), by omega⟩
          else 0) * (ε (k.val + c.val) : ℚ) = (ε (k.val + c.val) : ℚ) := by simp
      rw [hdiag]
      congr 1
      have hsum_filt : ∑ r ∈ Finset.univ.erase k,
          (if k.val = r.val then (1 : ℚ)
           else if h : d₀ ≤ k.val ∧ k.val - d₀ ≤ r.val ∧ r.val < k.val then
             -α ⟨r.val - (k.val - d₀), by omega⟩
           else 0) * (ε (r.val + c.val) : ℚ) =
          ∑ r ∈ Finset.univ.erase k,
            if h : k.val - d₀ ≤ r.val ∧ r.val < k.val then
              -(α ⟨r.val - (k.val - d₀), by omega⟩ * (ε (r.val + c.val) : ℚ))
            else 0 := by
        refine Finset.sum_congr rfl (fun r hr => ?_)
        have hne : k.val ≠ r.val := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h.symm)
        simp only [hne, ↓reduceIte, hk, true_and]
        split_ifs <;> ring
      rw [hsum_filt]
      refine (Finset.sum_subset (fun r hr => ?_) (fun r _ hr => ?_)).symm
      · have h := (Finset.mem_filter.mp hr).2
        exact Finset.mem_erase.mpr ⟨fun h' => by subst h'; omega, Finset.mem_univ r⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [hr, ↓reduceDIte]
    rw [hsplit, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_bij (fun r hr => ⟨r.val - (k.val - d₀), by
        have h := (Finset.mem_filter.mp hr).2; omega⟩) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      have hv := congr_arg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro j _
      have hklt := k.isLt; have hjlt := j.isLt
      refine ⟨⟨k.val - d₀ + j.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · apply Fin.ext; dsimp only; omega
    · intro r hr
      have h := (Finset.mem_filter.mp hr).2
      have hidx : r.val + c.val = k.val - d₀ + c.val + (r.val - (k.val - d₀)) := by omega
      simp [h, hidx]
  -- Block decomposition Fin d₀ ⊕ Fin p ≃ Fin (m + 1)
  let p := m + 1 - d₀
  have hdp : d₀ + p = m + 1 := by omega
  let e : Fin d₀ ⊕ Fin p ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr hdp)
  let M_blk : Matrix (Fin d₀ ⊕ Fin p) (Fin d₀ ⊕ Fin p) ℚ := M.reindex e.symm e.symm
  have hMblk_det : M_blk.det = 0 := by
    rw [Matrix.det_reindex_self, hM_det_zero]
  let B_ur : Matrix (Fin d₀) (Fin p) ℚ :=
    Matrix.of (fun i j => M (e (Sum.inl i)) (e (Sum.inr j)))
  let D_lr : Matrix (Fin p) (Fin p) ℚ :=
    Matrix.of (fun i j => M (e (Sum.inr i)) (e (Sum.inr j)))
  have hMblk_eq : M_blk = Matrix.fromBlocks H₀ B_ur 0 D_lr := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · -- Top-left block = H₀
      simp only [M_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, H₀, hankelMat, Matrix.of_apply]
      have hei : (e (Sum.inl i)).val = i.val := by simp [e]
      have hej : (e (Sum.inl j)).val = j.val := by simp [e]
      rw [hM_top _ _ (by omega), hei, hej]
    · -- Top-right block = B_ur
      simp [M_blk, B_ur]
    · -- Bottom-left block = 0
      simp only [M_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hei : (e (Sum.inr i)).val = d₀ + i.val := by simp [e]
      have hej : (e (Sum.inl j)).val = j.val := by simp [e]
      rw [hM_bot _ _ (by omega), hei, hej]
      have ht_lt : i.val + j.val < m := by omega
      have hidx : d₀ + i.val + j.val = (i.val + j.val) + d₀ := by omega
      have hsub : d₀ + i.val - d₀ + j.val = i.val + j.val := by omega
      rw [hidx, hsub, hm_min (i.val + j.val) ht_lt, sub_self]
    · -- Bottom-right block = D_lr
      simp [M_blk, D_lr]
  rw [hMblk_eq, Matrix.det_fromBlocks_zero₂₁] at hMblk_det
  -- Show D_lr.det ≠ 0 by reversing rows via Fin.revPerm
  let D' : Matrix (Fin p) (Fin p) ℚ := D_lr.submatrix Fin.revPerm id
  have hD'_tri : D'.BlockTriangular id := by
    intro a b hab
    have hlt : b.val < a.val := hab
    simp only [D', Matrix.submatrix_apply, id_eq, D_lr, Matrix.of_apply]
    have hea : (e (Sum.inr (Fin.revPerm a))).val = d₀ + (p - 1 - a.val) := by
      simp [e, Fin.revPerm]; omega
    have heb : (e (Sum.inr b)).val = d₀ + b.val := by simp [e]
    rw [hM_bot _ _ (by omega), hea, heb]
    have ht_lt : d₀ + (p - 1 - a.val) + b.val < m := by omega
    have hidx : d₀ + (p - 1 - a.val) + (d₀ + b.val) = (d₀ + (p - 1 - a.val) + b.val) + d₀ := by omega
    have hsub : d₀ + (p - 1 - a.val) - d₀ + (d₀ + b.val) = d₀ + (p - 1 - a.val) + b.val := by omega
    rw [hidx, hsub, hm_min _ ht_lt, sub_self]
  have hD'_diag : ∀ a : Fin p, D' a a = Δ := by
    intro a
    simp only [D', Matrix.submatrix_apply, id_eq, D_lr, Matrix.of_apply]
    have hea : (e (Sum.inr (Fin.revPerm a))).val = d₀ + (p - 1 - a.val) := by
      simp [e, Fin.revPerm]; omega
    have heb : (e (Sum.inr a)).val = d₀ + a.val := by simp [e]
    rw [hM_bot _ _ (by omega), hea, heb]
    have hidx1 : d₀ + (p - 1 - a.val) + (d₀ + a.val) = m + d₀ := by omega
    have hidx2 : d₀ + (p - 1 - a.val) - d₀ + (d₀ + a.val) = m := by omega
    rw [hidx1, hidx2]
  have hD'_det : D'.det = Δ ^ p := by
    rw [Matrix.det_of_isUpperTriangular hD'_tri]
    simp only [hD'_diag, Finset.prod_const, Finset.card_fin]
  have hD'_perm : D'.det = (Equiv.Perm.sign (Fin.revPerm (n := p)) : ℚ) * D_lr.det := by
    simpa [D'] using Matrix.det_permute (Fin.revPerm (n := p)) D_lr
  have hD_det_ne : D_lr.det ≠ 0 := by
    intro hD0
    rw [hD0, mul_zero] at hD'_perm
    rw [hD'_det] at hD'_perm
    exact pow_ne_zero p hΔ_ne hD'_perm
  exact mul_ne_zero hdet0 hD_det_ne hMblk_det

/-! ### Private Helpers for Target 3b (Self-Contained Mirror of Sharpened Theorem C) -/

private lemma div_two_X_sub_three_linf_aux (P : Polynomial ℤ) (B : ℕ)
    (hQ : ∀ j, |((2 * Polynomial.X - Polynomial.C 3) * P).coeff j| ≤ (B : ℤ)) :
    ∀ j, |P.coeff j| ≤ (B : ℤ) := by
  have hcoeff0 : ((2 * Polynomial.X - Polynomial.C 3) * P).coeff 0 = -3 * P.coeff 0 := by
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, mul_zero, zero_sub, Polynomial.coeff_C_mul]; ring
  have hcoeff_succ : ∀ k, ((2 * Polynomial.X - Polynomial.C 3) * P).coeff (k + 1) =
      2 * P.coeff k - 3 * P.coeff (k + 1) := by
    intro k
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  intro j
  induction j with
  | zero =>
    have h0 := hQ 0
    rw [hcoeff0, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)] at h0
    have hnonneg : (0 : ℤ) ≤ |P.coeff 0| := abs_nonneg _
    omega
  | succ k ih =>
    have hk := hQ (k + 1)
    rw [hcoeff_succ k] at hk
    have h3 : 3 * |P.coeff (k + 1)| = |2 * P.coeff k - (2 * P.coeff k - 3 * P.coeff (k + 1))| := by
      have hring : 2 * P.coeff k - (2 * P.coeff k - 3 * P.coeff (k + 1)) = 3 * P.coeff (k + 1) := by ring
      rw [hring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)]
    have htri : |2 * P.coeff k - (2 * P.coeff k - 3 * P.coeff (k + 1))| ≤
        |2 * P.coeff k| + |2 * P.coeff k - 3 * P.coeff (k + 1)| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at htri
    omega

private def shiftDiffAux {s : ℕ} (q : Fin s → ℤ) : Fin (s + 1) → ℤ := fun i =>
  (if h1 : 0 < i.val then 2 * q ⟨i.val - 1, by omega⟩ else 0) -
  (if h2 : i.val < s then 3 * q ⟨i.val, h2⟩ else 0)

private lemma shiftDiffAux_sum {R : Type*} [CommRing R] {s : ℕ} (q : Fin s → ℤ) (f : ℕ → R) :
    ∑ i : Fin (s + 1), (shiftDiffAux q i : R) * f i.val =
      ∑ k : Fin s, (q k : R) * (2 * f (k.val + 1) - 3 * f k.val) := by
  have hsplit : ∑ i : Fin (s + 1), (shiftDiffAux q i : R) * f i.val =
      (∑ i : Fin (s + 1), (if h1 : 0 < i.val then 2 * (q ⟨i.val - 1, by omega⟩ : R) * f i.val else 0)) -
      (∑ i : Fin (s + 1), (if h2 : i.val < s then 3 * (q ⟨i.val, h2⟩ : R) * f i.val else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [shiftDiffAux]
    split_ifs <;> push_cast <;> ring
  rw [hsplit]
  have h1 : ∑ i : Fin (s + 1), (if h1 : 0 < i.val then 2 * (q ⟨i.val - 1, by omega⟩ : R) * f i.val else 0) =
      ∑ k : Fin s, 2 * (q k : R) * f (k.val + 1) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.succ_pos, ↓reduceDIte, Fin.eta]
  have h2 : ∑ i : Fin (s + 1), (if h2 : i.val < s then 3 * (q ⟨i.val, h2⟩ : R) * f i.val else 0) =
      ∑ k : Fin s, 3 * (q k : R) * f k.val := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.eta]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private lemma orbit_div_aux (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L r : ℕ) (c : Fin r → ℤ)
    (hker : ∀ j < L, ∑ i : Fin r, c i * (ε (i.val + j) : ℤ) = 0) :
    (2 : ℤ) ^ L * (∑ i : Fin r, c i * (y (i.val + L) : ℤ)) =
      (3 : ℤ) ^ L * (∑ i : Fin r, c i * (y i.val : ℤ)) ∧
    (2 : ℤ) ^ L ∣ (∑ i : Fin r, c i * (y i.val : ℤ)) := by
  have hmain : ∀ k ≤ L,
      (2 : ℤ) ^ k * (∑ i : Fin r, c i * (y (i.val + k) : ℤ)) =
        (3 : ℤ) ^ k * (∑ i : Fin r, c i * (y i.val : ℤ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < L := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hm)
      have hstep : 2 * (∑ i : Fin r, c i * (y (i.val + (m + 1)) : ℤ)) =
          3 * (∑ i : Fin r, c i * (y (i.val + m) : ℤ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hsum : ∑ i : Fin r, (2 : ℤ) * (c i * (y (i.val + (m + 1)) : ℤ)) =
            ∑ i : Fin r, (3 * (c i * (y (i.val + m) : ℤ)) + c i * (ε (i.val + m) : ℤ)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hr : (2 : ℤ) * y (i.val + m + 1) = 3 * y (i.val + m) + ε (i.val + m) := by
            exact_mod_cast hrec (i.val + m)
          have hadd : i.val + (m + 1) = i.val + m + 1 := by omega
          rw [hadd]
          calc (2 : ℤ) * (c i * y (i.val + m + 1)) = c i * (2 * y (i.val + m + 1)) := by ring
            _ = c i * (3 * y (i.val + m) + ε (i.val + m)) := by rw [hr]
            _ = 3 * (c i * y (i.val + m)) + c i * ε (i.val + m) := by ring
        rw [hsum, Finset.sum_add_distrib, hker m hm, add_zero]
      calc (2 : ℤ) ^ (m + 1) * (∑ i : Fin r, c i * (y (i.val + (m + 1)) : ℤ))
          = 2 ^ m * (2 * (∑ i : Fin r, c i * (y (i.val + (m + 1)) : ℤ))) := by rw [pow_succ]; ring
        _ = 2 ^ m * (3 * (∑ i : Fin r, c i * (y (i.val + m) : ℤ))) := by rw [hstep]
        _ = 3 * (2 ^ m * (∑ i : Fin r, c i * (y (i.val + m) : ℤ))) := by ring
        _ = 3 * (3 ^ m * (∑ i : Fin r, c i * (y i.val : ℤ))) := by rw [ih']
        _ = 3 ^ (m + 1) * (∑ i : Fin r, c i * (y i.val : ℤ)) := by rw [pow_succ]; ring
  have hL := hmain L le_rfl
  refine ⟨hL, ?_⟩
  have hdvd : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ L * (∑ i : Fin r, c i * (y i.val : ℤ)) := ⟨_, hL.symm⟩
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  exact h23.pow.dvd_of_dvd_mul_left hdvd

private lemma orbit_ub_aux (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1) (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) :
    ∀ t, 2 ^ t * (y t + 1) ≤ 3 ^ t * (y 0 + 1) := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    have hk := hrec k; have he := heps k
    have hstep : 2 * (y (k + 1) + 1) ≤ 3 * (y k + 1) := by omega
    calc 2 ^ (k + 1) * (y (k + 1) + 1) = 2 ^ k * (2 * (y (k + 1) + 1)) := by rw [pow_succ]; ring
      _ ≤ 2 ^ k * (3 * (y k + 1)) := Nat.mul_le_mul_left (2 ^ k) hstep
      _ = 3 * (2 ^ k * (y k + 1)) := by ring
      _ ≤ 3 * (3 ^ k * (y 0 + 1)) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (k + 1) * (y 0 + 1) := by rw [pow_succ]; ring

private lemma mahler_tail_aux (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1) (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) (hy0 : 1 ≤ y 0) :
    ∃ (α : ℝ) (R : ℕ → ℝ),
      1 ≤ α ∧ (∀ t, 0 ≤ R t ∧ R t ≤ 1) ∧
      (∀ t, (y t : ℝ) = (3 / 2 : ℝ) ^ t * α - R t) := by
  have hgeom : Summable (fun m : ℕ => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3 : ℝ)
  have hterm : ∀ t : ℕ, Summable (fun m : ℕ => (ε (t + m) : ℝ) / 3 * (2 / 3 : ℝ) ^ m) := by
    intro t
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hgeom
    have he : (ε (t + m) : ℝ) ≤ 1 := by exact_mod_cast heps (t + m)
    have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ m := by positivity
    nlinarith
  let R : ℕ → ℝ := fun t => ∑' m : ℕ, (ε (t + m) : ℝ) / 3 * (2 / 3 : ℝ) ^ m
  let α : ℝ := (y 0 : ℝ) + R 0
  have hR : ∀ t, 0 ≤ R t ∧ R t ≤ 1 := by
    intro t
    refine ⟨tsum_nonneg (fun m => by positivity), ?_⟩
    calc R t ≤ ∑' m : ℕ, (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ m := by
          refine (hterm t).tsum_le_tsum (fun m => ?_) hgeom
          have he : (ε (t + m) : ℝ) ≤ 1 := by exact_mod_cast heps (t + m)
          have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ m := by positivity
          nlinarith
      _ = (1 / 3 : ℝ) * ∑' m : ℕ, (2 / 3 : ℝ) ^ m := tsum_mul_left
      _ = (1 / 3 : ℝ) * (1 - (2 / 3 : ℝ))⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 1 := by norm_num
  have hα : 1 ≤ α := by
    have hy0' : (1 : ℝ) ≤ (y 0 : ℝ) := by exact_mod_cast hy0
    linarith [(hR 0).1]
  have hstep : ∀ t, R t = (ε t : ℝ) / 3 + (2 / 3 : ℝ) * R (t + 1) := by
    intro t
    dsimp only [R]
    rw [(hterm t).tsum_eq_zero_add]
    simp only [add_zero, pow_zero, mul_one]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    rw [show t + (m + 1) = t + 1 + m by omega, pow_succ]; ring
  have htail : ∀ t, (y t : ℝ) = (3 / 2 : ℝ) ^ t * α - R t := by
    intro t
    induction t with
    | zero => dsimp only [α]; simp
    | succ k ih =>
      have hr : (2 : ℝ) * y (k + 1) = 3 * y k + ε k := by exact_mod_cast hrec k
      have hRs := hstep k
      rw [pow_succ]; linarith
  exact ⟨α, R, hα, hR, htail⟩

private lemma shiftDiffAux_exists {s : ℕ} (c : Fin (s + 1) → ℤ)
    (hP : ∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val = 0) :
    ∃ q : Fin s → ℤ, shiftDiffAux q = c := by
  let A : Fin s → ℤ := fun k =>
    -(∑ j ∈ Finset.range (k.val + 1),
      (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 2 ^ (k.val - j) * 3 ^ j)
  let B : Fin s → ℤ := fun k =>
    ∑ j ∈ Finset.Ico (k.val + 1) (s + 1),
      (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 3 ^ (j - (k.val + 1)) * 2 ^ (s - j)
  have hAB : ∀ k : Fin s, (2 : ℤ) ^ (s - k.val) * A k = (3 : ℤ) ^ (k.val + 1) * B k := by
    intro k
    have hreal : ((2 : ℤ) ^ (s - k.val) * A k : ℝ) = ((3 : ℤ) ^ (k.val + 1) * B k : ℝ) := by
      have hscale : (2 : ℝ) ^ s * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) = 0 := by
        rw [hP, mul_zero]
      have hsum_eq : (2 : ℝ) ^ s * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) =
          ∑ j ∈ Finset.range (s + 1),
            (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j) := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [i.isLt, ↓reduceDIte, Fin.eta]
        have hi : i.val ≤ s := Nat.le_of_lt_succ i.isLt
        have hpow : (2 : ℝ) ^ s = 2 ^ (s - i.val) * 2 ^ i.val := by
          rw [← pow_add, Nat.sub_add_cancel hi]
        rw [div_pow, hpow]
        have h2i : (2 : ℝ) ^ i.val ≠ 0 := by positivity
        field_simp [h2i]
      rw [hsum_eq] at hscale
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun j => (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j))
        (show k.val + 1 ≤ s + 1 by omega)
      rw [hscale] at hsplit
      have hA_real : ((2 : ℤ) ^ (s - k.val) * A k : ℝ) =
          -(∑ j ∈ Finset.range (k.val + 1),
            (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j)) := by
        dsimp only [A]; push_cast; rw [mul_neg, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        have hexp : s - k.val + (k.val - j) = s - j := by omega
        split_ifs
        · calc (2 : ℝ) ^ (s - k.val) * ((c ⟨j, _⟩ : ℝ) * 2 ^ (k.val - j) * 3 ^ j)
              = (c ⟨j, _⟩ : ℝ) * 3 ^ j * (2 ^ (s - k.val) * 2 ^ (k.val - j)) := by ring
            _ = (c ⟨j, _⟩ : ℝ) * 3 ^ j * 2 ^ (s - j) := by rw [← pow_add, hexp]
        · ring
      have hB_real : ((3 : ℤ) ^ (k.val + 1) * B k : ℝ) =
          ∑ j ∈ Finset.Ico (k.val + 1) (s + 1),
            (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j) := by
        dsimp only [B]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_Ico] at hj
        have hexp : k.val + 1 + (j - (k.val + 1)) = j := by omega
        split_ifs
        · calc (3 : ℝ) ^ (k.val + 1) * ((c ⟨j, _⟩ : ℝ) * 3 ^ (j - (k.val + 1)) * 2 ^ (s - j))
              = (c ⟨j, _⟩ : ℝ) * (3 ^ (k.val + 1) * 3 ^ (j - (k.val + 1))) * 2 ^ (s - j) := by ring
            _ = (c ⟨j, _⟩ : ℝ) * 3 ^ j * 2 ^ (s - j) := by rw [← pow_add, hexp]
        · ring
      linarith
    exact_mod_cast hreal
  have hdvd : ∀ k : Fin s, (3 : ℤ) ^ (k.val + 1) ∣ A k := by
    intro k
    have h32 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
    have hcop : IsCoprime ((3 : ℤ) ^ (k.val + 1)) ((2 : ℤ) ^ (s - k.val)) :=
      (h32.pow_left (m := k.val + 1)).pow_right (n := s - k.val)
    exact hcop.dvd_of_dvd_mul_left ⟨B k, hAB k⟩
  let q : Fin s → ℤ := fun k => A k / (3 : ℤ) ^ (k.val + 1)
  have hq_mul : ∀ k : Fin s, (3 : ℤ) ^ (k.val + 1) * q k = A k := fun k =>
    Int.mul_ediv_cancel' (hdvd k)
  refine ⟨q, ?_⟩
  ext i
  dsimp only [shiftDiffAux]
  by_cases hi0 : i.val = 0
  · by_cases his : i.val < s
    · have hs0 : 0 < s := by omega
      simp only [hi0, lt_self_iff_false, hs0, ↓reduceDIte, zero_sub]
      have h0 := hq_mul ⟨0, hs0⟩
      have hA0 : A ⟨0, hs0⟩ = -c ⟨0, by omega⟩ := by dsimp only [A]; simp
      rw [show (⟨0, by omega⟩ : Fin (s + 1)) = i from Fin.ext hi0.symm] at hA0
      norm_num at h0; linarith
    · have hs0 : s = 0 := by omega
      simp only [hi0, hs0, lt_self_iff_false, ↓reduceDIte, sub_self]
      have hP0 : (c ⟨0, by omega⟩ : ℝ) = 0 := by subst hs0; simpa using hP
      rw [show (⟨0, by omega⟩ : Fin (s + 1)) = i from Fin.ext hi0.symm] at hP0
      have hc0 : c i = 0 := by exact_mod_cast hP0
      exact hc0.symm
  · have hpos : 0 < i.val := by omega
    by_cases his : i.val < s
    · simp only [hpos, his, ↓reduceDIte]
      have hcur := hq_mul ⟨i.val, his⟩
      have hprev := hq_mul ⟨i.val - 1, by omega⟩
      have hA_step : A ⟨i.val, his⟩ = 2 * A ⟨i.val - 1, by omega⟩ - c i * 3 ^ i.val := by
        dsimp only [A]
        rw [show i.val + 1 = (i.val - 1 + 1) + 1 by omega, Finset.sum_range_succ]
        have hlt : i.val - 1 + 1 < s + 1 := by omega
        have hsub : i.val - (i.val - 1 + 1) = 0 := by omega
        have hidx : (⟨i.val - 1 + 1, hlt⟩ : Fin (s + 1)) = i := Fin.ext (by dsimp only; omega)
        simp only [hlt, ↓reduceDIte, hsub, pow_zero, mul_one, hidx]
        have hsum_eq : ∑ j ∈ Finset.range (i.val - 1 + 1),
            (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 2 ^ (i.val - j) * 3 ^ j =
            2 * ∑ j ∈ Finset.range (i.val - 1 + 1),
            (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 2 ^ (i.val - 1 - j) * 3 ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [Finset.mem_range] at hj
          rw [show i.val - j = (i.val - 1 - j) + 1 by omega, pow_succ]; ring
        rw [hsum_eq, show i.val - 1 + 1 = i.val by omega]; ring
      rw [show i.val - 1 + 1 = i.val by omega] at hprev
      have h3i_ne : (3 : ℤ) ^ i.val ≠ 0 := by positivity
      have hmul : (3 : ℤ) ^ i.val * (2 * q ⟨i.val - 1, by omega⟩ - 3 * q ⟨i.val, his⟩) =
          (3 : ℤ) ^ i.val * c i := by
        rw [show (3 : ℤ) ^ (i.val + 1) = 3 * 3 ^ i.val by rw [pow_succ]; ring] at hcur; linarith
      exact mul_left_cancel₀ h3i_ne hmul
    · have his_eq : i.val = s := by omega
      simp only [hpos, his, ↓reduceDIte, sub_zero]
      have hprev := hq_mul ⟨i.val - 1, by omega⟩
      have hAB_last := hAB ⟨i.val - 1, by omega⟩
      rw [show i.val - 1 + 1 = s by omega, show s - (i.val - 1) = 1 by omega, pow_one] at hAB_last
      rw [show i.val - 1 + 1 = s by omega] at hprev
      have hB_last : B ⟨i.val - 1, by omega⟩ = c i := by
        dsimp only [B]
        rw [show i.val - 1 + 1 = s by omega, show Finset.Ico s (s + 1) = {s} by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega]
        simp only [Finset.sum_singleton, lt_add_one, ↓reduceDIte, Nat.sub_self, pow_zero, mul_one]
        congr 1; exact Fin.ext his_eq.symm
      rw [hB_last] at hAB_last
      have h3s_ne : (3 : ℤ) ^ s ≠ 0 := by positivity
      exact mul_left_cancel₀ h3s_ne (show (3 : ℤ) ^ s * (2 * q ⟨i.val - 1, by omega⟩) =
        (3 : ℤ) ^ s * c i by linarith)

private lemma shiftDiffAux_linf {s : ℕ} (q : Fin s → ℤ) (B : ℕ)
    (hc : ∀ i : Fin (s + 1), |shiftDiffAux q i| ≤ (B : ℤ)) :
    ∀ k : Fin s, |q k| ≤ (B : ℤ) := by
  let P : Polynomial ℤ := ∑ k : Fin s, Polynomial.C (q k) * Polynomial.X ^ k.val
  have hPcoeff : ∀ j : ℕ, P.coeff j = if h : j < s then q ⟨j, h⟩ else 0 := by
    intro j
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hj : j < s
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro k _ hne; simp [show j ≠ k.val from fun h => hne (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      simp [show j ≠ k.val from fun h => hj (h ▸ k.isLt)]
  have hQcoeff : ∀ j : ℕ, |((2 * Polynomial.X - Polynomial.C 3) * P).coeff j| ≤ (B : ℤ) := by
    intro j
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    cases j with
    | zero =>
      rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, zero_sub, Polynomial.coeff_C_mul, hPcoeff 0]
      have h0 := hc ⟨0, Nat.zero_lt_succ s⟩
      dsimp only [shiftDiffAux] at h0
      simp only [lt_self_iff_false, ↓reduceDIte, zero_sub] at h0
      split_ifs with hs
      · simp only [hs, ↓reduceDIte] at h0; simpa only [neg_mul] using h0
      · simp
    | succ m =>
      rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hPcoeff m, hPcoeff (m + 1)]
      by_cases hm : m + 1 < s + 1
      · have hstep := hc ⟨m + 1, hm⟩
        dsimp only [shiftDiffAux] at hstep
        simp only [Nat.succ_pos, Nat.add_sub_cancel, ↓reduceDIte] at hstep
        have hm' : m < s := by omega
        simp only [hm', ↓reduceDIte]
        split_ifs at hstep ⊢ <;> simpa using hstep
      · simp only [show ¬ (m < s) by omega, show ¬ (m + 1 < s) by omega, ↓reduceDIte]; simp
  have hbound := div_two_X_sub_three_linf_aux P B hQcoeff
  intro k
  have hk := hbound k.val
  rw [hPcoeff k.val] at hk
  simpa only [k.isLt, ↓reduceDIte, Fin.eta] using hk

private lemma sharpened_theorem_C_aux (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1) (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) (hy0 : 1 ≤ y 0)
    (L r : ℕ) (c : Fin r → ℤ) (B : ℕ)
    (hc_ne : c ≠ 0)
    (hker : ∀ j < L, ∑ i : Fin r, c i * (ε (i.val + j) : ℤ) = 0)
    (hB : ∀ i : Fin r, |c i| ≤ (B : ℤ)) :
    ∃ L' r' : ℕ, L ≤ L' ∧ 1 ≤ r' ∧ r' ≤ r ∧
      ((2 : ℤ) ^ (L' + (r' - 1)) ≤ (r' : ℤ) * B * 3 ^ (r' - 1) * (y 0 + 1) ∨
       (3 / 2 : ℝ) ^ L' ≤ (r' : ℝ) * B * 2 ^ (r' - 1)) := by
  induction r generalizing L with
  | zero => exact absurd (Subsingleton.elim _ _) hc_ne
  | succ s ih =>
    by_cases hZ0 : ∑ i : Fin (s + 1), c i * (y i.val : ℤ) ≠ 0
    · refine ⟨L, s + 1, le_rfl, Nat.succ_pos s, le_rfl, Or.inl ?_⟩
      have hdvd := (orbit_div_aux y ε hrec L (s + 1) c hker).2
      have hdvd_abs : (2 : ℤ) ^ L ∣ |∑ i : Fin (s + 1), c i * (y i.val : ℤ)| := by
        rcases le_or_gt 0 (∑ i : Fin (s + 1), c i * (y i.val : ℤ)) with h | h
        · rwa [abs_of_nonneg h]
        · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
      have h2L_le : (2 : ℤ) ^ L ≤ |∑ i : Fin (s + 1), c i * (y i.val : ℤ)| :=
        Int.le_of_dvd (abs_pos.mpr hZ0) hdvd_abs
      have hub := orbit_ub_aux y ε heps hrec
      have h2s_bound : ∀ i : Fin (s + 1), (2 : ℤ) ^ s * (y i.val : ℤ) ≤ 3 ^ s * (y 0 + 1) := by
        intro i
        have hi : i.val ≤ s := Nat.le_of_lt_succ i.isLt
        have h1 : 2 ^ s * y i.val ≤ 2 ^ s * (y i.val + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        have h2 : 2 ^ s * (y i.val + 1) = 2 ^ (s - i.val) * (2 ^ i.val * (y i.val + 1)) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
        have h3 : 2 ^ (s - i.val) * (2 ^ i.val * (y i.val + 1)) ≤
            3 ^ (s - i.val) * (3 ^ i.val * (y 0 + 1)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (hub i.val)
        have h4 : 3 ^ (s - i.val) * (3 ^ i.val * (y 0 + 1)) = 3 ^ s * (y 0 + 1) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
        exact_mod_cast (show 2 ^ s * y i.val ≤ 3 ^ s * (y 0 + 1) by omega)
      simp only [Nat.add_sub_cancel]
      calc (2 : ℤ) ^ (L + s) = 2 ^ s * 2 ^ L := by rw [pow_add, mul_comm]
        _ ≤ 2 ^ s * |∑ i : Fin (s + 1), c i * (y i.val : ℤ)| :=
            mul_le_mul_of_nonneg_left h2L_le (by positivity)
        _ ≤ 2 ^ s * ∑ i : Fin (s + 1), |c i * (y i.val : ℤ)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin (s + 1), (2 : ℤ) ^ s * (|c i| * (y i.val : ℤ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ y i.val)]
        _ ≤ ∑ _i : Fin (s + 1), (B : ℤ) * (3 ^ s * (y 0 + 1)) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            calc (2 : ℤ) ^ s * (|c i| * (y i.val : ℤ)) = |c i| * ((2 : ℤ) ^ s * (y i.val : ℤ)) := by ring
              _ ≤ (B : ℤ) * (3 ^ s * (y 0 + 1)) :=
                  mul_le_mul (hB i) (h2s_bound i) (by positivity) (by positivity)
        _ = ((s + 1 : ℕ) : ℤ) * B * 3 ^ s * (y 0 + 1) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    · push Not at hZ0
      by_cases hP : ∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val ≠ 0
      · refine ⟨L, s + 1, le_rfl, Nat.succ_pos s, le_rfl, Or.inr ?_⟩
        have hZL : ∑ i : Fin (s + 1), c i * (y (i.val + L) : ℤ) = 0 := by
          have hdiv := (orbit_div_aux y ε hrec L (s + 1) c hker).1
          rw [hZ0, mul_zero] at hdiv
          exact (mul_eq_zero.mp hdiv).resolve_left (by positivity)
        obtain ⟨α, R, hα, hR, htail⟩ := mahler_tail_aux y ε heps hrec hy0
        have hZL_real : ∑ i : Fin (s + 1), (c i : ℝ) * (y (i.val + L) : ℝ) = 0 := by exact_mod_cast hZL
        have hsplit : (3 / 2 : ℝ) ^ L * α * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) =
            ∑ i : Fin (s + 1), (c i : ℝ) * R (i.val + L) := by
          have h1 : ∑ i : Fin (s + 1), (c i : ℝ) * (y (i.val + L) : ℝ) =
              (3 / 2 : ℝ) ^ L * α * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) -
              ∑ i : Fin (s + 1), (c i : ℝ) * R (i.val + L) := by
            have hterm : ∀ i : Fin (s + 1), (c i : ℝ) * (y (i.val + L) : ℝ) =
                (3 / 2 : ℝ) ^ L * α * ((c i : ℝ) * (3 / 2 : ℝ) ^ i.val) -
                (c i : ℝ) * R (i.val + L) := by
              intro i; rw [htail (i.val + L), pow_add]; ring
            rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, ← Finset.mul_sum]
          linarith
        have hR_bound : |∑ i : Fin (s + 1), (c i : ℝ) * R (i.val + L)| ≤ ((s + 1 : ℕ) : ℝ) * B := by
          calc |∑ i : Fin (s + 1), (c i : ℝ) * R (i.val + L)|
              ≤ ∑ i : Fin (s + 1), |(c i : ℝ) * R (i.val + L)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin (s + 1), (B : ℝ) := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                rw [abs_mul, abs_of_nonneg (hR (i.val + L)).1]
                have hBi : |(c i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB i
                calc |(c i : ℝ)| * R (i.val + L) ≤ (B : ℝ) * 1 :=
                      mul_le_mul hBi (hR (i.val + L)).2 (hR (i.val + L)).1 (by positivity)
                  _ = (B : ℝ) := mul_one _
            _ = ((s + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        let M : ℤ := ∑ i : Fin (s + 1), c i * (3 ^ i.val * 2 ^ (s - i.val))
        have hM_cast : (M : ℝ) = (2 : ℝ) ^ s * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) := by
          rw [Finset.mul_sum]; push_cast [M]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi : i.val ≤ s := Nat.le_of_lt_succ i.isLt
          have hpow : (2 : ℝ) ^ s = 2 ^ (s - i.val) * 2 ^ i.val := by
            rw [← pow_add, Nat.sub_add_cancel hi]
          rw [div_pow, hpow]
          have h2i : (2 : ℝ) ^ i.val ≠ 0 := by positivity
          field_simp [h2i]
        have hM_ne : M ≠ 0 := by
          intro hM0
          have h0 : (M : ℝ) = 0 := by exact_mod_cast hM0
          rw [hM_cast] at h0
          exact hP ((mul_eq_zero.mp h0).resolve_left (by positivity))
        have h1_le_absM : (1 : ℝ) ≤ (2 : ℝ) ^ s * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| := by
          have h1 : (1 : ℝ) ≤ |(M : ℝ)| := by exact_mod_cast Int.one_le_abs hM_ne
          rwa [hM_cast, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s)] at h1
        have hstep1 : (3 / 2 : ℝ) ^ L * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| ≤
            ((s + 1 : ℕ) : ℝ) * B := by
          have hprod : (3 / 2 : ℝ) ^ L * α * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| ≤
              ((s + 1 : ℕ) : ℝ) * B := by
            have hpos : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ L * α := mul_nonneg (by positivity) (by linarith)
            calc (3 / 2 : ℝ) ^ L * α * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val|
                = |(3 / 2 : ℝ) ^ L * α * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val)| := by
                  rw [abs_mul, abs_of_nonneg hpos]
              _ = |∑ i : Fin (s + 1), (c i : ℝ) * R (i.val + L)| := by rw [hsplit]
              _ ≤ ((s + 1 : ℕ) : ℝ) * B := hR_bound
          have hle : (3 / 2 : ℝ) ^ L * 1 * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| ≤
              (3 / 2 : ℝ) ^ L * α * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| := by gcongr
          linarith
        simp only [Nat.add_sub_cancel]
        calc (3 / 2 : ℝ) ^ L = (3 / 2 : ℝ) ^ L * 1 := (mul_one _).symm
          _ ≤ (3 / 2 : ℝ) ^ L * ((2 : ℝ) ^ s * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val|) :=
              mul_le_mul_of_nonneg_left h1_le_absM (by positivity)
          _ = (2 : ℝ) ^ s * ((3 / 2 : ℝ) ^ L * |∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val|) := by ring
          _ ≤ (2 : ℝ) ^ s * (((s + 1 : ℕ) : ℝ) * B) := mul_le_mul_of_nonneg_left hstep1 (by positivity)
          _ = ((s + 1 : ℕ) : ℝ) * B * 2 ^ s := by ring
      · push Not at hP
        obtain ⟨q, hqc⟩ := shiftDiffAux_exists c hP
        have hq_ne : q ≠ 0 := by
          intro hq0; apply hc_ne; rw [← hqc, hq0]; ext i; simp [shiftDiffAux]
        have hZj : ∀ j, ∑ i : Fin (s + 1), c i * (y (i.val + j) : ℤ) =
            ∑ k : Fin s, q k * (ε (k.val + j) : ℤ) := by
          intro j
          rw [← hqc]
          have hs := shiftDiffAux_sum (R := ℤ) q (fun t => (y (t + j) : ℤ))
          simp only [Int.cast_id] at hs
          rw [hs]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have hr : (2 : ℤ) * y (k.val + j + 1) = 3 * y (k.val + j) + ε (k.val + j) := by
            exact_mod_cast hrec (k.val + j)
          rw [show k.val + 1 + j = k.val + j + 1 by omega]
          have hdiff : (2 : ℤ) * y (k.val + j + 1) - 3 * y (k.val + j) = ε (k.val + j) := by linarith
          rw [hdiff]
        have hq_ker : ∀ j < L + 1, ∑ k : Fin s, q k * (ε (k.val + j) : ℤ) = 0 := by
          intro j hj
          rw [← hZj j]
          have hdiv := (orbit_div_aux y ε hrec j (s + 1) c
            (fun m hm => hker m (by omega))).1
          rw [hZ0, mul_zero] at hdiv
          exact (mul_eq_zero.mp hdiv).resolve_left (by positivity)
        have hq_B : ∀ k : Fin s, |q k| ≤ (B : ℤ) :=
          shiftDiffAux_linf q B (by simpa [hqc] using hB)
        obtain ⟨L', r', hLle, hrpos, hrle, hbound⟩ := ih (L + 1) q hq_ne hq_ker hq_B
        exact ⟨L', r', by omega, hrpos, by omega, hbound⟩

private lemma three_halves_pow_ge_linear (n : ℕ) : (1 : ℝ) + (n : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hnonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith

/-- **Target 3b (`orbit_infinitely_many_nonsingular_hankel` — Theorem 3B):**
For every positive orbit `2 y_{t+1} = 3 y_t + ε_t` (`y 0 ≥ 1`, `ε t ≤ 1`), there exist
infinitely many nonsingular square Hankel minors: `∀ N, ∃ d ≥ N, det(W_{d, d}) ≠ 0`. -/
theorem orbit_infinitely_many_nonsingular_hankel (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0) :
    ∀ N : ℕ, ∃ d ≥ N, (hankelMat ε d).det ≠ 0 := by
  intro N
  by_contra hnot
  push Not at hnot
  have hdet0 : (hankelMat ε 0).det ≠ 0 := by
    simp [hankelMat]
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    exact hdet0 (hnot 0 (by omega))
  let S : Finset ℕ := (Finset.range N).filter (fun d => (hankelMat ε d).det ≠ 0)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN_pos, hdet0⟩⟩
  let d₀ := S.max' hS_ne
  have hd₀_mem : d₀ ∈ S := Finset.max'_mem S hS_ne
  have hd₀_det : (hankelMat ε d₀).det ≠ 0 := (Finset.mem_filter.mp hd₀_mem).2
  have hd₀_gt : ∀ d > d₀, (hankelMat ε d).det = 0 := by
    intro d hd
    by_cases hlt : d < N
    · by_contra hne
      have hmem : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hne⟩
      have hle : d ≤ d₀ := Finset.le_max' S d hmem
      omega
    · exact hnot d (by omega)
  obtain ⟨α, hα⟩ := frobenius_hankel_persistence ε d₀ hd₀_det hd₀_gt
  -- Clear denominators of α : Fin d₀ → ℚ
  let D : ℕ := ∏ j : Fin d₀, (α j).den
  have hD_pos : 0 < D := Finset.prod_pos (fun j _ => (α j).pos)
  let c : Fin (d₀ + 1) → ℤ := fun i =>
    if h : i.val < d₀ then
      (α ⟨i.val, h⟩).num * ((D / (α ⟨i.val, h⟩).den : ℕ) : ℤ)
    else -(D : ℤ)
  have hc_ne : c ≠ 0 := by
    intro h0
    have hlast := congr_fun h0 (Fin.last d₀)
    simp only [c, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Pi.zero_apply] at hlast
    omega
  have hc_cast : ∀ j : Fin d₀, (c j.castSucc : ℚ) = (D : ℚ) * α j := by
    intro j
    simp only [c, Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
    have hdvd : (α j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hden_ne : ((α j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (α j).den_nz
    have hdiv : ((D / (α j).den : ℕ) : ℚ) * ((α j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Int.cast_mul, Int.cast_natCast]
    have hq : α j = ((α j).num : ℚ) / ((α j).den : ℚ) := (Rat.num_div_den (α j)).symm
    conv_rhs => rw [hq]
    field_simp [hden_ne]
    rw [mul_comm ((α j).num : ℚ) (D : ℚ), ← hdiv]
    ring
  have hc_ker : ∀ m : ℕ, ∑ i : Fin (d₀ + 1), c i * (ε (i.val + m) : ℤ) = 0 := by
    intro m
    have hQ : (∑ i : Fin (d₀ + 1), (c i : ℚ) * (ε (i.val + m) : ℚ)) = 0 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (c (Fin.last d₀) : ℚ) = -(D : ℚ) := by
        simp [c]
      rw [hlast, Fin.val_last]
      have hsum : ∑ j : Fin d₀, (c j.castSucc : ℚ) * (ε (j.castSucc.val + m) : ℚ) =
          (D : ℚ) * ∑ j : Fin d₀, α j * (ε (m + j.val) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hc_cast j, Fin.val_castSucc, Nat.add_comm j.val m]
        ring
      rw [hsum, ← hα m, Nat.add_comm d₀ m]
      ring
    exact_mod_cast hQ
  let B : ℕ := ∑ i : Fin (d₀ + 1), (c i).natAbs
  have hB : ∀ i : Fin (d₀ + 1), |c i| ≤ (B : ℤ) := by
    intro i
    have hle : (c i).natAbs ≤ B :=
      Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have habs : |c i| = ((c i).natAbs : ℤ) := Int.abs_eq_natAbs (c i)
    rw [habs]
    exact_mod_cast hle
  -- Choose L large enough to contradict both branches of Sharpened Theorem C
  let M_ub : ℕ := (d₀ + 1) * B * 3 ^ d₀ * (y 0 + 1)
  let L : ℕ := 2 * (M_ub + 1) + 2
  obtain ⟨L', r', hLle, hrpos, hrle, hbound⟩ :=
    sharpened_theorem_C_aux y ε heps hrec hy0 L (d₀ + 1) c B hc_ne
      (fun j _ => hc_ker j) hB
  rcases hbound with hbr1 | hbr2
  · have h2L_le : (2 : ℤ) ^ L ≤ (2 : ℤ) ^ (L' + (r' - 1)) := by
      gcongr; norm_num; omega
    have hrhs_le : (r' : ℤ) * B * 3 ^ (r' - 1) * (y 0 + 1) ≤ (M_ub : ℤ) := by
      have h1 : r' ≤ d₀ + 1 := hrle
      have h2 : 3 ^ (r' - 1) ≤ 3 ^ d₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hnat : r' * B * 3 ^ (r' - 1) * (y 0 + 1) ≤ (d₀ + 1) * B * 3 ^ d₀ * (y 0 + 1) := by
        gcongr
      exact_mod_cast hnat
    have hL_lt : (L : ℤ) < (2 : ℤ) ^ L := by exact_mod_cast Nat.lt_two_pow_self
    omega
  · have hpow_le : (3 / 2 : ℝ) ^ L ≤ (3 / 2 : ℝ) ^ L' :=
      pow_le_pow_right₀ (by norm_num) hLle
    have hlin : (1 : ℝ) + (L : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ L := three_halves_pow_ge_linear L
    have hrhs_le : (r' : ℝ) * B * 2 ^ (r' - 1) ≤ (M_ub : ℝ) := by
      have h1 : r' ≤ d₀ + 1 := hrle
      have h2 : 2 ^ (r' - 1) ≤ 3 ^ d₀ := by
        calc 2 ^ (r' - 1) ≤ 3 ^ (r' - 1) := Nat.pow_le_pow_left (by norm_num) _
          _ ≤ 3 ^ d₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hnat : r' * B * 2 ^ (r' - 1) ≤ (d₀ + 1) * B * 3 ^ d₀ * (y 0 + 1) := by
        calc r' * B * 2 ^ (r' - 1) ≤ (d₀ + 1) * B * 3 ^ d₀ := by gcongr
          _ = (d₀ + 1) * B * 3 ^ d₀ * 1 := (mul_one _).symm
          _ ≤ (d₀ + 1) * B * 3 ^ d₀ * (y 0 + 1) := by gcongr; omega
      exact_mod_cast hnat
    have hL_cast : (L : ℝ) = 2 * ((M_ub : ℝ) + 1) + 2 := by
      dsimp only [L]; push_cast; ring
    linarith

/-! ## Target 4: Pair-Balanced Codimension ≤ 1 via 3-Window Proof (Theorem 2) -/

/-- A `{K, K+1}` gap word `ε` is *pair-balanced* with bit-word `b : ℕ → ℕ` (`b m ≤ 1`)
and block length `a = 2K + 1` if in each block `m`, `ε` is `1` at offset `0`, `1 - b m` at
offset `K`, `b m` at offset `K + 1`, and `0` at all other offsets `< 2K + 1`. -/
def IsPairBalanced (K : ℕ) (b ε : ℕ → ℕ) : Prop :=
  (∀ m, b m ≤ 1) ∧
  (∀ m t, t < 2 * K + 1 →
    ε (m * (2 * K + 1) + t) =
      if t = 0 then 1
      else if t = K then 1 - b m
      else if t = K + 1 then b m
      else 0)

/-- Finite-dimensional duality: if `w` annihilates every vector `v` supported on `S` that lies
in `ker(W)`, then `w` agrees on `S` with some vector in `rowspace(W)`. -/
private lemma exists_rowspace_agree_on_subset {r L : ℕ} (W : Fin L → Fin r → ℚ)
    (S : Finset (Fin r)) (w : Fin r → ℚ)
    (hperp : ∀ v : Fin r → ℚ,
      (∀ i, i ∉ S → v i = 0) →
      (∀ j : Fin L, ∑ i : Fin r, v i * W j i = 0) →
      ∑ i : Fin r, v i * w i = 0) :
    ∃ c : Fin L → ℚ, ∀ i ∈ S, w i = ∑ j : Fin L, c j * W j i := by
  let T : (S → ℚ) →ₗ[ℚ] (Fin L → ℚ) :=
    { toFun := fun v j => ∑ i : S, v i * W j i.val
      map_add' := fun u v => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by ext j; simp [mul_assoc, Finset.mul_sum] }
  let f : (S → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => ∑ i : S, v i * w i.val
      map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [mul_assoc, Finset.mul_sum] }
  have hker : LinearMap.ker T ≤ LinearMap.ker f := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    let v_ext : Fin r → ℚ := fun i => if h : i ∈ S then v ⟨i, h⟩ else 0
    have hsupp : ∀ i, i ∉ S → v_ext i = 0 := fun i hi => by simp [v_ext, hi]
    have hW : ∀ j : Fin L, ∑ i : Fin r, v_ext i * W j i = 0 := by
      intro j
      have hj := congr_fun hv j
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj
      rw [← hj]
      have h1 : ∑ i : Fin r, v_ext i * W j i =
          ∑ i ∈ S, v_ext i * W j i := by
        refine (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)).symm
        simp [v_ext, hi]
      rw [h1, ← Finset.sum_coe_sort S (fun i => v_ext i * W j i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [v_ext, i.property]
    have hw0 := hperp v_ext hsupp hW
    have h2 : ∑ i : Fin r, v_ext i * w i = ∑ i : S, v i * w i.val := by
      have h1 : ∑ i : Fin r, v_ext i * w i = ∑ i ∈ S, v_ext i * w i := by
        refine (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)).symm
        simp [v_ext, hi]
      rw [h1, ← Finset.sum_coe_sort S (fun i => v_ext i * w i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [v_ext, i.property]
    simpa [f, h2] using hw0
  let fq : ((S → ℚ) ⧸ LinearMap.ker T) →ₗ[ℚ] ℚ := (LinearMap.ker T).liftQ f hker
  let Tq : ((S → ℚ) ⧸ LinearMap.ker T) →ₗ[ℚ] (Fin L → ℚ) := (LinearMap.ker T).liftQ T le_rfl
  obtain ⟨L_inv, hL_inv⟩ := Tq.exists_leftInverse_of_injective
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  let φ : (Fin L → ℚ) →ₗ[ℚ] ℚ := fq.comp L_inv
  have hφ : ∀ v : S → ℚ, φ (T v) = f v := by
    intro v
    have h1 : T v = Tq (Submodule.Quotient.mk v) := rfl
    rw [h1]
    change fq (L_inv (Tq (Submodule.Quotient.mk v))) = f v
    have h2 : L_inv (Tq (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v :=
      LinearMap.congr_fun hL_inv (Submodule.Quotient.mk v)
    rw [h2]
    rfl
  let c : Fin L → ℚ := fun j => φ (Pi.single j 1)
  refine ⟨c, fun i hi => ?_⟩
  let ei : S → ℚ := Pi.single ⟨i, hi⟩ 1
  have hfi : f ei = w i := by
    change ∑ k : S, ei k * w k.val = w i
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp [ei]
    · intro k _ hk; simp [ei, Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hTi : T ei = ∑ j : Fin L, (W j i) • Pi.single j (1 : ℚ) := by
    ext j
    change ∑ k : S, ei k * W j k.val = (∑ j' : Fin L, (W j' i) • Pi.single j' (1 : ℚ)) j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · rw [Finset.sum_eq_single j]
      · simp [ei]
      · intro k _ hk; simp [Pi.single_eq_of_ne (Ne.symm hk)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [ei, Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hfi, ← hφ ei, hTi, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Evaluation of a row-combination `c : Fin P → Fin (2K + 1) → ℚ` on a pair-balanced word at
position `q * (2K + 1) + α`, split into the four residue regimes `α = 0`, `1 ≤ α ≤ K`,
`α = K + 1`, and `K + 2 ≤ α ≤ 2K`. -/
private lemma pairBalanced_eps_val (K : ℕ) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε) (q p : ℕ) (α δ : Fin (2 * K + 1)) :
    (ε ((q * (2 * K + 1) + α.val) + (p * (2 * K + 1) + δ.val)) : ℚ) =
      if α.val + δ.val < 2 * K + 1 then
        if α.val + δ.val = 0 then 1
        else if α.val + δ.val = K then 1 - (b (q + p) : ℚ)
        else if α.val + δ.val = K + 1 then (b (q + p) : ℚ)
        else 0
      else
        if α.val + δ.val = 2 * K + 1 then 1
        else if α.val + δ.val = 2 * K + 1 + K then 1 - (b (q + p + 1) : ℚ)
        else if α.val + δ.val = 2 * K + 1 + K + 1 then (b (q + p + 1) : ℚ)
        else 0 := by
  have hαlt := α.isLt; have hδlt := δ.isLt
  by_cases hlt : α.val + δ.val < 2 * K + 1
  · simp only [hlt, ↓reduceIte]
    have hidx : (q * (2 * K + 1) + α.val) + (p * (2 * K + 1) + δ.val) =
        (q + p) * (2 * K + 1) + (α.val + δ.val) := by ring
    rw [hidx, hpb.2 (q + p) (α.val + δ.val) hlt]
    have hb : b (q + p) ≤ 1 := hpb.1 (q + p)
    split_ifs <;> simp [Nat.cast_sub hb]
  · simp only [hlt, ↓reduceIte]
    have hsub_lt : α.val + δ.val - (2 * K + 1) < 2 * K + 1 := by omega
    have hidx : (q * (2 * K + 1) + α.val) + (p * (2 * K + 1) + δ.val) =
        (q + p + 1) * (2 * K + 1) + (α.val + δ.val - (2 * K + 1)) := by
      have h1 : (q + p + 1) * (2 * K + 1) = q * (2 * K + 1) + p * (2 * K + 1) + (2 * K + 1) := by ring
      omega
    rw [hidx, hpb.2 (q + p + 1) (α.val + δ.val - (2 * K + 1)) hsub_lt]
    have hb : b (q + p + 1) ≤ 1 := hpb.1 (q + p + 1)
    have h0 : (α.val + δ.val - (2 * K + 1) = 0) ↔ (α.val + δ.val = 2 * K + 1) := by omega
    have hK' : (α.val + δ.val - (2 * K + 1) = K) ↔ (α.val + δ.val = 2 * K + 1 + K) := by omega
    have hK1 : (α.val + δ.val - (2 * K + 1) = K + 1) ↔ (α.val + δ.val = 2 * K + 1 + K + 1) := by omega
    simp only [h0, hK', hK1]
    split_ifs <;> simp [Nat.cast_sub hb]

private lemma pairBalanced_eval_zero (K P : ℕ) (hK : 3 ≤ K) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε) (c : Fin P → Fin (2 * K + 1) → ℚ) (q : ℕ) :
    (∑ p : Fin P, ∑ δ : Fin (2 * K + 1),
        c p δ * (ε ((q * (2 * K + 1) + 0) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      ((∑ p : Fin P, c p ⟨0, by omega⟩) + (∑ p : Fin P, c p ⟨K, by omega⟩)) +
      ∑ p : Fin P, (c p ⟨K + 1, by omega⟩ - c p ⟨K, by omega⟩) * (b (q + p.val) : ℚ) := by
  have hinner : ∀ p : Fin P,
      (∑ δ : Fin (2 * K + 1),
          c p δ * (ε ((q * (2 * K + 1) + 0) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      c p ⟨0, by omega⟩ + c p ⟨K, by omega⟩ * (1 - (b (q + p.val) : ℚ)) +
      c p ⟨K + 1, by omega⟩ * (b (q + p.val) : ℚ) := by
    intro p
    have hv := fun δ => pairBalanced_eps_val K b ε hpb q p.val ⟨0, by omega⟩ δ
    simp_rw [hv]
    let δ₀ : Fin (2 * K + 1) := ⟨0, by omega⟩
    let δ₁ : Fin (2 * K + 1) := ⟨K, by omega⟩
    let δ₂ : Fin (2 * K + 1) := ⟨K + 1, by omega⟩
    have hsupp : ∀ δ : Fin (2 * K + 1), δ ∉ ({δ₀, δ₁, δ₂} : Finset (Fin (2 * K + 1))) →
        c p δ * (if 0 + δ.val < 2 * K + 1 then
          if 0 + δ.val = 0 then (1 : ℚ)
          else if 0 + δ.val = K then 1 - (b (q + p.val) : ℚ)
          else if 0 + δ.val = K + 1 then (b (q + p.val) : ℚ)
          else 0
        else
          if 0 + δ.val = 2 * K + 1 then 1
          else if 0 + δ.val = 2 * K + 1 + K then 1 - (b (q + p.val + 1) : ℚ)
          else if 0 + δ.val = 2 * K + 1 + K + 1 then (b (q + p.val + 1) : ℚ)
          else 0) = 0 := by
      intro δ hδ
      have hδlt := δ.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hδ
      have hne0 : δ.val ≠ 0 := fun h => hδ.1 (Fin.ext h)
      have hneK : δ.val ≠ K := fun h => hδ.2.1 (Fin.ext h)
      have hneK1 : δ.val ≠ K + 1 := fun h => hδ.2.2 (Fin.ext h)
      split_ifs <;> first | exact mul_zero _ | (exfalso; omega)
    rw [← Finset.sum_subset (Finset.subset_univ {δ₀, δ₁, δ₂}) (fun δ _ hδ => hsupp δ hδ)]
    have h01 : δ₀ ≠ δ₁ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₁] at this; omega
    have h02 : δ₀ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₂] at this; omega
    have h12 : δ₁ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₁, δ₂] at this; omega
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp only [δ₀, δ₁, δ₂, zero_add, show 0 < 2 * K + 1 by omega, show K < 2 * K + 1 by omega,
      show K + 1 < 2 * K + 1 by omega, show K ≠ 0 by omega, show K + 1 ≠ 0 by omega,
      show K + 1 ≠ K by omega, ↓reduceIte, mul_one]
    ring
  simp_rw [hinner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => by ring)

private lemma pairBalanced_eval_le_K (K P : ℕ) (hK : 3 ≤ K) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε) (c : Fin P → Fin (2 * K + 1) → ℚ) (q : ℕ)
    (α : Fin (2 * K + 1)) (h0 : α.val ≠ 0) (hleK : α.val ≤ K) :
    (∑ p : Fin P, ∑ δ : Fin (2 * K + 1),
        c p δ * (ε ((q * (2 * K + 1) + α.val) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      ((∑ p : Fin P, c p ⟨2 * K + 1 - α.val, by omega⟩) +
       (∑ p : Fin P, c p ⟨K - α.val, by omega⟩)) +
      ∑ p : Fin P, (c p ⟨K + 1 - α.val, by omega⟩ - c p ⟨K - α.val, by omega⟩) *
        (b (q + p.val) : ℚ) := by
  have hinner : ∀ p : Fin P,
      (∑ δ : Fin (2 * K + 1),
          c p δ * (ε ((q * (2 * K + 1) + α.val) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      c p ⟨2 * K + 1 - α.val, by omega⟩ +
      c p ⟨K - α.val, by omega⟩ * (1 - (b (q + p.val) : ℚ)) +
      c p ⟨K + 1 - α.val, by omega⟩ * (b (q + p.val) : ℚ) := by
    intro p
    simp_rw [pairBalanced_eps_val K b ε hpb q p.val α]
    let δ₀ : Fin (2 * K + 1) := ⟨2 * K + 1 - α.val, by omega⟩
    let δ₁ : Fin (2 * K + 1) := ⟨K - α.val, by omega⟩
    let δ₂ : Fin (2 * K + 1) := ⟨K + 1 - α.val, by omega⟩
    have hsupp : ∀ δ : Fin (2 * K + 1), δ ∉ ({δ₀, δ₁, δ₂} : Finset (Fin (2 * K + 1))) →
        c p δ * (if α.val + δ.val < 2 * K + 1 then
          if α.val + δ.val = 0 then (1 : ℚ)
          else if α.val + δ.val = K then 1 - (b (q + p.val) : ℚ)
          else if α.val + δ.val = K + 1 then (b (q + p.val) : ℚ)
          else 0
        else
          if α.val + δ.val = 2 * K + 1 then 1
          else if α.val + δ.val = 2 * K + 1 + K then 1 - (b (q + p.val + 1) : ℚ)
          else if α.val + δ.val = 2 * K + 1 + K + 1 then (b (q + p.val + 1) : ℚ)
          else 0) = 0 := by
      intro δ hδ
      have hδlt := δ.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hδ
      have hne0 : δ.val ≠ 2 * K + 1 - α.val := fun h => hδ.1 (Fin.ext h)
      have hne1 : δ.val ≠ K - α.val := fun h => hδ.2.1 (Fin.ext h)
      have hne2 : δ.val ≠ K + 1 - α.val := fun h => hδ.2.2 (Fin.ext h)
      split_ifs <;> first | exact mul_zero _ | (exfalso; omega)
    rw [← Finset.sum_subset (Finset.subset_univ {δ₀, δ₁, δ₂}) (fun δ _ hδ => hsupp δ hδ)]
    have h01 : δ₀ ≠ δ₁ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₁] at this; omega
    have h02 : δ₀ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₂] at this; omega
    have h12 : δ₁ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₁, δ₂] at this; omega
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    have s0 : α.val + δ₀.val = 2 * K + 1 := by dsimp [δ₀]; omega
    have s1 : α.val + δ₁.val = K := by dsimp [δ₁]; omega
    have s2 : α.val + δ₂.val = K + 1 := by dsimp [δ₂]; omega
    simp only [s0, s1, s2, lt_self_iff_false, show K < 2 * K + 1 by omega,
      show K + 1 < 2 * K + 1 by omega, show K ≠ 0 by omega, show K + 1 ≠ 0 by omega,
      show K + 1 ≠ K by omega, ↓reduceIte, mul_one]
    ring
  simp_rw [hinner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => by ring)

private lemma pairBalanced_eval_K1 (K P : ℕ) (hK : 3 ≤ K) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε) (c : Fin P → Fin (2 * K + 1) → ℚ) (q : ℕ) :
    (∑ p : Fin P, ∑ δ : Fin (2 * K + 1),
        c p δ * (ε ((q * (2 * K + 1) + (K + 1)) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      ((∑ p : Fin P, c p ⟨K, by omega⟩) + (∑ p : Fin P, c p ⟨2 * K, by omega⟩)) +
      (∑ p : Fin P, c p ⟨0, by omega⟩ * (b (q + p.val) : ℚ)) -
      (∑ p : Fin P, c p ⟨2 * K, by omega⟩ * (b (q + p.val + 1) : ℚ)) := by
  have hinner : ∀ p : Fin P,
      (∑ δ : Fin (2 * K + 1),
          c p δ * (ε ((q * (2 * K + 1) + (K + 1)) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      c p ⟨K, by omega⟩ + c p ⟨2 * K, by omega⟩ * (1 - (b (q + p.val + 1) : ℚ)) +
      c p ⟨0, by omega⟩ * (b (q + p.val) : ℚ) := by
    intro p
    have hv := fun δ => pairBalanced_eps_val K b ε hpb q p.val ⟨K + 1, by omega⟩ δ
    simp_rw [hv]
    let δ₀ : Fin (2 * K + 1) := ⟨K, by omega⟩
    let δ₁ : Fin (2 * K + 1) := ⟨2 * K, by omega⟩
    let δ₂ : Fin (2 * K + 1) := ⟨0, by omega⟩
    have hsupp : ∀ δ : Fin (2 * K + 1), δ ∉ ({δ₀, δ₁, δ₂} : Finset (Fin (2 * K + 1))) →
        c p δ * (if K + 1 + δ.val < 2 * K + 1 then
          if K + 1 + δ.val = 0 then (1 : ℚ)
          else if K + 1 + δ.val = K then 1 - (b (q + p.val) : ℚ)
          else if K + 1 + δ.val = K + 1 then (b (q + p.val) : ℚ)
          else 0
        else
          if K + 1 + δ.val = 2 * K + 1 then 1
          else if K + 1 + δ.val = 2 * K + 1 + K then 1 - (b (q + p.val + 1) : ℚ)
          else if K + 1 + δ.val = 2 * K + 1 + K + 1 then (b (q + p.val + 1) : ℚ)
          else 0) = 0 := by
      intro δ hδ
      have hδlt := δ.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hδ
      have hne0 : δ.val ≠ K := fun h => hδ.1 (Fin.ext h)
      have hne1 : δ.val ≠ 2 * K := fun h => hδ.2.1 (Fin.ext h)
      have hne2 : δ.val ≠ 0 := fun h => hδ.2.2 (Fin.ext h)
      split_ifs <;> first | exact mul_zero _ | (exfalso; omega)
    rw [← Finset.sum_subset (Finset.subset_univ {δ₀, δ₁, δ₂}) (fun δ _ hδ => hsupp δ hδ)]
    have h01 : δ₀ ≠ δ₁ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₁] at this; omega
    have h02 : δ₀ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₂] at this; omega
    have h12 : δ₁ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₁, δ₂] at this; omega
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    have s0 : K + 1 + δ₀.val = 2 * K + 1 := by dsimp [δ₀]; omega
    have s1 : K + 1 + δ₁.val = 2 * K + 1 + K := by dsimp [δ₁]; omega
    have s2 : K + 1 + δ₂.val = K + 1 := rfl
    simp only [s0, s1, s2, lt_self_iff_false, show ¬ (2 * K + 1 + K < 2 * K + 1) by omega,
      show K + 1 < 2 * K + 1 by omega, show K + 1 ≠ 0 by omega, show K + 1 ≠ K by omega,
      show 2 * K + 1 + K ≠ 2 * K + 1 by omega, ↓reduceIte, mul_one]
    ring
  simp_rw [hinner, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p _ => by ring)

private lemma pairBalanced_eval_gt_K1 (K P : ℕ) (hK : 3 ≤ K) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε) (c : Fin P → Fin (2 * K + 1) → ℚ) (q : ℕ)
    (α : Fin (2 * K + 1)) (hgt : K + 2 ≤ α.val) :
    (∑ p : Fin P, ∑ δ : Fin (2 * K + 1),
        c p δ * (ε ((q * (2 * K + 1) + α.val) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      ((∑ p : Fin P, c p ⟨2 * K + 1 - α.val, by have := α.isLt; omega⟩) +
       (∑ p : Fin P, c p ⟨2 * K + 1 + K - α.val, by have := α.isLt; omega⟩)) +
      ∑ p : Fin P, (c p ⟨2 * K + 1 + K + 1 - α.val, by have := α.isLt; omega⟩ -
        c p ⟨2 * K + 1 + K - α.val, by have := α.isLt; omega⟩) * (b (q + p.val + 1) : ℚ) := by
  have hαlt := α.isLt
  have hinner : ∀ p : Fin P,
      (∑ δ : Fin (2 * K + 1),
          c p δ * (ε ((q * (2 * K + 1) + α.val) + (p.val * (2 * K + 1) + δ.val)) : ℚ)) =
      c p ⟨2 * K + 1 - α.val, by omega⟩ +
      c p ⟨2 * K + 1 + K - α.val, by omega⟩ * (1 - (b (q + p.val + 1) : ℚ)) +
      c p ⟨2 * K + 1 + K + 1 - α.val, by omega⟩ * (b (q + p.val + 1) : ℚ) := by
    intro p
    simp_rw [pairBalanced_eps_val K b ε hpb q p.val α]
    let δ₀ : Fin (2 * K + 1) := ⟨2 * K + 1 - α.val, by omega⟩
    let δ₁ : Fin (2 * K + 1) := ⟨2 * K + 1 + K - α.val, by omega⟩
    let δ₂ : Fin (2 * K + 1) := ⟨2 * K + 1 + K + 1 - α.val, by omega⟩
    have hsupp : ∀ δ : Fin (2 * K + 1), δ ∉ ({δ₀, δ₁, δ₂} : Finset (Fin (2 * K + 1))) →
        c p δ * (if α.val + δ.val < 2 * K + 1 then
          if α.val + δ.val = 0 then (1 : ℚ)
          else if α.val + δ.val = K then 1 - (b (q + p.val) : ℚ)
          else if α.val + δ.val = K + 1 then (b (q + p.val) : ℚ)
          else 0
        else
          if α.val + δ.val = 2 * K + 1 then 1
          else if α.val + δ.val = 2 * K + 1 + K then 1 - (b (q + p.val + 1) : ℚ)
          else if α.val + δ.val = 2 * K + 1 + K + 1 then (b (q + p.val + 1) : ℚ)
          else 0) = 0 := by
      intro δ hδ
      have hδlt := δ.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hδ
      have hne0 : δ.val ≠ 2 * K + 1 - α.val := fun h => hδ.1 (Fin.ext h)
      have hne1 : δ.val ≠ 2 * K + 1 + K - α.val := fun h => hδ.2.1 (Fin.ext h)
      have hne2 : δ.val ≠ 2 * K + 1 + K + 1 - α.val := fun h => hδ.2.2 (Fin.ext h)
      split_ifs <;> first | exact mul_zero _ | (exfalso; omega)
    rw [← Finset.sum_subset (Finset.subset_univ {δ₀, δ₁, δ₂}) (fun δ _ hδ => hsupp δ hδ)]
    have h01 : δ₀ ≠ δ₁ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₁] at this; omega
    have h02 : δ₀ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₀, δ₂] at this; omega
    have h12 : δ₁ ≠ δ₂ := fun h => by have := congr_arg Fin.val h; dsimp [δ₁, δ₂] at this; omega
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    have s0 : α.val + δ₀.val = 2 * K + 1 := by dsimp [δ₀]; omega
    have s1 : α.val + δ₁.val = 2 * K + 1 + K := by dsimp [δ₁]; omega
    have s2 : α.val + δ₂.val = 2 * K + 1 + K + 1 := by dsimp [δ₂]; omega
    simp only [s0, s1, s2, lt_self_iff_false, show ¬ (2 * K + 1 + K < 2 * K + 1) by omega,
      show ¬ (2 * K + 1 + K + 1 < 2 * K + 1) by omega, show 2 * K + 1 + K ≠ 2 * K + 1 by omega,
      show 2 * K + 1 + K + 1 ≠ 2 * K + 1 by omega,
      show 2 * K + 1 + K + 1 ≠ 2 * K + 1 + K by omega, ↓reduceIte, mul_one]
    ring
  simp_rw [hinner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => by ring)

/-- Telescoping identity: if `∑ A_p = ∑ B_p`, then
`∑ p, t p * (x p - x (p + 1)) = ∑ p, A p * x p - ∑ p, B p * x (p + 1)`
where `t p = (∑ r ≤ p, A r) - (∑ r < p, B r)`. -/
private lemma telescoping_diff_sum {P : ℕ} (A B : Fin P → ℚ) (x : ℕ → ℚ)
    (hsum : ∑ p : Fin P, A p = ∑ p : Fin P, B p) :
    let t : Fin P → ℚ := fun p =>
      (∑ r ∈ Finset.univ.filter (fun r : Fin P => r.val ≤ p.val), A r) -
      (∑ r ∈ Finset.univ.filter (fun r : Fin P => r.val < p.val), B r)
    ∑ p : Fin P, t p * (x p.val - x (p.val + 1)) =
      ∑ p : Fin P, A p * x p.val - ∑ p : Fin P, B p * x (p.val + 1) := by
  intro t
  cases P with
  | zero => simp
  | succ m =>
    have hsplit : ∑ p : Fin (m + 1), t p * (x p.val - x (p.val + 1)) =
        (∑ p : Fin (m + 1), t p * x p.val) - (∑ p : Fin (m + 1), t p * x (p.val + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    rw [hsplit]
    rw [Fin.sum_univ_succ (f := fun p : Fin (m + 1) => t p * x p.val)]
    rw [Fin.sum_univ_castSucc (f := fun p : Fin (m + 1) => t p * x (p.val + 1))]
    rw [Fin.sum_univ_succ (f := fun p : Fin (m + 1) => A p * x p.val)]
    rw [Fin.sum_univ_castSucc (f := fun p : Fin (m + 1) => B p * x (p.val + 1))]
    have ht0 : t 0 = A 0 := by
      dsimp only [t]
      have h1 : Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ (0 : Fin (m + 1)).val) = {0} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact Fin.ext (Nat.le_zero.mp h)
        · intro h; subst h; exact le_rfl
      have h2 : Finset.univ.filter (fun r : Fin (m + 1) => r.val < (0 : Fin (m + 1)).val) = ∅ := by
        ext r; simp
      rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, sub_zero]
    have ht_last : t (Fin.last m) = B (Fin.last m) := by
      dsimp only [t]
      simp only [Fin.val_last]
      have h1 : Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ m) = Finset.univ := by
        ext r; simp [Nat.le_of_lt_succ r.isLt]
      have h2 : Finset.univ.filter (fun r : Fin (m + 1) => r.val < m) =
          Finset.univ.erase (Fin.last m) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro hlt h; subst h; simp at hlt
        · intro hne
          have hnv : r.val ≠ m := fun h => hne (Fin.ext h)
          have hlt := r.isLt
          omega
      rw [h1, h2, hsum, ← Finset.add_sum_erase _ B (Finset.mem_univ (Fin.last m))]
      ring
    have ht_step : ∀ k : Fin m, t k.succ - t k.castSucc = A k.succ - B k.castSucc := by
      intro k
      dsimp only [t]
      have hA : ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ k.val + 1), A r =
          A k.succ + ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ k.val), A r := by
        have hins : Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ k.val + 1) =
            insert k.succ (Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ k.val)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.val_succ]; omega
        rw [hins, Finset.sum_insert]
        simp [Fin.val_succ]
      have hB : ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.val < k.val + 1), B r =
          B k.castSucc + ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.val < k.val), B r := by
        have hins : Finset.univ.filter (fun r : Fin (m + 1) => r.val < k.val + 1) =
            insert k.castSucc (Finset.univ.filter (fun r : Fin (m + 1) => r.val < k.val)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.val_castSucc]; omega
        rw [hins, Finset.sum_insert]
        simp [Fin.val_castSucc]
      simp only [Fin.val_succ, Fin.val_castSucc] at hA hB ⊢
      linarith
    have hmid : (∑ k : Fin m, t k.succ * x k.succ.val) -
        (∑ k : Fin m, t k.castSucc * x (k.castSucc.val + 1)) =
        (∑ k : Fin m, A k.succ * x k.succ.val) -
        (∑ k : Fin m, B k.castSucc * x (k.castSucc.val + 1)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hxk : k.succ.val = k.castSucc.val + 1 := rfl
      rw [hxk]
      have hs := ht_step k
      calc t k.succ * x (k.castSucc.val + 1) - t k.castSucc * x (k.castSucc.val + 1)
          = (t k.succ - t k.castSucc) * x (k.castSucc.val + 1) := by ring
        _ = (A k.succ - B k.castSucc) * x (k.castSucc.val + 1) := by rw [hs]
        _ = A k.succ * x (k.castSucc.val + 1) - B k.castSucc * x (k.castSucc.val + 1) := by ring
    rw [ht0, ht_last]
    linarith

/-- **Target 4 (`pair_balanced_codim_le_one` — Theorem 2, 3-Window Proof):**
For any pair-balanced `{K, K+1}` word `ε` with `K ≥ 3`, `a = 2K + 1`, `S = {0, K, K+1}`,
and bit-word `b` satisfying affine non-degeneracy `(ND)` (`rank([H_b^(0); 1_Q^T]) = P + 1`
and `rank([H_b^(1); 1_Q^T]) = P + 1`), every `w ∈ ⋂_{β ∈ {K, 1, 2}} V_β^⊥` lies in
`rowspace(W_{Pa, Qa}) + ℚ · 1_r` (proving `codim(∑_β V_β) ≤ 1`). -/
theorem pair_balanced_codim_le_one (K P Q : ℕ) (hK : 3 ≤ K) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε)
    (hND0 : ∀ (γ : ℚ) (lam : Fin P → ℚ),
      (∀ q : Fin Q, γ + ∑ p : Fin P, lam p * (b (q.val + p.val) : ℚ) = 0) →
      γ = 0 ∧ ∀ p : Fin P, lam p = 0)
    (hND1 : ∀ (γ : ℚ) (mu : Fin P → ℚ),
      (∀ q : Fin Q, γ + ∑ p : Fin P, mu p * (b (q.val + p.val + 1) : ℚ) = 0) →
      γ = 0 ∧ ∀ p : Fin P, mu p = 0)
    (w : Fin (Q * (2 * K + 1)) → ℚ)
    (hw : ∀ β ∈ ({K, 1, 2} : Finset ℕ),
      ∀ v : Fin (Q * (2 * K + 1)) → ℚ,
        (∀ i : Fin (Q * (2 * K + 1)), ε (i.val + β) ≠ 0 → v i = 0) →
        (∀ j : Fin (P * (2 * K + 1)),
          ∑ i : Fin (Q * (2 * K + 1)), v i * (ε (i.val + j.val) : ℚ) = 0) →
        ∑ i : Fin (Q * (2 * K + 1)), v i * w i = 0) :
    ∃ (c : Fin (P * (2 * K + 1)) → ℚ) (lam : ℚ),
      ∀ i : Fin (Q * (2 * K + 1)),
        w i = lam + ∑ j : Fin (P * (2 * K + 1)), c j * (ε (i.val + j.val) : ℚ) := by
  let a := 2 * K + 1
  have ha : a = 2 * K + 1 := rfl
  have ha_pos : 0 < a := by omega
  -- Helper: residue-based zero set S_res β ⊆ {i | ε (i + β) = 0}
  have hres_zero : ∀ (β : ℕ) (i : Fin (Q * a)),
      (i.val + β) % a ≠ 0 → (i.val + β) % a ≠ K → (i.val + β) % a ≠ K + 1 →
      ε (i.val + β) = 0 := by
    intro β i h0 hK' hK1
    have hdiv : i.val + β = ((i.val + β) / a) * a + (i.val + β) % a := by
      have h := Nat.div_add_mod (i.val + β) a
      rw [mul_comm] at h
      exact h.symm
    rw [hdiv]
    change ε (((i.val + β) / (2 * K + 1)) * (2 * K + 1) + (i.val + β) % (2 * K + 1)) = 0
    rw [hpb.2 _ _ (Nat.mod_lt _ ha_pos)]
    simp [← ha, h0, hK', hK1]
  -- Extract rowspace representatives cK, c1, c2 via finite-dimensional duality
  have hextract : ∀ β ∈ ({K, 1, 2} : Finset ℕ),
      ∃ c : Fin P → Fin a → ℚ,
        ∀ (q : Fin Q) (α : Fin a),
          (α.val + β) % a ≠ 0 → (α.val + β) % a ≠ K → (α.val + β) % a ≠ K + 1 →
          w ⟨q.val * a + α.val, by
              have hq := q.isLt; have hα := α.isLt
              calc q.val * a + α.val < q.val * a + a := Nat.add_lt_add_left hα _
                _ = (q.val + 1) * a := by ring
                _ ≤ Q * a := Nat.mul_le_mul_right a hq⟩ =
            ∑ p : Fin P, ∑ δ : Fin a,
              c p δ * (ε ((q.val * a + α.val) + (p.val * a + δ.val)) : ℚ) := by
    intro β hβ
    let Sβ : Finset (Fin (Q * a)) :=
      Finset.univ.filter (fun i =>
        (i.val + β) % a ≠ 0 ∧ (i.val + β) % a ≠ K ∧ (i.val + β) % a ≠ K + 1)
    obtain ⟨cflat, hcflat⟩ := exists_rowspace_agree_on_subset
      (fun (j : Fin (P * a)) (i : Fin (Q * a)) => (ε (i.val + j.val) : ℚ)) Sβ w
      (fun v hsupp hker => hw β hβ v (fun i hnz => hsupp i (by
        simp only [Sβ, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨h0, hK', hK1⟩
        exact hnz (hres_zero β i h0 hK' hK1))) hker)
    let c : Fin P → Fin a → ℚ := fun p δ =>
      cflat ⟨p.val * a + δ.val, by
        calc p.val * a + δ.val < p.val * a + a := Nat.add_lt_add_left δ.isLt _
          _ = (p.val + 1) * a := by ring
          _ ≤ P * a := Nat.mul_le_mul_right a p.isLt⟩
    refine ⟨c, fun q α h0 hK' hK1 => ?_⟩
    let idx : Fin (Q * a) := ⟨q.val * a + α.val, by
      calc q.val * a + α.val < q.val * a + a := Nat.add_lt_add_left α.isLt _
        _ = (q.val + 1) * a := by ring
        _ ≤ Q * a := Nat.mul_le_mul_right a q.isLt⟩
    have hmod : (idx.val + β) % a = (α.val + β) % a := by
      dsimp only [idx]
      rw [Nat.add_assoc, Nat.mul_comm q.val a, Nat.mul_add_mod]
    have hmem : idx ∈ Sβ := by
      simp only [Sβ, Finset.mem_filter, Finset.mem_univ, true_and, hmod]
      exact ⟨h0, hK', hK1⟩
    rw [hcflat idx hmem]
    -- Reindex Fin (P * a) ≃ Fin P × Fin a
    rw [← (finProdFinEquiv (m := P) (n := a)).sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun δ _ => ?_))
    have hval : (finProdFinEquiv (p, δ)).val = p.val * a + δ.val := by
      simp [finProdFinEquiv, add_comm, mul_comm]
    have hfin : finProdFinEquiv (p, δ) = ⟨p.val * a + δ.val, by
        calc p.val * a + δ.val < p.val * a + a := Nat.add_lt_add_left δ.isLt _
          _ = (p.val + 1) * a := by ring
          _ ≤ P * a := Nat.mul_le_mul_right a p.isLt⟩ := Fin.ext hval
    simp only [c, idx, hfin]
  obtain ⟨cK, hcK⟩ := hextract K (by simp)
  obtain ⟨c1, hc1⟩ := hextract 1 (by simp)
  obtain ⟨c2, hc2⟩ := hextract 2 (by simp)
  -- Helper: evaluate a coefficient table c at (q, α)
  let evalC : (Fin P → Fin a → ℚ) → Fin Q → Fin a → ℚ := fun c q α =>
    ∑ p : Fin P, ∑ δ : Fin a, c p δ * (ε ((q.val * a + α.val) + (p.val * a + δ.val)) : ℚ)
  let wBlk : Fin Q → Fin a → ℚ := fun q α =>
    w ⟨q.val * a + α.val, by
      calc q.val * a + α.val < q.val * a + a := Nat.add_lt_add_left α.isLt _
        _ = (q.val + 1) * a := by ring
        _ ≤ Q * a := Nat.mul_le_mul_right a q.isLt⟩
  -- Clean residue-avoidance wrappers for cK, c1, c2
  have hK_eq : ∀ (q : Fin Q) (α : Fin a),
      α.val ≠ 0 → α.val ≠ 1 → α.val ≠ K + 1 → wBlk q α = evalC cK q α := by
    intro q α h0 h1 hK1
    refine hcK q α ?_ ?_ ?_
    · intro hm; have := α.isLt
      by_cases hlt : α.val + K < a
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · rw [show α.val + K = a * 1 + (α.val + K - a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)] at hm; omega
    · intro hm; have := α.isLt
      by_cases hlt : α.val + K < a
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · rw [show α.val + K = a * 1 + (α.val + K - a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)] at hm; omega
    · intro hm; have := α.isLt
      by_cases hlt : α.val + K < a
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · rw [show α.val + K = a * 1 + (α.val + K - a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)] at hm; omega
  have h1_eq : ∀ (q : Fin Q) (α : Fin a),
      α.val ≠ K - 1 → α.val ≠ K → α.val ≠ 2 * K → wBlk q α = evalC c1 q α := by
    intro q α h1 h2 h3
    refine hc1 q α ?_ ?_ ?_
    · intro hm; have := α.isLt
      have hlt : α.val + 1 < a := by omega
      rw [Nat.mod_eq_of_lt hlt] at hm; omega
    · intro hm; have := α.isLt
      have hlt : α.val + 1 < a := by omega
      rw [Nat.mod_eq_of_lt hlt] at hm; omega
    · intro hm; have := α.isLt
      have hlt : α.val + 1 < a := by omega
      rw [Nat.mod_eq_of_lt hlt] at hm; omega
  have h2_eq : ∀ (q : Fin Q) (α : Fin a),
      α.val ≠ K - 2 → α.val ≠ K - 1 → α.val ≠ 2 * K - 1 → wBlk q α = evalC c2 q α := by
    intro q α h1 h2 h3
    refine hc2 q α ?_ ?_ ?_
    · intro hm; have := α.isLt
      by_cases hlt : α.val + 2 < a
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · rw [show α.val + 2 = a * 1 + (α.val + 2 - a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)] at hm; omega
    · intro hm; have := α.isLt
      by_cases hlt : α.val + 2 < a
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · rw [show α.val + 2 = a * 1 + (α.val + 2 - a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)] at hm; omega
    · intro hm; have := α.isLt
      by_cases hlt : α.val + 2 < a
      · rw [Nat.mod_eq_of_lt hlt] at hm; omega
      · rw [show α.val + 2 = a * 1 + (α.val + 2 - a) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)] at hm; omega
  -- Construct the glued difference sequence g_p(δ) for δ < 2K
  let g : Fin P → Fin (2 * K) → ℚ := fun p δ =>
    if δ.val = K - 1 ∨ δ.val = K then
      c1 p ⟨δ.val + 1, by omega⟩ - c1 p ⟨δ.val, by omega⟩
    else
      cK p ⟨δ.val + 1, by omega⟩ - cK p ⟨δ.val, by omega⟩
  -- Construct c_base(p, δ) = ∑_{m < δ} g(p, m)
  let c0 : Fin P → Fin a → ℚ := fun p δ =>
    ∑ m : Fin (2 * K), if m.val < δ.val then g p m else 0
  have hc0_step : ∀ (p : Fin P) (δ : ℕ) (hδ : δ < 2 * K),
      c0 p ⟨δ + 1, by omega⟩ - c0 p ⟨δ, by omega⟩ = g p ⟨δ, hδ⟩ := by
    intro p δ hδ
    dsimp only [c0]
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single ⟨δ, hδ⟩]
    · simp
    · intro m _ hne
      have hnev : m.val ≠ δ := fun h => hne (Fin.ext h)
      by_cases hlt : m.val < δ
      · have hlt1 : m.val < δ + 1 := by omega
        simp [hlt, hlt1]
      · have hlt1 : ¬ (m.val < δ + 1) := by omega
        simp [hlt, hlt1]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Define differences ΔK, Δ1, Δ2 relative to c0
  let ΔK : Fin P → Fin a → ℚ := fun p δ => cK p δ - c0 p δ
  let Δ1 : Fin P → Fin a → ℚ := fun p δ => c1 p δ - c0 p δ
  let Δ2 : Fin P → Fin a → ℚ := fun p δ => c2 p δ - c0 p δ
  -- Linearity of evalC
  have heval_sub : ∀ (x y : Fin P → Fin a → ℚ) (q : Fin Q) (α : Fin a),
      evalC (fun p δ => x p δ - y p δ) q α = evalC x q α - evalC y q α := by
    intro x y q α
    dsimp only [evalC]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  -- Step 1: ΔK is piecewise constant on [0, K-1] and [K+1, 2K]
  have hΔK_step : ∀ (p : Fin P) (δ : ℕ) (hδ : δ < 2 * K),
      δ ≠ K - 1 → δ ≠ K → ΔK p ⟨δ + 1, by omega⟩ = ΔK p ⟨δ, by omega⟩ := by
    intro p δ hδ h1 h2
    dsimp only [ΔK]
    have hs := hc0_step p δ hδ
    have hg : g p ⟨δ, hδ⟩ = cK p ⟨δ + 1, by omega⟩ - cK p ⟨δ, by omega⟩ := by
      dsimp only [g]; simp [h1, h2]
    linarith
  have hΔK_lo : ∀ (p : Fin P) (δ : Fin a), δ.val ≤ K - 1 → ΔK p δ = ΔK p ⟨0, by omega⟩ := by
    intro p δ hle
    obtain ⟨n, hn⟩ := δ
    dsimp only at hle ⊢
    induction n with
    | zero => rfl
    | succ k ih =>
      have hk := hΔK_step p k (by omega) (by omega) (by omega)
      rw [hk, ih (by omega) (by omega)]
  have hΔK_hi : ∀ (p : Fin P) (δ : Fin a), K + 1 ≤ δ.val → ΔK p δ = ΔK p ⟨K + 1, by omega⟩ := by
    intro p δ hge
    obtain ⟨n, hn⟩ := δ
    dsimp only at hge ⊢
    have hdiff : ∀ (d : ℕ) (hd : K + 1 + d < a), ΔK p ⟨K + 1 + d, hd⟩ = ΔK p ⟨K + 1, by omega⟩ := by
      intro d hd
      induction d with
      | zero => rfl
      | succ k ih =>
        have hk := hΔK_step p (K + 1 + k) (by omega) (by omega) (by omega)
        have heq : (⟨K + 1 + (k + 1), hd⟩ : Fin a) = ⟨(K + 1 + k) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, hk, ih (by omega)]
    have heq : (⟨n, hn⟩ : Fin a) = ⟨K + 1 + (n - (K + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]
    exact hdiff (n - (K + 1)) (by omega)
  let AK : ℚ := ∑ p : Fin P, ΔK p ⟨0, by omega⟩
  let BK : ℚ := ∑ p : Fin P, ΔK p ⟨K + 1, by omega⟩
  let C : ℚ := AK + BK
  -- Show wBlk q α - evalC c0 q α = C for all α ∉ {0, 1, K+1}
  have hC_off_FK : ∀ (q : Fin Q) (α : Fin a),
      α.val ≠ 0 → α.val ≠ 1 → α.val ≠ K + 1 → wBlk q α - evalC c0 q α = C := by
    intro q α h0 h1 hK1
    have hαlt := α.isLt
    rw [hK_eq q α h0 h1 hK1, ← heval_sub cK c0 q α]
    change evalC ΔK q α = C
    dsimp only [evalC]
    by_cases hleK : α.val ≤ K
    · rw [pairBalanced_eval_le_K K P hK b ε hpb ΔK q.val α h0 hleK]
      have hdiff0 : ∀ p : Fin P, ΔK p ⟨K + 1 - α.val, by omega⟩ - ΔK p ⟨K - α.val, by omega⟩ = 0 := by
        intro p
        rw [hΔK_lo p ⟨K + 1 - α.val, by omega⟩ (by dsimp; omega),
          hΔK_lo p ⟨K - α.val, by omega⟩ (by dsimp; omega), sub_self]
      have hS1 : ∑ p : Fin P, ΔK p ⟨2 * K + 1 - α.val, by omega⟩ = BK :=
        Finset.sum_congr rfl (fun p _ => hΔK_hi p ⟨2 * K + 1 - α.val, by omega⟩ (by dsimp; omega))
      have hS2 : ∑ p : Fin P, ΔK p ⟨K - α.val, by omega⟩ = AK :=
        Finset.sum_congr rfl (fun p _ => hΔK_lo p ⟨K - α.val, by omega⟩ (by dsimp; omega))
      simp only [hdiff0, zero_mul, Finset.sum_const_zero, add_zero, hS1, hS2, C]
      ring
    · have hgt : K + 2 ≤ α.val := by omega
      rw [pairBalanced_eval_gt_K1 K P hK b ε hpb ΔK q.val α hgt]
      have hdiff0 : ∀ p : Fin P,
          ΔK p ⟨2 * K + 1 + K + 1 - α.val, by omega⟩ - ΔK p ⟨2 * K + 1 + K - α.val, by omega⟩ = 0 := by
        intro p
        rw [hΔK_hi p ⟨2 * K + 1 + K + 1 - α.val, by omega⟩ (by dsimp; omega),
          hΔK_hi p ⟨2 * K + 1 + K - α.val, by omega⟩ (by dsimp; omega), sub_self]
      have hS1 : ∑ p : Fin P, ΔK p ⟨2 * K + 1 - α.val, by omega⟩ = AK :=
        Finset.sum_congr rfl (fun p _ => hΔK_lo p ⟨2 * K + 1 - α.val, by omega⟩ (by dsimp; omega))
      have hS2 : ∑ p : Fin P, ΔK p ⟨2 * K + 1 + K - α.val, by omega⟩ = BK :=
        Finset.sum_congr rfl (fun p _ => hΔK_hi p ⟨2 * K + 1 + K - α.val, by omega⟩ (by dsimp; omega))
      simp only [hdiff0, zero_mul, Finset.sum_const_zero, add_zero, hS1, hS2, C]
  -- Step 2: Δ1 is piecewise constant on [2, K+1] and [K+2, 2K]
  have hΔ1_step_mid : ∀ (p : Fin P) (δ : ℕ) (hδ : 2 ≤ δ ∧ δ ≤ K),
      Δ1 p ⟨δ + 1, by omega⟩ = Δ1 p ⟨δ, by omega⟩ := by
    intro p δ hδ
    by_cases hspecial : δ = K - 1 ∨ δ = K
    · dsimp only [Δ1]
      have hs := hc0_step p δ (by omega)
      have hg : g p ⟨δ, by omega⟩ = c1 p ⟨δ + 1, by omega⟩ - c1 p ⟨δ, by omega⟩ := by
        dsimp only [g]; simp [hspecial]
      linarith
    · -- α = K - δ ∈ {2, ..., K - 2} avoids both F_K and F_1
      let α : Fin a := ⟨K - δ, by omega⟩
      have hzero : ∀ q : Fin Q, evalC (fun p' δ' => c1 p' δ' - cK p' δ') q α = 0 := by
        intro q
        rw [heval_sub, ← h1_eq q α (by dsimp [α]; omega) (by dsimp [α]; omega) (by dsimp [α]; omega),
          ← hK_eq q α (by dsimp [α]; omega) (by dsimp [α]; omega) (by dsimp [α]; omega), sub_self]
      have hnd := hND0
        ((∑ p' : Fin P, (c1 p' ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩ -
            cK p' ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩)) +
         (∑ p' : Fin P, (c1 p' ⟨K - α.val, by dsimp [α]; omega⟩ -
            cK p' ⟨K - α.val, by dsimp [α]; omega⟩)))
        (fun p' => (c1 p' ⟨K + 1 - α.val, by dsimp [α]; omega⟩ -
            cK p' ⟨K + 1 - α.val, by dsimp [α]; omega⟩) -
          (c1 p' ⟨K - α.val, by dsimp [α]; omega⟩ - cK p' ⟨K - α.val, by dsimp [α]; omega⟩))
        (fun q => by
          have hq0 := hzero q
          dsimp only [evalC] at hq0
          rw [pairBalanced_eval_le_K K P hK b ε hpb (fun p' δ' => c1 p' δ' - cK p' δ') q.val α
            (by dsimp [α]; omega) (by dsimp [α]; omega)] at hq0
          exact hq0)
      have hp := hnd.2 p
      have heq1 : (⟨K + 1 - α.val, by dsimp [α]; omega⟩ : Fin a) = ⟨δ + 1, by omega⟩ :=
        Fin.ext (by dsimp [α]; omega)
      have heq2 : (⟨K - α.val, by dsimp [α]; omega⟩ : Fin a) = ⟨δ, by omega⟩ :=
        Fin.ext (by dsimp [α]; omega)
      rw [heq1, heq2] at hp
      have hs := hc0_step p δ (by omega)
      have hg : g p ⟨δ, by omega⟩ = cK p ⟨δ + 1, by omega⟩ - cK p ⟨δ, by omega⟩ := by
        dsimp only [g]; simp [hspecial]
      dsimp only [Δ1]
      linarith
  have hΔ1_step_hi : ∀ (p : Fin P) (δ : ℕ) (hδ : K + 2 ≤ δ ∧ δ < 2 * K),
      Δ1 p ⟨δ + 1, by omega⟩ = Δ1 p ⟨δ, by omega⟩ := by
    intro p δ hδ
    -- α = a + K - δ ∈ {K + 2, ..., 2K - 1} avoids both F_K and F_1
    let α : Fin a := ⟨2 * K + 1 + K - δ, by omega⟩
    have hzero : ∀ q : Fin Q, evalC (fun p' δ' => c1 p' δ' - cK p' δ') q α = 0 := by
      intro q
      rw [heval_sub, ← h1_eq q α (by dsimp [α]; omega) (by dsimp [α]; omega) (by dsimp [α]; omega),
        ← hK_eq q α (by dsimp [α]; omega) (by dsimp [α]; omega) (by dsimp [α]; omega), sub_self]
    have hnd := hND1
      ((∑ p' : Fin P, (c1 p' ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩ -
          cK p' ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩)) +
       (∑ p' : Fin P, (c1 p' ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩ -
          cK p' ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩)))
      (fun p' => (c1 p' ⟨2 * K + 1 + K + 1 - α.val, by dsimp [α]; omega⟩ -
          cK p' ⟨2 * K + 1 + K + 1 - α.val, by dsimp [α]; omega⟩) -
        (c1 p' ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩ -
          cK p' ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩))
      (fun q => by
        have hq0 := hzero q
        dsimp only [evalC] at hq0
        rw [pairBalanced_eval_gt_K1 K P hK b ε hpb (fun p' δ' => c1 p' δ' - cK p' δ') q.val α
          (by dsimp [α]; omega)] at hq0
        exact hq0)
    have hp := hnd.2 p
    have heq1 : (⟨2 * K + 1 + K + 1 - α.val, by dsimp [α]; omega⟩ : Fin a) = ⟨δ + 1, by omega⟩ :=
      Fin.ext (by dsimp [α]; omega)
    have heq2 : (⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩ : Fin a) = ⟨δ, by omega⟩ :=
      Fin.ext (by dsimp [α]; omega)
    rw [heq1, heq2] at hp
    have hs := hc0_step p δ (by omega)
    have hg : g p ⟨δ, by omega⟩ = cK p ⟨δ + 1, by omega⟩ - cK p ⟨δ, by omega⟩ := by
      dsimp only [g]; simp [show ¬ (δ = K - 1 ∨ δ = K) by omega]
    dsimp only [Δ1]
    linarith
  have hΔ1_mid : ∀ (p : Fin P) (δ : Fin a), 2 ≤ δ.val → δ.val ≤ K + 1 →
      Δ1 p δ = Δ1 p ⟨2, by omega⟩ := by
    intro p δ hlo hhi
    obtain ⟨n, hn⟩ := δ
    dsimp only at hlo hhi ⊢
    have hdiff : ∀ (d : ℕ) (hd : 2 + d ≤ K + 1), Δ1 p ⟨2 + d, by omega⟩ = Δ1 p ⟨2, by omega⟩ := by
      intro d hd
      induction d with
      | zero => rfl
      | succ k ih =>
        have hk := hΔ1_step_mid p (2 + k) (by omega)
        have heq : (⟨2 + (k + 1), by omega⟩ : Fin a) = ⟨(2 + k) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, hk, ih (by omega)]
    have heq : (⟨n, hn⟩ : Fin a) = ⟨2 + (n - 2), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]
    exact hdiff (n - 2) (by omega)
  have hΔ1_hi : ∀ (p : Fin P) (δ : Fin a), K + 2 ≤ δ.val →
      Δ1 p δ = Δ1 p ⟨2 * K, by omega⟩ := by
    intro p δ hlo
    obtain ⟨n, hn⟩ := δ
    dsimp only at hlo ⊢
    have hdiff : ∀ (d : ℕ) (hd : K + 2 + d < a), Δ1 p ⟨K + 2 + d, hd⟩ = Δ1 p ⟨K + 2, by omega⟩ := by
      intro d hd
      induction d with
      | zero => rfl
      | succ k ih =>
        have hk := hΔ1_step_hi p (K + 2 + k) (by omega)
        have heq : (⟨K + 2 + (k + 1), hd⟩ : Fin a) = ⟨(K + 2 + k) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, hk, ih (by omega)]
    have h1 : Δ1 p ⟨n, hn⟩ = Δ1 p ⟨K + 2, by omega⟩ := by
      have heq : (⟨n, hn⟩ : Fin a) = ⟨K + 2 + (n - (K + 2)), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hdiff (n - (K + 2)) (by omega)
    have h2 : Δ1 p ⟨2 * K, by omega⟩ = Δ1 p ⟨K + 2, by omega⟩ := by
      have heq : (⟨2 * K, by omega⟩ : Fin a) = ⟨K + 2 + (2 * K - (K + 2)), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq]; exact hdiff (2 * K - (K + 2)) (by omega)
    rw [h1, h2]
  let A1 : Fin P → ℚ := fun p => Δ1 p ⟨0, by omega⟩
  let M1 : ℚ := ∑ p : Fin P, Δ1 p ⟨2, by omega⟩
  let B1 : Fin P → ℚ := fun p => Δ1 p ⟨2 * K, by omega⟩
  -- Compare at α = K + 2 (∉ F_K, ∉ F_1) to get M1 + ∑ B1 = C
  have hM1B1 : M1 + ∑ p : Fin P, B1 p = C := by
    let α : Fin a := ⟨K + 2, by omega⟩
    have hconst : ∀ q : Fin Q, evalC Δ1 q α = C := by
      intro q
      rw [heval_sub, ← h1_eq q α (by dsimp [α]; omega) (by dsimp [α]; omega) (by dsimp [α]; omega)]
      exact hC_off_FK q α (by dsimp [α]; omega) (by dsimp [α]; omega) (by dsimp [α]; omega)
    have hnd := hND1
      (((∑ p : Fin P, Δ1 p ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩) +
        (∑ p : Fin P, Δ1 p ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩)) - C)
      (fun p => Δ1 p ⟨2 * K + 1 + K + 1 - α.val, by dsimp [α]; omega⟩ -
        Δ1 p ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩)
      (fun q => by
        have hq := hconst q
        dsimp only [evalC] at hq
        rw [pairBalanced_eval_gt_K1 K P hK b ε hpb Δ1 q.val α (by dsimp [α]; omega)] at hq
        linarith)
    have h0 := hnd.1
    have hS1 : ∑ p : Fin P, Δ1 p ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩ = M1 :=
      Finset.sum_congr rfl (fun p _ => hΔ1_mid p ⟨2 * K + 1 - α.val, by dsimp [α]; omega⟩
        (by dsimp [α]; omega) (by dsimp [α]; omega))
    have hS2 : ∑ p : Fin P, Δ1 p ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩ = ∑ p : Fin P, B1 p :=
      Finset.sum_congr rfl (fun p _ => hΔ1_hi p ⟨2 * K + 1 + K - α.val, by dsimp [α]; omega⟩
        (by dsimp [α]; omega))
    rw [hS1, hS2] at h0
    linarith
  -- Evaluate wBlk - evalC c0 at α = 1 (using c1)
  have hC_at_1 : ∀ q : Fin Q, wBlk q ⟨1, by omega⟩ - evalC c0 q ⟨1, by omega⟩ = C := by
    intro q
    rw [h1_eq q ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), ← heval_sub c1 c0]
    change evalC Δ1 q ⟨1, by omega⟩ = C
    dsimp only [evalC]
    rw [pairBalanced_eval_le_K K P hK b ε hpb Δ1 q.val ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    have hdiff0 : ∀ p : Fin P, Δ1 p ⟨K + 1 - 1, by omega⟩ - Δ1 p ⟨K - 1, by omega⟩ = 0 := by
      intro p
      rw [hΔ1_mid p ⟨K + 1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        hΔ1_mid p ⟨K - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega), sub_self]
    have hS1 : ∑ p : Fin P, Δ1 p ⟨2 * K + 1 - 1, by omega⟩ = ∑ p : Fin P, B1 p :=
      Finset.sum_congr rfl (fun p _ => hΔ1_hi p ⟨2 * K + 1 - 1, by omega⟩ (by dsimp; omega))
    have hS2 : ∑ p : Fin P, Δ1 p ⟨K - 1, by omega⟩ = M1 :=
      Finset.sum_congr rfl (fun p _ => hΔ1_mid p ⟨K - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    simp only [hdiff0, zero_mul, Finset.sum_const_zero, add_zero, hS1, hS2]
    linarith [hM1B1]
  -- Evaluate wBlk - evalC c0 at α = 0 (using c1)
  have h0_from_1 : ∀ q : Fin Q,
      wBlk q ⟨0, by omega⟩ - evalC c0 q ⟨0, by omega⟩ = (∑ p : Fin P, A1 p) + M1 := by
    intro q
    rw [h1_eq q ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), ← heval_sub c1 c0]
    change evalC Δ1 q ⟨0, by omega⟩ = (∑ p : Fin P, A1 p) + M1
    dsimp only [evalC]
    rw [pairBalanced_eval_zero K P hK b ε hpb Δ1 q.val]
    have hdiff0 : ∀ p : Fin P, Δ1 p ⟨K + 1, by omega⟩ - Δ1 p ⟨K, by omega⟩ = 0 := by
      intro p
      rw [hΔ1_mid p ⟨K + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        hΔ1_mid p ⟨K, by omega⟩ (by dsimp; omega) (by dsimp; omega), sub_self]
    have hS2 : ∑ p : Fin P, Δ1 p ⟨K, by omega⟩ = M1 :=
      Finset.sum_congr rfl (fun p _ => hΔ1_mid p ⟨K, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    simp only [hdiff0, zero_mul, Finset.sum_const_zero, add_zero, hS2, A1]
  -- Evaluate wBlk - evalC c0 at α = K + 1 (using c1)
  have hK1_from_1 : ∀ q : Fin Q,
      wBlk q ⟨K + 1, by omega⟩ - evalC c0 q ⟨K + 1, by omega⟩ =
        C + (∑ p : Fin P, A1 p * (b (q.val + p.val) : ℚ)) -
          (∑ p : Fin P, B1 p * (b (q.val + p.val + 1) : ℚ)) := by
    intro q
    rw [h1_eq q ⟨K + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), ← heval_sub c1 c0]
    change evalC Δ1 q ⟨K + 1, by omega⟩ = _
    dsimp only [evalC]
    rw [pairBalanced_eval_K1 K P hK b ε hpb Δ1 q.val]
    have hS1 : ∑ p : Fin P, Δ1 p ⟨K, by omega⟩ = M1 :=
      Finset.sum_congr rfl (fun p _ => hΔ1_mid p ⟨K, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    rw [hS1]
    change M1 + (∑ p : Fin P, B1 p) + _ - _ = _
    rw [hM1B1]
  -- Step 3: Window β = 2 at α = 0 and α = K proves ∑ A1 = ∑ B1!
  have hsum_A1_B1 : ∑ p : Fin P, A1 p = ∑ p : Fin P, B1 p := by
    -- At α = 0 (∉ F_2, ∉ F_1): evalC Δ2 q 0 = ∑ A1 + M1
    have h2_at_0 : ∀ q : Fin Q, evalC Δ2 q ⟨0, by omega⟩ = (∑ p : Fin P, A1 p) + M1 := by
      intro q
      rw [heval_sub, ← h2_eq q ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      exact h0_from_1 q
    have hnd0 := hND0
      (((∑ p : Fin P, Δ2 p ⟨0, by omega⟩) + (∑ p : Fin P, Δ2 p ⟨K, by omega⟩)) -
        ((∑ p : Fin P, A1 p) + M1))
      (fun p => Δ2 p ⟨K + 1, by omega⟩ - Δ2 p ⟨K, by omega⟩)
      (fun q => by
        have hq := h2_at_0 q
        dsimp only [evalC] at hq
        rw [pairBalanced_eval_zero K P hK b ε hpb Δ2 q.val] at hq
        linarith)
    -- At α = K (∉ F_2, ∉ F_K): evalC Δ2 q K = C
    have h2_at_K : ∀ q : Fin Q, evalC Δ2 q ⟨K, by omega⟩ = C := by
      intro q
      rw [heval_sub, ← h2_eq q ⟨K, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      exact hC_off_FK q ⟨K, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    have hndK := hND0
      (((∑ p : Fin P, Δ2 p ⟨2 * K + 1 - K, by omega⟩) + (∑ p : Fin P, Δ2 p ⟨K - K, by omega⟩)) - C)
      (fun p => Δ2 p ⟨K + 1 - K, by omega⟩ - Δ2 p ⟨K - K, by omega⟩)
      (fun q => by
        have hq := h2_at_K q
        dsimp only [evalC] at hq
        rw [pairBalanced_eval_le_K K P hK b ε hpb Δ2 q.val ⟨K, by omega⟩ (by dsimp; omega) (by dsimp; omega)] at hq
        linarith)
    have hS2_eq : ∑ p : Fin P, Δ2 p ⟨K + 1, by omega⟩ = ∑ p : Fin P, Δ2 p ⟨K, by omega⟩ := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hp := hnd0.2 p
      linarith
    have hidx1 : (⟨2 * K + 1 - K, by omega⟩ : Fin a) = ⟨K + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx0 : (⟨K - K, by omega⟩ : Fin a) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hK_const := hndK.1
    rw [hidx1, hidx0, hS2_eq] at hK_const
    linarith [hnd0.1, hK_const, hM1B1]
  -- Step 4: Telescoping shift c* p δ = c0 p δ + t p and lam = C - 2 * ∑ t p
  let t : Fin P → ℚ := fun p =>
    (∑ r ∈ Finset.univ.filter (fun r : Fin P => r.val ≤ p.val), A1 r) -
    (∑ r ∈ Finset.univ.filter (fun r : Fin P => r.val < p.val), B1 r)
  let c_star : Fin P → Fin a → ℚ := fun p δ => c0 p δ + t p
  let lam : ℚ := C - 2 * ∑ p : Fin P, t p
  -- Flatten c_star to Fin (P * a) → ℚ
  let c_flat : Fin (P * a) → ℚ := fun j =>
    c_star ⟨j.val / a, Nat.div_lt_of_lt_mul (mul_comm P a ▸ j.isLt)⟩
      ⟨j.val % a, Nat.mod_lt _ ha_pos⟩
  refine ⟨c_flat, lam, ?_⟩
  intro i
  let q : Fin Q := ⟨i.val / a, Nat.div_lt_of_lt_mul (mul_comm Q a ▸ i.isLt)⟩
  let α : Fin a := ⟨i.val % a, Nat.mod_lt _ ha_pos⟩
  have hi_eq : i = ⟨q.val * a + α.val, by
      calc q.val * a + α.val < q.val * a + a := Nat.add_lt_add_left α.isLt _
        _ = (q.val + 1) * a := by ring
        _ ≤ Q * a := Nat.mul_le_mul_right a q.isLt⟩ := by
    apply Fin.ext
    dsimp only [q, α]
    have h := Nat.div_add_mod i.val a
    rw [mul_comm] at h
    exact h.symm
  have hsum_flat : ∑ j : Fin (P * a), c_flat j * (ε (i.val + j.val) : ℚ) = evalC c_star q α := by
    rw [← (finProdFinEquiv (m := P) (n := a)).sum_comp, Fintype.sum_prod_type]
    dsimp only [evalC]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun δ _ => ?_))
    have hval : (finProdFinEquiv (p, δ)).val = p.val * a + δ.val := by
      simp [finProdFinEquiv, add_comm, mul_comm]
    have hdiv : (p.val * a + δ.val) / a = p.val := by
      rw [Nat.mul_comm p.val a, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt δ.isLt, add_zero]
    have hmod : (p.val * a + δ.val) % a = δ.val := by
      rw [Nat.mul_comm p.val a, Nat.mul_add_mod, Nat.mod_eq_of_lt δ.isLt]
    have hcflat_eq : c_flat (finProdFinEquiv (p, δ)) = c_star p δ := by
      simp only [c_flat, hval, hdiv, hmod, Fin.eta]
    have hival : i.val = q.val * a + α.val := congr_arg Fin.val hi_eq
    rw [hcflat_eq, hval, hival]
  rw [hsum_flat]
  have hwi : w i = wBlk q α := by dsimp only [wBlk]; congr 1
  rw [hwi]
  -- Evaluate evalC c_star q α = evalC c0 q α + evalC (fun p _ => t p) q α
  have hadd : evalC c_star q α = evalC c0 q α + evalC (fun p _ => t p) q α := by
    dsimp only [evalC, c_star]
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hadd]
  have het' : evalC (fun p _ => t p) q α =
      if α.val = K + 1 then
        2 * (∑ p : Fin P, t p) +
        (∑ p : Fin P, t p * (b (q.val + p.val) : ℚ)) -
        (∑ p : Fin P, t p * (b (q.val + p.val + 1) : ℚ))
      else 2 * (∑ p : Fin P, t p) := by
    dsimp only [evalC]
    by_cases h0 : α.val = 0
    · simp only [h0, show (0 : ℕ) ≠ K + 1 by omega, ↓reduceIte]
      rw [pairBalanced_eval_zero K P hK b ε hpb (fun p _ => t p) q.val]
      simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero]; ring
    · by_cases hleK : α.val ≤ K
      · simp only [show α.val ≠ K + 1 by omega, ↓reduceIte]
        rw [pairBalanced_eval_le_K K P hK b ε hpb (fun p _ => t p) q.val α h0 hleK]
        simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero]; ring
      · by_cases hK1 : α.val = K + 1
        · simp only [hK1, ↓reduceIte]
          rw [pairBalanced_eval_K1 K P hK b ε hpb (fun p _ => t p) q.val]
          ring
        · simp only [hK1, ↓reduceIte]
          rw [pairBalanced_eval_gt_K1 K P hK b ε hpb (fun p _ => t p) q.val α (by omega)]
          simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero]; ring
  rw [het']
  by_cases hK1 : α.val = K + 1
  · simp only [hK1, ↓reduceIte]
    have hα_eq : α = ⟨K + 1, by omega⟩ := Fin.ext hK1
    rw [hα_eq]
    have htele := telescoping_diff_sum A1 B1 (fun m => (b (q.val + m) : ℚ)) hsum_A1_B1
    simp only [← Nat.add_assoc] at htele
    have htele' : (∑ p : Fin P, t p * (b (q.val + p.val) : ℚ)) -
        (∑ p : Fin P, t p * (b (q.val + p.val + 1) : ℚ)) =
        (∑ p : Fin P, A1 p * (b (q.val + p.val) : ℚ)) -
        (∑ p : Fin P, B1 p * (b (q.val + p.val + 1) : ℚ)) := by
      rw [← htele, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    have hk1 := hK1_from_1 q
    dsimp only [lam]
    linarith
  · simp only [hK1, ↓reduceIte]
    have hC_eq : wBlk q α - evalC c0 q α = C := by
      by_cases h0 : α.val = 0
      · have hα_eq : α = ⟨0, by omega⟩ := Fin.ext h0
        rw [hα_eq, h0_from_1 q, hsum_A1_B1]
        linarith [hM1B1]
      · by_cases h1 : α.val = 1
        · have hα_eq : α = ⟨1, by omega⟩ := Fin.ext h1
          rw [hα_eq, hC_at_1 q]
        · exact hC_off_FK q α h0 h1 hK1
    dsimp only [lam]
    linarith

/-- The `(P + 1) × Q` augmented bit-Hankel matrix `[H_b^(shift); 1_Q^T]` over `ℚ`, whose first
`P` rows are `(b (q + p + shift))_{q < Q}` (`p < P`) and whose last row is the all-ones row `1_Q^T`. -/
def augmentedBitHankel (b : ℕ → ℕ) (P Q shift : ℕ) : Matrix (Fin (P + 1)) (Fin Q) ℚ :=
  Matrix.of (fun i q =>
    if i.val < P then (b (q.val + i.val + shift) : ℚ) else 1)

/-- Full row-rank `rank([H_b^(shift); 1_Q^T]) = P + 1` implies affine linear independence of the
`P` shifted bit-word rows and the constant-1 row over `Fin Q`. -/
private lemma augmentedBitHankel_rank_imp_indep (b : ℕ → ℕ) (P Q shift : ℕ)
    (hrank : (augmentedBitHankel b P Q shift).rank = P + 1)
    (γ : ℚ) (lam : Fin P → ℚ)
    (hlin : ∀ q : Fin Q, γ + ∑ p : Fin P, lam p * (b (q.val + p.val + shift) : ℚ) = 0) :
    γ = 0 ∧ ∀ p : Fin P, lam p = 0 := by
  let M := augmentedBitHankel b P Q shift
  have htr : M.transpose.rank = P + 1 := by
    rw [Matrix.rank_transpose]
    exact hrank
  have hker_dim : Module.finrank ℚ (LinearMap.ker M.transpose.mulVecLin) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
    have hdom : Module.finrank ℚ (Fin (P + 1) → ℚ) = P + 1 := by simp
    have hrange : Module.finrank ℚ (LinearMap.range M.transpose.mulVecLin) = P + 1 := by
      rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col, htr]
    omega
  have hker_bot : LinearMap.ker M.transpose.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hker_dim
  let u : Fin (P + 1) → ℚ := fun i =>
    if h : i.val < P then lam ⟨i.val, h⟩ else γ
  have hu_ker : u ∈ LinearMap.ker M.transpose.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext q
    change ∑ i : Fin (P + 1), M i q * u i = 0
    rw [Fin.sum_univ_castSucc]
    have hlast : M (Fin.last P) q * u (Fin.last P) = γ := by
      simp [M, augmentedBitHankel, u]
    rw [hlast]
    have hsum : ∑ p : Fin P, M p.castSucc q * u p.castSucc =
        ∑ p : Fin P, lam p * (b (q.val + p.val + shift) : ℚ) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [M, augmentedBitHankel, Matrix.of_apply, u, Fin.val_castSucc, p.isLt, ↓reduceIte,
        ↓reduceDIte, Fin.eta]
      ring
    rw [hsum, add_comm]
    exact hlin q
  rw [hker_bot, Submodule.mem_bot] at hu_ker
  refine ⟨?_, ?_⟩
  · have h := congr_fun hu_ker (Fin.last P)
    simpa [u] using h
  · intro p
    have h := congr_fun hu_ker p.castSucc
    simpa [u, p.isLt] using h

/-- **Target 4b (`pair_balanced_codim_le_one_of_rank` — Theorem 2 with explicit `Matrix.rank`):**
Direct `Matrix.rank` wrapper of `pair_balanced_codim_le_one` assuming
`rank([H_b^(0); 1_Q^T]) = P + 1` and `rank([H_b^(1); 1_Q^T]) = P + 1`. -/
theorem pair_balanced_codim_le_one_of_rank (K P Q : ℕ) (hK : 3 ≤ K) (b ε : ℕ → ℕ)
    (hpb : IsPairBalanced K b ε)
    (hND0_rank : (augmentedBitHankel b P Q 0).rank = P + 1)
    (hND1_rank : (augmentedBitHankel b P Q 1).rank = P + 1)
    (w : Fin (Q * (2 * K + 1)) → ℚ)
    (hw : ∀ β ∈ ({K, 1, 2} : Finset ℕ),
      ∀ v : Fin (Q * (2 * K + 1)) → ℚ,
        (∀ i : Fin (Q * (2 * K + 1)), ε (i.val + β) ≠ 0 → v i = 0) →
        (∀ j : Fin (P * (2 * K + 1)),
          ∑ i : Fin (Q * (2 * K + 1)), v i * (ε (i.val + j.val) : ℚ) = 0) →
        ∑ i : Fin (Q * (2 * K + 1)), v i * w i = 0) :
    ∃ (c : Fin (P * (2 * K + 1)) → ℚ) (lam : ℚ),
      ∀ i : Fin (Q * (2 * K + 1)),
        w i = lam + ∑ j : Fin (P * (2 * K + 1)), c j * (ε (i.val + j.val) : ℚ) :=
  pair_balanced_codim_le_one K P Q hK b ε hpb
    (fun γ lam hlin => augmentedBitHankel_rank_imp_indep b P Q 0 hND0_rank γ lam
      (fun q => by simpa only [Nat.add_zero] using hlin q))
    (fun γ mu hlin => augmentedBitHankel_rank_imp_indep b P Q 1 hND1_rank γ mu hlin)
    w hw

#print axioms gap_word_window_sum_eq_one
#print axioms unconditional_ones_perp_V_beta
#print axioms full_rank_W_L_plus_2_from_square_minor
#print axioms codim_one_rowspace_impossible_at_nonsingular_minor
#print axioms frobenius_hankel_persistence
#print axioms orbit_infinitely_many_nonsingular_hankel
#print axioms pair_balanced_codim_le_one
#print axioms pair_balanced_codim_le_one_of_rank

end MayerVietorisAndFullRankTheorems
