import Mathlib

/-!
# GA-1 Positive-Entropy Exclusion, Power-Saving Density Zero, Mahler Z-Number Bridge,
# 3-Adic Backward Disjointness, & Exact 2-Adic/3-Adic Reciprocity (Module #63)

100% elementary, zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-logarithm Lean 4
formalization of Rounds 24–27:

1. **Section 1 — Unconditional Positive-Entropy Orbit Exclusion (`Ω_sparse`, Round 24):**
   - Super-exponentially sparse scales `sparseScale k = 4 ^ (k + 1)` with pairwise disjoint
     constant-`K` blocks `[sparseScale k, 2 * sparseScale k)` and exact free-bit density bound
     `3 * (freeIndices N).card ≥ N` (`N / 3 ≤ (freeIndices N).card`).
   - `omegaSparse_no_positive_orbit`: for every `K ≥ 2`, NO gap word `g` in `InOmegaSparse K`
     admits a positive `3/2`-orbit `2 * y (t + 1) = 3 * y t + gapEps g t` (`y 0 ≥ 1`).
     100% pure-`ℕ` proof via constant-`K` run divisibility `2 ^ (K * n) ∣ Φ(n)` and `2^(2K+1) > 3^(K+1)`.
   - `omegaSparse_exponential_prefixes`: explicit injection from `({n // n ∈ freeIndices N} → Bool)`
     into length-`N` prefixes of words in `InOmegaSparse K`, proving at least `2 ^ (N / 3)` distinct
     length-`N` prefixes (strictly positive lower topological entropy `≥ 1/3` bit/step).

2. **Section 2 — Unconditional Power-Saving Density-Zero Bound (Round 24):**
   - `SurvivesToDepth K M y0`: positive seed `y0` admitting a `{K, K + 1}` gap-word `3/2`-orbit
     through depth `M`.
   - `surviving_seeds_card_le_pow`: `#(survivors in [1, 2^M]) ≤ 2 ^ (M / K + 2)` (in fact
     `≤ 2 ^ (M / K + 1)`), yielding unconditional power-saving density zero
     `#(survivors ≤ 2^M) ^ K ≤ 2 ^ K * 2 ^ M` for every `K ≥ 2`.

3. **Section 3 — Exact Mahler Z-Number Reduction (`K ≥ 3`) & Sharp `K = 1` Witness (Rounds 24–25):**
   - `IsMahlerZNumber ξ`: `0 < ξ ∧ ∀ t : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ t) < 1 / 2`.
   - `gap_orbit_implies_mahler_Z_number`: for every `K ≥ 3`, any positive `3/2`-orbit with a
     `{K, K + 1}` gap word produces a Mahler Z-number `ξ = y 0 + (1/3) * ∑' j, ε_j * (2/3)^j`
     with uniform tail bound `0 ≤ r_t ≤ 9 / 19 < 1 / 2`.
   - `K1_negative_integer_orbit_exists`: sharp `K = 1` witness `v_n = -1, δ_n = 0` for the
     compressed orbit `2^(1 + δ_{n+1}) v_{n+1} = 3^(1 + δ_n) v_n + 1` (and uncompressed `y_t = -1`).

4. **Section 4 — 3-Adic Backward Disjointness Lemma (`Ẽ_K^{(3)} ∩ ℤ = ∅` for all `K ≥ 2`, Round 26):**
   - `no_biinfinite_integer_gap_orbit_of_K_ge_2`: for all `K ≥ 2`, no integer backward orbit
     `2 * y (t + 1) = 3 * y t + ω t` (`t ≤ 0`) exists for any binary `ω : ℤ → ℕ` with minimum
     gap `≥ K` and maximum gap `≤ K + 1`.

5. **Section 5 — 6-Line Unconditional Floor & Exact 2-Adic/3-Adic Reciprocity Law (Round 27):**
   - `C_val t ω = ∑ j : Fin t, ω j * 3^(t - 1 - j.1) * 2^j.1`.
   - `exact_two_three_reciprocity`: `(2^t * A : ℤ) - 3^t * B = C_val t ω`.
   - `unconditional_3adic_positive_floor`: `1 ≤ B ∧ 3^t < 2^t * A`.
   - `sharpened_3adic_negative_floor`: for `t ≥ 2` and no adjacent `1`s, `7 * 3^t ≤ 5 * 2^t * M`.
-/

namespace PositiveEntropyDensityZeroAndMahlerBridge

open scoped BigOperators

/-! ## Section 1: Unconditional Positive-Entropy Orbit Exclusion (`Ω_sparse`) -/

/-- Super-exponentially sparse scales `n_k = 4 ^ (k + 1)`.
The blocks `[sparseScale k, 2 * sparseScale k)` are pairwise disjoint since
`2 * 4^(k+1) < 4 * 4^(k+1) = 4^(k+2)`. -/
def sparseScale (k : ℕ) : ℕ := 4 ^ (k + 1)

private lemma lt_sparseScale (n : ℕ) : n < sparseScale n := by
  unfold sparseScale
  induction n with
  | zero => norm_num
  | succ m ih =>
    have h4 : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by ring
    omega

/-- An index `n` is blocked if it lies in `[sparseScale k, 2 * sparseScale k)` for some `k`. -/
def isBlocked (n : ℕ) : Prop :=
  ∃ k : ℕ, sparseScale k ≤ n ∧ n < 2 * sparseScale k

instance decidableIsBlocked (n : ℕ) : Decidable (isBlocked n) :=
  decidable_of_iff (∃ k ∈ Finset.range n, sparseScale k ≤ n ∧ n < 2 * sparseScale k) <| by
    constructor
    · rintro ⟨k, _, h1, h2⟩
      exact ⟨k, h1, h2⟩
    · rintro ⟨k, h1, h2⟩
      refine ⟨k, Finset.mem_range.mpr ?_, h1, h2⟩
      exact lt_of_lt_of_le (lt_sparseScale k) h1

/-- The set of unblocked (free) indices below `N`. -/
def freeIndices (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => ¬ isBlocked n)

/-- The set of blocked indices below `N`. -/
def blockedIndices (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter isBlocked

private lemma not_isBlocked_of_lt_four {m : ℕ} (hm : m < 4) : ¬ isBlocked m := by
  rintro ⟨k, h1, _⟩
  have h4 : 4 ≤ sparseScale k := by
    unfold sparseScale
    exact le_trans (by norm_num : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k))
  omega

private lemma not_isBlocked_between {k m : ℕ}
    (hlo : 2 * sparseScale k ≤ m) (hhi : m < sparseScale (k + 1)) : ¬ isBlocked m := by
  rintro ⟨j, hj1, hj2⟩
  rcases le_or_gt j k with hjk | hjk
  · have hpow : sparseScale j ≤ sparseScale k :=
      Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hjk 1)
    omega
  · have hpow : sparseScale (k + 1) ≤ sparseScale j :=
      Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hjk 1)
    omega

private lemma blockedIndices_card_split {a b : ℕ} :
    (blockedIndices b).card ≤ (blockedIndices a).card + (b - a) := by
  have hsub : blockedIndices b ⊆ blockedIndices a ∪ Finset.Ico a b := by
    intro m hm
    simp only [blockedIndices, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Finset.mem_union, blockedIndices, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    by_cases hma : m < a
    · exact Or.inl ⟨hma, hm.2⟩
    · exact Or.inr ⟨Nat.le_of_not_lt hma, hm.1⟩
  calc (blockedIndices b).card
      ≤ (blockedIndices a ∪ Finset.Ico a b).card := Finset.card_le_card hsub
    _ ≤ (blockedIndices a).card + (Finset.Ico a b).card := Finset.card_union_le _ _
    _ = (blockedIndices a).card + (b - a) := by rw [Nat.card_Ico]

private lemma blockedIndices_eq_of_gap {a b : ℕ} (hab : a ≤ b)
    (hgap : ∀ m, a ≤ m → m < b → ¬ isBlocked m) :
    blockedIndices b = blockedIndices a := by
  ext m
  simp only [blockedIndices, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hmb, hbl⟩
    refine ⟨?_, hbl⟩
    by_contra hma
    exact hgap m (Nat.le_of_not_lt hma) hmb hbl
  · rintro ⟨hma, hbl⟩
    exact ⟨lt_of_lt_of_le hma hab, hbl⟩

private lemma blockedIndices_sparseScale_bound (k : ℕ) :
    3 * (blockedIndices (sparseScale k)).card ≤ sparseScale k := by
  induction k with
  | zero =>
    have hempty : blockedIndices (sparseScale 0) = ∅ := by
      ext m
      simp only [blockedIndices, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
        iff_false, not_and]
      intro hm
      exact not_isBlocked_of_lt_four (by simpa [sparseScale] using hm)
    simp [hempty]
  | succ k ih =>
    have h2le : 2 * sparseScale k ≤ sparseScale (k + 1) := by
      unfold sparseScale
      have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
      omega
    have heq : blockedIndices (sparseScale (k + 1)) = blockedIndices (2 * sparseScale k) :=
      blockedIndices_eq_of_gap h2le (fun m h1 h2 => not_isBlocked_between h1 h2)
    have hsplit : (blockedIndices (2 * sparseScale k)).card ≤
        (blockedIndices (sparseScale k)).card + (2 * sparseScale k - sparseScale k) :=
      blockedIndices_card_split
    have h4 : sparseScale (k + 1) = 4 * sparseScale k := by
      unfold sparseScale; ring
    rw [heq]
    omega

/-- At every horizon `N`, at most `2/3` of the indices below `N` are blocked. -/
theorem blockedIndices_card_bound (N : ℕ) : 3 * (blockedIndices N).card ≤ 2 * N := by
  suffices ∀ k M, M ≤ sparseScale k → 3 * (blockedIndices M).card ≤ 2 * M by
    exact this N N (le_of_lt (lt_sparseScale N))
  intro k
  induction k with
  | zero =>
    intro M hM
    have hempty : blockedIndices M = ∅ := by
      ext m
      simp only [blockedIndices, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
        iff_false, not_and]
      intro hm
      exact not_isBlocked_of_lt_four (by simp [sparseScale] at hM; omega)
    simp [hempty]
  | succ k ih =>
    intro M hM
    by_cases hle : M ≤ sparseScale k
    · exact ih M hle
    · push Not at hle
      have hsc := blockedIndices_sparseScale_bound k
      by_cases hmid : M ≤ 2 * sparseScale k
      · have hsplit := blockedIndices_card_split (a := sparseScale k) (b := M)
        omega
      · push Not at hmid
        have hgap : ∀ m, 2 * sparseScale k ≤ m → m < M → ¬ isBlocked m := by
          intro m h1 h2
          exact not_isBlocked_between h1 (lt_of_lt_of_le h2 hM)
        have heq := blockedIndices_eq_of_gap (le_of_lt hmid) hgap
        have hsplit := blockedIndices_card_split (a := sparseScale k) (b := 2 * sparseScale k)
        rw [heq]
        omega

/-- At every horizon `N`, at least `1/3` of the indices below `N` are free (`3 * free ≥ N`). -/
theorem freeIndices_card_ge (N : ℕ) : N ≤ 3 * (freeIndices N).card := by
  have hsum : (blockedIndices N).card + (freeIndices N).card = N := by
    unfold blockedIndices freeIndices
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hbl := blockedIndices_card_bound N
  omega

/-- The gap-word subshift `Ω_sparse(K)`: every gap is `K` or `K + 1`, and on every sparse block
`[sparseScale k, 2 * sparseScale k)` the gap is forced to be `K`. -/
def InOmegaSparse (K : ℕ) (g : ℕ → ℕ) : Prop :=
  (∀ n, g n = K ∨ g n = K + 1) ∧
  (∀ k n, sparseScale k ≤ n → n < 2 * sparseScale k → g n = K)

/-- Cumulative gap positions `T(n) = ∑_{j < n} g(j)`. -/
def gapPos (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, g j

/-- Binary indicator `ε(t) ∈ {0, 1}` of the gap-word positions `T(n)`.
When `∀ j, 1 ≤ g j`, `gapPos g n ≥ n`, so searching `n < t + 1` is exact. -/
def gapEps (g : ℕ → ℕ) (t : ℕ) : ℕ :=
  if ∃ n < t + 1, gapPos g n = t then 1 else 0

private lemma gapPos_succ (g : ℕ → ℕ) (n : ℕ) : gapPos g (n + 1) = gapPos g n + g n := by
  simp [gapPos, Finset.sum_range_succ]

private lemma gapPos_strictMono {g : ℕ → ℕ} (hg : ∀ n, 1 ≤ g n) : StrictMono (gapPos g) := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  rw [gapPos_succ]
  have := hg n
  omega

private lemma gapPos_ge_id {g : ℕ → ℕ} (hg : ∀ n, 1 ≤ g n) (n : ℕ) : n ≤ gapPos g n := by
  induction n with
  | zero => simp [gapPos]
  | succ m ih =>
    rw [gapPos_succ]
    have := hg m
    omega

private lemma gapPos_ge_mul {K : ℕ} {g : ℕ → ℕ} (hg : ∀ n, K ≤ g n) (n : ℕ) :
    K * n ≤ gapPos g n := by
  induction n with
  | zero => simp [gapPos]
  | succ m ih =>
    rw [gapPos_succ, Nat.mul_succ]
    have := hg m
    omega

private lemma gapPos_le_mul {M : ℕ} {g : ℕ → ℕ} (hg : ∀ n, g n ≤ M) (n : ℕ) :
    gapPos g n ≤ M * n := by
  induction n with
  | zero => simp [gapPos]
  | succ m ih =>
    rw [gapPos_succ, Nat.mul_succ]
    have := hg m
    omega

private lemma gapEps_le_one (g : ℕ → ℕ) (t : ℕ) : gapEps g t ≤ 1 := by
  unfold gapEps
  split_ifs <;> omega

private lemma gapEps_at_gapPos {g : ℕ → ℕ} (hg : ∀ n, 1 ≤ g n) (m : ℕ) :
    gapEps g (gapPos g m) = 1 := by
  unfold gapEps
  split_ifs with h
  · rfl
  · exfalso
    exact h ⟨m, Nat.lt_succ_of_le (gapPos_ge_id hg m), rfl⟩

private lemma gapEps_between_gapPos {g : ℕ → ℕ} (hg : ∀ n, 1 ≤ g n) (m j : ℕ)
    (hj0 : 0 < j) (hj1 : j < g m) :
    gapEps g (gapPos g m + j) = 0 := by
  unfold gapEps
  split_ifs with h
  · exfalso
    rcases h with ⟨n, _, hn⟩
    have hsm := gapPos_strictMono hg
    rcases le_or_gt n m with hnm | hnm
    · have hle : gapPos g n ≤ gapPos g m := hsm.monotone hnm
      omega
    · have hge : gapPos g (m + 1) ≤ gapPos g n := hsm.monotone hnm
      rw [gapPos_succ] at hge
      omega
  · rfl

private lemma orbit_upper_bound {g : ℕ → ℕ} {y : ℕ → ℕ}
    (horb : ∀ t, 2 * y (t + 1) = 3 * y t + gapEps g t) (t : ℕ) :
    2 ^ t * (y t + 1) ≤ 3 ^ t * (y 0 + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := horb t
    have heps := gapEps_le_one g t
    have h1 : 2 ^ (t + 1) * (y (t + 1) + 1) =
        2 ^ t * (2 * y (t + 1) + 2) := by ring
    have h2 : 2 * y (t + 1) + 2 ≤ 3 * (y t + 1) := by omega
    calc 2 ^ (t + 1) * (y (t + 1) + 1)
        = 2 ^ t * (2 * y (t + 1) + 2) := h1
      _ ≤ 2 ^ t * (3 * (y t + 1)) := Nat.mul_le_mul_left _ h2
      _ = 3 * (2 ^ t * (y t + 1)) := by ring
      _ ≤ 3 * (3 ^ t * (y 0 + 1)) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (t + 1) * (y 0 + 1) := by ring

private lemma orbit_const_K_step {K : ℕ} (hK : 1 ≤ K) {g : ℕ → ℕ}
    (hg1 : ∀ n, 1 ≤ g n) {y : ℕ → ℕ}
    (horb : ∀ t, 2 * y (t + 1) = 3 * y t + gapEps g t)
    (m : ℕ) (hgm : g m = K) :
    2 ^ K * y (gapPos g (m + 1)) = 3 ^ K * y (gapPos g m) + 3 ^ (K - 1) := by
  have hinner : ∀ j, 1 ≤ j → j ≤ K →
      2 ^ j * y (gapPos g m + j) = 3 ^ j * y (gapPos g m) + 3 ^ (j - 1) := by
    intro j hj1 hjK
    induction j with
    | zero => omega
    | succ r ih =>
      rcases eq_or_ne r 0 with rfl | hr0
      · have h0 := horb (gapPos g m)
        rw [gapEps_at_gapPos hg1 m] at h0
        simpa using h0
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hrlt : r < g m := by omega
        have hstep := horb (gapPos g m + r)
        rw [gapEps_between_gapPos hg1 m r hr1 hrlt] at hstep
        have ihr := ih hr1 (by omega)
        have hpow : 2 ^ (r + 1) * y (gapPos g m + (r + 1)) =
            2 ^ r * (2 * y (gapPos g m + r + 1)) := by
          rw [show gapPos g m + (r + 1) = gapPos g m + r + 1 by omega]; ring
        rw [hpow, hstep, Nat.add_zero]
        have h3r : 3 * 3 ^ (r - 1) = 3 ^ r := by
          cases r with
          | zero => omega
          | succ s => simp [pow_succ']
        calc 2 ^ r * (3 * y (gapPos g m + r))
            = 3 * (2 ^ r * y (gapPos g m + r)) := by ring
          _ = 3 * (3 ^ r * y (gapPos g m) + 3 ^ (r - 1)) := by rw [ihr]
          _ = 3 ^ (r + 1) * y (gapPos g m) + 3 * 3 ^ (r - 1) := by ring
          _ = 3 ^ (r + 1) * y (gapPos g m) + 3 ^ r := by rw [h3r]
  have hKeq := hinner K hK le_rfl
  rwa [gapPos_succ, hgm]

private lemma orbit_const_K_phi_step {K : ℕ} (hK : 1 ≤ K) {g : ℕ → ℕ}
    (hg1 : ∀ n, 1 ≤ g n) {y : ℕ → ℕ}
    (horb : ∀ t, 2 * y (t + 1) = 3 * y t + gapEps g t)
    (m : ℕ) (hgm : g m = K) :
    2 ^ K * ((3 ^ K - 2 ^ K) * y (gapPos g (m + 1)) + 3 ^ (K - 1)) =
      3 ^ K * ((3 ^ K - 2 ^ K) * y (gapPos g m) + 3 ^ (K - 1)) := by
  have h23 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by norm_num) K
  have hstep := orbit_const_K_step hK hg1 horb m hgm
  have h3sub : (3 ^ K - 2 ^ K) + 2 ^ K = 3 ^ K := Nat.sub_add_cancel h23
  calc 2 ^ K * ((3 ^ K - 2 ^ K) * y (gapPos g (m + 1)) + 3 ^ (K - 1))
      = (3 ^ K - 2 ^ K) * (2 ^ K * y (gapPos g (m + 1))) + 2 ^ K * 3 ^ (K - 1) := by ring
    _ = (3 ^ K - 2 ^ K) * (3 ^ K * y (gapPos g m) + 3 ^ (K - 1)) + 2 ^ K * 3 ^ (K - 1) := by
        rw [hstep]
    _ = 3 ^ K * ((3 ^ K - 2 ^ K) * y (gapPos g m)) + ((3 ^ K - 2 ^ K) + 2 ^ K) * 3 ^ (K - 1) := by
        ring
    _ = 3 ^ K * ((3 ^ K - 2 ^ K) * y (gapPos g m) + 3 ^ (K - 1)) := by
        rw [h3sub]; ring

private lemma pow_three_lt_pow_two_of_ge_two {K : ℕ} (hK : 2 ≤ K) :
    3 ^ (K + 1) < 2 ^ (2 * K + 1) := by
  induction K with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hK with hm | hm
    · have hm1 : m = 1 := by omega
      subst hm1; norm_num
    · have ihm := ih (by omega)
      have h1 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by ring
      have h2 : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by ring
      omega

private lemma nat_bernoulli_succ (a m : ℕ) :
    a ^ m + m * a ^ (m - 1) ≤ (a + 1) ^ m := by
  induction m with
  | zero => simp
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · have h1 : a * a ^ (r - 1) = a ^ r := by
        cases r with
        | zero => omega
        | succ s => simp [pow_succ']
      calc a ^ (r + 1) + (r + 1) * a ^ r
          ≤ a ^ (r + 1) + (r + 1) * a ^ r + r * a ^ (r - 1) := Nat.le_add_right _ _
        _ = (a + 1) * (a ^ r + r * a ^ (r - 1)) := by
            have : (a + 1) * (a ^ r + r * a ^ (r - 1)) =
                a ^ (r + 1) + a ^ r + r * (a * a ^ (r - 1)) + r * a ^ (r - 1) := by ring
            rw [this, h1]; ring
        _ ≤ (a + 1) * (a + 1) ^ r := Nat.mul_le_mul_left _ ih
        _ = (a + 1) ^ (r + 1) := by ring

private lemma exists_sparseScale_pow_gt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (C : ℕ) :
    ∃ k : ℕ, C * a ^ sparseScale k < b ^ sparseScale k := by
  have hba : 2 * a ^ a ≤ b ^ a := by
    have h1 : a * a ^ (a - 1) = a ^ a := by
      cases a with
      | zero => omega
      | succ s => simp [pow_succ']
    have h2 := nat_bernoulli_succ a a
    rw [h1] at h2
    have h3 : (a + 1) ^ a ≤ b ^ a := Nat.pow_le_pow_left hab a
    omega
  refine ⟨a * (C + 1), ?_⟩
  set n := sparseScale (a * (C + 1))
  have hn_gt : a * (C + 1) < n := lt_sparseScale (a * (C + 1))
  set r := n / a
  set rem := n % a
  have hdiv : a * r + rem = n := Nat.div_add_mod n a
  have hr_ge : C + 1 ≤ r := by
    rw [Nat.le_div_iff_mul_le ha]
    exact le_of_lt (by rwa [Nat.mul_comm])
  have h2r : C + 1 < 2 ^ r := lt_of_le_of_lt hr_ge (Nat.lt_two_pow_self)
  have hpow_r : 2 ^ r * a ^ (a * r) ≤ b ^ (a * r) := by
    calc 2 ^ r * a ^ (a * r)
        = (2 * a ^ a) ^ r := by rw [mul_pow, pow_mul]
      _ ≤ (b ^ a) ^ r := Nat.pow_le_pow_left hba r
      _ = b ^ (a * r) := by rw [pow_mul]
  have hrem : a ^ rem ≤ b ^ rem := Nat.pow_le_pow_left (le_of_lt hab) rem
  have hbn : 2 ^ r * a ^ n ≤ b ^ n := by
    rw [← hdiv, pow_add, pow_add]
    calc 2 ^ r * (a ^ (a * r) * a ^ rem)
        = (2 ^ r * a ^ (a * r)) * a ^ rem := by ring
      _ ≤ b ^ (a * r) * b ^ rem := Nat.mul_le_mul hpow_r hrem
  have han_pos : 0 < a ^ n := Nat.pow_pos ha
  have hlt : C * a ^ n < 2 ^ r * a ^ n :=
    Nat.mul_lt_mul_of_pos_right (by omega) han_pos
  exact lt_of_lt_of_le hlt hbn

/-- **Theorem 1A — Unconditional Positive-Entropy Orbit Exclusion (`Ω_sparse`):**
For every `K ≥ 2`, NO gap word `g` in `InOmegaSparse K` admits a positive `3/2`-orbit
`2 * y (t + 1) = 3 * y t + gapEps g t` (`y 0 ≥ 1`). -/
theorem omegaSparse_no_positive_orbit {K : ℕ} (hK : 2 ≤ K)
    {g : ℕ → ℕ} (hg : InOmegaSparse K g)
    (y : ℕ → ℕ) (_hy0 : 1 ≤ y 0)
    (horb : ∀ t, 2 * y (t + 1) = 3 * y t + gapEps g t) :
    False := by
  have hg1 : ∀ n, 1 ≤ g n := by
    intro n; rcases hg.1 n with h | h <;> omega
  have hg_le : ∀ n, g n ≤ K + 1 := by
    intro n; rcases hg.1 n with h | h <;> omega
  set a := 3 ^ (K + 1)
  set b := 2 ^ (2 * K + 1)
  have hab : a < b := pow_three_lt_pow_two_of_ge_two hK
  have ha : 1 ≤ a := Nat.one_le_pow _ _ (by norm_num)
  set C := 3 ^ K * (y 0 + 2)
  obtain ⟨k, hk⟩ := exists_sparseScale_pow_gt ha hab C
  set n := sparseScale k
  let Φ : ℕ → ℕ := fun m => (3 ^ K - 2 ^ K) * y (gapPos g m) + 3 ^ (K - 1)
  have hiter : ∀ r, r ≤ n → 2 ^ (K * r) * Φ (n + r) = 3 ^ (K * r) * Φ n := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hgr : g (n + r) = K := hg.2 k (n + r) (by omega) (by omega)
      have hstep := orbit_const_K_phi_step (by omega : 1 ≤ K) hg1 horb (n + r) hgr
      have ihr := ih (by omega)
      calc 2 ^ (K * (r + 1)) * Φ (n + (r + 1))
          = 2 ^ (K * r) * (2 ^ K * Φ ((n + r) + 1)) := by
              rw [show n + (r + 1) = (n + r) + 1 by omega, Nat.mul_succ, pow_add]; ring
        _ = 2 ^ (K * r) * (3 ^ K * Φ (n + r)) := by rw [hstep]
        _ = 3 ^ K * (2 ^ (K * r) * Φ (n + r)) := by ring
        _ = 3 ^ K * (3 ^ (K * r) * Φ n) := by rw [ihr]
        _ = 3 ^ (K * (r + 1)) * Φ n := by rw [Nat.mul_succ, pow_add]; ring
  have hrun := hiter n le_rfl
  have hcop : Nat.Coprime (2 ^ (K * n)) (3 ^ (K * n)) :=
    (by decide : Nat.Coprime 2 3).pow (K * n) (K * n)
  have hdvd : 2 ^ (K * n) ∣ Φ n :=
    hcop.dvd_of_dvd_mul_left ⟨Φ (n + n), hrun.symm⟩
  have hΦ_pos : 0 < Φ n := by
    dsimp [Φ]
    have : 0 < 3 ^ (K - 1) := Nat.pow_pos (by norm_num)
    omega
  have hle_Φ : 2 ^ (K * n) ≤ Φ n := Nat.le_of_dvd hΦ_pos hdvd
  set T := gapPos g n
  have hT_le : T ≤ (K + 1) * n := gapPos_le_mul hg_le n
  have hyT : 2 ^ T * y T ≤ 3 ^ T * (y 0 + 1) := by
    have h := orbit_upper_bound horb T
    have : 2 ^ T * y T ≤ 2 ^ T * (y T + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    exact le_trans this h
  have h2T_le_3T : 2 ^ T ≤ 3 ^ T := Nat.pow_le_pow_left (by norm_num) T
  have h3sub_le : 3 ^ K - 2 ^ K ≤ 3 ^ K := Nat.sub_le _ _
  have h3km1_le : 3 ^ (K - 1) ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le K 1)
  have hmulT : 2 ^ (K * n + T) ≤ C * 3 ^ T := by
    calc 2 ^ (K * n + T)
        = 2 ^ T * 2 ^ (K * n) := by rw [pow_add, mul_comm]
      _ ≤ 2 ^ T * ((3 ^ K - 2 ^ K) * y T + 3 ^ (K - 1)) := Nat.mul_le_mul_left _ hle_Φ
      _ = (3 ^ K - 2 ^ K) * (2 ^ T * y T) + 2 ^ T * 3 ^ (K - 1) := by ring
      _ ≤ 3 ^ K * (3 ^ T * (y 0 + 1)) + 3 ^ T * 3 ^ K :=
          Nat.add_le_add (Nat.mul_le_mul h3sub_le hyT) (Nat.mul_le_mul h2T_le_3T h3km1_le)
      _ = C * 3 ^ T := by dsimp [C]; ring
  have hrem_le : 2 ^ ((K + 1) * n - T) ≤ 3 ^ ((K + 1) * n - T) :=
    Nat.pow_le_pow_left (by norm_num) _
  have hbn_le : b ^ n ≤ C * a ^ n := by
    have hmul_eq : (2 * K + 1) * n = K * n + (K + 1) * n := by ring
    have hexp2 : K * n + T + ((K + 1) * n - T) = (2 * K + 1) * n := by omega
    have hexp3 : T + ((K + 1) * n - T) = (K + 1) * n := by omega
    calc b ^ n
        = 2 ^ ((2 * K + 1) * n) := by dsimp [b]; rw [← pow_mul]
      _ = 2 ^ (K * n + T) * 2 ^ ((K + 1) * n - T) := by rw [← pow_add, hexp2]
      _ ≤ (C * 3 ^ T) * 3 ^ ((K + 1) * n - T) := Nat.mul_le_mul hmulT hrem_le
      _ = C * (3 ^ T * 3 ^ ((K + 1) * n - T)) := by ring
      _ = C * 3 ^ ((K + 1) * n) := by rw [← pow_add, hexp3]
      _ = C * a ^ n := by dsimp [a]; rw [← pow_mul]
  omega

/-- Construct an `Ω_sparse(K)` gap word from any binary assignment on `freeIndices N`. -/
def wordOfFree (K N : ℕ) (f : {n // n ∈ freeIndices N} → Bool) (n : ℕ) : ℕ :=
  if h : n ∈ freeIndices N then (if f ⟨n, h⟩ then K + 1 else K) else K

private lemma wordOfFree_inOmegaSparse (K N : ℕ) (f : {n // n ∈ freeIndices N} → Bool) :
    InOmegaSparse K (wordOfFree K N f) := by
  constructor
  · intro n
    unfold wordOfFree
    split_ifs <;> simp
  · intro k n h1 h2
    unfold wordOfFree
    have hnot : n ∉ freeIndices N := by
      simp only [freeIndices, Finset.mem_filter, not_and, not_not]
      intro _
      exact ⟨k, h1, h2⟩
    simp [hnot]

/-- **Theorem 1B — Strictly Positive Lower Topological Entropy (`≥ 1/3` bit/step) of `Ω_sparse(K)`:**
For every `K` and horizon `N`, there is a finite set `S` of at least `2 ^ (N / 3)` distinct
length-`N` prefixes of words in `InOmegaSparse K`. -/
theorem omegaSparse_exponential_prefixes (K N : ℕ) :
    ∃ S : Finset (Fin N → ℕ),
      (∀ p ∈ S, ∃ g, InOmegaSparse K g ∧ ∀ i : Fin N, g i.1 = p i) ∧
      2 ^ (N / 3) ≤ S.card := by
  let φ : ({n // n ∈ freeIndices N} → Bool) → (Fin N → ℕ) :=
    fun f i => wordOfFree K N f i.1
  have hinj : Function.Injective φ := by
    intro f₁ f₂ hEq
    funext ⟨n, hn⟩
    have hn_lt : n < N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
    have hval := congrFun hEq ⟨n, hn_lt⟩
    dsimp [φ, wordOfFree] at hval
    simp only [hn, ↓reduceDIte] at hval
    cases h1 : f₁ ⟨n, hn⟩ <;> cases h2 : f₂ ⟨n, hn⟩ <;> simp [h1, h2] at hval ⊢
  refine ⟨Finset.univ.image φ, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨f, _, rfl⟩
    exact ⟨wordOfFree K N f, wordOfFree_inOmegaSparse K N f, fun _ => rfl⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe]
    have hfree : N / 3 ≤ (freeIndices N).card := by
      have h := freeIndices_card_ge N
      omega
    exact Nat.pow_le_pow_right (by norm_num) hfree

/-! ## Section 2: Unconditional Power-Saving Density-Zero Bound -/

/-- A positive integer `y0` survives to depth `M` with gap parameter `K` if there exist
a `{K, K + 1}` gap word `g` and an orbit `y` starting at `y 0 = y0` satisfying
`2 * y (t + 1) = 3 * y t + gapEps g t` for all `t < M`. -/
def SurvivesToDepth (K M y0 : ℕ) : Prop :=
  ∃ (y : ℕ → ℕ) (g : ℕ → ℕ),
    y 0 = y0 ∧
    (∀ n, g n = K ∨ g n = K + 1) ∧
    (∀ t < M, 2 * y (t + 1) = 3 * y t + gapEps g t)

/-- Finite 2-adic/3-adic carry polynomial `∑_{j < t} ε(j) * 3^(t - 1 - j) * 2^j`. -/
private def orbitCarry (ε : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, ε j * 3 ^ (t - 1 - j) * 2 ^ j

private lemma orbit_unroll_carry {y ε : ℕ → ℕ} {M : ℕ}
    (horb : ∀ t < M, 2 * y (t + 1) = 3 * y t + ε t) :
    ∀ t ≤ M, 2 ^ t * y t = 3 ^ t * y 0 + orbitCarry ε t := by
  intro t ht
  induction t with
  | zero => simp [orbitCarry]
  | succ t ih =>
    have hstep := horb t (by omega)
    have iht := ih (by omega)
    have hcarry : orbitCarry ε (t + 1) = 3 * orbitCarry ε t + ε t * 2 ^ t := by
      unfold orbitCarry
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj_lt : j < t := Finset.mem_range.mp hj
      have hexp : t - j = (t - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    calc 2 ^ (t + 1) * y (t + 1)
        = 2 ^ t * (2 * y (t + 1)) := by ring
      _ = 2 ^ t * (3 * y t + ε t) := by rw [hstep]
      _ = 3 * (2 ^ t * y t) + ε t * 2 ^ t := by ring
      _ = 3 * (3 ^ t * y 0 + orbitCarry ε t) + ε t * 2 ^ t := by rw [iht]
      _ = 3 ^ (t + 1) * y 0 + (3 * orbitCarry ε t + ε t * 2 ^ t) := by ring
      _ = 3 ^ (t + 1) * y 0 + orbitCarry ε (t + 1) := by rw [hcarry]

private lemma orbitCarry_congr {ε₁ ε₂ : ℕ → ℕ} {M : ℕ}
    (h : ∀ t < M, ε₁ t = ε₂ t) :
    orbitCarry ε₁ M = orbitCarry ε₂ M := by
  unfold orbitCarry
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [h j (Finset.mem_range.mp hj)]

private lemma gapEps_eq_of_prefix_eq {K M : ℕ} (hK : 1 ≤ K) {g₁ g₂ : ℕ → ℕ}
    (hg₁ : ∀ n, g₁ n = K ∨ g₁ n = K + 1)
    (hg₂ : ∀ n, g₂ n = K ∨ g₂ n = K + 1)
    (hpref : ∀ n < M / K + 1, g₁ n = g₂ n) :
    ∀ t < M, gapEps g₁ t = gapEps g₂ t := by
  have hg1_ge : ∀ n, K ≤ g₁ n := fun n => by rcases hg₁ n with h | h <;> omega
  have hg2_ge : ∀ n, K ≤ g₂ n := fun n => by rcases hg₂ n with h | h <;> omega
  have hpos_eq : ∀ n ≤ M / K + 1, gapPos g₁ n = gapPos g₂ n := by
    intro n hn
    unfold gapPos
    refine Finset.sum_congr rfl (fun j hj => hpref j (lt_of_lt_of_le (Finset.mem_range.mp hj) hn))
  have hL_gt1 : M < gapPos g₁ (M / K + 1) := by
    have h1 := gapPos_ge_mul hg1_ge (M / K + 1)
    have h2 : M < K * (M / K + 1) := by
      have := Nat.div_add_mod M K
      have := Nat.mod_lt M hK
      nlinarith
    omega
  have hL_gt2 : M < gapPos g₂ (M / K + 1) := by
    rwa [← hpos_eq (M / K + 1) le_rfl]
  intro t ht
  unfold gapEps
  congr 1
  apply propext
  constructor
  · rintro ⟨n, hn_lt, hnt⟩
    have hn_le : n ≤ M / K + 1 := by
      by_contra hgt
      push Not at hgt
      have hge : gapPos g₁ (M / K + 1) ≤ gapPos g₁ n :=
        (gapPos_strictMono (fun m => le_trans hK (hg1_ge m))).monotone (le_of_lt hgt)
      omega
    exact ⟨n, hn_lt, by rw [← hpos_eq n hn_le, hnt]⟩
  · rintro ⟨n, hn_lt, hnt⟩
    have hn_le : n ≤ M / K + 1 := by
      by_contra hgt
      push Not at hgt
      have hge : gapPos g₂ (M / K + 1) ≤ gapPos g₂ n :=
        (gapPos_strictMono (fun m => le_trans hK (hg2_ge m))).monotone (le_of_lt hgt)
      omega
    exact ⟨n, hn_lt, by rw [hpos_eq n hn_le, hnt]⟩

section
open Classical

/-- **Theorem 2 — Unconditional Power-Saving Density-Zero Bound:**
For every `K ≥ 1` and depth `M`, the number of positive integers `y0 ∈ [1, 2^M]` surviving to
depth `M` along a `{K, K + 1}` gap-word `3/2`-orbit is at most `2 ^ (M / K + 2)` (in fact
`≤ 2 ^ (M / K + 1)`). -/
theorem surviving_seeds_card_le_pow {K : ℕ} (hK : 1 ≤ K) (M : ℕ) :
    ((Finset.Icc 1 (2 ^ M)).filter (SurvivesToDepth K M)).card ≤ 2 ^ (M / K + 2) := by
  set S := (Finset.Icc 1 (2 ^ M)).filter (SurvivesToDepth K M)
  set L := M / K + 1
  let encode : ℕ → (Fin L → Bool) := fun y0 i =>
    if h : SurvivesToDepth K M y0 then
      decide (Classical.choose (Classical.choose_spec h) i.1 = K + 1)
    else
      false
  have hinj : Set.InjOn encode (S : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hy₁' := Finset.mem_filter.mp hy₁
    have hy₂' := Finset.mem_filter.mp hy₂
    have hs₁ : SurvivesToDepth K M y₁ := hy₁'.2
    have hs₂ : SurvivesToDepth K M y₂ := hy₂'.2
    have hspec₁ := Classical.choose_spec (Classical.choose_spec hs₁)
    have hspec₂ := Classical.choose_spec (Classical.choose_spec hs₂)
    have hpref : ∀ n < L,
        Classical.choose (Classical.choose_spec hs₁) n =
          Classical.choose (Classical.choose_spec hs₂) n := by
      intro n hn
      have hbit := congrFun hEq ⟨n, hn⟩
      dsimp [encode] at hbit
      simp only [hs₁, hs₂, ↓reduceDIte] at hbit
      rcases hspec₁.2.1 n with h1 | h1 <;> rcases hspec₂.2.1 n with h2 | h2
      · rw [h1, h2]
      · simp [h1, h2] at hbit
      · simp [h1, h2] at hbit
      · rw [h1, h2]
    have heps := gapEps_eq_of_prefix_eq hK hspec₁.2.1 hspec₂.2.1 hpref
    have hcarry := orbitCarry_congr heps
    have hun₁ := orbit_unroll_carry hspec₁.2.2 M le_rfl
    have hun₂ := orbit_unroll_carry hspec₂.2.2 M le_rfl
    have h1eq : 2 ^ M * Classical.choose hs₁ M =
        3 ^ M * y₁ + orbitCarry (gapEps (Classical.choose (Classical.choose_spec hs₁))) M :=
      hun₁.trans (congrArg (fun a => 3 ^ M * a +
        orbitCarry (gapEps (Classical.choose (Classical.choose_spec hs₁))) M) hspec₁.1)
    have h2eq : 2 ^ M * Classical.choose hs₂ M =
        3 ^ M * y₂ + orbitCarry (gapEps (Classical.choose (Classical.choose_spec hs₁))) M :=
      hun₂.trans ((congrArg (fun a => 3 ^ M * a +
        orbitCarry (gapEps (Classical.choose (Classical.choose_spec hs₂))) M) hspec₂.1).trans
        (congrArg (fun c => 3 ^ M * y₂ + c) hcarry.symm))
    have hmod : 3 ^ M * y₁ ≡ 3 ^ M * y₂ [MOD 2 ^ M] := by
      rw [Nat.ModEq]
      have h1 : (3 ^ M * y₁ +
          orbitCarry (gapEps (Classical.choose (Classical.choose_spec hs₁))) M) % 2 ^ M = 0 := by
        rw [← h1eq]; exact Nat.mul_mod_right _ _
      have h2 : (3 ^ M * y₂ +
          orbitCarry (gapEps (Classical.choose (Classical.choose_spec hs₁))) M) % 2 ^ M = 0 := by
        rw [← h2eq]; exact Nat.mul_mod_right _ _
      have hadd : 3 ^ M * y₁ +
            orbitCarry (gapEps (Classical.choose (Classical.choose_spec hs₁))) M ≡
          3 ^ M * y₂ +
            orbitCarry (gapEps (Classical.choose (Classical.choose_spec hs₁))) M [MOD 2 ^ M] := by
        rw [Nat.ModEq, h1, h2]
      exact Nat.ModEq.add_right_cancel' _ hadd
    have hcop : Nat.Coprime (2 ^ M) (3 ^ M) := (by decide : Nat.Coprime 2 3).pow M M
    have hy_mod : y₁ ≡ y₂ [MOD 2 ^ M] := Nat.ModEq.cancel_left_of_coprime hcop hmod
    have hb₁ := Finset.mem_Icc.mp hy₁'.1
    have hb₂ := Finset.mem_Icc.mp hy₂'.1
    have h1 : (y₁ - 1) % 2 ^ M = y₁ - 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (y₂ - 1) % 2 ^ M = y₂ - 1 := Nat.mod_eq_of_lt (by omega)
    have hsub : y₁ - 1 ≡ y₂ - 1 [MOD 2 ^ M] := by
      have : (y₁ - 1) + 1 ≡ (y₂ - 1) + 1 [MOD 2 ^ M] := by
        rwa [Nat.sub_add_cancel hb₁.1, Nat.sub_add_cancel hb₂.1]
      exact Nat.ModEq.add_right_cancel' 1 this
    rw [Nat.ModEq, h1, h2] at hsub
    omega
  have hcard : S.card ≤ (Finset.univ : Finset (Fin L → Bool)).card :=
    Finset.card_le_card_of_injOn encode (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have hLle : L ≤ M / K + 2 := by dsimp [L]; omega
  exact le_trans hcard (Nat.pow_le_pow_right (by norm_num) hLle)

end

/-! ## Section 3: Exact Mahler Z-Number Reduction (`K ≥ 3`) & Sharp `K = 1` Witness -/

/-- A Mahler Z-number: a positive real `ξ` such that `{ξ * (3/2)^t} < 1/2` for all `t : ℕ`. -/
def IsMahlerZNumber (ξ : ℝ) : Prop :=
  0 < ξ ∧ ∀ t : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ t) < 1 / 2

private lemma summable_gapTail (g : ℕ → ℕ) (t : ℕ) :
    Summable (fun j : ℕ => ((gapEps g (t + j) : ℝ) / 3) * (2 / 3 : ℝ) ^ j) := by
  have hgeom : Summable (fun j : ℕ => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3)
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hgeom
  · positivity
  · have hle : (gapEps g (t + j) : ℝ) ≤ 1 := by exact_mod_cast gapEps_le_one g (t + j)
    have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ j := by positivity
    nlinarith

private lemma gapTail_block_bound {K : ℕ} (hK : 1 ≤ K) {g : ℕ → ℕ}
    (hgK : ∀ n, K ≤ g n) (t m : ℕ) :
    ∑ i ∈ Finset.range K,
        ((gapEps g (t + (m * K + i)) : ℝ) / 3) * (2 / 3 : ℝ) ^ (m * K + i)
      ≤ (1 / 3 : ℝ) * ((2 / 3 : ℝ) ^ K) ^ m := by
  have hg1 : ∀ n, 1 ≤ g n := fun n => le_trans hK (hgK n)
  have huniq : ∀ i₁ ∈ Finset.range K, ∀ i₂ ∈ Finset.range K,
      gapEps g (t + (m * K + i₁)) = 1 → gapEps g (t + (m * K + i₂)) = 1 → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ h1 h2
    have hi₁' := Finset.mem_range.mp hi₁
    have hi₂' := Finset.mem_range.mp hi₂
    unfold gapEps at h1 h2
    split_ifs at h1 with he1
    · split_ifs at h2 with he2
      · rcases he1 with ⟨n₁, _, hn₁⟩
        rcases he2 with ⟨n₂, _, hn₂⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hn_lt : n₁ < n₂ := (gapPos_strictMono hg1).lt_iff_lt.mp (by omega)
          have hge : gapPos g (n₁ + 1) ≤ gapPos g n₂ :=
            (gapPos_strictMono hg1).monotone hn_lt
          rw [gapPos_succ] at hge
          have := hgK n₁
          omega
        · have hn_lt : n₂ < n₁ := (gapPos_strictMono hg1).lt_iff_lt.mp (by omega)
          have hge : gapPos g (n₂ + 1) ≤ gapPos g n₁ :=
            (gapPos_strictMono hg1).monotone hn_lt
          rw [gapPos_succ] at hge
          have := hgK n₂
          omega
  by_cases hex : ∃ i ∈ Finset.range K, gapEps g (t + (m * K + i)) = 1
  · rcases hex with ⟨i₀, hi₀, he₀⟩
    have hsum_single :
        ∑ i ∈ Finset.range K,
            ((gapEps g (t + (m * K + i)) : ℝ) / 3) * (2 / 3 : ℝ) ^ (m * K + i) =
          ((gapEps g (t + (m * K + i₀)) : ℝ) / 3) * (2 / 3 : ℝ) ^ (m * K + i₀) := by
      refine Finset.sum_eq_single i₀ (fun i hi hne => ?_) (fun hnot => absurd hi₀ hnot)
      have h0 : gapEps g (t + (m * K + i)) = 0 := by
        have hle := gapEps_le_one g (t + (m * K + i))
        by_contra hne0
        have h1 : gapEps g (t + (m * K + i)) = 1 := by omega
        exact hne (huniq i hi i₀ hi₀ h1 he₀)
      simp [h0]
    rw [hsum_single, he₀]
    simp only [Nat.cast_one]
    have hpow_le : (2 / 3 : ℝ) ^ (m * K + i₀) ≤ ((2 / 3 : ℝ) ^ K) ^ m := by
      rw [← pow_mul, mul_comm K m, pow_add]
      have h1 : (2 / 3 : ℝ) ^ i₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (m * K) := by positivity
      nlinarith
    linarith
  · push Not at hex
    have hzero :
        ∑ i ∈ Finset.range K,
            ((gapEps g (t + (m * K + i)) : ℝ) / 3) * (2 / 3 : ℝ) ^ (m * K + i) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have h0 : gapEps g (t + (m * K + i)) = 0 := by
        have hle := gapEps_le_one g (t + (m * K + i))
        have hne1 := hex i hi
        omega
      simp [h0]
    rw [hzero]
    positivity

private lemma sum_range_mul_split (f : ℕ → ℝ) (N K : ℕ) :
    ∑ j ∈ Finset.range (N * K), f j =
      ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range K, f (m * K + i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **Theorem 3A — Exact Mahler Z-Number Reduction for all `K ≥ 3`:**
Every positive `3/2`-orbit whose `1`-positions form a `{K, K + 1}` gap word with `K ≥ 3`
produces an explicit Mahler Z-number `ξ = y 0 + (1/3) * ∑' j, ε_j * (2/3)^j`. -/
theorem gap_orbit_implies_mahler_Z_number {K : ℕ} (hK : 3 ≤ K)
    {g : ℕ → ℕ} (hg : ∀ n, g n = K ∨ g n = K + 1)
    (y : ℕ → ℕ) (hy0 : 1 ≤ y 0)
    (horb : ∀ t, 2 * y (t + 1) = 3 * y t + gapEps g t) :
    ∃ ξ : ℝ, IsMahlerZNumber ξ := by
  have hgK : ∀ n, K ≤ g n := fun n => by rcases hg n with h | h <;> omega
  let r : ℕ → ℝ := fun t => ∑' j : ℕ, ((gapEps g (t + j) : ℝ) / 3) * (2 / 3 : ℝ) ^ j
  have hr_nonneg : ∀ t, 0 ≤ r t := fun t => tsum_nonneg (fun j => by positivity)
  have hr_rec : ∀ t, (3 / 2 : ℝ) * r t = (gapEps g t : ℝ) / 2 + r (t + 1) := by
    intro t
    have hsum := summable_gapTail g t
    have hsplit : r t =
        ((gapEps g (t + 0) : ℝ) / 3) * (2 / 3 : ℝ) ^ 0 +
        ∑' j : ℕ, ((gapEps g (t + (j + 1)) : ℝ) / 3) * (2 / 3 : ℝ) ^ (j + 1) :=
      hsum.tsum_eq_zero_add
    have htail :
        (∑' j : ℕ, ((gapEps g (t + (j + 1)) : ℝ) / 3) * (2 / 3 : ℝ) ^ (j + 1)) =
          (2 / 3 : ℝ) * r (t + 1) := by
      rw [← tsum_mul_left]
      congr 1; funext j
      rw [show t + (j + 1) = (t + 1) + j by omega, pow_succ']
      ring
    rw [hsplit, htail]
    simp only [Nat.add_zero, pow_zero, mul_one]
    ring
  have hr_lt_half : ∀ t, r t < 1 / 2 := by
    intro t
    have hle_9_19 : r t ≤ 9 / 19 := by
      refine (summable_gapTail g t).tsum_le_of_sum_range_le (fun M => ?_)
      have hM_le : M ≤ (M + 1) * K := by
        have : M + 1 ≤ (M + 1) * K := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hmono :
          ∑ j ∈ Finset.range M, ((gapEps g (t + j) : ℝ) / 3) * (2 / 3 : ℝ) ^ j ≤
            ∑ j ∈ Finset.range ((M + 1) * K), ((gapEps g (t + j) : ℝ) / 3) * (2 / 3 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM_le) (fun _ _ _ => by positivity)
      rw [sum_range_mul_split] at hmono
      have hblk :
          ∑ m ∈ Finset.range (M + 1),
              ∑ i ∈ Finset.range K,
                ((gapEps g (t + (m * K + i)) : ℝ) / 3) * (2 / 3 : ℝ) ^ (m * K + i) ≤
            ∑ m ∈ Finset.range (M + 1), (1 / 3 : ℝ) * ((2 / 3 : ℝ) ^ K) ^ m :=
        Finset.sum_le_sum (fun m _ => gapTail_block_bound (by omega) hgK t m)
      have hq_le : (2 / 3 : ℝ) ^ K ≤ 8 / 27 := by
        have : (2 / 3 : ℝ) ^ K ≤ (2 / 3 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
        norm_num at this ⊢
        exact this
      have hgeom_le :
          ∑ m ∈ Finset.range (M + 1), (1 / 3 : ℝ) * ((2 / 3 : ℝ) ^ K) ^ m ≤
            ∑ m ∈ Finset.range (M + 1), (1 / 3 : ℝ) * (8 / 27 : ℝ) ^ m := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        have : ((2 / 3 : ℝ) ^ K) ^ m ≤ (8 / 27 : ℝ) ^ m :=
          pow_le_pow_left₀ (by positivity) hq_le m
        linarith
      have hgeom_sum :
          ∑ m ∈ Finset.range (M + 1), (1 / 3 : ℝ) * (8 / 27 : ℝ) ^ m ≤ 9 / 19 := by
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (8 / 27 : ℝ) ≠ 1)]
        have hpos : (0 : ℝ) ≤ (8 / 27 : ℝ) ^ (M + 1) := by positivity
        have hsimp : (1 / 3 : ℝ) * (((8 / 27 : ℝ) ^ (M + 1) - 1) / (8 / 27 - 1)) =
            (9 / 19 : ℝ) * (1 - (8 / 27 : ℝ) ^ (M + 1)) := by ring
        rw [hsimp]
        nlinarith
      linarith
    linarith
  refine ⟨(y 0 : ℝ) + r 0, ?_, ?_⟩
  · have hy0' : (1 : ℝ) ≤ (y 0 : ℝ) := by exact_mod_cast hy0
    linarith [hr_nonneg 0]
  · have hxi_eq : ∀ t, ((y 0 : ℝ) + r 0) * (3 / 2 : ℝ) ^ t = (y t : ℝ) + r t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep : (2 : ℝ) * (y (t + 1) : ℝ) = 3 * (y t : ℝ) + (gapEps g t : ℝ) := by
          exact_mod_cast horb t
        calc ((y 0 : ℝ) + r 0) * (3 / 2 : ℝ) ^ (t + 1)
            = (((y 0 : ℝ) + r 0) * (3 / 2 : ℝ) ^ t) * (3 / 2 : ℝ) := by ring
          _ = ((y t : ℝ) + r t) * (3 / 2 : ℝ) := by rw [ih]
          _ = (3 / 2 : ℝ) * (y t : ℝ) + (3 / 2 : ℝ) * r t := by ring
          _ = (3 / 2 : ℝ) * (y t : ℝ) + ((gapEps g t : ℝ) / 2 + r (t + 1)) := by rw [hr_rec t]
          _ = (y (t + 1) : ℝ) + r (t + 1) := by linarith
    intro t
    rw [hxi_eq t, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨hr_nonneg t, by linarith [hr_lt_half t]⟩]
    exact hr_lt_half t

/-- **Theorem 3B — Sharp `K = 1` Negative-Integer Witness:**
At `K = 1`, the compressed odd-integer orbit equation `2^(1 + δ_{n+1}) v_{n+1} = 3^(1 + δ_n) v_n + 1`
admits the exact constant negative-integer solution `v_n = -1, δ_n = 0`. -/
theorem K1_negative_integer_orbit_exists :
    ∃ (v : ℕ → ℤ) (δ : ℕ → ℕ),
      (∀ n, δ n = 0 ∨ δ n = 1) ∧
      (∀ n, (2 : ℤ) ^ (1 + δ (n + 1)) * v (n + 1) = (3 : ℤ) ^ (1 + δ n) * v n + 1) :=
  ⟨fun _ => -1, fun _ => 0, fun _ => Or.inl rfl, fun _ => by norm_num⟩

/-! ## Section 4: 3-Adic Backward Disjointness Lemma (`Ẽ_K^{(3)} ∩ ℤ = ∅` for all `K ≥ 2`) -/

/-- **Theorem 4 — 3-Adic Backward Disjointness Lemma (`K ≥ 2`):**
For every `K ≥ 2`, there is NO backward integer orbit `y : ℤ → ℤ` satisfying
`2 * y (t + 1) = 3 * y t + ω t` for all `t ≤ 0`, where `ω : ℤ → ℕ` is a binary sequence
with no two `1`s at distance `1 .. K - 1` and at least one `1` in every window of length `K + 1`. -/
theorem no_biinfinite_integer_gap_orbit_of_K_ge_2 {K : ℕ} (hK : 2 ≤ K)
    (y : ℤ → ℤ) (ω : ℤ → ℕ)
    (hbin : ∀ t : ℤ, ω t = 0 ∨ ω t = 1)
    (hsep : ∀ t : ℤ, ∀ d : ℕ, 1 ≤ d → d < K → ω t = 1 → ω (t + d) = 0)
    (hwin : ∀ t : ℤ, ∃ d : ℕ, d ≤ K ∧ ω (t + d) = 1)
    (horb : ∀ t : ℤ, t ≤ 0 → 2 * y (t + 1) = 3 * y t + (ω t : ℤ)) :
    False := by
  have hex_small : ∃ t₀ : ℤ, t₀ ≤ 0 ∧ |y t₀| ≤ 1 := by
    suffices ∀ m : ℕ, ∀ t : ℤ, t ≤ 0 → (y t).natAbs ≤ m → ∃ t₀ : ℤ, t₀ ≤ 0 ∧ |y t₀| ≤ 1 from
      this (y 0).natAbs 0 le_rfl le_rfl
    intro m
    induction m with
    | zero =>
      intro t ht h0
      refine ⟨t, ht, ?_⟩
      have : y t = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      simp [this]
    | succ m ih =>
      intro t ht hle
      by_cases hsmall : |y t| ≤ 1
      · exact ⟨t, ht, hsmall⟩
      · have hstep := horb (t - 1) (by omega)
        rw [sub_add_cancel] at hstep
        have hw := hbin (t - 1)
        have hlt : (y (t - 1)).natAbs < (y t).natAbs := by
          have hgt1 : 1 < |y t| := lt_of_not_ge hsmall
          rcases le_or_gt 0 (y t) with hy | hy
          · rw [abs_of_nonneg hy] at hgt1
            rcases hw with h | h <;> rw [h] at hstep <;> omega
          · rw [abs_of_neg hy] at hgt1
            rcases hw with h | h <;> rw [h] at hstep <;> omega
        exact ih (t - 1) (by omega) (by omega)
  rcases hex_small with ⟨t₀, ht₀, hsmall⟩
  have hcases : y t₀ = 0 ∨ y t₀ = -1 ∨ y t₀ = 1 := by
    rcases le_or_gt 0 (y t₀) with hge | hlt
    · rw [abs_of_nonneg hge] at hsmall; omega
    · rw [abs_of_neg hlt] at hsmall; omega
  rcases hcases with hzero | hneg | hpos
  · have hback : ∀ n : ℕ, y (t₀ - n) = 0 ∧ (1 ≤ n → ω (t₀ - n) = 0) := by
      intro n
      induction n with
      | zero => exact ⟨by simpa using hzero, by omega⟩
      | succ n ih =>
        have hstep := horb (t₀ - (n + 1 : ℕ)) (by omega)
        have heq : t₀ - (n + 1 : ℕ) + 1 = t₀ - n := by push_cast; ring
        rw [heq, ih.1] at hstep
        have hw := hbin (t₀ - (n + 1 : ℕ))
        rcases hw with h0 | h1
        · rw [h0] at hstep
          exact ⟨by omega, fun _ => h0⟩
        · rw [h1] at hstep; omega
    rcases hwin (t₀ - (K + 1 : ℕ)) with ⟨d, hd, hwd⟩
    have hidx : t₀ - (K + 1 : ℕ) + (d : ℤ) = t₀ - ((K + 1 - d : ℕ) : ℤ) := by
      have : (d : ℤ) ≤ (K + 1 : ℕ) := by omega
      omega
    rw [hidx] at hwd
    have h0 := (hback (K + 1 - d)).2 (by omega)
    omega
  · have h1 := horb (t₀ - 1) (by omega)
    rw [sub_add_cancel, hneg] at h1
    have hw1 := hbin (t₀ - 1)
    have hω1 : ω (t₀ - 1) = 1 ∧ y (t₀ - 1) = -1 := by
      rcases hw1 with h | h <;> rw [h] at h1 <;> omega
    have h2 := horb (t₀ - 2) (by omega)
    rw [show t₀ - 2 + 1 = t₀ - 1 by ring, hω1.2] at h2
    have hw2 := hbin (t₀ - 2)
    have hω2 : ω (t₀ - 2) = 1 := by
      rcases hw2 with h | h <;> rw [h] at h2 <;> omega
    have hsep0 := hsep (t₀ - 2) 1 le_rfl (by omega) hω2
    rw [show t₀ - 2 + (1 : ℕ) = t₀ - 1 by push_cast; ring] at hsep0
    omega
  · have h1 := horb (t₀ - 1) (by omega)
    rw [sub_add_cancel, hpos] at h1
    rcases hbin (t₀ - 1) with h | h <;> rw [h] at h1 <;> omega

/-! ## Section 5: 6-Line Unconditional Floor & Exact 2-Adic/3-Adic Reciprocity Law -/

/-- Exact mixed-base carry polynomial `C_t(ω) = ∑_{j < t} ω_j * 3^(t - 1 - j) * 2^j`. -/
def C_val (t : ℕ) (ω : Fin t → ℕ) : ℕ :=
  ∑ j : Fin t, ω j * 3 ^ (t - 1 - j.1) * 2 ^ j.1

private lemma C_val_pos {t : ℕ} {ω : Fin t → ℕ} (hnz : ∃ j : Fin t, ω j = 1) :
    1 ≤ C_val t ω := by
  rcases hnz with ⟨j₀, hj₀⟩
  have hle : ω j₀ * 3 ^ (t - 1 - j₀.1) * 2 ^ j₀.1 ≤ C_val t ω :=
    Finset.single_le_sum (f := fun j : Fin t => ω j * 3 ^ (t - 1 - j.1) * 2 ^ j.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
  rw [hj₀, one_mul] at hle
  have h1 : 1 ≤ 3 ^ (t - 1 - j₀.1) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ 2 ^ j₀.1 := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 1 ≤ 3 ^ (t - 1 - j₀.1) * 2 ^ j₀.1 := Nat.mul_pos h1 h2
  omega

private lemma sum_three_two_geom (t : ℕ) :
    (∑ j : Fin t, 3 ^ (t - 1 - j.1) * 2 ^ j.1) + 2 ^ t = 3 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsplit : ∑ j : Fin t, 3 ^ (t - j.1) * 2 ^ j.1 =
        3 * ∑ j : Fin t, 3 ^ (t - 1 - j.1) * 2 ^ j.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hexp : t - j.1 = (t - 1 - j.1) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hsplit]
    have h3 : 3 ^ (t + 1) = 3 * 3 ^ t := by ring
    have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    omega

private lemma C_val_add_two_pow_le {t : ℕ} {ω : Fin t → ℕ} (hbin : ∀ j, ω j ≤ 1) :
    C_val t ω + 2 ^ t ≤ 3 ^ t := by
  have hle : C_val t ω ≤ ∑ j : Fin t, 3 ^ (t - 1 - j.1) * 2 ^ j.1 := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := hbin j
    calc ω j * 3 ^ (t - 1 - j.1) * 2 ^ j.1
        ≤ 1 * 3 ^ (t - 1 - j.1) * 2 ^ j.1 := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ = 3 ^ (t - 1 - j.1) * 2 ^ j.1 := by ring
  have hgeom := sum_three_two_geom t
  omega

/-- **Theorem 5A — Exact 2-Adic / 3-Adic Reciprocity Law:**
For any non-zero binary word `ω : Fin t → ℕ`, if `A < 3^t` satisfies `2^t * A ≡ C_val t ω [MOD 3^t]`
and `B < 2^t` satisfies `3^t * B + C_val t ω ≡ 0 [MOD 2^t]`, then
`(2^t * A : ℤ) - 3^t * B = C_val t ω`. -/
theorem exact_two_three_reciprocity {t : ℕ} {ω : Fin t → ℕ}
    (hbin : ∀ j, ω j ≤ 1) (hnz : ∃ j, ω j = 1)
    {A B : ℕ} (hA_lt : A < 3 ^ t) (hA_mod : 2 ^ t * A ≡ C_val t ω [MOD 3 ^ t])
    (hB_lt : B < 2 ^ t) (hB_mod : 3 ^ t * B + C_val t ω ≡ 0 [MOD 2 ^ t]) :
    (2 ^ t * A : ℤ) - (3 ^ t * B : ℤ) = (C_val t ω : ℤ) := by
  set D : ℤ := (2 ^ t * A : ℤ) - (3 ^ t * B : ℤ) - (C_val t ω : ℤ)
  have hdvd3 : ((3 ^ t : ℕ) : ℤ) ∣ D := by
    have h1 : ((3 ^ t : ℕ) : ℤ) ∣ ((2 ^ t * A : ℕ) : ℤ) - ((C_val t ω : ℕ) : ℤ) :=
      dvd_sub_comm.mp (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hA_mod))
    have h2 : ((3 ^ t : ℕ) : ℤ) ∣ ((3 ^ t : ℕ) : ℤ) * (B : ℤ) := dvd_mul_right _ _
    have hD : D = (((2 ^ t * A : ℕ) : ℤ) - ((C_val t ω : ℕ) : ℤ)) - ((3 ^ t : ℕ) : ℤ) * (B : ℤ) := by
      dsimp [D]; ring
    rw [hD]
    exact dvd_sub h1 h2
  have hdvd2 : ((2 ^ t : ℕ) : ℤ) ∣ D := by
    have h1 : ((2 ^ t : ℕ) : ℤ) ∣ ((3 ^ t * B + C_val t ω : ℕ) : ℤ) := by
      have hnat : 2 ^ t ∣ 3 ^ t * B + C_val t ω := Nat.dvd_of_mod_eq_zero hB_mod
      exact_mod_cast hnat
    have h2 : ((2 ^ t : ℕ) : ℤ) ∣ ((2 ^ t : ℕ) : ℤ) * (A : ℤ) := dvd_mul_right _ _
    have hD : D = ((2 ^ t : ℕ) : ℤ) * (A : ℤ) - ((3 ^ t * B + C_val t ω : ℕ) : ℤ) := by
      dsimp [D]; ring
    rw [hD]
    exact dvd_sub h2 h1
  have hcop : IsCoprime ((2 ^ t : ℕ) : ℤ) ((3 ^ t : ℕ) : ℤ) := by
    exact_mod_cast ((by decide : Nat.Coprime 2 3).pow t t).isCoprime
  have hdvd6 : ((2 ^ t : ℕ) : ℤ) * ((3 ^ t : ℕ) : ℤ) ∣ D := hcop.mul_dvd hdvd2 hdvd3
  have hCpos : 1 ≤ C_val t ω := C_val_pos hnz
  have hCup : C_val t ω + 2 ^ t ≤ 3 ^ t := C_val_add_two_pow_le hbin
  have h2pos : (1 : ℤ) ≤ (2 ^ t : ℤ) := by exact_mod_cast Nat.one_le_pow t 2 (by norm_num)
  have hD_lt : D < (2 ^ t : ℤ) * (3 ^ t : ℤ) := by
    have hA_Z : (A : ℤ) < (3 ^ t : ℤ) := by exact_mod_cast hA_lt
    have hA' : (A : ℤ) ≤ (3 ^ t : ℤ) - 1 := by omega
    have hC' : (1 : ℤ) ≤ (C_val t ω : ℤ) := by exact_mod_cast hCpos
    have hB' : (0 : ℤ) ≤ (3 ^ t : ℤ) * (B : ℤ) := by positivity
    dsimp [D]
    nlinarith
  have hD_gt : -((2 ^ t : ℤ) * (3 ^ t : ℤ)) < D := by
    have hB_Z : (B : ℤ) < (2 ^ t : ℤ) := by exact_mod_cast hB_lt
    have hB' : (B : ℤ) ≤ (2 ^ t : ℤ) - 1 := by omega
    have hC' : (C_val t ω : ℤ) + (2 ^ t : ℤ) ≤ (3 ^ t : ℤ) := by exact_mod_cast hCup
    have hA' : (0 : ℤ) ≤ (2 ^ t : ℤ) * (A : ℤ) := by positivity
    dsimp [D]
    nlinarith
  have hD0 : D = 0 := by
    rcases hdvd6 with ⟨q, hq⟩
    push_cast at hq
    have h6pos : (0 : ℤ) < (2 ^ t : ℤ) * (3 ^ t : ℤ) := by positivity
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : q ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ q := by omega
        nlinarith
    rw [hq, hq0, mul_zero]
  dsimp [D] at hD0
  omega

private lemma not_two_pow_dvd_C_val {t : ℕ} {ω : Fin t → ℕ}
    (hbin : ∀ j, ω j ≤ 1) (hnz : ∃ j, ω j = 1) :
    ¬ (2 ^ t ∣ C_val t ω) := by
  intro hdvd
  let S : Finset (Fin t) := Finset.univ.filter (fun j => ω j = 1)
  have hSne : S.Nonempty := by
    rcases hnz with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ : Fin t := S.min' hSne
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hSne
  have hj₀_one : ω j₀ = 1 := (Finset.mem_filter.mp hj₀_mem).2
  have hdvd_succ : 2 ^ (j₀.1 + 1) ∣ C_val t ω :=
    dvd_trans (Nat.pow_dvd_pow 2 j₀.2) hdvd
  have hsplit : C_val t ω =
      3 ^ (t - 1 - j₀.1) * 2 ^ j₀.1 +
        ∑ j ∈ Finset.univ.erase j₀, ω j * 3 ^ (t - 1 - j.1) * 2 ^ j.1 := by
    unfold C_val
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀_one, one_mul]
  have hdvd_rest : 2 ^ (j₀.1 + 1) ∣
      ∑ j ∈ Finset.univ.erase j₀, ω j * 3 ^ (t - 1 - j.1) * 2 ^ j.1 := by
    refine Finset.dvd_sum (fun j hj => ?_)
    have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    by_cases hw : ω j = 0
    · simp [hw]
    · have hw1 : ω j = 1 := by have := hbin j; omega
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hw1⟩
      have hj_ge : j₀ ≤ j := Finset.min'_le S j hj_mem
      have hj_gt : j₀.1 < j.1 := lt_of_le_of_ne hj_ge (fun h => hj_ne (Fin.ext h.symm))
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hj_gt) _
  rw [hsplit] at hdvd_succ
  have hdvd_lead : 2 ^ (j₀.1 + 1) ∣ 3 ^ (t - 1 - j₀.1) * 2 ^ j₀.1 :=
    (Nat.dvd_add_left hdvd_rest).mp hdvd_succ
  have h2dvd3 : 2 ∣ 3 ^ (t - 1 - j₀.1) := by
    rw [pow_succ, mul_comm (3 ^ (t - 1 - j₀.1))] at hdvd_lead
    exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by norm_num : 0 < 2))).mp hdvd_lead
  have hcop : Nat.Coprime 2 (3 ^ (t - 1 - j₀.1)) :=
    (by decide : Nat.Coprime 2 3).pow_right _
  have hdvd_gcd : 2 ∣ Nat.gcd 2 (3 ^ (t - 1 - j₀.1)) := Nat.dvd_gcd dvd_rfl h2dvd3
  rw [hcop.gcd_eq_one] at hdvd_gcd
  omega

/-- **Theorem 5B — Unconditional 3-Adic Positive Floor (`B ≥ 1` and `A > (3/2)^t`):** -/
theorem unconditional_3adic_positive_floor {t : ℕ} {ω : Fin t → ℕ}
    (hbin : ∀ j, ω j ≤ 1) (hnz : ∃ j, ω j = 1)
    {A B : ℕ} (hA_lt : A < 3 ^ t) (hA_mod : 2 ^ t * A ≡ C_val t ω [MOD 3 ^ t])
    (hB_lt : B < 2 ^ t) (hB_mod : 3 ^ t * B + C_val t ω ≡ 0 [MOD 2 ^ t]) :
    1 ≤ B ∧ 3 ^ t < 2 ^ t * A := by
  have hrec := exact_two_three_reciprocity hbin hnz hA_lt hA_mod hB_lt hB_mod
  have hB_pos : 1 ≤ B := by
    by_contra hB0
    have hBeq : B = 0 := by omega
    rw [hBeq, mul_zero, zero_add] at hB_mod
    exact not_two_pow_dvd_C_val hbin hnz (Nat.dvd_of_mod_eq_zero hB_mod)
  have hCpos : 1 ≤ C_val t ω := C_val_pos hnz
  refine ⟨hB_pos, ?_⟩
  have hnat : 2 ^ t * A = 3 ^ t * B + C_val t ω := by
    have hZ : ((2 ^ t * A : ℕ) : ℤ) = ((3 ^ t * B + C_val t ω : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hZ
  have h3B : 3 ^ t ≤ 3 ^ t * B := Nat.le_mul_of_pos_right _ hB_pos
  omega

private lemma C_val_add_two (n : ℕ) (ω : Fin (n + 2) → ℕ) :
    C_val (n + 2) ω =
      ω ⟨0, by omega⟩ * 3 ^ (n + 1) + ω ⟨1, by omega⟩ * 3 ^ n * 2 +
        4 * C_val n (fun j => ω ⟨j.1 + 2, by omega⟩) := by
  unfold C_val
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, pow_zero, mul_one]
  have h0eq : (0 : Fin (n + 2)) = ⟨0, by omega⟩ := rfl
  have h1eq : (Fin.succ (0 : Fin (n + 1))) = ⟨1, by omega⟩ := rfl
  rw [h0eq, h1eq]
  have he0 : n + 2 - 1 = n + 1 := by omega
  have he1 : n + 1 - (0 + 1) = n := by omega
  have htail :
      ∑ x : Fin n, ω x.succ.succ * 3 ^ (n + 1 - (x.1 + 1 + 1)) * 2 ^ (x.1 + 1 + 1) =
        4 * ∑ j : Fin n, ω ⟨j.1 + 2, by omega⟩ * 3 ^ (n - 1 - j.1) * 2 ^ j.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hexp1 : n + 1 - (j.1 + 1 + 1) = n - 1 - j.1 := by omega
    have hexp2 : 2 ^ (j.1 + 1 + 1) = 4 * 2 ^ j.1 := by ring
    have hidx : j.succ.succ = ⟨j.1 + 2, by omega⟩ := rfl
    rw [hexp1, hexp2, hidx]
    ring
  rw [he0, he1, htail]
  ring

private lemma C_val_no_adj_bound :
    ∀ t : ℕ, ∀ ω : Fin t → ℕ,
      (∀ j, ω j ≤ 1) →
      (∀ i : Fin t, ∀ h : i.1 + 1 < t, ω i = 1 → ω ⟨i.1 + 1, h⟩ = 0) →
      5 * C_val t ω ≤ 3 * 3 ^ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 =>
      intro ω _ _
      simp [C_val]
    | 1 =>
      intro ω hbin _
      have h0 := hbin 0
      simp [C_val]
      omega
    | n + 2 =>
      intro ω hbin hnadj
      let ω' : Fin n → ℕ := fun j => ω ⟨j.1 + 2, by omega⟩
      have hbin' : ∀ j, ω' j ≤ 1 := fun j => hbin ⟨j.1 + 2, by omega⟩
      have hnadj' : ∀ i : Fin n, ∀ h : i.1 + 1 < n, ω' i = 1 → ω' ⟨i.1 + 1, h⟩ = 0 := by
        intro i hi h1
        exact hnadj ⟨i.1 + 2, by omega⟩ (show (i.1 + 2) + 1 < n + 2 by omega) h1
      have ihn := ih n (by omega) ω' hbin' hnadj'
      dsimp only [ω'] at ihn
      have hsplit := C_val_add_two n ω
      have hhead : ω ⟨0, by omega⟩ * 3 ^ (n + 1) + ω ⟨1, by omega⟩ * 3 ^ n * 2 ≤ 3 ^ (n + 1) := by
        have h0 := hbin ⟨0, by omega⟩
        have h1 := hbin ⟨1, by omega⟩
        by_cases hw0 : ω ⟨0, by omega⟩ = 1
        · have hw1 : ω ⟨1, by omega⟩ = 0 :=
            hnadj ⟨0, by omega⟩ (show 0 + 1 < n + 2 by omega) hw0
          rw [hw0, hw1]; simp
        · have hw0' : ω ⟨0, by omega⟩ = 0 := by omega
          rw [hw0']
          have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1' | h1' <;> rw [h1'] <;> omega
      have h3n2 : 3 ^ (n + 2) = 9 * 3 ^ n := by ring
      have h3n1 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
      rw [hsplit]
      omega

private lemma C_val_mod_four_ne_three_pow {t : ℕ} (ht : 2 ≤ t) {ω : Fin t → ℕ}
    (hbin : ∀ j, ω j ≤ 1)
    (hnadj : ∀ i : Fin t, ∀ h : i.1 + 1 < t, ω i = 1 → ω ⟨i.1 + 1, h⟩ = 0) :
    C_val t ω % 4 ≠ 3 ^ t % 4 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
  rw [C_val_add_two n ω, Nat.add_mul_mod_self_left]
  have h3mod : ∀ m, 3 ^ m % 4 = if m % 2 = 0 then 1 else 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      split_ifs with h1 h2 <;> omega
  have h0 := hbin ⟨0, by omega⟩
  have h1 := hbin ⟨1, by omega⟩
  by_cases hw0 : ω ⟨0, by omega⟩ = 1
  · have hw1 : ω ⟨1, by omega⟩ = 0 :=
      hnadj ⟨0, by omega⟩ (show 0 + 1 < n + 2 by omega) hw0
    rw [hw0, hw1, one_mul, zero_mul, zero_mul, add_zero, h3mod (n + 1), h3mod (n + 2)]
    split_ifs <;> omega
  · have hw0' : ω ⟨0, by omega⟩ = 0 := by omega
    rw [hw0', zero_mul, zero_add]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with hw1 | hw1
    · rw [hw1, zero_mul, zero_mul, h3mod (n + 2)]
      split_ifs <;> omega
    · rw [hw1, one_mul, Nat.mul_mod, h3mod n, h3mod (n + 2)]
      split_ifs <;> omega

/-- **Theorem 5C — Sharpened 3-Adic Negative Floor (`M ≥ (7/5) * (3/2)^t`):**
For `t ≥ 2`, any non-zero binary word `ω : Fin t → ℕ` with no adjacent `1`s, and `M < 3^t`
satisfying `2^t * M + C_val t ω ≡ 0 [MOD 3^t]`, we have `7 * 3^t ≤ 5 * 2^t * M`. -/
theorem sharpened_3adic_negative_floor {t : ℕ} (ht : 2 ≤ t) {ω : Fin t → ℕ}
    (hbin : ∀ j, ω j ≤ 1) (hnz : ∃ j, ω j = 1)
    (hnadj : ∀ i : Fin t, ∀ h : i.1 + 1 < t, ω i = 1 → ω ⟨i.1 + 1, h⟩ = 0)
    {M : ℕ} (hM_lt : M < 3 ^ t) (hM_mod : 2 ^ t * M + C_val t ω ≡ 0 [MOD 3 ^ t]) :
    7 * 3 ^ t ≤ 5 * 2 ^ t * M := by
  have hCpos : 1 ≤ C_val t ω := C_val_pos hnz
  have hCup : C_val t ω + 2 ^ t ≤ 3 ^ t := C_val_add_two_pow_le hbin
  have hM_pos : 1 ≤ M := by
    by_contra hM0
    have hMeq : M = 0 := by omega
    rw [hMeq, mul_zero, zero_add] at hM_mod
    have hdvd : 3 ^ t ∣ C_val t ω := Nat.dvd_of_mod_eq_zero hM_mod
    have hle := Nat.le_of_dvd hCpos hdvd
    have h2pos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    omega
  set A := 3 ^ t - M
  have hA_lt : A < 3 ^ t := by omega
  have hA_mod : 2 ^ t * A ≡ C_val t ω [MOD 3 ^ t] := by
    have hsum : 2 ^ t * A + 2 ^ t * M = 2 ^ t * 3 ^ t := by
      dsimp [A]; rw [← mul_add, Nat.sub_add_cancel (le_of_lt hM_lt)]
    have h0 : 2 ^ t * A + 2 ^ t * M ≡ 0 [MOD 3 ^ t] := by
      rw [hsum, Nat.ModEq, Nat.zero_mod, Nat.mul_mod_left]
    have h1 : 2 ^ t * A + 2 ^ t * M ≡ 2 ^ t * M + C_val t ω [MOD 3 ^ t] :=
      h0.trans hM_mod.symm
    rw [add_comm (2 ^ t * M)] at h1
    exact Nat.ModEq.add_right_cancel' (2 ^ t * M) h1
  -- Construct the unique `B < 2^t` with `3^t * B + C_val t ω ≡ 0 [MOD 2^t]`
  have hcop : Nat.Coprime (3 ^ t) (2 ^ t) := (by decide : Nat.Coprime 3 2).pow t t
  have h2pos : 0 < 2 ^ t := Nat.pow_pos (by norm_num)
  set inv3 := Nat.gcdA (3 ^ t) (2 ^ t)
  set r := (-(inv3 * (C_val t ω : ℤ))) % (2 ^ t : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast ne_of_gt h2pos)
  have hr_lt : r < (2 ^ t : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast h2pos)
  set B := r.toNat
  have hB_cast : (B : ℤ) = r := Int.toNat_of_nonneg hr_nn
  have hB_lt : B < 2 ^ t := by
    have : (B : ℤ) < ((2 ^ t : ℕ) : ℤ) := by
      push_cast; rw [hB_cast]; exact hr_lt
    exact_mod_cast this
  have hB_mod : 3 ^ t * B + C_val t ω ≡ 0 [MOD 2 ^ t] := by
    rw [← Int.natCast_modEq_iff]
    push_cast
    rw [hB_cast]
    have hbez : (3 ^ t : ℤ) * inv3 + (2 ^ t : ℤ) * Nat.gcdB (3 ^ t) (2 ^ t) = 1 := by
      have h := Nat.gcd_eq_gcd_ab (3 ^ t) (2 ^ t)
      rw [hcop.gcd_eq_one] at h
      exact_mod_cast h.symm
    have hmod_r : r ≡ -(inv3 * (C_val t ω : ℤ)) [ZMOD (2 ^ t : ℤ)] := Int.mod_modEq _ _
    have hmul : (3 ^ t : ℤ) * r + (C_val t ω : ℤ) ≡
        (3 ^ t : ℤ) * (-(inv3 * (C_val t ω : ℤ))) + (C_val t ω : ℤ) [ZMOD (2 ^ t : ℤ)] :=
      (hmod_r.mul_left _).add_right _
    have hcalc : (3 ^ t : ℤ) * (-(inv3 * (C_val t ω : ℤ))) + (C_val t ω : ℤ) =
        (2 ^ t : ℤ) * (Nat.gcdB (3 ^ t) (2 ^ t) * (C_val t ω : ℤ)) := by
      linear_combination -(C_val t ω : ℤ) * hbez
    rw [hcalc] at hmul
    exact hmul.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  have hrec := exact_two_three_reciprocity hbin hnz hA_lt hA_mod hB_lt hB_mod
  set B' := 2 ^ t - B
  have hB'_eq : 2 ^ t * M + C_val t ω = 3 ^ t * B' := by
    have hA_cast : (A : ℤ) = (3 ^ t : ℤ) - (M : ℤ) := by
      have : ((A : ℕ) : ℤ) = ((3 ^ t : ℕ) : ℤ) - ((M : ℕ) : ℤ) := by
        dsimp [A]; exact Int.ofNat_sub (le_of_lt hM_lt)
      simpa using this
    have hB'_cast : (B' : ℤ) = (2 ^ t : ℤ) - (B : ℤ) := by
      have : ((B' : ℕ) : ℤ) = ((2 ^ t : ℕ) : ℤ) - ((B : ℕ) : ℤ) := by
        dsimp [B']; exact Int.ofNat_sub (le_of_lt hB_lt)
      simpa using this
    have hZ : (2 ^ t : ℤ) * (M : ℤ) + (C_val t ω : ℤ) = (3 ^ t : ℤ) * (B' : ℤ) := by
      rw [hA_cast] at hrec
      rw [hB'_cast]
      linarith
    exact_mod_cast hZ
  have hB'_ge_two : 2 ≤ B' := by
    have hB'_ne_zero : B' ≠ 0 := by omega
    have hB'_ne_one : B' ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hB'_eq
      have h4dvd : 4 ∣ 2 ^ t := by
        have : (2 : ℕ) ^ 2 ∣ 2 ^ t := Nat.pow_dvd_pow 2 ht
        simpa using this
      have hmod4 : C_val t ω % 4 = 3 ^ t % 4 := by
        rw [← hB'_eq]
        rcases h4dvd with ⟨q, hq⟩
        rw [hq, mul_assoc, Nat.mul_add_mod]
      exact C_val_mod_four_ne_three_pow ht hbin hnadj hmod4
    omega
  have hC5 : 5 * C_val t ω ≤ 3 * 3 ^ t := C_val_no_adj_bound t ω hbin hnadj
  have h3B' : 2 * 3 ^ t ≤ 3 ^ t * B' := by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left (3 ^ t) hB'_ge_two
  have h5eq : 5 * 2 ^ t * M + 5 * C_val t ω = 5 * (3 ^ t * B') := by
    have := congrArg (5 * ·) hB'_eq
    linarith
  omega

end PositiveEntropyDensityZeroAndMahlerBridge
