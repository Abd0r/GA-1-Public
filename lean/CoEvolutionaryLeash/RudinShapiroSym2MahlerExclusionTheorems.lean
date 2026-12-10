import Mathlib

/-!
# GA-1 Rudin–Shapiro `Sym²` Bivariate Mahler Exclusion (Module #62)

100% elementary, zero-`sorry`, zero-`Padic`, zero-logarithm, zero-Adamczewski–Faverjon,
zero-`native_decide` Lean 4 formalization of Round 23's breakthrough proving that the
Rudin–Shapiro `{K, K + 1}` gap word admits **NO positive `3/2`-orbit AND NO
`ℤ_{(2)}`-rational `3/2`-orbit for EVERY `K ≥ 1`**:

1. **Section 1 — Rudin–Shapiro DFAO, `{K, K + 1}` Gap Word & Finite-Sum Bridge (Zero `Padic`):**
   - 4-state MSD-first DFAO `rsDelta`, `rsState`, `rsBit`, cumulative sum `rsS`, gap-word
     positions `rsGapT K m = K * m + rsS m`, and binary indicator `rsGapEps K t`.
   - `rs_orbit_rat_sum_identity`, `rsGapEps_sum_eq`, `rsGap_pair_sum_identity`: exact
     reduction of any `ℤ_{(2)}`-rational orbit to a constant integer linear relation
     `c₀ + c₁ * psi0Partial M x₀ u₀ + c₂ * psi2Partial M x₀ u₀ ≡ 0 (mod 2 ^ (2 * K * M))`
     with `x₀ = 2 / 3`, `u₀ = (2 / 3) ^ (2 * K)`, and `c₂ ≠ 0`.

2. **Section 2 — `K`-Independent `3 × 3` Mahler Inverse `N_mat / Q_poly` & `6 × 6` Symmetric Square:**
   - Exact `K`-independent polynomial matrix `N_mat x u` (`deg_x ≤ 6`, `deg_u ≤ 5`, `‖N_{r,c}‖₁ ≤ 12`)
     and scalar `Q_poly x u` (`‖Q‖₁ = 12`) satisfying `M_num x u * N_mat x u = (u^2 * x * (x^2 - 1) * Q_poly x u) • 1`.
   - Exact finite `4 * M`-to-`M` partial-sum identity `N_mat_mul_psiVec_4M` and its `6 × 6`
     symmetric square `N_sym = sym2Mat (N_mat x u)`, `Q_sym = Q_poly ^ 2`.
   - Exact fraction-free exponent sum identity for `bSeq K j = (2 * K + 1) * 4 ^ j - 2 ^ j`:
     `12 * (∑ j ∈ Finset.range n, bSeq K j) + 8 * 2 ^ n + 8 * K = 4 * bSeq K n + 8`.

3. **Section 3 — `ZMod 7` Cramer-Rule Hermite–Padé Certificate (`d_u = 12`, `B_u = 72`):**
   - `72 × 78` Hermite–Padé matrix `H_mat` over `Polynomial ℤ` split into `72 × 72` `H0_poly`
     and `72 × 6` `H1_poly`, with 6 abstract Cramer nullspace vectors `w_poly j` satisfying
     `H_mat *ᵥ w_poly j = 0` via `Matrix.mul_adjugate`.
   - Pure kernel-`rfl` `ZMod 7` inverse witnesses `H0(2) * H0_inv = I_72` and
     `A_hat(2, 3) * A_hat_inv = I_6`, proving `det A(2, 3) ≠ 0 (mod 7)` and hence
     `det A(x, u) ≠ 0` in `ℤ[x][u]`.

4. **Section 4 — Non-Vanishing `3 × 3` Minor, Pure-`ℤ` Divisibility & Main Exclusion Theorems:**
   - Explicit handling of both `c₂ ≠ 0` (rows `0, 1, 3` of `Π`) and `c₂ = 0 ∧ c₁ ≠ 0`
     (rows `0, 2, 5` of `Π'`).
   - Cramer-rule pure-`ℤ` divisibility `2 ^ (4 * ∑ b_j + 72 * b_n) ∣ det W_n` and cubed
     Archimedean contradiction via `2 ^ 219 > 3 ^ 138` (and `2 ^ 220 > 3 ^ 138`).
   - Public theorems: `rudin_shapiro_phi_linear_independent`, `rudin_shapiro_no_rational_orbit`,
     and `rudin_shapiro_no_positive_orbit`.
-/

namespace RudinShapiroSym2MahlerExclusion

open scoped BigOperators Matrix

/-! ## Section 1: Rudin–Shapiro DFAO, `{K, K + 1}` Gap Word & Finite-Sum Bridge -/

/-- 4-state MSD-first DFAO transition for Rudin–Shapiro:
`0 = (0,0) → 0`, `1 = (0,1) → 0`, `2 = (1,0) → 1`, `3 = (1,1) → 1`. -/
def rsDelta (s : Fin 4) (b : ℕ) : Fin 4 :=
  match s.1, b with
  | 0, 0 => 0
  | 0, _ => 1
  | 1, 0 => 0
  | 1, _ => 3
  | 2, 0 => 2
  | 2, _ => 3
  | _, 0 => 2
  | _, _ => 1

/-- MSD-first DFAO state of `n : ℕ`. -/
def rsState (n : ℕ) : Fin 4 :=
  if h : n = 0 then 0
  else rsDelta (rsState (n / 2)) (n % 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

/-- Rudin–Shapiro bit `rsBit n ∈ {0, 1}` (parity of `11` occurrences in binary expansion). -/
def rsBit (n : ℕ) : ℕ :=
  if (rsState n).1 < 2 then 0 else 1

/-- Cumulative sum of Rudin–Shapiro bits: `rsS m = ∑ j < m, rsBit j`. -/
def rsS (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, rsBit j

/-- `{K, K + 1}` gap-word positions `rsGapT K m = K * m + rsS m`. -/
def rsGapT (K m : ℕ) : ℕ :=
  K * m + rsS m

/-- `{K, K + 1}` gap-word binary indicator `rsGapEps K t ∈ {0, 1}`. -/
def rsGapEps (K t : ℕ) : ℕ :=
  if ∃ m ≤ t, rsGapT K m = t then 1 else 0

private lemma rsState_zero : rsState 0 = 0 := by
  rw [rsState]
  simp

private lemma rsState_two_mul (n : ℕ) : rsState (2 * n) = rsDelta (rsState n) 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [rsState_zero, rsDelta]
  · rw [rsState]
    have hne : 2 * n ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    have hdiv : 2 * n / 2 = n := by omega
    have hmod : 2 * n % 2 = 0 := by omega
    rw [hdiv, hmod]

private lemma rsState_two_mul_add_one (n : ℕ) :
    rsState (2 * n + 1) = rsDelta (rsState n) 1 := by
  rw [rsState]
  have hne : 2 * n + 1 ≠ 0 := by omega
  simp only [hne, ↓reduceDIte]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  rw [hdiv, hmod]

private lemma rsState_even_cases (n : ℕ) : rsState (2 * n) = 0 ∨ rsState (2 * n) = 2 := by
  rw [rsState_two_mul]
  generalize rsState n = s
  fin_cases s <;> simp [rsDelta]

private lemma rsState_odd_cases (n : ℕ) : rsState (2 * n + 1) = 1 ∨ rsState (2 * n + 1) = 3 := by
  rw [rsState_two_mul_add_one]
  generalize rsState n = s
  fin_cases s <;> simp [rsDelta]

private lemma rsBit_even_eq_zero_iff (n : ℕ) : rsBit (2 * n) = 0 ↔ rsState (2 * n) = 0 := by
  unfold rsBit
  rcases rsState_even_cases n with h | h <;> simp [h]

private lemma rsBit_even_eq_one_iff (n : ℕ) : rsBit (2 * n) = 1 ↔ rsState (2 * n) = 2 := by
  unfold rsBit
  rcases rsState_even_cases n with h | h <;> simp [h]

private lemma rsBit_odd_eq_zero_iff (n : ℕ) : rsBit (2 * n + 1) = 0 ↔ rsState (2 * n + 1) = 1 := by
  unfold rsBit
  rcases rsState_odd_cases n with h | h <;> simp [h]

private lemma rsBit_odd_eq_one_iff (n : ℕ) : rsBit (2 * n + 1) = 1 ↔ rsState (2 * n + 1) = 3 := by
  unfold rsBit
  rcases rsState_odd_cases n with h | h <;> simp [h]

private lemma rsS_succ (m : ℕ) : rsS (m + 1) = rsS m + rsBit m := by
  unfold rsS
  rw [Finset.sum_range_succ]

private lemma rsS_four_mul (m : ℕ) : rsS (4 * m) = 2 * rsS m + m := by
  induction m with
  | zero => simp [rsS]
  | succ m ih =>
    have hstep : 4 * (m + 1) = 4 * m + 4 := by omega
    rw [hstep, rsS_succ, rsS_succ, rsS_succ, rsS_succ, ih, rsS_succ]
    have h40 : rsState (4 * m) = rsDelta (rsDelta (rsState m) 0) 0 := by
      have : 4 * m = 2 * (2 * m) := by omega
      rw [this, rsState_two_mul, rsState_two_mul]
    have h41 : rsState (4 * m + 1) = rsDelta (rsDelta (rsState m) 0) 1 := by
      have : 4 * m + 1 = 2 * (2 * m) + 1 := by omega
      rw [this, rsState_two_mul_add_one, rsState_two_mul]
    have h42 : rsState (4 * m + 2) = rsDelta (rsDelta (rsState m) 1) 0 := by
      have : 4 * m + 2 = 2 * (2 * m + 1) := by omega
      rw [this, rsState_two_mul, rsState_two_mul_add_one]
    have h43 : rsState (4 * m + 3) = rsDelta (rsDelta (rsState m) 1) 1 := by
      have : 4 * m + 3 = 2 * (2 * m + 1) + 1 := by omega
      rw [this, rsState_two_mul_add_one, rsState_two_mul_add_one]
    have hsum : rsBit (4 * m) + rsBit (4 * m + 1) + rsBit (4 * m + 2) + rsBit (4 * m + 3) =
        2 * rsBit m + 1 := by
      unfold rsBit
      rw [h40, h41, h42, h43]
      generalize rsState m = s
      fin_cases s <;> decide
    omega

private lemma rsGapT_succ (K m : ℕ) : rsGapT K (m + 1) = rsGapT K m + K + rsBit m := by
  unfold rsGapT
  rw [rsS_succ]
  ring

private lemma rsGapT_strictMono {K : ℕ} (hK : 1 ≤ K) : StrictMono (rsGapT K) := by
  refine strictMono_nat_of_lt_succ ?_
  intro m
  rw [rsGapT_succ]
  omega

private lemma rsGapT_ge_mul (K m : ℕ) : K * m ≤ rsGapT K m := by
  unfold rsGapT
  omega

private lemma rsGapEps_le_one (K t : ℕ) : rsGapEps K t ≤ 1 := by
  unfold rsGapEps
  split_ifs <;> omega

private lemma rsGapEps_eq_one_iff {K : ℕ} (hK : 1 ≤ K) (t : ℕ) :
    rsGapEps K t = 1 ↔ ∃ m, rsGapT K m = t := by
  unfold rsGapEps
  constructor
  · intro h
    split_ifs at h with hex
    obtain ⟨m, _, hm⟩ := hex
    exact ⟨m, hm⟩
  · rintro ⟨m, rfl⟩
    have hmle : m ≤ rsGapT K m := by
      have := rsGapT_ge_mul K m
      have : m ≤ K * m := Nat.le_mul_of_pos_left m hK
      omega
    have hex : ∃ n ≤ rsGapT K m, rsGapT K n = rsGapT K m := ⟨m, hmle, rfl⟩
    simp [hex]

private lemma rsGapEps_sum_eq {K : ℕ} (hK : 1 ≤ K) (M : ℕ) :
    ∑ t ∈ Finset.range (rsGapT K M), (2 / 3 : ℚ) ^ t * (rsGapEps K t : ℚ) =
      ∑ j ∈ Finset.range M, (2 / 3 : ℚ) ^ (rsGapT K j) := by
  induction M with
  | zero => simp [rsGapT, rsS]
  | succ M ih =>
    have hsplit : Finset.range (rsGapT K (M + 1)) =
        Finset.range (rsGapT K M) ∪ Finset.Ico (rsGapT K M) (rsGapT K (M + 1)) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have hlt : rsGapT K M < rsGapT K (M + 1) := rsGapT_strictMono hK (Nat.lt_succ_self M)
      omega
    have hdisj : Disjoint (Finset.range (rsGapT K M)) (Finset.Ico (rsGapT K M) (rsGapT K (M + 1))) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
      omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
    congr 1
    have hmem : rsGapT K M ∈ Finset.Ico (rsGapT K M) (rsGapT K (M + 1)) := by
      rw [Finset.mem_Ico]
      exact ⟨le_rfl, rsGapT_strictMono hK (Nat.lt_succ_self M)⟩
    rw [Finset.sum_eq_single (rsGapT K M)]
    · have h1 : rsGapEps K (rsGapT K M) = 1 := (rsGapEps_eq_one_iff hK _).mpr ⟨M, rfl⟩
      rw [h1]
      simp
    · intro t ht hne
      have ht_ico := Finset.mem_Ico.mp ht
      have hno : ¬ ∃ n, rsGapT K n = t := by
        rintro ⟨n, hn⟩
        have hsm := rsGapT_strictMono hK
        rcases lt_trichotomy n M with hlt | rfl | hgt
        · have := hsm hlt
          omega
        · exact hne hn.symm
        · have hge : M + 1 ≤ n := hgt
          have := hsm.monotone hge
          omega
      have h0 : rsGapEps K t = 0 := by
        have hle1 := rsGapEps_le_one K t
        have hne1 : rsGapEps K t ≠ 1 := fun h => hno ((rsGapEps_eq_one_iff hK t).mp h)
        omega
      rw [h0]
      simp
    · intro habs
      exact absurd hmem habs

private lemma rs_orbit_rat_sum_identity {q : ℕ} {ε : ℕ → ℕ} {a : ℕ → ℤ}
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) (T : ℕ) :
    (2 / 3 : ℚ) ^ T * (a T : ℚ) - (a 0 : ℚ) =
      ((q : ℚ) / 3) * ∑ t ∈ Finset.range T, (2 / 3 : ℚ) ^ t * (ε t : ℚ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have hstep : (2 : ℚ) * (a (T + 1) : ℚ) = 3 * (a T : ℚ) + (q : ℚ) * (ε T : ℚ) := by
      exact_mod_cast horb T
    have h1 : (2 / 3 : ℚ) ^ (T + 1) * (a (T + 1) : ℚ) - (2 / 3 : ℚ) ^ T * (a T : ℚ) =
        ((2 / 3 : ℚ) ^ T / 3) * (2 * (a (T + 1) : ℚ) - 3 * (a T : ℚ)) := by
      rw [pow_succ]
      ring
    linear_combination h1 + ((2 / 3 : ℚ) ^ T / 3) * hstep

/-- Partial sums of the `K`-independent bivariate Rudin–Shapiro series `Ψ₀, Ψ₂, Ψ₁`. -/
def psi0Partial (M : ℕ) (x u : ℚ) : ℚ :=
  ∑ k ∈ Finset.range M, if rsState (2 * k) = 0 then x ^ (rsS (2 * k)) * u ^ k else 0

def psi2Partial (M : ℕ) (x u : ℚ) : ℚ :=
  ∑ k ∈ Finset.range M, if rsState (2 * k) = 2 then x ^ (rsS (2 * k)) * u ^ k else 0

private def psi1Partial (M : ℕ) (x u : ℚ) : ℚ :=
  ∑ k ∈ Finset.range M, if rsState (2 * k + 1) = 1 then x ^ (rsS (2 * k + 1)) * u ^ k else 0

/-- Exact pairing identity:
`∑ j < 2M, (2/3)^(rsGapT K j) = (1 + (2/3)^K) * Ψ₀^{(M)}(2/3, (2/3)^(2K)) + (1 + (2/3)^(K+1)) * Ψ₂^{(M)}(2/3, (2/3)^(2K))`. -/
private lemma rsGap_pair_sum_identity (K M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), (2 / 3 : ℚ) ^ (rsGapT K j) =
      (1 + (2 / 3 : ℚ) ^ K) * psi0Partial M (2 / 3 : ℚ) ((2 / 3 : ℚ) ^ (2 * K)) +
        (1 + (2 / 3 : ℚ) ^ (K + 1)) * psi2Partial M (2 / 3 : ℚ) ((2 / 3 : ℚ) ^ (2 * K)) := by
  unfold psi0Partial psi2Partial
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hpair : ∀ N : ℕ, ∑ j ∈ Finset.range (2 * N), (2 / 3 : ℚ) ^ (rsGapT K j) =
      ∑ k ∈ Finset.range N, ((2 / 3 : ℚ) ^ (rsGapT K (2 * k)) + (2 / 3 : ℚ) ^ (rsGapT K (2 * k + 1))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  rw [hpair M]
  refine Finset.sum_congr rfl ?_
  intro k _
  have heven : (2 / 3 : ℚ) ^ (rsGapT K (2 * k)) =
      (2 / 3 : ℚ) ^ (rsS (2 * k)) * ((2 / 3 : ℚ) ^ (2 * K)) ^ k := by
    unfold rsGapT
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hodd : (2 / 3 : ℚ) ^ (rsGapT K (2 * k + 1)) =
      (2 / 3 : ℚ) ^ (rsGapT K (2 * k)) * (2 / 3 : ℚ) ^ (K + rsBit (2 * k)) := by
    rw [rsGapT_succ, ← pow_add]
    congr 1
    omega
  rcases rsState_even_cases k with h0 | h2
  · have hb0 : rsBit (2 * k) = 0 := (rsBit_even_eq_zero_iff k).mpr h0
    rw [hodd, hb0, heven]
    simp [h0]
    ring
  · have hb1 : rsBit (2 * k) = 1 := (rsBit_even_eq_one_iff k).mpr h2
    rw [hodd, hb1, heven]
    simp [h2]
    ring

/-! ## Section 2: `K`-Independent `3 × 3` Mahler Inverse & `6 × 6` Symmetric Square -/

section MahlerSystem

variable {R : Type*} [CommRing R]

/-- `K`-independent scalar Mahler denominator `Q(x, u)` (`‖Q‖₁ = 12`, `deg_x = 6`, `deg_u = 5`). -/
def Q_poly (x u : R) : R :=
  u ^ 2 * (x - 1) * (x + 1) * (u * x + 1) * (2 * u ^ 2 * x ^ 3 + x ^ 2 + 1)

/-- `K`-independent `3 × 3` Mahler inverse numerator `N(x, u)` (`‖N_{r,c}‖₁ ≤ 12`, `deg_x ≤ 6`, `deg_u ≤ 5`). -/
def N_mat (x u : R) : Matrix (Fin 3) (Fin 3) R :=
  !![Q_poly x u, 0, 0;
     u ^ 4 * x ^ 5 + u ^ 2 * x ^ 4 - u ^ 2 * x ^ 3 - 1,
       u ^ 5 * x ^ 6 - u ^ 4 * x ^ 4 + u ^ 3 * x ^ 5 - u ^ 3 * x ^ 3 + u ^ 2 * x ^ 3 - u ^ 2 * x - u + 1,
       u ^ 5 * x ^ 6 - u ^ 4 * x ^ 6 - u * x ^ 2 + 1;
     -u ^ 4 * x ^ 3 + u ^ 2 * x - u ^ 2 + 1,
       -u ^ 5 * x ^ 4 + u ^ 4 * x ^ 2 + u - 1,
       -u ^ 5 * x ^ 4 + u ^ 4 * x ^ 4 + u ^ 3 * x ^ 3 - u ^ 3 * x + u ^ 2 * x ^ 3 - u ^ 2 * x + u * x ^ 2 - 1]

/-- Polynomial numerator `M_num(x, u) = u^2 * x * (x^2 - 1) • M_tilde(x, u)`. -/
def M_num (x u : R) : Matrix (Fin 3) (Fin 3) R :=
  !![u ^ 2 * x * (x ^ 2 - 1), 0, 0;
     1 - u * x ^ 2,
       -u ^ 5 * x ^ 4 + u ^ 4 * x ^ 4 + u ^ 3 * x ^ 3 - u ^ 3 * x + u ^ 2 * x ^ 3 - u ^ 2 * x + u * x ^ 2 - 1,
       -u ^ 5 * x ^ 6 + u ^ 4 * x ^ 6 + u * x ^ 2 - 1;
     u - 1,
       u ^ 5 * x ^ 4 - u ^ 4 * x ^ 2 - u + 1,
       u ^ 5 * x ^ 6 - u ^ 4 * x ^ 4 + u ^ 3 * x ^ 5 - u ^ 3 * x ^ 3 + u ^ 2 * x ^ 3 - u ^ 2 * x - u + 1]

/-- Exact error polynomial vector `errVec(x, u)` for finite partial sums. -/
private def errVec (x u : R) : Fin 3 → R :=
  ![0,
    u ^ 4 * x ^ 5 + u ^ 2 * x ^ 4 - u ^ 2 * x ^ 3 - 1,
    -u ^ 4 * x ^ 3 + u ^ 2 * x - u ^ 2 + 1]

private lemma M_num_mul_N_mat (x u : R) :
    M_num x u * N_mat x u = (u ^ 2 * x * (x ^ 2 - 1) * Q_poly x u) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M_num, N_mat, Q_poly, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma N_mat_mul_M_num (x u : R) :
    N_mat x u * M_num x u = (u ^ 2 * x * (x ^ 2 - 1) * Q_poly x u) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M_num, N_mat, Q_poly, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma N_mat_mul_err_raw (x u : R) :
    N_mat x u *ᵥ ![0, 1 - u * x ^ 2, u - 1] =
      -(u ^ 2 * x * (x ^ 2 - 1)) • errVec x u := by
  ext i
  fin_cases i <;>
    simp [N_mat, errVec, Q_poly, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- `Sym²` vector map `(y₀, y₁, y₂) ↦ (y₀², y₀ y₁, y₀ y₂, y₁², y₁ y₂, y₂²)`. -/
def sym2Vec (y : Fin 3 → R) : Fin 6 → R :=
  ![y 0 * y 0, y 0 * y 1, y 0 * y 2, y 1 * y 1, y 1 * y 2, y 2 * y 2]

/-- `6 × 6` symmetric square matrix `Sym²(A)` acting on `sym2Vec`. -/
def sym2Mat (A : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 6) (Fin 6) R :=
  !![A 0 0 * A 0 0, A 0 0 * A 0 1 + A 0 1 * A 0 0, A 0 0 * A 0 2 + A 0 2 * A 0 0,
       A 0 1 * A 0 1, A 0 1 * A 0 2 + A 0 2 * A 0 1, A 0 2 * A 0 2;
     A 0 0 * A 1 0, A 0 0 * A 1 1 + A 0 1 * A 1 0, A 0 0 * A 1 2 + A 0 2 * A 1 0,
       A 0 1 * A 1 1, A 0 1 * A 1 2 + A 0 2 * A 1 1, A 0 2 * A 1 2;
     A 0 0 * A 2 0, A 0 0 * A 2 1 + A 0 1 * A 2 0, A 0 0 * A 2 2 + A 0 2 * A 2 0,
       A 0 1 * A 2 1, A 0 1 * A 2 2 + A 0 2 * A 2 1, A 0 2 * A 2 2;
     A 1 0 * A 1 0, A 1 0 * A 1 1 + A 1 1 * A 1 0, A 1 0 * A 1 2 + A 1 2 * A 1 0,
       A 1 1 * A 1 1, A 1 1 * A 1 2 + A 1 2 * A 1 1, A 1 2 * A 1 2;
     A 1 0 * A 2 0, A 1 0 * A 2 1 + A 1 1 * A 2 0, A 1 0 * A 2 2 + A 1 2 * A 2 0,
       A 1 1 * A 2 1, A 1 1 * A 2 2 + A 1 2 * A 2 1, A 1 2 * A 2 2;
     A 2 0 * A 2 0, A 2 0 * A 2 1 + A 2 1 * A 2 0, A 2 0 * A 2 2 + A 2 2 * A 2 0,
       A 2 1 * A 2 1, A 2 1 * A 2 2 + A 2 2 * A 2 1, A 2 2 * A 2 2]

private lemma sym2Mat_mulVec (A : Matrix (Fin 3) (Fin 3) R) (y : Fin 3 → R) :
    sym2Mat A *ᵥ sym2Vec y = sym2Vec (A *ᵥ y) := by
  ext i
  fin_cases i <;>
    simp [sym2Mat, sym2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_six] <;> ring

private lemma sym2Mat_smul_one (c : R) :
    sym2Mat (c • (1 : Matrix (Fin 3) (Fin 3) R)) = (c ^ 2) • (1 : Matrix (Fin 6) (Fin 6) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym2Mat] <;> ring

private lemma sym2Mat_mul (A B : Matrix (Fin 3) (Fin 3) R) :
    sym2Mat (A * B) = sym2Mat A * sym2Mat B := by
  have hvec : ∀ y : Fin 3 → R, sym2Mat (A * B) *ᵥ sym2Vec y = (sym2Mat A * sym2Mat B) *ᵥ sym2Vec y := by
    intro y
    rw [sym2Mat_mulVec, ← Matrix.mulVec_mulVec, ← sym2Mat_mulVec, ← sym2Mat_mulVec,
      Matrix.mulVec_mulVec]
  have hcol0 : ∀ i : Fin 6, sym2Mat (A * B) i 0 = (sym2Mat A * sym2Mat B) i 0 := fun i => by
    have h := congrFun (hvec ![1, 0, 0]) i
    simpa [sym2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using h
  have hcol3 : ∀ i : Fin 6, sym2Mat (A * B) i 3 = (sym2Mat A * sym2Mat B) i 3 := fun i => by
    have h := congrFun (hvec ![0, 1, 0]) i
    simpa [sym2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using h
  have hcol5 : ∀ i : Fin 6, sym2Mat (A * B) i 5 = (sym2Mat A * sym2Mat B) i 5 := fun i => by
    have h := congrFun (hvec ![0, 0, 1]) i
    simpa [sym2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using h
  have hcol1 : ∀ i : Fin 6, sym2Mat (A * B) i 1 = (sym2Mat A * sym2Mat B) i 1 := fun i => by
    have h := congrFun (hvec ![1, 1, 0]) i
    simp [sym2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h
    have c0 := hcol0 i; have c3 := hcol3 i
    linear_combination h - c0 - c3
  have hcol2 : ∀ i : Fin 6, sym2Mat (A * B) i 2 = (sym2Mat A * sym2Mat B) i 2 := fun i => by
    have h := congrFun (hvec ![1, 0, 1]) i
    simp [sym2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h
    have c0 := hcol0 i; have c5 := hcol5 i
    linear_combination h - c0 - c5
  have hcol4 : ∀ i : Fin 6, sym2Mat (A * B) i 4 = (sym2Mat A * sym2Mat B) i 4 := fun i => by
    have h := congrFun (hvec ![0, 1, 1]) i
    simp [sym2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h
    have c3 := hcol3 i; have c5 := hcol5 i
    linear_combination h - c3 - c5
  ext i j
  fin_cases j
  · exact hcol0 i
  · exact hcol1 i
  · exact hcol2 i
  · exact hcol3 i
  · exact hcol4 i
  · exact hcol5 i

/-- `6 × 6` symmetric square of `N_mat`. -/
def N_sym (x u : R) : Matrix (Fin 6) (Fin 6) R :=
  sym2Mat (N_mat x u)

/-- Scalar denominator `Q_sym = Q_poly ^ 2`. -/
def Q_sym (x u : R) : R :=
  Q_poly x u ^ 2

end MahlerSystem

private lemma psi1_finite_rel {M : ℕ} (hM : 1 ≤ M) (x u : ℚ) :
    (1 - x) * u * psi1Partial M x u =
      -1 + (1 - x * u) * psi0Partial M x u + (1 - x ^ 2 * u) * psi2Partial M x u +
        x ^ (rsS (2 * M)) * u ^ M := by
  have hsum_even : psi0Partial M x u + psi2Partial M x u =
      ∑ k ∈ Finset.range M, x ^ (rsS (2 * k)) * u ^ k := by
    unfold psi0Partial psi2Partial
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases rsState_even_cases k with h0 | h2
    · simp [h0]
    · simp [h2]
  have hshift : (∑ k ∈ Finset.range M, x ^ (rsS (2 * k)) * u ^ k) + x ^ (rsS (2 * M)) * u ^ M =
      1 + ∑ k ∈ Finset.range M, x ^ (rsS (2 * (k + 1))) * u ^ (k + 1) := by
    have h1 : ∑ k ∈ Finset.range (M + 1), x ^ (rsS (2 * k)) * u ^ k =
        (∑ k ∈ Finset.range M, x ^ (rsS (2 * k)) * u ^ k) + x ^ (rsS (2 * M)) * u ^ M :=
      Finset.sum_range_succ _ M
    have h2 : ∑ k ∈ Finset.range (M + 1), x ^ (rsS (2 * k)) * u ^ k =
        (∑ k ∈ Finset.range M, x ^ (rsS (2 * (k + 1))) * u ^ (k + 1)) + x ^ (rsS 0) * u ^ 0 :=
      Finset.sum_range_succ' _ M
    have _ := hM
    have hrs0 : rsS 0 = 0 := by simp [rsS]
    rw [hrs0, pow_zero, pow_zero, mul_one] at h2
    linarith
  have hstep : ∑ k ∈ Finset.range M, x ^ (rsS (2 * (k + 1))) * u ^ (k + 1) =
      u * ((1 - x) * psi1Partial M x u + x * psi0Partial M x u + x ^ 2 * psi2Partial M x u) := by
    unfold psi0Partial psi1Partial psi2Partial
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs1 : rsS (2 * k + 1) = rsS (2 * k) + rsBit (2 * k) := rsS_succ (2 * k)
    have hs2 : rsS (2 * (k + 1)) = rsS (2 * k + 1) + rsBit (2 * k + 1) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, rsS_succ]
    rcases rsState_even_cases k with h0 | h2 <;> rcases rsState_odd_cases k with h1 | h3
    · have hb0 : rsBit (2 * k) = 0 := (rsBit_even_eq_zero_iff k).mpr h0
      have hb1 : rsBit (2 * k + 1) = 0 := (rsBit_odd_eq_zero_iff k).mpr h1
      rw [hs2, hs1, hb0, hb1]
      simp [h0, h1, pow_succ]
      ring
    · have hb0 : rsBit (2 * k) = 0 := (rsBit_even_eq_zero_iff k).mpr h0
      have hb1 : rsBit (2 * k + 1) = 1 := (rsBit_odd_eq_one_iff k).mpr h3
      rw [hs2, hs1, hb0, hb1]
      simp [h0, h3, pow_succ]
      ring
    · have hb0 : rsBit (2 * k) = 1 := (rsBit_even_eq_one_iff k).mpr h2
      have hb1 : rsBit (2 * k + 1) = 0 := (rsBit_odd_eq_zero_iff k).mpr h1
      rw [hs2, hs1, hb0, hb1]
      simp [h2, h1, pow_succ]
      ring
    · have hb0 : rsBit (2 * k) = 1 := (rsBit_even_eq_one_iff k).mpr h2
      have hb1 : rsBit (2 * k + 1) = 1 := (rsBit_odd_eq_one_iff k).mpr h3
      rw [hs2, hs1, hb0, hb1]
      simp [h2, h3, pow_succ]
      ring
  linear_combination -hstep - hshift - hsum_even

private lemma sum_range_four_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (M : ℕ) :
    ∑ k ∈ Finset.range (4 * M), f k =
      ∑ j ∈ Finset.range M, (f (4 * j) + f (4 * j + 1) + f (4 * j + 2) + f (4 * j + 3)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h4 : 4 * (M + 1) = (((4 * M + 1) + 1) + 1) + 1 := by omega
    rw [h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [add_assoc]

private lemma psi_4M_eq (M : ℕ) (x u : ℚ) :
    psi0Partial (4 * M) x u =
      (u ^ 3 * x ^ 3 + u + 1) * psi0Partial M (x ^ 2) (x ^ 2 * u ^ 4) +
        u ^ 2 * x * (1 - u * x ^ 2) * psi1Partial M (x ^ 2) (x ^ 2 * u ^ 4) +
        u ^ 3 * x ^ 5 * psi2Partial M (x ^ 2) (x ^ 2 * u ^ 4) ∧
    psi2Partial (4 * M) x u =
      u ^ 2 * x * psi0Partial M (x ^ 2) (x ^ 2 * u ^ 4) +
        u ^ 2 * x * (u - 1) * psi1Partial M (x ^ 2) (x ^ 2 * u ^ 4) +
        (u ^ 2 * x ^ 3 + u * x ^ 2 + 1) * psi2Partial M (x ^ 2) (x ^ 2 * u ^ 4) := by
  -- Helper: compute rsState and rsS at 8*j + 0, 8*j + 2, 8*j + 4, 8*j + 6 from rsState (2*j) and rsState (2*j + 1)
  have hterm : ∀ j : ℕ,
      ((if rsState (2 * (4 * j)) = 0 then x ^ (rsS (2 * (4 * j))) * u ^ (4 * j) else 0) +
       (if rsState (2 * (4 * j + 1)) = 0 then x ^ (rsS (2 * (4 * j + 1))) * u ^ (4 * j + 1) else 0) +
       (if rsState (2 * (4 * j + 2)) = 0 then x ^ (rsS (2 * (4 * j + 2))) * u ^ (4 * j + 2) else 0) +
       (if rsState (2 * (4 * j + 3)) = 0 then x ^ (rsS (2 * (4 * j + 3))) * u ^ (4 * j + 3) else 0) =
       (u ^ 3 * x ^ 3 + u + 1) * (if rsState (2 * j) = 0 then (x ^ 2) ^ (rsS (2 * j)) * (x ^ 2 * u ^ 4) ^ j else 0) +
       u ^ 2 * x * (1 - u * x ^ 2) * (if rsState (2 * j + 1) = 1 then (x ^ 2) ^ (rsS (2 * j + 1)) * (x ^ 2 * u ^ 4) ^ j else 0) +
       u ^ 3 * x ^ 5 * (if rsState (2 * j) = 2 then (x ^ 2) ^ (rsS (2 * j)) * (x ^ 2 * u ^ 4) ^ j else 0)) ∧
      ((if rsState (2 * (4 * j)) = 2 then x ^ (rsS (2 * (4 * j))) * u ^ (4 * j) else 0) +
       (if rsState (2 * (4 * j + 1)) = 2 then x ^ (rsS (2 * (4 * j + 1))) * u ^ (4 * j + 1) else 0) +
       (if rsState (2 * (4 * j + 2)) = 2 then x ^ (rsS (2 * (4 * j + 2))) * u ^ (4 * j + 2) else 0) +
       (if rsState (2 * (4 * j + 3)) = 2 then x ^ (rsS (2 * (4 * j + 3))) * u ^ (4 * j + 3) else 0) =
       u ^ 2 * x * (if rsState (2 * j) = 0 then (x ^ 2) ^ (rsS (2 * j)) * (x ^ 2 * u ^ 4) ^ j else 0) +
       u ^ 2 * x * (u - 1) * (if rsState (2 * j + 1) = 1 then (x ^ 2) ^ (rsS (2 * j + 1)) * (x ^ 2 * u ^ 4) ^ j else 0) +
       (u ^ 2 * x ^ 3 + u * x ^ 2 + 1) * (if rsState (2 * j) = 2 then (x ^ 2) ^ (rsS (2 * j)) * (x ^ 2 * u ^ 4) ^ j else 0)) := by
    intro j
    have h80 : 2 * (4 * j) = 4 * (2 * j) := by omega
    have h82 : 2 * (4 * j + 1) = 4 * (2 * j) + 2 := by omega
    have h84 : 2 * (4 * j + 2) = 4 * (2 * j + 1) := by omega
    have h86 : 2 * (4 * j + 3) = 4 * (2 * j + 1) + 2 := by omega
    have hs80 : rsS (2 * (4 * j)) = 2 * rsS (2 * j) + 2 * j := by rw [h80, rsS_four_mul]
    have hs84 : rsS (2 * (4 * j + 2)) = 2 * rsS (2 * j + 1) + (2 * j + 1) := by rw [h84, rsS_four_mul]
    have hs82 : rsS (2 * (4 * j + 1)) = rsS (2 * (4 * j)) + rsBit (4 * (2 * j)) + rsBit (4 * (2 * j) + 1) := by
      have : 2 * (4 * j + 1) = (4 * (2 * j) + 1) + 1 := by omega
      rw [this, rsS_succ, rsS_succ, ← h80]
    have hs86 : rsS (2 * (4 * j + 3)) = rsS (2 * (4 * j + 2)) + rsBit (4 * (2 * j + 1)) + rsBit (4 * (2 * j + 1) + 1) := by
      have : 2 * (4 * j + 3) = (4 * (2 * j + 1) + 1) + 1 := by omega
      rw [this, rsS_succ, rsS_succ, ← h84]
    have hst : ∀ m : ℕ,
        rsState (4 * m) = rsDelta (rsDelta (rsState m) 0) 0 ∧
        rsState (4 * m + 1) = rsDelta (rsDelta (rsState m) 0) 1 ∧
        rsState (4 * m + 2) = rsDelta (rsDelta (rsState m) 1) 0 := by
      intro m
      refine ⟨?_, ?_, ?_⟩
      · have : 4 * m = 2 * (2 * m) := by omega
        rw [this, rsState_two_mul, rsState_two_mul]
      · have : 4 * m + 1 = 2 * (2 * m) + 1 := by omega
        rw [this, rsState_two_mul_add_one, rsState_two_mul]
      · have : 4 * m + 2 = 2 * (2 * m + 1) := by omega
        rw [this, rsState_two_mul, rsState_two_mul_add_one]
    have hst_e := hst (2 * j)
    have hst_o := hst (2 * j + 1)
    have hs_odd_step : rsS (2 * j + 1) = rsS (2 * j) + rsBit (2 * j) := rsS_succ (2 * j)
    have hpow_base : (x ^ 2) ^ (rsS (2 * j)) * (x ^ 2 * u ^ 4) ^ j =
        x ^ (2 * rsS (2 * j) + 2 * j) * u ^ (4 * j) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      rw [pow_add]
      ring
    rcases rsState_even_cases j with he0 | he2 <;> rcases rsState_odd_cases j with ho1 | ho3
    · -- state(2j) = 0, state(2j+1) = 1
      have hbe : rsBit (2 * j) = 0 := (rsBit_even_eq_zero_iff j).mpr he0
      have hb40 : rsBit (4 * (2 * j)) = 0 := by unfold rsBit; rw [hst_e.1, he0]; decide
      have hb41 : rsBit (4 * (2 * j) + 1) = 0 := by unfold rsBit; rw [hst_e.2.1, he0]; decide
      have hb44 : rsBit (4 * (2 * j + 1)) = 0 := by unfold rsBit; rw [hst_o.1, ho1]; decide
      have hb45 : rsBit (4 * (2 * j + 1) + 1) = 0 := by unfold rsBit; rw [hst_o.2.1, ho1]; decide
      rw [hs82, hs86, hs80, hs84, hs_odd_step, hbe, hb40, hb41, hb44, hb45]
      rw [h80, h82, h84, h86, hst_e.1, hst_e.2.2, hst_o.1, hst_o.2.2, he0, ho1]
      simp only [hpow_base]
      simp [rsDelta]
      constructor <;> (simp only [pow_add, pow_succ, pow_zero]; ring)
    · -- state(2j) = 0, state(2j+1) = 3
      have hbe : rsBit (2 * j) = 0 := (rsBit_even_eq_zero_iff j).mpr he0
      have hb40 : rsBit (4 * (2 * j)) = 0 := by unfold rsBit; rw [hst_e.1, he0]; decide
      have hb41 : rsBit (4 * (2 * j) + 1) = 0 := by unfold rsBit; rw [hst_e.2.1, he0]; decide
      have hb44 : rsBit (4 * (2 * j + 1)) = 1 := by unfold rsBit; rw [hst_o.1, ho3]; decide
      have hb45 : rsBit (4 * (2 * j + 1) + 1) = 1 := by unfold rsBit; rw [hst_o.2.1, ho3]; decide
      rw [hs82, hs86, hs80, hs84, hs_odd_step, hbe, hb40, hb41, hb44, hb45]
      rw [h80, h82, h84, h86, hst_e.1, hst_e.2.2, hst_o.1, hst_o.2.2, he0, ho3]
      simp only [hpow_base]
      simp [rsDelta]
      constructor <;> (simp only [pow_add, pow_succ, pow_zero]; ring)
    · -- state(2j) = 2, state(2j+1) = 1
      have hbe : rsBit (2 * j) = 1 := (rsBit_even_eq_one_iff j).mpr he2
      have hb40 : rsBit (4 * (2 * j)) = 1 := by unfold rsBit; rw [hst_e.1, he2]; decide
      have hb41 : rsBit (4 * (2 * j) + 1) = 1 := by unfold rsBit; rw [hst_e.2.1, he2]; decide
      have hb44 : rsBit (4 * (2 * j + 1)) = 0 := by unfold rsBit; rw [hst_o.1, ho1]; decide
      have hb45 : rsBit (4 * (2 * j + 1) + 1) = 0 := by unfold rsBit; rw [hst_o.2.1, ho1]; decide
      rw [hs82, hs86, hs80, hs84, hs_odd_step, hbe, hb40, hb41, hb44, hb45]
      rw [h80, h82, h84, h86, hst_e.1, hst_e.2.2, hst_o.1, hst_o.2.2, he2, ho1]
      have hpow_o : (x ^ 2) ^ (rsS (2 * j) + 1) * (x ^ 2 * u ^ 4) ^ j =
          x ^ (2 * rsS (2 * j) + 2 * j) * x ^ 2 * u ^ (4 * j) := by
        rw [pow_succ]
        linear_combination x ^ 2 * hpow_base
      simp only [hpow_base, hpow_o]
      simp [rsDelta]
      constructor <;> (simp only [pow_add, pow_succ, pow_zero]; ring)
    · -- state(2j) = 2, state(2j+1) = 3
      have hbe : rsBit (2 * j) = 1 := (rsBit_even_eq_one_iff j).mpr he2
      have hb40 : rsBit (4 * (2 * j)) = 1 := by unfold rsBit; rw [hst_e.1, he2]; decide
      have hb41 : rsBit (4 * (2 * j) + 1) = 1 := by unfold rsBit; rw [hst_e.2.1, he2]; decide
      have hb44 : rsBit (4 * (2 * j + 1)) = 1 := by unfold rsBit; rw [hst_o.1, ho3]; decide
      have hb45 : rsBit (4 * (2 * j + 1) + 1) = 1 := by unfold rsBit; rw [hst_o.2.1, ho3]; decide
      rw [hs82, hs86, hs80, hs84, hs_odd_step, hbe, hb40, hb41, hb44, hb45]
      rw [h80, h82, h84, h86, hst_e.1, hst_e.2.2, hst_o.1, hst_o.2.2, he2, ho3]
      simp only [hpow_base]
      simp [rsDelta]
      constructor <;> (simp only [pow_add, pow_succ, pow_zero]; ring)
  constructor
  · unfold psi0Partial psi1Partial psi2Partial
    rw [sum_range_four_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (hterm j).1
  · unfold psi0Partial psi1Partial psi2Partial
    rw [sum_range_four_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (hterm j).2

/-- 3-vector `![1, Ψ₀^{(M)}(x, u), Ψ₂^{(M)}(x, u)]`. -/
def psiVec (M : ℕ) (x u : ℚ) : Fin 3 → ℚ :=
  ![1, psi0Partial M x u, psi2Partial M x u]

/-- **Exact Finite `4 * M`-to-`M` Mahler Identity:**
For `M ≥ 1`, `x ≠ 0`, `x ^ 2 ≠ 1`, `u ≠ 0`:
`N_mat x u *ᵥ psiVec (4 * M) x u = Q_poly x u • psiVec M (x ^ 2) (x ^ 2 * u ^ 4) + (x ^ (2 * rsS (2 * M) + 2 * M) * u ^ (4 * M)) • errVec x u`. -/
private lemma N_mat_mul_psiVec_4M {M : ℕ} (hM : 1 ≤ M) {x u : ℚ}
    (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (hu : u ≠ 0) :
    N_mat x u *ᵥ psiVec (4 * M) x u =
      Q_poly x u • psiVec M (x ^ 2) (x ^ 2 * u ^ 4) +
        (x ^ (2 * rsS (2 * M) + 2 * M) * u ^ (4 * M)) • errVec x u := by
  have h1 := psi1_finite_rel hM (x ^ 2) (x ^ 2 * u ^ 4)
  have h4 := psi_4M_eq M x u
  let s : ℚ := u ^ 2 * x * (x ^ 2 - 1)
  have hs_ne : s ≠ 0 := by
    dsimp only [s]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) hx) hx1
  -- Show s • psiVec (4 * M) x u = M_num x u *ᵥ psiVec M (x^2) (x^2 u^4) - err_term
  have herr_pow : (x ^ 2) ^ (rsS (2 * M)) * (x ^ 2 * u ^ 4) ^ M =
      x ^ (2 * rsS (2 * M) + 2 * M) * u ^ (4 * M) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add]
    ring
  have hM_eq : s • psiVec (4 * M) x u =
      M_num x u *ᵥ psiVec M (x ^ 2) (x ^ 2 * u ^ 4) -
        (x ^ (2 * rsS (2 * M) + 2 * M) * u ^ (4 * M)) •
          ![0, 1 - u * x ^ 2, u - 1] := by
    ext i
    fin_cases i
    · simp [s, psiVec, M_num]
    · simp [psiVec, M_num]
      rw [h4.1]
      dsimp only [s]
      rw [herr_pow] at h1
      linear_combination -(1 - u * x ^ 2) * h1
    · simp [psiVec, M_num]
      rw [h4.2]
      dsimp only [s]
      rw [herr_pow] at h1
      linear_combination -(u - 1) * h1
  have hmul := congrArg (fun v => N_mat x u *ᵥ v) hM_eq
  rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, N_mat_mul_M_num,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, N_mat_mul_err_raw] at hmul
  -- Cancel s ≠ 0
  ext i
  have hi := congrFun hmul i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply] at hi ⊢
  apply mul_left_cancel₀ hs_ne
  dsimp only [s] at hi ⊢
  linear_combination hi

/-- Exponent sequence `b_j = (2 * K + 1) * 4 ^ j - 2 ^ j` for the Mahler orbit `(x_j, u_j)`. -/
def bSeq (K j : ℕ) : ℕ :=
  (2 * K + 1) * 4 ^ j - 2 ^ j

private lemma bSeq_zero (K : ℕ) : bSeq K 0 = 2 * K := by
  unfold bSeq
  simp

private lemma bSeq_ge_two_mul_four_pow {K : ℕ} (hK : 1 ≤ K) (j : ℕ) :
    2 * 4 ^ j ≤ bSeq K j := by
  unfold bSeq
  have hle : 2 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by omega) j
  have h3 : 3 * 4 ^ j ≤ (2 * K + 1) * 4 ^ j := Nat.mul_le_mul_right _ (by omega)
  omega

private lemma bSeq_succ (K j : ℕ) : bSeq K (j + 1) = 4 * bSeq K j + 2 * 2 ^ j := by
  unfold bSeq
  have hle : 2 ^ j ≤ (2 * K + 1) * 4 ^ j := by
    have h1 : 2 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by omega) j
    have h2 : 1 * 4 ^ j ≤ (2 * K + 1) * 4 ^ j := Nat.mul_le_mul_right _ (by omega)
    omega
  have hle1 : 2 ^ (j + 1) ≤ (2 * K + 1) * 4 ^ (j + 1) := by
    have h1 : 2 ^ (j + 1) ≤ 4 ^ (j + 1) := Nat.pow_le_pow_left (by omega) (j + 1)
    have h2 : 1 * 4 ^ (j + 1) ≤ (2 * K + 1) * 4 ^ (j + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have h4 : (2 * K + 1) * 4 ^ (j + 1) = 4 * ((2 * K + 1) * 4 ^ j) := by rw [pow_succ]; ring
  have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  rw [h4, h2]
  omega

/-- **Exact Fraction-Free Sum Identity for `b_j`:**
`12 * (∑ j < n, b_j) + 8 * 2 ^ n + 8 * K = 4 * b_n + 8`. -/
theorem bSeq_sum_exact (K n : ℕ) :
    12 * (∑ j ∈ Finset.range n, bSeq K j) + 8 * 2 ^ n + 8 * K = 4 * bSeq K n + 8 := by
  induction n with
  | zero =>
    simp [bSeq_zero]
    omega
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, bSeq_succ]
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    omega

private lemma bSeq_three_sum_exact (K n : ℕ) :
    3 * (∑ j ∈ Finset.range n, bSeq K j) + 2 * 2 ^ n + 2 * K = bSeq K n + 2 := by
  have h := bSeq_sum_exact K n
  omega

/-! ## Section 3: `ZMod 7` Cramer-Rule Hermite–Padé Certificate (`d_u = 12`, `B_u = 72`) -/

private noncomputable def vPoly1 (k : ℕ) : Polynomial ℤ :=
  if rsState (2 * k) = 0 then Polynomial.X ^ (rsS (2 * k)) else 0

private noncomputable def vPoly2 (k : ℕ) : Polynomial ℤ :=
  if rsState (2 * k) = 2 then Polynomial.X ^ (rsS (2 * k)) else 0

/-- `u^k` coefficient of the 6 `Sym²` formal series `(1, Ψ₀, Ψ₂, Ψ₀², Ψ₀ Ψ₂, Ψ₂²)` in `ℤ[x]`. -/
private noncomputable def vPoly (i : Fin 6) (k : ℕ) : Polynomial ℤ :=
  match i.1 with
  | 0 => if k = 0 then 1 else 0
  | 1 => vPoly1 k
  | 2 => vPoly2 k
  | 3 => ∑ a ∈ Finset.range (k + 1), vPoly1 a * vPoly1 (k - a)
  | 4 => ∑ a ∈ Finset.range (k + 1), vPoly1 a * vPoly2 (k - a)
  | _ => ∑ a ∈ Finset.range (k + 1), vPoly2 a * vPoly2 (k - a)

/-- `72 × 78` Hermite–Padé matrix `H(x)` over `ℤ[x]` (`d_u = 12`, `B_u = 72`). -/
private noncomputable def H_mat : Matrix (Fin 72) (Fin 78) (Polynomial ℤ) :=
  fun r c =>
    let i : Fin 6 := ⟨c.1 / 13, by omega⟩
    let d : ℕ := c.1 % 13
    if d ≤ r.1 then vPoly i (r.1 - d) else 0

private noncomputable def H0_poly : Matrix (Fin 72) (Fin 72) (Polynomial ℤ) :=
  fun r c => H_mat r ⟨c.1, by omega⟩

private noncomputable def H1_poly : Matrix (Fin 72) (Fin 6) (Polynomial ℤ) :=
  fun r j => H_mat r ⟨72 + j.1, by omega⟩

/-- 6 abstract Cramer-rule nullspace vectors `w_j(x) ∈ ℤ[x]^78`. -/
private noncomputable def w_poly (j : Fin 6) : Fin 78 → Polynomial ℤ :=
  fun c =>
    if hc : c.1 < 72 then
      -(H0_poly.adjugate *ᵥ (fun r => H1_poly r j)) ⟨c.1, hc⟩
    else if c.1 - 72 = j.1 then
      H0_poly.det
    else
      0

private lemma sum_fin78_split {M : Type*} [AddCommMonoid M] (g : Fin 78 → M) :
    ∑ c : Fin 78, g c =
      (∑ c : Fin 72, g ⟨c.1, by omega⟩) + (∑ k : Fin 6, g ⟨72 + k.1, by omega⟩) := by
  let g' : Fin (72 + 6) → M := fun c => g c
  exact Fin.sum_univ_add g'

private lemma H_mat_mulVec_w_poly (j : Fin 6) : H_mat *ᵥ w_poly j = 0 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [sum_fin78_split]
  have h1 : ∑ c : Fin 72, H_mat r ⟨c.1, by omega⟩ * w_poly j ⟨c.1, by omega⟩ =
      -(H0_poly.det * H1_poly r j) := by
    have hcongr : ∑ c : Fin 72, H_mat r ⟨c.1, by omega⟩ * w_poly j ⟨c.1, by omega⟩ =
        ∑ c : Fin 72, H0_poly r c * (-(H0_poly.adjugate *ᵥ (fun r' => H1_poly r' j)) c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [H0_poly, w_poly]
      simp only [c.2, ↓reduceDIte]
    rw [hcongr]
    have hneg : ∑ c : Fin 72, H0_poly r c * (-(H0_poly.adjugate *ᵥ (fun r' => H1_poly r' j)) c) =
        -((H0_poly *ᵥ (H0_poly.adjugate *ᵥ (fun r' => H1_poly r' j))) r) := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    rw [hneg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp
  have h2 : ∑ k : Fin 6, H_mat r ⟨72 + k.1, by omega⟩ * w_poly j ⟨72 + k.1, by omega⟩ =
      H1_poly r j * H0_poly.det := by
    have hcongr : ∑ k : Fin 6, H_mat r ⟨72 + k.1, by omega⟩ * w_poly j ⟨72 + k.1, by omega⟩ =
        ∑ k : Fin 6, H1_poly r k * (if k = j then H0_poly.det else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [H1_poly, w_poly]
      have hnot : ¬ (72 + k.1 < 72) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      have heq_iff : k.1 = j.1 ↔ k = j := Fin.ext_iff.symm
      simp only [heq_iff]
    rw [hcongr]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1, h2, mul_comm (H1_poly r j), neg_add_cancel]

/-- Polynomial coefficients `A_{j, i, d}(x) ∈ ℤ[x]` of the `6 × 6` Hermite–Padé matrix `A(x, u)`. -/
private noncomputable def A_coeff (j i : Fin 6) (d : Fin 13) : Polynomial ℤ :=
  w_poly j ⟨i.1 * 13 + d.1, by omega⟩

/-- Bivariate `6 × 6` Hermite–Padé matrix `A(x, u) ∈ M₆(ℤ[x][u])`. -/
private noncomputable def A_poly2 : Matrix (Fin 6) (Fin 6) (Polynomial (Polynomial ℤ)) :=
  fun j i => ∑ d : Fin 13, Polynomial.C (A_coeff j i d) * Polynomial.X ^ d.1

/-- Evaluation of `A(x, u)` at `(x, u) ∈ ℚ × ℚ`. -/
private noncomputable def A_eval (j i : Fin 6) (x u : ℚ) : ℚ :=
  ∑ d : Fin 13, (Polynomial.eval x (Polynomial.map (Int.castRingHom ℚ) (A_coeff j i d))) * u ^ d.1

/-- Structurally recursive version of `rsState` for fast kernel `rfl` evaluation. -/
private def rsStateAux : ℕ → ℕ → Fin 4
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else rsDelta (rsStateAux fuel (n / 2)) (n % 2)

private lemma rsState_eq_aux : ∀ fuel n : ℕ, n < 2 ^ fuel → rsState n = rsStateAux fuel n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    simp [rsState_zero, rsStateAux]
  | succ fuel ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [rsState_zero, rsStateAux]
    · rw [rsState, rsStateAux]
      simp only [h0, ↓reduceDIte, ↓reduceIte]
      have hdiv : n / 2 < 2 ^ fuel := by
        rw [pow_succ] at hn
        omega
      rw [ih (n / 2) hdiv]

private def rsBitAux (n : ℕ) : ℕ :=
  if (rsStateAux 9 n).1 < 2 then 0 else 1

private lemma rsBit_eq_aux {n : ℕ} (hn : n < 512) : rsBit n = rsBitAux n := by
  unfold rsBit rsBitAux
  rw [rsState_eq_aux 9 n (by omega)]

private def rsSAux : ℕ → ℕ
  | 0 => 0
  | m + 1 => rsSAux m + rsBitAux m

private lemma rsS_eq_aux {m : ℕ} (hm : m ≤ 512) : rsS m = rsSAux m := by
  induction m with
  | zero => simp [rsS, rsSAux]
  | succ m ih =>
    rw [rsS_succ, rsSAux, ih (by omega), rsBit_eq_aux (by omega)]

private def pow2Mod7 (e : ℕ) : ℕ :=
  match e % 3 with
  | 0 => 1
  | 1 => 2
  | _ => 4

private lemma pow2Mod7_spec (e : ℕ) : ((pow2Mod7 e : ℕ) : ZMod 7) = (2 : ZMod 7) ^ e := by
  have h3 : (2 : ZMod 7) ^ 3 = 1 := by decide
  have hdiv : e = 3 * (e / 3) + e % 3 := (Nat.div_add_mod e 3).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, h3, one_pow, one_mul]
  unfold pow2Mod7
  have hlt : e % 3 < 3 := Nat.mod_lt e (by omega)
  interval_cases (e % 3) <;> decide

private def vNat1 (k : ℕ) : ℕ :=
  if rsStateAux 9 (2 * k) = 0 then pow2Mod7 (rsSAux (2 * k)) else 0

private def vNat2 (k : ℕ) : ℕ :=
  if rsStateAux 9 (2 * k) = 2 then pow2Mod7 (rsSAux (2 * k)) else 0

private def convMod7 (f g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, k => (f 0 * g k) % 7
  | a + 1, k => (convMod7 f g a k + f (a + 1) * g (k - (a + 1))) % 7

private lemma convMod7_spec (f g : ℕ → ℕ) (n k : ℕ) :
    ((convMod7 f g n k : ℕ) : ZMod 7) =
      ∑ a ∈ Finset.range (n + 1), ((f a : ℕ) : ZMod 7) * ((g (k - a) : ℕ) : ZMod 7) := by
  induction n with
  | zero =>
    simp [convMod7, ZMod.natCast_mod]
  | succ n ih =>
    rw [convMod7, Finset.sum_range_succ, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ih]

private def vTab0 : List ℕ := [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def vTab1 : List ℕ := [1,1,2,0,4,4,0,4,1,1,2,0,0,0,4,0,1,1,2,0,4,4,0,4,0,0,0,4,1,1,0,1,2,2,4,0,1,1,0,1,2,2,4,0,0,0,1,0,0,0,0,1,0,0,2,0,4,4,1,0,0,0,2,0,4,4,1,0,2,2,0,2]
private def vTab2 : List ℕ := [0,0,0,2,0,0,1,0,0,0,0,2,4,2,0,4,0,0,0,2,0,0,1,0,1,4,1,0,0,0,2,0,0,0,0,4,0,0,2,0,0,0,0,4,1,4,0,1,2,1,2,0,2,1,0,2,0,0,0,1,2,1,0,2,0,0,0,1,0,0,4,0]
private def vTab3 : List ℕ := [1,2,5,4,5,2,3,3,5,3,5,5,6,2,6,4,6,1,5,2,0,1,0,0,3,2,0,3,1,1,0,0,1,4,6,6,2,6,1,0,4,5,2,5,3,1,4,5,6,2,5,3,5,0,2,1,1,1,3,2,4,2,0,6,4,2,1,0,1,1,6,5]
private def vTab4 : List ℕ := [0,0,0,2,2,4,1,2,3,0,5,1,1,4,4,3,2,5,2,3,3,4,0,5,4,0,5,1,0,2,6,1,4,4,6,4,5,1,0,4,3,4,3,4,3,5,1,3,4,3,5,0,0,5,6,6,1,3,6,0,3,6,2,5,2,4,5,0,6,2,4,5]
private def vTab5 : List ℕ := [0,0,0,0,0,0,4,0,0,4,0,0,1,0,1,2,1,4,3,4,0,1,5,2,3,3,6,1,6,4,5,3,3,5,3,1,0,6,2,5,4,1,2,5,0,6,6,2,0,4,2,4,2,5,5,6,3,3,1,6,5,1,3,4,3,2,2,2,6,3,1,1]

private def vTab (i : Fin 6) : List ℕ :=
  match i.1 with
  | 0 => vTab0
  | 1 => vTab1
  | 2 => vTab2
  | 3 => vTab3
  | 4 => vTab4
  | _ => vTab5

private def vTab1_fn (k : ℕ) : ℕ := vTab1.getD k 0
private def vTab2_fn (k : ℕ) : ℕ := vTab2.getD k 0

set_option maxRecDepth 2000 in
private lemma check_vTab0 : (List.range 72).map (fun k => if k = 0 then 1 else 0) = vTab0 := rfl
set_option maxRecDepth 2000 in
private lemma check_vTab1 : (List.range 72).map vNat1 = vTab1 := rfl
set_option maxRecDepth 2000 in
private lemma check_vTab2 : (List.range 72).map vNat2 = vTab2 := rfl
set_option maxRecDepth 2000 in
private lemma check_vTab3 : (List.range 72).map (fun k => convMod7 vTab1_fn vTab1_fn k k) = vTab3 := rfl
set_option maxRecDepth 2000 in
private lemma check_vTab4 : (List.range 72).map (fun k => convMod7 vTab1_fn vTab2_fn k k) = vTab4 := rfl
set_option maxRecDepth 2000 in
private lemma check_vTab5 : (List.range 72).map (fun k => convMod7 vTab2_fn vTab2_fn k k) = vTab5 := rfl

private lemma list_getD_eq_of_map_range {f : ℕ → ℕ} {l : List ℕ} {n : ℕ}
    (h : (List.range n).map f = l) {k : ℕ} (hk : k < n) :
    l.getD k 0 = f k := by
  rw [← h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]

private noncomputable def eval2Mod7 : Polynomial ℤ →+* ZMod 7 :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod 7)) (2 : ZMod 7)

private lemma eval2Mod7_vPoly1 {k : ℕ} (hk : k < 72) :
    eval2Mod7 (vPoly1 k) = ((vTab1.getD k 0 : ℕ) : ZMod 7) := by
  rw [list_getD_eq_of_map_range check_vTab1 hk]
  unfold vPoly1 vNat1
  rw [rsState_eq_aux 9 (2 * k) (by omega), rsS_eq_aux (by omega)]
  split_ifs with h
  · simp [eval2Mod7, pow2Mod7_spec]
  · simp [eval2Mod7]

private lemma eval2Mod7_vPoly2 {k : ℕ} (hk : k < 72) :
    eval2Mod7 (vPoly2 k) = ((vTab2.getD k 0 : ℕ) : ZMod 7) := by
  rw [list_getD_eq_of_map_range check_vTab2 hk]
  unfold vPoly2 vNat2
  rw [rsState_eq_aux 9 (2 * k) (by omega), rsS_eq_aux (by omega)]
  split_ifs with h
  · simp [eval2Mod7, pow2Mod7_spec]
  · simp [eval2Mod7]

private lemma eval2Mod7_vPoly (i : Fin 6) {k : ℕ} (hk : k < 72) :
    eval2Mod7 (vPoly i k) = (((vTab i).getD k 0 : ℕ) : ZMod 7) := by
  fin_cases i
  · change eval2Mod7 (if k = 0 then 1 else 0) = ((vTab0.getD k 0 : ℕ) : ZMod 7)
    rw [list_getD_eq_of_map_range check_vTab0 hk]
    split_ifs <;> simp [eval2Mod7]
  · exact eval2Mod7_vPoly1 hk
  · exact eval2Mod7_vPoly2 hk
  · change eval2Mod7 (∑ a ∈ Finset.range (k + 1), vPoly1 a * vPoly1 (k - a)) = ((vTab3.getD k 0 : ℕ) : ZMod 7)
    rw [list_getD_eq_of_map_range check_vTab3 hk, convMod7_spec, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < 72 := by rw [Finset.mem_range] at ha; omega
    rw [map_mul, eval2Mod7_vPoly1 ha', eval2Mod7_vPoly1 (by omega)]
    rfl
  · change eval2Mod7 (∑ a ∈ Finset.range (k + 1), vPoly1 a * vPoly2 (k - a)) = ((vTab4.getD k 0 : ℕ) : ZMod 7)
    rw [list_getD_eq_of_map_range check_vTab4 hk, convMod7_spec, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < 72 := by rw [Finset.mem_range] at ha; omega
    rw [map_mul, eval2Mod7_vPoly1 ha', eval2Mod7_vPoly2 (by omega)]
    rfl
  · change eval2Mod7 (∑ a ∈ Finset.range (k + 1), vPoly2 a * vPoly2 (k - a)) = ((vTab5.getD k 0 : ℕ) : ZMod 7)
    rw [list_getD_eq_of_map_range check_vTab5 hk, convMod7_spec, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < 72 := by rw [Finset.mem_range] at ha; omega
    rw [map_mul, eval2Mod7_vPoly2 ha', eval2Mod7_vPoly2 (by omega)]
    rfl

private def dotMod7Acc : ℕ → List ℕ → List ℕ → ℕ
  | acc, [], _ => acc % 7
  | acc, _, [] => acc % 7
  | acc, a :: as, b :: bs => dotMod7Acc (acc + a * b) as bs

private lemma dotMod7Acc_add (acc : ℕ) (l1 l2 : List ℕ) :
    ((dotMod7Acc acc l1 l2 : ℕ) : ZMod 7) =
      ((acc : ℕ) : ZMod 7) + ((dotMod7Acc 0 l1 l2 : ℕ) : ZMod 7) := by
  induction l1 generalizing acc l2 with
  | nil => simp [dotMod7Acc, ZMod.natCast_mod]
  | cons a as ih =>
    cases l2 with
    | nil => simp [dotMod7Acc, ZMod.natCast_mod]
    | cons b bs =>
      simp only [dotMod7Acc, zero_add]
      rw [ih (acc + a * b) bs, ih (a * b) bs, Nat.cast_add]
      ring

private lemma dotMod7Acc_eq_sum : ∀ (n : ℕ) (l1 l2 : List ℕ),
    l1.length = n → l2.length = n →
    ((dotMod7Acc 0 l1 l2 : ℕ) : ZMod 7) =
      ∑ k : Fin n, ((l1.getD k.1 0 : ℕ) : ZMod 7) * ((l2.getD k.1 0 : ℕ) : ZMod 7) := by
  intro n
  induction n with
  | zero =>
    intro l1 l2 h1 h2
    cases l1 <;> cases l2 <;> simp_all [dotMod7Acc]
  | succ n ih =>
    intro l1 l2 h1 h2
    cases l1 with
    | nil => simp at h1
    | cons a as =>
      cases l2 with
      | nil => simp at h2
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at h1 h2
        rw [dotMod7Acc, zero_add, dotMod7Acc_add, ih as bs h1 h2, Fin.sum_univ_succ]
        simp [Nat.cast_mul]

private def H_entryNat (r c : ℕ) : ℕ :=
  let i := c / 13
  let d := c % 13
  if d ≤ r then
    match i with
    | 0 => vTab0.getD (r - d) 0
    | 1 => vTab1.getD (r - d) 0
    | 2 => vTab2.getD (r - d) 0
    | 3 => vTab3.getD (r - d) 0
    | 4 => vTab4.getD (r - d) 0
    | _ => vTab5.getD (r - d) 0
  else 0

private def H0_rows : List (List ℕ) :=
  (List.range 72).map (fun r => (List.range 72).map (fun c => H_entryNat r c))

/-- Explicit `ZMod 7` inverse columns of `H0(2)` (72 columns of length 72). -/
private def H0_inv_cols : List (List ℕ) := [
  [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,4,6,5,6,2,6,1,1,2,6,1,4,4,2,6,5,4,2,5,5,4,0,5,4,1,2,4,4,5,6,0,1,6,4,2,5,4,1,3,5,2,2,5,1,6,2,1,4,3,5,5,5,2,3,3,5,4,1,4,3,4,3,1,6,2,4,6,0,6,1,0],
  [4,1,6,3,3,1,4,4,4,1,0,2,2,3,3,4,1,2,2,2,4,0,5,1,3,3,1,0,4,2,2,3,6,6,3,5,2,5,3,0,0,2,0,3,0,3,0,4,1,1,6,3,4,1,3,5,4,3,5,1,1,5,1,5,5,2,2,0,2,1,6,3],
  [6,3,0,3,3,4,2,2,6,0,2,2,2,6,5,2,2,5,6,2,0,6,3,0,0,5,4,6,0,1,0,1,3,2,5,3,3,5,2,2,3,0,3,5,5,3,0,4,1,6,2,5,6,5,4,0,0,4,0,2,6,6,0,0,3,1,5,4,6,2,3,6],
  [1,5,6,2,5,3,0,3,1,4,5,0,4,4,3,3,6,4,0,4,3,0,0,3,0,6,0,1,3,4,4,1,0,4,4,3,5,4,3,2,5,2,2,5,5,6,1,0,5,0,6,2,0,5,4,3,6,3,2,1,2,3,4,2,2,2,0,4,4,3,2,3],
  [0,0,2,4,5,4,4,4,5,3,5,5,5,1,6,6,5,1,4,5,5,4,5,1,6,0,5,2,2,0,2,6,6,2,5,2,1,1,0,6,2,6,1,5,2,6,0,5,3,0,3,5,0,3,3,4,3,3,0,3,0,6,6,1,0,1,2,1,5,1,5,0],
  [3,2,3,2,2,4,6,3,4,4,0,3,6,5,1,5,0,0,2,3,6,1,5,3,2,5,3,4,0,5,4,6,5,2,0,5,5,3,2,6,1,5,2,2,5,3,3,1,6,1,3,2,0,0,6,4,5,0,2,6,5,3,0,5,3,6,6,2,4,4,5,2],
  [5,3,6,1,5,1,2,6,1,1,6,1,1,2,1,2,3,6,2,0,0,2,1,3,3,3,0,1,3,3,5,2,2,3,1,4,5,4,3,0,1,6,5,1,6,4,5,2,5,6,2,2,6,3,4,5,0,2,4,4,5,6,6,6,6,1,3,0,3,1,2,3],
  [5,4,5,3,2,2,3,0,0,1,5,4,4,5,6,3,5,0,5,3,3,3,2,2,2,3,3,4,6,3,4,6,3,0,6,2,1,4,0,4,5,2,0,1,0,6,6,2,2,4,4,1,5,5,4,3,2,2,3,0,3,6,4,3,6,4,2,5,4,6,3,3],
  [3,6,2,2,2,5,6,1,4,6,4,5,4,5,1,5,4,0,0,5,5,0,5,4,6,5,6,6,3,4,6,1,3,3,0,5,5,5,3,6,4,0,5,5,1,4,3,5,3,2,1,3,5,0,1,4,2,4,2,6,2,5,4,2,6,5,2,3,4,0,4,1],
  [2,2,6,0,1,4,6,6,3,0,3,4,4,5,2,0,4,0,3,6,2,6,1,4,6,6,5,5,1,6,5,0,2,5,5,0,0,5,2,0,5,0,2,5,6,0,1,1,4,3,5,5,2,1,3,4,6,2,4,0,2,2,2,2,5,1,3,2,0,6,0,6],
  [5,4,5,4,6,6,1,0,3,0,4,2,5,2,3,4,5,6,0,3,3,6,4,6,3,1,6,6,6,0,1,4,4,5,6,5,6,6,6,0,5,2,3,3,0,4,5,5,6,2,4,0,0,0,2,1,0,2,3,2,3,2,6,0,1,3,5,3,1,1,5,5],
  [1,1,6,5,6,1,4,2,0,5,6,2,3,2,0,5,6,4,0,3,6,1,4,1,3,1,6,6,1,1,0,3,2,2,5,1,0,4,1,4,3,1,3,0,5,0,1,4,3,6,1,2,3,5,1,1,6,0,4,1,4,2,1,2,0,1,5,5,1,6,0,3],
  [2,3,0,2,4,4,3,0,5,4,6,4,6,2,6,3,5,0,4,1,2,1,1,6,3,1,6,2,1,6,1,1,6,6,2,3,3,1,2,3,4,6,3,5,5,3,5,0,0,2,5,5,5,5,3,0,0,6,3,2,3,2,2,4,4,5,6,1,2,0,4,6],
  [1,0,4,1,1,1,5,3,3,5,3,6,0,4,2,4,2,4,2,1,3,5,0,6,1,6,2,6,1,4,3,3,2,2,0,4,2,1,3,2,4,6,4,1,3,6,3,0,3,1,0,2,2,0,4,3,4,2,6,0,5,4,3,1,1,1,2,3,5,6,5,3],
  [6,6,3,3,6,6,6,1,2,3,2,2,3,6,3,2,6,3,5,3,2,6,3,2,4,2,3,6,6,1,5,5,6,4,3,3,2,1,5,2,2,1,2,0,4,1,3,0,2,5,6,3,2,6,0,1,6,6,1,2,1,2,3,1,2,0,0,0,4,6,6,4],
  [2,1,5,3,5,1,4,2,0,4,2,0,5,0,5,6,1,1,4,5,0,2,2,4,3,2,0,5,5,5,2,0,6,5,2,3,4,0,3,5,5,5,2,6,0,2,1,5,4,2,1,5,0,5,4,1,0,5,4,6,2,1,0,0,2,0,0,6,2,5,4,5],
  [0,3,3,2,1,6,0,0,0,1,6,1,0,4,2,1,4,5,6,0,0,3,3,5,4,4,4,1,3,1,4,0,0,6,0,2,6,2,6,3,6,1,4,4,3,2,6,3,4,3,1,1,5,1,3,4,5,0,0,4,3,3,6,4,4,5,2,4,3,4,6,0],
  [0,2,4,3,0,3,1,0,3,2,5,2,0,1,0,0,4,2,5,1,2,3,5,1,0,4,3,2,0,2,6,6,3,1,4,6,2,5,3,6,6,1,3,5,0,2,0,2,0,0,6,5,6,1,0,6,2,3,5,3,1,1,4,3,5,3,2,2,1,2,3,3],
  [5,6,1,2,4,2,2,0,3,6,2,3,6,3,2,3,1,5,2,3,4,3,2,5,3,3,0,4,0,5,6,6,3,3,2,6,1,1,1,6,5,4,5,2,2,5,5,2,1,5,6,5,6,5,6,2,6,2,3,5,5,0,6,4,0,5,5,4,4,5,4,6],
  [1,3,2,0,5,6,6,1,5,2,4,5,0,0,6,2,0,2,5,5,5,1,0,5,2,0,4,1,3,1,2,2,2,1,3,5,2,1,6,6,0,2,2,3,2,0,3,6,1,6,3,1,2,3,5,3,5,0,5,6,1,3,6,3,0,1,5,2,5,4,5,3],
  [5,3,2,5,0,0,2,6,1,0,4,5,6,0,1,2,6,6,6,1,2,3,2,5,1,6,5,1,3,3,4,3,1,6,6,6,2,2,3,2,6,1,0,1,5,5,3,4,6,2,6,3,6,0,1,2,2,2,2,0,4,0,0,2,1,5,0,2,3,6,6,5],
  [3,2,3,0,4,3,3,5,0,6,5,6,5,2,6,3,6,1,5,2,3,5,0,5,4,4,5,2,2,3,5,5,0,2,0,2,1,5,5,2,0,2,0,0,0,1,4,4,2,1,6,1,3,4,1,1,2,0,1,5,3,4,3,6,6,5,0,6,5,4,6,0],
  [2,4,4,5,5,5,4,2,6,3,5,2,6,2,2,3,1,4,1,6,4,2,4,3,0,0,0,6,5,6,4,5,3,2,3,3,4,6,4,3,0,0,5,2,1,0,3,2,1,2,2,5,6,1,6,3,1,0,0,5,2,1,1,0,6,5,0,3,2,4,3,4],
  [6,3,3,0,6,4,5,3,4,4,1,0,1,0,1,4,0,2,3,6,2,0,0,2,2,1,2,2,4,4,0,4,1,6,2,2,1,1,4,1,1,6,2,3,6,5,4,2,5,0,6,3,1,1,2,2,4,3,1,3,4,2,4,5,3,1,3,0,3,3,2,4],
  [1,4,6,5,5,6,5,6,3,6,5,5,5,4,1,4,1,2,0,1,4,5,3,4,1,4,3,0,1,0,1,2,2,1,0,2,5,3,2,2,1,4,6,5,5,6,2,2,2,4,2,5,2,2,6,0,0,4,3,0,6,0,2,2,0,5,1,2,2,5,2,3],
  [0,6,4,6,6,6,4,3,0,0,1,4,3,4,2,3,0,2,2,4,4,1,1,1,6,0,4,0,2,4,0,6,1,3,5,6,6,3,4,3,3,4,2,6,0,4,6,6,1,4,1,3,6,3,3,0,2,0,6,4,2,5,1,2,5,0,5,6,3,6,0,6],
  [3,1,4,4,2,0,6,2,2,6,3,0,2,4,3,0,4,3,1,4,3,2,3,2,0,3,6,2,1,2,3,5,1,6,6,5,6,5,4,0,6,1,3,6,3,6,1,5,1,5,0,4,1,6,2,5,3,3,3,5,4,5,0,0,2,3,3,5,2,5,6,3],
  [5,5,6,5,6,2,4,2,4,1,5,5,5,1,1,3,4,3,6,0,3,3,4,0,3,5,2,4,2,3,4,2,6,4,0,2,1,2,2,1,5,1,2,1,3,4,2,0,1,6,3,3,6,3,6,3,2,3,5,2,0,1,6,5,0,4,5,5,0,2,4,4],
  [6,0,5,3,3,3,5,6,5,3,1,4,2,5,5,4,0,0,2,5,2,4,2,3,6,0,6,5,0,4,1,1,5,5,2,1,3,5,2,3,5,0,5,2,3,0,6,3,3,2,2,3,3,2,1,0,2,2,4,5,3,3,4,0,6,6,0,0,1,4,6,0],
  [5,3,3,4,3,0,0,5,2,1,1,2,2,2,0,3,1,2,0,6,6,5,5,5,1,6,5,1,5,0,0,6,5,5,4,1,2,2,5,0,2,0,0,4,6,1,6,1,3,3,5,4,0,4,1,5,2,4,1,3,1,4,2,3,0,5,4,6,1,4,1,2],
  [1,1,6,5,1,4,0,1,6,4,0,6,1,6,3,2,3,4,6,2,6,4,3,2,6,6,6,2,0,4,1,5,0,3,1,6,4,2,5,0,4,4,4,2,6,5,4,5,0,1,0,5,5,1,5,6,3,2,0,1,3,0,2,0,3,4,0,4,6,3,2,3],
  [0,3,2,6,3,1,0,0,6,3,3,4,1,4,4,2,6,6,4,0,2,3,3,3,3,5,2,3,2,3,5,1,5,1,0,4,3,4,4,3,4,3,4,4,6,3,1,4,0,5,1,5,1,2,4,4,0,3,2,0,2,5,6,4,5,3,1,5,6,4,0,1],
  [5,4,4,5,2,0,1,6,3,3,2,1,0,6,6,5,6,6,6,3,4,0,6,6,0,3,6,2,2,2,5,4,6,0,0,4,2,4,4,3,6,2,3,3,4,3,2,6,1,0,6,1,1,0,6,5,1,3,3,3,1,4,4,0,0,0,4,5,0,2,5,3],
  [4,2,6,3,6,6,6,6,4,4,5,1,3,2,1,0,3,0,6,2,3,3,0,5,3,4,3,4,5,0,0,3,5,1,6,3,4,1,3,1,0,5,2,2,0,2,1,1,6,2,6,1,6,2,4,5,2,4,6,2,4,0,1,1,0,1,5,5,1,1,5,4],
  [0,2,3,5,3,5,4,3,2,6,4,2,2,4,2,0,6,4,1,2,6,5,2,1,4,1,3,3,0,2,4,5,4,6,1,5,5,0,2,3,0,0,4,0,6,0,2,2,4,3,5,3,6,0,5,0,5,6,3,5,2,6,5,6,5,2,2,3,6,0,2,2],
  [1,3,6,4,3,6,2,2,2,2,3,3,2,2,1,2,1,6,3,4,1,2,6,3,1,6,1,3,3,6,4,1,3,5,2,6,2,1,0,4,0,2,3,0,4,3,1,0,2,3,0,6,4,6,0,0,6,5,1,0,0,6,1,5,4,0,3,3,3,2,4,3],
  [3,4,5,3,3,1,0,3,2,5,4,1,6,1,1,3,4,3,5,1,6,0,3,5,6,4,0,2,3,3,1,6,1,0,6,1,0,4,2,3,2,5,4,3,3,6,3,4,5,5,5,5,4,0,0,3,5,2,6,2,2,6,6,6,6,2,2,6,2,2,4,1],
  [4,5,5,1,3,1,1,4,2,2,4,3,3,5,2,6,1,0,1,1,0,5,0,3,2,4,1,1,1,5,0,5,2,2,3,2,4,1,6,5,6,3,5,4,4,1,4,2,0,3,1,2,1,4,6,0,1,3,6,4,5,5,4,6,5,4,4,0,0,4,3,5],
  [1,4,4,6,2,1,3,6,4,1,2,3,4,0,3,6,0,2,6,0,2,3,0,6,6,3,6,3,0,2,6,6,6,5,0,3,3,6,4,6,2,2,1,2,1,4,3,5,1,0,3,4,4,1,6,3,5,6,3,6,4,2,0,3,3,6,6,3,6,0,4,0],
  [3,5,5,5,4,2,4,1,3,4,1,4,3,1,4,0,4,5,5,1,5,4,4,6,2,1,1,2,5,5,5,0,5,1,5,2,6,0,3,3,5,6,5,4,1,0,2,6,3,3,0,2,2,4,3,2,2,4,0,0,4,4,1,0,6,4,0,4,5,6,0,2],
  [0,5,0,4,1,4,1,4,6,1,4,3,4,0,0,1,6,2,2,6,0,5,5,6,5,3,5,3,1,5,2,6,0,1,1,2,5,3,5,0,2,2,5,0,1,1,1,4,0,3,4,0,1,1,6,4,4,4,3,1,3,0,4,3,3,1,3,5,3,4,6,6],
  [1,4,5,1,1,5,1,2,1,3,3,2,6,6,6,3,3,2,4,5,0,2,6,0,1,1,0,1,6,2,2,2,3,5,5,3,1,2,4,0,5,6,5,5,5,6,2,0,6,5,5,4,1,0,6,4,0,2,6,2,1,5,2,5,3,5,1,0,0,2,1,0],
  [6,5,5,2,0,3,0,0,5,5,3,4,3,1,0,3,5,0,6,3,3,2,2,4,6,4,5,3,1,1,5,0,3,4,2,5,4,6,0,0,1,2,6,2,1,4,0,1,3,1,1,4,0,0,2,0,3,2,0,3,5,4,6,3,5,0,2,5,4,0,2,6],
  [6,5,0,6,5,5,3,3,5,4,2,2,3,4,0,1,5,5,3,1,3,0,4,4,6,5,2,4,0,2,5,6,2,1,2,1,3,3,2,4,4,5,5,6,4,3,0,5,6,6,6,4,5,6,4,0,1,5,5,6,4,1,2,2,6,3,0,5,2,6,4,1],
  [4,5,5,0,2,3,4,5,5,4,6,3,0,0,1,2,3,2,1,2,6,3,1,2,3,2,2,2,6,0,2,2,3,6,4,4,5,4,4,3,2,1,6,0,4,0,3,4,2,0,4,1,4,0,0,6,4,6,2,2,1,3,6,0,1,0,2,3,3,1,1,0],
  [0,5,6,1,4,1,0,5,5,3,3,5,6,4,5,2,2,1,0,1,0,2,5,4,1,5,5,0,1,1,2,4,6,3,1,6,2,4,4,3,1,4,6,6,5,3,6,1,0,5,5,1,0,0,4,5,4,6,0,1,3,3,4,6,1,0,4,5,0,0,2,0],
  [6,2,4,4,5,4,1,5,5,1,0,2,4,5,0,4,6,6,5,4,2,4,2,2,3,0,3,4,3,0,1,5,0,2,0,3,3,4,1,3,1,0,0,4,0,2,5,5,1,2,5,5,6,5,3,4,6,6,3,0,4,5,0,1,6,3,4,3,6,2,3,1],
  [3,0,5,2,6,5,5,1,5,4,4,0,0,4,6,1,4,0,2,6,2,3,6,6,4,5,3,6,3,2,2,4,0,3,4,0,3,6,5,0,4,0,4,2,6,3,3,2,4,1,5,4,0,2,2,4,2,1,0,1,1,1,0,1,2,4,2,0,0,5,3,0],
  [6,5,2,2,5,4,0,3,3,0,0,6,2,5,1,1,2,0,6,0,6,2,1,2,0,0,0,4,3,5,0,1,0,3,6,4,5,0,2,3,4,5,6,0,6,1,3,0,6,6,0,0,4,3,3,1,0,3,0,4,3,1,3,4,6,5,1,2,1,4,6,6],
  [5,0,6,1,4,4,6,6,0,1,4,6,3,6,4,0,3,0,1,2,3,5,3,4,0,5,3,0,2,1,0,0,0,4,4,2,1,2,2,3,5,2,6,2,1,6,1,1,6,6,4,6,6,5,6,4,0,3,1,4,4,2,0,4,3,0,0,1,4,6,1,6],
  [3,3,5,1,4,1,6,4,5,2,4,3,4,5,3,6,0,4,5,3,6,5,2,4,0,3,2,4,5,1,2,6,3,3,0,2,6,1,3,6,5,6,6,4,2,5,2,4,5,6,1,1,0,5,6,1,6,1,5,6,3,3,3,6,5,6,0,6,3,5,4,6],
  [5,4,1,4,6,2,6,4,2,5,1,0,4,0,0,5,0,2,5,1,6,1,3,2,1,5,0,0,2,2,4,3,4,1,2,0,6,1,0,2,6,0,1,3,0,2,5,5,2,3,2,2,4,6,6,4,2,0,5,2,0,2,4,0,5,5,3,0,1,3,0,0],
  [5,5,5,4,3,2,6,0,5,5,6,1,2,2,0,1,6,6,6,0,5,4,6,4,5,6,6,2,2,0,3,4,3,6,4,5,0,1,4,0,0,4,4,6,6,6,2,1,4,0,5,2,0,0,3,0,0,1,3,0,5,4,5,2,0,4,5,2,6,2,3,5],
  [0,4,5,4,2,0,5,5,4,3,2,5,4,1,3,4,4,2,4,0,3,0,1,6,4,5,4,0,5,3,0,1,2,3,2,1,0,1,0,6,1,3,6,4,6,3,3,3,3,2,6,1,5,5,2,5,3,1,4,5,3,2,6,4,0,3,0,6,4,1,4,4],
  [2,5,5,3,1,6,5,0,6,3,2,4,1,4,1,5,6,5,6,5,3,0,1,5,0,3,2,6,5,4,2,4,6,6,5,3,2,2,2,1,2,0,0,2,5,1,1,2,3,3,5,4,4,2,6,4,0,6,6,6,2,2,3,3,3,5,3,3,3,2,1,3],
  [6,3,1,4,3,5,5,4,4,3,0,4,5,1,2,3,4,6,6,3,2,5,3,2,2,1,6,2,1,3,6,4,4,3,3,5,1,2,6,0,1,4,3,5,0,5,2,5,6,5,1,1,3,1,3,6,5,5,5,3,3,3,0,5,2,0,4,1,3,0,3,4],
  [3,6,6,2,4,1,1,0,0,3,5,0,6,1,4,4,3,6,3,2,1,5,1,5,5,5,5,0,3,1,6,2,0,1,5,2,6,0,2,3,4,3,1,4,4,4,4,1,4,0,0,3,2,5,2,4,5,3,5,4,0,4,1,5,5,4,0,2,1,2,6,3],
  [3,0,2,0,3,4,1,4,4,0,3,2,6,4,1,1,3,0,1,0,3,4,6,0,6,6,4,4,5,3,6,6,0,3,0,4,0,0,5,0,2,5,6,2,0,0,5,2,6,5,3,5,1,5,0,0,3,6,4,1,0,3,5,3,2,2,1,5,5,0,2,2],
  [5,1,5,5,6,0,0,3,6,4,3,6,0,5,1,4,0,1,2,4,6,0,5,5,1,1,2,2,0,3,1,2,3,5,1,3,5,1,6,4,6,4,0,0,1,6,6,2,0,4,3,2,4,4,3,6,5,6,4,5,2,2,4,0,1,0,1,5,0,1,2,0]
]

private def checkColIdGo (j : ℕ) (col : List ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, r :: rs => (dotMod7Acc 0 r col == (if i == j then 1 else 0)) && checkColIdGo j col (i + 1) rs

private def checkColId (j : ℕ) (col : List ℕ) : Bool :=
  checkColIdGo j col 0 H0_rows

private def checkColRangeGo (lo hi : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | j, c :: cs => (if lo ≤ j ∧ j < hi then checkColId j c else true) && checkColRangeGo lo hi (j + 1) cs

private def checkColRange (lo hi : ℕ) : Bool :=
  checkColRangeGo lo hi 0 H0_inv_cols

-- Split 72 columns into 9 chunks of 8 columns for fast kernel `rfl` verification (zero `native_decide`!).
set_option maxRecDepth 4000 in
private lemma checkH0_chunk0 : checkColRange 0 8 = true := rfl
set_option maxRecDepth 4000 in
private lemma checkH0_chunk1 : checkColRange 8 16 = true := rfl
set_option maxRecDepth 4000 in
private lemma checkH0_chunk2 : checkColRange 16 24 = true := rfl
set_option maxRecDepth 4000 in
private lemma checkH0_chunk3 : checkColRange 24 32 = true := rfl
set_option maxRecDepth 4000 in
private lemma checkH0_chunk4 : checkColRange 32 40 = true := rfl
set_option maxRecDepth 4000 in
private lemma checkH0_chunk5 : checkColRange 40 48 = true := rfl
set_option maxRecDepth 4000 in
private lemma checkH0_chunk6 : checkColRange 48 56 = true := rfl
set_option maxRecDepth 4000 in
private lemma checkH0_chunk7 : checkColRange 56 64 = true := rfl
set_option maxRecDepth 4000 in
private lemma checkH0_chunk8 : checkColRange 64 72 = true := rfl

private lemma checkH0_inv_len : H0_inv_cols.length = 72 ∧ H0_inv_cols.all (fun c => c.length == 72) = true :=
  ⟨rfl, rfl⟩

private noncomputable def H0_mod7 : Matrix (Fin 72) (Fin 72) (ZMod 7) :=
  H0_poly.map eval2Mod7

private noncomputable def H1_mod7 : Matrix (Fin 72) (Fin 6) (ZMod 7) :=
  H1_poly.map eval2Mod7

private def H0_inv_mod7 : Matrix (Fin 72) (Fin 72) (ZMod 7) :=
  fun k j => (((H0_inv_cols.getD j.1 []).getD k.1 0 : ℕ) : ZMod 7)

private lemma checkColId_spec {j : ℕ} {col : List ℕ} (h : checkColId j col = true)
    (i : Fin 72) :
    dotMod7Acc 0 (H0_rows.getD i.1 []) col = if i.1 = j then 1 else 0 := by
  have hgo : ∀ (start : ℕ) (rows : List (List ℕ)),
      checkColIdGo j col start rows = true →
      ∀ (k : ℕ) (hk : k < rows.length),
        dotMod7Acc 0 (rows.getD k []) col = if start + k = j then 1 else 0 := by
    intro start rows
    induction rows generalizing start with
    | nil => intro _ k hk; simp at hk
    | cons r rs ih =>
      intro hcons k hk
      simp only [checkColIdGo, Bool.and_eq_true, beq_iff_eq] at hcons
      cases k with
      | zero =>
        simpa [List.getD_cons_zero] using hcons.1
      | succ k' =>
        have hk' : k' < rs.length := by simpa using hk
        have := ih (start + 1) hcons.2 k' hk'
        simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using this
  have hlen : H0_rows.length = 72 := by simp [H0_rows]
  simpa using hgo 0 H0_rows h i.1 (by omega)

private lemma checkColRange_spec {lo hi : ℕ} (h : checkColRange lo hi = true)
    (j : Fin 72) (hlo : lo ≤ j.1) (hhi : j.1 < hi) :
    checkColId j.1 (H0_inv_cols.getD j.1 []) = true := by
  have hgo : ∀ (start : ℕ) (cols : List (List ℕ)),
      checkColRangeGo lo hi start cols = true →
      ∀ (k : ℕ) (hk : k < cols.length),
        lo ≤ start + k → start + k < hi →
        checkColId (start + k) (cols.getD k []) = true := by
    intro start cols
    induction cols generalizing start with
    | nil => intro _ k hk; simp at hk
    | cons c cs ih =>
      intro hcons k hk h1 h2
      simp only [checkColRangeGo, Bool.and_eq_true] at hcons
      cases k with
      | zero =>
        simp only [Nat.add_zero] at h1 h2
        simpa [List.getD_cons_zero, h1, h2] using hcons.1
      | succ k' =>
        have hk' : k' < cs.length := by simpa using hk
        have := ih (start + 1) hcons.2 k' hk' (by omega) (by omega)
        simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using this
  have hlen : H0_inv_cols.length = 72 := checkH0_inv_len.1
  simpa using hgo 0 H0_inv_cols h j.1 (by omega) (by omega) (by omega)

private lemma H0_mod7_eq_rows (i k : Fin 72) :
    H0_mod7 i k = (((H0_rows.getD i.1 []).getD k.1 0 : ℕ) : ZMod 7) := by
  have hrow : H0_rows.getD i.1 [] = (List.range 72).map (fun c => H_entryNat i.1 c) := by
    unfold H0_rows
    simp [List.getD_eq_getElem?_getD, i.2]
  rw [hrow]
  have hent : ((List.range 72).map (fun c => H_entryNat i.1 c)).getD k.1 0 = H_entryNat i.1 k.1 := by
    simp [List.getD_eq_getElem?_getD, k.2]
  rw [hent]
  dsimp only [H0_mod7, Matrix.map_apply, H0_poly, H_mat]
  unfold H_entryNat
  by_cases hd : k.1 % 13 ≤ i.1
  · simp only [hd, ↓reduceIte]
    rw [eval2Mod7_vPoly ⟨k.1 / 13, by omega⟩ (by omega)]
    have hq : k.1 / 13 = 0 ∨ k.1 / 13 = 1 ∨ k.1 / 13 = 2 ∨ k.1 / 13 = 3 ∨ k.1 / 13 = 4 ∨ k.1 / 13 = 5 := by
      omega
    rcases hq with h | h | h | h | h | h <;> simp [vTab, h]
  · simp only [hd, ↓reduceIte, map_zero, Nat.cast_zero]

private lemma H0_mod7_mul_inv : H0_mod7 * H0_inv_mod7 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcol_id : checkColId j.1 (H0_inv_cols.getD j.1 []) = true := by
    by_cases h0 : j.1 < 8
    · exact checkColRange_spec checkH0_chunk0 j (by omega) h0
    by_cases h1 : j.1 < 16
    · exact checkColRange_spec checkH0_chunk1 j (by omega) h1
    by_cases h2 : j.1 < 24
    · exact checkColRange_spec checkH0_chunk2 j (by omega) h2
    by_cases h3 : j.1 < 32
    · exact checkColRange_spec checkH0_chunk3 j (by omega) h3
    by_cases h4 : j.1 < 40
    · exact checkColRange_spec checkH0_chunk4 j (by omega) h4
    by_cases h5 : j.1 < 48
    · exact checkColRange_spec checkH0_chunk5 j (by omega) h5
    by_cases h6 : j.1 < 56
    · exact checkColRange_spec checkH0_chunk6 j (by omega) h6
    by_cases h7 : j.1 < 64
    · exact checkColRange_spec checkH0_chunk7 j (by omega) h7
    exact checkColRange_spec checkH0_chunk8 j (by omega) j.2
  have hrow_len : (H0_rows.getD i.1 []).length = 72 := by
    unfold H0_rows
    simp [List.getD_eq_getElem?_getD, i.2]
  have hcol_len : (H0_inv_cols.getD j.1 []).length = 72 := by
    have hall := List.all_eq_true.mp checkH0_inv_len.2
    have hmem : H0_inv_cols.getD j.1 [] ∈ H0_inv_cols := by
      have hj : j.1 < H0_inv_cols.length := by rw [checkH0_inv_len.1]; exact j.2
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    simpa using hall _ hmem
  have hdot := dotMod7Acc_eq_sum 72 (H0_rows.getD i.1 []) (H0_inv_cols.getD j.1 []) hrow_len hcol_len
  have hspec := checkColId_spec hcol_id i
  have hsum_eq : ∑ k : Fin 72, H0_mod7 i k * H0_inv_mod7 k j =
      ((dotMod7Acc 0 (H0_rows.getD i.1 []) (H0_inv_cols.getD j.1 []) : ℕ) : ZMod 7) := by
    rw [hdot]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [H0_mod7_eq_rows i k]
    rfl
  rw [hsum_eq, hspec]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    simp [hij, hne]

private lemma H0_mod7_det_ne_zero : H0_mod7.det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det H0_mod7_mul_inv
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
  exact (by decide : (0 : ZMod 7) ≠ 1) h1

private lemma H0_mod7_adjugate_eq : H0_mod7.adjugate = H0_mod7.det • H0_inv_mod7 := by
  have h1 := Matrix.adjugate_mul H0_mod7
  have h2 := congrArg (fun M => M * H0_inv_mod7) h1
  rw [Matrix.mul_assoc, H0_mod7_mul_inv, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at h2
  exact h2

/-- Explicit `ZMod 7` inverse of `A_hat(2, 3)`. -/
private def A_hat_inv_mod7 : Matrix (Fin 6) (Fin 6) (ZMod 7) :=
  !![4, 5, 1, 3, 5, 3;
     3, 4, 1, 5, 4, 5;
     0, 0, 0, 3, 5, 5;
     4, 0, 2, 1, 6, 3;
     6, 0, 3, 2, 2, 0;
     2, 1, 1, 2, 5, 0]

private def A_hat_nat_mat : Matrix (Fin 6) (Fin 6) (ZMod 7) :=
  !![5, 5, 1, 6, 3, 4;
     1, 5, 4, 5, 5, 4;
     3, 6, 0, 1, 5, 3;
     6, 2, 4, 5, 2, 4;
     6, 2, 0, 0, 3, 4;
     3, 1, 2, 4, 0, 2]

private lemma A_hat_nat_mul_inv : A_hat_nat_mat * A_hat_inv_mod7 = 1 := by
  decide

private def pow3Mod7 (d : ℕ) : ℕ :=
  match d % 6 with
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 => 6
  | 4 => 4
  | _ => 5

private lemma pow3Mod7_spec (d : ℕ) : ((pow3Mod7 d : ℕ) : ZMod 7) = (3 : ZMod 7) ^ d := by
  have h6 : (3 : ZMod 7) ^ 6 = 1 := by decide
  have hdiv : d = 6 * (d / 6) + d % 6 := (Nat.div_add_mod d 6).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, h6, one_pow, one_mul]
  unfold pow3Mod7
  have hlt : d % 6 < 6 := Nat.mod_lt d (by omega)
  interval_cases (d % 6) <;> decide

private def H0_inv_rows : List (List ℕ) :=
  (List.range 72).map (fun r => (List.range 72).map (fun c => (H0_inv_cols.getD c []).getD r 0))

private def H1_cols : List (List ℕ) :=
  (List.range 6).map (fun j => (List.range 72).map (fun r => H_entryNat r (72 + j)))

private def wHatEntryNat (j c : ℕ) : ℕ :=
  if c < 72 then
    (7 - dotMod7Acc 0 (H0_inv_rows.getD c []) (H1_cols.getD j [])) % 7
  else if c - 72 = j then 1 else 0

private def AHatEntryNat (j i : ℕ) : ℕ :=
  ((List.range 13).foldl (fun acc d => acc + wHatEntryNat j (i * 13 + d) * pow3Mod7 d) 0) % 7

set_option maxRecDepth 4000 in
private lemma check_AHat_row0 : (List.range 6).map (AHatEntryNat 0) = [5, 5, 1, 6, 3, 4] := rfl
set_option maxRecDepth 4000 in
private lemma check_AHat_row1 : (List.range 6).map (AHatEntryNat 1) = [1, 5, 4, 5, 5, 4] := rfl
set_option maxRecDepth 4000 in
private lemma check_AHat_row2 : (List.range 6).map (AHatEntryNat 2) = [3, 6, 0, 1, 5, 3] := rfl
set_option maxRecDepth 4000 in
private lemma check_AHat_row3 : (List.range 6).map (AHatEntryNat 3) = [6, 2, 4, 5, 2, 4] := rfl
set_option maxRecDepth 4000 in
private lemma check_AHat_row4 : (List.range 6).map (AHatEntryNat 4) = [6, 2, 0, 0, 3, 4] := rfl
set_option maxRecDepth 4000 in
private lemma check_AHat_row5 : (List.range 6).map (AHatEntryNat 5) = [3, 1, 2, 4, 0, 2] := rfl

private lemma eval2Mod7_w_poly (j : Fin 6) (c : Fin 78) :
    eval2Mod7 (w_poly j c) = H0_mod7.det * ((wHatEntryNat j.1 c.1 : ℕ) : ZMod 7) := by
  unfold w_poly wHatEntryNat
  by_cases hc : c.1 < 72
  · simp only [hc, ↓reduceDIte, ↓reduceIte, map_neg]
    have hmul : eval2Mod7 ((H0_poly.adjugate *ᵥ fun r => H1_poly r j) ⟨c.1, hc⟩) =
        (H0_mod7.adjugate *ᵥ fun r => H1_mod7 r j) ⟨c.1, hc⟩ := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hadj : eval2Mod7 (H0_poly.adjugate ⟨c.1, hc⟩ r) = H0_mod7.adjugate ⟨c.1, hc⟩ r := by
        have := RingHom.map_adjugate eval2Mod7 H0_poly
        exact congrFun (congrFun this ⟨c.1, hc⟩) r
      rw [hadj]
      rfl
    rw [hmul, H0_mod7_adjugate_eq, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_neg]
    have hrow_len : (H0_inv_rows.getD c.1 []).length = 72 := by
      unfold H0_inv_rows
      simp [List.getD_eq_getElem?_getD, hc]
    have hcol_len : (H1_cols.getD j.1 []).length = 72 := by
      unfold H1_cols
      simp [List.getD_eq_getElem?_getD, j.2]
    have hdot := dotMod7Acc_eq_sum 72 (H0_inv_rows.getD c.1 []) (H1_cols.getD j.1 []) hrow_len hcol_len
    have hsum_eq : (H0_inv_mod7 *ᵥ fun r => H1_mod7 r j) ⟨c.1, hc⟩ =
        ((dotMod7Acc 0 (H0_inv_rows.getD c.1 []) (H1_cols.getD j.1 []) : ℕ) : ZMod 7) := by
      rw [hdot]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : (H0_inv_rows.getD c.1 []).getD r.1 0 = (H0_inv_cols.getD r.1 []).getD c.1 0 := by
        unfold H0_inv_rows
        simp [List.getD_eq_getElem?_getD, hc, r.2]
      have h2 : ((H1_cols.getD j.1 []).getD r.1 0 : ZMod 7) = H1_mod7 r j := by
        unfold H1_cols
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2,
          List.getElem?_range r.2, Option.map_some, Option.getD_some]
        dsimp only [H1_mod7, Matrix.map_apply, H1_poly, H_mat]
        unfold H_entryNat
        have hdiv : (72 + j.1) / 13 = 5 := by omega
        by_cases hd : (72 + j.1) % 13 ≤ r.1
        · simp only [hd, ↓reduceIte]
          rw [eval2Mod7_vPoly ⟨(72 + j.1) / 13, by omega⟩ (by omega)]
          simp [vTab, hdiv]
        · simp only [hd, ↓reduceIte, map_zero, Nat.cast_zero]
      rw [h1, h2]
      rfl
    have hlt7 : dotMod7Acc 0 (H0_inv_rows.getD c.1 []) (H1_cols.getD j.1 []) < 7 := by
      have hmod : ∀ acc l1 l2, dotMod7Acc acc l1 l2 < 7 := by
        intro acc l1
        induction l1 generalizing acc with
        | nil => intro l2; simp [dotMod7Acc]; exact Nat.mod_lt _ (by omega)
        | cons a as ih =>
          intro l2
          cases l2 with
          | nil => simp [dotMod7Acc]; exact Nat.mod_lt _ (by omega)
          | cons b bs => exact ih _ bs
      exact hmod _ _ _
    have hneg_eq : -((H0_inv_mod7 *ᵥ fun r => H1_mod7 r j) ⟨c.1, hc⟩) =
        (((7 - dotMod7Acc 0 (H0_inv_rows.getD c.1 []) (H1_cols.getD j.1 [])) % 7 : ℕ) : ZMod 7) := by
      rw [hsum_eq]
      set d := dotMod7Acc 0 (H0_inv_rows.getD c.1 []) (H1_cols.getD j.1 [])
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega)]
      have h7 : ((7 : ℕ) : ZMod 7) = 0 := by decide
      rw [h7, zero_sub]
    rw [hneg_eq]
  · simp only [hc, ↓reduceDIte, ↓reduceIte]
    split_ifs with hj
    · have hdet : eval2Mod7 H0_poly.det = H0_mod7.det := by
        have h := RingHom.map_det eval2Mod7 H0_poly
        exact h
      rw [hdet]
      simp
    · simp [eval2Mod7]

private noncomputable def eval23Mod7 : Polynomial (Polynomial ℤ) →+* ZMod 7 :=
  Polynomial.eval₂RingHom eval2Mod7 (3 : ZMod 7)

private lemma eval23Mod7_A_poly2 (j i : Fin 6) :
    eval23Mod7 (A_poly2 j i) = H0_mod7.det * A_hat_nat_mat j i := by
  unfold A_poly2
  rw [map_sum]
  have h1 : ∑ d : Fin 13, eval23Mod7 (Polynomial.C (A_coeff j i d) * Polynomial.X ^ d.1) =
      H0_mod7.det * ∑ d : Fin 13, ((wHatEntryNat j.1 (i.1 * 13 + d.1) : ℕ) : ZMod 7) * (3 : ZMod 7) ^ d.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [eval23Mod7, Polynomial.coe_eval₂RingHom, map_mul, map_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    unfold A_coeff
    rw [eval2Mod7_w_poly j ⟨i.1 * 13 + d.1, by omega⟩]
    ring
  have hfold : ∀ (n : ℕ) (f : ℕ → ℕ) (acc : ℕ),
      (((List.range n).foldl (fun a d => a + f d) acc : ℕ) : ZMod 7) =
        (acc : ZMod 7) + ∑ d : Fin n, (f d.1 : ZMod 7) := by
    intro n f
    induction n with
    | zero => intro acc; simp
    | succ n ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.cast_add, ih, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  have hA_eq : ∑ d : Fin 13, ((wHatEntryNat j.1 (i.1 * 13 + d.1) : ℕ) : ZMod 7) * (3 : ZMod 7) ^ d.1 =
      ((AHatEntryNat j.1 i.1 : ℕ) : ZMod 7) := by
    unfold AHatEntryNat
    rw [ZMod.natCast_mod, hfold 13 (fun d => wHatEntryNat j.1 (i.1 * 13 + d) * pow3Mod7 d) 0]
    simp only [Nat.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.cast_mul, pow3Mod7_spec]
  have hA_mat : ((AHatEntryNat j.1 i.1 : ℕ) : ZMod 7) = A_hat_nat_mat j i := by
    fin_cases j
    · have h := list_getD_eq_of_map_range check_AHat_row0 i.2
      rw [← h]; fin_cases i <;> decide
    · have h := list_getD_eq_of_map_range check_AHat_row1 i.2
      rw [← h]; fin_cases i <;> decide
    · have h := list_getD_eq_of_map_range check_AHat_row2 i.2
      rw [← h]; fin_cases i <;> decide
    · have h := list_getD_eq_of_map_range check_AHat_row3 i.2
      rw [← h]; fin_cases i <;> decide
    · have h := list_getD_eq_of_map_range check_AHat_row4 i.2
      rw [← h]; fin_cases i <;> decide
    · have h := list_getD_eq_of_map_range check_AHat_row5 i.2
      rw [← h]; fin_cases i <;> decide
  rw [h1, hA_eq, hA_mat]

/-- **ZMod 7 Non-Singularity Certificate (`d_u = 12`, `B_u = 72`):**
`det A(x, u) ≠ 0` in `ℤ[x][u]`, certified by `det A(2, 3) ≢ 0 (mod 7)`. -/
theorem A_poly2_det_ne_zero : A_poly2.det ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro h0
  have heval : eval23Mod7 A_poly2.det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det] at heval
  have hmat : eval23Mod7.mapMatrix A_poly2 = H0_mod7.det • A_hat_nat_mat := by
    ext j i
    exact eval23Mod7_A_poly2 j i
  rw [hmat, Matrix.det_smul, Fintype.card_fin] at heval
  have hAhat_det : A_hat_nat_mat.det ≠ 0 := by
    intro hA0
    have h1 := congrArg Matrix.det A_hat_nat_mul_inv
    rw [Matrix.det_mul, Matrix.det_one, hA0, zero_mul] at h1
    exact zero_ne_one h1
  have hpow : H0_mod7.det ^ 6 ≠ 0 := pow_ne_zero 6 H0_mod7_det_ne_zero
  exact mul_ne_zero hpow hAhat_det heval

/-! ## Section 4: Non-Vanishing `3 × 3` Minor, Pure-`ℤ` Divisibility & Main Exclusion Theorems -/

/-- Mahler orbit coordinates `x_j = (2 / 3) ^ (2 ^ j)` and `u_j = (2 / 3) ^ (b_j)`. -/
private def xPt (j : ℕ) : ℚ := (2 / 3 : ℚ) ^ (2 ^ j)
private def uPt (K j : ℕ) : ℚ := (2 / 3 : ℚ) ^ (bSeq K j)

private lemma xPt_pos (j : ℕ) : 0 < xPt j := by unfold xPt; positivity
private lemma uPt_pos (K j : ℕ) : 0 < uPt K j := by unfold uPt; positivity
private lemma xPt_lt_one (j : ℕ) : xPt j < 1 := by
  unfold xPt
  have h1 : 0 < 2 ^ j := Nat.two_pow_pos j
  simpa using pow_lt_pow_left₀ (by norm_num : (2 / 3 : ℚ) < 1) (by norm_num) (by omega : 2 ^ j ≠ 0)
private lemma uPt_lt_one {K : ℕ} (hK : 1 ≤ K) (j : ℕ) : uPt K j < 1 := by
  unfold uPt
  have hb : 1 ≤ bSeq K j := by
    have := bSeq_ge_two_mul_four_pow hK j
    have : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
    omega
  simpa using pow_lt_pow_left₀ (by norm_num : (2 / 3 : ℚ) < 1) (by norm_num) (by omega : bSeq K j ≠ 0)

private lemma xPt_succ (j : ℕ) : xPt (j + 1) = xPt j ^ 2 := by
  unfold xPt
  rw [← pow_mul, pow_succ]

private lemma uPt_succ (K j : ℕ) : uPt K (j + 1) = xPt j ^ 2 * uPt K j ^ 4 := by
  unfold xPt uPt
  rw [bSeq_succ, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

private lemma int_isCoprime_two_pow_three_pow (a b : ℕ) : IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) := by
  have h : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow a b (by decide : Nat.Coprime 2 3)
  exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using h)

/-- Elementary zero-log decay: `(C : ℚ) * (2 / 3) ^ e < 1 / 2` for all `e ≥ 4 * C + 1`. -/
private lemma two_thirds_pow_lt_half (C : ℕ) :
    ∃ E : ℕ, ∀ e ≥ E, (C : ℚ) * (2 / 3 : ℚ) ^ e < 1 / 2 := by
  refine ⟨4 * C + 1, fun e he => ?_⟩
  have hbern : 1 + (e : ℚ) * (1 / 2 : ℚ) ≤ (1 + (1 / 2 : ℚ)) ^ e :=
    one_add_mul_le_pow (by norm_num) e
  have h32 : (1 + (1 / 2 : ℚ)) = (3 / 2 : ℚ) := by norm_num
  rw [h32] at hbern
  have hlt : 2 * (C : ℚ) < (3 / 2 : ℚ) ^ e := by
    have heq : (4 * C + 1 : ℚ) ≤ (e : ℚ) := by exact_mod_cast he
    linarith
  have hpos : (0 : ℚ) < (3 / 2 : ℚ) ^ e := by positivity
  have hinv : (2 / 3 : ℚ) ^ e = ((3 / 2 : ℚ) ^ e)⁻¹ := by
    rw [← inv_pow]
    norm_num
  rw [hinv, mul_inv_lt_iff₀ hpos]
  linarith

private noncomputable def evalRat2 (x u : ℚ) : Polynomial (Polynomial ℤ) →+* ℚ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom ℚ) x) u

private lemma evalRat2_A_poly2 (j i : Fin 6) (x u : ℚ) :
    evalRat2 x u (A_poly2 j i) = A_eval j i x u := by
  unfold A_poly2 A_eval
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [evalRat2, Polynomial.coe_eval₂RingHom, map_mul, map_pow,
    Polynomial.eval₂_C, Polynomial.eval₂_X]
  congr 1
  rw [Polynomial.eval_map]

private lemma poly1_eval_abs_le (p : Polynomial ℤ) {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Polynomial.eval₂ (Int.castRingHom ℚ) x p| ≤
      ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℚ)| := by
  rw [Polynomial.eval₂_eq_sum_range]
  calc
    |∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℚ) * x ^ i|
        ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℚ) * x ^ i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |(p.coeff i : ℚ)| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 i)]
      have hpow : x ^ i ≤ 1 := pow_le_one₀ hx0 hx1
      nlinarith [abs_nonneg (p.coeff i : ℚ)]

/-- Any nonzero `P ∈ ℤ[x][u]` is nonzero at `(x_n, u_n) = ((2/3)^(2^n), (2/3)^(b_n))`
for all sufficiently large `n`. -/
private lemma poly2_eval_ne_zero_eventually {K : ℕ} (hK : 1 ≤ K)
    {P : Polynomial (Polynomial ℤ)} (hP : P ≠ 0) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, evalRat2 (xPt n) (uPt K n) P ≠ 0 := by
  classical
  have hex_j : ∃ j, P.coeff j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP
    ext j k
    rw [hall j]
    simp
  let j₀ : ℕ := Nat.find hex_j
  have hj₀_ne : P.coeff j₀ ≠ 0 := Nat.find_spec hex_j
  have hj₀_min : ∀ j < j₀, P.coeff j = 0 := fun j hj =>
    by_contra fun h => Nat.find_min hex_j hj h
  let p₀ : Polynomial ℤ := P.coeff j₀
  have hex_i : ∃ i, p₀.coeff i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hj₀_ne
    ext i
    simpa using hall i
  let i₀ : ℕ := Nat.find hex_i
  have hi₀_ne : p₀.coeff i₀ ≠ 0 := Nat.find_spec hex_i
  have hi₀_min : ∀ i < i₀, p₀.coeff i = 0 := fun i hi =>
    by_contra fun h => Nat.find_min hex_i hi h
  let C₀ : ℕ := ∑ i ∈ Finset.range (p₀.natDegree + 1), (p₀.coeff i).natAbs
  let C_tail : ℕ := ∑ j ∈ Finset.range (P.natDegree + 1),
    ∑ i ∈ Finset.range ((P.coeff j).natDegree + 1), ((P.coeff j).coeff i).natAbs
  obtain ⟨E₀, hE₀⟩ := two_thirds_pow_lt_half C₀
  obtain ⟨E₁, hE₁⟩ := two_thirds_pow_lt_half (2 * C_tail)
  let N₀ : ℕ := max E₀ (max (i₀ + E₁ + 2) 1)
  refine ⟨N₀, fun n hn => ?_⟩
  have hx0 : 0 < xPt n := xPt_pos n
  have hx1 : xPt n ≤ 1 := le_of_lt (xPt_lt_one n)
  have hu0 : 0 < uPt K n := uPt_pos K n
  have hu1 : uPt K n ≤ 1 := le_of_lt (uPt_lt_one hK n)
  have h2n_ge : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)
  -- Lower bound on |p₀(x_n)|
  have hp₀_lb : (1 / 2 : ℚ) * xPt n ^ i₀ ≤ |Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) p₀| := by
    have hi₀_le : i₀ ≤ p₀.natDegree := Polynomial.le_natDegree_of_ne_zero hi₀_ne
    rw [Polynomial.eval₂_eq_sum_range]
    simp only [Int.coe_castRingHom]
    have hsplit : ∑ i ∈ Finset.range (p₀.natDegree + 1), (p₀.coeff i : ℚ) * xPt n ^ i =
        (p₀.coeff i₀ : ℚ) * xPt n ^ i₀ +
        ∑ i ∈ Finset.Ico (i₀ + 1) (p₀.natDegree + 1), (p₀.coeff i : ℚ) * xPt n ^ i := by
      have h1 : Finset.range (p₀.natDegree + 1) =
          Finset.range (i₀ + 1) ∪ Finset.Ico (i₀ + 1) (p₀.natDegree + 1) := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (i₀ + 1)) (Finset.Ico (i₀ + 1) (p₀.natDegree + 1)) := by
        rw [Finset.disjoint_left]; intro i ha hb
        simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega
      rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
      have hzero : ∑ i ∈ Finset.range i₀, (p₀.coeff i : ℚ) * xPt n ^ i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [hi₀_min i hi]
        simp
      rw [hzero, zero_add]
    rw [hsplit]
    have htail_le : |∑ i ∈ Finset.Ico (i₀ + 1) (p₀.natDegree + 1), (p₀.coeff i : ℚ) * xPt n ^ i| ≤
        (C₀ : ℚ) * xPt n ^ (i₀ + 1) := by
      calc
        |∑ i ∈ Finset.Ico (i₀ + 1) (p₀.natDegree + 1), (p₀.coeff i : ℚ) * xPt n ^ i|
            ≤ ∑ i ∈ Finset.Ico (i₀ + 1) (p₀.natDegree + 1), |(p₀.coeff i : ℚ) * xPt n ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Ico (i₀ + 1) (p₀.natDegree + 1), |(p₀.coeff i : ℚ)| * xPt n ^ (i₀ + 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hx0) i)]
          have hpow : xPt n ^ i ≤ xPt n ^ (i₀ + 1) := by
            have : i = (i₀ + 1) + (i - (i₀ + 1)) := by omega
            conv_lhs => rw [this, pow_add]
            have hle1 : xPt n ^ (i - (i₀ + 1)) ≤ 1 := pow_le_one₀ (le_of_lt hx0) hx1
            nlinarith [pow_nonneg (le_of_lt hx0) (i₀ + 1)]
          exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = (∑ i ∈ Finset.Ico (i₀ + 1) (p₀.natDegree + 1), |(p₀.coeff i : ℚ)|) * xPt n ^ (i₀ + 1) := by
          rw [← Finset.sum_mul]
        _ ≤ (C₀ : ℚ) * xPt n ^ (i₀ + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hx0) _)
          dsimp only [C₀]
          push_cast
          have hsub : Finset.Ico (i₀ + 1) (p₀.natDegree + 1) ⊆ Finset.range (p₀.natDegree + 1) := by
            intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _) ?_
          refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          simp
    have ha0 : (1 : ℚ) ≤ |(p₀.coeff i₀ : ℚ)| := by
      have : 1 ≤ (p₀.coeff i₀).natAbs := Int.natAbs_pos.mpr hi₀_ne
      have hcast : (1 : ℚ) ≤ ((p₀.coeff i₀).natAbs : ℚ) := by exact_mod_cast this
      simpa [Int.cast_abs] using hcast
    have hC0_lt : (C₀ : ℚ) * xPt n < 1 / 2 := hE₀ (2 ^ n) (by omega)
    have htri := abs_sub_abs_le_abs_add ((p₀.coeff i₀ : ℚ) * xPt n ^ i₀)
      (∑ i ∈ Finset.Ico (i₀ + 1) (p₀.natDegree + 1), (p₀.coeff i : ℚ) * xPt n ^ i)
    rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hx0) i₀)] at htri
    have hpow_succ : xPt n ^ (i₀ + 1) = xPt n ^ i₀ * xPt n := pow_succ (xPt n) i₀
    rw [hpow_succ] at htail_le
    nlinarith [pow_pos hx0 i₀]
  -- Upper bound on tail in u
  have hj₀_le : j₀ ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hj₀_ne
  have heval_split : evalRat2 (xPt n) (uPt K n) P =
      Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) p₀ * uPt K n ^ j₀ +
      ∑ j ∈ Finset.Ico (j₀ + 1) (P.natDegree + 1),
        Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (P.coeff j) * uPt K n ^ j := by
    unfold evalRat2
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    have h1 : Finset.range (P.natDegree + 1) =
        Finset.range (j₀ + 1) ∪ Finset.Ico (j₀ + 1) (P.natDegree + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (j₀ + 1)) (Finset.Ico (j₀ + 1) (P.natDegree + 1)) := by
      rw [Finset.disjoint_left]; intro j ha hb
      simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
    have hzero : ∑ j ∈ Finset.range j₀,
        (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (xPt n)) (P.coeff j) * uPt K n ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [hj₀_min j hj, map_zero, zero_mul]
    rw [hzero, zero_add]
    rfl
  have hPtail_le : |∑ j ∈ Finset.Ico (j₀ + 1) (P.natDegree + 1),
      Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (P.coeff j) * uPt K n ^ j| ≤
      (C_tail : ℚ) * uPt K n ^ (j₀ + 1) := by
    calc
      |∑ j ∈ Finset.Ico (j₀ + 1) (P.natDegree + 1),
          Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (P.coeff j) * uPt K n ^ j|
          ≤ ∑ j ∈ Finset.Ico (j₀ + 1) (P.natDegree + 1),
              |Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (P.coeff j) * uPt K n ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico (j₀ + 1) (P.natDegree + 1),
            (∑ i ∈ Finset.range ((P.coeff j).natDegree + 1), |((P.coeff j).coeff i : ℚ)|) *
              uPt K n ^ (j₀ + 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hu0) j)]
        have h1 := poly1_eval_abs_le (P.coeff j) (le_of_lt hx0) hx1
        have h2 : uPt K n ^ j ≤ uPt K n ^ (j₀ + 1) := by
          have : j = (j₀ + 1) + (j - (j₀ + 1)) := by omega
          conv_lhs => rw [this, pow_add]
          have hle1 : uPt K n ^ (j - (j₀ + 1)) ≤ 1 := pow_le_one₀ (le_of_lt hu0) hu1
          nlinarith [pow_nonneg (le_of_lt hu0) (j₀ + 1)]
        exact mul_le_mul h1 h2 (pow_nonneg (le_of_lt hu0) j) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = (∑ j ∈ Finset.Ico (j₀ + 1) (P.natDegree + 1),
            ∑ i ∈ Finset.range ((P.coeff j).natDegree + 1), |((P.coeff j).coeff i : ℚ)|) *
            uPt K n ^ (j₀ + 1) := by
        rw [← Finset.sum_mul]
      _ ≤ (C_tail : ℚ) * uPt K n ^ (j₀ + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hu0) _)
        dsimp only [C_tail]
        push_cast
        have hsub : Finset.Ico (j₀ + 1) (P.natDegree + 1) ⊆ Finset.range (P.natDegree + 1) := by
          intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
        refine le_of_eq (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_)
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        simp
  -- Compare u_n against x_n ^ i₀
  have hbn_big : i₀ * 2 ^ n + E₁ ≤ bSeq K n := by
    have hb := bSeq_ge_two_mul_four_pow hK n
    have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by
      rw [← mul_pow]; norm_num
    have h2n_ge_big : i₀ + E₁ + 2 ≤ 2 ^ n := by omega
    have h1 : (i₀ + E₁ + 2) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h2n_ge_big
    have h2 : E₁ ≤ E₁ * 2 ^ n := Nat.le_mul_of_pos_right E₁ (Nat.two_pow_pos n)
    nlinarith
  have hu_lt : (C_tail : ℚ) * uPt K n < (1 / 2 : ℚ) * xPt n ^ i₀ := by
    have hratio : uPt K n = xPt n ^ i₀ * (2 / 3 : ℚ) ^ (bSeq K n - i₀ * 2 ^ n) := by
      unfold uPt xPt
      rw [← pow_mul, ← pow_add]
      congr 1
      have : i₀ * 2 ^ n ≤ bSeq K n := by omega
      rw [Nat.mul_comm (2 ^ n) i₀]
      omega
    have hlt := hE₁ (bSeq K n - i₀ * 2 ^ n) (by omega)
    rw [hratio]
    have hx_pos : (0 : ℚ) < xPt n ^ i₀ := pow_pos hx0 i₀
    push_cast at hlt
    nlinarith
  have hpos_abs : 0 < |evalRat2 (xPt n) (uPt K n) P| := by
    rw [heval_split]
    have htri := abs_sub_abs_le_abs_add
      (Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) p₀ * uPt K n ^ j₀)
      (∑ j ∈ Finset.Ico (j₀ + 1) (P.natDegree + 1),
        Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (P.coeff j) * uPt K n ^ j)
    rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hu0) j₀)] at htri
    have hpow_u : uPt K n ^ (j₀ + 1) = uPt K n ^ j₀ * uPt K n := pow_succ (uPt K n) j₀
    rw [hpow_u] at hPtail_le
    nlinarith [pow_pos hu0 j₀]
  exact abs_pos.mp hpos_abs

/-- Fixed `x`-degree bound and `L₁`-norm bound for the `6 × 6` Hermite–Padé matrix `A(x, u)`. -/
private noncomputable def D_x : ℕ :=
  Finset.univ.sup fun j : Fin 6 =>
    Finset.univ.sup fun i : Fin 6 =>
      Finset.univ.sup fun d : Fin 13 => (A_coeff j i d).natDegree

private noncomputable def C_A : ℕ :=
  Finset.univ.sup fun j : Fin 6 =>
    Finset.univ.sup fun i : Fin 6 =>
      ∑ d : Fin 13, ∑ k ∈ Finset.range (D_x + 1), ((A_coeff j i d).coeff k).natAbs

private lemma A_coeff_deg_le (j i : Fin 6) (d : Fin 13) : (A_coeff j i d).natDegree ≤ D_x := by
  unfold D_x
  have h1 : (A_coeff j i d).natDegree ≤
      Finset.univ.sup (fun d' : Fin 13 => (A_coeff j i d').natDegree) :=
    Finset.le_sup (f := fun d' : Fin 13 => (A_coeff j i d').natDegree) (Finset.mem_univ d)
  have h2 : (Finset.univ.sup fun d' : Fin 13 => (A_coeff j i d').natDegree) ≤
      Finset.univ.sup fun i' : Fin 6 => Finset.univ.sup fun d' : Fin 13 => (A_coeff j i' d').natDegree :=
    Finset.le_sup (f := fun i' : Fin 6 => Finset.univ.sup fun d' : Fin 13 => (A_coeff j i' d').natDegree) (Finset.mem_univ i)
  have h3 : (Finset.univ.sup fun i' : Fin 6 => Finset.univ.sup fun d' : Fin 13 => (A_coeff j i' d').natDegree) ≤
      Finset.univ.sup fun j' : Fin 6 => Finset.univ.sup fun i' : Fin 6 => Finset.univ.sup fun d' : Fin 13 => (A_coeff j' i' d').natDegree :=
    Finset.le_sup (f := fun j' : Fin 6 => Finset.univ.sup fun i' : Fin 6 => Finset.univ.sup fun d' : Fin 13 => (A_coeff j' i' d').natDegree) (Finset.mem_univ j)
  exact le_trans h1 (le_trans h2 h3)

/-- Integer-cleared `6 × 6` Hermite–Padé matrix `A_int K n = 3^(D_x * 2^n + 12 * b_n) * A(x_n, u_n)`. -/
private noncomputable def A_int (K n : ℕ) : Matrix (Fin 6) (Fin 6) ℤ :=
  fun j i =>
    ∑ d : Fin 13,
      ∑ k ∈ Finset.range (D_x + 1),
        (A_coeff j i d).coeff k *
          (2 : ℤ) ^ (k * 2 ^ n + d.1 * bSeq K n) *
          (3 : ℤ) ^ ((D_x - k) * 2 ^ n + (12 - d.1) * bSeq K n)

private lemma A_int_spec (K n : ℕ) (j i : Fin 6) :
    (A_int K n j i : ℚ) =
      (3 : ℚ) ^ (D_x * 2 ^ n + 12 * bSeq K n) * A_eval j i (xPt n) (uPt K n) := by
  unfold A_int A_eval
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  have hdeg : (A_coeff j i d).natDegree < D_x + 1 := Nat.lt_succ_of_le (A_coeff_deg_le j i d)
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℚ) hdeg,
    Finset.sum_mul, Finset.mul_sum]
  simp only [Int.coe_castRingHom]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  unfold xPt uPt
  rw [← pow_mul, ← pow_mul, div_pow, div_pow]
  have h3a : (3 : ℚ) ^ (2 ^ n * k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3b : (3 : ℚ) ^ (bSeq K n * d.1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3exp : (3 : ℚ) ^ (D_x * 2 ^ n + 12 * bSeq K n) =
      (3 : ℚ) ^ ((D_x - k) * 2 ^ n + (12 - d.1) * bSeq K n) *
        (3 : ℚ) ^ (2 ^ n * k) * (3 : ℚ) ^ (bSeq K n * d.1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have h1 : (D_x - k) * 2 ^ n + 2 ^ n * k = D_x * 2 ^ n := by
      have hk' : k ≤ D_x := by omega
      rw [Nat.mul_comm (2 ^ n) k, ← Nat.add_mul, Nat.sub_add_cancel hk']
    have h2 : (12 - d.1) * bSeq K n + bSeq K n * d.1 = 12 * bSeq K n := by
      have hd' : d.1 ≤ 12 := by omega
      rw [Nat.mul_comm (bSeq K n) d.1, ← Nat.add_mul, Nat.sub_add_cancel hd']
    omega
  have h2exp : (2 : ℚ) ^ (k * 2 ^ n + d.1 * bSeq K n) =
      (2 : ℚ) ^ (2 ^ n * k) * (2 : ℚ) ^ (bSeq K n * d.1) := by
    rw [← pow_add]
    congr 1
    ring
  rw [h3exp, h2exp]
  field_simp [h3a, h3b]

private lemma A_int_bound {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (j i : Fin 6) :
    (A_int K n j i).natAbs ≤ C_A * 3 ^ (D_x * 2 ^ n + 12 * bSeq K n) := by
  have hx0 : 0 ≤ xPt n := le_of_lt (xPt_pos n)
  have hx1 : xPt n ≤ 1 := le_of_lt (xPt_lt_one n)
  have hu0 : 0 ≤ uPt K n := le_of_lt (uPt_pos K n)
  have hu1 : uPt K n ≤ 1 := le_of_lt (uPt_lt_one hK n)
  have hAeval : |A_eval j i (xPt n) (uPt K n)| ≤ (C_A : ℚ) := by
    unfold A_eval
    calc
      |∑ d : Fin 13, Polynomial.eval (xPt n) (Polynomial.map (Int.castRingHom ℚ) (A_coeff j i d)) *
          uPt K n ^ d.1|
          ≤ ∑ d : Fin 13, |Polynomial.eval (xPt n) (Polynomial.map (Int.castRingHom ℚ) (A_coeff j i d)) *
              uPt K n ^ d.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d : Fin 13, ∑ k ∈ Finset.range (D_x + 1), |((A_coeff j i d).coeff k : ℚ)| := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 d.1), Polynomial.eval_map]
        have h1 := poly1_eval_abs_le (A_coeff j i d) hx0 hx1
        have h2 : uPt K n ^ d.1 ≤ 1 := pow_le_one₀ hu0 hu1
        have hsub : Finset.range ((A_coeff j i d).natDegree + 1) ⊆ Finset.range (D_x + 1) := by
          intro k hk; simp only [Finset.mem_range] at hk ⊢
          have := A_coeff_deg_le j i d; omega
        have h3 : ∑ k ∈ Finset.range ((A_coeff j i d).natDegree + 1), |((A_coeff j i d).coeff k : ℚ)| ≤
            ∑ k ∈ Finset.range (D_x + 1), |((A_coeff j i d).coeff k : ℚ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
        have h4 : |Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (A_coeff j i d)| ≤
            ∑ k ∈ Finset.range (D_x + 1), |((A_coeff j i d).coeff k : ℚ)| := le_trans h1 h3
        nlinarith [abs_nonneg (Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (A_coeff j i d))]
      _ ≤ (C_A : ℚ) := by
        have hle : (∑ d : Fin 13, ∑ k ∈ Finset.range (D_x + 1), ((A_coeff j i d).coeff k).natAbs) ≤ C_A := by
          unfold C_A
          have h1 : (∑ d : Fin 13, ∑ k ∈ Finset.range (D_x + 1), ((A_coeff j i d).coeff k).natAbs) ≤
              Finset.univ.sup fun i' : Fin 6 =>
                ∑ d : Fin 13, ∑ k ∈ Finset.range (D_x + 1), ((A_coeff j i' d).coeff k).natAbs :=
            Finset.le_sup (f := fun i' : Fin 6 =>
              ∑ d : Fin 13, ∑ k ∈ Finset.range (D_x + 1), ((A_coeff j i' d).coeff k).natAbs) (Finset.mem_univ i)
          have h2 : (Finset.univ.sup fun i' : Fin 6 =>
                ∑ d : Fin 13, ∑ k ∈ Finset.range (D_x + 1), ((A_coeff j i' d).coeff k).natAbs) ≤
              Finset.univ.sup fun j' : Fin 6 => Finset.univ.sup fun i' : Fin 6 =>
                ∑ d : Fin 13, ∑ k ∈ Finset.range (D_x + 1), ((A_coeff j' i' d).coeff k).natAbs :=
            Finset.le_sup (f := fun j' : Fin 6 => Finset.univ.sup fun i' : Fin 6 =>
              ∑ d : Fin 13, ∑ k ∈ Finset.range (D_x + 1), ((A_coeff j' i' d).coeff k).natAbs) (Finset.mem_univ j)
          exact le_trans h1 h2
        have hcast : ((∑ d : Fin 13, ∑ k ∈ Finset.range (D_x + 1),
            ((A_coeff j i d).coeff k).natAbs : ℕ) : ℚ) ≤ (C_A : ℚ) := by exact_mod_cast hle
        refine le_trans ?_ hcast
        push_cast
        refine le_of_eq (Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_)
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        simp
  have hq : |(A_int K n j i : ℚ)| ≤ (C_A : ℚ) * (3 : ℚ) ^ (D_x * 2 ^ n + 12 * bSeq K n) := by
    rw [A_int_spec, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ _)]
    nlinarith [(by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ (D_x * 2 ^ n + 12 * bSeq K n))]
  have hnat : ((A_int K n j i).natAbs : ℚ) ≤ ((C_A * 3 ^ (D_x * 2 ^ n + 12 * bSeq K n) : ℕ) : ℚ) := by
    have habs : ((A_int K n j i).natAbs : ℚ) = |(A_int K n j i : ℚ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    push_cast
    exact hq
  exact_mod_cast hnat

private lemma A_int_det_ne_zero_eventually {K : ℕ} (hK : 1 ≤ K) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ((A_int K n).map (Int.castRingHom ℚ)).det ≠ 0 := by
  obtain ⟨N₀, hN₀⟩ := poly2_eval_ne_zero_eventually hK A_poly2_det_ne_zero
  refine ⟨N₀, fun n hn => ?_⟩
  have hmat : (A_int K n).map (Int.castRingHom ℚ) =
      ((3 : ℚ) ^ (D_x * 2 ^ n + 12 * bSeq K n)) • ((evalRat2 (xPt n) (uPt K n)).mapMatrix A_poly2) := by
    ext j i
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
      Int.coe_castRingHom]
    rw [A_int_spec, evalRat2_A_poly2]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det]
  have h3ne : ((3 : ℚ) ^ (D_x * 2 ^ n + 12 * bSeq K n)) ^ 6 ≠ 0 := by positivity
  exact mul_ne_zero h3ne (hN₀ n hn)

/-- Integer-cleared `3 × 3` Mahler matrix `N_int K j = 3^(6 * 2^j + 5 * b_j) * N_mat(x_j, u_j)`. -/
private def pow23Int (a b : ℕ) (ex eu : ℕ) : ℤ :=
  (2 : ℤ) ^ (a * ex + b * eu) * (3 : ℤ) ^ ((6 - a) * ex + (5 - b) * eu)

private lemma pow23Int_spec {a b : ℕ} (ha : a ≤ 6) (hb : b ≤ 5) (K j : ℕ) :
    (pow23Int a b (2 ^ j) (bSeq K j) : ℚ) =
      (3 : ℚ) ^ (6 * 2 ^ j + 5 * bSeq K j) * xPt j ^ a * uPt K j ^ b := by
  unfold pow23Int xPt uPt
  push_cast
  rw [← pow_mul, ← pow_mul, div_pow, div_pow]
  have h3a : (3 : ℚ) ^ (2 ^ j * a) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3b : (3 : ℚ) ^ (bSeq K j * b) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3exp : (3 : ℚ) ^ (6 * 2 ^ j + 5 * bSeq K j) =
      (3 : ℚ) ^ ((6 - a) * 2 ^ j + (5 - b) * bSeq K j) *
        (3 : ℚ) ^ (2 ^ j * a) * (3 : ℚ) ^ (bSeq K j * b) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have h1 : (6 - a) * 2 ^ j + 2 ^ j * a = 6 * 2 ^ j := by
      rw [Nat.mul_comm (2 ^ j) a, ← Nat.add_mul, Nat.sub_add_cancel ha]
    have h2 : (5 - b) * bSeq K j + bSeq K j * b = 5 * bSeq K j := by
      rw [Nat.mul_comm (bSeq K j) b, ← Nat.add_mul, Nat.sub_add_cancel hb]
    omega
  have h2exp : (2 : ℚ) ^ (a * 2 ^ j + b * bSeq K j) =
      (2 : ℚ) ^ (2 ^ j * a) * (2 : ℚ) ^ (bSeq K j * b) := by
    rw [← pow_add]; congr 1; ring
  rw [h3exp, h2exp]
  field_simp [h3a, h3b]

private def Q_poly_int (K j : ℕ) : ℤ :=
  let ex := 2 ^ j
  let eu := bSeq K j
  (2 : ℤ) ^ (2 * eu) *
    ((2 : ℤ) ^ ex - (3 : ℤ) ^ ex) *
    ((2 : ℤ) ^ ex + (3 : ℤ) ^ ex) *
    ((2 : ℤ) ^ (ex + eu) + (3 : ℤ) ^ (ex + eu)) *
    (2 * (2 : ℤ) ^ (3 * ex + 2 * eu) + (2 : ℤ) ^ (2 * ex) * (3 : ℤ) ^ (ex + 2 * eu) +
      (3 : ℤ) ^ (3 * ex + 2 * eu))

private lemma Q_poly_int_spec (K j : ℕ) :
    (Q_poly_int K j : ℚ) = (3 : ℚ) ^ (6 * 2 ^ j + 5 * bSeq K j) * Q_poly (xPt j) (uPt K j) := by
  unfold Q_poly_int Q_poly xPt uPt
  push_cast
  have h3x : (3 : ℚ) ^ (2 ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3u : (3 : ℚ) ^ (bSeq K j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3x2 : (3 : ℚ) ^ (2 * 2 ^ j) = ((3 : ℚ) ^ (2 ^ j)) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
  have h3x3 : (3 : ℚ) ^ (3 * 2 ^ j) = ((3 : ℚ) ^ (2 ^ j)) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
  have h3u2 : (3 : ℚ) ^ (2 * bSeq K j) = ((3 : ℚ) ^ (bSeq K j)) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
  have h2x2 : (2 : ℚ) ^ (2 * 2 ^ j) = ((2 : ℚ) ^ (2 ^ j)) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
  have h2x3 : (2 : ℚ) ^ (3 * 2 ^ j) = ((2 : ℚ) ^ (2 ^ j)) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
  have h2u2 : (2 : ℚ) ^ (2 * bSeq K j) = ((2 : ℚ) ^ (bSeq K j)) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
  have h3tot : (3 : ℚ) ^ (6 * 2 ^ j + 5 * bSeq K j) =
      ((3 : ℚ) ^ (2 ^ j)) ^ 6 * ((3 : ℚ) ^ (bSeq K j)) ^ 5 := by
    rw [pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm (2 ^ j) 6, Nat.mul_comm (bSeq K j) 5]
  simp only [pow_add, h3x3, h3u2, h2x2, h2x3, h2u2, h3tot, div_pow]
  field_simp [h3x, h3u]

private lemma Q_poly_int_dvd (K j : ℕ) : (2 : ℤ) ^ (2 * bSeq K j) ∣ Q_poly_int K j := by
  unfold Q_poly_int
  refine ⟨((2 : ℤ) ^ (2 ^ j) - (3 : ℤ) ^ (2 ^ j)) *
    ((2 : ℤ) ^ (2 ^ j) + (3 : ℤ) ^ (2 ^ j)) *
    ((2 : ℤ) ^ (2 ^ j + bSeq K j) + (3 : ℤ) ^ (2 ^ j + bSeq K j)) *
    (2 * (2 : ℤ) ^ (3 * 2 ^ j + 2 * bSeq K j) +
      (2 : ℤ) ^ (2 * 2 ^ j) * (3 : ℤ) ^ (2 ^ j + 2 * bSeq K j) +
      (3 : ℤ) ^ (3 * 2 ^ j + 2 * bSeq K j)), by ring⟩

private def N_int (K j : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  let p := fun a b => pow23Int a b (2 ^ j) (bSeq K j)
  !![Q_poly_int K j, 0, 0;
     p 5 4 + p 4 2 - p 3 2 - p 0 0,
       p 6 5 - p 4 4 + p 5 3 - p 3 3 + p 3 2 - p 1 2 - p 0 1 + p 0 0,
       p 6 5 - p 6 4 - p 2 1 + p 0 0;
     -p 3 4 + p 1 2 - p 0 2 + p 0 0,
       -p 4 5 + p 2 4 + p 0 1 - p 0 0,
       -p 4 5 + p 4 4 + p 3 3 - p 1 3 + p 3 2 - p 1 2 + p 2 1 - p 0 0]

private lemma N_int_spec (K j : ℕ) :
    (N_int K j).map (Int.castRingHom ℚ) =
      ((3 : ℚ) ^ (6 * 2 ^ j + 5 * bSeq K j)) • N_mat (xPt j) (uPt K j) := by
  ext r c
  fin_cases r <;> fin_cases c
  · simp [N_int, N_mat, Q_poly_int_spec]
  · simp [N_int, N_mat]
  · simp [N_int, N_mat]
  · simp [N_int, N_mat, pow23Int_spec (by omega : 5 ≤ 6) (by omega : 4 ≤ 5),
      pow23Int_spec (by omega : 4 ≤ 6) (by omega : 2 ≤ 5),
      pow23Int_spec (by omega : 3 ≤ 6) (by omega : 2 ≤ 5),
      pow23Int_spec (by omega : 0 ≤ 6) (by omega : 0 ≤ 5)]
    ring
  · simp [N_int, N_mat, pow23Int_spec (by omega : 6 ≤ 6) (by omega : 5 ≤ 5),
      pow23Int_spec (by omega : 4 ≤ 6) (by omega : 4 ≤ 5),
      pow23Int_spec (by omega : 5 ≤ 6) (by omega : 3 ≤ 5),
      pow23Int_spec (by omega : 3 ≤ 6) (by omega : 3 ≤ 5),
      pow23Int_spec (by omega : 3 ≤ 6) (by omega : 2 ≤ 5),
      pow23Int_spec (by omega : 1 ≤ 6) (by omega : 2 ≤ 5),
      pow23Int_spec (by omega : 0 ≤ 6) (by omega : 1 ≤ 5),
      pow23Int_spec (by omega : 0 ≤ 6) (by omega : 0 ≤ 5)]
    ring
  · simp [N_int, N_mat, pow23Int_spec (by omega : 6 ≤ 6) (by omega : 5 ≤ 5),
      pow23Int_spec (by omega : 6 ≤ 6) (by omega : 4 ≤ 5),
      pow23Int_spec (by omega : 2 ≤ 6) (by omega : 1 ≤ 5),
      pow23Int_spec (by omega : 0 ≤ 6) (by omega : 0 ≤ 5)]
    ring
  · simp [N_int, N_mat, pow23Int_spec (by omega : 3 ≤ 6) (by omega : 4 ≤ 5),
      pow23Int_spec (by omega : 1 ≤ 6) (by omega : 2 ≤ 5),
      pow23Int_spec (by omega : 0 ≤ 6) (by omega : 2 ≤ 5),
      pow23Int_spec (by omega : 0 ≤ 6) (by omega : 0 ≤ 5)]
    ring
  · simp [N_int, N_mat, pow23Int_spec (by omega : 4 ≤ 6) (by omega : 5 ≤ 5),
      pow23Int_spec (by omega : 2 ≤ 6) (by omega : 4 ≤ 5),
      pow23Int_spec (by omega : 0 ≤ 6) (by omega : 1 ≤ 5),
      pow23Int_spec (by omega : 0 ≤ 6) (by omega : 0 ≤ 5)]
    ring
  · simp [N_int, N_mat, pow23Int_spec (by omega : 4 ≤ 6) (by omega : 5 ≤ 5),
      pow23Int_spec (by omega : 4 ≤ 6) (by omega : 4 ≤ 5),
      pow23Int_spec (by omega : 3 ≤ 6) (by omega : 3 ≤ 5),
      pow23Int_spec (by omega : 1 ≤ 6) (by omega : 3 ≤ 5),
      pow23Int_spec (by omega : 3 ≤ 6) (by omega : 2 ≤ 5),
      pow23Int_spec (by omega : 1 ≤ 6) (by omega : 2 ≤ 5),
      pow23Int_spec (by omega : 2 ≤ 6) (by omega : 1 ≤ 5),
      pow23Int_spec (by omega : 0 ≤ 6) (by omega : 0 ≤ 5)]
    ring

private def N_sym_int (K j : ℕ) : Matrix (Fin 6) (Fin 6) ℤ :=
  sym2Mat (N_int K j)

private def Q_sym_int (K j : ℕ) : ℤ :=
  Q_poly_int K j ^ 2

private lemma sym2Mat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 3) (Fin 3) R) :
    (sym2Mat A).map f = sym2Mat (A.map f) := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [sym2Mat]

private lemma sym2Mat_smul {R : Type*} [CommRing R] (c : R) (A : Matrix (Fin 3) (Fin 3) R) :
    sym2Mat (c • A) = (c ^ 2) • sym2Mat A := by
  ext r k
  fin_cases r <;> fin_cases k <;> simp [sym2Mat] <;> ring

private lemma N_sym_int_spec (K j : ℕ) :
    (N_sym_int K j).map (Int.castRingHom ℚ) =
      ((3 : ℚ) ^ (12 * 2 ^ j + 10 * bSeq K j)) • N_sym (xPt j) (uPt K j) := by
  unfold N_sym_int N_sym
  rw [sym2Mat_map, N_int_spec, sym2Mat_smul]
  congr 1
  rw [← pow_mul]
  congr 1
  ring

private lemma Q_sym_int_spec (K j : ℕ) :
    (Q_sym_int K j : ℚ) = (3 : ℚ) ^ (12 * 2 ^ j + 10 * bSeq K j) * Q_sym (xPt j) (uPt K j) := by
  unfold Q_sym_int Q_sym
  push_cast
  rw [Q_poly_int_spec, mul_pow, ← pow_mul]
  congr 1
  congr 1
  ring

private lemma Q_sym_int_dvd (K j : ℕ) : (2 : ℤ) ^ (4 * bSeq K j) ∣ Q_sym_int K j := by
  unfold Q_sym_int
  have h := Q_poly_int_dvd K j
  have h2 := pow_dvd_pow_of_dvd h 2
  rw [← pow_mul] at h2
  simpa [show 2 * bSeq K j * 2 = 4 * bSeq K j by ring] using h2

set_option maxHeartbeats 400000 in
private lemma N_mat_entry_bound {x u : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (r c : Fin 3) : |N_mat x u r c| ≤ 12 := by
  have hmon : ∀ a b : ℕ, |u ^ a * x ^ b| ≤ 1 := fun a b => by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 a), abs_of_nonneg (pow_nonneg hx0 b)]
    nlinarith [pow_le_one₀ hu0 hu1 (n := a), pow_le_one₀ hx0 hx1 (n := b),
      pow_nonneg hu0 a, pow_nonneg hx0 b]
  have h2m : ∀ a b : ℕ, |2 * (u ^ a * x ^ b)| ≤ 2 := fun a b => by
    rw [abs_mul, show |(2 : ℚ)| = 2 by norm_num]; linarith [hmon a b]
  have hsub : ∀ a b : ℚ, |a - b| ≤ |a| + |b| := fun a b => by
    simpa [sub_eq_add_neg] using abs_add_le a (-b)
  have hu1' : |u| ≤ 1 := by simpa using hmon 1 0
  have hu2' : |u ^ 2| ≤ 1 := by simpa using hmon 2 0
  have hu2x : |u ^ 2 * x| ≤ 1 := by simpa using hmon 2 1
  have hu3x : |u ^ 3 * x| ≤ 1 := by simpa using hmon 3 1
  have hux2 : |u * x ^ 2| ≤ 1 := by simpa using hmon 1 2
  have h1' : |(1 : ℚ)| = 1 := by norm_num
  fin_cases r <;> fin_cases c
  · dsimp [N_mat, Q_poly]
    have hexp : u ^ 2 * (x - 1) * (x + 1) * (u * x + 1) * (2 * u ^ 2 * x ^ 3 + x ^ 2 + 1) =
        2 * (u ^ 5 * x ^ 6) - 2 * (u ^ 5 * x ^ 4) + 2 * (u ^ 4 * x ^ 5) - 2 * (u ^ 4 * x ^ 3) +
        (u ^ 3 * x ^ 5) - (u ^ 3 * x ^ 1) + (u ^ 2 * x ^ 4) - (u ^ 2 * x ^ 0) := by ring
    rw [hexp]
    linarith [h2m 5 6, h2m 5 4, h2m 4 5, h2m 4 3, hmon 3 5, hmon 3 1, hmon 2 4, hmon 2 0,
      hsub (2 * (u ^ 5 * x ^ 6) - 2 * (u ^ 5 * x ^ 4) + 2 * (u ^ 4 * x ^ 5) -
        2 * (u ^ 4 * x ^ 3) + u ^ 3 * x ^ 5 - u ^ 3 * x ^ 1 + u ^ 2 * x ^ 4) (u ^ 2 * x ^ 0),
      abs_add_le (2 * (u ^ 5 * x ^ 6) - 2 * (u ^ 5 * x ^ 4) + 2 * (u ^ 4 * x ^ 5) -
        2 * (u ^ 4 * x ^ 3) + u ^ 3 * x ^ 5 - u ^ 3 * x ^ 1) (u ^ 2 * x ^ 4),
      hsub (2 * (u ^ 5 * x ^ 6) - 2 * (u ^ 5 * x ^ 4) + 2 * (u ^ 4 * x ^ 5) -
        2 * (u ^ 4 * x ^ 3) + u ^ 3 * x ^ 5) (u ^ 3 * x ^ 1),
      abs_add_le (2 * (u ^ 5 * x ^ 6) - 2 * (u ^ 5 * x ^ 4) + 2 * (u ^ 4 * x ^ 5) -
        2 * (u ^ 4 * x ^ 3)) (u ^ 3 * x ^ 5),
      hsub (2 * (u ^ 5 * x ^ 6) - 2 * (u ^ 5 * x ^ 4) + 2 * (u ^ 4 * x ^ 5)) (2 * (u ^ 4 * x ^ 3)),
      abs_add_le (2 * (u ^ 5 * x ^ 6) - 2 * (u ^ 5 * x ^ 4)) (2 * (u ^ 4 * x ^ 5)),
      hsub (2 * (u ^ 5 * x ^ 6)) (2 * (u ^ 5 * x ^ 4))]
  · simp [N_mat]
  · simp [N_mat]
  · dsimp [N_mat]
    linarith [hmon 4 5, hmon 2 4, hmon 2 3, h1',
      hsub (u ^ 4 * x ^ 5 + u ^ 2 * x ^ 4 - u ^ 2 * x ^ 3) 1,
      hsub (u ^ 4 * x ^ 5 + u ^ 2 * x ^ 4) (u ^ 2 * x ^ 3),
      abs_add_le (u ^ 4 * x ^ 5) (u ^ 2 * x ^ 4)]
  · dsimp [N_mat]
    linarith [hmon 5 6, hmon 4 4, hmon 3 5, hmon 3 3, hmon 2 3, hu2x, hu1', h1',
      abs_add_le (u ^ 5 * x ^ 6 - u ^ 4 * x ^ 4 + u ^ 3 * x ^ 5 - u ^ 3 * x ^ 3 +
        u ^ 2 * x ^ 3 - u ^ 2 * x - u) 1,
      hsub (u ^ 5 * x ^ 6 - u ^ 4 * x ^ 4 + u ^ 3 * x ^ 5 - u ^ 3 * x ^ 3 +
        u ^ 2 * x ^ 3 - u ^ 2 * x) u,
      hsub (u ^ 5 * x ^ 6 - u ^ 4 * x ^ 4 + u ^ 3 * x ^ 5 - u ^ 3 * x ^ 3 + u ^ 2 * x ^ 3) (u ^ 2 * x),
      abs_add_le (u ^ 5 * x ^ 6 - u ^ 4 * x ^ 4 + u ^ 3 * x ^ 5 - u ^ 3 * x ^ 3) (u ^ 2 * x ^ 3),
      hsub (u ^ 5 * x ^ 6 - u ^ 4 * x ^ 4 + u ^ 3 * x ^ 5) (u ^ 3 * x ^ 3),
      abs_add_le (u ^ 5 * x ^ 6 - u ^ 4 * x ^ 4) (u ^ 3 * x ^ 5),
      hsub (u ^ 5 * x ^ 6) (u ^ 4 * x ^ 4)]
  · dsimp [N_mat]
    linarith [hmon 5 6, hmon 4 6, hux2, h1',
      abs_add_le (u ^ 5 * x ^ 6 - u ^ 4 * x ^ 6 - u * x ^ 2) 1,
      hsub (u ^ 5 * x ^ 6 - u ^ 4 * x ^ 6) (u * x ^ 2),
      hsub (u ^ 5 * x ^ 6) (u ^ 4 * x ^ 6)]
  · dsimp [N_mat]
    simp only [Matrix.cons_val_zero]
    have hneg1 : |-u ^ 4 * x ^ 3| = |u ^ 4 * x ^ 3| := by rw [neg_mul, abs_neg]
    linarith [hmon 4 3, hu2x, hu2', h1', hneg1,
      abs_add_le (-u ^ 4 * x ^ 3 + u ^ 2 * x - u ^ 2) 1,
      hsub (-u ^ 4 * x ^ 3 + u ^ 2 * x) (u ^ 2),
      abs_add_le (-u ^ 4 * x ^ 3) (u ^ 2 * x)]
  · dsimp [N_mat]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have hneg1 : |-u ^ 5 * x ^ 4| = |u ^ 5 * x ^ 4| := by rw [neg_mul, abs_neg]
    linarith [hmon 5 4, hmon 4 2, hu1', h1', hneg1,
      hsub (-u ^ 5 * x ^ 4 + u ^ 4 * x ^ 2 + u) 1,
      abs_add_le (-u ^ 5 * x ^ 4 + u ^ 4 * x ^ 2) u,
      abs_add_le (-u ^ 5 * x ^ 4) (u ^ 4 * x ^ 2)]
  · dsimp [N_mat]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hneg1 : |-u ^ 5 * x ^ 4| = |u ^ 5 * x ^ 4| := by rw [neg_mul, abs_neg]
    linarith [hmon 5 4, hmon 4 4, hmon 3 3, hu3x, hmon 2 3, hu2x, hux2, h1', hneg1,
      hsub (-u ^ 5 * x ^ 4 + u ^ 4 * x ^ 4 + u ^ 3 * x ^ 3 - u ^ 3 * x +
        u ^ 2 * x ^ 3 - u ^ 2 * x + u * x ^ 2) 1,
      abs_add_le (-u ^ 5 * x ^ 4 + u ^ 4 * x ^ 4 + u ^ 3 * x ^ 3 - u ^ 3 * x +
        u ^ 2 * x ^ 3 - u ^ 2 * x) (u * x ^ 2),
      hsub (-u ^ 5 * x ^ 4 + u ^ 4 * x ^ 4 + u ^ 3 * x ^ 3 - u ^ 3 * x + u ^ 2 * x ^ 3) (u ^ 2 * x),
      abs_add_le (-u ^ 5 * x ^ 4 + u ^ 4 * x ^ 4 + u ^ 3 * x ^ 3 - u ^ 3 * x) (u ^ 2 * x ^ 3),
      hsub (-u ^ 5 * x ^ 4 + u ^ 4 * x ^ 4 + u ^ 3 * x ^ 3) (u ^ 3 * x),
      abs_add_le (-u ^ 5 * x ^ 4 + u ^ 4 * x ^ 4) (u ^ 3 * x ^ 3),
      abs_add_le (-u ^ 5 * x ^ 4) (u ^ 4 * x ^ 4)]

private lemma N_sym_int_bound {K : ℕ} (hK : 1 ≤ K) (j : ℕ) (r c : Fin 6) :
    (N_sym_int K j r c).natAbs ≤ 288 * 3 ^ (12 * 2 ^ j + 10 * bSeq K j) := by
  have hsym_gen : ∀ (M : Matrix (Fin 3) (Fin 3) ℚ), (∀ a b, |M a b| ≤ 12) →
      ∀ r' c' : Fin 6, |sym2Mat M r' c'| ≤ 288 := by
    intro M hM r' c'
    have hprod : ∀ a b c d : Fin 3, |M a b * M c d| ≤ 288 := fun a b c d => by
      rw [abs_mul]; nlinarith [hM a b, hM c d, abs_nonneg (M a b), abs_nonneg (M c d)]
    have hsum2 : ∀ a b c d e f g h : Fin 3, |M a b * M c d + M e f * M g h| ≤ 288 :=
      fun a b c d e f g h => by
        have hp1 : |M a b * M c d| ≤ 144 := by
          rw [abs_mul]; nlinarith [hM a b, hM c d, abs_nonneg (M a b), abs_nonneg (M c d)]
        have hp2 : |M e f * M g h| ≤ 144 := by
          rw [abs_mul]; nlinarith [hM e f, hM g h, abs_nonneg (M e f), abs_nonneg (M g h)]
        exact le_trans (abs_add_le _ _) (by linarith)
    fin_cases c'
    · fin_cases r' <;> exact hprod _ _ _ _
    · fin_cases r' <;> exact hsum2 _ _ _ _ _ _ _ _
    · fin_cases r' <;> exact hsum2 _ _ _ _ _ _ _ _
    · fin_cases r' <;> exact hprod _ _ _ _
    · fin_cases r' <;> exact hsum2 _ _ _ _ _ _ _ _
    · fin_cases r' <;> exact hprod _ _ _ _
  have hsym : |N_sym (xPt j) (uPt K j) r c| ≤ 288 :=
    hsym_gen (N_mat (xPt j) (uPt K j))
      (N_mat_entry_bound (le_of_lt (xPt_pos j)) (le_of_lt (xPt_lt_one j))
        (le_of_lt (uPt_pos K j)) (le_of_lt (uPt_lt_one hK j))) r c
  have hspec := congrFun (congrFun (N_sym_int_spec K j) r) c
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom] at hspec
  have hq : |(N_sym_int K j r c : ℚ)| ≤ 288 * (3 : ℚ) ^ (12 * 2 ^ j + 10 * bSeq K j) := by
    rw [hspec, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ _)]
    nlinarith [(by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ (12 * 2 ^ j + 10 * bSeq K j))]
  have hnat : ((N_sym_int K j r c).natAbs : ℚ) ≤
      ((288 * 3 ^ (12 * 2 ^ j + 10 * bSeq K j) : ℕ) : ℚ) := by
    have habs : ((N_sym_int K j r c).natAbs : ℚ) = |(N_sym_int K j r c : ℚ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    simpa [Nat.cast_mul, Nat.cast_pow] using hq
  exact_mod_cast hnat

private lemma N_sym_int_det_ne_zero {K : ℕ} (_hK : 1 ≤ K) (j : ℕ) :
    ((N_sym_int K j).map (Int.castRingHom ℚ)).det ≠ 0 := by
  rw [N_sym_int_spec, Matrix.det_smul, Fintype.card_fin]
  have h3ne : ((3 : ℚ) ^ (12 * 2 ^ j + 10 * bSeq K j)) ^ 6 ≠ 0 := by positivity
  refine mul_ne_zero h3ne ?_
  intro h0
  have hmul : sym2Mat (M_num (xPt j) (uPt K j)) * N_sym (xPt j) (uPt K j) =
      ((uPt K j ^ 2 * xPt j * (xPt j ^ 2 - 1) * Q_poly (xPt j) (uPt K j)) ^ 2) •
        (1 : Matrix (Fin 6) (Fin 6) ℚ) := by
    unfold N_sym
    rw [← sym2Mat_mul, M_num_mul_N_mat, sym2Mat_smul_one]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  have hx0 : xPt j ≠ 0 := ne_of_gt (xPt_pos j)
  have hu0 : uPt K j ≠ 0 := ne_of_gt (uPt_pos K j)
  have hx1 : xPt j - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt (xPt_lt_one j))
  have hx2 : xPt j + 1 ≠ 0 := ne_of_gt (by linarith [xPt_pos j])
  have hxsq : xPt j ^ 2 - 1 ≠ 0 := by
    have : xPt j ^ 2 - 1 = (xPt j - 1) * (xPt j + 1) := by ring
    rw [this]; exact mul_ne_zero hx1 hx2
  have hQ : Q_poly (xPt j) (uPt K j) ≠ 0 := by
    unfold Q_poly
    have hux : uPt K j * xPt j + 1 ≠ 0 := ne_of_gt (by nlinarith [uPt_pos K j, xPt_pos j])
    have hpoly : 2 * uPt K j ^ 2 * xPt j ^ 3 + xPt j ^ 2 + 1 ≠ 0 := by
      have hu' := uPt_pos K j
      have hx' := xPt_pos j
      positivity
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu0) hx1) hx2) hux) hpoly
  have hne : ((uPt K j ^ 2 * xPt j * (xPt j ^ 2 - 1) * Q_poly (xPt j) (uPt K j)) ^ 2) ^ 6 ≠ 0 :=
    pow_ne_zero 6 (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu0) hx0) hxsq) hQ))
  exact hne hdet.symm

/-- Cumulative integer Mahler product `P_int K n = N_sym_int (n-1) * ... * N_sym_int 0`
and scalar product `Q_prod_int K n = ∏_{j<n} Q_sym_int K j`. -/
private def P_int (K : ℕ) : ℕ → Matrix (Fin 6) (Fin 6) ℤ
  | 0 => 1
  | n + 1 => N_sym_int K n * P_int K n

private def Q_prod_int (K : ℕ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => Q_sym_int K n * Q_prod_int K n

private lemma P_int_det_ne_zero {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    ((P_int K n).map (Int.castRingHom ℚ)).det ≠ 0 := by
  induction n with
  | zero =>
    simp [P_int]
  | succ n ih =>
    unfold P_int
    have hmap : (N_sym_int K n * P_int K n).map (Int.castRingHom ℚ) =
        (N_sym_int K n).map (Int.castRingHom ℚ) * (P_int K n).map (Int.castRingHom ℚ) := by
      simpa using map_mul (Int.castRingHom ℚ).mapMatrix (N_sym_int K n) (P_int K n)
    rw [hmap, Matrix.det_mul]
    exact mul_ne_zero (N_sym_int_det_ne_zero hK n) ih

private lemma Q_prod_int_dvd (K n : ℕ) :
    (2 : ℤ) ^ (4 * ∑ j ∈ Finset.range n, bSeq K j) ∣ Q_prod_int K n := by
  induction n with
  | zero => simp [Q_prod_int]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_add, Q_prod_int]
    rw [mul_comm (Q_sym_int K n)]
    exact mul_dvd_mul ih (Q_sym_int_dvd K n)

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma P_int_entry_bound {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (r c : Fin 6) :
    (P_int K n r c).natAbs ≤
      (6 * 288) ^ n *
        3 ^ (12 * (∑ j ∈ Finset.range n, 2 ^ j) + 10 * (∑ j ∈ Finset.range n, bSeq K j)) := by
  induction n generalizing r c with
  | zero =>
    simp only [P_int, pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, mul_one]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc]
  | succ n ih =>
    unfold P_int
    rw [Matrix.mul_apply]
    calc
      (∑ k : Fin 6, N_sym_int K n r k * P_int K n k c).natAbs
          ≤ ∑ k : Fin 6, (N_sym_int K n r k * P_int K n k c).natAbs :=
        natAbs_sum_le _ _
      _ ≤ ∑ _k : Fin 6, (288 * 3 ^ (12 * 2 ^ n + 10 * bSeq K n)) *
            ((6 * 288) ^ n *
              3 ^ (12 * (∑ j ∈ Finset.range n, 2 ^ j) + 10 * (∑ j ∈ Finset.range n, bSeq K j))) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (N_sym_int_bound hK n r k) (ih k c)
      _ = (6 * 288) ^ (n + 1) *
            3 ^ (12 * (∑ j ∈ Finset.range (n + 1), 2 ^ j) +
              10 * (∑ j ∈ Finset.range (n + 1), bSeq K j)) := by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul,
          Finset.sum_range_succ (fun j => 2 ^ j), Finset.sum_range_succ (fun j => bSeq K j)]
        have h3 : 3 ^ (12 * 2 ^ n + 10 * bSeq K n) *
            3 ^ (12 * (∑ j ∈ Finset.range n, 2 ^ j) + 10 * (∑ j ∈ Finset.range n, bSeq K j)) =
            3 ^ (12 * ((∑ j ∈ Finset.range n, 2 ^ j) + 2 ^ n) +
              10 * ((∑ j ∈ Finset.range n, bSeq K j) + bSeq K n)) := by
          rw [← pow_add]
          congr 1
          ring
        calc
          6 * (288 * 3 ^ (12 * 2 ^ n + 10 * bSeq K n) *
                ((6 * 288) ^ n *
                  3 ^ (12 * (∑ j ∈ Finset.range n, 2 ^ j) + 10 * (∑ j ∈ Finset.range n, bSeq K j))))
              = (6 * 288) * (6 * 288) ^ n *
                  (3 ^ (12 * 2 ^ n + 10 * bSeq K n) *
                    3 ^ (12 * (∑ j ∈ Finset.range n, 2 ^ j) + 10 * (∑ j ∈ Finset.range n, bSeq K j))) := by
                ring
          _ = (6 * 288) ^ (n + 1) *
                3 ^ (12 * ((∑ j ∈ Finset.range n, 2 ^ j) + 2 ^ n) +
                  10 * ((∑ j ∈ Finset.range n, bSeq K j) + bSeq K n)) := by
                rw [h3, pow_succ]
                ring

/-- Integer-cleared partial sums `Ψ₀^{(M)}(2/3, (2/3)^(2K))` and `Ψ₂^{(M)}(2/3, (2/3)^(2K))`
with common denominator `3 ^ (rsGapT K (2 * M))`. -/
def psi0Int (K M : ℕ) : ℤ :=
  ∑ k ∈ Finset.range M,
    if rsState (2 * k) = 0 then
      (2 : ℤ) ^ (rsS (2 * k) + 2 * K * k) *
        (3 : ℤ) ^ (rsGapT K (2 * M) - (rsS (2 * k) + 2 * K * k))
    else 0

def psi2Int (K M : ℕ) : ℤ :=
  ∑ k ∈ Finset.range M,
    if rsState (2 * k) = 2 then
      (2 : ℤ) ^ (rsS (2 * k) + 2 * K * k) *
        (3 : ℤ) ^ (rsGapT K (2 * M) - (rsS (2 * k) + 2 * K * k))
    else 0

private lemma rsS_mono : Monotone rsS := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [rsS_succ]
  omega

private lemma psi0Int_spec (K M : ℕ) :
    (psi0Int K M : ℚ) =
      (3 : ℚ) ^ (rsGapT K (2 * M)) * psi0Partial M (xPt 0) (uPt K 0) := by
  unfold psi0Int psi0Partial xPt uPt
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  split_ifs with h0
  · simp only [pow_one, bSeq_zero]
    rw [← pow_mul, div_pow, div_pow]
    have hle : rsS (2 * k) + 2 * K * k ≤ rsGapT K (2 * M) := by
      unfold rsGapT
      have hs : rsS (2 * k) ≤ rsS (2 * M) := rsS_mono (by omega)
      have hkm : 2 * K * k ≤ K * (2 * M) := by
        have : 2 * K * k = K * (2 * k) := by ring
        rw [this]
        exact Nat.mul_le_mul_left K (by omega)
      omega
    have h3a : (3 : ℚ) ^ (rsS (2 * k)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3b : (3 : ℚ) ^ (2 * K * k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3exp : (3 : ℚ) ^ (rsGapT K (2 * M)) =
        (3 : ℚ) ^ (rsGapT K (2 * M) - (rsS (2 * k) + 2 * K * k)) *
          (3 : ℚ) ^ (rsS (2 * k)) * (3 : ℚ) ^ (2 * K * k) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [h3exp, pow_add]
    field_simp [h3a, h3b]
  · simp

private lemma psi2Int_spec (K M : ℕ) :
    (psi2Int K M : ℚ) =
      (3 : ℚ) ^ (rsGapT K (2 * M)) * psi2Partial M (xPt 0) (uPt K 0) := by
  unfold psi2Int psi2Partial xPt uPt
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  split_ifs with h2
  · simp only [pow_one, bSeq_zero]
    rw [← pow_mul, div_pow, div_pow]
    have hle : rsS (2 * k) + 2 * K * k ≤ rsGapT K (2 * M) := by
      unfold rsGapT
      have hs : rsS (2 * k) ≤ rsS (2 * M) := rsS_mono (by omega)
      have hkm : 2 * K * k ≤ K * (2 * M) := by
        have : 2 * K * k = K * (2 * k) := by ring
        rw [this]
        exact Nat.mul_le_mul_left K (by omega)
      omega
    have h3a : (3 : ℚ) ^ (rsS (2 * k)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3b : (3 : ℚ) ^ (2 * K * k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3exp : (3 : ℚ) ^ (rsGapT K (2 * M)) =
        (3 : ℚ) ^ (rsGapT K (2 * M) - (rsS (2 * k) + 2 * K * k)) *
          (3 : ℚ) ^ (rsS (2 * k)) * (3 : ℚ) ^ (2 * K * k) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [h3exp, pow_add]
    field_simp [h3a, h3b]
  · simp

/-- Helper: any rational `q = num / 3 ^ E` with `2 ^ V ∣ num` is a `ℤ_{(2)}`-multiple of `2 ^ V`. -/
private def IsTwoAdicDiv (V : ℕ) (q : ℚ) : Prop :=
  ∃ (E : ℕ) (z : ℤ), q * (3 : ℚ) ^ E = ((2 : ℤ) ^ V * z : ℤ)

private lemma IsTwoAdicDiv.zero (V : ℕ) : IsTwoAdicDiv V 0 :=
  ⟨0, 0, by simp⟩

private lemma IsTwoAdicDiv.add {V : ℕ} {a b : ℚ} (ha : IsTwoAdicDiv V a) (hb : IsTwoAdicDiv V b) :
    IsTwoAdicDiv V (a + b) := by
  obtain ⟨Ea, za, hza⟩ := ha
  obtain ⟨Eb, zb, hzb⟩ := hb
  refine ⟨Ea + Eb, za * (3 : ℤ) ^ Eb + zb * (3 : ℤ) ^ Ea, ?_⟩
  rw [add_mul, pow_add]
  have h1 : a * ((3 : ℚ) ^ Ea * (3 : ℚ) ^ Eb) = (a * (3 : ℚ) ^ Ea) * (3 : ℚ) ^ Eb := by ring
  have h2 : b * ((3 : ℚ) ^ Ea * (3 : ℚ) ^ Eb) = (b * (3 : ℚ) ^ Eb) * (3 : ℚ) ^ Ea := by ring
  rw [h1, h2, hza, hzb]
  push_cast
  ring

private lemma IsTwoAdicDiv.sub {V : ℕ} {a b : ℚ} (ha : IsTwoAdicDiv V a) (hb : IsTwoAdicDiv V b) :
    IsTwoAdicDiv V (a - b) := by
  obtain ⟨Ea, za, hza⟩ := ha
  obtain ⟨Eb, zb, hzb⟩ := hb
  refine ⟨Ea + Eb, za * (3 : ℤ) ^ Eb - zb * (3 : ℤ) ^ Ea, ?_⟩
  rw [sub_mul, pow_add]
  have h1 : a * ((3 : ℚ) ^ Ea * (3 : ℚ) ^ Eb) = (a * (3 : ℚ) ^ Ea) * (3 : ℚ) ^ Eb := by ring
  have h2 : b * ((3 : ℚ) ^ Ea * (3 : ℚ) ^ Eb) = (b * (3 : ℚ) ^ Eb) * (3 : ℚ) ^ Ea := by ring
  rw [h1, h2, hza, hzb]
  push_cast
  ring

private lemma IsTwoAdicDiv.mul_int {V : ℕ} {a : ℚ} (c : ℤ) (ha : IsTwoAdicDiv V a) :
    IsTwoAdicDiv V ((c : ℚ) * a) := by
  obtain ⟨E, z, hz⟩ := ha
  refine ⟨E, c * z, ?_⟩
  rw [mul_assoc, hz]
  push_cast
  ring

private lemma IsTwoAdicDiv.mul_z2 {V : ℕ} {a b : ℚ}
    (ha : IsTwoAdicDiv 0 a) (hb : IsTwoAdicDiv V b) :
    IsTwoAdicDiv V (a * b) := by
  obtain ⟨Ea, za, hza⟩ := ha
  obtain ⟨Eb, zb, hzb⟩ := hb
  refine ⟨Ea + Eb, za * zb, ?_⟩
  rw [pow_add]
  have h1 : a * b * ((3 : ℚ) ^ Ea * (3 : ℚ) ^ Eb) = (a * (3 : ℚ) ^ Ea) * (b * (3 : ℚ) ^ Eb) := by ring
  rw [h1, hza, hzb]
  simp only [pow_zero, one_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

private lemma IsTwoAdicDiv.mul_add_val {Va Vb : ℕ} {a b : ℚ}
    (ha : IsTwoAdicDiv Va a) (hb : IsTwoAdicDiv Vb b) :
    IsTwoAdicDiv (Va + Vb) (a * b) := by
  obtain ⟨Ea, za, hza⟩ := ha
  obtain ⟨Eb, zb, hzb⟩ := hb
  refine ⟨Ea + Eb, za * zb, ?_⟩
  rw [pow_add]
  have h1 : a * b * ((3 : ℚ) ^ Ea * (3 : ℚ) ^ Eb) = (a * (3 : ℚ) ^ Ea) * (b * (3 : ℚ) ^ Eb) := by ring
  rw [h1, hza, hzb]
  push_cast
  rw [pow_add]
  ring

private lemma IsTwoAdicDiv.mono {V₁ V₂ : ℕ} (h : V₁ ≤ V₂) {a : ℚ} (ha : IsTwoAdicDiv V₂ a) :
    IsTwoAdicDiv V₁ a := by
  obtain ⟨E, z, hz⟩ := ha
  refine ⟨E, (2 : ℤ) ^ (V₂ - V₁) * z, ?_⟩
  rw [hz]
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

private lemma IsTwoAdicDiv.sum {ι : Type*} (s : Finset ι) (V : ℕ) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsTwoAdicDiv V (f i)) : IsTwoAdicDiv V (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsTwoAdicDiv.zero V
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma IsTwoAdicDiv.of_int (z : ℤ) : IsTwoAdicDiv 0 (z : ℚ) :=
  ⟨0, z, by simp⟩

private lemma IsTwoAdicDiv.of_two_thirds_pow (e : ℕ) : IsTwoAdicDiv e ((2 / 3 : ℚ) ^ e) := by
  refine ⟨e, 1, ?_⟩
  rw [div_pow]
  have h3 : (3 : ℚ) ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp [h3]

private lemma IsTwoAdicDiv.int_dvd {V : ℕ} {z : ℤ} (h : IsTwoAdicDiv V (z : ℚ)) :
    (2 : ℤ) ^ V ∣ z := by
  obtain ⟨E, w, hw⟩ := h
  have hint : z * (3 : ℤ) ^ E = (2 : ℤ) ^ V * w := by exact_mod_cast hw
  have hdvd : (2 : ℤ) ^ V ∣ z * (3 : ℤ) ^ E := ⟨w, hint⟩
  rw [mul_comm] at hdvd
  exact (int_isCoprime_two_pow_three_pow V E).dvd_of_dvd_mul_left hdvd

private lemma isTwoAdicDiv_psi0 (M K j : ℕ) :
    IsTwoAdicDiv 0 (psi0Partial M (xPt j) (uPt K j)) := by
  unfold psi0Partial xPt uPt
  refine IsTwoAdicDiv.sum _ 0 _ fun k _ => ?_
  split_ifs
  · rw [← pow_mul, ← pow_mul, ← pow_add]
    exact (IsTwoAdicDiv.of_two_thirds_pow _).mono (Nat.zero_le _)
  · exact IsTwoAdicDiv.zero 0

private lemma isTwoAdicDiv_psi2 (M K j : ℕ) :
    IsTwoAdicDiv 0 (psi2Partial M (xPt j) (uPt K j)) := by
  unfold psi2Partial xPt uPt
  refine IsTwoAdicDiv.sum _ 0 _ fun k _ => ?_
  split_ifs
  · rw [← pow_mul, ← pow_mul, ← pow_add]
    exact (IsTwoAdicDiv.of_two_thirds_pow _).mono (Nat.zero_le _)
  · exact IsTwoAdicDiv.zero 0

private lemma isTwoAdicDiv_psiVec (M K j : ℕ) (i : Fin 3) :
    IsTwoAdicDiv 0 (psiVec M (xPt j) (uPt K j) i) := by
  fin_cases i
  · exact IsTwoAdicDiv.of_int 1
  · exact isTwoAdicDiv_psi0 M K j
  · exact isTwoAdicDiv_psi2 M K j

private lemma isTwoAdicDiv_errVec (K j : ℕ) (i : Fin 3) :
    IsTwoAdicDiv 0 (errVec (xPt j) (uPt K j) i) := by
  have hx : IsTwoAdicDiv 0 (xPt j) := (IsTwoAdicDiv.of_two_thirds_pow _).mono (Nat.zero_le _)
  have hu : IsTwoAdicDiv 0 (uPt K j) := (IsTwoAdicDiv.of_two_thirds_pow _).mono (Nat.zero_le _)
  have hpow : ∀ (a : ℚ), IsTwoAdicDiv 0 a → ∀ m : ℕ, IsTwoAdicDiv 0 (a ^ m) := by
    intro a ha m
    induction m with
    | zero => simpa using IsTwoAdicDiv.of_int 1
    | succ m ih => rw [pow_succ]; exact ih.mul_z2 ha
  fin_cases i
  · exact IsTwoAdicDiv.zero 0
  · dsimp [errVec]
    exact (((hpow _ hu 4).mul_z2 (hpow _ hx 5)).add ((hpow _ hu 2).mul_z2 (hpow _ hx 4))).sub
      ((hpow _ hu 2).mul_z2 (hpow _ hx 3)) |>.sub (IsTwoAdicDiv.of_int 1)
  · dsimp [errVec]
    have hneg : IsTwoAdicDiv 0 (-uPt K j ^ 4 * xPt j ^ 3) := by
      simpa [neg_mul] using IsTwoAdicDiv.mul_int (-1) ((hpow _ hu 4).mul_z2 (hpow _ hx 3))
    simpa using ((hneg.add ((hpow _ hu 2).mul_z2 hx)).sub (hpow _ hu 2)).add (IsTwoAdicDiv.of_int 1)

/-- Single-step `Sym²` Mahler 2-adic congruence at step `j` with valuation `≥ 4 * M * b_j`. -/
private lemma N_sym_int_step_congr {K M : ℕ} (_hK : 1 ≤ K) (hM : 1 ≤ M) (j : ℕ) (i : Fin 6) :
    IsTwoAdicDiv (4 * M * bSeq K j)
      (((N_sym_int K j).map (Int.castRingHom ℚ) *ᵥ sym2Vec (psiVec (4 * M) (xPt j) (uPt K j))) i -
        (Q_sym_int K j : ℚ) * sym2Vec (psiVec M (xPt (j + 1)) (uPt K (j + 1))) i) := by
  have hx : xPt j ≠ 0 := ne_of_gt (xPt_pos j)
  have hx1 : xPt j ^ 2 - 1 ≠ 0 := by
    have h1 : xPt j - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt (xPt_lt_one j))
    have h2 : xPt j + 1 ≠ 0 := ne_of_gt (by linarith [xPt_pos j])
    have : xPt j ^ 2 - 1 = (xPt j - 1) * (xPt j + 1) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  have hu : uPt K j ≠ 0 := ne_of_gt (uPt_pos K j)
  have hstep := N_mat_mul_psiVec_4M hM hx hx1 hu
  rw [← uPt_succ K j, ← xPt_succ j] at hstep
  have hsym := congrArg sym2Vec hstep
  rw [← sym2Mat_mulVec] at hsym
  -- Clear 3 ^ (12 * 2^j + 10 * b_j)
  rw [N_sym_int_spec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Q_sym_int_spec]
  have hsub : (3 : ℚ) ^ (12 * 2 ^ j + 10 * bSeq K j) *
        (N_sym (xPt j) (uPt K j) *ᵥ sym2Vec (psiVec (4 * M) (xPt j) (uPt K j))) i -
      (3 : ℚ) ^ (12 * 2 ^ j + 10 * bSeq K j) * Q_sym (xPt j) (uPt K j) *
        sym2Vec (psiVec M (xPt (j + 1)) (uPt K (j + 1))) i =
      (3 : ℚ) ^ (12 * 2 ^ j + 10 * bSeq K j) *
        ((N_sym (xPt j) (uPt K j) *ᵥ sym2Vec (psiVec (4 * M) (xPt j) (uPt K j))) i -
          Q_sym (xPt j) (uPt K j) * sym2Vec (psiVec M (xPt (j + 1)) (uPt K (j + 1))) i) := by ring
  rw [hsub]
  have h3cast : (3 : ℚ) ^ (12 * 2 ^ j + 10 * bSeq K j) = (((3 : ℤ) ^ (12 * 2 ^ j + 10 * bSeq K j) : ℤ) : ℚ) := by
    push_cast; rfl
  rw [h3cast]
  refine IsTwoAdicDiv.mul_int ((3 : ℤ) ^ (12 * 2 ^ j + 10 * bSeq K j)) ?_
  unfold N_sym Q_sym
  rw [hsym]
  -- Let a = Q_poly • psiVec M, b = scalar • errVec. Then sym2Vec (a + b) - Q_poly^2 • sym2Vec (psiVec M)
  -- is a sum of products containing b!
  let s_err : ℚ := xPt j ^ (2 * rsS (2 * M) + 2 * M) * uPt K j ^ (4 * M)
  have hs_err : IsTwoAdicDiv (4 * M * bSeq K j) s_err := by
    dsimp only [s_err, xPt, uPt]
    rw [← pow_mul, ← pow_mul]
    have h1 := (IsTwoAdicDiv.of_two_thirds_pow (2 ^ j * (2 * rsS (2 * M) + 2 * M))).mono (Nat.zero_le _)
    have h2 : IsTwoAdicDiv (4 * M * bSeq K j) ((2 / 3 : ℚ) ^ (bSeq K j * (4 * M))) := by
      rw [Nat.mul_comm (bSeq K j) (4 * M)]
      exact IsTwoAdicDiv.of_two_thirds_pow (4 * M * bSeq K j)
    exact h1.mul_z2 h2
  have hQ_z2 : IsTwoAdicDiv 0 (Q_poly (xPt j) (uPt K j)) := by
    have h := Q_poly_int_spec K j
    refine ⟨6 * 2 ^ j + 5 * bSeq K j, Q_poly_int K j, ?_⟩
    rw [mul_comm, ← h]; simp
  have ha_z2 : ∀ r : Fin 3, IsTwoAdicDiv 0 ((Q_poly (xPt j) (uPt K j) • psiVec M (xPt (j + 1)) (uPt K (j + 1))) r) :=
    fun r => hQ_z2.mul_z2 (isTwoAdicDiv_psiVec M K (j + 1) r)
  have hb_div : ∀ r : Fin 3, IsTwoAdicDiv (4 * M * bSeq K j) ((s_err • errVec (xPt j) (uPt K j)) r) :=
    fun r => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_comm s_err]
      exact (isTwoAdicDiv_errVec K j r).mul_z2 hs_err
  have hquad : ∀ (a₁ a₂ b₁ b₂ : ℚ),
      IsTwoAdicDiv 0 a₁ → IsTwoAdicDiv 0 a₂ →
      IsTwoAdicDiv (4 * M * bSeq K j) b₁ → IsTwoAdicDiv (4 * M * bSeq K j) b₂ →
      IsTwoAdicDiv (4 * M * bSeq K j) ((a₁ + b₁) * (a₂ + b₂) - a₁ * a₂) := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂
    have heq : (a₁ + b₁) * (a₂ + b₂) - a₁ * a₂ = a₁ * b₂ + (a₂ * b₁ + b₁ * b₂) := by ring
    rw [heq]
    exact (ha₁.mul_z2 hb₂).add ((ha₂.mul_z2 hb₁).add ((hb₁.mono (Nat.zero_le _)).mul_z2 hb₂))
  have hpair : ∀ p q : Fin 3,
      IsTwoAdicDiv (4 * M * bSeq K j)
        ((Q_poly (xPt j) (uPt K j) * psiVec M (xPt (j + 1)) (uPt K (j + 1)) p +
            s_err * errVec (xPt j) (uPt K j) p) *
         (Q_poly (xPt j) (uPt K j) * psiVec M (xPt (j + 1)) (uPt K (j + 1)) q +
            s_err * errVec (xPt j) (uPt K j) q) -
          Q_poly (xPt j) (uPt K j) ^ 2 *
            (psiVec M (xPt (j + 1)) (uPt K (j + 1)) p *
             psiVec M (xPt (j + 1)) (uPt K (j + 1)) q)) := by
    intro p q
    have heq : Q_poly (xPt j) (uPt K j) ^ 2 *
        (psiVec M (xPt (j + 1)) (uPt K (j + 1)) p * psiVec M (xPt (j + 1)) (uPt K (j + 1)) q) =
        (Q_poly (xPt j) (uPt K j) * psiVec M (xPt (j + 1)) (uPt K (j + 1)) p) *
        (Q_poly (xPt j) (uPt K j) * psiVec M (xPt (j + 1)) (uPt K (j + 1)) q) := by ring
    rw [heq]
    exact hquad _ _ _ _ (ha_z2 p) (ha_z2 q) (hb_div p) (hb_div q)
  fin_cases i
  · exact hpair 0 0
  · exact hpair 0 1
  · exact hpair 0 2
  · exact hpair 1 1
  · exact hpair 1 2
  · exact hpair 2 2

/-- Multi-step `Sym²` Mahler 2-adic congruence after `n` iterations (valuation `≥ 4 * M`). -/
private lemma P_int_mulVec_congr {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (n : ℕ) (i : Fin 6) :
    IsTwoAdicDiv (4 * M)
      (((P_int K n).map (Int.castRingHom ℚ) *ᵥ sym2Vec (psiVec (4 ^ n * M) (xPt 0) (uPt K 0))) i -
        (Q_prod_int K n : ℚ) * sym2Vec (psiVec M (xPt n) (uPt K n)) i) := by
  induction n generalizing M i with
  | zero =>
    simp [P_int, Q_prod_int]
    exact IsTwoAdicDiv.zero _
  | succ n ih =>
    have h4M : 1 ≤ 4 * M := by omega
    have hpow4 : 4 ^ (n + 1) * M = 4 ^ n * (4 * M) := by rw [pow_succ]; ring
    rw [hpow4]
    unfold P_int Q_prod_int
    have hmap : (N_sym_int K n * P_int K n).map (Int.castRingHom ℚ) =
        (N_sym_int K n).map (Int.castRingHom ℚ) * (P_int K n).map (Int.castRingHom ℚ) := by
      simpa using map_mul (Int.castRingHom ℚ).mapMatrix (N_sym_int K n) (P_int K n)
    rw [hmap, ← Matrix.mulVec_mulVec]
    let v0 := sym2Vec (psiVec (4 ^ n * (4 * M)) (xPt 0) (uPt K 0))
    let vn := sym2Vec (psiVec (4 * M) (xPt n) (uPt K n))
    let vn1 := sym2Vec (psiVec M (xPt (n + 1)) (uPt K (n + 1)))
    have hsplit :
        (((N_sym_int K n).map (Int.castRingHom ℚ) *ᵥ ((P_int K n).map (Int.castRingHom ℚ) *ᵥ v0)) i -
          ((Q_sym_int K n * Q_prod_int K n : ℤ) : ℚ) * vn1 i) =
        (((N_sym_int K n).map (Int.castRingHom ℚ) *ᵥ
            ((P_int K n).map (Int.castRingHom ℚ) *ᵥ v0 - (Q_prod_int K n : ℚ) • vn)) i) +
        (Q_prod_int K n : ℚ) *
          (((N_sym_int K n).map (Int.castRingHom ℚ) *ᵥ vn) i - (Q_sym_int K n : ℚ) * vn1 i) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
      ring
    rw [hsplit]
    refine IsTwoAdicDiv.add ?_ ?_
    · simp only [Matrix.mulVec, dotProduct]
      refine IsTwoAdicDiv.sum _ _ _ fun k _ => ?_
      have hih := (ih h4M k).mono (by omega : 4 * M ≤ 4 * (4 * M))
      exact IsTwoAdicDiv.mul_int (N_sym_int K n i k) hih
    · have hstep := N_sym_int_step_congr hK hM n i
      have hbn_ge1 : 1 ≤ bSeq K n := by
        have := bSeq_ge_two_mul_four_pow hK n
        have : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
        omega
      have hle : 4 * M ≤ 4 * M * bSeq K n := Nat.le_mul_of_pos_right _ hbn_ge1
      exact IsTwoAdicDiv.mul_int (Q_prod_int K n) (hstep.mono hle)

set_option maxRecDepth 2000 in
/-- Hermite–Padé vanishing: for `M ≥ 72`, `A_int K n *ᵥ sym2Vec (psiVec M (x_n, u_n))` is
2-adically divisible by `2 ^ (72 * b_n)`. -/
private lemma A_int_mulVec_sym2_div {K M : ℕ} (_hK : 1 ≤ K) (hM : 72 ≤ M) (n : ℕ) (j : Fin 6) :
    IsTwoAdicDiv (72 * bSeq K n)
      (((A_int K n).map (Int.castRingHom ℚ) *ᵥ sym2Vec (psiVec M (xPt n) (uPt K n))) j) := by
  have hmat : ∀ i : Fin 6, ((A_int K n).map (Int.castRingHom ℚ)) j i =
      (3 : ℚ) ^ (D_x * 2 ^ n + 12 * bSeq K n) * A_eval j i (xPt n) (uPt K n) := fun i => by
    simp [A_int_spec]
  have hmul_eq : ((A_int K n).map (Int.castRingHom ℚ) *ᵥ sym2Vec (psiVec M (xPt n) (uPt K n))) j =
      (3 : ℚ) ^ (D_x * 2 ^ n + 12 * bSeq K n) *
        ∑ i : Fin 6, A_eval j i (xPt n) (uPt K n) * sym2Vec (psiVec M (xPt n) (uPt K n)) i := by
    simp only [Matrix.mulVec, dotProduct, hmat, mul_assoc, ← Finset.mul_sum]
  rw [hmul_eq]
  have h3cast : (3 : ℚ) ^ (D_x * 2 ^ n + 12 * bSeq K n) = (((3 : ℤ) ^ (D_x * 2 ^ n + 12 * bSeq K n) : ℤ) : ℚ) := by
    push_cast; rfl
  rw [h3cast]
  refine IsTwoAdicDiv.mul_int ((3 : ℤ) ^ (D_x * 2 ^ n + 12 * bSeq K n)) ?_
  -- Express sym2Vec (psiVec M x u) i as ∑ k < 72, vPoly i k (x) * u^k + tail_i where tail_i has 2^(72 * b_n)
  have hsym_split : ∀ i : Fin 6,
      IsTwoAdicDiv (72 * bSeq K n)
        (sym2Vec (psiVec M (xPt n) (uPt K n)) i -
          ∑ k ∈ Finset.range 72,
            Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly i k) * uPt K n ^ k) := by
    intro i
    have h1 : ∀ k < M, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly1 k) =
        if rsState (2 * k) = 0 then xPt n ^ (rsS (2 * k)) else 0 := fun k _ => by
      unfold vPoly1; split_ifs <;> simp
    have h2 : ∀ k < M, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly2 k) =
        if rsState (2 * k) = 2 then xPt n ^ (rsS (2 * k)) else 0 := fun k _ => by
      unfold vPoly2; split_ifs <;> simp
    have hu_div : ∀ k ≥ 72, IsTwoAdicDiv (72 * bSeq K n) (uPt K n ^ k) := fun k hk => by
      unfold uPt
      rw [← pow_mul]
      have hle : 72 * bSeq K n ≤ bSeq K n * k := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hk
      exact (IsTwoAdicDiv.of_two_thirds_pow _).mono hle
    have hx_z2 : ∀ e : ℕ, IsTwoAdicDiv 0 (xPt n ^ e) := fun e => by
      unfold xPt; rw [← pow_mul]; exact (IsTwoAdicDiv.of_two_thirds_pow _).mono (Nat.zero_le _)
    have hprod_split : ∀ (f g : ℕ → Polynomial ℤ),
        (∀ a < M, IsTwoAdicDiv 0 (Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (f a))) →
        (∀ b < M, IsTwoAdicDiv 0 (Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (g b))) →
        IsTwoAdicDiv (72 * bSeq K n)
          ((∑ a ∈ Finset.range M, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (f a) * uPt K n ^ a) *
           (∑ b ∈ Finset.range M, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (g b) * uPt K n ^ b) -
           ∑ k ∈ Finset.range 72,
             (∑ a ∈ Finset.range (k + 1),
               Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (f a) *
               Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (g (k - a))) * uPt K n ^ k) := by
      intro f g hf hg
      let F := fun a => Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (f a)
      let G := fun b => Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (g b)
      have hsum_mul : (∑ a ∈ Finset.range M, F a * uPt K n ^ a) *
          (∑ b ∈ Finset.range M, G b * uPt K n ^ b) =
          ∑ p ∈ Finset.range M ×ˢ Finset.range M, F p.1 * G p.2 * uPt K n ^ (p.1 + p.2) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [pow_add]; ring
      rw [hsum_mul]
      let S_all := Finset.range M ×ˢ Finset.range M
      let S_lo := S_all.filter (fun p => p.1 + p.2 < 72)
      let S_hi := S_all.filter (fun p => ¬ (p.1 + p.2 < 72))
      have hpart : ∑ p ∈ S_all, F p.1 * G p.2 * uPt K n ^ (p.1 + p.2) =
          (∑ p ∈ S_lo, F p.1 * G p.2 * uPt K n ^ (p.1 + p.2)) +
          (∑ p ∈ S_hi, F p.1 * G p.2 * uPt K n ^ (p.1 + p.2)) :=
        (Finset.sum_filter_add_sum_filter_not S_all (fun p => p.1 + p.2 < 72) _).symm
      have hlo_eq : ∑ p ∈ S_lo, F p.1 * G p.2 * uPt K n ^ (p.1 + p.2) =
          ∑ k ∈ Finset.range 72, (∑ a ∈ Finset.range (k + 1), F a * G (k - a)) * uPt K n ^ k := by
        have hfib : ∑ k ∈ Finset.range 72, ∑ p ∈ S_lo.filter (fun p => p.1 + p.2 = k),
            F p.1 * G p.2 * uPt K n ^ (p.1 + p.2) =
            ∑ p ∈ S_lo, F p.1 * G p.2 * uPt K n ^ (p.1 + p.2) := by
          refine Finset.sum_fiberwise_of_maps_to ?_ _
          intro p hp
          simp only [S_lo, Finset.mem_filter] at hp
          exact Finset.mem_range.mpr hp.2
        rw [← hfib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [Finset.sum_mul]
        refine Finset.sum_nbij' (fun p => p.1) (fun a => (a, k - a)) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter] at hp
          exact Finset.mem_range.mpr (by omega)
        · intro a ha
          rw [Finset.mem_range] at ha
          simp only [S_lo, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · intro p hp
          simp only [Finset.mem_filter] at hp
          exact Prod.ext rfl (by dsimp; omega)
        · intro a _; rfl
        · intro p hp
          simp only [Finset.mem_filter] at hp
          have hsub : k - p.1 = p.2 := by omega
          rw [hp.2, hsub]
      rw [hpart, hlo_eq, add_sub_cancel_left]
      refine IsTwoAdicDiv.sum _ _ _ fun p hp => ?_
      simp only [S_hi, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ((hf p.1 hp.1.1).mul_z2 (hg p.2 hp.1.2)).mul_z2 (hu_div (p.1 + p.2) (by omega))
    have hv1_z2 : ∀ a < M, IsTwoAdicDiv 0 (Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly1 a)) :=
      fun a ha => by rw [h1 a ha]; split_ifs; exact hx_z2 _; exact IsTwoAdicDiv.zero 0
    have hv2_z2 : ∀ a < M, IsTwoAdicDiv 0 (Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly2 a)) :=
      fun a ha => by rw [h2 a ha]; split_ifs; exact hx_z2 _; exact IsTwoAdicDiv.zero 0
    have hpsi0_eq : psi0Partial M (xPt n) (uPt K n) =
        ∑ k ∈ Finset.range M, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly1 k) * uPt K n ^ k := by
      unfold psi0Partial
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [h1 k (Finset.mem_range.mp hk)]
      split_ifs <;> simp
    have hpsi2_eq : psi2Partial M (xPt n) (uPt K n) =
        ∑ k ∈ Finset.range M, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly2 k) * uPt K n ^ k := by
      unfold psi2Partial
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [h2 k (Finset.mem_range.mp hk)]
      split_ifs <;> simp
    have hlin_split : ∀ (f : ℕ → Polynomial ℤ),
        (∀ k < M, IsTwoAdicDiv 0 (Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (f k))) →
        IsTwoAdicDiv (72 * bSeq K n)
          ((∑ k ∈ Finset.range M, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (f k) * uPt K n ^ k) -
           (∑ k ∈ Finset.range 72, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (f k) * uPt K n ^ k)) := by
      intro f hf
      have hsplit : Finset.range M = Finset.range 72 ∪ Finset.Ico 72 M := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 72) (Finset.Ico 72 M) := by
        rw [Finset.disjoint_left]; intro k ha hb
        simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega
      rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
      refine IsTwoAdicDiv.sum _ _ _ fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      exact (hf k hk.2).mul_z2 (hu_div k hk.1)
    fin_cases i
    · have h0 : ∑ k ∈ Finset.range 72,
          Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly 0 k) * uPt K n ^ k = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [vPoly]
        · intro k _ hk0; simp [vPoly, hk0]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      change IsTwoAdicDiv (72 * bSeq K n)
        (1 * 1 - ∑ k ∈ Finset.range 72, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly 0 k) * uPt K n ^ k)
      rw [h0, mul_one, sub_self]
      exact IsTwoAdicDiv.zero _
    · change IsTwoAdicDiv (72 * bSeq K n)
        (1 * psi0Partial M (xPt n) (uPt K n) -
          ∑ k ∈ Finset.range 72, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly1 k) * uPt K n ^ k)
      rw [one_mul, hpsi0_eq]
      exact hlin_split vPoly1 hv1_z2
    · change IsTwoAdicDiv (72 * bSeq K n)
        (1 * psi2Partial M (xPt n) (uPt K n) -
          ∑ k ∈ Finset.range 72, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly2 k) * uPt K n ^ k)
      rw [one_mul, hpsi2_eq]
      exact hlin_split vPoly2 hv2_z2
    · change IsTwoAdicDiv (72 * bSeq K n)
        (psi0Partial M (xPt n) (uPt K n) * psi0Partial M (xPt n) (uPt K n) -
          ∑ k ∈ Finset.range 72, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n)
            (∑ a ∈ Finset.range (k + 1), vPoly1 a * vPoly1 (k - a)) * uPt K n ^ k)
      rw [hpsi0_eq]
      have h := hprod_split vPoly1 vPoly1 hv1_z2 hv1_z2
      simpa only [← Polynomial.coe_eval₂RingHom, map_sum, map_mul] using h
    · change IsTwoAdicDiv (72 * bSeq K n)
        (psi0Partial M (xPt n) (uPt K n) * psi2Partial M (xPt n) (uPt K n) -
          ∑ k ∈ Finset.range 72, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n)
            (∑ a ∈ Finset.range (k + 1), vPoly1 a * vPoly2 (k - a)) * uPt K n ^ k)
      rw [hpsi0_eq, hpsi2_eq]
      have h := hprod_split vPoly1 vPoly2 hv1_z2 hv2_z2
      simpa only [← Polynomial.coe_eval₂RingHom, map_sum, map_mul] using h
    · change IsTwoAdicDiv (72 * bSeq K n)
        (psi2Partial M (xPt n) (uPt K n) * psi2Partial M (xPt n) (uPt K n) -
          ∑ k ∈ Finset.range 72, Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n)
            (∑ a ∈ Finset.range (k + 1), vPoly2 a * vPoly2 (k - a)) * uPt K n ^ k)
      rw [hpsi2_eq]
      have h := hprod_split vPoly2 vPoly2 hv2_z2 hv2_z2
      simpa only [← Polynomial.coe_eval₂RingHom, map_sum, map_mul] using h
  -- Split ∑ i, A_eval j i * sym2_i into (∑ i, A_eval j i * (sym2_i - trunc_i)) + (∑ i, A_eval j i * trunc_i)
  have hAeval_z2 : ∀ i : Fin 6, IsTwoAdicDiv 0 (A_eval j i (xPt n) (uPt K n)) := fun i => by
    refine ⟨D_x * 2 ^ n + 12 * bSeq K n, A_int K n j i, ?_⟩
    rw [mul_comm, ← A_int_spec]
    simp
  have hdecomp : ∑ i : Fin 6, A_eval j i (xPt n) (uPt K n) * sym2Vec (psiVec M (xPt n) (uPt K n)) i =
      (∑ i : Fin 6, A_eval j i (xPt n) (uPt K n) *
        (sym2Vec (psiVec M (xPt n) (uPt K n)) i -
          ∑ k ∈ Finset.range 72,
            Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly i k) * uPt K n ^ k)) +
      (∑ i : Fin 6, A_eval j i (xPt n) (uPt K n) *
        ∑ k ∈ Finset.range 72,
          Polynomial.eval₂ (Int.castRingHom ℚ) (xPt n) (vPoly i k) * uPt K n ^ k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdecomp]
  refine IsTwoAdicDiv.add ?_ ?_
  · refine IsTwoAdicDiv.sum _ _ _ fun i _ => (hAeval_z2 i).mul_z2 (hsym_split i)
  · -- Expand the double sum over (i : Fin 6, d : Fin 13, k : Fin 72); terms with d + k < 72 vanish!
    let ev : Polynomial ℤ →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) (xPt n)
    have hpoly_z2 : ∀ p : Polynomial ℤ, IsTwoAdicDiv 0 (ev p) := fun p => by
      rw [show ev p = ∑ m ∈ Finset.range (p.natDegree + 1), (p.coeff m : ℚ) * xPt n ^ m by
        simp [ev, Polynomial.eval₂_eq_sum_range]]
      refine IsTwoAdicDiv.sum _ 0 _ fun m _ => ?_
      refine IsTwoAdicDiv.mul_int (p.coeff m) ?_
      unfold xPt; rw [← pow_mul]; exact (IsTwoAdicDiv.of_two_thirds_pow _).mono (Nat.zero_le _)
    have hdouble : ∑ i : Fin 6, A_eval j i (xPt n) (uPt K n) *
        ∑ k ∈ Finset.range 72, ev (vPoly i k) * uPt K n ^ k =
        ∑ t ∈ (Finset.univ : Finset (Fin 6 × Fin 13)) ×ˢ Finset.range 72,
          ev (A_coeff j t.1.1 t.1.2) * ev (vPoly t.1.1 t.2) * uPt K n ^ (t.1.2.1 + t.2) := by
      unfold A_eval
      have h1 : ∀ i : Fin 6,
          (∑ d : Fin 13, Polynomial.eval (xPt n) (Polynomial.map (Int.castRingHom ℚ) (A_coeff j i d)) *
            uPt K n ^ d.1) *
          (∑ k ∈ Finset.range 72, ev (vPoly i k) * uPt K n ^ k) =
          ∑ d : Fin 13, ∑ k ∈ Finset.range 72,
            ev (A_coeff j i d) * ev (vPoly i k) * uPt K n ^ (d.1 + k) := by
        intro i
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hev : Polynomial.eval (xPt n) (Polynomial.map (Int.castRingHom ℚ) (A_coeff j i d)) =
            ev (A_coeff j i d) := by simp [ev, Polynomial.eval_map]
        rw [hev, pow_add]; ring
      rw [Finset.sum_congr rfl fun i _ => h1 i]
      rw [← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ]
    change IsTwoAdicDiv (72 * bSeq K n)
      (∑ i : Fin 6, A_eval j i (xPt n) (uPt K n) * ∑ k ∈ Finset.range 72, ev (vPoly i k) * uPt K n ^ k)
    rw [hdouble]
    let T_all := (Finset.univ : Finset (Fin 6 × Fin 13)) ×ˢ Finset.range 72
    let T_lo := T_all.filter (fun t => t.1.2.1 + t.2 < 72)
    let T_hi := T_all.filter (fun t => ¬ (t.1.2.1 + t.2 < 72))
    have hpart : ∑ t ∈ T_all, ev (A_coeff j t.1.1 t.1.2) * ev (vPoly t.1.1 t.2) * uPt K n ^ (t.1.2.1 + t.2) =
        (∑ t ∈ T_lo, ev (A_coeff j t.1.1 t.1.2) * ev (vPoly t.1.1 t.2) * uPt K n ^ (t.1.2.1 + t.2)) +
        (∑ t ∈ T_hi, ev (A_coeff j t.1.1 t.1.2) * ev (vPoly t.1.1 t.2) * uPt K n ^ (t.1.2.1 + t.2)) :=
      (Finset.sum_filter_add_sum_filter_not T_all (fun t => t.1.2.1 + t.2 < 72) _).symm
    have hlo_zero : ∑ t ∈ T_lo,
        ev (A_coeff j t.1.1 t.1.2) * ev (vPoly t.1.1 t.2) * uPt K n ^ (t.1.2.1 + t.2) = 0 := by
      have hfib : ∑ r : Fin 72, ∑ t ∈ T_lo.filter (fun t => t.1.2.1 + t.2 = r.1),
          ev (A_coeff j t.1.1 t.1.2) * ev (vPoly t.1.1 t.2) * uPt K n ^ (t.1.2.1 + t.2) =
          ∑ t ∈ T_lo, ev (A_coeff j t.1.1 t.1.2) * ev (vPoly t.1.1 t.2) * uPt K n ^ (t.1.2.1 + t.2) := by
        have h1 := Finset.sum_fiberwise_of_maps_to (s := T_lo) (t := Finset.range 72)
          (g := fun t => t.1.2.1 + t.2)
          (fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
          (fun t => ev (A_coeff j t.1.1 t.1.2) * ev (vPoly t.1.1 t.2) * uPt K n ^ (t.1.2.1 + t.2))
        rw [← h1]
        exact Fin.sum_univ_eq_sum_range (fun r : ℕ => ∑ t ∈ T_lo.filter (fun t => t.1.2.1 + t.2 = r),
          ev (A_coeff j t.1.1 t.1.2) * ev (vPoly t.1.1 t.2) * uPt K n ^ (t.1.2.1 + t.2)) 72
      rw [← hfib]
      refine Finset.sum_eq_zero fun r _ => ?_
      -- Fiber at r equals ev ((H_mat *ᵥ w_poly j) r) * uPt K n ^ r.1 = 0!
      have hHw : ev ((H_mat *ᵥ w_poly j) r) = 0 := by
        rw [H_mat_mulVec_w_poly j]; simp
      have hfib_eq : ∑ t ∈ T_lo.filter (fun t => t.1.2.1 + t.2 = r.1),
          ev (A_coeff j t.1.1 t.1.2) * ev (vPoly t.1.1 t.2) * uPt K n ^ (t.1.2.1 + t.2) =
          ev ((H_mat *ᵥ w_poly j) r) * uPt K n ^ r.1 := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
        -- Rewrite ∑ c : Fin 78 as ∑ p : Fin 6 × Fin 13
        have h78 : ∑ c : Fin 78, ev (H_mat r c) * ev (w_poly j c) * uPt K n ^ r.1 =
            ∑ p : Fin 6 × Fin 13,
              (if p.2.1 ≤ r.1 then ev (vPoly p.1 (r.1 - p.2.1)) * ev (A_coeff j p.1 p.2) * uPt K n ^ r.1 else 0) := by
          refine Finset.sum_nbij'
            (fun c => (⟨c.1 / 13, by omega⟩, ⟨c.1 % 13, Nat.mod_lt _ (by omega)⟩))
            (fun p => ⟨p.1.1 * 13 + p.2.1, by omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _; exact Finset.mem_univ _
          · intro c _; ext; dsimp; omega
          · intro p _; ext <;> dsimp <;> omega
          · intro c _
            dsimp only [H_mat, A_coeff]
            have hdiv_mod : c.1 / 13 * 13 + c.1 % 13 = c.1 := by omega
            have hc_eq : (⟨c.1 / 13 * 13 + c.1 % 13, by omega⟩ : Fin 78) = c := Fin.ext hdiv_mod
            split_ifs with hd
            · rw [hc_eq]
            · simp
        rw [h78, ← Finset.sum_filter]
        refine Finset.sum_nbij' (fun t => t.1) (fun p => (p, r.1 - p.2.1)) ?_ ?_ ?_ ?_ ?_
        · intro t ht
          simp only [T_lo, T_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            Finset.mem_range, true_and] at ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [T_lo, T_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            Finset.mem_range, true_and]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro t ht
          simp only [Finset.mem_filter] at ht
          exact Prod.ext rfl (by dsimp; omega)
        · intro p _; rfl
        · intro t ht
          simp only [Finset.mem_filter] at ht
          have hsub : r.1 - t.1.2.1 = t.2 := by omega
          rw [ht.2, hsub]
          ring
      rw [hfib_eq, hHw, zero_mul]
    rw [hpart, hlo_zero, zero_add]
    refine IsTwoAdicDiv.sum _ _ _ fun t ht => ?_
    simp only [T_hi, Finset.mem_filter] at ht
    have hu_hi : IsTwoAdicDiv (72 * bSeq K n) (uPt K n ^ (t.1.2.1 + t.2)) := by
      unfold uPt; rw [← pow_mul]
      have hle : 72 * bSeq K n ≤ bSeq K n * (t.1.2.1 + t.2) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      exact (IsTwoAdicDiv.of_two_thirds_pow _).mono hle
    exact ((hpoly_z2 _).mul_z2 (hpoly_z2 _)).mul_z2 hu_hi

/-- Full-rank `3 × 3` minor extraction: if `M ∈ M₆(ℚ)` is invertible (`M.det ≠ 0`) and
`Π ∈ M_{6×3}(ℚ)` has a non-vanishing `3 × 3` minor, then `M * Π` has a non-vanishing `3 × 3` minor. -/
private lemma exists_submatrix_det_ne_zero_of_full_rank
    {M : Matrix (Fin 6) (Fin 6) ℚ} (hM : M.det ≠ 0)
    {PiMat : Matrix (Fin 6) (Fin 3) ℚ} {s : Fin 3 → Fin 6}
    (hPi : (PiMat.submatrix s id).det ≠ 0) :
    ∃ r : Fin 3 → Fin 6, ((M * PiMat).submatrix r id).det ≠ 0 := by
  -- Columns of M * PiMat are linearly independent, so rows of M * PiMat span Fin 3 → ℚ
  have hcol_inj : Function.Injective (M * PiMat).mulVec := by
    intro v w hvw
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
    have hPi_inj : Function.Injective PiMat.mulVec := by
      intro x y hxy
      have hsub : (PiMat.submatrix s id) *ᵥ x = (PiMat.submatrix s id) *ᵥ y := by
        ext i; exact congrFun hxy (s i)
      have hU : IsUnit (PiMat.submatrix s id).det := isUnit_iff_ne_zero.mpr hPi
      have hinv := congrArg (fun u => (PiMat.submatrix s id)⁻¹ *ᵥ u) hsub
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU] using hinv
    have h1 := congrArg (fun u => M⁻¹ *ᵥ u) hvw
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hM_unit, Matrix.one_mul] at h1
    exact hPi_inj h1
  -- Hence the row vectors of M * PiMat span ⊤ : Submodule ℚ (Fin 3 → ℚ)
  have hspan : Submodule.span ℚ (Set.range (fun i : Fin 6 => (M * PiMat) i)) = ⊤ := by
    by_contra hne
    -- If span ≠ ⊤, there is a nonzero linear functional φ vanishing on all rows of M * PiMat
    obtain ⟨v0, hv0⟩ : ∃ v : Fin 3 → ℚ, v ∉ Submodule.span ℚ (Set.range (fun i : Fin 6 => (M * PiMat) i)) := by
      by_contra hall; push Not at hall
      exact hne (eq_top_iff.mpr fun v _ => hall v)
    obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_notMem hv0
    let v : Fin 3 → ℚ := fun j => φ (Pi.single j 1)
    have hv_ne : v ≠ 0 := by
      intro hv_zero
      apply hφ_ne
      have hx : v0 = ∑ j : Fin 3, v0 j • Pi.single j (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, show φ (Pi.single j 1) = 0 from congrFun hv_zero j, smul_zero]
    have hMv : (M * PiMat) *ᵥ v = 0 := by
      ext i
      have hrow : (M * PiMat) i = ∑ j : Fin 3, (M * PiMat) i j • Pi.single j (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hφi : φ ((M * PiMat) i) = 0 :=
        hφ_le (Submodule.subset_span ⟨i, rfl⟩)
      rw [hrow, map_sum] at hφi
      simpa [Matrix.mulVec, dotProduct, v, map_smul] using hφi
    have hv_eq0 : v = 0 := hcol_inj (by simpa using hMv)
    exact hv_ne hv_eq0
  -- Extract a basis of Fin 3 → ℚ from Set.range (fun i => (M * PiMat) i)
  obtain ⟨I, hI_sub, hI_span_eq, hI_lin⟩ := exists_linearIndependent ℚ (Set.range (fun i : Fin 6 => (M * PiMat) i))
  have hI_fin : I.Finite := (Set.finite_range _).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  have hI_span : Submodule.span ℚ I = ⊤ := by rw [hI_span_eq, hspan]
  let b : Module.Basis I ℚ (Fin 3 → ℚ) :=
    Module.Basis.mk hI_lin (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hI_span])
  have hcard : Fintype.card I = 3 := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by simp
    omega
  let e : Fin 3 ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  have hr_ex : ∀ k : Fin 3, ∃ i : Fin 6, (M * PiMat) i = (e k).1 := fun k => hI_sub (e k).2
  choose r hr using hr_ex
  refine ⟨r, ?_⟩
  have hlin : LinearIndependent ℚ (fun k : Fin 3 => ((M * PiMat).submatrix r id) k) := by
    have h1 : (fun k : Fin 3 => ((M * PiMat).submatrix r id) k) = fun k => (e k).1 := by
      ext k j; exact congrFun (hr k) j
    rw [h1]
    exact hI_lin.comp e e.injective
  intro hdet0
  have hdetT : ((M * PiMat).submatrix r id)ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hcomb : ∑ k : Fin 3, v k • ((M * PiMat).submatrix r id) k = 0 := by
    ext j
    have hj := congrFun hv0 j
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hj
  have hv_all : ∀ k : Fin 3, v k = 0 := Fintype.linearIndependent_iff.mp hlin v hcomb
  exact hv_ne (funext hv_all)

/-- Projection matrix `projMat` for Case 1 (`c₂ ≠ 0`): rows `0, 1, 3` form `c₂^2 • I₃`. -/
private def projMat (c₀ c₁ c₂ : ℤ) : Matrix (Fin 6) (Fin 3) ℤ :=
  !![c₂ ^ 2, 0, 0;
     0, c₂ ^ 2, 0;
     -c₀ * c₂, -c₁ * c₂, 0;
     0, 0, c₂ ^ 2;
     0, -c₀ * c₂, -c₁ * c₂;
     c₀ ^ 2, 2 * c₀ * c₁, c₁ ^ 2]

/-- Projection matrix `projMat'` for Case 2 (`c₂ = 0 ∧ c₁ ≠ 0`): rows `0, 2, 5` form `c₁^2 • I₃`. -/
private def projMat' (c₀ c₁ : ℤ) : Matrix (Fin 6) (Fin 3) ℤ :=
  !![c₁ ^ 2, 0, 0;
     -c₀ * c₁, 0, 0;
     0, c₁ ^ 2, 0;
     c₀ ^ 2, 0, 0;
     0, -c₀ * c₁, 0;
     0, 0, c₁ ^ 2]

private lemma projMat_submatrix_det {c₀ c₁ c₂ : ℤ} (hc₂ : c₂ ≠ 0) :
    (((projMat c₀ c₁ c₂).map (Int.castRingHom ℚ)).submatrix ![0, 1, 3] id).det ≠ 0 := by
  have hsub : ((projMat c₀ c₁ c₂).map (Int.castRingHom ℚ)).submatrix ![0, 1, 3] id =
      ((c₂ : ℚ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [projMat]
  rw [hsub, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have : (c₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc₂
  positivity

private lemma projMat'_submatrix_det {c₀ c₁ : ℤ} (hc₁ : c₁ ≠ 0) :
    (((projMat' c₀ c₁).map (Int.castRingHom ℚ)).submatrix ![0, 2, 5] id).det ≠ 0 := by
  have hsub : ((projMat' c₀ c₁).map (Int.castRingHom ℚ)).submatrix ![0, 2, 5] id =
      ((c₁ : ℚ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [projMat']
  rw [hsub, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have : (c₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc₁
  positivity

private lemma projMat_mulVec_sub (c₀ c₁ c₂ : ℤ) (p₀ p₂ : ℚ) :
    ∀ i : Fin 6,
      (((projMat c₀ c₁ c₂).map (Int.castRingHom ℚ) *ᵥ ![1, p₀, p₀ ^ 2]) i -
        ((c₂ ^ 2 : ℤ) : ℚ) * sym2Vec ![1, p₀, p₂] i) =
      (![0, 0, -(c₂ : ℚ), 0, -(c₂ : ℚ) * p₀, (c₀ : ℚ) + (c₁ : ℚ) * p₀ - (c₂ : ℚ) * p₂] i) *
        ((c₀ : ℚ) + (c₁ : ℚ) * p₀ + (c₂ : ℚ) * p₂) := by
  intro i
  fin_cases i <;>
    simp [projMat, sym2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma projMat'_mulVec_sub (c₀ c₁ : ℤ) (p₀ p₂ : ℚ) :
    ∀ i : Fin 6,
      (((projMat' c₀ c₁).map (Int.castRingHom ℚ) *ᵥ ![1, p₂, p₂ ^ 2]) i -
        ((c₁ ^ 2 : ℤ) : ℚ) * sym2Vec ![1, p₀, p₂] i) =
      (![0, -(c₁ : ℚ), 0, (c₀ : ℚ) - (c₁ : ℚ) * p₀, -(c₁ : ℚ) * p₂, 0] i) *
        ((c₀ : ℚ) + (c₁ : ℚ) * p₀) := by
  intro i
  fin_cases i <;>
    simp [projMat', sym2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma det3_natAbs_le (W : Matrix (Fin 3) (Fin 3) ℤ) (B : ℕ)
    (hB : ∀ i j : Fin 3, (W i j).natAbs ≤ B) :
    W.det.natAbs ≤ 6 * B ^ 3 := by
  rw [Matrix.det_fin_three]
  have hterm : ∀ a b c : ℤ, a.natAbs ≤ B → b.natAbs ≤ B → c.natAbs ≤ B →
      (a * b * c).natAbs ≤ B ^ 3 := fun a b c ha hb hc => by
    rw [Int.natAbs_mul, Int.natAbs_mul]
    calc
      a.natAbs * b.natAbs * c.natAbs ≤ B * B * B :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
      _ = B ^ 3 := by ring
  have h1 := hterm (W 0 0) (W 1 1) (W 2 2) (hB 0 0) (hB 1 1) (hB 2 2)
  have h2 := hterm (W 0 1) (W 1 2) (W 2 0) (hB 0 1) (hB 1 2) (hB 2 0)
  have h3 := hterm (W 0 2) (W 1 0) (W 2 1) (hB 0 2) (hB 1 0) (hB 2 1)
  have h4 := hterm (W 0 0) (W 1 2) (W 2 1) (hB 0 0) (hB 1 2) (hB 2 1)
  have h5 := hterm (W 0 1) (W 1 0) (W 2 2) (hB 0 1) (hB 1 0) (hB 2 2)
  have h6 := hterm (W 0 2) (W 1 1) (W 2 0) (hB 0 2) (hB 1 1) (hB 2 0)
  have hsub : ∀ x y : ℤ, (x - y).natAbs ≤ x.natAbs + y.natAbs := fun x y => by
    simpa [sub_eq_add_neg] using Int.natAbs_add_le x (-y)
  have := hsub (W 0 0 * W 1 1 * W 2 2 - W 0 0 * W 1 2 * W 2 1 - W 0 1 * W 1 0 * W 2 2 +
    W 0 1 * W 1 2 * W 2 0 + W 0 2 * W 1 0 * W 2 1) (W 0 2 * W 1 1 * W 2 0)
  have := Int.natAbs_add_le (W 0 0 * W 1 1 * W 2 2 - W 0 0 * W 1 2 * W 2 1 -
    W 0 1 * W 1 0 * W 2 2 + W 0 1 * W 1 2 * W 2 0) (W 0 2 * W 1 0 * W 2 1)
  have := Int.natAbs_add_le (W 0 0 * W 1 1 * W 2 2 - W 0 0 * W 1 2 * W 2 1 -
    W 0 1 * W 1 0 * W 2 2) (W 0 1 * W 1 2 * W 2 0)
  have := hsub (W 0 0 * W 1 1 * W 2 2 - W 0 0 * W 1 2 * W 2 1) (W 0 1 * W 1 0 * W 2 2)
  have := hsub (W 0 0 * W 1 1 * W 2 2) (W 0 0 * W 1 2 * W 2 1)
  omega

/-- Key numerical dominance `3 ^ 138 < 2 ^ 219` (hence `3 ^ 138 < 2 ^ 220` with a full `2 ^ b_n` slack). -/
private lemma three_pow_138_lt_two_pow_219 : (3 : ℕ) ^ 138 < 2 ^ 219 := by norm_num

/-- **Core Exclusion Engine:**
Given any `Π : Matrix (Fin 6) (Fin 3) ℤ` with a non-vanishing `3 × 3` minor and a fixed scale
`scale : ℤ` such that for arbitrarily large `M`, `Π *ᵥ u_M - scale • sym2Vec (psiVec M (x₀, u₀))`
is 2-adically divisible by arbitrarily high powers of `2` (with `u_M 0 = 1` and `u_M i ∈ ℤ_{(2)}`),
we derive `False` via `2 ^ 219 > 3 ^ 138`! -/
private lemma sym2_mahler_contradiction {K : ℕ} (hK : 1 ≤ K)
    (PiMat : Matrix (Fin 6) (Fin 3) ℤ) (s_rows : Fin 3 → Fin 6)
    (hPi_det : ((PiMat.map (Int.castRingHom ℚ)).submatrix s_rows id).det ≠ 0)
    (scale : ℤ)
    (happrox : ∀ N : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ u : Fin 3 → ℚ,
      u 0 = 1 ∧ (∀ k : Fin 3, IsTwoAdicDiv 0 (u k)) ∧
      (∀ i : Fin 6, IsTwoAdicDiv N
        ((PiMat.map (Int.castRingHom ℚ) *ᵥ u) i - (scale : ℚ) * sym2Vec (psiVec M (xPt 0) (uPt K 0)) i))) :
    False := by
  obtain ⟨N_A, hN_A⟩ := A_int_det_ne_zero_eventually hK
  -- Entry bound on PiMat
  let C_proj : ℕ := Finset.univ.sup fun i : Fin 6 => Finset.univ.sup fun j : Fin 3 => (PiMat i j).natAbs
  -- Fixed constants for the cubed Archimedean bound
  let C_base : ℕ := 36 * C_A * C_proj + 1
  let M_exp : ℕ := 9 * (D_x + 12) + 8 + 9 * 11
  let C_const : ℕ := 216 * C_base ^ 9 * 3 ^ 60
  -- Choose n sufficiently large so n ≥ N_A AND 2 ^ b_n > C_const * 2 ^ ((2 * M_exp) * 2 ^ n + 8 * K)
  let n : ℕ := max N_A (C_const + 2 * M_exp + 8 * K + 10)
  have hn_A : N_A ≤ n := le_max_left _ _
  -- Step 1: Extract 3 rows r : Fin 3 → Fin 6 with W_n.det ≠ 0
  let B_n : Matrix (Fin 6) (Fin 3) ℤ := A_int K n * P_int K n * PiMat
  have hAP_det : (((A_int K n * P_int K n).map (Int.castRingHom ℚ))).det ≠ 0 := by
    have hmap : (A_int K n * P_int K n).map (Int.castRingHom ℚ) =
        (A_int K n).map (Int.castRingHom ℚ) * (P_int K n).map (Int.castRingHom ℚ) := by
      simpa using map_mul (Int.castRingHom ℚ).mapMatrix (A_int K n) (P_int K n)
    rw [hmap, Matrix.det_mul]
    exact mul_ne_zero (hN_A n hn_A) (P_int_det_ne_zero hK n)
  obtain ⟨r, hr_det⟩ := exists_submatrix_det_ne_zero_of_full_rank hAP_det hPi_det
  let W_n : Matrix (Fin 3) (Fin 3) ℤ := B_n.submatrix r id
  have hW_det_ne : W_n.det ≠ 0 := by
    intro h0
    have hmap : (W_n.map (Int.castRingHom ℚ)).det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix W_n).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    have hsub_eq : W_n.map (Int.castRingHom ℚ) =
        (((A_int K n * P_int K n).map (Int.castRingHom ℚ) * PiMat.map (Int.castRingHom ℚ)).submatrix r id) := by
      ext i j
      simp only [W_n, B_n, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
      have hm : (A_int K n * P_int K n * PiMat).map (Int.castRingHom ℚ) =
          (A_int K n * P_int K n).map (Int.castRingHom ℚ) * PiMat.map (Int.castRingHom ℚ) := by
        ext a b; simp [Matrix.mul_apply]
      exact congrFun (congrFun hm (r i)) j
    rw [hsub_eq] at hmap
    exact hr_det hmap
  -- Step 2: Pure-ℤ divisibility 2 ^ V ∣ W_n.det where V = 4 * ∑_{j<n} b_j + 72 * b_n
  let V : ℕ := 4 * (∑ j ∈ Finset.range n, bSeq K j) + 72 * bSeq K n
  have hW_dvd : (2 : ℤ) ^ V ∣ W_n.det := by
    obtain ⟨M₀, hM₀⟩ := happrox V
    let M : ℕ := max 72 (max M₀ (V + 1))
    have hM_72 : 72 ≤ M := le_max_left _ _
    have hM_pos : 1 ≤ M := by omega
    have h4nM_ge : M₀ ≤ 4 ^ n * M := by
      have h4pos : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
      have h1 : M ≤ 4 ^ n * M := Nat.le_mul_of_pos_left M h4pos
      have h2 : M₀ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    obtain ⟨u, hu0, _, hu_approx⟩ := hM₀ (4 ^ n * M) h4nM_ge
    -- Show every entry of W_n *ᵥ u is 2-adically divisible by 2 ^ V
    have hWu_div : ∀ a : Fin 3, IsTwoAdicDiv V ((W_n.map (Int.castRingHom ℚ) *ᵥ u) a) := by
      intro a
      have hB_map : (B_n.map (Int.castRingHom ℚ) *ᵥ u) (r a) =
          (W_n.map (Int.castRingHom ℚ) *ᵥ u) a := by
        simp [W_n, Matrix.mulVec, dotProduct]
      rw [← hB_map]
      have hB_split : (B_n.map (Int.castRingHom ℚ) *ᵥ u) (r a) =
          (((A_int K n * P_int K n).map (Int.castRingHom ℚ) *ᵥ
            (PiMat.map (Int.castRingHom ℚ) *ᵥ u -
              (scale : ℚ) • sym2Vec (psiVec (4 ^ n * M) (xPt 0) (uPt K 0)))) (r a)) +
          (scale : ℚ) *
            (((A_int K n).map (Int.castRingHom ℚ) *ᵥ
              ((P_int K n).map (Int.castRingHom ℚ) *ᵥ sym2Vec (psiVec (4 ^ n * M) (xPt 0) (uPt K 0)) -
                (Q_prod_int K n : ℚ) • sym2Vec (psiVec M (xPt n) (uPt K n)))) (r a)) +
          (scale : ℚ) * (Q_prod_int K n : ℚ) *
            (((A_int K n).map (Int.castRingHom ℚ) *ᵥ sym2Vec (psiVec M (xPt n) (uPt K n))) (r a)) := by
        have hm1 : B_n.map (Int.castRingHom ℚ) =
            (A_int K n * P_int K n).map (Int.castRingHom ℚ) * PiMat.map (Int.castRingHom ℚ) := by
          ext x y; simp [B_n, Matrix.mul_apply]
        have hm2 : (A_int K n * P_int K n).map (Int.castRingHom ℚ) =
            (A_int K n).map (Int.castRingHom ℚ) * (P_int K n).map (Int.castRingHom ℚ) := by
          simpa using map_mul (Int.castRingHom ℚ).mapMatrix (A_int K n) (P_int K n)
        rw [hm1, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
          Matrix.mulVec_sub, Matrix.mulVec_smul, hm2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hB_split]
      refine IsTwoAdicDiv.add (IsTwoAdicDiv.add ?_ ?_) ?_
      · simp only [Matrix.mulVec, dotProduct]
        refine IsTwoAdicDiv.sum _ _ _ fun i _ =>
          IsTwoAdicDiv.mul_int ((A_int K n * P_int K n) (r a) i) (hu_approx i)
      · refine IsTwoAdicDiv.mul_int scale ?_
        simp only [Matrix.mulVec, dotProduct]
        refine IsTwoAdicDiv.sum _ _ _ fun i _ => ?_
        have hP := P_int_mulVec_congr hK hM_pos n i
        have hV_le : V ≤ 4 * M := by
          have : V + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
          omega
        exact IsTwoAdicDiv.mul_int (A_int K n (r a) i) (hP.mono hV_le)
      · rw [mul_assoc]
        refine IsTwoAdicDiv.mul_int scale ?_
        have hQ_dvd : IsTwoAdicDiv (4 * ∑ j ∈ Finset.range n, bSeq K j) (Q_prod_int K n : ℚ) := by
          obtain ⟨q', hq'⟩ := Q_prod_int_dvd K n
          exact ⟨0, q', by rw [pow_zero, mul_one]; exact_mod_cast hq'⟩
        have hA_dvd := A_int_mulVec_sym2_div hK hM_72 n (r a)
        exact hQ_dvd.mul_add_val hA_dvd
    -- Apply W_n.adjugate on the left and take the 0-th coordinate (u 0 = 1)!
    have hdet_eq : (W_n.det : ℚ) =
        ((W_n.adjugate.map (Int.castRingHom ℚ)) *ᵥ (W_n.map (Int.castRingHom ℚ) *ᵥ u)) 0 := by
      have hadj : (W_n.adjugate.map (Int.castRingHom ℚ)) = (W_n.map (Int.castRingHom ℚ)).adjugate := by
        change (Int.castRingHom ℚ).mapMatrix W_n.adjugate = ((Int.castRingHom ℚ).mapMatrix W_n).adjugate
        exact RingHom.map_adjugate (Int.castRingHom ℚ) W_n
      rw [hadj, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul, hu0, mul_one]
      change (Int.castRingHom ℚ) W_n.det = ((Int.castRingHom ℚ).mapMatrix W_n).det
      exact RingHom.map_det (Int.castRingHom ℚ) W_n
    have hdet_div : IsTwoAdicDiv V (W_n.det : ℚ) := by
      rw [hdet_eq]
      simp only [Matrix.mulVec, dotProduct]
      refine IsTwoAdicDiv.sum _ _ _ fun a _ =>
        IsTwoAdicDiv.mul_int (W_n.adjugate 0 a) (hWu_div a)
    exact hdet_div.int_dvd
  -- Step 3: Cubed Archimedean upper bound vs 2 ^ V
  have hW_lower : 2 ^ V ≤ W_n.det.natAbs := by
    have hdvd_nat : 2 ^ V ∣ W_n.det.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hW_dvd
      simpa using this
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hW_det_ne) hdvd_nat
  -- Entry bound on B_n = A_int K n * P_int K n * PiMat
  have hB_bound : ∀ i j : Fin 3,
      (W_n i j).natAbs ≤
        C_base * (6 * 288) ^ n *
          3 ^ ((D_x + 12) * 2 ^ n + 12 * bSeq K n + 10 * (∑ t ∈ Finset.range n, bSeq K t)) := by
    intro i j
    dsimp only [W_n, B_n, Matrix.submatrix_apply, id_eq]
    have hsum2 : ∑ t ∈ Finset.range n, 2 ^ t ≤ 2 ^ n := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
    have hAP_bound : ∀ a b : Fin 6,
        ((A_int K n * P_int K n) a b).natAbs ≤
          6 * C_A * (6 * 288) ^ n *
            3 ^ ((D_x + 12) * 2 ^ n + 12 * bSeq K n + 10 * (∑ t ∈ Finset.range n, bSeq K t)) := by
      intro a b
      rw [Matrix.mul_apply]
      calc
        (∑ k : Fin 6, A_int K n a k * P_int K n k b).natAbs
            ≤ ∑ k : Fin 6, (A_int K n a k * P_int K n k b).natAbs := natAbs_sum_le _ _
        _ ≤ ∑ _k : Fin 6, (C_A * 3 ^ (D_x * 2 ^ n + 12 * bSeq K n)) *
              ((6 * 288) ^ n *
                3 ^ (12 * (∑ t ∈ Finset.range n, 2 ^ t) + 10 * (∑ t ∈ Finset.range n, bSeq K t))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (A_int_bound hK n a k) (P_int_entry_bound hK n k b)
        _ ≤ 6 * C_A * (6 * 288) ^ n *
              3 ^ ((D_x + 12) * 2 ^ n + 12 * bSeq K n + 10 * (∑ t ∈ Finset.range n, bSeq K t)) := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
          have h3pow : 3 ^ (D_x * 2 ^ n + 12 * bSeq K n) *
              3 ^ (12 * (∑ t ∈ Finset.range n, 2 ^ t) + 10 * (∑ t ∈ Finset.range n, bSeq K t)) ≤
              3 ^ ((D_x + 12) * 2 ^ n + 12 * bSeq K n + 10 * (∑ t ∈ Finset.range n, bSeq K t)) := by
            rw [← pow_add]
            refine Nat.pow_le_pow_right (by omega) ?_
            have : 12 * (∑ t ∈ Finset.range n, 2 ^ t) ≤ 12 * 2 ^ n := Nat.mul_le_mul_left 12 hsum2
            have : (D_x + 12) * 2 ^ n = D_x * 2 ^ n + 12 * 2 ^ n := by ring
            omega
          calc
            6 * (C_A * 3 ^ (D_x * 2 ^ n + 12 * bSeq K n) *
                  ((6 * 288) ^ n *
                    3 ^ (12 * (∑ t ∈ Finset.range n, 2 ^ t) +
                      10 * (∑ t ∈ Finset.range n, bSeq K t))))
                = 6 * C_A * (6 * 288) ^ n *
                    (3 ^ (D_x * 2 ^ n + 12 * bSeq K n) *
                      3 ^ (12 * (∑ t ∈ Finset.range n, 2 ^ t) +
                        10 * (∑ t ∈ Finset.range n, bSeq K t))) := by ring
            _ ≤ 6 * C_A * (6 * 288) ^ n *
                  3 ^ ((D_x + 12) * 2 ^ n + 12 * bSeq K n +
                    10 * (∑ t ∈ Finset.range n, bSeq K t)) :=
              Nat.mul_le_mul_left _ h3pow
    rw [Matrix.mul_apply]
    calc
      (∑ k : Fin 6, (A_int K n * P_int K n) (r i) k * PiMat k j).natAbs
          ≤ ∑ k : Fin 6, ((A_int K n * P_int K n) (r i) k * PiMat k j).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _k : Fin 6, (6 * C_A * (6 * 288) ^ n *
            3 ^ ((D_x + 12) * 2 ^ n + 12 * bSeq K n + 10 * (∑ t ∈ Finset.range n, bSeq K t))) * C_proj := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Int.natAbs_mul]
        have hPik : (PiMat k j).natAbs ≤ C_proj := by
          dsimp only [C_proj]
          have h1 : (PiMat k j).natAbs ≤ Finset.univ.sup fun j' : Fin 3 => (PiMat k j').natAbs :=
            Finset.le_sup (f := fun j' : Fin 3 => (PiMat k j').natAbs) (Finset.mem_univ j)
          have h2 : (Finset.univ.sup fun j' : Fin 3 => (PiMat k j').natAbs) ≤
              Finset.univ.sup fun i' : Fin 6 => Finset.univ.sup fun j' : Fin 3 => (PiMat i' j').natAbs :=
            Finset.le_sup (f := fun i' : Fin 6 => Finset.univ.sup fun j' : Fin 3 => (PiMat i' j').natAbs) (Finset.mem_univ k)
          exact le_trans h1 h2
        exact Nat.mul_le_mul (hAP_bound (r i) k) hPik
      _ ≤ C_base * (6 * 288) ^ n *
            3 ^ ((D_x + 12) * 2 ^ n + 12 * bSeq K n + 10 * (∑ t ∈ Finset.range n, bSeq K t)) := by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
        have hle : 36 * C_A * C_proj ≤ C_base := by dsimp only [C_base]; omega
        calc
          6 * (6 * C_A * (6 * 288) ^ n *
                3 ^ ((D_x + 12) * 2 ^ n + 12 * bSeq K n +
                  10 * (∑ t ∈ Finset.range n, bSeq K t)) * C_proj)
              = (36 * C_A * C_proj) * ((6 * 288) ^ n *
                  3 ^ ((D_x + 12) * 2 ^ n + 12 * bSeq K n +
                    10 * (∑ t ∈ Finset.range n, bSeq K t))) := by ring
          _ ≤ C_base * ((6 * 288) ^ n *
                3 ^ ((D_x + 12) * 2 ^ n + 12 * bSeq K n +
                  10 * (∑ t ∈ Finset.range n, bSeq K t))) := Nat.mul_le_mul_right _ hle
          _ = C_base * (6 * 288) ^ n *
                3 ^ ((D_x + 12) * 2 ^ n + 12 * bSeq K n +
                  10 * (∑ t ∈ Finset.range n, bSeq K t)) := by ring
  have hdet_ub := det3_natAbs_le W_n _ hB_bound
  -- Cube both sides: (2 ^ V) ^ 3 ≤ W_n.det.natAbs ^ 3 ≤ (6 * B^3)^3
  have hcubed : 2 ^ (3 * V) ≤ W_n.det.natAbs ^ 3 := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hW_lower 3
  -- Exact exponent identity: 3 * V + 8 * 2 ^ n + 8 * K = 220 * b_n + 8
  have h3V : 3 * V + 8 * 2 ^ n + 8 * K = 220 * bSeq K n + 8 := by
    have hsum := bSeq_sum_exact K n
    dsimp only [V]
    omega
  -- Upper bound on W_n.det.natAbs ^ 3 using 3 * ∑ b_j ≤ b_n + 2
  have hsum3 : 3 * (∑ t ∈ Finset.range n, bSeq K t) ≤ bSeq K n + 2 := by
    have := bSeq_three_sum_exact K n
    omega
  have hW3_ub : W_n.det.natAbs ^ 3 ≤
      C_const * (6 * 288) ^ (9 * n) * 3 ^ (9 * (D_x + 12) * 2 ^ n) * 3 ^ (138 * bSeq K n) := by
    have h1 := Nat.pow_le_pow_left hdet_ub 3
    have hpow_exp : (6 * (C_base * (6 * 288) ^ n *
          3 ^ ((D_x + 12) * 2 ^ n + 12 * bSeq K n + 10 * (∑ t ∈ Finset.range n, bSeq K t))) ^ 3) ^ 3 =
        216 * C_base ^ 9 * (6 * 288) ^ (9 * n) *
          3 ^ (9 * (D_x + 12) * 2 ^ n + 108 * bSeq K n + 30 * (3 * (∑ t ∈ Finset.range n, bSeq K t))) := by
      have h6 : 6 ^ 3 = 216 := by norm_num
      simp only [mul_pow, ← pow_mul, h6]
      have h3e : (((D_x + 12) * 2 ^ n + 12 * bSeq K n + 10 * (∑ t ∈ Finset.range n, bSeq K t)) * 3) * 3 =
          9 * (D_x + 12) * 2 ^ n + 108 * bSeq K n + 30 * (3 * (∑ t ∈ Finset.range n, bSeq K t)) := by ring
      have hne : n * 3 * 3 = 9 * n := by ring
      rw [h3e, hne]
      ring
    rw [hpow_exp] at h1
    refine le_trans h1 ?_
    have h3le : 3 ^ (9 * (D_x + 12) * 2 ^ n + 108 * bSeq K n + 30 * (3 * (∑ t ∈ Finset.range n, bSeq K t))) ≤
        3 ^ 60 * 3 ^ (9 * (D_x + 12) * 2 ^ n) * 3 ^ (138 * bSeq K n) := by
      rw [← pow_add, ← pow_add]
      refine Nat.pow_le_pow_right (by omega) ?_
      omega
    calc
      216 * C_base ^ 9 * (6 * 288) ^ (9 * n) *
            3 ^ (9 * (D_x + 12) * 2 ^ n + 108 * bSeq K n + 30 * (3 * (∑ t ∈ Finset.range n, bSeq K t)))
          ≤ 216 * C_base ^ 9 * (6 * 288) ^ (9 * n) *
              (3 ^ 60 * 3 ^ (9 * (D_x + 12) * 2 ^ n) * 3 ^ (138 * bSeq K n)) :=
        Nat.mul_le_mul_left _ h3le
      _ = C_const * (6 * 288) ^ (9 * n) * 3 ^ (9 * (D_x + 12) * 2 ^ n) * 3 ^ (138 * bSeq K n) := by
        dsimp only [C_const]; ring
  -- Combine with 3 ^ 138 < 2 ^ 219
  have h3_138_le : 3 ^ (138 * bSeq K n) ≤ 2 ^ (219 * bSeq K n) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (le_of_lt three_pow_138_lt_two_pow_219) (bSeq K n)
  have h_lhs_le : 2 ^ (220 * bSeq K n) ≤
      C_const * (6 * 288) ^ (9 * n) * 3 ^ (9 * (D_x + 12) * 2 ^ n) *
        2 ^ (8 * 2 ^ n + 8 * K) * 2 ^ (219 * bSeq K n) := by
    have hmul := Nat.mul_le_mul_right (2 ^ (8 * 2 ^ n + 8 * K)) (le_trans hcubed hW3_ub)
    rw [← pow_add, ← Nat.add_assoc, h3V] at hmul
    have h220 : 2 ^ (220 * bSeq K n) ≤ 2 ^ (220 * bSeq K n + 8) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hstep := le_trans h220 hmul
    calc
      2 ^ (220 * bSeq K n)
          ≤ C_const * (6 * 288) ^ (9 * n) * 3 ^ (9 * (D_x + 12) * 2 ^ n) *
              3 ^ (138 * bSeq K n) * 2 ^ (8 * 2 ^ n + 8 * K) := hstep
      _ ≤ C_const * (6 * 288) ^ (9 * n) * 3 ^ (9 * (D_x + 12) * 2 ^ n) *
            2 ^ (219 * bSeq K n) * 2 ^ (8 * 2 ^ n + 8 * K) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3_138_le)
      _ = C_const * (6 * 288) ^ (9 * n) * 3 ^ (9 * (D_x + 12) * 2 ^ n) *
            2 ^ (8 * 2 ^ n + 8 * K) * 2 ^ (219 * bSeq K n) := by ring
  -- Cancel 2 ^ (219 * b_n) to get 2 ^ b_n ≤ C_const * (6 * 288)^(9n) * 3^(9(D_x+12) 2^n) * 2^(8 2^n + 8K)
  have hcancel : 2 ^ (bSeq K n) ≤
      C_const * (6 * 288) ^ (9 * n) * 3 ^ (9 * (D_x + 12) * 2 ^ n) * 2 ^ (8 * 2 ^ n + 8 * K) := by
    have h220_split : 2 ^ (220 * bSeq K n) = 2 ^ (bSeq K n) * 2 ^ (219 * bSeq K n) := by
      rw [← pow_add]; congr 1; ring
    rw [h220_split] at h_lhs_le
    exact Nat.le_of_mul_le_mul_right h_lhs_le (Nat.two_pow_pos _)
  -- Now crush RHS with 2 ^ b_n since b_n ≥ 2 * 4^n = 2 * 2^n * 2^n
  have h6288 : (6 * 288 : ℕ) ≤ 2 ^ 11 := by norm_num
  have h6288_pow : (6 * 288) ^ (9 * n) ≤ 2 ^ (9 * 11 * 2 ^ n) := by
    have h1 : (6 * 288) ^ (9 * n) ≤ (2 ^ 11) ^ (9 * n) := Nat.pow_le_pow_left h6288 _
    rw [← pow_mul] at h1
    refine le_trans h1 (Nat.pow_le_pow_right (by omega) ?_)
    have hn_le : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    have : 11 * (9 * n) = 9 * 11 * n := by ring
    rw [this]
    exact Nat.mul_le_mul_left (9 * 11) hn_le
  have h3_le4 : 3 ^ (9 * (D_x + 12) * 2 ^ n) ≤ 2 ^ (2 * (9 * (D_x + 12)) * 2 ^ n) := by
    have h1 : 3 ^ (9 * (D_x + 12) * 2 ^ n) ≤ (2 ^ 2) ^ (9 * (D_x + 12) * 2 ^ n) :=
      Nat.pow_le_pow_left (by omega) _
    rw [← pow_mul] at h1
    simpa [show 2 * (9 * (D_x + 12) * 2 ^ n) = 2 * (9 * (D_x + 12)) * 2 ^ n by ring] using h1
  have hC_lt : C_const < 2 ^ C_const := Nat.lt_two_pow_self
  have hrhs_lt : C_const * (6 * 288) ^ (9 * n) * 3 ^ (9 * (D_x + 12) * 2 ^ n) *
      2 ^ (8 * 2 ^ n + 8 * K) < 2 ^ (bSeq K n) := by
    have hprod_le : C_const * (6 * 288) ^ (9 * n) * 3 ^ (9 * (D_x + 12) * 2 ^ n) *
        2 ^ (8 * 2 ^ n + 8 * K) <
        2 ^ C_const * 2 ^ (9 * 11 * 2 ^ n) * 2 ^ (2 * (9 * (D_x + 12)) * 2 ^ n) *
          2 ^ (8 * 2 ^ n + 8 * K) := by
      have hpos1 : 0 < (6 * 288) ^ (9 * n) := by positivity
      have hpos2 : 0 < 3 ^ (9 * (D_x + 12) * 2 ^ n) := by positivity
      have hpos3 : 0 < 2 ^ (8 * 2 ^ n + 8 * K) := Nat.two_pow_pos _
      have ha : C_const * (6 * 288) ^ (9 * n) < 2 ^ C_const * 2 ^ (9 * 11 * 2 ^ n) :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hC_lt hpos1)
          (Nat.mul_le_mul_left _ h6288_pow)
      have hb : C_const * (6 * 288) ^ (9 * n) * 3 ^ (9 * (D_x + 12) * 2 ^ n) <
          2 ^ C_const * 2 ^ (9 * 11 * 2 ^ n) * 2 ^ (2 * (9 * (D_x + 12)) * 2 ^ n) :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha hpos2)
          (Nat.mul_le_mul_left _ h3_le4)
      exact Nat.mul_lt_mul_of_pos_right hb hpos3
    refine lt_of_lt_of_le hprod_le ?_
    rw [← pow_add, ← pow_add, ← pow_add]
    refine Nat.pow_le_pow_right (by omega) ?_
    have hb := bSeq_ge_two_mul_four_pow hK n
    have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    have h2n_ge : C_const + 2 * M_exp + 8 * K + 10 ≤ 2 ^ n := by
      have h1 : C_const + 2 * M_exp + 8 * K + 10 ≤ n := le_max_right _ _
      have h2 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
      omega
    have hbig : (C_const + 2 * M_exp + 8 * K + 10) * 2 ^ n ≤ 2 ^ n * 2 ^ n :=
      Nat.mul_le_mul_right _ h2n_ge
    have h2n_pos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
    have hC1 : C_const ≤ C_const * 2 ^ n := Nat.le_mul_of_pos_right _ h2n_pos
    have hK1 : 8 * K ≤ 8 * K * 2 ^ n := Nat.le_mul_of_pos_right _ h2n_pos
    dsimp only [M_exp] at hbig
    nlinarith
  omega

/-- **Main Theorem 1 — Unconditional 2-Adic Linear Independence of `1, Ψ₀(2/3, (2/3)^(2K)), Ψ₂(2/3, (2/3)^(2K))`:**
For EVERY `K ≥ 1` and EVERY nonzero integer triple `(c₀, c₁, c₂) ≠ (0, 0, 0)`,
the Rudin–Shapiro bivariate series values `1, Ψ₀(2/3, (2/3)^(2K)), Ψ₂(2/3, (2/3)^(2K))`
satisfy NO nontrivial integer linear relation in `ℤ_{(2)}`. -/
theorem rudin_shapiro_phi_linear_independent {K : ℕ} (hK : 1 ≤ K)
    (c₀ c₁ c₂ : ℤ) (hne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) :
    ¬ (∀ N : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀,
      (2 : ℤ) ^ N ∣ (c₀ * (3 : ℤ) ^ (rsGapT K (2 * M)) + c₁ * psi0Int K M + c₂ * psi2Int K M)) := by
  intro hrel
  have hrel_q : ∀ N : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀,
      IsTwoAdicDiv N ((c₀ : ℚ) + (c₁ : ℚ) * psi0Partial M (xPt 0) (uPt K 0) +
        (c₂ : ℚ) * psi2Partial M (xPt 0) (uPt K 0)) := by
    intro N
    obtain ⟨M₀, hM₀⟩ := hrel N
    refine ⟨M₀, fun M hM => ?_⟩
    obtain ⟨z, hz⟩ := hM₀ M hM
    refine ⟨rsGapT K (2 * M), z, ?_⟩
    have hq : ((c₀ : ℚ) + (c₁ : ℚ) * psi0Partial M (xPt 0) (uPt K 0) +
        (c₂ : ℚ) * psi2Partial M (xPt 0) (uPt K 0)) * (3 : ℚ) ^ (rsGapT K (2 * M)) =
        ((c₀ * (3 : ℤ) ^ (rsGapT K (2 * M)) + c₁ * psi0Int K M + c₂ * psi2Int K M : ℤ) : ℚ) := by
      push_cast
      rw [psi0Int_spec, psi2Int_spec]
      ring
    rw [hq, hz]
  by_cases hc₂ : c₂ ≠ 0
  · -- Case 1: c₂ ≠ 0, use projMat (rows 0, 1, 3 form c₂^2 • I₃)
    refine sym2_mahler_contradiction hK (projMat c₀ c₁ c₂) ![0, 1, 3] (projMat_submatrix_det hc₂) (c₂ ^ 2) ?_
    intro N
    obtain ⟨M₀, hM₀⟩ := hrel_q N
    refine ⟨M₀, fun M hM => ?_⟩
    let p₀ := psi0Partial M (xPt 0) (uPt K 0)
    let p₂ := psi2Partial M (xPt 0) (uPt K 0)
    refine ⟨![1, p₀, p₀ ^ 2], rfl, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact IsTwoAdicDiv.of_int 1
      · exact isTwoAdicDiv_psi0 M K 0
      · rw [sq]; exact (isTwoAdicDiv_psi0 M K 0).mul_z2 (isTwoAdicDiv_psi0 M K 0)
    · intro i
      rw [show psiVec M (xPt 0) (uPt K 0) = ![1, p₀, p₂] from rfl]
      rw [projMat_mulVec_sub c₀ c₁ c₂ p₀ p₂ i]
      have hcoeff_z2 : IsTwoAdicDiv 0
          (![0, 0, -(c₂ : ℚ), 0, -(c₂ : ℚ) * p₀, (c₀ : ℚ) + (c₁ : ℚ) * p₀ - (c₂ : ℚ) * p₂] i) := by
        fin_cases i
        · exact IsTwoAdicDiv.zero 0
        · exact IsTwoAdicDiv.zero 0
        · exact IsTwoAdicDiv.of_int (-c₂)
        · exact IsTwoAdicDiv.zero 0
        · exact (IsTwoAdicDiv.of_int (-c₂)).mul_z2 (isTwoAdicDiv_psi0 M K 0)
        · exact ((IsTwoAdicDiv.of_int c₀).add
            ((IsTwoAdicDiv.of_int c₁).mul_z2 (isTwoAdicDiv_psi0 M K 0))).sub
            ((IsTwoAdicDiv.of_int c₂).mul_z2 (isTwoAdicDiv_psi2 M K 0))
      exact hcoeff_z2.mul_z2 (hM₀ M hM)
  · push Not at hc₂
    by_cases hc₁ : c₁ ≠ 0
    · -- Case 2: c₂ = 0 ∧ c₁ ≠ 0, use projMat' (rows 0, 2, 5 form c₁^2 • I₃)
      refine sym2_mahler_contradiction hK (projMat' c₀ c₁) ![0, 2, 5] (projMat'_submatrix_det hc₁) (c₁ ^ 2) ?_
      intro N
      obtain ⟨M₀, hM₀⟩ := hrel_q N
      refine ⟨M₀, fun M hM => ?_⟩
      let p₀ := psi0Partial M (xPt 0) (uPt K 0)
      let p₂ := psi2Partial M (xPt 0) (uPt K 0)
      refine ⟨![1, p₂, p₂ ^ 2], rfl, ?_, ?_⟩
      · intro k
        fin_cases k
        · exact IsTwoAdicDiv.of_int 1
        · exact isTwoAdicDiv_psi2 M K 0
        · rw [sq]; exact (isTwoAdicDiv_psi2 M K 0).mul_z2 (isTwoAdicDiv_psi2 M K 0)
      · intro i
        rw [show psiVec M (xPt 0) (uPt K 0) = ![1, p₀, p₂] from rfl]
        rw [projMat'_mulVec_sub c₀ c₁ p₀ p₂ i]
        have hcoeff_z2 : IsTwoAdicDiv 0
            (![0, -(c₁ : ℚ), 0, (c₀ : ℚ) - (c₁ : ℚ) * p₀, -(c₁ : ℚ) * p₂, 0] i) := by
          fin_cases i
          · exact IsTwoAdicDiv.zero 0
          · exact IsTwoAdicDiv.of_int (-c₁)
          · exact IsTwoAdicDiv.zero 0
          · exact (IsTwoAdicDiv.of_int c₀).sub
              ((IsTwoAdicDiv.of_int c₁).mul_z2 (isTwoAdicDiv_psi0 M K 0))
          · exact (IsTwoAdicDiv.of_int (-c₁)).mul_z2 (isTwoAdicDiv_psi2 M K 0)
          · exact IsTwoAdicDiv.zero 0
        have hrel' := hM₀ M hM
        rw [hc₂, Int.cast_zero, zero_mul, add_zero] at hrel'
        exact hcoeff_z2.mul_z2 hrel'
    · -- Case 3: c₂ = 0 ∧ c₁ = 0 ∧ c₀ ≠ 0
      push Not at hc₁
      have hc₀ : c₀ ≠ 0 := by tauto
      obtain ⟨M₀, hM₀⟩ := hrel (c₀.natAbs + 1)
      have hdvd := hM₀ M₀ le_rfl
      rw [hc₁, hc₂, zero_mul, zero_mul, add_zero, add_zero] at hdvd
      rw [mul_comm] at hdvd
      have hdvd_c0 : (2 : ℤ) ^ (c₀.natAbs + 1) ∣ c₀ :=
        (int_isCoprime_two_pow_three_pow _ _).dvd_of_dvd_mul_left hdvd
      have hdvd_nat : 2 ^ (c₀.natAbs + 1) ∣ c₀.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd_c0
        simpa using this
      have hle : 2 ^ (c₀.natAbs + 1) ≤ c₀.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hc₀) hdvd_nat
      have hlt : c₀.natAbs < 2 ^ c₀.natAbs := Nat.lt_two_pow_self
      have hlt2 : 2 ^ c₀.natAbs < 2 ^ (c₀.natAbs + 1) :=
        Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      omega

/-- **Main Theorem 2 — Unconditional Exclusion of Rudin–Shapiro `{K, K + 1}` Gap Words from ALL
`ℤ_{(2)}`-Rational `3/2`-Orbits (`Odd q`) for EVERY `K ≥ 1`:**
No `a : ℕ → ℤ` satisfies `∀ t, 2 * a (t + 1) = 3 * a t + q * rsGapEps K t`. -/
theorem rudin_shapiro_no_rational_orbit {K q : ℕ} (hK : 1 ≤ K) (hq : Odd q)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (rsGapEps K t : ℤ)) :
    False := by
  have hq_pos : 1 ≤ q := by
    obtain ⟨k, hk⟩ := hq
    omega
  let c₀ : ℤ := (3 : ℤ) ^ (K + 2) * a 0
  let c₁ : ℤ := (q : ℤ) * ((3 : ℤ) ^ (K + 1) + 3 * (2 : ℤ) ^ K)
  let c₂ : ℤ := (q : ℤ) * ((3 : ℤ) ^ (K + 1) + (2 : ℤ) ^ (K + 1))
  have hc₂_ne : c₂ ≠ 0 := by
    dsimp only [c₂]
    have h1 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
    have h2 : (0 : ℤ) < (3 : ℤ) ^ (K + 1) + (2 : ℤ) ^ (K + 1) := by positivity
    positivity
  refine rudin_shapiro_phi_linear_independent hK c₀ c₁ c₂ (Or.inr (Or.inr hc₂_ne)) ?_
  intro N
  refine ⟨N, fun M hM => ?_⟩
  have hid := rs_orbit_rat_sum_identity horb (rsGapT K (2 * M))
  rw [rsGapEps_sum_eq hK (2 * M), rsGap_pair_sum_identity K M] at hid
  -- Clear 3 ^ (K + 2) * 3 ^ (rsGapT K (2 * M))
  have hrat :
      ((c₀ * (3 : ℤ) ^ (rsGapT K (2 * M)) + c₁ * psi0Int K M + c₂ * psi2Int K M : ℤ) : ℚ) =
      ((2 : ℤ) ^ (rsGapT K (2 * M)) * ((3 : ℤ) ^ (K + 2) * a (rsGapT K (2 * M))) : ℤ) := by
    push_cast
    rw [psi0Int_spec, psi2Int_spec]
    dsimp only [c₀, c₁, c₂, xPt, uPt]
    simp only [pow_zero, pow_one, bSeq_zero]
    push_cast
    have h3K1 : (3 : ℚ) ^ (K + 2) = 3 * (3 : ℚ) ^ (K + 1) := by rw [pow_succ]; ring
    have h3K : (3 : ℚ) ^ (K + 2) = 9 * (3 : ℚ) ^ K := by rw [pow_succ, pow_succ]; ring
    have h3Kne : (3 : ℚ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3K1ne : (3 : ℚ) ^ (K + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3Tne : (3 : ℚ) ^ (rsGapT K (2 * M)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hc1_eq : (q : ℚ) * ((3 : ℚ) ^ (K + 1) + 3 * (2 : ℚ) ^ K) =
        (3 : ℚ) ^ (K + 2) * (((q : ℚ) / 3) * (1 + (2 / 3 : ℚ) ^ K)) := by
      rw [div_pow, h3K]
      have : (3 : ℚ) ^ (K + 1) = 3 * (3 : ℚ) ^ K := by rw [pow_succ]; ring
      rw [this]
      field_simp [h3Kne]
      ring
    have hc2_eq : (q : ℚ) * ((3 : ℚ) ^ (K + 1) + (2 : ℚ) ^ (K + 1)) =
        (3 : ℚ) ^ (K + 2) * (((q : ℚ) / 3) * (1 + (2 / 3 : ℚ) ^ (K + 1))) := by
      rw [div_pow, h3K1]
      field_simp [h3K1ne]
    rw [hc1_eq, hc2_eq]
    have hmul := congrArg (fun z => (3 : ℚ) ^ (K + 2) * (3 : ℚ) ^ (rsGapT K (2 * M)) * z) hid
    have h23 : (3 : ℚ) ^ (rsGapT K (2 * M)) * (2 / 3 : ℚ) ^ (rsGapT K (2 * M)) =
        (2 : ℚ) ^ (rsGapT K (2 * M)) := by
      rw [div_pow]; field_simp [h3Tne]
    linear_combination -hmul + (3 : ℚ) ^ (K + 2) * (a (rsGapT K (2 * M)) : ℚ) * h23
  have hint : c₀ * (3 : ℤ) ^ (rsGapT K (2 * M)) + c₁ * psi0Int K M + c₂ * psi2Int K M =
      (2 : ℤ) ^ (rsGapT K (2 * M)) * ((3 : ℤ) ^ (K + 2) * a (rsGapT K (2 * M))) := by
    exact_mod_cast hrat
  have hN_le : N ≤ rsGapT K (2 * M) := by
    have h1 := rsGapT_ge_mul K (2 * M)
    have h2 : 2 * M ≤ K * (2 * M) := Nat.le_mul_of_pos_left _ hK
    omega
  rw [hint]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) hN_le) _

/-- **Main Theorem 3 — Unconditional Exclusion of Rudin–Shapiro `{K, K + 1}` Gap Words from ALL
Positive `3/2`-Orbits (`q = 1`) for EVERY `K ≥ 1`:**
No `y : ℕ → ℕ` satisfies `∀ t, 2 * y (t + 1) = 3 * y t + rsGapEps K t`. -/
theorem rudin_shapiro_no_positive_orbit {K : ℕ} (hK : 1 ≤ K)
    (y : ℕ → ℕ)
    (horb : ∀ t : ℕ, 2 * y (t + 1) = 3 * y t + rsGapEps K t) :
    False := by
  refine rudin_shapiro_no_rational_orbit hK (q := 1) (by decide : Odd 1) (fun t => (y t : ℤ)) ?_
  intro t
  have h : ((2 * y (t + 1) : ℕ) : ℤ) = ((3 * y t + rsGapEps K t : ℕ) : ℤ) := by
    exact_mod_cast horb t
  simpa using h

end RudinShapiroSym2MahlerExclusion
