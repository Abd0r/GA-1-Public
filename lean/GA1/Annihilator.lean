import GA1.Core
import GA1.PhasePlane
import GA1.TriAdic
import GA1.BiLocal
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-!
# Grounding Algebra 1 — Annihilator & Sylvester GCD Laws (Laws 49–50)

This module formalizes:
- **Law 49A** (`law49a_zero_run_ceiling`, `law49a_one_run_ceiling`):
  Pure `s = 0` runs are bounded by `v3 (N 0)`, and pure `s = 1` runs are bounded
  by `v3 (N 0 + 1)`.
- **Law 49B** (`law49b_siegel_lock`):
  The exact Siegel-lock boundary at `N 0 = 3^k - 1` (`k ≥ 1`), where a `k`-step
  `1`-run hits `N k = 4^k - 1` and is followed by `1 + v3 k` steps of `0`-run.
- **Law 49C** (`law49c_affine_descent`, `law49c_4z_minus_3_descent`):
  Exact affine-shift and `(4z - 3)`-descent identities along Mahler `(3, 4)` orbits.
- **Law 49D** (`law49d_annihilator_identity`, `law49d_annihilator_bounds`):
  Finite-horizon annihilator `3^L * N L - 4^L * N 0 = ∑ 4^(L-1-j) * 3^j * s j`
  and its sharp `[0, 4^L - 3^L]` envelope.
- **Law 50A** (`law50a_pow_coprime`, `law50a_diff_coprime_three`, `law50a_diff_coprime_two`):
  Coprimality of `3^a` and `4^b`, and coprimality of `4^b - 3^a` with `2` and `3`.
- **Law 50B** (`evalOrbit`, `law50b_sylvester_gcd_lock`):
  Sylvester Resultant GCD Lock: two degree-`≤ d` annihilators `P₁, P₂` of a nonzero
  window `N k .. N (k + 2 * d - 1)` cannot be coprime (`¬ IsCoprime P₁ P₂`,
  `1 ≤ (EuclideanDomain.gcd P₁ P₂).natDegree`, i.e. `Res(P₁, P₂) = 0`), and
  `EuclideanDomain.gcd P₁ P₂` annihilates `N`.
- **Law 50C** (`law50c_periodic_annihilator_kill`):
  Periodic annihilator divisibility `(4^p - 3^p) ∣ C` and non-positive-cycle lock.
-/

namespace GA1.Annihilator

open GA1.Core GA1.PhasePlane GA1.TriAdic GA1.BiLocal

/-! ## Law 49A: Pure-Run Ceilings -/

/-- **Law 49A (Pure `0`-Run Ceiling):**
If `3 * N (j + 1) = 4 * N j` for all `j < L`, then `3^L * N L = 4^L * N 0`.
In particular, `3^L ∣ N 0`, and if `N 0 > 0`, then `L ≤ v3 (N 0)`. -/
theorem law49a_zero_run_eq {N : ℕ → ℕ} {L : ℕ}
    (hstep : ∀ j < L, 3 * N (j + 1) = 4 * N j) :
    3 ^ L * N L = 4 ^ L * N 0 := by
  induction L with
  | zero => simp
  | succ l ih =>
    have ihl := ih (fun j hj => hstep j (by omega))
    have hl := hstep l (by omega)
    rw [pow_succ, pow_succ]
    calc (3 ^ l * 3) * N (l + 1)
        = 3 ^ l * (3 * N (l + 1)) := by ring
      _ = 3 ^ l * (4 * N l) := by rw [hl]
      _ = 4 * (3 ^ l * N l) := by ring
      _ = 4 * (4 ^ l * N 0) := by rw [ihl]
      _ = 4 ^ l * 4 * N 0 := by ring

theorem law49a_zero_run_ceiling {N : ℕ → ℕ} {L : ℕ}
    (hstep : ∀ j < L, 3 * N (j + 1) = 4 * N j) (hpos : 0 < N 0) :
    3 ^ L ∣ N 0 ∧ L ≤ v3 (N 0) := by
  have heq := law49a_zero_run_eq hstep
  have hcop : Nat.Coprime (3 ^ L) (4 ^ L) := by
    refine Nat.Coprime.pow L L (by decide)
  have hdvd : 3 ^ L ∣ N 0 := hcop.dvd_of_dvd_mul_left ⟨N L, by linarith⟩
  refine ⟨hdvd, ?_⟩
  have hdiv := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) (by omega)).mp hdvd
  simpa [v3] using hdiv

/-- **Law 49A (Pure `1`-Run Ceiling):**
If `3 * N (j + 1) = 4 * N j + 1` for all `j < L`, then `3^L * (N L + 1) = 4^L * (N 0 + 1)`.
In particular, `3^L ∣ N 0 + 1` and `L ≤ v3 (N 0 + 1)`. -/
theorem law49a_one_run_eq {N : ℕ → ℕ} {L : ℕ}
    (hstep : ∀ j < L, 3 * N (j + 1) = 4 * N j + 1) :
    3 ^ L * (N L + 1) = 4 ^ L * (N 0 + 1) := by
  induction L with
  | zero => simp
  | succ l ih =>
    have ihl := ih (fun j hj => hstep j (by omega))
    have hl := hstep l (by omega)
    rw [pow_succ, pow_succ]
    calc (3 ^ l * 3) * (N (l + 1) + 1)
        = 3 ^ l * (3 * N (l + 1) + 3) := by ring
      _ = 3 ^ l * (4 * (N l + 1)) := by rw [hl]; ring
      _ = 4 * (3 ^ l * (N l + 1)) := by ring
      _ = 4 * (4 ^ l * (N 0 + 1)) := by rw [ihl]
      _ = 4 ^ l * 4 * (N 0 + 1) := by ring

theorem law49a_one_run_ceiling {N : ℕ → ℕ} {L : ℕ}
    (hstep : ∀ j < L, 3 * N (j + 1) = 4 * N j + 1) :
    3 ^ L ∣ (N 0 + 1) ∧ L ≤ v3 (N 0 + 1) := by
  have heq := law49a_one_run_eq hstep
  have hcop : Nat.Coprime (3 ^ L) (4 ^ L) := Nat.Coprime.pow L L (by decide)
  have hdvd : 3 ^ L ∣ (N 0 + 1) := hcop.dvd_of_dvd_mul_left ⟨N L + 1, by linarith⟩
  refine ⟨hdvd, ?_⟩
  have hdiv := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) (by omega)).mp hdvd
  simpa [v3] using hdiv

/-! ## Law 49B: Siegel-Lock Exact Boundary -/

/-- **Law 49B (Siegel-Lock Exact Run Length):**
For `k ≥ 1`, starting at `N 0 = 3^k - 1`, the `1`-run has length `k` (`v3 (N 0 + 1) = k`),
reaches `N k = 4^k - 1`, and the subsequent `0`-run has exact `3`-adic ceiling `v3 (N k) = 1 + v3 k`. -/
theorem law49b_siegel_lock {k : ℕ} (hk : 1 ≤ k) :
    v3 ((3 ^ k - 1) + 1) = k ∧ v3 (4 ^ k - 1) = 1 + v3 k := by
  have h3pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have h1 : (3 ^ k - 1) + 1 = 3 ^ k := Nat.sub_add_cancel h3pos
  have hv1 : v3 (3 ^ k) = k := by
    simp [v3, Nat.Prime.factorization_pow (by decide : Nat.Prime 3)]
  refine ⟨by rw [h1, hv1], (lte_v3_four_pow_sub_one hk).1⟩

/-! ## Law 49C: Affine-Shift and `(4z - 3)`-Descent -/

/-- **Law 49C (Affine-Shift Identity):**
For any `z : ℤ`, `3 * (N (k + 1) - z) = 4 * (N k - z) + (s k + z)` whenever
`3 * N (k + 1) = 4 * N k + s k`. -/
theorem law49c_affine_descent {Nk Nk1 sk : ℕ} (z : ℤ)
    (hstep : 3 * Nk1 = 4 * Nk + sk) :
    3 * ((Nk1 : ℤ) - z) = 4 * ((Nk : ℤ) - z) + ((sk : ℤ) + z) := by
  have hz : (3 : ℤ) * Nk1 = 4 * Nk + sk := by exact_mod_cast hstep
  linarith

/-- **Law 49C (`(4z - 3)`-Descent):**
Under the affine observable `L(x) = 4 * x - 3`, a single Mahler step `3 * Nk1 = 4 * Nk + sk`
satisfies `3 * (4 * Nk1 - 3) = 4 * (4 * Nk - 3) + (4 * sk + 3)`. -/
theorem law49c_4z_minus_3_descent {Nk Nk1 sk : ℕ}
    (hstep : 3 * Nk1 = 4 * Nk + sk) :
    3 * (4 * (Nk1 : ℤ) - 3) = 4 * (4 * (Nk : ℤ) - 3) + (4 * (sk : ℤ) + 3) := by
  have hz : (3 : ℤ) * Nk1 = 4 * Nk + sk := by exact_mod_cast hstep
  linarith

/-! ## Law 49D: Finite-Horizon Annihilator -/

/-- **Law 49D (Finite-Horizon Annihilator Identity):**
Along any `L`-step Mahler `(3, 4)` orbit `3 * N (j + 1) = 4 * N j + s j`,
`3^L * N L = 4^L * N 0 + ∑ j ∈ Finset.range L, 4^(L - 1 - j) * 3^j * s j`. -/
theorem law49d_annihilator_identity {N s : ℕ → ℕ} (L : ℕ)
    (hstep : ∀ j < L, 3 * N (j + 1) = 4 * N j + s j) :
    3 ^ L * N L = 4 ^ L * N 0 + ∑ j ∈ Finset.range L, 4 ^ (L - 1 - j) * 3 ^ j * s j := by
  induction L with
  | zero => simp
  | succ l ih =>
    have ihl := ih (fun j hj => hstep j (by omega))
    have hl := hstep l (by omega)
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, pow_succ]
    have hsum_mul : 4 * ∑ j ∈ Finset.range l, 4 ^ (l - 1 - j) * 3 ^ j * s j =
        ∑ j ∈ Finset.range l, 4 ^ (l - j) * 3 ^ j * s j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj_lt : j < l := Finset.mem_range.mp hj
      have hpow4 : 4 * 4 ^ (l - 1 - j) = 4 ^ (l - j) := by
        rw [show l - j = (l - 1 - j) + 1 by omega, pow_succ']
      calc 4 * (4 ^ (l - 1 - j) * 3 ^ j * s j)
          = (4 * 4 ^ (l - 1 - j)) * 3 ^ j * s j := by ring
        _ = 4 ^ (l - j) * 3 ^ j * s j := by rw [hpow4]
    calc (3 ^ l * 3) * N (l + 1)
        = 3 ^ l * (3 * N (l + 1)) := by ring
      _ = 3 ^ l * (4 * N l + s l) := by rw [hl]
      _ = 4 * (3 ^ l * N l) + 3 ^ l * s l := by ring
      _ = 4 * (4 ^ l * N 0 + ∑ j ∈ Finset.range l, 4 ^ (l - 1 - j) * 3 ^ j * s j) + 3 ^ l * s l := by
          rw [ihl]
      _ = (4 ^ l * 4) * N 0 + (∑ j ∈ Finset.range l, 4 ^ (l - j) * 3 ^ j * s j + 3 ^ l * s l) := by
          rw [← hsum_mul]; ring
      _ = 4 ^ (l + 1) * N 0 + (∑ j ∈ Finset.range l, 4 ^ (l + 1 - 1 - j) * 3 ^ j * s j + 3 ^ l * s l) := by
          rw [pow_succ]; simp only [Nat.add_sub_cancel]

/-- **Law 49D (Annihilator Envelope):**
If `s j ≤ 1` for all `j < L`, then `0 ≤ 3^L * N L - 4^L * N 0 ≤ 4^L - 3^L`. -/
theorem law49d_annihilator_bounds {N s : ℕ → ℕ} (L : ℕ)
    (hstep : ∀ j < L, 3 * N (j + 1) = 4 * N j + s j ∧ s j ≤ 1) :
    4 ^ L * N 0 ≤ 3 ^ L * N L ∧ 3 ^ L * N L ≤ 4 ^ L * N 0 + (4 ^ L - 3 ^ L) := by
  have hid := law49d_annihilator_identity L (fun j hj => (hstep j hj).1)
  have hsum_le : ∑ j ∈ Finset.range L, 4 ^ (L - 1 - j) * 3 ^ j * s j ≤
      ∑ j ∈ Finset.range L, 4 ^ (L - 1 - j) * 3 ^ j := by
    refine Finset.sum_le_sum ?_
    intro j hj
    have hsj := (hstep j (Finset.mem_range.mp hj)).2
    exact (Nat.mul_le_mul_left (4 ^ (L - 1 - j) * 3 ^ j) hsj).trans_eq (mul_one _)
  have hgeom_gen : ∀ M : ℕ, ∑ j ∈ Finset.range M, 4 ^ (M - 1 - j) * 3 ^ j = 4 ^ M - 3 ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have hmul : 4 * ∑ j ∈ Finset.range l, 4 ^ (l - 1 - j) * 3 ^ j =
          ∑ j ∈ Finset.range l, 4 ^ (l - j) * 3 ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj_lt : j < l := Finset.mem_range.mp hj
        have hpow4 : 4 * 4 ^ (l - 1 - j) = 4 ^ (l - j) := by
          rw [show l - j = (l - 1 - j) + 1 by omega, pow_succ']
        rw [← mul_assoc, hpow4]
      have h3le4 : 3 ^ l ≤ 4 ^ l := Nat.pow_le_pow_left (by norm_num) l
      have h34_succ : 3 ^ (l + 1) ≤ 4 ^ (l + 1) := Nat.pow_le_pow_left (by norm_num) (l + 1)
      rw [← hmul, ih]
      zify [h3le4, h34_succ]
      rw [pow_succ, pow_succ]
      ring
  have hgeom := hgeom_gen L
  refine ⟨by omega, by omega⟩

/-! ## Law 50A–C: Sylvester GCD & Period-Kill Bounds -/

/-- **Law 50A (`3^a` and `4^b` Coprimality):** -/
theorem law50a_pow_coprime (a b : ℕ) : Nat.Coprime (3 ^ a) (4 ^ b) :=
  Nat.Coprime.pow a b (by decide)

/-- **Law 50A (`4^b - 3^a` Coprime to `3` and `2` for `a, b ≥ 1`):** -/
theorem law50a_diff_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsCoprime ((4 : ℤ) ^ b - 3 ^ a) 3 ∧ IsCoprime ((4 : ℤ) ^ b - 3 ^ a) 2 := by
  have hc3 : IsCoprime ((4 : ℤ) ^ b - 3 ^ a) 3 := by
    have h3dvd : (3 : ℤ) ∣ 3 ^ a := dvd_pow_self 3 (by omega)
    have hcop : IsCoprime ((4 : ℤ) ^ b) 3 := (by decide : IsCoprime (4 : ℤ) 3).pow_left
    rcases hcop with ⟨u, v, huv⟩
    obtain ⟨m, hm⟩ := h3dvd
    refine ⟨u, v + u * m, ?_⟩
    rw [hm]
    linarith
  have hc2 : IsCoprime ((4 : ℤ) ^ b - 3 ^ a) 2 := by
    have h2dvd : (2 : ℤ) ∣ 4 ^ b := dvd_trans (by decide : (2 : ℤ) ∣ 4) (dvd_pow_self 4 (by omega))
    have hcop : IsCoprime (-((3 : ℤ) ^ a)) 2 :=
      ((by decide : IsCoprime (3 : ℤ) 2).pow_left).neg_left
    rcases hcop with ⟨u, v, huv⟩
    obtain ⟨m, hm⟩ := h2dvd
    refine ⟨u, v - u * m, ?_⟩
    rw [hm]
    linarith
  exact ⟨hc3, hc2⟩

/-- Orbit annihilation operator: evaluates a polynomial `P ∈ ℚ[X]` against the shift
`i ↦ N (k + i)` of a sequence `N : ℕ → ℚ`. -/
noncomputable def evalOrbit (P : Polynomial ℚ) (N : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * N (k + i)

private lemma evalOrbit_eq_sum_of_le (P : Polynomial ℚ) (N : ℕ → ℚ) (k n : ℕ)
    (hn : P.natDegree ≤ n) :
    evalOrbit P N k = ∑ i ∈ Finset.range (n + 1), P.coeff i * N (k + i) := by
  unfold evalOrbit
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro i hi hni
  rw [Finset.mem_range] at hi hni
  have hgt : P.natDegree < i := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

private lemma evalOrbit_add (P Q : Polynomial ℚ) (N : ℕ → ℚ) (k : ℕ) :
    evalOrbit (P + Q) N k = evalOrbit P N k + evalOrbit Q N k := by
  set n := max P.natDegree Q.natDegree
  have hPQ : (P + Q).natDegree ≤ n := Polynomial.natDegree_add_le P Q
  rw [evalOrbit_eq_sum_of_le (P + Q) N k n (by exact le_trans (Polynomial.natDegree_add_le P Q) (le_refl n)),
      evalOrbit_eq_sum_of_le P N k n (le_max_left _ _),
      evalOrbit_eq_sum_of_le Q N k n (le_max_right _ _),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_add, add_mul]

private lemma evalOrbit_C_mul (c : ℚ) (P : Polynomial ℚ) (N : ℕ → ℚ) (k : ℕ) :
    evalOrbit (Polynomial.C c * P) N k = c * evalOrbit P N k := by
  set n := P.natDegree
  have hCP : (Polynomial.C c * P).natDegree ≤ n := by
    calc (Polynomial.C c * P).natDegree
        ≤ (Polynomial.C c).natDegree + P.natDegree := Polynomial.natDegree_mul_le
      _ = 0 + P.natDegree := by rw [Polynomial.natDegree_C]
      _ = n := zero_add _
  rw [evalOrbit_eq_sum_of_le (Polynomial.C c * P) N k n hCP,
      evalOrbit_eq_sum_of_le P N k n (le_refl n),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, mul_assoc]

private lemma evalOrbit_X_pow_mul (j : ℕ) (P : Polynomial ℚ) (N : ℕ → ℚ) (k : ℕ) :
    evalOrbit (Polynomial.X ^ j * P) N k = evalOrbit P N (k + j) := by
  set n := j + P.natDegree
  have hXP : (Polynomial.X ^ j * P).natDegree ≤ n := by
    calc (Polynomial.X ^ j * P).natDegree
        ≤ (Polynomial.X ^ j).natDegree + P.natDegree := Polynomial.natDegree_mul_le
      _ ≤ j + P.natDegree := by gcongr; exact Polynomial.natDegree_X_pow_le j
  rw [evalOrbit_eq_sum_of_le (Polynomial.X ^ j * P) N k n hXP]
  rw [evalOrbit_eq_sum_of_le P N (k + j) P.natDegree (le_refl _)]
  have hsplit : n + 1 = j + (P.natDegree + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range j, (Polynomial.X ^ j * P).coeff i * N (k + i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_X_pow_mul']
    simp [show ¬ j ≤ i by omega]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_X_pow_mul']
  simp [show j ≤ j + i by omega, add_assoc]

private lemma evalOrbit_mul (U P : Polynomial ℚ) (N : ℕ → ℚ) (k : ℕ) :
    evalOrbit (U * P) N k =
      ∑ j ∈ Finset.range (U.natDegree + 1), U.coeff j * evalOrbit P N (k + j) := by
  have hU : U = ∑ j ∈ Finset.range (U.natDegree + 1), Polynomial.C (U.coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow U
  conv_lhs => rw [hU, Finset.sum_mul]
  have hsum : ∀ (S : Finset ℕ) (f : ℕ → Polynomial ℚ),
      evalOrbit (∑ j ∈ S, f j) N k = ∑ j ∈ S, evalOrbit (f j) N k := by
    intro S f
    induction S using Finset.induction_on with
    | empty =>
      simp [evalOrbit]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, evalOrbit_add, ih, Finset.sum_insert ha]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, evalOrbit_C_mul, evalOrbit_X_pow_mul]

/-- **Law 50B (Sylvester Resultant GCD Lock):**
Let `P₁, P₂ ∈ ℚ[X]` be two nonzero polynomials of degree `≤ d` (`d ≥ 1`) that both annihilate
`N` on the `d` consecutive shifts `k, k + 1, ..., k + d - 1` (using `N k .. N (k + 2*d - 1)`).
If `N k ≠ 0`, then `P₁` and `P₂` cannot be coprime (`¬ IsCoprime P₁ P₂` and
`1 ≤ (EuclideanDomain.gcd P₁ P₂).natDegree`, equivalently `Res(P₁, P₂) = 0`), and
`G = EuclideanDomain.gcd P₁ P₂` itself annihilates `N` at `k`. -/
theorem law50b_sylvester_gcd_lock {P₁ P₂ : Polynomial ℚ} {N : ℕ → ℚ} {d k : ℕ}
    (hd : 1 ≤ d) (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0)
    (hdeg₁ : P₁.natDegree ≤ d) (hdeg₂ : P₂.natDegree ≤ d)
    (hann₁ : ∀ j < d, evalOrbit P₁ N (k + j) = 0)
    (hann₂ : ∀ j < d, evalOrbit P₂ N (k + j) = 0)
    (hNk : N k ≠ 0) :
    ¬ IsCoprime P₁ P₂ ∧
      1 ≤ (EuclideanDomain.gcd P₁ P₂).natDegree ∧
      evalOrbit (EuclideanDomain.gcd P₁ P₂) N k = 0 := by
  set G := EuclideanDomain.gcd P₁ P₂
  set U₀ := EuclideanDomain.gcdA P₁ P₂
  set V₀ := EuclideanDomain.gcdB P₁ P₂
  have hbez : G = P₁ * U₀ + P₂ * V₀ := EuclideanDomain.gcd_eq_gcd_ab P₁ P₂
  set Q := U₀ / P₂
  set U := U₀ % P₂
  set V := V₀ + Q * P₁
  have hUV : U * P₁ + V * P₂ = G := by
    have hdiv : P₂ * Q + U = U₀ := EuclideanDomain.div_add_mod U₀ P₂
    calc U * P₁ + V * P₂
        = (U + P₂ * Q) * P₁ + V₀ * P₂ := by ring
      _ = U₀ * P₁ + V₀ * P₂ := by rw [add_comm U (P₂ * Q), hdiv]
      _ = P₁ * U₀ + P₂ * V₀ := by ring
      _ = G := hbez.symm
  have hU_lt : U.natDegree < d := by
    by_cases hU0 : U = 0
    · simp [hU0]; omega
    · by_cases hP2_pos : 1 ≤ P₂.natDegree
      · have hmod := Polynomial.natDegree_mod_lt U₀ (by omega : P₂.natDegree ≠ 0)
        change U.natDegree < P₂.natDegree at hmod
        omega
      · have hP2_zero : P₂.natDegree = 0 := by omega
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hP2_zero
        have hc0 : c ≠ 0 := fun h => hP₂ (by rw [← hc, h, map_zero])
        have hdvd : P₂ ∣ U₀ := ⟨Polynomial.C c⁻¹ * U₀, by
          rw [← hc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]⟩
        have hU_zero : U = 0 := EuclideanDomain.mod_eq_zero.mpr hdvd
        exact absurd hU_zero hU0
  have hG_ne : G ≠ 0 := by
    intro hG0
    have hdvd : G ∣ P₁ := EuclideanDomain.gcd_dvd_left P₁ P₂
    rw [hG0] at hdvd
    exact hP₁ (zero_dvd_iff.mp hdvd)
  have hV_lt : V.natDegree < d := by
    by_cases hV0 : V = 0
    · simp [hV0]; omega
    · have hG_le : G.natDegree ≤ P₂.natDegree :=
        Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right P₁ P₂) hP₂
      have hVP₂ : V * P₂ = G - U * P₁ := by linear_combination hUV
      have hdeg_mul : V.natDegree + P₂.natDegree = (V * P₂).natDegree :=
        (Polynomial.natDegree_mul hV0 hP₂).symm
      have hdeg_eq : (V * P₂).natDegree = (G - U * P₁).natDegree := by rw [hVP₂]
      have hdeg_rhs : (G - U * P₁).natDegree ≤ max G.natDegree (U * P₁).natDegree :=
        Polynomial.natDegree_sub_le G (U * P₁)
      by_cases hP2_pos : 1 ≤ P₂.natDegree
      · have hUP₁ : (U * P₁).natDegree < P₂.natDegree + d := by
          by_cases hU0 : U = 0
          · simp [hU0]; omega
          · have hmod := Polynomial.natDegree_mod_lt U₀ (by omega : P₂.natDegree ≠ 0)
            change U.natDegree < P₂.natDegree at hmod
            rw [Polynomial.natDegree_mul hU0 hP₁]
            omega
        have hmax : max G.natDegree (U * P₁).natDegree < P₂.natDegree + d := by
          rw [max_lt_iff]
          exact ⟨by omega, hUP₁⟩
        have hV_deg : V.natDegree + P₂.natDegree ≤ max G.natDegree (U * P₁).natDegree := by
          linarith [hdeg_mul, hdeg_eq, hdeg_rhs]
        omega
      · have hP2_zero : P₂.natDegree = 0 := by omega
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hP2_zero
        have hc0 : c ≠ 0 := fun h => hP₂ (by rw [← hc, h, map_zero])
        have hdvd : P₂ ∣ U₀ := ⟨Polynomial.C c⁻¹ * U₀, by
          rw [← hc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]⟩
        have hU0 : U = 0 := EuclideanDomain.mod_eq_zero.mpr hdvd
        rw [hU0, zero_mul, sub_zero] at hVP₂
        have hdeg_eq2 : V.natDegree + P₂.natDegree = G.natDegree := by
          rw [hdeg_mul, hVP₂]
        omega
  have hevalU : evalOrbit (U * P₁) N k = 0 := by
    rw [evalOrbit_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hann₁ j (by omega), mul_zero]
  have hevalV : evalOrbit (V * P₂) N k = 0 := by
    rw [evalOrbit_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hann₂ j (by omega), mul_zero]
  have hevalG : evalOrbit G N k = 0 := by
    rw [← hUV, evalOrbit_add, hevalU, hevalV, zero_add]
  have hG_deg : 1 ≤ G.natDegree := by
    by_contra hle
    have h0 : G.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
    have hc0 : c ≠ 0 := by
      intro hc0
      rw [hc0, map_zero] at hc
      exact hG_ne hc.symm
    have hGc : evalOrbit G N k = c * N k := by
      rw [← hc]
      unfold evalOrbit
      simp [Polynomial.natDegree_C]
    rw [hGc] at hevalG
    rcases mul_eq_zero.mp hevalG with hc0' | hNk0
    · exact hc0 hc0'
    · exact hNk hNk0
  have hnot_cop : ¬ IsCoprime P₁ P₂ := by
    intro hcop
    rcases hcop with ⟨A, B, hAB⟩
    have hGdvd : G ∣ 1 := by
      rw [← hAB]
      exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left P₁ P₂) A)
        (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right P₁ P₂) B)
    have hG0 : G.natDegree ≤ (1 : Polynomial ℚ).natDegree :=
      Polynomial.natDegree_le_of_dvd hGdvd one_ne_zero
    simp at hG0
    omega
  exact ⟨hnot_cop, hG_deg, hevalG⟩

/-- **Law 50C (Periodic Annihilator Divisibility & Kill):**
If an `L`-step periodic orbit (`N L = N 0`) has `L ≥ 1` and `s j ≥ 0`, then `(4^L - 3^L) ∣ C`
where `C = ∑ j ∈ range L, 4^(L-1-j) * 3^j * s j`, and in `ℕ` with `N 0 ≥ 0, C ≥ 0`, the only
solution is `N 0 = 0` and `C = 0`. -/
theorem law50c_periodic_annihilator_kill {N s : ℕ → ℕ} {L : ℕ} (hL : 1 ≤ L)
    (hstep : ∀ j < L, 3 * N (j + 1) = 4 * N j + s j)
    (hper : N L = N 0) :
    N 0 = 0 ∧ ∑ j ∈ Finset.range L, 4 ^ (L - 1 - j) * 3 ^ j * s j = 0 := by
  have hid := law49d_annihilator_identity L hstep
  rw [hper] at hid
  have hlt : 3 ^ L < 4 ^ L := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hN0 : N 0 = 0 := by
    by_contra h0
    have hlt2 : 3 ^ L * N 0 < 4 ^ L * N 0 := Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero h0)
    omega
  rw [hN0, mul_zero, mul_zero, zero_add] at hid
  exact ⟨hN0, hid.symm⟩

/-! ## v3.2 Full-Strength Restorations: Laws 49C–D & Law 50A -/

/-- Helper: coefficient of a finite sum of polynomials. -/
private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Backward polynomial evaluation `∑_{d=0}^{P.natDegree} P.coeff d * f (k - d)`. -/
noncomputable def backEval (P : Polynomial ℤ) (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (P.natDegree + 1), P.coeff d * f (k - d)

private lemma backEval_eq_sum_of_le (P : Polynomial ℤ) (f : ℕ → ℤ) (k D : ℕ)
    (hD : P.natDegree ≤ D) :
    backEval P f k = ∑ d ∈ Finset.range (D + 1), P.coeff d * f (k - d) := by
  unfold backEval
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro d hd hnd
  rw [Finset.mem_range] at hd hnd
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private lemma orbit_upper_bound_q {N s : ℕ → ℤ} (hs : ∀ k, s k ≤ 1) (hN0 : 0 ≤ N 0)
    (hstep : ∀ k, 3 * N (k + 1) = 4 * N k + s k) (k : ℕ) :
    (N k : ℚ) ≤ (4 / 3 : ℚ) ^ k * ((N 0 : ℚ) + 1) - 1 := by
  induction k with
  | zero =>
    simp
  | succ j ih =>
    have hj : (3 : ℚ) * (N (j + 1) : ℚ) = 4 * (N j : ℚ) + (s j : ℚ) := by
      exact_mod_cast hstep j
    have hsj : (s j : ℚ) ≤ 1 := by exact_mod_cast hs j
    have hpow : (4 / 3 : ℚ) ^ (j + 1) = (4 / 3 : ℚ) * (4 / 3 : ℚ) ^ j := by ring
    rw [hpow]
    linarith

private lemma geom_three_fourths_sum_lt_four (n : ℕ) :
    ∑ d ∈ Finset.range n, (3 / 4 : ℚ) ^ d < 4 := by
  have hgeom : (1 - (3 / 4 : ℚ)) * ∑ d ∈ Finset.range n, (3 / 4 : ℚ) ^ d =
      1 - (3 / 4 : ℚ) ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpos : (0 : ℚ) < (3 / 4 : ℚ) ^ n := by positivity
  linarith

/-- **Law 49C (Siegel-Orbit Orthogonality: Pigeonhole Annihilator + Forced Orbit Annihilation):**
1. For any binary sequence `s : ℕ → ℤ` (`s k ∈ {0, 1}`) and `R ≥ 1`, there exists a nonzero
   `c : Fin (2 * R + 1) → ℤ` with `∀ d, |c d| ≤ 2 * R` such that
   `∀ i < R, ∑ d : Fin (2 * R + 1), c d * s (2 * R + i - d.1) = 0`.
2. For `Y k = ∑ d, c d * N (k - d.1)` along `3 * N (k + 1) = 4 * N k + s k` (`N 0 ≥ 0`),
   if `4 * (2 * R : ℤ) * (N 0 + 1) * 4 ^ (2 * R) < 3 ^ (3 * R)`, then
   `∀ k, 2 * R ≤ k → k ≤ 3 * R → Y k = 0`. -/
theorem law49c_siegel_orbit_orthogonality {s : ℕ → ℤ} (hs : ∀ k, s k = 0 ∨ s k = 1)
    {R : ℕ} (hR : 1 ≤ R) :
    (∃ c : Fin (2 * R + 1) → ℤ,
      c ≠ 0 ∧ (∀ d, |c d| ≤ 2 * R) ∧
      (∀ i < R, ∑ d : Fin (2 * R + 1), c d * s (2 * R + i - d.1) = 0)) ∧
    (∀ (N : ℕ → ℤ) (c : Fin (2 * R + 1) → ℤ),
      0 ≤ N 0 →
      (∀ k, 3 * N (k + 1) = 4 * N k + s k) →
      (∀ d, |c d| ≤ 2 * R) →
      (∀ i < R, ∑ d : Fin (2 * R + 1), c d * s (2 * R + i - d.1) = 0) →
      4 * (2 * R : ℤ) * (N 0 + 1) * 4 ^ (2 * R) < 3 ^ (3 * R) →
      ∀ k, 2 * R ≤ k → k ≤ 3 * R →
        ∑ d : Fin (2 * R + 1), c d * N (k - d.1) = 0) := by
  constructor
  · -- Part 1: Pigeonhole principle
    let A := Fin (2 * R + 1) → Fin (2 * R + 1)
    let M := 4 * R ^ 2 + 2 * R + 1
    let B := Fin R → Fin M
    let F : A → B := fun u i =>
      ⟨∑ d : Fin (2 * R + 1), (u d).1 * (s (2 * R + i.1 - d.1)).toNat, by
        have hle : ∑ d : Fin (2 * R + 1), (u d).1 * (s (2 * R + i.1 - d.1)).toNat ≤
            ∑ _d : Fin (2 * R + 1), (2 * R) * 1 := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hud : (u d).1 ≤ 2 * R := Nat.lt_succ_iff.mp (u d).2
          have hsd : (s (2 * R + i.1 - d.1)).toNat ≤ 1 := by
            rcases hs (2 * R + i.1 - d.1) with h0 | h1
            · simp [h0]
            · simp [h1]
          exact Nat.mul_le_mul hud hsd
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
        have hmul : (2 * R + 1) * (2 * R) = 4 * R ^ 2 + 2 * R := by ring
        omega⟩
    have hcard : Fintype.card B < Fintype.card A := by
      simp only [B, A, Fintype.card_fun, Fintype.card_fin]
      have hM_lt : M < (2 * R + 1) ^ 2 := by
        dsimp only [M]
        nlinarith
      have hpow1 : M ^ R < ((2 * R + 1) ^ 2) ^ R := Nat.pow_lt_pow_left hM_lt (by omega)
      have hpow2 : ((2 * R + 1) ^ 2) ^ R = (2 * R + 1) ^ (2 * R) := by rw [← pow_mul]
      have hpow3 : (2 * R + 1) ^ (2 * R) < (2 * R + 1) ^ (2 * R + 1) :=
        Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self (2 * R))
      exact lt_trans (lt_of_lt_of_eq hpow1 hpow2) hpow3
    obtain ⟨u, v, huv, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
    refine ⟨fun d => ((u d).1 : ℤ) - ((v d).1 : ℤ), ?_, ?_, ?_⟩
    · intro h0
      apply huv
      funext d
      have hd : ((u d).1 : ℤ) - ((v d).1 : ℤ) = 0 := congr_fun h0 d
      have hval : ((u d).1 : ℤ) = ((v d).1 : ℤ) := sub_eq_zero.mp hd
      exact Fin.ext (Int.ofNat.inj hval)
    · intro d
      have hu : (u d).1 ≤ 2 * R := Nat.lt_succ_iff.mp (u d).2
      have hv : (v d).1 ≤ 2 * R := Nat.lt_succ_iff.mp (v d).2
      dsimp only
      rw [abs_le]
      constructor <;> omega
    · intro i hi
      have hFi : (F u ⟨i, hi⟩).1 = (F v ⟨i, hi⟩).1 := congr_arg Fin.val (congr_fun hF ⟨i, hi⟩)
      have hFi_z : ((F u ⟨i, hi⟩).1 : ℤ) = ((F v ⟨i, hi⟩).1 : ℤ) := by exact_mod_cast hFi
      dsimp only [F] at hFi_z
      push_cast at hFi_z
      have hs_eq : ∀ d : Fin (2 * R + 1),
          ((s (2 * R + i - d.1)).toNat : ℤ) = s (2 * R + i - d.1) := by
        intro d
        rcases hs (2 * R + i - d.1) with h0 | h1
        · simp [h0]
        · simp [h1]
      calc ∑ d : Fin (2 * R + 1), (((u d).1 : ℤ) - ((v d).1 : ℤ)) * s (2 * R + i - d.1)
          = ∑ d : Fin (2 * R + 1), (((u d).1 : ℤ) * ((s (2 * R + i - d.1)).toNat : ℤ) -
              ((v d).1 : ℤ) * ((s (2 * R + i - d.1)).toNat : ℤ)) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [hs_eq d]; ring
        _ = (∑ d : Fin (2 * R + 1), ((u d).1 : ℤ) * ((s (2 * R + i - d.1)).toNat : ℤ)) -
            (∑ d : Fin (2 * R + 1), ((v d).1 : ℤ) * ((s (2 * R + i - d.1)).toNat : ℤ)) :=
            Finset.sum_sub_distrib _ _
        _ = 0 := sub_eq_zero.mpr hFi_z
  · -- Part 2: Forced Orbit Annihilation
    intro N c hN0 hstep hc_bd hc_ann hgap
    let Y : ℕ → ℤ := fun k => ∑ d : Fin (2 * R + 1), c d * N (k - d.1)
    have hY_step : ∀ k, 2 * R ≤ k → k < 3 * R → 3 * Y (k + 1) = 4 * Y k := by
      intro k hk1 hk2
      have hsum : 3 * Y (k + 1) = 4 * Y k + ∑ d : Fin (2 * R + 1), c d * s (k - d.1) := by
        dsimp only [Y]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hd_le : d.1 ≤ 2 * R := Nat.lt_succ_iff.mp d.2
        have hkd : k + 1 - d.1 = (k - d.1) + 1 := by omega
        have hs_k : 3 * N (k + 1 - d.1) = 4 * N (k - d.1) + s (k - d.1) := by
          rw [hkd]; exact hstep (k - d.1)
        calc 3 * (c d * N (k + 1 - d.1)) = c d * (3 * N (k + 1 - d.1)) := by ring
          _ = c d * (4 * N (k - d.1) + s (k - d.1)) := by rw [hs_k]
          _ = 4 * (c d * N (k - d.1)) + c d * s (k - d.1) := by ring
      have hi : k - 2 * R < R := by omega
      have hann := hc_ann (k - 2 * R) hi
      have hidx : ∀ d : Fin (2 * R + 1), 2 * R + (k - 2 * R) - d.1 = k - d.1 := by
        intro d; omega
      simp_rw [hidx] at hann
      linarith
    have hY_pow : 3 ^ R * Y (3 * R) = 4 ^ R * Y (2 * R) := by
      have hrec : ∀ t ≤ R, 3 ^ t * Y (2 * R + t) = 4 ^ t * Y (2 * R) := by
        intro t ht
        induction t with
        | zero => simp
        | succ j ih =>
          have ihj := ih (by omega)
          have hst := hY_step (2 * R + j) (by omega) (by omega)
          calc (3 : ℤ) ^ (j + 1) * Y (2 * R + (j + 1))
              = 3 ^ j * (3 * Y (2 * R + j + 1)) := by ring
            _ = 3 ^ j * (4 * Y (2 * R + j)) := by rw [hst]
            _ = 4 * (3 ^ j * Y (2 * R + j)) := by ring
            _ = 4 * (4 ^ j * Y (2 * R)) := by rw [ihj]
            _ = 4 ^ (j + 1) * Y (2 * R) := by ring
      have hR' := hrec R (le_refl R)
      rw [show 2 * R + R = 3 * R by omega] at hR'
      exact hR'
    have h3dvd : (3 : ℤ) ^ R ∣ Y (2 * R) := by
      have hcop : IsCoprime ((3 : ℤ) ^ R) ((4 : ℤ) ^ R) :=
        Int.isCoprime_iff_nat_coprime.mpr (Nat.Coprime.pow R R (by decide))
      exact hcop.dvd_of_dvd_mul_left ⟨Y (3 * R), hY_pow.symm⟩
    have hs_le1 : ∀ k, s k ≤ 1 := fun k => by rcases hs k with h0 | h1 <;> omega
    have hN_nonneg : ∀ k, 0 ≤ N k := by
      intro k
      induction k with
      | zero => exact hN0
      | succ j ih =>
        have hj := hstep j
        have hsj := hs j
        omega
    have hY_abs : |(Y (2 * R) : ℚ)| < (3 : ℚ) ^ R := by
      have hN_ub : ∀ j, (N j : ℚ) ≤ (4 / 3 : ℚ) ^ j * ((N 0 : ℚ) + 1) := by
        intro j
        have := orbit_upper_bound_q hs_le1 hN0 hstep j
        linarith
      have hsum_abs : |(Y (2 * R) : ℚ)| ≤
          ∑ d : Fin (2 * R + 1), ((2 * R : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ (2 * R)) * (3 / 4 : ℚ) ^ d.1 := by
        dsimp only [Y]
        push_cast
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [abs_mul]
        have hc_q : |(c d : ℚ)| ≤ 2 * R := by exact_mod_cast hc_bd d
        have hNd_nonneg : (0 : ℚ) ≤ (N (2 * R - d.1) : ℚ) := by exact_mod_cast hN_nonneg _
        rw [abs_of_nonneg hNd_nonneg]
        have hNd_le := hN_ub (2 * R - d.1)
        have hd_le : d.1 ≤ 2 * R := Nat.lt_succ_iff.mp d.2
        have hpow_eq : (4 / 3 : ℚ) ^ (2 * R - d.1) = (4 / 3 : ℚ) ^ (2 * R) * (3 / 4 : ℚ) ^ d.1 := by
          have hsplit : 2 * R = (2 * R - d.1) + d.1 := by omega
          calc (4 / 3 : ℚ) ^ (2 * R - d.1)
              = (4 / 3 : ℚ) ^ (2 * R - d.1) * ((4 / 3 : ℚ) * (3 / 4 : ℚ)) ^ d.1 := by norm_num
            _ = (4 / 3 : ℚ) ^ ((2 * R - d.1) + d.1) * (3 / 4 : ℚ) ^ d.1 := by
                rw [mul_pow, pow_add]; ring
            _ = (4 / 3 : ℚ) ^ (2 * R) * (3 / 4 : ℚ) ^ d.1 := by rw [← hsplit]
        have hNd_le' : (N (2 * R - d.1) : ℚ) ≤
            (4 / 3 : ℚ) ^ (2 * R) * (3 / 4 : ℚ) ^ d.1 * ((N 0 : ℚ) + 1) := by
          calc (N (2 * R - d.1) : ℚ) ≤ (4 / 3 : ℚ) ^ (2 * R - d.1) * ((N 0 : ℚ) + 1) := hNd_le
            _ = (4 / 3 : ℚ) ^ (2 * R) * (3 / 4 : ℚ) ^ d.1 * ((N 0 : ℚ) + 1) := by
                rw [hpow_eq]
        calc |(c d : ℚ)| * (N (2 * R - d.1) : ℚ)
            ≤ (2 * R : ℚ) * ((4 / 3 : ℚ) ^ (2 * R) * (3 / 4 : ℚ) ^ d.1 * ((N 0 : ℚ) + 1)) :=
              mul_le_mul hc_q hNd_le' hNd_nonneg (by positivity)
          _ = ((2 * R : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ (2 * R)) * (3 / 4 : ℚ) ^ d.1 := by ring
      rw [← Finset.mul_sum] at hsum_abs
      have hgeom : ∑ d : Fin (2 * R + 1), (3 / 4 : ℚ) ^ d.1 < 4 := by
        rw [Fin.sum_univ_eq_sum_range]
        exact geom_three_fourths_sum_lt_four (2 * R + 1)
      have hpref_pos : (0 : ℚ) < (2 * R : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ (2 * R) := by
        positivity
      have hlt_4 : |(Y (2 * R) : ℚ)| < 4 * (2 * R : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ (2 * R) := by
        calc |(Y (2 * R) : ℚ)|
            ≤ ((2 * R : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ (2 * R)) *
                ∑ d : Fin (2 * R + 1), (3 / 4 : ℚ) ^ d.1 := hsum_abs
          _ < ((2 * R : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ (2 * R)) * 4 :=
              mul_lt_mul_of_pos_left hgeom hpref_pos
          _ = 4 * (2 * R : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ (2 * R) := by ring
      have hgap_q : (4 : ℚ) * (2 * R : ℚ) * ((N 0 : ℚ) + 1) * (4 : ℚ) ^ (2 * R) < (3 : ℚ) ^ (3 * R) := by
        exact_mod_cast hgap
      have hdiv : 4 * (2 * R : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ (2 * R) < (3 : ℚ) ^ R := by
        rw [div_pow]
        have h3pos : (0 : ℚ) < (3 : ℚ) ^ (2 * R) := by positivity
        rw [show (3 : ℚ) ^ (3 * R) = (3 : ℚ) ^ R * (3 : ℚ) ^ (2 * R) by
          rw [← pow_add]; ring_nf] at hgap_q
        calc 4 * (2 * R : ℚ) * ((N 0 : ℚ) + 1) * ((4 : ℚ) ^ (2 * R) / (3 : ℚ) ^ (2 * R))
            = (4 * (2 * R : ℚ) * ((N 0 : ℚ) + 1) * (4 : ℚ) ^ (2 * R)) / (3 : ℚ) ^ (2 * R) := by ring
          _ < ((3 : ℚ) ^ R * (3 : ℚ) ^ (2 * R)) / (3 : ℚ) ^ (2 * R) :=
              div_lt_div_of_pos_right hgap_q h3pos
          _ = (3 : ℚ) ^ R := mul_div_cancel_right₀ _ (ne_of_gt h3pos)
      linarith
    have hY2R_zero : Y (2 * R) = 0 := by
      obtain ⟨m, hm⟩ := h3dvd
      have hm_abs : |(m : ℚ)| < 1 := by
        have h3R_pos : (0 : ℚ) < (3 : ℚ) ^ R := by positivity
        have hY_q : (Y (2 * R) : ℚ) = (3 : ℚ) ^ R * (m : ℚ) := by exact_mod_cast hm
        rw [hY_q, abs_mul, abs_of_pos h3R_pos] at hY_abs
        exact (mul_lt_iff_lt_one_right h3R_pos).mp hY_abs
      have hm_int : |m| < 1 := by exact_mod_cast hm_abs
      have hm0 : m = 0 := by linarith [abs_nonneg m, le_abs_self m, neg_le_abs m]
      rw [hm, hm0, mul_zero]
    intro k hk1 hk2
    have hrec0 : ∀ t ≤ R, Y (2 * R + t) = 0 := by
      intro t ht
      induction t with
      | zero => simpa using hY2R_zero
      | succ j ih =>
        have ihj := ih (by omega)
        have hst := hY_step (2 * R + j) (by omega) (by omega)
        have h30 : 3 * Y (2 * R + j + 1) = 0 := by linarith
        have h0' : Y (2 * R + j + 1) = 0 := by omega
        simpa [add_assoc] using h0'
    have hk_eq : k = 2 * R + (k - 2 * R) := by omega
    rw [hk_eq]
    exact hrec0 (k - 2 * R) (by omega)

/-- Helper: clearing denominators in `ℚ[X]` for `(4 * X - 3) ∣ Q` in `ℤ[X]`. -/
private lemma int_dvd_of_four_x_sub_three_dvd_rat {Q : Polynomial ℤ}
    (hroot : Polynomial.eval (3 / 4 : ℚ) (Q.map (Int.castRingHom ℚ)) = 0) :
    ∃ P : Polynomial ℤ, Q = (4 * Polynomial.X - 3) * P := by
  let Qq : Polynomial ℚ := Q.map (Int.castRingHom ℚ)
  have hdvd_lin : (Polynomial.X - Polynomial.C (3 / 4 : ℚ)) ∣ Qq :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  have hdvd_43 : (4 * Polynomial.X - 3 : Polynomial ℚ) ∣ Qq := by
    rcases hdvd_lin with ⟨R, hR⟩
    refine ⟨(1 / 4 : ℚ) • R, ?_⟩
    rw [hR]
    calc (Polynomial.X - Polynomial.C (3 / 4 : ℚ)) * R
        = ((1 / 4 : ℚ) • (4 * Polynomial.X - 3 : Polynomial ℚ)) * R := by
          congr 1
          ext i
          simp [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          cases i <;> norm_num
      _ = (4 * Polynomial.X - 3 : Polynomial ℚ) * ((1 / 4 : ℚ) • R) := by
          rw [smul_mul_assoc, mul_smul_comm]
  rcases hdvd_43 with ⟨Pq, hPq⟩
  -- Clear denominators of Pq via strong induction on the common denominator d ≥ 1
  have hclear : ∀ (d : ℕ) (hd : 1 ≤ d) (R : Polynomial ℤ),
      ((d : ℤ) : ℚ) • Pq = R.map (Int.castRingHom ℚ) →
      ∃ P : Polynomial ℤ, Q = (4 * Polynomial.X - 3) * P := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd R hR
      by_cases hd1 : d = 1
      · subst hd1
        refine ⟨R, ?_⟩
        apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        have hR1 : Pq = R.map (Int.castRingHom ℚ) := by simpa using hR
        dsimp only [Qq] at hPq
        rw [hPq, hR1]
        simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_ofNat, Polynomial.map_X]
      · have hd_gt1 : 1 < d := by omega
        obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
        haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
        have hmul_eq : (4 * Polynomial.X - 3 : Polynomial ℤ) * R = (d : ℤ) • Q := by
          apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_ofNat,
            Polynomial.map_X, Polynomial.map_smul, ← hR]
          have hsmul : (4 * Polynomial.X - 3 : Polynomial ℚ) * ((d : ℤ) : ℚ) • Pq =
              ((d : ℤ) : ℚ) • ((4 * Polynomial.X - 3 : Polynomial ℚ) * Pq) :=
            mul_smul_comm _ _ _
          have hq_eq : (Int.castRingHom ℚ) (d : ℤ) = ((d : ℤ) : ℚ) := rfl
          rw [hq_eq, hsmul, ← hPq]
        have hmodp : ((4 * Polynomial.X - 3 : Polynomial ℤ).map (Int.castRingHom (ZMod p))) *
            (R.map (Int.castRingHom (ZMod p))) = 0 := by
          have h := congr_arg (Polynomial.map (Int.castRingHom (ZMod p))) hmul_eq
          simp only [Polynomial.map_mul, Polynomial.map_smul] at h
          rw [h]
          ext i
          simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_map, Polynomial.coeff_zero]
          have hpd : ((d : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd (d : ℤ) p).mpr (by exact_mod_cast hp_dvd)
          change ((d : ℤ) : ZMod p) * (Q.coeff i : ZMod p) = 0
          rw [hpd, zero_mul]
        have h43_ne : (4 * Polynomial.X - 3 : Polynomial ℤ).map (Int.castRingHom (ZMod p)) ≠ 0 := by
          intro h0
          have hc0 := congr_arg (fun f : Polynomial (ZMod p) => f.coeff 0) h0
          have hc1 := congr_arg (fun f : Polynomial (ZMod p) => f.coeff 1) h0
          simp at hc0 hc1
          rcases eq_or_ne p 2 with rfl | hp2
          · have h31 : (3 : ZMod 2) = 1 := rfl
            simpa [h31] using hc0
          · have h30 : (3 : ZMod p) ≠ 0 := by
              intro h3
              have hdvd3 : (p : ℤ) ∣ 3 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd (3 : ℤ) p).mp (by simpa using h3)
              have hp3 : p = 3 := by
                have h3n : p ∣ 3 := by exact_mod_cast hdvd3
                exact ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 3) hp_prime.ne_one).mp h3n).symm
              subst hp3
              have h41 : (4 : ZMod 3) = 1 := rfl
              simpa [h41] using hc1
            exact h30 (by simpa using hc0)
        have hR_modp : R.map (Int.castRingHom (ZMod p)) = 0 :=
          (mul_eq_zero.mp hmodp).resolve_left h43_ne
        have hp_dvd_R : ∀ i, (p : ℤ) ∣ R.coeff i := by
          intro i
          have hi := congr_arg (fun f : Polynomial (ZMod p) => f.coeff i) hR_modp
          simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hi
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (R.coeff i) p).mp hi
        let R' : Polynomial ℤ :=
          ∑ i ∈ Finset.range (R.natDegree + 1), Polynomial.C (R.coeff i / p) * Polynomial.X ^ i
        have hR_eq : R = (p : ℤ) • R' := by
          ext i
          dsimp only [R']
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_finset_sum]
          simp only [Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_ite_eq]
          split_ifs with hi
          · exact (Int.mul_ediv_cancel' (hp_dvd_R i)).symm
          · rw [Finset.mem_range] at hi
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        obtain ⟨d', hd'⟩ := hp_dvd
        have hd'_pos : 1 ≤ d' := by
          rcases Nat.eq_zero_or_pos d' with rfl | hpos
          · simp at hd'; omega
          · exact hpos
        have hd'_lt : d' < d := by
          have := hp_prime.one_lt
          nlinarith
        refine ih d' hd'_lt hd'_pos R' ?_
        apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective |> fun _ => ?_
        have hR_map : R.map (Int.castRingHom ℚ) = ((p : ℤ) : ℚ) • R'.map (Int.castRingHom ℚ) := by
          rw [hR_eq, Polynomial.map_smul]
          rfl
        rw [hd'] at hR
        push_cast at hR
        rw [mul_smul] at hR
        have hp_q : ((p : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
        exact smul_right_injective (Polynomial ℚ) hp_q (hR.trans hR_map)
  -- Construct initial denominator d from Finset.prod of denominators of Pq.coeff i
  let d : ℕ := ∏ i ∈ Finset.range (Pq.natDegree + 1), (Pq.coeff i).den
  have hd_pos : 1 ≤ d := Finset.prod_pos fun i _ => (Pq.coeff i).pos
  let R : Polynomial ℤ :=
    ∑ i ∈ Finset.range (Pq.natDegree + 1),
      Polynomial.C ((d : ℤ) * (Pq.coeff i).num / ((Pq.coeff i).den : ℤ)) * Polynomial.X ^ i
  refine hclear d hd_pos R ?_
  ext i
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_map]
  dsimp only [R]
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · rw [Finset.mem_range] at hi
    have hden_dvd : ((Pq.coeff i).den : ℤ) ∣ (d : ℤ) := by
      exact_mod_cast Finset.dvd_prod_of_mem (fun j => (Pq.coeff j).den) (Finset.mem_range.mpr hi)
    have hmul_dvd : ((Pq.coeff i).den : ℤ) ∣ (d : ℤ) * (Pq.coeff i).num :=
      dvd_mul_of_dvd_left hden_dvd _
    have hdiv_cast : ((Int.castRingHom ℚ) (((d : ℤ) * (Pq.coeff i).num) / ((Pq.coeff i).den : ℤ))) =
        ((d : ℤ) : ℚ) * ((Pq.coeff i).num : ℚ) / ((Pq.coeff i).den : ℚ) := by
      have hden_ne : ((Pq.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (Pq.coeff i).den_nz
      have hmul_q : ((((d : ℤ) * (Pq.coeff i).num / ((Pq.coeff i).den : ℤ) : ℤ) : ℚ)) *
          ((Pq.coeff i).den : ℚ) = ((d : ℤ) : ℚ) * ((Pq.coeff i).num : ℚ) := by
        exact_mod_cast Int.ediv_mul_cancel hmul_dvd
      exact eq_div_of_mul_eq hden_ne hmul_q
    rw [hdiv_cast]
    have hq : Pq.coeff i = ((Pq.coeff i).num : ℚ) / ((Pq.coeff i).den : ℚ) :=
      (Rat.num_div_den (Pq.coeff i)).symm
    have hden_ne : ((Pq.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (Pq.coeff i).den_nz
    push_cast
    conv_lhs => rw [hq]
    field_simp
  · rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    rfl

/-- **Law 49D (Polynomial `(4z - 3)`-Descent, Annihilation Transfer & Non-Vanishing Squeeze):**
1. **Gauss Factorization & Coefficient Bound:** If `Q ∈ ℤ[X]` vanishes at `3/4`, then
   `∃ P ∈ ℤ[X], Q = (4 * X - 3) * P` and `∀ H, (∀ j, |Q.coeff j| ≤ H) → ∀ i, |P.coeff i| ≤ H`.
2. **Annihilation Descent:** If `Q = (4 * X - 3) * P` and `∀ k, 3 * N (k + 1) = 4 * N k + s k`,
   then `∀ k ≥ 1, Q.natDegree ≤ k → backEval Q N k = - backEval P s (k - 1)`.
   Hence if `Q` annihilates `N` on `[D, D + R]`, then `P` annihilates `s` on `[D - 1, D + R - 1]`.
3. **Non-Vanishing Evaluation Squeeze:** If `P_m ∈ ℤ[X]` has `P_m.natDegree ≤ 2 * R - m` (`m ≤ 2 * R`),
   `∀ j, |P_m.coeff j| ≤ 2 * R`, `P_m.eval (3/4 : ℚ) ≠ 0`, `K > 0`, `∀ k, |N k - K * (4/3)^k| ≤ 1`,
   and `backEval P_m N (3 * R) = 0`, then
   `1 ≤ |4 ^ (2 * R - m) * P_m.eval (3/4 : ℚ)|` and
   `|4 ^ (2 * R - m) * P_m.eval (3/4 : ℚ)| ≤ ((2 * R) * (2 * R + 1) / K) * (27 / 4)^R / 4^m`. -/
theorem law49d_poly_4z_minus_3_descent :
    (∀ Q : Polynomial ℤ,
      Polynomial.eval (3 / 4 : ℚ) (Q.map (Int.castRingHom ℚ)) = 0 →
      ∃ P : Polynomial ℤ, Q = (4 * Polynomial.X - 3) * P ∧
        (∀ H : ℤ, (∀ j, |Q.coeff j| ≤ H) → ∀ i, |P.coeff i| ≤ H)) ∧
    (∀ (Q P : Polynomial ℤ) (N s : ℕ → ℤ),
      Q = (4 * Polynomial.X - 3) * P →
      (∀ k, 3 * N (k + 1) = 4 * N k + s k) →
      ∀ k, max Q.natDegree (P.natDegree + 1) ≤ k →
        backEval Q N k = - backEval P s (k - 1)) ∧
    (∀ (P_m : Polynomial ℤ) (N : ℕ → ℤ) (R m : ℕ) (K : ℝ),
      m ≤ 2 * R →
      P_m.natDegree ≤ 2 * R - m →
      (∀ j, |P_m.coeff j| ≤ (2 * R : ℤ)) →
      Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ)) ≠ 0 →
      0 < K →
      (∀ k, |(N k : ℝ) - K * (4 / 3 : ℝ) ^ k| ≤ 1) →
      backEval P_m N (3 * R) = 0 →
      (1 : ℝ) ≤ |((4 : ℚ) ^ (2 * R - m) *
          Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ)) : ℚ)| ∧
      (|((4 : ℚ) ^ (2 * R - m) *
          Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ)) : ℚ)| : ℝ) ≤
        ((2 * R : ℝ) * (2 * R + 1) / K) * (27 / 4 : ℝ) ^ R / (4 : ℝ) ^ m) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Gauss Factorization & Coefficient Bound
    intro Q hroot
    obtain ⟨P, hP⟩ := int_dvd_of_four_x_sub_three_dvd_rat hroot
    refine ⟨P, hP, ?_⟩
    intro H hQH
    have hcoeff : ∀ i, Q.coeff (i + 1) = 4 * P.coeff i - 3 * P.coeff (i + 1) := by
      intro i
      rw [hP]
      have hmul : (4 * Polynomial.X - 3 : Polynomial ℤ) * P =
          4 * (Polynomial.X * P) - 3 * P := by ring
      rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_mul]
    have hdown : ∀ t ≤ P.natDegree + 1, ∀ i, P.natDegree + 1 - t = i → |P.coeff i| ≤ H := by
      intro t ht
      induction t with
      | zero =>
        intro i hi
        have hgt : P.natDegree < i := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, abs_zero]
        have := hQH 0
        linarith [abs_nonneg (Q.coeff 0)]
      | succ u ih =>
        intro i hi
        by_cases hgt : P.natDegree < i
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, abs_zero]
          have := hQH 0
          linarith [abs_nonneg (Q.coeff 0)]
        · have ih_next := ih (by omega) (i + 1) (by omega)
          have hci := hcoeff i
          have h4 : 4 * P.coeff i = Q.coeff (i + 1) + 3 * P.coeff (i + 1) := by linarith
          have h4abs : 4 * |P.coeff i| ≤ |Q.coeff (i + 1)| + 3 * |P.coeff (i + 1)| := by
            calc 4 * |P.coeff i| = |4 * P.coeff i| := by rw [abs_mul]; norm_num
              _ = |Q.coeff (i + 1) + 3 * P.coeff (i + 1)| := by rw [h4]
              _ ≤ |Q.coeff (i + 1)| + |3 * P.coeff (i + 1)| := abs_add_le _ _
              _ = |Q.coeff (i + 1)| + 3 * |P.coeff (i + 1)| := by rw [abs_mul]; norm_num
          have hQ1 := hQH (i + 1)
          omega
    intro i
    by_cases hi : i ≤ P.natDegree + 1
    · exact hdown (P.natDegree + 1 - i) (by omega) i (by omega)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
      have := hQH 0
      linarith [abs_nonneg (Q.coeff 0)]
  · -- Part 2: Annihilation Descent
    intro Q P N s hQP hstep k hk
    have hdegQ : Q.natDegree ≤ P.natDegree + 1 := by
      rw [hQP]
      calc ((4 * Polynomial.X - 3) * P).natDegree
          ≤ (4 * Polynomial.X - 3 : Polynomial ℤ).natDegree + P.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + P.natDegree := by
            gcongr
            exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
        _ = P.natDegree + 1 := by omega
    rw [backEval_eq_sum_of_le Q N k (P.natDegree + 1) hdegQ]
    have hQ_coeff0 : Q.coeff 0 = -3 * P.coeff 0 := by
      rw [hQP]
      simp [Polynomial.coeff_sub]
    have hQ_coeff_succ : ∀ j, Q.coeff (j + 1) = 4 * P.coeff j - 3 * P.coeff (j + 1) := by
      intro j
      rw [hQP]
      have hmul : (4 * Polynomial.X - 3 : Polynomial ℤ) * P =
          4 * (Polynomial.X * P) - 3 * P := by ring
      rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_X_mul]
    rw [Finset.sum_range_succ']
    have hsplit : ∑ x ∈ Finset.range (P.natDegree + 1), Q.coeff (x + 1) * N (k - (x + 1)) + Q.coeff 0 * N (k - 0) =
        ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (4 * N (k - (j + 1)) - 3 * N (k - j)) := by
      simp_rw [hQ_coeff_succ, hQ_coeff0]
      have hzero : P.coeff (P.natDegree + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hsub1 : ∀ j ∈ Finset.range (P.natDegree + 1),
          (4 * P.coeff j - 3 * P.coeff (j + 1)) * N (k - (j + 1)) =
          4 * P.coeff j * N (k - (j + 1)) - 3 * P.coeff (j + 1) * N (k - (j + 1)) := by
        intro j _; ring
      rw [Finset.sum_congr rfl hsub1, Finset.sum_sub_distrib]
      have hshift : ∑ j ∈ Finset.range (P.natDegree + 1), 3 * P.coeff (j + 1) * N (k - (j + 1)) +
          3 * P.coeff 0 * N (k - 0) =
          ∑ j ∈ Finset.range (P.natDegree + 1), 3 * P.coeff j * N (k - j) := by
        have h1 := Finset.sum_range_succ' (fun j => 3 * P.coeff j * N (k - j)) (P.natDegree + 1)
        have h2 := Finset.sum_range_succ (fun j => 3 * P.coeff j * N (k - j)) (P.natDegree + 1)
        rw [hzero, mul_zero, zero_mul, add_zero] at h2
        linarith
      have hmul_rhs : ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (4 * N (k - (j + 1)) - 3 * N (k - j)) =
          ∑ j ∈ Finset.range (P.natDegree + 1), 4 * P.coeff j * N (k - (j + 1)) -
          ∑ j ∈ Finset.range (P.natDegree + 1), 3 * P.coeff j * N (k - j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul_rhs, ← hshift]
      ring
    rw [hsplit]
    unfold backEval
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hkj : k - j = (k - (j + 1)) + 1 := by omega
    have hkj1 : k - 1 - j = k - (j + 1) := by omega
    have hsj := hstep (k - (j + 1))
    rw [← hkj] at hsj
    have hdiff : 4 * N (k - (j + 1)) - 3 * N (k - j) = - s (k - (j + 1)) := by linarith
    rw [hkj1, hdiff]
    ring
  · -- Part 3: Non-Vanishing Evaluation Squeeze
    intro P_m N R m K hm_le hdeg hcoeff hne hK hN_err hback
    let D := 2 * R - m
    let val : ℚ := (4 : ℚ) ^ D * Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ))
    have hdeg_map : (P_m.map (Int.castRingHom ℚ)).natDegree ≤ D :=
      le_trans Polynomial.natDegree_map_le hdeg
    have hval_int : ∃ z : ℤ, val = z := by
      refine ⟨∑ j ∈ Finset.range (D + 1), P_m.coeff j * 3 ^ j * 4 ^ (D - j), ?_⟩
      dsimp only [val]
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg_map (Nat.lt_succ_self D))]
      rw [Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hsplit : (4 : ℚ) ^ D = (4 : ℚ) ^ (D - j) * (4 : ℚ) ^ j := by
        rw [← pow_add, show D - j + j = D by omega]
      rw [Polynomial.coeff_map]
      change (4 : ℚ) ^ D * ((P_m.coeff j : ℚ) * (3 / 4 : ℚ) ^ j) = _
      rw [hsplit, div_pow]
      have h4j : (4 : ℚ) ^ j ≠ 0 := by positivity
      field_simp
    have hval_ne : val ≠ 0 := mul_ne_zero (by positivity) hne
    have hlb : (1 : ℝ) ≤ |(val : ℝ)| := by
      obtain ⟨z, hz⟩ := hval_int
      have hz_ne : z ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero] at hz
        exact hval_ne hz
      have hz1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
      have hval_r : (val : ℝ) = (z : ℝ) := by exact_mod_cast hz
      rw [hval_r]
      exact_mod_cast hz1
    have hub : |(val : ℝ)| ≤ ((2 * R : ℝ) * (2 * R + 1) / K) * (27 / 4 : ℝ) ^ R / (4 : ℝ) ^ m := by
      have hback_r : (∑ j ∈ Finset.range (D + 1), (P_m.coeff j : ℝ) * (N (3 * R - j) : ℝ)) = 0 := by
        have h := backEval_eq_sum_of_le P_m N (3 * R) D hdeg
        rw [hback] at h
        exact_mod_cast h.symm
      have hP_eval_q : Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ)) =
          ∑ j ∈ Finset.range (D + 1), (P_m.coeff j : ℚ) * (3 / 4 : ℚ) ^ j := by
        rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg_map (Nat.lt_succ_self D))]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Polynomial.coeff_map]
      have hP_eval_r : ((Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ)) : ℚ) : ℝ) =
          ∑ j ∈ Finset.range (D + 1), (P_m.coeff j : ℝ) * (3 / 4 : ℝ) ^ j := by
        rw [hP_eval_q]
        simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_div,
          Rat.cast_ofNat]
      have hK_eq : K * (4 / 3 : ℝ) ^ (3 * R) *
          ((Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ)) : ℚ) : ℝ) =
          ∑ j ∈ Finset.range (D + 1), (P_m.coeff j : ℝ) *
            (K * (4 / 3 : ℝ) ^ (3 * R - j) - (N (3 * R - j) : ℝ)) := by
        rw [hP_eval_r, Finset.mul_sum]
        have hsub : ∑ j ∈ Finset.range (D + 1), (P_m.coeff j : ℝ) *
            (K * (4 / 3 : ℝ) ^ (3 * R - j) - (N (3 * R - j) : ℝ)) =
            (∑ j ∈ Finset.range (D + 1), (P_m.coeff j : ℝ) * (K * (4 / 3 : ℝ) ^ (3 * R - j))) -
            ∑ j ∈ Finset.range (D + 1), (P_m.coeff j : ℝ) * (N (3 * R - j) : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsub, hback_r, sub_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h3R : 3 * R = (3 * R - j) + j := by omega
        have hpow : (4 / 3 : ℝ) ^ (3 * R) * (3 / 4 : ℝ) ^ j = (4 / 3 : ℝ) ^ (3 * R - j) := by
          conv_lhs => rw [h3R, pow_add, mul_assoc, ← mul_pow]
          norm_num
        calc K * (4 / 3 : ℝ) ^ (3 * R) * ((P_m.coeff j : ℝ) * (3 / 4 : ℝ) ^ j)
            = (P_m.coeff j : ℝ) * (K * ((4 / 3 : ℝ) ^ (3 * R) * (3 / 4 : ℝ) ^ j)) := by ring
          _ = (P_m.coeff j : ℝ) * (K * (4 / 3 : ℝ) ^ (3 * R - j)) := by rw [hpow]
      have hsum_bd : |K * (4 / 3 : ℝ) ^ (3 * R) *
          ((Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ)) : ℚ) : ℝ)| ≤
          (2 * R : ℝ) * (2 * R + 1) := by
        rw [hK_eq]
        calc |∑ j ∈ Finset.range (D + 1), (P_m.coeff j : ℝ) *
              (K * (4 / 3 : ℝ) ^ (3 * R - j) - (N (3 * R - j) : ℝ))|
            ≤ ∑ j ∈ Finset.range (D + 1), |(P_m.coeff j : ℝ) *
                (K * (4 / 3 : ℝ) ^ (3 * R - j) - (N (3 * R - j) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (D + 1), (2 * R : ℝ) * 1 := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_sub_comm]
              exact mul_le_mul (by exact_mod_cast hcoeff j) (hN_err (3 * R - j))
                (abs_nonneg _) (by positivity)
          _ = (D + 1 : ℝ) * (2 * R : ℝ) := by
              simp [Finset.sum_const]
          _ ≤ (2 * R + 1 : ℝ) * (2 * R : ℝ) := by
              have hD_le : (D + 1 : ℝ) ≤ (2 * R + 1 : ℝ) := by exact_mod_cast (by omega : D + 1 ≤ 2 * R + 1)
              gcongr
          _ = (2 * R : ℝ) * (2 * R + 1) := by ring
      rw [abs_mul, abs_mul, abs_of_pos hK, abs_of_pos (by positivity : (0 : ℝ) < (4 / 3 : ℝ) ^ (3 * R))] at hsum_bd
      have hP_bd : |((Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ)) : ℚ) : ℝ)| ≤
          ((2 * R : ℝ) * (2 * R + 1) / K) * (3 / 4 : ℝ) ^ (3 * R) := by
        have hpos : (0 : ℝ) < K * (4 / 3 : ℝ) ^ (3 * R) := by positivity
        have hdiv : |((Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ)) : ℚ) : ℝ)| ≤
            ((2 * R : ℝ) * (2 * R + 1)) / (K * (4 / 3 : ℝ) ^ (3 * R)) :=
          (le_div_iff₀ hpos).mpr (by linarith)
        calc |((Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ)) : ℚ) : ℝ)|
            ≤ ((2 * R : ℝ) * (2 * R + 1)) / (K * (4 / 3 : ℝ) ^ (3 * R)) := hdiv
          _ = ((2 * R : ℝ) * (2 * R + 1) / K) * (3 / 4 : ℝ) ^ (3 * R) := by
              rw [div_pow, div_pow]; field_simp
      have hval_r : |(val : ℝ)| = (4 : ℝ) ^ D * |((Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ)) : ℚ) : ℝ)| := by
        dsimp only [val]
        push_cast
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ D)]
      rw [hval_r]
      have hpow_alg : (4 : ℝ) ^ D * (3 / 4 : ℝ) ^ (3 * R) = (27 / 4 : ℝ) ^ R / (4 : ℝ) ^ m := by
        have h2R : D + m = 2 * R := by omega
        have h4D : (4 : ℝ) ^ D = (4 : ℝ) ^ (2 * R) / (4 : ℝ) ^ m := by
          rw [eq_div_iff (by positivity : (4 : ℝ) ^ m ≠ 0), ← pow_add, h2R]
        rw [h4D, div_pow]
        have h33R : (3 : ℝ) ^ (3 * R) = (27 : ℝ) ^ R := by
          rw [show (27 : ℝ) = 3 ^ 3 by norm_num, ← pow_mul, mul_comm 3 R]
        have h43R : (4 : ℝ) ^ (3 * R) = (4 : ℝ) ^ (2 * R) * (4 : ℝ) ^ R := by
          rw [← pow_add]; ring_nf
        rw [h33R, h43R, div_pow]
        have h4_2R_ne : (4 : ℝ) ^ (2 * R) ≠ 0 := by positivity
        field_simp
      calc (4 : ℝ) ^ D * |((Polynomial.eval (3 / 4 : ℚ) (P_m.map (Int.castRingHom ℚ)) : ℚ) : ℝ)|
          ≤ (4 : ℝ) ^ D * (((2 * R : ℝ) * (2 * R + 1) / K) * (3 / 4 : ℝ) ^ (3 * R)) := by gcongr
        _ = ((2 * R : ℝ) * (2 * R + 1) / K) * ((4 : ℝ) ^ D * (3 / 4 : ℝ) ^ (3 * R)) := by ring
        _ = ((2 * R : ℝ) * (2 * R + 1) / K) * (27 / 4 : ℝ) ^ R / (4 : ℝ) ^ m := by
            rw [hpow_alg]; ring
    exact ⟨hlb, hub⟩

/-- **Law 50A (Linear-Recurrence Collapse):**
By strong induction on `d = P.natDegree`, no nonzero polynomial `P ∈ ℤ[X]` of height
`∀ j, |P.coeff j| ≤ H` (`1 ≤ H`) can annihilate `s` on `[d, d + r - 1]` (`1 ≤ r`) along
a `(3, 4)` orbit `3 * N (k + 1) = 4 * N k + s k` (`N 0 ≥ 1`, `s k ∈ {0, 1}`) whenever
`4 * H * (N 0 + 1) * 4^d < 3^(d + r)` and `(d + 1) * H * 3^(d + r) < N 0 * 4^r`. -/
theorem law50a_linear_recurrence_collapse {N s : ℕ → ℤ}
    (hs : ∀ k, s k = 0 ∨ s k = 1) (hN0 : 1 ≤ N 0)
    (hstep : ∀ k, 3 * N (k + 1) = 4 * N k + s k)
    {H : ℤ} (hH : 1 ≤ H) {r : ℕ} (hr : 1 ≤ r)
    (P : Polynomial ℤ) (hP_ne : P ≠ 0) (hPH : ∀ j, |P.coeff j| ≤ H)
    (h1 : 4 * H * (N 0 + 1) * 4 ^ P.natDegree < 3 ^ (P.natDegree + r))
    (h2 : (P.natDegree + 1 : ℤ) * H * 3 ^ (P.natDegree + r) < N 0 * 4 ^ r)
    (hann : ∀ i < r, backEval P s (P.natDegree + i) = 0) :
    False := by
  have hstrong : ∀ d : ℕ, ∀ P : Polynomial ℤ, P.natDegree = d → P ≠ 0 →
      (∀ j, |P.coeff j| ≤ H) →
      4 * H * (N 0 + 1) * 4 ^ d < 3 ^ (d + r) →
      (d + 1 : ℤ) * H * 3 ^ (d + r) < N 0 * 4 ^ r →
      (∀ i < r, backEval P s (d + i) = 0) → False := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro P hd hP_ne hPH h1 h2 hann
      subst hd
      set D := P.natDegree
      -- Lift s-annihilation on [D, D + r - 1] to N-annihilation on [D, D + r]
      have hY_step : ∀ k, D ≤ k → k < D + r → 3 * backEval P N (k + 1) = 4 * backEval P N k := by
        intro k hk1 hk2
        have hsum : 3 * backEval P N (k + 1) = 4 * backEval P N k + backEval P s k := by
          unfold backEval
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hkj : k + 1 - j = (k - j) + 1 := by omega
          have hst : 3 * N (k + 1 - j) = 4 * N (k - j) + s (k - j) := by
            rw [hkj]; exact hstep (k - j)
          calc 3 * (P.coeff j * N (k + 1 - j)) = P.coeff j * (3 * N (k + 1 - j)) := by ring
            _ = P.coeff j * (4 * N (k - j) + s (k - j)) := by rw [hst]
            _ = 4 * (P.coeff j * N (k - j)) + P.coeff j * s (k - j) := by ring
        have hi := hann (k - D) (by omega)
        rw [show D + (k - D) = k by omega] at hi
        linarith
      have hY_pow : 3 ^ r * backEval P N (D + r) = 4 ^ r * backEval P N D := by
        have hrec : ∀ t ≤ r, 3 ^ t * backEval P N (D + t) = 4 ^ t * backEval P N D := by
          intro t ht
          induction t with
          | zero => simp
          | succ j ihj =>
            have hst := hY_step (D + j) (by omega) (by omega)
            calc (3 : ℤ) ^ (j + 1) * backEval P N (D + (j + 1))
                = 3 ^ j * (3 * backEval P N (D + j + 1)) := by ring
              _ = 3 ^ j * (4 * backEval P N (D + j)) := by rw [hst]
              _ = 4 * (3 ^ j * backEval P N (D + j)) := by ring
              _ = 4 * (4 ^ j * backEval P N D) := by rw [ihj (by omega)]
              _ = 4 ^ (j + 1) * backEval P N D := by ring
        exact hrec r (le_refl r)
      have h3dvd : (3 : ℤ) ^ r ∣ backEval P N D := by
        have hcop : IsCoprime ((3 : ℤ) ^ r) ((4 : ℤ) ^ r) :=
          Int.isCoprime_iff_nat_coprime.mpr (Nat.Coprime.pow r r (by decide))
        exact hcop.dvd_of_dvd_mul_left ⟨backEval P N (D + r), hY_pow.symm⟩
      have hs_le1 : ∀ k, s k ≤ 1 := fun k => by rcases hs k with h0 | h1 <;> omega
      have hN_nonneg : ∀ k, 0 ≤ N k := by
        intro k
        induction k with
        | zero => omega
        | succ j ihj => have := hstep j; have := hs j; omega
      have hY_abs : |(backEval P N D : ℚ)| < (3 : ℚ) ^ r := by
        have hN_ub : ∀ j, (N j : ℚ) ≤ (4 / 3 : ℚ) ^ j * ((N 0 : ℚ) + 1) := by
          intro j; have := orbit_upper_bound_q hs_le1 (by omega) hstep j; linarith
        have hsum_abs : |(backEval P N D : ℚ)| ≤
            ((H : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ D) * ∑ j ∈ Finset.range (D + 1), (3 / 4 : ℚ) ^ j := by
          rw [Finset.mul_sum]
          unfold backEval
          push_cast
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [Finset.mem_range] at hj
          rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ (N (D - j) : ℚ) by exact_mod_cast hN_nonneg (D - j))]
          have hNj := hN_ub (D - j)
          have hpow : (4 / 3 : ℚ) ^ (D - j) = (4 / 3 : ℚ) ^ D * (3 / 4 : ℚ) ^ j := by
            have hsplit : D = (D - j) + j := by omega
            calc (4 / 3 : ℚ) ^ (D - j)
                = (4 / 3 : ℚ) ^ (D - j) * ((4 / 3 : ℚ) * (3 / 4 : ℚ)) ^ j := by norm_num
              _ = (4 / 3 : ℚ) ^ ((D - j) + j) * (3 / 4 : ℚ) ^ j := by
                  rw [mul_pow, pow_add]; ring
              _ = (4 / 3 : ℚ) ^ D * (3 / 4 : ℚ) ^ j := by rw [← hsplit]
          have hNj' : (N (D - j) : ℚ) ≤ (4 / 3 : ℚ) ^ D * (3 / 4 : ℚ) ^ j * ((N 0 : ℚ) + 1) := by
            calc (N (D - j) : ℚ) ≤ (4 / 3 : ℚ) ^ (D - j) * ((N 0 : ℚ) + 1) := hNj
              _ = (4 / 3 : ℚ) ^ D * (3 / 4 : ℚ) ^ j * ((N 0 : ℚ) + 1) := by rw [hpow]
          calc |(P.coeff j : ℚ)| * (N (D - j) : ℚ)
              ≤ (H : ℚ) * ((4 / 3 : ℚ) ^ D * (3 / 4 : ℚ) ^ j * ((N 0 : ℚ) + 1)) :=
                mul_le_mul (by exact_mod_cast hPH j) hNj' (by exact_mod_cast hN_nonneg _) (by positivity)
            _ = (H : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ D * (3 / 4 : ℚ) ^ j := by ring
        have hgeom := geom_three_fourths_sum_lt_four (D + 1)
        have hpref : (0 : ℚ) < (H : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ D := by positivity
        have hlt4 : |(backEval P N D : ℚ)| < 4 * (H : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ D := by
          calc |(backEval P N D : ℚ)|
              ≤ ((H : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ D) * ∑ j ∈ Finset.range (D + 1), (3 / 4 : ℚ) ^ j := hsum_abs
            _ < ((H : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ D) * 4 := mul_lt_mul_of_pos_left hgeom hpref
            _ = 4 * (H : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ D := by ring
        have h1q : 4 * (H : ℚ) * ((N 0 : ℚ) + 1) * (4 : ℚ) ^ D < (3 : ℚ) ^ (D + r) := by
          exact_mod_cast h1
        have h3pos : (0 : ℚ) < (3 : ℚ) ^ D := by positivity
        have hdiv : 4 * (H : ℚ) * ((N 0 : ℚ) + 1) * (4 / 3 : ℚ) ^ D < (3 : ℚ) ^ r := by
          rw [show (3 : ℚ) ^ (D + r) = (3 : ℚ) ^ r * (3 : ℚ) ^ D by rw [← pow_add]; ring_nf] at h1q
          rw [div_pow]
          calc 4 * (H : ℚ) * ((N 0 : ℚ) + 1) * ((4 : ℚ) ^ D / (3 : ℚ) ^ D)
              = (4 * (H : ℚ) * ((N 0 : ℚ) + 1) * (4 : ℚ) ^ D) / (3 : ℚ) ^ D := by ring
            _ < ((3 : ℚ) ^ r * (3 : ℚ) ^ D) / (3 : ℚ) ^ D := div_lt_div_of_pos_right h1q h3pos
            _ = (3 : ℚ) ^ r := mul_div_cancel_right₀ _ (ne_of_gt h3pos)
        linarith
      have hYD_zero : backEval P N D = 0 := by
        obtain ⟨m, hm⟩ := h3dvd
        have h3r_pos : (0 : ℚ) < (3 : ℚ) ^ r := by positivity
        have hm_abs : |(m : ℚ)| < 1 := by
          have hYq : (backEval P N D : ℚ) = (3 : ℚ) ^ r * (m : ℚ) := by exact_mod_cast hm
          rw [hYq, abs_mul, abs_of_pos h3r_pos] at hY_abs
          exact (mul_lt_iff_lt_one_right h3r_pos).mp hY_abs
        have hm0 : m = 0 := by
          have hm_int : |m| < 1 := by exact_mod_cast hm_abs
          linarith [abs_nonneg m, le_abs_self m, neg_le_abs m]
        rw [hm, hm0, mul_zero]
      have hY_all : ∀ k, D ≤ k → k ≤ D + r → backEval P N k = 0 := by
        intro k hk1 hk2
        have hrec : ∀ t ≤ r, backEval P N (D + t) = 0 := by
          intro t ht
          induction t with
          | zero => simpa using hYD_zero
          | succ j ihj =>
            have hst := hY_step (D + j) (by omega) (by omega)
            have h30 : 3 * backEval P N (D + j + 1) = 0 := by linarith [ihj (by omega)]
            have h0' : backEval P N (D + j + 1) = 0 := by omega
            simpa [add_assoc] using h0'
        rw [show k = D + (k - D) by omega]
        exact hrec (k - D) (by omega)
      -- Split on whether P(3/4) = 0
      by_cases hroot : Polynomial.eval (3 / 4 : ℚ) (P.map (Int.castRingHom ℚ)) = 0
      · -- Case 1: P(3/4) = 0 -> divide by (4*X - 3) and apply strong IH
        have hD_pos : 1 ≤ D := by
          by_contra hD0
          have hD_zero : D = 0 := by omega
          obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hD_zero
          have hc_ne : c ≠ 0 := fun h => hP_ne (by rw [← hc, h, map_zero])
          rw [← hc] at hroot
          simp at hroot
          exact hc_ne hroot
        obtain ⟨P', hPP', hP'H⟩ := law49d_poly_4z_minus_3_descent.1 P hroot
        have hP'_ne : P' ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hPP'
          exact hP_ne hPP'
        have hdegP' : P'.natDegree + 1 = D := by
          have h43_ne : (4 * Polynomial.X - 3 : Polynomial ℤ) ≠ 0 := by
            intro h0
            have := congr_arg (fun f : Polynomial ℤ => f.coeff 0) h0
            simp at this
          have hmul := Polynomial.natDegree_mul h43_ne hP'_ne
          have hdeg43 : (4 * Polynomial.X - 3 : Polynomial ℤ).natDegree = 1 := by
            refine le_antisymm (le_trans (Polynomial.natDegree_sub_le _ _) (by simp)) ?_
            exact Polynomial.le_natDegree_of_ne_zero (by simp)
          rw [← hPP', hdeg43] at hmul
          omega
        have hP'_ann : ∀ i < r, backEval P' s (P'.natDegree + i) = 0 := by
          intro i hi
          have hk := law49d_poly_4z_minus_3_descent.2.1 P P' N s hPP' hstep (D + i) (by omega)
          have hY_Di := hY_all (D + i) (by omega) (by omega)
          rw [hY_Di, show D + i - 1 = P'.natDegree + i by omega] at hk
          omega
        have h1' : 4 * H * (N 0 + 1) * 4 ^ P'.natDegree < 3 ^ (P'.natDegree + r) := by
          have h4 : (4 : ℤ) ^ D = 4 * 4 ^ P'.natDegree := by rw [← hdegP', pow_succ']
          have h3 : (3 : ℤ) ^ (D + r) = 3 * 3 ^ (P'.natDegree + r) := by
            rw [← hdegP', show P'.natDegree + 1 + r = (P'.natDegree + r) + 1 by omega, pow_succ']
          rw [h4, h3] at h1
          have hnonneg : (0 : ℤ) ≤ 4 * H * (N 0 + 1) * 4 ^ P'.natDegree := by positivity
          linarith
        have h2' : (P'.natDegree + 1 : ℤ) * H * 3 ^ (P'.natDegree + r) < N 0 * 4 ^ r := by
          have h3_lt : (3 : ℤ) ^ (P'.natDegree + r) < 3 ^ (D + r) := by
            exact_mod_cast Nat.pow_lt_pow_right (by decide) (by omega : P'.natDegree + r < D + r)
          have hP'1 : (P'.natDegree + 1 : ℤ) ≤ D + 1 := by omega
          have h_le : (P'.natDegree + 1 : ℤ) * H * 3 ^ (P'.natDegree + r) ≤
              (D + 1 : ℤ) * H * 3 ^ (D + r) := by
            gcongr
          linarith [h2]
        exact ih P'.natDegree (by omega) P' rfl hP'_ne (hP'H H hPH) h1' h2' hP'_ann
      · -- Case 2: P(3/4) ≠ 0 -> contradiction via 4^D * P(3/4) ∈ ℤ \ {0}
        have hY_Dr : (backEval P N (D + r) : ℚ) = 0 := by exact_mod_cast hY_all (D + r) (by omega) (le_refl _)
        let K₀ : ℚ := (3 / 4 : ℚ) ^ (D + r) * (N (D + r) : ℚ)
        have hN_err : ∀ j ≤ D, 0 ≤ K₀ * (4 / 3 : ℚ) ^ (D + r - j) - (N (D + r - j) : ℚ) ∧
            K₀ * (4 / 3 : ℚ) ^ (D + r - j) - (N (D + r - j) : ℚ) < 1 := by
          intro j hj
          have hstep_nat : ∀ t ≤ j, (N (D + r - t) : ℚ) =
              (3 / 4 : ℚ) ^ t * (N (D + r) : ℚ) -
              ∑ i ∈ Finset.range t, (3 / 4 : ℚ) ^ i * ((s (D + r - t + i) : ℚ) / 4) := by
            intro t ht
            induction t with
            | zero => simp
            | succ u ihu =>
              have ihu' := ihu (by omega)
              have hu : (3 : ℚ) * (N (D + r - u) : ℚ) =
                  4 * (N (D + r - (u + 1)) : ℚ) + (s (D + r - (u + 1)) : ℚ) := by
                have hnat : D + r - u = (D + r - (u + 1)) + 1 := by omega
                rw [hnat]
                exact_mod_cast hstep (D + r - (u + 1))
              have hinv : (N (D + r - (u + 1)) : ℚ) =
                  (3 / 4 : ℚ) * (N (D + r - u) : ℚ) - (s (D + r - (u + 1)) : ℚ) / 4 := by linarith
              rw [hinv, ihu', Finset.sum_range_succ']
              have hidx : ∀ i ∈ Finset.range u, D + r - (u + 1) + (i + 1) = D + r - u + i := by
                intro i _; omega
              have hsum_eq : ∑ i ∈ Finset.range u, (3 / 4 : ℚ) * ((3 / 4 : ℚ) ^ i * ((s (D + r - u + i) : ℚ) / 4)) =
                  ∑ i ∈ Finset.range u, (3 / 4 : ℚ) ^ (i + 1) * ((s (D + r - (u + 1) + (i + 1)) : ℚ) / 4) := by
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [hidx i hi, pow_succ']
                ring
              rw [← hsum_eq, ← Finset.mul_sum]
              simp only [pow_zero, one_mul, add_zero]
              rw [pow_succ']
              ring
          have hpow_K : K₀ * (4 / 3 : ℚ) ^ (D + r - j) = (3 / 4 : ℚ) ^ j * (N (D + r) : ℚ) := by
            dsimp only [K₀]
            have hsplit : D + r = (D + r - j) + j := by omega
            calc (3 / 4 : ℚ) ^ (D + r) * (N (D + r) : ℚ) * (4 / 3 : ℚ) ^ (D + r - j)
                = (3 / 4 : ℚ) ^ ((D + r - j) + j) * (4 / 3 : ℚ) ^ (D + r - j) * (N (D + r) : ℚ) := by
                    rw [← hsplit]; ring
              _ = (3 / 4 : ℚ) ^ j * ((3 / 4 : ℚ) * (4 / 3 : ℚ)) ^ (D + r - j) * (N (D + r) : ℚ) := by
                    rw [pow_add, mul_pow]; ring
              _ = (3 / 4 : ℚ) ^ j * (N (D + r) : ℚ) := by norm_num
          rw [hpow_K, hstep_nat j (le_refl j)]
          have hdiff : (3 / 4 : ℚ) ^ j * (N (D + r) : ℚ) -
              ((3 / 4 : ℚ) ^ j * (N (D + r) : ℚ) -
                ∑ i ∈ Finset.range j, (3 / 4 : ℚ) ^ i * ((s (D + r - j + i) : ℚ) / 4)) =
              ∑ i ∈ Finset.range j, (3 / 4 : ℚ) ^ i * ((s (D + r - j + i) : ℚ) / 4) := by ring
          rw [hdiff]
          constructor
          · refine Finset.sum_nonneg fun i _ => ?_
            have hsi : (0 : ℚ) ≤ (s (D + r - j + i) : ℚ) := by
              rcases hs (D + r - j + i) with h0 | h1
              · simp [h0]
              · simp [h1]
            positivity
          · calc ∑ i ∈ Finset.range j, (3 / 4 : ℚ) ^ i * ((s (D + r - j + i) : ℚ) / 4)
                ≤ ∑ i ∈ Finset.range j, (3 / 4 : ℚ) ^ i * (1 / 4) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have hsi : (s (D + r - j + i) : ℚ) ≤ 1 := by exact_mod_cast hs_le1 _
                  have hpow : (0 : ℚ) ≤ (3 / 4 : ℚ) ^ i := by positivity
                  nlinarith
              _ = (∑ i ∈ Finset.range j, (3 / 4 : ℚ) ^ i) / 4 := by
                  rw [← Finset.sum_mul]; ring
              _ < 4 / 4 := div_lt_div_of_pos_right (geom_three_fourths_sum_lt_four j) (by norm_num)
              _ = 1 := by norm_num
        have hK₀_ge : (N 0 : ℚ) ≤ K₀ := by
          have hlow_Dr : (4 : ℚ) ^ (D + r) * (N 0 : ℚ) ≤ (3 : ℚ) ^ (D + r) * (N (D + r) : ℚ) := by
            have hlow : ∀ k, (4 : ℚ) ^ k * (N 0 : ℚ) ≤ (3 : ℚ) ^ k * (N k : ℚ) := by
              intro k
              induction k with
              | zero => simp
              | succ u ihu =>
                have hu : (3 : ℚ) * (N (u + 1) : ℚ) = 4 * (N u : ℚ) + (s u : ℚ) := by
                  exact_mod_cast hstep u
                have hsu : (0 : ℚ) ≤ (s u : ℚ) := by
                  rcases hs u with h0 | h1
                  · simp [h0]
                  · simp [h1]
                calc (4 : ℚ) ^ (u + 1) * (N 0 : ℚ)
                    = 4 * ((4 : ℚ) ^ u * (N 0 : ℚ)) := by ring
                  _ ≤ 4 * ((3 : ℚ) ^ u * (N u : ℚ)) := by linarith
                  _ = (3 : ℚ) ^ u * (4 * (N u : ℚ)) := by ring
                  _ ≤ (3 : ℚ) ^ u * (3 * (N (u + 1) : ℚ)) := by
                      have h34 : 4 * (N u : ℚ) ≤ 3 * (N (u + 1) : ℚ) := by linarith
                      exact mul_le_mul_of_nonneg_left h34 (by positivity)
                  _ = (3 : ℚ) ^ (u + 1) * (N (u + 1) : ℚ) := by ring
            exact hlow (D + r)
          dsimp only [K₀]
          rw [div_pow, div_mul_eq_mul_div]
          have h4pos : (0 : ℚ) < (4 : ℚ) ^ (D + r) := by positivity
          exact (le_div_iff₀ h4pos).mpr (by linarith)
        have hdeg_map : (P.map (Int.castRingHom ℚ)).natDegree ≤ D := Polynomial.natDegree_map_le
        have hP_eval_q : Polynomial.eval (3 / 4 : ℚ) (P.map (Int.castRingHom ℚ)) =
            ∑ j ∈ Finset.range (D + 1), (P.coeff j : ℚ) * (3 / 4 : ℚ) ^ j := by
          rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg_map (Nat.lt_succ_self D))]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Polynomial.coeff_map]
        have hK_eq : K₀ * (4 / 3 : ℚ) ^ (D + r) *
            Polynomial.eval (3 / 4 : ℚ) (P.map (Int.castRingHom ℚ)) =
            ∑ j ∈ Finset.range (D + 1), (P.coeff j : ℚ) *
              (K₀ * (4 / 3 : ℚ) ^ (D + r - j) - (N (D + r - j) : ℚ)) := by
          rw [hP_eval_q, Finset.mul_sum]
          have hsub : ∑ j ∈ Finset.range (D + 1), (P.coeff j : ℚ) *
              (K₀ * (4 / 3 : ℚ) ^ (D + r - j) - (N (D + r - j) : ℚ)) =
              (∑ j ∈ Finset.range (D + 1), (P.coeff j : ℚ) * (K₀ * (4 / 3 : ℚ) ^ (D + r - j))) -
              ∑ j ∈ Finset.range (D + 1), (P.coeff j : ℚ) * (N (D + r - j) : ℚ) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          have hback_q : (∑ j ∈ Finset.range (D + 1), (P.coeff j : ℚ) * (N (D + r - j) : ℚ)) = 0 := by
            have := hY_Dr
            unfold backEval at this
            push_cast at this
            exact this
          rw [hsub, hback_q, sub_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hpow : (4 / 3 : ℚ) ^ (D + r) * (3 / 4 : ℚ) ^ j = (4 / 3 : ℚ) ^ (D + r - j) := by
            conv_lhs => rw [show D + r = (D + r - j) + j by omega, pow_add, mul_assoc, ← mul_pow]
            norm_num
          calc K₀ * (4 / 3 : ℚ) ^ (D + r) * ((P.coeff j : ℚ) * (3 / 4 : ℚ) ^ j)
              = (P.coeff j : ℚ) * (K₀ * ((4 / 3 : ℚ) ^ (D + r) * (3 / 4 : ℚ) ^ j)) := by ring
            _ = (P.coeff j : ℚ) * (K₀ * (4 / 3 : ℚ) ^ (D + r - j)) := by rw [hpow]
        have hrhs_bd : |K₀ * (4 / 3 : ℚ) ^ (D + r) *
            Polynomial.eval (3 / 4 : ℚ) (P.map (Int.castRingHom ℚ))| ≤ (D + 1 : ℚ) * (H : ℚ) := by
          rw [hK_eq]
          calc |∑ j ∈ Finset.range (D + 1), (P.coeff j : ℚ) *
                (K₀ * (4 / 3 : ℚ) ^ (D + r - j) - (N (D + r - j) : ℚ))|
              ≤ ∑ j ∈ Finset.range (D + 1), |(P.coeff j : ℚ) *
                  (K₀ * (4 / 3 : ℚ) ^ (D + r - j) - (N (D + r - j) : ℚ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.range (D + 1), (H : ℚ) * 1 := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [Finset.mem_range] at hj
                have herr := hN_err j (by omega)
                rw [abs_mul, abs_of_nonneg herr.1]
                exact mul_le_mul (by exact_mod_cast hPH j) (le_of_lt herr.2) herr.1 (by positivity)
            _ = (D + 1 : ℚ) * (H : ℚ) := by simp [Finset.sum_const, smul_eq_mul]
        -- Lower bound: |4^D * P(3/4)| ≥ 1 -> |P(3/4)| ≥ 4^(-D)
        let val : ℚ := (4 : ℚ) ^ D * Polynomial.eval (3 / 4 : ℚ) (P.map (Int.castRingHom ℚ))
        have hval_int : ∃ z : ℤ, val = z := by
          refine ⟨∑ j ∈ Finset.range (D + 1), P.coeff j * 3 ^ j * 4 ^ (D - j), ?_⟩
          dsimp only [val]
          rw [hP_eval_q, Finset.mul_sum]
          push_cast
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hsplit : (4 : ℚ) ^ D = (4 : ℚ) ^ (D - j) * (4 : ℚ) ^ j := by
            rw [← pow_add, show D - j + j = D by omega]
          rw [hsplit, div_pow]
          have h4j : (4 : ℚ) ^ j ≠ 0 := by positivity
          field_simp
        have hval_ge1 : (1 : ℚ) ≤ |val| := by
          obtain ⟨z, hz⟩ := hval_int
          have hz_ne : z ≠ 0 := by
            intro h0
            have hval0 : val = 0 := by rw [hz, h0, Int.cast_zero]
            exact mul_ne_zero (by positivity) hroot hval0
          rw [hz]
          exact_mod_cast Int.one_le_abs hz_ne
        have hP_ge : (4 : ℚ) ^ (-(D : ℤ)) ≤ |Polynomial.eval (3 / 4 : ℚ) (P.map (Int.castRingHom ℚ))| := by
          have hval_abs : |val| = (4 : ℚ) ^ D * |Polynomial.eval (3 / 4 : ℚ) (P.map (Int.castRingHom ℚ))| := by
            dsimp only [val]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < (4 : ℚ) ^ D)]
          rw [hval_abs] at hval_ge1
          rw [zpow_neg, zpow_natCast]
          exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr hval_ge1
        have hN0_q : (N 0 : ℚ) ≤ K₀ := hK₀_ge
        have hK₀_pos : (0 : ℚ) < K₀ := lt_of_lt_of_le (by exact_mod_cast hN0) hN0_q
        have hprod_lb : (N 0 : ℚ) * (4 : ℚ) ^ r / (3 : ℚ) ^ (D + r) ≤
            |K₀ * (4 / 3 : ℚ) ^ (D + r) * Polynomial.eval (3 / 4 : ℚ) (P.map (Int.castRingHom ℚ))| := by
          rw [abs_mul, abs_mul, abs_of_pos hK₀_pos,
              abs_of_pos (by positivity : (0 : ℚ) < (4 / 3 : ℚ) ^ (D + r))]
          have halg : (N 0 : ℚ) * (4 : ℚ) ^ r / (3 : ℚ) ^ (D + r) =
              (N 0 : ℚ) * (4 / 3 : ℚ) ^ (D + r) * (4 : ℚ) ^ (-(D : ℤ)) := by
            rw [zpow_neg, zpow_natCast, div_pow]
            have hsplit : (4 : ℚ) ^ (D + r) = (4 : ℚ) ^ D * (4 : ℚ) ^ r := by rw [pow_add]
            rw [hsplit]
            have h4D : (4 : ℚ) ^ D ≠ 0 := by positivity
            have h3Dr : (3 : ℚ) ^ (D + r) ≠ 0 := by positivity
            field_simp
          rw [halg]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hN0_q (by positivity)) hP_ge
            (by positivity) (by positivity)
        have h2q : (D + 1 : ℚ) * (H : ℚ) * (3 : ℚ) ^ (D + r) < (N 0 : ℚ) * (4 : ℚ) ^ r := by
          exact_mod_cast h2
        have h3pos : (0 : ℚ) < (3 : ℚ) ^ (D + r) := by positivity
        have hcontra : (D + 1 : ℚ) * (H : ℚ) < (N 0 : ℚ) * (4 : ℚ) ^ r / (3 : ℚ) ^ (D + r) :=
          (lt_div_iff₀ h3pos).mpr h2q
        linarith
  exact hstrong P.natDegree P rfl hP_ne hPH h1 h2 hann

end GA1.Annihilator
