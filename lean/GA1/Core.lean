import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# GA1.Core — Tri-Adic Grounding Space & Shock-to-Shock Engine (Laws 23–25)

This module formalizes the foundational `(2, 3)` Grounding Algebra:
- `v2`, `v3`, and `core6` (stripping all factors of `2` and `3`).
- **Law 23A** (`law23a_grounding_quantization`): Unique `(2, 3)` factorization `n = 2^(v2 n) * 3^(v3 n) * core6 n`.
- **Law 23B** (`law23b_difference_isometry`): `core6` invariance on same-branch orbit differences.
- **Law 23C** (`law23c_glide_conservation`, `law23c_shock_reset`): Glide `core6` conservation and Shock oddness reset.
- **Law 23D** (`law23d_mod6_shock_kill`): `G % 6 = 1` forces Core Collapse `(4^r * G) % 3 = 1`.
- **Law 24A** (`law24a_shock_recurrence`): Well-definedness of the Shock-to-Shock step `3^a_next * G_next = 4^a * G + 1`.
- **Law 24B** (`law24b_mod9_instant_kill`): Exact mod-9 instant-kill filter when `a_next = 1`.
- **Law 25** (`law25_universal_s_adic_isometry`): Universal `S`-adic core isometry for any `p * y = q * x`.
-/

namespace GA1.Core

/-- The 2-adic valuation of `n : ℕ`. -/
def v2 (n : ℕ) : ℕ := n.factorization 2

/-- The 3-adic valuation of `n : ℕ`. -/
def v3 (n : ℕ) : ℕ := n.factorization 3

/-- The `{2, 3}`-free grounding core of `n : ℕ`. -/
def core6 (n : ℕ) : ℕ := n / (2 ^ v2 n * 3 ^ v3 n)

lemma pow_v2_v3_dvd (n : ℕ) : 2 ^ v2 n * 3 ^ v3 n ∣ n := by
  have h2 : 2 ^ v2 n ∣ n := Nat.ordProj_dvd n 2
  have h3 : 3 ^ v3 n ∣ n := Nat.ordProj_dvd n 3
  have hcop : Nat.Coprime (2 ^ v2 n) (3 ^ v3 n) :=
    Nat.Coprime.pow (v2 n) (v3 n) (by decide)
  exact hcop.mul_dvd_of_dvd_of_dvd h2 h3

/-- **Law 23A (Grounding Quantization):**
For `n > 0`, `n = 2^(v2 n) * 3^(v3 n) * core6 n` and `Nat.Coprime (core6 n) 6`. -/
theorem law23a_grounding_quantization {n : ℕ} (hn : 0 < n) :
    n = 2 ^ v2 n * 3 ^ v3 n * core6 n ∧ Nat.Coprime (core6 n) 6 := by
  have hdvd := pow_v2_v3_dvd n
  have hfac : n = 2 ^ v2 n * 3 ^ v3 n * core6 n := (Nat.mul_div_cancel' hdvd).symm
  refine ⟨hfac, ?_⟩
  rw [show (6 : ℕ) = 2 * 3 by norm_num]
  refine Nat.Coprime.mul_right ?_ ?_
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2
    have h2' : 2 ^ (v2 n + 1) ∣ n := by
      rcases h2 with ⟨k, hk⟩
      refine ⟨3 ^ v3 n * k, ?_⟩
      calc n = 2 ^ v2 n * 3 ^ v3 n * core6 n := hfac
        _ = 2 ^ v2 n * 3 ^ v3 n * (2 * k) := by rw [hk]
        _ = 2 ^ (v2 n + 1) * (3 ^ v3 n * k) := by ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn.ne').mp h2'
    change v2 n + 1 ≤ v2 n at hle
    omega
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3
    have h3' : 3 ^ (v3 n + 1) ∣ n := by
      rcases h3 with ⟨k, hk⟩
      refine ⟨2 ^ v2 n * k, ?_⟩
      calc n = 2 ^ v2 n * 3 ^ v3 n * core6 n := hfac
        _ = 2 ^ v2 n * 3 ^ v3 n * (3 * k) := by rw [hk]
        _ = 3 ^ (v3 n + 1) * (2 ^ v2 n * k) := by ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hn.ne').mp h3'
    change v3 n + 1 ≤ v3 n at hle
    omega

/-- Helper: `core6` is invariant under multiplication by `2`. -/
lemma core6_two_mul (n : ℕ) : core6 (2 * n) = core6 n := by
  by_cases hn : n = 0
  · subst hn; simp [core6]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have h2n_pos : 0 < 2 * n := by omega
  have hv2 : v2 (2 * n) = v2 n + 1 := by
    unfold v2
    rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    omega
  have hv3 : v3 (2 * n) = v3 n := by
    unfold v3
    rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
    omega
  unfold core6
  rw [hv2, hv3, pow_succ', mul_assoc, Nat.mul_div_mul_left _ _ (by norm_num)]

/-- Helper: `core6` is invariant under multiplication by `3`. -/
lemma core6_three_mul (n : ℕ) : core6 (3 * n) = core6 n := by
  by_cases hn : n = 0
  · subst hn; simp [core6]
  have hv2 : v2 (3 * n) = v2 n := by
    unfold v2
    rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
    omega
  have hv3 : v3 (3 * n) = v3 n + 1 := by
    unfold v3
    rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_three]
    omega
  unfold core6
  rw [hv2, hv3, pow_succ', show 2 ^ v2 n * (3 * 3 ^ v3 n) = 3 * (2 ^ v2 n * 3 ^ v3 n) by ring,
    Nat.mul_div_mul_left _ _ (by norm_num)]

lemma core6_four_mul (n : ℕ) : core6 (4 * n) = core6 n := by
  rw [show 4 * n = 2 * (2 * n) by ring, core6_two_mul, core6_two_mul]

/-- **Law 23B (Difference Isometry):**
If two orbits `N, M` take the same Mahler digit `s` (`3 * N' = 4 * N + s`, `3 * M' = 4 * M + s`),
then `core6 (Int.natAbs (M' - N')) = core6 (Int.natAbs (M - N))`. -/
theorem law23b_difference_isometry {N M N' M' s : ℤ}
    (hN : 3 * N' = 4 * N + s) (hM : 3 * M' = 4 * M + s) :
    core6 (Int.natAbs (M' - N')) = core6 (Int.natAbs (M - N)) := by
  have hdiff : 3 * (M' - N') = 4 * (M - N) := by linarith
  have habs : 3 * Int.natAbs (M' - N') = 4 * Int.natAbs (M - N) := by
    have := congrArg Int.natAbs hdiff
    simpa [Int.natAbs_mul] using this
  have h1 := congrArg core6 habs
  rwa [core6_three_mul, core6_four_mul] at h1

/-- **Law 23C (Glide Conservation):**
If `3 * N' = 4 * N` (Glide, `s = 0`), then `core6 N' = core6 N`. -/
theorem law23c_glide_conservation {N N' : ℕ} (h : 3 * N' = 4 * N) :
    core6 N' = core6 N := by
  have h1 := congrArg core6 h
  rwa [core6_three_mul, core6_four_mul] at h1

/-- **Law 23C (Shock Reset):**
If `3 * N' = 4 * N + 1` (Shock, `s = 1`), then `Odd N'` and `v2 N' = 0`. -/
theorem law23c_shock_reset {N N' : ℕ} (h : 3 * N' = 4 * N + 1) :
    Odd N' ∧ v2 N' = 0 := by
  have hmod : N' % 2 = 1 := by omega
  have hodd : Odd N' := Nat.odd_iff.mpr hmod
  refine ⟨hodd, ?_⟩
  unfold v2
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

/-- **Law 23D (Mod-6 Shock Kill Law):**
If `Nat.Coprime G 6` and `G % 6 = 1`, then `(4 ^ r * G) % 3 = 1` for all `r : ℕ`. -/
theorem law23d_mod6_shock_kill {G : ℕ} (_hcop : Nat.Coprime G 6) (hG : G % 6 = 1) (r : ℕ) :
    (4 ^ r * G) % 3 = 1 := by
  have h4 : (4 : ℕ) ^ r % 3 = 1 := by
    induction r with
    | zero => norm_num
    | succ r ih => rw [pow_succ, Nat.mul_mod, ih]
  rw [Nat.mul_mod, h4, show G % 3 = 1 by omega]

/-- **Law 24A (Shock-to-Shock Recurrence):**
Given `a ≥ 1`, `G % 6 = 5`, `a_next = v3 (4 ^ a * G + 1)`, and `3 ^ a_next * G_next = 4 ^ a * G + 1`,
we have `a_next ≥ 1`, `Odd G_next`, and `Nat.Coprime G_next 6`. -/
theorem law24a_shock_recurrence {a G a_next G_next : ℕ}
    (ha : 1 ≤ a) (hG : G % 6 = 5)
    (ha_next : a_next = v3 (4 ^ a * G + 1))
    (hstep : 3 ^ a_next * G_next = 4 ^ a * G + 1) :
    1 ≤ a_next ∧ Odd G_next ∧ Nat.Coprime G_next 6 := by
  have h4mod3 : (4 ^ a) % 3 = 1 := by
    induction a with
    | zero => omega
    | succ k _ =>
      have : ∀ m, 4 ^ m % 3 = 1 := fun m => by
        induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
      exact this (k + 1)
  have hdvd3 : 3 ∣ 4 ^ a * G + 1 := by
    have : (4 ^ a * G + 1) % 3 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, h4mod3, show G % 3 = 2 by omega]
    exact Nat.dvd_of_mod_eq_zero this
  have hpos : 0 < 4 ^ a * G + 1 := by omega
  have ha_ge1 : 1 ≤ a_next := by
    rw [ha_next]
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hpos.ne').mp (by simpa using hdvd3)
  have h4even : 2 ∣ 4 ^ a := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ']
    exact dvd_mul_of_dvd_left (by decide) _
  have hodd_rhs : (4 ^ a * G + 1) % 2 = 1 := by
    rcases h4even with ⟨k, hk⟩
    rw [hk, Nat.add_mod, Nat.mul_mod]
    norm_num
  have h3pow2 : ∀ k, (3 ^ k) % 2 = 1 := fun k => by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hodd_G : Odd G_next := by
    rw [Nat.odd_iff]
    have hprod2 : (3 ^ a_next * G_next) % 2 = 1 := by rw [hstep, hodd_rhs]
    rw [Nat.mul_mod, h3pow2 a_next] at hprod2
    simpa using hprod2
  have hnot3 : ¬ 3 ∣ G_next := by
    intro h3
    rcases h3 with ⟨k, hk⟩
    have hdvd_next : 3 ^ (a_next + 1) ∣ 4 ^ a * G + 1 := by
      refine ⟨k, ?_⟩
      calc 4 ^ a * G + 1 = 3 ^ a_next * G_next := hstep.symm
        _ = 3 ^ a_next * (3 * k) := by rw [hk]
        _ = 3 ^ (a_next + 1) * k := by ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hpos.ne').mp hdvd_next
    change a_next + 1 ≤ v3 (4 ^ a * G + 1) at hle
    omega
  refine ⟨ha_ge1, hodd_G, ?_⟩
  rw [show (6 : ℕ) = 2 * 3 by norm_num]
  exact Nat.Coprime.mul_right
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
      have := Nat.odd_iff.mp hodd_G; omega)))
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3))

/-- **Law 24B (Mod-9 Instant-Kill Filter):**
When `a_next = 1` (`r = a - 1`, `3 * G_next = 4 ^ (r + 1) * G + 1`), the three mod-9 classes
force `G_next % 6 = 1`. -/
theorem law24b_mod9_instant_kill {r G G_next : ℕ}
    (hstep : 3 * G_next = 4 ^ (r + 1) * G + 1)
    (hfilter : (r % 3 = 0 ∧ G % 9 = 5) ∨
               (r % 3 = 1 ∧ G % 9 = 8) ∨
               (r % 3 = 2 ∧ G % 9 = 2)) :
    G_next % 6 = 1 := by
  have h4pow : ∀ k, (4 ^ k) % 9 = match k % 3 with | 0 => 1 | 1 => 4 | _ => 7 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      rcases Nat.mod_lt k (by norm_num : 0 < 3) with hk
      interval_cases hkm : k % 3 <;>
        simp [Nat.add_mod, hkm]
  have h3_mod9 : (3 * G_next) % 9 = 3 := by
    rw [hstep, Nat.add_mod, Nat.mul_mod, h4pow (r + 1)]
    rcases hfilter with ⟨hr, hG⟩ | ⟨hr, hG⟩ | ⟨hr, hG⟩
    · have hr1 : (r + 1) % 3 = 1 := by omega
      rw [hr1, hG]; norm_num
    · have hr1 : (r + 1) % 3 = 2 := by omega
      rw [hr1, hG]; norm_num
    · have hr1 : (r + 1) % 3 = 0 := by omega
      rw [hr1, hG]; norm_num
  have hGmod3 : G_next % 3 = 1 := by omega
  have h4even : 2 ∣ 4 ^ (r + 1) := by
    rw [pow_succ']
    exact dvd_mul_of_dvd_left (by decide) _
  have hGodd : G_next % 2 = 1 := by
    rcases h4even with ⟨k, hk⟩
    have h1 : (3 * G_next) % 2 = 1 := by
      rw [hstep, hk, Nat.add_mod, Nat.mul_mod]
      norm_num
    omega
  omega

/-- The `S`-adic core of `n`, stripping all prime factors belonging to `S : Finset ℕ`. -/
def coreS (S : Finset ℕ) (n : ℕ) : ℕ :=
  n / ∏ q ∈ S, q ^ (n.factorization q)

lemma coreS_mul_left {S : Finset ℕ} {m n : ℕ} (hm : 0 < m)
    (hmS : m.primeFactors ⊆ S) :
    coreS S (m * n) = coreS S n := by
  by_cases hn : n = 0
  · subst hn; simp [coreS]
  have hprod : ∏ q ∈ S, q ^ ((m * n).factorization q) =
      (∏ q ∈ S, q ^ (m.factorization q)) * (∏ q ∈ S, q ^ (n.factorization q)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [Nat.factorization_mul hm.ne' hn, Finsupp.add_apply, pow_add]
  have hm_eq : ∏ q ∈ S, q ^ (m.factorization q) = m := by
    have h1 : ∏ q ∈ m.primeFactors, q ^ (m.factorization q) = m :=
      Nat.prod_factorization_pow_eq_self hm.ne'
    have h2 : ∏ q ∈ m.primeFactors, q ^ (m.factorization q) = ∏ q ∈ S, q ^ (m.factorization q) := by
      refine Finset.prod_subset hmS ?_
      intro q _ hq
      have hfz : m.factorization q = 0 := by
        rw [← Nat.support_factorization] at hq
        exact Finsupp.notMem_support_iff.mp hq
      rw [hfz, pow_zero]
    rw [← h2, h1]
  unfold coreS
  rw [hprod, hm_eq, Nat.mul_div_mul_left _ _ hm]

/-- **Law 25 (Universal S-Adic Isometry):**
For any `p, q ≥ 1` and `S` containing `p.primeFactors ∪ q.primeFactors`, if `p * y = q * x`
then `coreS S y = coreS S x`. -/
theorem law25_universal_s_adic_isometry {S : Finset ℕ} {p q x y : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (hpS : p.primeFactors ⊆ S) (hqS : q.primeFactors ⊆ S)
    (heq : p * y = q * x) :
    coreS S y = coreS S x := by
  calc coreS S y = coreS S (p * y) := (coreS_mul_left hp hpS).symm
    _ = coreS S (q * x) := by rw [heq]
    _ = coreS S x := coreS_mul_left hq hqS

end GA1.Core
