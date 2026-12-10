import GA1.TriAdic

/-!
# GA1.Coupling — Cumulative Cross-Base Coupling, Dimensional Lift, Seed-Lift Tracker & Base-4 Transducer (Laws 35–38)

This module formalizes:
- **Law 35** (`law35_cumulative_coupling`, `law35_zero_middle_lock`):
  `3^(B K) * G K = 4^(A K) * G 0 + T K` and Zero-Middle Lock when `G K < 4^(A K)`.
- **Law 36** (`law36a_zero_middle_injectivity`, `law36b_shock_hankel_curvature`):
  Zero-Middle Injectivity and exact Shock-Hankel Curvature sign trichotomy.
- **Law 37** (`law37_seed_lift_tracker`, `law37_zero_wrap_uniqueness`):
  Universal Seed-Lift Branch Tracker `G0' = G0 + c * 3^(B K)` and uniqueness of `c = 0`.
- **Law 38** (`law38a_s4_shock_step`, `law38b_s4_mod3`, `law38b_carry_identity`):
  Base-4 Carry-Entropy Transducer `s4 (4^a * U + 1) = s4 U + 1` and `3 * c4 (3 * X) X = s4 (3 * X)`.
-/

namespace GA1.Coupling

open GA1.Core GA1.TriAdic

/-- Cumulative forward altitude sum `B K = ∑ i ∈ Finset.range K, a (i + 1)`. -/
def altSumNext (a : ℕ → ℕ) (K : ℕ) : ℕ := ∑ i ∈ Finset.range K, a (i + 1)

/-- Cumulative coupling inhomogeneous term `T K`. -/
def T_seq (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | K + 1 => 4 ^ (a K) * T_seq a K + 3 ^ (altSumNext a K)

/-- **Law 35A (Cumulative Cross-Base Coupling):**
If `∀ k < K, 3^(a (k+1)) * G (k+1) = 4^(a k) * G k + 1`, then
`3^(B K) * G K = 4^(A K) * G 0 + T K`. -/
theorem law35_cumulative_coupling {a G : ℕ → ℕ} {K : ℕ}
    (hstep : ∀ k < K, 3 ^ a (k + 1) * G (k + 1) = 4 ^ a k * G k + 1) :
    3 ^ altSumNext a K * G K = 4 ^ altSum a K * G 0 + T_seq a K := by
  induction K with
  | zero =>
    unfold altSumNext altSum T_seq
    simp
  | succ k ih =>
    have ih' := ih (fun j hj => hstep j (by omega))
    have hA : altSum a (k + 1) = altSum a k + a k := by
      unfold altSum; rw [Finset.sum_range_succ]
    have hB : altSumNext a (k + 1) = altSumNext a k + a (k + 1) := by
      unfold altSumNext; rw [Finset.sum_range_succ]
    rw [hA, hB, T_seq, pow_add, pow_add]
    calc 3 ^ altSumNext a k * 3 ^ a (k + 1) * G (k + 1)
        = 3 ^ altSumNext a k * (3 ^ a (k + 1) * G (k + 1)) := by ring
      _ = 3 ^ altSumNext a k * (4 ^ a k * G k + 1) := by rw [hstep k (by omega)]
      _ = 4 ^ a k * (3 ^ altSumNext a k * G k) + 3 ^ altSumNext a k := by ring
      _ = 4 ^ a k * (4 ^ altSum a k * G 0 + T_seq a k) + 3 ^ altSumNext a k := by rw [ih']
      _ = 4 ^ altSum a k * 4 ^ a k * G 0 + (4 ^ a k * T_seq a k + 3 ^ altSumNext a k) := by ring

/-- **Law 35B (Zero-Middle Lock):**
If `3^(B K) * G K = 4^(A K) * G 0 + T K` and `G K < 4^(A K)`, then `G K` is uniquely
determined as the unique `u < 4^(A K)` satisfying `3^(B K) * u ≡ T K [MOD 4^(A K)]`. -/
theorem law35_zero_middle_lock {A B G0 GK TK u : ℕ}
    (hcoup : 3 ^ B * GK = 4 ^ A * G0 + TK)
    (hGK_lt : GK < 4 ^ A) (hu_lt : u < 4 ^ A)
    (hu_mod : 3 ^ B * u ≡ TK [MOD 4 ^ A]) :
    GK = u := by
  have hcop : Nat.Coprime (3 ^ B) (4 ^ A) := Nat.Coprime.pow B A (by decide)
  have hGK_mod : 3 ^ B * GK ≡ TK [MOD 4 ^ A] := by
    rw [Nat.ModEq, hcoup, Nat.add_comm, Nat.add_mul_mod_self_left]
  have heq_mod : GK ≡ u [MOD 4 ^ A] :=
    Nat.ModEq.cancel_left_of_coprime hcop.symm (hGK_mod.trans hu_mod.symm)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hGK_lt, Nat.mod_eq_of_lt hu_lt] at heq_mod
  exact heq_mod

/-- **Law 36A (Zero-Middle Injectivity):**
Two trajectories sharing the same altitude prefix `a 0, ..., a K` with `G K < 4^(A K)`
and `G' K < 4^(A K)` must have `G K = G' K` and `G 0 = G' 0`. -/
theorem law36a_zero_middle_injectivity {a G G' : ℕ → ℕ} {K : ℕ}
    (hstep : ∀ k < K, 3 ^ a (k + 1) * G (k + 1) = 4 ^ a k * G k + 1)
    (hstep' : ∀ k < K, 3 ^ a (k + 1) * G' (k + 1) = 4 ^ a k * G' k + 1)
    (hGK : G K < 4 ^ altSum a K) (hGK' : G' K < 4 ^ altSum a K) :
    G K = G' K ∧ G 0 = G' 0 := by
  have hc := law35_cumulative_coupling hstep
  have hc' := law35_cumulative_coupling hstep'
  have hmod' : 3 ^ altSumNext a K * G' K ≡ T_seq a K [MOD 4 ^ altSum a K] := by
    rw [Nat.ModEq, hc', Nat.add_comm, Nat.add_mul_mod_self_left]
  have hGK_eq : G K = G' K := law35_zero_middle_lock hc hGK hGK' hmod'
  refine ⟨hGK_eq, ?_⟩
  have h4pos : 0 < 4 ^ altSum a K := by positivity
  have hmul : 4 ^ altSum a K * G 0 = 4 ^ altSum a K * G' 0 := by
    have : 4 ^ altSum a K * G 0 + T_seq a K = 4 ^ altSum a K * G' 0 + T_seq a K := by
      rw [← hc, ← hc', hGK_eq]
    omega
  exact Nat.eq_of_mul_eq_mul_left h4pos hmul

/-- Shock-Hankel curvature `H k = μ k * μ (k + 2) - (μ (k + 1))^2` in `ℤ`. -/
def hankel (a G : ℕ → ℕ) (k : ℕ) : ℤ :=
  (mu a G k : ℤ) * (mu a G (k + 2) : ℤ) - ((mu a G (k + 1) : ℤ) ^ 2)

/-- Helper: `4^(d+1) > 5 * 3^d` for all `d ≥ 1`. -/
lemma four_pow_succ_gt_five_mul_three_pow {d : ℕ} (hd : 1 ≤ d) :
    5 * 3 ^ d < 4 ^ (d + 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 3 k, pow_succ 4 (k + 1)]
    omega

/-- **Law 36B (Shock-Hankel Curvature):**
For consecutive Shock steps at `k` and `k + 1` with `a k ≥ 1`, `a (k + 1) ≥ 1`, `G k ≥ 1`:
- `a (k + 1) > a k → H k > 0`
- `a (k + 1) = a k → H k = -((μ (k + 1) : ℤ) - (μ k : ℤ))`
- `a (k + 1) < a k → H k < 0`. -/
theorem law36b_shock_hankel_curvature {a G : ℕ → ℕ} {k : ℕ}
    (ha0 : 1 ≤ a k) (_ha1 : 1 ≤ a (k + 1)) (hG0 : 1 ≤ G k)
    (hs0 : 3 ^ a (k + 1) * G (k + 1) = 4 ^ a k * G k + 1)
    (hs1 : 3 ^ a (k + 2) * G (k + 2) = 4 ^ a (k + 1) * G (k + 1) + 1) :
    (a (k + 1) > a k → 0 < hankel a G k) ∧
    (a (k + 1) = a k → hankel a G k = -((mu a G (k + 1) : ℤ) - (mu a G k : ℤ))) ∧
    (a (k + 1) < a k → hankel a G k < 0) := by
  have hm0 := law30a_mass_strict_mono hs0
  have hm1 := law30a_mass_strict_mono hs1
  set m0 : ℤ := (mu a G k : ℤ)
  set m1 : ℤ := (mu a G (k + 1) : ℤ)
  set m2 : ℤ := (mu a G (k + 2) : ℤ)
  have hm0_z : (3 : ℤ) ^ a k * m1 = (4 : ℤ) ^ a k * m0 + (3 : ℤ) ^ a k := by
    dsimp only [m0, m1]; exact_mod_cast hm0.1
  have hm1_z : (3 : ℤ) ^ a (k + 1) * m2 = (4 : ℤ) ^ a (k + 1) * m1 + (3 : ℤ) ^ a (k + 1) := by
    dsimp only [m1, m2]; exact_mod_cast hm1.1
  have hm0_pos : (0 : ℤ) < m0 := by dsimp only [m0]; unfold mu; positivity
  have hm1_gt : m0 < m1 := by dsimp only [m0, m1]; exact_mod_cast hm0.2
  have hm1_pos : (0 : ℤ) < m1 := by linarith
  have hkey : (3 : ℤ) ^ a k * (3 : ℤ) ^ a (k + 1) * hankel a G k =
      ((3 : ℤ) ^ a k * (4 : ℤ) ^ a (k + 1) - (3 : ℤ) ^ a (k + 1) * (4 : ℤ) ^ a k) * m0 * m1 -
        (3 : ℤ) ^ a k * (3 : ℤ) ^ a (k + 1) * (m1 - m0) := by
    unfold hankel
    change (3 : ℤ) ^ a k * (3 : ℤ) ^ a (k + 1) * (m0 * m2 - m1 ^ 2) = _
    calc (3 : ℤ) ^ a k * (3 : ℤ) ^ a (k + 1) * (m0 * m2 - m1 ^ 2)
        = (3 : ℤ) ^ a k * m0 * ((3 : ℤ) ^ a (k + 1) * m2) -
            (3 : ℤ) ^ a (k + 1) * m1 * ((3 : ℤ) ^ a k * m1) := by ring
      _ = (3 : ℤ) ^ a k * m0 * ((4 : ℤ) ^ a (k + 1) * m1 + (3 : ℤ) ^ a (k + 1)) -
            (3 : ℤ) ^ a (k + 1) * m1 * ((4 : ℤ) ^ a k * m0 + (3 : ℤ) ^ a k) := by
          rw [hm1_z, hm0_z]
      _ = ((3 : ℤ) ^ a k * (4 : ℤ) ^ a (k + 1) - (3 : ℤ) ^ a (k + 1) * (4 : ℤ) ^ a k) * m0 * m1 -
            (3 : ℤ) ^ a k * (3 : ℤ) ^ a (k + 1) * (m1 - m0) := by ring
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ a k * (3 : ℤ) ^ a (k + 1) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    set d := a (k + 1) - a k
    have hd : 1 ≤ d := by omega
    have ha_eq : a (k + 1) = a k + d := by omega
    have hdiff_eq : (3 : ℤ) ^ a k * (4 : ℤ) ^ a (k + 1) - (3 : ℤ) ^ a (k + 1) * (4 : ℤ) ^ a k =
        (3 : ℤ) ^ a k * (4 : ℤ) ^ a k * ((4 : ℤ) ^ d - (3 : ℤ) ^ d) := by
      rw [ha_eq, pow_add, pow_add]; ring
    have hm0_ge : (3 : ℤ) ^ a k ≤ m0 := by
      have : 3 ^ a k ≤ mu a G k := Nat.le_mul_of_pos_right _ hG0
      dsimp only [m0]; exact_mod_cast this
    have h4d_gt : (0 : ℤ) < (4 : ℤ) ^ d - (3 : ℤ) ^ d := by
      have : (3 : ℤ) ^ d < (4 : ℤ) ^ d := by exact_mod_cast Nat.pow_lt_pow_left (by norm_num) (by omega)
      linarith
    have hbig : (3 : ℤ) ^ a k * (3 : ℤ) ^ a (k + 1) <
        (3 : ℤ) ^ a k * (4 : ℤ) ^ a k * ((4 : ℤ) ^ d - (3 : ℤ) ^ d) * m0 := by
      have h4ak : (4 : ℤ) ≤ (4 : ℤ) ^ a k := by
        exact_mod_cast (Nat.le_self_pow (by omega) 4)
      have h5 := four_pow_succ_gt_five_mul_three_pow hd
      have h5z : 5 * (3 : ℤ) ^ d < 4 * (4 : ℤ) ^ d := by
        rw [← pow_succ']
        exact_mod_cast h5
      have h4diff : (3 : ℤ) ^ d < 4 * ((4 : ℤ) ^ d - (3 : ℤ) ^ d) := by linarith
      have h4ak_diff : (3 : ℤ) ^ d < (4 : ℤ) ^ a k * ((4 : ℤ) ^ d - (3 : ℤ) ^ d) := by
        have : 4 * ((4 : ℤ) ^ d - (3 : ℤ) ^ d) ≤ (4 : ℤ) ^ a k * ((4 : ℤ) ^ d - (3 : ℤ) ^ d) :=
          mul_le_mul_of_nonneg_right h4ak (by linarith)
        linarith
      have h3m0 : (3 : ℤ) ^ (a k + d) < (4 : ℤ) ^ a k * ((4 : ℤ) ^ d - (3 : ℤ) ^ d) * m0 := by
        calc (3 : ℤ) ^ (a k + d) = (3 : ℤ) ^ d * (3 : ℤ) ^ a k := by rw [pow_add, mul_comm]
          _ ≤ (3 : ℤ) ^ d * m0 := mul_le_mul_of_nonneg_left hm0_ge (by positivity)
          _ < ((4 : ℤ) ^ a k * ((4 : ℤ) ^ d - (3 : ℤ) ^ d)) * m0 := by
              refine mul_lt_mul_of_pos_right h4ak_diff (by positivity)
      rw [ha_eq]
      calc (3 : ℤ) ^ a k * (3 : ℤ) ^ (a k + d)
          < (3 : ℤ) ^ a k * ((4 : ℤ) ^ a k * ((4 : ℤ) ^ d - (3 : ℤ) ^ d) * m0) :=
            mul_lt_mul_of_pos_left h3m0 (by positivity)
        _ = (3 : ℤ) ^ a k * (4 : ℤ) ^ a k * ((4 : ℤ) ^ d - (3 : ℤ) ^ d) * m0 := by ring
    have hprod_pos : 0 < (3 : ℤ) ^ a k * (3 : ℤ) ^ a (k + 1) * hankel a G k := by
      rw [hkey, hdiff_eq]
      have h1 : (3 : ℤ) ^ a k * (3 : ℤ) ^ a (k + 1) * m1 <
          (3 : ℤ) ^ a k * (4 : ℤ) ^ a k * ((4 : ℤ) ^ d - (3 : ℤ) ^ d) * m0 * m1 :=
        mul_lt_mul_of_pos_right hbig hm1_pos
      linarith [show (0 : ℤ) < (3 : ℤ) ^ a k * (3 : ℤ) ^ a (k + 1) * m0 by positivity]
    exact (mul_pos_iff_of_pos_left h3pos).mp hprod_pos
  · intro heq
    rw [heq, sub_self, zero_mul, zero_mul, zero_sub] at hkey
    have h3pos' : (3 : ℤ) ^ a k * (3 : ℤ) ^ a k ≠ 0 := by positivity
    exact mul_left_cancel₀ h3pos' (by rw [hkey]; ring)
  · intro hlt
    set d := a k - a (k + 1)
    have hd : 1 ≤ d := by omega
    have ha_eq : a k = a (k + 1) + d := by omega
    have hdiff_neg : (3 : ℤ) ^ a k * (4 : ℤ) ^ a (k + 1) - (3 : ℤ) ^ a (k + 1) * (4 : ℤ) ^ a k < 0 := by
      rw [ha_eq, pow_add, pow_add]
      have h34 : (3 : ℤ) ^ d < (4 : ℤ) ^ d := by
        exact_mod_cast Nat.pow_lt_pow_left (by norm_num) (by omega)
      have hmul : (3 : ℤ) ^ a (k + 1) * (4 : ℤ) ^ a (k + 1) * (3 : ℤ) ^ d <
          (3 : ℤ) ^ a (k + 1) * (4 : ℤ) ^ a (k + 1) * (4 : ℤ) ^ d :=
        mul_lt_mul_of_pos_left h34 (by positivity)
      linarith
    have hterm1 : ((3 : ℤ) ^ a k * (4 : ℤ) ^ a (k + 1) - (3 : ℤ) ^ a (k + 1) * (4 : ℤ) ^ a k) * m0 * m1 < 0 := by
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hdiff_neg hm0_pos) hm1_pos
    have hterm2 : 0 < (3 : ℤ) ^ a k * (3 : ℤ) ^ a (k + 1) * (m1 - m0) := by
      exact mul_pos h3pos (by linarith)
    have hprod_neg : (3 : ℤ) ^ a k * (3 : ℤ) ^ a (k + 1) * hankel a G k < 0 := by
      rw [hkey]; linarith
    exact ((mul_neg_iff.mp hprod_neg).resolve_right (fun h => by linarith)).2

/-- **Law 37 (Universal Seed-Lift Branch Tracker):**
Given `3^B * U_K = 4^A * G_0 + T_K` (`A_{K+1} = A + a_K`, `B_{K+1} = B + a_next`),
if `3^a_next * U_next = 4^a_K * U_K + 1 + c * 4^(A + a_K)` with `G_0' = G_0 + c * 3^B`, then:
1. `3^(B + a_next) * U_next = 4^(A + a_K) * G_0' + (4^a_K * T_K + 3^B)`.
2. `G_0 ≤ G_0'`.
3. `c = 0` holds for at most one `a_next` whenever `¬ 3 ∣ U_next` (namely `a_next = v3 (4^a_K * U_K + 1)`). -/
theorem law37_seed_lift_tracker {A B G0 UK TK a_K a_next U_next c : ℕ}
    (hcoup : 3 ^ B * UK = 4 ^ A * G0 + TK)
    (hchild : 3 ^ a_next * U_next = 4 ^ a_K * UK + 1 + c * 4 ^ (A + a_K)) :
    let G0' := G0 + c * 3 ^ B
    3 ^ (B + a_next) * U_next = 4 ^ (A + a_K) * G0' + (4 ^ a_K * TK + 3 ^ B) ∧
      G0 ≤ G0' ∧
      (c = 0 → 0 < U_next → ¬ 3 ∣ U_next → a_next = v3 (4 ^ a_K * UK + 1)) := by
  intro G0'
  refine ⟨?_, Nat.le_add_right G0 _, ?_⟩
  · calc 3 ^ (B + a_next) * U_next
        = 3 ^ B * (3 ^ a_next * U_next) := by rw [pow_add, mul_assoc]
      _ = 3 ^ B * (4 ^ a_K * UK + 1 + c * 4 ^ (A + a_K)) := by rw [hchild]
      _ = 4 ^ a_K * (3 ^ B * UK) + 3 ^ B + c * 3 ^ B * 4 ^ (A + a_K) := by ring
      _ = 4 ^ a_K * (4 ^ A * G0 + TK) + 3 ^ B + c * 3 ^ B * 4 ^ (A + a_K) := by rw [hcoup]
      _ = 4 ^ (A + a_K) * (G0 + c * 3 ^ B) + (4 ^ a_K * TK + 3 ^ B) := by
          rw [pow_add]; ring
  · intro hc0 hU_pos hU_ndvd
    rw [hc0, zero_mul, add_zero] at hchild
    rw [← hchild]
    exact (GA1.PhasePlane.v3_three_pow_mul hU_pos hU_ndvd).symm

/-- Base-4 digit sum `s4 n = (Nat.digits 4 n).sum`. -/
def s4 (n : ℕ) : ℕ := (Nat.digits 4 n).sum

lemma s4_four_mul (n : ℕ) : s4 (4 * n) = s4 n := by
  by_cases hn : n = 0
  · subst hn; simp [s4]
  · unfold s4
    rw [Nat.digits_def' (by norm_num : 1 < 4) (by omega : 0 < 4 * n)]
    simp [Nat.mul_div_right _ (by norm_num : 0 < 4)]

lemma s4_four_pow_mul (a n : ℕ) : s4 (4 ^ a * n) = s4 n := by
  induction a with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, s4_four_mul, ih]

/-- **Law 38A (Base-4 Shock Digit-Sum Law):**
For `a ≥ 1`, `s4 (4^a * U + 1) = s4 U + 1`. -/
theorem law38a_s4_shock_step {a U : ℕ} (ha : 1 ≤ a) :
    s4 (4 ^ a * U + 1) = s4 U + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have heq : 4 ^ (k + 1) * U + 1 = 1 + 4 * (4 ^ k * U) := by rw [pow_succ']; ring
  unfold s4
  rw [heq, Nat.digits_def' (by norm_num : 1 < 4) (by omega)]
  have hmod : (1 + 4 * (4 ^ k * U)) % 4 = 1 := by omega
  have hdiv : (1 + 4 * (4 ^ k * U)) / 4 = 4 ^ k * U := by omega
  rw [hmod, hdiv, List.sum_cons]
  have hs := s4_four_pow_mul k U
  unfold s4 at hs
  rw [hs, add_comm]

/-- **Law 38B (Base-4 Congruence `s4 n ≡ n [MOD 3]`):** -/
theorem law38b_s4_mod3 (n : ℕ) : s4 n ≡ n [MOD 3] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [s4, Nat.ModEq]
    · unfold s4
      rw [Nat.digits_def' (by norm_num : 1 < 4) (Nat.pos_of_ne_zero hn), List.sum_cons]
      have hlt : n / 4 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by norm_num)
      have hih := ih (n / 4) hlt
      unfold s4 at hih
      rw [Nat.ModEq] at hih ⊢
      have hdm := Nat.div_add_mod n 4
      omega

/-- Recursive base-4 addition carry counter `c4_aux cin A B`. -/
def c4_aux (cin A B : ℕ) : ℕ :=
  if _h : A = 0 ∧ B = 0 then 0
  else
    let cout := (A % 4 + B % 4 + cin) / 4
    cout + c4_aux cout (A / 4) (B / 4)
termination_by A + B
decreasing_by
  have : A / 4 + B / 4 < A + B := by omega
  exact this

/-- Total base-4 carries `c4 A B = c4_aux 0 A B` when adding `A + B`. -/
def c4 (A B : ℕ) : ℕ := c4_aux 0 A B

lemma s4_add_carries_aux (cin A B : ℕ) (hcin : cin ≤ 1) :
    s4 (A + B + cin) + 3 * c4_aux cin A B = s4 A + s4 B + cin := by
  have aux : ∀ p : ℕ × ℕ, ∀ c ≤ 1,
      s4 (p.1 + p.2 + c) + 3 * c4_aux c p.1 p.2 = s4 p.1 + s4 p.2 + c := by
    intro p
    induction p using (measure (fun q : ℕ × ℕ => q.1 + q.2)).wf.induction with
    | h p ih =>
      intro c0 hc0
      rcases p with ⟨A, B⟩
      dsimp only at ih ⊢
      rw [c4_aux]
      split_ifs with h0
      · rcases h0 with ⟨rfl, rfl⟩
        rcases (by omega : c0 = 0 ∨ c0 = 1) with rfl | rfl <;> simp [s4]
      · set s := A % 4 + B % 4 + c0
        set cout := s / 4
        have hcout_le : cout ≤ 1 := by omega
        have hlt : A / 4 + B / 4 < A + B := by omega
        have hih := ih ⟨A / 4, B / 4⟩ hlt cout hcout_le
        dsimp only at hih
        have hsum_eq : A + B + c0 = s % 4 + 4 * (A / 4 + B / 4 + cout) := by
          have := Nat.div_add_mod A 4
          have := Nat.div_add_mod B 4
          have := Nat.div_add_mod s 4
          omega
        have hs4_sum : s4 (A + B + c0) = s % 4 + s4 (A / 4 + B / 4 + cout) := by
          by_cases hzero : s % 4 + 4 * (A / 4 + B / 4 + cout) = 0
          · have : A + B + c0 = 0 := by omega
            omega
          · rw [hsum_eq]
            by_cases hrem : A / 4 + B / 4 + cout = 0
            · rw [hrem, mul_zero, add_zero]
              have hlt4 : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
              rcases (by omega : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3) with h | h | h | h <;>
                simp [s4, h]
            · unfold s4
              rw [Nat.digits_def' (by norm_num : 1 < 4) (by omega), List.sum_cons]
              have hm : (s % 4 + 4 * (A / 4 + B / 4 + cout)) % 4 = s % 4 := by omega
              have hd : (s % 4 + 4 * (A / 4 + B / 4 + cout)) / 4 = A / 4 + B / 4 + cout := by omega
              rw [hm, hd]
        have hs4_A : s4 A = A % 4 + s4 (A / 4) := by
          by_cases hA : A = 0
          · subst hA; simp [s4]
          · unfold s4
            rw [Nat.digits_def' (by norm_num : 1 < 4) (Nat.pos_of_ne_zero hA), List.sum_cons]
        have hs4_B : s4 B = B % 4 + s4 (B / 4) := by
          by_cases hB : B = 0
          · subst hB; simp [s4]
          · unfold s4
            rw [Nat.digits_def' (by norm_num : 1 < 4) (Nat.pos_of_ne_zero hB), List.sum_cons]
        have hdm_s : s = 4 * cout + s % 4 := by
          have := Nat.div_add_mod s 4
          omega
        dsimp only
        omega
  exact aux (A, B) cin hcin

/-- **Law 38B (Exact Base-4 Carry Identity):**
`3 * c4 (3 * X) X = s4 (3 * X)`, and for `3^a_next * U_next = 4^a_k * U_k + 1` (`a_k ≥ 1`,
`a_next ≥ 1`, `X = 3^(a_next - 1) * U_next`), `c4 (3 * X) X = (s4 U_k + 1) / 3`. -/
theorem law38b_carry_identity (X : ℕ) :
    3 * c4 (3 * X) X = s4 (3 * X) := by
  have h := s4_add_carries_aux 0 (3 * X) X (by norm_num)
  change s4 (3 * X + X + 0) + 3 * c4 (3 * X) X = s4 (3 * X) + s4 X + 0 at h
  rw [add_zero, add_zero, show 3 * X + X = 4 * X by ring, s4_four_mul] at h
  omega

theorem law38b_shock_carry_entropy {a_k U_k a_next U_next : ℕ}
    (hak : 1 ≤ a_k) (han : 1 ≤ a_next)
    (hstep : 3 ^ a_next * U_next = 4 ^ a_k * U_k + 1) :
    c4 (3 * (3 ^ (a_next - 1) * U_next)) (3 ^ (a_next - 1) * U_next) = (s4 U_k + 1) / 3 := by
  set X := 3 ^ (a_next - 1) * U_next
  have h3X : 3 * X = 4 ^ a_k * U_k + 1 := by
    dsimp only [X]
    rw [← mul_assoc, ← pow_succ', show a_next - 1 + 1 = a_next by omega]
    exact hstep
  have hcid := law38b_carry_identity X
  have hs4_eq : s4 (3 * X) = s4 U_k + 1 := by
    rw [h3X, law38a_s4_shock_step hak]
  rw [hs4_eq] at hcid
  have hcid' : 3 * c4 (3 * (3 ^ (a_next - 1) * U_next)) (3 ^ (a_next - 1) * U_next) = s4 U_k + 1 := by
    simpa [X] using hcid
  omega

end GA1.Coupling
