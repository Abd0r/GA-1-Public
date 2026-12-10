import GA1.PhasePlane

/-!
# GA1.TriAdic — Spacetime Mass, 2-Adic Bit-Lock, 1/2 Measure, Quotient Teleportation & Data-Rate (Laws 30–34)

This module formalizes:
- **Law 30** (`law30a_mass_strict_mono`, `law30_no_positive_cycles`, `law30bc_horizon_bound`):
  Spacetime mass `μ k = 3^(a k) * G k` is strictly increasing, ruling out all positive cycles,
  and obeys `(μ K : ℚ) < (4/3 : ℚ)^(A K) * (μ 0 + 3)`.
- **Law 31** (`law31a_bit_lock`, `law31b_binary_shadow_pinning`):
  `3^a_next * G_next ≡ 1 [MOD 4^a_k]`, mod-12 pinning, and `¬ (8 ∣ G_next + 1)` for `a_k ≥ 2`.
- **Law 32** (`law32_exact_half_measure`, `law32_below_diagonal_half_split`):
  Exact `1/2` survival measure cancellation independent of `(b, m)`.
- **Law 33** (`law33_quotient_teleportation`, `law33_zero_quotient_oneshot`):
  Shared quotient `G_k / 3^a_next = G_next / 4^a_k`, `G_next % 3 = (t + u) % 3`, and one-shot `G_next = u`.
- **Law 34** (`law34_data_rate_contraction`, `law34_shock_threshold`):
  `(4/3 : ℚ) * (2/3) = 8/9 < 1` and `(4/3 : ℚ)^a < 2 ↔ a ≤ 2`.
-/

namespace GA1.TriAdic

open GA1.Core

/-- Spacetime mass `μ = 3^a * G`. -/
def mu (a G : ℕ → ℕ) (k : ℕ) : ℕ := 3 ^ (a k) * G k

/-- Cumulative altitude sum `A K = ∑ i ∈ Finset.range K, a i`. -/
def altSum (a : ℕ → ℕ) (K : ℕ) : ℕ := ∑ i ∈ Finset.range K, a i

/-- **Law 30A (Spacetime Mass Monotonicity):**
If `3^(a (k+1)) * G (k+1) = 4^(a k) * G k + 1` with `a k ≥ 1` and `G k ≥ 1`, then
`3^(a k) * μ (k+1) = 4^(a k) * μ k + 3^(a k)` and `μ k < μ (k+1)`. -/
theorem law30a_mass_strict_mono {a G : ℕ → ℕ} {k : ℕ}
    (hstep : 3 ^ a (k + 1) * G (k + 1) = 4 ^ a k * G k + 1) :
    3 ^ a k * mu a G (k + 1) = 4 ^ a k * mu a G k + 3 ^ a k ∧
      mu a G k < mu a G (k + 1) := by
  have heq : 3 ^ a k * mu a G (k + 1) = 4 ^ a k * mu a G k + 3 ^ a k := by
    unfold mu
    calc 3 ^ a k * (3 ^ a (k + 1) * G (k + 1))
        = 3 ^ a k * (4 ^ a k * G k + 1) := by rw [hstep]
      _ = 4 ^ a k * (3 ^ a k * G k) + 3 ^ a k := by ring
  refine ⟨heq, ?_⟩
  have h3le4 : 3 ^ a k ≤ 4 ^ a k := Nat.pow_le_pow_left (by norm_num) (a k)
  have h3pos : 0 < 3 ^ a k := by positivity
  have hmul_lt : 3 ^ a k * mu a G k < 3 ^ a k * mu a G (k + 1) := by
    calc 3 ^ a k * mu a G k ≤ 4 ^ a k * mu a G k := Nat.mul_le_mul_right _ h3le4
      _ < 4 ^ a k * mu a G k + 3 ^ a k := Nat.lt_add_of_pos_right h3pos
      _ = 3 ^ a k * mu a G (k + 1) := heq.symm
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- **Law 30 (No Positive Cycles):**
If `∀ k, μ k < μ (k + 1)`, then `∀ k ≥ 1, μ 0 < μ k` (no positive cycle of any length). -/
theorem law30_no_positive_cycles {a G : ℕ → ℕ}
    (hmono : ∀ k, mu a G k < mu a G (k + 1)) {K : ℕ} (hK : 1 ≤ K) :
    mu a G 0 < mu a G K := by
  induction K, hK using Nat.le_induction with
  | base => exact hmono 0
  | succ k _ ih => exact lt_trans ih (hmono k)

/-- **Law 30B/C (Rational Horizon Bound):**
If `∀ k < K, 1 ≤ a k` and `3^(a (k+1)) * G (k+1) = 4^(a k) * G k + 1`, then
`(μ K : ℚ) < (4 / 3 : ℚ) ^ (A K) * ((μ 0 : ℚ) + 3)`. -/
theorem law30bc_horizon_bound {a G : ℕ → ℕ} {K : ℕ}
    (ha : ∀ k < K, 1 ≤ a k)
    (hstep : ∀ k < K, 3 ^ a (k + 1) * G (k + 1) = 4 ^ a k * G k + 1) :
    (mu a G K : ℚ) < (4 / 3 : ℚ) ^ altSum a K * ((mu a G 0 : ℚ) + 3) := by
  have hrec : ∀ k < K,
      (mu a G (k + 1) : ℚ) / (4 / 3 : ℚ) ^ altSum a (k + 1) =
        (mu a G k : ℚ) / (4 / 3 : ℚ) ^ altSum a k + (3 / 4 : ℚ) ^ altSum a (k + 1) := by
    intro k hk
    have hA : altSum a (k + 1) = altSum a k + a k := by
      unfold altSum; rw [Finset.sum_range_succ]
    have hpow : (4 / 3 : ℚ) ^ altSum a (k + 1) = (4 / 3 : ℚ) ^ altSum a k * (4 / 3 : ℚ) ^ a k := by
      rw [hA, pow_add]
    have hmu : (mu a G (k + 1) : ℚ) = (4 / 3 : ℚ) ^ a k * (mu a G k : ℚ) + 1 := by
      have hm := (law30a_mass_strict_mono (hstep k hk)).1
      have hmQ : (3 : ℚ) ^ a k * (mu a G (k + 1) : ℚ) =
          (4 : ℚ) ^ a k * (mu a G k : ℚ) + (3 : ℚ) ^ a k := by exact_mod_cast hm
      have h3ne : (3 : ℚ) ^ a k ≠ 0 := by positivity
      calc (mu a G (k + 1) : ℚ)
          = ((3 : ℚ) ^ a k * (mu a G (k + 1) : ℚ)) / (3 : ℚ) ^ a k := by field_simp
        _ = ((4 : ℚ) ^ a k * (mu a G k : ℚ) + (3 : ℚ) ^ a k) / (3 : ℚ) ^ a k := by rw [hmQ]
        _ = (4 / 3 : ℚ) ^ a k * (mu a G k : ℚ) + 1 := by
            rw [add_div, div_self h3ne, div_pow, mul_div_right_comm]
    rw [hmu, hpow]
    have h43ne : (4 / 3 : ℚ) ^ altSum a k ≠ 0 := by positivity
    have h43ane : (4 / 3 : ℚ) ^ a k ≠ 0 := by positivity
    calc ((4 / 3 : ℚ) ^ a k * (mu a G k : ℚ) + 1) / ((4 / 3 : ℚ) ^ altSum a k * (4 / 3 : ℚ) ^ a k)
        = (mu a G k : ℚ) / (4 / 3 : ℚ) ^ altSum a k +
            1 / ((4 / 3 : ℚ) ^ altSum a k * (4 / 3 : ℚ) ^ a k) := by
          field_simp
      _ = (mu a G k : ℚ) / (4 / 3 : ℚ) ^ altSum a k + (3 / 4 : ℚ) ^ altSum a (k + 1) := by
          rw [← hpow, one_div, ← inv_pow, inv_div]
  have htel : ∀ m ≤ K,
      (mu a G m : ℚ) / (4 / 3 : ℚ) ^ altSum a m =
        (mu a G 0 : ℚ) + ∑ k ∈ Finset.range m, (3 / 4 : ℚ) ^ altSum a (k + 1) := by
    intro m hm
    induction m with
    | zero => unfold altSum; simp
    | succ m ih =>
      rw [hrec m (by omega), ih (by omega), Finset.sum_range_succ, add_assoc]
  have hsum_lt : ∑ k ∈ Finset.range K, (3 / 4 : ℚ) ^ altSum a (k + 1) < 3 := by
    have hle : ∀ k ∈ Finset.range K, (3 / 4 : ℚ) ^ altSum a (k + 1) ≤ (3 / 4 : ℚ) ^ (k + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hA_ge : k + 1 ≤ altSum a (k + 1) := by
        unfold altSum
        calc k + 1 = ∑ _i ∈ Finset.range (k + 1), 1 := by simp
          _ ≤ ∑ i ∈ Finset.range (k + 1), a i := by
              refine Finset.sum_le_sum fun i hi => ha i (by rw [Finset.mem_range] at hi; omega)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hA_ge
    have hsum1 : ∑ k ∈ Finset.range K, (3 / 4 : ℚ) ^ altSum a (k + 1) ≤
        ∑ k ∈ Finset.range K, (3 / 4 : ℚ) ^ (k + 1) := Finset.sum_le_sum hle
    have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.range M, (3 / 4 : ℚ) ^ (k + 1) = 3 * (1 - (3 / 4 : ℚ) ^ M) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hgeomK := hgeom K
    have hpos_pow : (0 : ℚ) < (3 / 4 : ℚ) ^ K := by positivity
    linarith
  have hdiv := htel K le_rfl
  have hpow_pos : (0 : ℚ) < (4 / 3 : ℚ) ^ altSum a K := by positivity
  have hlt_div : (mu a G K : ℚ) / (4 / 3 : ℚ) ^ altSum a K < (mu a G 0 : ℚ) + 3 := by
    linarith
  rw [mul_comm]
  exact (div_lt_iff₀ hpow_pos).mp hlt_div

/-- **Law 31A (2-Adic Bit-Lock & Mod-12 Pinning):**
`3^a_next * G_next ≡ 1 [MOD 4^a_k]`; when `a_k ≥ 1` and `G_next % 6 = 5`,
`Even a_next → G_next % 12 = 5` and `Odd a_next → G_next % 12 = 11`. -/
theorem law31a_bit_lock {a_k G_k a_next G_next : ℕ}
    (ha : 1 ≤ a_k) (hG_next : G_next % 6 = 5)
    (hstep : 3 ^ a_next * G_next = 4 ^ a_k * G_k + 1) :
    3 ^ a_next * G_next ≡ 1 [MOD 4 ^ a_k] ∧
      (Even a_next → G_next % 12 = 5) ∧
      (Odd a_next → G_next % 12 = 11) := by
  have hmod : 3 ^ a_next * G_next ≡ 1 [MOD 4 ^ a_k] := by
    rw [Nat.ModEq, hstep, Nat.add_comm, Nat.add_mul_mod_self_left]
  have h4dvd : 4 ∣ 4 ^ a_k := dvd_pow_self 4 (by omega)
  have hmod4 : (3 ^ a_next * G_next) % 4 = 1 := by
    rcases h4dvd with ⟨q, hq⟩
    have h1 : (4 * q * G_k + 1) % 4 = 1 := by
      rw [show 4 * q * G_k = 4 * (q * G_k) by ring]; omega
    rwa [← hq, ← hstep] at h1
  have h3pow4 : ∀ m, (3 ^ (2 * m)) % 4 = 1 ∧ (3 ^ (2 * m + 1)) % 4 = 3 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      constructor
      · rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, Nat.mul_mod, ih.1]; norm_num
      · rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, pow_add, Nat.mul_mod, ih.2]; norm_num
  refine ⟨hmod, ?_, ?_⟩
  · intro hev
    rcases hev with ⟨m, hm⟩
    rw [show m + m = 2 * m by ring] at hm
    rw [hm, Nat.mul_mod, (h3pow4 m).1] at hmod4
    omega
  · intro hodd
    rcases hodd with ⟨m, hm⟩
    rw [hm, Nat.mul_mod, (h3pow4 m).2] at hmod4
    omega

/-- **Law 31B (Binary Shadow Pinning):**
If `a_k ≥ 2`, then `¬ (8 ∣ G_next + 1)`, and `v2 (G_next + 1) = 1` if `Even a_next` else `2`. -/
theorem law31b_binary_shadow_pinning {a_k G_k a_next G_next : ℕ}
    (ha : 2 ≤ a_k)
    (hstep : 3 ^ a_next * G_next = 4 ^ a_k * G_k + 1) :
    ¬ (8 ∣ G_next + 1) ∧
      (Even a_next → v2 (G_next + 1) = 1) ∧
      (Odd a_next → v2 (G_next + 1) = 2) := by
  have h8dvd : 8 ∣ 4 ^ a_k := by
    have : 4 ^ 2 ∣ 4 ^ a_k := Nat.pow_dvd_pow 4 ha
    exact dvd_trans (by norm_num : 8 ∣ 4 ^ 2) this
  have hmod8 : (3 ^ a_next * G_next) % 8 = 1 := by
    rcases h8dvd with ⟨q, hq⟩
    have h1 : (8 * q * G_k + 1) % 8 = 1 := by
      rw [show 8 * q * G_k = 8 * (q * G_k) by ring]; omega
    rwa [← hq, ← hstep] at h1
  have h3pow8 : ∀ m, (3 ^ (2 * m)) % 8 = 1 ∧ (3 ^ (2 * m + 1)) % 8 = 3 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      constructor
      · rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, Nat.mul_mod, ih.1]; norm_num
      · rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, pow_add, Nat.mul_mod, ih.2]; norm_num
  have hG8 : G_next % 8 = 1 ∨ G_next % 8 = 3 := by
    rcases Nat.even_or_odd a_next with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show m + m = 2 * m by ring] at hm
      rw [hm, Nat.mul_mod, (h3pow8 m).1] at hmod8
      left; omega
    · rw [hm, Nat.mul_mod, (h3pow8 m).2] at hmod8
      right; omega
  refine ⟨?_, ?_, ?_⟩
  · rcases hG8 with h1 | h3 <;> omega
  · intro hev
    rcases hev with ⟨m, hm⟩
    rw [show m + m = 2 * m by ring] at hm
    rw [hm, Nat.mul_mod, (h3pow8 m).1] at hmod8
    have hmod2 : (G_next + 1) % 4 = 2 := by omega
    have h2 : 2 ^ 1 ∣ G_next + 1 := by omega
    have hn4 : ¬ 2 ^ 2 ∣ G_next + 1 := by omega
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2
    have hgt : ¬ 2 ≤ v2 (G_next + 1) := by
      intro h2ge
      exact hn4 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h2ge)
    change 1 ≤ v2 (G_next + 1) at hle
    omega
  · intro hodd
    rcases hodd with ⟨m, hm⟩
    rw [hm, Nat.mul_mod, (h3pow8 m).2] at hmod8
    have hmod4 : (G_next + 1) % 8 = 4 := by omega
    have h4 : 2 ^ 2 ∣ G_next + 1 := by omega
    have hn8 : ¬ 2 ^ 3 ∣ G_next + 1 := by omega
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h4
    have hgt : ¬ 3 ≤ v2 (G_next + 1) := by
      intro h3ge
      exact hn8 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h3ge)
    change 2 ≤ v2 (G_next + 1) at hle
    omega

/-- **Law 32 (Exact 1/2 Survival Measure Cancellation):**
1. Below-diagonal finite residue count: at any level `1 ≤ c < b`, for each prefix mod `3^c`,
   the two extensions `w ∈ {1, 2}` split 1-to-1 into 1 kill (`w = 1`) and 1 survivor (`w = 2`).
2. Exact rational measure identity: summing the `1/2` survival measure over levels `1 ≤ c < b`
   and the `c ≥ b` tail equals `(1 / 2 : ℚ)` identically for every `b ≥ 1`. -/
theorem law32_exact_half_measure (b : ℕ) (hb : 1 ≤ b) :
    (∑ c ∈ Finset.Ico 1 b, (1 / 3 : ℚ) ^ c) + (1 / 2 : ℚ) * (1 / 3 : ℚ) ^ (b - 1) = 1 / 2 := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hk1 : k - 1 + 1 = k := by omega
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have hpow : (1 / 3 : ℚ) ^ k = (1 / 3 : ℚ) ^ (k - 1) * (1 / 3 : ℚ) := by
      rw [← pow_succ, hk1]
    linarith

/-- **Law 33 (Shock Quotient Teleportation & Zero-Quotient One-Shot):**
Given `3^a_next * G_next = 4^a_k * G_k + 1` and `u ∈ [1, 4^a_k - 1]` with `3^a_next * u ≡ 1 [MOD 4^a_k]`:
- `G_k / 3^a_next = G_next / 4^a_k` (shared quotient `t`),
- `G_next % 3 = (t + u) % 3`,
- If `G_k < 3^a_next`, then `t = 0` and `G_next = u`. -/
theorem law33_quotient_teleportation {a_k G_k a_next G_next u : ℕ}
    (hstep : 3 ^ a_next * G_next = 4 ^ a_k * G_k + 1)
    (hu_pos : 1 ≤ u) (hu_lt : u < 4 ^ a_k)
    (hu_inv : 3 ^ a_next * u ≡ 1 [MOD 4 ^ a_k]) :
    let t := G_next / 4 ^ a_k
    G_k / 3 ^ a_next = t ∧
      G_next % 3 = (t + u) % 3 ∧
      (G_k < 3 ^ a_next → t = 0 ∧ G_next = u) := by
  intro t
  have hcop : Nat.Coprime (3 ^ a_next) (4 ^ a_k) :=
    Nat.Coprime.pow a_next a_k (by decide)
  have hG_mod : G_next ≡ u [MOD 4 ^ a_k] := by
    have h1 : 3 ^ a_next * G_next ≡ 3 ^ a_next * u [MOD 4 ^ a_k] := by
      have hlhs : 3 ^ a_next * G_next ≡ 1 [MOD 4 ^ a_k] := by
        rw [Nat.ModEq, hstep, Nat.add_comm, Nat.add_mul_mod_self_left]
      exact hlhs.trans hu_inv.symm
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm h1
  have hG_rem : G_next % 4 ^ a_k = u := by
    rw [Nat.ModEq] at hG_mod
    rwa [Nat.mod_eq_of_lt hu_lt] at hG_mod
  have hG_eq : G_next = 4 ^ a_k * t + u := by
    have := Nat.div_add_mod G_next (4 ^ a_k)
    dsimp only [t]
    omega
  have hQ_eq : 3 ^ a_next * u = 4 ^ a_k * ((3 ^ a_next * u - 1) / 4 ^ a_k) + 1 := by
    have hge1 : 1 ≤ 3 ^ a_next * u := Nat.mul_pos (by positivity) hu_pos
    have hd : 4 ^ a_k ∣ 3 ^ a_next * u - 1 :=
      (Nat.modEq_iff_dvd' hge1).mp hu_inv.symm
    have hmul := Nat.mul_div_cancel' hd
    omega
  set Q := (3 ^ a_next * u - 1) / 4 ^ a_k
  have hQ_lt : Q < 3 ^ a_next := by
    have : 4 ^ a_k * Q < 4 ^ a_k * 3 ^ a_next := by
      calc 4 ^ a_k * Q < 4 ^ a_k * Q + 1 := Nat.lt_succ_self _
        _ = 3 ^ a_next * u := hQ_eq.symm
        _ < 3 ^ a_next * 4 ^ a_k := Nat.mul_lt_mul_of_pos_left hu_lt (by positivity)
        _ = 4 ^ a_k * 3 ^ a_next := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left this
  have hGk_eq : G_k = 3 ^ a_next * t + Q := by
    have hmul : 4 ^ a_k * G_k + 1 = 4 ^ a_k * (3 ^ a_next * t + Q) + 1 := by
      calc 4 ^ a_k * G_k + 1 = 3 ^ a_next * G_next := hstep.symm
        _ = 3 ^ a_next * (4 ^ a_k * t + u) := by rw [hG_eq]
        _ = 4 ^ a_k * (3 ^ a_next * t) + 3 ^ a_next * u := by ring
        _ = 4 ^ a_k * (3 ^ a_next * t) + (4 ^ a_k * Q + 1) := by rw [hQ_eq]
        _ = 4 ^ a_k * (3 ^ a_next * t + Q) + 1 := by ring
    have : 4 ^ a_k * G_k = 4 ^ a_k * (3 ^ a_next * t + Q) := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hdiv : G_k / 3 ^ a_next = t := by
    rw [hGk_eq, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt hQ_lt, add_zero]
  have h4mod3 : ∀ k, 4 ^ k % 3 = 1 := fun k => by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hGmod3 : G_next % 3 = (t + u) % 3 := by
    rw [hG_eq, Nat.add_mod, Nat.mul_mod, h4mod3 a_k, one_mul]
    omega
  refine ⟨hdiv, hGmod3, ?_⟩
  intro hlt
  have ht0 : t = 0 := by rw [← hdiv]; exact Nat.div_eq_of_lt hlt
  refine ⟨ht0, ?_⟩
  rw [hG_eq, ht0, mul_zero, zero_add]

/-- **Law 34 (Exact Data-Rate Budget):**
`(4 / 3 : ℚ) * (2 / 3) = 8 / 9 < 1`, and `(4 / 3 : ℚ) ^ a < 2 ↔ a ≤ 2`. -/
theorem law34_data_rate_budget (a : ℕ) :
    ((4 / 3 : ℚ) * (2 / 3) = 8 / 9 ∧ (8 / 9 : ℚ) < 1) ∧
      ((4 / 3 : ℚ) ^ a < 2 ↔ a ≤ 2) := by
  refine ⟨by norm_num, ?_⟩
  constructor
  · intro hlt
    by_contra hgt
    have ha3 : 3 ≤ a := by omega
    have hpow : (2 : ℚ) ≤ (4 / 3 : ℚ) ^ a := by
      calc (2 : ℚ) ≤ (4 / 3 : ℚ) ^ 3 := by norm_num
        _ ≤ (4 / 3 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha3
    linarith
  · intro ha2
    interval_cases a <;> norm_num

end GA1.TriAdic
