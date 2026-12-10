import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# GA1.Mahler32PhasePlane — Base-3/2 Shock-to-Shock Tri-Adic Phase Plane,
  Mod-12 Instant Kill, 2-Adic LTE, and No-3^e Lock (GA-1 v4.0)

Formalizes Lemma 3.3:
- Exact base-3/2 shock-to-shock recurrence `2^(a_{k+1}+1) * G_{k+1} = 3^(a_k+1) * G_k + 1`
  and 3-adic bit-lock `2^(a_{k+1}+1) * G_{k+1} ≡ 1 [MOD 3^(a_k+1)]`.
- Mod-12 Survival Filter (`a_k` odd → `G_k % 12 = 7`; `a_k` even → `G_k % 12 = 5`) and
  Mod-12 Instant-Kill Filter (`G_k % 12 = 1 ∨ G_k % 12 = 11` forces `a_{k+1} = 0`, i.e., `11`).
- Law 56B Deep-Resonance Lock: `a_k = 1` and `a_{k+1} ≥ 5` iff `G_k % 64 = 7`.
- Exact 2-adic LTE: for even `m ≥ 2`, `v2 (3^m - 1) = 2 + v2 m`.
- Three-Regime 2-Adic Phase Plane (Below Diagonal, Above Diagonal with Altitude Gravity,
  Resonance Tunnel) for both odd and even `a_k`.
- No-`3^e` Lock: along any valid Mahler-3/2 orbit avoiding `11`, `g_n ≠ 3^e` for all `n > e`.
-/

namespace GA1.Mahler32PhasePlane

/-- The 2-adic valuation `v₂(n) = n.factorization 2`. -/
def v2 (n : ℕ) : ℕ := n.factorization 2

lemma v2_dvd_iff {n k : ℕ} (hn : n ≠ 0) : 2 ^ k ∣ n ↔ k ≤ v2 n :=
  Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn

lemma pow_v2_dvd (n : ℕ) : 2 ^ v2 n ∣ n := Nat.ordProj_dvd n 2

lemma v2_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : v2 (a * b) = v2 a + v2 b := by
  simp [v2, Nat.factorization_mul ha hb]

lemma v2_pow_two (k : ℕ) : v2 (2 ^ k) = k := by
  simp [v2, Nat.Prime.factorization_pow Nat.prime_two]

lemma v2_eq_zero_of_odd {n : ℕ} (hodd : n % 2 = 1) : v2 n = 0 := by
  by_contra h
  have h1 : 1 ≤ v2 n := by omega
  have hdvd : 2 ^ 1 ∣ n := (v2_dvd_iff (by omega)).mpr h1
  omega

/-- **3-Adic Bit-Lock (Base-3/2):**
Along `2^(a_next+1) * G_next = 3^(a_k+1) * G_k + 1`, we have `2^(a_next+1) * G_next ≡ 1 [MOD 3^(a_k+1)]`. -/
theorem mahler32_bit_lock_3adic {a_k a_next G_k G_next : ℕ}
    (hshock : 2 ^ (a_next + 1) * G_next = 3 ^ (a_k + 1) * G_k + 1) :
    2 ^ (a_next + 1) * G_next ≡ 1 [MOD 3 ^ (a_k + 1)] := by
  rw [hshock, Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]

lemma pow3_mod4 (n : ℕ) : (Even n → 3 ^ n % 4 = 1) ∧ (Odd n → 3 ^ n % 4 = 3) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun h => by rcases h with ⟨k, hk⟩; omega⟩
  | succ n ih =>
    constructor
    · intro h
      have hodd : Odd n := by rcases h with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      rw [pow_succ, Nat.mul_mod, ih.2 hodd]
    · intro h
      have hev : Even n := by rcases h with ⟨k, hk⟩; exact ⟨k, by omega⟩
      rw [pow_succ, Nat.mul_mod, ih.1 hev]

lemma pow2_mod3 (n : ℕ) : (Even n → 2 ^ n % 3 = 1) ∧ (Odd n → 2 ^ n % 3 = 2) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun h => by rcases h with ⟨k, hk⟩; omega⟩
  | succ n ih =>
    constructor
    · intro h
      have hodd : Odd n := by rcases h with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      rw [pow_succ, Nat.mul_mod, ih.2 hodd]
    · intro h
      have hev : Even n := by rcases h with ⟨k, hk⟩; exact ⟨k, by omega⟩
      rw [pow_succ, Nat.mul_mod, ih.1 hev]

/-- **Lemma 3.3(2a) (Mod-12 Survival Filter):** -/
theorem mahler32_mod12_survival {a_k a_next G_k G_next : ℕ}
    (ha_next : 1 ≤ a_next)
    (hprev3 : 2 ^ (a_k + 1) * G_k % 3 = 1)
    (hshock : 2 ^ (a_next + 1) * G_next = 3 ^ (a_k + 1) * G_k + 1) :
    (Odd a_k → G_k % 12 = 7) ∧ (Even a_k → G_k % 12 = 5) := by
  have h4dvd : 4 ∣ 3 ^ (a_k + 1) * G_k + 1 := by
    rw [← hshock]
    have hpow : 4 ∣ 2 ^ (a_next + 1) := by
      have : 2 ^ (a_next + 1) = 4 * 2 ^ (a_next - 1) := by
        calc 2 ^ (a_next + 1) = 2 ^ (2 + (a_next - 1)) := by congr 1; omega
          _ = 2 ^ 2 * 2 ^ (a_next - 1) := pow_add 2 2 (a_next - 1)
          _ = 4 * 2 ^ (a_next - 1) := by norm_num
      exact ⟨2 ^ (a_next - 1), this⟩
    exact dvd_mul_of_dvd_left hpow G_next
  have h4mod : (3 ^ (a_k + 1) * G_k + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4dvd
  constructor
  · intro hodd
    have hev : Even (a_k + 1) := by rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    have h2m := (pow2_mod3 (a_k + 1)).1 hev
    have h3m := (pow3_mod4 (a_k + 1)).1 hev
    have hG3 : G_k % 3 = 1 := by rw [Nat.mul_mod, h2m] at hprev3; omega
    have hG4 : G_k % 4 = 3 := by rw [Nat.add_mod, Nat.mul_mod, h3m] at h4mod; omega
    omega
  · intro hev
    have hodd : Odd (a_k + 1) := by rcases hev with ⟨k, hk⟩; exact ⟨k, by omega⟩
    have h2m := (pow2_mod3 (a_k + 1)).2 hodd
    have h3m := (pow3_mod4 (a_k + 1)).2 hodd
    have hG3 : G_k % 3 = 2 := by rw [Nat.mul_mod, h2m] at hprev3; omega
    have hG4 : G_k % 4 = 1 := by rw [Nat.add_mod, Nat.mul_mod, h3m] at h4mod; omega
    omega

/-- **Lemma 3.3(2b) (Mod-12 Instant-Kill Filter):** -/
theorem mahler32_mod12_instant_kill {a_k a_next G_k G_next : ℕ}
    (hprev3 : 2 ^ (a_k + 1) * G_k % 3 = 1)
    (hshock : 2 ^ (a_next + 1) * G_next = 3 ^ (a_k + 1) * G_k + 1)
    (hkill : G_k % 12 = 1 ∨ G_k % 12 = 11) :
    a_next = 0 := by
  by_contra hne
  have ha1 : 1 ≤ a_next := by omega
  have hsurv := mahler32_mod12_survival ha1 hprev3 hshock
  rcases Nat.even_or_odd a_k with hev | hodd
  · have := hsurv.2 hev; omega
  · have := hsurv.1 hodd; omega

/-- **Lemma 3.3(3) (Law 56B Deep-Resonance Lock at `a_k = 1`):** -/
theorem mahler32_a1_resonance_lock {a_next G_k G_next : ℕ}
    (hGnext_odd : G_next % 2 = 1)
    (hshock : 2 ^ (a_next + 1) * G_next = 3 ^ (1 + 1) * G_k + 1) :
    5 ≤ a_next ↔ G_k % 64 = 7 := by
  have h9 : 2 ^ (a_next + 1) * G_next = 9 * G_k + 1 := by simpa using hshock
  constructor
  · intro ha5
    have h64 : 64 ∣ 2 ^ (a_next + 1) := by
      have : 2 ^ (a_next + 1) = 64 * 2 ^ (a_next - 5) := by
        calc 2 ^ (a_next + 1) = 2 ^ (6 + (a_next - 5)) := by congr 1; omega
          _ = 2 ^ 6 * 2 ^ (a_next - 5) := pow_add 2 6 (a_next - 5)
          _ = 64 * 2 ^ (a_next - 5) := by norm_num
      exact ⟨2 ^ (a_next - 5), this⟩
    have hdvd : 64 ∣ 9 * G_k + 1 := by rw [← h9]; exact dvd_mul_of_dvd_left h64 G_next
    have hmod : (9 * G_k + 1) % 64 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  · intro hG64
    by_contra hlt
    push Not at hlt
    have hdvd : 64 ∣ 2 ^ (a_next + 1) * G_next := by
      rw [h9]
      exact Nat.dvd_of_mod_eq_zero (by omega : (9 * G_k + 1) % 64 = 0)
    have hcop : Nat.Coprime 64 G_next := by
      have h2 : Nat.Coprime 2 G_next := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hGnext_odd)
      have h2p : Nat.Coprime (2 ^ 6) G_next := h2.pow_left 6
      norm_num at h2p; exact h2p
    have h64_pow : 64 ∣ 2 ^ (a_next + 1) := hcop.dvd_of_dvd_mul_right hdvd
    have hle : 64 ≤ 2 ^ (a_next + 1) := Nat.le_of_dvd (by positivity) h64_pow
    interval_cases a_next <;> norm_num at hle

/-- **Exact 2-Adic Lifting-the-Exponent (LTE) for `3^m - 1` (`m` even, `m ≥ 2`):**
`v2 (3^m - 1) = 2 + v2 m`. -/
theorem lte_v2_three_pow_sub_one {m : ℕ} (hm_pos : 0 < m) (hm_even : Even m) :
    v2 (3 ^ m - 1) = 2 + v2 m := by
  let k := v2 m
  have hk_pos : 1 ≤ k := by
    have h2m : 2 ^ 1 ∣ m := by simpa using even_iff_two_dvd.mp hm_even
    exact (v2_dvd_iff (by omega)).mp h2m
  obtain ⟨t, ht⟩ := pow_v2_dvd m
  have ht_odd : t % 2 = 1 := by
    by_contra h
    have h2t : 2 ∣ t := by omega
    obtain ⟨t', rfl⟩ := h2t
    have : 2 ^ (k + 1) ∣ m := ⟨t', by rw [ht]; ring⟩
    have hle : k + 1 ≤ v2 m := (v2_dvd_iff (by omega)).mp this
    omega
  -- Step 1: v2 (3^(2^r) - 1) = 2 + r for r ≥ 1
  have hpow2 : ∀ r : ℕ, 1 ≤ r → v2 (3 ^ (2 ^ r) - 1) = 2 + r := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
      · have : (3 ^ 2 ^ 1 - 1 : ℕ) = 2 ^ 3 := by norm_num
        rw [this, v2_pow_two]
      · have hr1 : 1 ≤ r := hrpos
        have hfac : 3 ^ (2 ^ (r + 1)) - 1 = (3 ^ (2 ^ r) - 1) * (3 ^ (2 ^ r) + 1) := by
          have hsq : 3 ^ (2 ^ (r + 1)) = (3 ^ (2 ^ r)) ^ 2 := by
            rw [← pow_mul, ← pow_succ]
          rw [hsq]
          have h1 : 1 ≤ 3 ^ (2 ^ r) := Nat.one_le_pow _ _ (by norm_num)
          have h2 : 1 ≤ (3 ^ (2 ^ r)) ^ 2 := Nat.one_le_pow _ _ (by positivity)
          zify [h1, h2]; ring
        have hne1 : 3 ^ (2 ^ r) - 1 ≠ 0 := by
          have : 1 < 3 ^ (2 ^ r) := one_lt_pow₀ (by norm_num) (by positivity)
          omega
        have hne2 : 3 ^ (2 ^ r) + 1 ≠ 0 := by positivity
        rw [hfac, v2_mul hne1 hne2, ih hr1]
        have hmod4 : 3 ^ (2 ^ r) % 4 = 1 := by
          apply (pow3_mod4 (2 ^ r)).1
          have : 2 ^ r = 2 * 2 ^ (r - 1) := by
            rw [← pow_succ']; congr 1; omega
          exact ⟨2 ^ (r - 1), by omega⟩
        have h2dvd : 2 ^ 1 ∣ 3 ^ (2 ^ r) + 1 := by
          simp only [pow_one]; omega
        have h4ndvd : ¬ (2 ^ 2 ∣ 3 ^ (2 ^ r) + 1) := by
          norm_num; omega
        have hge : 1 ≤ v2 (3 ^ (2 ^ r) + 1) := (v2_dvd_iff hne2).mp h2dvd
        have hlt : v2 (3 ^ (2 ^ r) + 1) < 2 := by
          by_contra hge2
          push Not at hge2
          exact h4ndvd ((v2_dvd_iff hne2).mpr hge2)
        omega
  -- Step 2: 3^(2^k * t) - 1 = (3^(2^k) - 1) * (∑_{i < t} (3^(2^k))^i), and the sum is odd
  let a := 3 ^ (2 ^ k)
  have ha_ge : 1 ≤ a := Nat.one_le_pow _ _ (by norm_num)
  have hgeom : 3 ^ m - 1 = (a - 1) * ∑ i ∈ Finset.range t, a ^ i := by
    have hm_eq : 3 ^ m = a ^ t := by rw [ht, pow_mul]
    rw [hm_eq]
    zify [ha_ge, Nat.one_le_pow t a (by positivity)]
    have := geom_sum_mul (a : ℤ) t
    linarith
  have hsum_odd : (∑ i ∈ Finset.range t, a ^ i) % 2 = 1 := by
    have ha_odd : a % 2 = 1 := by
      have h3odd : ∀ n, 3 ^ n % 2 = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
      exact h3odd (2 ^ k)
    have hpow_odd : ∀ i, a ^ i % 2 = 1 := by
      intro i; induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ, Nat.mul_mod, ih, ha_odd]
    have hmod : (∑ i ∈ Finset.range t, a ^ i) % 2 = (∑ i ∈ Finset.range t, 1) % 2 := by
      rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hpow_odd i]
    rw [hmod, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, ht_odd]
  have ha1_ne : a - 1 ≠ 0 := by
    have : 1 < a := one_lt_pow₀ (by norm_num) (by positivity)
    omega
  have hsum_ne : (∑ i ∈ Finset.range t, a ^ i) ≠ 0 := by omega
  rw [hgeom, v2_mul ha1_ne hsum_ne, v2_eq_zero_of_odd hsum_odd, add_zero]
  exact hpow2 k hk_pos

/-- Helper: ultrametric valuation of `A + B` for `p = 2`. -/
lemma v2_add_cases {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    (v2 B < v2 A → v2 (A + B) = v2 B) ∧
    (v2 A < v2 B → v2 (A + B) = v2 A) ∧
    (v2 A = v2 B → v2 A + 1 ≤ v2 (A + B)) := by
  have hAB : A + B ≠ 0 := by omega
  let va := v2 A
  let vb := v2 B
  obtain ⟨qa, hqa⟩ := pow_v2_dvd A
  obtain ⟨qb, hqb⟩ := pow_v2_dvd B
  have hqa_odd : qa % 2 = 1 := by
    by_contra h
    obtain ⟨q', rfl⟩ : 2 ∣ qa := by omega
    have : 2 ^ (va + 1) ∣ A := ⟨q', by rw [hqa]; ring⟩
    have := (v2_dvd_iff hA).mp this
    omega
  have hqb_odd : qb % 2 = 1 := by
    by_contra h
    obtain ⟨q', rfl⟩ : 2 ∣ qb := by omega
    have : 2 ^ (vb + 1) ∣ B := ⟨q', by rw [hqb]; ring⟩
    have := (v2_dvd_iff hB).mp this
    omega
  refine ⟨fun hlt => ?_, fun hlt => ?_, fun heq => ?_⟩
  · have hfac : A + B = 2 ^ vb * (2 ^ (va - vb) * qa + qb) := by
      rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [← hqa, ← hqb]
    have hpow_even : 2 ^ (va - vb) % 2 = 0 := by
      have : 2 ^ (va - vb) = 2 * 2 ^ (va - vb - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    have hodd : (2 ^ (va - vb) * qa + qb) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, hpow_even]; omega
    rw [hfac, v2_mul (by positivity) (by omega), v2_pow_two, v2_eq_zero_of_odd hodd, add_zero]
  · have hfac : A + B = 2 ^ va * (qa + 2 ^ (vb - va) * qb) := by
      rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [← hqa, ← hqb]
    have hpow_even : 2 ^ (vb - va) % 2 = 0 := by
      have : 2 ^ (vb - va) = 2 * 2 ^ (vb - va - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    have hodd : (qa + 2 ^ (vb - va) * qb) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, hpow_even]; omega
    rw [hfac, v2_mul (by positivity) (by omega), v2_pow_two, v2_eq_zero_of_odd hodd, add_zero]
  · have hdvd : 2 ^ (va + 1) ∣ A + B := by
      have hfac : A + B = 2 ^ va * (qa + qb) := by rw [hqa, hqb, ← heq]; ring
      obtain ⟨q, hq⟩ : 2 ∣ qa + qb := by omega
      exact ⟨q, by rw [hfac, hq]; ring⟩
    exact (v2_dvd_iff hAB).mp hdvd

/-- **Lemma 3.3(4a) (2-Adic Three-Regime Phase Plane — Odd `a_k`):** -/
theorem mahler32_phase_plane_odd {a_k a_next G_k G_next : ℕ}
    (hodd : Odd a_k) (hGk_odd : G_k % 2 = 1) (hGnext_odd : G_next % 2 = 1)
    (hshock : 2 ^ (a_next + 1) * G_next = 3 ^ (a_k + 1) * G_k + 1) :
    let b := 2 + v2 (a_k + 1)
    let c := v2 (G_k + 1)
    (c < b → a_next + 1 = c) ∧
    (b < c → a_next + 1 = b) ∧
    (c = b → b + 1 ≤ a_next + 1) := by
  have hval_lhs : v2 (3 ^ (a_k + 1) * G_k + 1) = a_next + 1 := by
    rw [← hshock, v2_mul (by positivity) (by omega), v2_pow_two,
      v2_eq_zero_of_odd hGnext_odd, add_zero]
  have hsplit : 3 ^ (a_k + 1) * G_k + 1 = (3 ^ (a_k + 1) - 1) * G_k + (G_k + 1) := by
    have h1 : 1 ≤ 3 ^ (a_k + 1) := Nat.one_le_pow _ _ (by norm_num)
    zify [h1]; ring
  have hev : Even (a_k + 1) := by rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have h1 : 1 < 3 ^ (a_k + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hA_ne : (3 ^ (a_k + 1) - 1) * G_k ≠ 0 :=
    Nat.mul_ne_zero (by omega) (by omega)
  have hB_ne : G_k + 1 ≠ 0 := by omega
  have hvA : v2 ((3 ^ (a_k + 1) - 1) * G_k) = 2 + v2 (a_k + 1) := by
    rw [v2_mul (by omega) (by omega), lte_v2_three_pow_sub_one (by omega) hev,
      v2_eq_zero_of_odd hGk_odd, add_zero]
  have hadd := v2_add_cases hA_ne hB_ne
  rw [← hsplit, hval_lhs, hvA] at hadd
  exact ⟨hadd.1, hadd.2.1, fun h => hadd.2.2 h.symm⟩

/-- **Lemma 3.3(4b) (2-Adic Three-Regime Phase Plane — Even `a_k ≥ 2`):** -/
theorem mahler32_phase_plane_even {a_k a_next G_k G_next : ℕ}
    (ha_pos : 0 < a_k) (hev : Even a_k) (hGk_odd : G_k % 2 = 1) (hGnext_odd : G_next % 2 = 1)
    (hshock : 2 ^ (a_next + 1) * G_next = 3 ^ (a_k + 1) * G_k + 1) :
    let b := 2 + v2 a_k
    let c := v2 (3 * G_k + 1)
    (c < b → a_next + 1 = c) ∧
    (b < c → a_next + 1 = b) ∧
    (c = b → b + 1 ≤ a_next + 1) := by
  have hval_lhs : v2 (3 ^ (a_k + 1) * G_k + 1) = a_next + 1 := by
    rw [← hshock, v2_mul (by positivity) (by omega), v2_pow_two,
      v2_eq_zero_of_odd hGnext_odd, add_zero]
  have hsplit : 3 ^ (a_k + 1) * G_k + 1 = 3 * (3 ^ a_k - 1) * G_k + (3 * G_k + 1) := by
    have h1 : 1 ≤ 3 ^ a_k := Nat.one_le_pow _ _ (by norm_num)
    zify [h1]; rw [pow_succ]; ring
  have h1 : 1 < 3 ^ a_k := one_lt_pow₀ (by norm_num) (by omega)
  have hA_ne : 3 * (3 ^ a_k - 1) * G_k ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) (by omega)) (by omega)
  have hB_ne : 3 * G_k + 1 ≠ 0 := by omega
  have hvA : v2 (3 * (3 ^ a_k - 1) * G_k) = 2 + v2 a_k := by
    rw [v2_mul (Nat.mul_ne_zero (by norm_num) (by omega)) (by omega), v2_mul (by norm_num) (by omega),
      v2_eq_zero_of_odd (by decide : 3 % 2 = 1), v2_eq_zero_of_odd hGk_odd,
      zero_add, add_zero, lte_v2_three_pow_sub_one ha_pos hev]
  have hadd := v2_add_cases hA_ne hB_ne
  rw [← hsplit, hval_lhs, hvA] at hadd
  exact ⟨hadd.1, hadd.2.1, fun h => hadd.2.2 h.symm⟩

/-- **Altitude Gravity (Base-3/2):**
For all `a ≥ 5`, `1 + v₂(a + 1) < a`; for all `a ≥ 4`, `1 + v₂(a) < a`. -/
theorem mahler32_altitude_gravity :
    (∀ a : ℕ, 5 ≤ a → 1 + v2 (a + 1) < a) ∧
    (∀ a : ℕ, 4 ≤ a → 1 + v2 a < a) := by
  have hpow_gt : ∀ n : ℕ, 4 ≤ n → n + 1 < 2 ^ (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hn with h4 | hgt
      · have : n = 3 := by omega
        subst this; norm_num
      · have ih' := ih (by omega)
        have h2p : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
          have : n + 1 - 1 = (n - 1) + 1 := by omega
          rw [this, pow_succ']
        omega
  constructor
  · intro a ha
    by_contra hge
    push Not at hge
    have hdvd : 2 ^ (a - 1) ∣ a + 1 := (v2_dvd_iff (by omega)).mpr (by omega)
    have hle : 2 ^ (a - 1) ≤ a + 1 := Nat.le_of_dvd (by omega) hdvd
    have hlt := hpow_gt a (by omega)
    omega
  · intro a ha
    by_contra hge
    push Not at hge
    have hdvd : 2 ^ (a - 1) ∣ a := (v2_dvd_iff (by omega)).mpr (by omega)
    have hle : 2 ^ (a - 1) ≤ a := Nat.le_of_dvd (by omega) hdvd
    have hlt := hpow_gt a ha
    omega

/-- **Lemma 3.3(5) (No-`3^e` Lock):** -/
theorem mahler32_no_pow3_lock {g δ : ℕ → ℕ}
    (hstep : ∀ n, 2 * g (n + 1) = 3 * g n + δ n)
    (hδ : ∀ n, δ n = g n % 2)
    (hno11 : ∀ n, δ n = 1 → δ (n + 1) = 0)
    (e n : ℕ) (hne : e < n) :
    g n ≠ 3 ^ e := by
  intro heq
  rcases Nat.even_or_odd e with hev | hodd
  · have hback : ∀ j ≤ e, g (n - j) = 2 ^ j * 3 ^ (e - j) := by
      intro j hj
      induction j with
      | zero => simpa using heq
      | succ j ih =>
        have hstep_j := hstep (n - (j + 1))
        have hidx : n - (j + 1) + 1 = n - j := by omega
        rw [hidx, ih (by omega)] at hstep_j
        have h3dvd : 3 ∣ 3 ^ (e - j) := by
          have : 3 ^ (e - j) = 3 * 3 ^ (e - j - 1) := by
            rw [← pow_succ']; congr 1; omega
          exact ⟨3 ^ (e - j - 1), this⟩
        have h3lhs : 3 ∣ 2 * (2 ^ j * 3 ^ (e - j)) :=
          dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h3dvd _) _
        have hd_le : δ (n - (j + 1)) ≤ 1 := by rw [hδ]; omega
        have hd0 : δ (n - (j + 1)) = 0 := by omega
        rw [hd0, add_zero] at hstep_j
        have h3pow : 3 ^ (e - j) = 3 * 3 ^ (e - (j + 1)) := by
          rw [← pow_succ']; congr 1; omega
        rw [h3pow] at hstep_j
        have hcalc : 3 * g (n - (j + 1)) = 3 * (2 ^ (j + 1) * 3 ^ (e - (j + 1))) := by
          linarith [show 2 * (2 ^ j * (3 * 3 ^ (e - (j + 1)))) =
            3 * (2 ^ (j + 1) * 3 ^ (e - (j + 1))) by ring]
        omega
    have hbase := hback e le_rfl
    simp only [Nat.sub_self, pow_zero, mul_one] at hbase
    have hstep_prev := hstep (n - e - 1)
    have hidx : n - e - 1 + 1 = n - e := by omega
    rw [hidx, hbase] at hstep_prev
    have h2mod : (2 * 2 ^ e) % 3 = 2 := by
      have := (pow2_mod3 e).1 hev
      rw [Nat.mul_mod, this]
    have hd_le : δ (n - e - 1) ≤ 1 := by rw [hδ]; omega
    omega
  · have h3m4 := (pow3_mod4 e).2 hodd
    have hdn : δ n = 1 := by rw [hδ, heq]; omega
    have hdn1 : δ (n + 1) = 0 := hno11 n hdn
    have hstep_n := hstep n
    rw [heq, hdn] at hstep_n
    have hg1_even : g (n + 1) % 2 = 0 := by rw [← hδ]; exact hdn1
    omega

end GA1.Mahler32PhasePlane
