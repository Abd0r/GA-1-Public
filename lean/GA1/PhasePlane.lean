import GA1.Core

/-!
# GA1.PhasePlane — Ultrametric Phase Plane, Altitude Gravity & Mod-9 Slingshot (Laws 26–29)

This module formalizes:
- **3-Adic LTE Lemma** (`lte_v3_four_pow_sub_one`): `v3 (4^a - 1) = 1 + v3 a` and leading digit match.
- **Law 26 & Law 28** (`law26_phase_plane`, `law28_resonance_tunnel`): Three-regime phase plane
  (`c > b`, `c < b`, `c = b`) and Resonance Tunnel entry (`w = m → a_next ≥ b + 1`).
- **Law 27** (`law27a_altitude_gravity`, `law27b_ground_floor_countdown`, `law27c_lex_descent`):
  Strict lexicographic descent of `(a, c)` on every surviving off-tunnel step.
- **Law 29** (`pow3_lte_mod9`, `law29_mod9_slingshot`): 2nd-order mod-9 discriminant `Δ9 ∈ {0, 3, 6}`
  inside the Resonance Tunnel.
-/

namespace GA1.PhasePlane

open GA1.Core

/-- Helper: `v3 (3 ^ k * u) = k` whenever `0 < u` and `¬ 3 ∣ u`. -/
lemma v3_three_pow_mul {k u : ℕ} (hu : 0 < u) (hndvd : ¬ 3 ∣ u) :
    v3 (3 ^ k * u) = k := by
  unfold v3
  have hpos : 3 ^ k * u ≠ 0 := by positivity
  rw [Nat.factorization_mul (by positivity) hu.ne', Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_three,
    Nat.factorization_eq_zero_of_not_dvd hndvd]
  omega

/-- Helper: `(4 ^ t) % 9` for any `t : ℕ`. -/
lemma four_pow_mod9 (t : ℕ) :
    4 ^ t % 9 = match t % 3 with | 0 => 1 | 1 => 4 | _ => 7 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_lt t (by norm_num : 0 < 3) with ht
    interval_cases htm : t % 3 <;> simp [Nat.add_mod, htm]

/-- **3-Adic LTE Lemma (Lifting the Exponent for `4^a - 1`):**
For all `a ≥ 1`, `v3 (4^a - 1) = 1 + v3 a` and
`((4^a - 1) / 3^(1 + v3 a)) % 3 = (a / 3^(v3 a)) % 3`. -/
theorem lte_v3_four_pow_sub_one {a : ℕ} (ha : 1 ≤ a) :
    v3 (4 ^ a - 1) = 1 + v3 a ∧
      ((4 ^ a - 1) / 3 ^ (1 + v3 a)) % 3 = (a / 3 ^ v3 a) % 3 := by
  set v := v3 a
  set t := a / 3 ^ v
  have hdvd : 3 ^ v ∣ a := Nat.ordProj_dvd a 3
  have ha_eq : a = 3 ^ v * t := (Nat.mul_div_cancel' hdvd).symm
  have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by positivity)
  have ht_ndvd : ¬ 3 ∣ t := by
    intro h3
    rcases h3 with ⟨k, hk⟩
    have h3v1 : 3 ^ (v + 1) ∣ a := by
      refine ⟨k, ?_⟩
      calc a = 3 ^ v * t := ha_eq
        _ = 3 ^ v * (3 * k) := by rw [hk]
        _ = 3 ^ (v + 1) * k := by ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp h3v1
    change v + 1 ≤ v at hle
    omega
  have ht_mod3 : t % 3 = 1 ∨ t % 3 = 2 := by omega
  have hbase : ∃ u0, 4 ^ t = 1 + 3 * u0 ∧ u0 % 3 = t % 3 := by
    have hge1 : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by norm_num)
    refine ⟨(4 ^ t - 1) / 3, ?_, ?_⟩
    · have h4mod3 : 4 ^ t % 3 = 1 := by
        have h9 := four_pow_mod9 t
        rcases ht_mod3 with h1 | h2
        · rw [h1] at h9
          have h9' : 4 ^ t % 9 = 4 := by simpa using h9
          omega
        · rw [h2] at h9
          have h9' : 4 ^ t % 9 = 7 := by simpa using h9
          omega
      omega
    · have h9 := four_pow_mod9 t
      rcases ht_mod3 with h1 | h2
      · rw [h1] at h9
        have h9' : 4 ^ t % 9 = 4 := by simpa using h9
        omega
      · rw [h2] at h9
        have h9' : 4 ^ t % 9 = 7 := by simpa using h9
        omega
  have hind : ∀ k, ∃ uk, 4 ^ (3 ^ k * t) = 1 + 3 ^ (k + 1) * uk ∧ uk % 3 = t % 3 := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      rcases ih with ⟨uk, huk_eq, huk_mod⟩
      refine ⟨uk + 3 ^ (k + 1) * uk ^ 2 + 3 ^ (2 * k + 1) * uk ^ 3, ?_, ?_⟩
      · calc 4 ^ (3 ^ (k + 1) * t)
            = (4 ^ (3 ^ k * t)) ^ 3 := by rw [pow_succ', mul_assoc, pow_mul']
          _ = (1 + 3 ^ (k + 1) * uk) ^ 3 := by rw [huk_eq]
          _ = 1 + 3 ^ (k + 1 + 1) * (uk + 3 ^ (k + 1) * uk ^ 2 + 3 ^ (2 * k + 1) * uk ^ 3) := by
              ring
      · have h3a : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
        have h3b : 3 ∣ 3 ^ (2 * k + 1) := dvd_pow_self 3 (by omega)
        rcases h3a with ⟨x, hx⟩
        rcases h3b with ⟨y, hy⟩
        rw [hx, hy]
        have hx1 : (3 * x * uk ^ 2) % 3 = 0 := by
          rw [show 3 * x * uk ^ 2 = 3 * (x * uk ^ 2) by ring]; omega
        have hy1 : (3 * y * uk ^ 3) % 3 = 0 := by
          rw [show 3 * y * uk ^ 3 = 3 * (y * uk ^ 3) by ring]; omega
        omega
  rcases hind v with ⟨uv, huv_eq, huv_mod⟩
  have huv_pos : 0 < uv := by
    by_contra h0
    have : uv = 0 := by omega
    rw [this, mul_zero, add_zero, ← ha_eq] at huv_eq
    have : 4 ^ 1 ≤ 4 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    omega
  have huv_ndvd : ¬ 3 ∣ uv := by omega
  have hsub : 4 ^ a - 1 = 3 ^ (1 + v) * uv := by
    rw [ha_eq, huv_eq, add_comm 1 v]
    omega
  refine ⟨?_, ?_⟩
  · rw [hsub]
    exact v3_three_pow_mul huv_pos huv_ndvd
  · rw [hsub, Nat.mul_div_right _ (by positivity)]
    exact huv_mod

/-- **Law 26 & Law 28 (Three-Regime Phase Plane & Resonance Tunnel):**
Given `a ≥ 1`, `G % 6 = 5`, `a_next = v3 (4^a * G + 1)`, and `3^a_next * G_next = 4^a * G + 1`,
with `b = 1 + v3 a`, `c = v3 (G + 1)`, `m = (a / 3^(v3 a)) % 3`, `w = ((G + 1) / 3^c) % 3`:
1. Above Diagonal (`c > b`): `a_next = b`, and `m = 2 → G_next % 6 = 1`.
2. Below Diagonal (`c < b`): `a_next = c`, and `w = 1 → G_next % 6 = 1`.
3. Resonance Diagonal (`c = b`):
   - `w ≠ m → a_next = b` (and `(w = 2 ∧ m = 1) → G_next % 6 = 1`).
   - `w = m → b + 1 ≤ a_next` (**Law 28: Resonance Tunnel**). -/
theorem law26_phase_plane {a G a_next G_next : ℕ}
    (ha : 1 ≤ a) (hG : G % 6 = 5)
    (ha_next : a_next = v3 (4 ^ a * G + 1))
    (hstep : 3 ^ a_next * G_next = 4 ^ a * G + 1) :
    let b := 1 + v3 a
    let c := v3 (G + 1)
    let m := (a / 3 ^ v3 a) % 3
    let w := ((G + 1) / 3 ^ c) % 3
    (c > b → a_next = b ∧ (m = 2 → G_next % 6 = 1)) ∧
    (c < b → a_next = c ∧ (w = 1 → G_next % 6 = 1)) ∧
    (c = b → (w ≠ m → a_next = b ∧ (w = 2 ∧ m = 1 → G_next % 6 = 1)) ∧
             (w = m → b + 1 ≤ a_next)) := by
  intro b c m w
  have hlte := lte_v3_four_pow_sub_one ha
  set U := (4 ^ a - 1) / 3 ^ b
  have hU_eq : 4 ^ a - 1 = 3 ^ b * U := by
    have hd : 3 ^ b ∣ 4 ^ a - 1 := by
      change 3 ^ (1 + v3 a) ∣ 4 ^ a - 1
      rw [← hlte.1]
      exact Nat.ordProj_dvd (4 ^ a - 1) 3
    exact (Nat.mul_div_cancel' hd).symm
  have hU_mod : U % 3 = m := hlte.2
  have hm_ne0 : m ≠ 0 := by
    have hdv : 3 ^ v3 a ∣ a := Nat.ordProj_dvd a 3
    have ha_eq : a = 3 ^ v3 a * (a / 3 ^ v3 a) := (Nat.mul_div_cancel' hdv).symm
    intro hm0
    have h3div : 3 ∣ a / 3 ^ v3 a := Nat.dvd_of_mod_eq_zero hm0
    rcases h3div with ⟨k, hk⟩
    have h3pow : 3 ^ (v3 a + 1) ∣ a := by
      refine ⟨k, ?_⟩
      calc a = 3 ^ v3 a * (a / 3 ^ v3 a) := ha_eq
        _ = 3 ^ v3 a * (3 * k) := by rw [hk]
        _ = 3 ^ (v3 a + 1) * k := by ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp h3pow
    change v3 a + 1 ≤ v3 a at hle
    omega
  set W := (G + 1) / 3 ^ c
  have hW_eq : G + 1 = 3 ^ c * W := (Nat.mul_div_cancel' (Nat.ordProj_dvd (G + 1) 3)).symm
  have hW_pos : 0 < W := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (G + 1) 3)) (by positivity)
  have hW_mod : W % 3 = w := rfl
  have hw_ne0 : w ≠ 0 := by
    intro hw0
    have h3div : 3 ∣ W := Nat.dvd_of_mod_eq_zero hw0
    rcases h3div with ⟨k, hk⟩
    have h3pow : 3 ^ (c + 1) ∣ G + 1 := by
      refine ⟨k, ?_⟩
      calc G + 1 = 3 ^ c * W := hW_eq
        _ = 3 ^ c * (3 * k) := by rw [hk]
        _ = 3 ^ (c + 1) * k := by ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp h3pow
    change c + 1 ≤ c at hle
    omega
  have hG_ge1 : 1 ≤ 4 ^ a := Nat.one_le_pow a 4 (by norm_num)
  have hdecomp : 4 ^ a * G + 1 = 3 ^ b * U * G + 3 ^ c * W := by
    have : 4 ^ a * G + 1 = (4 ^ a - 1) * G + (G + 1) := by
      zify [hG_ge1]; ring
    rw [this, hU_eq, hW_eq]
  have ⟨_, hoddG_next, _⟩ := law24a_shock_recurrence ha hG ha_next hstep
  have hGnext_odd : G_next % 2 = 1 := Nat.odd_iff.mp hoddG_next
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: c > b
    intro hcb
    have hpow : 3 ^ c = 3 ^ b * 3 ^ (c - b) := by rw [← pow_add, Nat.add_sub_of_le hcb.le]
    have hfac : 4 ^ a * G + 1 = 3 ^ b * (U * G + 3 ^ (c - b) * W) := by
      rw [hdecomp, hpow]; ring
    have h3cb : 3 ∣ 3 ^ (c - b) := dvd_pow_self 3 (by omega)
    have hQ_mod : (U * G + 3 ^ (c - b) * W) % 3 = (2 * m) % 3 := by
      rcases h3cb with ⟨k, hk⟩
      rw [hk, Nat.add_mod, Nat.mul_mod U G, hU_mod, show G % 3 = 2 by omega]
      have h3kW : (3 * k * W) % 3 = 0 := by rw [show 3 * k * W = 3 * (k * W) by ring]; omega
      rw [h3kW, add_zero, Nat.mod_mod]
      rw [mul_comm]
    have hQ_ndvd : ¬ 3 ∣ (U * G + 3 ^ (c - b) * W) := by
      have : m = 1 ∨ m = 2 := by omega
      rcases this with hm1 | hm2 <;> omega
    have hQ_pos : 0 < U * G + 3 ^ (c - b) * W := by positivity
    have ha_eq : a_next = b := by
      rw [ha_next, hfac]
      exact v3_three_pow_mul hQ_pos hQ_ndvd
    refine ⟨ha_eq, ?_⟩
    intro hm2
    have hGeq : G_next = U * G + 3 ^ (c - b) * W := by
      rw [ha_eq, hfac] at hstep
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hstep
    have hG3 : G_next % 3 = 1 := by rw [hGeq, hQ_mod, hm2]
    omega
  · -- Case 2: c < b
    intro hcb
    have hpow : 3 ^ b = 3 ^ c * 3 ^ (b - c) := by rw [← pow_add, Nat.add_sub_of_le hcb.le]
    have hfac : 4 ^ a * G + 1 = 3 ^ c * (3 ^ (b - c) * U * G + W) := by
      rw [hdecomp, hpow]; ring
    have h3bc : 3 ∣ 3 ^ (b - c) := dvd_pow_self 3 (by omega)
    have hQ_mod : (3 ^ (b - c) * U * G + W) % 3 = w := by
      rcases h3bc with ⟨k, hk⟩
      rw [hk, Nat.add_mod]
      have : (3 * k * U * G) % 3 = 0 := by rw [show 3 * k * U * G = 3 * (k * U * G) by ring]; omega
      rw [this, zero_add, Nat.mod_mod, hW_mod]
    have hQ_ndvd : ¬ 3 ∣ (3 ^ (b - c) * U * G + W) := by omega
    have hQ_pos : 0 < 3 ^ (b - c) * U * G + W := by positivity
    have ha_eq : a_next = c := by
      rw [ha_next, hfac]
      exact v3_three_pow_mul hQ_pos hQ_ndvd
    refine ⟨ha_eq, ?_⟩
    intro hw1
    have hGeq : G_next = 3 ^ (b - c) * U * G + W := by
      rw [ha_eq, hfac] at hstep
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hstep
    have hG3 : G_next % 3 = 1 := by rw [hGeq, hQ_mod, hw1]
    omega
  · -- Case 3: c = b
    intro hcb
    have hfac : 4 ^ a * G + 1 = 3 ^ b * (U * G + W) := by
      rw [hdecomp, ← hcb]; ring
    have hQ_mod : (U * G + W) % 3 = (2 * m + w) % 3 := by
      rw [Nat.add_mod, Nat.mul_mod U G, hU_mod, hW_mod, show G % 3 = 2 by omega]
      have hw_lt : w < 3 := Nat.mod_lt _ (by norm_num)
      rw [mul_comm m 2]
      omega
    have hQ_pos : 0 < U * G + W := by positivity
    refine ⟨?_, ?_⟩
    · intro hwm
      have hQ_ndvd : ¬ 3 ∣ (U * G + W) := by
        have hm12 : m = 1 ∨ m = 2 := by omega
        have hw12 : w = 1 ∨ w = 2 := by omega
        rcases hm12 with hm1 | hm2 <;> rcases hw12 with hw1 | hw2 <;> omega
      have ha_eq : a_next = b := by
        rw [ha_next, hfac]
        exact v3_three_pow_mul hQ_pos hQ_ndvd
      refine ⟨ha_eq, ?_⟩
      intro ⟨hw2, hm1⟩
      have hGeq : G_next = U * G + W := by
        rw [ha_eq, hfac] at hstep
        exact Nat.eq_of_mul_eq_mul_left (by positivity) hstep
      have hG3 : G_next % 3 = 1 := by rw [hGeq, hQ_mod, hw2, hm1]
      omega
    · intro hwm
      have h3dvd : 3 ∣ U * G + W := by
        have : (U * G + W) % 3 = 0 := by rw [hQ_mod, hwm]; omega
        exact Nat.dvd_of_mod_eq_zero this
      rcases h3dvd with ⟨k, hk⟩
      have hdvd_b1 : 3 ^ (b + 1) ∣ 4 ^ a * G + 1 := by
        refine ⟨k, ?_⟩
        calc 4 ^ a * G + 1 = 3 ^ b * (U * G + W) := hfac
          _ = 3 ^ b * (3 * k) := by rw [hk]
          _ = 3 ^ (b + 1) * k := by ring
      rw [ha_next]
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp hdvd_b1

/-- **Law 28 (Resonance Tunnel Corollary):** -/
theorem law28_resonance_tunnel {a G a_next G_next : ℕ}
    (ha : 1 ≤ a) (hG : G % 6 = 5)
    (ha_next : a_next = v3 (4 ^ a * G + 1))
    (hstep : 3 ^ a_next * G_next = 4 ^ a * G + 1)
    (hcb : v3 (G + 1) = 1 + v3 a)
    (hwm : ((G + 1) / 3 ^ v3 (G + 1)) % 3 = (a / 3 ^ v3 a) % 3) :
    1 + v3 a + 1 ≤ a_next :=
  (law26_phase_plane ha hG ha_next hstep).2.2 hcb |>.2 hwm

/-- **Law 27A (Altitude Gravity):** For all `a ≥ 2`, `1 + v3 a < a`. -/
theorem law27a_altitude_gravity {a : ℕ} (ha : 2 ≤ a) : 1 + v3 a < a := by
  have hpow_le : 3 ^ v3 a ≤ a := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a 3)
  by_cases hv : v3 a = 0
  · rw [hv]; omega
  · have hlt : 1 + v3 a < 3 ^ v3 a := by
      have hpow_lt : ∀ k, 1 ≤ k → 1 + k < 3 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hk3 : 3 ≤ 3 ^ k := Nat.le_self_pow (by omega) 3
          rw [pow_succ]
          omega
      exact hpow_lt (v3 a) (Nat.pos_of_ne_zero hv)
    omega

/-- **Law 27B (Ground-Floor Countdown):**
When `a = 1` and `c = v3 (G + 1) ≥ 2`, we have `a_next = 1` and `v3 (G_next + 1) = c - 1`. -/
theorem law27b_ground_floor_countdown {G a_next G_next : ℕ}
    (hG : G % 6 = 5)
    (ha_next : a_next = v3 (4 ^ 1 * G + 1))
    (hstep : 3 ^ a_next * G_next = 4 ^ 1 * G + 1)
    (hc : 2 ≤ v3 (G + 1)) :
    a_next = 1 ∧ v3 (G_next + 1) = v3 (G + 1) - 1 := by
  have h26 := (law26_phase_plane (by norm_num : 1 ≤ 1) hG ha_next hstep).1
  have hb : 1 + v3 1 = 1 := by
    have : v3 1 = 0 := by unfold v3; simp
    omega
  have ha1 : a_next = 1 := by
    rw [hb] at h26
    exact (h26 (by omega)).1
  refine ⟨ha1, ?_⟩
  have h3G : 3 * (G_next + 1) = 4 * (G + 1) := by
    rw [ha1, pow_one] at hstep
    omega
  have hv_lhs : v3 (3 * (G_next + 1)) = 1 + v3 (G_next + 1) := by
    unfold v3
    rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_three]
  have hv_rhs : v3 (4 * (G + 1)) = v3 (G + 1) := by
    unfold v3
    rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4), zero_add]
  have hv_eq : 1 + v3 (G_next + 1) = v3 (G + 1) := by
    rw [← hv_lhs, h3G, hv_rhs]
  omega

/-- **Law 27C (Lexicographic Descent Off-Tunnel):**
Every surviving (`G_next % 6 = 5`) off-tunnel step strictly decreases `(a, c)` lexicographically:
`a_next < a ∨ (a_next = a ∧ v3 (G_next + 1) < v3 (G + 1))`. -/
theorem law27c_lex_descent {a G a_next G_next : ℕ}
    (ha : 1 ≤ a) (hG : G % 6 = 5) (hG_next : G_next % 6 = 5)
    (ha_next : a_next = v3 (4 ^ a * G + 1))
    (hstep : 3 ^ a_next * G_next = 4 ^ a * G + 1)
    (hoff : v3 (G + 1) ≠ 1 + v3 a ∨ ((G + 1) / 3 ^ v3 (G + 1)) % 3 ≠ (a / 3 ^ v3 a) % 3) :
    a_next < a ∨ (a_next = a ∧ v3 (G_next + 1) < v3 (G + 1)) := by
  by_cases ha2 : 2 ≤ a
  · left
    have hgrav := law27a_altitude_gravity ha2
    have h26 := law26_phase_plane ha hG ha_next hstep
    rcases lt_trichotomy (v3 (G + 1)) (1 + v3 a) with hlt | heq | hgt
    · have := (h26.2.1 hlt).1; omega
    · rcases hoff with hne | hwm
      · exact absurd heq hne
      · have := (h26.2.2 heq).1 hwm |>.1; omega
    · have := (h26.1 hgt).1; omega
  · have ha1 : a = 1 := by omega
    subst ha1
    have hb : 1 + v3 1 = 1 := by unfold v3; simp
    have hc1 : 1 ≤ v3 (G + 1) := by
      have h3dvd : 3 ∣ G + 1 := by omega
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp (by simpa using h3dvd)
    by_cases hc2 : 2 ≤ v3 (G + 1)
    · right
      have h27b := law27b_ground_floor_countdown hG ha_next hstep hc2
      omega
    · have hceq1 : v3 (G + 1) = 1 := by omega
      exfalso
      rcases hoff with hne | hwm
      · exact hne (by omega)
      · have hm1 : (1 / 3 ^ v3 1) % 3 = 1 := by unfold v3; simp
        have hw_lt : ((G + 1) / 3 ^ v3 (G + 1)) % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have hw_ne0 : ((G + 1) / 3 ^ v3 (G + 1)) % 3 ≠ 0 := by
          intro h0
          have h3dvd : 3 ∣ (G + 1) / 3 ^ v3 (G + 1) := Nat.dvd_of_mod_eq_zero h0
          rcases h3dvd with ⟨k, hk⟩
          have h3pow : 3 ^ (v3 (G + 1) + 1) ∣ G + 1 := by
            refine ⟨k, ?_⟩
            calc G + 1 = 3 ^ v3 (G + 1) * ((G + 1) / 3 ^ v3 (G + 1)) :=
                  (Nat.mul_div_cancel' (Nat.ordProj_dvd (G + 1) 3)).symm
              _ = 3 ^ v3 (G + 1) * (3 * k) := by rw [hk]
              _ = 3 ^ (v3 (G + 1) + 1) * k := by ring
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp h3pow
          change v3 (G + 1) + 1 ≤ v3 (G + 1) at hle
          omega
        have hw2 : ((G + 1) / 3 ^ v3 (G + 1)) % 3 = 2 := by rw [hm1] at hwm; omega
        have h26 := (law26_phase_plane (by norm_num : 1 ≤ 1) hG ha_next hstep).2.2 (by omega)
        have hkill := (h26.1 hwm).2 ⟨hw2, hm1⟩
        omega

/-- **Law 29 (2nd-Order `3^v` Mod-9 Identity):**
For all `v ≥ 1`, `((4 ^ (3 ^ v) - 1) / 3 ^ (v + 1)) % 9 = 7`. -/
theorem pow3_lte_mod9 {v : ℕ} (hv : 1 ≤ v) :
    ((4 ^ (3 ^ v) - 1) / 3 ^ (v + 1)) % 9 = 7 := by
  have hind : ∀ k, 1 ≤ k → ∃ u, 4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) * u ∧ u % 9 = 7 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨7, by norm_num, by norm_num⟩
    | succ k hk ih =>
      rcases ih with ⟨u, hu_eq, hu_mod⟩
      refine ⟨u + 3 ^ (k + 1) * u ^ 2 + 3 ^ (2 * k + 1) * u ^ 3, ?_, ?_⟩
      · calc 4 ^ (3 ^ (k + 1))
            = (4 ^ (3 ^ k)) ^ 3 := by rw [pow_succ', pow_mul']
          _ = (1 + 3 ^ (k + 1) * u) ^ 3 := by rw [hu_eq]
          _ = 1 + 3 ^ (k + 1 + 1) * (u + 3 ^ (k + 1) * u ^ 2 + 3 ^ (2 * k + 1) * u ^ 3) := by
              ring
      · have h9a : 9 ∣ 3 ^ (k + 1) := by
          have : 3 ^ 2 ∣ 3 ^ (k + 1) := Nat.pow_dvd_pow 3 (by omega)
          simpa using this
        have h9b : 9 ∣ 3 ^ (2 * k + 1) := by
          have : 3 ^ 2 ∣ 3 ^ (2 * k + 1) := Nat.pow_dvd_pow 3 (by omega)
          simpa using this
        rcases h9a with ⟨x, hx⟩
        rcases h9b with ⟨y, hy⟩
        rw [hx, hy]
        have hx1 : (9 * x * u ^ 2) % 9 = 0 := by rw [show 9 * x * u ^ 2 = 9 * (x * u ^ 2) by ring]; omega
        have hy1 : (9 * y * u ^ 3) % 9 = 0 := by rw [show 9 * y * u ^ 3 = 9 * (y * u ^ 3) by ring]; omega
        omega
  rcases hind v hv with ⟨u, hu_eq, hu_mod⟩
  have hsub : 4 ^ (3 ^ v) - 1 = 3 ^ (v + 1) * u := by omega
  rw [hsub, Nat.mul_div_right _ (by positivity), hu_mod]

/-- Helper for Law 29 when `v = 0` (`3 ∤ a`): `(4^a - 1)/3 % 9`. -/
lemma four_pow_sub_one_div3_mod9 {a : ℕ} (ha : 1 ≤ a) (hndvd : ¬ 3 ∣ a) :
    ((4 ^ a - 1) / 3) % 9 = if a % 3 = 1 then a % 9 else (a + 3) % 9 := by
  have hstep3 : ∀ x, 1 ≤ x → ¬ 3 ∣ x →
      ((4 ^ (x + 3) - 1) / 3) % 9 = (((4 ^ x - 1) / 3) + 3) % 9 := by
    intro x hx hnx
    have h4mod3 : 4 ^ x % 3 = 1 := by
      have h9 := four_pow_mod9 x
      have hxm : x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hxm with h1 | h2
      · rw [h1] at h9; norm_num at h9; omega
      · rw [h2] at h9; norm_num at h9; omega
    have hx_ge1 : 1 ≤ 4 ^ x := Nat.one_le_pow x 4 (by norm_num)
    have hx3_eq : 4 ^ (x + 3) - 1 = 3 * ((4 ^ x - 1) / 3 + 21 * 4 ^ x) := by
      have hsub_mod : (4 ^ x - 1) % 3 = 0 := by
        have h4 : (4 ^ x : ℤ) % 3 = 1 := by exact_mod_cast h4mod3
        zify [hx_ge1]; omega
      have hdiv3 : 4 ^ x - 1 = 3 * ((4 ^ x - 1) / 3) :=
        (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hsub_mod)).symm
      zify [hx_ge1] at hdiv3
      zify [hx_ge1, Nat.one_le_pow (x + 3) 4 (by norm_num)]
      have hpow : (4 : ℤ) ^ (x + 3) = 64 * (4 : ℤ) ^ x := by ring
      omega
    rw [hx3_eq, Nat.mul_div_right _ (by norm_num), Nat.add_mod]
    have h4x : (21 * 4 ^ x) % 9 = 3 := by
      have h9 := four_pow_mod9 x
      have hxm : x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hxm with h1 | h2
      · rw [h1] at h9; norm_num at h9; omega
      · rw [h2] at h9; norm_num at h9; omega
    rw [h4x]
    omega
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases ha3 : a < 4
    · have : a = 1 ∨ a = 2 := by omega
      rcases this with rfl | rfl <;> decide
    · have hih := ih (a - 3) (by omega) (by omega) (by omega)
      have ha_eq : a - 3 + 3 = a := by omega
      have hrec := hstep3 (a - 3) (by omega) (by omega)
      rw [ha_eq] at hrec
      rw [hrec, Nat.add_mod, hih]
      split_ifs with h1 h2
      · have : (a - 3) % 3 = 1 := by omega
        omega
      · omega
      · omega
      · have : a % 3 = 2 := by omega
        have : (a - 3) % 3 = 2 := by omega
        omega

/-- **Law 29 (2nd-Order Mod-9 Resonance Slingshot):**
Inside the Resonance Tunnel (`c = b`, `w = m`, `G + 1 = 3^b * W`, `a = 3^v * t` with `3 ∤ t`),
the discriminant `Δ9 ∈ {0, 3, 6}` determines the exact exit:
- `Δ9 = 3` → Ambush Kill (`a_next = b + 1 ∧ G_next % 6 = 1`)
- `Δ9 = 6` → Low Slingshot (`a_next = b + 1 ∧ G_next % 6 = 5`)
- `Δ9 = 0` → Deep Slingshot (`b + 2 ≤ a_next`). -/
theorem law29_mod9_slingshot {a G a_next G_next : ℕ}
    (ha : 1 ≤ a) (hG : G % 6 = 5)
    (ha_next : a_next = v3 (4 ^ a * G + 1))
    (hstep : 3 ^ a_next * G_next = 4 ^ a * G + 1)
    (hcb : v3 (G + 1) = 1 + v3 a)
    (hwm : ((G + 1) / 3 ^ v3 (G + 1)) % 3 = (a / 3 ^ v3 a) % 3) :
    let v := v3 a
    let b := 1 + v
    let t := a / 3 ^ v
    let W := (G + 1) / 3 ^ b
    let Δ9 : ℤ :=
      if b = 1 then
        if a % 3 = 1 then ((W : ℤ) - a + 3) % 9 else ((W : ℤ) - a) % 9
      else ((W : ℤ) - 7 * t) % 9
    (Δ9 = 3 ∨ Δ9 = 6 ∨ Δ9 = 0) ∧
    (Δ9 = 3 → a_next = b + 1 ∧ G_next % 6 = 1) ∧
    (Δ9 = 6 → a_next = b + 1 ∧ G_next % 6 = 5) ∧
    (Δ9 = 0 → b + 2 ≤ a_next) := by
  intro v b t W Δ9
  set U := (4 ^ a - 1) / 3 ^ b
  have hlte := lte_v3_four_pow_sub_one ha
  have hU_eq : 4 ^ a - 1 = 3 ^ b * U := by
    have hd : 3 ^ b ∣ 4 ^ a - 1 := by
      change 3 ^ (1 + v3 a) ∣ 4 ^ a - 1
      rw [← hlte.1]
      exact Nat.ordProj_dvd _ 3
    exact (Nat.mul_div_cancel' hd).symm
  have hW_eq : G + 1 = 3 ^ b * W := by
    have hd : 3 ^ b ∣ G + 1 := by
      change 3 ^ (1 + v3 a) ∣ G + 1
      rw [← hcb]
      exact Nat.ordProj_dvd (G + 1) 3
    exact (Nat.mul_div_cancel' hd).symm
  have hW_pos : 0 < W :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (by change 3 ^ (1 + v3 a) ∣ G + 1; rw [← hcb]; exact Nat.ordProj_dvd (G + 1) 3)) (by positivity)
  have hG_ge1 : 1 ≤ 4 ^ a := Nat.one_le_pow a 4 (by norm_num)
  have hfac : 4 ^ a * G + 1 = 3 ^ b * (U * G + W) := by
    have : 4 ^ a * G + 1 = (4 ^ a - 1) * G + (G + 1) := by zify [hG_ge1]; ring
    rw [this, hU_eq, hW_eq]; ring
  have hU_mod3 : U % 3 = t % 3 := hlte.2
  have hW_mod3 : W % 3 = t % 3 := by simpa [W, t, b, v, hcb] using hwm
  have h3dvd : 3 ∣ U * G + W := by
    have : (U * G + W) % 3 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hU_mod3, hW_mod3, show G % 3 = 2 by omega]
      omega
    exact Nat.dvd_of_mod_eq_zero this
  have hΔ9_eq : ((U * G + W : ℕ) : ℤ) % 9 = Δ9 := by
    dsimp only [Δ9]
    by_cases hb1 : b = 1
    · have hv0 : v = 0 := by omega
      have hndvd : ¬ 3 ∣ a := by
        intro h3
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp (pow_one 3 ▸ h3)
        change 1 ≤ v at hle; omega
      have hU9 := four_pow_sub_one_div3_mod9 ha hndvd
      have hU_def : U = (4 ^ a - 1) / 3 := by simp [U, hb1]
      have hW_eq1 : G + 1 = 3 * W := by rw [hb1, pow_one] at hW_eq; exact hW_eq
      have hW_ge1 : 1 ≤ W := hW_pos
      have hG_int : (G : ℤ) = 3 * W - 1 := by omega
      have hU_int : ((U * G + W : ℕ) : ℤ) = 3 * U * W + W - U := by
        push_cast; rw [hG_int]; ring
      simp only [hb1, ↓reduceIte]
      split_ifs with ha1
      · have hU_val : U % 9 = a % 9 := by rw [hU_def, hU9]; simp only [ha1, ↓reduceIte]
        have hU3 : U % 3 = 1 := by omega
        have hW3 : W % 3 = 1 := by
          have : t = a := by simp [t, hv0]
          omega
        have hUW3 : ((U : ℤ) * W) % 3 = 1 := by
          rw [Int.mul_emod, show (U : ℤ) % 3 = 1 by omega, show (W : ℤ) % 3 = 1 by omega]
          norm_num
        have h3UW : (3 * (U : ℤ) * W) % 9 = 3 := by
          rw [show 3 * (U : ℤ) * W = 3 * ((U : ℤ) * W) by ring]
          omega
        omega
      · have hU_val : U % 9 = (a + 3) % 9 := by rw [hU_def, hU9]; simp only [ha1, ↓reduceIte]
        have ha2 : a % 3 = 2 := by omega
        have hU3 : U % 3 = 2 := by omega
        have hW3 : W % 3 = 2 := by
          have : t = a := by simp [t, hv0]
          omega
        have hUW3 : ((U : ℤ) * W) % 3 = 1 := by
          rw [Int.mul_emod, show (U : ℤ) % 3 = 2 by omega, show (W : ℤ) % 3 = 2 by omega]
          norm_num
        have h3UW : (3 * (U : ℤ) * W) % 9 = 3 := by
          rw [show 3 * (U : ℤ) * W = 3 * ((U : ℤ) * W) by ring]
          omega
        omega
    · have hv1 : 1 ≤ v := by omega
      simp only [hb1, ↓reduceIte]
      have h9dvd_G1 : 9 ∣ G + 1 := by
        have : 3 ^ 2 ∣ 3 ^ b := Nat.pow_dvd_pow 3 (by omega)
        exact dvd_trans this ⟨W, hW_eq⟩
      have hG_mod9 : G % 9 = 8 := by omega
      -- Now show U % 9 = (7 * t) % 9 using pow3_lte_mod9!
      have hK := pow3_lte_mod9 hv1
      set K := (4 ^ (3 ^ v) - 1) / 3 ^ b
      have hK_eq : 4 ^ (3 ^ v) = 1 + 3 ^ b * K := by
        have hge : 1 ≤ 4 ^ (3 ^ v) := Nat.one_le_pow _ 4 (by norm_num)
        have hd : 3 ^ b ∣ 4 ^ (3 ^ v) - 1 := by
          have : v3 (4 ^ (3 ^ v) - 1) = b := by
            have := (lte_v3_four_pow_sub_one (Nat.one_le_pow v 3 (by norm_num))).1
            rw [this]
            have hv3p : v3 (3 ^ v) = v := by
              simpa using v3_three_pow_mul (by norm_num : 0 < 1) (by decide : ¬ 3 ∣ 1)
            rw [hv3p]
          rw [← this]
          exact Nat.ordProj_dvd _ 3
        have := (Nat.mul_div_cancel' hd).symm
        change 4 ^ (3 ^ v) - 1 = 3 ^ b * K at this
        omega
      have ha_eq : a = 3 ^ v * t := (Nat.mul_div_cancel' (Nat.ordProj_dvd a 3)).symm
      have hpow_t : ∀ m, (1 + 3 ^ b * K) ^ m % 3 ^ (b + 2) = (1 + m * 3 ^ b * K) % 3 ^ (b + 2) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
          have h2b : 3 ^ (b + 2) ∣ 3 ^ (2 * b) := Nat.pow_dvd_pow 3 (by omega)
          rcases h2b with ⟨q, hq⟩
          have hexp : (1 + m * 3 ^ b * K) * (1 + 3 ^ b * K) =
              1 + (m + 1) * 3 ^ b * K + 3 ^ (b + 2) * (q * (m * K ^ 2)) := by
            calc (1 + m * 3 ^ b * K) * (1 + 3 ^ b * K)
                = 1 + (m + 1) * 3 ^ b * K + 3 ^ (2 * b) * (m * K ^ 2) := by ring
              _ = 1 + (m + 1) * 3 ^ b * K + (3 ^ (b + 2) * q) * (m * K ^ 2) := by rw [hq]
              _ = 1 + (m + 1) * 3 ^ b * K + 3 ^ (b + 2) * (q * (m * K ^ 2)) := by ring
          rw [hexp, Nat.add_mul_mod_self_left]
      have h4a_mod : 4 ^ a % 3 ^ (b + 2) = (1 + t * 3 ^ b * K) % 3 ^ (b + 2) := by
        rw [ha_eq, pow_mul, hK_eq]
        exact hpow_t t
      have hU_mod9 : U % 9 = (7 * t) % 9 := by
        have h9_eq : 3 ^ (b + 2) = 3 ^ b * 9 := by ring
        have h1 : (3 ^ b * U) % (3 ^ b * 9) = (3 ^ b * (t * K)) % (3 ^ b * 9) := by
          rw [← h9_eq]
          have hge1 : 1 ≤ 4 ^ a := Nat.one_le_pow _ 4 (by norm_num)
          have h4a_gt : 4 ^ a = 1 + 3 ^ b * U := by omega
          have h4a_mod' := h4a_mod
          rw [h4a_gt, show t * 3 ^ b * K = 3 ^ b * (t * K) by ring] at h4a_mod'
          exact Nat.ModEq.add_left_cancel' 1 h4a_mod'
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
        have h1' : U % 9 = (t * K) % 9 := Nat.eq_of_mul_eq_mul_left (by positivity) h1
        have hK7 : K % 9 = 7 := by
          dsimp only [K, b]
          rw [add_comm 1 v]
          exact hK
        rw [h1', Nat.mul_mod, hK7]
        omega
      have hG9 : (G : ℤ) % 9 = 8 := by omega
      have hU9 : (U : ℤ) % 9 = (7 * (t : ℤ)) % 9 := by exact_mod_cast hU_mod9
      have hUG9 : ((U : ℤ) * (G : ℤ)) % 9 = (-(7 * (t : ℤ))) % 9 := by
        rw [Int.mul_emod, hU9, hG9]
        omega
      push_cast
      rw [Int.add_emod, hUG9]
      omega
  have hQ_div3 : (U * G + W) % 3 = 0 := by omega
  have hΔ9_cases : Δ9 = 3 ∨ Δ9 = 6 ∨ Δ9 = 0 := by
    have : 0 ≤ Δ9 ∧ Δ9 < 9 := by
      dsimp only [Δ9]
      split_ifs <;> omega
    omega
  have ⟨_, hoddG_next, _⟩ := law24a_shock_recurrence ha hG ha_next hstep
  have hGnext_odd : G_next % 2 = 1 := Nat.odd_iff.mp hoddG_next
  refine ⟨hΔ9_cases, ?_, ?_, ?_⟩
  · intro h3
    rcases h3dvd with ⟨Q, hQ⟩
    have hQ_mod3 : Q % 3 = 1 := by omega
    have hQ_pos : 0 < Q := by have := hW_pos; omega
    have hfac1 : 4 ^ a * G + 1 = 3 ^ (b + 1) * Q := by
      calc 4 ^ a * G + 1 = 3 ^ b * (U * G + W) := hfac
        _ = 3 ^ b * (3 * Q) := by rw [hQ]
        _ = 3 ^ (b + 1) * Q := by ring
    have ha_eq : a_next = b + 1 := by
      rw [ha_next, hfac1]
      exact v3_three_pow_mul hQ_pos (by omega)
    refine ⟨ha_eq, ?_⟩
    have hGeq : G_next = Q := by
      rw [ha_eq, hfac1] at hstep
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hstep
    omega
  · intro h6
    rcases h3dvd with ⟨Q, hQ⟩
    have hQ_mod3 : Q % 3 = 2 := by omega
    have hQ_pos : 0 < Q := by have := hW_pos; omega
    have hfac1 : 4 ^ a * G + 1 = 3 ^ (b + 1) * Q := by
      calc 4 ^ a * G + 1 = 3 ^ b * (U * G + W) := hfac
        _ = 3 ^ b * (3 * Q) := by rw [hQ]
        _ = 3 ^ (b + 1) * Q := by ring
    have ha_eq : a_next = b + 1 := by
      rw [ha_next, hfac1]
      exact v3_three_pow_mul hQ_pos (by omega)
    refine ⟨ha_eq, ?_⟩
    have hGeq : G_next = Q := by
      rw [ha_eq, hfac1] at hstep
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hstep
    omega
  · intro h0
    have h9dvd : 9 ∣ U * G + W := by omega
    rcases h9dvd with ⟨Q, hQ⟩
    have hdvd_b2 : 3 ^ (b + 2) ∣ 4 ^ a * G + 1 := by
      refine ⟨Q, ?_⟩
      calc 4 ^ a * G + 1 = 3 ^ b * (U * G + W) := hfac
        _ = 3 ^ b * (9 * Q) := by rw [hQ]
        _ = 3 ^ (b + 2) * Q := by ring
    rw [ha_next]
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp hdvd_b2

end GA1.PhasePlane
