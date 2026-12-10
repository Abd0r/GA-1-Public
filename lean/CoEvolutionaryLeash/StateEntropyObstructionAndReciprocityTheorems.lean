import Mathlib

/-!
# GA-1 State-Entropy Obstruction, Exact Discrepancy Identities, Full-M_n Reciprocity,
# & Law 72 §4 No-Splitting Theorems (Module #70)

100% elementary, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4 formalization of
the four theorem families from Rounds 31, 33, and Section 41:

1. **Section 1 — Theorem 1B: State-Entropy Obstruction on Isolated Late Blocks (Round 33):**
   - `state_entropy_late_block_obstruction`: for any `T1 W L s : ℕ` with
     `2 ^ (T1 + W + L) ≤ 3 ^ T1`, there exists `y' : ℕ` with
     `y' ≡ s [MOD 2 ^ (W + L)]` and `(3 / 2 : ℚ) ^ T1 ≤ y' ≤ 2 * (3 / 2 : ℚ) ^ T1`.
   - `state_entropy_late_block_nat_form`: pure-`ℕ` equivalent
     `3 ^ T1 ≤ 2 ^ T1 * y' ∧ 2 ^ T1 * y' ≤ 2 * 3 ^ T1`.

2. **Section 2 — Exact Closed-Form Linear & Chord Discrepancy Identities (Round 33):**
   - `Mstar`, `Dlin`, `Dchord` over `ℚ`.
   - `equioscillation_endpoint_eq`: for `1 < r`,
     `(r / (r + 1)) * (Mstar r - 1) = (r - 1) / (r * (r + 1))`.
   - `Dlin_eq_equioscillation_div_two_Mstar`: for `1 < r`,
     `((r - 1) / (r * (r + 1))) / (2 * Mstar r) = Dlin r`.
   - `Dlin_pos`, `Dchord_pos`: strict positivity for all `1 < r`.
   - Exact rational witnesses: `Dlin_chirp8 : Dlin 8 = 28 / 639`,
     `Dlin_r15 : Dlin (3 / 2) = 3 / 55`, `Dlin_r2 : Dlin 2 = 1 / 15`.

3. **Section 3 — Exact Full-`M_n` Reciprocity Identity `W_n(δ) = A_n(δ) - B_n(δ)` (Round 31):**
   - `coprime_two_pow_three_pow_sub_two_pow`: `Nat.Coprime (2 ^ Q) (3 ^ P - 2 ^ Q)`
     for all `2 ^ Q < 3 ^ P`.
   - `full_Mn_reciprocity_lt`: `B < A ∧ A - B < 3 ^ P - 2 ^ Q`.
   - `full_Mn_reciprocity_cong`: `2 ^ Q * (A - B) ≡ C [MOD (3 ^ P - 2 ^ Q)]`.
   - `full_Mn_reciprocity_unique`: any `W < 3 ^ P - 2 ^ Q` with
     `2 ^ Q * W ≡ C [MOD (3 ^ P - 2 ^ Q)]` satisfies `W = A - B`.

4. **Section 4 — Law 72 §4 No-Splitting Identity for `E_{N, i}` on `[1, 3/2]` (Section 41):**
   - `law72_band_no_splitting_even`: unique step-`(i+1)` band `m' = 3 * k` for even `m = 2 * k`.
   - `law72_band_no_splitting_odd`: unique step-`(i+1)` band `m' = 3 * k + 2` for odd `m = 2 * k + 1`.
   - `law72_band_no_splitting`: unified theorem showing every step-`i` band
     `[3m/2, 3m/2 + 3/4]` intersects at most one step-`(i+1)` allowed band `[m', m' + 1/2)`.
-/

namespace StateEntropyObstructionAndReciprocity

/-! ## Section 1: Theorem 1B — State-Entropy Obstruction on Isolated Late Blocks -/

/-- State-entropy obstruction on isolated late blocks (rational form):
whenever `2 ^ (T1 + W + L) ≤ 3 ^ T1`, every residue class modulo `2 ^ (W + L)`
has a representative `y' : ℕ` in the dyadic window `[(3/2)^T1, 2 * (3/2)^T1]`. -/
theorem state_entropy_late_block_obstruction (T1 W L s : ℕ)
    (h : 2 ^ (T1 + W + L) ≤ 3 ^ T1) :
    ∃ y' : ℕ,
      y' ≡ s [MOD 2 ^ (W + L)] ∧
      (3 / 2 : ℚ) ^ T1 ≤ (y' : ℚ) ∧
      (y' : ℚ) ≤ 2 * (3 / 2 : ℚ) ^ T1 := by
  set m : ℕ := 2 ^ (W + L) with hm_def
  have hm_pos : 0 < m := by positivity
  set q : ℚ := (3 / 2 : ℚ) ^ T1 with hq_def
  have hq_nonneg : (0 : ℚ) ≤ q := by positivity
  set lo : ℕ := Nat.ceil q with hlo_def
  set r : ℕ := (s % m + (m - lo % m)) % m with hr_def
  refine ⟨lo + r, ?_, ?_, ?_⟩
  · -- Modular congruence: (lo + r) ≡ s [MOD m]
    change (lo + r) % m = s % m
    have hlo_lt : lo % m < m := Nat.mod_lt lo hm_pos
    calc
      (lo + r) % m
          = (lo % m + r % m) % m := Nat.add_mod lo r m
      _ = (lo % m + (s % m + (m - lo % m)) % m) % m := by rw [hr_def, Nat.mod_mod]
      _ = (lo % m + (s % m + (m - lo % m))) % m :=
            Nat.add_mod_mod _ _ _
      _ = (s % m + (lo % m + (m - lo % m))) % m := by
            congr 1; omega
      _ = (s % m + m) % m := by
            rw [Nat.add_sub_cancel' (le_of_lt hlo_lt)]
      _ = s % m := by
            rw [Nat.add_mod_right, Nat.mod_mod]
  · -- Lower bound: q ≤ lo + r
    have hlo_ge : q ≤ (lo : ℚ) := Nat.le_ceil q
    have hr_nonneg : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
    push_cast
    linarith
  · -- Upper bound: lo + r ≤ 2 * q
    have hlo_lt_q : (lo : ℚ) < q + 1 := Nat.ceil_lt_add_one hq_nonneg
    have hr_lt_m : r < m := Nat.mod_lt _ hm_pos
    have hr_le : (r : ℚ) + 1 ≤ (m : ℚ) := by
      have : r + 1 ≤ m := hr_lt_m
      exact_mod_cast this
    have hm_le_q : (m : ℚ) ≤ q := by
      have hnat : 2 ^ T1 * m ≤ 3 ^ T1 := by
        rw [hm_def, ← pow_add, ← add_assoc]
        exact h
      have hrat : (2 : ℚ) ^ T1 * (m : ℚ) ≤ (3 : ℚ) ^ T1 := by
        exact_mod_cast hnat
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ T1 := by positivity
      rw [hq_def, div_pow, le_div_iff₀ h2pos]
      linarith
    push_cast
    linarith

/-- Pure-`ℕ` equivalent of `state_entropy_late_block_obstruction`. -/
theorem state_entropy_late_block_nat_form (T1 W L s : ℕ)
    (h : 2 ^ (T1 + W + L) ≤ 3 ^ T1) :
    ∃ y' : ℕ,
      y' ≡ s [MOD 2 ^ (W + L)] ∧
      3 ^ T1 ≤ 2 ^ T1 * y' ∧
      2 ^ T1 * y' ≤ 2 * 3 ^ T1 := by
  obtain ⟨y', hmod, hlo, hhi⟩ := state_entropy_late_block_obstruction T1 W L s h
  refine ⟨y', hmod, ?_, ?_⟩
  · have h2pos : (0 : ℚ) < (2 : ℚ) ^ T1 := by positivity
    rw [div_pow, div_le_iff₀ h2pos] at hlo
    have hrat : (3 : ℚ) ^ T1 ≤ (2 : ℚ) ^ T1 * (y' : ℚ) := by linarith
    exact_mod_cast hrat
  · have h2pos : (0 : ℚ) < (2 : ℚ) ^ T1 := by positivity
    rw [div_pow, mul_div_assoc', le_div_iff₀ h2pos] at hhi
    have hrat : (2 : ℚ) ^ T1 * (y' : ℚ) ≤ 2 * (3 : ℚ) ^ T1 := by linarith
    exact_mod_cast hrat

/-! ## Section 2: Exact Closed-Form Linear & Chord Discrepancy Identities -/

/-- Equioscillation slope factor `M*(r) = 1 + (r - 1) / r^2`. -/
def Mstar (r : ℚ) : ℚ := 1 + (r - 1) / r ^ 2

/-- Exact linear discrepancy `D_lin(r) = r(r - 1) / (2(r + 1)(r^2 + r - 1))`. -/
def Dlin (r : ℚ) : ℚ := r * (r - 1) / (2 * (r + 1) * (r ^ 2 + r - 1))

/-- Exact chord discrepancy `D_chord(r) = (r - 1)(r^2 + 1) / (r(r + 1)^3)`. -/
def Dchord (r : ℚ) : ℚ := (r - 1) * (r ^ 2 + 1) / (r * (r + 1) ^ 3)

/-- Exact equioscillation endpoint identity for `r > 1`. -/
theorem equioscillation_endpoint_eq (r : ℚ) (hr : 1 < r) :
    (r / (r + 1)) * (Mstar r - 1) = (r - 1) / (r * (r + 1)) := by
  unfold Mstar
  have hr0 : r ≠ 0 := by linarith
  have hr1 : r + 1 ≠ 0 := by linarith
  field_simp [hr0, hr1]
  ring

/-- Exact closed-form reduction `((r - 1) / (r (r + 1))) / (2 M*(r)) = D_lin(r)`. -/
theorem Dlin_eq_equioscillation_div_two_Mstar (r : ℚ) (hr : 1 < r) :
    ((r - 1) / (r * (r + 1))) / (2 * Mstar r) = Dlin r := by
  unfold Mstar Dlin
  have hr0 : r ≠ 0 := by linarith
  have hr1 : r + 1 ≠ 0 := by linarith
  have hq : r ^ 2 + r - 1 ≠ 0 := by nlinarith
  have hq2 : r * (r + 1) - 1 ≠ 0 := by nlinarith
  field_simp [hr0, hr1, hq, hq2]
  ring

/-- Strict positivity of `Dlin r` for all `1 < r`. -/
theorem Dlin_pos (r : ℚ) (hr : 1 < r) : 0 < Dlin r := by
  unfold Dlin
  apply div_pos
  · nlinarith
  · have hq : 0 < r ^ 2 + r - 1 := by nlinarith
    have hr1 : 0 < r + 1 := by linarith
    positivity

/-- Strict positivity of `Dchord r` for all `1 < r`. -/
theorem Dchord_pos (r : ℚ) (hr : 1 < r) : 0 < Dchord r := by
  unfold Dchord
  apply div_pos
  · have h1 : 0 < r - 1 := by linarith
    have h2 : 0 < r ^ 2 + 1 := by nlinarith
    positivity
  · have hr0 : 0 < r := by linarith
    have hr1 : 0 < r + 1 := by linarith
    positivity

/-- Exact rational witness at `r = 8` (chirp-8): `D_lin(8) = 28 / 639`. -/
theorem Dlin_chirp8 : Dlin 8 = 28 / 639 := by
  unfold Dlin
  norm_num

/-- Exact rational witness at `r = 3/2`: `D_lin(3/2) = 3 / 55`. -/
theorem Dlin_r15 : Dlin (3 / 2) = 3 / 55 := by
  unfold Dlin
  norm_num

/-- Exact rational witness at `r = 2`: `D_lin(2) = 1 / 15`. -/
theorem Dlin_r2 : Dlin 2 = 1 / 15 := by
  unfold Dlin
  norm_num

/-! ## Section 3: Exact Full-`M_n` Reciprocity Identity `W_n(δ) = A_n(δ) - B_n(δ)` -/

/-- `2 ^ Q` is coprime to `3 ^ P - 2 ^ Q` whenever `2 ^ Q < 3 ^ P`. -/
theorem coprime_two_pow_three_pow_sub_two_pow (P Q : ℕ) (hPQ : 2 ^ Q < 3 ^ P) :
    Nat.Coprime (2 ^ Q) (3 ^ P - 2 ^ Q) := by
  cases Q with
  | zero =>
    simp
  | succ q =>
    apply Nat.Coprime.pow_left
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro hdvd
    have h2dvd : 2 ∣ 2 ^ (q + 1) := dvd_pow_self 2 (Nat.succ_ne_zero q)
    have h3dvd : 2 ∣ 3 ^ P := by
      have hadd : (3 ^ P - 2 ^ (q + 1)) + 2 ^ (q + 1) = 3 ^ P :=
        Nat.sub_add_cancel (le_of_lt hPQ)
      rw [← hadd]
      exact dvd_add hdvd h2dvd
    have h2dvd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h3dvd
    omega

/-- Range bounds for the reciprocity witness: `B < A` and `A - B < 3 ^ P - 2 ^ Q`. -/
theorem full_Mn_reciprocity_lt (P Q C A B : ℕ)
    (hPQ : 2 ^ Q < 3 ^ P)
    (hC : C < 3 ^ P - 2 ^ Q)
    (hB1 : 1 ≤ B)
    (hBQ : B < 2 ^ Q)
    (heq : (2 ^ Q : ℤ) * A - (3 ^ P : ℤ) * B = C) :
    B < A ∧ A - B < 3 ^ P - 2 ^ Q := by
  have h2pos : (0 : ℤ) < (2 ^ Q : ℤ) := by positivity
  have hPQz : (2 ^ Q : ℤ) < (3 ^ P : ℤ) := by exact_mod_cast hPQ
  have hCz : (C : ℤ) < (3 ^ P : ℤ) - (2 ^ Q : ℤ) := by
    have : C + 2 ^ Q < 3 ^ P := by omega
    have h' : (C : ℤ) + (2 ^ Q : ℤ) < (3 ^ P : ℤ) := by exact_mod_cast this
    linarith
  have hB1z : (1 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB1
  have hBQz : (B : ℤ) ≤ (2 ^ Q : ℤ) - 1 := by
    have : B + 1 ≤ 2 ^ Q := hBQ
    have h' : (B : ℤ) + 1 ≤ (2 ^ Q : ℤ) := by exact_mod_cast this
    linarith
  have hBA : B < A := by
    have hmul : (2 ^ Q : ℤ) * B < (2 ^ Q : ℤ) * A := by nlinarith
    have hBAz : (B : ℤ) < (A : ℤ) := lt_of_mul_lt_mul_left hmul (le_of_lt h2pos)
    exact_mod_cast hBAz
  refine ⟨hBA, ?_⟩
  have hmul_ub : (2 ^ Q : ℤ) * ((A : ℤ) - (B : ℤ)) < (2 ^ Q : ℤ) * ((3 ^ P : ℤ) - (2 ^ Q : ℤ)) := by
    nlinarith
  have hub_z : (A : ℤ) - (B : ℤ) < (3 ^ P : ℤ) - (2 ^ Q : ℤ) :=
    lt_of_mul_lt_mul_left hmul_ub (le_of_lt h2pos)
  zify [le_of_lt hBA, le_of_lt hPQ]
  exact hub_z

/-- Exact congruence `2 ^ Q * (A - B) ≡ C [MOD (3 ^ P - 2 ^ Q)]`. -/
theorem full_Mn_reciprocity_cong (P Q C A B : ℕ)
    (hPQ : 2 ^ Q < 3 ^ P)
    (hC : C < 3 ^ P - 2 ^ Q)
    (hB1 : 1 ≤ B)
    (hBQ : B < 2 ^ Q)
    (heq : (2 ^ Q : ℤ) * A - (3 ^ P : ℤ) * B = C) :
    2 ^ Q * (A - B) ≡ C [MOD (3 ^ P - 2 ^ Q)] := by
  have hBA : B < A := (full_Mn_reciprocity_lt P Q C A B hPQ hC hB1 hBQ heq).1
  have hnat : 2 ^ Q * (A - B) = C + (3 ^ P - 2 ^ Q) * B := by
    zify [le_of_lt hBA, le_of_lt hPQ]
    linarith
  change (2 ^ Q * (A - B)) % (3 ^ P - 2 ^ Q) = C % (3 ^ P - 2 ^ Q)
  rw [hnat, Nat.add_mul_mod_self_left]

/-- Exact uniqueness: any `W < 3 ^ P - 2 ^ Q` satisfying `2 ^ Q * W ≡ C [MOD (3 ^ P - 2 ^ Q)]`
equals `A - B`. -/
theorem full_Mn_reciprocity_unique (P Q C A B W : ℕ)
    (hPQ : 2 ^ Q < 3 ^ P)
    (hC : C < 3 ^ P - 2 ^ Q)
    (hB1 : 1 ≤ B)
    (hBQ : B < 2 ^ Q)
    (heq : (2 ^ Q : ℤ) * A - (3 ^ P : ℤ) * B = C)
    (hW_lt : W < 3 ^ P - 2 ^ Q)
    (hW_cong : 2 ^ Q * W ≡ C [MOD (3 ^ P - 2 ^ Q)]) :
    W = A - B := by
  have hAB_lt : A - B < 3 ^ P - 2 ^ Q :=
    (full_Mn_reciprocity_lt P Q C A B hPQ hC hB1 hBQ heq).2
  have hAB_cong : 2 ^ Q * (A - B) ≡ C [MOD (3 ^ P - 2 ^ Q)] :=
    full_Mn_reciprocity_cong P Q C A B hPQ hC hB1 hBQ heq
  have hmul_cong : 2 ^ Q * W ≡ 2 ^ Q * (A - B) [MOD (3 ^ P - 2 ^ Q)] :=
    hW_cong.trans hAB_cong.symm
  have hcop : Nat.Coprime (3 ^ P - 2 ^ Q) (2 ^ Q) :=
    (coprime_two_pow_three_pow_sub_two_pow P Q hPQ).symm
  have hmod : W ≡ A - B [MOD (3 ^ P - 2 ^ Q)] :=
    Nat.ModEq.cancel_left_of_coprime hcop hmul_cong
  change W % (3 ^ P - 2 ^ Q) = (A - B) % (3 ^ P - 2 ^ Q) at hmod
  rwa [Nat.mod_eq_of_lt hW_lt, Nat.mod_eq_of_lt hAB_lt] at hmod

/-! ## Section 4: Law 72 §4 No-Splitting Identity for `E_{N, i}` on `[1, 3/2]` -/

/-- Even band (`m = 2k`): any point `x` in `[3k, 3k + 3/4]` that lies in a step-`(i+1)`
allowed band `[m', m' + 1/2)` forces `m' = 3 * k`. -/
theorem law72_band_no_splitting_even (k m' : ℤ) (x : ℚ)
    (hx_lo : (3 * k : ℚ) ≤ x) (hx_hi : x ≤ (3 * k : ℚ) + 3 / 4)
    (hm_lo : (m' : ℚ) ≤ x) (hm_hi : x < (m' : ℚ) + 1 / 2) :
    m' = 3 * k := by
  have hlt1 : (m' : ℚ) < ((3 * k + 1 : ℤ) : ℚ) := by push_cast; linarith
  have hlt2 : ((3 * k - 1 : ℤ) : ℚ) < (m' : ℚ) := by push_cast; linarith
  have h1 : m' < 3 * k + 1 := by exact_mod_cast hlt1
  have h2 : 3 * k - 1 < m' := by exact_mod_cast hlt2
  omega

/-- Odd band (`m = 2k + 1`): any point `x` in `[3k + 3/2, 3k + 9/4]` that lies in a
step-`(i+1)` allowed band `[m', m' + 1/2)` forces `m' = 3 * k + 2`. -/
theorem law72_band_no_splitting_odd (k m' : ℤ) (x : ℚ)
    (hx_lo : (3 * k : ℚ) + 3 / 2 ≤ x) (hx_hi : x ≤ (3 * k : ℚ) + 9 / 4)
    (hm_lo : (m' : ℚ) ≤ x) (hm_hi : x < (m' : ℚ) + 1 / 2) :
    m' = 3 * k + 2 := by
  have hlt1 : (m' : ℚ) < ((3 * k + 3 : ℤ) : ℚ) := by push_cast; linarith
  have hlt2 : ((3 * k + 1 : ℤ) : ℚ) < (m' : ℚ) := by push_cast; linarith
  have h1 : m' < 3 * k + 3 := by exact_mod_cast hlt1
  have h2 : 3 * k + 1 < m' := by exact_mod_cast hlt2
  omega

/-- Unified Law 72 §4 no-splitting theorem: for every `m : ℤ`, the scaled step-`i` band
`[3m/2, 3m/2 + 3/4]` intersects at most one step-`(i+1)` allowed band `[m', m' + 1/2)`. -/
theorem law72_band_no_splitting (m m₁' m₂' : ℤ) (x₁ x₂ : ℚ)
    (hx₁_lo : (3 * m : ℚ) / 2 ≤ x₁) (hx₁_hi : x₁ ≤ (3 * m : ℚ) / 2 + 3 / 4)
    (hm₁_lo : (m₁' : ℚ) ≤ x₁) (hm₁_hi : x₁ < (m₁' : ℚ) + 1 / 2)
    (hx₂_lo : (3 * m : ℚ) / 2 ≤ x₂) (hx₂_hi : x₂ ≤ (3 * m : ℚ) / 2 + 3 / 4)
    (hm₂_lo : (m₂' : ℚ) ≤ x₂) (hm₂_hi : x₂ < (m₂' : ℚ) + 1 / 2) :
    m₁' = m₂' := by
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm_eq : (3 * m : ℚ) / 2 = (3 * k : ℚ) := by
      rw [hk]; push_cast; ring
    rw [hm_eq] at hx₁_lo hx₁_hi hx₂_lo hx₂_hi
    have h1 := law72_band_no_splitting_even k m₁' x₁ hx₁_lo hx₁_hi hm₁_lo hm₁_hi
    have h2 := law72_band_no_splitting_even k m₂' x₂ hx₂_lo hx₂_hi hm₂_lo hm₂_hi
    omega
  · have hm_eq : (3 * m : ℚ) / 2 = (3 * k : ℚ) + 3 / 2 := by
      rw [hk]; push_cast; ring
    rw [hm_eq] at hx₁_lo hx₁_hi hx₂_lo hx₂_hi
    have hx₁_hi' : x₁ ≤ (3 * k : ℚ) + 9 / 4 := by linarith
    have hx₂_hi' : x₂ ≤ (3 * k : ℚ) + 9 / 4 := by linarith
    have h1 := law72_band_no_splitting_odd k m₁' x₁ hx₁_lo hx₁_hi' hm₁_lo hm₁_hi
    have h2 := law72_band_no_splitting_odd k m₂' x₂ hx₂_lo hx₂_hi' hm₂_lo hm₂_hi
    omega

end StateEntropyObstructionAndReciprocity
