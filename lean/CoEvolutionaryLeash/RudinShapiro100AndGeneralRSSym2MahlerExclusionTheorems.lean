import Mathlib

/-!
# GA-1 Unconditional `RS_100` & General Rudin–Shapiro `Sym²` Mahler Exclusion (Module #95)

100% elementary, zero-`sorry`, zero-`Padic`, zero-logarithm, zero-Adamczewski–Faverjon,
zero-`native_decide` Lean 4 formalization of BermudaScope Pool `#75`, `#78`, and `#82` (General RS):

For the standard Rudin–Shapiro sequence `r_n ∈ {0, 1}` (parity of overlapping `11` blocks in
binary `n`), `R(z) = ∑ r_n z^n`, `T(z) = ∑ r_{2n+1} z^n`, `E(z) = ∑ z^n`, and the `RS_100` word
`d_{4n} = r_n`, `d_k = 0` for `4 ∤ k`, `U(z) = ∑ d_k z^k = R(z^4)`:

1. **Exact All-Truncated `m = 3` Mahler System & Clearing (`det A_sys(z) = -2 z (1 + z)`):**
   `F^{(2M)}(z) = A_sys(z) F^{(M)}(z^2)` with ZERO error term, integer-cleared inverse
   `J_j = 2 u_j (u_j + v_j) A_sys(z_j)⁻¹ ∈ M_3(ℤ)`, and elementary 5-line Archimedean bound
   `‖T_int n‖_∞ ≤ 2^n · 3^(2 · 2^n)` via `1 + (3/2) z_j ≤ (1 + z_j)²`.
2. **`ZMod 7` Cramer-Rule Hermite–Padé Certificate (`d = 16`, `B = 96`, `2^96 > 3^60`):**
   Pure kernel-`rfl` `96 × 96` `ZMod 7` inverse witness `H0 * H0_inv = I_96` and `6 × 6`
   `A_hat(2) * A_hat_inv = I_6`, combined with Monomial Universality (`det A = c · z^96`, `N_A = 0`).
3. **Public Unconditional Exclusion Theorems:**
   - `rs_triple_linear_independent`: `1, R(2/3), T(2/3)` satisfy NO nontrivial integer linear
     relation in `ℤ_{(2)}`.
   - `general_rudin_shapiro_no_rational_orbit` & `general_rudin_shapiro_no_positive_orbit`:
     NO positive integer or `ℤ_{(2)}`-rational `3/2`-orbit has the standard Rudin–Shapiro word.
   - `rs100_no_rational_orbit` & `rs100_no_positive_orbit`:
     NO positive integer or `ℤ_{(2)}`-rational `3/2`-orbit has the `RS_100` word.
-/

namespace RudinShapiro100AndGeneralRSSym2MahlerExclusion

open scoped BigOperators Matrix

/-! ## Section 1: Elementary `ℤ_{(2)}` Divisibility, `Sym²`, & Monomial Universality -/

def IsTwoAdicDiv (N : ℕ) (q : ℚ) : Prop :=
  ∃ (k : ℕ) (z : ℤ), q * (3 : ℚ) ^ k = ((2 : ℤ) ^ N * z : ℤ)

private lemma IsTwoAdicDiv.zero (N : ℕ) : IsTwoAdicDiv N 0 :=
  ⟨0, 0, by simp⟩

private lemma IsTwoAdicDiv.of_int (z : ℤ) : IsTwoAdicDiv 0 (z : ℚ) :=
  ⟨0, z, by simp⟩

private lemma IsTwoAdicDiv.mono {N₁ N₂ : ℕ} {q : ℚ} (h : N₁ ≤ N₂) (hq : IsTwoAdicDiv N₂ q) :
    IsTwoAdicDiv N₁ q := by
  obtain ⟨k, z, hz⟩ := hq
  refine ⟨k, (2 : ℤ) ^ (N₂ - N₁) * z, ?_⟩
  rw [hz]
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

private lemma IsTwoAdicDiv.add {N : ℕ} {a b : ℚ} (ha : IsTwoAdicDiv N a) (hb : IsTwoAdicDiv N b) :
    IsTwoAdicDiv N (a + b) := by
  obtain ⟨k₁, z₁, h₁⟩ := ha
  obtain ⟨k₂, z₂, h₂⟩ := hb
  refine ⟨k₁ + k₂, z₁ * (3 : ℤ) ^ k₂ + z₂ * (3 : ℤ) ^ k₁, ?_⟩
  rw [add_mul, pow_add]
  have h1' : a * ((3 : ℚ) ^ k₁ * (3 : ℚ) ^ k₂) = ((2 : ℤ) ^ N * z₁ : ℤ) * (3 : ℚ) ^ k₂ := by
    rw [← mul_assoc, h₁]
  have h2' : b * ((3 : ℚ) ^ k₁ * (3 : ℚ) ^ k₂) = ((2 : ℤ) ^ N * z₂ : ℤ) * (3 : ℚ) ^ k₁ := by
    rw [mul_comm ((3 : ℚ) ^ k₁), ← mul_assoc, h₂]
  rw [h1', h2']
  push_cast
  ring

private lemma IsTwoAdicDiv.neg {N : ℕ} {a : ℚ} (ha : IsTwoAdicDiv N a) : IsTwoAdicDiv N (-a) := by
  obtain ⟨k, z, h⟩ := ha
  refine ⟨k, -z, ?_⟩
  rw [neg_mul, h]
  push_cast
  ring

private lemma IsTwoAdicDiv.sub {N : ℕ} {a b : ℚ} (ha : IsTwoAdicDiv N a) (hb : IsTwoAdicDiv N b) :
    IsTwoAdicDiv N (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

private lemma IsTwoAdicDiv.mul {N₁ N₂ : ℕ} {a b : ℚ}
    (ha : IsTwoAdicDiv N₁ a) (hb : IsTwoAdicDiv N₂ b) :
    IsTwoAdicDiv (N₁ + N₂) (a * b) := by
  obtain ⟨k₁, z₁, h₁⟩ := ha
  obtain ⟨k₂, z₂, h₂⟩ := hb
  refine ⟨k₁ + k₂, z₁ * z₂, ?_⟩
  have hmul : (a * b) * (3 : ℚ) ^ (k₁ + k₂) = (a * (3 : ℚ) ^ k₁) * (b * (3 : ℚ) ^ k₂) := by
    rw [pow_add]; ring
  rw [hmul, h₁, h₂]
  push_cast
  rw [pow_add]
  ring

private lemma IsTwoAdicDiv.mul_z2 {N : ℕ} {a b : ℚ}
    (ha : IsTwoAdicDiv 0 a) (hb : IsTwoAdicDiv N b) : IsTwoAdicDiv N (a * b) := by
  simpa using ha.mul hb

private lemma IsTwoAdicDiv.int_mul {N : ℕ} (c : ℤ) {a : ℚ} (ha : IsTwoAdicDiv N a) :
    IsTwoAdicDiv N ((c : ℚ) * a) :=
  (IsTwoAdicDiv.of_int c).mul_z2 ha

private lemma IsTwoAdicDiv.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (N : ℕ)
    (hf : ∀ i ∈ s, IsTwoAdicDiv N (f i)) : IsTwoAdicDiv N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsTwoAdicDiv.zero N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma IsTwoAdicDiv.two_div_three_pow (m : ℕ) : IsTwoAdicDiv m ((2 / 3 : ℚ) ^ m) := by
  refine ⟨m, 1, ?_⟩
  rw [div_pow]
  have h3 : (3 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  field_simp [h3]
  push_cast
  ring

private lemma int_isCoprime_two_pow_three_pow (a b : ℕ) :
    IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) := by
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  exact (h23.pow_left).pow_right

private lemma IsTwoAdicDiv.int_dvd {N : ℕ} {z : ℤ} (h : IsTwoAdicDiv N (z : ℚ)) :
    (2 : ℤ) ^ N ∣ z := by
  obtain ⟨k, w, hw⟩ := h
  have hint : z * (3 : ℤ) ^ k = (2 : ℤ) ^ N * w := by exact_mod_cast hw
  have hdvd : (2 : ℤ) ^ N ∣ z * (3 : ℤ) ^ k := ⟨w, hint⟩
  exact (int_isCoprime_two_pow_three_pow N k).dvd_of_dvd_mul_right hdvd

def sym2Vec {R : Type*} [Mul R] (v : Fin 3 → R) : Fin 6 → R :=
  ![v 0 * v 0, v 0 * v 1, v 0 * v 2, v 1 * v 1, v 1 * v 2, v 2 * v 2]

def sym2Mat {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 6) (Fin 6) R :=
  fun r c =>
    match r.1, c.1 with
    | 0, 0 => M 0 0 * M 0 0
    | 0, 1 => 2 * M 0 0 * M 0 1
    | 0, 2 => 2 * M 0 0 * M 0 2
    | 0, 3 => M 0 1 * M 0 1
    | 0, 4 => 2 * M 0 1 * M 0 2
    | 0, _ => M 0 2 * M 0 2
    | 1, 0 => M 0 0 * M 1 0
    | 1, 1 => M 0 0 * M 1 1 + M 0 1 * M 1 0
    | 1, 2 => M 0 0 * M 1 2 + M 0 2 * M 1 0
    | 1, 3 => M 0 1 * M 1 1
    | 1, 4 => M 0 1 * M 1 2 + M 0 2 * M 1 1
    | 1, _ => M 0 2 * M 1 2
    | 2, 0 => M 0 0 * M 2 0
    | 2, 1 => M 0 0 * M 2 1 + M 0 1 * M 2 0
    | 2, 2 => M 0 0 * M 2 2 + M 0 2 * M 2 0
    | 2, 3 => M 0 1 * M 2 1
    | 2, 4 => M 0 1 * M 2 2 + M 0 2 * M 2 1
    | 2, _ => M 0 2 * M 2 2
    | 3, 0 => M 1 0 * M 1 0
    | 3, 1 => 2 * M 1 0 * M 1 1
    | 3, 2 => 2 * M 1 0 * M 1 2
    | 3, 3 => M 1 1 * M 1 1
    | 3, 4 => 2 * M 1 1 * M 1 2
    | 3, _ => M 1 2 * M 1 2
    | 4, 0 => M 1 0 * M 2 0
    | 4, 1 => M 1 0 * M 2 1 + M 1 1 * M 2 0
    | 4, 2 => M 1 0 * M 2 2 + M 1 2 * M 2 0
    | 4, 3 => M 1 1 * M 2 1
    | 4, 4 => M 1 1 * M 2 2 + M 1 2 * M 2 1
    | 4, _ => M 1 2 * M 2 2
    | _, 0 => M 2 0 * M 2 0
    | _, 1 => 2 * M 2 0 * M 2 1
    | _, 2 => 2 * M 2 0 * M 2 2
    | _, 3 => M 2 1 * M 2 1
    | _, 4 => 2 * M 2 1 * M 2 2
    | _, _ => M 2 2 * M 2 2

private lemma int_natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma sym2Mat_mulVec {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) :
    sym2Mat M *ᵥ sym2Vec v = sym2Vec (M *ᵥ v) := by
  ext i
  fin_cases i <;>
    simp [sym2Mat, sym2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_six] <;>
    ring

private lemma sym2Mat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 3) (Fin 3) R) :
    (sym2Mat M).map f = sym2Mat (M.map f) := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [sym2Mat, map_ofNat]

private lemma sym2Mat_smul {R : Type*} [CommRing R] (c : R) (M : Matrix (Fin 3) (Fin 3) R) :
    sym2Mat (c • M) = (c ^ 2) • sym2Mat M := by
  ext r k
  fin_cases r <;> fin_cases k <;> simp [sym2Mat] <;> ring

private lemma sym2Mat_one {R : Type*} [CommRing R] : sym2Mat (1 : Matrix (Fin 3) (Fin 3) R) = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [sym2Mat]

private lemma sym2Mat_mul_row0 {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) (c : Fin 6) :
    sym2Mat (A * B) 0 c = (sym2Mat A * sym2Mat B) 0 c := by
  rcases c with ⟨c, hc⟩; interval_cases c <;>
    (simp [sym2Mat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_six]; ring)

private lemma sym2Mat_mul_row1 {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) (c : Fin 6) :
    sym2Mat (A * B) 1 c = (sym2Mat A * sym2Mat B) 1 c := by
  rcases c with ⟨c, hc⟩; interval_cases c <;>
    (simp [sym2Mat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_six]; ring)

private lemma sym2Mat_mul_row2 {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) (c : Fin 6) :
    sym2Mat (A * B) 2 c = (sym2Mat A * sym2Mat B) 2 c := by
  rcases c with ⟨c, hc⟩; interval_cases c <;>
    (simp [sym2Mat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_six]; ring)

private lemma sym2Mat_mul_row3 {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) (c : Fin 6) :
    sym2Mat (A * B) 3 c = (sym2Mat A * sym2Mat B) 3 c := by
  rcases c with ⟨c, hc⟩; interval_cases c <;>
    (simp [sym2Mat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_six]; ring)

private lemma sym2Mat_mul_row4 {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) (c : Fin 6) :
    sym2Mat (A * B) 4 c = (sym2Mat A * sym2Mat B) 4 c := by
  rcases c with ⟨c, hc⟩; interval_cases c <;>
    (simp [sym2Mat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_six]; ring)

private lemma sym2Mat_mul_row5 {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) (c : Fin 6) :
    sym2Mat (A * B) 5 c = (sym2Mat A * sym2Mat B) 5 c := by
  rcases c with ⟨c, hc⟩; interval_cases c <;>
    (simp [sym2Mat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_six]; ring)

private lemma sym2Mat_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 3) (Fin 3) R) :
    sym2Mat (A * B) = sym2Mat A * sym2Mat B := by
  ext r c
  rcases r with ⟨r, hr⟩
  interval_cases r
  · exact sym2Mat_mul_row0 A B c
  · exact sym2Mat_mul_row1 A B c
  · exact sym2Mat_mul_row2 A B c
  · exact sym2Mat_mul_row3 A B c
  · exact sym2Mat_mul_row4 A B c
  · exact sym2Mat_mul_row5 A B c

private lemma sym2Mat_det_ne_zero_of_scalar_inv {R : Type*} [CommRing R] [IsDomain R]
    (A B : Matrix (Fin 3) (Fin 3) R) {c : R} (hc : c ≠ 0) (hAB : A * B = c • 1) :
    (sym2Mat A).det ≠ 0 := by
  intro h0
  have h1 : sym2Mat A * sym2Mat B = (c ^ 2) • (1 : Matrix (Fin 6) (Fin 6) R) := by
    rw [← sym2Mat_mul, hAB, sym2Mat_smul, sym2Mat_one]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, h0, zero_mul, mul_one] at h2
  exact pow_ne_zero 6 (pow_ne_zero 2 hc) h2.symm

private theorem monomial_universality_eval_ne_zero {m d : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) (Polynomial ℤ))
    (hdeg : ∀ j i : Fin m, (A j i).natDegree ≤ d)
    (V : Fin m → Polynomial ℤ)
    (hV0 : (V 0).coeff 0 ≠ 0)
    (hvan : ∀ j : Fin m, ∀ k < m * d, ((A *ᵥ V) j).coeff k = 0)
    (hdet : A.det ≠ 0)
    {z : ℚ} (hz : z ≠ 0) :
    ((A.map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) z)).det) ≠ 0 := by
  set B := m * d
  have hdet_deg : A.det.natDegree ≤ B := by
    rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_intCast, zero_add]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc ∑ i : Fin m, (A (σ i) i).natDegree
        ≤ ∑ _i : Fin m, d := Finset.sum_le_sum fun i _ => hdeg (σ i) i
      _ = m * d := by simp
  have hXB_dvd_R : ∀ j : Fin m, (Polynomial.X : Polynomial ℤ) ^ B ∣ (A *ᵥ V) j := by
    intro j; rw [Polynomial.X_pow_dvd_iff]; exact hvan j
  have hXB_dvd_prod : (Polynomial.X : Polynomial ℤ) ^ B ∣ A.det * V 0 := by
    have hadj : (A.adjugate *ᵥ (A *ᵥ V)) 0 = A.det * V 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul]
    rw [← hadj]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hXB_dvd_R j) _
  let f : Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hXB_dvd_Q : (Polynomial.X : Polynomial ℚ) ^ B ∣ f A.det * f (V 0) := by
    obtain ⟨q, hq⟩ := hXB_dvd_prod
    refine ⟨f q, ?_⟩
    have := congrArg f hq
    simpa [f, map_mul, map_pow] using this
  have hcop : IsCoprime ((Polynomial.X : Polynomial ℚ) ^ B) (f (V 0)) := by
    refine IsCoprime.pow_left ?_
    refine (Polynomial.irreducible_X (R := ℚ)).coprime_iff_not_dvd.mpr ?_
    intro hdvd
    rw [Polynomial.X_dvd_iff] at hdvd
    have : ((V 0).coeff 0 : ℚ) = 0 := by simpa [f] using hdvd
    exact hV0 (by exact_mod_cast this)
  have hXB_dvd_detQ : (Polynomial.X : Polynomial ℚ) ^ B ∣ f A.det :=
    hcop.dvd_of_dvd_mul_right hXB_dvd_Q
  have hEq : A.det = Polynomial.C (A.det.coeff B) * Polynomial.X ^ B := by
    ext k
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · subst hk; rfl
    · by_cases hlt : k < B
      · have h0 : (f A.det).coeff k = 0 := (Polynomial.X_pow_dvd_iff.mp hXB_dvd_detQ) k hlt
        have : ((A.det.coeff k : ℤ) : ℚ) = 0 := by simpa [f] using h0
        exact_mod_cast this
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdet_deg (by omega))
  have hc : A.det.coeff B ≠ 0 := by
    intro hc0; rw [hc0, map_zero, zero_mul] at hEq; exact hdet hEq
  have hmap : (A.map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) z)).det =
      Polynomial.eval₂ (Int.castRingHom ℚ) z A.det := by
    simpa using (RingHom.map_det (Polynomial.eval₂RingHom (Int.castRingHom ℚ) z) A).symm
  rw [hmap, hEq, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  have hcQ : ((A.det.coeff B : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hc
  exact mul_ne_zero hcQ (pow_ne_zero _ hz)

/-! ## Section 2: Rudin–Shapiro & `RS_100` Words, Exact `m = 3` Transfer & Clearing Bound -/

def rsBitAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else if n % 2 = 0 then rsBitAux fuel (n / 2)
    else (rsBitAux fuel (n / 2) + (n / 2) % 2) % 2

/-- Standard Rudin–Shapiro bit `r_n ∈ {0, 1}` (parity of overlapping `11` blocks in binary `n`). -/
def rsBit (n : ℕ) : ℕ := rsBitAux n n

/-- The `RS_100` binary word: `d_{4n} = r_n`, and `d_k = 0` whenever `4 ∤ k`. -/
def rs100Bit (n : ℕ) : ℕ := if n % 4 = 0 then rsBit (n / 4) else 0

private lemma rsBitAux_eq_of_le : ∀ n fuel, n ≤ fuel → rsBitAux fuel n = rsBit n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro fuel hle
    unfold rsBit
    cases fuel with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; rfl
    | succ f =>
      by_cases hn0 : n = 0
      · subst hn0; simp [rsBitAux]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        simp only [rsBitAux, Nat.succ_ne_zero, ↓reduceIte]
        split_ifs with h2
        · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self hn_pos (by omega)
          rw [ih _ hlt f (by omega), ih _ hlt m (by omega)]
        · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self hn_pos (by omega)
          rw [ih _ hlt f (by omega), ih _ hlt m (by omega)]

lemma rsBit_le_one (n : ℕ) : rsBit n ≤ 1 := by
  unfold rsBit
  suffices ∀ fuel k, rsBitAux fuel k ≤ 1 from this n n
  intro fuel
  induction fuel with
  | zero => intro k; simp [rsBitAux]
  | succ f ih =>
    intro k
    simp only [rsBitAux]
    split_ifs
    · omega
    · exact ih _
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))

lemma rsBit_two_mul (n : ℕ) : rsBit (2 * n) = rsBit n := by
  by_cases hn : n = 0
  · subst hn; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h1 : rsBit (2 * (k + 1)) = rsBitAux (2 * k + 1 + 1) (2 * (k + 1)) := rfl
    rw [h1]
    simp only [rsBitAux]
    have hne : 2 * (k + 1) ≠ 0 := by omega
    have hm2 : 2 * (k + 1) % 2 = 0 := by omega
    have hdiv : 2 * (k + 1) / 2 = k + 1 := by omega
    simp only [hne, ↓reduceIte, hm2, hdiv]
    exact rsBitAux_eq_of_le (k + 1) (2 * k + 1) (by omega)

lemma rsBit_two_mul_add_one (n : ℕ) : rsBit (2 * n + 1) = (rsBit n + n % 2) % 2 := by
  have h1 : rsBit (2 * n + 1) = rsBitAux (2 * n + 1) (2 * n + 1) := rfl
  rw [h1]
  simp only [rsBitAux, Nat.succ_ne_zero, ↓reduceIte]
  have hm2 : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp only [hm2, ↓reduceIte, hdiv]
  rw [rsBitAux_eq_of_le n (2 * n) (by omega)]

lemma rsBit_four_mul_add_one (m : ℕ) : rsBit (4 * m + 1) = rsBit m := by
  have h : 4 * m + 1 = 2 * (2 * m) + 1 := by omega
  rw [h, rsBit_two_mul_add_one, rsBit_two_mul]
  have hm : (2 * m) % 2 = 0 := by omega
  have hle := rsBit_le_one m
  rw [hm, add_zero]
  omega

lemma rsBit_four_mul_add_three_rat (m : ℕ) :
    (rsBit (4 * m + 3) : ℚ) = 1 - (rsBit (2 * m + 1) : ℚ) := by
  have h : 4 * m + 3 = 2 * (2 * m + 1) + 1 := by omega
  rw [h, rsBit_two_mul_add_one]
  have hm : (2 * m + 1) % 2 = 1 := by omega
  have hle := rsBit_le_one (2 * m + 1)
  rw [hm]
  have hnat : (rsBit (2 * m + 1) + 1) % 2 + rsBit (2 * m + 1) = 1 := by omega
  have hq : (((rsBit (2 * m + 1) + 1) % 2 : ℕ) : ℚ) + (rsBit (2 * m + 1) : ℚ) = 1 := by
    exact_mod_cast hnat
  linarith

def EPartial (M : ℕ) (z : ℚ) : ℚ := ∑ n ∈ Finset.range M, z ^ n
def RPartial (M : ℕ) (z : ℚ) : ℚ := ∑ n ∈ Finset.range M, (rsBit n : ℚ) * z ^ n
def TPartial (M : ℕ) (z : ℚ) : ℚ := ∑ n ∈ Finset.range M, (rsBit (2 * n + 1) : ℚ) * z ^ n
def UPartial (M : ℕ) (z : ℚ) : ℚ := ∑ n ∈ Finset.range M, (rs100Bit n : ℚ) * z ^ n

def FVec (M : ℕ) (z : ℚ) : Fin 3 → ℚ :=
  ![EPartial M z, RPartial M z, TPartial M z]

private lemma sum_range_two_mul_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) (M : ℕ) :
    ∑ n ∈ Finset.range (2 * M), f n =
      (∑ m ∈ Finset.range M, f (2 * m)) + (∑ m ∈ Finset.range M, f (2 * m + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

private lemma EPartial_two_mul (M : ℕ) (z : ℚ) :
    EPartial (2 * M) z = (1 + z) * EPartial M (z ^ 2) := by
  unfold EPartial
  rw [sum_range_two_mul_split, add_mul, one_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => by rw [← pow_mul]
  · refine Finset.sum_congr rfl fun m _ => by rw [← pow_mul, pow_succ]; ring

private lemma RPartial_two_mul (M : ℕ) (z : ℚ) :
    RPartial (2 * M) z = RPartial M (z ^ 2) + z * TPartial M (z ^ 2) := by
  unfold RPartial TPartial
  rw [sum_range_two_mul_split, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => by rw [rsBit_two_mul, ← pow_mul]
  · refine Finset.sum_congr rfl fun m _ => by rw [← pow_mul, pow_succ]; ring

private lemma TPartial_two_mul (M : ℕ) (z : ℚ) :
    TPartial (2 * M) z = z * EPartial M (z ^ 2) + RPartial M (z ^ 2) - z * TPartial M (z ^ 2) := by
  unfold TPartial EPartial RPartial
  rw [sum_range_two_mul_split]
  have heven : ∑ m ∈ Finset.range M, (rsBit (2 * (2 * m) + 1) : ℚ) * z ^ (2 * m) =
      ∑ m ∈ Finset.range M, (rsBit m : ℚ) * (z ^ 2) ^ m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have : 2 * (2 * m) + 1 = 4 * m + 1 := by omega
    rw [this, rsBit_four_mul_add_one, ← pow_mul]
  have hodd : ∑ m ∈ Finset.range M, (rsBit (2 * (2 * m + 1) + 1) : ℚ) * z ^ (2 * m + 1) =
      z * (∑ m ∈ Finset.range M, (z ^ 2) ^ m) - z * (∑ m ∈ Finset.range M, (rsBit (2 * m + 1) : ℚ) * (z ^ 2) ^ m) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by omega
    rw [this, rsBit_four_mul_add_three_rat, ← pow_mul, pow_succ]
    ring
  rw [heven, hodd]
  ring

private lemma UPartial_four_mul (M : ℕ) (z : ℚ) :
    UPartial (4 * M) z = RPartial M (z ^ 4) := by
  unfold UPartial RPartial
  induction M with
  | zero => simp
  | succ M ih =>
    have h4 : 4 * (M + 1) = 4 * M + 4 := by omega
    rw [h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h0 : rs100Bit (4 * M) = rsBit M := by
      unfold rs100Bit
      have hm : (4 * M) % 4 = 0 := by omega
      have hd : (4 * M) / 4 = M := by omega
      simp [hm, hd]
    have h1 : rs100Bit (4 * M + 1) = 0 := by unfold rs100Bit; split_ifs <;> omega
    have h2 : rs100Bit (4 * M + 2) = 0 := by unfold rs100Bit; split_ifs <;> omega
    have h3 : rs100Bit (4 * M + 3) = 0 := by unfold rs100Bit; split_ifs <;> omega
    rw [h0, h1, h2, h3, ← pow_mul]
    simp

private def Asys (z : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1 + z, 0, 0;
     0, 1, z;
     z, 1, -z]

private lemma FVec_two_mul (M : ℕ) (z : ℚ) :
    FVec (2 * M) z = Asys z *ᵥ FVec M (z ^ 2) := by
  ext i
  fin_cases i
  · simp [FVec, Asys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, EPartial_two_mul]
  · simp [FVec, Asys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, RPartial_two_mul]
  · simp [FVec, Asys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, TPartial_two_mul]; ring

def zPt (j : ℕ) : ℚ := (2 / 3 : ℚ) ^ (2 ^ j)
private def uInt (j : ℕ) : ℤ := (2 : ℤ) ^ (2 ^ j)
private def vInt (j : ℕ) : ℤ := (3 : ℤ) ^ (2 ^ j)

private lemma zPt_pos (j : ℕ) : 0 < zPt j := by unfold zPt; positivity
private lemma zPt_ne_zero (j : ℕ) : zPt j ≠ 0 := ne_of_gt (zPt_pos j)
private lemma zPt_lt_one (j : ℕ) : zPt j < 1 := by
  unfold zPt
  simpa using pow_lt_pow_left₀ (by norm_num : (2 / 3 : ℚ) < 1) (by norm_num)
    (by exact Nat.ne_of_gt (Nat.two_pow_pos j))
private lemma zPt_succ (j : ℕ) : zPt (j + 1) = zPt j ^ 2 := by
  unfold zPt; rw [← pow_mul, pow_succ]

private lemma zPt_eq_u_div_v (j : ℕ) : zPt j = (uInt j : ℚ) / (vInt j : ℚ) := by
  unfold zPt uInt vInt; push_cast; rw [div_pow]

private def cStep (j : ℕ) : ℤ := 2 * uInt j * (uInt j + vInt j)

private lemma cStep_ne_zero (j : ℕ) : (cStep j : ℚ) ≠ 0 := by
  unfold cStep uInt vInt; positivity

private def J_int (j : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  let u := uInt j
  let v := vInt j
  !![2 * u * v, 0, 0;
     -(u ^ 2), u * (u + v), u * (u + v);
     u * v, v * (u + v), -(v * (u + v))]

private lemma J_int_mul_Asys (j : ℕ) :
    (J_int j).map (Int.castRingHom ℚ) * Asys (zPt j) = (cStep j : ℚ) • 1 := by
  ext r c
  have hv : (vInt j : ℚ) ≠ 0 := by unfold vInt; positivity
  fin_cases r <;> fin_cases c <;>
    simp [J_int, Asys, cStep, zPt_eq_u_div_v, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hv] <;> ring

private def T_int : ℕ → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => 1
  | n + 1 => J_int n * T_int n

private def P_mat : ℕ → Matrix (Fin 3) (Fin 3) ℚ
  | 0 => 1
  | n + 1 => P_mat n * Asys (zPt n)

private def C_int : ℕ → ℤ
  | 0 => 1
  | n + 1 => cStep n * C_int n

private lemma C_int_ne_zero (n : ℕ) : (C_int n : ℚ) ≠ 0 := by
  induction n with
  | zero => simp [C_int]
  | succ n ih => simp only [C_int, Int.cast_mul]; exact mul_ne_zero (cStep_ne_zero n) ih

private lemma T_int_mul_P_mat (n : ℕ) :
    (T_int n).map (Int.castRingHom ℚ) * P_mat n = (C_int n : ℚ) • 1 := by
  induction n with
  | zero => simp [T_int, P_mat, C_int]
  | succ n ih =>
    simp only [T_int, P_mat, C_int, Matrix.map_mul, Int.cast_mul]
    calc (J_int n).map (Int.castRingHom ℚ) * (T_int n).map (Int.castRingHom ℚ) * (P_mat n * Asys (zPt n))
        = (J_int n).map (Int.castRingHom ℚ) * ((T_int n).map (Int.castRingHom ℚ) * P_mat n) * Asys (zPt n) := by
            simp [Matrix.mul_assoc]
      _ = (C_int n : ℚ) • ((J_int n).map (Int.castRingHom ℚ) * Asys (zPt n)) := by
            rw [ih, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = ((cStep n : ℚ) * (C_int n : ℚ)) • 1 := by
            rw [J_int_mul_Asys, smul_smul, mul_comm]

private lemma T_int_mulVec_FVec (n M : ℕ) :
    (T_int n).map (Int.castRingHom ℚ) *ᵥ FVec (2 ^ n * M) (zPt 0) =
      (C_int n : ℚ) • FVec M (zPt n) := by
  induction n generalizing M with
  | zero => simp [T_int, C_int]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) * M = 2 ^ n * (2 * M) := by rw [pow_succ]; ring
    simp only [T_int, C_int, Matrix.map_mul, Int.cast_mul]
    rw [← Matrix.mulVec_mulVec, hpow, ih (2 * M), Matrix.mulVec_smul, FVec_two_mul,
      Matrix.mulVec_mulVec, J_int_mul_Asys, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      ← zPt_succ, mul_comm]

private def Theta_int (n : ℕ) : Matrix (Fin 6) (Fin 6) ℤ := sym2Mat (T_int n)

private lemma Theta_int_mulVec_sym2 (n M : ℕ) :
    (Theta_int n).map (Int.castRingHom ℚ) *ᵥ sym2Vec (FVec (2 ^ n * M) (zPt 0)) =
      ((C_int n : ℚ) ^ 2) • sym2Vec (FVec M (zPt n)) := by
  unfold Theta_int
  rw [sym2Mat_map, sym2Mat_mulVec, T_int_mulVec_FVec]
  ext i; fin_cases i <;> simp [sym2Vec] <;> ring

private lemma Theta_int_det_ne_zero (n : ℕ) :
    ((Theta_int n).map (Int.castRingHom ℚ)).det ≠ 0 := by
  unfold Theta_int
  rw [sym2Mat_map]
  exact sym2Mat_det_ne_zero_of_scalar_inv _ (P_mat n) (C_int_ne_zero n) (T_int_mul_P_mat n)

/-- Exact finite `4M` relation for `RS_100`: `520 U^{(4M)}(2/3) = 325 R^{(4M)}(2/3) - 65 T^{(4M)}(2/3) - 22 E^{(4M)}(2/3)`. -/
lemma rs100_exact_4M_relation (M : ℕ) :
    520 * UPartial (4 * M) (zPt 0) =
      325 * RPartial (4 * M) (zPt 0) - 65 * TPartial (4 * M) (zPt 0) - 22 * EPartial (4 * M) (zPt 0) := by
  have h1 := congrFun (T_int_mulVec_FVec 2 M) 1
  have hpow4 : (2 : ℕ) ^ 2 * M = 4 * M := by ring
  rw [hpow4] at h1
  have hU : (FVec M (zPt 2)) 1 = UPartial (4 * M) (zPt 0) := by
    simp only [FVec, Matrix.cons_val_one, UPartial_four_mul]
    unfold zPt; norm_num
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  rw [hU] at h1
  have hC2 : (C_int 2 : ℚ) = 2080 := by
    exact_mod_cast (by decide : C_int 2 = 2080)
  have hT2_0 : ((T_int 2).map (Int.castRingHom ℚ)) 1 0 = -88 := by
    simpa [Matrix.map_apply] using congrArg (Int.cast : ℤ → ℚ) (by decide : T_int 2 1 0 = -88)
  have hT2_1 : ((T_int 2).map (Int.castRingHom ℚ)) 1 1 = 1300 := by
    simpa [Matrix.map_apply] using congrArg (Int.cast : ℤ → ℚ) (by decide : T_int 2 1 1 = 1300)
  have hT2_2 : ((T_int 2).map (Int.castRingHom ℚ)) 1 2 = -260 := by
    simpa [Matrix.map_apply] using congrArg (Int.cast : ℤ → ℚ) (by decide : T_int 2 1 2 = -260)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    hC2, hT2_0, hT2_1, hT2_2, FVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
  linarith

private lemma prod_one_add_zPt (n : ℕ) :
    (1 / 3 : ℚ) * (∏ j ∈ Finset.range n, (1 + zPt j)) = 1 - zPt n := by
  induction n with
  | zero => simp [zPt]; norm_num
  | succ n ih => rw [Finset.prod_range_succ, ← mul_assoc, ih, zPt_succ]; ring

private lemma prod_one_add_three_halves_zPt_le_nine (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + (3 / 2 : ℚ) * zPt j) ≤ 9 := by
  have hle : ∏ j ∈ Finset.range n, (1 + (3 / 2 : ℚ) * zPt j) ≤
      ∏ j ∈ Finset.range n, (1 + zPt j) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hnn : 0 ≤ ∏ j ∈ Finset.range n, (1 + (3 / 2 : ℚ) * zPt j) :=
        Finset.prod_nonneg fun j _ => by linarith [zPt_pos j]
      have hstep : 1 + (3 / 2 : ℚ) * zPt n ≤ (1 + zPt n) ^ 2 := by nlinarith [zPt_pos n]
      exact mul_le_mul ih hstep (by linarith [zPt_pos n]) (le_trans hnn ih)
  have h3 : ∏ j ∈ Finset.range n, (1 + zPt j) ≤ 3 := by
    have h := prod_one_add_zPt n; linarith [zPt_pos n]
  have hnn : 0 ≤ ∏ j ∈ Finset.range n, (1 + zPt j) :=
    Finset.prod_nonneg fun j _ => by linarith [zPt_pos j]
  rw [Finset.prod_pow] at hle
  nlinarith

private lemma J_int_row_sum_le (j : ℕ) (r : Fin 3) :
    ∑ c : Fin 3, ((J_int j r c).natAbs : ℚ) ≤ 2 * (vInt j : ℚ) ^ 2 * (1 + (3 / 2 : ℚ) * zPt j) := by
  have hu : (0 : ℚ) < (uInt j : ℚ) := by unfold uInt; positivity
  have hv : (0 : ℚ) < (vInt j : ℚ) := by unfold vInt; positivity
  have huv : (uInt j : ℚ) ≤ (vInt j : ℚ) := by
    unfold uInt vInt; exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 3) (2 ^ j)
  have hrhs : 2 * (vInt j : ℚ) ^ 2 * (1 + (3 / 2 : ℚ) * zPt j) =
      3 * (uInt j : ℚ) * (vInt j : ℚ) + 2 * (vInt j : ℚ) ^ 2 := by
    rw [zPt_eq_u_div_v]; field_simp [ne_of_gt hv]; ring
  rw [hrhs]
  have hnatAbs_pos : ∀ z : ℤ, 0 ≤ z → (z.natAbs : ℚ) = (z : ℚ) := fun z hz => by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz]
  have hu_nn : 0 ≤ uInt j := by unfold uInt; positivity
  have hv_nn : 0 ≤ vInt j := by unfold vInt; positivity
  rw [Fin.sum_univ_three]
  match r with
  | ⟨0, _⟩ =>
    have h00 : J_int j ⟨0, by omega⟩ 0 = 2 * uInt j * vInt j := rfl
    have h01 : J_int j ⟨0, by omega⟩ 1 = 0 := rfl
    have h02 : J_int j ⟨0, by omega⟩ 2 = 0 := rfl
    rw [h00, h01, h02, Int.natAbs_zero, Nat.cast_zero, add_zero, add_zero,
      hnatAbs_pos _ (by positivity)]
    push_cast; nlinarith
  | ⟨1, _⟩ =>
    have h10 : J_int j ⟨1, by omega⟩ 0 = -(uInt j ^ 2) := rfl
    have h11 : J_int j ⟨1, by omega⟩ 1 = uInt j * (uInt j + vInt j) := rfl
    have h12 : J_int j ⟨1, by omega⟩ 2 = uInt j * (uInt j + vInt j) := rfl
    rw [h10, h11, h12, Int.natAbs_neg, hnatAbs_pos _ (by positivity), hnatAbs_pos _ (by positivity)]
    push_cast; nlinarith
  | ⟨2, _⟩ =>
    have h20 : J_int j ⟨2, by omega⟩ 0 = uInt j * vInt j := rfl
    have h21 : J_int j ⟨2, by omega⟩ 1 = vInt j * (uInt j + vInt j) := rfl
    have h22 : J_int j ⟨2, by omega⟩ 2 = -(vInt j * (uInt j + vInt j)) := rfl
    rw [h20, h21, h22, Int.natAbs_neg, hnatAbs_pos _ (by positivity), hnatAbs_pos _ (by positivity)]
    push_cast; nlinarith

private lemma T_int_row_sum_le (n : ℕ) (r : Fin 3) :
    ∑ c : Fin 3, ((T_int n r c).natAbs : ℚ) ≤
      ∏ j ∈ Finset.range n, (2 * (vInt j : ℚ) ^ 2 * (1 + (3 / 2 : ℚ) * zPt j)) := by
  induction n generalizing r with
  | zero => fin_cases r <;> simp [T_int, Fin.sum_univ_three, Matrix.one_apply]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range n, (2 * (vInt j : ℚ) ^ 2 * (1 + (3 / 2 : ℚ) * zPt j)) :=
      Finset.prod_nonneg fun j _ => by have := zPt_pos j; unfold vInt; positivity
    calc ∑ c : Fin 3, ((T_int (n + 1) r c).natAbs : ℚ)
        ≤ ∑ c : Fin 3, ∑ k : Fin 3, ((J_int n r k).natAbs : ℚ) * ((T_int n k c).natAbs : ℚ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          simp only [T_int, Matrix.mul_apply]
          have h1 : (∑ k : Fin 3, J_int n r k * T_int n k c).natAbs ≤
              ∑ k : Fin 3, (J_int n r k).natAbs * (T_int n k c).natAbs := by
            calc (∑ k : Fin 3, J_int n r k * T_int n k c).natAbs
                ≤ ∑ k : Fin 3, (J_int n r k * T_int n k c).natAbs := int_natAbs_sum_le _ _
              _ = ∑ k : Fin 3, (J_int n r k).natAbs * (T_int n k c).natAbs := by
                  simp_rw [Int.natAbs_mul]
          exact_mod_cast h1
      _ = ∑ k : Fin 3, ((J_int n r k).natAbs : ℚ) * (∑ c : Fin 3, ((T_int n k c).natAbs : ℚ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ ≤ ∑ k : Fin 3, ((J_int n r k).natAbs : ℚ) *
            (∏ j ∈ Finset.range n, (2 * (vInt j : ℚ) ^ 2 * (1 + (3 / 2 : ℚ) * zPt j))) := by
          refine Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (ih k) (Nat.cast_nonneg _)
      _ = (∑ k : Fin 3, ((J_int n r k).natAbs : ℚ)) *
            (∏ j ∈ Finset.range n, (2 * (vInt j : ℚ) ^ 2 * (1 + (3 / 2 : ℚ) * zPt j))) := by
          rw [← Finset.sum_mul]
      _ ≤ (∏ j ∈ Finset.range n, (2 * (vInt j : ℚ) ^ 2 * (1 + (3 / 2 : ℚ) * zPt j))) *
            (2 * (vInt n : ℚ) ^ 2 * (1 + (3 / 2 : ℚ) * zPt n)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (J_int_row_sum_le n r) hprod_nn

private lemma T_int_entry_bound (n : ℕ) (r c : Fin 3) :
    (T_int n r c).natAbs ≤ 2 ^ n * 3 ^ (2 * 2 ^ n) := by
  have h1 : ((T_int n r c).natAbs : ℚ) ≤ ∑ k : Fin 3, ((T_int n r k).natAbs : ℚ) :=
    Finset.single_le_sum (f := fun k : Fin 3 => ((T_int n r k).natAbs : ℚ))
      (fun k _ => Nat.cast_nonneg _) (Finset.mem_univ c)
  have h2 := le_trans h1 (T_int_row_sum_le n r)
  have hprod_split : ∏ j ∈ Finset.range n, (2 * (vInt j : ℚ) ^ 2 * (1 + (3 / 2 : ℚ) * zPt j)) =
      (2 : ℚ) ^ n * (3 : ℚ) ^ (2 * (2 ^ n - 1)) * ∏ j ∈ Finset.range n, (1 + (3 / 2 : ℚ) * zPt j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 2
    clear h1 h2
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      unfold vInt; push_cast
      rw [← pow_mul, ← pow_add]
      congr 1
      have hpos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
      have h2n : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
      omega
  rw [hprod_split] at h2
  have h9 := prod_one_add_three_halves_zPt_le_nine n
  have hq : ((T_int n r c).natAbs : ℚ) ≤ (2 : ℚ) ^ n * (3 : ℚ) ^ (2 * (2 ^ n - 1)) * 9 := by
    have hnn : (0 : ℚ) ≤ (2 : ℚ) ^ n * (3 : ℚ) ^ (2 * (2 ^ n - 1)) := by positivity
    nlinarith
  have hnat : (T_int n r c).natAbs ≤ 2 ^ n * 3 ^ (2 * (2 ^ n - 1)) * 9 := by exact_mod_cast hq
  have h9eq : 2 ^ n * 3 ^ (2 * (2 ^ n - 1)) * 9 = 2 ^ n * 3 ^ (2 * 2 ^ n) := by
    have hpos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
    have hexp : 2 * (2 ^ n - 1) + 2 = 2 * 2 ^ n := by omega
    calc 2 ^ n * 3 ^ (2 * (2 ^ n - 1)) * 9
        = 2 ^ n * (3 ^ (2 * (2 ^ n - 1)) * 3 ^ 2) := by ring
      _ = 2 ^ n * 3 ^ (2 * (2 ^ n - 1) + 2) := by rw [← pow_add]
      _ = 2 ^ n * 3 ^ (2 * 2 ^ n) := by rw [hexp]
  omega

private lemma sym2Mat_natAbs_le_row0 (M : Matrix (Fin 3) (Fin 3) ℤ) (B : ℕ)
    (hM : ∀ a b : Fin 3, (M a b).natAbs ≤ B) (c : Fin 6) : (sym2Mat M 0 c).natAbs ≤ 2 * B ^ 2 := by
  have h1 : ∀ x y : ℤ, x.natAbs ≤ B → y.natAbs ≤ B → (x * y).natAbs ≤ 2 * B ^ 2 := fun x y hx hy => by
    rw [Int.natAbs_mul]; have hbb : x.natAbs * y.natAbs ≤ B ^ 2 := by
      calc x.natAbs * y.natAbs ≤ B * B := Nat.mul_le_mul hx hy
        _ = B ^ 2 := by ring
    omega
  have h2 : ∀ x y : ℤ, x.natAbs ≤ B → y.natAbs ≤ B → (2 * x * y).natAbs ≤ 2 * B ^ 2 := fun x y hx hy => by
    rw [show 2 * x * y = 2 * (x * y) by ring, Int.natAbs_mul, Int.natAbs_mul]
    have hbb : x.natAbs * y.natAbs ≤ B ^ 2 := by
      calc x.natAbs * y.natAbs ≤ B * B := Nat.mul_le_mul hx hy
        _ = B ^ 2 := by ring
    have h2n : (2 : ℤ).natAbs = 2 := rfl
    rw [h2n]; exact Nat.mul_le_mul_left 2 hbb
  rcases c with ⟨c, hc⟩; interval_cases c <;> dsimp [sym2Mat]
  all_goals first | exact h2 _ _ (hM _ _) (hM _ _) | exact h1 _ _ (hM _ _) (hM _ _)

private lemma sym2Mat_natAbs_le_row1 (M : Matrix (Fin 3) (Fin 3) ℤ) (B : ℕ)
    (hM : ∀ a b : Fin 3, (M a b).natAbs ≤ B) (c : Fin 6) : (sym2Mat M 1 c).natAbs ≤ 2 * B ^ 2 := by
  have h1 : ∀ x y : ℤ, x.natAbs ≤ B → y.natAbs ≤ B → (x * y).natAbs ≤ 2 * B ^ 2 := fun x y hx hy => by
    rw [Int.natAbs_mul]; have hbb : x.natAbs * y.natAbs ≤ B ^ 2 := by
      calc x.natAbs * y.natAbs ≤ B * B := Nat.mul_le_mul hx hy
        _ = B ^ 2 := by ring
    omega
  have h3 : ∀ x y u v : ℤ, x.natAbs ≤ B → y.natAbs ≤ B → u.natAbs ≤ B → v.natAbs ≤ B →
      (x * y + u * v).natAbs ≤ 2 * B ^ 2 := fun x y u v hx hy hu hv => by
    have ha : (x * y).natAbs ≤ B ^ 2 := by
      rw [Int.natAbs_mul]
      calc x.natAbs * y.natAbs ≤ B * B := Nat.mul_le_mul hx hy
        _ = B ^ 2 := by ring
    have hb : (u * v).natAbs ≤ B ^ 2 := by
      rw [Int.natAbs_mul]
      calc u.natAbs * v.natAbs ≤ B * B := Nat.mul_le_mul hu hv
        _ = B ^ 2 := by ring
    have hadd := Int.natAbs_add_le (x * y) (u * v)
    omega
  rcases c with ⟨c, hc⟩; interval_cases c <;> dsimp [sym2Mat]
  all_goals first | exact h3 _ _ _ _ (hM _ _) (hM _ _) (hM _ _) (hM _ _) | exact h1 _ _ (hM _ _) (hM _ _)

private lemma sym2Mat_natAbs_le_row2 (M : Matrix (Fin 3) (Fin 3) ℤ) (B : ℕ)
    (hM : ∀ a b : Fin 3, (M a b).natAbs ≤ B) (c : Fin 6) : (sym2Mat M 2 c).natAbs ≤ 2 * B ^ 2 := by
  have h1 : ∀ x y : ℤ, x.natAbs ≤ B → y.natAbs ≤ B → (x * y).natAbs ≤ 2 * B ^ 2 := fun x y hx hy => by
    rw [Int.natAbs_mul]; have hbb : x.natAbs * y.natAbs ≤ B ^ 2 := by
      calc x.natAbs * y.natAbs ≤ B * B := Nat.mul_le_mul hx hy
        _ = B ^ 2 := by ring
    omega
  have h3 : ∀ x y u v : ℤ, x.natAbs ≤ B → y.natAbs ≤ B → u.natAbs ≤ B → v.natAbs ≤ B →
      (x * y + u * v).natAbs ≤ 2 * B ^ 2 := fun x y u v hx hy hu hv => by
    have ha : (x * y).natAbs ≤ B ^ 2 := by
      rw [Int.natAbs_mul]
      calc x.natAbs * y.natAbs ≤ B * B := Nat.mul_le_mul hx hy
        _ = B ^ 2 := by ring
    have hb : (u * v).natAbs ≤ B ^ 2 := by
      rw [Int.natAbs_mul]
      calc u.natAbs * v.natAbs ≤ B * B := Nat.mul_le_mul hu hv
        _ = B ^ 2 := by ring
    have hadd := Int.natAbs_add_le (x * y) (u * v)
    omega
  rcases c with ⟨c, hc⟩; interval_cases c <;> dsimp [sym2Mat]
  all_goals first | exact h3 _ _ _ _ (hM _ _) (hM _ _) (hM _ _) (hM _ _) | exact h1 _ _ (hM _ _) (hM _ _)

private lemma sym2Mat_natAbs_le_row3 (M : Matrix (Fin 3) (Fin 3) ℤ) (B : ℕ)
    (hM : ∀ a b : Fin 3, (M a b).natAbs ≤ B) (c : Fin 6) : (sym2Mat M 3 c).natAbs ≤ 2 * B ^ 2 := by
  have h1 : ∀ x y : ℤ, x.natAbs ≤ B → y.natAbs ≤ B → (x * y).natAbs ≤ 2 * B ^ 2 := fun x y hx hy => by
    rw [Int.natAbs_mul]; have hbb : x.natAbs * y.natAbs ≤ B ^ 2 := by
      calc x.natAbs * y.natAbs ≤ B * B := Nat.mul_le_mul hx hy
        _ = B ^ 2 := by ring
    omega
  have h2 : ∀ x y : ℤ, x.natAbs ≤ B → y.natAbs ≤ B → (2 * x * y).natAbs ≤ 2 * B ^ 2 := fun x y hx hy => by
    rw [show 2 * x * y = 2 * (x * y) by ring, Int.natAbs_mul, Int.natAbs_mul]
    have hbb : x.natAbs * y.natAbs ≤ B ^ 2 := by
      calc x.natAbs * y.natAbs ≤ B * B := Nat.mul_le_mul hx hy
        _ = B ^ 2 := by ring
    have h2n : (2 : ℤ).natAbs = 2 := rfl
    rw [h2n]; exact Nat.mul_le_mul_left 2 hbb
  rcases c with ⟨c, hc⟩; interval_cases c <;> dsimp [sym2Mat]
  all_goals first | exact h2 _ _ (hM _ _) (hM _ _) | exact h1 _ _ (hM _ _) (hM _ _)

private lemma sym2Mat_natAbs_le_row4 (M : Matrix (Fin 3) (Fin 3) ℤ) (B : ℕ)
    (hM : ∀ a b : Fin 3, (M a b).natAbs ≤ B) (c : Fin 6) : (sym2Mat M 4 c).natAbs ≤ 2 * B ^ 2 := by
  have h1 : ∀ x y : ℤ, x.natAbs ≤ B → y.natAbs ≤ B → (x * y).natAbs ≤ 2 * B ^ 2 := fun x y hx hy => by
    rw [Int.natAbs_mul]; have hbb : x.natAbs * y.natAbs ≤ B ^ 2 := by
      calc x.natAbs * y.natAbs ≤ B * B := Nat.mul_le_mul hx hy
        _ = B ^ 2 := by ring
    omega
  have h3 : ∀ x y u v : ℤ, x.natAbs ≤ B → y.natAbs ≤ B → u.natAbs ≤ B → v.natAbs ≤ B →
      (x * y + u * v).natAbs ≤ 2 * B ^ 2 := fun x y u v hx hy hu hv => by
    have ha : (x * y).natAbs ≤ B ^ 2 := by
      rw [Int.natAbs_mul]
      calc x.natAbs * y.natAbs ≤ B * B := Nat.mul_le_mul hx hy
        _ = B ^ 2 := by ring
    have hb : (u * v).natAbs ≤ B ^ 2 := by
      rw [Int.natAbs_mul]
      calc u.natAbs * v.natAbs ≤ B * B := Nat.mul_le_mul hu hv
        _ = B ^ 2 := by ring
    have hadd := Int.natAbs_add_le (x * y) (u * v)
    omega
  rcases c with ⟨c, hc⟩; interval_cases c <;> dsimp [sym2Mat]
  all_goals first | exact h3 _ _ _ _ (hM _ _) (hM _ _) (hM _ _) (hM _ _) | exact h1 _ _ (hM _ _) (hM _ _)

private lemma sym2Mat_natAbs_le_row5 (M : Matrix (Fin 3) (Fin 3) ℤ) (B : ℕ)
    (hM : ∀ a b : Fin 3, (M a b).natAbs ≤ B) (c : Fin 6) : (sym2Mat M 5 c).natAbs ≤ 2 * B ^ 2 := by
  have h1 : ∀ x y : ℤ, x.natAbs ≤ B → y.natAbs ≤ B → (x * y).natAbs ≤ 2 * B ^ 2 := fun x y hx hy => by
    rw [Int.natAbs_mul]; have hbb : x.natAbs * y.natAbs ≤ B ^ 2 := by
      calc x.natAbs * y.natAbs ≤ B * B := Nat.mul_le_mul hx hy
        _ = B ^ 2 := by ring
    omega
  have h2 : ∀ x y : ℤ, x.natAbs ≤ B → y.natAbs ≤ B → (2 * x * y).natAbs ≤ 2 * B ^ 2 := fun x y hx hy => by
    rw [show 2 * x * y = 2 * (x * y) by ring, Int.natAbs_mul, Int.natAbs_mul]
    have hbb : x.natAbs * y.natAbs ≤ B ^ 2 := by
      calc x.natAbs * y.natAbs ≤ B * B := Nat.mul_le_mul hx hy
        _ = B ^ 2 := by ring
    have h2n : (2 : ℤ).natAbs = 2 := rfl
    rw [h2n]; exact Nat.mul_le_mul_left 2 hbb
  rcases c with ⟨c, hc⟩; interval_cases c <;> dsimp [sym2Mat]
  all_goals first | exact h2 _ _ (hM _ _) (hM _ _) | exact h1 _ _ (hM _ _) (hM _ _)

private lemma sym2Mat_natAbs_le_of_entry_le (M : Matrix (Fin 3) (Fin 3) ℤ) (B : ℕ)
    (hM : ∀ a b : Fin 3, (M a b).natAbs ≤ B) (r c : Fin 6) :
    (sym2Mat M r c).natAbs ≤ 2 * B ^ 2 := by
  rcases r with ⟨r, hr⟩; interval_cases r
  · exact sym2Mat_natAbs_le_row0 M B hM c
  · exact sym2Mat_natAbs_le_row1 M B hM c
  · exact sym2Mat_natAbs_le_row2 M B hM c
  · exact sym2Mat_natAbs_le_row3 M B hM c
  · exact sym2Mat_natAbs_le_row4 M B hM c
  · exact sym2Mat_natAbs_le_row5 M B hM c

private lemma Theta_int_entry_bound (n : ℕ) (r c : Fin 6) :
    (Theta_int n r c).natAbs ≤ 2 * 2 ^ (2 * n) * 3 ^ (4 * 2 ^ n) := by
  have h1 := sym2Mat_natAbs_le_of_entry_le (T_int n) (2 ^ n * 3 ^ (2 * 2 ^ n)) (T_int_entry_bound n) r c
  have hB2 : 2 * (2 ^ n * 3 ^ (2 * 2 ^ n)) ^ 2 = 2 * 2 ^ (2 * n) * 3 ^ (4 * 2 ^ n) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
  simpa [Theta_int, hB2] using h1

/-! ## Section 3: `ZMod 7` Cramer-Rule Hermite–Padé Certificate (`d = 16`, `B = 96`) -/

private noncomputable def EPoly (M : ℕ) : Polynomial ℤ := ∑ n ∈ Finset.range M, Polynomial.X ^ n
private noncomputable def RPoly (M : ℕ) : Polynomial ℤ := ∑ n ∈ Finset.range M, Polynomial.C (rsBit n : ℤ) * Polynomial.X ^ n
private noncomputable def TPoly (M : ℕ) : Polynomial ℤ := ∑ n ∈ Finset.range M, Polynomial.C (rsBit (2 * n + 1) : ℤ) * Polynomial.X ^ n
private noncomputable def FPoly (M : ℕ) : Fin 3 → Polynomial ℤ := ![EPoly M, RPoly M, TPoly M]
private noncomputable def VPoly (M : ℕ) : Fin 6 → Polynomial ℤ := sym2Vec (FPoly M)

private lemma eval_EPoly (M : ℕ) (z : ℚ) : Polynomial.eval₂ (Int.castRingHom ℚ) z (EPoly M) = EPartial M z := by
  unfold EPoly EPartial; change Polynomial.eval₂RingHom (Int.castRingHom ℚ) z _ = _
  rw [map_sum]; refine Finset.sum_congr rfl fun n _ => by simp

private lemma eval_RPoly (M : ℕ) (z : ℚ) : Polynomial.eval₂ (Int.castRingHom ℚ) z (RPoly M) = RPartial M z := by
  unfold RPoly RPartial; change Polynomial.eval₂RingHom (Int.castRingHom ℚ) z _ = _
  rw [map_sum]; refine Finset.sum_congr rfl fun n _ => by simp

private lemma eval_TPoly (M : ℕ) (z : ℚ) : Polynomial.eval₂ (Int.castRingHom ℚ) z (TPoly M) = TPartial M z := by
  unfold TPoly TPartial; change Polynomial.eval₂RingHom (Int.castRingHom ℚ) z _ = _
  rw [map_sum]; refine Finset.sum_congr rfl fun n _ => by simp

private lemma eval_VPoly (M : ℕ) (z : ℚ) (i : Fin 6) :
    Polynomial.eval₂ (Int.castRingHom ℚ) z (VPoly M i) = sym2Vec (FVec M z) i := by
  fin_cases i <;> simp [VPoly, FPoly, FVec, sym2Vec, eval_EPoly, eval_RPoly, eval_TPoly]

private lemma coeff_EPoly {M k : ℕ} (hk : k < M) : (EPoly M).coeff k = 1 := by
  unfold EPoly
  change Polynomial.lcoeff ℤ k (∑ n ∈ Finset.range M, Polynomial.X ^ n) = 1
  rw [map_sum, Finset.sum_eq_single k]
  · simp
  · intro n _ hne; simp [Polynomial.coeff_X_pow, hne.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot

private lemma coeff_RPoly {M k : ℕ} (hk : k < M) : (RPoly M).coeff k = (rsBit k : ℤ) := by
  unfold RPoly
  change Polynomial.lcoeff ℤ k (∑ n ∈ Finset.range M, Polynomial.C (rsBit n : ℤ) * Polynomial.X ^ n) = _
  rw [map_sum, Finset.sum_eq_single k]
  · simp
  · intro n _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot

private lemma coeff_TPoly {M k : ℕ} (hk : k < M) : (TPoly M).coeff k = (rsBit (2 * k + 1) : ℤ) := by
  unfold TPoly
  change Polynomial.lcoeff ℤ k (∑ n ∈ Finset.range M, Polynomial.C (rsBit (2 * n + 1) : ℤ) * Polynomial.X ^ n) = _
  rw [map_sum, Finset.sum_eq_single k]
  · simp
  · intro n _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot

private def foldRangeSum (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range n).foldl (fun acc j => acc + f j) 0

private lemma foldRangeSum_eq_finset_sum (n : ℕ) (f : ℕ → ℕ) :
    foldRangeSum n f = ∑ j ∈ Finset.range n, f j := by
  unfold foldRangeSum
  suffices ∀ m acc, (List.range m).foldl (fun a j => a + f j) acc = acc + ∑ j ∈ Finset.range m, f j by
    simpa using this n 0
  intro m
  induction m with
  | zero => intro acc; simp
  | succ m ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ, Nat.add_assoc]

private def rsVCoeffNat (i k : ℕ) : ℕ :=
  match i with
  | 0 => k + 1
  | 1 => foldRangeSum (k + 1) (fun j => rsBit j)
  | 2 => foldRangeSum (k + 1) (fun j => rsBit (2 * j + 1))
  | 3 => foldRangeSum (k + 1) (fun j => rsBit j * rsBit (k - j))
  | 4 => foldRangeSum (k + 1) (fun j => rsBit j * rsBit (2 * (k - j) + 1))
  | _ => foldRangeSum (k + 1) (fun j => rsBit (2 * j + 1) * rsBit (2 * (k - j) + 1))

private lemma VPoly_coeff_eq {M : ℕ} (hM : 96 ≤ M) {i : Fin 6} {k : ℕ} (hk : k < 96) :
    (VPoly M i).coeff k = (rsVCoeffNat i.1 k : ℤ) := by
  have hkM : k < M := lt_of_lt_of_le hk hM
  fin_cases i
  · change (EPoly M * EPoly M).coeff k = ((k + 1 : ℕ) : ℤ)
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (EPoly M).coeff a * (EPoly M).coeff b)]
    calc ∑ j ∈ Finset.range (k + 1), (EPoly M).coeff j * (EPoly M).coeff (k - j)
        = ∑ _j ∈ Finset.range (k + 1), (1 : ℤ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < M := by rw [Finset.mem_range] at hj; omega
          rw [coeff_EPoly hj', coeff_EPoly (by omega)]; ring
      _ = ((k + 1 : ℕ) : ℤ) := by simp
  · change (EPoly M * RPoly M).coeff k = (foldRangeSum (k + 1) (fun j => rsBit j) : ℤ)
    rw [foldRangeSum_eq_finset_sum, mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (RPoly M).coeff a * (EPoly M).coeff b)]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < M := by rw [Finset.mem_range] at hj; omega
    rw [coeff_RPoly hj', coeff_EPoly (by omega), mul_one]
  · change (EPoly M * TPoly M).coeff k = (foldRangeSum (k + 1) (fun j => rsBit (2 * j + 1)) : ℤ)
    rw [foldRangeSum_eq_finset_sum, mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (TPoly M).coeff a * (EPoly M).coeff b)]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < M := by rw [Finset.mem_range] at hj; omega
    rw [coeff_TPoly hj', coeff_EPoly (by omega), mul_one]
  · change (RPoly M * RPoly M).coeff k = (foldRangeSum (k + 1) (fun j => rsBit j * rsBit (k - j)) : ℤ)
    rw [foldRangeSum_eq_finset_sum, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (RPoly M).coeff a * (RPoly M).coeff b)]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < M := by rw [Finset.mem_range] at hj; omega
    rw [coeff_RPoly hj', coeff_RPoly (by omega)]
  · change (RPoly M * TPoly M).coeff k = (foldRangeSum (k + 1) (fun j => rsBit j * rsBit (2 * (k - j) + 1)) : ℤ)
    rw [foldRangeSum_eq_finset_sum, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (RPoly M).coeff a * (TPoly M).coeff b)]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < M := by rw [Finset.mem_range] at hj; omega
    rw [coeff_RPoly hj', coeff_TPoly (by omega)]
  · change (TPoly M * TPoly M).coeff k = (foldRangeSum (k + 1) (fun j => rsBit (2 * j + 1) * rsBit (2 * (k - j) + 1)) : ℤ)
    rw [foldRangeSum_eq_finset_sum, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (TPoly M).coeff a * (TPoly M).coeff b)]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < M := by rw [Finset.mem_range] at hj; omega
    rw [coeff_TPoly hj', coeff_TPoly (by omega)]

private def rsVTabMod7 : List (List ℕ) := [
  [1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5],
  [0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 4, 5, 5, 6, 6, 6, 6, 0, 0, 0, 1, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 0, 0, 0, 0, 0, 1, 2, 3, 3, 4, 5, 6, 0, 0, 1, 2, 2, 3, 3, 3, 3, 4, 5, 6, 6, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 4, 5, 5, 6, 6, 6, 6, 0, 0, 0, 1, 1, 2, 3, 4, 4, 4, 4, 5, 5],
  [0, 1, 1, 1, 1, 2, 3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 0, 0, 0, 0, 1, 2, 3, 4, 4, 5, 6, 6, 0, 1, 2, 2, 3, 3, 3, 3, 4, 5, 6, 6, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 4, 5, 5, 5, 5, 5, 6, 6, 6, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 0, 0, 0, 0, 1, 2, 3, 4, 4, 5, 6, 6, 0, 1, 2],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 2, 2, 2, 4, 2, 0, 2, 3, 2, 3, 6, 3, 4, 6, 2, 5, 4, 4, 4, 4, 4, 6, 1, 0, 4, 2, 3, 2, 4, 5, 4, 6, 6, 0, 1, 4, 1, 5, 6, 1, 3, 5, 1, 3, 3, 6, 3, 5, 5, 5, 5, 5, 5, 5, 5, 6, 5, 0, 4, 4, 5, 4, 1, 2, 0, 5, 3, 4, 0, 6, 4, 6, 0, 1, 4, 1, 2, 4, 0, 3, 2],
  [0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 3, 2, 1, 2, 2, 2, 4, 2, 5, 2, 2, 3, 4, 4, 3, 5, 4, 5, 5, 6, 6, 6, 6, 6, 2, 6, 4, 0, 5, 0, 2, 0, 2, 1, 0, 1, 2, 2, 5, 3, 5, 4, 5, 4, 6, 4, 0, 4, 4, 5, 4, 5, 5, 5, 5, 5, 6, 5, 5, 6, 1, 6, 1, 6, 0, 0, 4, 0, 5, 0, 1, 0, 5, 0, 2, 1, 2, 2, 1, 3, 2, 3, 3, 4],
  [0, 0, 1, 0, 0, 0, 2, 2, 2, 0, 3, 2, 3, 4, 3, 2, 2, 2, 5, 2, 0, 2, 4, 4, 5, 2, 4, 6, 1, 1, 1, 1, 1, 1, 2, 1, 3, 4, 5, 3, 1, 4, 2, 3, 4, 5, 4, 3, 4, 3, 0, 5, 2, 2, 4, 5, 0, 0, 6, 5, 1, 0, 6, 5, 5, 5, 6, 5, 5, 5, 0, 0, 2, 1, 0, 0, 6, 6, 3, 0, 5, 4, 5, 0, 6, 3, 0, 2, 3, 0, 2, 4, 6, 6, 6, 6]
]

private def H0_inv_cols_0 : List (List ℕ) := [
  [1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 5, 0, 4, 4, 2, 4, 1, 5, 5, 0, 4, 1, 3, 2, 4, 6, 0, 5, 3, 3, 2, 1, 3, 1, 1, 0, 3, 6, 6, 4, 1, 0, 6, 2, 5, 2, 2, 4, 5, 4, 3, 4, 0, 4, 0, 1, 0, 6, 1, 6, 4, 1, 5, 0, 6, 6, 2, 0, 6, 4, 0, 2, 6, 5, 1, 5, 0, 2, 0, 6, 4, 0, 3, 1, 6, 2, 3, 5, 4, 3, 6, 6, 1, 6, 3, 5, 4, 0, 5, 6, 6, 6, 1, 4],
  [0, 3, 4, 0, 4, 4, 1, 5, 0, 2, 2, 2, 1, 5, 5, 2, 6, 6, 3, 0, 4, 5, 3, 1, 4, 3, 0, 1, 2, 4, 2, 0, 3, 6, 4, 4, 2, 2, 5, 2, 3, 2, 2, 1, 5, 4, 5, 3, 1, 2, 0, 2, 6, 2, 3, 6, 0, 1, 6, 5, 2, 1, 6, 0, 2, 5, 0, 2, 2, 5, 2, 2, 1, 6, 2, 0, 2, 4, 0, 2, 5, 2, 2, 1, 0, 3, 2, 5, 6, 0, 4, 2, 4, 5, 5, 2],
  [0, 6, 6, 4, 5, 3, 4, 4, 0, 1, 2, 0, 6, 2, 3, 6, 6, 3, 5, 4, 4, 4, 1, 3, 1, 4, 1, 6, 5, 3, 0, 4, 1, 5, 1, 4, 6, 6, 1, 4, 1, 4, 0, 6, 0, 3, 0, 6, 6, 5, 6, 2, 4, 0, 6, 4, 4, 5, 5, 6, 0, 0, 2, 6, 2, 0, 5, 1, 5, 6, 6, 0, 0, 4, 2, 3, 6, 0, 6, 5, 4, 6, 6, 6, 4, 5, 1, 6, 3, 3, 3, 2, 2, 6, 1, 3],
  [0, 4, 2, 4, 6, 1, 6, 2, 3, 2, 4, 2, 0, 6, 0, 6, 3, 2, 6, 0, 0, 6, 1, 3, 6, 5, 3, 6, 0, 6, 3, 6, 4, 3, 3, 3, 4, 0, 4, 2, 5, 2, 0, 4, 2, 6, 0, 3, 6, 1, 2, 3, 2, 0, 5, 3, 3, 2, 2, 2, 6, 1, 6, 1, 4, 2, 0, 1, 3, 1, 0, 1, 1, 6, 2, 6, 2, 6, 2, 5, 1, 2, 2, 2, 2, 5, 3, 6, 5, 2, 4, 4, 0, 5, 6, 5],
  [0, 5, 6, 2, 4, 2, 1, 0, 2, 1, 3, 0, 6, 5, 4, 4, 4, 4, 0, 4, 4, 2, 0, 3, 1, 5, 2, 1, 4, 3, 1, 2, 2, 2, 2, 5, 0, 2, 3, 3, 0, 6, 3, 6, 3, 2, 5, 6, 6, 3, 5, 5, 1, 3, 4, 5, 0, 3, 3, 3, 5, 3, 3, 5, 3, 4, 3, 2, 3, 2, 5, 0, 5, 4, 3, 6, 1, 5, 6, 0, 2, 3, 1, 0, 0, 5, 2, 1, 2, 2, 3, 2, 2, 3, 3, 3],
  [0, 6, 6, 4, 1, 0, 4, 3, 2, 2, 6, 1, 0, 6, 3, 1, 6, 4, 5, 0, 1, 6, 2, 6, 3, 6, 6, 5, 5, 4, 6, 3, 3, 6, 1, 4, 6, 0, 3, 3, 2, 1, 2, 3, 4, 1, 4, 6, 1, 3, 2, 5, 3, 2, 6, 3, 5, 5, 4, 1, 0, 5, 4, 3, 4, 6, 4, 2, 0, 2, 4, 2, 4, 0, 0, 5, 6, 1, 2, 0, 6, 4, 2, 4, 1, 5, 0, 6, 4, 2, 0, 2, 6, 6, 5, 6],
  [0, 2, 3, 6, 2, 0, 0, 3, 3, 1, 1, 6, 5, 1, 4, 6, 2, 6, 5, 5, 0, 5, 0, 5, 6, 6, 4, 2, 4, 0, 6, 1, 4, 4, 5, 5, 5, 2, 3, 4, 3, 5, 1, 4, 2, 0, 6, 3, 5, 5, 0, 6, 4, 3, 2, 4, 5, 6, 1, 3, 2, 2, 3, 2, 0, 5, 6, 6, 5, 2, 2, 3, 1, 3, 5, 1, 4, 1, 3, 0, 3, 2, 0, 1, 2, 4, 3, 6, 4, 6, 1, 5, 5, 4, 6, 5],
  [0, 0, 2, 4, 3, 0, 3, 4, 1, 6, 6, 6, 5, 6, 4, 1, 0, 6, 2, 4, 1, 5, 2, 4, 2, 2, 6, 5, 4, 3, 5, 0, 5, 0, 0, 2, 0, 0, 5, 4, 3, 6, 5, 0, 4, 0, 4, 0, 5, 0, 1, 6, 4, 6, 4, 5, 6, 4, 5, 3, 3, 6, 2, 5, 3, 0, 5, 1, 0, 6, 4, 2, 2, 1, 1, 3, 5, 5, 1, 6, 4, 6, 3, 1, 4, 3, 5, 1, 5, 5, 6, 0, 1, 2, 1, 6],
  [0, 6, 0, 3, 2, 1, 2, 2, 3, 2, 6, 6, 3, 1, 0, 4, 4, 4, 0, 0, 0, 0, 6, 5, 1, 5, 0, 0, 5, 3, 3, 5, 0, 5, 1, 0, 3, 4, 2, 5, 4, 5, 0, 1, 3, 2, 0, 2, 0, 2, 1, 3, 3, 0, 5, 5, 2, 3, 5, 1, 0, 5, 0, 4, 3, 1, 3, 6, 3, 2, 3, 1, 5, 4, 0, 2, 2, 0, 0, 6, 0, 1, 1, 5, 0, 1, 6, 2, 2, 0, 5, 3, 1, 1, 6, 4],
  [0, 1, 4, 5, 0, 5, 3, 6, 4, 3, 5, 0, 4, 0, 2, 1, 2, 0, 0, 2, 0, 4, 3, 6, 4, 0, 5, 2, 3, 4, 2, 4, 4, 5, 6, 6, 4, 5, 2, 0, 6, 2, 0, 6, 5, 5, 2, 0, 4, 3, 5, 3, 2, 2, 3, 3, 2, 3, 2, 1, 6, 3, 2, 4, 0, 4, 2, 6, 1, 3, 3, 2, 1, 5, 5, 1, 3, 3, 1, 5, 2, 1, 6, 6, 1, 3, 3, 1, 2, 5, 6, 1, 5, 6, 1, 1],
  [0, 6, 3, 6, 1, 3, 3, 3, 4, 3, 1, 1, 1, 4, 1, 0, 1, 3, 3, 3, 6, 5, 6, 5, 1, 0, 6, 0, 6, 0, 4, 4, 1, 6, 1, 2, 0, 3, 6, 0, 4, 0, 1, 4, 2, 2, 5, 2, 4, 6, 0, 5, 2, 5, 6, 4, 4, 6, 2, 0, 3, 2, 1, 6, 1, 2, 2, 4, 3, 2, 3, 1, 5, 2, 4, 6, 5, 3, 0, 4, 1, 5, 0, 5, 6, 3, 6, 2, 2, 5, 4, 4, 4, 4, 1, 0],
  [0, 4, 0, 1, 6, 3, 4, 4, 3, 0, 3, 2, 6, 3, 6, 4, 0, 5, 6, 1, 0, 4, 6, 1, 0, 0, 6, 1, 3, 5, 5, 2, 2, 2, 3, 4, 0, 6, 1, 5, 2, 4, 5, 6, 4, 0, 2, 6, 2, 6, 0, 3, 5, 1, 4, 5, 1, 0, 4, 1, 6, 0, 6, 1, 0, 1, 2, 6, 1, 3, 2, 4, 2, 3, 6, 0, 2, 5, 1, 5, 5, 4, 1, 0, 1, 6, 3, 0, 0, 0, 4, 3, 4, 3, 4, 4],
  [0, 2, 1, 0, 0, 2, 5, 5, 2, 2, 6, 6, 6, 4, 1, 4, 5, 1, 3, 3, 4, 1, 3, 1, 5, 5, 0, 0, 3, 6, 3, 5, 3, 5, 5, 4, 1, 2, 2, 5, 5, 6, 1, 2, 1, 3, 6, 2, 6, 2, 6, 0, 4, 5, 3, 6, 6, 2, 2, 5, 5, 4, 4, 0, 4, 2, 2, 3, 2, 5, 0, 3, 0, 0, 0, 0, 0, 4, 1, 2, 1, 2, 6, 2, 5, 0, 2, 6, 2, 6, 1, 6, 4, 6, 3, 6],
  [0, 4, 5, 6, 5, 5, 0, 2, 6, 5, 2, 6, 2, 2, 1, 6, 4, 5, 6, 2, 0, 0, 6, 4, 0, 2, 1, 6, 2, 4, 3, 3, 0, 2, 3, 3, 3, 6, 0, 6, 2, 5, 3, 0, 6, 6, 3, 5, 2, 2, 3, 3, 0, 1, 4, 0, 3, 1, 4, 5, 4, 6, 5, 0, 2, 6, 1, 3, 3, 4, 1, 2, 6, 0, 0, 4, 4, 4, 2, 4, 0, 5, 6, 1, 5, 2, 0, 0, 4, 0, 4, 0, 5, 1, 2, 1],
  [0, 5, 1, 6, 6, 3, 2, 6, 3, 1, 0, 2, 4, 0, 1, 4, 5, 3, 2, 4, 0, 6, 5, 3, 3, 2, 6, 3, 1, 1, 3, 0, 1, 6, 2, 4, 2, 1, 1, 2, 5, 1, 2, 4, 6, 0, 0, 6, 3, 4, 6, 5, 6, 0, 5, 3, 5, 6, 4, 4, 1, 3, 5, 3, 6, 2, 1, 1, 2, 5, 1, 5, 3, 2, 4, 4, 4, 1, 1, 2, 1, 0, 2, 5, 0, 4, 1, 6, 3, 2, 6, 4, 3, 5, 1, 4],
  [0, 2, 6, 6, 4, 1, 6, 6, 6, 6, 0, 6, 1, 0, 1, 0, 6, 2, 2, 6, 6, 3, 2, 3, 2, 5, 2, 2, 0, 5, 6, 0, 5, 1, 5, 1, 4, 2, 4, 4, 4, 4, 4, 5, 1, 1, 2, 5, 0, 0, 4, 2, 6, 4, 2, 6, 5, 6, 2, 4, 1, 2, 5, 1, 2, 1, 2, 4, 6, 3, 2, 6, 0, 4, 4, 6, 1, 1, 6, 6, 5, 0, 4, 3, 0, 5, 6, 6, 3, 5, 6, 6, 1, 4, 3, 3],
  [0, 6, 1, 4, 5, 4, 2, 4, 4, 0, 3, 3, 2, 2, 1, 0, 4, 4, 1, 2, 0, 0, 5, 2, 4, 3, 6, 1, 1, 0, 4, 0, 1, 0, 1, 3, 4, 6, 4, 4, 3, 4, 6, 3, 0, 1, 1, 3, 6, 6, 0, 2, 5, 0, 3, 3, 3, 6, 0, 5, 2, 6, 6, 2, 1, 5, 1, 1, 0, 5, 0, 4, 4, 1, 6, 3, 5, 3, 5, 2, 2, 0, 3, 4, 1, 4, 6, 4, 0, 3, 2, 3, 3, 2, 1, 6],
  [0, 4, 0, 0, 1, 1, 0, 6, 4, 0, 4, 4, 1, 0, 1, 2, 4, 6, 6, 0, 6, 5, 2, 4, 2, 4, 0, 1, 4, 1, 2, 4, 0, 1, 3, 2, 1, 3, 2, 0, 1, 0, 6, 3, 1, 6, 5, 3, 1, 5, 0, 1, 6, 4, 4, 4, 1, 3, 2, 6, 5, 1, 2, 3, 4, 0, 6, 6, 4, 6, 6, 2, 6, 1, 6, 3, 4, 5, 5, 1, 6, 6, 4, 3, 4, 1, 4, 0, 1, 3, 2, 5, 3, 4, 1, 6],
  [0, 1, 2, 4, 1, 4, 2, 5, 1, 2, 4, 6, 4, 4, 3, 1, 1, 0, 4, 1, 3, 0, 4, 2, 2, 5, 0, 2, 5, 2, 6, 4, 3, 4, 6, 0, 2, 6, 6, 6, 4, 5, 5, 5, 3, 2, 3, 5, 5, 0, 1, 4, 6, 1, 1, 4, 0, 5, 4, 4, 0, 1, 2, 6, 4, 3, 3, 1, 1, 4, 1, 3, 4, 4, 3, 0, 3, 3, 2, 2, 1, 1, 5, 6, 0, 4, 2, 4, 4, 1, 6, 2, 4, 4, 5, 4],
  [0, 5, 3, 2, 2, 6, 2, 0, 5, 0, 3, 3, 3, 3, 3, 3, 4, 4, 0, 1, 4, 3, 1, 4, 2, 4, 4, 3, 5, 3, 2, 1, 5, 5, 2, 3, 6, 4, 0, 1, 2, 3, 2, 1, 2, 0, 6, 0, 2, 3, 4, 3, 4, 0, 0, 4, 2, 1, 0, 3, 6, 4, 3, 3, 3, 5, 2, 6, 2, 5, 0, 1, 3, 2, 4, 4, 2, 6, 4, 2, 3, 4, 1, 0, 3, 3, 4, 0, 4, 1, 2, 5, 0, 2, 1, 6],
  [0, 4, 3, 5, 5, 6, 1, 5, 0, 5, 3, 3, 3, 4, 4, 4, 0, 0, 6, 1, 0, 1, 5, 1, 0, 6, 0, 6, 4, 5, 0, 0, 1, 6, 3, 2, 0, 2, 4, 4, 3, 1, 0, 2, 1, 5, 0, 5, 4, 0, 0, 1, 1, 1, 3, 0, 0, 1, 1, 0, 4, 0, 6, 4, 5, 5, 4, 6, 6, 2, 1, 6, 4, 4, 2, 0, 0, 4, 3, 4, 0, 1, 0, 3, 3, 5, 0, 4, 5, 4, 5, 6, 6, 0, 1, 4],
  [0, 1, 5, 0, 2, 0, 2, 5, 4, 2, 4, 3, 5, 6, 6, 3, 1, 0, 6, 5, 4, 6, 1, 2, 0, 2, 5, 3, 5, 6, 3, 0, 6, 6, 6, 5, 6, 1, 5, 6, 2, 4, 2, 0, 1, 1, 1, 3, 1, 1, 1, 5, 1, 4, 4, 4, 1, 1, 6, 0, 0, 2, 0, 2, 4, 2, 0, 3, 1, 0, 3, 5, 2, 1, 0, 1, 5, 0, 0, 2, 4, 4, 1, 3, 0, 3, 5, 3, 1, 5, 6, 1, 2, 5, 0, 6],
  [0, 4, 6, 1, 4, 4, 6, 4, 2, 5, 5, 1, 0, 3, 0, 3, 4, 6, 5, 4, 6, 5, 0, 5, 6, 5, 4, 1, 4, 0, 4, 0, 3, 4, 3, 0, 5, 2, 2, 0, 3, 6, 5, 1, 5, 5, 2, 5, 4, 2, 6, 6, 5, 4, 2, 0, 1, 2, 6, 4, 6, 1, 4, 3, 1, 2, 3, 5, 2, 5, 2, 4, 1, 1, 2, 5, 1, 3, 4, 3, 2, 3, 5, 6, 1, 4, 3, 0, 4, 2, 6, 6, 0, 2, 5, 6],
  [0, 0, 2, 6, 4, 5, 2, 5, 1, 2, 5, 2, 3, 3, 1, 0, 3, 2, 1, 1, 0, 5, 6, 0, 5, 3, 3, 5, 5, 3, 4, 0, 3, 0, 0, 5, 2, 5, 2, 0, 5, 4, 4, 6, 0, 1, 6, 5, 6, 6, 5, 1, 1, 0, 6, 1, 6, 2, 4, 4, 0, 5, 3, 4, 1, 0, 4, 5, 2, 2, 6, 3, 6, 5, 4, 1, 5, 4, 4, 2, 6, 2, 1, 5, 6, 0, 2, 3, 4, 1, 5, 3, 5, 6, 6, 5],
  [0, 5, 2, 4, 2, 0, 0, 0, 6, 2, 5, 5, 5, 6, 1, 4, 3, 1, 3, 0, 0, 1, 0, 0, 1, 5, 2, 5, 4, 3, 6, 2, 2, 0, 2, 5, 3, 0, 2, 5, 6, 1, 3, 5, 2, 5, 3, 2, 3, 1, 5, 4, 5, 4, 0, 5, 6, 2, 5, 4, 0, 2, 4, 0, 6, 2, 4, 0, 0, 5, 3, 4, 1, 6, 6, 0, 0, 2, 3, 2, 6, 0, 1, 4, 3, 2, 1, 6, 5, 1, 6, 0, 0, 1, 0, 2],
  [0, 3, 5, 3, 1, 2, 6, 5, 1, 4, 2, 4, 2, 3, 0, 1, 3, 2, 5, 1, 1, 5, 4, 4, 1, 5, 5, 5, 3, 4, 5, 3, 6, 3, 4, 1, 0, 5, 4, 5, 5, 0, 6, 3, 0, 6, 3, 2, 3, 6, 1, 5, 5, 6, 6, 1, 6, 6, 0, 5, 0, 0, 4, 6, 0, 2, 2, 0, 0, 6, 0, 3, 1, 0, 2, 6, 0, 6, 2, 0, 2, 4, 2, 6, 4, 5, 6, 5, 4, 4, 0, 4, 6, 2, 3, 2],
  [0, 0, 3, 1, 5, 0, 0, 6, 1, 4, 5, 3, 1, 2, 6, 6, 2, 2, 2, 4, 6, 3, 5, 1, 0, 4, 5, 1, 6, 1, 0, 6, 6, 3, 0, 0, 6, 4, 5, 0, 0, 4, 6, 5, 5, 2, 1, 3, 1, 0, 5, 1, 6, 4, 2, 0, 2, 4, 5, 2, 1, 2, 1, 2, 5, 0, 6, 3, 2, 6, 0, 5, 6, 4, 5, 0, 3, 3, 6, 3, 2, 4, 2, 0, 0, 4, 6, 3, 2, 3, 2, 1, 1, 2, 6, 5],
  [0, 0, 1, 5, 0, 0, 2, 0, 2, 2, 3, 2, 4, 4, 6, 3, 6, 4, 3, 1, 2, 5, 3, 3, 4, 2, 3, 0, 4, 5, 0, 2, 1, 0, 0, 2, 4, 6, 4, 1, 4, 2, 5, 6, 3, 3, 2, 1, 4, 0, 5, 0, 5, 1, 6, 6, 1, 2, 1, 1, 3, 0, 1, 1, 2, 1, 6, 2, 2, 2, 0, 6, 1, 4, 4, 3, 1, 3, 4, 2, 2, 3, 4, 6, 3, 4, 4, 1, 4, 2, 4, 2, 0, 3, 2, 6],
  [0, 1, 1, 1, 4, 2, 2, 5, 0, 0, 6, 0, 4, 3, 0, 0, 6, 2, 4, 0, 3, 0, 2, 3, 0, 3, 0, 1, 2, 4, 4, 2, 1, 0, 6, 0, 0, 0, 4, 1, 6, 0, 1, 6, 2, 6, 1, 5, 4, 4, 3, 3, 3, 1, 3, 6, 3, 3, 1, 0, 3, 2, 1, 3, 0, 2, 3, 1, 5, 0, 1, 6, 5, 5, 2, 4, 5, 1, 3, 5, 2, 1, 6, 4, 5, 5, 0, 5, 5, 3, 3, 6, 6, 2, 4, 3],
  [0, 1, 4, 2, 2, 5, 2, 0, 1, 1, 1, 1, 0, 6, 1, 1, 1, 1, 5, 3, 3, 3, 4, 0, 4, 5, 0, 5, 0, 3, 4, 0, 1, 0, 6, 1, 2, 1, 4, 2, 4, 6, 0, 5, 2, 1, 1, 3, 1, 2, 4, 1, 0, 4, 5, 1, 1, 4, 1, 3, 4, 5, 0, 6, 4, 3, 4, 0, 3, 3, 3, 0, 6, 3, 3, 2, 4, 2, 0, 3, 3, 5, 3, 4, 4, 1, 5, 1, 2, 5, 1, 1, 4, 3, 2, 5],
  [0, 5, 6, 0, 0, 5, 0, 0, 3, 6, 6, 2, 3, 4, 2, 2, 1, 6, 2, 4, 0, 6, 6, 5, 6, 0, 3, 0, 3, 5, 4, 4, 0, 5, 2, 6, 6, 3, 1, 2, 6, 0, 0, 3, 2, 5, 1, 3, 1, 5, 2, 1, 6, 3, 2, 3, 1, 2, 5, 4, 6, 3, 0, 5, 6, 1, 6, 1, 2, 5, 1, 2, 1, 5, 0, 2, 6, 5, 2, 3, 5, 2, 6, 5, 5, 4, 2, 5, 0, 5, 5, 6, 1, 1, 5, 5],
  [0, 4, 5, 1, 0, 5, 5, 5, 4, 2, 1, 1, 1, 0, 3, 4, 5, 1, 1, 2, 0, 5, 3, 5, 1, 4, 1, 5, 3, 0, 5, 5, 2, 2, 3, 0, 1, 4, 1, 0, 5, 5, 4, 1, 3, 4, 4, 4, 1, 6, 1, 6, 1, 6, 6, 3, 4, 6, 4, 2, 6, 4, 5, 5, 2, 0, 6, 5, 0, 4, 6, 1, 6, 4, 0, 1, 3, 4, 4, 1, 5, 0, 5, 2, 0, 5, 0, 6, 2, 2, 0, 0, 4, 6, 3, 5],
  [0, 2, 6, 1, 4, 5, 1, 0, 5, 5, 3, 3, 3, 2, 1, 4, 4, 6, 3, 1, 0, 0, 5, 5, 2, 6, 6, 5, 2, 5, 1, 0, 1, 4, 5, 6, 6, 2, 6, 6, 5, 0, 3, 2, 1, 3, 5, 6, 2, 2, 5, 2, 6, 4, 4, 3, 3, 2, 1, 4, 2, 1, 0, 2, 6, 5, 5, 2, 6, 2, 0, 1, 1, 6, 3, 0, 2, 5, 5, 2, 1, 0, 3, 6, 4, 0, 0, 4, 6, 6, 0, 4, 4, 1, 2, 6]
]

private def H0_inv_cols_1 : List (List ℕ) := [
  [0, 6, 1, 3, 3, 4, 4, 6, 5, 0, 4, 2, 0, 4, 4, 3, 6, 0, 0, 4, 5, 6, 3, 6, 0, 0, 3, 1, 4, 5, 1, 4, 3, 4, 1, 4, 4, 0, 0, 6, 5, 2, 4, 0, 6, 1, 6, 5, 3, 6, 2, 3, 3, 5, 5, 4, 1, 2, 0, 3, 1, 6, 4, 6, 1, 0, 5, 5, 0, 5, 4, 4, 2, 2, 0, 6, 3, 3, 0, 2, 3, 5, 5, 6, 4, 3, 3, 4, 5, 2, 5, 6, 3, 6, 4, 2],
  [0, 5, 5, 4, 4, 4, 6, 0, 4, 4, 6, 0, 2, 4, 5, 6, 4, 4, 2, 3, 6, 2, 0, 4, 2, 5, 5, 3, 1, 4, 0, 2, 5, 2, 2, 4, 4, 2, 2, 2, 5, 4, 3, 3, 5, 5, 5, 4, 5, 0, 2, 6, 5, 0, 2, 4, 3, 5, 4, 4, 0, 4, 4, 1, 6, 5, 2, 3, 2, 2, 4, 6, 5, 6, 2, 6, 6, 0, 4, 3, 6, 6, 1, 1, 1, 0, 6, 3, 2, 4, 5, 3, 5, 4, 6, 5],
  [0, 0, 0, 0, 6, 4, 1, 3, 1, 4, 0, 5, 3, 5, 6, 0, 6, 1, 6, 6, 2, 4, 4, 0, 3, 5, 0, 6, 5, 1, 5, 4, 5, 2, 0, 6, 5, 6, 6, 6, 0, 0, 5, 2, 6, 6, 2, 1, 0, 5, 0, 1, 0, 0, 0, 1, 4, 1, 3, 6, 4, 6, 3, 0, 1, 0, 0, 6, 0, 0, 0, 1, 1, 4, 3, 3, 6, 5, 6, 4, 5, 5, 5, 5, 6, 1, 2, 5, 4, 3, 6, 3, 5, 5, 0, 1],
  [0, 3, 6, 3, 6, 4, 4, 0, 2, 1, 6, 6, 2, 6, 4, 0, 6, 5, 3, 0, 5, 0, 0, 3, 5, 5, 2, 1, 6, 0, 5, 5, 0, 1, 4, 4, 5, 4, 6, 6, 1, 1, 2, 5, 3, 6, 5, 4, 6, 5, 2, 2, 5, 4, 2, 3, 6, 3, 2, 1, 5, 2, 0, 5, 5, 6, 5, 5, 2, 3, 0, 0, 0, 5, 0, 1, 6, 4, 6, 4, 5, 0, 6, 2, 6, 1, 0, 1, 3, 1, 2, 5, 6, 4, 6, 2],
  [0, 4, 6, 6, 2, 6, 0, 3, 6, 4, 0, 6, 4, 4, 4, 0, 4, 3, 1, 1, 2, 0, 2, 3, 1, 0, 2, 4, 5, 5, 2, 6, 4, 1, 3, 1, 4, 2, 6, 6, 3, 4, 6, 4, 0, 3, 0, 6, 0, 0, 2, 4, 3, 5, 2, 0, 2, 3, 1, 4, 1, 1, 3, 6, 2, 4, 2, 1, 1, 1, 6, 5, 1, 3, 4, 4, 6, 1, 5, 0, 5, 1, 1, 4, 3, 3, 1, 0, 1, 3, 5, 1, 6, 4, 4, 3],
  [0, 1, 5, 6, 3, 3, 4, 6, 0, 4, 1, 5, 1, 2, 0, 1, 3, 5, 2, 4, 4, 6, 1, 4, 6, 3, 1, 4, 0, 3, 5, 1, 5, 6, 6, 2, 0, 2, 0, 4, 4, 4, 2, 3, 1, 4, 6, 1, 0, 1, 4, 1, 3, 6, 3, 1, 6, 4, 4, 3, 0, 1, 4, 6, 0, 0, 4, 6, 4, 2, 6, 1, 3, 0, 3, 4, 4, 6, 6, 0, 0, 2, 6, 4, 3, 6, 3, 1, 3, 6, 0, 6, 2, 0, 5, 1],
  [0, 5, 0, 6, 0, 4, 5, 3, 5, 2, 0, 1, 0, 4, 6, 3, 3, 2, 4, 4, 6, 0, 3, 6, 2, 0, 1, 6, 4, 4, 6, 0, 4, 2, 2, 4, 3, 4, 1, 0, 1, 5, 3, 0, 5, 6, 1, 3, 4, 3, 6, 2, 0, 3, 1, 1, 0, 0, 5, 3, 6, 3, 1, 2, 3, 4, 3, 2, 6, 3, 1, 4, 2, 6, 5, 0, 1, 6, 0, 1, 4, 4, 0, 4, 5, 5, 3, 6, 1, 6, 5, 1, 3, 5, 4, 3],
  [0, 2, 5, 0, 6, 3, 4, 0, 2, 3, 1, 1, 2, 3, 4, 1, 6, 5, 2, 1, 0, 0, 1, 0, 1, 5, 1, 6, 4, 3, 5, 2, 2, 4, 5, 5, 3, 1, 2, 5, 5, 2, 2, 5, 2, 6, 2, 2, 4, 0, 2, 4, 5, 4, 0, 5, 6, 2, 5, 4, 0, 2, 4, 0, 6, 2, 4, 0, 0, 5, 3, 4, 1, 6, 6, 0, 0, 2, 3, 2, 6, 0, 1, 4, 3, 2, 1, 6, 5, 1, 6, 0, 0, 1, 0, 2],
  [0, 1, 6, 4, 5, 5, 2, 5, 3, 6, 5, 0, 5, 2, 3, 6, 1, 2, 6, 2, 6, 1, 3, 0, 6, 5, 6, 2, 4, 1, 6, 1, 2, 5, 6, 4, 2, 6, 4, 4, 5, 1, 1, 0, 3, 2, 6, 0, 0, 5, 6, 6, 3, 2, 5, 0, 4, 3, 5, 5, 0, 4, 6, 3, 4, 4, 2, 0, 2, 4, 2, 2, 4, 5, 6, 4, 6, 1, 3, 3, 0, 5, 1, 4, 4, 3, 2, 0, 0, 1, 2, 4, 0, 4, 0, 3],
  [0, 5, 3, 6, 1, 3, 3, 2, 3, 4, 6, 6, 5, 5, 0, 2, 2, 3, 2, 1, 3, 6, 2, 5, 5, 4, 2, 1, 6, 2, 3, 6, 4, 3, 2, 1, 3, 6, 6, 2, 0, 4, 4, 0, 5, 1, 5, 2, 0, 4, 5, 1, 5, 2, 5, 2, 0, 1, 0, 3, 2, 1, 3, 4, 1, 4, 3, 0, 1, 5, 2, 0, 6, 2, 0, 2, 2, 1, 6, 0, 2, 1, 1, 5, 4, 5, 6, 3, 0, 2, 6, 5, 2, 0, 5, 6],
  [0, 0, 4, 3, 3, 4, 6, 3, 1, 0, 3, 0, 1, 1, 5, 6, 5, 1, 3, 5, 0, 4, 2, 3, 2, 3, 6, 0, 5, 3, 0, 4, 2, 0, 0, 0, 4, 2, 1, 5, 4, 4, 3, 6, 5, 3, 4, 2, 1, 0, 3, 2, 6, 4, 5, 3, 5, 2, 2, 2, 6, 0, 2, 2, 4, 2, 5, 4, 0, 4, 4, 5, 6, 1, 4, 6, 2, 6, 1, 4, 4, 6, 1, 5, 6, 3, 5, 4, 1, 2, 5, 2, 0, 6, 4, 5],
  [0, 2, 2, 4, 1, 0, 1, 5, 3, 4, 1, 4, 4, 6, 0, 0, 5, 4, 1, 4, 2, 3, 5, 2, 4, 0, 6, 2, 4, 5, 1, 4, 2, 0, 5, 0, 3, 3, 5, 2, 1, 3, 2, 5, 5, 4, 6, 3, 1, 1, 6, 6, 1, 5, 1, 5, 4, 2, 0, 0, 6, 4, 2, 6, 0, 4, 6, 2, 3, 3, 2, 2, 3, 0, 4, 4, 3, 2, 6, 3, 4, 2, 5, 1, 3, 3, 2, 0, 5, 6, 4, 2, 3, 4, 1, 6],
  [0, 2, 1, 4, 6, 3, 0, 4, 4, 5, 6, 5, 4, 1, 2, 2, 2, 2, 3, 6, 3, 2, 4, 1, 4, 0, 1, 2, 0, 6, 5, 0, 2, 0, 5, 2, 4, 5, 4, 1, 1, 1, 3, 3, 4, 3, 1, 3, 2, 4, 1, 2, 0, 3, 6, 4, 2, 6, 5, 4, 1, 3, 0, 5, 1, 6, 1, 0, 6, 6, 2, 0, 2, 6, 3, 4, 4, 4, 0, 6, 6, 3, 6, 1, 1, 2, 3, 4, 1, 5, 2, 0, 5, 4, 4, 3],
  [0, 3, 5, 0, 0, 5, 0, 3, 3, 0, 1, 1, 2, 5, 0, 4, 2, 5, 4, 1, 0, 2, 1, 6, 6, 3, 3, 1, 5, 3, 1, 5, 0, 3, 4, 5, 5, 6, 5, 0, 2, 0, 3, 2, 4, 3, 3, 5, 6, 3, 4, 2, 5, 6, 6, 2, 4, 4, 1, 4, 3, 6, 0, 3, 5, 2, 5, 2, 4, 3, 2, 0, 2, 0, 0, 1, 5, 6, 4, 6, 3, 4, 5, 3, 3, 1, 4, 3, 2, 0, 5, 5, 0, 6, 1, 3],
  [0, 1, 3, 2, 0, 3, 5, 3, 4, 1, 4, 5, 6, 3, 3, 4, 3, 2, 2, 4, 0, 3, 3, 6, 5, 2, 5, 0, 0, 6, 3, 3, 1, 4, 6, 0, 2, 1, 2, 3, 6, 0, 1, 5, 2, 1, 1, 2, 1, 2, 2, 5, 2, 5, 5, 1, 4, 0, 1, 2, 1, 6, 3, 3, 4, 0, 5, 3, 0, 1, 5, 2, 1, 1, 4, 2, 3, 1, 4, 2, 3, 0, 3, 4, 0, 3, 0, 5, 4, 6, 4, 2, 1, 3, 3, 1],
  [0, 4, 2, 4, 5, 0, 2, 1, 1, 0, 4, 1, 5, 4, 4, 5, 3, 4, 4, 6, 5, 2, 2, 2, 0, 6, 2, 1, 3, 0, 4, 0, 5, 0, 3, 1, 1, 4, 6, 4, 5, 4, 6, 5, 6, 0, 4, 3, 4, 6, 6, 0, 5, 4, 3, 3, 2, 0, 0, 4, 2, 2, 2, 5, 2, 1, 3, 6, 1, 1, 1, 3, 5, 3, 1, 5, 4, 1, 0, 0, 6, 0, 2, 3, 1, 0, 6, 3, 1, 2, 4, 1, 4, 5, 5, 4],
  [0, 6, 0, 5, 3, 6, 4, 6, 6, 4, 6, 0, 4, 2, 5, 4, 6, 6, 6, 4, 3, 2, 2, 1, 4, 4, 0, 2, 5, 4, 0, 6, 4, 6, 1, 5, 6, 2, 4, 0, 1, 6, 4, 5, 5, 3, 4, 4, 4, 6, 2, 0, 1, 1, 5, 5, 3, 6, 4, 6, 5, 4, 0, 6, 0, 5, 6, 6, 2, 1, 4, 3, 3, 3, 2, 5, 5, 3, 4, 5, 1, 5, 5, 5, 4, 3, 1, 5, 5, 6, 0, 5, 2, 2, 4, 5],
  [0, 3, 2, 0, 4, 0, 0, 2, 6, 6, 2, 1, 6, 0, 3, 5, 1, 6, 4, 5, 4, 6, 0, 4, 4, 5, 3, 3, 3, 3, 3, 3, 5, 4, 4, 6, 4, 4, 5, 6, 3, 5, 0, 3, 2, 3, 6, 1, 5, 3, 1, 4, 0, 3, 5, 2, 2, 1, 2, 3, 6, 2, 0, 4, 1, 6, 6, 4, 2, 5, 6, 1, 4, 6, 1, 5, 4, 5, 2, 5, 1, 4, 6, 1, 3, 3, 2, 4, 6, 2, 2, 5, 3, 6, 6, 3],
  [0, 5, 0, 4, 0, 1, 4, 5, 6, 2, 0, 4, 4, 5, 3, 1, 5, 0, 0, 4, 0, 2, 4, 4, 3, 3, 1, 3, 5, 3, 4, 6, 3, 5, 2, 5, 6, 0, 3, 4, 4, 0, 4, 1, 0, 6, 4, 6, 0, 2, 6, 1, 3, 4, 1, 0, 5, 1, 6, 2, 3, 4, 2, 2, 1, 4, 3, 4, 4, 3, 3, 2, 5, 5, 4, 1, 1, 3, 0, 0, 1, 1, 4, 1, 0, 4, 3, 4, 0, 1, 1, 5, 0, 6, 6, 0],
  [0, 3, 2, 2, 1, 2, 1, 4, 5, 1, 1, 3, 2, 6, 3, 3, 2, 5, 2, 4, 1, 6, 0, 4, 3, 1, 1, 5, 2, 5, 1, 0, 0, 5, 4, 2, 4, 6, 2, 3, 1, 0, 5, 3, 5, 0, 1, 0, 0, 5, 3, 5, 3, 4, 5, 1, 6, 2, 2, 0, 1, 5, 5, 1, 5, 3, 1, 5, 1, 6, 0, 3, 6, 2, 0, 0, 2, 3, 0, 6, 5, 0, 1, 6, 5, 0, 5, 2, 5, 1, 4, 3, 2, 5, 4, 1],
  [0, 4, 0, 2, 3, 4, 5, 1, 3, 1, 2, 6, 5, 6, 5, 4, 4, 6, 0, 5, 3, 1, 2, 2, 6, 0, 1, 3, 5, 2, 1, 0, 1, 2, 3, 4, 0, 2, 0, 1, 5, 5, 6, 5, 0, 0, 4, 4, 6, 3, 1, 2, 5, 6, 5, 3, 4, 5, 6, 6, 3, 3, 3, 2, 6, 2, 3, 3, 1, 1, 0, 0, 0, 2, 6, 3, 0, 1, 5, 0, 5, 4, 0, 3, 3, 6, 1, 3, 3, 4, 1, 2, 6, 0, 4, 6],
  [0, 3, 0, 6, 4, 4, 1, 2, 5, 3, 1, 5, 6, 6, 0, 1, 1, 5, 3, 0, 3, 5, 4, 2, 3, 4, 3, 6, 0, 2, 1, 0, 3, 1, 4, 6, 4, 2, 3, 0, 6, 6, 4, 2, 0, 2, 6, 0, 5, 3, 6, 5, 1, 5, 6, 4, 2, 6, 6, 2, 0, 0, 0, 1, 3, 0, 3, 3, 2, 2, 4, 2, 0, 3, 5, 2, 4, 6, 2, 6, 4, 0, 1, 5, 2, 5, 1, 2, 6, 2, 5, 6, 6, 1, 4, 6],
  [0, 2, 0, 1, 3, 1, 0, 0, 4, 3, 2, 2, 6, 6, 2, 2, 3, 0, 2, 6, 0, 5, 3, 0, 3, 3, 6, 2, 5, 1, 5, 1, 1, 2, 5, 2, 2, 5, 3, 6, 6, 5, 1, 6, 6, 6, 6, 1, 2, 6, 4, 2, 4, 0, 5, 5, 4, 3, 4, 2, 6, 5, 4, 6, 4, 6, 0, 3, 0, 0, 0, 0, 6, 6, 2, 0, 6, 2, 0, 2, 3, 0, 5, 4, 0, 3, 5, 6, 6, 6, 0, 1, 5, 4, 4, 1],
  [0, 4, 3, 3, 6, 1, 3, 6, 2, 2, 0, 6, 2, 4, 3, 2, 5, 2, 3, 5, 6, 4, 3, 1, 0, 1, 6, 2, 2, 2, 4, 2, 3, 2, 3, 6, 1, 0, 2, 6, 1, 6, 3, 0, 0, 1, 4, 4, 6, 4, 4, 4, 3, 6, 1, 5, 5, 3, 3, 6, 3, 5, 1, 5, 6, 6, 5, 0, 4, 5, 6, 3, 3, 5, 2, 6, 3, 4, 2, 4, 6, 2, 1, 2, 0, 1, 2, 0, 0, 6, 0, 6, 0, 2, 2, 6],
  [0, 3, 0, 0, 2, 5, 1, 5, 6, 6, 6, 0, 1, 6, 2, 1, 5, 1, 1, 4, 6, 1, 5, 6, 2, 2, 4, 2, 1, 4, 4, 2, 5, 3, 4, 6, 6, 0, 3, 0, 0, 1, 2, 0, 1, 2, 4, 3, 1, 0, 6, 5, 0, 6, 4, 5, 6, 5, 5, 4, 2, 4, 5, 6, 6, 0, 5, 0, 1, 5, 3, 2, 2, 1, 3, 0, 3, 0, 5, 1, 5, 2, 3, 3, 6, 5, 2, 2, 5, 6, 1, 5, 3, 2, 2, 3],
  [0, 3, 4, 5, 3, 6, 0, 5, 6, 3, 4, 4, 0, 2, 4, 2, 6, 5, 4, 0, 0, 6, 0, 0, 2, 4, 1, 6, 5, 0, 3, 0, 0, 6, 4, 4, 2, 6, 3, 0, 6, 5, 0, 2, 5, 6, 0, 4, 4, 5, 6, 5, 3, 6, 1, 2, 4, 0, 5, 3, 1, 1, 1, 6, 2, 5, 2, 1, 3, 0, 4, 6, 6, 3, 3, 4, 6, 0, 0, 6, 6, 6, 3, 5, 5, 3, 5, 5, 1, 1, 6, 0, 4, 1, 2, 0],
  [0, 5, 4, 6, 6, 3, 4, 6, 0, 3, 5, 6, 2, 1, 6, 1, 3, 0, 0, 3, 3, 0, 6, 5, 6, 2, 1, 5, 1, 4, 0, 1, 0, 1, 2, 1, 0, 3, 0, 6, 3, 0, 3, 4, 2, 1, 5, 1, 6, 2, 0, 0, 3, 5, 5, 5, 3, 1, 4, 0, 0, 5, 2, 6, 0, 2, 4, 6, 4, 2, 4, 3, 3, 0, 4, 1, 2, 0, 4, 5, 3, 2, 5, 4, 5, 4, 3, 3, 4, 3, 0, 6, 1, 5, 0, 6],
  [0, 6, 1, 1, 4, 5, 2, 5, 1, 3, 4, 2, 4, 5, 0, 3, 0, 4, 5, 6, 2, 6, 2, 4, 5, 4, 2, 1, 0, 5, 1, 3, 5, 2, 1, 2, 0, 0, 0, 1, 6, 5, 2, 4, 0, 2, 4, 1, 5, 1, 6, 5, 1, 2, 3, 4, 3, 6, 0, 1, 5, 0, 0, 5, 0, 6, 5, 5, 5, 1, 5, 2, 5, 3, 3, 4, 1, 6, 0, 2, 3, 5, 0, 2, 5, 5, 0, 6, 0, 1, 1, 0, 1, 2, 1, 2],
  [0, 2, 5, 3, 2, 1, 5, 6, 2, 0, 2, 2, 5, 1, 3, 3, 2, 2, 5, 5, 2, 5, 4, 3, 2, 0, 5, 3, 0, 3, 2, 6, 4, 2, 5, 1, 3, 2, 2, 0, 4, 1, 2, 0, 4, 1, 5, 0, 5, 4, 4, 5, 2, 4, 0, 2, 0, 5, 1, 1, 4, 1, 3, 5, 1, 6, 5, 5, 4, 5, 0, 0, 0, 6, 1, 1, 4, 6, 5, 2, 5, 6, 4, 4, 6, 6, 5, 3, 5, 0, 5, 6, 0, 3, 2, 6],
  [0, 6, 0, 6, 5, 5, 5, 4, 3, 1, 3, 2, 5, 1, 0, 2, 5, 0, 2, 4, 3, 2, 2, 1, 3, 3, 1, 4, 0, 5, 4, 4, 2, 4, 1, 3, 2, 4, 6, 0, 4, 5, 4, 4, 2, 1, 3, 0, 2, 1, 3, 1, 6, 6, 6, 5, 4, 0, 0, 2, 2, 4, 0, 5, 0, 4, 2, 0, 0, 6, 3, 2, 1, 1, 1, 4, 4, 5, 0, 1, 0, 4, 2, 0, 4, 5, 5, 3, 6, 6, 3, 1, 1, 4, 2, 4],
  [0, 1, 0, 6, 4, 0, 2, 0, 2, 6, 2, 4, 3, 1, 1, 1, 1, 6, 2, 1, 0, 2, 1, 1, 3, 2, 2, 3, 4, 1, 4, 2, 6, 0, 6, 6, 0, 1, 5, 2, 3, 5, 2, 0, 0, 2, 5, 1, 4, 5, 0, 2, 5, 4, 3, 4, 4, 6, 4, 4, 0, 1, 0, 0, 0, 4, 0, 6, 4, 4, 3, 0, 4, 4, 1, 5, 0, 5, 6, 5, 0, 2, 1, 4, 6, 0, 1, 4, 2, 3, 0, 5, 1, 0, 2, 0],
  [0, 1, 6, 2, 3, 2, 0, 0, 4, 0, 3, 1, 3, 1, 6, 5, 2, 6, 3, 2, 4, 4, 6, 1, 2, 0, 1, 1, 2, 4, 6, 3, 5, 0, 6, 6, 3, 4, 5, 4, 5, 2, 2, 1, 6, 6, 2, 0, 6, 5, 5, 6, 4, 2, 5, 4, 5, 6, 4, 3, 6, 2, 0, 3, 2, 4, 1, 0, 1, 3, 0, 0, 2, 1, 1, 6, 6, 0, 6, 0, 2, 4, 5, 2, 2, 1, 4, 5, 4, 1, 2, 4, 4, 0, 4, 4],
  [0, 3, 3, 5, 4, 2, 6, 2, 1, 0, 6, 0, 3, 3, 1, 0, 0, 1, 5, 4, 3, 6, 1, 1, 1, 4, 5, 4, 0, 2, 6, 1, 4, 6, 4, 2, 3, 6, 2, 4, 6, 6, 1, 5, 6, 5, 4, 5, 0, 5, 3, 3, 3, 3, 5, 3, 4, 1, 6, 6, 4, 4, 6, 5, 1, 4, 2, 0, 0, 2, 3, 0, 0, 4, 2, 6, 1, 2, 1, 6, 4, 1, 6, 5, 3, 6, 5, 0, 6, 2, 0, 6, 1, 5, 2, 4],
  [0, 1, 3, 4, 1, 3, 0, 0, 4, 6, 0, 5, 4, 5, 6, 5, 4, 1, 0, 4, 1, 4, 3, 5, 0, 5, 5, 5, 3, 6, 3, 2, 6, 0, 6, 0, 1, 1, 5, 3, 0, 6, 4, 5, 4, 5, 6, 1, 3, 6, 6, 6, 4, 5, 2, 1, 5, 1, 0, 5, 1, 2, 3, 2, 2, 6, 4, 0, 6, 5, 6, 3, 2, 2, 5, 0, 1, 5, 4, 3, 4, 6, 6, 5, 6, 3, 0, 5, 0, 6, 3, 6, 1, 2, 6, 0],
  [0, 3, 1, 1, 5, 6, 4, 5, 3, 5, 0, 5, 3, 1, 1, 3, 4, 1, 2, 5, 3, 3, 1, 4, 4, 3, 0, 2, 3, 0, 4, 6, 0, 2, 4, 3, 5, 4, 1, 3, 2, 6, 0, 3, 6, 4, 0, 4, 3, 2, 3, 5, 6, 3, 1, 0, 4, 4, 3, 0, 0, 0, 6, 0, 4, 6, 6, 2, 2, 1, 4, 4, 3, 1, 2, 1, 0, 6, 3, 0, 3, 3, 4, 6, 2, 0, 3, 6, 2, 2, 5, 0, 2, 0, 3, 0],
  [0, 0, 3, 5, 1, 6, 1, 0, 6, 3, 6, 2, 6, 1, 0, 4, 2, 0, 1, 0, 4, 1, 3, 0, 5, 2, 0, 6, 6, 5, 0, 0, 6, 5, 0, 5, 5, 4, 6, 6, 1, 3, 2, 2, 6, 2, 4, 2, 6, 1, 4, 3, 6, 4, 6, 5, 2, 0, 1, 3, 0, 4, 5, 0, 6, 6, 2, 1, 0, 5, 3, 3, 0, 0, 6, 0, 5, 6, 5, 1, 2, 5, 6, 2, 6, 6, 0, 0, 2, 0, 3, 3, 3, 2, 2, 5],
  [0, 1, 0, 2, 3, 4, 1, 4, 6, 3, 4, 3, 4, 3, 1, 5, 1, 1, 0, 6, 5, 6, 3, 3, 6, 3, 3, 3, 4, 2, 2, 5, 5, 4, 6, 3, 3, 4, 3, 2, 6, 1, 4, 0, 4, 6, 5, 2, 1, 2, 3, 1, 4, 5, 5, 5, 4, 2, 2, 3, 3, 0, 4, 5, 6, 4, 5, 4, 6, 3, 0, 5, 4, 3, 4, 3, 0, 4, 2, 2, 2, 2, 5, 6, 0, 3, 3, 1, 0, 3, 0, 3, 5, 2, 1, 5],
  [0, 5, 5, 4, 2, 4, 1, 1, 0, 3, 3, 0, 1, 2, 2, 2, 5, 4, 2, 2, 6, 3, 2, 2, 3, 1, 3, 3, 5, 2, 6, 6, 5, 0, 2, 1, 3, 3, 3, 6, 3, 5, 5, 1, 0, 6, 0, 6, 2, 0, 3, 1, 4, 4, 5, 5, 2, 0, 2, 3, 4, 5, 4, 1, 5, 4, 4, 4, 5, 6, 4, 5, 4, 2, 3, 5, 3, 4, 0, 4, 2, 6, 5, 3, 1, 3, 3, 5, 5, 2, 0, 3, 1, 4, 4, 1],
  [0, 0, 0, 2, 5, 0, 1, 5, 6, 4, 3, 1, 0, 0, 4, 0, 4, 1, 0, 1, 0, 2, 5, 4, 6, 3, 6, 6, 6, 0, 2, 6, 1, 3, 0, 4, 4, 3, 0, 4, 2, 1, 2, 0, 1, 1, 2, 3, 0, 5, 1, 5, 0, 5, 3, 4, 3, 2, 4, 3, 6, 5, 3, 5, 5, 4, 3, 6, 3, 0, 1, 4, 3, 6, 3, 5, 0, 5, 3, 0, 2, 6, 0, 3, 4, 3, 3, 4, 6, 5, 1, 1, 3, 2, 4, 2],
  [0, 0, 1, 5, 2, 2, 5, 6, 6, 3, 4, 5, 6, 6, 0, 5, 1, 4, 5, 1, 1, 4, 4, 1, 6, 2, 0, 6, 0, 2, 6, 0, 4, 4, 0, 1, 3, 2, 3, 3, 3, 2, 4, 6, 4, 5, 2, 1, 2, 0, 6, 0, 1, 1, 1, 4, 0, 1, 6, 0, 4, 4, 6, 5, 5, 0, 6, 1, 0, 0, 5, 3, 6, 5, 5, 6, 2, 3, 5, 4, 1, 4, 5, 0, 0, 5, 6, 5, 5, 1, 2, 5, 6, 4, 6, 4],
  [0, 1, 3, 4, 3, 6, 0, 2, 6, 1, 5, 3, 5, 0, 6, 3, 5, 6, 6, 4, 4, 5, 0, 3, 6, 5, 0, 0, 4, 3, 2, 6, 1, 1, 6, 6, 6, 3, 0, 6, 1, 0, 5, 6, 4, 3, 4, 2, 6, 3, 1, 0, 3, 2, 6, 5, 4, 3, 5, 2, 6, 4, 2, 1, 5, 5, 0, 1, 0, 4, 3, 2, 0, 6, 3, 4, 0, 6, 2, 4, 5, 5, 4, 3, 0, 4, 5, 6, 3, 0, 2, 1, 0, 1, 1, 4],
  [0, 3, 0, 0, 0, 2, 6, 3, 5, 1, 4, 4, 3, 4, 3, 1, 0, 0, 0, 0, 0, 4, 5, 1, 0, 3, 4, 2, 3, 1, 3, 3, 4, 2, 4, 2, 3, 0, 6, 0, 4, 2, 6, 1, 1, 5, 6, 0, 5, 0, 1, 4, 1, 1, 3, 3, 4, 5, 2, 5, 4, 3, 0, 4, 0, 4, 0, 6, 0, 4, 2, 2, 3, 0, 2, 6, 2, 2, 0, 1, 0, 0, 3, 2, 0, 2, 3, 0, 2, 0, 1, 0, 0, 0, 3, 1],
  [0, 5, 6, 5, 4, 6, 4, 6, 4, 1, 6, 5, 2, 0, 1, 5, 3, 6, 1, 0, 1, 4, 6, 1, 1, 4, 3, 1, 5, 3, 2, 6, 6, 4, 2, 0, 0, 2, 3, 0, 0, 5, 4, 6, 1, 0, 2, 1, 3, 6, 5, 6, 0, 4, 4, 1, 0, 6, 0, 0, 4, 2, 0, 1, 2, 5, 0, 4, 0, 4, 5, 6, 0, 1, 4, 2, 4, 5, 6, 6, 1, 4, 5, 2, 4, 3, 2, 0, 0, 4, 4, 5, 2, 2, 5, 3],
  [0, 0, 6, 2, 0, 4, 0, 5, 6, 0, 5, 3, 5, 0, 6, 0, 1, 4, 3, 2, 0, 2, 0, 6, 1, 4, 2, 0, 6, 5, 0, 1, 0, 0, 0, 1, 2, 1, 0, 2, 5, 4, 5, 0, 4, 5, 3, 2, 0, 1, 5, 5, 0, 4, 6, 3, 6, 5, 4, 1, 0, 5, 4, 5, 3, 1, 3, 0, 5, 4, 3, 5, 0, 6, 6, 3, 4, 5, 2, 1, 5, 1, 0, 0, 2, 0, 0, 4, 5, 3, 6, 4, 6, 1, 0, 2],
  [0, 2, 1, 0, 4, 6, 6, 4, 3, 5, 2, 2, 4, 0, 3, 6, 2, 1, 1, 3, 5, 1, 3, 3, 3, 0, 4, 0, 5, 3, 4, 5, 4, 3, 5, 4, 3, 3, 5, 1, 5, 3, 3, 5, 6, 4, 4, 3, 1, 3, 4, 0, 5, 1, 4, 1, 5, 3, 6, 2, 3, 5, 6, 1, 1, 5, 5, 6, 3, 1, 5, 5, 4, 4, 6, 4, 6, 6, 0, 4, 5, 1, 0, 6, 0, 0, 0, 0, 4, 0, 6, 0, 3, 4, 5, 5],
  [0, 1, 5, 2, 3, 6, 0, 6, 2, 0, 5, 3, 3, 0, 5, 2, 5, 3, 5, 3, 4, 2, 2, 3, 3, 3, 0, 3, 6, 6, 4, 5, 4, 2, 6, 6, 2, 5, 4, 3, 2, 1, 4, 3, 1, 4, 1, 1, 1, 0, 0, 2, 1, 4, 0, 5, 1, 3, 6, 1, 1, 3, 2, 4, 0, 2, 3, 0, 0, 1, 4, 5, 4, 6, 2, 5, 5, 2, 1, 0, 4, 5, 2, 0, 1, 2, 3, 3, 0, 1, 5, 1, 2, 3, 0, 4],
  [0, 1, 6, 3, 6, 4, 6, 6, 5, 2, 2, 0, 2, 1, 5, 0, 4, 0, 4, 2, 1, 0, 4, 4, 5, 0, 5, 4, 2, 5, 2, 3, 3, 1, 6, 0, 4, 1, 6, 4, 1, 1, 5, 6, 3, 1, 4, 1, 1, 6, 4, 2, 4, 5, 1, 2, 5, 3, 5, 6, 1, 6, 0, 4, 0, 2, 4, 2, 4, 4, 1, 2, 5, 3, 6, 4, 6, 5, 2, 4, 0, 5, 0, 2, 1, 0, 0, 3, 4, 3, 5, 5, 2, 0, 2, 0],
  [0, 1, 5, 4, 3, 6, 4, 0, 1, 3, 5, 2, 6, 6, 6, 2, 2, 3, 4, 3, 5, 2, 5, 0, 3, 2, 4, 6, 2, 1, 6, 0, 4, 4, 6, 5, 4, 4, 3, 0, 1, 1, 0, 2, 6, 5, 3, 0, 6, 6, 3, 5, 0, 4, 0, 0, 6, 1, 0, 6, 0, 3, 3, 3, 1, 3, 2, 5, 1, 3, 1, 6, 1, 2, 2, 2, 6, 5, 2, 5, 4, 0, 6, 6, 0, 3, 0, 6, 1, 6, 2, 5, 1, 3, 4, 5]
]

private def H0_inv_cols : List (List ℕ) := H0_inv_cols_0 ++ H0_inv_cols_1

-- A_hat = [[5, 3, 2, 3, 4, 4], [6, 3, 5, 0, 5, 0], [4, 0, 1, 6, 6, 5], [4, 1, 6, 3, 6, 3], [0, 0, 3, 1, 1, 2], [5, 3, 4, 0, 6, 0]]
-- A_hat_inv = [[3, 4, 1, 5, 5, 3], [6, 3, 0, 3, 1, 2], [4, 3, 1, 2, 4, 4], [5, 6, 2, 2, 3, 0], [0, 6, 2, 0, 2, 1], [2, 0, 0, 3, 6, 4]]


set_option maxRecDepth 4000 in private lemma check_rsVTab0 : (List.range 96).map (fun k => rsVCoeffNat 0 k % 7) = rsVTabMod7.getD 0 [] := rfl
set_option maxRecDepth 8000 in private lemma check_rsVTab1 : (List.range 96).map (fun k => rsVCoeffNat 1 k % 7) = rsVTabMod7.getD 1 [] := rfl
set_option maxRecDepth 8000 in private lemma check_rsVTab2 : (List.range 96).map (fun k => rsVCoeffNat 2 k % 7) = rsVTabMod7.getD 2 [] := rfl
set_option maxRecDepth 8000 in private lemma check_rsVTab3 : (List.range 96).map (fun k => rsVCoeffNat 3 k % 7) = rsVTabMod7.getD 3 [] := rfl
set_option maxRecDepth 8000 in private lemma check_rsVTab4 : (List.range 96).map (fun k => rsVCoeffNat 4 k % 7) = rsVTabMod7.getD 4 [] := rfl
set_option maxRecDepth 8000 in private lemma check_rsVTab5 : (List.range 96).map (fun k => rsVCoeffNat 5 k % 7) = rsVTabMod7.getD 5 [] := rfl

private lemma list_getD_eq_of_map_range {n : ℕ} {f : ℕ → ℕ} {l : List ℕ}
    (h : (List.range n).map f = l) {k : ℕ} (hk : k < n) :
    f k = l.getD k 0 := by
  rw [← h]; simp [List.getD_eq_getElem?_getD, hk]

private lemma rsVTabMod7_spec (i : Fin 6) {k : ℕ} (hk : k < 96) :
    rsVCoeffNat i.1 k % 7 = (rsVTabMod7.getD i.1 []).getD k 0 := by
  fin_cases i
  · exact list_getD_eq_of_map_range check_rsVTab0 hk
  · exact list_getD_eq_of_map_range check_rsVTab1 hk
  · exact list_getD_eq_of_map_range check_rsVTab2 hk
  · exact list_getD_eq_of_map_range check_rsVTab3 hk
  · exact list_getD_eq_of_map_range check_rsVTab4 hk
  · exact list_getD_eq_of_map_range check_rsVTab5 hk

private def H_mat : Matrix (Fin 96) (Fin 102) ℤ :=
  fun r c => if c.1 % 17 ≤ r.1 then (rsVCoeffNat (c.1 / 17) (r.1 - c.1 % 17) : ℤ) else 0

private def H0_mat : Matrix (Fin 96) (Fin 96) ℤ := fun r c => H_mat r ⟨c.1, by omega⟩
private def H1_mat : Matrix (Fin 96) (Fin 6) ℤ := fun r j => H_mat r ⟨96 + j.1, by omega⟩

private noncomputable def w_vec (j : Fin 6) : Fin 102 → ℤ :=
  fun c =>
    if hc : c.1 < 96 then
      -(H0_mat.adjugate *ᵥ (fun r => H1_mat r j)) ⟨c.1, hc⟩
    else if c.1 - 96 = j.1 then
      H0_mat.det
    else 0

private lemma cramer_nullspace_zero {B : ℕ}
    (H0 : Matrix (Fin B) (Fin B) ℤ) (H1 : Matrix (Fin B) (Fin 6) ℤ) (j : Fin 6) (r : Fin B) :
    (∑ c : Fin B, H0 r c * (-(H0.adjugate *ᵥ fun r' => H1 r' j) c)) +
      H1 r j * H0.det = 0 := by
  have h2 : (H0 *ᵥ (H0.adjugate *ᵥ fun r' => H1 r' j)) r = H0.det * H1 r j := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
  have hleft : ∑ c : Fin B, H0 r c * (-(H0.adjugate *ᵥ fun r' => H1 r' j) c) = -(H0.det * H1 r j) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg h2
  rw [hleft]; ring

private lemma H_mat_mulVec_w_vec (j : Fin 6) : H_mat *ᵥ w_vec j = 0 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hsplit : ∑ c : Fin 102, H_mat r c * w_vec j c =
      (∑ c : Fin 96, H0_mat r c * (-(H0_mat.adjugate *ᵥ fun r' => H1_mat r' j) c)) +
      (∑ k : Fin 6, H1_mat r k * (if k.1 = j.1 then H0_mat.det else 0)) := by
    have h := Fin.sum_univ_add (f := fun c : Fin (96 + 6) => H_mat r c * w_vec j c)
    refine h.trans (congrArg₂ (· + ·) ?_ ?_)
    · refine Finset.sum_congr rfl fun c _ => ?_
      have hH : H_mat r (Fin.castAdd 6 c) = H0_mat r c := rfl
      have hw : w_vec j (Fin.castAdd 6 c) = -(H0_mat.adjugate *ᵥ fun r' => H1_mat r' j) c := by
        unfold w_vec; simp [c.2]
      rw [hH, hw]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hH : H_mat r (Fin.natAdd 96 k) = H1_mat r k := rfl
      have hw : w_vec j (Fin.natAdd 96 k) = if k.1 = j.1 then H0_mat.det else 0 := by
        unfold w_vec
        have hnot : ¬ (Fin.natAdd 96 k).1 < 96 := by simp [Fin.natAdd]
        simp only [hnot, ↓reduceDIte]
        have hsub : (Fin.natAdd 96 k).1 - 96 = k.1 := by simp [Fin.natAdd]
        rw [hsub]
      rw [hH, hw]
  rw [hsplit]
  have hright : ∑ k : Fin 6, H1_mat r k * (if k.1 = j.1 then H0_mat.det else 0) = H1_mat r j * H0_mat.det := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne; have hne' : k.1 ≠ j.1 := fun h => hne (Fin.ext h); simp [hne']
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hright]
  exact cramer_nullspace_zero H0_mat H1_mat j r

private noncomputable def A_poly : Matrix (Fin 6) (Fin 6) (Polynomial ℤ) :=
  fun j i => ∑ e : Fin 17, Polynomial.C (w_vec j ⟨i.1 * 17 + e.1, by omega⟩) * Polynomial.X ^ e.1

private lemma A_poly_deg_le (j i : Fin 6) : (A_poly j i).natDegree ≤ 16 := by
  unfold A_poly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ => ?_
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)

private lemma A_poly_mulVec_VPoly_coeff_zero {M : ℕ} (hM : 96 ≤ M) (j : Fin 6) {k : ℕ} (hk : k < 96) :
    ((A_poly *ᵥ VPoly M) j).coeff k = 0 := by
  have hzero := congrFun (H_mat_mulVec_w_vec j) ⟨k, hk⟩
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hzero ⊢
  change Polynomial.lcoeff ℤ k (∑ i : Fin 6, A_poly j i * VPoly M i) = 0
  rw [map_sum]
  have hlhs : ∑ i : Fin 6, Polynomial.lcoeff ℤ k (A_poly j i * VPoly M i) =
      ∑ i : Fin 6, ∑ e : Fin 17,
        (if e.1 ≤ k then (rsVCoeffNat i.1 (k - e.1) : ℤ) else 0) *
          w_vec j ⟨i.1 * 17 + e.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold A_poly
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Polynomial.lcoeff_apply]
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with he
    · rw [VPoly_coeff_eq hM (by omega)]; ring
    · simp
  rw [hlhs]
  refine Eq.trans ?_ hzero
  let e_iso : Fin 6 × Fin 17 ≃ Fin 102 :=
    { toFun := fun p => ⟨p.1.1 * 17 + p.2.1, by omega⟩
      invFun := fun c => (⟨c.1 / 17, by omega⟩, ⟨c.1 % 17, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨a, b⟩ => by ext <;> dsimp <;> [exact (by omega); exact (by omega)]
      right_inv := fun c => by ext; dsimp; omega }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e_iso]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases p with ⟨i, e⟩
  dsimp only [e_iso, Equiv.coe_fn_mk, H_mat]
  have hmod : (i.1 * 17 + e.1) % 17 = e.1 := by omega
  have hdiv : (i.1 * 17 + e.1) / 17 = i.1 := by omega
  rw [hmod, hdiv]

/-! ### Pure kernel `ZMod 7` verification of `H0 * H0_inv = I_96` and `A_hat * A_hat_inv = I_6` -/

private def dotMod7Acc : ℕ → List ℕ → List ℕ → ℕ
  | acc, [], _ => acc % 7
  | acc, _, [] => acc % 7
  | acc, a :: as, b :: bs => dotMod7Acc (acc + a * b) as bs

private lemma dotMod7Acc_eq_sum : ∀ (n : ℕ) (l1 l2 : List ℕ) (acc : ℕ),
    l1.length = n → l2.length = n →
    ((dotMod7Acc acc l1 l2 : ℕ) : ZMod 7) =
      (acc : ZMod 7) + ∑ k : Fin n, ((l1.getD k.1 0 : ℕ) : ZMod 7) * ((l2.getD k.1 0 : ℕ) : ZMod 7) := by
  intro n
  induction n with
  | zero => intro l1 l2 acc h1 h2; cases l1 <;> cases l2 <;> simp_all [dotMod7Acc, ZMod.natCast_mod]
  | succ n ih =>
    intro l1 l2 acc h1 h2
    cases l1 with
    | nil => simp at h1
    | cons a as =>
      cases l2 with
      | nil => simp at h2
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at h1 h2
        simp only [dotMod7Acc]
        rw [ih as bs (acc + a * b) h1 h2, Nat.cast_add, Nat.cast_mul, Fin.sum_univ_succ]
        simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ]
        ring

private def H_entryNat (r c : ℕ) : ℕ :=
  if c % 17 ≤ r then (rsVTabMod7.getD (c / 17) []).getD (r - c % 17) 0 else 0

private def H0_row (r : ℕ) : List ℕ :=
  (List.range 96).map (fun c => H_entryNat r c)

private def H0_rows : List (List ℕ) :=
  (List.range 96).map H0_row

private def checkColIdGo (j : ℕ) (col : List ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, r :: rs =>
    (dotMod7Acc 0 r col == (if i == j then 1 else 0)) && checkColIdGo j col (i + 1) rs

private def checkColId (j : ℕ) (col : List ℕ) : Bool :=
  checkColIdGo j col 0 H0_rows

private def checkColRangeGo (lo hi : ℕ) (rows : List (List ℕ)) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | j, c :: cs =>
    (if lo ≤ j && j < hi then checkColIdGo j c 0 rows else true) &&
      checkColRangeGo lo hi rows (j + 1) cs

private def checkColRange (lo hi : ℕ) : Bool :=
  checkColRangeGo lo hi H0_rows 0 H0_inv_cols

set_option maxRecDepth 4000 in
private lemma checkH0_inv_len :
    H0_inv_cols.length = 96 ∧ H0_inv_cols.all (fun c => c.length == 96) = true :=
  ⟨rfl, rfl⟩

set_option maxRecDepth 4000 in private lemma checkH0_c0 : checkColRange 0 8 = true := rfl
set_option maxRecDepth 4000 in private lemma checkH0_c1 : checkColRange 8 16 = true := rfl
set_option maxRecDepth 4000 in private lemma checkH0_c2 : checkColRange 16 24 = true := rfl
set_option maxRecDepth 4000 in private lemma checkH0_c3 : checkColRange 24 32 = true := rfl
set_option maxRecDepth 4000 in private lemma checkH0_c4 : checkColRange 32 40 = true := rfl
set_option maxRecDepth 4000 in private lemma checkH0_c5 : checkColRange 40 48 = true := rfl
set_option maxRecDepth 4000 in private lemma checkH0_c6 : checkColRange 48 56 = true := rfl
set_option maxRecDepth 4000 in private lemma checkH0_c7 : checkColRange 56 64 = true := rfl
set_option maxRecDepth 4000 in private lemma checkH0_c8 : checkColRange 64 72 = true := rfl
set_option maxRecDepth 4000 in private lemma checkH0_c9 : checkColRange 72 80 = true := rfl
set_option maxRecDepth 4000 in private lemma checkH0_c10 : checkColRange 80 88 = true := rfl
set_option maxRecDepth 4000 in private lemma checkH0_c11 : checkColRange 88 96 = true := rfl

private lemma checkColRange_spec {lo hi : ℕ} (h : checkColRange lo hi = true)
    (j : Fin 96) (hlo : lo ≤ j.1) (hhi : j.1 < hi) :
    checkColId j.1 (H0_inv_cols.getD j.1 []) = true := by
  have hgo : ∀ (start : ℕ) (cols : List (List ℕ)),
      checkColRangeGo lo hi H0_rows start cols = true →
      ∀ (k : ℕ), k < cols.length → lo ≤ start + k → start + k < hi →
        checkColId (start + k) (cols.getD k []) = true := by
    intro start cols
    induction cols generalizing start with
    | nil => intro _ k hk; simp at hk
    | cons c cs ih =>
      intro hcons k hk hlo' hhi'
      simp only [checkColRangeGo, Bool.and_eq_true] at hcons
      cases k with
      | zero =>
        have hcond : (decide (lo ≤ start) && decide (start < hi)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        simpa [checkColId, List.getD_cons_zero, hcond] using hcons.1
      | succ k' =>
        have hk' : k' < cs.length := by simp at hk; omega
        have hres := ih (start + 1) hcons.2 k' hk' (by omega) (by omega)
        simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using hres
  have hj : j.1 < H0_inv_cols.length := by rw [checkH0_inv_len.1]; exact j.2
  simpa using hgo 0 H0_inv_cols h j.1 hj (by omega) (by omega)

private lemma checkColId_spec {j : ℕ} {col : List ℕ} (h : checkColId j col = true) (i : Fin 96) :
    dotMod7Acc 0 (H0_row i.1) col = if i.1 = j then 1 else 0 := by
  have hgo : ∀ (start : ℕ) (rows : List (List ℕ)),
      checkColIdGo j col start rows = true →
      ∀ (k : ℕ), k < rows.length →
        dotMod7Acc 0 (rows.getD k []) col = if start + k = j then 1 else 0 := by
    intro start rows
    induction rows generalizing start with
    | nil => intro _ k hk; simp at hk
    | cons r rs ih =>
      intro hcons k hk
      simp only [checkColIdGo, Bool.and_eq_true, beq_iff_eq] at hcons
      cases k with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        by_cases hs : start = j
        · simp [hs] at hcons ⊢; exact hcons.1
        · simp [hs] at hcons ⊢; exact hcons.1
      | succ k' =>
        have hk' : k' < rs.length := by simp at hk; omega
        have hres := ih (start + 1) hcons.2 k' hk'
        simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using hres
  have hlen : H0_rows.length = 96 := by simp [H0_rows]
  have hres := hgo 0 H0_rows h i.1 (by omega)
  have hrow : H0_rows.getD i.1 [] = H0_row i.1 := by
    unfold H0_rows; simp [List.getD_eq_getElem?_getD, i.2]
  rw [hrow] at hres
  simpa using hres

private def H0_mod7 : Matrix (Fin 96) (Fin 96) (ZMod 7) := H0_mat.map (Int.castRingHom (ZMod 7))
private def H1_mod7 : Matrix (Fin 96) (Fin 6) (ZMod 7) := H1_mat.map (Int.castRingHom (ZMod 7))
private def H0_inv_mod7 : Matrix (Fin 96) (Fin 96) (ZMod 7) :=
  fun r c => (((H0_inv_cols.getD c.1 []).getD r.1 0 : ℕ) : ZMod 7)

private lemma H0_mod7_eq_rows (i k : Fin 96) :
    H0_mod7 i k = (((H0_row i.1).getD k.1 0 : ℕ) : ZMod 7) := by
  have hent : (H0_row i.1).getD k.1 0 = H_entryNat i.1 k.1 := by
    unfold H0_row; simp [List.getD_eq_getElem?_getD, k.2]
  rw [hent]
  dsimp only [H0_mod7, Matrix.map_apply, H0_mat, H_mat, Int.coe_castRingHom]
  unfold H_entryNat
  split_ifs with hd
  · rw [Int.cast_natCast, ← ZMod.natCast_mod (rsVCoeffNat _ _), rsVTabMod7_spec ⟨k.1 / 17, by omega⟩ (by omega)]
  · simp

private lemma H0_mod7_mul_inv : H0_mod7 * H0_inv_mod7 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcol_id : checkColId j.1 (H0_inv_cols.getD j.1 []) = true := by
    by_cases h0 : j.1 < 8; · exact checkColRange_spec checkH0_c0 j (by omega) h0
    by_cases h1 : j.1 < 16; · exact checkColRange_spec checkH0_c1 j (by omega) h1
    by_cases h2 : j.1 < 24; · exact checkColRange_spec checkH0_c2 j (by omega) h2
    by_cases h3 : j.1 < 32; · exact checkColRange_spec checkH0_c3 j (by omega) h3
    by_cases h4 : j.1 < 40; · exact checkColRange_spec checkH0_c4 j (by omega) h4
    by_cases h5 : j.1 < 48; · exact checkColRange_spec checkH0_c5 j (by omega) h5
    by_cases h6 : j.1 < 56; · exact checkColRange_spec checkH0_c6 j (by omega) h6
    by_cases h7 : j.1 < 64; · exact checkColRange_spec checkH0_c7 j (by omega) h7
    by_cases h8 : j.1 < 72; · exact checkColRange_spec checkH0_c8 j (by omega) h8
    by_cases h9 : j.1 < 80; · exact checkColRange_spec checkH0_c9 j (by omega) h9
    by_cases h10 : j.1 < 88; · exact checkColRange_spec checkH0_c10 j (by omega) h10
    exact checkColRange_spec checkH0_c11 j (by omega) j.2
  have hrow_len : (H0_row i.1).length = 96 := by simp [H0_row]
  have hcol_len : (H0_inv_cols.getD j.1 []).length = 96 := by
    have hall := List.all_eq_true.mp checkH0_inv_len.2
    have hj : j.1 < H0_inv_cols.length := by rw [checkH0_inv_len.1]; exact j.2
    have hmem : H0_inv_cols.getD j.1 [] ∈ H0_inv_cols := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    simpa using hall _ hmem
  have hdot := dotMod7Acc_eq_sum 96 (H0_row i.1) (H0_inv_cols.getD j.1 []) 0 hrow_len hcol_len
  have hspec := checkColId_spec hcol_id i
  have hsum_eq : ∑ k : Fin 96, H0_mod7 i k * H0_inv_mod7 k j =
      ((dotMod7Acc 0 (H0_row i.1) (H0_inv_cols.getD j.1 []) : ℕ) : ZMod 7) := by
    rw [hdot, Nat.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [H0_mod7_eq_rows i k]; rfl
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

private def wHat_cols : List (List ℕ) := [
  [0,0,2,1,2,2,0,3,6,4,4,0,5,5,3,0,3,3,6,2,6,1,3,1,0,6,5,1,1,5,5,0,5,1,0,5,5,0,4,3,3,4,5,4,4,6,4,6,3,5,3,5,0,5,1,2,4,0,5,5,0,2,2,4,2,6,0,1,5,2,4,4,5,1,1,4,0,4,2,0,2,0,5,6,0,0,3,1,5,2,1,5,4,5,5,1],
  [0,5,1,6,2,0,5,5,1,0,1,3,4,1,3,0,4,2,6,1,3,6,4,6,1,2,5,6,6,3,1,0,4,0,2,5,1,4,0,4,5,3,6,6,3,6,5,6,3,4,6,3,2,4,0,3,6,5,1,2,5,6,1,4,1,3,5,0,3,4,5,6,1,6,3,2,5,2,0,6,1,4,1,6,5,3,2,3,6,3,3,2,0,3,6,3],
  [0,4,3,3,0,1,1,1,3,1,1,4,5,6,3,2,5,3,6,3,4,4,3,3,0,4,5,1,0,4,2,6,5,6,3,0,5,0,3,2,0,4,3,1,6,3,4,2,4,6,4,4,3,2,5,0,0,0,6,5,1,4,3,6,1,3,2,3,4,0,4,5,1,2,6,1,3,5,2,4,5,4,3,3,5,0,3,4,2,5,6,0,5,6,0,1],
  [0,2,0,3,3,5,1,4,2,2,0,1,2,6,3,0,3,1,0,6,6,6,1,2,5,6,2,4,0,2,6,1,5,2,5,3,0,4,3,1,1,4,5,3,1,5,2,5,2,0,6,0,5,4,4,1,1,5,0,5,2,4,6,6,5,2,1,1,1,0,6,1,0,5,1,3,4,3,1,4,5,5,2,3,1,2,3,4,6,1,3,1,5,1,1,1],
  [0,5,4,4,4,4,3,3,1,6,2,1,1,2,3,0,0,2,3,4,3,2,0,2,1,0,0,0,4,2,4,3,4,0,2,1,6,2,3,5,0,6,5,6,3,0,5,4,4,4,5,0,1,0,2,2,6,5,2,2,3,4,5,4,6,0,2,4,6,4,1,1,1,4,3,1,1,4,5,2,0,0,1,3,5,4,4,4,4,4,4,2,2,2,0,4],
  [0,2,1,2,4,5,5,0,3,5,4,1,6,3,3,6,4,0,6,5,0,4,3,5,6,0,6,2,1,4,5,6,2,3,5,4,2,0,6,6,4,4,2,0,5,4,6,5,3,2,2,5,4,2,3,4,2,1,3,6,4,0,4,1,0,4,4,0,6,2,5,4,4,6,5,4,5,1,1,5,3,0,4,1,2,0,0,0,2,2,3,5,6,6,1,4]
]

private def H1_col (j : ℕ) : List ℕ :=
  (List.range 96).map (fun r => H_entryNat r (96 + j))

private def checkWHatColGo (wcol : List ℕ) : List ℕ → List (List ℕ) → Bool
  | [], _ => true
  | _, [] => true
  | h1 :: h1s, r :: rs =>
    ((dotMod7Acc 0 r wcol + h1) % 7 == 0) && checkWHatColGo wcol h1s rs

private def checkWHatAllGo (rows : List (List ℕ)) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | j, wc :: wcs =>
    checkWHatColGo wc (H1_col j) rows && checkWHatAllGo rows (j + 1) wcs

set_option maxRecDepth 4000 in
private lemma checkWHat_len :
    wHat_cols.length = 6 ∧ wHat_cols.all (fun c => c.length == 96) = true :=
  ⟨rfl, rfl⟩

set_option maxRecDepth 4000 in
private lemma checkWHat_all : checkWHatAllGo H0_rows 0 wHat_cols = true := rfl

private def wHatEntryNat (j c : ℕ) : ℕ :=
  if c < 96 then (wHat_cols.getD j []).getD c 0
  else if c - 96 = j then 1 else 0

private def AHatEntryNat (j i : ℕ) : ℕ :=
  ((List.range 17).foldl (fun acc e => acc + wHatEntryNat j (i * 17 + e) * pow2Mod7 e) 0) % 7

private def A_hat_nat_mat : Matrix (Fin 6) (Fin 6) (ZMod 7) :=
  !![5, 3, 2, 3, 4, 4;
     6, 3, 5, 0, 5, 0;
     4, 0, 1, 6, 6, 5;
     4, 1, 6, 3, 6, 3;
     0, 0, 3, 1, 1, 2;
     5, 3, 4, 0, 6, 0]

private def A_hat_inv_mod7 : Matrix (Fin 6) (Fin 6) (ZMod 7) :=
  !![3, 4, 1, 5, 5, 3;
     6, 3, 0, 3, 1, 2;
     4, 3, 1, 2, 4, 4;
     5, 6, 2, 2, 3, 0;
     0, 6, 2, 0, 2, 1;
     2, 0, 0, 3, 6, 4]

private lemma A_hat_nat_mul_inv : A_hat_nat_mat * A_hat_inv_mod7 = 1 := by decide

private lemma check_AHat_row0 : (List.range 6).map (AHatEntryNat 0) = [5, 3, 2, 3, 4, 4] := rfl
private lemma check_AHat_row1 : (List.range 6).map (AHatEntryNat 1) = [6, 3, 5, 0, 5, 0] := rfl
private lemma check_AHat_row2 : (List.range 6).map (AHatEntryNat 2) = [4, 0, 1, 6, 6, 5] := rfl
private lemma check_AHat_row3 : (List.range 6).map (AHatEntryNat 3) = [4, 1, 6, 3, 6, 3] := rfl
private lemma check_AHat_row4 : (List.range 6).map (AHatEntryNat 4) = [0, 0, 3, 1, 1, 2] := rfl
private lemma check_AHat_row5 : (List.range 6).map (AHatEntryNat 5) = [5, 3, 4, 0, 6, 0] := rfl

private lemma checkWHat_spec (j : Fin 6) (r : Fin 96) :
    (dotMod7Acc 0 (H0_row r.1) (wHat_cols.getD j.1 []) + (H1_col j.1).getD r.1 0) % 7 = 0 := by
  have hall : ∀ (start : ℕ) (wcs : List (List ℕ)),
      checkWHatAllGo H0_rows start wcs = true →
      ∀ (k : ℕ), k < wcs.length →
        checkWHatColGo (wcs.getD k []) (H1_col (start + k)) H0_rows = true := by
    intro start wcs
    induction wcs generalizing start with
    | nil => intro _ k hk; simp at hk
    | cons wc rest ih =>
      intro hcons k hk
      simp only [checkWHatAllGo, Bool.and_eq_true] at hcons
      cases k with
      | zero => simpa [List.getD_cons_zero] using hcons.1
      | succ k' =>
        have hk' : k' < rest.length := by simp at hk; omega
        simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using ih (start + 1) hcons.2 k' hk'
  have hcol : checkWHatColGo (wHat_cols.getD j.1 []) (H1_col j.1) H0_rows = true := by
    have hj : j.1 < wHat_cols.length := by rw [checkWHat_len.1]; exact j.2
    simpa using hall 0 wHat_cols checkWHat_all j.1 hj
  have hgo : ∀ (h1s : List ℕ) (rows : List (List ℕ)),
      checkWHatColGo (wHat_cols.getD j.1 []) h1s rows = true →
      ∀ (k : ℕ), k < h1s.length → k < rows.length →
        (dotMod7Acc 0 (rows.getD k []) (wHat_cols.getD j.1 []) + h1s.getD k 0) % 7 = 0 := by
    intro h1s rows
    induction h1s generalizing rows with
    | nil => intro _ k hk; simp at hk
    | cons h1 rest ih =>
      intro hcons k hk1 hk2
      cases rows with
      | nil => simp at hk2
      | cons row rs =>
        simp only [checkWHatColGo, Bool.and_eq_true, beq_iff_eq] at hcons
        cases k with
        | zero => simpa [List.getD_cons_zero] using hcons.1
        | succ k' =>
          simp only [List.length_cons] at hk1 hk2
          simpa [List.getD_cons_succ] using ih rs hcons.2 k' (by omega) (by omega)
  have hlen1 : (H1_col j.1).length = 96 := by simp [H1_col]
  have hlen2 : H0_rows.length = 96 := by simp [H0_rows]
  have hres := hgo (H1_col j.1) H0_rows hcol r.1 (by omega) (by omega)
  have hrow : H0_rows.getD r.1 [] = H0_row r.1 := by
    unfold H0_rows; simp [List.getD_eq_getElem?_getD, r.2]
  rw [hrow] at hres
  exact hres

private lemma H0_mod7_mulVec_wHat (j : Fin 6) :
    H0_mod7 *ᵥ (fun c : Fin 96 => (((wHat_cols.getD j.1 []).getD c.1 0 : ℕ) : ZMod 7)) =
      -(fun r : Fin 96 => H1_mod7 r j) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]
  have hrow_len : (H0_row r.1).length = 96 := by simp [H0_row]
  have hcol_len : (wHat_cols.getD j.1 []).length = 96 := by
    have hall := List.all_eq_true.mp checkWHat_len.2
    have hj : j.1 < wHat_cols.length := by rw [checkWHat_len.1]; exact j.2
    have hmem : wHat_cols.getD j.1 [] ∈ wHat_cols := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    simpa using hall _ hmem
  have hdot := dotMod7Acc_eq_sum 96 (H0_row r.1) (wHat_cols.getD j.1 []) 0 hrow_len hcol_len
  have hsum : ∑ c : Fin 96, H0_mod7 r c * (((wHat_cols.getD j.1 []).getD c.1 0 : ℕ) : ZMod 7) =
      ((dotMod7Acc 0 (H0_row r.1) (wHat_cols.getD j.1 []) : ℕ) : ZMod 7) := by
    rw [hdot, Nat.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [H0_mod7_eq_rows r c]
  have hh1 : ((H1_col j.1).getD r.1 0 : ZMod 7) = H1_mod7 r j := by
    unfold H1_col
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range r.2, Option.map_some, Option.getD_some]
    dsimp only [H1_mod7, Matrix.map_apply, H1_mat, H_mat, Int.coe_castRingHom]
    unfold H_entryNat
    split_ifs with hd
    · rw [Int.cast_natCast, ← ZMod.natCast_mod (rsVCoeffNat _ _), rsVTabMod7_spec ⟨(96 + j.1) / 17, by omega⟩ (by omega)]
    · simp
  have hzero : ((dotMod7Acc 0 (H0_row r.1) (wHat_cols.getD j.1 []) : ℕ) : ZMod 7) +
      ((H1_col j.1).getD r.1 0 : ZMod 7) = 0 := by
    rw [← Nat.cast_add, ← ZMod.natCast_mod, checkWHat_spec j r, Nat.cast_zero]
  rw [hsum, ← hh1]
  exact eq_neg_of_add_eq_zero_left hzero

private lemma map_adjugate_apply {B : ℕ} (M : Matrix (Fin B) (Fin B) ℤ) (i j : Fin B) :
    ((M.adjugate i j : ℤ) : ZMod 7) = (M.map (Int.castRingHom (ZMod 7))).adjugate i j := by
  have := RingHom.map_adjugate (Int.castRingHom (ZMod 7)) M
  exact congrFun (congrFun this i) j

private lemma cast_w_vec_mod7 (j : Fin 6) (c : Fin 102) :
    ((w_vec j c : ℤ) : ZMod 7) = H0_mod7.det * ((wHatEntryNat j.1 c.1 : ℕ) : ZMod 7) := by
  unfold w_vec wHatEntryNat
  by_cases hc : c.1 < 96
  · simp only [hc, ↓reduceDIte, ↓reduceIte, Int.cast_neg]
    have hmul : (((H0_mat.adjugate *ᵥ fun r => H1_mat r j) ⟨c.1, hc⟩ : ℤ) : ZMod 7) =
        (H0_mod7.adjugate *ᵥ fun r => H1_mod7 r j) ⟨c.1, hc⟩ := by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hadj : ((H0_mat.adjugate ⟨c.1, hc⟩ r : ℤ) : ZMod 7) = H0_mod7.adjugate ⟨c.1, hc⟩ r :=
        map_adjugate_apply H0_mat ⟨c.1, hc⟩ r
      rw [hadj]; rfl
    rw [hmul]
    have hrel := congrArg (fun v => H0_mod7.adjugate *ᵥ v) (H0_mod7_mulVec_wHat j)
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_neg] at hrel
    have hc' := congrFun hrel ⟨c.1, hc⟩
    simpa [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] using hc'.symm
  · simp only [hc, ↓reduceDIte, ↓reduceIte]
    split_ifs with hj
    · have hdet : ((H0_mat.det : ℤ) : ZMod 7) = H0_mod7.det :=
        RingHom.map_det (Int.castRingHom (ZMod 7)) H0_mat
      rw [hdet]; simp
    · simp

private noncomputable def eval2Mod7 : Polynomial ℤ →+* ZMod 7 :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod 7)) (2 : ZMod 7)

private lemma eval2Mod7_A_poly (j i : Fin 6) :
    eval2Mod7 (A_poly j i) = H0_mod7.det * A_hat_nat_mat j i := by
  unfold A_poly
  rw [map_sum]
  have h1 : ∑ e : Fin 17, eval2Mod7 (Polynomial.C (w_vec j ⟨i.1 * 17 + e.1, by omega⟩) * Polynomial.X ^ e.1) =
      H0_mod7.det * ∑ e : Fin 17, ((wHatEntryNat j.1 (i.1 * 17 + e.1) : ℕ) : ZMod 7) * (2 : ZMod 7) ^ e.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [eval2Mod7, Polynomial.coe_eval₂RingHom, map_mul, map_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Int.coe_castRingHom]
    rw [cast_w_vec_mod7 j ⟨i.1 * 17 + e.1, by omega⟩]
    ring
  have hfold : ∀ (n : ℕ) (f : ℕ → ℕ) (acc : ℕ),
      (((List.range n).foldl (fun a e => a + f e) acc : ℕ) : ZMod 7) =
        (acc : ZMod 7) + ∑ e : Fin n, (f e.1 : ZMod 7) := by
    intro n f
    induction n with
    | zero => intro acc; simp
    | succ n ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.cast_add, ih, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; ring
  have hA_eq : ∑ e : Fin 17, ((wHatEntryNat j.1 (i.1 * 17 + e.1) : ℕ) : ZMod 7) * (2 : ZMod 7) ^ e.1 =
      ((AHatEntryNat j.1 i.1 : ℕ) : ZMod 7) := by
    unfold AHatEntryNat
    rw [ZMod.natCast_mod, hfold 17 (fun e => wHatEntryNat j.1 (i.1 * 17 + e) * pow2Mod7 e) 0]
    simp only [Nat.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Nat.cast_mul, pow2Mod7_spec]
  have hA_mat : ((AHatEntryNat j.1 i.1 : ℕ) : ZMod 7) = A_hat_nat_mat j i := by
    rcases j with ⟨j, hj⟩
    interval_cases j
    · have h := list_getD_eq_of_map_range check_AHat_row0 i.2
      rw [h]; change (([5, 3, 2, 3, 4, 4].getD i.1 0 : ℕ) : ZMod 7) = A_hat_nat_mat 0 i; fin_cases i <;> decide
    · have h := list_getD_eq_of_map_range check_AHat_row1 i.2
      rw [h]; change (([6, 3, 5, 0, 5, 0].getD i.1 0 : ℕ) : ZMod 7) = A_hat_nat_mat 1 i; fin_cases i <;> decide
    · have h := list_getD_eq_of_map_range check_AHat_row2 i.2
      rw [h]; change (([4, 0, 1, 6, 6, 5].getD i.1 0 : ℕ) : ZMod 7) = A_hat_nat_mat 2 i; fin_cases i <;> decide
    · have h := list_getD_eq_of_map_range check_AHat_row3 i.2
      rw [h]; change (([4, 1, 6, 3, 6, 3].getD i.1 0 : ℕ) : ZMod 7) = A_hat_nat_mat 3 i; fin_cases i <;> decide
    · have h := list_getD_eq_of_map_range check_AHat_row4 i.2
      rw [h]; change (([0, 0, 3, 1, 1, 2].getD i.1 0 : ℕ) : ZMod 7) = A_hat_nat_mat 4 i; fin_cases i <;> decide
    · have h := list_getD_eq_of_map_range check_AHat_row5 i.2
      rw [h]; change (([5, 3, 4, 0, 6, 0].getD i.1 0 : ℕ) : ZMod 7) = A_hat_nat_mat 5 i; fin_cases i <;> decide
  rw [h1, hA_eq, hA_mat]

theorem A_poly_det_ne_zero : A_poly.det ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro h0
  have heval : eval2Mod7 A_poly.det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det] at heval
  have hmat : eval2Mod7.mapMatrix A_poly = H0_mod7.det • A_hat_nat_mat := by
    ext j i; exact eval2Mod7_A_poly j i
  rw [hmat, Matrix.det_smul, Fintype.card_fin] at heval
  have hAhat_det : A_hat_nat_mat.det ≠ 0 := by
    intro hA0
    have h1 := congrArg Matrix.det A_hat_nat_mul_inv
    rw [Matrix.det_mul, Matrix.det_one, hA0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_ne_zero (pow_ne_zero 6 H0_mod7_det_ne_zero) hAhat_det heval

/-! ## Section 4: Integer-Cleared `A_int`, Pure-`ℤ` Divisibility & Main Exclusion Theorems -/

private noncomputable def A_int (n : ℕ) : Matrix (Fin 6) (Fin 6) ℤ :=
  fun j i =>
    ∑ e : Fin 17,
      w_vec j ⟨i.1 * 17 + e.1, by omega⟩ *
        (2 : ℤ) ^ (e.1 * 2 ^ n) * (3 : ℤ) ^ ((16 - e.1) * 2 ^ n)

private lemma A_int_spec (n : ℕ) (j i : Fin 6) :
    ((A_int n j i : ℤ) : ℚ) =
      (3 : ℚ) ^ (16 * 2 ^ n) * Polynomial.eval₂ (Int.castRingHom ℚ) (zPt n) (A_poly j i) := by
  unfold A_int A_poly
  change _ = (3 : ℚ) ^ (16 * 2 ^ n) * Polynomial.eval₂RingHom (Int.castRingHom ℚ) (zPt n) _
  rw [map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow, Int.coe_castRingHom, zPt, ← pow_mul, div_pow]
  have h3e : (3 : ℚ) ^ (2 ^ n * e.1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3exp : (3 : ℚ) ^ (16 * 2 ^ n) =
      (3 : ℚ) ^ ((16 - e.1) * 2 ^ n) * (3 : ℚ) ^ (2 ^ n * e.1) := by
    rw [← pow_add]; congr 1
    have he : e.1 ≤ 16 := by omega
    rw [Nat.mul_comm (2 ^ n) e.1, ← Nat.add_mul, Nat.sub_add_cancel he]
  rw [h3exp, Nat.mul_comm (2 ^ n) e.1]
  field_simp [h3e]

private lemma A_int_det_ne_zero (n : ℕ) :
    ((A_int n).map (Int.castRingHom ℚ)).det ≠ 0 := by
  have hmat : (A_int n).map (Int.castRingHom ℚ) =
      ((3 : ℚ) ^ (16 * 2 ^ n)) •
        A_poly.map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (zPt n)) := by
    ext j i; simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, A_int_spec]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  have h3 : ((3 : ℚ) ^ (16 * 2 ^ n)) ^ 6 ≠ 0 := by positivity
  refine mul_ne_zero h3 (monomial_universality_eval_ne_zero (m := 6) (d := 16) A_poly
    A_poly_deg_le (VPoly 96) ?_ (A_poly_mulVec_VPoly_coeff_zero le_rfl) A_poly_det_ne_zero (zPt_ne_zero n))
  rw [VPoly_coeff_eq le_rfl (i := 0) (k := 0) (by omega)]
  decide

private noncomputable def C_A : ℕ :=
  Finset.univ.sup fun j : Fin 6 =>
    Finset.univ.sup fun i : Fin 6 =>
      ∑ e : Fin 17, (w_vec j ⟨i.1 * 17 + e.1, by omega⟩).natAbs

private lemma A_int_entry_bound (n : ℕ) (j i : Fin 6) :
    (A_int n j i).natAbs ≤ C_A * 3 ^ (16 * 2 ^ n) := by
  have hz0 : 0 ≤ zPt n := le_of_lt (zPt_pos n)
  have hz1 : zPt n ≤ 1 := le_of_lt (zPt_lt_one n)
  have hsum_le : ∑ e : Fin 17, (w_vec j ⟨i.1 * 17 + e.1, by omega⟩).natAbs ≤ C_A := by
    unfold C_A
    exact le_trans
      (Finset.le_sup (f := fun i' : Fin 6 => ∑ e : Fin 17, (w_vec j ⟨i'.1 * 17 + e.1, by omega⟩).natAbs)
        (Finset.mem_univ i))
      (Finset.le_sup (f := fun j' : Fin 6 => Finset.univ.sup fun i' : Fin 6 =>
        ∑ e : Fin 17, (w_vec j' ⟨i'.1 * 17 + e.1, by omega⟩).natAbs) (Finset.mem_univ j))
  have heval : |Polynomial.eval₂ (Int.castRingHom ℚ) (zPt n) (A_poly j i)| ≤ (C_A : ℚ) := by
    unfold A_poly
    change |Polynomial.eval₂RingHom (Int.castRingHom ℚ) (zPt n) _| ≤ _
    rw [map_sum]
    calc |∑ e : Fin 17, Polynomial.eval₂RingHom (Int.castRingHom ℚ) (zPt n)
            (Polynomial.C (w_vec j ⟨i.1 * 17 + e.1, by omega⟩) * Polynomial.X ^ e.1)|
        ≤ ∑ e : Fin 17, |((w_vec j ⟨i.1 * 17 + e.1, by omega⟩ : ℤ) : ℚ) * zPt n ^ e.1| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
          simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X_pow, Int.coe_castRingHom]
      _ ≤ ∑ e : Fin 17, ((w_vec j ⟨i.1 * 17 + e.1, by omega⟩).natAbs : ℚ) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hz0 e.1), ← Int.cast_abs, Int.abs_eq_natAbs,
            Int.cast_natCast]
          have hp : zPt n ^ e.1 ≤ 1 := pow_le_one₀ hz0 hz1
          nlinarith [Nat.cast_nonneg (α := ℚ) (w_vec j ⟨i.1 * 17 + e.1, by omega⟩).natAbs]
      _ ≤ (C_A : ℚ) := by exact_mod_cast hsum_le
  have hq : |(A_int n j i : ℚ)| ≤ (C_A : ℚ) * (3 : ℚ) ^ (16 * 2 ^ n) := by
    rw [A_int_spec, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ _)]
    nlinarith [(by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ (16 * 2 ^ n))]
  have hnat : ((A_int n j i).natAbs : ℚ) ≤ ((C_A * 3 ^ (16 * 2 ^ n) : ℕ) : ℚ) := by
    have habs : ((A_int n j i).natAbs : ℚ) = |(A_int n j i : ℚ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]; push_cast; exact hq
  exact_mod_cast hnat

private lemma A_int_mulVec_sym2_div (n : ℕ) {M : ℕ} (hM : 96 ≤ M) (j : Fin 6) :
    IsTwoAdicDiv (96 * 2 ^ n)
      (((A_int n).map (Int.castRingHom ℚ) *ᵥ sym2Vec (FVec M (zPt n))) j) := by
  have hval : ((A_int n).map (Int.castRingHom ℚ) *ᵥ sym2Vec (FVec M (zPt n))) j =
      (3 : ℚ) ^ (16 * 2 ^ n) *
        Polynomial.eval₂ (Int.castRingHom ℚ) (zPt n) ((A_poly *ᵥ VPoly M) j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
    change _ = (3 : ℚ) ^ (16 * 2 ^ n) * Polynomial.eval₂RingHom (Int.castRingHom ℚ) (zPt n) _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, A_int_spec, eval_VPoly]; ring
  rw [hval]
  have h3_z2 : IsTwoAdicDiv 0 ((3 : ℚ) ^ (16 * 2 ^ n)) := by
    have : ((3 : ℚ) ^ (16 * 2 ^ n)) = (((3 : ℤ) ^ (16 * 2 ^ n) : ℤ) : ℚ) := by push_cast; rfl
    rw [this]; exact IsTwoAdicDiv.of_int _
  refine h3_z2.mul_z2 ?_
  set R : Polynomial ℤ := (A_poly *ᵥ VPoly M) j
  rw [Polynomial.eval₂_eq_sum_range]
  refine IsTwoAdicDiv.sum _ _ _ fun k _ => ?_
  by_cases hk : k < 96
  · have hc0 : R.coeff k = 0 := A_poly_mulVec_VPoly_coeff_zero hM j hk
    simp [hc0, IsTwoAdicDiv.zero]
  · simp only [Int.coe_castRingHom, zPt, ← pow_mul]
    have hge : 96 * 2 ^ n ≤ 2 ^ n * k := by
      have : 96 ≤ k := by omega
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left (2 ^ n) this
    exact IsTwoAdicDiv.int_mul (R.coeff k) ((IsTwoAdicDiv.two_div_three_pow (2 ^ n * k)).mono hge)

private lemma EPartial_eq_three_sub (M : ℕ) :
    EPartial M (zPt 0) = 3 - 3 * (2 / 3 : ℚ) ^ M := by
  unfold EPartial zPt
  simp only [pow_zero, pow_one]
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma isTwoAdicDiv_RPartial (M : ℕ) : IsTwoAdicDiv 0 (RPartial M (zPt 0)) := by
  unfold RPartial zPt; simp only [pow_zero, pow_one]
  refine IsTwoAdicDiv.sum _ _ _ fun n _ =>
    IsTwoAdicDiv.int_mul (rsBit n : ℤ) ((IsTwoAdicDiv.two_div_three_pow n).mono (Nat.zero_le n))

private lemma isTwoAdicDiv_TPartial (M : ℕ) : IsTwoAdicDiv 0 (TPartial M (zPt 0)) := by
  unfold TPartial zPt; simp only [pow_zero, pow_one]
  refine IsTwoAdicDiv.sum _ _ _ fun n _ =>
    IsTwoAdicDiv.int_mul (rsBit (2 * n + 1) : ℤ) ((IsTwoAdicDiv.two_div_three_pow n).mono (Nat.zero_le n))

private lemma exists_det_submatrix_ne_zero (M : Matrix (Fin 6) (Fin 6) ℚ)
    (hM : M.det ≠ 0) (P : Matrix (Fin 6) (Fin 3) ℚ)
    (r₀ : Fin 3 → Fin 6) (hP : (P.submatrix r₀ id).det ≠ 0) :
    ∃ rows : Fin 3 → Fin 6, ((M * P).submatrix rows id).det ≠ 0 := by
  by_contra hall
  push Not at hall
  have hcol_indep : LinearIndependent ℚ (fun j : Fin 3 => fun i : Fin 6 => (M * P) i j) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hMPv : (M * P) *ᵥ v = 0 := by
      ext i; have hi := congrFun hv i; simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
    have hPv : P *ᵥ v = 0 := by
      have h1 := congrArg (fun w => M.adjugate *ᵥ w) hMPv
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mulVec, Matrix.mulVec_zero] at h1
      ext i; have hi := congrFun h1 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hM
    have hsubv : (P.submatrix r₀ id) *ᵥ v = 0 := by
      ext k; have hk := congrFun hPv (r₀ k); simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hk
    have h2 := congrArg (fun w => (P.submatrix r₀ id).adjugate *ᵥ w) hsubv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h2
    intro j; have hj := congrFun h2 j; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left hP
  have hrank : (M * P).rank = 3 := by
    have h1 := Matrix.finrank_span_range_col (M * P)
    have h2 : Module.finrank ℚ (Submodule.span ℚ (Set.range (M * P).col)) = Fintype.card (Fin 3) :=
      finrank_span_eq_card hcol_indep
    rw [← h1, h2]; rfl
  have hrow_rank : (M * P)ᵀ.rank = 3 := by rwa [Matrix.rank_transpose]
  have hspan : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i : Fin 6 => (M * P) i))) = 3 := by
    have h1 := Matrix.finrank_span_range_col (M * P)ᵀ
    have hcol_eq : (M * P)ᵀ.col = fun i : Fin 6 => (M * P) i := rfl
    rw [hcol_eq] at h1
    rw [h1, hrow_rank]
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ :=
    exists_linearIndependent ℚ (Set.range (fun i : Fin 6 => (M * P) i))
  have hs_fin : s.Finite := Set.Finite.subset (Set.finite_range _) hs_sub
  let s_finset := hs_fin.toFinset
  have hcard_s : s_finset.card = 3 := by
    have h1 : Module.finrank ℚ (Submodule.span ℚ s) = s_finset.card := by
      have hli : LinearIndependent ℚ (fun x : s_finset => (x : Fin 3 → ℚ)) :=
        hs_indep.comp (fun x => ⟨x.1, (Set.Finite.mem_toFinset hs_fin).mp x.2⟩)
          (fun a b hab => Subtype.ext (by simpa using hab))
      have hsp : Submodule.span ℚ s = Submodule.span ℚ (Set.range (fun x : s_finset => (x : Fin 3 → ℚ))) := by
        congr 1; ext x; simp [s_finset]
      rw [hsp, finrank_span_eq_card hli, Fintype.card_coe]
    rw [← h1, hs_span, hspan]
  let e_s : Fin 3 ≃ s_finset := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_s])).symm
  have hex_row : ∀ k : Fin 3, ∃ i : Fin 6, (M * P) i = (e_s k : Fin 3 → ℚ) := fun k =>
    hs_sub ((Set.Finite.mem_toFinset hs_fin).mp (e_s k).2)
  choose rows hrows using hex_row
  have hrow_li : LinearIndependent ℚ ((M * P).submatrix rows id).row := by
    have hfun : ((M * P).submatrix rows id).row = fun k : Fin 3 => (e_s k : Fin 3 → ℚ) := by
      ext k j; simp [Matrix.row, Matrix.submatrix_apply, hrows k]
    rw [hfun]
    exact hs_indep.comp (fun k => ⟨(e_s k : Fin 3 → ℚ), (Set.Finite.mem_toFinset hs_fin).mp (e_s k).2⟩)
      (fun a b hab => e_s.injective (Subtype.ext (by simpa using hab)))
  have hdet_ne : ((M * P).submatrix rows id).det ≠ 0 := by
    have hu : IsUnit ((M * P).submatrix rows id) :=
      Matrix.linearIndependent_row_iff_isUnit.mp hrow_li
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
  exact hdet_ne (hall rows)

private lemma det_fin3_natAbs_le (W : Matrix (Fin 3) (Fin 3) ℤ) (B : ℕ)
    (hW : ∀ r c : Fin 3, (W r c).natAbs ≤ B) :
    W.det.natAbs ≤ 6 * B ^ 3 := by
  have hmul : ∀ a b c : ℤ, a.natAbs ≤ B → b.natAbs ≤ B → c.natAbs ≤ B →
      (a * b * c).natAbs ≤ B ^ 3 := fun a b c ha hb hc => by
    rw [Int.natAbs_mul, Int.natAbs_mul]
    calc a.natAbs * b.natAbs * c.natAbs ≤ B * B * B := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
      _ = B ^ 3 := by ring
  rw [Matrix.det_fin_three]
  have t1 := hmul _ _ _ (hW 0 0) (hW 1 1) (hW 2 2)
  have t2 := hmul _ _ _ (hW 0 1) (hW 1 2) (hW 2 0)
  have t3 := hmul _ _ _ (hW 0 2) (hW 1 0) (hW 2 1)
  have t4 := hmul _ _ _ (hW 0 2) (hW 1 1) (hW 2 0)
  have t5 := hmul _ _ _ (hW 0 1) (hW 1 0) (hW 2 2)
  have t6 := hmul _ _ _ (hW 0 0) (hW 1 2) (hW 2 1)
  have htri : ∀ x1 x2 x3 x4 x5 x6 : ℤ,
      (x1 + x2 + x3 - x4 - x5 - x6).natAbs ≤
        x1.natAbs + x2.natAbs + x3.natAbs + x4.natAbs + x5.natAbs + x6.natAbs := fun x1 x2 x3 x4 x5 x6 => by
    calc (x1 + x2 + x3 - x4 - x5 - x6).natAbs
        ≤ (x1 + x2 + x3 - x4 - x5).natAbs + x6.natAbs := Int.natAbs_sub_le _ _
      _ ≤ (x1 + x2 + x3 - x4).natAbs + x5.natAbs + x6.natAbs := Nat.add_le_add_right (Int.natAbs_sub_le _ _) _
      _ ≤ (x1 + x2 + x3).natAbs + x4.natAbs + x5.natAbs + x6.natAbs := Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _) _
      _ ≤ (x1 + x2).natAbs + x3.natAbs + x4.natAbs + x5.natAbs + x6.natAbs := by
          have := Int.natAbs_add_le (x1 + x2) x3; omega
      _ ≤ x1.natAbs + x2.natAbs + x3.natAbs + x4.natAbs + x5.natAbs + x6.natAbs := by
          have := Int.natAbs_add_le x1 x2; omega
  have hsum := htri (W 0 0 * W 1 1 * W 2 2) (W 0 1 * W 1 2 * W 2 0) (W 0 2 * W 1 0 * W 2 1)
    (W 0 2 * W 1 1 * W 2 0) (W 0 1 * W 1 0 * W 2 2) (W 0 0 * W 1 2 * W 2 1)
  omega

private lemma seven_mul_lt_two_pow_pred : ∀ n ≥ 10, 7 * n < 2 ^ (n - 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ]; ring
    omega

private lemma mulVec_adjugate_apply_zero (W : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℚ) :
    (W.adjugate.map (Int.castRingHom ℚ) *ᵥ v) 0 =
      ∑ k : Fin 3, (W.adjugate 0 k : ℚ) * v k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]

/-- Master `Sym²` contradiction engine for `RS_100` & General Rudin–Shapiro (`2^96 > 3^60`),
parameterized over abstract `A_mat` and `CA` so the kernel never unfolds `H0_mat.adjugate`. -/
private theorem sym2_rs_contradiction_aux
    (A_mat : ℕ → Matrix (Fin 6) (Fin 6) ℤ) (CA : ℕ)
    (hA_det : ∀ n, ((A_mat n).map (Int.castRingHom ℚ)).det ≠ 0)
    (hA_bound : ∀ n j i, (A_mat n j i).natAbs ≤ CA * 3 ^ (16 * 2 ^ n))
    (hA_div : ∀ n M, 96 ≤ M → ∀ j,
      IsTwoAdicDiv (96 * 2 ^ n) (((A_mat n).map (Int.castRingHom ℚ) *ᵥ sym2Vec (FVec M (zPt n))) j))
    (PiMat : Matrix (Fin 6) (Fin 3) ℤ)
    (r₀ : Fin 3 → Fin 6)
    (hPi_det : ((PiMat.map (Int.castRingHom ℚ)).submatrix r₀ id).det ≠ 0)
    (s : ℤ)
    (happrox : ∀ N : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ∃ u : Fin 3 → ℚ, u 0 = 1 ∧
        (∀ k : Fin 3, IsTwoAdicDiv 0 (u k)) ∧
        (∀ i : Fin 6, IsTwoAdicDiv N
          ((PiMat.map (Int.castRingHom ℚ) *ᵥ u) i - (s : ℚ) * sym2Vec (FVec M (zPt 0)) i))) :
    False := by
  let C_Pi : ℕ := Finset.univ.sup fun r : Fin 6 => Finset.univ.sup fun c : Fin 3 => (PiMat r c).natAbs
  have hPi_le : ∀ r c, (PiMat r c).natAbs ≤ C_Pi := fun r c =>
    le_trans (Finset.le_sup (f := fun c' : Fin 3 => (PiMat r c').natAbs) (Finset.mem_univ c))
      (Finset.le_sup (f := fun r' : Fin 6 => Finset.univ.sup fun c' : Fin 3 => (PiMat r' c').natAbs)
        (Finset.mem_univ r))
  let C₀ : ℕ := 6 * (72 * CA * C_Pi) ^ 3
  obtain ⟨n, hn10, hC0_2n⟩ : ∃ n : ℕ, 10 ≤ n ∧ C₀ < 2 ^ n :=
    ⟨C₀ + 10, by omega, lt_trans (by omega : C₀ < C₀ + 10) Nat.lt_two_pow_self⟩
  let B_n : Matrix (Fin 6) (Fin 3) ℤ := A_mat n * Theta_int n * PiMat
  have hAT_det : ((A_mat n * Theta_int n).map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [Matrix.map_mul, Matrix.det_mul]
    exact mul_ne_zero (hA_det n) (Theta_int_det_ne_zero n)
  obtain ⟨rows, hW_detQ⟩ := exists_det_submatrix_ne_zero
    ((A_mat n * Theta_int n).map (Int.castRingHom ℚ)) hAT_det
    (PiMat.map (Int.castRingHom ℚ)) r₀ hPi_det
  let W_n : Matrix (Fin 3) (Fin 3) ℤ := B_n.submatrix rows id
  have hW_det_ne : W_n.det ≠ 0 := by
    intro h0
    apply hW_detQ
    have hmap : W_n.map (Int.castRingHom ℚ) =
        (((A_mat n * Theta_int n).map (Int.castRingHom ℚ)) * (PiMat.map (Int.castRingHom ℚ))).submatrix rows id := by
      rw [show W_n = B_n.submatrix rows id from rfl, ← Matrix.submatrix_map,
        show B_n = A_mat n * Theta_int n * PiMat from rfl, Matrix.map_mul]
    rw [← hmap]
    have hdet := RingHom.map_det (Int.castRingHom ℚ) W_n
    exact hdet.symm.trans (by rw [h0, map_zero])
  obtain ⟨M₀, hM₀⟩ := happrox (96 * 2 ^ n)
  let M : ℕ := max 96 M₀
  have hM96 : 96 ≤ M := le_max_left 96 M₀
  have hM' : M₀ ≤ 2 ^ n * M := le_trans (le_max_right 96 M₀) (Nat.le_mul_of_pos_left M (Nat.two_pow_pos n))
  obtain ⟨u, hu0, _hu_z2, hdiff⟩ := hM₀ (2 ^ n * M) hM'
  have hBn_u_div : ∀ j : Fin 6, IsTwoAdicDiv (96 * 2 ^ n) ((B_n.map (Int.castRingHom ℚ) *ᵥ u) j) := by
    intro j
    let p : Fin 6 → ℚ := sym2Vec (FVec (2 ^ n * M) (zPt 0))
    let q : Fin 6 → ℚ := sym2Vec (FVec M (zPt n))
    have hdecomp : (B_n.map (Int.castRingHom ℚ) *ᵥ u) j =
        (((A_mat n * Theta_int n).map (Int.castRingHom ℚ) *ᵥ
            (PiMat.map (Int.castRingHom ℚ) *ᵥ u - (s : ℚ) • p)) j) +
        ((s : ℚ) * (C_int n : ℚ) ^ 2) *
            (((A_mat n).map (Int.castRingHom ℚ) *ᵥ q) j) := by
      have h1 : B_n.map (Int.castRingHom ℚ) *ᵥ u =
          (A_mat n * Theta_int n).map (Int.castRingHom ℚ) *ᵥ (PiMat.map (Int.castRingHom ℚ) *ᵥ u) := by
        simp only [B_n, Matrix.map_mul, Matrix.mulVec_mulVec]
      have h2 : (A_mat n * Theta_int n).map (Int.castRingHom ℚ) *ᵥ ((s : ℚ) • p) =
          ((s : ℚ) * (C_int n : ℚ) ^ 2) • ((A_mat n).map (Int.castRingHom ℚ) *ᵥ q) := by
        rw [Matrix.map_mul, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, Theta_int_mulVec_sym2,
          Matrix.mulVec_smul, smul_smul]
      have h3 : (A_mat n * Theta_int n).map (Int.castRingHom ℚ) *ᵥ
          (PiMat.map (Int.castRingHom ℚ) *ᵥ u - (s : ℚ) • p) =
          B_n.map (Int.castRingHom ℚ) *ᵥ u -
          ((s : ℚ) * (C_int n : ℚ) ^ 2) • ((A_mat n).map (Int.castRingHom ℚ) *ᵥ q) := by
        rw [Matrix.mulVec_sub, h1, h2]
      have h4 := congrFun h3 j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h4
      linarith
    rw [hdecomp]
    refine IsTwoAdicDiv.add ?_ ?_
    · simp only [Matrix.mulVec, dotProduct]
      refine IsTwoAdicDiv.sum _ _ _ fun i _ => ?_
      simp only [Matrix.map_apply, Int.coe_castRingHom, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact IsTwoAdicDiv.int_mul ((A_mat n * Theta_int n) j i) (hdiff i)
    · have hsc : IsTwoAdicDiv 0 ((s : ℚ) * (C_int n : ℚ) ^ 2) := by
        have : (s : ℚ) * (C_int n : ℚ) ^ 2 = ((s * (C_int n) ^ 2 : ℤ) : ℚ) := by push_cast; rfl
        rw [this]; exact IsTwoAdicDiv.of_int _
      exact hsc.mul_z2 (hA_div n M hM96 j)
  have hdet_div_q : IsTwoAdicDiv (96 * 2 ^ n) (W_n.det : ℚ) := by
    have hadj : (W_n.det : ℚ) =
        ((W_n.adjugate.map (Int.castRingHom ℚ)) *ᵥ (W_n.map (Int.castRingHom ℚ) *ᵥ u)) 0 := by
      have hmap1 : (W_n.det • (1 : Matrix (Fin 3) (Fin 3) ℤ)).map (Int.castRingHom ℚ) =
          (W_n.det : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
        ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Int.coe_castRingHom]
        split_ifs <;> simp
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.adjugate_mul, hmap1,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hu0, mul_one]
    rw [hadj, mulVec_adjugate_apply_zero]
    refine IsTwoAdicDiv.sum _ _ _ fun k _ => ?_
    have hrow : (W_n.map (Int.castRingHom ℚ) *ᵥ u) k = (B_n.map (Int.castRingHom ℚ) *ᵥ u) (rows k) := by
      simp [W_n, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [hrow]
    exact IsTwoAdicDiv.int_mul (W_n.adjugate 0 k) (hBn_u_div (rows k))
  have h2_le_det : 2 ^ (96 * 2 ^ n) ≤ W_n.det.natAbs := by
    have hdvd : (2 : ℤ) ^ (96 * 2 ^ n) ∣ W_n.det := hdet_div_q.int_dvd
    have hdvd_nat : 2 ^ (96 * 2 ^ n) ∣ W_n.det.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hdvd
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hW_det_ne) hdvd_nat
  have hBn_entry : ∀ j : Fin 6, ∀ c : Fin 3,
      (B_n j c).natAbs ≤ 72 * CA * C_Pi * 2 ^ (2 * n) * 3 ^ (20 * 2 ^ n) := by
    intro j c
    have hAT_entry : ∀ a b : Fin 6,
        ((A_mat n * Theta_int n) a b).natAbs ≤ 12 * CA * 2 ^ (2 * n) * 3 ^ (20 * 2 ^ n) := by
      intro a b
      rw [Matrix.mul_apply]
      calc (∑ k : Fin 6, A_mat n a k * Theta_int n k b).natAbs
          ≤ ∑ k : Fin 6, (A_mat n a k * Theta_int n k b).natAbs := int_natAbs_sum_le _ _
        _ ≤ ∑ _k : Fin 6, (CA * 3 ^ (16 * 2 ^ n)) * (2 * 2 ^ (2 * n) * 3 ^ (4 * 2 ^ n)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul (hA_bound n a k) (Theta_int_entry_bound n k b)
        _ = 12 * CA * 2 ^ (2 * n) * 3 ^ (20 * 2 ^ n) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            have h3 : 3 ^ (16 * 2 ^ n) * 3 ^ (4 * 2 ^ n) = 3 ^ (20 * 2 ^ n) := by
              rw [← pow_add]; congr 1; ring
            calc 6 * (CA * 3 ^ (16 * 2 ^ n) * (2 * 2 ^ (2 * n) * 3 ^ (4 * 2 ^ n)))
                = 12 * CA * 2 ^ (2 * n) * (3 ^ (16 * 2 ^ n) * 3 ^ (4 * 2 ^ n)) := by ring
              _ = 12 * CA * 2 ^ (2 * n) * 3 ^ (20 * 2 ^ n) := by rw [h3]
    show ((A_mat n * Theta_int n * PiMat) j c).natAbs ≤ _
    rw [Matrix.mul_apply]
    calc (∑ k : Fin 6, (A_mat n * Theta_int n) j k * PiMat k c).natAbs
        ≤ ∑ k : Fin 6, ((A_mat n * Theta_int n) j k * PiMat k c).natAbs := int_natAbs_sum_le _ _
      _ ≤ ∑ _k : Fin 6, (12 * CA * 2 ^ (2 * n) * 3 ^ (20 * 2 ^ n)) * C_Pi := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hAT_entry j k) (hPi_le k c)
      _ = 72 * CA * C_Pi * 2 ^ (2 * n) * 3 ^ (20 * 2 ^ n) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hdet_le : W_n.det.natAbs ≤ C₀ * 2 ^ (6 * n) * 3 ^ (60 * 2 ^ n) := by
    have h1 := det_fin3_natAbs_le W_n (72 * CA * C_Pi * 2 ^ (2 * n) * 3 ^ (20 * 2 ^ n))
      (fun r c => hBn_entry (rows r) c)
    have hpow : (72 * CA * C_Pi * 2 ^ (2 * n) * 3 ^ (20 * 2 ^ n)) ^ 3 =
        (72 * CA * C_Pi) ^ 3 * 2 ^ (6 * n) * 3 ^ (60 * 2 ^ n) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    rw [hpow] at h1
    simpa [C₀, mul_assoc] using h1
  have hbase : 2 * 3 ^ 120 ≤ 2 ^ 192 := by norm_num
  have h2n_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hgrow : 2 ^ (2 ^ (n - 1)) * 3 ^ (60 * 2 ^ n) ≤ 2 ^ (96 * 2 ^ n) := by
    have h60 : 60 * 2 ^ n = 120 * 2 ^ (n - 1) := by rw [h2n_eq]; ring
    have h96 : 96 * 2 ^ n = 192 * 2 ^ (n - 1) := by rw [h2n_eq]; ring
    rw [h60, h96]
    calc 2 ^ (2 ^ (n - 1)) * 3 ^ (120 * 2 ^ (n - 1))
        = (2 * 3 ^ 120) ^ (2 ^ (n - 1)) := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 ^ 192) ^ (2 ^ (n - 1)) := Nat.pow_le_pow_left hbase (2 ^ (n - 1))
      _ = 2 ^ (192 * 2 ^ (n - 1)) := by rw [← pow_mul]
  have hC0_lt : C₀ * 2 ^ (6 * n) < 2 ^ (2 ^ (n - 1)) := by
    have h7 : 7 * n < 2 ^ (n - 1) := seven_mul_lt_two_pow_pred n hn10
    calc C₀ * 2 ^ (6 * n)
        < 2 ^ n * 2 ^ (6 * n) := Nat.mul_lt_mul_of_pos_right hC0_2n (Nat.two_pow_pos _)
      _ = 2 ^ (7 * n) := by rw [← pow_add]; congr 1; omega
      _ < 2 ^ (2 ^ (n - 1)) := Nat.pow_lt_pow_right (by omega) h7
  have hstrict : C₀ * 2 ^ (6 * n) * 3 ^ (60 * 2 ^ n) < 2 ^ (2 ^ (n - 1)) * 3 ^ (60 * 2 ^ n) :=
    Nat.mul_lt_mul_of_pos_right hC0_lt (by positivity)
  omega

private theorem sym2_rs_contradiction
    (PiMat : Matrix (Fin 6) (Fin 3) ℤ)
    (r₀ : Fin 3 → Fin 6)
    (hPi_det : ((PiMat.map (Int.castRingHom ℚ)).submatrix r₀ id).det ≠ 0)
    (s : ℤ)
    (happrox : ∀ N : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ∃ u : Fin 3 → ℚ, u 0 = 1 ∧
        (∀ k : Fin 3, IsTwoAdicDiv 0 (u k)) ∧
        (∀ i : Fin 6, IsTwoAdicDiv N
          ((PiMat.map (Int.castRingHom ℚ) *ᵥ u) i - (s : ℚ) * sym2Vec (FVec M (zPt 0)) i))) :
    False :=
  sym2_rs_contradiction_aux A_int C_A A_int_det_ne_zero A_int_entry_bound
    (fun n _ hM j => A_int_mulVec_sym2_div n hM j) PiMat r₀ hPi_det s happrox

private def projMatRS (c₀ c₁ c₂ : ℤ) : Matrix (Fin 6) (Fin 3) ℤ :=
  !![9 * c₂ ^ 2, 0, 0;
     0, 3 * c₂ ^ 2, 0;
     -(9 * c₀ * c₂), -(3 * c₁ * c₂), 0;
     0, 0, c₂ ^ 2;
     0, -(3 * c₀ * c₂), -(c₁ * c₂);
     9 * c₀ ^ 2, 6 * c₀ * c₁, c₁ ^ 2]

private lemma projMatRS_submatrix_det {c₀ c₁ c₂ : ℤ} (hc₂ : c₂ ≠ 0) :
    (((projMatRS c₀ c₁ c₂).map (Int.castRingHom ℚ)).submatrix ![0, 1, 3] id).det ≠ 0 := by
  have hdet : (((projMatRS c₀ c₁ c₂).map (Int.castRingHom ℚ)).submatrix ![0, 1, 3] id).det =
      27 * (c₂ : ℚ) ^ 6 := by
    rw [Matrix.det_fin_three]; simp [projMatRS, Matrix.submatrix_apply]; ring
  rw [hdet]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 (by exact_mod_cast hc₂))

private lemma projMatRS_mulVec_sub (c₀ c₁ c₂ : ℤ) (p₁ t₁ : ℚ) (i : Fin 6) :
    ((projMatRS c₀ c₁ c₂).map (Int.castRingHom ℚ) *ᵥ ![1, p₁, p₁ ^ 2]) i -
      ((c₂ ^ 2 : ℤ) : ℚ) * sym2Vec ![3, p₁, t₁] i =
    (![0, 0, -(3 * (c₂ : ℚ)), 0, -(c₂ : ℚ) * p₁, 3 * (c₀ : ℚ) + (c₁ : ℚ) * p₁ - (c₂ : ℚ) * t₁] i) *
      (3 * (c₀ : ℚ) + (c₁ : ℚ) * p₁ + (c₂ : ℚ) * t₁) := by
  fin_cases i <;>
    simp [projMatRS, sym2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

private def projMatRS' (c₀ c₁ : ℤ) : Matrix (Fin 6) (Fin 3) ℤ :=
  !![9 * c₁ ^ 2, 0, 0;
     -(9 * c₀ * c₁), 0, 0;
     0, 3 * c₁ ^ 2, 0;
     9 * c₀ ^ 2, 0, 0;
     0, -(3 * c₀ * c₁), 0;
     0, 0, c₁ ^ 2]

private lemma projMatRS'_submatrix_det {c₀ c₁ : ℤ} (hc₁ : c₁ ≠ 0) :
    (((projMatRS' c₀ c₁).map (Int.castRingHom ℚ)).submatrix ![0, 2, 5] id).det ≠ 0 := by
  have hdet : (((projMatRS' c₀ c₁).map (Int.castRingHom ℚ)).submatrix ![0, 2, 5] id).det =
      27 * (c₁ : ℚ) ^ 6 := by
    rw [Matrix.det_fin_three]; simp [projMatRS', Matrix.submatrix_apply]; ring
  rw [hdet]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 (by exact_mod_cast hc₁))

private lemma projMatRS'_mulVec_sub (c₀ c₁ : ℤ) (p₁ t₁ : ℚ) (i : Fin 6) :
    ((projMatRS' c₀ c₁).map (Int.castRingHom ℚ) *ᵥ ![1, t₁, t₁ ^ 2]) i -
      ((c₁ ^ 2 : ℤ) : ℚ) * sym2Vec ![3, p₁, t₁] i =
    (![0, -(3 * (c₁ : ℚ)), 0, 3 * (c₀ : ℚ) - (c₁ : ℚ) * p₁, -(c₁ : ℚ) * t₁, 0] i) *
      (3 * (c₀ : ℚ) + (c₁ : ℚ) * p₁) := by
  fin_cases i <;>
    simp [projMatRS', sym2Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

private lemma sym2Vec_EPartial_sub_three_div {N M : ℕ} (hNM : N ≤ M) (i : Fin 6) :
    IsTwoAdicDiv N (sym2Vec ![3, RPartial M (zPt 0), TPartial M (zPt 0)] i -
      sym2Vec (FVec M (zPt 0)) i) := by
  have hE : EPartial M (zPt 0) = 3 - 3 * (2 / 3 : ℚ) ^ M := EPartial_eq_three_sub M
  have hδ : IsTwoAdicDiv N (3 * (2 / 3 : ℚ) ^ M) :=
    (IsTwoAdicDiv.of_int 3).mul_z2 ((IsTwoAdicDiv.two_div_three_pow M).mono hNM)
  have hR := isTwoAdicDiv_RPartial M
  have hT := isTwoAdicDiv_TPartial M
  fin_cases i
  · change IsTwoAdicDiv N ((3 : ℚ) * 3 - EPartial M (zPt 0) * EPartial M (zPt 0))
    rw [hE]
    have : (3 : ℚ) * 3 - (3 - 3 * (2 / 3 : ℚ) ^ M) * (3 - 3 * (2 / 3 : ℚ) ^ M) =
        (6 - 3 * (2 / 3 : ℚ) ^ M) * (3 * (2 / 3 : ℚ) ^ M) := by ring
    rw [this]
    have hfac : IsTwoAdicDiv 0 (6 - 3 * (2 / 3 : ℚ) ^ M) :=
      (IsTwoAdicDiv.of_int 6).sub (hδ.mono (Nat.zero_le N))
    exact hfac.mul_z2 hδ
  · change IsTwoAdicDiv N (3 * RPartial M (zPt 0) - EPartial M (zPt 0) * RPartial M (zPt 0))
    rw [hE]
    have : 3 * RPartial M (zPt 0) - (3 - 3 * (2 / 3 : ℚ) ^ M) * RPartial M (zPt 0) =
        RPartial M (zPt 0) * (3 * (2 / 3 : ℚ) ^ M) := by ring
    rw [this]; exact hR.mul_z2 hδ
  · change IsTwoAdicDiv N (3 * TPartial M (zPt 0) - EPartial M (zPt 0) * TPartial M (zPt 0))
    rw [hE]
    have : 3 * TPartial M (zPt 0) - (3 - 3 * (2 / 3 : ℚ) ^ M) * TPartial M (zPt 0) =
        TPartial M (zPt 0) * (3 * (2 / 3 : ℚ) ^ M) := by ring
    rw [this]; exact hT.mul_z2 hδ
  · simp [FVec, sym2Vec, IsTwoAdicDiv.zero]
  · simp [FVec, sym2Vec, IsTwoAdicDiv.zero]
  · simp [FVec, sym2Vec, IsTwoAdicDiv.zero]

/-- **Main Theorem 1 (Pool #78 Part 1) — Unconditional 2-Adic Linear Independence of `1, R(2/3), T(2/3)`:** -/
theorem rs_triple_linear_independent
    (c₀ c₁ c₂ : ℤ) (hne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) :
    ¬ (∀ N : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀,
      IsTwoAdicDiv N ((c₀ : ℚ) * EPartial M (zPt 0) + (c₁ : ℚ) * RPartial M (zPt 0) +
        (c₂ : ℚ) * TPartial M (zPt 0))) := by
  intro hrel
  have hrel3 : ∀ N : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀,
      IsTwoAdicDiv N (3 * (c₀ : ℚ) + (c₁ : ℚ) * RPartial M (zPt 0) + (c₂ : ℚ) * TPartial M (zPt 0)) := by
    intro N
    obtain ⟨M₀, hM₀⟩ := hrel N
    refine ⟨max N M₀, fun M hM => ?_⟩
    have h1 := hM₀ M (le_trans (le_max_right N M₀) hM)
    have hδ : IsTwoAdicDiv N ((c₀ : ℚ) * (3 * (2 / 3 : ℚ) ^ M)) :=
      IsTwoAdicDiv.int_mul c₀ ((IsTwoAdicDiv.of_int 3).mul_z2
        ((IsTwoAdicDiv.two_div_three_pow M).mono (le_trans (le_max_left N M₀) hM)))
    have heq : 3 * (c₀ : ℚ) + (c₁ : ℚ) * RPartial M (zPt 0) + (c₂ : ℚ) * TPartial M (zPt 0) =
        ((c₀ : ℚ) * EPartial M (zPt 0) + (c₁ : ℚ) * RPartial M (zPt 0) + (c₂ : ℚ) * TPartial M (zPt 0)) +
          (c₀ : ℚ) * (3 * (2 / 3 : ℚ) ^ M) := by
      rw [EPartial_eq_three_sub]; ring
    rw [heq]
    exact h1.add hδ
  by_cases hc₂ : c₂ ≠ 0
  · refine sym2_rs_contradiction (projMatRS c₀ c₁ c₂) ![0, 1, 3] (projMatRS_submatrix_det hc₂) (c₂ ^ 2) ?_
    intro N
    obtain ⟨M₀, hM₀⟩ := hrel3 N
    refine ⟨max N M₀, fun M hM => ?_⟩
    let p₁ := RPartial M (zPt 0)
    let t₁ := TPartial M (zPt 0)
    refine ⟨![1, p₁, p₁ ^ 2], rfl, ?_, ?_⟩
    · intro k; fin_cases k
      · exact IsTwoAdicDiv.of_int 1
      · exact isTwoAdicDiv_RPartial M
      · rw [sq]; exact (isTwoAdicDiv_RPartial M).mul_z2 (isTwoAdicDiv_RPartial M)
    · intro i
      have hsplit : ((projMatRS c₀ c₁ c₂).map (Int.castRingHom ℚ) *ᵥ ![1, p₁, p₁ ^ 2]) i -
            ((c₂ ^ 2 : ℤ) : ℚ) * sym2Vec (FVec M (zPt 0)) i =
          (((projMatRS c₀ c₁ c₂).map (Int.castRingHom ℚ) *ᵥ ![1, p₁, p₁ ^ 2]) i -
            ((c₂ ^ 2 : ℤ) : ℚ) * sym2Vec ![3, p₁, t₁] i) +
          ((c₂ ^ 2 : ℤ) : ℚ) * (sym2Vec ![3, p₁, t₁] i - sym2Vec (FVec M (zPt 0)) i) := by ring
      rw [hsplit, projMatRS_mulVec_sub]
      refine IsTwoAdicDiv.add ?_ (IsTwoAdicDiv.int_mul (c₂ ^ 2)
        (sym2Vec_EPartial_sub_three_div (le_trans (le_max_left N M₀) hM) i))
      have hcoeff_z2 : IsTwoAdicDiv 0
          (![0, 0, -(3 * (c₂ : ℚ)), 0, -(c₂ : ℚ) * p₁,
            3 * (c₀ : ℚ) + (c₁ : ℚ) * p₁ - (c₂ : ℚ) * t₁] i) := by
        fin_cases i
        · exact IsTwoAdicDiv.zero 0
        · exact IsTwoAdicDiv.zero 0
        · change IsTwoAdicDiv 0 (-(3 * (c₂ : ℚ)))
          have : -(3 * (c₂ : ℚ)) = ((-(3 * c₂) : ℤ) : ℚ) := by push_cast; ring
          rw [this]; exact IsTwoAdicDiv.of_int _
        · exact IsTwoAdicDiv.zero 0
        · exact (IsTwoAdicDiv.of_int (-c₂)).mul_z2 (isTwoAdicDiv_RPartial M)
        · change IsTwoAdicDiv 0 (3 * (c₀ : ℚ) + (c₁ : ℚ) * p₁ - (c₂ : ℚ) * t₁)
          have : 3 * (c₀ : ℚ) + (c₁ : ℚ) * p₁ - (c₂ : ℚ) * t₁ =
              ((3 * c₀ : ℤ) : ℚ) + (c₁ : ℚ) * p₁ - (c₂ : ℚ) * t₁ := by push_cast; ring
          rw [this]
          exact ((IsTwoAdicDiv.of_int (3 * c₀)).add
            ((IsTwoAdicDiv.of_int c₁).mul_z2 (isTwoAdicDiv_RPartial M))).sub
            ((IsTwoAdicDiv.of_int c₂).mul_z2 (isTwoAdicDiv_TPartial M))
      exact hcoeff_z2.mul_z2 (hM₀ M (le_trans (le_max_right N M₀) hM))
  · push Not at hc₂
    by_cases hc₁ : c₁ ≠ 0
    · refine sym2_rs_contradiction (projMatRS' c₀ c₁) ![0, 2, 5] (projMatRS'_submatrix_det hc₁) (c₁ ^ 2) ?_
      intro N
      obtain ⟨M₀, hM₀⟩ := hrel3 N
      refine ⟨max N M₀, fun M hM => ?_⟩
      let p₁ := RPartial M (zPt 0)
      let t₁ := TPartial M (zPt 0)
      refine ⟨![1, t₁, t₁ ^ 2], rfl, ?_, ?_⟩
      · intro k; fin_cases k
        · exact IsTwoAdicDiv.of_int 1
        · exact isTwoAdicDiv_TPartial M
        · rw [sq]; exact (isTwoAdicDiv_TPartial M).mul_z2 (isTwoAdicDiv_TPartial M)
      · intro i
        have hsplit : ((projMatRS' c₀ c₁).map (Int.castRingHom ℚ) *ᵥ ![1, t₁, t₁ ^ 2]) i -
              ((c₁ ^ 2 : ℤ) : ℚ) * sym2Vec (FVec M (zPt 0)) i =
            (((projMatRS' c₀ c₁).map (Int.castRingHom ℚ) *ᵥ ![1, t₁, t₁ ^ 2]) i -
              ((c₁ ^ 2 : ℤ) : ℚ) * sym2Vec ![3, p₁, t₁] i) +
            ((c₁ ^ 2 : ℤ) : ℚ) * (sym2Vec ![3, p₁, t₁] i - sym2Vec (FVec M (zPt 0)) i) := by ring
        rw [hsplit, projMatRS'_mulVec_sub]
        refine IsTwoAdicDiv.add ?_ (IsTwoAdicDiv.int_mul (c₁ ^ 2)
          (sym2Vec_EPartial_sub_three_div (le_trans (le_max_left N M₀) hM) i))
        have hcoeff_z2 : IsTwoAdicDiv 0
            (![0, -(3 * (c₁ : ℚ)), 0, 3 * (c₀ : ℚ) - (c₁ : ℚ) * p₁, -(c₁ : ℚ) * t₁, 0] i) := by
          fin_cases i
          · exact IsTwoAdicDiv.zero 0
          · change IsTwoAdicDiv 0 (-(3 * (c₁ : ℚ)))
            have : -(3 * (c₁ : ℚ)) = ((-(3 * c₁) : ℤ) : ℚ) := by push_cast; ring
            rw [this]; exact IsTwoAdicDiv.of_int _
          · exact IsTwoAdicDiv.zero 0
          · change IsTwoAdicDiv 0 (3 * (c₀ : ℚ) - (c₁ : ℚ) * p₁)
            have : 3 * (c₀ : ℚ) - (c₁ : ℚ) * p₁ = ((3 * c₀ : ℤ) : ℚ) - (c₁ : ℚ) * p₁ := by push_cast; ring
            rw [this]; exact (IsTwoAdicDiv.of_int (3 * c₀)).sub ((IsTwoAdicDiv.of_int c₁).mul_z2 (isTwoAdicDiv_RPartial M))
          · exact (IsTwoAdicDiv.of_int (-c₁)).mul_z2 (isTwoAdicDiv_TPartial M)
          · exact IsTwoAdicDiv.zero 0
        have hrel' := hM₀ M (le_trans (le_max_right N M₀) hM)
        rw [hc₂, Int.cast_zero, zero_mul, add_zero] at hrel'
        exact hcoeff_z2.mul_z2 hrel'
    · push Not at hc₁
      have hc₀ : c₀ ≠ 0 := by tauto
      obtain ⟨M₀, hM₀⟩ := hrel3 ((3 * c₀).natAbs + 1)
      have hdiv := hM₀ M₀ le_rfl
      rw [hc₁, hc₂, Int.cast_zero, zero_mul, zero_mul, add_zero, add_zero] at hdiv
      have hdiv' : IsTwoAdicDiv ((3 * c₀).natAbs + 1) ((3 * c₀ : ℤ) : ℚ) := by
        simpa [Int.cast_mul] using hdiv
      have hdvd : (2 : ℤ) ^ ((3 * c₀).natAbs + 1) ∣ 3 * c₀ := hdiv'.int_dvd
      have hdvd_nat : 2 ^ ((3 * c₀).natAbs + 1) ∣ (3 * c₀).natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr hdvd
      have h3ne : 3 * c₀ ≠ 0 := by omega
      have hle : 2 ^ ((3 * c₀).natAbs + 1) ≤ (3 * c₀).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr h3ne) hdvd_nat
      have hlt : (3 * c₀).natAbs < 2 ^ (3 * c₀).natAbs := Nat.lt_two_pow_self
      have hlt2 : 2 ^ (3 * c₀).natAbs < 2 ^ ((3 * c₀).natAbs + 1) :=
        Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      omega

private lemma orbit_rat_sum_identity {q : ℕ} {ε : ℕ → ℕ} {a : ℕ → ℤ}
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (ε t : ℤ)) (T : ℕ) :
    (2 / 3 : ℚ) ^ T * (a T : ℚ) - (a 0 : ℚ) =
      ((q : ℚ) / 3) * ∑ t ∈ Finset.range T, (ε t : ℚ) * (2 / 3 : ℚ) ^ t := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have hstep : (2 : ℚ) * (a (T + 1) : ℚ) = 3 * (a T : ℚ) + (q : ℚ) * (ε T : ℚ) := by
      exact_mod_cast horb T
    have h1 : (2 / 3 : ℚ) ^ (T + 1) * (a (T + 1) : ℚ) - (2 / 3 : ℚ) ^ T * (a T : ℚ) =
        ((2 / 3 : ℚ) ^ T / 3) * (2 * (a (T + 1) : ℚ) - 3 * (a T : ℚ)) := by
      rw [pow_succ]; ring
    linear_combination h1 + ((2 / 3 : ℚ) ^ T / 3) * hstep

/-- **Main Theorem 2 — Unconditional Exclusion of the General Rudin–Shapiro Word from ALL
`ℤ_{(2)}`-Rational `3/2`-Orbits (`Odd q`):** -/
theorem general_rudin_shapiro_no_rational_orbit {q : ℕ} (hq : Odd q)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (rsBit t : ℤ)) :
    False := by
  have hq_pos : 1 ≤ q := by obtain ⟨k, hk⟩ := hq; omega
  have hq_ne : (q : ℤ) ≠ 0 := by omega
  refine rs_triple_linear_independent (a 0) (q : ℤ) 0 (Or.inr (Or.inl hq_ne)) ?_
  intro N
  refine ⟨N, fun M hM => ?_⟩
  have hid := orbit_rat_sum_identity horb M
  have hsum : ∑ t ∈ Finset.range M, (rsBit t : ℚ) * (2 / 3 : ℚ) ^ t = RPartial M (zPt 0) := by
    unfold RPartial zPt; simp only [pow_zero, pow_one]
  rw [hsum] at hid
  have heq : (a 0 : ℚ) * EPartial M (zPt 0) + ((q : ℤ) : ℚ) * RPartial M (zPt 0) +
      ((0 : ℤ) : ℚ) * TPartial M (zPt 0) =
      3 * ((2 / 3 : ℚ) ^ M * (a M : ℚ)) - (a 0 : ℚ) * (3 * (2 / 3 : ℚ) ^ M) := by
    rw [EPartial_eq_three_sub]; push_cast; linear_combination -3 * hid
  rw [heq]
  have hpow : IsTwoAdicDiv N ((2 / 3 : ℚ) ^ M) := (IsTwoAdicDiv.two_div_three_pow M).mono hM
  refine IsTwoAdicDiv.sub ?_ ?_
  · exact (IsTwoAdicDiv.of_int 3).mul_z2 (by simpa [mul_comm] using (IsTwoAdicDiv.of_int (a M)).mul_z2 hpow)
  · exact (IsTwoAdicDiv.of_int (a 0)).mul_z2 ((IsTwoAdicDiv.of_int 3).mul_z2 hpow)

/-- **Main Theorem 3 — Unconditional Exclusion of the General Rudin–Shapiro Word from ALL
Positive Integer `3/2`-Orbits (`q = 1`):** -/
theorem general_rudin_shapiro_no_positive_orbit
    (y : ℕ → ℕ)
    (horb : ∀ t : ℕ, 2 * y (t + 1) = 3 * y t + rsBit t) :
    False := by
  refine general_rudin_shapiro_no_rational_orbit (q := 1) (by decide : Odd 1) (fun t => (y t : ℤ)) ?_
  intro t
  have h : ((2 * y (t + 1) : ℕ) : ℤ) = ((3 * y t + rsBit t : ℕ) : ℤ) := by exact_mod_cast horb t
  simpa using h

/-- **Main Theorem 4 (Pool #78) — Unconditional Exclusion of the `RS_100` Word from ALL
`ℤ_{(2)}`-Rational `3/2`-Orbits (`Odd q`):** -/
theorem rs100_no_rational_orbit {q : ℕ} (hq : Odd q)
    (a : ℕ → ℤ)
    (horb : ∀ t : ℕ, 2 * a (t + 1) = 3 * a t + (q : ℤ) * (rs100Bit t : ℤ)) :
    False := by
  have hq_pos : 1 ≤ q := by obtain ⟨k, hk⟩ := hq; omega
  have hc2_ne : -(65 * (q : ℤ)) ≠ 0 := by omega
  refine rs_triple_linear_independent (520 * a 0 - 22 * (q : ℤ)) (325 * (q : ℤ)) (-(65 * (q : ℤ)))
    (Or.inr (Or.inr hc2_ne)) ?_
  intro N
  refine ⟨N + 4, fun M hM => ?_⟩
  let K := M / 4
  have h4K_le : 4 * K ≤ M := Nat.mul_div_le M 4
  have hM_lt : M < 4 * K + 4 := by omega
  have hN_le_4K : N ≤ 4 * K := by omega
  have hid := orbit_rat_sum_identity horb (4 * K)
  have hsumU : ∑ t ∈ Finset.range (4 * K), (rs100Bit t : ℚ) * (2 / 3 : ℚ) ^ t = UPartial (4 * K) (zPt 0) := by
    unfold UPartial zPt; simp only [pow_zero, pow_one]
  rw [hsumU] at hid
  have hU4K := rs100_exact_4M_relation K
  have htailE : IsTwoAdicDiv N (EPartial M (zPt 0) - EPartial (4 * K) (zPt 0)) := by
    have hsplit : EPartial M (zPt 0) - EPartial (4 * K) (zPt 0) =
        ∑ t ∈ Finset.Ico (4 * K) M, (2 / 3 : ℚ) ^ t := by
      unfold EPartial zPt; simp only [pow_zero, pow_one]
      rw [← Finset.sum_range_add_sum_Ico _ h4K_le]; ring
    rw [hsplit]
    refine IsTwoAdicDiv.sum _ _ _ fun t ht => ?_
    have ht' := (Finset.mem_Ico.mp ht).1
    exact (IsTwoAdicDiv.two_div_three_pow t).mono (le_trans hN_le_4K ht')
  have htailR : IsTwoAdicDiv N (RPartial M (zPt 0) - RPartial (4 * K) (zPt 0)) := by
    have hsplit : RPartial M (zPt 0) - RPartial (4 * K) (zPt 0) =
        ∑ t ∈ Finset.Ico (4 * K) M, (rsBit t : ℚ) * (2 / 3 : ℚ) ^ t := by
      unfold RPartial zPt; simp only [pow_zero, pow_one]
      rw [← Finset.sum_range_add_sum_Ico _ h4K_le]; ring
    rw [hsplit]
    refine IsTwoAdicDiv.sum _ _ _ fun t ht => ?_
    have ht' := (Finset.mem_Ico.mp ht).1
    exact IsTwoAdicDiv.int_mul (rsBit t : ℤ) ((IsTwoAdicDiv.two_div_three_pow t).mono (le_trans hN_le_4K ht'))
  have htailT : IsTwoAdicDiv N (TPartial M (zPt 0) - TPartial (4 * K) (zPt 0)) := by
    have hsplit : TPartial M (zPt 0) - TPartial (4 * K) (zPt 0) =
        ∑ t ∈ Finset.Ico (4 * K) M, (rsBit (2 * t + 1) : ℚ) * (2 / 3 : ℚ) ^ t := by
      unfold TPartial zPt; simp only [pow_zero, pow_one]
      rw [← Finset.sum_range_add_sum_Ico _ h4K_le]; ring
    rw [hsplit]
    refine IsTwoAdicDiv.sum _ _ _ fun t ht => ?_
    have ht' := (Finset.mem_Ico.mp ht).1
    exact IsTwoAdicDiv.int_mul (rsBit (2 * t + 1) : ℤ)
      ((IsTwoAdicDiv.two_div_three_pow t).mono (le_trans hN_le_4K ht'))
  have h4K_eq : ((520 * a 0 - 22 * (q : ℤ) : ℤ) : ℚ) * EPartial (4 * K) (zPt 0) +
      ((325 * (q : ℤ) : ℤ) : ℚ) * RPartial (4 * K) (zPt 0) +
      ((-(65 * (q : ℤ)) : ℤ) : ℚ) * TPartial (4 * K) (zPt 0) =
      1560 * ((2 / 3 : ℚ) ^ (4 * K) * (a (4 * K) : ℚ)) -
        520 * (a 0 : ℚ) * (3 * (2 / 3 : ℚ) ^ (4 * K)) := by
    have hE4K := EPartial_eq_three_sub (4 * K)
    push_cast
    linear_combination -1560 * hid - (q : ℚ) * hU4K + (520 * (a 0 : ℚ)) * hE4K
  have h4K_div : IsTwoAdicDiv N
      (((520 * a 0 - 22 * (q : ℤ) : ℤ) : ℚ) * EPartial (4 * K) (zPt 0) +
       ((325 * (q : ℤ) : ℤ) : ℚ) * RPartial (4 * K) (zPt 0) +
       ((-(65 * (q : ℤ)) : ℤ) : ℚ) * TPartial (4 * K) (zPt 0)) := by
    rw [h4K_eq]
    have hpow : IsTwoAdicDiv N ((2 / 3 : ℚ) ^ (4 * K)) := (IsTwoAdicDiv.two_div_three_pow (4 * K)).mono hN_le_4K
    refine IsTwoAdicDiv.sub ?_ ?_
    · exact (IsTwoAdicDiv.of_int 1560).mul_z2
        (by simpa [mul_comm] using (IsTwoAdicDiv.of_int (a (4 * K))).mul_z2 hpow)
    · have : 520 * (a 0 : ℚ) * (3 * (2 / 3 : ℚ) ^ (4 * K)) =
          ((1560 * a 0 : ℤ) : ℚ) * (2 / 3 : ℚ) ^ (4 * K) := by push_cast; ring
      rw [this]; exact IsTwoAdicDiv.int_mul (1560 * a 0) hpow
  have hfull : ((520 * a 0 - 22 * (q : ℤ) : ℤ) : ℚ) * EPartial M (zPt 0) +
      ((325 * (q : ℤ) : ℤ) : ℚ) * RPartial M (zPt 0) +
      ((-(65 * (q : ℤ)) : ℤ) : ℚ) * TPartial M (zPt 0) =
      (((520 * a 0 - 22 * (q : ℤ) : ℤ) : ℚ) * EPartial (4 * K) (zPt 0) +
       ((325 * (q : ℤ) : ℤ) : ℚ) * RPartial (4 * K) (zPt 0) +
       ((-(65 * (q : ℤ)) : ℤ) : ℚ) * TPartial (4 * K) (zPt 0)) +
      ((520 * a 0 - 22 * (q : ℤ) : ℤ) : ℚ) * (EPartial M (zPt 0) - EPartial (4 * K) (zPt 0)) +
      ((325 * (q : ℤ) : ℤ) : ℚ) * (RPartial M (zPt 0) - RPartial (4 * K) (zPt 0)) +
      ((-(65 * (q : ℤ)) : ℤ) : ℚ) * (TPartial M (zPt 0) - TPartial (4 * K) (zPt 0)) := by ring
  rw [hfull]
  exact ((h4K_div.add (IsTwoAdicDiv.int_mul _ htailE)).add
    (IsTwoAdicDiv.int_mul _ htailR)).add (IsTwoAdicDiv.int_mul _ htailT)

/-- **Main Theorem 5 (Pool #78) — Unconditional Exclusion of the `RS_100` Word from ALL
Positive Integer `3/2`-Orbits (`q = 1`):** -/
theorem rs100_no_positive_orbit
    (y : ℕ → ℕ)
    (horb : ∀ t : ℕ, 2 * y (t + 1) = 3 * y t + rs100Bit t) :
    False := by
  refine rs100_no_rational_orbit (q := 1) (by decide : Odd 1) (fun t => (y t : ℤ)) ?_
  intro t
  have h : ((2 * y (t + 1) : ℕ) : ℤ) = ((3 * y t + rs100Bit t : ℕ) : ℤ) := by exact_mod_cast horb t
  simpa using h

end RudinShapiro100AndGeneralRSSym2MahlerExclusion
