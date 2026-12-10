import Mathlib

/-!
# GA-1 Co-Evolutionary Leash Theorems

Kernel-verified Lean 4 formalization of the five theorem groups established in the
Co-Evolutionary Leash investigation for Benchmark B (`2 y_{t+1} = 3 y_t + ε_t`):

1. **Group 1 (`div_two_X_sub_three_linf_contraction`):**
   Division by `(2 X - 3)` in `ℤ[X]` is an `ℓ_∞`-contraction: if every coefficient of
   `(2 X - 3) * P` has absolute value `≤ B`, then every coefficient of `P` has absolute value `≤ B`.
2. **Group 2 (Complete Two-Branch Sharpened Theorem C):**
   - `sharpened_theorem_C_branch1`: Nonzero `Z_0(c)` on `c ∈ ker(W_{L, r})` forces
     `2^(L + (r - 1)) ≤ r * B * 3^(r - 1) * (y 0 + 1)`.
   - `sharpened_theorem_C_branch2`: Vanishing `Z_L(c) = 0` with `P_c(3/2) ≠ 0` and Mahler tail
     `y_t = (3/2)^t * α - R_t` (`α ≥ 1`, `0 ≤ R_t ≤ 1`) forces `(3/2)^L ≤ r * B * 2^(r - 1)`.
   - `sharpened_theorem_C_threshold`: Exact arithmetic verification `2^1000 < 3^631` and
     `2^271 < 3^171`, implying `1 - 1 / log₂ 3 > 369/1000` and `1 / (log₂ 3 - 1) < 171/100`.
3. **Group 3 (`filtration_lambda_00_iff`):**
   Exact 3-layer filtration characterization for `c = (2 S - 3 I) q`:
   `q ∈ ker(W^+_{L, r})` iff `c ∈ ker(W_{L, r}) ∧ Z_0(c) = 0`, and unconditionally `P_c(3/2) = 0`
   and `Z_j(c) = 0` for all `j ≤ L`.
4. **Group 4 (`bordered_det_dvd_two_pow` & `minor_bound_singularity_rowspace`):**
   - For any `(L + 1)`-index embedding `idx : Fin (L + 1) → ℕ` and cofactor vector
     `c ∈ ker(W_{L, idx})`, `2^L ∣ ∑ i, c i * y (idx i)`, so `|∑ i, c i * y (idx i)| < 2^L`
     forces `∑ i, c i * y (idx i) = 0`.
   - If `y_i = ∑_{j < L} α_j ε_{i+j}` for all `i < L + 2`, there exists `β : Fin (L + 1) → ℚ`
     with `∑ β_j (3/2)^j = -1` (hence `β ≠ 0`) annihilating all `L + 1` rows of `W_{L+1, L+1}`,
     forcing `det(W_{L+1, L+1}) = 0`.
5. **Group 5 (Theorem A2 Codimension-1 Rowspace Exclusion & Theorem A1 Sherman–Morrison):**
   - `codim_one_rowspace_exclusion_nonzero`: If `y_i = c_0 + ∑_{j < L} α_j ε_{i+j}` for all
     `i < r` (`r ≥ 3`, `L ≥ 1`), there exists `γ` supported on `Fin (L + 2)` annihilating
     `ε_{i+j}` for all `i + 2 < r` with `∑_{j < L+2} γ_j (3/2)^j = -1/2 ≠ 0` (hence `γ ≠ 0`).
   - `sherman_morrison_rank_one_solve` & `sherman_morrison_adjugate_identity`: Exact field and
     cleared-denominator adjugate rank-1 Sherman–Morrison elimination identities with scalar
     denominator `Δ_C ≠ 0`.
-/

namespace CoEvolutionaryLeashTheorems

/-! ## Group 1: `ℓ_∞`-Contraction Under Division by `(2 X - 3)` -/

/-- **Group 1 (`div_two_X_sub_three_linf_contraction`):**
For any integer polynomial `P : Polynomial ℤ` and `B : ℕ`, if every coefficient of
`(2 * X - 3) * P` has absolute value `≤ B`, then every coefficient of `P` has absolute value `≤ B`. -/
theorem div_two_X_sub_three_linf_contraction (P : Polynomial ℤ) (B : ℕ)
    (hQ : ∀ j, |((2 * Polynomial.X - Polynomial.C 3) * P).coeff j| ≤ (B : ℤ)) :
    ∀ j, |P.coeff j| ≤ (B : ℤ) := by
  have hcoeff0 : ((2 * Polynomial.X - Polynomial.C 3) * P).coeff 0 = -3 * P.coeff 0 := by
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, mul_zero, zero_sub, Polynomial.coeff_C_mul]
    ring
  have hcoeff_succ : ∀ k, ((2 * Polynomial.X - Polynomial.C 3) * P).coeff (k + 1) =
      2 * P.coeff k - 3 * P.coeff (k + 1) := by
    intro k
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  intro j
  induction j with
  | zero =>
    have h0 := hQ 0
    rw [hcoeff0, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)] at h0
    have hnonneg : (0 : ℤ) ≤ |P.coeff 0| := abs_nonneg _
    omega
  | succ k ih =>
    have hk := hQ (k + 1)
    rw [hcoeff_succ k] at hk
    have h3 : 3 * |P.coeff (k + 1)| = |2 * P.coeff k - (2 * P.coeff k - 3 * P.coeff (k + 1))| := by
      have hring : 2 * P.coeff k - (2 * P.coeff k - 3 * P.coeff (k + 1)) = 3 * P.coeff (k + 1) := by
        ring
      rw [hring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)]
    have htri : |2 * P.coeff k - (2 * P.coeff k - 3 * P.coeff (k + 1))| ≤
        |2 * P.coeff k| + |2 * P.coeff k - 3 * P.coeff (k + 1)| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at htri
    omega

/-! ## Group 2: Complete Two-Branch Sharpened Theorem C -/

private lemma orbit_kernel_divisibility (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L r : ℕ) (idx : Fin r → ℕ) (c : Fin r → ℤ)
    (hker : ∀ j < L, ∑ i : Fin r, c i * (ε (idx i + j) : ℤ) = 0) :
    (2 : ℤ) ^ L * (∑ i : Fin r, c i * (y (idx i + L) : ℤ)) =
      (3 : ℤ) ^ L * (∑ i : Fin r, c i * (y (idx i) : ℤ)) ∧
    (2 : ℤ) ^ L ∣ (∑ i : Fin r, c i * (y (idx i) : ℤ)) := by
  have hmain : ∀ k ≤ L,
      (2 : ℤ) ^ k * (∑ i : Fin r, c i * (y (idx i + k) : ℤ)) =
        (3 : ℤ) ^ k * (∑ i : Fin r, c i * (y (idx i) : ℤ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < L := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hm)
      have hstep : 2 * (∑ i : Fin r, c i * (y (idx i + (m + 1)) : ℤ)) =
          3 * (∑ i : Fin r, c i * (y (idx i + m) : ℤ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hsum : ∑ i : Fin r, (2 : ℤ) * (c i * (y (idx i + (m + 1)) : ℤ)) =
            ∑ i : Fin r, (3 * (c i * (y (idx i + m) : ℤ)) + c i * (ε (idx i + m) : ℤ)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hr : (2 : ℤ) * y (idx i + m + 1) = 3 * y (idx i + m) + ε (idx i + m) := by
            exact_mod_cast hrec (idx i + m)
          have hadd : idx i + (m + 1) = idx i + m + 1 := by omega
          rw [hadd]
          calc (2 : ℤ) * (c i * y (idx i + m + 1)) = c i * (2 * y (idx i + m + 1)) := by ring
            _ = c i * (3 * y (idx i + m) + ε (idx i + m)) := by rw [hr]
            _ = 3 * (c i * y (idx i + m)) + c i * ε (idx i + m) := by ring
        rw [hsum, Finset.sum_add_distrib, hker m hm, add_zero]
      calc (2 : ℤ) ^ (m + 1) * (∑ i : Fin r, c i * (y (idx i + (m + 1)) : ℤ))
          = 2 ^ m * (2 * (∑ i : Fin r, c i * (y (idx i + (m + 1)) : ℤ))) := by
            rw [pow_succ]; ring
        _ = 2 ^ m * (3 * (∑ i : Fin r, c i * (y (idx i + m) : ℤ))) := by rw [hstep]
        _ = 3 * (2 ^ m * (∑ i : Fin r, c i * (y (idx i + m) : ℤ))) := by ring
        _ = 3 * (3 ^ m * (∑ i : Fin r, c i * (y (idx i) : ℤ))) := by rw [ih']
        _ = 3 ^ (m + 1) * (∑ i : Fin r, c i * (y (idx i) : ℤ)) := by rw [pow_succ]; ring
  have hL := hmain L le_rfl
  refine ⟨hL, ?_⟩
  have hdvd : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ L * (∑ i : Fin r, c i * (y (idx i) : ℤ)) := ⟨_, hL.symm⟩
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  exact h23.pow.dvd_of_dvd_mul_left hdvd

private lemma orbit_upper_bound (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t) :
    ∀ t, 2 ^ t * (y t + 1) ≤ 3 ^ t * (y 0 + 1) := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
    have hk := hrec k
    have he := heps k
    have hstep : 2 * (y (k + 1) + 1) ≤ 3 * (y k + 1) := by omega
    calc 2 ^ (k + 1) * (y (k + 1) + 1)
        = 2 ^ k * (2 * (y (k + 1) + 1)) := by rw [pow_succ]; ring
      _ ≤ 2 ^ k * (3 * (y k + 1)) := Nat.mul_le_mul_left (2 ^ k) hstep
      _ = 3 * (2 ^ k * (y k + 1)) := by ring
      _ ≤ 3 * (3 ^ k * (y 0 + 1)) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (k + 1) * (y 0 + 1) := by rw [pow_succ]; ring

/-- **Group 2a (`sharpened_theorem_C_branch1`):**
If `c ∈ ker(W_{L, r})` with `|c i| ≤ B` and `Z_0(c) = ∑ c_i y_i ≠ 0`, then
`2^(L + (r - 1)) ≤ r * B * 3^(r - 1) * (y 0 + 1)`. -/
theorem sharpened_theorem_C_branch1 (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L r : ℕ) (c : Fin r → ℤ) (B : ℕ)
    (hker : ∀ j < L, ∑ i : Fin r, c i * (ε (i.val + j) : ℤ) = 0)
    (hB : ∀ i : Fin r, |c i| ≤ (B : ℤ))
    (hZ0_ne : ∑ i : Fin r, c i * (y i.val : ℤ) ≠ 0) :
    (2 : ℤ) ^ (L + (r - 1)) ≤ (r : ℤ) * B * 3 ^ (r - 1) * (y 0 + 1) := by
  have hdvd := (orbit_kernel_divisibility y ε hrec L r (fun i => i.val) c hker).2
  have hdvd_abs : (2 : ℤ) ^ L ∣ |∑ i : Fin r, c i * (y i.val : ℤ)| := by
    rcases le_or_gt 0 (∑ i : Fin r, c i * (y i.val : ℤ)) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
  have h2L_le : (2 : ℤ) ^ L ≤ |∑ i : Fin r, c i * (y i.val : ℤ)| :=
    Int.le_of_dvd (abs_pos.mpr hZ0_ne) hdvd_abs
  have hub := orbit_upper_bound y ε heps hrec
  have h2rm1_bound : ∀ i : Fin r, (2 : ℤ) ^ (r - 1) * (y i.val : ℤ) ≤ 3 ^ (r - 1) * (y 0 + 1) := by
    intro i
    have hi : i.val ≤ r - 1 := Nat.le_sub_one_of_lt i.isLt
    have h1 : 2 ^ (r - 1) * y i.val ≤ 2 ^ (r - 1) * (y i.val + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h2 : 2 ^ (r - 1) * (y i.val + 1) = 2 ^ (r - 1 - i.val) * (2 ^ i.val * (y i.val + 1)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
    have h3 : 2 ^ (r - 1 - i.val) * (2 ^ i.val * (y i.val + 1)) ≤
        3 ^ (r - 1 - i.val) * (3 ^ i.val * (y 0 + 1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (hub i.val)
    have h4 : 3 ^ (r - 1 - i.val) * (3 ^ i.val * (y 0 + 1)) = 3 ^ (r - 1) * (y 0 + 1) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
    have hnat : 2 ^ (r - 1) * y i.val ≤ 3 ^ (r - 1) * (y 0 + 1) := by omega
    exact_mod_cast hnat
  calc (2 : ℤ) ^ (L + (r - 1))
      = 2 ^ (r - 1) * 2 ^ L := by rw [pow_add, mul_comm]
    _ ≤ 2 ^ (r - 1) * |∑ i : Fin r, c i * (y i.val : ℤ)| :=
        mul_le_mul_of_nonneg_left h2L_le (by positivity)
    _ ≤ 2 ^ (r - 1) * ∑ i : Fin r, |c i * (y i.val : ℤ)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin r, (2 : ℤ) ^ (r - 1) * (|c i| * (y i.val : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ y i.val)]
    _ ≤ ∑ i : Fin r, (B : ℤ) * (3 ^ (r - 1) * (y 0 + 1)) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        calc (2 : ℤ) ^ (r - 1) * (|c i| * (y i.val : ℤ))
            = |c i| * ((2 : ℤ) ^ (r - 1) * (y i.val : ℤ)) := by ring
          _ ≤ (B : ℤ) * (3 ^ (r - 1) * (y 0 + 1)) :=
              mul_le_mul (hB i) (h2rm1_bound i) (by positivity) (by positivity)
    _ = (r : ℤ) * B * 3 ^ (r - 1) * (y 0 + 1) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- **Group 2b (`sharpened_theorem_C_branch2`):**
Using the Mahler tail representation `y_t = (3/2)^t * α - R_t` (`1 ≤ α`, `0 ≤ R_t ≤ 1`),
if `∑ c_i y_{i+L} = 0`, `|c i| ≤ B`, and `P_c(3/2) ≠ 0`, then `(3/2 : ℝ)^L ≤ r * B * 2^(r - 1)`. -/
theorem sharpened_theorem_C_branch2 (y : ℕ → ℕ) (α : ℝ) (R : ℕ → ℝ)
    (hα : 1 ≤ α)
    (hR : ∀ t, 0 ≤ R t ∧ R t ≤ 1)
    (htail : ∀ t, (y t : ℝ) = (3 / 2 : ℝ) ^ t * α - R t)
    (L r : ℕ) (c : Fin r → ℤ) (B : ℕ)
    (hZL : ∑ i : Fin r, (c i : ℝ) * (y (i.val + L) : ℝ) = 0)
    (hB : ∀ i : Fin r, |c i| ≤ (B : ℤ))
    (hPne : ∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val ≠ 0) :
    (3 / 2 : ℝ) ^ L ≤ (r : ℝ) * B * 2 ^ (r - 1) := by
  have hsplit : (3 / 2 : ℝ) ^ L * α * (∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) =
      ∑ i : Fin r, (c i : ℝ) * R (i.val + L) := by
    have h1 : ∑ i : Fin r, (c i : ℝ) * (y (i.val + L) : ℝ) =
        (3 / 2 : ℝ) ^ L * α * (∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) -
        ∑ i : Fin r, (c i : ℝ) * R (i.val + L) := by
      have hterm : ∀ i : Fin r, (c i : ℝ) * (y (i.val + L) : ℝ) =
          (3 / 2 : ℝ) ^ L * α * ((c i : ℝ) * (3 / 2 : ℝ) ^ i.val) -
          (c i : ℝ) * R (i.val + L) := by
        intro i
        rw [htail (i.val + L), pow_add]
        ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hR_bound : |∑ i : Fin r, (c i : ℝ) * R (i.val + L)| ≤ (r : ℝ) * B := by
    calc |∑ i : Fin r, (c i : ℝ) * R (i.val + L)|
        ≤ ∑ i : Fin r, |(c i : ℝ) * R (i.val + L)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin r, (B : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (hR (i.val + L)).1]
          have hBi : |(c i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB i
          calc |(c i : ℝ)| * R (i.val + L) ≤ (B : ℝ) * 1 :=
                mul_le_mul hBi (hR (i.val + L)).2 (hR (i.val + L)).1 (by positivity)
            _ = (B : ℝ) := mul_one _
      _ = (r : ℝ) * B := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  -- Clear denominators in P_c(3/2): 2^(r - 1) * P_c(3/2) is a nonzero integer.
  let M : ℤ := ∑ i : Fin r, c i * (3 ^ i.val * 2 ^ (r - 1 - i.val))
  have hM_cast : (M : ℝ) = (2 : ℝ) ^ (r - 1) * (∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) := by
    rw [Finset.mul_sum]
    push_cast [M]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hi : i.val ≤ r - 1 := Nat.le_sub_one_of_lt i.isLt
    have hpow : (2 : ℝ) ^ (r - 1) = 2 ^ (r - 1 - i.val) * 2 ^ i.val := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    rw [div_pow, hpow]
    have h2i : (2 : ℝ) ^ i.val ≠ 0 := by positivity
    field_simp [h2i]
  have hM_ne : M ≠ 0 := by
    intro hM0
    have h0 : (M : ℝ) = 0 := by exact_mod_cast hM0
    rw [hM_cast] at h0
    have h2pos : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
    exact hPne ((mul_eq_zero.mp h0).resolve_left h2pos)
  have h1_le_absM : (1 : ℝ) ≤ |(M : ℝ)| := by
    have h1z : (1 : ℤ) ≤ |M| := Int.one_le_abs hM_ne
    exact_mod_cast h1z
  rw [hM_cast, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r - 1))] at h1_le_absM
  have hprod_le : (3 / 2 : ℝ) ^ L * α * |∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| ≤
      (r : ℝ) * B := by
    have hpos : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ L * α := by positivity
    calc (3 / 2 : ℝ) ^ L * α * |∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val|
        = |(3 / 2 : ℝ) ^ L * α * (∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val)| := by
          rw [abs_mul, abs_of_nonneg hpos]
      _ = |∑ i : Fin r, (c i : ℝ) * R (i.val + L)| := by rw [hsplit]
      _ ≤ (r : ℝ) * B := hR_bound
  have hstep1 : (3 / 2 : ℝ) ^ L * |∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| ≤ (r : ℝ) * B := by
    have hle : (3 / 2 : ℝ) ^ L * 1 * |∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| ≤
        (3 / 2 : ℝ) ^ L * α * |∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val| := by
      gcongr
    linarith
  calc (3 / 2 : ℝ) ^ L
      = (3 / 2 : ℝ) ^ L * 1 := (mul_one _).symm
    _ ≤ (3 / 2 : ℝ) ^ L * ((2 : ℝ) ^ (r - 1) * |∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val|) :=
        mul_le_mul_of_nonneg_left h1_le_absM (by positivity)
    _ = (2 : ℝ) ^ (r - 1) * ((3 / 2 : ℝ) ^ L * |∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val|) := by
        ring
    _ ≤ (2 : ℝ) ^ (r - 1) * ((r : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = (r : ℝ) * B * 2 ^ (r - 1) := by ring

/-- **Group 2b' (`mahler_tail_exists`):**
Constructs the Mahler tail representation `y_t = (3/2)^t * α - R_t` (`1 ≤ α`, `0 ≤ R_t ≤ 1`)
directly via `tsum` from the bare recurrence `2 * y (t + 1) = 3 * y t + ε t` (`ε t ≤ 1`, `1 ≤ y 0`). -/
theorem mahler_tail_exists (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0) :
    ∃ (α : ℝ) (R : ℕ → ℝ),
      1 ≤ α ∧
      (∀ t, 0 ≤ R t ∧ R t ≤ 1) ∧
      (∀ t, (y t : ℝ) = (3 / 2 : ℝ) ^ t * α - R t) := by
  have hgeom_summable : Summable (fun m : ℕ => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3 : ℝ)
  have hterm_summable : ∀ t : ℕ, Summable (fun m : ℕ => (ε (t + m) : ℝ) / 3 * (2 / 3 : ℝ) ^ m) := by
    intro t
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hgeom_summable
    have he : (ε (t + m) : ℝ) ≤ 1 := by exact_mod_cast heps (t + m)
    have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ m := by positivity
    nlinarith
  let R : ℕ → ℝ := fun t => ∑' m : ℕ, (ε (t + m) : ℝ) / 3 * (2 / 3 : ℝ) ^ m
  let α : ℝ := (y 0 : ℝ) + R 0
  have hR_bounds : ∀ t, 0 ≤ R t ∧ R t ≤ 1 := by
    intro t
    constructor
    · exact tsum_nonneg (fun m => by positivity)
    · calc R t ≤ ∑' m : ℕ, (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ m := by
            refine (hterm_summable t).tsum_le_tsum (fun m => ?_) hgeom_summable
            have he : (ε (t + m) : ℝ) ≤ 1 := by exact_mod_cast heps (t + m)
            have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ m := by positivity
            nlinarith
        _ = (1 / 3 : ℝ) * ∑' m : ℕ, (2 / 3 : ℝ) ^ m := tsum_mul_left
        _ = (1 / 3 : ℝ) * (1 - (2 / 3 : ℝ))⁻¹ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 1 := by norm_num
  have hα : 1 ≤ α := by
    have hy0' : (1 : ℝ) ≤ (y 0 : ℝ) := by exact_mod_cast hy0
    linarith [(hR_bounds 0).1]
  have hR_step : ∀ t, R t = (ε t : ℝ) / 3 + (2 / 3 : ℝ) * R (t + 1) := by
    intro t
    dsimp only [R]
    rw [(hterm_summable t).tsum_eq_zero_add]
    simp only [add_zero, pow_zero, mul_one]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    have hidx : t + (m + 1) = t + 1 + m := by omega
    rw [hidx, pow_succ]
    ring
  have htail : ∀ t, (y t : ℝ) = (3 / 2 : ℝ) ^ t * α - R t := by
    intro t
    induction t with
    | zero =>
      dsimp only [α]
      simp
    | succ k ih =>
      have hr : (2 : ℝ) * y (k + 1) = 3 * y k + ε k := by exact_mod_cast hrec k
      have hRs := hR_step k
      rw [pow_succ]
      linarith
  exact ⟨α, R, hα, hR_bounds, htail⟩

/-- **Group 2b'' (`sharpened_theorem_C_branch2_from_rec`):**
Self-contained Branch 2 of Sharpened Theorem C derived directly from the bare recurrence
`2 * y (t + 1) = 3 * y t + ε t` (`ε t ≤ 1`, `1 ≤ y 0`) via `mahler_tail_exists`. -/
theorem sharpened_theorem_C_branch2_from_rec (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (L r : ℕ) (c : Fin r → ℤ) (B : ℕ)
    (hZL : ∑ i : Fin r, c i * (y (i.val + L) : ℤ) = 0)
    (hB : ∀ i : Fin r, |c i| ≤ (B : ℤ))
    (hPne : ∑ i : Fin r, (c i : ℝ) * (3 / 2 : ℝ) ^ i.val ≠ 0) :
    (3 / 2 : ℝ) ^ L ≤ (r : ℝ) * B * 2 ^ (r - 1) := by
  obtain ⟨α, R, hα, hR, htail⟩ := mahler_tail_exists y ε heps hrec hy0
  have hZL_real : ∑ i : Fin r, (c i : ℝ) * (y (i.val + L) : ℝ) = 0 := by
    exact_mod_cast hZL
  exact sharpened_theorem_C_branch2 y α R hα hR htail L r c B hZL_real hB hPne

private lemma log_mul_lt_of_pow_lt {a b m n : ℕ} (ha : 0 < a) (h : a ^ m < b ^ n) :
    (m : ℝ) * Real.log (a : ℝ) < (n : ℝ) * Real.log (b : ℝ) := by
  have hr : ((a ^ m : ℕ) : ℝ) < ((b ^ n : ℕ) : ℝ) := Nat.cast_lt.mpr h
  rw [Nat.cast_pow, Nat.cast_pow] at hr
  have ha' : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hlt := Real.log_lt_log (pow_pos ha' m) hr
  rwa [Real.log_pow, Real.log_pow] at hlt

/-- **Group 2c (`sharpened_theorem_C_threshold`):**
Exact arithmetic verification `2^1000 < 3^631` and `2^271 < 3^171`, establishing
`1 - 1 / log₂ 3 > 369/1000` (Sharpened Theorem C linear complexity threshold `≈ 0.369070246`)
and `1 / (log₂ 3 - 1) < 171/100` (zero-gap constant `≈ 1.70951129`). -/
theorem sharpened_theorem_C_threshold :
    (2 : ℕ) ^ 1000 < 3 ^ 631 ∧
    (2 : ℕ) ^ 271 < 3 ^ 171 ∧
    (369 : ℝ) / 1000 < 1 - 1 / Real.logb 2 3 ∧
    1 / (Real.logb 2 3 - 1) < (171 : ℝ) / 100 := by
  have h1 : (2 : ℕ) ^ 1000 < 3 ^ 631 := by
    have ha : (2 : ℕ) ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 250 < 3 ^ 158 * 3 ^ 158 * 3 ^ 158 * 3 ^ 157 := by
      norm_num
    have hL : (2 : ℕ) ^ 1000 = 2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 250 := by
      rw [← pow_add, ← pow_add, ← pow_add]
    have hR : (3 : ℕ) ^ 631 = 3 ^ 158 * 3 ^ 158 * 3 ^ 158 * 3 ^ 157 := by
      rw [← pow_add, ← pow_add, ← pow_add]
    omega
  have h2 : (2 : ℕ) ^ 271 < 3 ^ 171 := by
    have ha : (2 : ℕ) ^ 136 * 2 ^ 135 < 3 ^ 86 * 3 ^ 85 := by norm_num
    have hL : (2 : ℕ) ^ 271 = 2 ^ 136 * 2 ^ 135 := by rw [← pow_add]
    have hR : (3 : ℕ) ^ 171 = 3 ^ 86 * 3 ^ 85 := by rw [← pow_add]
    omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_gt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlogb_gt1 : 1 < Real.logb 2 3 := by
    rw [Real.logb, one_lt_div hlog2_pos]
    exact hlog3_gt
  have h1log : (1000 : ℝ) * Real.log 2 < 631 * Real.log 3 := by
    simpa only [Nat.cast_ofNat] using log_mul_lt_of_pow_lt (by norm_num) h1
  have hlogb1 : (1000 : ℝ) / 631 < Real.logb 2 3 := by
    rw [Real.logb, div_lt_div_iff₀ (by norm_num) hlog2_pos]
    linarith
  have h2log : (271 : ℝ) * Real.log 2 < 171 * Real.log 3 := by
    simpa only [Nat.cast_ofNat] using log_mul_lt_of_pow_lt (by norm_num) h2
  have hlogb2 : (271 : ℝ) / 171 < Real.logb 2 3 := by
    rw [Real.logb, div_lt_div_iff₀ (by norm_num) hlog2_pos]
    linarith
  refine ⟨h1, h2, ?_, ?_⟩
  · have hinv : 1 / Real.logb 2 3 < 631 / 1000 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith

/-! ## Group 3: Exact 3-Layer Filtration Characterization -/

/-- The `(2 S - 3 I)` shift-difference operator mapping `q : Fin s → ℤ` to `c : Fin (s + 1) → ℤ`:
`c 0 = -3 q 0`, `c i = 2 q (i - 1) - 3 q i`, `c s = 2 q (s - 1)`. -/
def shiftDiffOp {s : ℕ} (q : Fin s → ℤ) : Fin (s + 1) → ℤ := fun i =>
  (if h1 : 0 < i.val then 2 * q ⟨i.val - 1, by omega⟩ else 0) -
  (if h2 : i.val < s then 3 * q ⟨i.val, h2⟩ else 0)

private lemma shiftDiffOp_sum {R : Type*} [CommRing R] {s : ℕ} (q : Fin s → ℤ) (f : ℕ → R) :
    ∑ i : Fin (s + 1), (shiftDiffOp q i : R) * f i.val =
      ∑ k : Fin s, (q k : R) * (2 * f (k.val + 1) - 3 * f k.val) := by
  have hsplit : ∑ i : Fin (s + 1), (shiftDiffOp q i : R) * f i.val =
      (∑ i : Fin (s + 1), (if h1 : 0 < i.val then 2 * (q ⟨i.val - 1, by omega⟩ : R) * f i.val else 0)) -
      (∑ i : Fin (s + 1), (if h2 : i.val < s then 3 * (q ⟨i.val, h2⟩ : R) * f i.val else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [shiftDiffOp]
    split_ifs <;> push_cast <;> ring
  rw [hsplit]
  have h1 : ∑ i : Fin (s + 1), (if h1 : 0 < i.val then 2 * (q ⟨i.val - 1, by omega⟩ : R) * f i.val else 0) =
      ∑ k : Fin s, 2 * (q k : R) * f (k.val + 1) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.succ_pos, ↓reduceDIte, Fin.eta]
  have h2 : ∑ i : Fin (s + 1), (if h2 : i.val < s then 3 * (q ⟨i.val, h2⟩ : R) * f i.val else 0) =
      ∑ k : Fin s, 3 * (q k : R) * f k.val := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.eta]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => by ring)

/-- **Group 3 (`filtration_lambda_00_iff`):**
Exact 3-layer filtration characterization for `c = shiftDiffOp q` (`r = s + 1`):
1. Unconditionally `P_c(3/2) = 0`.
2. `q ∈ ker(W^+_{L, r})` (i.e., `∀ j ≤ L, ∑ k, q k * ε (k + j) = 0`) if and only if
   `c ∈ ker(W_{L, r}) ∧ Z_0(c) = 0`, and either condition implies `Z_j(c) = 0` for all `j ≤ L`. -/
theorem filtration_lambda_00_iff (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L s : ℕ) (q : Fin s → ℤ) :
    let c := shiftDiffOp q
    (∑ i : Fin (s + 1), (c i : ℚ) * (3 / 2 : ℚ) ^ i.val = 0) ∧
    ((∀ j ≤ L, ∑ k : Fin s, q k * (ε (k.val + j) : ℤ) = 0) ↔
      ((∀ j < L, ∑ i : Fin (s + 1), c i * (ε (i.val + j) : ℤ) = 0) ∧
       (∑ i : Fin (s + 1), c i * (y i.val : ℤ) = 0))) ∧
    ((∀ j ≤ L, ∑ k : Fin s, q k * (ε (k.val + j) : ℤ) = 0) →
      ∀ j ≤ L, ∑ i : Fin (s + 1), c i * (y (i.val + j) : ℤ) = 0) := by
  intro c
  have hZj : ∀ j, ∑ i : Fin (s + 1), c i * (y (i.val + j) : ℤ) =
      ∑ k : Fin s, q k * (ε (k.val + j) : ℤ) := by
    intro j
    have hs := shiftDiffOp_sum (R := ℤ) q (fun t => (y (t + j) : ℤ))
    simp only [Int.cast_id] at hs
    rw [hs]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hr : (2 : ℤ) * y (k.val + j + 1) = 3 * y (k.val + j) + ε (k.val + j) := by
      exact_mod_cast hrec (k.val + j)
    have hadd : k.val + 1 + j = k.val + j + 1 := by omega
    rw [hadd]
    have hdiff : (2 : ℤ) * y (k.val + j + 1) - 3 * y (k.val + j) = ε (k.val + j) := by linarith
    rw [hdiff]
  refine ⟨?_, ?_, ?_⟩
  · -- P_c(3/2) = 0
    have hs := shiftDiffOp_sum (R := ℚ) q (fun t => (3 / 2 : ℚ) ^ t)
    rw [hs]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [pow_succ]; ring
  · -- Exact iff: q ∈ ker(W^+_{L, r}) ↔ c ∈ ker(W_{L, r}) ∧ Z_0(c) = 0
    constructor
    · intro hq
      constructor
      · intro j hj
        have hstep : ∑ i : Fin (s + 1), c i * (ε (i.val + j) : ℤ) =
            2 * (∑ i : Fin (s + 1), c i * (y (i.val + (j + 1)) : ℤ)) -
            3 * (∑ i : Fin (s + 1), c i * (y (i.val + j) : ℤ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hr : (2 : ℤ) * y (i.val + j + 1) = 3 * y (i.val + j) + ε (i.val + j) := by
            exact_mod_cast hrec (i.val + j)
          have hadd : i.val + (j + 1) = i.val + j + 1 := by omega
          rw [hadd]
          have hci := congr_arg (c i * ·) hr
          linarith
        rw [hstep, hZj (j + 1), hZj j, hq (j + 1) (by omega), hq j (by omega)]
        ring
      · rw [show (∑ i : Fin (s + 1), c i * (y i.val : ℤ)) =
            ∑ i : Fin (s + 1), c i * (y (i.val + 0) : ℤ) by simp]
        rw [hZj 0]
        simpa using hq 0 (Nat.zero_le L)
    · rintro ⟨hker, hZ0⟩ j hj
      rw [← hZj j]
      have hdiv := (orbit_kernel_divisibility y ε hrec j (s + 1) (fun i => i.val) c
        (fun m hm => hker m (lt_of_lt_of_le hm hj))).1
      rw [hZ0, mul_zero] at hdiv
      have h2j : (2 : ℤ) ^ j ≠ 0 := by positivity
      exact (mul_eq_zero.mp hdiv).resolve_left h2j
  · intro hq j hj
    rw [hZj j]
    exact hq j hj

private lemma shiftDiffOp_exists_of_eval_three_halves_eq_zero {s : ℕ} (c : Fin (s + 1) → ℤ)
    (hP : ∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val = 0) :
    ∃ q : Fin s → ℤ, shiftDiffOp q = c := by
  let A : Fin s → ℤ := fun k =>
    -(∑ j ∈ Finset.range (k.val + 1),
      (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 2 ^ (k.val - j) * 3 ^ j)
  let B : Fin s → ℤ := fun k =>
    ∑ j ∈ Finset.Ico (k.val + 1) (s + 1),
      (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 3 ^ (j - (k.val + 1)) * 2 ^ (s - j)
  have hAB : ∀ k : Fin s, (2 : ℤ) ^ (s - k.val) * A k = (3 : ℤ) ^ (k.val + 1) * B k := by
    intro k
    have hreal : ((2 : ℤ) ^ (s - k.val) * A k : ℝ) = ((3 : ℤ) ^ (k.val + 1) * B k : ℝ) := by
      have hscale : (2 : ℝ) ^ s * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) = 0 := by
        rw [hP, mul_zero]
      have hsum_eq : (2 : ℝ) ^ s * (∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val) =
          ∑ j ∈ Finset.range (s + 1),
            (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j) := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [i.isLt, ↓reduceDIte, Fin.eta]
        have hi : i.val ≤ s := Nat.le_of_lt_succ i.isLt
        have hpow : (2 : ℝ) ^ s = 2 ^ (s - i.val) * 2 ^ i.val := by
          rw [← pow_add, Nat.sub_add_cancel hi]
        rw [div_pow, hpow]
        have h2i : (2 : ℝ) ^ i.val ≠ 0 := by positivity
        field_simp [h2i]
      rw [hsum_eq] at hscale
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun j => (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j))
        (show k.val + 1 ≤ s + 1 by omega)
      rw [hscale] at hsplit
      have hA_real : ((2 : ℤ) ^ (s - k.val) * A k : ℝ) =
          -(∑ j ∈ Finset.range (k.val + 1),
            (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j)) := by
        dsimp only [A]
        push_cast
        rw [mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        have hexp : s - k.val + (k.val - j) = s - j := by omega
        split_ifs
        · calc (2 : ℝ) ^ (s - k.val) * ((c ⟨j, _⟩ : ℝ) * 2 ^ (k.val - j) * 3 ^ j)
              = (c ⟨j, _⟩ : ℝ) * 3 ^ j * (2 ^ (s - k.val) * 2 ^ (k.val - j)) := by ring
            _ = (c ⟨j, _⟩ : ℝ) * 3 ^ j * 2 ^ (s - j) := by rw [← pow_add, hexp]
        · ring
      have hB_real : ((3 : ℤ) ^ (k.val + 1) * B k : ℝ) =
          ∑ j ∈ Finset.Ico (k.val + 1) (s + 1),
            (if h : j < s + 1 then (c ⟨j, h⟩ : ℝ) else 0) * 3 ^ j * 2 ^ (s - j) := by
        dsimp only [B]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_Ico] at hj
        have hexp : k.val + 1 + (j - (k.val + 1)) = j := by omega
        split_ifs
        · calc (3 : ℝ) ^ (k.val + 1) * ((c ⟨j, _⟩ : ℝ) * 3 ^ (j - (k.val + 1)) * 2 ^ (s - j))
              = (c ⟨j, _⟩ : ℝ) * (3 ^ (k.val + 1) * 3 ^ (j - (k.val + 1))) * 2 ^ (s - j) := by ring
            _ = (c ⟨j, _⟩ : ℝ) * 3 ^ j * 2 ^ (s - j) := by rw [← pow_add, hexp]
        · ring
      linarith
    exact_mod_cast hreal
  have hdvd : ∀ k : Fin s, (3 : ℤ) ^ (k.val + 1) ∣ A k := by
    intro k
    have h32 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
    have hcop : IsCoprime ((3 : ℤ) ^ (k.val + 1)) ((2 : ℤ) ^ (s - k.val)) :=
      (h32.pow_left (m := k.val + 1)).pow_right (n := s - k.val)
    exact hcop.dvd_of_dvd_mul_left ⟨B k, hAB k⟩
  let q : Fin s → ℤ := fun k => A k / (3 : ℤ) ^ (k.val + 1)
  have hq_mul : ∀ k : Fin s, (3 : ℤ) ^ (k.val + 1) * q k = A k := fun k =>
    Int.mul_ediv_cancel' (hdvd k)
  refine ⟨q, ?_⟩
  ext i
  dsimp only [shiftDiffOp]
  by_cases hi0 : i.val = 0
  · by_cases his : i.val < s
    · have hs0 : 0 < s := by omega
      simp only [hi0, lt_self_iff_false, hs0, ↓reduceDIte, zero_sub]
      have h0 : (3 : ℤ) ^ 1 * q ⟨0, hs0⟩ = A ⟨0, hs0⟩ := hq_mul ⟨0, hs0⟩
      have hA0 : A ⟨0, hs0⟩ = -c ⟨0, by omega⟩ := by
        dsimp only [A]
        simp
      have hidx : (⟨0, by omega⟩ : Fin (s + 1)) = i := Fin.ext hi0.symm
      rw [hidx] at hA0
      simp only [pow_one] at h0
      linarith
    · -- s = 0, i = 0
      have hs0 : s = 0 := by omega
      simp only [hi0, hs0, lt_self_iff_false, ↓reduceDIte, sub_self]
      have hP0 : (c ⟨0, by omega⟩ : ℝ) = 0 := by
        subst hs0
        simpa using hP
      have hidx : (⟨0, by omega⟩ : Fin (s + 1)) = i := Fin.ext hi0.symm
      rw [hidx] at hP0
      have hc0 : c i = 0 := by exact_mod_cast hP0
      exact hc0.symm
  · have hpos : 0 < i.val := by omega
    by_cases his : i.val < s
    · simp only [hpos, his, ↓reduceDIte]
      have hcur := hq_mul ⟨i.val, his⟩
      have hprev := hq_mul ⟨i.val - 1, by omega⟩
      have hA_step : A ⟨i.val, his⟩ = 2 * A ⟨i.val - 1, by omega⟩ - c i * 3 ^ i.val := by
        dsimp only [A]
        have hsucc : i.val + 1 = (i.val - 1 + 1) + 1 := by omega
        rw [hsucc, Finset.sum_range_succ]
        have hlt : i.val - 1 + 1 < s + 1 := by omega
        have hsub : i.val - (i.val - 1 + 1) = 0 := by omega
        have hidx : (⟨i.val - 1 + 1, hlt⟩ : Fin (s + 1)) = i :=
          Fin.ext (show i.val - 1 + 1 = i.val by omega)
        simp only [hlt, ↓reduceDIte, hsub, pow_zero, mul_one, hidx]
        have hsum_eq : ∑ j ∈ Finset.range (i.val - 1 + 1),
            (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 2 ^ (i.val - j) * 3 ^ j =
            2 * ∑ j ∈ Finset.range (i.val - 1 + 1),
            (if h : j < s + 1 then c ⟨j, h⟩ else 0) * 2 ^ (i.val - 1 - j) * 3 ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [Finset.mem_range] at hj
          have hexp : i.val - j = (i.val - 1 - j) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [hsum_eq]
        have heq1 : i.val - 1 + 1 = i.val := by omega
        rw [heq1]
        ring
      have hprev_exp : i.val - 1 + 1 = i.val := by omega
      rw [hprev_exp] at hprev
      have h3i_ne : (3 : ℤ) ^ i.val ≠ 0 := by positivity
      have hmul : (3 : ℤ) ^ i.val * (2 * q ⟨i.val - 1, by omega⟩ - 3 * q ⟨i.val, his⟩) =
          (3 : ℤ) ^ i.val * c i := by
        have h3succ : (3 : ℤ) ^ (i.val + 1) = 3 * 3 ^ i.val := by rw [pow_succ]; ring
        rw [h3succ] at hcur
        linarith
      exact mul_left_cancel₀ h3i_ne hmul
    · -- i.val = s ≥ 1
      have his_eq : i.val = s := by omega
      simp only [hpos, his, ↓reduceDIte, sub_zero]
      have hprev := hq_mul ⟨i.val - 1, by omega⟩
      have hAB_last := hAB ⟨i.val - 1, by omega⟩
      have hprev_exp : i.val - 1 + 1 = s := by omega
      have hsub_exp : s - (i.val - 1) = 1 := by omega
      rw [hprev_exp, hsub_exp, pow_one] at hAB_last
      rw [hprev_exp] at hprev
      have hB_last : B ⟨i.val - 1, by omega⟩ = c i := by
        dsimp only [B]
        rw [hprev_exp, show Finset.Ico s (s + 1) = {s} by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega]
        simp only [Finset.sum_singleton, lt_add_one, ↓reduceDIte, Nat.sub_self, pow_zero, mul_one]
        congr 1
        exact Fin.ext his_eq.symm
      rw [hB_last] at hAB_last
      have h3s_ne : (3 : ℤ) ^ s ≠ 0 := by positivity
      have hmul : (3 : ℤ) ^ s * (2 * q ⟨i.val - 1, by omega⟩) = (3 : ℤ) ^ s * c i := by
        linarith
      exact mul_left_cancel₀ h3s_ne hmul

private lemma shiftDiffOp_linf_contraction {s : ℕ} (q : Fin s → ℤ) (B : ℕ)
    (hc : ∀ i : Fin (s + 1), |shiftDiffOp q i| ≤ (B : ℤ)) :
    ∀ k : Fin s, |q k| ≤ (B : ℤ) := by
  let P : Polynomial ℤ := ∑ k : Fin s, Polynomial.C (q k) * Polynomial.X ^ k.val
  have hPcoeff : ∀ j : ℕ, P.coeff j = if h : j < s then q ⟨j, h⟩ else 0 := by
    intro j
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hj : j < s
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro k _ hne
        have hne' : j ≠ k.val := fun h => hne (Fin.ext h.symm)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hne' : j ≠ k.val := fun h => hj (h ▸ k.isLt)
      simp [hne']
  have hQcoeff : ∀ j : ℕ, |((2 * Polynomial.X - Polynomial.C 3) * P).coeff j| ≤ (B : ℤ) := by
    intro j
    have h2 : (2 : Polynomial ℤ) = Polynomial.C 2 := rfl
    cases j with
    | zero =>
      rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, zero_sub, Polynomial.coeff_C_mul, hPcoeff 0]
      have h0 := hc ⟨0, Nat.zero_lt_succ s⟩
      dsimp only [shiftDiffOp] at h0
      simp only [lt_self_iff_false, ↓reduceDIte, zero_sub] at h0
      split_ifs with hs
      · simp only [hs, ↓reduceDIte] at h0
        simpa only [neg_mul] using h0
      · simp
    | succ m =>
      rw [sub_mul, Polynomial.coeff_sub, h2, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hPcoeff m, hPcoeff (m + 1)]
      by_cases hm : m + 1 < s + 1
      · have hstep := hc ⟨m + 1, hm⟩
        dsimp only [shiftDiffOp] at hstep
        simp only [Nat.succ_pos, Nat.add_sub_cancel, ↓reduceDIte] at hstep
        have hm' : m < s := by omega
        simp only [hm', ↓reduceDIte]
        split_ifs at hstep ⊢ <;> simpa using hstep
      · have hm1 : ¬ (m < s) := by omega
        have hm2 : ¬ (m + 1 < s) := by omega
        simp only [hm1, hm2, ↓reduceDIte]
        simp
  have hbound := div_two_X_sub_three_linf_contraction P B hQcoeff
  intro k
  have hk := hbound k.val
  rw [hPcoeff k.val] at hk
  simpa only [k.isLt, ↓reduceDIte, Fin.eta] using hk

/-- **Group 1+2+3 Combined (`sharpened_theorem_C_combined`):**
End-to-end Two-Branch Sharpened Theorem C with automatic recursive `(2 X - 3)` descent:
for any nonzero `c ∈ ker(W_{L, r})` with `‖c‖_∞ ≤ B`, descending through `Λ_00` yields
`(L*, r*)` with `L* + r* = L + r`, `L ≤ L*`, `1 ≤ r* ≤ r` satisfying either Branch 1
(`2^(L* + r* - 1) ≤ r* * B * 3^(r* - 1) * (y 0 + 1)`) or Branch 2
(`(3/2 : ℝ)^L* ≤ r* * B * 2^(r* - 1)`). -/
theorem sharpened_theorem_C_combined (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (hy0 : 1 ≤ y 0)
    (L r : ℕ) (c : Fin r → ℤ) (B : ℕ)
    (hc_ne : c ≠ 0)
    (hker : ∀ j < L, ∑ i : Fin r, c i * (ε (i.val + j) : ℤ) = 0)
    (hB : ∀ i : Fin r, |c i| ≤ (B : ℤ)) :
    ∃ L' r' : ℕ,
      L' + r' = L + r ∧ L ≤ L' ∧ 1 ≤ r' ∧ r' ≤ r ∧
      ((2 : ℤ) ^ (L' + (r' - 1)) ≤ (r' : ℤ) * B * 3 ^ (r' - 1) * (y 0 + 1) ∨
       (3 / 2 : ℝ) ^ L' ≤ (r' : ℝ) * B * 2 ^ (r' - 1)) := by
  induction r generalizing L with
  | zero =>
    exfalso
    exact hc_ne (Subsingleton.elim _ _)
  | succ s ih =>
    by_cases hZ0 : ∑ i : Fin (s + 1), c i * (y i.val : ℤ) ≠ 0
    · exact ⟨L, s + 1, rfl, le_rfl, Nat.succ_pos s, le_rfl,
        Or.inl (sharpened_theorem_C_branch1 y ε heps hrec L (s + 1) c B hker hB hZ0)⟩
    · push Not at hZ0
      by_cases hP : ∑ i : Fin (s + 1), (c i : ℝ) * (3 / 2 : ℝ) ^ i.val ≠ 0
      · have hZL : ∑ i : Fin (s + 1), c i * (y (i.val + L) : ℤ) = 0 := by
          have hdiv := (orbit_kernel_divisibility y ε hrec L (s + 1) (fun i => i.val) c hker).1
          rw [hZ0, mul_zero] at hdiv
          have h2L : (2 : ℤ) ^ L ≠ 0 := by positivity
          exact (mul_eq_zero.mp hdiv).resolve_left h2L
        exact ⟨L, s + 1, rfl, le_rfl, Nat.succ_pos s, le_rfl,
          Or.inr (sharpened_theorem_C_branch2_from_rec y ε heps hrec hy0 L (s + 1) c B hZL hB hP)⟩
      · push Not at hP
        obtain ⟨q, hqc⟩ := shiftDiffOp_exists_of_eval_three_halves_eq_zero c hP
        have hq_ne : q ≠ 0 := by
          intro hq0
          apply hc_ne
          rw [← hqc, hq0]
          ext i
          simp [shiftDiffOp]
        have hq_ker_le : ∀ j ≤ L, ∑ k : Fin s, q k * (ε (k.val + j) : ℤ) = 0 := by
          have hiff := (filtration_lambda_00_iff y ε hrec L s q).2.1
          rw [hqc] at hiff
          exact hiff.mpr ⟨hker, hZ0⟩
        have hq_ker : ∀ j < L + 1, ∑ k : Fin s, q k * (ε (k.val + j) : ℤ) = 0 :=
          fun j hj => hq_ker_le j (Nat.le_of_lt_succ hj)
        have hq_B : ∀ k : Fin s, |q k| ≤ (B : ℤ) :=
          shiftDiffOp_linf_contraction q B (by simpa [hqc] using hB)
        obtain ⟨L', r', hsum, hLle, hrpos, hrle, hbound⟩ := ih (L + 1) q hq_ne hq_ker hq_B
        exact ⟨L', r', by omega, by omega, hrpos, by omega, hbound⟩

/-! ## Group 4: Bordered Determinant Divisibility & Minor-Bound Singularity -/

/-- **Group 4a (`bordered_det_dvd_two_pow`):**
For any `(L + 1)`-index embedding `idx : Fin (L + 1) → ℕ` and cofactor vector `c ∈ ker(W_{L, idx})`,
`2^L ∣ ∑ i, c i * y (idx i)`, so `|∑ i, c i * y (idx i)| < 2^L` forces `∑ i, c i * y (idx i) = 0`. -/
theorem bordered_det_dvd_two_pow (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L : ℕ) (idx : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℤ)
    (hker : ∀ j < L, ∑ i : Fin (L + 1), c i * (ε (idx i + j) : ℤ) = 0) :
    ((2 : ℤ) ^ L ∣ ∑ i : Fin (L + 1), c i * (y (idx i) : ℤ)) ∧
    (|∑ i : Fin (L + 1), c i * (y (idx i) : ℤ)| < 2 ^ L →
      ∑ i : Fin (L + 1), c i * (y (idx i) : ℤ) = 0) := by
  have hdvd := (orbit_kernel_divisibility y ε hrec L (L + 1) idx c hker).2
  refine ⟨hdvd, ?_⟩
  intro hlt
  by_contra hne
  have hdvd_abs : (2 : ℤ) ^ L ∣ |∑ i : Fin (L + 1), c i * (y (idx i) : ℤ)| := by
    rcases le_or_gt 0 (∑ i : Fin (L + 1), c i * (y (idx i) : ℤ)) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
  have hle : (2 : ℤ) ^ L ≤ |∑ i : Fin (L + 1), c i * (y (idx i) : ℤ)| :=
    Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
  linarith

/-- **Group 4a' (`bordered_matrix_det_dvd_two_pow`):**
Direct `Matrix.det` Laplace-expansion wrapper around `bordered_det_dvd_two_pow`:
for the `(L + 1) × (L + 1)` bordered Hankel matrix `M` whose first `L` columns are
`ε (idx i + j)` and whose last column is `y (idx i)`, `2^L ∣ M.det` unconditionally,
and `|M.det| < 2^L` forces `M.det = 0`. -/
theorem bordered_matrix_det_dvd_two_pow (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L : ℕ) (idx : Fin (L + 1) → ℕ) :
    let M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℤ :=
      Matrix.of (fun i j => if j.val < L then (ε (idx i + j.val) : ℤ) else (y (idx i) : ℤ))
    ((2 : ℤ) ^ L ∣ M.det) ∧ (|M.det| < 2 ^ L → M.det = 0) := by
  intro M
  let c : Fin (L + 1) → ℤ := fun i =>
    (-1 : ℤ) ^ (i.val + L) * (M.submatrix i.succAbove (Fin.last L).succAbove).det
  have hdet_eq : M.det = ∑ i : Fin (L + 1), c i * (y (idx i) : ℤ) := by
    rw [Matrix.det_succ_column M (Fin.last L)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hlast : M i (Fin.last L) = (y (idx i) : ℤ) := by
      simp [M]
    rw [hlast]
    dsimp only [c]
    simp only [Fin.val_last]
    ring
  have hker : ∀ j < L, ∑ i : Fin (L + 1), c i * (ε (idx i + j) : ℤ) = 0 := by
    intro j hj
    let col_j : Fin (L + 1) := ⟨j, by omega⟩
    let M' : Matrix (Fin (L + 1)) (Fin (L + 1)) ℤ :=
      Matrix.updateCol M (Fin.last L) (fun i => M i col_j)
    have hM'_det_zero : M'.det = 0 := by
      apply Matrix.det_zero_of_column_eq (i := col_j) (j := Fin.last L)
      · intro heq
        have hv := congr_arg Fin.val heq
        simp only [col_j, Fin.val_last] at hv
        omega
      · intro i
        have hne : col_j ≠ Fin.last L := by
          intro heq
          have hv := congr_arg Fin.val heq
          simp only [col_j, Fin.val_last] at hv
          omega
        simp [M', hne]
    have hM'_expand : M'.det = ∑ i : Fin (L + 1), c i * (ε (idx i + j) : ℤ) := by
      rw [Matrix.det_succ_column M' (Fin.last L)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hsub : M'.submatrix i.succAbove (Fin.last L).succAbove =
          M.submatrix i.succAbove (Fin.last L).succAbove := by
        ext a b
        simp only [Matrix.submatrix_apply, M', Matrix.updateCol_apply]
        have hne : (Fin.last L).succAbove b ≠ Fin.last L := Fin.succAbove_ne (Fin.last L) b
        simp only [hne, ↓reduceIte]
      have hcol : M' i (Fin.last L) = (ε (idx i + j) : ℤ) := by
        simp [M', M, col_j, hj]
      rw [hsub, hcol]
      dsimp only [c]
      simp only [Fin.val_last]
      ring
    linarith
  rw [hdet_eq]
  exact bordered_det_dvd_two_pow y ε hrec L idx c hker

/-- **Group 4b (`minor_bound_singularity_rowspace`):**
If `y_i = ∑_{j < L} α_j ε_{i+j}` for all `i < L + 2` (`L ≥ 1`), then there exists
`β : Fin (L + 1) → ℚ` with `∑ β_j (3/2)^j = -1` (hence `β ≠ 0`) such that
`∑_{j < L+1} β_j ε_{i+j} = 0` for all `i < L + 1`, forcing `det(W_{L+1, L+1}) = 0`. -/
theorem minor_bound_singularity_rowspace (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L : ℕ) (α : ℕ → ℚ)
    (hrow : ∀ i < L + 2, (y i : ℚ) = ∑ j ∈ Finset.range L, α j * (ε (i + j) : ℚ)) :
    (∃ β : Fin (L + 1) → ℚ,
      β ≠ 0 ∧
      (∑ j : Fin (L + 1), β j * (3 / 2 : ℚ) ^ j.val = -1) ∧
      (∀ i : Fin (L + 1), ∑ j : Fin (L + 1), β j * (ε (i.val + j.val) : ℚ) = 0)) ∧
    (Matrix.of (fun i j : Fin (L + 1) => (ε (i.val + j.val) : ℚ))).det = 0 := by
  let β : Fin (L + 1) → ℚ := fun j =>
    (if h1 : 0 < j.val then 2 * α (j.val - 1) else 0) -
    (if j.val < L then 3 * α j.val else 0) -
    (if j.val = 0 then 1 else 0)
  have hsplit : ∀ f : ℕ → ℚ,
      ∑ j : Fin (L + 1), β j * f j.val =
        2 * (∑ j ∈ Finset.range L, α j * f (j + 1)) -
        3 * (∑ j ∈ Finset.range L, α j * f j) - f 0 := by
    intro f
    have h1 : ∑ j : Fin (L + 1), β j * f j.val =
        (∑ j : Fin (L + 1), (if 0 < j.val then 2 * α (j.val - 1) * f j.val else 0)) -
        (∑ j : Fin (L + 1), (if j.val < L then 3 * α j.val * f j.val else 0)) -
        (∑ j : Fin (L + 1), (if j.val = 0 then f j.val else 0)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [β]
      split_ifs <;> ring
    rw [h1]
    have ha : ∑ j : Fin (L + 1), (if 0 < j.val then 2 * α (j.val - 1) * f j.val else 0) =
        2 * ∑ j ∈ Finset.range L, α j * f (j + 1) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => 2 * (α j * f (j + 1))) L]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.succ_pos, ↓reduceIte]; ring
    have hb : ∑ j : Fin (L + 1), (if j.val < L then 3 * α j.val * f j.val else 0) =
        3 * ∑ j ∈ Finset.range L, α j * f j := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => 3 * (α j * f j)) L]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Fin.val_castSucc, j.isLt, ↓reduceIte]; ring
    have hc : ∑ j : Fin (L + 1), (if j.val = 0 then f j.val else 0) = f 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte]
      have hrest : ∑ j : Fin L, (if (j.succ).val = 0 then f (j.succ).val else 0) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        simp [Fin.val_succ]
      rw [hrest, add_zero]
    rw [ha, hb, hc]
  have heval : ∑ j : Fin (L + 1), β j * (3 / 2 : ℚ) ^ j.val = -1 := by
    rw [hsplit (fun t => (3 / 2 : ℚ) ^ t)]
    have hcancel : 2 * ∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ (j + 1) =
        3 * ∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_succ]; ring
    rw [hcancel]; norm_num
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0] at heval
    simp at heval
  have hker : ∀ i : Fin (L + 1), ∑ j : Fin (L + 1), β j * (ε (i.val + j.val) : ℚ) = 0 := by
    intro i
    rw [hsplit (fun t => (ε (i.val + t) : ℚ))]
    have hy0 := hrow i.val (by omega)
    have hy1 := hrow (i.val + 1) (by omega)
    have hshift : ∑ j ∈ Finset.range L, α j * (ε (i.val + (j + 1)) : ℚ) =
        ∑ j ∈ Finset.range L, α j * (ε (i.val + 1 + j) : ℚ) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hidx : i.val + (j + 1) = i.val + 1 + j := by omega
      rw [hidx]
    rw [hshift, ← hy1, ← hy0]
    have hr : (2 : ℚ) * y (i.val + 1) = 3 * y i.val + ε i.val := by exact_mod_cast hrec i.val
    simp only [add_zero]
    linarith
  refine ⟨⟨β, hβ_ne, heval, hker⟩, ?_⟩
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨β, hβ_ne, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  have hcomm : ∑ j : Fin (L + 1), (ε (i.val + j.val) : ℚ) * β j =
      ∑ j : Fin (L + 1), β j * (ε (i.val + j.val) : ℚ) :=
    Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  rw [hcomm, hker i]

/-! ## Group 5: Theorem A2 Codimension-1 Rowspace Exclusion & Theorem A1 Sherman–Morrison -/

/-- **Group 5a (`codim_one_rowspace_exclusion_nonzero` — Theorem A2):**
If `y_i = c_0 + ∑_{j < L} α_j ε_{i+j}` for all `i < r` (`L ≥ 1`), applying `(2 S - 3 I)` to
`y_{i+1} - y_i` yields `γ : ℕ → ℚ` supported on `Fin (L + 2)` such that
`∑_{j < L + 2} γ_j ε_{i+j} = 0` for all `i + 2 < r` AND `∑_{j < L + 2} γ_j (3/2)^j = -1/2 ≠ 0`
(so `γ` is unconditionally nonzero on `Fin (L + 2)`). -/
theorem codim_one_rowspace_exclusion_nonzero (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L r : ℕ) (hL : 1 ≤ L) (c₀ : ℚ) (α : ℕ → ℚ)
    (hrow : ∀ i < r, (y i : ℚ) = c₀ + ∑ j ∈ Finset.range L, α j * (ε (i + j) : ℚ)) :
    let α' : ℕ → ℚ := fun k => if k < L then α k else 0
    let γ : ℕ → ℚ := fun j =>
      (if 2 ≤ j then 2 * α' (j - 2) else 0) -
      (if 1 ≤ j then 5 * α' (j - 1) else 0) +
      3 * α' j +
      (if j = 0 then 1 else 0) -
      (if j = 1 then 1 else 0)
    (∀ i, i + 2 < r → ∑ j ∈ Finset.range (L + 2), γ j * (ε (i + j) : ℚ) = 0) ∧
    (∑ j ∈ Finset.range (L + 2), γ j * (3 / 2 : ℚ) ^ j = -(1 / 2)) ∧
    (∃ j < L + 2, γ j ≠ 0) := by
  intro α' γ
  have hsplit : ∀ f : ℕ → ℚ,
      ∑ j ∈ Finset.range (L + 2), γ j * f j =
        2 * (∑ j ∈ Finset.range L, α j * f (j + 2)) -
        5 * (∑ j ∈ Finset.range L, α j * f (j + 1)) +
        3 * (∑ j ∈ Finset.range L, α j * f j) + f 0 - f 1 := by
    intro f
    have hlin : ∑ j ∈ Finset.range (L + 2), γ j * f j =
        (∑ j ∈ Finset.range (L + 2), (if 2 ≤ j then 2 * α' (j - 2) * f j else 0)) -
        (∑ j ∈ Finset.range (L + 2), (if 1 ≤ j then 5 * α' (j - 1) * f j else 0)) +
        (∑ j ∈ Finset.range (L + 2), 3 * α' j * f j) +
        (∑ j ∈ Finset.range (L + 2), (if j = 0 then f j else 0)) -
        (∑ j ∈ Finset.range (L + 2), (if j = 1 then f j else 0)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [γ]
      split_ifs <;> ring
    rw [hlin]
    have h2 : ∑ j ∈ Finset.range (L + 2), (if 2 ≤ j then 2 * α' (j - 2) * f j else 0) =
        2 * ∑ j ∈ Finset.range L, α j * f (j + 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have hge : 2 ≤ j + 1 + 1 := by omega
      have hsub : j + 1 + 1 - 2 = j := by omega
      simp only [hge, ↓reduceIte, hsub, α', hj]; ring
    have h5 : ∑ j ∈ Finset.range (L + 2), (if 1 ≤ j then 5 * α' (j - 1) * f j else 0) =
        5 * ∑ j ∈ Finset.range L, α j * f (j + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [show ¬ (1 ≤ 0) by omega, show (1 : ℕ) ≤ L + 1 by omega, ↓reduceIte, add_zero,
        Nat.add_sub_cancel, α', lt_self_iff_false, mul_zero, zero_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have hge : 1 ≤ j + 1 := by omega
      simp only [hge, ↓reduceIte, hj]; ring
    have h3 : ∑ j ∈ Finset.range (L + 2), 3 * α' j * f j =
        3 * ∑ j ∈ Finset.range L, α j * f j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [α', show ¬ (L + 1 < L) by omega, lt_self_iff_false, ↓reduceIte, mul_zero,
        zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      simp only [hj, ↓reduceIte]; ring
    have hf0 : ∑ j ∈ Finset.range (L + 2), (if j = 0 then f j else 0) = f 0 := by
      rw [Finset.sum_ite_eq' (Finset.range (L + 2)) 0 f]
      simp
    have hf1 : ∑ j ∈ Finset.range (L + 2), (if j = 1 then f j else 0) = f 1 := by
      rw [Finset.sum_ite_eq' (Finset.range (L + 2)) 1 f]
      simp [show 1 < L + 2 by omega]
    rw [h2, h5, h3, hf0, hf1]
  have heval : ∑ j ∈ Finset.range (L + 2), γ j * (3 / 2 : ℚ) ^ j = -(1 / 2) := by
    rw [hsplit (fun t => (3 / 2 : ℚ) ^ t)]
    have hcancel : 2 * (∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ (j + 2)) -
        5 * (∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ (j + 1)) +
        3 * (∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ j) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [pow_succ, pow_succ]; ring
    linarith [hcancel, show ((3 / 2 : ℚ) ^ 0 - (3 / 2 : ℚ) ^ 1 = -(1 / 2)) by norm_num]
  refine ⟨?_, heval, ?_⟩
  · intro i hi
    rw [hsplit (fun t => (ε (i + t) : ℚ))]
    have hy0 := hrow i (by omega)
    have hy1 := hrow (i + 1) (by omega)
    have hy2 := hrow (i + 2) hi
    have hs1 : ∑ j ∈ Finset.range L, α j * (ε (i + (j + 1)) : ℚ) =
        ∑ j ∈ Finset.range L, α j * (ε (i + 1 + j) : ℚ) :=
      Finset.sum_congr rfl (fun j _ => by rw [show i + (j + 1) = i + 1 + j by omega])
    have hs2 : ∑ j ∈ Finset.range L, α j * (ε (i + (j + 2)) : ℚ) =
        ∑ j ∈ Finset.range L, α j * (ε (i + 2 + j) : ℚ) :=
      Finset.sum_congr rfl (fun j _ => by rw [show i + (j + 2) = i + 2 + j by omega])
    rw [hs1, hs2]
    have hr0 : (2 : ℚ) * y (i + 1) = 3 * y i + ε i := by exact_mod_cast hrec i
    have hr1 : (2 : ℚ) * y (i + 2) = 3 * y (i + 1) + ε (i + 1) := by exact_mod_cast hrec (i + 1)
    simp only [add_zero]
    linarith
  · by_contra hall
    push Not at hall
    have hzero : ∑ j ∈ Finset.range (L + 2), γ j * (3 / 2 : ℚ) ^ j = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      rw [hall j hj, zero_mul]
    linarith

/-- **Group 5b (`sherman_morrison_rank_one_solve` — Theorem A1 Field Identity):**
Exact rank-1 Sherman–Morrison elimination identity over a field `K`: if `A * Ainv = 1` and
`Δ_C = 1 + v ⬝ᵥ (Ainv *ᵥ u) ≠ 0`, then `x = x₀ - ((v ⬝ᵥ x₀) / Δ_C) • z` (with `x₀ = Ainv *ᵥ b`,
`z = Ainv *ᵥ u`) solves `(A + u vᵀ) *ᵥ x = b`. -/
theorem sherman_morrison_rank_one_solve {K : Type*} [Field K] {n : ℕ}
    (A Ainv : Matrix (Fin n) (Fin n) K)
    (hinv : A * Ainv = 1)
    (u v b : Fin n → K)
    (hΔ : 1 + dotProduct v (Ainv.mulVec u) ≠ 0) :
    let Δ_C : K := 1 + dotProduct v (Ainv.mulVec u)
    let x₀ : Fin n → K := Ainv.mulVec b
    let z : Fin n → K := Ainv.mulVec u
    let x : Fin n → K := x₀ - (dotProduct v x₀ / Δ_C) • z
    (A + Matrix.vecMulVec u v).mulVec x = b := by
  intro Δ_C x₀ z x
  have hAx₀ : A.mulVec x₀ = b := by
    dsimp only [x₀]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hAz : A.mulVec z = u := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hAx : A.mulVec x = b - (dotProduct v x₀ / Δ_C) • u := by
    dsimp only [x]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAx₀, hAz]
  have hvx : dotProduct v x = dotProduct v x₀ / Δ_C := by
    dsimp only [x]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hΔ_eq : Δ_C = 1 + dotProduct v z := rfl
    have hΔ_ne : Δ_C ≠ 0 := hΔ
    field_simp [hΔ_ne]
    rw [hΔ_eq]
    ring
  have huvx : (Matrix.vecMulVec u v).mulVec x = (dotProduct v x) • u := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [Matrix.add_mulVec, hAx, huvx, hvx, sub_add_cancel]

/-- **Group 5c (`sherman_morrison_adjugate_identity` — Theorem A1 Cleared-Denominator Identity):**
Exact integer/ring cleared-denominator rank-1 Sherman–Morrison elimination identity:
if `A * Aadj = d • 1`, `x₀ = Aadj *ᵥ b`, `z = Aadj *ᵥ u`, and `Δ_C = d + v ⬝ᵥ z`, then
`(A + u vᵀ) *ᵥ (Δ_C • x₀ - (v ⬝ᵥ x₀) • z) = (d * Δ_C) • b`. -/
theorem sherman_morrison_adjugate_identity {R : Type*} [CommRing R] {n : ℕ}
    (A Aadj : Matrix (Fin n) (Fin n) R) (d : R)
    (hadj : A * Aadj = d • (1 : Matrix (Fin n) (Fin n) R))
    (u v b : Fin n → R) :
    let x₀ : Fin n → R := Aadj.mulVec b
    let z : Fin n → R := Aadj.mulVec u
    let Δ_C : R := d + dotProduct v z
    (A + Matrix.vecMulVec u v).mulVec (Δ_C • x₀ - (dotProduct v x₀) • z) = (d * Δ_C) • b := by
  intro x₀ z Δ_C
  have hAx₀ : A.mulVec x₀ = d • b := by
    dsimp only [x₀]
    rw [Matrix.mulVec_mulVec, hadj, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hAz : A.mulVec z = d • u := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, hadj, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hAx : A.mulVec (Δ_C • x₀ - (dotProduct v x₀) • z) =
      (d * Δ_C) • b - (d * dotProduct v x₀) • u := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hAx₀, hAz, smul_smul, smul_smul]
    rw [mul_comm Δ_C d, mul_comm (dotProduct v x₀) d]
  have hvx : dotProduct v (Δ_C • x₀ - (dotProduct v x₀) • z) = d * dotProduct v x₀ := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [Δ_C]
    ring
  have huvx : (Matrix.vecMulVec u v).mulVec (Δ_C • x₀ - (dotProduct v x₀) • z) =
      (dotProduct v (Δ_C • x₀ - (dotProduct v x₀) • z)) • u := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [Matrix.add_mulVec, hAx, huvx, hvx, sub_add_cancel]

#print axioms div_two_X_sub_three_linf_contraction
#print axioms sharpened_theorem_C_branch1
#print axioms sharpened_theorem_C_branch2
#print axioms mahler_tail_exists
#print axioms sharpened_theorem_C_branch2_from_rec
#print axioms sharpened_theorem_C_threshold
#print axioms filtration_lambda_00_iff
#print axioms sharpened_theorem_C_combined
#print axioms bordered_det_dvd_two_pow
#print axioms bordered_matrix_det_dvd_two_pow
#print axioms minor_bound_singularity_rowspace
#print axioms codim_one_rowspace_exclusion_nonzero
#print axioms sherman_morrison_rank_one_solve
#print axioms sherman_morrison_adjugate_identity

end CoEvolutionaryLeashTheorems
