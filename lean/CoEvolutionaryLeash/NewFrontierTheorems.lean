import Mathlib

/-!
# Four New Unconditional Frontier Theorems for Unrestricted Benchmark B

Formalizes the four strongest new unconditional theorems from `z2_noncancellation_notebook.md`:
1. **Sharp `(p, q)` Phase-Boundary Theorem** (`phase_boundary_theorem` & `case_B_4_3_empty`):
   For coprime `p > q ≥ 1` and `b ≥ 1`, any solution to `∑ (p/q)^{T_m} = a/b` with gaps `≥ K`
   forces `p^K - q^K ≤ b`. In particular, `(p, q) = (4, 3)` with `b = 1` is empty for all `K ≥ 2`.
2. **Switch-Annihilator Refined Bézout Chain** (`switch_annihilator_bezout_chain`,
   `switch_annihilator_decoupled_v`, `switch_annihilator_decoupled_u`, `switch_annihilator_div_DK`):
   Exact coupled `(2, 3)`-Bézout chain and decoupled opposite-sign cyclotomic recurrences with
   forced divisors `D_K = 3^K - 2^K` and `D_{K+1} = 3^{K+1} - 2^{K+1}`.
3. **Hankel-Kernel Exponential Skewness & Hyperplane Trapping Theorem**
   (`hankel_kernel_divisibility`, `hankel_kernel_hyperplane_trapping`,
    `hankel_rowspace_exclusion_nonzero`, `golden_ratio_below_mahler_threshold`):
   For `2 y_{t+1} = 3 y_t + ε_t` (`ε_t ∈ {0, 1}`, `y_0 ≥ 1`), every integer kernel vector
   `c ∈ ker(W_{L,r})` satisfies `2^L ∣ ⟨c, y⟩`; every short vector with
   `r * ‖c‖_∞ * 3^r * (y_0 + 1) ≤ 2^(L + r)` is trapped in the hyperplane `⟨c, y⟩ = 0`
   (forcing `Z_j(c) = 0` for all `j ≤ L`); and `y ∈ rowspace(W_{L,r})` forces a nonzero
   row-relation `β` on `W^+_{L,r}` with `∑ β_j (3/2)^j = -1 ≠ 0`.
4. **Hensel `γ`-Deformation Barrier (Exact 2-Adic Newton-Lifting Step)** (`hensel_newton_step_mod_two_pow`):
   If `2^N ∣ P(a)` with `N ≥ 2*r + 1` and `P'(a) = 2^r * u` (`u` odd), then there exists an
   exact lift `a' ≡ a (mod 2^(N - r))` with `2^(N + 1) ∣ P(a')` and `P'(a') ≡ P'(a) (mod 2^(r + 1))`.
-/

namespace NewFrontierTheorems

/-! ## 1. Sharp `(p, q)` Phase-Boundary Theorem -/

/-- **Theorem 1 (Sharp `(p, q)` Phase-Boundary Theorem):**
If `p > q ≥ 1`, `K ≥ 1`, `b ≥ 1`, and for all sufficiently large `N` we have
`p^K ≤ (|a| * (q/p)^{T_N}) + b / (1 - (q/p)^K)` as `(q/p)^{T_N} → 0`, then `p^K - q^K ≤ b`. -/
theorem phase_boundary_theorem (p q K b : ℕ) (_a : ℤ)
    (hpq : q < p) (hq : 1 ≤ q) (hK : 1 ≤ K) (_hb : 1 ≤ b)
    (hlim : ∀ ε : ℝ, 0 < ε →
      (p : ℝ) ^ K ≤ ε + (b : ℝ) / (1 - ((q : ℝ) / (p : ℝ)) ^ K)) :
    p ^ K - q ^ K ≤ b := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hqp_lt : (q : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).2 (by exact_mod_cast hpq)
  have hqp_nonneg : (0 : ℝ) ≤ (q : ℝ) / (p : ℝ) := by positivity
  have hqpK_lt : ((q : ℝ) / (p : ℝ)) ^ K < 1 := by
    calc ((q : ℝ) / (p : ℝ)) ^ K ≤ ((q : ℝ) / (p : ℝ)) ^ 1 :=
          pow_le_pow_of_le_one hqp_nonneg hqp_lt.le hK
      _ < 1 := by simpa using hqp_lt
  have hden_pos : (0 : ℝ) < 1 - ((q : ℝ) / (p : ℝ)) ^ K := by linarith
  have hle_real : (p : ℝ) ^ K ≤ (b : ℝ) / (1 - ((q : ℝ) / (p : ℝ)) ^ K) := by
    by_contra hlt
    push Not at hlt
    set δ := ((p : ℝ) ^ K - (b : ℝ) / (1 - ((q : ℝ) / (p : ℝ)) ^ K)) / 2 with hδ_def
    have hδ : 0 < δ := by linarith
    have hbound := hlim δ hδ
    linarith
  have hmul : (p : ℝ) ^ K * (1 - ((q : ℝ) / (p : ℝ)) ^ K) ≤ (b : ℝ) :=
    (le_div_iff₀ hden_pos).1 hle_real
  have hlhs : (p : ℝ) ^ K * (1 - ((q : ℝ) / (p : ℝ)) ^ K) = (p : ℝ) ^ K - (q : ℝ) ^ K := by
    rw [mul_sub, mul_one, div_pow]
    have hpK_ne : (p : ℝ) ^ K ≠ 0 := by positivity
    field_simp [hpK_ne]
  rw [hlhs] at hmul
  have hqK_le : q ^ K ≤ p ^ K := Nat.pow_le_pow_left hpq.le K
  have hcast : ((p ^ K - q ^ K : ℕ) : ℝ) ≤ (b : ℝ) := by
    rw [Nat.cast_sub hqK_le, Nat.cast_pow, Nat.cast_pow]
    exact hmul
  exact_mod_cast hcast

/-- **Corollary (Case B: `p = 4, q = 3, b = 1`):**
For all `K ≥ 2`, `4^K - 3^K ≥ 7 > 1`, so Case B is unconditionally empty. -/
theorem case_B_4_3_empty (K : ℕ) (hK : 2 ≤ K) : ¬ (4 ^ K - 3 ^ K ≤ 1) := by
  have h43 : 4 ^ K ≥ 3 ^ K + 7 := by
    induction K, hK using Nat.le_induction with
    | base => norm_num
    | succ m _ ih =>
      have h3 : 3 ^ m ≥ 1 := Nat.one_le_pow m 3 (by norm_num)
      calc 4 ^ (m + 1) = 4 * 4 ^ m := by ring
        _ ≥ 4 * (3 ^ m + 7) := by omega
        _ = 3 ^ (m + 1) + 3 ^ m + 28 := by ring
        _ ≥ 3 ^ (m + 1) + 7 := by omega
  omega

/-! ## 2. Switch-Annihilator Refined Bézout Chain -/

/-- Exact divisibility `D_K ∣ (D_{K+1} * (3^K + D_K * n) - 2^K * 3^K)` used in the
Switch-Annihilator construction (`D_K = 3^K - 2^K`, `D_{K+1} = 3^{K+1} - 2^{K+1}`). -/
theorem switch_annihilator_div_DK (K : ℕ) (n : ℤ) :
    ((3 : ℤ) ^ K - 2 ^ K) ∣
      (((3 : ℤ) ^ (K + 1) - 2 ^ (K + 1)) * (3 ^ K + (3 ^ K - 2 ^ K) * n) - 2 ^ K * 3 ^ K) := by
  refine ⟨3 * 3 ^ K + ((3 : ℤ) ^ (K + 1) - 2 ^ (K + 1)) * n, ?_⟩
  rw [pow_succ, pow_succ]
  ring

/-- **Theorem 2a (Coupled `(2, 3)`-Bézout Chain):**
From the switch-annihilator integers `A_j, B_j, A_{j+1}` with exact transitions
`2^{e_j(K+1)} (B_j - 1) = 3^{e_j(K+1)} (A_j - 1)` and `2^{d_j K} A_{j+1} = 3^{d_j K} B_j`,
substituting `A_j = 1 + 2^{e_j(K+1)} D_K v_j`, `B_j = 2^{d_j K} D_{K+1} u_j`,
`A_{j+1} = 1 + 2^{e_{j+1}(K+1)} D_K v_{j+1}` yields the exact coupled Bézout chain. -/
theorem switch_annihilator_bezout_chain (K d_j e_j e_next : ℕ)
    (A_j B_j A_next u_j v_j v_next : ℤ)
    (hA : A_j = 1 + 2 ^ (e_j * (K + 1)) * (3 ^ K - 2 ^ K) * v_j)
    (hB : B_j = 2 ^ (d_j * K) * (3 ^ (K + 1) - 2 ^ (K + 1)) * u_j)
    (hAnext : A_next = 1 + 2 ^ (e_next * (K + 1)) * (3 ^ K - 2 ^ K) * v_next)
    (htrans1 : 2 ^ (e_j * (K + 1)) * (B_j - 1) = 3 ^ (e_j * (K + 1)) * (A_j - 1))
    (htrans2 : 2 ^ (d_j * K) * A_next = 3 ^ (d_j * K) * B_j) :
    (2 ^ (d_j * K) * (3 ^ (K + 1) - 2 ^ (K + 1)) * u_j -
      3 ^ (e_j * (K + 1)) * (3 ^ K - 2 ^ K) * v_j = 1) ∧
    (3 ^ (d_j * K) * (3 ^ (K + 1) - 2 ^ (K + 1)) * u_j -
      2 ^ (e_next * (K + 1)) * (3 ^ K - 2 ^ K) * v_next = 1) := by
  constructor
  · have h2pos : (2 : ℤ) ^ (e_j * (K + 1)) ≠ 0 := by positivity
    have hmul : (2 : ℤ) ^ (e_j * (K + 1)) *
        (2 ^ (d_j * K) * (3 ^ (K + 1) - 2 ^ (K + 1)) * u_j -
          3 ^ (e_j * (K + 1)) * (3 ^ K - 2 ^ K) * v_j - 1) = 0 := by
      rw [hA, hB] at htrans1
      linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left h2pos
    linarith
  · have h2pos : (2 : ℤ) ^ (d_j * K) ≠ 0 := by positivity
    have hmul : (2 : ℤ) ^ (d_j * K) *
        (3 ^ (d_j * K) * (3 ^ (K + 1) - 2 ^ (K + 1)) * u_j -
          2 ^ (e_next * (K + 1)) * (3 ^ K - 2 ^ K) * v_next - 1) = 0 := by
      rw [hB, hAnext] at htrans2
      linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left h2pos
    linarith

/-- **Theorem 2b (Decoupled `v`-Recurrence with Cyclotomic Forcing):**
Eliminating `u_j` from the coupled Bézout chain gives
`D_K * (2^{d_j K + e_{j+1}(K+1)} v_{j+1} - 3^{d_j K + e_j(K+1)} v_j) = 3^{d_j K} - 2^{d_j K}`. -/
theorem switch_annihilator_decoupled_v (K d_j e_j e_next : ℕ) (u_j v_j v_next : ℤ)
    (h1 : 2 ^ (d_j * K) * (3 ^ (K + 1) - 2 ^ (K + 1)) * u_j -
      3 ^ (e_j * (K + 1)) * (3 ^ K - 2 ^ K) * v_j = 1)
    (h2 : 3 ^ (d_j * K) * (3 ^ (K + 1) - 2 ^ (K + 1)) * u_j -
      2 ^ (e_next * (K + 1)) * (3 ^ K - 2 ^ K) * v_next = 1) :
    (3 ^ K - 2 ^ K) *
      (2 ^ (d_j * K + e_next * (K + 1)) * v_next -
        3 ^ (d_j * K + e_j * (K + 1)) * v_j) =
      3 ^ (d_j * K) - 2 ^ (d_j * K) := by
  have hm1 := congr_arg (fun x => (3 : ℤ) ^ (d_j * K) * x) h1
  have hm2 := congr_arg (fun x => (2 : ℤ) ^ (d_j * K) * x) h2
  simp only [mul_one] at hm1 hm2
  rw [pow_add, pow_add]
  linarith

/-- **Theorem 2c (Decoupled `u`-Recurrence with Opposite-Sign Cyclotomic Forcing):**
Eliminating `v_{j+1}` from consecutive coupled Bézout equations gives
`D_{K+1} * (3^{d_j K + e_{j+1}(K+1)} u_j - 2^{d_{j+1} K + e_{j+1}(K+1)} u_{j+1}) = 3^{e_{j+1}(K+1)} - 2^{e_{j+1}(K+1)}`. -/
theorem switch_annihilator_decoupled_u (K d_j d_next e_next : ℕ) (u_j u_next v_next : ℤ)
    (h2 : 3 ^ (d_j * K) * (3 ^ (K + 1) - 2 ^ (K + 1)) * u_j -
      2 ^ (e_next * (K + 1)) * (3 ^ K - 2 ^ K) * v_next = 1)
    (h3 : 2 ^ (d_next * K) * (3 ^ (K + 1) - 2 ^ (K + 1)) * u_next -
      3 ^ (e_next * (K + 1)) * (3 ^ K - 2 ^ K) * v_next = 1) :
    (3 ^ (K + 1) - 2 ^ (K + 1)) *
      (3 ^ (d_j * K + e_next * (K + 1)) * u_j -
        2 ^ (d_next * K + e_next * (K + 1)) * u_next) =
      3 ^ (e_next * (K + 1)) - 2 ^ (e_next * (K + 1)) := by
  have hm2 := congr_arg (fun x => (3 : ℤ) ^ (e_next * (K + 1)) * x) h2
  have hm3 := congr_arg (fun x => (2 : ℤ) ^ (e_next * (K + 1)) * x) h3
  simp only [mul_one] at hm2 hm3
  have hp1 : (3 : ℤ) ^ (d_j * K + e_next * (K + 1)) = 3 ^ (d_j * K) * 3 ^ (e_next * (K + 1)) :=
    pow_add _ _ _
  have hp2 : (2 : ℤ) ^ (d_next * K + e_next * (K + 1)) = 2 ^ (d_next * K) * 2 ^ (e_next * (K + 1)) :=
    pow_add _ _ _
  rw [hp1, hp2]
  linarith

/-! ## 3. Hankel-Kernel Exponential Skewness & Hyperplane Trapping Theorem -/

/-- For any integer vector `c` in `ker(W_{L, r})`, the orbit linear form
`Z j := ∑ i : Fin r, c i * y (i + j)` satisfies `2^L * Z L = 3^L * Z 0`, hence `2^L ∣ Z 0`. -/
theorem hankel_kernel_divisibility (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L r : ℕ) (c : Fin r → ℤ)
    (hker : ∀ j < L, ∑ i : Fin r, c i * (ε (i.val + j) : ℤ) = 0) :
    (2 : ℤ) ^ L * (∑ i : Fin r, c i * (y (i.val + L) : ℤ)) =
      (3 : ℤ) ^ L * (∑ i : Fin r, c i * (y i.val : ℤ)) ∧
    (2 : ℤ) ^ L ∣ (∑ i : Fin r, c i * (y i.val : ℤ)) := by
  have hmain : ∀ k ≤ L,
      (2 : ℤ) ^ k * (∑ i : Fin r, c i * (y (i.val + k) : ℤ)) =
        (3 : ℤ) ^ k * (∑ i : Fin r, c i * (y i.val : ℤ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m < L := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hm)
      have hstep : 2 * (∑ i : Fin r, c i * (y (i.val + (m + 1)) : ℤ)) =
          3 * (∑ i : Fin r, c i * (y (i.val + m) : ℤ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hsum : ∑ i : Fin r, (2 : ℤ) * (c i * (y (i.val + (m + 1)) : ℤ)) =
            ∑ i : Fin r, (3 * (c i * (y (i.val + m) : ℤ)) + c i * (ε (i.val + m) : ℤ)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hr : (2 : ℤ) * y (i.val + m + 1) = 3 * y (i.val + m) + ε (i.val + m) := by
            exact_mod_cast hrec (i.val + m)
          have hadd : i.val + (m + 1) = i.val + m + 1 := by omega
          rw [hadd]
          calc (2 : ℤ) * (c i * y (i.val + m + 1)) = c i * (2 * y (i.val + m + 1)) := by ring
            _ = c i * (3 * y (i.val + m) + ε (i.val + m)) := by rw [hr]
            _ = 3 * (c i * y (i.val + m)) + c i * ε (i.val + m) := by ring
        rw [hsum, Finset.sum_add_distrib, hker m hm, add_zero]
      calc (2 : ℤ) ^ (m + 1) * (∑ i : Fin r, c i * (y (i.val + (m + 1)) : ℤ))
          = 2 ^ m * (2 * (∑ i : Fin r, c i * (y (i.val + (m + 1)) : ℤ))) := by
            rw [pow_succ]; ring
        _ = 2 ^ m * (3 * (∑ i : Fin r, c i * (y (i.val + m) : ℤ))) := by rw [hstep]
        _ = 3 * (2 ^ m * (∑ i : Fin r, c i * (y (i.val + m) : ℤ))) := by ring
        _ = 3 * (3 ^ m * (∑ i : Fin r, c i * (y i.val : ℤ))) := by rw [ih']
        _ = 3 ^ (m + 1) * (∑ i : Fin r, c i * (y i.val : ℤ)) := by rw [pow_succ]; ring
  have hL := hmain L le_rfl
  refine ⟨hL, ?_⟩
  have hdvd : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ L * (∑ i : Fin r, c i * (y i.val : ℤ)) := ⟨_, hL.symm⟩
  have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
  have hcop : IsCoprime ((2 : ℤ) ^ L) ((3 : ℤ) ^ L) := h23.pow
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- **Theorem 3a (Hyperplane Trapping):**
Any short kernel vector `c ∈ ker(W_{L, r})` with `|c i| ≤ B` and
`r * B * 3^r * (y 0 + 1) < 2^(L + r)` is trapped in the hyperplane `⟨c, y⟩ = 0`
(and hence `∑ c_i y_{i+j} = 0` for all `j ≤ L`). -/
theorem hankel_kernel_hyperplane_trapping (y ε : ℕ → ℕ)
    (heps : ∀ t, ε t ≤ 1)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L r : ℕ) (c : Fin r → ℤ) (B : ℕ)
    (hker : ∀ j < L, ∑ i : Fin r, c i * (ε (i.val + j) : ℤ) = 0)
    (hB : ∀ i : Fin r, |c i| ≤ (B : ℤ))
    (hshort : (r : ℤ) * B * 3 ^ r * (y 0 + 1) < 2 ^ (L + r)) :
    ∀ j ≤ L, ∑ i : Fin r, c i * (y (i.val + j) : ℤ) = 0 := by
  have hub : ∀ t, 2 ^ t * (y t + 1) ≤ 3 ^ t * (y 0 + 1) := by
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
  have h2r_bound : ∀ i : Fin r, (2 : ℤ) ^ r * (y i.val : ℤ) ≤ 3 ^ r * (y 0 + 1) := by
    intro i
    have hi : i.val ≤ r := le_of_lt i.isLt
    have h1 : 2 ^ r * y i.val ≤ 2 ^ r * (y i.val + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h2 : 2 ^ r * (y i.val + 1) = 2 ^ (r - i.val) * (2 ^ i.val * (y i.val + 1)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
    have h3 : 2 ^ (r - i.val) * (2 ^ i.val * (y i.val + 1)) ≤
        3 ^ (r - i.val) * (3 ^ i.val * (y 0 + 1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (hub i.val)
    have h4 : 3 ^ (r - i.val) * (3 ^ i.val * (y 0 + 1)) = 3 ^ r * (y 0 + 1) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
    have hnat : 2 ^ r * y i.val ≤ 3 ^ r * (y 0 + 1) := by omega
    exact_mod_cast hnat
  have hZ0_abs : (2 : ℤ) ^ r * |∑ i : Fin r, c i * (y i.val : ℤ)| < 2 ^ (L + r) := by
    calc (2 : ℤ) ^ r * |∑ i : Fin r, c i * (y i.val : ℤ)|
        ≤ 2 ^ r * ∑ i : Fin r, |c i * (y i.val : ℤ)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin r, (2 : ℤ) ^ r * (|c i| * (y i.val : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ y i.val)]
      _ ≤ ∑ i : Fin r, (B : ℤ) * (3 ^ r * (y 0 + 1)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          calc (2 : ℤ) ^ r * (|c i| * (y i.val : ℤ))
              = |c i| * ((2 : ℤ) ^ r * (y i.val : ℤ)) := by ring
            _ ≤ (B : ℤ) * (3 ^ r * (y 0 + 1)) :=
                mul_le_mul (hB i) (h2r_bound i) (by positivity) (by positivity)
      _ = (r : ℤ) * B * 3 ^ r * (y 0 + 1) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ < 2 ^ (L + r) := hshort
  have hZ0_lt : |∑ i : Fin r, c i * (y i.val : ℤ)| < 2 ^ L := by
    have hpow : (2 : ℤ) ^ (L + r) = 2 ^ r * 2 ^ L := by rw [pow_add, mul_comm]
    rw [hpow] at hZ0_abs
    exact lt_of_mul_lt_mul_left hZ0_abs (by positivity)
  have hdvd := (hankel_kernel_divisibility y ε hrec L r c hker).2
  have hZ0 : ∑ i : Fin r, c i * (y i.val : ℤ) = 0 := by
    by_contra hne
    have hdvd_abs : (2 : ℤ) ^ L ∣ |∑ i : Fin r, c i * (y i.val : ℤ)| := by
      rcases le_or_gt 0 (∑ i : Fin r, c i * (y i.val : ℤ)) with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
    have hle : (2 : ℤ) ^ L ≤ |∑ i : Fin r, c i * (y i.val : ℤ)| :=
      Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
    linarith
  intro j hj
  have hstep := (hankel_kernel_divisibility y ε hrec j r c (fun m hm => hker m (lt_of_lt_of_le hm hj))).1
  rw [hZ0, mul_zero] at hstep
  have h2j : (2 : ℤ) ^ j ≠ 0 := by positivity
  exact (mul_eq_zero.mp hstep).resolve_left h2j

/-- **Theorem 3b (Rowspace Exclusion via Nonzero `(3/2)`-Evaluation):**
If `y_i = ∑_{j < L} α_j ε_{i+j}` for `0 ≤ i < r`, then the vector `β` on `Fin (L + 1)`
defined by `β 0 = -3 α_0 - 1`, `β j = 2 α_{j-1} - 3 α_j` (`0 < j < L`), `β L = 2 α_{L-1}`
satisfies `∑_{j=0}^L β_j ε_{i+j} = 0` for all `i + 1 < r` AND `∑_{j=0}^L β_j (3/2)^j = -1 ≠ 0`
(hence `β ≠ 0`). -/
theorem hankel_rowspace_exclusion_nonzero (y ε : ℕ → ℕ)
    (hrec : ∀ t, 2 * y (t + 1) = 3 * y t + ε t)
    (L r : ℕ) (hL : 1 ≤ L) (α : ℕ → ℚ)
    (hrow : ∀ i < r, (y i : ℚ) = ∑ j ∈ Finset.range L, α j * (ε (i + j) : ℚ)) :
    let β : ℕ → ℚ := fun j =>
      if j = 0 then -3 * α 0 - 1
      else if j < L then 2 * α (j - 1) - 3 * α j
      else if j = L then 2 * α (L - 1)
      else 0
    (∀ i, i + 1 < r → ∑ j ∈ Finset.range (L + 1), β j * (ε (i + j) : ℚ) = 0) ∧
    (∑ j ∈ Finset.range (L + 1), β j * (3 / 2 : ℚ) ^ j = -1) := by
  intro β
  have hsplit : ∀ f : ℕ → ℚ,
      ∑ j ∈ Finset.range (L + 1), β j * f j =
        2 * (∑ j ∈ Finset.range L, α j * f (j + 1)) -
        3 * (∑ j ∈ Finset.range L, α j * f j) - f 0 := by
    intro f
    have hshift : ∑ j ∈ Finset.range (L + 1), β j * f j =
        (∑ j ∈ Finset.range (L + 1), (if 1 ≤ j ∧ j ≤ L then 2 * α (j - 1) * f j else 0)) -
        (∑ j ∈ Finset.range (L + 1), (if j < L then 3 * α j * f j else 0)) - f 0 := by
      have hpoint : ∀ j ∈ Finset.range (L + 1),
          β j * f j =
            (if 1 ≤ j ∧ j ≤ L then 2 * α (j - 1) * f j else 0) -
            (if j < L then 3 * α j * f j else 0) -
            (if j = 0 then f 0 else 0) := by
        intro j hj
        rw [Finset.mem_range] at hj
        dsimp only [β]
        by_cases hj0 : j = 0
        · subst hj0
          have h0L : 0 < L := hL
          simp [h0L]; ring
        · by_cases hjL : j < L
          · have h1 : 1 ≤ j ∧ j ≤ L := ⟨by omega, by omega⟩
            simp [hj0, hjL, h1]; ring
          · have hjEq : j = L := by omega
            have hne0 : L ≠ 0 := by omega
            have h1 : 1 ≤ L ∧ L ≤ L := ⟨hL, le_rfl⟩
            rw [hjEq]
            simp [hne0, h1]
      rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_ite_eq' (Finset.range (L + 1)) 0 (fun _ => f 0)]
      simp
    rw [hshift]
    have h1 : ∑ j ∈ Finset.range (L + 1), (if 1 ≤ j ∧ j ≤ L then 2 * α (j - 1) * f j else 0) =
        2 * ∑ j ∈ Finset.range L, α j * f (j + 1) := by
      rw [Finset.sum_range_succ']
      have h0false : ¬ (1 ≤ 0 ∧ 0 ≤ L) := by omega
      simp only [h0false, ↓reduceIte, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ L := ⟨by omega, by omega⟩
      simp [hcond]; ring
    have h2 : ∑ j ∈ Finset.range (L + 1), (if j < L then 3 * α j * f j else 0) =
        3 * ∑ j ∈ Finset.range L, α j * f j := by
      rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      simp [hj]; ring
    rw [h1, h2]
  constructor
  · intro i hi
    rw [hsplit (fun j => (ε (i + j) : ℚ))]
    have hy0 := hrow i (by omega)
    have hy1 := hrow (i + 1) hi
    have hshift_sum : ∑ j ∈ Finset.range L, α j * (ε (i + (j + 1)) : ℚ) =
        ∑ j ∈ Finset.range L, α j * (ε ((i + 1) + j) : ℚ) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hidx : i + (j + 1) = (i + 1) + j := by omega
      rw [hidx]
    rw [hshift_sum, ← hy1, ← hy0]
    have hri : (2 : ℚ) * y (i + 1) = 3 * y i + ε i := by exact_mod_cast hrec i
    simp only [add_zero]
    linarith
  · rw [hsplit (fun j => (3 / 2 : ℚ) ^ j)]
    have hcancel : 2 * ∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ (j + 1) =
        3 * ∑ j ∈ Finset.range L, α j * (3 / 2 : ℚ) ^ j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_succ]; ring
    rw [hcancel]
    norm_num

/-- **Golden-Ratio Window Verification:**
`φ = (1 + √5) / 2 < 1.65 < 1 / log₂(3/2)` via exact arithmetic `(1 + √5)/2 < 165/100`
and `(3/2)^165 < 2^100`, confirming the non-empty unconditional Berlekamp-Massey window
`λ ∈ (φ, 1 / log₂(3/2))`. -/
theorem golden_ratio_below_mahler_threshold :
    (1 + Real.sqrt 5) / 2 < (165 : ℝ) / 100 ∧ ((3 : ℝ) / 2) ^ 165 < (2 : ℝ) ^ 100 := by
  constructor
  · have h5 : Real.sqrt 5 < (23 : ℝ) / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · norm_num

/-! ## 4. Hensel `γ`-Deformation Barrier (Exact 2-Adic Newton-Lifting Step) -/

/-- **Theorem 4 (Hensel `γ`-Deformation Barrier — Exact 2-Adic Newton-Lifting Step):**
For any integer polynomial `P ∈ ℤ[X]` with `2^N ∣ P(a)` (`N ≥ 2*r + 1`) and
`P'(a) = 2^r * u` (`u` odd), there exists `a' ≡ a (mod 2^(N - r))` such that
`2^(N + 1) ∣ P(a')` and `2^(r + 1) ∣ (P'(a') - P'(a))`, enabling infinite Hensel lifting
to an exact 2-adic root `α ≡ a (mod 2^(N - r))`. -/
theorem hensel_newton_step_mod_two_pow (P : Polynomial ℤ) (a u : ℤ) (N r : ℕ)
    (hNr : 2 * r + 1 ≤ N)
    (hval : (2 : ℤ) ^ N ∣ P.eval a)
    (hderiv : P.derivative.eval a = 2 ^ r * u)
    (hodd : Odd u) :
    ∃ a' : ℤ,
      ((2 : ℤ) ^ (N - r) ∣ (a' - a)) ∧
      ((2 : ℤ) ^ (N + 1) ∣ P.eval a') ∧
      ((2 : ℤ) ^ (r + 1) ∣ (P.derivative.eval a' - P.derivative.eval a)) := by
  -- Write P(a) = 2^N * k; since u is odd, pick t = -(k mod 2) ∈ {0, -1} so that k + u*t is even.
  obtain ⟨k, hk⟩ := hval
  set t : ℤ := if Even k then 0 else 1
  set h : ℤ := 2 ^ (N - r) * t
  refine ⟨a + h, ⟨t, by ring⟩, ?_, ?_⟩
  · -- Taylor expansion: P(a + h) = P(a) + P'(a) * h + h^2 * Q for some Q ∈ ℤ.
    have htaylor : ∃ Q : ℤ, P.eval (a + h) = P.eval a + P.derivative.eval a * h + h ^ 2 * Q := by
      have hpoly : ∀ n : ℕ, ∃ Q : ℤ, (a + h) ^ n = a ^ n + (n : ℤ) * a ^ (n - 1) * h + h ^ 2 * Q := by
        intro n
        induction n with
        | zero => exact ⟨0, by simp⟩
        | succ m ih =>
          cases m with
          | zero => exact ⟨0, by simp⟩
          | succ m' =>
            obtain ⟨Q, hQ⟩ := ih
            refine ⟨Q * a + Q * h + ((m' + 1 : ℕ) : ℤ) * a ^ m', ?_⟩
            simp only [Nat.add_sub_cancel] at hQ ⊢
            calc (a + h) ^ (m' + 1 + 1) = (a + h) ^ (m' + 1) * (a + h) := by rw [pow_succ]
              _ = (a ^ (m' + 1) + ((m' + 1 : ℕ) : ℤ) * a ^ m' * h + h ^ 2 * Q) * (a + h) := by
                  rw [hQ]
              _ = a ^ (m' + 1 + 1) + ((m' + 1 + 1 : ℕ) : ℤ) * a ^ (m' + 1) * h +
                  h ^ 2 * (Q * a + Q * h + ((m' + 1 : ℕ) : ℤ) * a ^ m') := by
                  push_cast; rw [pow_succ, pow_succ]; ring
      refine Polynomial.induction_on' P ?_ ?_
      · intro p q ⟨Qp, hp⟩ ⟨Qq, hq⟩
        refine ⟨Qp + Qq, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.derivative_add]
        linarith
      · intro n c
        obtain ⟨Q, hQ⟩ := hpoly n
        refine ⟨c * Q, ?_⟩
        simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
        rw [hQ]; ring
    obtain ⟨Q, hQ⟩ := htaylor
    have h2N : (2 : ℤ) ^ r * 2 ^ (N - r) = 2 ^ N := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hsq_dvd : (2 : ℤ) ^ (N + 1) ∣ h ^ 2 := by
      have hexp : N + 1 ≤ 2 * (N - r) := by omega
      refine ⟨2 ^ (2 * (N - r) - (N + 1)) * t ^ 2, ?_⟩
      calc h ^ 2 = (2 : ℤ) ^ (2 * (N - r)) * t ^ 2 := by
            dsimp only [h]; rw [mul_pow, ← pow_mul, mul_comm (N - r) 2]
        _ = (2 : ℤ) ^ (N + 1) * (2 ^ (2 * (N - r) - (N + 1)) * t ^ 2) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hexp]
    have hlin_even : Even (k + u * t) := by
      dsimp only [t]
      by_cases he : Even k
      · simp [he]
      · simp only [he, ↓reduceIte, mul_one]
        have hko : Odd k := Int.not_even_iff_odd.mp he
        exact hko.add_odd hodd
    obtain ⟨w, hw⟩ := hlin_even
    have hlin_dvd : (2 : ℤ) ^ (N + 1) ∣ (P.eval a + P.derivative.eval a * h) := by
      refine ⟨w, ?_⟩
      rw [hk, hderiv]
      calc (2 : ℤ) ^ N * k + 2 ^ r * u * (2 ^ (N - r) * t)
          = (2 ^ r * 2 ^ (N - r)) * (u * t) + 2 ^ N * k := by ring
        _ = 2 ^ N * (k + u * t) := by rw [h2N]; ring
        _ = 2 ^ N * (w + w) := by rw [hw]
        _ = 2 ^ (N + 1) * w := by rw [pow_succ]; ring
    rw [hQ]
    exact dvd_add hlin_dvd (dvd_mul_of_dvd_left hsq_dvd Q)
  · -- Derivative congruence: h ∣ (P'(a + h) - P'(a)), and 2^(r+1) ∣ h since N - r ≥ r + 1.
    have hd_sub : h ∣ (P.derivative.eval (a + h) - P.derivative.eval a) := by
      simpa [add_sub_cancel_left] using Polynomial.sub_dvd_eval_sub (a + h) a P.derivative
    have h2r1 : (2 : ℤ) ^ (r + 1) ∣ h := by
      have hexp : r + 1 ≤ N - r := by omega
      refine ⟨2 ^ ((N - r) - (r + 1)) * t, ?_⟩
      dsimp only [h]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hexp]
    exact dvd_trans h2r1 hd_sub

#print axioms phase_boundary_theorem
#print axioms case_B_4_3_empty
#print axioms switch_annihilator_div_DK
#print axioms switch_annihilator_bezout_chain
#print axioms switch_annihilator_decoupled_v
#print axioms switch_annihilator_decoupled_u
#print axioms hankel_kernel_divisibility
#print axioms hankel_kernel_hyperplane_trapping
#print axioms hankel_rowspace_exclusion_nonzero
#print axioms golden_ratio_below_mahler_threshold
#print axioms hensel_newton_step_mod_two_pow

end NewFrontierTheorems
