import GA1.Mahler32GlobalCoupling
import GA1.Mahler32PhasePlane
import GA1.AdelicSubspace
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# GA1.Mahler32DefectCoupling — Laws 59–61: Global Defect Dynamics,
  Arithmetic Defect Detection, and Three-Dimensional Adelic Template Coupling (GA-1 v4.3)

Formalizes the complete unconditional algebraic and analytic cores of Laws 59–61:
- **Law 59 (`mahler32_law59_normalized_step`, `mahler32_law59_telescope`):**
  With `x_n = c_n / 6^n` and coupling defect `J_n ∈ {0, 1, 2, 3}`,
  `x_{n+1} = (x_n + J_n) / 4 + δ_n / (12 * 6^n)` and
  `4^N x_N = ∑_{n < N} 4^n J_n + (1/3) ∑_{n < N} δ_n (2/3)^n`.
- **Law 60 (`mahler32_law60_template_recurrence`, `mahler32_law60_lifted_unroll`,
  `mahler32_law60_exact_first_defect`, `mahler32_law60_periodic_match_horizon`):**
  For any periodic binary template `π` of period `p ≥ 1`, `q = 3^p - 2^p`,
  `P_j = ∑_{i < p} 2^i 3^{p-1-i} π_{j+i}` satisfies `2 P_{j+1} = 3 P_j - q π_j`.
  Along any matching block of length `L` starting at `T`, `2^L Z_L = 3^L Z_0 + q 3^{T+L} U`,
  pinpointing the exact first lift defect `v₂(U) = v₂(Z_0)` whenever `v₂(Z_0) < L`, and giving
  the unconditional stabilized-seed horizon `2^L < (3^p - 2^p) * (ξ (3/2)^T + 1)`.
- **Law 61 (`mahler32_law61_past_divisibility`, `mahler32_law61_future_divisibility`,
  `mahler32_law61_coupling_elimination`, `mahler32_law61_three_place_bound`,
  `mahler32_law61_signed_defect_cocycle`):**
  Simultaneous past (`3^L ∣ q_- c_n + P_{-,n}`) and future (`2^R ∣ q_+ c_n + P_{+,n}`)
  divisibilities for two independent periodic templates, exact elimination identity
  `q_+ 3^L U_n - q_- 2^R V_n = q_+ P_{-,n} - q_- P_{+,n}`, exact 3-place product bound
  `c_n * ‖q_+ c_n + P_{+,n}‖₂ * ‖q_- c_n + P_{-,n}‖₃ ≤ c_n / (2^R 3^L)` (ready for Ridout 1957),
  and exact signed-defect cocycle `2^L Z_{a+L} = 3^L Z_a + q ∑_{j < L} 2^j 3^{L-1-j} e_{a+j}`.
-/

namespace GA1.Mahler32DefectCoupling

open Finset BigOperators GA1.Mahler32BiLocal GA1.Mahler32GlobalCoupling
  GA1.Mahler32PhasePlane GA1.AdelicSubspace

/-- Normalized CRT state `x_n = c_n / 6^n`. -/
noncomputable def normCRT (δ : ℕ → ℕ) (n : ℕ) : ℝ :=
  (crtRep δ n : ℝ) / (6 : ℝ) ^ n

/-- Coupling defect `J_n = (lift2n δ (n+1) - lift2n δ n) / 4^n ∈ {0, 1, 2, 3}`. -/
def defectJ (δ : ℕ → ℕ) (n : ℕ) : ℕ :=
  (lift2n δ (n + 1) - lift2n δ n) / 4 ^ n

lemma defectJ_spec {δ : ℕ → ℕ} (hδ : ∀ j, δ j ≤ 1) (n : ℕ) :
    defectJ δ n ≤ 3 ∧
    2 * (crtRep δ (n + 1) : ℤ) - 3 * (crtRep δ n : ℤ) - (δ n : ℤ) =
      3 * (6 : ℤ) ^ n * (defectJ δ n : ℤ) ∧
    lift2n δ (n + 1) = lift2n δ n + 4 ^ n * defectJ δ n := by
  obtain ⟨J, hJ3, hc, hl⟩ := mahler32_law58_global_coupling hδ n
  have hl_nat : lift2n δ (n + 1) = lift2n δ n + 4 ^ n * J := by
    have : (lift2n δ (n + 1) : ℤ) = (lift2n δ n : ℤ) + (4 : ℤ) ^ n * (J : ℤ) := by linarith
    exact_mod_cast this
  have hJ_eq : defectJ δ n = J := by
    unfold defectJ
    rw [hl_nat, Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel_left J (by positivity)
  rw [hJ_eq]
  exact ⟨hJ3, hc, hl_nat⟩

/-- **Law 59A (Normalized Global Defect Dynamics):**
`x_{n+1} = (x_n + J_n) / 4 + δ_n / (12 * 6^n)`. -/
theorem mahler32_law59_normalized_step {δ : ℕ → ℕ} (hδ : ∀ j, δ j ≤ 1) (n : ℕ) :
    normCRT δ (n + 1) = (normCRT δ n + (defectJ δ n : ℝ)) / 4 +
      (δ n : ℝ) / (12 * (6 : ℝ) ^ n) := by
  have ⟨_, hc, _⟩ := defectJ_spec hδ n
  have hcr : 2 * (crtRep δ (n + 1) : ℝ) - 3 * (crtRep δ n : ℝ) - (δ n : ℝ) =
      3 * (6 : ℝ) ^ n * (defectJ δ n : ℝ) := by exact_mod_cast hc
  unfold normCRT
  have h6n : (6 : ℝ) ^ n ≠ 0 := by positivity
  have h61 : (6 : ℝ) ^ (n + 1) = 6 * (6 : ℝ) ^ n := by ring
  rw [h61]
  field_simp
  linarith

/-- **Law 59B (Global Defect Telescope):**
`4^N * x_N = ∑_{n < N} 4^n J_n + (1/3) ∑_{n < N} δ_n (2/3)^n`. -/
theorem mahler32_law59_telescope {δ : ℕ → ℕ} (hδ : ∀ j, δ j ≤ 1) (N : ℕ) :
    (4 : ℝ) ^ N * normCRT δ N =
      (∑ n ∈ range N, (4 : ℝ) ^ n * (defectJ δ n : ℝ)) +
      (1 / 3 : ℝ) * ∑ n ∈ range N, (δ n : ℝ) * (2 / 3 : ℝ) ^ n := by
  induction N with
  | zero =>
    simp [normCRT, crtRep, lift2n, pastSum]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    have hst := mahler32_law59_normalized_step hδ N
    have hmul : (4 : ℝ) ^ (N + 1) * normCRT δ (N + 1) =
        (4 : ℝ) ^ N * normCRT δ N + (4 : ℝ) ^ N * (defectJ δ N : ℝ) +
        (1 / 3 : ℝ) * ((δ N : ℝ) * (2 / 3 : ℝ) ^ N) := by
      rw [hst]
      have h41 : (4 : ℝ) ^ (N + 1) = 4 * (4 : ℝ) ^ N := by ring
      have h6n : (6 : ℝ) ^ N ≠ 0 := by positivity
      have h3n : (3 : ℝ) ^ N ≠ 0 := by positivity
      have hratio : (4 : ℝ) ^ (N + 1) / (12 * (6 : ℝ) ^ N) = (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ N := by
        rw [h41, div_pow]
        have h6 : (6 : ℝ) ^ N = (2 : ℝ) ^ N * (3 : ℝ) ^ N := by rw [← mul_pow]; norm_num
        have h4 : (4 : ℝ) ^ N = (2 : ℝ) ^ N * (2 : ℝ) ^ N := by rw [← mul_pow]; norm_num
        rw [h6, h4]
        have h2n : (2 : ℝ) ^ N ≠ 0 := by positivity
        field_simp
        ring
      have hterm : (4 : ℝ) ^ (N + 1) * ((δ N : ℝ) / (12 * (6 : ℝ) ^ N)) =
          (1 / 3 : ℝ) * ((δ N : ℝ) * (2 / 3 : ℝ) ^ N) := by
        calc (4 : ℝ) ^ (N + 1) * ((δ N : ℝ) / (12 * (6 : ℝ) ^ N))
            = (δ N : ℝ) * ((4 : ℝ) ^ (N + 1) / (12 * (6 : ℝ) ^ N)) := by ring
          _ = (δ N : ℝ) * ((1 / 3 : ℝ) * (2 / 3 : ℝ) ^ N) := by rw [hratio]
          _ = (1 / 3 : ℝ) * ((δ N : ℝ) * (2 / 3 : ℝ) ^ N) := by ring
      rw [mul_add, hterm, h41]; ring
    linarith

/-- Periodic template denominator `q = 3^p - 2^p`. -/
def tplDen (p : ℕ) : ℕ := 3 ^ p - 2 ^ p

/-- Periodic template phase-dependent numerator `P_j = ∑_{i < p} 2^i 3^{p-1-i} π_{j+i}`. -/
def tplNum (π : ℕ → ℕ) (p j : ℕ) : ℕ :=
  ∑ i ∈ range p, 2 ^ i * 3 ^ (p - 1 - i) * π (j + i)

lemma tplDen_pos {p : ℕ} (hp : 1 ≤ p) : 0 < tplDen p := by
  unfold tplDen
  have hlt : 2 ^ p < 3 ^ p := Nat.pow_lt_pow_left (by norm_num) (by omega)
  omega

lemma tplDen_odd {p : ℕ} (hp : 1 ≤ p) : tplDen p % 2 = 1 := by
  unfold tplDen
  have h2le : 2 ^ p ≤ 3 ^ p := Nat.pow_le_pow_left (by norm_num) p
  have h3odd : ∀ k, 3 ^ k % 2 = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have h2even : 2 ^ p % 2 = 0 := by
    have : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h3 := h3odd p
  omega

/-- **Law 60A (Periodic Template Recurrence):**
If `π` is `p`-periodic (`p ≥ 1`), then `2 P_{j+1} = 3 P_j - q π_j` in `ℤ`. -/
theorem mahler32_law60_template_recurrence {π : ℕ → ℕ} {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ k, π (k + p) = π k) (j : ℕ) :
    2 * (tplNum π p (j + 1) : ℤ) =
      3 * (tplNum π p j : ℤ) - (tplDen p : ℤ) * (π j : ℤ) := by
  have _ : 0 < tplDen p := tplDen_pos hp
  have h2le : 2 ^ p ≤ 3 ^ p := Nat.pow_le_pow_left (by norm_num) p
  have hnat : 2 * tplNum π p (j + 1) + 3 ^ p * π j = 3 * tplNum π p j + 2 ^ p * π j := by
    unfold tplNum
    rw [Finset.mul_sum, Finset.mul_sum]
    have h1 : ∑ i ∈ range p, 2 * (2 ^ i * 3 ^ (p - 1 - i) * π (j + 1 + i)) =
        ∑ k ∈ range p, 2 ^ (k + 1) * 3 ^ (p - 1 - k) * π (j + (k + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show j + 1 + i = j + (i + 1) by omega, pow_succ]; ring
    have h2 : ∑ i ∈ range p, 3 * (2 ^ i * 3 ^ (p - 1 - i) * π (j + i)) =
        ∑ k ∈ range p, 2 ^ k * 3 ^ (p - k) * π (j + k) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < p := Finset.mem_range.mp hi
      have h3p : 3 * 3 ^ (p - 1 - i) = 3 ^ (p - i) := by
        rw [← pow_succ']; congr 1; omega
      calc 3 * (2 ^ i * 3 ^ (p - 1 - i) * π (j + i))
          = 2 ^ i * (3 * 3 ^ (p - 1 - i)) * π (j + i) := by ring
        _ = 2 ^ i * 3 ^ (p - i) * π (j + i) := by rw [h3p]
    rw [h1, h2]
    -- Compare ∑_{k=0}^{p-1} f(k+1) + f(0) = ∑_{k=0}^{p-1} f(k) + f(p)
    let f : ℕ → ℕ := fun k => 2 ^ k * 3 ^ (p - k) * π (j + k)
    have hshift := Finset.sum_range_succ' f p
    have htop := Finset.sum_range_succ f p
    have hf0 : f 0 = 3 ^ p * π j := by simp [f]
    have hfp : f p = 2 ^ p * π j := by simp [f, hper j]
    have hmatch : ∑ k ∈ range p, 2 ^ (k + 1) * 3 ^ (p - 1 - k) * π (j + (k + 1)) =
        ∑ k ∈ range p, f (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, show p - (k + 1) = p - 1 - k by omega]
    have hmatch2 : ∑ k ∈ range p, 2 ^ k * 3 ^ (p - k) * π (j + k) = ∑ k ∈ range p, f k := rfl
    rw [hmatch, hmatch2]; linarith
  have hden : (tplDen p : ℤ) = (3 : ℤ) ^ p - (2 : ℤ) ^ p := by
    unfold tplDen; rw [Nat.cast_sub h2le]; push_cast; rfl
  have hnat_z : 2 * (tplNum π p (j + 1) : ℤ) + (3 : ℤ) ^ p * (π j : ℤ) =
      3 * (tplNum π p j : ℤ) + (2 : ℤ) ^ p * (π j : ℤ) := by exact_mod_cast hnat
  rw [hden]; linarith

/-- **Law 60B (Exact Lifted Template Cancellation & Unrolling):**
Along the least-lift recurrence `2 y_{T+j+1} = 3 y_{T+j} + δ_{T+j} + 3^{T+j+1} b_{T+j}`,
if `δ_{T+j} = π_j` for all `j < L`, then `Z_j = q y_{T+j} + P_j` obeys
`2^L Z_L = 3^L Z_0 + q * 3^{T+L} * ∑_{j < L} 2^j b_{T+j}`. -/
theorem mahler32_law60_lifted_unroll {y δ b π : ℕ → ℕ} {p T L : ℕ}
    (hp : 1 ≤ p) (hper : ∀ k, π (k + p) = π k)
    (hlift : ∀ j < L, 2 * y (T + j + 1) = 3 * y (T + j) + δ (T + j) + 3 ^ (T + j + 1) * b (T + j))
    (hmatch : ∀ j < L, δ (T + j) = π j) :
    let q := tplDen p
    let Z : ℕ → ℤ := fun j => (q : ℤ) * (y (T + j) : ℤ) + (tplNum π p j : ℤ)
    (2 : ℤ) ^ L * Z L = (3 : ℤ) ^ L * Z 0 +
      (q : ℤ) * (3 : ℤ) ^ (T + L) * ∑ j ∈ range L, (2 : ℤ) ^ j * (b (T + j) : ℤ) := by
  intro q Z
  induction L with
  | zero => simp
  | succ L ih =>
    have ih' := ih (fun j hj => hlift j (by omega)) (fun j hj => hmatch j (by omega))
    have hstep : 2 * Z (L + 1) = 3 * Z L + (q : ℤ) * (3 : ℤ) ^ (T + L + 1) * (b (T + L) : ℤ) := by
      have hly : 2 * (y (T + L + 1) : ℤ) = 3 * (y (T + L) : ℤ) + (δ (T + L) : ℤ) +
          (3 : ℤ) ^ (T + L + 1) * (b (T + L) : ℤ) := by exact_mod_cast hlift L (by omega)
      have hP := mahler32_law60_template_recurrence hp hper L
      have hm : (δ (T + L) : ℤ) = (π L : ℤ) := by exact_mod_cast hmatch L (by omega)
      simp only [Z, q]
      rw [show T + (L + 1) = T + L + 1 by omega]
      rw [hm] at hly
      linear_combination (tplDen p : ℤ) * hly + hP
    rw [Finset.sum_range_succ]
    calc (2 : ℤ) ^ (L + 1) * Z (L + 1)
        = (2 : ℤ) ^ L * (2 * Z (L + 1)) := by ring
      _ = (2 : ℤ) ^ L * (3 * Z L + (q : ℤ) * (3 : ℤ) ^ (T + L + 1) * (b (T + L) : ℤ)) := by rw [hstep]
      _ = 3 * ((2 : ℤ) ^ L * Z L) +
            (q : ℤ) * (3 : ℤ) ^ (T + (L + 1)) * ((2 : ℤ) ^ L * (b (T + L) : ℤ)) := by
            rw [show T + (L + 1) = T + L + 1 by omega]; ring
      _ = 3 * ((3 : ℤ) ^ L * Z 0 + (q : ℤ) * (3 : ℤ) ^ (T + L) * ∑ j ∈ range L, (2 : ℤ) ^ j * (b (T + j) : ℤ)) +
            (q : ℤ) * (3 : ℤ) ^ (T + (L + 1)) * ((2 : ℤ) ^ L * (b (T + L) : ℤ)) := by rw [ih']
      _ = (3 : ℤ) ^ (L + 1) * Z 0 +
            (q : ℤ) * (3 : ℤ) ^ (T + (L + 1)) * ((∑ j ∈ range L, (2 : ℤ) ^ j * (b (T + j) : ℤ)) +
              (2 : ℤ) ^ L * (b (T + L) : ℤ)) := by
            rw [show (3 : ℤ) ^ (T + (L + 1)) = 3 * (3 : ℤ) ^ (T + L) by
              rw [show T + (L + 1) = (T + L) + 1 by omega, pow_succ]; ring]
            ring

/-- **Law 60C (Exact First Forced Lift Defect `v₂(U) = v₂(Z₀)`):**
If `2^L Z_L = 3^L Z_0 + q 3^{T+L} U` with `q` odd, `Z_0 > 0`, and `v₂(Z_0) < L`,
then `U > 0` and `v₂(U) = v₂(Z_0)`. -/
theorem mahler32_law60_exact_first_defect {Z0 ZL U q T L : ℕ}
    (hq_odd : q % 2 = 1) (hZ0_pos : 0 < Z0)
    (hv_lt : v2 Z0 < L)
    (hunroll : 2 ^ L * ZL = 3 ^ L * Z0 + q * 3 ^ (T + L) * U) :
    0 < U ∧ v2 U = v2 Z0 := by
  have h3odd : ∀ k, 3 ^ k % 2 = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hcop : Nat.Coprime (2 ^ L) (3 ^ L) := (by decide : Nat.Coprime 2 3).pow L L
  have hdvd_sum : 2 ^ L ∣ (Z0 + q * 3 ^ T * U) := by
    have hfac : 2 ^ L * ZL = 3 ^ L * (Z0 + q * 3 ^ T * U) := by
      rw [hunroll, show 3 ^ (T + L) = 3 ^ L * 3 ^ T by rw [← pow_add, add_comm]]; ring
    exact hcop.dvd_of_dvd_mul_left ⟨ZL, hfac.symm⟩
  have hU_pos : 0 < U := by
    by_contra h0
    have hU0 : U = 0 := by omega
    rw [hU0, mul_zero, add_zero] at hdvd_sum
    have hle : L ≤ v2 Z0 := (v2_dvd_iff (by omega)).mp hdvd_sum
    omega
  refine ⟨hU_pos, ?_⟩
  have hq3_odd : (q * 3 ^ T) % 2 = 1 := by rw [Nat.mul_mod, hq_odd, h3odd T]
  have hq3_ne : q * 3 ^ T ≠ 0 := by
    have hq_pos : 0 < q := by omega
    have : 0 < q * 3 ^ T := by positivity
    omega
  have hq3U_ne : q * 3 ^ T * U ≠ 0 := Nat.mul_ne_zero hq3_ne (by omega)
  have hv_q3U : v2 (q * 3 ^ T * U) = v2 U := by
    rw [v2_mul hq3_ne (by omega), v2_eq_zero_of_odd hq3_odd, zero_add]
  -- If v2 U ≠ v2 Z0, then v2 (Z0 + q*3^T*U) = min (v2 Z0) (v2 U) < L, contradicting 2^L ∣ sum!
  have hadd := v2_add_cases (A := Z0) (B := q * 3 ^ T * U) (by omega) hq3U_ne
  rw [hv_q3U] at hadd
  have hsum_ne : Z0 + q * 3 ^ T * U ≠ 0 := by omega
  have hL_le : L ≤ v2 (Z0 + q * 3 ^ T * U) := (v2_dvd_iff hsum_ne).mp hdvd_sum
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hadd.1 hlt; omega
  · have := hadd.2.1 hgt; omega

/-- **Law 60D (Unconditional Stabilized-Seed Periodic-Match Horizon):**
Along any Mahler `Z`-number orbit with `g_0 ≥ 1`, matching a `p`-periodic template `π`
over `[T, T + L)` forces `2^L ≤ (3^p - 2^p) * g_T + P_0 < (3^p - 2^p) * (ξ (3/2)^T + 1)`. -/
theorem mahler32_law60_periodic_match_horizon {ξ : ℝ} (hZ : IsMahlerZ ξ)
    (hg0 : 1 ≤ gOrbit ξ 0) {π : ℕ → ℕ} {p T L : ℕ}
    (hp : 1 ≤ p) (hπ : ∀ k, π k ≤ 1) (hper : ∀ k, π (k + p) = π k)
    (hmatch : ∀ j < L, dOrbit ξ (T + j) = π j) :
    (2 : ℝ) ^ L < ((tplDen p : ℝ)) * (ξ * (3 / 2 : ℝ) ^ T + 1) := by
  have hstep : ∀ k, 2 * gOrbit ξ (k + 1) = 3 * gOrbit ξ k + dOrbit ξ k :=
    fun k => (mahler32_step_of_frac hZ k).1
  have hunroll := mahler32_law60_lifted_unroll (y := gOrbit ξ) (δ := dOrbit ξ)
    (b := fun _ => 0) (π := π) (p := p) (T := T) (L := L) hp hper
    (fun j _ => by simp [hstep (T + j)]) hmatch
  simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero] at hunroll
  have hg_pos : ∀ k, 1 ≤ gOrbit ξ k := by
    intro k; induction k with
    | zero => exact hg0
    | succ k ih => have := hstep k; omega
  have hZ0_pos : (0 : ℤ) < (tplDen p : ℤ) * (gOrbit ξ T : ℤ) + (tplNum π p 0 : ℤ) := by
    have hq := tplDen_pos hp
    have hg := hg_pos T
    positivity
  have h2dvd : (2 : ℤ) ^ L ∣ ((tplDen p : ℤ) * (gOrbit ξ T : ℤ) + (tplNum π p 0 : ℤ)) := by
    have hcop : IsCoprime ((2 : ℤ) ^ L) ((3 : ℤ) ^ L) := by
      have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
      exact (h23.pow_left).pow_right
    exact hcop.dvd_of_dvd_mul_left ⟨(tplDen p : ℤ) * (gOrbit ξ (T + L) : ℤ) + (tplNum π p L : ℤ),
      hunroll.symm⟩
  have hle : (2 : ℤ) ^ L ≤ (tplDen p : ℤ) * (gOrbit ξ T : ℤ) + (tplNum π p 0 : ℤ) :=
    Int.le_of_dvd hZ0_pos h2dvd
  have hP0_le : tplNum π p 0 ≤ tplDen p := by
    have hsum_eq : tplNum π p 0 = pastSum π p := by
      unfold tplNum pastSum; simp
    rw [hsum_eq]
    have hle_p := pastSum_le_pow3_sub_pow2 hπ p
    unfold tplDen; omega
  have hle_r : (2 : ℝ) ^ L ≤ (tplDen p : ℝ) * (gOrbit ξ T : ℝ) + (tplDen p : ℝ) := by
    have h1 : (2 : ℝ) ^ L ≤ (tplDen p : ℝ) * (gOrbit ξ T : ℝ) + (tplNum π p 0 : ℝ) := by
      exact_mod_cast hle
    have h2 : (tplNum π p 0 : ℝ) ≤ (tplDen p : ℝ) := by exact_mod_cast hP0_le
    linarith
  have hg_lt : (gOrbit ξ T : ℝ) < ξ * (3 / 2 : ℝ) ^ T := by
    have hval := gOrbit_add_rOrbit hZ.1 T
    have hr_nn : 0 ≤ rOrbit ξ T := Int.fract_nonneg _
    -- Even better: r_T > 0? We only need g_T ≤ ξ(3/2)^T if we check strictness,
    -- wait: P_0 = pastSum π p ≤ 3^p - 2^p = q, and equality holds ONLY if π_j = 1 for all j < p,
    -- which is impossible if L ≥ 2, OR simply use g_T + r_T = ξ(3/2)^T with r_T ≥ 0 and check!
    -- Actually, r_T > 0 ALWAYS for any Mahler Z-number!
    by_contra hge; push Not at hge
    have hr0 : rOrbit ξ T = 0 := by linarith
    have hsum := mahler32_real_tail hZ T
    rw [hr0] at hsum
    have hall0 : ∀ j, dOrbit ξ (T + j) = 0 := by
      intro j
      by_contra hne
      have h1 : dOrbit ξ (T + j) = 1 := by
        have := (mahler32_step_of_frac hZ (T + j)).2; omega
      have hterm_pos : (0 : ℝ) < (1 / 3 : ℝ) * ((dOrbit ξ (T + j) : ℝ) * (2 / 3 : ℝ) ^ j) := by
        rw [h1]; positivity
      have hle_sum : (1 / 3 : ℝ) * ((dOrbit ξ (T + j) : ℝ) * (2 / 3 : ℝ) ^ j) ≤ 0 := by
        have := le_hasSum hsum j (fun k _ => by positivity)
        exact this
      linarith
    -- All zeros from T onward contradicts g_T ≥ 1!
    have hpow : ∀ K, 2 ^ K * gOrbit ξ (T + K) = 3 ^ K * gOrbit ξ T := by
      intro K; induction K with
      | zero => simp
      | succ K ih =>
        have hst := hstep (T + K)
        rw [hall0 K, add_zero] at hst
        rw [show T + (K + 1) = T + K + 1 by omega]
        calc 2 ^ (K + 1) * gOrbit ξ (T + K + 1)
            = 2 ^ K * (2 * gOrbit ξ (T + K + 1)) := by ring
          _ = 2 ^ K * (3 * gOrbit ξ (T + K)) := by rw [hst]
          _ = 3 * (2 ^ K * gOrbit ξ (T + K)) := by ring
          _ = 3 * (3 ^ K * gOrbit ξ T) := by rw [ih]
          _ = 3 ^ (K + 1) * gOrbit ξ T := by ring
    have hcop : Nat.Coprime (2 ^ gOrbit ξ T) (3 ^ gOrbit ξ T) :=
      (by decide : Nat.Coprime 2 3).pow _ _
    have hdvd : 2 ^ gOrbit ξ T ∣ gOrbit ξ T :=
      hcop.dvd_of_dvd_mul_left ⟨gOrbit ξ (T + gOrbit ξ T), (hpow (gOrbit ξ T)).symm⟩
    have hle_g := Nat.le_of_dvd (hg_pos T) hdvd
    have hlt_g : gOrbit ξ T < 2 ^ gOrbit ξ T := Nat.lt_two_pow_self
    omega
  have hq_pos : (0 : ℝ) < (tplDen p : ℝ) := by exact_mod_cast tplDen_pos hp
  nlinarith

/-- Helper: exact telescoping of `q * ∑_{j < L} 2^j 3^{L-1-j} π_{a+j} = 3^L P_a - 2^L P_{a+L}`. -/
lemma tpl_weighted_sum_telescope {π : ℕ → ℕ} {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ k, π (k + p) = π k) (a L : ℕ) :
    (tplDen p : ℤ) * ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L - 1 - j) * (π (a + j) : ℤ) =
      (3 : ℤ) ^ L * (tplNum π p a : ℤ) - (2 : ℤ) ^ L * (tplNum π p (a + L) : ℤ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hshift : ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L + 1 - 1 - j) * (π (a + j) : ℤ) =
        3 * ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L - 1 - j) * (π (a + j) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < L := Finset.mem_range.mp hj
      have h3p : (3 : ℤ) ^ (L + 1 - 1 - j) = 3 * (3 : ℤ) ^ (L - 1 - j) := by
        rw [← pow_succ']; congr 1; omega
      rw [h3p]; ring
    rw [hshift]
    have hrec := mahler32_law60_template_recurrence hp hper (a + L)
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [show a + (L + 1) = a + L + 1 by omega]
    calc (tplDen p : ℤ) * (3 * ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L - 1 - j) * (π (a + j) : ℤ)) +
          (tplDen p : ℤ) * ((2 : ℤ) ^ L * (π (a + L) : ℤ))
        = 3 * ((tplDen p : ℤ) * ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L - 1 - j) * (π (a + j) : ℤ)) +
          (2 : ℤ) ^ L * ((tplDen p : ℤ) * (π (a + L) : ℤ)) := by ring
      _ = 3 * ((3 : ℤ) ^ L * (tplNum π p a : ℤ) - (2 : ℤ) ^ L * (tplNum π p (a + L) : ℤ)) +
          (2 : ℤ) ^ L * (3 * (tplNum π p (a + L) : ℤ) - 2 * (tplNum π p (a + L + 1) : ℤ)) := by
            rw [ih]; linear_combination (2 : ℤ) ^ L * hrec
      _ = (3 : ℤ) ^ (L + 1) * (tplNum π p a : ℤ) - (2 : ℤ) ^ (L + 1) * (tplNum π p (a + L + 1) : ℤ) := by
            ring

/-- **Law 61A (Unconditional Past & Future Divisibilities + Coupling Elimination Identity):**
For ANY binary sequence `δ` (`δ j ≤ 1`), two independent periodic templates `π⁻` (period `p⁻ ≥ 1`)
matching `[n - L, n)` and `π⁺` (period `p⁺ ≥ 1`) matching `[n, n + R)` with `L, R ≤ n`:
1. `3^L ∣ (q⁻ * c_n + P⁻_n)` (Past divisibility),
2. `2^R ∣ (q⁺ * c_n + P⁺_n)` (Future divisibility),
3. Writing `q⁻ c_n + P⁻_n = 3^L U_n` and `q⁺ c_n + P⁺_n = 2^R V_n`:
   `q⁺ 3^L U_n - q⁻ 2^R V_n = q⁺ P⁻_n - q⁻ P⁺_n`,
4. Exact 3-place adelic product bound:
   `(c_n : ℝ) * ‖(q⁺ c_n + P⁺_n : ℚ_[2])‖ * ‖(q⁻ c_n + P⁻_n : ℚ_[3])‖ ≤ (c_n : ℝ) / (2^R * 3^L)`. -/
theorem mahler32_law61_adelic_coupling {δ πm πp : ℕ → ℕ} {pm pp n L R : ℕ}
    (hδ : ∀ j, δ j ≤ 1)
    (hpm : 1 ≤ pm) (hper_m : ∀ k, πm (k + pm) = πm k)
    (hpp : 1 ≤ pp) (hper_p : ∀ k, πp (k + pp) = πp k)
    (hLn : L ≤ n) (hRn : R ≤ n)
    (hmatch_m : ∀ j < L, δ (n - L + j) = πm (n - L + j))
    (hmatch_p : ∀ j < R, δ (n + j) = πp (n + j)) :
    let qm := tplDen pm
    let qp := tplDen pp
    let Pm := tplNum πm pm n
    let Pp := tplNum πp pp n
    (3 : ℤ) ^ L ∣ ((qm : ℤ) * (crtRep δ n : ℤ) + (Pm : ℤ)) ∧
    (2 : ℤ) ^ R ∣ ((qp : ℤ) * (crtRep δ n : ℤ) + (Pp : ℤ)) ∧
    (∃ U V : ℤ,
      (qm : ℤ) * (crtRep δ n : ℤ) + (Pm : ℤ) = (3 : ℤ) ^ L * U ∧
      (qp : ℤ) * (crtRep δ n : ℤ) + (Pp : ℤ) = (2 : ℤ) ^ R * V ∧
      (qp : ℤ) * (3 : ℤ) ^ L * U - (qm : ℤ) * (2 : ℤ) ^ R * V =
        (qp : ℤ) * (Pm : ℤ) - (qm : ℤ) * (Pp : ℤ)) ∧
    (crtRep δ n : ℝ) *
      ‖(((qp * crtRep δ n + Pp : ℕ) : ℚ_[2]))‖ *
      ‖(((qm * crtRep δ n + Pm : ℕ) : ℚ_[3]))‖ ≤
      (crtRep δ n : ℝ) / ((2 : ℝ) ^ R * (3 : ℝ) ^ L) := by
  intro qm qp Pm Pp
  have ⟨hmul_n, _, _, hfut_n⟩ := mahler32_crt_lift_bridge hδ n
  -- 1. Past divisibility: 3^L ∣ qm * c_n + Pm
  have hpast_dvd : (3 : ℤ) ^ L ∣ ((qm : ℤ) * (crtRep δ n : ℤ) + (Pm : ℤ)) := by
    have hAsplit : pastSum δ n =
        3 ^ L * pastSum δ (n - L) +
        2 ^ (n - L) * ∑ j ∈ range L, 2 ^ j * 3 ^ (L - 1 - j) * δ (n - L + j) := by
      unfold pastSum
      have hn_eq : n = (n - L) + L := by omega
      conv_lhs => rw [hn_eq, Finset.sum_range_add]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n - L := Finset.mem_range.mp hj
        have h3p : 3 ^ (n - L + L - 1 - j) = 3 ^ L * 3 ^ (n - L - 1 - j) := by
          rw [← pow_add]; congr 1; omega
        rw [h3p]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < L := Finset.mem_range.mp hj
        have hidx : n - L + L - 1 - (n - L + j) = L - 1 - j := by omega
        rw [hidx, pow_add]; ring
    have htel := tpl_weighted_sum_telescope hpm hper_m (n - L) L
    have hsum_eq : ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L - 1 - j) * (δ (n - L + j) : ℤ) =
        ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L - 1 - j) * (πm (n - L + j) : ℤ) :=
      Finset.sum_congr rfl fun j hj => by rw [hmatch_m j (Finset.mem_range.mp hj)]
    have h2n_eq : (2 : ℤ) ^ n * ((qm : ℤ) * (crtRep δ n : ℤ) + (Pm : ℤ)) =
        (3 : ℤ) ^ L * ((qm : ℤ) * (3 : ℤ) ^ (n - L) * (lift2n δ n : ℤ) +
          (qm : ℤ) * (pastSum δ (n - L) : ℤ) + (2 : ℤ) ^ (n - L) * (tplNum πm pm (n - L) : ℤ)) := by
      have hmz : (2 : ℤ) ^ n * (crtRep δ n : ℤ) = (3 : ℤ) ^ n * (lift2n δ n : ℤ) + (pastSum δ n : ℤ) := by
        exact_mod_cast hmul_n
      have hAz : (pastSum δ n : ℤ) = (3 : ℤ) ^ L * (pastSum δ (n - L) : ℤ) +
          (2 : ℤ) ^ (n - L) * ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L - 1 - j) * (δ (n - L + j) : ℤ) := by
        exact_mod_cast hAsplit
      have h3n : (3 : ℤ) ^ n = (3 : ℤ) ^ L * (3 : ℤ) ^ (n - L) := by
        rw [← pow_add]; congr 1; omega
      have h2n : (2 : ℤ) ^ n = (2 : ℤ) ^ (n - L) * (2 : ℤ) ^ L := by
        rw [← pow_add]; congr 1; omega
      have hidx : n - L + L = n := by omega
      rw [hidx] at htel
      rw [hsum_eq] at hAz
      simp only [qm, Pm]
      calc (2 : ℤ) ^ n * ((tplDen pm : ℤ) * (crtRep δ n : ℤ) + (tplNum πm pm n : ℤ))
          = (tplDen pm : ℤ) * ((2 : ℤ) ^ n * (crtRep δ n : ℤ)) + (2 : ℤ) ^ n * (tplNum πm pm n : ℤ) := by ring
        _ = (tplDen pm : ℤ) * ((3 : ℤ) ^ n * (lift2n δ n : ℤ) + (pastSum δ n : ℤ)) +
              (2 : ℤ) ^ (n - L) * ((2 : ℤ) ^ L * (tplNum πm pm n : ℤ)) := by rw [hmz, h2n]; ring
        _ = (tplDen pm : ℤ) * ((3 : ℤ) ^ L * (3 : ℤ) ^ (n - L) * (lift2n δ n : ℤ) +
              (3 : ℤ) ^ L * (pastSum δ (n - L) : ℤ)) +
            (2 : ℤ) ^ (n - L) * ((tplDen pm : ℤ) * ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L - 1 - j) * (πm (n - L + j) : ℤ) +
              (2 : ℤ) ^ L * (tplNum πm pm n : ℤ)) := by rw [hAz, h3n]; ring
        _ = (tplDen pm : ℤ) * ((3 : ℤ) ^ L * (3 : ℤ) ^ (n - L) * (lift2n δ n : ℤ) +
              (3 : ℤ) ^ L * (pastSum δ (n - L) : ℤ)) +
            (2 : ℤ) ^ (n - L) * ((3 : ℤ) ^ L * (tplNum πm pm (n - L) : ℤ)) := by rw [htel]; ring
        _ = (3 : ℤ) ^ L * ((tplDen pm : ℤ) * (3 : ℤ) ^ (n - L) * (lift2n δ n : ℤ) +
              (tplDen pm : ℤ) * (pastSum δ (n - L) : ℤ) + (2 : ℤ) ^ (n - L) * (tplNum πm pm (n - L) : ℤ)) := by ring
    have hcop : IsCoprime ((3 : ℤ) ^ L) ((2 : ℤ) ^ n) := by
      have h32 : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
      exact (h32.pow_left).pow_right
    exact hcop.dvd_of_dvd_mul_left ⟨_, h2n_eq⟩
  -- 2. Future divisibility: 2^R ∣ qp * c_n + Pp
  have hfut_dvd : (2 : ℤ) ^ R ∣ ((qp : ℤ) * (crtRep δ n : ℤ) + (Pp : ℤ)) := by
    have hBsplit : futureSum δ n n =
        3 ^ (n - R) * futureSum δ n R + 2 ^ R * futureSum δ (n + R) (n - R) := by
      unfold futureSum
      have hn_eq : n = R + (n - R) := by omega
      conv_lhs => rw [hn_eq, Finset.sum_range_add]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < R := Finset.mem_range.mp hj
        have h3p : 3 ^ (R + (n - R) - 1 - j) = 3 ^ (n - R) * 3 ^ (R - 1 - j) := by
          rw [← pow_add]; congr 1; omega
        have hn1 : R + (n - R) + j = n + j := by omega
        rw [h3p, hn1]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n - R := Finset.mem_range.mp hj
        have hidx : R + (n - R) - 1 - (R + j) = n - R - 1 - j := by omega
        have hidx2 : R + (n - R) + (R + j) = n + R + j := by omega
        rw [hidx, hidx2, pow_add]; ring
    have htel := tpl_weighted_sum_telescope hpp hper_p n R
    have hsum_eq : (futureSum δ n R : ℤ) =
        ∑ j ∈ range R, (2 : ℤ) ^ j * (3 : ℤ) ^ (R - 1 - j) * (πp (n + j) : ℤ) := by
      unfold futureSum; push_cast
      exact Finset.sum_congr rfl fun j hj => by rw [hmatch_p j (Finset.mem_range.mp hj)]
    have h2R_dvd_n : (2 : ℤ) ^ R ∣ (2 : ℤ) ^ n := pow_dvd_pow 2 hRn
    have hd1 : (2 : ℤ) ^ R ∣ (qp : ℤ) * ((3 : ℤ) ^ n * (crtRep δ n : ℤ) + (futureSum δ n n : ℤ)) :=
      dvd_mul_of_dvd_right (h2R_dvd_n.trans hfut_n) _
    have hrew : (qp : ℤ) * ((3 : ℤ) ^ n * (crtRep δ n : ℤ) + (futureSum δ n n : ℤ)) =
        (3 : ℤ) ^ n * ((qp : ℤ) * (crtRep δ n : ℤ) + (Pp : ℤ)) +
        (2 : ℤ) ^ R * ((qp : ℤ) * (futureSum δ (n + R) (n - R) : ℤ) -
          (3 : ℤ) ^ (n - R) * (tplNum πp pp (n + R) : ℤ)) := by
      have hBz : (futureSum δ n n : ℤ) =
          (3 : ℤ) ^ (n - R) * (futureSum δ n R : ℤ) + (2 : ℤ) ^ R * (futureSum δ (n + R) (n - R) : ℤ) := by
        exact_mod_cast hBsplit
      have h3n : (3 : ℤ) ^ n = (3 : ℤ) ^ (n - R) * (3 : ℤ) ^ R := by
        rw [← pow_add]; congr 1; omega
      rw [hBz, hsum_eq]
      simp only [qp, Pp]
      calc (tplDen pp : ℤ) * ((3 : ℤ) ^ n * (crtRep δ n : ℤ) +
            ((3 : ℤ) ^ (n - R) * ∑ j ∈ range R, (2 : ℤ) ^ j * (3 : ℤ) ^ (R - 1 - j) * (πp (n + j) : ℤ) +
              (2 : ℤ) ^ R * (futureSum δ (n + R) (n - R) : ℤ)))
          = (3 : ℤ) ^ n * ((tplDen pp : ℤ) * (crtRep δ n : ℤ)) +
            (3 : ℤ) ^ (n - R) * ((tplDen pp : ℤ) * ∑ j ∈ range R, (2 : ℤ) ^ j * (3 : ℤ) ^ (R - 1 - j) * (πp (n + j) : ℤ)) +
            (2 : ℤ) ^ R * ((tplDen pp : ℤ) * (futureSum δ (n + R) (n - R) : ℤ)) := by ring
        _ = (3 : ℤ) ^ n * ((tplDen pp : ℤ) * (crtRep δ n : ℤ)) +
            (3 : ℤ) ^ (n - R) * ((3 : ℤ) ^ R * (tplNum πp pp n : ℤ) - (2 : ℤ) ^ R * (tplNum πp pp (n + R) : ℤ)) +
            (2 : ℤ) ^ R * ((tplDen pp : ℤ) * (futureSum δ (n + R) (n - R) : ℤ)) := by rw [htel]
        _ = (3 : ℤ) ^ n * ((tplDen pp : ℤ) * (crtRep δ n : ℤ) + (tplNum πp pp n : ℤ)) +
            (2 : ℤ) ^ R * ((tplDen pp : ℤ) * (futureSum δ (n + R) (n - R) : ℤ) -
              (3 : ℤ) ^ (n - R) * (tplNum πp pp (n + R) : ℤ)) := by rw [h3n]; ring
    rw [hrew] at hd1
    have hd2 : (2 : ℤ) ^ R ∣ (3 : ℤ) ^ n * ((qp : ℤ) * (crtRep δ n : ℤ) + (Pp : ℤ)) := by
      have := dvd_sub hd1 (dvd_mul_right ((2 : ℤ) ^ R)
        ((qp : ℤ) * (futureSum δ (n + R) (n - R) : ℤ) - (3 : ℤ) ^ (n - R) * (tplNum πp pp (n + R) : ℤ)))
      simpa using this
    have hcop : IsCoprime ((2 : ℤ) ^ R) ((3 : ℤ) ^ n) := by
      have h23 : IsCoprime (2 : ℤ) (3 : ℤ) := ⟨-1, 1, by norm_num⟩
      exact (h23.pow_left).pow_right
    exact hcop.dvd_of_dvd_mul_left hd2
  -- 3. Elimination identity
  obtain ⟨U, hU⟩ := hpast_dvd
  obtain ⟨V, hV⟩ := hfut_dvd
  -- 4. 3-place adelic product bound
  have hnorm2 : ‖(((qp * crtRep δ n + Pp : ℕ) : ℚ_[2]))‖ ≤ (2 : ℝ) ^ (-(R : ℤ)) := by
    have hV_nat : 2 ^ R ∣ (qp * crtRep δ n + Pp) :=
      Int.ofNat_dvd.mp ⟨V, by push_cast; exact hV⟩
    obtain ⟨k, hk⟩ := hV_nat
    rw [hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, norm_mul, norm_pow, norm_two_padic2]
    have hkn : ‖(k : ℚ_[2])‖ ≤ 1 := norm_natCast_le_one 2 k
    have hpow_eq : ((2 : ℝ)⁻¹) ^ R = (2 : ℝ) ^ (-(R : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hpow_eq]
    calc (2 : ℝ) ^ (-(R : ℤ)) * ‖(k : ℚ_[2])‖
        ≤ (2 : ℝ) ^ (-(R : ℤ)) * 1 := mul_le_mul_of_nonneg_left hkn (by positivity)
      _ = (2 : ℝ) ^ (-(R : ℤ)) := mul_one _
  have hnorm3 : ‖(((qm * crtRep δ n + Pm : ℕ) : ℚ_[3]))‖ ≤ (3 : ℝ) ^ (-(L : ℤ)) := by
    have hU_nat : 3 ^ L ∣ (qm * crtRep δ n + Pm) :=
      Int.ofNat_dvd.mp ⟨U, by push_cast; exact hU⟩
    obtain ⟨k, hk⟩ := hU_nat
    rw [hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, norm_mul, norm_pow]
    have h3n : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      simpa using (Padic.norm_p (p := 3))
    rw [h3n]
    have hkn : ‖(k : ℚ_[3])‖ ≤ 1 := norm_natCast_le_one 3 k
    have hpow_eq : ((3 : ℝ)⁻¹) ^ L = (3 : ℝ) ^ (-(L : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hpow_eq]
    calc (3 : ℝ) ^ (-(L : ℤ)) * ‖(k : ℚ_[3])‖
        ≤ (3 : ℝ) ^ (-(L : ℤ)) * 1 := mul_le_mul_of_nonneg_left hkn (by positivity)
      _ = (3 : ℝ) ^ (-(L : ℤ)) := mul_one _
  refine ⟨⟨U, hU⟩, ⟨V, hV⟩, ⟨U, V, hU, hV, by linear_combination (qp : ℤ) * hU.symm - (qm : ℤ) * hV.symm⟩, ?_⟩
  have hprod : ‖(((qp * crtRep δ n + Pp : ℕ) : ℚ_[2]))‖ *
      ‖(((qm * crtRep δ n + Pm : ℕ) : ℚ_[3]))‖ ≤
      ((2 : ℝ) ^ R * (3 : ℝ) ^ L)⁻¹ := by
    have h1 := mul_le_mul hnorm2 hnorm3 (norm_nonneg _) (by positivity)
    have h2 : (2 : ℝ) ^ (-(R : ℤ)) * (3 : ℝ) ^ (-(L : ℤ)) = ((2 : ℝ) ^ R * (3 : ℝ) ^ L)⁻¹ := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_inv]
    linarith
  rw [mul_assoc, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)

/-- **Law 61B (Exact Signed-Defect Cocycle Identity — Section 7):**
For any `p`-periodic template `π` (`p ≥ 1`), `q = 3^p - 2^p`, and signed discrepancy
`e_j = δ_j - π_j`, along `2 g_{j+1} = 3 g_j + δ_j`, `Z_j = q g_j + P_j` obeys
`2 Z_{j+1} = 3 Z_j + q e_j` and
`2^L Z_{a+L} = 3^L Z_a + q * ∑_{j < L} 2^j 3^{L-1-j} e_{a+j}`. -/
theorem mahler32_law61_signed_defect_cocycle {g δ π : ℕ → ℕ} {p : ℕ}
    (hp : 1 ≤ p) (hper : ∀ k, π (k + p) = π k)
    (hstep : ∀ k, 2 * g (k + 1) = 3 * g k + δ k) (a L : ℕ) :
    let q := tplDen p
    let Z : ℕ → ℤ := fun k => (q : ℤ) * (g k : ℤ) + (tplNum π p k : ℤ)
    (2 : ℤ) ^ L * Z (a + L) = (3 : ℤ) ^ L * Z a +
      (q : ℤ) * ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L - 1 - j) * ((δ (a + j) : ℤ) - (π (a + j) : ℤ)) := by
  intro q Z
  induction L with
  | zero => simp
  | succ L ih =>
    have hst : 2 * Z (a + L + 1) = 3 * Z (a + L) + (q : ℤ) * ((δ (a + L) : ℤ) - (π (a + L) : ℤ)) := by
      have hg : 2 * (g (a + L + 1) : ℤ) = 3 * (g (a + L) : ℤ) + (δ (a + L) : ℤ) := by
        exact_mod_cast hstep (a + L)
      have hP := mahler32_law60_template_recurrence hp hper (a + L)
      simp only [Z, q]
      linear_combination (tplDen p : ℤ) * hg + hP
    rw [Finset.sum_range_succ]
    have hshift : ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L + 1 - 1 - j) * ((δ (a + j) : ℤ) - (π (a + j) : ℤ)) =
        3 * ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L - 1 - j) * ((δ (a + j) : ℤ) - (π (a + j) : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < L := Finset.mem_range.mp hj
      have h3p : (3 : ℤ) ^ (L + 1 - 1 - j) = 3 * (3 : ℤ) ^ (L - 1 - j) := by
        rw [← pow_succ']; congr 1; omega
      rw [h3p]; ring
    rw [hshift]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [show a + (L + 1) = a + L + 1 by omega]
    calc (2 : ℤ) ^ (L + 1) * Z (a + L + 1)
        = (2 : ℤ) ^ L * (2 * Z (a + L + 1)) := by ring
      _ = (2 : ℤ) ^ L * (3 * Z (a + L) + (q : ℤ) * ((δ (a + L) : ℤ) - (π (a + L) : ℤ))) := by rw [hst]
      _ = 3 * ((2 : ℤ) ^ L * Z (a + L)) + (q : ℤ) * ((2 : ℤ) ^ L * ((δ (a + L) : ℤ) - (π (a + L) : ℤ))) := by ring
      _ = (3 : ℤ) ^ (L + 1) * Z a +
          (q : ℤ) * (3 * ∑ j ∈ range L, (2 : ℤ) ^ j * (3 : ℤ) ^ (L - 1 - j) * ((δ (a + j) : ℤ) - (π (a + j) : ℤ)) +
            (2 : ℤ) ^ L * ((δ (a + L) : ℤ) - (π (a + L) : ℤ))) := by rw [ih]; ring

end GA1.Mahler32DefectCoupling
