import GA1.Mahler32VariableMotifs

namespace GA1.Mahler32MultiplicativeGaps

open Finset Filter
open scoped Topology
open GA1.Mahler32QuadraticDefects

local notation "ρ" => (2 / 3 : ℚ)
local notation "ρ₂" => (2 / 3 : ℚ_[2])

/-- Coefficients in degrees zero through two. -/
abbrev Quad := ℤ × ℤ × ℤ

def evalQuad {K : Type*} [Field K] (A : Quad) (x : K) : K :=
  A.1 + A.2.1 * x + A.2.2 * x ^ 2

def lowConvolution (a : ℕ → ℤ) (B : Quad) (n : ℕ) : ℤ :=
  B.1 * a n + (if 1 ≤ n then B.2.1 * a (n - 1) else 0) +
    (if 2 ≤ n then B.2.2 * a (n - 2) else 0)

def coefficient (A : Quad) (n : ℕ) : ℤ :=
  if n = 0 then A.1 else if n = 1 then A.2.1 else if n = 2 then A.2.2 else 0

def remainder (a : ℕ → ℤ) (A B : Quad) (n : ℕ) : ℤ :=
  lowConvolution a B n - coefficient A n

/-- The two homogeneous equations in the three denominator coefficients have a nonzero solution. -/
theorem quadratic_pade_coefficients (a : ℕ → ℤ) (ha : a 1 ≠ 0) :
    ∃ A B : Quad, B ≠ (0,0,0) ∧ ∀ n < 5, remainder a A B n = 0 := by
  have selectB : ∃ B : Quad, B ≠ (0,0,0) ∧
      B.1 * a 3 + B.2.1 * a 2 + B.2.2 * a 1 = 0 ∧
      B.1 * a 4 + B.2.1 * a 3 + B.2.2 * a 2 = 0 := by
    let B : Quad := (a 2 * a 2 - a 1 * a 3, a 1 * a 4 - a 3 * a 2, a 3 * a 3 - a 2 * a 4)
    by_cases h : B = (0,0,0)
    · have hh : a 2 * a 2 - a 1 * a 3 = 0 := congrArg Prod.fst h
      refine ⟨(0, a 1, -a 2), ?_, by ring, ?_⟩
      · intro hz
        exact ha (congrArg (fun p : Quad => p.2.1) hz)
      · simp only
        linear_combination -hh
    · exact ⟨B, h, by dsimp [B]; ring, by dsimp [B]; ring⟩
  obtain ⟨B, hn, h₃, h₄⟩ := selectB
  refine ⟨(lowConvolution a B 0, lowConvolution a B 1, lowConvolution a B 2), B, hn, fun n hn5 => ?_⟩
  interval_cases n <;> simp [remainder, coefficient, lowConvolution, h₃, h₄]

private theorem finite_pairs_repeat (a : ℕ → ℤ) (ha : ∀ n, a n = -1 ∨ a n = 1) (s : ℕ) :
    ∃ u v : ℕ, s ≤ u ∧ u < v ∧ a u = a v ∧ a (u+1) = a (v+1) := by
  let f (n : ℕ) : Bool × Bool := (decide (a (s+n) = 1), decide (a (s+n+1) = 1))
  obtain ⟨i,j,hij,hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq (r t : ℕ) (h : f r = f t) : a (s+r) = a (s+t) ∧ a (s+r+1) = a (s+t+1) := by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    constructor
    · dsimp only [f] at h₁
      rw [decide_eq_decide] at h₁
      rcases ha (s+r) with h | h <;> rcases ha (s+t) with h' | h' <;> simp_all
    · dsimp only [f] at h₂
      rw [decide_eq_decide] at h₂
      rcases ha (s+r+1) with h | h <;> rcases ha (s+t+1) with h' | h' <;> simp_all
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨s+i,s+j,by omega,by omega,(heq i j hf).1,(heq i j hf).2⟩
  · exact ⟨s+j,s+i,by omega,by omega,(heq j i hf.symm).1,(heq j i hf.symm).2⟩

/-- A nonzero quadratic denominator cannot give a zero remainder for an aperiodic sign word. -/
theorem remainder_nonzero (a : ℕ → ℤ) (ha : ∀ n, a n = -1 ∨ a n = 1)
    (haper : ¬ ∃ s p : ℕ, 0 < p ∧ ∀ n ≥ s, a (n+p) = a n)
    (A B : Quad) (hB : B ≠ (0,0,0)) : ∃ n, remainder a A B n ≠ 0 := by
  by_contra! hz
  have hrec (n : ℕ) (hn : 3 ≤ n) :
      B.1 * a n + B.2.1 * a (n-1) + B.2.2 * a (n-2) = 0 := by
    have h := hz n
    simpa [remainder, lowConvolution, coefficient, show 1 ≤ n by omega,
      show 2 ≤ n by omega, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega] using h
  obtain ⟨u,v,hu,huv,h₀,h₁⟩ := finite_pairs_repeat a ha 3
  have help (n m : ℕ) (hn : 3 ≤ n) (hm : 3 ≤ m)
      (h₁ : a n = a m) (h₂ : a (n+1) = a (m+1)) :
      a (n+2) = a (m+2) := by
    by_cases h0 : B.1 = 0
    · by_cases h1 : B.2.1 = 0
      · have h2 : B.2.2 ≠ 0 := by
          rcases B with ⟨a,b,c⟩
          simp_all
        have h3 := hrec (n+2) (by omega)
        simp [h0,h1,h2] at h3
        rcases ha n with h | h <;> omega
      · have hn' := hrec (n+3) (by omega)
        have hm' := hrec (m+3) (by omega)
        rw [show n+3-1=n+2 by omega, show n+3-2=n+1 by omega, h0, zero_mul, zero_add] at hn'
        rw [show m+3-1=m+2 by omega, show m+3-2=m+1 by omega, h0, zero_mul, zero_add] at hm'
        apply mul_left_cancel₀ h1
        rw [← neg_eq_of_add_eq_zero_left hn', ← neg_eq_of_add_eq_zero_left hm', h₂]
    · have hn' := hrec (n+2) (by omega)
      have hm' := hrec (m+2) (by omega)
      rw [show n+2-1=n+1 by omega, show n+2-2=n by omega, h₁,h₂] at hn'
      rw [show m+2-1=m+1 by omega, show m+2-2=m by omega] at hm'
      apply mul_left_cancel₀ h0
      omega
  have hl (j : ℕ) : a (u+j)=a (v+j) ∧ a (u+j+1)=a (v+j+1) := by
    induction j with
    | zero => simpa using And.intro h₀ h₁
    | succ j ih =>
      have hh := help (u+j) (v+j) (by omega) (by omega) ih.1 ih.2
      simpa [Nat.add_assoc] using And.intro ih.2 hh
  apply haper
  refine ⟨u,v-u,by omega,fun n hn => ?_⟩
  have hh := (hl (n-u)).1
  rwa [show u+(n-u)=n by omega, show v+(n-u)=n+(v-u) by omega, eq_comm] at hh


def motifPoly {K : Type*} [Field K] (a : ℕ → ℤ) (k : ℕ) (x : K) : K :=
  ∑ i ∈ range k, (a i : K) * x ^ i

noncomputable def signSeries (a : ℕ → ℤ) (x : ℚ_[2]) : ℚ_[2] :=
  ∑' i, (a i : ℚ_[2]) * x ^ i

private theorem intSeries_summable (a : ℕ → ℤ) {x : ℚ_[2]} (hx : ‖x‖ < 1) :
    Summable (fun i => (a i : ℚ_[2]) * x ^ i) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx) fun i => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _)

private theorem shift_series (a : ℕ → ℤ) {x : ℚ_[2]} (hx : ‖x‖ < 1) (h : ℕ) :
    HasSum (fun n => if h ≤ n then (a (n-h) : ℚ_[2]) * x ^ n else 0)
      (x ^ h * signSeries a x) := by
  let f : ℕ → ℚ_[2] := fun n => if h ≤ n then (a (n-h) : ℚ_[2]) * x ^ n else 0
  have he : ∀ n, f (n+h) = x ^ h * ((a n : ℚ_[2]) * x ^ n) := by
    intro n
    simp only [f, show h ≤ n+h by omega, ite_true, Nat.add_sub_cancel_right, pow_add]
    ring
  have hh : HasSum (fun n => f (n+h)) (x ^ h * signSeries a x) := by
    simp_rw [he]
    exact (intSeries_summable a hx).hasSum.mul_left _
  have hf : Summable f := (summable_nat_add_iff h).mp hh.summable
  have hs := hf.sum_add_tsum_nat_add h
  have hz : (∑ n ∈ range h, f n) = 0 := sum_eq_zero fun n hn => by
    simp [f, Nat.not_le_of_lt (mem_range.mp hn)]
  rw [hz, zero_add, hh.tsum_eq] at hs
  exact hs ▸ hf.hasSum

theorem remainder_series (a : ℕ → ℤ) (A B : Quad) {x : ℚ_[2]} (hx : ‖x‖ < 1)
    {h : ℕ} (hz : ∀ n < h, remainder a A B n = 0) :
    evalQuad B x * signSeries a x - evalQuad A x =
      ∑' n, (remainder a A B (n+h) : ℚ_[2]) * x ^ (n+h) := by
  let f : ℕ → ℚ_[2] := fun n => (remainder a A B n : ℚ_[2]) * x ^ n
  have hc : HasSum (fun n => (coefficient A n : ℚ_[2]) * x ^ n) (evalQuad A x) := by
    let v : ℕ → ℚ_[2] := fun n => (coefficient A n : ℚ_[2]) * x^n
    have hs : HasSum v (∑ n ∈ range 3, v n) := hasSum_sum_of_ne_finset_zero (f := v) (s := range 3) (by
      intro n hn
      have h : 3 ≤ n := Nat.le_of_not_gt (fun hl => hn (mem_range.mpr hl))
      simp [v, coefficient, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega])
    change HasSum v _
    have he : (∑ n ∈ range 3, (coefficient A n : ℚ_[2]) * x ^ n) = evalQuad A x := by
      simp [Finset.sum_range_succ, coefficient, evalQuad, add_assoc]
    convert hs using 1
    exact he.symm
  have h0 := (shift_series a hx 0).mul_left (B.1 : ℚ_[2])
  have h1 := (shift_series a hx 1).mul_left (B.2.1 : ℚ_[2])
  have h2 := (shift_series a hx 2).mul_left (B.2.2 : ℚ_[2])
  have hh := ((h0.add h1).add h2).sub hc
  have hf : HasSum f (evalQuad B x * signSeries a x - evalQuad A x) := by
    convert hh using 1
    · funext n
      simp only [f, remainder, lowConvolution, Int.cast_sub, Int.cast_add, Int.cast_mul]
      simp only [Nat.zero_le,ite_true,Nat.sub_zero]
      split_ifs <;> push_cast <;> ring
    · unfold evalQuad
      ring
  have ht := hf.summable.sum_add_tsum_nat_add h
  have hzero : (∑ n ∈ range h, f n) = 0 := sum_eq_zero fun n hn => by
    simp only [f, hz n (mem_range.mp hn), Int.cast_zero, zero_mul]
  rw [hzero, zero_add, hf.tsum_eq] at ht
  exact ht.symm

theorem multiplicative_transport {a : ℕ → ℤ} {k : ℕ} (hk : 0 < k)
    (ha : ∀ j i, i < k → a (k*j+i) = a j * a i)
    {x : ℚ_[2]} (hx : ‖x‖ < 1) :
    signSeries a x = motifPoly a k x * signSeries a (x^k) := by
  let : NeZero k := ⟨by omega⟩
  let e : Fin k × ℕ ≃ ℕ := (Equiv.prodComm (Fin k) ℕ).trans (Nat.divModEquiv k).symm
  let f : ℕ → ℚ_[2] := fun n => (a n : ℚ_[2]) * x ^ n
  have hf : Summable (fun t => f (e t)) :=
    (intSeries_summable a hx).comp_injective e.injective
  unfold signSeries motifPoly
  change (∑' n, f n) = _
  rw [← e.tsum_eq f, hf.tsum_prod, tsum_fintype, sum_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_mul_left (a := (a (i : ℕ) : ℚ_[2]) * x ^ (i : ℕ))]
  congr 1
  funext j
  change (a (j*k+i) : ℚ_[2]) * x ^ (j*k+i) = _
  rw [Nat.mul_comm j k, ha j i i.isLt, Int.cast_mul, pow_add, pow_mul]
  ring

theorem finite_multiplicative_transport {a : ℕ → ℤ} {k : ℕ} (hk : 0 < k)
    (ha : ∀ j i, i < k → a (k*j+i) = a j * a i)
    {x : ℚ_[2]} (hx : ‖x‖ < 1) (m : ℕ) :
    signSeries a x =
      (∏ i ∈ range m, motifPoly a k (x ^ (k^i))) * signSeries a (x ^ (k^m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hxm : ‖x ^ (k^m)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hx (pow_ne_zero _ (by omega))
    rw [ih, multiplicative_transport hk ha hxm, prod_range_succ, ← pow_mul, ← pow_succ, mul_assoc]


private theorem norm_r : ‖ρ₂‖ = (1 / 2 : ℝ) := by
  rw [norm_div, GA1.AdelicSubspace.norm_two_padic2, GA1.AdelicSubspace.norm_three_padic2]
  norm_num

private theorem norm_sum_bound {ι : Type*} {s : Finset ι} (f : ι → ℚ_[2]) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hC]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (hf i (by simp)) (ih fun j hj => hf j (mem_insert_of_mem hj)))

private theorem motif_norm_one {a : ℕ → ℤ} (ha0 : a 0 = 1) {k : ℕ} (hk : 0 < k)
    {x : ℚ_[2]} (hx : ‖x‖ < 1) : ‖motifPoly a k x‖ = 1 := by
  have hkr : k = (k-1)+1 := by omega
  conv_lhs => rw [hkr, motifPoly, sum_range_succ']
  simp only [ha0, Int.cast_one, pow_zero, mul_one]
  have hsmall : ‖∑ i ∈ range (k-1), (a (i+1) : ℚ_[2]) * x^(i+1)‖ ≤ ‖x‖ := by
    apply norm_sum_bound _ (norm_nonneg _)
    intro i hi
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _)).trans
      (by simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg x) hx.le (by omega : 1 ≤ i+1))
  have hh := hsmall.trans_lt hx
  by_cases h : ‖(1 : ℚ_[2])‖ = ‖∑ i ∈ range (k-1), (a (i+1) : ℚ_[2]) * x^(i+1)‖
  · rw [norm_one] at h
    linarith
  · rw [Padic.add_eq_max_of_ne (Ne.symm h), norm_one, max_eq_right hh.le]

def motifProduct {K : Type*} [Field K] (a : ℕ → ℤ) (k m : ℕ) (q : K) : K :=
  ∏ i ∈ range m, motifPoly a k (q ^ (k^i))

private theorem evalQuad_clears (A : Quad) (e : ℕ) : Clears (2*e) (evalQuad A (ρ^e)) := by
  have castClears (z : ℤ) : Clears 0 (z : ℚ) := ⟨z, by simp⟩
  have h₁ := (castClears A.2.1).mul (Clears.rpow (D := 2*e) (e := e) (by omega))
  have h₂ := (castClears A.2.2).mul (Clears.rpow (D := 2*e) (e := 2*e) le_rfl)
  simp only [zero_add] at h₁ h₂
  unfold evalQuad
  rw [← pow_mul, Nat.mul_comm e 2]
  exact ((castClears A.1).mono (Nat.zero_le _)).add h₁ |>.add h₂

private theorem motifPoly_clears (a : ℕ → ℤ) (k e : ℕ) :
    Clears ((k-1)*e) (motifPoly a k (ρ ^ e)) := by
  apply Clears.sum
  intro i hi
  have h₁ : Clears 0 (a i : ℚ) := ⟨a i, by simp⟩
  have hi' := mem_range.mp hi
  have hle : e*i ≤ (k-1)*e := by rw [Nat.mul_comm e i]; exact Nat.mul_le_mul_right _ (by omega)
  simpa only [zero_add, pow_mul] using h₁.mul (Clears.rpow hle)

private theorem motifProduct_clears (a : ℕ → ℤ) {k : ℕ} (hk : 0 < k) (p m : ℕ) :
    Clears (p*k^m) (motifProduct a k m (ρ^p)) := by
  induction m with
  | zero => exact ⟨(3 : ℤ)^p, by simp [motifProduct]⟩
  | succ m ih =>
    rw [motifProduct, prod_range_succ, ← motifProduct, ← pow_mul]
    have hh := ih.mul (motifPoly_clears a k (p*k^m))
    have he : p*k^m + (k-1)*(p*k^m) = p*k^(m+1) := by
      have h := Nat.sub_add_cancel (show 1 ≤ k by omega)
      calc
        _ = ((k-1)+1)*(p*k^m) := by ring
        _ = _ := by rw [h,pow_succ]; ring
    rwa [he] at hh

private theorem evalQuad_real_bound (A : Quad) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |evalQuad A x| ≤ |(A.1 : ℝ)| + |(A.2.1 : ℝ)| + |(A.2.2 : ℝ)| := by
  unfold evalQuad
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg (sq_nonneg x)]
  exact add_le_add (add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hx1) _)
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx hx1))

private theorem motifProduct_real_bound {a : ℕ → ℤ} (ha : ∀ n, a n = -1 ∨ a n = 1)
    {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    |motifProduct a k m q| ≤ Real.exp ((k : ℝ)/(1-q)) := by
  have hp (i : ℕ) : |motifPoly a k (q^(k^i))| ≤ Real.exp ((k : ℝ)*q^(k^i)) := by
    have hq : 0 ≤ q^(k^i) := by positivity
    have hq' : q^(k^i) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have h₀ : (0 : ℕ) < k := by omega
    have he : |motifPoly a k (q^(k^i))| ≤ 1 + (k : ℝ)*q^(k^i) := by
      rw [motifPoly, show range k = range ((k-1)+1) by congr 1; omega, sum_range_succ']
      rw [add_comm]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rcases ha 0 with h | h <;> simp [h]
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ j ∈ range (k-1), q^(k^i) := by
            apply sum_le_sum
            intro j hj
            have hsign : |(a (j+1) : ℝ)| = 1 := by rcases ha (j+1) with h | h <;> simp [h]
            rw [abs_mul, hsign, one_mul, abs_pow, abs_of_nonneg hq]
            simpa using pow_le_pow_of_le_one hq hq' (by omega : 1 ≤ j+1)
          _ ≤ _ := by
            simp only [sum_const, card_range, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hq
    exact he.trans (by simpa [add_comm] using Real.add_one_le_exp ((k : ℝ)*q^(k^i)))
  rw [motifProduct, Finset.abs_prod]
  calc
    _ ≤ ∏ i ∈ range m, Real.exp ((k : ℝ)*q^(k^i)) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hp i)
    _ = Real.exp (∑ i ∈ range m, (k : ℝ)*q^(k^i)) := by rw [Real.exp_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [← mul_sum, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hm (i : ℕ) : i ≤ k^i := by
        induction i with
        | zero => simp
        | succ i ih =>
          have hp : 0 < k^i := by positivity
          rw [pow_succ]
          nlinarith
      calc
        _ ≤ ∑ i ∈ range m, q^i := sum_le_sum fun i _ =>
          pow_le_pow_of_le_one hq0.le hq1.le (hm i)
        _ ≤ (1-q)⁻¹ := by
          rw [← tsum_geometric_of_lt_one hq0.le hq1]
          exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ (fun _ _ => by positivity)


private theorem cast_evalQuad {K : Type*} [Field K] [CharZero K] (A : Quad) (q : ℚ) :
    ((evalQuad A q : ℚ) : K) = evalQuad A (q : K) := by
  unfold evalQuad
  push_cast
  rfl

private theorem cast_motifProduct {K : Type*} [Field K] [CharZero K]
    (a : ℕ → ℤ) (k m : ℕ) (q : ℚ) :
    ((motifProduct a k m q : ℚ) : K) = motifProduct a k m (q : K) := by
  unfold motifProduct motifPoly
  push_cast
  rfl

theorem multiplicative_sign_series_irrational {a : ℕ → ℤ} {k p : ℕ}
    (hk : 2 ≤ k) (hp : 0 < p)
    (ha0 : a 0 = 1) (ha : ∀ n, a n = -1 ∨ a n = 1)
    (hmul : ∀ j i, i < k → a (k*j+i) = a j * a i)
    (haper : ¬ ∃ s P : ℕ, 0 < P ∧ ∀ n ≥ s, a (n+P) = a n)
    (y : ℚ) : (y : ℚ_[2]) ≠ signSeries a (ρ₂^p) := by
  intro hy
  obtain ⟨A,B,hB,hfive⟩ := quadratic_pade_coefficients a (by rcases ha 1 with h | h <;> omega)
  have hex := remainder_nonzero a ha haper A B hB
  let h := Nat.find hex
  have hh : remainder a A B h ≠ 0 := Nat.find_spec hex
  have hzero : ∀ n < h, remainder a A B n = 0 := fun n hn => not_not.mp (Nat.find_min hex hn)
  have h5 : 5 ≤ h := by by_contra! hlt; exact hh (hfive h hlt)
  let q : ℚ := ρ^p
  let u : ℤ := y.num
  let v : ℤ := y.den
  have hv : v ≠ 0 := by dsimp [v]; exact_mod_cast y.den_nz
  have hyv : (u : ℚ_[2]) = (v : ℚ_[2]) * signSeries a (ρ₂^p) := by
    have hh := Rat.num_divInt_den y
    rw [Rat.divInt_eq_div] at hh
    have hh' := congrArg (fun z : ℚ => (z : ℚ_[2])) hh
    push_cast at hh'
    rw [hy] at hh'
    have hnv : (v : ℚ_[2]) ≠ 0 := by exact_mod_cast hv
    exact ((div_eq_iff hnv).mp hh').trans (mul_comm _ _)
  have hq0 : (0 : ℝ) < (q : ℝ) := by dsimp [q]; push_cast; positivity
  have hq1 : (q : ℝ) < 1 := by
    dsimp [q]
    push_cast
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  let C : ℝ := |(u : ℝ)| * (|(B.1 : ℝ)|+|(B.2.1 : ℝ)|+|(B.2.2 : ℝ)|) +
    |(v : ℝ)| * (|(A.1 : ℝ)|+|(A.2.1 : ℝ)|+|(A.2.2 : ℝ)|) *
      Real.exp ((k : ℝ)/(1-(q : ℝ)))
  have hpos : 0 < ‖(remainder a A B h : ℚ_[2])‖ :=
    norm_pos_iff.mpr (by exact_mod_cast hh)
  have hgrow : Tendsto (fun m : ℕ => k^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  have hscale : Tendsto (fun m : ℕ => p*k^m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left _ hp) hgrow
  have hev₁ : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ) ^ (p*k^m) < ‖(remainder a A B h : ℚ_[2])‖ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).comp hscale).eventually (eventually_lt_nhds hpos)
  have hev₂ : ∀ᶠ m : ℕ in atTop, C < (32/27 : ℝ) ^ (p*k^m) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<32/27)).comp hscale).eventually (eventually_gt_atTop C)
  obtain ⟨m, hm₁, hm₂⟩ := (hev₁.and hev₂).exists
  let L := p*k^m
  let x := ρ₂^L
  have hL : 0 < L := Nat.mul_pos hp (by positivity)
  have hxn : ‖x‖ = (1/2:ℝ)^L := by rw [show x = ρ₂^L by rfl, norm_pow, norm_r]
  have hx : ‖x‖ < 1 := by rw [hxn]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hxpos : 0 < ‖x‖ := by rw [hxn]; positivity
  have hqp : ‖ρ₂^p‖ < 1 := by rw [norm_pow,norm_r]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  let R : ℚ := (u : ℚ)*evalQuad B (ρ^L) - (v : ℚ)*evalQuad A (ρ^L)*motifProduct a k m q
  have cu : Clears 0 (u : ℚ) := ⟨u, by simp⟩
  have cv : Clears 0 (v : ℚ) := ⟨v, by simp⟩
  have hclears : Clears (3*L) R := by
    have hA := cv.mul (evalQuad_clears A L)
    have hB := cu.mul (evalQuad_clears B L)
    simp only [zero_add] at hA hB
    have hP : Clears L (motifProduct a k m q) := motifProduct_clears a (by omega) p m
    have hprod : Clears (3*L) ((v : ℚ)*evalQuad A (ρ^L)*motifProduct a k m q) := by
      simpa only [show 2*L+L=3*L by omega] using hA.mul hP
    exact (hB.mono (by omega)).sub hprod
  obtain ⟨N,hN⟩ := hclears
  have htr := finite_multiplicative_transport (by omega : 0 < k) hmul hqp m
  rw [← pow_mul] at htr
  change signSeries a (ρ₂^p) = motifProduct a k m (ρ₂^p) * signSeries a x at htr
  rw [htr] at hyv
  have hR : (R : ℚ_[2]) = ((v : ℚ_[2])*motifProduct a k m (ρ₂^p)) *
      (evalQuad B x * signSeries a x - evalQuad A x) := by
    unfold R
    push_cast
    rw [cast_evalQuad,cast_evalQuad,cast_motifProduct]
    push_cast
    have hqc : (q : ℚ_[2]) = ρ₂^p := by dsimp [q]; push_cast; rfl
    rw [hqc]
    change (u : ℚ_[2])*evalQuad B x - (v : ℚ_[2])*evalQuad A x*motifProduct a k m (ρ₂^p) = _
    rw [hyv]
    ring
  have hPnorm : ‖motifProduct a k m (ρ₂^p)‖ = 1 := by
    rw [motifProduct,norm_prod]
    exact prod_eq_one fun i hi => motif_norm_one ha0 (by omega)
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqp (pow_ne_zero _ (by omega)))
  have htail :
      ‖evalQuad B x * signSeries a x - evalQuad A x‖ =
      ‖(remainder a A B h : ℚ_[2])‖ * ‖x‖ ^ h := by
    rw [remainder_series a A B hx hzero]
    have hs := (summable_nat_add_iff h).mpr (intSeries_summable (remainder a A B) hx)
    have hmin : ‖x‖^(h+1) < ‖(remainder a A B h : ℚ_[2])‖ * ‖x‖^h := by
      rw [pow_succ,mul_comm (‖x‖^h)]
      exact mul_lt_mul_of_pos_right (by rw [hxn]; exact hm₁) (by positivity)
    have hb (n : ℕ) : ‖(remainder a A B (n+1+h) : ℚ_[2]) * x^(n+1+h)‖ ≤ ‖x‖^(h+1) := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _)).trans
        (pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega))
    have hh := norm_tsum_eq_first_of_tail_le hs (by positivity)
      (by simpa only [zero_add,norm_mul,norm_pow] using hmin) hb
    simpa only [zero_add,norm_mul,norm_pow] using hh
  have hNp := congrArg (fun z : ℚ => (z : ℚ_[2])) hN
  push_cast at hNp
  have hNnorm : ‖(N : ℚ_[2])‖ =
      ‖(v : ℚ_[2])‖ * (‖(remainder a A B h : ℚ_[2])‖ * ‖x‖^h) := by
    rw [← hNp, norm_mul,norm_pow, GA1.AdelicSubspace.norm_three_padic2,one_pow,one_mul,
      hR,norm_mul,norm_mul,hPnorm,mul_one,htail]
  have hN0 : N ≠ 0 := by
    intro hn
    have hvp : 0 < ‖(v : ℚ_[2])‖ := norm_pos_iff.mpr (by exact_mod_cast hv)
    rw [hn,Int.cast_zero,norm_zero] at hNnorm
    exact (ne_of_gt (by positivity : 0 < ‖(v : ℚ_[2])‖ *
      (‖(remainder a A B h : ℚ_[2])‖ * ‖x‖^h))) hNnorm.symm
  have hNsmall : ‖(N : ℚ_[2])‖ ≤ (1/2 : ℝ)^(5*L) := by
    rw [hNnorm]
    calc
      _ ≤ ‖x‖^h := by
        exact (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _)).trans
          (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _))
      _ ≤ ‖x‖^5 := pow_le_pow_of_le_one (norm_nonneg _) hx.le h5
      _ = _ := by rw [hxn,← pow_mul,Nat.mul_comm]
  have hnlo : (2 : ℝ)^(5*L) ≤ |(N : ℝ)| := by
    exact_mod_cast int_size_of_small_dyadic_norm hN0 (5*L) hNsmall
  have hRreal :
      (R : ℝ) = (u : ℝ)*evalQuad B ((ρ^L : ℚ) : ℝ) -
        (v : ℝ)*evalQuad A ((ρ^L : ℚ) : ℝ)*motifProduct a k m (q : ℝ) := by
    unfold R
    push_cast
    rw [cast_evalQuad,cast_evalQuad,cast_motifProduct]
    push_cast
    rfl
  have hxR0 : 0 ≤ ((ρ^L : ℚ) : ℝ) := by positivity
  have hxR1 : ((ρ^L : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast (pow_le_one₀ (by norm_num : (0:ℚ)≤ρ) (by norm_num : ρ≤1) : ρ^L≤1)
  have hRub : |(R : ℝ)| ≤ C := by
    rw [hRreal]
    exact (abs_sub _ _).trans (by
      simp only [C,abs_mul]
      gcongr
      · exact evalQuad_real_bound B hxR0 hxR1
      · exact evalQuad_real_bound A hxR0 hxR1
      · exact motifProduct_real_bound ha hk hq0 hq1 m)
  have hNr := congrArg (fun z : ℚ => (z : ℝ)) hN
  push_cast at hNr
  have hhi : (2 : ℝ)^(5*L) ≤ (3 : ℝ)^(3*L)*C := by
    rw [← hNr,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤3^(3*L))] at hnlo
    exact hnlo.trans (mul_le_mul_of_nonneg_left hRub (by positivity))
  have hr : (32/27:ℝ)^L = 2^(5*L)/3^(3*L) := by rw [div_pow, pow_mul (2:ℝ) 5 L, pow_mul (3:ℝ) 3 L]; norm_num
  change C < (32/27:ℝ)^L at hm₂
  rw [hr] at hm₂
  exact (not_lt_of_ge ((div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hhi))) hm₂


private theorem equal_clock {D : ℕ} (b : ℕ → Bool) (n : ℕ) :
    GA1.Mahler32VariableMotifs.clock D D b n = D*n := by
  induction n with
  | zero => simp [GA1.Mahler32VariableMotifs.clock]
  | succ n ih => simp [GA1.Mahler32VariableMotifs.clock, GA1.Mahler32VariableMotifs.duration,
      ih, Nat.mul_succ]

/-- Excludes equal-duration integer motifs chosen by an aperiodic multiplicative sign word. -/
theorem multiplicative_motif_exclusion {a : ℕ → ℤ} {k p A₀ A₁ : ℕ}
    {G : ℕ → ℕ} (hk : 2 ≤ k) (hp : 0 < p) (hA : A₀ ≠ A₁)
    (ha0 : a 0 = 1) (ha : ∀ n, a n = -1 ∨ a n = 1)
    (hmul : ∀ j i, i < k → a (k*j+i) = a j * a i)
    (haper : ¬ ∃ s P : ℕ, 0 < P ∧ ∀ n ≥ s, a (n+P) = a n)
    (hstep : ∀ n, 2^p * G (n+1) = 3^p * G n + (if a n = -1 then A₁ else A₀)) :
    False := by
  open GA1.Mahler32VariableMotifs in
  let w := defectWeight p p A₀ A₁
  have hw : w ≠ 0 := by
    have hdiff : (2 : ℚ)^p < 3^p := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    unfold w defectWeight fixedOffset
    intro hz
    field_simp at hz
    have hz' : (A₁ : ℚ) = A₀ := by nlinarith
    exact hA (by exact_mod_cast hz'.symm)
  let b : ℕ → Bool := fun n => decide (a n = -1)
  have hs : ∀ n, 2^GA1.Mahler32VariableMotifs.duration p p (b n)*G (n+1) =
      3^GA1.Mahler32VariableMotifs.duration p p (b n)*G n + (if b n then A₁ else A₀) := by
    intro n
    simpa [b, GA1.Mahler32VariableMotifs.duration] using hstep n
  let y : ℚ := -((G 0 : ℚ) + GA1.Mahler32VariableMotifs.fixedOffset p A₀)/w
  have hb := GA1.Mahler32VariableMotifs.exceptional_clock_sum hp hp hw hs
  change HasSum (fun n => if b n then ρ₂^(GA1.Mahler32VariableMotifs.clock p p b n) else 0) (y : ℚ_[2]) at hb
  simp_rw [equal_clock, pow_mul] at hb
  have hq : ‖ρ₂^p‖ < 1 := by rw [norm_pow,norm_r]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hgeom : HasSum (fun n : ℕ => (ρ₂^p)^n) ((1-ρ₂^p)⁻¹) :=
    hasSum_geometric_of_norm_lt_one hq
  have hc := hgeom.sub (hb.mul_left (2 : ℚ_[2]))
  have hh : HasSum (fun n => (a n : ℚ_[2]) * (ρ₂^p)^n) ((1-ρ₂^p)⁻¹ - 2*(y : ℚ_[2])) := by
    apply hc.congr_fun
    intro n
    rcases ha n with hn | hn
    · simp [b,hn]; ring
    · simp [b,hn]
  apply multiplicative_sign_series_irrational hk hp ha0 ha hmul haper ((1-ρ^p)⁻¹-2*y)
  push_cast
  exact hh.tsum_eq.symm


def gapSize (a : ℤ) : ℕ := if a = 1 then 3 else 4

def motifPrefix (a : ℕ → ℤ) (sgn : ℤ) (i : ℕ) : ℕ :=
  ∑ j ∈ range i, gapSize (sgn * a j)

noncomputable def motifDigit (a : ℕ → ℤ) (sgn : ℤ) (k n : ℕ) : ℕ :=
  if ∃ j < k, motifPrefix a sgn j = n then 1 else 0

private theorem motifPrefix_mono (a : ℕ → ℤ) (s : ℤ) :
    StrictMono (motifPrefix a s) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold motifPrefix
  rw [sum_range_succ]
  have h : 0 < gapSize (s*a n) := by unfold gapSize; split <;> decide
  omega

private theorem motif_elapsed_sum (a : ℕ → ℤ) (ha : ∀ n, a n = -1 ∨ a n = 1) (k : ℕ) :
    2 * motifPrefix a 1 k + (∑ i ∈ range k, a i) = (7 : ℤ)*k ∧
    2 * motifPrefix a (-1) k - (∑ i ∈ range k, a i) = (7 : ℤ)*k := by
  have h (s : ℤ) (hs : s=1 ∨ s= -1) :
      2 * motifPrefix a s k + s*(∑ i ∈ range k, a i) = (7 : ℤ)*k := by
    unfold motifPrefix
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hconst : ∑ i ∈ range k, ((7 : ℤ)) = (7 : ℤ)*k := by simp [mul_comm]
    rw [← hconst]
    apply sum_congr rfl
    intro i hi
    rcases hs with rfl | rfl <;> rcases ha i with hh | hh <;> norm_num [gapSize,hh]
  constructor
  · simpa using h 1 (Or.inl rfl)
  · have hp := h (-1) (Or.inr rfl)
    linarith

private theorem distinct_motif_digits {a : ℕ → ℤ} {k p : ℕ} (hk : 2 ≤ k) (ha0 : a 0 = 1)
    (hp₁ : motifPrefix a 1 k = p) (_hp₂ : motifPrefix a (-1) k = p) :
    ∃ n < p, motifDigit a 1 k n ≠ motifDigit a (-1) k n := by
  have hp : 3 < p := by
    have hh := motifPrefix_mono a 1 (show 1 < k by omega)
    rw [hp₁] at hh
    simpa [motifPrefix,gapSize,ha0] using hh
  refine ⟨3,hp,?_⟩
  have hOne : motifDigit a 1 k 3 = 1 := by
    unfold motifDigit
    have h : ∃ j < k, motifPrefix a 1 j = 3 := ⟨1, by omega, by simp [motifPrefix,gapSize,ha0]⟩
    simp [h]
  have hZero : motifDigit a (-1) k 3 = 0 := by
    unfold motifDigit
    have h : ¬ ∃ j < k, motifPrefix a (-1) j = 3 := by
      rintro ⟨j,hj,he⟩
      by_cases h : j=0
      · subst j; simp [motifPrefix] at he
      · have hh := (motifPrefix_mono a (-1)).monotone (show 1 ≤ j by omega)
        rw [he] at hh
        norm_num [motifPrefix,gapSize,ha0] at hh
    simp [h]
  rw [hOne,hZero]
  decide

private theorem block_numerator_distinct {a : ℕ → ℤ} {k p : ℕ} (hk : 2 ≤ k) (ha0 : a 0 = 1)
    (hp₁ : motifPrefix a 1 k = p) (hp₂ : motifPrefix a (-1) k = p) :
    (∑ n ∈ range p, 2^n*3^(p-1-n)*motifDigit a 1 k n) ≠
      (∑ n ∈ range p, 2^n*3^(p-1-n)*motifDigit a (-1) k n) := by
  let d : ℕ → ℤ := fun n => (motifDigit a 1 k n : ℤ) - motifDigit a (-1) k n
  have hd (n : ℕ) : d n = -1 ∨ d n = 0 ∨ d n = 1 := by
    unfold d motifDigit
    split_ifs <;> decide
  have hdiff : ∃ j ∈ Ico 0 p, d j ≠ 0 := by
    obtain ⟨j,hj,he⟩ := distinct_motif_digits hk ha0 hp₁ hp₂
    exact ⟨j,mem_Ico.mpr ⟨by omega,hj⟩, by
      intro h
      apply he
      dsimp [d] at h
      omega⟩
  have hn := GA1.Mahler32AnnihilatorAndSubspace.mahler32_defect_sum_nonzero_2adic hd hdiff
  rw [Nat.Ico_zero_eq_range] at hn
  intro he
  apply hn
  have hh := congrArg (fun x : ℕ => (x : ℤ)) he
  push_cast at hh
  have heq : ∑ n ∈ range p, d n * (2 : ℤ)^n * (3 : ℤ)^(p-1-n) =
      (∑ n ∈ range p, (2 : ℤ)^n*(3 : ℤ)^(p-1-n)*(motifDigit a 1 k n : ℤ)) -
      (∑ n ∈ range p, (2 : ℤ)^n*(3 : ℤ)^(p-1-n)*(motifDigit a (-1) k n : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    exact sum_congr rfl (fun n _ => by dsimp [d]; ring)
  rw [heq,hh,sub_self]


/-- The balanced, aperiodic multiplicative {3,4} gap family has no positive integer orbit. -/
theorem balanced_multiplicative_gap_exclusion {a : ℕ → ℤ} {k : ℕ}
    {g δ pos : ℕ → ℕ} (hk : 2 ≤ k) (ha0 : a 0 = 1)
    (ha : ∀ n, a n = -1 ∨ a n = 1)
    (hmul : ∀ j i, i < k → a (k*j+i) = a j*a i)
    (haper : ¬ ∃ s P : ℕ, 0 < P ∧ ∀ n ≥ s, a (n+P) = a n)
    (hbalance : ∑ i ∈ range k, a i = 0)
    (hstep : ∀ n, 2 * g (n+1) = 3*g n+δ n)
    (hpos : ∀ n, pos (n+1) = pos n + gapSize (a n))
    (hone : ∀ n, δ (pos n) = 1)
    (hzero : ∀ n j, 0 < j → j < gapSize (a n) → δ (pos n+j) = 0) :
    False := by
  let p := motifPrefix a 1 k
  have hp₁ : motifPrefix a 1 k = p := rfl
  have hp₂ : motifPrefix a (-1) k = p := by
    obtain ⟨h₁,h₂⟩ := motif_elapsed_sum a ha k
    rw [hbalance] at h₁ h₂
    dsimp [p]
    omega
  have hp : 0 < p := by
    have hh := motifPrefix_mono a 1 (show 0 < k by omega)
    simpa [motifPrefix,p] using hh
  let A₀ := ∑ n ∈ range p, 2^n*3^(p-1-n)*motifDigit a 1 k n
  let A₁ := ∑ n ∈ range p, 2^n*3^(p-1-n)*motifDigit a (-1) k n
  have hA : A₀ ≠ A₁ := block_numerator_distinct hk ha0 hp₁ hp₂
  have hbpos (j i : ℕ) (hi : i ≤ k) : pos (k*j+i) = pos (k*j) + motifPrefix a (a j) i := by
    induction i with
    | zero => simp [motifPrefix]
    | succ i ih =>
      rw [← Nat.add_assoc, hpos, ih (by omega), hmul j i (by omega)]
      unfold motifPrefix
      rw [sum_range_succ, Nat.add_assoc]
  have hpk (j : ℕ) : motifPrefix a (a j) k = p := by
    rcases ha j with h | h
    · rw [h]; exact hp₂
    · rw [h]
  have hbnext (j : ℕ) : pos (k*(j+1)) = pos (k*j)+p := by
    rw [Nat.mul_succ, hbpos j k le_rfl, hpk]
  have hd (j n : ℕ) (hn : n < p) : δ (pos (k*j)+n) = motifDigit a (a j) k n := by
    unfold motifDigit
    split_ifs with he
    · obtain ⟨i,hi,hh⟩ := he
      rw [← hh, ← hbpos j i hi.le, hone]
    · have hex : ∃ i, n < motifPrefix a (a j) i := ⟨k, by simpa [hpk] using hn⟩
      let i := Nat.find hex
      have hin : n < motifPrefix a (a j) i := Nat.find_spec hex
      have hik : i ≤ k := Nat.find_min' hex (by simpa [hpk] using hn)
      have hposi : 0 < i := by
        by_contra! hz
        have hx : i = 0 := by omega
        rw [hx] at hin
        simp [motifPrefix] at hin
      let l := i-1
      have hli : l+1=i := by dsimp [l]; omega
      have hlt : l<k := by dsimp [l]; omega
      have hleft : motifPrefix a (a j) l ≤ n := by
        by_contra! hh
        exact Nat.find_min hex (by dsimp [l]; omega : l < Nat.find hex) hh
      have hstrict : motifPrefix a (a j) l < n := by
        by_contra! hh
        exact he ⟨l,hlt,by omega⟩
      have hright : n < motifPrefix a (a j) l + gapSize (a (k*j+l)) := by
        rw [← hli] at hin
        rw [hmul _ _ hlt]
        simpa only [motifPrefix, sum_range_succ] using hin
      have heq : pos (k*j)+n = pos (k*j+l)+(n-motifPrefix a (a j) l) := by
        rw [hbpos _ _ hlt.le]
        omega
      rw [heq]
      exact hzero _ _ (by omega) (by omega)
  apply multiplicative_motif_exclusion (G := fun j => g (pos (k*j))) hk hp hA ha0 ha hmul haper
  intro j
  let s := pos (k*j)
  have h := GA1.Mahler32BiLocal.mahler32_unroll_exact
    (g := fun n => g (s+n)) (δ := fun n => δ (s+n))
    (fun n => by simpa [Nat.add_assoc] using hstep (s+n)) p
  change 2^p*g (s+p)=3^p*g s+_ at h
  change 2^p*g (pos (k*(j+1)))=3^p*g s+_
  rw [hbnext]
  rw [h]
  congr 1
  rcases ha j with hj | hj
  · simp only [hj, ite_true]
    apply sum_congr rfl
    intro n hn
    rw [show s=pos (k*j) by rfl,hd j n (mem_range.mp hn),hj]
  · simp only [show a j ≠ -1 by omega, ite_false]
    apply sum_congr rfl
    intro n hn
    rw [show s=pos (k*j) by rfl,hd j n (mem_range.mp hn),hj]

end GA1.Mahler32MultiplicativeGaps
