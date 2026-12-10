import GA1.Mahler32GlobalCoupling
import GA1.Mahler32DefectCoupling

namespace GA1.Mahler32BilateralReturns

open Finset
open GA1.Mahler32BiLocal GA1.Mahler32GlobalCoupling

/-- Subtract aligned blocks to cancel the common affine coefficient of their start states. -/
theorem return_unroll {g d : ℕ → ℕ}
    (step : ∀ n, 2 * g (n + 1) = 3 * g n + d n) (a b L : ℕ) :
    (2 : ℤ) ^ L * ((g (b + L) : ℤ) - g (a + L)) =
      3 ^ L * ((g b : ℤ) - g a) + ((futureSum d b L : ℤ) - futureSum d a L) := by
  have unroll (c : ℕ) : 2 ^ L * g (c + L) = 3 ^ L * g c + futureSum d c L :=
    mahler32_unroll_exact (g := fun n => g (c + n)) (δ := fun n => d (c + n))
      (fun n => by simpa [Nat.add_assoc] using step (c + n)) L
  have ha : (2 : ℤ) ^ L * g (a + L) =
      3 ^ L * g a + futureSum d a L := by exact_mod_cast unroll a
  have hb : (2 : ℤ) ^ L * g (b + L) =
      3 ^ L * g b + futureSum d b L := by exact_mod_cast unroll b
  linear_combination hb - ha

/-- Past and future windows constrain the same difference of states. -/
theorem bilateral_return_unroll {g d : ℕ → ℕ}
    (step : ∀ n, 2 * g (n + 1) = 3 * g n + d n)
    {a b P : ℕ} (hPa : P ≤ a) (hab : a ≤ b) (R : ℕ) :
    (2 : ℤ) ^ P * ((g b : ℤ) - g a) =
      3 ^ P * ((g (b - P) : ℤ) - g (a - P)) +
        ((futureSum d (b - P) P : ℤ) - futureSum d (a - P) P) ∧
    (2 : ℤ) ^ R * ((g (b + R) : ℤ) - g (a + R)) =
      3 ^ R * ((g b : ℤ) - g a) + ((futureSum d b R : ℤ) - futureSum d a R) := by
  refine ⟨?_, return_unroll step a b R⟩
  simpa [Nat.sub_add_cancel hPa, Nat.sub_add_cancel (hPa.trans hab)] using
    return_unroll step (a - P) (b - P) P

private theorem futureSum_eq_of_match {d : ℕ → ℕ} {a b L : ℕ}
    (h : ∀ j < L, d (a + j) = d (b + j)) :
    futureSum d a L = futureSum d b L := by
  unfold futureSum
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_range.mp hj)]

/-- Exact bilateral matches multiply the two divisibilities in one integer. -/
theorem bilateral_match_divisibility {g d : ℕ → ℕ}
    (step : ∀ n, 2 * g (n + 1) = 3 * g n + d n) {a b P R : ℕ}
    (hPa : P ≤ a) (hab : a ≤ b)
    (past : ∀ j < P, d (a - P + j) = d (b - P + j))
    (future : ∀ j < R, d (a + j) = d (b + j)) :
    (2 : ℤ) ^ R * 3 ^ P ∣ (g b : ℤ) - g a := by
  obtain ⟨hp, hf⟩ := bilateral_return_unroll step hPa hab R
  rw [futureSum_eq_of_match past, sub_self, add_zero] at hp
  rw [futureSum_eq_of_match future, sub_self, add_zero] at hf
  have hcop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have h2 : (2 : ℤ) ^ R ∣ (g b : ℤ) - g a :=
    (hcop.pow : IsCoprime ((2 : ℤ) ^ R) (3 ^ R)).dvd_of_dvd_mul_left ⟨_, hf.symm⟩
  have h3 : (3 : ℤ) ^ P ∣ (g b : ℤ) - g a :=
    (hcop.symm.pow : IsCoprime ((3 : ℤ) ^ P) (2 ^ P)).dvd_of_dvd_mul_left ⟨_, hp⟩
  exact (hcop.pow : IsCoprime ((2 : ℤ) ^ R) (3 ^ P)).mul_dvd h2 h3

/-- The real growth of an integer orbit is bounded uniformly in the cut. -/
theorem orbit_height_bounds {g d : ℕ → ℕ}
    (step : ∀ n, 2 * g (n + 1) = 3 * g n + d n)
    (digit : ∀ n, d n ≤ 1) (n : ℕ) :
    (g 0 : ℝ) * (3 / 2 : ℝ) ^ n ≤ g n ∧
      (g n : ℝ) + 1 ≤ ((g 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (2 : ℝ) * g (n + 1) = 3 * g n + d n := by exact_mod_cast step n
    have hδ : (d n : ℝ) ≤ 1 := by exact_mod_cast digit n
    have hδ₀ : (0 : ℝ) ≤ d n := by positivity
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    constructor <;> linarith only [ih.1, ih.2, hs, hδ, hδ₀]

/-- The product divisibility rules out a bilateral match that exceeds the
height of the orbit from its original seed. -/
theorem bilateral_match_height {g d : ℕ → ℕ}
    (step : ∀ n, 2 * g (n + 1) = 3 * g n + d n)
    (digit : ∀ n, d n ≤ 1) (seed : 0 < g 0) {a b P R : ℕ}
    (hPa : P ≤ a) (hab : a < b)
    (past : ∀ j < P, d (a - P + j) = d (b - P + j))
    (future : ∀ j < R, d (a + j) = d (b + j)) :
    (2 : ℝ) ^ R * 3 ^ P + 1 ≤ ((g 0 : ℝ) + 1) * (3 / 2 : ℝ) ^ b := by
  have pos (n : ℕ) : 0 < g n := by
    induction n with
    | zero => exact seed
    | succ n ih => have hs := step n; omega
  have inc : StrictMono g := strictMono_nat_of_lt_succ fun n => by
    have hs := step n
    have hn := pos n
    omega
  have hab' : (g a : ℤ) < g b := by exact_mod_cast inc hab
  have hdvd := bilateral_match_divisibility step hPa hab.le past future
  have hsize := Int.le_of_dvd (sub_pos.mpr hab') hdvd
  have hsize' : (2 : ℝ) ^ R * 3 ^ P ≤ (g b : ℝ) - g a := by exact_mod_cast hsize
  have hga : 0 ≤ (g a : ℝ) := by positivity
  have hh := (orbit_height_bounds step digit b).2
  linarith

open GA1.Mahler32DefectCoupling in
/-- A signed periodic discrepancy block compresses to two endpoint terms. -/
theorem periodic_difference_endpoints {p : ℕ} (hp : 1 ≤ p)
    {u v : ℕ → ℕ} (hu : ∀ k, u (k + p) = u k) (hv : ∀ k, v (k + p) = v k)
    (s L : ℕ) :
    (tplDen p : ℤ) *
      (∑ j ∈ range L, (2 : ℤ) ^ j * 3 ^ (L - 1 - j) *
        ((u (s + j) : ℤ) - v (s + j))) =
      3 ^ L * ((tplNum u p s : ℤ) - tplNum v p s) -
        2 ^ L * ((tplNum u p (s + L) : ℤ) - tplNum v p (s + L)) := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, mul_sub]
  linear_combination tpl_weighted_sum_telescope hp hu s L -
    tpl_weighted_sum_telescope hp hv s L

end GA1.Mahler32BilateralReturns
