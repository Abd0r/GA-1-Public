import GA1.Coupling
import GA1.BiLocal
import GA1.SubspaceBridge
import GA1.RootEquivalence
import GA1.FourierDuality
import GA1.Annihilator
import GA1.Spectral
import GA1.PhaseCarry
import GA1.TriLocal
import GA1.AdelicSubspace
import GA1.AdelicCarry

/-!
# GA1.Witnesses — Machine-Checked Numerical Witnesses (Kernel-Verified via `decide` / `norm_num`)

All witnesses are verified purely by the Lean 4 kernel (`decide`, `norm_num`, `law36a_zero_middle_injectivity`).
-/

namespace GA1.Witnesses

open GA1.Core GA1.PhasePlane GA1.TriAdic GA1.Coupling

/-- **Seed 6:** `(1, 11) → (2, 5) → (4, 1)` (Unit Grounding Kill; Law 35 lock `U_2 = 1 < 64`). -/
theorem witness_seed_6 :
    3 ^ 2 * 5 = 4 ^ 1 * 11 + 1 ∧
    3 ^ 4 * 1 = 4 ^ 2 * 5 + 1 ∧
    1 % 6 = 1 ∧
    (1 : ℕ) < 4 ^ (1 + 2) := by
  decide

/-- **Seed 26:** `(1, 35) → (1, 47) → (3, 7)` (Floor Countdown + Mod-3 Switch Kill). -/
theorem witness_seed_26 :
    3 ^ 1 * 47 = 4 ^ 1 * 35 + 1 ∧
    3 ^ 3 * 7 = 4 ^ 1 * 47 + 1 ∧
    7 % 6 = 1 := by
  decide

/-- **Seed 312:** `(2, 185) → (2, 329) → (4, 65) → (2, 1849)` (`43^2`, Law 35 lock `U_3 = 1849 < 65536`,
Law 36B Hankel values `-1296` and `+21553776`, Law 38 `s4: 8 → 5 → 2 → 10`). -/
theorem witness_seed_312_orbit :
    3 ^ 2 * 329 = 4 ^ 2 * 185 + 1 ∧
    3 ^ 4 * 65 = 4 ^ 2 * 329 + 1 ∧
    3 ^ 2 * 1849 = 4 ^ 4 * 65 + 1 ∧
    1849 = 43 ^ 2 ∧
    (1849 : ℕ) < 4 ^ (2 + 2 + 4) ∧
    ((9 * 185 : ℤ) * (81 * 65) - (9 * 329 : ℤ) ^ 2 = -1296) ∧
    ((9 * 329 : ℤ) * (9 * 1849) - (81 * 65 : ℤ) ^ 2 = 21553776) := by
  norm_num

theorem witness_seed_312_s4 :
    s4 185 = 8 ∧ s4 329 = 5 ∧ s4 65 = 2 ∧ s4 1849 = 10 := by
  unfold s4
  norm_num [Nat.digits_def']

/-- Law 36A unique recovery of `G_0 = 185` on Seed 312's altitude prefix `(2, 2, 4, 2)`. -/
theorem witness_seed_312_recovery {G' : ℕ → ℕ}
    (hstep' : ∀ k < 3,
      3 ^ (match k + 1 with | 0 => 2 | 1 => 2 | 2 => 4 | _ => 2) * G' (k + 1) =
        4 ^ (match k with | 0 => 2 | 1 => 2 | 2 => 4 | _ => 2) * G' k + 1)
    (hGK' : G' 3 < 4 ^ altSum (fun k => match k with | 0 => 2 | 1 => 2 | 2 => 4 | _ => 2) 3) :
    G' 3 = 1849 ∧ G' 0 = 185 := by
  let a : ℕ → ℕ := fun k => match k with | 0 => 2 | 1 => 2 | 2 => 4 | _ => 2
  let G : ℕ → ℕ := fun k => match k with | 0 => 185 | 1 => 329 | 2 => 65 | _ => 1849
  have hstep : ∀ k < 3, 3 ^ a (k + 1) * G (k + 1) = 4 ^ a k * G k + 1 := by
    intro k hk
    interval_cases k <;> norm_num [a, G]
  have hGK : G 3 < 4 ^ altSum a 3 := by
    have hA : altSum a 3 = 8 := by unfold altSum; decide
    rw [hA]
    norm_num [G]
  have h := law36a_zero_middle_injectivity hstep hstep' hGK hGK'
  exact ⟨h.1.symm, h.2.symm⟩

/-- **Edge Checks:** `(3, 35) → (3, 83)`, `(3, 89) → (3, 211)` (Ambush Kill),
`(6, 17) → (3, 2579) → (1, 55019)`, `(1, 17) → (1, 23)` (`s4: 2 → 5`). -/
theorem witness_edge_checks :
    3 ^ 3 * 83 = 4 ^ 3 * 35 + 1 ∧
    (3 ^ 3 * 211 = 4 ^ 3 * 89 + 1 ∧ 211 % 6 = 1) ∧
    (3 ^ 3 * 2579 = 4 ^ 6 * 17 + 1 ∧ 3 ^ 1 * 55019 = 4 ^ 3 * 2579 + 1) ∧
    3 ^ 1 * 23 = 4 ^ 1 * 17 + 1 := by
  norm_num

theorem witness_edge_s4 : s4 17 = 2 ∧ s4 23 = 5 := by
  unfold s4
  norm_num [Nat.digits_def']

/-- **Universal S-Adic Witnesses:** Collatz `7 → 11 → 17 → 13 → 5 → 1` and `5x+1` cycle `13 → 33 → 83 → 13`. -/
theorem witness_collatz_and_5x1 :
    (2 * 11 = 3 * 7 + 1 ∧ 2 * 17 = 3 * 11 + 1 ∧ 4 * 13 = 3 * 17 + 1 ∧
      8 * 5 = 3 * 13 + 1 ∧ 16 * 1 = 3 * 5 + 1) ∧
    (2 * 33 = 5 * 13 + 1 ∧ 2 * 83 = 5 * 33 + 1 ∧ 32 * 13 = 5 * 83 + 1) := by
  norm_num


/-! ## v2 Witnesses (Laws 39, 40, 43B, 45, 46A) -/

open GA1.BiLocal GA1.SubspaceBridge

/-- **Law 39 Partial Sums & Ejection Steps:**
Seeds `6` (`A_3 = 7`), `26` (`A_3 = 5`), and `312` (`A_4 = 10`). -/
theorem witness_law39_partial_sums :
    ((3 / 4 : ℚ) ^ 3 * (3 ^ 4 * 1) = (3 ^ 1 * 11 : ℚ) + (3 / 4) ^ 1 + (3 / 4) ^ 3) ∧
    ((3 / 4 : ℚ) ^ 2 * (3 ^ 3 * 7) = (3 ^ 1 * 35 : ℚ) + (3 / 4) ^ 1 + (3 / 4) ^ 2) ∧
    ((3 / 4 : ℚ) ^ 8 * (3 ^ 2 * 1849) =
      (3 ^ 2 * 185 : ℚ) + (3 / 4) ^ 2 + (3 / 4) ^ 4 + (3 / 4) ^ 8) := by
  norm_num

/-- **Law 40 Exact Periodic Rationals:**
`1̄ ↦ 3`, `10̄ ↦ 12/7`, `100̄ ↦ 48/37`. -/
theorem witness_law40_periodic_rationals :
    periodicRatSum (fun _ => 1) 0 1 = 3 ∧
    periodicRatSum (fun n => if n % 2 = 1 then 1 else 0) 0 2 = 12 / 7 ∧
    periodicRatSum (fun n => if n % 3 = 1 then 1 else 0) 0 3 = 48 / 37 := by
  unfold periodicRatSum
  norm_num [Finset.sum_range_succ]

/-- **Law 43B Concrete Paperfolding Kills & Law 45 Threshold Arithmetic:**
Seed `6` dead at `k = 3` (`3^7 > (4/3)^16 * 7`), Seed `312` dead at `k = 4` (`3^15 > (4/3)^32 * 313`),
and `108 > (4/3)^16`. -/
theorem witness_law43b_and_law45_thresholds :
    (4 / 3 : ℚ) ^ 16 * 7 < 3 ^ 7 ∧
    (4 / 3 : ℚ) ^ 32 * 313 < 3 ^ 15 ∧
    (4 / 3 : ℚ) ^ 16 < 108 ∧
    (4 / 3 : ℚ) ^ 65 < 108 ^ 4 := by
  norm_num

/-- **Law 46A Concrete `3`-Adic Cantor Isometry Check:**
Sequences agreeing at `n < 3` and differing at `m = 3` have `‖φ_3(ε) - φ_3(ε')‖ = 3^(-3)`. -/
theorem witness_law46a_isometry :
    ‖phi3 (fun n => if n = 3 then 1 else 0) - phi3 (fun _ => 0)‖ = (3 : ℝ) ^ (-(3 : ℤ)) := by
  refine law46a_ghost_cantor_isometry (m := 3) ?_ ?_ (by norm_num) ?_ ?_
  · intro n; split_ifs <;> norm_num
  · intro n; norm_num
  · intro n _ hn; simp [show n ≠ 3 by omega]
  · simp

/-- **Law 47B / 49B Witness (Ghost Shadowing & Siegel Lock at `k = 3`):**
`N_0 = 26 = 3^3 - 1 → 35 → 47 → 63 = 4^3 - 1 → 84 → 112` (`112 % 3 = 1` kill at step 5 = `3 + 1 + v3 3`). -/
theorem witness_law47b_49b_ghost_k3 :
    3 * 35 = 4 * 26 + 1 ∧
    3 * 47 = 4 * 35 + 1 ∧
    3 * 63 = 4 * 47 + 1 ∧
    3 * 84 = 4 * 63 + 0 ∧
    3 * 112 = 4 * 84 + 0 ∧
    112 % 3 = 1 ∧
    (3 ^ 3 - 1 = 26 ∧ 4 ^ 3 - 1 = 63) := by
  decide

/-- **Law 49D & 53A Witness (Seed 6 Finite-Horizon Annihilator & 2nd Difference):**
Seed `6 → 8 → 11 → 15` (`s = (0, 1, 1, ...)`): `3^3 * 15 - 4^3 * 6 = 21 = 4^2 * 0 + 4 * 3 * 1 + 9 * 1`
and `Δ² N_0 = 11 - 16 + 6 = 1`. -/
theorem witness_law49d_53a_seed6 :
    3 * 8 = 4 * 6 + 0 ∧
    3 * 11 = 4 * 8 + 1 ∧
    3 * 15 = 4 * 11 + 1 ∧
    3 ^ 3 * 15 - 4 ^ 3 * 6 = 4 ^ 2 * 3 ^ 0 * 0 + 4 ^ 1 * 3 ^ 1 * 1 + 4 ^ 0 * 3 ^ 2 * 1 ∧
    (11 : ℤ) - 2 * 8 + 6 = 1 := by
  decide

/-- **Law 50B Witness (Sylvester Resultant GCD Lock):**
Two degree-2 polynomials sharing `(3 * X - 4)` are not coprime (`Res(P₁, P₂) = 0`). -/
theorem witness_law50b_sylvester_gcd :
    ¬ IsCoprime
      ((Polynomial.X - 1) * (3 * Polynomial.X - 4) : Polynomial ℚ)
      ((Polynomial.X - 2) * (3 * Polynomial.X - 4) : Polynomial ℚ) := by
  intro ⟨A, B, hAB⟩
  have h43 : Polynomial.eval (4 / 3 : ℚ) (3 * Polynomial.X - 4) = 0 := by norm_num
  have h1 : Polynomial.eval (4 / 3 : ℚ) ((Polynomial.X - 1) * (3 * Polynomial.X - 4)) = 0 := by
    simp [h43]
  have h2 : Polynomial.eval (4 / 3 : ℚ) ((Polynomial.X - 2) * (3 * Polynomial.X - 4)) = 0 := by
    simp [h43]
  have h := congr_arg (Polynomial.eval (4 / 3 : ℚ)) hAB
  simp [h1, h2] at h

/-- **Law 51A Witness (Tridiagonal Gram Determinant `7 * det(G_D) = 16^(D+1) - 9^(D+1)`):** -/
theorem witness_law51a_gram_det :
    7 * (1 : ℕ) = 16 ^ 1 - 9 ^ 1 ∧
    7 * (25 : ℕ) = 16 ^ 2 - 9 ^ 2 ∧
    7 * (25 ^ 2 - 144 : ℕ) = 16 ^ 3 - 9 ^ 3 := by
  norm_num

/-- **Law 52A & 52D Witness (`s = 3c - r` and Base-`(9/16)` Telescope Step):** -/
theorem witness_law52_carry_telescope :
    (1 : ℤ) = 3 * 1 - 2 ∧
    (9 / 16 : ℚ) * (3 : ℚ) ^ 2 - (2 : ℚ) ^ 2 = GA1.PhaseCarry.phiCarry 2 1 := by
  norm_num [GA1.PhaseCarry.phiCarry]

/-- **Law 51D Witness (Floor-Orbit Universal Barrier):**
For `K = 5`, `N_0 = 5, N_1 = 6, N_2 = 8` satisfy `3 N_{k+1} - 4 N_k ∈ [-2, 3]`. -/
theorem witness_law51d_floor_barrier :
    (-2 : ℤ) ≤ 3 * 6 - 4 * 5 ∧ 3 * 6 - 4 * 5 ≤ 3 ∧
    (-2 : ℤ) ≤ 3 * 8 - 4 * 6 ∧ 3 * 8 - 4 * 6 ≤ 3 := by
  decide

/-- **Law 53D Witness (Nearest-Integer Alternating-Flip Identity):**
`3 M_k = N_k + s_k` and `3 N_{k+1} = 4 N_k + s_k` yield `3 M_{k+1} - 4 M_k = s_{k+1} - s_k`. -/
theorem witness_law53d_flip :
    (3 : ℤ) * 1 = 2 + 1 ∧
    (3 : ℤ) * 1 = 3 + 0 ∧
    (3 : ℤ) * 3 = 4 * 2 + 1 ∧
    (3 : ℤ) * 1 - 4 * 1 = 0 - 1 := by
  norm_num

/-- **Law 56A & 56B Witness (`g_0 = 9` Mahler-3/2 Step, Forbidden `10100001` Density, and `1/3` Ceiling):** -/
theorem witness_law56_carry_density :
    (2 * 14 = 3 * 9 + 1 ∧
      GA1.AdelicCarry.digitSum 3 9 = 1 ∧
      GA1.AdelicCarry.digitSum 3 (2 * 14) = GA1.AdelicCarry.digitSum 3 9 + 1) ∧
    (1 / 2 : ℚ) < (1 + (2 / 3 : ℚ) ^ 2 + (2 / 3 : ℚ) ^ 7) / 3 ∧
    3 * (1 + 0 + 0 : ℕ) ≤ 3 + 3 := by
  refine ⟨⟨by norm_num, ?_, ?_⟩, ?_, by norm_num⟩
  · decide
  · decide
  · norm_num

/-! ## v3.2 Full-Strength Witnesses (Laws 49D, 53A, 56B) -/

/-- **Law 49D Witness (`Seed 6` annihilated by `Q(z) = -1 + z + z^2 - z^4` on `k = 4..8`):** -/
theorem witness_law49d_seed6_poly_annihilator :
    (-(20 : ℤ) + 15 + 11 - 6 = 0) ∧
    (-(27 : ℤ) + 20 + 15 - 8 = 0) ∧
    (-(36 : ℤ) + 27 + 20 - 11 = 0) ∧
    (-(48 : ℤ) + 36 + 27 - 15 = 0) ∧
    (-(64 : ℤ) + 48 + 36 - 20 = 0) ∧
    (4 : ℚ) ^ 4 * (-1 + (3 / 4 : ℚ) + (3 / 4) ^ 2 - (3 / 4) ^ 4) = -1 := by
  norm_num

/-- **Law 53A Witness (`Seed 6` at `T = 5` and `T = 6`):** -/
theorem witness_law53a_seed6_T5_T6 :
    (27 : ℤ) - 1024 * 1 = -997 ∧
    (36 : ℤ) - 4096 * (-3) = 12324 := by
  norm_num

/-- **Law 56B Witness (Mahler-`3/2` `s_3` carry steps for `28`, `64`, `730`):** -/
theorem witness_law56b_ternary_carry_steps :
    GA1.AdelicCarry.digitSum 3 28 = GA1.AdelicCarry.digitSum 3 9 + 1 ∧
    GA1.AdelicCarry.digitSum 3 64 = GA1.AdelicCarry.digitSum 3 7 + 1 ∧
    GA1.AdelicCarry.digitSum 3 730 = GA1.AdelicCarry.digitSum 3 1 + 1 := by
  decide

end GA1.Witnesses
