import GA1.Mahler32AffineRigidity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic

namespace GA1.Mahler32FiniteStateBarrier

/-- The image widths of the nonempty children of a normalized fractional cylinder. -/
noncomputable def cylinderChildren (w : ℝ) : List ℝ :=
  if (3 / 2 : ℝ) * w ≤ 1 then [(3 / 2 : ℝ) * w]
  else [1, (3 / 2 : ℝ) * w - 1]

noncomputable def cylinderLevel : ℕ → List ℝ
  | 0 => [1]
  | n + 1 => (cylinderLevel n).flatMap cylinderChildren

private theorem child_bounds {w v : ℝ} (hw : 0 < w ∧ w ≤ 1)
    (h : v ∈ cylinderChildren w) : 0 < v ∧ v ≤ 1 := by
  unfold cylinderChildren at h
  split at h
  · simp at h
    subst v
    exact ⟨by linarith [hw.1], by assumption⟩
  · rename_i hh
    simp at h
    rcases h with rfl | rfl
    · norm_num
    · exact ⟨by linarith, by linarith [hw.2]⟩

private theorem level_bounds (n : ℕ) : ∀ v ∈ cylinderLevel n, 0 < v ∧ v ≤ 1 := by
  induction n with
  | zero =>
    intro v h
    simp [cylinderLevel] at h
    subst v
    norm_num
  | succ n ih =>
    intro v h
    obtain ⟨w, hw, hv⟩ := List.mem_flatMap.mp h
    exact child_bounds (ih w hw) hv

private theorem flat_mass (ws : List ℝ) :
    (ws.flatMap cylinderChildren).sum = (3 / 2 : ℝ) * ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons, ih]
    have h : (cylinderChildren w).sum = (3 / 2 : ℝ) * w := by
      unfold cylinderChildren
      split <;> simp
    rw [h, mul_add]

/-- Total normalized cylinder width grows by the exact real factor \(3/2\). -/
theorem cylinder_mass (n : ℕ) : (cylinderLevel n).sum = (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [cylinderLevel]
  | succ n ih => rw [cylinderLevel, flat_mass, ih, pow_succ']

private theorem flat_count (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w) :
    ((ws.flatMap cylinderChildren).length : ℝ) ≤ ws.length + (ws.flatMap cylinderChildren).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have h : ((cylinderChildren w).length : ℝ) ≤ 1 + (cylinderChildren w).sum := by
      unfold cylinderChildren
      split
      · have hx := hw w (by simp)
        simp
        linarith
      · rename_i hh
        simp
        linarith
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.sum_append,
      Nat.cast_add, Nat.cast_one]
    have ht := ih fun v hv => hw v (by simp [hv])
    linarith


private theorem list_sum_le_length (ws : List ℝ) (hw : ∀ w ∈ ws, w ≤ 1) :
    ws.sum ≤ ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := hw w (by simp)
    have hb := ih fun v hv => hw v (by simp [hv])
    linarith

/-- Cylinder counts have exponential rate \(3/2\), with explicit constants. -/
theorem cylinder_count_bounds (n : ℕ) :
    (3 / 2 : ℝ) ^ n ≤ (cylinderLevel n).length ∧
      ((cylinderLevel n).length : ℝ) + 2 ≤ 3 * (3 / 2 : ℝ) ^ n := by
  constructor
  · rw [← cylinder_mass]
    exact list_sum_le_length _ fun v hv => (level_bounds n v hv).2
  · induction n with
    | zero => norm_num [cylinderLevel]
    | succ n ih =>
      have h := flat_count (cylinderLevel n) fun v hv => (level_bounds n v hv).1.le
      change ((cylinderLevel (n + 1)).length : ℝ) ≤
        (cylinderLevel n).length + (cylinderLevel (n + 1)).sum at h
      rw [cylinder_mass] at h
      rw [pow_succ] at h ⊢
      linarith


/-- Once a deterministic finite-state observer has accepted a constant-input
run as long as its state space, it must accept the entire constant tail. -/
theorem finite_constant_tail {S : Type*} [Fintype S] (step : S → S) (ok : S → Prop) (s : S)
    (accept : ∀ j ≤ Fintype.card S, ok (step^[j] s)) :
    ∀ j, ok (step^[j] s) := by
  classical
  by_contra hall
  push Not at hall
  let n := Nat.find hall
  have hn : ¬ ok (step^[n] s) := Nat.find_spec hall
  have hn' : Fintype.card S < n := by
    by_contra! h
    exact hn (accept n h)
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a : Fin (Fintype.card S + 1) => step^[a.val] s) (by simp)
  have repeat_of_lt {i j : Fin (Fintype.card S + 1)} (hlt : i < j)
      (heq : step^[i.val] s = step^[j.val] s) : False := by
    have hj : j.val ≤ n := by have := j.isLt; omega
    have hsum : n - j.val + j.val = n := Nat.sub_add_cancel hj
    have he' := congrArg (step^[n - j.val]) heq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, hsum] at he'
    have hsmall : n - j.val + i.val < n := by omega
    exact hn (he' ▸ not_not.mp (Nat.find_min hall hsmall))
  rcases lt_or_gt_of_ne hij with h | h
  · exact repeat_of_lt h he
  · exact repeat_of_lt h he.symm

private theorem fract_nat_div (a b : ℕ) (hb : 0 < b) :
    Int.fract ((a : ℝ) / b) = ((a % b : ℕ) : ℝ) / b := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have h : ((a % b : ℕ) : ℝ) + b * ((a / b : ℕ) : ℝ) = a := by
    exact_mod_cast Nat.mod_add_div a b
  have he : (a : ℝ) / b = ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) / b := by
    apply (div_eq_iff hb'.ne').2
    field_simp
    linarith
  rw [he, Int.fract_natCast_add]
  apply Int.fract_eq_self.mpr
  refine ⟨by positivity, (div_lt_iff₀ hb').2 ?_⟩
  simpa using (show ((a % b : ℕ) : ℝ) < b by exact_mod_cast Nat.mod_lt a hb)

/-- A positive seed prefix can end in an arbitrarily long suffix of zero
bits, even though the accompanying real prefix passes all confinement tests. -/
theorem finite_witness_with_zero_suffix (L : ℕ) :
    ∃ n g : ℕ, L < n ∧ 0 < g ∧ g < 2 ^ (n - L) ∧
      ∃ x : ℝ, 0 ≤ x ∧ x < 1 / 2 ∧ GA1.Mahler32AffineRigidity.Prefix n ((g : ℝ) + x) := by
  let k := 2 * (L + 2)
  let b := 3 ^ k - 2 ^ k
  let a := 2 ^ (k - 1)
  have hk : 3 ≤ k := by dsimp [k]; omega
  have h23 : (2 : ℕ) ^ k < 3 ^ k :=
    pow_lt_pow_left₀ (by decide) (by decide) (by omega)
  have hb : 0 < b := Nat.sub_pos_of_lt h23
  have hb_eq : b + 2 ^ k = 3 ^ k := Nat.sub_add_cancel h23.le
  have hp (j : ℕ) : (3 : ℕ) ^ j % 2 = 1 := by rw [Nat.pow_mod]; simp
  have htwo : (2 : ℕ) ^ k % 2 = 0 := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hl, pow_succ]
    exact Nat.mul_mod_left _ _
  have hodd : b % 2 = 1 := by have := hp k; omega
  have hc : Nat.Coprime 2 b := Nat.coprime_two_left.mpr (by simpa [Nat.odd_iff] using hodd)
  let n := Nat.totient b * (L + 2)
  have hn : L < n := by
    have h := Nat.le_mul_of_pos_left (L + 2) (Nat.totient_pos.mpr hb)
    dsimp [n]; omega
  have horder : (2 : ℕ) ^ n ≡ 1 [MOD b] := by
    dsimp [n]
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient hc).pow (L + 2)
  have hcap : a * 2 ^ L ≤ b := by
    have hlarge : (2 : ℕ) ^ (k + L + 1) ≤ 3 ^ k := by
      have hh : (8 : ℕ) ^ (L + 2) ≤ 9 ^ (L + 2) := Nat.pow_le_pow_left (by decide) _
      rw [show (8 : ℕ) = 2 ^ 3 by decide, show (9 : ℕ) = 3 ^ 2 by decide,
        ← pow_mul, ← pow_mul] at hh
      exact (Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)).trans hh
    have hh : a * 2 ^ L ≤ 2 ^ (k + L) := by
      dsimp [a]
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hlarge
    have hc' : (2 : ℕ) ^ k ≤ 2 ^ (k + L) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have phase_lt (i : ℕ) (hi : i < k) : 2 * (2 ^ (k - 1 - i) * 3 ^ i) < b := by
    have hα : (2 : ℕ) ^ (k - 1 - i) * 3 ^ i ≤ 3 ^ (k - 1) := by
      calc
        _ ≤ 3 ^ (k - 1 - i) * 3 ^ i :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hβ : (2 : ℕ) ^ k < 3 ^ (k - 1) := by
      have ht : (2 : ℝ) ^ k / 3 ^ k ≤ (2 / 3 : ℝ) ^ 3 := by
        rw [← div_pow]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      have ht' := (div_le_iff₀ (by positivity : 0 < (3 : ℝ) ^ k)).mp ht
      have hh : (3 : ℝ) ^ k = 3 ^ (k - 1) * 3 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      rw [hh] at ht'
      have h₃ : (0 : ℝ) < 3 ^ (k - 1) := by positivity
      exact_mod_cast (show (2 : ℝ) ^ k < 3 ^ (k - 1) by linarith)
    have hh : (3 : ℕ) ^ k = 3 ^ (k - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    omega
  have residue (j : ℕ) (hj : j ≤ n) :
      (2 ^ (n - j) * 3 ^ j * a) % b = 2 ^ (k - 1 - j % k) * 3 ^ (j % k) := by
    let i := j % k
    let q := j / k
    have hi : i < k := Nat.mod_lt _ (by omega)
    have he : k * q + i = j := by
      have hh := Nat.mod_add_div j k
      dsimp [i, q]
      omega
    let v := 2 ^ (k - 1 - i) * 3 ^ i
    have hv : 2 * v < b := phase_lt i hi
    have hb_mod : (2 : ℕ) ^ k ≡ 3 ^ k [MOD b] := by
      rw [← hb_eq]
      exact (Nat.modulus_add_modEq_iff).mpr Nat.ModEq.rfl |>.symm
    have hphase : (2 : ℕ) ^ j * v ≡ 3 ^ j * a [MOD b] := by
      have hleft : (2 : ℕ) ^ j * v = (2 ^ k) ^ q * (3 ^ i * a) := by
        have hh : i + (k - 1 - i) = k - 1 := by omega
        calc
          _ = (2 ^ k) ^ q * (3 ^ i * (2 ^ i * 2 ^ (k - 1 - i))) := by
            dsimp only [v]
            conv_lhs => rw [← he, pow_add, pow_mul]
            ring
          _ = _ := by rw [← pow_add, hh]
      have hright : (3 : ℕ) ^ j * a = (3 ^ k) ^ q * (3 ^ i * a) := by
        conv_lhs => rw [← he, pow_add, pow_mul]
        ring
      rw [hleft, hright]
      exact (hb_mod.pow q).mul_right _
    have ht : (2 : ℕ) ^ j * (2 ^ (n - j) * 3 ^ j * a) ≡ (2 : ℕ) ^ j * v [MOD b] := by
      have heq : (2 : ℕ) ^ j * (2 ^ (n - j) * 3 ^ j * a) = 2 ^ n * (3 ^ j * a) := by
        have hp : (2 : ℕ) ^ n = 2 ^ (n - j) * 2 ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hj]
        rw [hp]
        ring
      rw [heq]
      exact (horder.mul_right (3 ^ j * a)).trans (by simpa using hphase.symm)
    have hc' : b.Coprime ((2 : ℕ) ^ j) := hc.symm.pow_right _
    have hh := Nat.ModEq.cancel_left_of_coprime hc' ht
    change (2 ^ (n - j) * 3 ^ j * a) % b = v % b at hh
    rw [Nat.mod_eq_of_lt (by omega : v < b)] at hh
    exact hh
  let A := 2 ^ n * a
  let g := A / b
  let x : ℝ := (a : ℝ) / b
  have ha : 0 < a := by dsimp [a]; positivity
  have hrem : A % b = a := by simpa [A, a] using residue 0 (Nat.zero_le _)
  have hdiv : b * g + a = A := by
    have h := Nat.mod_add_div A b
    rw [hrem] at h
    dsimp [g]
    omega
  have hg : 0 < g := by
    by_contra hg
    have hgz : g = 0 := Nat.eq_zero_of_not_pos hg
    have ht : 1 < (2 : ℕ) ^ n := one_lt_pow₀ (by decide) (by omega)
    dsimp [A] at hdiv
    have hA : a < 2 ^ n * a := by
      simpa using Nat.mul_lt_mul_of_pos_right ht ha
    rw [hgz] at hdiv
    omega
  have hgsize : g < 2 ^ (n - L) := by
    by_contra! hh
    have hbudget := Nat.mul_le_mul_right (2 ^ (n - L)) hcap
    have hprod := Nat.mul_le_mul_left b hh
    have he : a * 2 ^ L * 2 ^ (n - L) = A := by
      dsimp [A]
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hn.le, mul_comm]
    rw [he] at hbudget
    omega
  have haHalf : 2 * a < b := by simpa [a] using phase_lt 0 (by omega)
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  refine ⟨n, g, hn, hg, hgsize, x, by positivity, ?_, ?_⟩
  · apply (div_lt_iff₀ hbR).2
    have hh : (2 : ℝ) * a < b := by exact_mod_cast haHalf
    linarith
  · refine ⟨by positivity, ?_⟩
    intro j hj
    have hA : (b : ℝ) * g + a = A := by exact_mod_cast hdiv
    have hAX : ((g : ℝ) + x) = (A : ℝ) / b := by
      dsimp [x]
      apply (eq_div_iff hbR.ne').2
      field_simp
      linarith
    have hxj : ((g : ℝ) + x) * (3 / 2 : ℝ) ^ j =
        ((2 ^ (n - j) * 3 ^ j * a : ℕ) : ℝ) / b := by
      rw [hAX, div_pow]
      have hb2 : (2 : ℝ) ^ j ≠ 0 := by positivity
      have he : (2 : ℝ) ^ n = 2 ^ (n - j) * 2 ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      dsimp [A]
      push_cast
      rw [he]
      field_simp
    rw [hxj, fract_nat_div _ _ hb, residue j hj]
    have hh := phase_lt (j % k) (Nat.mod_lt _ (by omega))
    apply (div_lt_iff₀ hbR).2
    have hcast : (2 : ℝ) * ((2 ^ (k - 1 - j % k) * 3 ^ (j % k) : ℕ) : ℝ) < b := by
      exact_mod_cast hh
    linarith


/-- Read the ordinary binary digits of the seed, least significant first. -/
def readSeed {S : Type*} (next : S → Bool → S) (s : S) (g : ℕ) : ℕ → S
  | 0 => s
  | n + 1 => next (readSeed next s g n) (g.testBit n)

/-- Any finite-state safety observer sound on every confined finite prefix
also accepts every binary prefix of some positive integer forever. -/
theorem finite_observer_spurious_seed {S : Type*} [Fintype S]
    (next : S → Bool → S) (s : S) (ok : S → Prop)
    (sound : ∀ (g n : ℕ) (x : ℝ), 0 < g → 0 ≤ x → x < 1 / 2 →
      GA1.Mahler32AffineRigidity.Prefix n ((g : ℝ) + x) → ok (readSeed next s g n)) :
    ∃ g : ℕ, 0 < g ∧ ∀ n, ok (readSeed next s g n) := by
  let L := Fintype.card S
  obtain ⟨n, g, hn, hg, hbits, x, hx, hxhalf, hp⟩ := finite_witness_with_zero_suffix L
  let m := n - L
  let z := fun q => next q false
  have hm : m + L = n := Nat.sub_add_cancel hn.le
  have base (i : ℕ) (hi : i ≤ n) : ok (readSeed next s g i) :=
    sound g i x hg hx hxhalf ⟨hp.1, fun j hj => hp.2 j (hj.trans hi)⟩
  have tail (i : ℕ) : readSeed next s g (m + i) = z^[i] (readSeed next s g m) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hsize : g < 2 ^ (m + i) := hbits.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
      have hz := Nat.testBit_eq_false_of_lt hsize
      rw [← Nat.add_assoc, readSeed, hz, ih, Function.iterate_succ_apply']
  have htail := finite_constant_tail z ok (readSeed next s g m) fun i hi => by
    rw [← tail]
    exact base (m + i) (by change i ≤ L at hi; omega)
  refine ⟨g, hg, fun i => ?_⟩
  by_cases hi : i ≤ n
  · exact base i hi
  · have he : m + (i - m) = i := by omega
    rw [← he, tail]
    exact htail (i - m)

end GA1.Mahler32FiniteStateBarrier
