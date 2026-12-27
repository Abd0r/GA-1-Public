/-
  Arch 4253 / MS11-S3-29: Pure Lean 4.37.0-rc1 Kernel Formalization
  Exact Algebraic Core of the BermudaScope L2 Seal (`S3-9` + `S3-10`)
  — Maximal Z-Preserving Diagonal Torus, 1D Lyapunov Collinearity,
    2D Semigroup-Cone Integrality Blindness, Mahler Orbit Reduction,
    T_3 ⊆ T_2 Invariance Law, and 2-Adic Unit Rotation Non-Invariance.

  Zero external dependencies (pure Lean 4 Init only), zero sorry, zero admit,
  zero native_decide, standard axioms only.
-/

namespace Arch4253RankOneObstruction

/-! ## Section 1: Finite Sums over `0 .. n-1` and Integer Power Helpers -/

def sumFin (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | n + 1 => sumFin n f + f n

theorem sumFin_succ (n : Nat) (f : Nat → Int) :
    sumFin (n + 1) f = sumFin n f + f n := rfl

theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_const (n : Nat) (c : Int) :
    sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    have hnat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul]

theorem sumFin_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem pow_add_int (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem int_mul_eq_zero_of_pos_left {d c : Int} (hd : 0 < d) (h : d * c = 0) : c = 0 := by
  by_cases hc : c = 0
  · exact hc
  · by_cases hpos : 0 < c
    · have := Int.mul_pos hd hpos
      omega
    · have hneg : 0 < -c := by omega
      have := Int.mul_pos hd hneg
      rw [Int.mul_neg] at this
      omega

/-! ## Section 2: Theorem 1 — Maximal Z-Preserving Diagonal Torus (`S3-9`) -/

/-- The `⟨3/2⟩`-lock condition on a root difference `(i, j)` for diagonal exponents
    `diag(2^{a_i} 3^{b_i})` in `SL_d(ℤ[1/6])`:
    `α_{ij}(D) = 2^{a_i - a_j} 3^{b_i - b_j} ∈ ⟨3/2⟩ ↔ (a_i - a_j) = -(b_i - b_j)`. -/
def RootLock (a b : Nat → Int) (i j : Nat) : Prop :=
  a i - a j = -(b i - b j)

theorem rootLock_iff_sum_eq (a b : Nat → Int) (i j : Nat) :
    RootLock a b i j ↔ a i + b i = a j + b j := by
  unfold RootLock
  constructor <;> intro h <;> omega

/-- Undirected reachability in a graph `E` on vertex set `Nat`. -/
inductive Reachable (E : Nat → Nat → Prop) : Nat → Nat → Prop
  | refl (u : Nat) : Reachable E u u
  | step {u v w : Nat} : E u v → Reachable E v w → Reachable E u w
  | step_symm {u v w : Nat} : E v u → Reachable E v w → Reachable E u w

theorem sum_eq_of_reachable (E : Nat → Nat → Prop) (a b : Nat → Int)
    (hE : ∀ u v, E u v → RootLock a b u v) :
    ∀ {u v : Nat}, Reachable E u v → a u + b u = a v + b v := by
  intro u v hreach
  induction hreach with
  | refl _ => rfl
  | step huv _ ih =>
    have h1 := (rootLock_iff_sum_eq a b _ _).mp (hE _ _ huv)
    omega
  | step_symm hvu _ ih =>
    have h1 := (rootLock_iff_sum_eq a b _ _).mp (hE _ _ hvu)
    omega

/-- **Theorem 1a (`maximal_Z_preserving_torus_tree`)**:
    For any `d ≥ 2`, diagonal matrix exponents `a, b : Nat → Int` with `det = 1`
    (`∑_{i<d} a_i = 0` and `∑_{i<d} b_i = 0`), and ANY connected spanning graph/tree `E`
    on `{0, ..., d-1}` along whose edges the `⟨3/2⟩`-lock `a_u - a_v = -(b_u - b_v)` holds,
    we must have `a_i + b_i = 0` (i.e. `a_i = -b_i`) for EVERY `i < d`. -/
theorem maximal_Z_preserving_torus_tree (d : Nat) (hd : 2 ≤ d)
    (a b : Nat → Int) (E : Nat → Nat → Prop)
    (ha : sumFin d a = 0) (hb : sumFin d b = 0)
    (hconn : ∀ i, i < d → Reachable E i (d - 1))
    (hE : ∀ u v, E u v → RootLock a b u v) :
    ∀ i, i < d → a i + b i = 0 := by
  let c : Int := a (d - 1) + b (d - 1)
  have hconst : ∀ i, i < d → a i + b i = c := fun i hi =>
    sum_eq_of_reachable E a b hE (hconn i hi)
  have hsum : sumFin d (fun i => a i + b i) = 0 := by
    rw [sumFin_add, ha, hb]
    rfl
  have hdc : (d : Int) * c = 0 := by
    rw [← sumFin_const d c]
    rw [← sumFin_congr d (fun i => a i + b i) (fun _ => c) hconst]
    exact hsum
  have hd_pos : (0 : Int) < (d : Int) := by omega
  have hc0 : c = 0 := int_mul_eq_zero_of_pos_left hd_pos hdc
  intro i hi
  rw [hconst i hi, hc0]

/-- **Theorem 1b (`maximal_Z_preserving_torus_star`)**:
    Direct spanning-star specialization (`i` vs `d - 1`):
    if `∑_{i<d} a_i = 0`, `∑_{i<d} b_i = 0`, and `a_i - a_{d-1} = -(b_i - b_{d-1})` for all `i < d`,
    then `a_i + b_i = 0` for every `i < d`. -/
theorem maximal_Z_preserving_torus_star (d : Nat) (hd : 2 ≤ d)
    (a b : Nat → Int)
    (ha : sumFin d a = 0) (hb : sumFin d b = 0)
    (hstar : ∀ i, i < d → RootLock a b i (d - 1)) :
    ∀ i, i < d → a i + b i = 0 := by
  let E : Nat → Nat → Prop := fun u v => u < d ∧ v = d - 1
  apply maximal_Z_preserving_torus_tree d hd a b E ha hb
  · intro i hi
    exact Reachable.step ⟨hi, rfl⟩ (Reachable.refl (d - 1))
  · intro u v huv
    rw [huv.2]
    exact hstar u huv.1

/-- **Theorem 1c (`torus_lyapunov_collinearity`)**:
    On the maximal Z-preserving torus (`a_i + b_i = 0` for all `i < d`), every root `(i, j)`
    has exponent vector `(a_i - a_j, b_i - b_j)` and 3-place Lyapunov shift vector
    `(b_i - b_j, -(a_i - a_j), -(b_i - b_j))` strictly collinear with `(1, 1, -1)`
    (the 1D line `ℝ · (log(3/2), log 2, -log 3)`). -/
theorem torus_lyapunov_collinearity (d : Nat) (a b : Nat → Int)
    (htorus : ∀ i, i < d → a i + b i = 0)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    let e : Int := b i - b j
    (a i - a j = -e) ∧ (-(a i - a j) = e) ∧ (-(b i - b j) = -e) := by
  have hi0 := htorus i hi
  have hj0 := htorus j hj
  dsimp only
  omega

/-- **Theorem 1d (`sl3_maximal_torus_param`)**:
    Exact parameterization of the rank-2 maximal Z-preserving torus `A_{⟨3/2⟩} ⊂ SL_3(ℤ[1/6])`:
    `D(n, k) = diag((3/2)^{n+k}, (3/2)^k, (3/2)^{-n-2k})` has determinant 1,
    exact root exponents `α_{12} = n`, `α_{23} = n + 3k`, `α_{13} = 2n + 3k`,
    and exhausts all trace-zero integer triples `(e0, e1, e2)`. -/
theorem sl3_maximal_torus_param (n k : Int) :
    let e0 : Int := n + k
    let e1 : Int := k
    let e2 : Int := -(n + 2 * k)
    (e0 + e1 + e2 = 0) ∧
    (e0 - e1 = n) ∧
    (e1 - e2 = n + 3 * k) ∧
    (e0 - e2 = 2 * n + 3 * k) := by
  dsimp only
  omega

theorem sl3_maximal_torus_surjective (e0 e1 e2 : Int) (hsum : e0 + e1 + e2 = 0) :
    ∃ n k : Int, e0 = n + k ∧ e1 = k ∧ e2 = -(n + 2 * k) :=
  ⟨e0 - e1, e1, by omega, rfl, by omega⟩

/-! ## Section 3: Exact Rationals (`RatQ`) and Congruence Modulo 1 (Pure Init) -/

/-- Exact rational numbers `num / den` with `den > 0`, requiring zero imports. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

def ofInt (z : Int) : RatQ :=
  ⟨z, 1, by omega⟩

def add (p q : RatQ) : RatQ :=
  ⟨p.num * (q.den : Int) + q.num * (p.den : Int), p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def sub (p q : RatQ) : RatQ :=
  ⟨p.num * (q.den : Int) - q.num * (p.den : Int), p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

def mulInt (c : Int) (q : RatQ) : RatQ :=
  ⟨c * q.num, q.den, q.den_pos⟩

/-- Exact rational equality `p = q` via cross-multiplication. -/
def Equiv (p q : RatQ) : Prop :=
  p.num * (q.den : Int) = q.num * (p.den : Int)

/-- `q ∈ ℤ`: `q` is equal to an integer `z`. -/
def IsInt (q : RatQ) : Prop :=
  ∃ z : Int, Equiv q (ofInt z)

/-- `p ≡ q (mod 1)`: `p - q ∈ ℤ`. -/
def EquivMod1 (p q : RatQ) : Prop :=
  IsInt (sub p q)

theorem equiv_refl (p : RatQ) : Equiv p p := rfl

theorem equiv_symm {p q : RatQ} (h : Equiv p q) : Equiv q p := h.symm

theorem equiv_trans {p q r : RatQ} (h1 : Equiv p q) (h2 : Equiv q r) : Equiv p r := by
  unfold Equiv at h1 h2 ⊢
  have hq : (0 : Int) < (q.den : Int) := by
    have := q.den_pos
    omega
  have hmul : (q.den : Int) * (p.num * (r.den : Int) - r.num * (p.den : Int)) = 0 := by
    calc (q.den : Int) * (p.num * (r.den : Int) - r.num * (p.den : Int))
        = (p.num * (q.den : Int)) * (r.den : Int) - (r.num * (q.den : Int)) * (p.den : Int) := by
            rw [Int.mul_sub]
            have ha : (q.den : Int) * (p.num * (r.den : Int)) = (p.num * (q.den : Int)) * (r.den : Int) := by
              simp only [Int.mul_assoc, Int.mul_left_comm]
            have hb : (q.den : Int) * (r.num * (p.den : Int)) = (r.num * (q.den : Int)) * (p.den : Int) := by
              simp only [Int.mul_assoc, Int.mul_left_comm]
            rw [ha, hb]
      _ = (q.num * (p.den : Int)) * (r.den : Int) - (q.num * (r.den : Int)) * (p.den : Int) := by
            rw [h1, ← h2]
      _ = 0 := by
            have heq : (q.num * (p.den : Int)) * (r.den : Int) = (q.num * (r.den : Int)) * (p.den : Int) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (p.den : Int) (r.den : Int)]
            rw [heq, Int.sub_self]
  have hzero := int_mul_eq_zero_of_pos_left hq hmul
  omega

theorem mulInt_congr (c : Int) {p q : RatQ} (h : Equiv p q) :
    Equiv (mulInt c p) (mulInt c q) := by
  unfold Equiv at h
  unfold Equiv mulInt
  calc c * p.num * (q.den : Int) = c * (p.num * (q.den : Int)) := by rw [Int.mul_assoc]
    _ = c * (q.num * (p.den : Int)) := by rw [h]
    _ = c * q.num * (p.den : Int) := by rw [Int.mul_assoc]

theorem mulInt_mulInt (a b : Int) (q : RatQ) :
    Equiv (mulInt a (mulInt b q)) (mulInt (a * b) q) := by
  unfold Equiv mulInt
  simp only [Int.mul_assoc]

theorem mulInt_one (q : RatQ) : Equiv (mulInt 1 q) q := by
  unfold Equiv mulInt
  simp

theorem mulInt_ofInt (c z : Int) :
    Equiv (mulInt c (ofInt z)) (ofInt (c * z)) := by
  unfold Equiv mulInt ofInt
  simp

theorem mulInt_add (c : Int) (p q : RatQ) :
    Equiv (mulInt c (add p q)) (add (mulInt c p) (mulInt c q)) := by
  unfold Equiv mulInt add
  rw [Int.mul_add]
  simp only [Int.mul_assoc]

theorem add_congr {p1 p2 q1 q2 : RatQ} (hp : Equiv p1 p2) (hq : Equiv q1 q2) :
    Equiv (add p1 q1) (add p2 q2) := by
  unfold Equiv at hp hq
  unfold Equiv add
  have hcast1 : ((p1.den * q1.den : Nat) : Int) = (p1.den : Int) * (q1.den : Int) := Int.natCast_mul _ _
  have hcast2 : ((p2.den * q2.den : Nat) : Int) = (p2.den : Int) * (q2.den : Int) := Int.natCast_mul _ _
  rw [hcast1, hcast2, Int.add_mul, Int.add_mul]
  have ht1 : p1.num * (q1.den : Int) * ((p2.den : Int) * (q2.den : Int)) =
      p2.num * (q2.den : Int) * ((p1.den : Int) * (q1.den : Int)) := by
    calc p1.num * (q1.den : Int) * ((p2.den : Int) * (q2.den : Int))
        = (p1.num * (p2.den : Int)) * ((q1.den : Int) * (q2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (p2.num * (p1.den : Int)) * ((q1.den : Int) * (q2.den : Int)) := by rw [hp]
      _ = p2.num * (q2.den : Int) * ((p1.den : Int) * (q1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have ht2 : q1.num * (p1.den : Int) * ((p2.den : Int) * (q2.den : Int)) =
      q2.num * (p2.den : Int) * ((p1.den : Int) * (q1.den : Int)) := by
    calc q1.num * (p1.den : Int) * ((p2.den : Int) * (q2.den : Int))
        = (q1.num * (q2.den : Int)) * ((p1.den : Int) * (p2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (q2.num * (q1.den : Int)) * ((p1.den : Int) * (p2.den : Int)) := by rw [hq]
      _ = q2.num * (p2.den : Int) * ((p1.den : Int) * (q1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [ht1, ht2]

theorem add_assoc (p q r : RatQ) :
    Equiv (add (add p q) r) (add p (add q r)) := by
  unfold Equiv add
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : p.num * (q.den : Int) * (r.den : Int) * ((p.den : Int) * ((q.den : Int) * (r.den : Int))) =
      p.num * ((q.den : Int) * (r.den : Int)) * ((p.den : Int) * (q.den : Int) * (r.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : q.num * (p.den : Int) * (r.den : Int) * ((p.den : Int) * ((q.den : Int) * (r.den : Int))) =
      q.num * (r.den : Int) * (p.den : Int) * ((p.den : Int) * (q.den : Int) * (r.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h3 : r.num * ((p.den : Int) * (q.den : Int)) * ((p.den : Int) * ((q.den : Int) * (r.den : Int))) =
      r.num * (q.den : Int) * (p.den : Int) * ((p.den : Int) * (q.den : Int) * (r.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [h1, h2, h3]
  omega

theorem add_ofInt (a b : Int) :
    Equiv (add (ofInt a) (ofInt b)) (ofInt (a + b)) := by
  unfold Equiv add ofInt
  simp

theorem zero_add (q : RatQ) : Equiv (add (ofInt 0) q) q := by
  unfold Equiv add ofInt
  simp

theorem sub_eq_ofInt_of_eq_add_ofInt {p q : RatQ} {z : Int}
    (h : Equiv p (add (ofInt z) q)) :
    Equiv (sub p q) (ofInt z) := by
  unfold Equiv add ofInt at h
  unfold Equiv sub ofInt
  dsimp only at h ⊢
  have hcast : ((1 * q.den : Nat) : Int) = (q.den : Int) := by simp
  have hcast1 : ((1 : Nat) : Int) = 1 := rfl
  rw [hcast, hcast1, Int.mul_one, Int.add_mul] at h
  rw [Int.natCast_mul, hcast1, Int.mul_one]
  have hz : z * (q.den : Int) * (p.den : Int) = z * ((p.den : Int) * (q.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (q.den : Int) (p.den : Int)]
  omega

theorem sub_congr {p1 p2 q1 q2 : RatQ} (hp : Equiv p1 p2) (hq : Equiv q1 q2) :
    Equiv (sub p1 q1) (sub p2 q2) := by
  unfold Equiv at hp hq
  unfold Equiv sub
  simp only [Int.natCast_mul, Int.sub_mul]
  have ht1 : p1.num * (q1.den : Int) * ((p2.den : Int) * (q2.den : Int)) =
      p2.num * (q2.den : Int) * ((p1.den : Int) * (q1.den : Int)) := by
    calc p1.num * (q1.den : Int) * ((p2.den : Int) * (q2.den : Int))
        = (p1.num * (p2.den : Int)) * ((q1.den : Int) * (q2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (p2.num * (p1.den : Int)) * ((q1.den : Int) * (q2.den : Int)) := by rw [hp]
      _ = p2.num * (q2.den : Int) * ((p1.den : Int) * (q1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have ht2 : q1.num * (p1.den : Int) * ((p2.den : Int) * (q2.den : Int)) =
      q2.num * (p2.den : Int) * ((p1.den : Int) * (q1.den : Int)) := by
    calc q1.num * (p1.den : Int) * ((p2.den : Int) * (q2.den : Int))
        = (q1.num * (q2.den : Int)) * ((p1.den : Int) * (p2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (q2.num * (q1.den : Int)) * ((p1.den : Int) * (p2.den : Int)) := by rw [hq]
      _ = q2.num * (p2.den : Int) * ((p1.den : Int) * (q1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [ht1, ht2]

end RatQ

/-! ## Section 4: Theorem 2 — 2D Semigroup-Cone Integrality Blindness & Mahler Orbit Reduction (`S3-9` + `S3-10`) -/

/-- Exact binary `3/2`-orbit on integers: `2 * y(n+1) = 3 * y(n) + eps(n)`. -/
def IsOrbit (y eps : Nat → Int) : Prop :=
  ∀ n : Nat, 2 * y (n + 1) = 3 * y n + eps n

/-- Exact Mahler fractional-part tail recurrence: `3 * r(n) = eps(n) + 2 * r(n+1)` in `ℚ`. -/
def IsTailRecurrence (r : Nat → RatQ) (eps : Nat → Int) : Prop :=
  ∀ n : Nat, RatQ.Equiv (RatQ.mulInt 3 (r n)) (RatQ.add (RatQ.ofInt (eps n)) (RatQ.mulInt 2 (r (n + 1))))

/-- Period sum `S_m(eps, t) = ∑_{j<m} 2^j * 3^{m-1-j} * eps(t+j)`. -/
def periodSum (eps : Nat → Int) (t m : Nat) : Int :=
  sumFin m (fun j => (2 : Int) ^ j * (3 : Int) ^ (m - 1 - j) * eps (t + j))

theorem periodSum_succ (eps : Nat → Int) (t k : Nat) :
    periodSum eps t (k + 1) = 3 * periodSum eps t k + (2 : Int) ^ k * eps (t + k) := by
  unfold periodSum
  rw [sumFin_succ]
  have hlast : (2 : Int) ^ k * (3 : Int) ^ (k + 1 - 1 - k) * eps (t + k) =
      (2 : Int) ^ k * eps (t + k) := by
    have : k + 1 - 1 - k = 0 := by omega
    rw [this, Int.pow_zero, Int.mul_one]
  rw [hlast, ← sumFin_mul_left]
  have hcongr :
      sumFin k (fun j => (2 : Int) ^ j * (3 : Int) ^ (k + 1 - 1 - j) * eps (t + j)) =
      sumFin k (fun j => 3 * ((2 : Int) ^ j * (3 : Int) ^ (k - 1 - j) * eps (t + j))) := by
    apply sumFin_congr k
    intro j hj
    have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
    rw [hexp, Int.pow_succ]
    simp only [Int.mul_left_comm, Int.mul_comm]
  rw [hcongr]

/-- Exact multi-step integer orbit formula: `2^m * y(t + m) = 3^m * y t + S_m(eps, t)`. -/
theorem orbit_step_formula (y eps : Nat → Int) (horb : IsOrbit y eps) (t m : Nat) :
    (2 : Int) ^ m * y (t + m) = (3 : Int) ^ m * y t + periodSum eps t m := by
  induction m with
  | zero => simp [periodSum, sumFin]
  | succ m ih =>
    have hstep := horb (t + m)
    have hmul : (2 : Int) ^ (m + 1) * y (t + (m + 1)) =
        3 * ((2 : Int) ^ m * y (t + m)) + (2 : Int) ^ m * eps (t + m) := by
      have hadd : t + (m + 1) = t + m + 1 := by omega
      rw [hadd, Int.pow_succ]
      calc (2 : Int) ^ m * 2 * y (t + m + 1)
          = (2 : Int) ^ m * (2 * y (t + m + 1)) := by rw [Int.mul_assoc]
        _ = (2 : Int) ^ m * (3 * y (t + m) + eps (t + m)) := by rw [hstep]
        _ = (2 : Int) ^ m * (3 * y (t + m)) + (2 : Int) ^ m * eps (t + m) := by rw [Int.mul_add]
        _ = 3 * ((2 : Int) ^ m * y (t + m)) + (2 : Int) ^ m * eps (t + m) := by
            simp only [Int.mul_left_comm]
    rw [hmul, ih, periodSum_succ, Int.mul_add, Int.pow_succ]
    have h3 : 3 * ((3 : Int) ^ m * y t) = (3 : Int) ^ m * 3 * y t := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [h3]
    omega

/-- **Theorem 2a (`semigroup_cone_integer_shift_invariance`)**:
    For ANY integer `y0 ∈ ℤ`, ANY rational fractional part `r0`, and ANY `a, b ∈ ℕ`:
    `2^a * 3^b * (y0 + r0) - 2^a * 3^b * r0 = 2^a * 3^b * y0 ∈ ℤ`.
    Consequently, `2^a * 3^b * (y0 + r0) ≡ 2^a * 3^b * r0 (mod 1)`:
    the 2D semigroup cone `{2^a 3^b ξ mod 1}` is 100% blind to `y0 ∈ ℤ`. -/
theorem semigroup_cone_integer_shift_invariance (y0 : Int) (r0 : RatQ) (a b : Nat) :
    let c : Int := (2 : Int) ^ a * (3 : Int) ^ b
    let xi : RatQ := RatQ.add (RatQ.ofInt y0) r0
    RatQ.Equiv (RatQ.sub (RatQ.mulInt c xi) (RatQ.mulInt c r0)) (RatQ.ofInt (c * y0)) ∧
    RatQ.EquivMod1 (RatQ.mulInt c xi) (RatQ.mulInt c r0) := by
  intro c xi
  have h1 : RatQ.Equiv (RatQ.mulInt c xi) (RatQ.add (RatQ.ofInt (c * y0)) (RatQ.mulInt c r0)) :=
    RatQ.equiv_trans (RatQ.mulInt_add c (RatQ.ofInt y0) r0)
      (RatQ.add_congr (RatQ.mulInt_ofInt c y0) (RatQ.equiv_refl _))
  have hsub := RatQ.sub_eq_ofInt_of_eq_add_ofInt h1
  exact ⟨hsub, ⟨c * y0, hsub⟩⟩

/-- Exact multi-step Mahler tail identity:
    `3^m * r(0) = S_m(eps, 0) + 2^m * r(m)` in `ℚ`. -/
theorem mahler_tail_step_formula (r : Nat → RatQ) (eps : Nat → Int)
    (htail : IsTailRecurrence r eps) (m : Nat) :
    RatQ.Equiv (RatQ.mulInt ((3 : Int) ^ m) (r 0))
      (RatQ.add (RatQ.ofInt (periodSum eps 0 m)) (RatQ.mulInt ((2 : Int) ^ m) (r m))) := by
  induction m with
  | zero =>
    simp only [Int.pow_zero, periodSum, sumFin]
    exact RatQ.equiv_trans (RatQ.mulInt_one (r 0))
      (RatQ.equiv_trans (RatQ.equiv_symm (RatQ.zero_add (r 0)))
        (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.equiv_symm (RatQ.mulInt_one (r 0)))))
  | succ m ih =>
    -- `3^(m+1) * r 0 = 3 * (3^m * r 0)`
    have hpow3 : (3 : Int) ^ (m + 1) = 3 * (3 : Int) ^ m := by
      rw [Int.pow_succ, Int.mul_comm]
    have hpow2 : (2 : Int) ^ (m + 1) = (2 : Int) ^ m * 2 := Int.pow_succ 2 m
    have h1 : RatQ.Equiv (RatQ.mulInt ((3 : Int) ^ (m + 1)) (r 0))
        (RatQ.mulInt 3 (RatQ.mulInt ((3 : Int) ^ m) (r 0))) := by
      rw [hpow3]
      exact RatQ.equiv_symm (RatQ.mulInt_mulInt 3 ((3 : Int) ^ m) (r 0))
    have h2 : RatQ.Equiv (RatQ.mulInt 3 (RatQ.mulInt ((3 : Int) ^ m) (r 0)))
        (RatQ.add (RatQ.ofInt (3 * periodSum eps 0 m))
          (RatQ.mulInt ((2 : Int) ^ m) (RatQ.mulInt 3 (r m)))) := by
      apply RatQ.equiv_trans (RatQ.mulInt_congr 3 ih)
      apply RatQ.equiv_trans (RatQ.mulInt_add 3 _ _)
      apply RatQ.add_congr (RatQ.mulInt_ofInt 3 (periodSum eps 0 m))
      apply RatQ.equiv_trans (RatQ.mulInt_mulInt 3 ((2 : Int) ^ m) (r m))
      rw [Int.mul_comm 3 ((2 : Int) ^ m)]
      exact RatQ.equiv_symm (RatQ.mulInt_mulInt ((2 : Int) ^ m) 3 (r m))
    have h3 : RatQ.Equiv (RatQ.mulInt ((2 : Int) ^ m) (RatQ.mulInt 3 (r m)))
        (RatQ.add (RatQ.ofInt ((2 : Int) ^ m * eps m)) (RatQ.mulInt ((2 : Int) ^ (m + 1)) (r (m + 1)))) := by
      apply RatQ.equiv_trans (RatQ.mulInt_congr ((2 : Int) ^ m) (htail m))
      apply RatQ.equiv_trans (RatQ.mulInt_add ((2 : Int) ^ m) _ _)
      apply RatQ.add_congr (RatQ.mulInt_ofInt ((2 : Int) ^ m) (eps m))
      rw [hpow2]
      exact RatQ.mulInt_mulInt ((2 : Int) ^ m) 2 (r (m + 1))
    have h4 : RatQ.Equiv
        (RatQ.add (RatQ.ofInt (3 * periodSum eps 0 m))
          (RatQ.add (RatQ.ofInt ((2 : Int) ^ m * eps m)) (RatQ.mulInt ((2 : Int) ^ (m + 1)) (r (m + 1)))))
        (RatQ.add (RatQ.ofInt (periodSum eps 0 (m + 1))) (RatQ.mulInt ((2 : Int) ^ (m + 1)) (r (m + 1)))) := by
      apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_assoc _ _ _))
      apply RatQ.add_congr _ (RatQ.equiv_refl _)
      have hps : periodSum eps 0 (m + 1) = 3 * periodSum eps 0 m + (2 : Int) ^ m * eps m := by
        simpa using periodSum_succ eps 0 m
      rw [hps]
      exact RatQ.add_ofInt _ _
    exact RatQ.equiv_trans h1
      (RatQ.equiv_trans h2
        (RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) h3) h4))

/-- **Theorem 2b (`mahler_fractional_identity`)**:
    For any Mahler tail orbit `3 * r(n) = eps(n) + 2 * r(n+1)`:
    `3^m * r(0) - 2^m * r(m) = S_m(eps, 0) ∈ ℤ`, hence `3^m * r(0) ≡ 2^m * r(m) (mod 1)`. -/
theorem mahler_fractional_identity (r : Nat → RatQ) (eps : Nat → Int)
    (htail : IsTailRecurrence r eps) (m : Nat) :
    RatQ.Equiv (RatQ.sub (RatQ.mulInt ((3 : Int) ^ m) (r 0)) (RatQ.mulInt ((2 : Int) ^ m) (r m)))
      (RatQ.ofInt (periodSum eps 0 m)) ∧
    RatQ.EquivMod1 (RatQ.mulInt ((3 : Int) ^ m) (r 0)) (RatQ.mulInt ((2 : Int) ^ m) (r m)) := by
  have h := RatQ.sub_eq_ofInt_of_eq_add_ofInt (mahler_tail_step_formula r eps htail m)
  exact ⟨h, ⟨periodSum eps 0 m, h⟩⟩

/-- **Theorem 2c (`semigroup_cone_orbit_reduction`)**:
    For any integer `y0 ∈ ℤ`, any Mahler tail orbit `3 * r(n) = eps(n) + 2 * r(n+1)`,
    and any `a, b ∈ ℕ`, letting `ξ = y0 + r(0)`:
    `2^a * 3^b * ξ - 2^(a+b) * r(b) = 2^a * (3^b * y0 + S_b(eps, 0)) ∈ ℤ`,
    hence `2^a * 3^b * ξ ≡ 2^(a+b) * r(b) (mod 1)`. -/
theorem semigroup_cone_orbit_reduction (y0 : Int) (r : Nat → RatQ) (eps : Nat → Int)
    (htail : IsTailRecurrence r eps) (a b : Nat) :
    let xi : RatQ := RatQ.add (RatQ.ofInt y0) (r 0)
    RatQ.Equiv
      (RatQ.sub (RatQ.mulInt ((2 : Int) ^ a * (3 : Int) ^ b) xi)
        (RatQ.mulInt ((2 : Int) ^ (a + b)) (r b)))
      (RatQ.ofInt ((2 : Int) ^ a * ((3 : Int) ^ b * y0 + periodSum eps 0 b))) ∧
    RatQ.EquivMod1
      (RatQ.mulInt ((2 : Int) ^ a * (3 : Int) ^ b) xi)
      (RatQ.mulInt ((2 : Int) ^ (a + b)) (r b)) := by
  intro xi
  -- `2^a * 3^b * (y0 + r 0) = 2^a * 3^b * y0 + 2^a * (3^b * r 0)`
  have h1 : RatQ.Equiv (RatQ.mulInt ((2 : Int) ^ a * (3 : Int) ^ b) xi)
      (RatQ.add (RatQ.ofInt ((2 : Int) ^ a * (3 : Int) ^ b * y0))
        (RatQ.mulInt ((2 : Int) ^ a) (RatQ.mulInt ((3 : Int) ^ b) (r 0)))) := by
    apply RatQ.equiv_trans (RatQ.mulInt_add ((2 : Int) ^ a * (3 : Int) ^ b) (RatQ.ofInt y0) (r 0))
    apply RatQ.add_congr (RatQ.mulInt_ofInt _ y0)
    exact RatQ.equiv_symm (RatQ.mulInt_mulInt ((2 : Int) ^ a) ((3 : Int) ^ b) (r 0))
  -- `2^a * (3^b * r 0) = 2^a * S_b(eps, 0) + 2^(a+b) * r b`
  have h2 : RatQ.Equiv (RatQ.mulInt ((2 : Int) ^ a) (RatQ.mulInt ((3 : Int) ^ b) (r 0)))
      (RatQ.add (RatQ.ofInt ((2 : Int) ^ a * periodSum eps 0 b))
        (RatQ.mulInt ((2 : Int) ^ (a + b)) (r b))) := by
    apply RatQ.equiv_trans (RatQ.mulInt_congr ((2 : Int) ^ a) (mahler_tail_step_formula r eps htail b))
    apply RatQ.equiv_trans (RatQ.mulInt_add ((2 : Int) ^ a) _ _)
    apply RatQ.add_congr (RatQ.mulInt_ofInt ((2 : Int) ^ a) (periodSum eps 0 b))
    rw [pow_add_int 2 a b]
    exact RatQ.mulInt_mulInt ((2 : Int) ^ a) ((2 : Int) ^ b) (r b)
  -- Combine both integer parts
  have h3 : RatQ.Equiv (RatQ.mulInt ((2 : Int) ^ a * (3 : Int) ^ b) xi)
      (RatQ.add (RatQ.ofInt ((2 : Int) ^ a * ((3 : Int) ^ b * y0 + periodSum eps 0 b)))
        (RatQ.mulInt ((2 : Int) ^ (a + b)) (r b))) := by
    apply RatQ.equiv_trans h1
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) h2)
    apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_assoc _ _ _))
    apply RatQ.add_congr _ (RatQ.equiv_refl _)
    have hint : (2 : Int) ^ a * (3 : Int) ^ b * y0 + (2 : Int) ^ a * periodSum eps 0 b =
        (2 : Int) ^ a * ((3 : Int) ^ b * y0 + periodSum eps 0 b) := by
      rw [Int.mul_add, Int.mul_assoc]
    rw [← hint]
    exact RatQ.add_ofInt _ _
  have hsub := RatQ.sub_eq_ofInt_of_eq_add_ofInt h3
  exact ⟨hsub, ⟨(2 : Int) ^ a * ((3 : Int) ^ b * y0 + periodSum eps 0 b), hsub⟩⟩

/-- **Theorem 2d (`semigroup_cone_orbit_reduction_exact_yb`)**:
    When coupled with an integer `3/2`-orbit `y` (`2 * y(n+1) = 3 * y(n) + eps(n)`),
    the exact integer difference `2^a * 3^b * (y 0 + r 0) - 2^(a+b) * r(b)` equals
    `2^(a+b) * y(b) ∈ ℤ`. -/
theorem semigroup_cone_orbit_reduction_exact_yb (y eps : Nat → Int) (r : Nat → RatQ)
    (horb : IsOrbit y eps) (htail : IsTailRecurrence r eps) (a b : Nat) :
    let xi : RatQ := RatQ.add (RatQ.ofInt (y 0)) (r 0)
    RatQ.Equiv
      (RatQ.sub (RatQ.mulInt ((2 : Int) ^ a * (3 : Int) ^ b) xi)
        (RatQ.mulInt ((2 : Int) ^ (a + b)) (r b)))
      (RatQ.ofInt ((2 : Int) ^ (a + b) * y b)) ∧
    RatQ.EquivMod1
      (RatQ.mulInt ((2 : Int) ^ a * (3 : Int) ^ b) xi)
      (RatQ.mulInt ((2 : Int) ^ (a + b)) (r b)) := by
  have hbase := semigroup_cone_orbit_reduction (y 0) r eps htail a b
  have horb_b := orbit_step_formula y eps horb 0 b
  simp only [Nat.zero_add] at horb_b
  have heq : (2 : Int) ^ a * ((3 : Int) ^ b * y 0 + periodSum eps 0 b) =
      (2 : Int) ^ (a + b) * y b := by
    rw [← horb_b, pow_add_int 2 a b, Int.mul_assoc]
  rw [heq] at hbase
  exact hbase

/-! ## Section 5: Theorem 3 — Exact `T_3 ⊆ T_2` Invariance Law (`S3-10`) -/

/-- **Theorem 3a (`T3_subset_T2_step`)**:
    From `3 * r0 = eps0 + 2 * r1` (`eps0 ∈ ℤ`, in particular `eps0 ∈ {0, 1}`),
    `3 * r0 - 2 * r1 = eps0 ∈ ℤ`, hence `3 * r0 ≡ 2 * r1 (mod 1)`
    (showing `T_3(R) ⊆ T_2(R)` on `ℝ/ℤ`). -/
theorem T3_subset_T2_step (r0 r1 : RatQ) (eps0 : Int)
    (hstep : RatQ.Equiv (RatQ.mulInt 3 r0) (RatQ.add (RatQ.ofInt eps0) (RatQ.mulInt 2 r1))) :
    RatQ.Equiv (RatQ.sub (RatQ.mulInt 3 r0) (RatQ.mulInt 2 r1)) (RatQ.ofInt eps0) ∧
    RatQ.EquivMod1 (RatQ.mulInt 3 r0) (RatQ.mulInt 2 r1) := by
  have hsub := RatQ.sub_eq_ofInt_of_eq_add_ofInt hstep
  exact ⟨hsub, ⟨eps0, hsub⟩⟩

/-- **Theorem 3b (`T3_Ek_subset_Ek_succ`)**:
    Iterated slice invariance `T_3(E_k) ⊆ E_{k+1}` on `ℝ/ℤ`:
    from `3 * r0 = eps0 + 2 * r1`, for every `k ∈ ℕ`:
    `3 * (2^k * r0) - 2^(k+1) * r1 = 2^k * eps0 ∈ ℤ`. -/
theorem T3_Ek_subset_Ek_succ (r0 r1 : RatQ) (eps0 : Int) (k : Nat)
    (hstep : RatQ.Equiv (RatQ.mulInt 3 r0) (RatQ.add (RatQ.ofInt eps0) (RatQ.mulInt 2 r1))) :
    RatQ.Equiv
      (RatQ.sub (RatQ.mulInt 3 (RatQ.mulInt ((2 : Int) ^ k) r0))
        (RatQ.mulInt ((2 : Int) ^ (k + 1)) r1))
      (RatQ.ofInt ((2 : Int) ^ k * eps0)) ∧
    RatQ.EquivMod1
      (RatQ.mulInt 3 (RatQ.mulInt ((2 : Int) ^ k) r0))
      (RatQ.mulInt ((2 : Int) ^ (k + 1)) r1) := by
  have h1 : RatQ.Equiv (RatQ.mulInt 3 (RatQ.mulInt ((2 : Int) ^ k) r0))
      (RatQ.mulInt ((2 : Int) ^ k) (RatQ.mulInt 3 r0)) := by
    apply RatQ.equiv_trans (RatQ.mulInt_mulInt 3 ((2 : Int) ^ k) r0)
    rw [Int.mul_comm 3 ((2 : Int) ^ k)]
    exact RatQ.equiv_symm (RatQ.mulInt_mulInt ((2 : Int) ^ k) 3 r0)
  have h2 : RatQ.Equiv (RatQ.mulInt ((2 : Int) ^ k) (RatQ.mulInt 3 r0))
      (RatQ.add (RatQ.ofInt ((2 : Int) ^ k * eps0)) (RatQ.mulInt ((2 : Int) ^ (k + 1)) r1)) := by
    apply RatQ.equiv_trans (RatQ.mulInt_congr ((2 : Int) ^ k) hstep)
    apply RatQ.equiv_trans (RatQ.mulInt_add ((2 : Int) ^ k) _ _)
    apply RatQ.add_congr (RatQ.mulInt_ofInt ((2 : Int) ^ k) eps0)
    rw [Int.pow_succ 2 k]
    exact RatQ.mulInt_mulInt ((2 : Int) ^ k) 2 r1
  have hsub := RatQ.sub_eq_ofInt_of_eq_add_ofInt (RatQ.equiv_trans h1 h2)
  exact ⟨hsub, ⟨(2 : Int) ^ k * eps0, hsub⟩⟩

/-! ## Section 6: Theorem 4 — 2-Adic Unit Rotation Non-Invariance (`S3-9`) -/

/-- **Theorem 4a (`three_pow_odd`)**:
    `3^L` is odd for all `L ∈ ℕ`: `3^L % 2 = 1` and `¬ (2 ∣ 3^L)`. -/
theorem three_pow_odd (L : Nat) :
    (3 : Int) ^ L % 2 = 1 ∧ ¬ ((2 : Int) ∣ (3 : Int) ^ L) := by
  have hmod : (3 : Int) ^ L % 2 = 1 := by
    induction L with
    | zero => decide
    | succ L ih =>
      rw [Int.pow_succ, Int.mul_emod, ih]
      decide
  refine ⟨hmod, ?_⟩
  intro hdvd
  rcases hdvd with ⟨k, hk⟩
  omega

/-- **Theorem 4b (`three_pow_mod_eight`)**:
    Exact residue of `3^L mod 8` by parity of `L`:
    `3^(2k) ≡ 1 (mod 8)` and `3^(2k+1) ≡ 3 (mod 8)`. -/
theorem three_pow_even_mod_eight (k : Nat) : (3 : Int) ^ (2 * k) % 8 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hexp, pow_add_int 3 (2 * k) 2, Int.mul_emod, ih]
    decide

theorem three_pow_odd_mod_eight (k : Nat) : (3 : Int) ^ (2 * k + 1) % 8 = 3 := by
  rw [Int.pow_succ, Int.mul_emod, three_pow_even_mod_eight k]
  decide

/-- **Theorem 4c (`three_pow_odd_ne_one_mod_eight`)**:
    For every odd `L` (`L % 2 = 1`), `3^L ≡ 3 (mod 8)`, so `3^L ≢ 1 (mod 8)`
    and `¬ (8 ∣ 3^L - 1)` — proving non-trivial 2-adic unit rotation. -/
theorem three_pow_odd_ne_one_mod_eight (L : Nat) (hodd : L % 2 = 1) :
    (3 : Int) ^ L % 8 = 3 ∧
    (3 : Int) ^ L % 8 ≠ 1 ∧
    ¬ ((8 : Int) ∣ ((3 : Int) ^ L - 1)) := by
  have hL : L = 2 * (L / 2) + 1 := by omega
  have h3 : (3 : Int) ^ L % 8 = 3 := by
    rw [hL]
    exact three_pow_odd_mod_eight (L / 2)
  refine ⟨h3, by omega, ?_⟩
  intro hdvd
  rcases hdvd with ⟨q, hq⟩
  omega

/-- **Theorem 4d (`gm27_block_rotations_mod_eight`)**:
    Exact 2-adic unit rotation obstructions for the `gm27` blocks `A` (`L = 7`) and `B` (`L = 9`):
    `3^7 ≡ 3 (mod 8)` (`≢ 1`) and `3^9 ≡ 3 (mod 8)` (`≢ 1`), blocking naive `×2`-invariance
    of `K_{gm27}^{(2)} ⊂ ℤ_2`. -/
theorem gm27_block_rotations_mod_eight :
    ((3 : Int) ^ 7 % 8 = 3 ∧ (3 : Int) ^ 7 % 8 ≠ 1) ∧
    ((3 : Int) ^ 9 % 8 = 3 ∧ (3 : Int) ^ 9 % 8 ≠ 1) := by
  have h7 := three_pow_odd_ne_one_mod_eight 7 (by decide)
  have h9 := three_pow_odd_ne_one_mod_eight 9 (by decide)
  exact ⟨⟨h7.1, h7.2.1⟩, ⟨h9.1, h9.2.1⟩⟩

/-- **Theorem 4e (`three_pow_subgroup_mod_eight`)**:
    For all `L ∈ ℕ`, `3^L % 8 ∈ {1, 3}` (exact index-2 subgroup of `(ℤ/8ℤ)^×`). -/
theorem three_pow_subgroup_mod_eight (L : Nat) :
    (3 : Int) ^ L % 8 = 1 ∨ (3 : Int) ^ L % 8 = 3 := by
  by_cases h : L % 2 = 0
  · left
    have hL : L = 2 * (L / 2) := by omega
    rw [hL]
    exact three_pow_even_mod_eight (L / 2)
  · right
    have hL : L = 2 * (L / 2) + 1 := by omega
    rw [hL]
    exact three_pow_odd_mod_eight (L / 2)

end Arch4253RankOneObstruction

#print axioms Arch4253RankOneObstruction.maximal_Z_preserving_torus_tree
#print axioms Arch4253RankOneObstruction.maximal_Z_preserving_torus_star
#print axioms Arch4253RankOneObstruction.torus_lyapunov_collinearity
#print axioms Arch4253RankOneObstruction.sl3_maximal_torus_param
#print axioms Arch4253RankOneObstruction.sl3_maximal_torus_surjective
#print axioms Arch4253RankOneObstruction.semigroup_cone_integer_shift_invariance
#print axioms Arch4253RankOneObstruction.mahler_tail_step_formula
#print axioms Arch4253RankOneObstruction.mahler_fractional_identity
#print axioms Arch4253RankOneObstruction.semigroup_cone_orbit_reduction
#print axioms Arch4253RankOneObstruction.semigroup_cone_orbit_reduction_exact_yb
#print axioms Arch4253RankOneObstruction.T3_subset_T2_step
#print axioms Arch4253RankOneObstruction.T3_Ek_subset_Ek_succ
#print axioms Arch4253RankOneObstruction.three_pow_odd
#print axioms Arch4253RankOneObstruction.three_pow_even_mod_eight
#print axioms Arch4253RankOneObstruction.three_pow_odd_mod_eight
#print axioms Arch4253RankOneObstruction.three_pow_odd_ne_one_mod_eight
#print axioms Arch4253RankOneObstruction.gm27_block_rotations_mod_eight
#print axioms Arch4253RankOneObstruction.three_pow_subgroup_mod_eight
