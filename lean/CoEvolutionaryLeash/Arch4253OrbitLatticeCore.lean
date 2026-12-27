/-
  Arch 4253-3 (Z7-3): Pure Lean 4.37.0-rc1 Kernel Formalization
  Exact Algebraic Core of the Orbit-Lattice Spectral Gap (Wave 1 L1-L10):
    1. Exact 1-Step Sublattice-Lift Isomorphism (L1 Thm L1.1 & L7 Thm L7-1)
    2. Exact Non-Collinear Universal Floor & Basis Representation (L2 Thm L2-0)
    3. Exact Rank-2 Multi-Shift Collapse (L3 Thm L3-1a)
    4. Exact q^L-Preserving d = 2 Coupling & Taylor-Orbit Decomposition (L4-1, L4-2, L4-3)
    5. Exact Lagrange-Orbit Binary Quadratic Form Identity & Mod-5 Obstruction (L8 Thm L8-1b)
    6. Exact Adversarial Counterexample Witnesses (L5 ADV-1 & ADV-6)

  Zero external dependencies (pure Lean 4 Init only), zero sorry, zero admit,
  zero native_decide, zero custom axiom, standard axioms only.
-/

namespace Arch4253OrbitLatticeCore

/-! ## Section 0: Elementary Integer Arithmetic, Absolute Value & Coprimality Helpers -/

def absInt (x : Int) : Int :=
  if 0 ≤ x then x else -x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  unfold absInt
  split <;> omega

theorem absInt_eq_of_nonneg {x : Int} (hx : 0 ≤ x) : absInt x = x := by
  unfold absInt
  simp [hx]

theorem absInt_neg (x : Int) : absInt (-x) = absInt x := by
  unfold absInt
  split <;> split <;> omega

theorem absInt_le_iff (x B : Int) : absInt x ≤ B ↔ -B ≤ x ∧ x ≤ B := by
  unfold absInt
  split <;> omega

theorem absInt_add_le (x y : Int) : absInt (x + y) ≤ absInt x + absInt y := by
  unfold absInt
  split <;> split <;> split <;> omega

theorem absInt_sub_le (x y : Int) : absInt (x - y) ≤ absInt x + absInt y := by
  unfold absInt
  split <;> split <;> split <;> omega

theorem absInt_mul (x y : Int) : absInt (x * y) = absInt x * absInt y := by
  unfold absInt
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := Int.mul_nonneg hx hy
    simp [hx, hy, hxy]
  · have hy' : 0 ≤ -y := by omega
    have hxy' : x * y ≤ 0 := by
      have h1 := Int.mul_nonneg hx hy'
      rw [Int.mul_neg] at h1
      omega
    by_cases h0 : x * y = 0
    · have : x = 0 := by
        rcases Int.mul_eq_zero.mp h0 with rfl | rfl
        · rfl
        · omega
      subst this; simp [hy]
    · have hnot : ¬ (0 ≤ x * y) := by omega
      simp only [hx, hy, hnot, ↓reduceIte]
      rw [Int.mul_neg]
  · have hx' : 0 ≤ -x := by omega
    have hxy' : x * y ≤ 0 := by
      have h1 := Int.mul_nonneg hx' hy
      rw [Int.neg_mul] at h1
      omega
    by_cases h0 : x * y = 0
    · have : y = 0 := by
        rcases Int.mul_eq_zero.mp h0 with rfl | rfl
        · omega
        · rfl
      subst this; simp [hx]
    · have hnot : ¬ (0 ≤ x * y) := by omega
      simp only [hx, hy, hnot, ↓reduceIte]
      rw [Int.neg_mul]
  · have hx' : 0 ≤ -x := by omega
    have hy' : 0 ≤ -y := by omega
    have hxy : 0 ≤ x * y := by
      have := Int.mul_nonneg hx' hy'
      rw [Int.neg_mul_neg] at this
      exact this
    simp only [hx, hy, hxy, ↓reduceIte]
    rw [Int.neg_mul_neg]

theorem absInt_ge_one_of_ne_zero {x : Int} (hx : x ≠ 0) : 1 ≤ absInt x := by
  unfold absInt
  split <;> omega

theorem absInt_le_of_dvd {a b : Int} (hb : b ≠ 0) (hdvd : a ∣ b) : absInt a ≤ absInt b := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : k ≠ 0 := by
    intro hk0
    subst hk0
    simp at hb
  have hk1 : 1 ≤ absInt k := absInt_ge_one_of_ne_zero hk
  have ha0 : 0 ≤ absInt a := absInt_nonneg a
  rw [absInt_mul]
  have h1 : absInt a * 1 ≤ absInt a * absInt k := Int.mul_le_mul_of_nonneg_left hk1 ha0
  omega

theorem pow_add_int (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem pow_mul_int (a : Int) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, pow_add_int, Int.pow_succ, ih]

theorem pow_two_mul_int (a : Int) (n : Nat) : a ^ (2 * n) = (a ^ n) ^ 2 := by
  rw [Nat.mul_comm, pow_mul_int]

theorem pow_ne_zero_of_ne_zero {a : Int} (ha : a ≠ 0) (n : Nat) : a ^ n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ]
    intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact ih h1
    · exact ha h2

theorem pow_pos_of_pos {a : Int} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih ha

theorem int_mul_left_cancel_of_ne_zero {a b c : Int} (ha : a ≠ 0) (h : a * b = a * c) :
    b = c := by
  have hsub : a * (b - c) = 0 := by
    rw [Int.mul_sub]
    omega
  rcases Int.mul_eq_zero.mp hsub with h1 | h2
  · exact absurd h1 ha
  · omega

theorem nat_gcd_pow_left {a b : Nat} (h : Nat.gcd a b = 1) (n : Nat) :
    Nat.gcd (a ^ n) b = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_left ih h

theorem nat_gcd_pow_right {a b : Nat} (h : Nat.gcd a b = 1) (n : Nat) :
    Nat.gcd a (b ^ n) = 1 := by
  rw [Nat.gcd_comm]
  rw [Nat.gcd_comm] at h
  exact nat_gcd_pow_left h n

theorem int_gcd_pow_pow {p q : Int} (h : Int.gcd p q = 1) (m n : Nat) :
    Int.gcd (p ^ m) (q ^ n) = 1 := by
  unfold Int.gcd at h ⊢
  rw [Int.natAbs_pow, Int.natAbs_pow]
  exact nat_gcd_pow_right (nat_gcd_pow_left h m) n

theorem int_gcd_comm (a b : Int) : Int.gcd a b = Int.gcd b a := by
  unfold Int.gcd
  exact Nat.gcd_comm _ _

theorem int_dvd_of_dvd_mul_left_of_gcd_one {a b c : Int}
    (hg : Int.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  have hnat : a.natAbs ∣ (b * c).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
  rw [Int.natAbs_mul] at hnat
  have hcop : Nat.Coprime a.natAbs b.natAbs := hg
  have hc : a.natAbs ∣ c.natAbs := Nat.Coprime.dvd_of_dvd_mul_left hcop hnat
  exact Int.natAbs_dvd_natAbs.mp hc

theorem int_dvd_of_dvd_mul_right_of_gcd_one {a b c : Int}
    (hg : Int.gcd a c = 1) (hdvd : a ∣ b * c) : a ∣ b := by
  rw [Int.mul_comm] at hdvd
  exact int_dvd_of_dvd_mul_left_of_gcd_one hg hdvd


/-! ## Section 1: Exact 1-Step Sublattice-Lift Isomorphism (L1 Thm L1.1 & L7 Thm L7-1) -/

/-- Membership in the depth-`L` orbit lattice `Λ_orb(p, q, A, L)`:
    `q^L * y - p^L * x - A * z = 0`. -/
def InOrbitLattice (p q A : Int) (L : Nat) (x y z : Int) : Prop :=
  q ^ L * y - p ^ L * x - A * z = 0

/-- Membership in the index-`q` lift sublattice `Λ_orb^(q)(p, q, A, L; eps)`:
    `(x, y, z) ∈ Λ_orb(L)` and `q ∣ (p * y + eps * z)`. -/
def InLiftSublattice (p q A : Int) (L : Nat) (eps x y z : Int) : Prop :=
  InOrbitLattice p q A L x y z ∧ q ∣ (p * y + eps * z)

/-- **Pillar 1a (`L1 Thm L1.1` / `L7 Thm L7-1` Forward Map):**
    Under `A_next = p * A + q^L * eps`, any lifted point `(x, y', z)` with
    `q * y' = p * y + eps * z` from the lift sublattice lies in `Λ_orb(L + 1)`. -/
theorem lift_sublattice_maps_to_next
    (p q A : Int) (L : Nat) (eps x y y' z : Int)
    (hsub : InLiftSublattice p q A L eps x y z)
    (_hq : q ≠ 0)
    (hy' : q * y' = p * y + eps * z) :
    InOrbitLattice p q (p * A + q ^ L * eps) (L + 1) x y' z := by
  unfold InOrbitLattice
  have horb : q ^ L * y - p ^ L * x - A * z = 0 := hsub.1
  calc
    q ^ (L + 1) * y' - p ^ (L + 1) * x - (p * A + q ^ L * eps) * z
      = q ^ L * (q * y') - p * (p ^ L * x) - p * (A * z) - q ^ L * (eps * z) := by
          rw [Int.pow_succ, Int.pow_succ]
          grind
    _ = q ^ L * (p * y + eps * z) - p * (p ^ L * x) - p * (A * z) - q ^ L * (eps * z) := by
          rw [hy']
    _ = p * (q ^ L * y - p ^ L * x - A * z) := by
          grind
    _ = p * 0 := by rw [horb]
    _ = 0 := by simp

/-- Existence and uniqueness of the forward lift coordinate `y'` for every point in
    `InLiftSublattice` when `q ≠ 0`. -/
theorem lift_sublattice_forward_exists_unique
    (p q A : Int) (L : Nat) (eps x y z : Int)
    (hsub : InLiftSublattice p q A L eps x y z)
    (hq : q ≠ 0) :
    ∃ y' : Int,
      (q * y' = p * y + eps * z ∧
        InOrbitLattice p q (p * A + q ^ L * eps) (L + 1) x y' z) ∧
      ∀ y'' : Int,
        (q * y'' = p * y + eps * z ∧
          InOrbitLattice p q (p * A + q ^ L * eps) (L + 1) x y'' z) →
        y'' = y' := by
  rcases hsub.2 with ⟨y', hy'⟩
  refine ⟨y', ⟨hy'.symm, lift_sublattice_maps_to_next p q A L eps x y y' z hsub hq hy'.symm⟩, ?_⟩
  intro y'' hy''
  exact int_mul_left_cancel_of_ne_zero hq (hy''.1.trans hy')

/-- **Pillar 1b (`L1 Thm L1.1` / `L7 Thm L7-1` Inverse Map):**
    Conversely, if `(x, y', z) ∈ Λ_orb(L + 1)` with `A_next = p * A + q^L * eps`,
    `p ≠ 0`, and `p * y = q * y' - eps * z`, then `(x, y, z)` lies in the lift
    sublattice `InLiftSublattice p q A L eps`. -/
theorem lift_sublattice_inverse_unique
    (p q A : Int) (L : Nat) (eps x y y' z : Int)
    (hnext : InOrbitLattice p q (p * A + q ^ L * eps) (L + 1) x y' z)
    (hp : p ≠ 0)
    (hy : p * y = q * y' - eps * z) :
    InLiftSublattice p q A L eps x y z := by
  refine ⟨?_, ?_⟩
  · unfold InOrbitLattice at hnext ⊢
    have hmul : p * (q ^ L * y - p ^ L * x - A * z) = 0 := by
      calc
        p * (q ^ L * y - p ^ L * x - A * z)
          = q ^ L * (p * y) - p ^ (L + 1) * x - p * A * z := by
              rw [Int.pow_succ]
              grind
        _ = q ^ L * (q * y' - eps * z) - p ^ (L + 1) * x - p * A * z := by
              rw [hy]
        _ = q ^ (L + 1) * y' - p ^ (L + 1) * x - (p * A + q ^ L * eps) * z := by
              rw [Int.pow_succ]
              grind
        _ = 0 := hnext
    rcases Int.mul_eq_zero.mp hmul with h1 | h2
    · exact absurd h1 hp
    · exact h2
  · refine ⟨y', ?_⟩
    omega

/-- Under `Int.gcd p q = 1` and `p ≠ 0`, every point `(x, y', z) ∈ Λ_orb(L + 1)` has a
    unique preimage `(x, y, z) ∈ Λ_orb^(q)(L; eps)`, completing the exact bijective
    isomorphism `Φ_L : Λ_orb^(q)(L; eps) ≃ Λ_orb(L + 1)`. -/
theorem lift_sublattice_inverse_exists_unique
    (p q A : Int) (L : Nat) (eps x y' z : Int)
    (hnext : InOrbitLattice p q (p * A + q ^ L * eps) (L + 1) x y' z)
    (hp : p ≠ 0)
    (hcop : Int.gcd p q = 1) :
    ∃ y : Int,
      (p * y = q * y' - eps * z ∧ InLiftSublattice p q A L eps x y z) ∧
      ∀ y2 : Int,
        (p * y2 = q * y' - eps * z ∧ InLiftSublattice p q A L eps x y2 z) →
        y2 = y := by
  have hdvd_mul : p ∣ q ^ L * (q * y' - eps * z) := by
    refine ⟨p ^ L * x + A * z, ?_⟩
    unfold InOrbitLattice at hnext
    rw [Int.pow_succ, Int.pow_succ] at hnext
    grind
  have hg : Int.gcd p (q ^ L) = 1 := by
    have h1 := int_gcd_pow_pow hcop 1 L
    rw [Int.pow_one] at h1
    exact h1
  have hdvd : p ∣ (q * y' - eps * z) :=
    int_dvd_of_dvd_mul_left_of_gcd_one hg hdvd_mul
  rcases hdvd with ⟨y, hy⟩
  refine ⟨y, ⟨hy.symm, lift_sublattice_inverse_unique p q A L eps x y y' z hnext hp hy.symm⟩, ?_⟩
  intro y2 hy2
  exact int_mul_left_cancel_of_ne_zero hp (hy2.1.trans hy)


/-! ## Section 2: Exact Non-Collinear Universal Floor & Basis Representation (L2 Thm L2-0) -/

/-- Exact difference identity relative to an anchor vector `(y0, yL, 1) ∈ Λ_orb(L)`. -/
theorem orbit_lattice_diff_identity
    (p q A : Int) (L : Nat) (y0 yL x y z : Int)
    (h0 : InOrbitLattice p q A L y0 yL 1)
    (hv : InOrbitLattice p q A L x y z) :
    q ^ L * (y - yL * z) = p ^ L * (x - y0 * z) := by
  unfold InOrbitLattice at h0 hv
  grind

/-- Divisibility consequence of the difference identity: `q^L ∣ p^L * (x - y0 * z)`. -/
theorem orbit_lattice_qpow_dvd_mul
    (p q A : Int) (L : Nat) (y0 yL x y z : Int)
    (h0 : InOrbitLattice p q A L y0 yL 1)
    (hv : InOrbitLattice p q A L x y z) :
    q ^ L ∣ p ^ L * (x - y0 * z) := by
  refine ⟨y - yL * z, ?_⟩
  exact (orbit_lattice_diff_identity p q A L y0 yL x y z h0 hv).symm

/-- **Pillar 2a (`L2 Thm L2-0` Basis Representation):**
    Given an anchor `(y0, yL, 1) ∈ Λ_orb(L)` and coprime `(p, q)` with `q ≠ 0`,
    every `(x, y, z) ∈ Λ_orb(L)` admits an integer parameter `m` such that
    `x - y0 * z = m * q^L` and `y - yL * z = m * p^L`. -/
theorem orbit_lattice_collinear_decomp
    (p q A : Int) (L : Nat) (y0 yL x y z : Int)
    (h0 : InOrbitLattice p q A L y0 yL 1)
    (hv : InOrbitLattice p q A L x y z)
    (hq : q ≠ 0)
    (hcop : Int.gcd p q = 1) :
    ∃ m : Int, x - y0 * z = m * q ^ L ∧ y - yL * z = m * p ^ L := by
  have hdiff := orbit_lattice_diff_identity p q A L y0 yL x y z h0 hv
  have hdvd_mul : q ^ L ∣ p ^ L * (x - y0 * z) := ⟨y - yL * z, hdiff.symm⟩
  have hg : Int.gcd (q ^ L) (p ^ L) = 1 :=
    int_gcd_pow_pow (by rw [int_gcd_comm]; exact hcop) L L
  have hdvd : q ^ L ∣ (x - y0 * z) :=
    int_dvd_of_dvd_mul_left_of_gcd_one hg hdvd_mul
  rcases hdvd with ⟨m, hm⟩
  refine ⟨m, ?_, ?_⟩
  · rw [hm, Int.mul_comm]
  · have hqL : q ^ L ≠ 0 := pow_ne_zero_of_ne_zero hq L
    have heq : q ^ L * (y - yL * z) = q ^ L * (m * p ^ L) := by
      rw [hdiff, hm]
      grind
    exact int_mul_left_cancel_of_ne_zero hqL heq

/-- **Pillar 2b (`L2 Thm L2-0` Non-Collinear Universal Floor):**
    For any non-collinear lattice vector (`m ≠ 0`) with `y - yL * z = m * p^L`,
    `0 ≤ yL`, and `|y| ≤ B`, `|z| ≤ B`, we have `|p^L| ≤ (1 + yL) * B`, i.e.,
    `‖w‖_∞ ≥ |p^L| / (1 + yL)`. -/
theorem non_collinear_universal_floor
    (p q : Int) (L : Nat) (y0 yL x y z m B : Int)
    (hm : m ≠ 0)
    (_hx : x - y0 * z = m * q ^ L)
    (hy : y - yL * z = m * p ^ L)
    (hyL : 0 ≤ yL)
    (hBy : absInt y ≤ B)
    (hBz : absInt z ≤ B) :
    absInt (p ^ L) ≤ (1 + yL) * B := by
  have hm1 : 1 ≤ absInt m := absInt_ge_one_of_ne_zero hm
  have hp0 : 0 ≤ absInt (p ^ L) := absInt_nonneg (p ^ L)
  have h1 : absInt (p ^ L) ≤ absInt (m * p ^ L) := by
    rw [absInt_mul]
    have := Int.mul_le_mul_of_nonneg_right hm1 hp0
    omega
  have h2 : absInt (m * p ^ L) ≤ absInt y + yL * absInt z := by
    rw [← hy]
    have htri := absInt_sub_le y (yL * z)
    rw [absInt_mul, absInt_eq_of_nonneg hyL] at htri
    exact htri
  have h3 : yL * absInt z ≤ yL * B := Int.mul_le_mul_of_nonneg_left hBz hyL
  have h4 : (1 + yL) * B = B + yL * B := by grind
  omega


/-! ## Section 3: Exact Rank-2 Multi-Shift Collapse (L3 Thm L3-1a) -/

/-- Under `A_L = p^(L - K) * A_K + q^K * A_tail` (`K ≤ L`) and coprime `(p, q)`,
    membership in `Λ_orb(L)` automatically implies `q^K ∣ (p^K * x + A_K * z)`. -/
theorem multishift_divisibility_automatic
    (p q A_K A_tail A_L : Int) (K L : Nat) (x yL z : Int)
    (hKL : K ≤ L)
    (hA : A_L = p ^ (L - K) * A_K + q ^ K * A_tail)
    (horb : InOrbitLattice p q A_L L x yL z)
    (hcop : Int.gcd p q = 1) :
    q ^ K ∣ (p ^ K * x + A_K * z) := by
  have hsplit : K + (L - K) = L := Nat.add_sub_of_le hKL
  have hqsplit : q ^ L = q ^ K * q ^ (L - K) := by
    rw [← pow_add_int, hsplit]
  have hpsplit : p ^ L = p ^ K * p ^ (L - K) := by
    rw [← pow_add_int, hsplit]
  have hdvd_mul : q ^ K ∣ p ^ (L - K) * (p ^ K * x + A_K * z) := by
    refine ⟨q ^ (L - K) * yL - A_tail * z, ?_⟩
    unfold InOrbitLattice at horb
    rw [hqsplit, hpsplit, hA] at horb
    grind
  have hg : Int.gcd (q ^ K) (p ^ (L - K)) = 1 :=
    int_gcd_pow_pow (by rw [int_gcd_comm]; exact hcop) K (L - K)
  exact int_dvd_of_dvd_mul_left_of_gcd_one hg hdvd_mul

/-- **Pillar 3a (`L3 Thm L3-1a` Rank-2 Multi-Shift Collapse, explicit divisibility form):**
    Given `q ≠ 0` and `q^K ∣ (p^K * x + A_K * z)`, there exists a unique intermediate
    coordinate `yK : Int` such that `(x, yK, z) ∈ Λ_orb(K)`. -/
theorem multishift_rank2_collapse
    (p q A_K A_tail A_L : Int) (K L : Nat) (x yL z : Int)
    (_hKL : K ≤ L)
    (_hA : A_L = p ^ (L - K) * A_K + q ^ K * A_tail)
    (hq : q ≠ 0)
    (_hp : p ≠ 0)
    (_horb : InOrbitLattice p q A_L L x yL z)
    (hdvd : q ^ K ∣ (p ^ K * x + A_K * z)) :
    ∃ yK : Int, InOrbitLattice p q A_K K x yK z ∧
      ∀ yK' : Int, InOrbitLattice p q A_K K x yK' z → yK' = yK := by
  rcases hdvd with ⟨yK, hyK⟩
  refine ⟨yK, ?_, ?_⟩
  · unfold InOrbitLattice
    omega
  · intro yK' hyK'
    unfold InOrbitLattice at hyK'
    have hqK : q ^ K ≠ 0 := pow_ne_zero_of_ne_zero hq K
    exact int_mul_left_cancel_of_ne_zero hqK (by omega)

/-- **Pillar 3b (`L3 Thm L3-1a` Coprime Automatic Form):**
    Combining `multishift_divisibility_automatic` and `multishift_rank2_collapse`,
    under `Int.gcd p q = 1` every intermediate coordinate `yK` (`K ≤ L`) is uniquely
    determined by `(x, yL, z) ∈ Λ_orb(L)`. -/
theorem multishift_rank2_collapse_of_coprime
    (p q A_K A_tail A_L : Int) (K L : Nat) (x yL z : Int)
    (hKL : K ≤ L)
    (hA : A_L = p ^ (L - K) * A_K + q ^ K * A_tail)
    (hq : q ≠ 0)
    (hp : p ≠ 0)
    (hcop : Int.gcd p q = 1)
    (horb : InOrbitLattice p q A_L L x yL z) :
    ∃ yK : Int, InOrbitLattice p q A_K K x yK z ∧
      ∀ yK' : Int, InOrbitLattice p q A_K K x yK' z → yK' = yK :=
  multishift_rank2_collapse p q A_K A_tail A_L K L x yL z hKL hA hq hp horb
    (multishift_divisibility_automatic p q A_K A_tail A_L K L x yL z hKL hA horb hcop)


/-! ## Section 4: Exact `q^L`-Preserving `d = 2` Coupling & Taylor-Orbit Decomposition (L4-1, L4-2, L4-3) -/

/-- Univariate quadratic polynomial `H(X) = c0 + c1 * X + c2 * X^2`. -/
def quadH (c0 c1 c2 X : Int) : Int :=
  c0 + c1 * X + c2 * X ^ 2

/-- Derivative `H'(X) = c1 + 2 * c2 * X`. -/
def quadH' (c1 c2 X : Int) : Int :=
  c1 + 2 * c2 * X

/-- Homogenized binary quadratic form `W(x, z) = c0 * z^2 + c1 * x * z + c2 * x^2`. -/
def quadW (c0 c1 c2 x z : Int) : Int :=
  c0 * z ^ 2 + c1 * x * z + c2 * x ^ 2

/-- **Pillar 4a (`L4-1` Taylor-Orbit Decomposition):**
    Whenever `x - y0 * z = sig * q^L`,
    `W(x, z) = z^2 * H(y0) + sig * q^L * z * (c1 + 2 * c2 * y0) + sig^2 * q^(2*L) * c2`. -/
theorem W_taylor_orbit_decomp
    (c0 c1 c2 q x y0 z sig : Int) (L : Nat)
    (hshift : x - y0 * z = sig * q ^ L) :
    quadW c0 c1 c2 x z =
      z ^ 2 * quadH c0 c1 c2 y0
      + sig * q ^ L * z * (c1 + 2 * c2 * y0)
      + sig ^ 2 * q ^ (2 * L) * c2 := by
  unfold quadW quadH
  have hx : x = y0 * z + sig * q ^ L := by omega
  rw [hx, pow_two_mul_int]
  grind

/-- **Pillar 4b (`L4-2` Unconditional `q^L`-Divisibility):**
    If `q^L ∣ H(y0)` and `x - y0 * z = sig * q^L`, then `q^L ∣ W(x, z)`. -/
theorem W_divisible_by_q_pow_L
    (c0 c1 c2 q x y0 z sig : Int) (L : Nat)
    (hH : q ^ L ∣ quadH c0 c1 c2 y0)
    (hshift : x - y0 * z = sig * q ^ L) :
    q ^ L ∣ quadW c0 c1 c2 x z := by
  rw [W_taylor_orbit_decomp c0 c1 c2 q x y0 z sig L hshift]
  rcases hH with ⟨k, hk⟩
  rw [hk, pow_two_mul_int]
  refine ⟨z ^ 2 * k + sig * z * (c1 + 2 * c2 * y0) + sig ^ 2 * q ^ L * c2, ?_⟩
  grind

/-- **Pillar 4c (`L4-3` Two-Vector `q^(2*L)` Coupling & `y0`-Free Casoratian):**
    On `H_a(y0) = 0` and `H_b(y0) = 0`, forming the derivative-eliminated quadratic
    `c_der = H_b'(y0) * c_a - H_a'(y0) * c_b` yields
    `W_der(x, z) = sig^2 * q^(2*L) * (c1_b * c2_a - c1_a * c2_b)`,
    independent of `y0` and unconditionally divisible by `q^(2*L)`. -/
theorem W_two_vector_q_pow_2L
    (c0a c1a c2a c0b c1b c2b q x y0 z sig : Int) (L : Nat)
    (hHa : quadH c0a c1a c2a y0 = 0)
    (hHb : quadH c0b c1b c2b y0 = 0)
    (hshift : x - y0 * z = sig * q ^ L) :
    let da := quadH' c1a c2a y0
    let db := quadH' c1b c2b y0
    quadW (db * c0a - da * c0b) (db * c1a - da * c1b) (db * c2a - da * c2b) x z =
      sig ^ 2 * q ^ (2 * L) * (c1b * c2a - c1a * c2b) := by
  dsimp only
  have hlin :
      quadW (quadH' c1b c2b y0 * c0a - quadH' c1a c2a y0 * c0b)
            (quadH' c1b c2b y0 * c1a - quadH' c1a c2a y0 * c1b)
            (quadH' c1b c2b y0 * c2a - quadH' c1a c2a y0 * c2b) x z =
      quadH' c1b c2b y0 * quadW c0a c1a c2a x z -
      quadH' c1a c2a y0 * quadW c0b c1b c2b x z := by
    unfold quadW
    grind
  rw [hlin,
      W_taylor_orbit_decomp c0a c1a c2a q x y0 z sig L hshift,
      W_taylor_orbit_decomp c0b c1b c2b q x y0 z sig L hshift,
      hHa, hHb]
  unfold quadH'
  grind

/-- Immediate corollary: `q^(2*L)` divides `W_der(x, z)`. -/
theorem W_two_vector_dvd_q_pow_2L
    (c0a c1a c2a c0b c1b c2b q x y0 z sig : Int) (L : Nat)
    (hHa : quadH c0a c1a c2a y0 = 0)
    (hHb : quadH c0b c1b c2b y0 = 0)
    (hshift : x - y0 * z = sig * q ^ L) :
    let da := quadH' c1a c2a y0
    let db := quadH' c1b c2b y0
    q ^ (2 * L) ∣
      quadW (db * c0a - da * c0b) (db * c1a - da * c1b) (db * c2a - da * c2b) x z := by
  dsimp only
  rw [W_two_vector_q_pow_2L c0a c1a c2a c0b c1b c2b q x y0 z sig L hHa hHb hshift]
  refine ⟨sig ^ 2 * (c1b * c2a - c1a * c2b), ?_⟩
  grind


/-! ## Section 5: Exact Lagrange-Orbit Binary Quadratic Form Identity & Mod-5 Obstruction (L8 Thm L8-1b) -/

/-- **Pillar 5a (`L8 Thm L8-1b` Lagrange-Orbit Discriminant Identity):**
    Under `q^L * yL - p^L * y0 = A_L`,
    `(p^(2*L) + q^(2*L)) * (y0^2 + yL^2 + 1) = (p^(2*L) + q^(2*L) + A_L^2) + (p^L * yL + q^L * y0)^2`. -/
theorem lagrange_orbit_discriminant_identity
    (p q A_L y0 yL : Int) (L : Nat)
    (h : q ^ L * yL - p ^ L * y0 = A_L) :
    (p ^ (2 * L) + q ^ (2 * L)) * (y0 ^ 2 + yL ^ 2 + 1) =
      (p ^ (2 * L) + q ^ (2 * L) + A_L ^ 2) + (p ^ L * yL + q ^ L * y0) ^ 2 := by
  rw [← h, pow_two_mul_int, pow_two_mul_int]
  grind

private theorem pow_9_mod_5 (L : Nat) :
    ((3 : Int) ^ (2 * L)) % 5 = if L % 2 = 0 then 1 else 4 := by
  induction L with
  | zero => decide
  | succ L ih =>
    have hstep : (3 : Int) ^ (2 * (L + 1)) = (3 : Int) ^ (2 * L) * 9 := by
      have : 2 * (L + 1) = 2 * L + 2 := by omega
      rw [this, pow_add_int]
      rfl
    rw [hstep, Int.mul_emod, ih]
    split <;> split <;> omega

private theorem pow_4_mod_5 (L : Nat) :
    ((2 : Int) ^ (2 * L)) % 5 = if L % 2 = 0 then 1 else 4 := by
  induction L with
  | zero => decide
  | succ L ih =>
    have hstep : (2 : Int) ^ (2 * (L + 1)) = (2 : Int) ^ (2 * L) * 4 := by
      have : 2 * (L + 1) = 2 * L + 2 := by omega
      rw [this, pow_add_int]
      rfl
    rw [hstep, Int.mul_emod, ih]
    split <;> split <;> omega

private theorem sq_mod_5_cases (A : Int) :
    (A ^ 2) % 5 = 0 ∨ (A ^ 2) % 5 = 1 ∨ (A ^ 2) % 5 = 4 := by
  have hsq : A ^ 2 = A * A := by grind
  rw [hsq, Int.mul_emod]
  have hlo : 0 ≤ A % 5 := Int.emod_nonneg A (by decide)
  have hhi : A % 5 < 5 := Int.emod_lt_of_pos A (by decide)
  have hcases : A % 5 = 0 ∨ A % 5 = 1 ∨ A % 5 = 2 ∨ A % 5 = 3 ∨ A % 5 = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] <;> decide

/-- **Pillar 5b (Exact Mod-5 Obstruction for `(p, q) = (3, 2)`):**
    For ALL `L : Nat` and ALL `A : Int`, `5 ∤ (3^(2*L) + 2^(2*L) + A^2)`. -/
theorem five_ndvd_D_L_for_3_2 (L : Nat) (A : Int) :
    ¬ ((5 : Int) ∣ (3 ^ (2 * L) + 2 ^ (2 * L) + A ^ 2)) := by
  intro hdvd
  have hmod0 : ((3 : Int) ^ (2 * L) + 2 ^ (2 * L) + A ^ 2) % 5 = 0 :=
    Int.emod_eq_zero_of_dvd hdvd
  have hmod :
      ((3 : Int) ^ (2 * L) + 2 ^ (2 * L) + A ^ 2) % 5 =
      (((3 : Int) ^ (2 * L) % 5 + (2 : Int) ^ (2 * L) % 5) + (A ^ 2) % 5) % 5 := by
    rw [Int.add_emod, Int.add_emod ((3 : Int) ^ (2 * L))]
    omega
  rw [hmod, pow_9_mod_5, pow_4_mod_5] at hmod0
  rcases sq_mod_5_cases A with hA | hA | hA <;> rw [hA] at hmod0 <;> split at hmod0 <;> omega


/-! ## Section 6: Exact Adversarial Counterexample Witnesses (L5 ADV-1 & ADV-6) -/

/-- **Pillar 6a (`L5 ADV-6` Zero-Word Counterexample):**
    For the strictly Z-admissible `0^∞` word (`A_L = 0`), `(0, 0, 1) ∈ Λ_orb(3, 2, 0, L)`
    has `z = 1` and norm `1`, while every non-collinear lattice vector (`x ≠ 0 ∨ y ≠ 0`)
    satisfies `3^L ≤ |y|` and `2^L ≤ |x|` (spectral gap `≥ 3^L >> (4/3)^L`, proving
    `x_1 > 0` is mandatory). -/
theorem adv6_zero_word_exact_lattice (L : Nat) :
    InOrbitLattice 3 2 0 L 0 0 1 ∧
    (∀ x y z : Int, InOrbitLattice 3 2 0 L x y z → (x ≠ 0 ∨ y ≠ 0) →
      3 ^ L ≤ absInt y ∧ 2 ^ L ≤ absInt x) := by
  refine ⟨?_, ?_⟩
  · unfold InOrbitLattice
    simp
  · intro x y z horb hne
    unfold InOrbitLattice at horb
    have heq : (2 : Int) ^ L * y = (3 : Int) ^ L * x := by omega
    have h2pos : (0 : Int) < 2 ^ L := pow_pos_of_pos (by decide) L
    have h3pos : (0 : Int) < 3 ^ L := pow_pos_of_pos (by decide) L
    have h2ne : (2 : Int) ^ L ≠ 0 := by omega
    have h3ne : (3 : Int) ^ L ≠ 0 := by omega
    have hx_ne : x ≠ 0 := by
      intro hx0
      subst hx0
      have hy0 : y = 0 := by
        have : (2 : Int) ^ L * y = 0 := by simpa using heq
        rcases Int.mul_eq_zero.mp this with h1 | h2
        · exact absurd h1 h2ne
        · exact h2
      rcases hne with h | h
      · exact h rfl
      · exact h hy0
    have hy_ne : y ≠ 0 := by
      intro hy0
      subst hy0
      have : (3 : Int) ^ L * x = 0 := by simpa using heq.symm
      rcases Int.mul_eq_zero.mp this with h1 | h2
      · exact absurd h1 h3ne
      · exact hx_ne h2
    have hcop32 : Int.gcd 3 2 = 1 := by decide
    have hg32 : Int.gcd ((3 : Int) ^ L) ((2 : Int) ^ L) = 1 :=
      int_gcd_pow_pow hcop32 L L
    have hg23 : Int.gcd ((2 : Int) ^ L) ((3 : Int) ^ L) = 1 := by
      rw [int_gcd_comm]
      exact hg32
    have hdvd_y : (3 : Int) ^ L ∣ y :=
      int_dvd_of_dvd_mul_left_of_gcd_one hg32 ⟨x, heq⟩
    have hdvd_x : (2 : Int) ^ L ∣ x :=
      int_dvd_of_dvd_mul_left_of_gcd_one hg23 ⟨y, heq.symm⟩
    have hy_abs := absInt_le_of_dvd hy_ne hdvd_y
    have hx_abs := absInt_le_of_dvd hx_ne hdvd_x
    rw [absInt_eq_of_nonneg (by omega : (0 : Int) ≤ 3 ^ L)] at hy_abs
    rw [absInt_eq_of_nonneg (by omega : (0 : Int) ≤ 2 ^ L)] at hx_abs
    exact ⟨hy_abs, hx_abs⟩

/-- Period-3 trajectory `y_per` for the strictly Z-admissible periodic word `(0, 0, 1)^∞`:
    `y_per(3k) = -4`, `y_per(3k + 1) = -6`, `y_per(3k + 2) = -9`. -/
def y_per (L : Nat) : Int :=
  match L % 3 with
  | 0 => -4
  | 1 => -6
  | _ => -9

/-- Period-3 carry word `eps_per` for `(0, 0, 1)^∞`:
    `eps_per(3k) = 0`, `eps_per(3k + 1) = 0`, `eps_per(3k + 2) = 1`. -/
def eps_per (L : Nat) : Int :=
  match L % 3 with
  | 2 => 1
  | _ => 0

/-- Exact accumulated word integer `A_per(L)` for `(0, 0, 1)^∞` with `(p, q) = (3, 2)`. -/
def A_per : Nat → Int
  | 0 => 0
  | L + 1 => 3 * A_per L + 2 ^ L * eps_per L

/-- Exact 1-step recurrence `2 * y_per(L + 1) = 3 * y_per(L) + 19 * eps_per(L)`. -/
theorem adv1_periodic_step (L : Nat) :
    2 * y_per (L + 1) = 3 * y_per L + 19 * eps_per L := by
  unfold y_per eps_per
  have hmod : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have h1 : (L + 1) % 3 = 1 := by omega
    simp [h, h1]
  · have h1 : (L + 1) % 3 = 2 := by omega
    simp [h, h1]
  · have h1 : (L + 1) % 3 = 0 := by omega
    simp [h, h1]

/-- **Pillar 6b (`L5 ADV-1` Periodic `(0,0,1)^∞` Exact Orbit Membership):**
    For ALL `L : Nat`, `(-4, y_per L, 19) ∈ Λ_orb(3, 2, A_per L, L)`, i.e.,
    `2^L * y_per(L) - 3^L * (-4) - A_per(L) * 19 = 0`. -/
theorem adv1_periodic_orbit_membership (L : Nat) :
    InOrbitLattice 3 2 (A_per L) L (-4) (y_per L) 19 := by
  induction L with
  | zero =>
    unfold InOrbitLattice A_per y_per
    decide
  | succ L ih =>
    have hstep : 2 * y_per (L + 1) = 3 * y_per L + eps_per L * 19 := by
      have h := adv1_periodic_step L
      omega
    have hsub : InLiftSublattice 3 2 (A_per L) L (eps_per L) (-4) (y_per L) 19 :=
      ⟨ih, ⟨y_per (L + 1), hstep.symm⟩⟩
    exact lift_sublattice_maps_to_next 3 2 (A_per L) L (eps_per L) (-4) (y_per L) (y_per (L + 1)) 19
      hsub (by decide) hstep

/-- Uniform `O(1)` squared-norm bound `‖(-4, y_per L, 19)‖_2^2 ≤ 458` for ALL `L : Nat`. -/
theorem adv1_periodic_norm_bound (L : Nat) :
    (-4 : Int) ^ 2 + (y_per L) ^ 2 + 19 ^ 2 ≤ 458 := by
  unfold y_per
  have hmod : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
  rcases hmod with h | h | h <;> simp [h]

/-- Exact non-collinear floor on `Λ_orb(3, 2, A_per L, L)`:
    Any `(x, y, z) ∈ Λ_orb(3, 2, A_per L, L)` not collinear with `(-4, y_per L, 19)`
    (i.e. `19 * x + 4 * z ≠ 0`) satisfies `3^L ≤ 19 * |y| + 9 * |z|` (hence
    `‖(x, y, z)‖_∞ ≥ 3^L / 28`, certifying spectral gap `≍ 3^L >>> (4/3)^L`
    and proving `z_1 = 1` is mandatory). -/
theorem adv1_periodic_noncollinear_floor
    (L : Nat) (x y z : Int)
    (horb : InOrbitLattice 3 2 (A_per L) L x y z)
    (hnc : 19 * x + 4 * z ≠ 0) :
    3 ^ L ≤ 19 * absInt y + 9 * absInt z := by
  have hper := adv1_periodic_orbit_membership L
  unfold InOrbitLattice at horb hper
  have heq : (2 : Int) ^ L * (19 * y - y_per L * z) = (3 : Int) ^ L * (19 * x + 4 * z) := by
    grind
  have h3pos : (0 : Int) < 3 ^ L := pow_pos_of_pos (by decide) L
  have h2pos : (0 : Int) < 2 ^ L := pow_pos_of_pos (by decide) L
  have hne_y : 19 * y - y_per L * z ≠ 0 := by
    intro h0
    have hmul0 : (3 : Int) ^ L * (19 * x + 4 * z) = 0 := by
      rw [← heq, h0, Int.mul_zero]
    rcases Int.mul_eq_zero.mp hmul0 with h1 | h2
    · omega
    · exact hnc h2
  have hg32 : Int.gcd ((3 : Int) ^ L) ((2 : Int) ^ L) = 1 :=
    int_gcd_pow_pow (by decide : Int.gcd 3 2 = 1) L L
  have hdvd : (3 : Int) ^ L ∣ (19 * y - y_per L * z) :=
    int_dvd_of_dvd_mul_left_of_gcd_one hg32 ⟨19 * x + 4 * z, heq⟩
  have habs := absInt_le_of_dvd hne_y hdvd
  rw [absInt_eq_of_nonneg (by omega : (0 : Int) ≤ 3 ^ L)] at habs
  have htri := absInt_sub_le (19 * y) (y_per L * z)
  rw [absInt_mul, absInt_mul] at htri
  have h19 : absInt 19 = 19 := by decide
  rw [h19] at htri
  have hyper_le : absInt (y_per L) ≤ 9 := by
    unfold y_per
    have hmod : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h, absInt]
  have hz_nn : 0 ≤ absInt z := absInt_nonneg z
  have hmul_le : absInt (y_per L) * absInt z ≤ 9 * absInt z :=
    Int.mul_le_mul_of_nonneg_right hyper_le hz_nn
  omega

end Arch4253OrbitLatticeCore

#print axioms Arch4253OrbitLatticeCore.lift_sublattice_maps_to_next
#print axioms Arch4253OrbitLatticeCore.lift_sublattice_forward_exists_unique
#print axioms Arch4253OrbitLatticeCore.lift_sublattice_inverse_unique
#print axioms Arch4253OrbitLatticeCore.lift_sublattice_inverse_exists_unique
#print axioms Arch4253OrbitLatticeCore.orbit_lattice_collinear_decomp
#print axioms Arch4253OrbitLatticeCore.non_collinear_universal_floor
#print axioms Arch4253OrbitLatticeCore.multishift_divisibility_automatic
#print axioms Arch4253OrbitLatticeCore.multishift_rank2_collapse
#print axioms Arch4253OrbitLatticeCore.multishift_rank2_collapse_of_coprime
#print axioms Arch4253OrbitLatticeCore.W_taylor_orbit_decomp
#print axioms Arch4253OrbitLatticeCore.W_divisible_by_q_pow_L
#print axioms Arch4253OrbitLatticeCore.W_two_vector_q_pow_2L
#print axioms Arch4253OrbitLatticeCore.W_two_vector_dvd_q_pow_2L
#print axioms Arch4253OrbitLatticeCore.lagrange_orbit_discriminant_identity
#print axioms Arch4253OrbitLatticeCore.five_ndvd_D_L_for_3_2
#print axioms Arch4253OrbitLatticeCore.adv6_zero_word_exact_lattice
#print axioms Arch4253OrbitLatticeCore.adv1_periodic_step
#print axioms Arch4253OrbitLatticeCore.adv1_periodic_orbit_membership
#print axioms Arch4253OrbitLatticeCore.adv1_periodic_norm_bound
#print axioms Arch4253OrbitLatticeCore.adv1_periodic_noncollinear_floor
