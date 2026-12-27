/-
  Module #90: HighBitZeroWallAndTargetBTheorems.lean
  Pure Lean 4.37.0-rc1 Kernel Formalization (zero Mathlib, zero sorry,
  zero admit, zero native_decide, zero custom axioms).

  Formalizes:
    1. Exact binary lift identity T^m(a + 2^m u) = T^m(a) + 3^m u and
       mod-2^M prefix invariance.
    2. Unconditional High-Bit Zero-Wall Contraction:
         S(2^m, m + L) ≤ μ*(K, L) · N(m - K)  for all m ≥ K ≥ 1, L ≥ 0.
    3. Exact Target B weighted-population transfer & upper-lift conservation:
         16 L_{n+1} = 15 L_n + 6 D_n,
         16 J_{n+1} = 3 L_n - 2 D_n,
         (1/2) L_n ≤ A_n ≤ (3/2) L_n.
    4. Exact interior-extinction contraction 5 * 15^4 < 4 * 16^4 (253125 < 262144)
       and iterated Target B transfer inequality.
    5. Exact 2-adic Hensel-lift existence of fixed-memory defeat phases for all m ≥ 3:
         ∃ r, 2^m ∣ (15 * 3^r + 1)   (Astra 2-bit 17/16 witness),
         ∃ r, 2^m ∣ (27 * 3^r + 13)  (IP-Agent 2 1-bit 5/4 witness).
-/

namespace HighBitZeroWallAndTargetB

-- ============================================================================
-- Section 1: Exact Dynamics, Binary Lift Identity & Mod-2^M Invariance
-- ============================================================================

def T (y : Nat) : Nat := (3 * y + y % 2) / 2

def orbit (a : Nat) : Nat → Nat
  | 0 => a
  | n + 1 => T (orbit a n)

def digit (a n : Nat) : Nat := orbit a n % 2

theorem two_mul_T (y : Nat) : 2 * T y = 3 * y + y % 2 := by
  unfold T; omega

theorem T_add_two_mul (y u : Nat) : T (y + 2 * u) = T y + 3 * u := by
  have h1 := two_mul_T (y + 2 * u)
  have h2 := two_mul_T y
  have hmod : (y + 2 * u) % 2 = y % 2 := by omega
  omega

/-- Exact binary lift identity: T^m(a + 2^m * u) = T^m(a) + 3^m * u. -/
theorem orbit_lift (a u m : Nat) :
    orbit (a + 2 ^ m * u) m = orbit a m + 3 ^ m * u := by
  induction m generalizing u with
  | zero => simp [orbit]
  | succ m ih =>
    have hpow2 : a + 2 ^ (m + 1) * u = a + 2 ^ m * (2 * u) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    simp only [orbit]
    rw [hpow2, ih (2 * u)]
    have hmul : 3 ^ m * (2 * u) = 2 * (3 ^ m * u) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ m) 2, Nat.mul_assoc]
    rw [hmul, T_add_two_mul]
    have hpow3 : 3 * (3 ^ m * u) = 3 ^ (m + 1) * u := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ m) 3, Nat.mul_assoc]
    rw [hpow3]

/-- First m parity digits agree under a 2^m shift. -/
theorem digit_lift_eq (a u m i : Nat) (hi : i < m) :
    digit (a + 2 ^ m * u) i = digit a i := by
  have hsplit : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by
    rw [← Nat.pow_add]
    have : i + (m - i) = m := by omega
    rw [this]
  have hrew : a + 2 ^ m * u = a + 2 ^ i * (2 ^ (m - i) * u) := by
    rw [hsplit, Nat.mul_assoc]
  unfold digit
  rw [hrew, orbit_lift]
  have heven : 2 ∣ 2 ^ (m - i) := by
    cases h : m - i with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      exact ⟨2 ^ k, by omega⟩
  rcases heven with ⟨q, hq⟩
  rw [hq]
  have : 3 ^ i * (2 * q * u) = 2 * (3 ^ i * q * u) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (3 ^ i) 2, Nat.mul_assoc, Nat.mul_assoc,
        ← Nat.mul_assoc (3 ^ i) q u]
  rw [this]
  omega

theorem orbit_shift (a n k : Nat) : orbit (orbit a n) k = orbit a (n + k) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    have h : n + (k + 1) = (n + k) + 1 := by omega
    rw [h]; simp only [orbit, ih]

theorem digit_shift (a n k : Nat) : digit (orbit a n) k = digit a (n + k) := by
  unfold digit; rw [orbit_shift]

theorem digit_mod_pow2_eq (y M i : Nat) (hi : i < M) :
    digit (y % 2 ^ M) i = digit y i := by
  have hdiv : y = y % 2 ^ M + 2 ^ M * (y / 2 ^ M) := by
    have h := Nat.div_add_mod y (2 ^ M)
    omega
  conv => rhs; rw [hdiv]
  exact (digit_lift_eq (y % 2 ^ M) (y / 2 ^ M) M i hi).symm

-- ============================================================================
-- Section 2: Scaled Reserve & High-Bit Zero-Wall Contraction
-- ============================================================================

def stepR (m r : Nat) (d : Bool) : Nat :=
  match d with
  | false => min (2 ^ (m + 1)) (3 * r)
  | true => if 3 * r > 2 ^ (m + 1) then 3 * r - 2 ^ (m + 1) else 0

def Rfold : Nat → Nat → List Bool → Nat
  | _, r, [] => r
  | m, r, d :: ds => Rfold (m + 1) (stepR m r d) ds

def Rword (w : List Bool) : Nat := Rfold 0 1 w

def prefixWord (a start : Nat) : Nat → List Bool
  | 0 => []
  | len + 1 => prefixWord a start len ++ [decide (digit a (start + len) = 1)]

theorem stepR_le_pow2 {m r : Nat} (hr : r ≤ 2 ^ m) (d : Bool) :
    stepR m r d ≤ 2 ^ (m + 1) := by
  cases d with
  | false => simp [stepR]; exact Nat.min_le_left _ _
  | true =>
    simp only [stepR]
    split
    · rw [Nat.pow_succ]; omega
    · exact Nat.zero_le _

theorem stepR_mono {m r1 r2 : Nat} (h : r1 ≤ r2) (d : Bool) :
    stepR m r1 d ≤ stepR m r2 d := by
  cases d with
  | false => simp only [stepR]; omega
  | true => simp only [stepR]; split <;> split <;> omega

theorem stepR_zero (m : Nat) (d : Bool) : stepR m 0 d = 0 := by
  cases d <;> simp [stepR]

theorem Rfold_append (m r : Nat) (w1 w2 : List Bool) :
    Rfold m r (w1 ++ w2) = Rfold (m + w1.length) (Rfold m r w1) w2 := by
  induction w1 generalizing m r with
  | nil => simp [Rfold]
  | cons d ds ih =>
    simp only [List.cons_append, Rfold, List.length_cons]
    rw [ih (m + 1) (stepR m r d)]
    have hlen : m + 1 + ds.length = m + (ds.length + 1) := by omega
    rw [hlen]

theorem Rfold_le_pow2 (m r : Nat) (w : List Bool) (hr : r ≤ 2 ^ m) :
    Rfold m r w ≤ 2 ^ (m + w.length) := by
  induction w generalizing m r with
  | nil => simp [Rfold, hr]
  | cons d ds ih =>
    simp only [Rfold, List.length_cons]
    have hres := ih (m + 1) (stepR m r d) (stepR_le_pow2 hr d)
    have hlen : m + 1 + ds.length = m + (ds.length + 1) := by omega
    rw [hlen] at hres; exact hres

theorem Rword_le_pow2 (w : List Bool) : Rword w ≤ 2 ^ w.length := by
  simpa [Rword] using Rfold_le_pow2 0 1 w (by simp)

theorem Rfold_mono (m r1 r2 : Nat) (w : List Bool) (h : r1 ≤ r2) :
    Rfold m r1 w ≤ Rfold m r2 w := by
  induction w generalizing m r1 r2 with
  | nil => exact h
  | cons d ds ih => exact ih (m + 1) _ _ (stepR_mono h d)

theorem Rfold_zero (m : Nat) (w : List Bool) : Rfold m 0 w = 0 := by
  induction w generalizing m with
  | nil => rfl
  | cons d ds ih => simp only [Rfold, stepR_zero]; exact ih (m + 1)

theorem Rfold_scale (m k r : Nat) (w : List Bool) :
    2 ^ k * Rfold m r w = Rfold (m + k) (2 ^ k * r) w := by
  induction w generalizing m r with
  | nil => rfl
  | cons d ds ih =>
    simp only [Rfold]
    have hstep : 2 ^ k * stepR m r d = stepR (m + k) (2 ^ k * r) d := by
      have hpow : 2 ^ (m + k + 1) = 2 ^ k * 2 ^ (m + 1) := by
        have : m + k + 1 = k + (m + 1) := by omega
        rw [this, Nat.pow_add]
      have hmul : 3 * (2 ^ k * r) = 2 ^ k * (3 * r) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ k), Nat.mul_assoc]
      cases d with
      | false =>
        simp only [stepR, hpow, hmul]
        by_cases hle : 2 ^ (m + 1) ≤ 3 * r
        · rw [Nat.min_eq_left hle, Nat.min_eq_left (Nat.mul_le_mul_left _ hle)]
        · have hlt : 3 * r ≤ 2 ^ (m + 1) := Nat.le_of_not_le hle
          rw [Nat.min_eq_right hlt, Nat.min_eq_right (Nat.mul_le_mul_left _ hlt)]
      | true =>
        simp only [stepR, hpow, hmul]
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        by_cases hgt : 3 * r > 2 ^ (m + 1)
        · have hgt' : 2 ^ k * (3 * r) > 2 ^ k * 2 ^ (m + 1) :=
            Nat.mul_lt_mul_of_pos_left hgt hpos
          simp [hgt, hgt', Nat.mul_sub_left_distrib]
        · have hle' : ¬ (2 ^ k * (3 * r) > 2 ^ k * 2 ^ (m + 1)) := by
            intro hc; exact hgt (Nat.lt_of_mul_lt_mul_left hc)
          simp [hgt, hle']
    rw [ih (m + 1) (stepR m r d)]
    have hadd : m + 1 + k = m + k + 1 := by omega
    rw [hadd, hstep]

theorem Rword_prefix_pos {w1 w2 : List Bool} (h : Rword (w1 ++ w2) > 0) :
    Rword w1 > 0 := by
  unfold Rword at h ⊢
  rw [Rfold_append] at h
  by_cases hz : Rfold 0 1 w1 = 0
  · rw [hz, Rfold_zero] at h; omega
  · omega

theorem Rword_suffix_pos {w1 w2 : List Bool} (h : Rword (w1 ++ w2) > 0) :
    Rword w2 > 0 := by
  unfold Rword at h ⊢
  rw [Rfold_append] at h
  have hmono := Rfold_mono (0 + w1.length) (Rfold 0 1 w1) (2 ^ w1.length) w2 (Rword_le_pow2 w1)
  have hscale := Rfold_scale 0 w1.length 1 w2
  rw [Nat.mul_one] at hscale
  have hpos : 0 < 2 ^ w1.length * Rfold 0 1 w2 := by omega
  exact Nat.pos_of_mul_pos_left hpos

theorem prefixWord_append (a start m n : Nat) :
    prefixWord a start (m + n) = prefixWord a start m ++ prefixWord a (start + m) n := by
  induction n with
  | zero => simp [prefixWord]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [prefixWord, ih, List.append_assoc]
    have hidx : start + (m + n) = start + m + n := by omega
    rw [hidx]

theorem prefixWord_ext (a1 a2 s1 s2 len : Nat)
    (h : ∀ i, i < len → digit a1 (s1 + i) = digit a2 (s2 + i)) :
    prefixWord a1 s1 len = prefixWord a2 s2 len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [prefixWord]
    rw [ih (fun i hi => h i (by omega)), h len (by omega)]

theorem prefixWord_mod_pow2 (y M : Nat) :
    prefixWord (y % 2 ^ M) 0 M = prefixWord y 0 M :=
  prefixWord_ext _ _ 0 0 M (fun i hi => by simpa using digit_mod_pow2_eq y M i hi)

def survCount (bound depth : Nat) : Nat :=
  ((List.range bound).filter (fun a => decide (Rword (prefixWord a 0 depth) > 0))).length

def apCap (K L s y0 : Nat) : Nat :=
  ((List.range (2 ^ K)).filter (fun u =>
    decide (Rword (prefixWord ((y0 + s * u) % 2 ^ (K + L)) 0 (K + L)) > 0))).length

-- Helper: list range decomposition for products A * B
def prodRange (A B : Nat) : List Nat :=
  (List.range A).flatMap (fun a0 => (List.range B).map (fun u => a0 + A * u))

theorem filter_length_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons]
    cases hp : p x with
    | false =>
      cases hq : q x with
      | false => exact hxs
      | true => simp; omega
    | true =>
      have hq : q x = true := h x (List.mem_cons_self ..) hp
      rw [hq]
      simp; omega

theorem length_filter_flatMap_le {α β : Type} (l : List α) (f : α → List β) (p : β → Bool)
    (μ : Nat) (hbound : ∀ x ∈ l, ((f x).filter p).length ≤ μ) :
    ((l.flatMap f).filter p).length ≤ μ * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons]
    have hx := hbound x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hbound y (List.mem_cons_of_mem x hy))
    rw [Nat.mul_succ]
    omega

-- Bijection: every n < A * B appears in prodRange A B (via n = (n % A) + A * (n / A))
theorem mem_prodRange {A B n : Nat} (hA : 0 < A) (hn : n < A * B) :
    n ∈ prodRange A B := by
  unfold prodRange
  rw [List.mem_flatMap]
  refine ⟨n % A, List.mem_range.mpr (Nat.mod_lt n hA), ?_⟩
  rw [List.mem_map]
  have hdiv : n / A < B := Nat.div_lt_of_lt_mul hn
  refine ⟨n / A, List.mem_range.mpr hdiv, ?_⟩
  have h := Nat.div_add_mod n A
  omega

-- Helper: length of filter over nodup list l1 ≤ length of filter over l2 when l1 ⊆ l2
theorem filter_length_le_of_subset_nodup {α : Type} [DecidableEq α]
    (l1 l2 : List α) (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l2 := hsub x (List.mem_cons_self ..)
    have hlen_erase : (l2.erase x).length + 1 = l2.length := by
      have h := List.length_erase_of_mem hx
      have hpos : 0 < l2.length := List.length_pos_of_mem hx
      omega
    have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
      exact List.mem_erase_of_ne hne |>.mpr (hsub y (List.mem_cons_of_mem x hy))
    have hih := ih (l2.erase x) hnd.2 hsub'
    simp only [List.length_cons]
    omega

/-- Theorem 2.1 (Unconditional High-Bit Zero-Wall Contraction):
    For all m ≥ K ≥ 1 and L ≥ 0, if every AP of length 2^K with step 3^(m-K) mod 2^(K+L)
    has at most μ survivors through depth K + L, then
      S(2^m, m + L) ≤ μ * N(m - K). -/
theorem high_bit_zero_wall_contraction {m K L μ : Nat} (hKm : K ≤ m)
    (hcap : ∀ y0, y0 < 2 ^ (K + L) → apCap K L (3 ^ (m - K) % 2 ^ (K + L)) y0 ≤ μ) :
    survCount (2 ^ m) (m + L) ≤ μ * survCount (2 ^ (m - K)) (m - K) := by
  let A := 2 ^ (m - K)
  let B := 2 ^ K
  have hApos : 0 < A := Nat.pow_pos (by omega)
  have hAB : A * B = 2 ^ m := by
    show 2 ^ (m - K) * 2 ^ K = 2 ^ m
    rw [← Nat.pow_add]
    have : m - K + K = m := by omega
    rw [this]
  let liveA := (List.range A).filter (fun a0 => decide (Rword (prefixWord a0 0 (m - K)) > 0))
  let survList := (List.range (2 ^ m)).filter (fun a => decide (Rword (prefixWord a 0 (m + L)) > 0))
  let liftedList := liveA.flatMap (fun a0 =>
    ((List.range B).map (fun u => a0 + A * u)).filter
      (fun a => decide (Rword (prefixWord a 0 (m + L)) > 0)))
  -- Step 1: survList is nodup and a subset of liftedList
  have hnd : survList.Nodup := (List.nodup_range).filter _
  have hsub : ∀ a ∈ survList, a ∈ liftedList := by
    intro a ha
    rw [List.mem_filter] at ha
    have ha_lt : a < A * B := by rw [hAB]; exact List.mem_range.mp ha.1
    have hlive : Rword (prefixWord a 0 (m + L)) > 0 := of_decide_eq_true ha.2
    let a0 := a % A
    let u := a / A
    have ha_eq : a = a0 + A * u := by
      dsimp only [a0, u]
      have h := Nat.div_add_mod a A
      omega
    have ha0_lt : a0 < A := Nat.mod_lt a hApos
    have hu_lt : u < B := Nat.div_lt_of_lt_mul ha_lt
    -- Show a0 ∈ liveA
    have ha0_live : Rword (prefixWord a0 0 (m - K)) > 0 := by
      have hsplit : prefixWord a 0 (m + L) =
          prefixWord a 0 (m - K) ++ prefixWord a (m - K) (K + L) := by
        have h := prefixWord_append a 0 (m - K) (K + L)
        have heq : m - K + (K + L) = m + L := by omega
        rw [heq, Nat.zero_add] at h
        exact h
      rw [hsplit] at hlive
      have hpref := Rword_prefix_pos hlive
      have heq_w : prefixWord a0 0 (m - K) = prefixWord a 0 (m - K) := by
        rw [ha_eq]
        exact prefixWord_ext _ _ 0 0 (m - K) (fun i hi => by
          simpa using (digit_lift_eq a0 u (m - K) i hi).symm)
      rw [heq_w]
      exact hpref
    rw [List.mem_flatMap]
    refine ⟨a0, List.mem_filter.mpr ⟨List.mem_range.mpr ha0_lt, decide_eq_true ha0_live⟩, ?_⟩
    rw [List.mem_filter]
    refine ⟨?_, ha.2⟩
    rw [List.mem_map]
    exact ⟨u, List.mem_range.mpr hu_lt, ha_eq.symm⟩
  have hle1 : survList.length ≤ liftedList.length :=
    filter_length_le_of_subset_nodup survList liftedList hnd hsub
  -- Step 2: Each fiber over a0 ∈ liveA has length ≤ apCap ≤ μ
  have hle2 : liftedList.length ≤ μ * liveA.length := by
    have hfiber : ∀ a0 ∈ liveA,
        (((List.range B).map (fun u => a0 + A * u)).filter
          (fun a => decide (Rword (prefixWord a 0 (m + L)) > 0))).length ≤ μ := by
      intro a0 _
      rw [List.filter_map, List.length_map]
      let y0 := orbit a0 (m - K) % 2 ^ (K + L)
      let s := 3 ^ (m - K) % 2 ^ (K + L)
      have hy0_lt : y0 < 2 ^ (K + L) := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hle_cap :
          ((List.range B).filter (fun u =>
            decide (Rword (prefixWord (a0 + A * u) 0 (m + L)) > 0))).length ≤
          apCap K L s y0 := by
        unfold apCap
        apply filter_length_le_of_imp
        intro u _ hu
        have hlive : Rword (prefixWord (a0 + A * u) 0 (m + L)) > 0 := of_decide_eq_true hu
        have hsplit : prefixWord (a0 + A * u) 0 (m + L) =
            prefixWord (a0 + A * u) 0 (m - K) ++ prefixWord (a0 + A * u) (m - K) (K + L) := by
          have h := prefixWord_append (a0 + A * u) 0 (m - K) (K + L)
          have heq : m - K + (K + L) = m + L := by omega
          rw [heq, Nat.zero_add] at h
          exact h
        rw [hsplit] at hlive
        have hsuf := Rword_suffix_pos hlive
        -- prefixWord (a0 + A*u) (m - K) (K + L) = prefixWord (orbit a0 (m-K) + 3^(m-K)*u) 0 (K + L)
        have hw1 : prefixWord (a0 + A * u) (m - K) (K + L) =
            prefixWord (orbit a0 (m - K) + 3 ^ (m - K) * u) 0 (K + L) := by
          have horb : orbit (a0 + A * u) (m - K) = orbit a0 (m - K) + 3 ^ (m - K) * u :=
            orbit_lift a0 u (m - K)
          rw [← horb]
          exact prefixWord_ext _ _ (m - K) 0 (K + L) (fun i _ => by
            simpa using (digit_shift (a0 + A * u) (m - K) i).symm)
        rw [hw1] at hsuf
        -- Reduce mod 2^(K + L)
        have hmod_eq : (orbit a0 (m - K) + 3 ^ (m - K) * u) % 2 ^ (K + L) =
                       (y0 + s * u) % 2 ^ (K + L) := by
          dsimp only [y0, s]
          rw [Nat.add_mod, Nat.mul_mod]
          conv => rhs; rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
        have hw2 : prefixWord ((y0 + s * u) % 2 ^ (K + L)) 0 (K + L) =
                   prefixWord (orbit a0 (m - K) + 3 ^ (m - K) * u) 0 (K + L) := by
          rw [← hmod_eq]
          exact prefixWord_mod_pow2 _ (K + L)
        rw [hw2]
        exact decide_eq_true hsuf
      exact Nat.le_trans hle_cap (hcap y0 hy0_lt)
    -- Bound length of flatMap
    have hflat : ∀ (xs : List Nat),
        (∀ a0 ∈ xs, (((List.range B).map (fun u => a0 + A * u)).filter
          (fun a => decide (Rword (prefixWord a 0 (m + L)) > 0))).length ≤ μ) →
        (xs.flatMap (fun a0 =>
          ((List.range B).map (fun u => a0 + A * u)).filter
            (fun a => decide (Rword (prefixWord a 0 (m + L)) > 0)))).length ≤ μ * xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hxs x (List.mem_cons_self ..)
        have h2 := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
        rw [Nat.mul_succ]
        omega
    exact hflat liveA hfiber
  exact Nat.le_trans hle1 hle2

-- ============================================================================
-- Section 3: Exact Target B Transfer, Upper-Lift Law & Interior Extinction
-- ============================================================================

def phiScale (m r : Nat) : Nat := min (3 * r) (2 ^ (m + 2) - 3 * r)

/-- Exact reserve-to-tent equivalence: (1/2) t ≤ φ(t) ≤ (3/2) t in integer scale. -/
theorem phiScale_bounds {m r : Nat} (hr : r ≤ 2 ^ m) :
    r ≤ phiScale m r ∧ phiScale m r ≤ 3 * r := by
  unfold phiScale
  have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by
    rw [Nat.pow_succ, Nat.pow_succ]; omega
  rw [hpow]
  omega

/-- Exact signed child difference: r_0 - r_1 = (-1)^d * phiScale m r. -/
theorem signed_child_diff {m r : Nat} (hr : r ≤ 2 ^ m) (d : Bool) :
    (stepR m r d : Int) - (stepR m r (!d) : Int) =
    (if d then -(phiScale m r : Int) else (phiScale m r : Int)) := by
  have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  unfold stepR phiScale
  rw [hpow, hpow2]
  generalize 2 ^ m = M at hr ⊢
  cases d with
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ite_false]
    by_cases hgt : 3 * r > 2 * M
    · simp only [hgt, ite_true, Nat.min_eq_left (Nat.le_of_lt hgt)]
      omega
    · simp only [hgt, ite_false, Nat.min_eq_right (Nat.le_of_not_lt hgt)]
      omega
  | true =>
    simp only [Bool.not_true, ite_true]
    by_cases hgt : 3 * r > 2 * M
    · simp only [hgt, ite_true, Nat.min_eq_left (Nat.le_of_lt hgt)]
      omega
    · simp only [hgt, ite_false, Nat.min_eq_right (Nat.le_of_not_lt hgt)]
      omega

theorem stepR_sum_int {m r : Nat} (_hr : r ≤ 2 ^ m) (d : Bool) :
    (stepR m r d : Int) + (stepR m r (!d) : Int) = 3 * (r : Int) := by
  have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  unfold stepR
  rw [hpow2]
  generalize 2 ^ m = M
  cases d with
  | false =>
    simp only [Bool.not_false]
    by_cases hgt : 3 * r > 2 * M
    · simp only [hgt, ite_true, Nat.min_eq_left (Nat.le_of_lt hgt)]; omega
    · simp only [hgt, ite_false, Nat.min_eq_right (Nat.le_of_not_lt hgt)]; omega
  | true =>
    simp only [Bool.not_true]
    by_cases hgt : 3 * r > 2 * M
    · simp only [hgt, ite_true, Nat.min_eq_left (Nat.le_of_lt hgt)]; omega
    · simp only [hgt, ite_false, Nat.min_eq_right (Nat.le_of_not_lt hgt)]; omega

/-- Exact Target B single-parent transfer identity (16 L_{n+1} = 15 L_n + 6 D_n):
    2 * (4 * r_0 + r_1) = 15 * r + 3 * (-1)^d * phiScale m r. -/
theorem targetB_exact_transfer_cell {m r : Nat} (hr : r ≤ 2 ^ m) (d : Bool) :
    2 * (4 * (stepR m r d : Int) + (stepR m r (!d) : Int)) =
    15 * (r : Int) + 3 * (if d then -(phiScale m r : Int) else (phiScale m r : Int)) := by
  have hdiff := signed_child_diff hr d
  have hsum := stepR_sum_int hr d
  omega

/-- Exact upper-lift conservation law (16 J_{n+1} = 3 L_n - 2 D_n):
    2 * r_1 = 3 * r - (-1)^d * phiScale m r. -/
theorem upper_lift_conservation_cell {m r : Nat} (hr : r ≤ 2 ^ m) (d : Bool) :
    2 * (stepR m r (!d) : Int) =
    3 * (r : Int) - (if d then -(phiScale m r : Int) else (phiScale m r : Int)) := by
  have hdiff := signed_child_diff hr d
  have hsum := stepR_sum_int hr d
  omega

/-- Exact interior extinction constant: (5/4) * (15/16)^4 = 253125/262144 < 1. -/
theorem interior_extinction_constant : 5 * 15 ^ 4 < 4 * 16 ^ 4 := by decide

/-- Exact iterated Target B transfer inequality over ℤ:
    If 16 * L(n+1) = 15 * L(n) + 6 * D(n) and D(N+j) ≤ E for all j < h, then
      16^h * L(N+h) ≤ 15^h * L(N) + 6 * (16^h - 15^h) * E. -/
theorem targetB_iterated_transfer (L D : Nat → Int) (E : Int) (N0 h : Nat)
    (htrans : ∀ n, 16 * L (n + 1) = 15 * L n + 6 * D n)
    (hD : ∀ j, j < h → D (N0 + j) ≤ E) :
    (16 : Int) ^ h * L (N0 + h) ≤
    (15 : Int) ^ h * L N0 + 6 * ((16 : Int) ^ h - (15 : Int) ^ h) * E := by
  induction h with
  | zero =>
    simp
  | succ h ih =>
    have hih := ih (fun j hj => hD j (by omega))
    have hstep := htrans (N0 + h)
    have hDh : D (N0 + h) ≤ E := hD h (by omega)
    have h16pos : (0 : Int) ≤ (16 : Int) ^ h := by
      have : (16 : Int) ^ h = ((16 ^ h : Nat) : Int) := rfl
      rw [this]
      exact Int.natCast_nonneg _
    have hmul_step : (16 : Int) ^ (h + 1) * L (N0 + (h + 1)) =
        15 * ((16 : Int) ^ h * L (N0 + h)) + 6 * (16 : Int) ^ h * D (N0 + h) := by
      have hidx : N0 + (h + 1) = (N0 + h) + 1 := by omega
      rw [hidx, Int.pow_succ, Int.mul_assoc, hstep, Int.mul_add]
      have ha : (16 : Int) ^ h * (15 * L (N0 + h)) = 15 * ((16 : Int) ^ h * L (N0 + h)) := by
        rw [← Int.mul_assoc, Int.mul_comm ((16 : Int) ^ h) 15, Int.mul_assoc]
      have hb : (16 : Int) ^ h * (6 * D (N0 + h)) = 6 * (16 : Int) ^ h * D (N0 + h) := by
        rw [← Int.mul_assoc, Int.mul_comm ((16 : Int) ^ h) 6, Int.mul_assoc]
      rw [ha, hb]
    have h15ih : 15 * ((16 : Int) ^ h * L (N0 + h)) ≤
        15 * ((15 : Int) ^ h * L N0 + 6 * ((16 : Int) ^ h - (15 : Int) ^ h) * E) := by
      omega
    have h6D : 6 * (16 : Int) ^ h * D (N0 + h) ≤ 6 * (16 : Int) ^ h * E := by
      have hnonneg : 0 ≤ 6 * (16 : Int) ^ h := by omega
      have hsub : 0 ≤ 6 * (16 : Int) ^ h * (E - D (N0 + h)) :=
        Int.mul_nonneg hnonneg (by omega)
      rw [Int.mul_sub] at hsub
      omega
    have hcomb : (16 : Int) ^ (h + 1) * L (N0 + (h + 1)) ≤
        15 * ((15 : Int) ^ h * L N0 + 6 * ((16 : Int) ^ h - (15 : Int) ^ h) * E) +
        6 * (16 : Int) ^ h * E := by omega
    have hident :
        15 * ((15 : Int) ^ h * L N0 + 6 * ((16 : Int) ^ h - (15 : Int) ^ h) * E) +
        6 * (16 : Int) ^ h * E =
        (15 : Int) ^ (h + 1) * L N0 + 6 * ((16 : Int) ^ (h + 1) - (15 : Int) ^ (h + 1)) * E := by
      rw [Int.pow_succ 15 h, Int.pow_succ 16 h, Int.mul_add, Int.add_assoc]
      have h1 : 15 * ((15 : Int) ^ h * L N0) = (15 : Int) ^ h * 15 * L N0 := by
        rw [← Int.mul_assoc, Int.mul_comm 15 ((15 : Int) ^ h)]
      have h2 : 15 * (6 * ((16 : Int) ^ h - (15 : Int) ^ h) * E) + 6 * (16 : Int) ^ h * E =
                6 * ((16 : Int) ^ h * 16 - (15 : Int) ^ h * 15) * E := by
        have ha : 15 * (6 * ((16 : Int) ^ h - (15 : Int) ^ h) * E) =
                  90 * ((16 : Int) ^ h * E) - 90 * ((15 : Int) ^ h * E) := by
          rw [Int.mul_sub, Int.sub_mul, Int.mul_sub]
          have h1' : 15 * (6 * (16 : Int) ^ h * E) = 90 * ((16 : Int) ^ h * E) := by
            rw [Int.mul_assoc 6, ← Int.mul_assoc 15 6]; rfl
          have h2' : 15 * (6 * (15 : Int) ^ h * E) = 90 * ((15 : Int) ^ h * E) := by
            rw [Int.mul_assoc 6, ← Int.mul_assoc 15 6]; rfl
          rw [h1', h2']
        have hb : 6 * (16 : Int) ^ h * E = 6 * ((16 : Int) ^ h * E) := by rw [Int.mul_assoc]
        have hc : 6 * ((16 : Int) ^ h * 16 - (15 : Int) ^ h * 15) * E =
                  96 * ((16 : Int) ^ h * E) - 90 * ((15 : Int) ^ h * E) := by
          rw [Int.mul_sub, Int.sub_mul]
          have h1' : 6 * ((16 : Int) ^ h * 16) * E = 96 * ((16 : Int) ^ h * E) := by
            rw [Int.mul_comm ((16 : Int) ^ h) 16, ← Int.mul_assoc 6 16, Int.mul_assoc (6 * 16)]; rfl
          have h2' : 6 * ((15 : Int) ^ h * 15) * E = 90 * ((15 : Int) ^ h * E) := by
            rw [Int.mul_comm ((15 : Int) ^ h) 15, ← Int.mul_assoc 6 15, Int.mul_assoc (6 * 15)]; rfl
          rw [h1', h2']
        rw [ha, hb, hc]
        omega
      rw [h1, h2]
    omega

-- ============================================================================
-- Section 4: Exact 2-Adic Hensel-Lift Existence of Fixed-Memory Defeat Phases
-- ============================================================================

/-- Exact LTE step for 3: for all k ≥ 1, 3^(2^k) ≡ 1 + 2^(k+2) (mod 2^(k+3)). -/
theorem pow3_pow2_lte (k : Nat) (hk : 1 ≤ k) :
    ∃ q : Nat, 3 ^ (2 ^ k) = 1 + 2 ^ (k + 2) + 2 ^ (k + 3) * q := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, by decide⟩
    | succ k' =>
      rcases ih (by omega) with ⟨q, hq⟩
      have hsq : 3 ^ (2 ^ (k' + 2)) = (3 ^ (2 ^ (k' + 1))) ^ 2 := by
        rw [← Nat.pow_mul, Nat.pow_succ]
      rw [hsq, hq]
      -- Expand (1 + 2^(k'+3) * (1 + 2*q))^2 = 1 + 2^(k'+4)*(1 + 2*q) + 2^(2k'+6)*(1 + 2*q)^2
      let m := k' + 3
      have hpow_m : 2 ^ (k' + 1 + 2) = 2 ^ m := rfl
      have hpow_m1 : 2 ^ (k' + 1 + 3) = 2 * 2 ^ m := by
        show 2 ^ (m + 1) = 2 * 2 ^ m; rw [Nat.pow_succ, Nat.mul_comm]
      have hpow_m2 : 2 ^ (k' + 2 + 3) = 4 * 2 ^ m := by
        show 2 ^ (m + 2) = 4 * 2 ^ m; rw [Nat.pow_succ, Nat.pow_succ]; omega
      have hpow_m1' : 2 ^ (k' + 2 + 2) = 2 * 2 ^ m := by
        show 2 ^ (m + 1) = 2 * 2 ^ m; rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv4 : 4 ∣ 2 ^ m := by
        show 4 ∣ 2 ^ (k' + 3)
        refine ⟨2 ^ (k' + 1), ?_⟩
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      rcases hdiv4 with ⟨c, hc⟩
      refine ⟨q + c * (1 + 2 * q) ^ 2, ?_⟩
      rw [hpow_m, hpow_m1, hpow_m2]
      generalize 2 ^ m = M at hc ⊢
      let t := 1 + 2 * q
      have hfac : 1 + M + 2 * M * q = 1 + M * t := by
        dsimp only [t]
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc, Nat.add_assoc]
      have hsq_exp : ∀ a b : Nat, (1 + a * b) ^ 2 = 1 + 2 * a * b + a * a * b ^ 2 := by
        intro a b
        rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have h1 : a * b + a * b = 2 * a * b := by rw [← Nat.two_mul, ← Nat.mul_assoc]
        have h2 : a * b * (a * b) = a * a * (b * b) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc b, Nat.mul_comm b a, Nat.mul_assoc a, ← Nat.mul_assoc a]
        rw [h2]; omega
      have hmid2 : 2 * M * t = 2 * M + 4 * M * q := by
        dsimp only [t]
        rw [Nat.mul_add, Nat.mul_one]
        have : 2 * M * (2 * q) = 4 * M * q := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 * M) 2, ← Nat.mul_assoc]
        rw [this]
      have hlast2 : M * M * t ^ 2 = 4 * M * (c * t ^ 2) := by
        have h1 : M * M = 4 * M * c := by
          conv => lhs; rhs; rw [hc]
          rw [← Nat.mul_assoc, Nat.mul_comm M 4]
        rw [h1, Nat.mul_assoc]
      rw [hfac, hsq_exp M t, hmid2, hlast2, Nat.mul_add]
      dsimp only [t]
      omega

theorem pow3_odd (r : Nat) : 3 ^ r % 2 = 1 := by
  induction r with
  | zero => decide
  | succ r' ihr => rw [Nat.pow_succ, Nat.mul_mod, ihr]

/-- General 2-adic Hensel lifting for linear congruences A * 3^r + B ≡ 0 (mod 2^m):
    if A is odd and A + B ≡ 0 (mod 8), then ∀ m ≥ 3, ∃ r, 2^m ∣ (A * 3^r + B). -/
theorem hensel_lift_pow3 {A B : Nat} (hAodd : A % 2 = 1) (hbase : (A + B) % 8 = 0) :
    ∀ m, 3 ≤ m → ∃ r : Nat, (A * 3 ^ r + B) % 2 ^ m = 0 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => omega
      | succ m'' =>
        cases m'' with
        | zero =>
          exact ⟨0, by simpa using hbase⟩
        | succ k =>
          rcases ih (by omega) with ⟨r, hr⟩
          have hdiv : 2 ^ (k + 3) ∣ A * 3 ^ r + B := Nat.dvd_of_mod_eq_zero hr
          rcases hdiv with ⟨t, ht⟩
          by_cases ht_even : t % 2 = 0
          · refine ⟨r, ?_⟩
            have hpow : 2 ^ (k + 4) = 2 ^ (k + 3) * 2 := Nat.pow_succ 2 (k + 3)
            rw [ht, hpow]
            have ht2 : t = 2 * (t / 2) := by omega
            rw [ht2, ← Nat.mul_assoc]
            exact Nat.mul_mod_right (2 ^ (k + 3) * 2) (t / 2)
          · rcases pow3_pow2_lte (k + 1) (by omega) with ⟨q, hq⟩
            refine ⟨r + 2 ^ (k + 1), ?_⟩
            rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm (A * 3 ^ r) (3 ^ 2 ^ (k + 1)), hq]
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
            have hstep : A * 3 ^ r + 2 ^ (k + 1 + 2) * (A * 3 ^ r) +
                2 ^ (k + 1 + 3) * q * (A * 3 ^ r) + B =
                2 ^ (k + 3) * (t + A * 3 ^ r + 2 * q * (A * 3 ^ r)) := by
              have h1 : k + 1 + 2 = k + 3 := by omega
              have h2 : 2 ^ (k + 1 + 3) = 2 ^ (k + 3) * 2 := by
                have : k + 1 + 3 = (k + 3) + 1 := by omega
                rw [this, Nat.pow_succ]
              rw [h1, h2]
              rw [Nat.mul_add, Nat.mul_add, ← ht]
              have h3 : 2 ^ (k + 3) * 2 * q * (A * 3 ^ r) =
                        2 ^ (k + 3) * (2 * q * (A * 3 ^ r)) := by
                rw [Nat.mul_assoc (2 ^ (k + 3)), Nat.mul_assoc (2 ^ (k + 3))]
              rw [h3]
              omega
            rw [hstep]
            have hA3odd : (A * 3 ^ r) % 2 = 1 := by
              rw [Nat.mul_mod, hAodd, pow3_odd r]
            have h2q : (2 * q * (A * 3 ^ r)) % 2 = 0 := by
              rw [Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
            have heven : (t + A * 3 ^ r + 2 * q * (A * 3 ^ r)) % 2 = 0 := by omega
            have hpow : 2 ^ (k + 4) = 2 ^ (k + 3) * 2 := Nat.pow_succ 2 (k + 3)
            rw [hpow]
            have h2div : t + A * 3 ^ r + 2 * q * (A * 3 ^ r) =
                2 * ((t + A * 3 ^ r + 2 * q * (A * 3 ^ r)) / 2) := by omega
            rw [h2div, ← Nat.mul_assoc]
            exact Nat.mul_mod_right _ _

/-- Theorem 4.1 (Astra 2-bit Fixed-Memory Defeat Phase):
    For every m ≥ 3, ∃ r such that 2^m ∣ (15 * 3^r + 1). -/
theorem astra_2bit_defeat_phase (m : Nat) (hm : 3 ≤ m) :
    ∃ r : Nat, (15 * 3 ^ r + 1) % 2 ^ m = 0 :=
  hensel_lift_pow3 (A := 15) (B := 1) (by decide) (by decide) m hm

/-- Theorem 4.2 (IP-Agent 2 1-bit Fixed-Memory Defeat Phase):
    For every m ≥ 3, ∃ r such that 2^m ∣ (27 * 3^r + 13). -/
theorem ip2_1bit_defeat_phase (m : Nat) (hm : 3 ≤ m) :
    ∃ r : Nat, (27 * 3 ^ r + 13) % 2 ^ m = 0 :=
  hensel_lift_pow3 (A := 27) (B := 13) (by decide) (by decide) m hm

end HighBitZeroWallAndTargetB
