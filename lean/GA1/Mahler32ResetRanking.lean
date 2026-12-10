import GA1.Mahler32Reserve

namespace GA1.Mahler32ResetRanking

open GA1.Mahler32Reserve

/-- Every cut of a purely even block is a reset. Both ends can be
placed in the zero residue class of an arbitrary modulus. -/
theorem zero_block_resets (m k : ℕ) :
    seedOrbit (2 ^ k * m) k = 3 ^ k * m ∧
      reserve (fun j => seedOrbit (2 ^ k * m) j % 2) k = (2 : ℤ) ^ k := by
  have head (n l : ℕ) : seedOrbit (2 ^ (n + l) * m) n = 2 ^ l * (3 ^ n * m) := by
    induction n generalizing l with
    | zero => simp [seedOrbit]
    | succ n ih =>
      rw [show n + 1 + l = n + (l + 1) by omega, seedOrbit, ih, pow_succ 2 l]
      rw [nextSeed]
      have h : 2 ^ l * 2 * (3 ^ n * m) = 2 * (2 ^ l * (3 ^ n * m)) := by ring
      rw [h, pow_succ 3 n]
      have hm : 3 ^ n * 3 * m = 3 * (3 ^ n * m) := by ring
      rw [hm, show 2 ^ l * (3 * (3 ^ n * m)) = 3 * (2 ^ l * (3 ^ n * m)) by ring]
      omega
  constructor
  · simpa using head k 0
  · have all (n : ℕ) (hn : n ≤ k) :
        reserve (fun j => seedOrbit (2 ^ k * m) j % 2) n = (2 : ℤ) ^ n := by
      induction n with
      | zero => simp [reserve]
      | succ n ih =>
        have hk : k = n + ((k - (n + 1)) + 1) := by omega
        have hstate := head n ((k - (n + 1)) + 1)
        rw [← hk] at hstate
        have hd : seedOrbit (2 ^ k * m) n % 2 = 0 := by
          rw [hstate, pow_succ]
          exact Nat.mod_eq_zero_of_dvd ⟨2 ^ (k - (n + 1)) * (3 ^ n * m), by ring⟩
        rw [reserve, ih (by omega), hd, Nat.cast_zero, mul_zero, sub_zero, pow_succ]
        exact min_eq_right (by
          have hp : (0 : ℤ) ≤ 2 ^ n := by positivity
          linarith)
    exact all k le_rfl

/-- A relation constant in the sufficiently steep cone on one residue
fiber cannot be both well founded and sound for all reset paths. -/
theorem cone_completion_not_wellFounded (R : ℕ → ℕ → Prop) (m B : ℕ) (hm : 0 < m)
    (sound : ∀ G k, 0 < G → 0 < k →
      reserve (fun j => seedOrbit G j % 2) k = (2 : ℤ) ^ k →
      R (seedOrbit G k) G)
    (stable : ∀ x y u v : ℕ,
      0 < x → 0 < u → m ∣ x → m ∣ y → m ∣ u → m ∣ v →
      B * (x + 1) ≤ y → B * (u + 1) ≤ v → (R y x ↔ R v u)) :
    ¬ WellFounded R := by
  have bound (i : ℕ) : (i + 1) * 4 ^ i ≤ 9 ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ]
      calc
        (i + 1 + 1) * (4 ^ i * 4) ≤ ((i + 1) * 4 ^ i) * 9 := by
          have h : (i + 1 + 1) * 4 ≤ (i + 1) * 9 := by omega
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            Nat.mul_le_mul_right (4 ^ i) h
        _ ≤ 9 ^ i * 9 := Nat.mul_le_mul_right 9 ih
  let k := 2 * (2 * B + 1)
  let x := 2 ^ k * m
  let y := 3 ^ k * m
  have hx : 0 < x := by dsimp [x]; positivity
  have hxy : B * (x + 1) ≤ y := by
    have hb := Nat.mul_le_mul_right m (bound (2 * B + 1))
    have hp2 : (2 : ℕ) ^ k = 4 ^ (2 * B + 1) := by rw [show k = 2 * (2 * B + 1) from rfl, pow_mul]; rfl
    have hp3 : (3 : ℕ) ^ k = 9 ^ (2 * B + 1) := by rw [show k = 2 * (2 * B + 1) from rfl, pow_mul]; rfl
    rw [← hp2, ← hp3, mul_assoc] at hb
    change _ * x ≤ y at hb
    calc
      B * (x + 1) ≤ B * (x + x) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (2 * B + 1 + 1) * x := by
        rw [Nat.mul_add]
        nlinarith only [show 0 ≤ x by omega]
      _ ≤ y := hb
  have hmx : m ∣ x := dvd_mul_left _ _
  have hmy : m ∣ y := dvd_mul_left _ _
  obtain ⟨he, hr⟩ := zero_block_resets m k
  have hs := sound x k hx (by dsimp [k]; omega) hr
  rw [he] at hs
  intro hw
  have impossible (u : ℕ) : 0 < u → m ∣ u → False := by
    induction u using hw.induction with
    | h u ih =>
      intro hu hmu
      let v := m * (B * (u + 1) + 1)
      have hv : 0 < v := by dsimp [v]; positivity
      have hmv : m ∣ v := dvd_mul_right _ _
      have hc : B * (u + 1) ≤ v := by
        have ht := Nat.mul_le_mul_right (B * (u + 1) + 1) (show 1 ≤ m by omega)
        simpa [v] using (Nat.le_succ _).trans (by simpa using ht)
      exact ih v ((stable x y u v hx hu hmx hmy hmu hmv hxy hc).mp hs) hv hmv
  exact impossible m hm (dvd_refl m)


/-- High common congruence precision forces two independently chosen bounded
rational anchors to move by the exact affine block map. -/
theorem moving_anchor_lock {g g' s t p q q' a a' M : ℤ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : 0 ≤ p) (hspan : t + p ≤ s)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hq : a ≤ q) (hq' : a' ≤ q')
    (hstep : t * g' = s * g + p)
    (hleft : M ∣ q * g + a) (hright : M ∣ t * (q' * g' + a'))
    (hheight : s * q * q' < M) :
    s * a * q' = t * a' * q + p * q * q' := by
  let E := s * a * q' - (t * a' * q + p * q * q')
  let H := s * q * q'
  have hq0 := ha.trans hq
  have hq'0 := ha'.trans hq'
  have he : E = s * q' * (q * g + a) - q * (t * (q' * g' + a')) := by
    dsimp [E]
    linear_combination (q * q') * hstep
  have hd : M ∣ E := by
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hleft _) (dvd_mul_of_dvd_right hright _)
  have h₁ : 0 ≤ s * a * q' := by positivity
  have h₂ : s * a * q' ≤ H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hs) hq'0
  have h₃ : 0 ≤ t * a' * q + p * q * q' := by positivity
  have h₄ : t * a' * q + p * q * q' ≤ H := calc
    _ ≤ t * q' * q + p * q * q' :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' ht) hq0) le_rfl
    _ = (t + p) * q * q' := by ring
    _ ≤ H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hspan hq0) hq'0
  have hab : -H ≤ E ∧ E ≤ H := by
    change -H ≤ s * a * q' - (t * a' * q + p * q * q') ∧
      s * a * q' - (t * a' * q + p * q * q') ≤ H
    omega
  have hz : E = 0 := by
    by_cases hE : 0 ≤ E
    · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hE (hab.2.trans_lt hheight) hd
    · have hneg : -E = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega)
        (by change H < M at hheight; omega) (dvd_neg.mpr hd)
      omega
  dsimp [E] at hz
  omega

end GA1.Mahler32ResetRanking
