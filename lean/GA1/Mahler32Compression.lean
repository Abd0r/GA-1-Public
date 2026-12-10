import GA1.Mahler32VariableMotifs

namespace GA1.Mahler32Compression

/-- The elapsed time and the two complementary weighted gap numerators. -/
def clocks (b : ℕ → Bool) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | n + 1 =>
    let (t, A, B) := clocks b n
    if b n then (t + 4, 81 * A, 81 * B + 2 ^ t)
    else (t + 3, 27 * A + 2 ^ t, 27 * B)

/-- Both clock numerators and both elapsed powers give an exact partition. -/
theorem clocks_partition (b : ℕ → Bool) (n : ℕ) :
    let (t, A, B) := clocks b n
    19 * A + 65 * B + 2 ^ t = 3 ^ t := by
  induction n with
  | zero => norm_num [clocks]
  | succ n ih =>
    rcases h : clocks b n with ⟨t, A, B⟩
    cases hb : b n <;> simp [clocks, h, hb, pow_add] at *
    · omega
    · omega

/-- Unrolling a genuine gap orbit uses the same two complementary numerators. -/
theorem clocks_orbit (b : ℕ → Bool) (G : ℕ → ℕ)
    (step : ∀ n, if b n then 16 * G (n + 1) = 81 * G n + 27
      else 8 * G (n + 1) = 27 * G n + 9) (n : ℕ) :
    let (t, A, B) := clocks b n
    2 ^ t * G n = 3 ^ t * G 0 + 9 * A + 27 * B := by
  induction n with
  | zero => simp [clocks]
  | succ n ih =>
    rcases h : clocks b n with ⟨t, A, B⟩
    cases hb : b n <;> simp [clocks, h, hb, pow_add] at ih ⊢
    · have hs' : 8 * G (n + 1) = 27 * G n + 9 := by simpa [hb] using step n
      calc
        _ = 2 ^ t * (8 * G (n + 1)) := by ring
        _ = 2 ^ t * (27 * G n + 9) := by rw [hs']
        _ = 27 * (2 ^ t * G n) + 9 * 2 ^ t := by ring
        _ = _ := by rw [ih]; ring
    · have hs' : 16 * G (n + 1) = 81 * G n + 27 := by simpa [hb] using step n
      calc
        _ = 2 ^ t * (16 * G (n + 1)) := by ring
        _ = 2 ^ t * (81 * G n + 27) := by rw [hs']
        _ = 81 * (2 ^ t * G n) + 27 * 2 ^ t := by ring
        _ = _ := by rw [ih]; ring

/-- The primitive vector used for the complementary-clock Subspace Theorem has no
common prime divisor, including primes outside the prescribed places. -/
theorem clocks_primitive (b : ℕ → Bool) (n d : ℕ)
    (h₀ : d ∣ 3 ^ (clocks b n).1)
    (h₁ : d ∣ 19 * (clocks b n).2.1)
    (h₂ : d ∣ 65 * (clocks b n).2.2) : d = 1 := by
  rcases h : clocks b n with ⟨t, A, B⟩
  simp [h] at h₀ h₁ h₂
  have he := clocks_partition b n
  simp [h] at he
  have ha : d ∣ 19 * A + 65 * B := Nat.dvd_add h₁ h₂
  have hb : d ∣ (19 * A + 65 * B) + 2 ^ t := he ▸ h₀
  have hd : d ∣ 2 ^ t := (Nat.dvd_add_iff_right ha).mpr hb
  have hp : Nat.Coprime (2 ^ t) (3 ^ t) :=
    (by decide : Nat.Coprime 2 3).pow t t
  apply Nat.dvd_one.mp
  exact hp ▸ Nat.dvd_gcd hd h₀

/-- The endpoint equation obtained after removing the affine fixed point of each gap. -/
theorem clocks_shifted (b : ℕ → Bool) (G : ℕ → ℕ)
    (step : ∀ n, if b n then 16 * G (n + 1) = 81 * G n + 27
      else 8 * G (n + 1) = 27 * G n + 9) (n : ℕ) :
    let (t, A, B) := clocks b n
    72 * A + (65 * G 0 + 27) * 3 ^ t = (65 * G n + 27) * 2 ^ t ∧
      72 * B + (19 * G n + 9) * 2 ^ t = (19 * G 0 + 9) * 3 ^ t := by
  rcases h : clocks b n with ⟨t, A, B⟩
  have ho := clocks_orbit b G step n
  have hp := clocks_partition b n
  simp only [h] at ho hp ⊢
  constructor <;> nlinarith only [ho, hp]

/-- Real tails of the gap-3 clock separate the two first symbols, so a repeated
tail value determines equal gap words at every subsequent offset. -/
theorem clock_tail_injective (b : ℕ → Bool) (u : ℕ → ℝ)
    (bounds : ∀ n, 0 ≤ u n ∧ u n ≤ 27 / 19)
    (step : ∀ n, u n = if b n then (16 / 81) * u (n + 1)
      else 1 + (8 / 27) * u (n + 1))
    {i j : ℕ} (h : u i = u j) (k : ℕ) :
    b (i + k) = b (j + k) := by
  have transition (m n : ℕ) (he : u m = u n) :
      b m = b n ∧ u (m + 1) = u (n + 1) := by
    have hm := step m
    have hn := step n
    have hbm := bounds (m + 1)
    have hbn := bounds (n + 1)
    rcases hbm with ⟨hm₀, hm₁⟩
    rcases hbn with ⟨hn₀, hn₁⟩
    cases h₁ : b m <;> cases h₂ : b n <;> simp [h₁, h₂] at hm hn ⊢
    all_goals linarith only [he, hm, hn, hm₀, hm₁, hn₀, hn₁]
  have eq_tail : ∀ l, u (i + l) = u (j + l) := by
    intro l
    induction l with
    | zero => simpa using h
    | succ l ih => exact (transition _ _ ih).2
  exact (transition _ _ (eq_tail k)).1

/-- The real gap-3 series is exactly the normalized finite numerator plus its tail. -/
theorem clock_tail_partition (b : ℕ → Bool) (u : ℕ → ℝ)
    (step : ∀ n, u n = if b n then (16 / 81) * u (n + 1)
      else 1 + (8 / 27) * u (n + 1)) (n : ℕ) :
    let (t, A, _) := clocks b n
    u 0 = 27 * (A : ℝ) / 3 ^ t + (2 / 3 : ℝ) ^ t * u n := by
  induction n with
  | zero => simp [clocks]
  | succ n ih =>
    rcases h : clocks b n with ⟨t, A, B⟩
    have hs := step n
    cases hb : b n <;> simp [clocks, h, hb, pow_add] at ih hs ⊢
    all_goals
      rw [ih, hs, div_pow]
      norm_num
      have hn : (3 : ℝ) ^ t ≠ 0 := by positivity
      field_simp [hn]
    ring

end GA1.Mahler32Compression
