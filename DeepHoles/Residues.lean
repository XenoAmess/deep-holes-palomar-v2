module

public import DeepHoles.Inverse

@[expose] public section

/-!
The four progressions where the continuous bound overshoots, and their
intersection with the cases listed on pp. 13–14 of arXiv:2601.06840v1.
-/

namespace DeepHoles

/-- Block coordinates in §6, with `0 ≤ k ≤ 24*a+31`. -/
def blockArea (a k : ℕ) := 12*a^2 + 20*a + 8 + k

/-- Each row gives the first and last possible offsets and the step-three class. -/
def gapOffsets (a k : ℕ) : Prop :=
  (4 ≤ k ∧ k ≤ 3*a+1 ∧ k%3 = 1) ∨
  (6*a+9 ≤ k ∧ k ≤ 9*a+9 ∧ k%3 = 0) ∨
  (12*a+17 ≤ k ∧ k ≤ 15*a+17 ∧ k%3 = 2) ∨
  (18*a+25 ≤ k ∧ k ≤ 21*a+25 ∧ k%3 = 1)

private theorem block_gap_rows {a k h r : ℕ} (hk : k ≤ 24*a+31)
    (hlo : r^2 < 4*h) (hhi : 16*h ≤ (2*r+1)^2)
    (he : blockArea a k = 3*h+2*(r+1)) :
    r = 4*a+2 ∨ r = 4*a+3 ∨ r = 4*a+4 ∨ r = 4*a+5 := by
  unfold blockArea at he
  have hr₁ : 4*a+2 ≤ r := by
    by_contra! hlt
    have := Nat.pow_le_pow_left (show 2*r+1 ≤ 8*a+3 by omega) 2
    linarith
  have hr₂ : r ≤ 4*a+5 := by
    by_contra! hgt
    have := Nat.pow_le_pow_left (show 4*a+6 ≤ r by omega) 2
    linarith
  omega

theorem capacity_gap_offsets {a k : ℕ} (hk : k ≤ 24*a+31) :
    capacity (blockArea a k) < upper (blockArea a k) ↔ gapOffsets a k := by
  rw [capacity_gap_iff (by unfold blockArea; omega)]
  constructor
  · rintro ⟨h, r, hlo, hhi, he⟩
    have rows := block_gap_rows hk hlo hhi he
    unfold gapOffsets
    unfold blockArea at he
    rcases rows with rfl | rfl | rfl | rfl <;>
      ring_nf at hlo hhi he <;> omega
  · rintro (h₁ | h₂ | h₃ | h₄)
    · refine ⟨(blockArea a k - 2*(4*a+3))/3, 4*a+2, ?_⟩
      unfold blockArea
      ring_nf
      omega
    · refine ⟨(blockArea a k - 2*(4*a+4))/3, 4*a+3, ?_⟩
      unfold blockArea
      ring_nf
      omega
    · refine ⟨(blockArea a k - 2*(4*a+5))/3, 4*a+4, ?_⟩
      unfold blockArea
      ring_nf
      omega
    · refine ⟨(blockArea a k - 2*(4*a+6))/3, 4*a+5, ?_⟩
      unfold blockArea
      ring_nf
      omega

instance gapOffsetsDecidable (a k : ℕ) : Decidable (gapOffsets a k) := by
  unfold gapOffsets
  infer_instance

/-- This includes the offsets left open after Theorem 6.8. -/
theorem capacity_by_offsets {a k : ℕ} (hk : k ≤ 24*a+31) :
    capacity (blockArea a k) =
      upper (blockArea a k) - (if gapOffsets a k then 1 else 0) := by
  have hb := capacity_bounds (blockArea a k)
  have hg := capacity_gap_offsets hk
  split
  · rename_i h
    have := hg.mpr h
    omega
  · rename_i h
    have := mt hg.mp h
    omega

/-- Integer floor in the normalization of Theorem 6.8. -/
theorem upper_floor (n : ℕ) :
    (upper n : ℤ) = ⌊(n : ℝ)/3 - 4/9 * Real.sqrt (3*n+1) + 5/9⌋ := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3*n+1 by positivity)
  unfold upper
  rw [Int.natCast_floor_eq_floor (by nlinarith [sq_nonneg (Real.sqrt (3*n+1)-2)])]
  congr 1
  ring

/-- The corrected expression in the notation of p. 14, for every offset. -/
theorem capacity_floor_by_offsets {a k : ℕ} (hk : k ≤ 24*a+31) :
    let n := blockArea a k
    (capacity n : ℤ) =
      ⌊(n : ℝ)/3 - 4/9 * Real.sqrt (3*n+1) + 5/9⌋ - (if gapOffsets a k then 1 else 0) := by
  dsimp only
  rw [← upper_floor]
  have hb := capacity_bounds (blockArea a k)
  have he := capacity_by_offsets hk
  split
  · rename_i h
    rw [ite_eq_left h] at he
    have := (capacity_gap_offsets hk).mpr h
    omega
  · rename_i h
    rw [ite_eq_right h] at he
    omega

/-- The cases claiming equality with `upper` in Theorem 6.8, p. 14. -/
def listed68 (a k : ℕ) : Prop :=
  k ≤ 3 ∨
  (5 ≤ k ∧ k ≤ 6) ∨
  (8 ≤ k ∧ k ≤ 4*a+3 ∧ k%3 ≠ 1) ∨
  (4*a+4 ≤ k ∧ k ≤ 6*a+7) ∨
  k = 6*a+10 ∨
  (6*a+13 ≤ k ∧ k ≤ 9*a+8 ∧ k%3 ≠ 0) ∨
  (9*a+10 ≤ k ∧ k ≤ 12*a+16) ∨
  (12*a+18 ≤ k ∧ k ≤ 12*a+19) ∨
  (12*a+21 ≤ k ∧ k ≤ 16*a+8 ∧ k%3 ≠ 2) ∨
  (16*a+19 ≤ k ∧ k ≤ 18*a+23) ∨
  k = 18*a+26 ∨
  (18*a+29 ≤ k ∧ k ≤ 20*a+24 ∧ k%3 ≠ 1) ∨
  (20*a+25 ≤ k ∧ k ≤ 24*a+31)

/-- Exactly the failures of the equality in Theorem 6.8. -/
theorem conflict68_iff (a k : ℕ) :
    listed68 a k ∧ capacity (blockArea a k) ≠ upper (blockArea a k) ↔
      ∃ s : ℕ, s ≤ a/3 ∧ k + 3*s = 21*a+25 := by
  have hb := (capacity_bounds (blockArea a k)).1
  constructor
  · rintro ⟨hl, he⟩
    have hg := (capacity_gap_offsets (a := a) (k := k)
      (by unfold listed68 at hl; omega)).mp (lt_of_le_of_ne hb he)
    unfold listed68 at hl
    unfold gapOffsets at hg
    exact ⟨(21*a+25-k)/3, by omega⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨by unfold listed68; omega,
      ne_of_lt ((capacity_gap_offsets (by omega)).mpr (by unfold gapOffsets; omega))⟩

/-- On each conflict, the discrepancy is exactly one. -/
theorem conflict68 {a s : ℕ} (hs : s ≤ a/3) :
    let k := 21*a+25-3*s
    listed68 a k ∧ upper (blockArea a k) = capacity (blockArea a k)+1 := by
  intro k
  obtain ⟨hl, he⟩ := (conflict68_iff a k).mpr ⟨s, hs, by unfold k; omega⟩
  have := capacity_bounds (blockArea a k)
  exact ⟨hl, by omega⟩

/-- The *different* formula in Theorem 6.7 is valid on its entire interval.
Use integer division to account for the negative numerator at `a = 0, k = 25`. -/
theorem capacity67 {a k : ℕ} (h₁ : 20*a+25 ≤ k) (h₂ : k ≤ 24*a+31) :
    (capacity (blockArea a k) : ℤ) = (2*(a : ℤ)+1)^2 + 6 + ((k : ℤ)-26)/3 := by
  have hn : 0 < blockArea a k := by unfold blockArea; omega
  let h := (2*a+1)^2 + (k-8)/3
  have h₃ : 4*h ≤ (4*a+6)^2 := by unfold h; ring_nf; omega
  have h₄ : (4*a+5)^2 < 4*(h+1) := by unfold h; ring_nf; omega
  have hlo : h ≤ capacity (blockArea a k) := by
    apply (capacity_spec_ceil hn).mpr
    have ht := ceil_twice_sqrt_le.mpr h₃
    unfold cost blockArea
    unfold h at ht ⊢
    ring_nf at ht ⊢
    omega
  have hhi : ¬ h+1 ≤ capacity (blockArea a k) := by
    rw [capacity_spec_ceil hn]
    have ht := mt ceil_twice_sqrt_le.mp (not_le.mpr h₄)
    unfold cost blockArea
    unfold h at ht ⊢
    ring_nf at ht ⊢
    omega
  rw [show capacity (blockArea a k) = h by omega]
  unfold h
  have hc : ((2*a+1 : ℕ) : ℤ) = 2*(a : ℤ)+1 := by push_cast; rfl
  rw [Nat.cast_add, Nat.cast_pow, hc]
  omega

theorem capacity67_floor {a k : ℕ} (h₁ : 20*a+25 ≤ k) (h₂ : k ≤ 24*a+31) :
    (capacity (blockArea a k) : ℤ) =
      (2*(a : ℤ)+1)^2 + 6 + ⌊((k : ℝ)-26)/3⌋ := by
  have he := Int.floor_div_natCast (((k : ℤ)-26 : ℤ) : ℝ) 3
  rw [Int.floor_intCast] at he
  push_cast at he
  rw [he, capacity67 h₁ h₂]

/-- Both numerical values throughout the infinite family of discrepancies. -/
theorem conflict68_values {a s : ℕ} (hs : s ≤ a/3) :
    let n := blockArea a (21*a+25-3*s)
    capacity n = 4*a^2 + 11*a + 6 - s ∧ upper n = 4*a^2 + 11*a + 7 - s := by
  have hh := capacity67 (a := a) (k := 21*a+25-3*s) (by omega) (by omega)
  have he := (conflict68 hs).2
  have hx : (2*(a : ℤ)+1)^2 = 4*(a : ℤ)^2 + 4*(a : ℤ) + 1 := by ring
  rw [hx, ← Nat.cast_pow] at hh
  dsimp only
  omega

/-- At the areas too small for block coordinates, both bounds give zero. -/
theorem capacity_small {n : ℕ} (hn : 0 < n) (hs : n ≤ 7) :
    capacity n = 0 ∧ upper n = 0 := by
  have h₁ : ¬ 1 ≤ upper n := by
    rw [upper_spec hn]
    have := Nat.pow_le_pow_left (show n-(3*1+1) ≤ 3 by omega) 2
    omega
  have := capacity_bounds n
  omega

private theorem block_before {a b k l : ℕ} (hab : a < b) (hk : k ≤ 24*a+31) :
    blockArea a k < blockArea b l := by
  have := Nat.pow_le_pow_left (show a+1 ≤ b from hab) 2
  unfold blockArea
  linarith

/-- The area blocks give coordinates for precisely the range starting at eight. -/
theorem block_coordinates {n : ℕ} (hn : 8 ≤ n) :
    ∃! c : ℕ × ℕ, n = blockArea c.1 c.2 ∧ c.2 ≤ 24*c.1+31 := by
  have hex : ∃ a k : ℕ, n = blockArea a k ∧ k ≤ 24*a+31 := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨0, 0, by decide, by decide⟩
    | succ n _ ih =>
      obtain ⟨a, k, rfl, hk⟩ := ih
      rcases hk.eq_or_lt with he | hl
      · subst k
        exact ⟨a+1, 0, by unfold blockArea; ring, by omega⟩
      · exact ⟨a, k+1, by unfold blockArea; omega, by omega⟩
  obtain ⟨a, k, rfl, hk⟩ := hex
  refine ⟨(a,k), ⟨rfl, hk⟩, ?_⟩
  rintro ⟨b, l⟩ ⟨he, hl⟩
  change blockArea a k = blockArea b l at he
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (ne_of_lt (block_before hab hk) he).elim
  · unfold blockArea at he
    rw [show l = k by omega]
  · exact (ne_of_lt (block_before hba hl) he.symm).elim

/-- The first failed equality among the listed offsets has area 33. -/
theorem first_conflict68 :
    IsLeast {n : ℕ | ∃ a k : ℕ, n = blockArea a k ∧ listed68 a k ∧
      capacity n ≠ upper n} 33 := by
  constructor
  · refine ⟨0, 25, rfl, ?_, ?_⟩
    · unfold listed68
      omega
    · rw [upper_33, capacity_33]
      decide
  · rintro n ⟨a, k, rfl, hl, he⟩
    obtain ⟨s, hs, hk⟩ := (conflict68_iff a k).mp ⟨hl, he⟩
    unfold blockArea
    omega

end DeepHoles
