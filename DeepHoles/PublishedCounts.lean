module

public import DeepHoles.Inverse

@[expose] public section

/-!
Numerical comparison with Baralić–Uppal (arXiv:2601.06840v1).
Only the reported counts in Construction 3.1 are compared, independently
of how the diagrams and the instructions for placing cells are interpreted.
-/
namespace DeepHoles

/-- An extra hole costs three cells, with an additional two cells at each
of the four ceiling jumps after the odd square. -/
def offsetFits (a k j : ℕ) : Prop :=
  (0 < j → 3*j+2 ≤ k) ∧ (2*a+1 < j → 3*j+4 ≤ k) ∧
  (4*a+3 < j → 3*j+6 ≤ k) ∧ (6*a+5 < j → 3*j+8 ≤ k)

/-- The criterion includes the next odd square, for a test at the upper endpoint. -/
theorem capacity_block_iff (a k j : ℕ) (hj : j ≤ 8*a+8) :
    (2*a+1)^2+j ≤ capacity (12*a^2+20*a+8+k) ↔ offsetFits a k j := by
  have step (u : ℕ) (lo : (4*a+1+u)^2 < 4*((2*a+1)^2+j))
      (hi : 4*((2*a+1)^2+j) ≤ (4*a+2+u)^2) :
      (2*a+1)^2+j ≤ capacity (12*a^2+20*a+8+k) ↔ 3*j + 2*u ≤ k := by
    have ht : target ((2*a+1)^2+j) (4*a+2+u) :=
      ⟨by omega, by rwa [show 4*a+2+u-1 = 4*a+1+u by omega], hi⟩
    rw [capacity_spec (by omega) ht]
    unfold cost
    constructor <;> intro h <;> nlinarith
  unfold offsetFits
  by_cases h₀ : j < 1
  · rw [step 0 (by nlinarith) (by nlinarith)]
    omega
  by_cases h₁ : j ≤ 2*a+1
  · rw [step 1 (by nlinarith) (by nlinarith)]
    omega
  by_cases h₂ : j ≤ 4*a+3
  · rw [step 2 (by nlinarith) (by nlinarith)]
    omega
  by_cases h₃ : j ≤ 6*a+5
  · rw [step 3 (by nlinarith) (by nlinarith)]
    omega
  rw [step 4 (by nlinarith) (by nlinarith)]
  omega

private theorem count_at_offset (a k j : ℕ) (hj : j < 8*a+8)
    (hl : offsetFits a k j) (hu : ¬ offsetFits a k (j+1)) :
    capacity (12*a^2+20*a+8+k) = (2*a+1)^2+j := by
  have h₀ := (capacity_block_iff a k j hj.le).mpr hl
  have h₁ := mt (capacity_block_iff a k (j+1) hj).mp hu
  omega

/-- The twelve formulas of Construction 3.1, pp. 5–8, in order.
We keep both implications where intervals overlap at `a = 0`.
All floor numerators are nonnegative on the indicated intervals. -/
theorem construction31_counts (a k : ℕ) :
    let N := capacity (12*a^2+20*a+8+k)
    let b := (2*a+1)^2
    (k ≤ 4 → N = b) ∧
    (5 ≤ k → k ≤ 7 → N = b+1) ∧
    (8 ≤ k → k ≤ 6*a+5 → N = b+((k-2)/3)) ∧
    (6*a+6 ≤ k → k ≤ 6*a+9 → N = b+(2*a+1)) ∧
    (6*a+10 ≤ k → k ≤ 6*a+12 → N = b+(2*a+2)) ∧
    (6*a+13 ≤ k → k ≤ 12*a+13 → N = b+(2+(k-10)/3)) ∧
    (12*a+14 ≤ k → k ≤ 12*a+17 → N = b+(4*a+3)) ∧
    (12*a+18 ≤ k → k ≤ 12*a+20 → N = b+(4*a+4)) ∧
    (12*a+21 ≤ k → k ≤ 18*a+21 → N = b+(4+(k-18)/3)) ∧
    (18*a+22 ≤ k → k ≤ 18*a+25 → N = b+(6*a+5)) ∧
    (18*a+26 ≤ k → k ≤ 18*a+28 → N = b+(6*a+6)) ∧
    (18*a+29 ≤ k → k ≤ 24*a+31 → N = b+(6+(k-26)/3)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    refine count_at_offset a k 0 (by omega) ?_ ?_ <;> unfold offsetFits <;> omega
  all_goals
    intro hl hu
    refine count_at_offset a k _ (by omega) ?_ ?_ <;> unfold offsetFits <;> omega

/-- Proposition 6.10 on p. 13 understates both counts by one. -/
theorem prop610_correction (a k : ℕ) (hl : 12*a+18 ≤ k) (hu : k ≤ 12*a+19) :
    capacity (12*a^2+20*a+8+k) = (2*a+1)^2+4*a+4 := by
  have := (construction31_counts a k).2.2.2.2.2.2.2.1 hl (by omega)
  omega

/-- The first bound in Proposition 3.1 (p. 8) and the precise exceptions to
its second bound, after multiplying by three. Replacing the subtracted 9 by
10 suffices throughout the block, with equality at exactly the exceptions. -/
theorem prop31_correction (a k : ℕ) (hu : k ≤ 24*a+31) :
    let N := capacity (12*a^2+20*a+8+k)
    let b := (2*a+1)^2
    b ≤ N ∧ (3*N+9 < 3*b+k ↔ 18*a+25 ≤ k ∧ k%3 = 1) ∧ 3*b+k ≤ 3*N+10 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := construction31_counts a k
  dsimp only
  omega

end DeepHoles
