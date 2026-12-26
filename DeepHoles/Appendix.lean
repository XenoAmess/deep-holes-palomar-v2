module

public import DeepHoles.Minimum
public import DeepHoles.PublishedCounts
public import DeepHoles.Residues

@[expose] public section

/-! The four progressions in Theorem A.1 and the threshold table, its
eight inverse ranges and the sharp bound in Proposition A.3. -/
namespace DeepHoles

private theorem gap_column {a k j u : ℕ} (hu : 0 < u) (he : k = 3*j+2*u-1)
    (hlo : (4*a+1+u)^2 < 4*((2*a+1)^2+j))
    (hhi : 16*((2*a+1)^2+j) ≤ (8*a+3+2*u)^2) :
    upper (blockArea a k) = (2*a+1)^2+j ∧
    target ((2*a+1)^2+j) (2*(2*a+1)+u) := by
  have ht : target ((2*a+1)^2+j) (2*(2*a+1)+u) := by
    refine ⟨by omega, ?_, ?_⟩
    · rwa [show 2*(2*a+1)+u-1 = 4*a+1+u by omega]
    · nlinarith
  have hn : 0 < blockArea a k := by unfold blockArea; omega
  have hk : blockArea a k = 3*((2*a+1)^2+j)+2*(2*(2*a+1)+u) := by
    unfold blockArea
    ring_nf
    omega
  have hb : (2*a+1)^2+j ≤ upper (blockArea a k) := by
    rw [upper_spec hn]
    refine ⟨by omega, ?_⟩
    rwa [show blockArea a k - (3*((2*a+1)^2+j)+1) = 8*a+3+2*u by omega]
  have hc : ¬ (2*a+1)^2+j ≤ capacity (blockArea a k) := by
    rw [capacity_spec hn ht]
    unfold cost
    omega
  have := capacity_bounds (blockArea a k)
  exact ⟨by omega, ht⟩

/-- First progression, empty when the block index is zero. -/
theorem gap_row_one (a k : ℕ) :
    (4 ≤ k ∧ k ≤ 3*a+1 ∧ k%3 = 1 ↔
      ∃! j : ℕ, 1 ≤ j ∧ j ≤ a ∧ k = 3*j+2*1-1) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ a → k = 3*j+2*1-1 →
      upper (blockArea a k) = (2*a+1)^2+j ∧ target ((2*a+1)^2+j) (2*(2*a+1)+1)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    exact ⟨(k-1)/3, by omega, fun _ _ => by omega⟩
  · rintro ⟨j,hj,_⟩
    omega
  · intro j hl hh he
    refine gap_column (by omega) he ?_ ?_ <;> ring_nf <;> omega

/-- Second progression. -/
theorem gap_row_two (a k : ℕ) :
    (6*a+9 ≤ k ∧ k ≤ 9*a+9 ∧ k%3 = 0 ↔
      ∃! j : ℕ, 2*a+2 ≤ j ∧ j ≤ 3*a+2 ∧ k = 3*j+2*2-1) ∧
    (∀ j : ℕ, 2*a+2 ≤ j → j ≤ 3*a+2 → k = 3*j+2*2-1 →
      upper (blockArea a k) = (2*a+1)^2+j ∧ target ((2*a+1)^2+j) (2*(2*a+1)+2)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    exact ⟨(k-3)/3, by omega, fun _ _ => by omega⟩
  · rintro ⟨j,hj,_⟩
    omega
  · intro j hl hh he
    refine gap_column (by omega) he ?_ ?_ <;> ring_nf <;> omega

/-- Third progression. -/
theorem gap_row_three (a k : ℕ) :
    (12*a+17 ≤ k ∧ k ≤ 15*a+17 ∧ k%3 = 2 ↔
      ∃! j : ℕ, 4*a+4 ≤ j ∧ j ≤ 5*a+4 ∧ k = 3*j+2*3-1) ∧
    (∀ j : ℕ, 4*a+4 ≤ j → j ≤ 5*a+4 → k = 3*j+2*3-1 →
      upper (blockArea a k) = (2*a+1)^2+j ∧ target ((2*a+1)^2+j) (2*(2*a+1)+3)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    exact ⟨(k-5)/3, by omega, fun _ _ => by omega⟩
  · rintro ⟨j,hj,_⟩
    omega
  · intro j hl hh he
    refine gap_column (by omega) he ?_ ?_ <;> ring_nf <;> omega

/-- Fourth progression. -/
theorem gap_row_four (a k : ℕ) :
    (18*a+25 ≤ k ∧ k ≤ 21*a+25 ∧ k%3 = 1 ↔
      ∃! j : ℕ, 6*a+6 ≤ j ∧ j ≤ 7*a+6 ∧ k = 3*j+2*4-1) ∧
    (∀ j : ℕ, 6*a+6 ≤ j → j ≤ 7*a+6 → k = 3*j+2*4-1 →
      upper (blockArea a k) = (2*a+1)^2+j ∧ target ((2*a+1)^2+j) (2*(2*a+1)+4)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    exact ⟨(k-7)/3, by omega, fun _ _ => by omega⟩
  · rintro ⟨j,hj,_⟩
    omega
  · intro j hl hh he
    refine gap_column (by omega) he ?_ ?_ <;> ring_nf <;> omega

/-- The four rows give the exact least area for each additional hole count. -/
theorem block_thresholds (a j : ℕ) :
    let G := g ((2*a+1)^2+j)
    (1 ≤ j → j ≤ 2*a+1 → G = blockArea a (3*j+2)) ∧
    (2*a+2 ≤ j → j ≤ 4*a+3 → G = blockArea a (3*j+4)) ∧
    (4*a+4 ≤ j → j ≤ 6*a+5 → G = blockArea a (3*j+6)) ∧
    (6*a+6 ≤ j → j ≤ 8*a+8 → G = blockArea a (3*j+8)) := by
  obtain ⟨t, ht⟩ := target_exists (show 0 < (2*a+1)^2+j by positivity)
  have least (d : ℕ) (hj : j ≤ 8*a+8) (hd : 0 < d)
      (h₁ : offsetFits a d j) (h₂ : ¬ offsetFits a (d-1) j) :
      g ((2*a+1)^2+j) = blockArea a d := by
    have bound (k : ℕ) : cost ((2*a+1)^2+j) t ≤ blockArea a k ↔ offsetFits a k j :=
      (capacity_spec (by unfold blockArea; omega) ht).symm.trans (capacity_block_iff a k j hj)
    have hu := (bound d).mpr h₁
    have hl := mt (bound (d-1)).mp h₂
    rw [g_eq ht]
    unfold blockArea at hu hl ⊢
    omega
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro hl hu
    refine least _ (by omega) (by omega) ?_ ?_ <;> unfold offsetFits <;> omega

/-- The old block starts at its odd square. The last threshold in row four
is exactly the first area of the next block. -/
theorem block_threshold_endpoints (a : ℕ) :
    g ((2*a+1)^2) = blockArea a 0 ∧
    (2*a+1)^2 + (8*a+8) = (2*a+3)^2 ∧
    g ((2*a+3)^2) = blockArea a (24*a+32) ∧
    blockArea a (24*a+32) = blockArea (a+1) 0 := by
  have ht : target ((2*a+1)^2) (4*a+2) := by
    refine ⟨by omega, ?_, by nlinarith⟩
    rw [show 4*a+2-1 = 4*a+1 by omega]
    nlinarith [Nat.zero_le a]
  have he : (2*a+1)^2 + (8*a+8) = (2*a+3)^2 := by ring
  refine ⟨?_, he, ?_, by unfold blockArea; ring⟩
  · rw [g_eq ht]
    unfold cost blockArea
    ring
  · rw [← he, (block_thresholds a (8*a+8)).2.2.2 (by omega) le_rfl]
    congr 1
    omega

/-- Moving to the next row costs five cells, including the step from the
initial square. Every step within a row costs three. -/
theorem block_threshold_step (a j : ℕ) (hj : j < 8*a+8) :
    g ((2*a+1)^2+(j+1)) = g ((2*a+1)^2+j) +
      (if j = 0 ∨ j = 2*a+1 ∨ j = 4*a+3 ∨ j = 6*a+5 then 5 else 3) := by
  have h₀ := (block_threshold_endpoints a).1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := block_thresholds a j
  obtain ⟨h₅,h₆,h₇,h₈⟩ := block_thresholds a (j+1)
  unfold blockArea at *
  by_cases hz : j = 0
  · subst j
    rw [ite_eq_left (Or.inl rfl)]
    simp only [Nat.add_zero] at *
    omega
  split <;> omega

/-- Equation (16). The four floor numerators are nonnegative on their
respective ranges. Each floor incorporates its initial bridge case. -/
theorem capacity_short (a k : ℕ) :
    let j := capacity (blockArea a k) - (2*a+1)^2
    (k ≤ 4 → j = 0) ∧
    (5 ≤ k → k ≤ 6*a+5 → j = (k-2)/3) ∧
    (6*a+6 ≤ k → k ≤ 6*a+9 → j = 2*a+1) ∧
    (6*a+10 ≤ k → k ≤ 12*a+13 → j = (k-4)/3) ∧
    (12*a+14 ≤ k → k ≤ 12*a+17 → j = 4*a+3) ∧
    (12*a+18 ≤ k → k ≤ 18*a+21 → j = (k-6)/3) ∧
    (18*a+22 ≤ k → k ≤ 18*a+25 → j = 6*a+5) ∧
    (18*a+26 ≤ k → k ≤ 24*a+31 → j = (k-8)/3) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := construction31_counts a k
  unfold blockArea
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The first bridge and the following constant range overlap precisely at
these two offsets. The common count there is two. -/
theorem construction31_overlap (a k : ℕ) :
    ((5 ≤ k ∧ k ≤ 7) ∧ (6*a+6 ≤ k ∧ k ≤ 6*a+9) ↔ a = 0 ∧ (k = 6 ∨ k = 7)) ∧
    (a = 0 → k = 6 ∨ k = 7 → capacity (blockArea a k) = 2) := by
  refine ⟨by omega, ?_⟩
  rintro rfl hk
  have h := (construction31_counts 0 k).2.1 (by omega) (by omega)
  simpa [blockArea] using h

/-- The uniform bound in Proposition A.3, with equality precisely at the
offsets where the previous constant fails. -/
theorem prop31_sharp (a k : ℕ) (hk : k ≤ 24*a+31) :
    let N : ℝ := capacity (blockArea a k)
    let b : ℝ := (2*(a : ℝ)+1)^2
    b + k/3 - 10/3 ≤ N ∧
    (b + k/3 - 10/3 = N ↔ 18*a+25 ≤ k ∧ k%3 = 1) := by
  let N := capacity (blockArea a k)
  let b := (2*a+1)^2
  have hu : 3*b+k ≤ 3*N+10 := (prop31_correction a k hk).2.2
  have he : 3*N+9 < 3*b+k ↔ 18*a+25 ≤ k ∧ k%3 = 1 := (prop31_correction a k hk).2.1
  have he' : 3*b+k = 3*N+10 ↔ 18*a+25 ≤ k ∧ k%3 = 1 := by omega
  have h₁ : 3*(2*(a : ℝ)+1)^2+k ≤ 3*(N : ℝ)+10 := by exact_mod_cast hu
  have h₂ : 3*(2*(a : ℝ)+1)^2+k = 3*(N : ℝ)+10 ↔ 18*a+25 ≤ k ∧ k%3 = 1 := by
    exact_mod_cast he'
  change (2*(a : ℝ)+1)^2 + k/3 - 10/3 ≤ N ∧
    ((2*(a : ℝ)+1)^2 + k/3 - 10/3 = N ↔ 18*a+25 ≤ k ∧ k%3 = 1)
  refine ⟨by linarith, ?_⟩
  rw [← h₂]
  constructor <;> intro h <;> linarith

/-- The sharp constant is attained in every block at the end of range seven. -/
theorem prop31_equality_witness (a : ℕ) :
    (2*(a : ℝ)+1)^2 + (18*a+25)/3 - 10/3 = capacity (blockArea a (18*a+25)) := by
  have h := (prop31_sharp a (18*a+25) (by omega)).2.mpr (by omega)
  push_cast at h
  exact h

end DeepHoles
