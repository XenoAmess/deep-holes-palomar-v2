module

public import DeepHoles.BoxDefs

@[expose] public section

/-! Choosing the unit-hole slots outside a reserved corner rectangle. -/
namespace DeepHoles
open Finset

/-- We can stop after any prescribed number of available slots, always taking
a slot of least coordinate sum. The chosen set is a lower ideal relative to
the available slots, including when one of the rectangles is empty. -/
theorem box_ideal {a b i j k : ℕ} (hi : i ≤ a) (hj : j ≤ b) (hk : k + i*j ≤ a*b) :
    ∃ s : Finset (ℕ × ℕ), s.card = k ∧
      (∀ z ∈ s, z.1 < a ∧ z.2 < b ∧ (i ≤ z.1 ∨ j ≤ z.2)) ∧
      (∀ z ∈ s, ∀ q : ℕ × ℕ, q.1 ≤ z.1 → q.2 ≤ z.2 → i ≤ q.1 ∨ j ≤ q.2 → q ∈ s) := by
  let slots := (range a ×ˢ range b) \ (range i ×ˢ range j)
  have mem (z : ℕ × ℕ) :
      z ∈ slots ↔ z.1 < a ∧ z.2 < b ∧ (i ≤ z.1 ∨ j ≤ z.2) := by
    simp only [slots, mem_sdiff, mem_product, mem_range]
    omega
  have count : slots.card + i*j = a*b := by
    simpa only [card_product, card_range] using
      card_sdiff_add_card_eq_card (product_subset_product (range_mono hi) (range_mono hj))
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨s, hc, hmem, hdown⟩ := ih (by omega)
    have left : (slots \ s).Nonempty := sdiff_nonempty_of_card_lt_card (by omega)
    obtain ⟨z, hz, hmin⟩ := (slots \ s).exists_min_image (fun p => p.1 + p.2) left
    obtain ⟨havail, hnew⟩ := mem_sdiff.mp hz
    refine ⟨insert z s, by rw [card_insert_of_notMem hnew, hc], ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact (mem x).mp havail
      · exact hmem x h
    · intro x hx q h₁ h₂ hq
      rcases mem_insert.mp hx with rfl | h
      · by_cases old : q ∈ s
        · exact mem_insert_of_mem old
        have bounds := (mem x).mp havail
        have hsum : x.1 + x.2 ≤ q.1 + q.2 :=
          hmin q (mem_sdiff.mpr ⟨(mem q).mpr ⟨by omega, by omega, hq⟩, old⟩)
        exact mem_insert.mpr (.inl (Prod.ext (by omega) (by omega)))
      · exact mem_insert_of_mem (hdown x h q h₁ h₂ hq)

end DeepHoles
