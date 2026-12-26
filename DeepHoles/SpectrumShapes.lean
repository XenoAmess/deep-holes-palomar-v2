module

public import DeepHoles.EllDefs
public import DeepHoles.BoxConsequences

@[expose] public section

/-! Connected shapes whose two projection sizes sum to at most four. -/

namespace DeepHoles
open Finset

/-- Connectivity makes each coordinate projection an interval, so its
cardinality equals the corresponding side length of the bounding rectangle. -/
private theorem bounding_rect {s : Shape} (hs : Poly s) :
    ∃ x y : ℤ, s ⊆ rectAt x y (xs s).card (ys s).card := by
  have hc : Connected Near s := by
    intro A start step
    apply hs.2 A start
    intro a ha b hb h e
    exact step a ha b hb h (by unfold Edge at e; unfold Near; omega)
  obtain ⟨x, hx⟩ := xs_interval hs.1 hc
  obtain ⟨y, hy⟩ := ys_interval hs.1 hc
  refine ⟨x, y, ?_⟩
  intro z hz
  have zx : z.1 ∈ xs s := mem_image_of_mem _ hz
  have zy : z.2 ∈ ys s := mem_image_of_mem _ hz
  rw [hx, mem_Icc] at zx
  rw [hy, mem_Icc] at zy
  rw [mem_rectAt]
  omega

/-- A two-cell set projecting onto two rows and two columns has no edge. -/
private theorem three_of_two_axes {s : Shape} (hs : Poly s)
    (hx : (xs s).card = 2) (hy : (ys s).card = 2) : 3 ≤ s.card := by
  have hle : (xs s).card ≤ s.card := card_image_le
  by_contra! h
  have ix : Set.InjOn Prod.fst (s : Set Cell) :=
    card_image_iff.mp (show (xs s).card = s.card by omega)
  have iy : Set.InjOn Prod.snd (s : Set Cell) :=
    card_image_iff.mp (show (ys s).card = s.card by omega)
  obtain ⟨a, ha⟩ := hs.1
  have all := hs.2 (· = a) ⟨a, ha, rfl⟩ (by
    intro u hu v hv he e
    rcases e with e | e
    · exact (ix hu hv e.1).symm.trans he
    · exact (iy hu hv e.1).symm.trans he)
  have sub : s ⊆ {a} := fun z hz => mem_singleton.mpr (all z hz)
  have := card_le_card sub
  rw [card_singleton] at this
  omega

/-- Up to orientations the possibilities are a cell, domino, straight
tromino, elbow, or two-by-two square. -/
theorem five_shapes {s : Shape} (hs : Poly s) (hp : (xs s).card + (ys s).card ≤ 4) :
    IsElbow s ∨ ∃ (u w : ℕ) (x y : ℤ), 0 < u ∧ 0 < w ∧ u+w ≤ 4 ∧ s = rectAt x y u w := by
  obtain ⟨x, y, sub⟩ := bounding_rect hs
  have hx : 0 < (xs s).card := card_pos.mpr (hs.1.image _)
  have hy : 0 < (ys s).card := card_pos.mpr (hs.1.image _)
  by_cases full : (xs s).card * (ys s).card ≤ s.card
  · exact .inr ⟨_, _, x, y, hx, hy, hp,
      eq_of_subset_of_card_le sub (by rwa [card_rectAt])⟩
  have hx' : (xs s).card ≠ 1 := by
    intro eq
    rw [eq, one_mul] at full
    exact full card_image_le
  have hy' : (ys s).card ≠ 1 := by
    intro eq
    rw [eq, mul_one] at full
    exact full card_image_le
  have hx₂ : (xs s).card = 2 := by omega
  have hy₂ : (ys s).card = 2 := by omega
  have := three_of_two_axes hs hx₂ hy₂
  rw [hx₂, hy₂] at full
  exact .inl ⟨by omega, hx₂, hy₂⟩

/-- The three cells of an elbow occupy all but one corner of a two-by-two square. -/
theorem ell_description {s : Shape} (hs : Poly s) (he : IsElbow s) :
    ∃ (x y : ℤ) (z : Cell), z ∈ rectAt x y 2 2 ∧ s = (rectAt x y 2 2).erase z := by
  obtain ⟨x, y, sub⟩ := bounding_rect hs
  rw [he.2.1, he.2.2] at sub
  have lt : s.card < (rectAt x y 2 2).card := by
    rw [he.1, card_rectAt]
    decide
  obtain ⟨z, hz, hzs⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨x, y, z, hz, eq_of_subset_of_card_le ?_ ?_⟩
  · intro a ha
    exact mem_erase.mpr ⟨fun eq => hzs (eq ▸ ha), sub ha⟩
  · rw [card_erase_of_mem hz, card_rectAt, he.1]

end DeepHoles
