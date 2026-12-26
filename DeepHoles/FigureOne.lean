module

public import DeepHoles.Cross
public import DeepHoles.Symmetry

@[expose] public section

/-! The two seven-hole minimizers in Figure 1, in the coordinates of the drawing.
The left panel has x = 1 and the right panel has x = 2. -/
namespace DeepHoles.FigureOne
open Finset

/-- The six common dots and the movable dot on the top row of holes. -/
def centers (x : ℤ) : Shape :=
  insert (x,5) (({1,3,5} : Finset ℤ) ×ˢ {1,3})

/-- The lower seven-by-five rectangle and the three-by-two cap, with dots removed. -/
def occupied (x : ℤ) : Shape :=
  ((Icc 0 6 ×ˢ Icc 0 4) ∪ (Icc (x-1) (x+1) ×ˢ Icc 5 6)) \ centers x

private theorem mem_vertices (x i j : ℤ) :
    (i,j) ∈ verts (centers x) ↔
      (1 ≤ i ∧ i ≤ 6 ∧ 1 ≤ j ∧ j ≤ 4) ∨
      (x ≤ i ∧ i ≤ x+1 ∧ 5 ≤ j ∧ j ≤ 6) := by
  have base : verts (({1,3,5} : Finset ℤ) ×ˢ {1,3}) = Icc 1 6 ×ˢ Icc 1 4 := by
    decide +kernel
  unfold verts at base
  rw [centers, verts, biUnion_insert, base]
  simp only [mem_union, mem_box_iff, mem_product, mem_Icc]
  omega

/-- The occupied cells drawn in either panel agree with the extremal recipe. -/
theorem expands (x : ℤ) (hx : x = 1 ∨ x = 2) :
    occupied x = dil (verts (centers x)) \ centers x := by
  ext ⟨i,j⟩
  rw [occupied, mem_sdiff, mem_sdiff]
  refine and_congr ?_ Iff.rfl
  simp only [mem_union, mem_product, mem_Icc, Expansion.dil_mem, mem_vertices]
  omega

private theorem sep (x : ℤ) : separated (centers x) := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc hn
  simp only [centers, mem_insert, mem_product, mem_singleton, Prod.mk.injEq] at ha hc
  simp only [Near, Prod.mk.injEq] at hn ⊢
  omega

/-- Both panels attain the minimum, and the indicated dots give exactly
the ordinary holes and exactly the deep holes. -/
theorem minimizers (x : ℤ) (hx : x = 1 ∨ x = 2) :
    (centers x).card = 7 ∧ (occupied x).card = 34 ∧ Minimizes (occupied x) 7 ∧
    (∀ s : Shape, Ordinary (occupied x) s ↔ ∃ z ∈ centers x, s = {z}) ∧
    (∀ s : Shape, Deep (occupied x) s ↔ ∃ z ∈ centers x, s = {z}) := by
  have ht : target 7 6 := by unfold target; decide
  have count : (centers x).card = 7 := by
    rcases hx with rfl | rfl <;> decide +kernel
  have proj : (xs (verts (centers x))).card + (ys (verts (centers x))).card = 2*6 := by
    rcases hx with rfl | rfl <;> decide +kernel
  have hr : RowIntervals (verts (centers x)) := by
    simp only [RowIntervals, mem_vertices]
    intros
    omega
  have hc : ColIntervals (verts (centers x)) := by
    simp only [ColIntervals, mem_vertices]
    intros
    omega
  have hn := connected_of_cross (sep x) (count.symm ▸ ht) proj hr hc
  have hm : Minimizes (occupied x) 7 :=
    (extremal_iff ht).mpr ⟨centers x, ⟨count, sep x, proj, hr, hc, hn⟩, expands x hx⟩
  refine ⟨count, (minimizes_iff.mp hm).2.2.trans at_33.2.2, hm, ?_⟩
  rw [expands x hx]
  exact ⟨fun _ => ordinary_iff (sep x) hr hc hn, fun _ => deep_singleton_iff (sep x) hr hc hn⟩

/-- The right panel has holes in two parity classes, unlike the left. -/
theorem noncongruent : ¬ Congruent (occupied 1) (occupied 2) := by
  have recover (x : ℤ) (hx : x = 1 ∨ x = 2) (p : Cell) :
      p ∈ centers x ↔ Deep (occupied x) {p} := by
    rw [(minimizers x hx).2.2.2.2]
    simp
  have aligned : UniformParity (centers 1) := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc
    simp only [centers, mem_insert, mem_product, mem_singleton, Prod.mk.injEq] at ha hc
    dsimp
    omega
  intro h
  have shifted := (congr_centers h (recover 1 (.inl rfl)) (recover 2 (.inr rfl))).mp aligned
  exact absurd (shifted (1,1) (by decide) (2,5) (by decide)).1 (by decide)

end DeepHoles.FigureOne
