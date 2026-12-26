module

public import DeepHoles.Escape
public import DeepHoles.Four

@[expose] public section

/-! A 25-cell witness for seven ordinary holes in the opening example.
Two of the empty components have a common corner. -/
namespace DeepHoles
open Finset

namespace OrdinaryExample

private def filled : Shape :=
  (Icc 0 5 ×ˢ Icc 0 5) \ {(0,0),(0,5),(5,0),(5,5)}

private def units : Shape :=
  {(1,1),(1,3),(2,2),(2,4),(3,1),(4,2),(4,4)}

private def board : Shape := filled \ units

private def holes : Finset Shape := units.image (fun z => {z})

/-- An edge walk covering every occupied cell. -/
private theorem connected : Poly board := by
  rw [show board = ([(0,1),(0,2),(1,2),(0,2),(0,3),(0,4),(1,4),(1,5),(2,5),(3,5),
    (4,5),(3,5),(3,4),(3,3),(2,3),(3,3),(3,2),(3,3),(4,3),(5,3),(5,4),(5,3),
    (5,2),(5,1),(4,1),(4,0),(3,0),(2,0),(2,1),(2,0),(1,0)] : List Cell).toFinset
    by decide +kernel]
  apply chain_poly
  unfold Edge
  decide +kernel

private theorem isolated {z : Cell} (hz : z ∈ units) : Ordinary board {z} := by
  have sides : ∀ x ∈ units,
      ({(x.1-1,x.2),(x.1+1,x.2),(x.1,x.2-1),(x.1,x.2+1)} : Shape) ⊆ board := by
    decide +kernel
  refine ⟨?_, disjoint_sdiff.mono_left (singleton_subset_iff.mpr hz), ?_⟩
  · simpa using (chain_poly (x:=z) (l:=[]) (by simp))
  · intro x hx y e
    obtain rfl := mem_singleton.mp hx
    right
    apply sides x hz
    simp only [Edge, mem_insert, mem_singleton, Prod.ext_iff] at e ⊢
    omega

private theorem all_holes (t : Shape) : Ordinary board t ↔ t ∈ holes := by
  rw [holes, mem_image]
  constructor
  · intro ht
    have rows : RowIntervals filled := by
      simp only [RowIntervals, filled, mem_sdiff, mem_product, mem_Icc,
        mem_insert, mem_singleton, Prod.mk.injEq]
      intros
      omega
    obtain ⟨z,hz⟩ := ht.1.1
    have hu : z ∈ units := by
      by_contra h
      exact disjoint_left.mp ht.2.1 hz
        (mem_sdiff.mpr ⟨ht.subset_of_rows sdiff_subset rows hz,h⟩)
    exact ⟨z,hu,Finset.coe_injective
      (((ordinary_iff_gridComponent.mp (isolated hu)).at_mem (mem_singleton_self z)).trans
        ((ordinary_iff_gridComponent.mp ht).at_mem hz).symm)⟩
  · rintro ⟨z,hz,rfl⟩
    exact isolated hz

private theorem shallow {x y : Cell} (hy : y ∈ units) (hne : x ≠ y) (hn : Near x y) :
    ¬ Deep board {x} := by
  intro hd
  have hp := (hd.2.2 x (mem_singleton_self x) y hn).resolve_left
    (fun h => hne (mem_singleton.mp h).symm)
  exact (mem_sdiff.mp hp).2 hy

end OrdinaryExample

open OrdinaryExample

/-- The 25-cell example has seven ordinary holes, including two distinct
singletons meeting at a vertex. Neither singleton is deep. -/
theorem ordinary_corner :
    ∃ (p : Shape) (F : Finset Shape), Poly p ∧ p.card = 25 ∧ F.card = 7 ∧
      (∀ t : Shape, Ordinary p t ↔ t ∈ F) ∧
      ∃ x y z : Cell, x ≠ y ∧ {x} ∈ F ∧ {y} ∈ F ∧ z ∈ box x ∧ z ∈ box y ∧
        ¬ Deep p {x} ∧ ¬ Deep p {y} := by
  refine ⟨board, holes, connected, by decide +kernel, by decide +kernel, all_holes,
    (1,1),(2,2),(2,2),by decide,by decide,by decide,by decide,by decide,?_,?_⟩
  · exact shallow (y:=(2,2)) (by decide) (by decide) (by unfold Near; decide)
  · exact shallow (y:=(1,1)) (by decide) (by decide) (by unfold Near; decide)

theorem ordinary_example :
    ∃ (p : Shape) (F : Finset Shape), Poly p ∧ p.card = 25 ∧ F.card = 7 ∧
      ∀ t : Shape, Ordinary p t ↔ t ∈ F := by
  obtain ⟨p,F,hp,hc,hF,ht,_⟩ := ordinary_corner
  exact ⟨p,F,hp,hc,hF,ht⟩

end DeepHoles
