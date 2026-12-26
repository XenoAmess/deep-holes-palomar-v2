module

public import DeepHoles.EllDefs

@[expose] public section

/-! The odd-by-odd layout replaces a corner unit hole by an elbow. -/
namespace DeepHoles
open Finset

def ellArray (a b : ℕ) : Shape :=
  ((rectAt 0 0 a b).erase (0,0)).image (fun z => (-2*z.1, -2*z.2))

theorem ellArray_card {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (ellArray a b).card = a*b-1 := by
  have h : ((0,0) : Cell) ∈ rectAt 0 0 a b := by rw [mem_rectAt]; dsimp; omega
  unfold ellArray
  rw [card_image_of_injective, card_erase_of_mem h, card_rectAt]
  intro p q eq
  simp only [Prod.mk.injEq] at eq
  exact Prod.ext (by omega) (by omega)

theorem ellArray_sep (a b : ℕ) : separated (ellArray a b) := by
  intro p hp q hq h
  obtain ⟨z,_,rfl⟩ := mem_image.mp hp
  obtain ⟨w,_,rfl⟩ := mem_image.mp hq
  simp only [Near] at h
  rw [Prod.mk.injEq]
  omega

theorem ellArray_verts {x y : ℤ} {a b : ℕ} :
    (x,y) ∈ verts (ellArray a b) ↔
      2-2*(a:ℤ) ≤ x ∧ x ≤ 1 ∧ 2-2*(b:ℤ) ≤ y ∧ y ≤ 1 ∧ (x < 0 ∨ y < 0) := by
  rw [verts, mem_biUnion]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    simp only [mem_erase, mem_rectAt, ne_eq, Prod.ext_iff] at hz
    simp only [mem_box_iff] at h
    omega
  · intro h
    let z : Cell := ((1-x)/2, (1-y)/2)
    refine ⟨_,mem_image.mpr ⟨z,?_,rfl⟩,?_⟩
    · simp only [mem_erase, mem_rectAt, ne_eq, Prod.ext_iff, z]
      omega
    · simp only [mem_box_iff, z]
      omega

/-- Both projections run from the left or bottom edge of the array to the
outer tip of the elbow. Every occupied row meets column zero. -/
theorem ell_odd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ s : Shape, GoodEll s (a*b-1) (2*a+1) (2*b+1) := by
  let v := verts (elbow ∪ ellArray a b)
  have region (x y : ℤ) : (x,y) ∈ v ↔
      2-2*(a:ℤ) ≤ x ∧ x ≤ 2 ∧ 2-2*(b:ℤ) ≤ y ∧ y ≤ 2 ∧
      (x < 2 ∨ 0 ≤ y) ∧ (y < 2 ∨ 0 ≤ x) ∧ (x < 2 ∨ y < 2) := by
    have eq : v = verts elbow ∪ verts (ellArray a b) := union_biUnion
    rw [eq, mem_union, elbow_verts, ellArray_verts]
    omega
  have rows : RowIntervals v := by
    intro y i j z hi hj hiz hzj
    rw [region] at hi hj ⊢
    omega
  have cols : ColIntervals v := by
    intro x i j z hi hj hiz hzj
    rw [region] at hi hj ⊢
    omega
  refine ⟨ellArray a b,ellArray_card ha hb,ellArray_sep a b,?_,rows,cols,?_,?_,?_⟩
  · apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    rw [ellArray_verts] at hx
    rw [elbow_verts] at hy
    omega
  · rintro A ⟨⟨x,y⟩, hp, hA⟩ step ⟨u,w⟩ hq
    have row {d i j : ℤ} (hi : (i,d) ∈ v) (hj : (j,d) ∈ v) (h : A (i,d)) : A (j,d) :=
      Expansion.Segment.propagate (A := fun z => (z,d) ∈ v) (rows d)
        (fun z => A (z,d)) hi h (fun m n hm hn h' hmn hnm =>
          step _ hm _ hn h' ⟨hmn,hnm,by dsimp; omega,by dsimp; omega⟩) hj
    have h₁ : (0,y) ∈ v := by apply (region _ _).mpr; have := (region x y).mp hp; omega
    have h₂ : (0,w) ∈ v := by apply (region _ _).mpr; have := (region u w).mp hq; omega
    apply row h₂ hq
    exact Expansion.Segment.propagate (A := fun z => (0,z) ∈ v) (cols 0)
      (fun z => A (0,z)) h₁ (row hp h₁ hA) (fun m n hm hn h' hmn hnm =>
        step _ hm _ hn h' ⟨by dsimp; omega,by dsimp; omega,hmn,hnm⟩) h₂
  · have sub : xs v ⊆ Icc (2-2*(a:ℤ)) 2 := by
      intro z hz
      obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hz
      exact mem_Icc.mpr ⟨((region x y).mp h).1, ((region x y).mp h).2.1⟩
    exact (card_le_card sub).trans (by rw [Int.card_Icc]; omega)
  · have sub : ys v ⊆ Icc (2-2*(b:ℤ)) 2 := by
      intro z hz
      obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hz
      exact mem_Icc.mpr ⟨((region x y).mp h).2.2.1, ((region x y).mp h).2.2.2.1⟩
    exact (card_le_card sub).trans (by rw [Int.card_Icc]; omega)

end DeepHoles
