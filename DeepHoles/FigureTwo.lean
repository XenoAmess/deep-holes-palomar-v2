module

public import DeepHoles.EllField
public import DeepHoles.EllStripes
public import DeepHoles.BoxRing
public import DeepHoles.Four
public import DeepHoles.Minimum

@[expose] public section

/-! Figure 2 uses the even layout with a = b = 3 and q = 0. Both panels
translate the coordinates of the construction by (1,1). -/
namespace DeepHoles
open Finset Expansion

def figureTwoUnits : Shape := {(0,3),(3,0),(2,2),(2,4),(4,2),(4,4)}
def figureTwoEmpty : Shape := elbow ∪ figureTwoUnits
def figureTwo : Shape := dil (verts figureTwoEmpty) \ figureTwoEmpty

/-- The six marked blocks are disjoint from each other and from the eight
vertices of the elbow. Their union with those eight vertices is connected. -/
theorem figure_two_layout :
    figureTwoUnits = cluster 3 3 0 ∧ figureTwoUnits.card = 6 ∧
    separated figureTwoUnits ∧ Disjoint (verts figureTwoUnits) (verts elbow) ∧
    (verts elbow).card = 8 ∧ (verts figureTwoUnits).card = 24 ∧
    (verts figureTwoEmpty).card = 32 ∧ (dil (verts figureTwoEmpty)).card = 45 ∧
    RowIntervals (verts figureTwoEmpty) ∧ ColIntervals (verts figureTwoEmpty) ∧
    Connected Near (verts figureTwoEmpty) := by
  have hu : figureTwoUnits = cluster 3 3 0 := by decide +kernel
  have hs := stripe_pack (a:=3) (b:=3) (q:=0) (by decide) (by decide) (by decide)
  rw [← hu] at hs
  obtain ⟨hc,sep,hd⟩ := hs
  have hv : (verts figureTwoEmpty).card = 32 := by
    rw [figureTwoEmpty,show verts (elbow ∪ figureTwoUnits) =
      verts elbow ∪ verts figureTwoUnits from union_biUnion,
      card_union_of_disjoint hd.symm,verts_card sep,hc]
    decide +kernel
  have he : (dil (verts figureTwoEmpty)).card = 45 := by decide +kernel
  refine ⟨hu,hc,sep,hd,by decide +kernel,?_,hv,he,?_⟩
  · rw [verts_card sep,hc]
  · apply (dil_eq_iff _ (card_pos.mp (by rw [hv]; decide))).mp
    rw [hv,he]
    decide +kernel

/-- Exact positions of the dots on the left and of the filled region before
the nine empty cells are removed on the right, in drawing coordinates. -/
theorem figure_two_panels (x y : ℤ) :
    ((x-1,y-1) ∈ verts figureTwoEmpty ↔
      1 ≤ x ∧ x ≤ 6 ∧ 1 ≤ y ∧ y ≤ 6 ∧ (x = 6 → 3 ≤ y) ∧ (y = 6 → 3 ≤ x)) ∧
    ((x-1,y-1) ∈ dil (verts figureTwoEmpty) ↔
      0 ≤ x ∧ x ≤ 6 ∧ 0 ≤ y ∧ y ≤ 6 ∧ (x = 6 → 2 ≤ y) ∧ (y = 6 → 2 ≤ x)) := by
  rw [figureTwoEmpty,figure_two_layout.1]
  change ((x-1,y-1) ∈ field 3 3 0 ↔ _) ∧ ((x-1,y-1) ∈ dil (field 3 3 0) ↔ _)
  have h := mem_field (a:=3) (b:=3) (q:=0) (by decide) (by decide) (by decide)
  simp only [dil_mem,h]
  constructor <;> omega

private theorem figure_two_ring :
    Poly figureTwo ∧ Deep figureTwo elbow ∧ Has figureTwo 7 := by
  have hp : Poly elbow := by
    rw [show elbow = ([(1,0),(0,0),(0,1)] : List Cell).toFinset by decide +kernel]
    apply chain_poly
    unfold Edge
    decide +kernel
  have hr : Poly (dil (verts elbow) \ elbow) := by
    rw [show dil (verts elbow) \ elbow = ([(1,1),(2,1),(2,0),(2,-1),(1,-1),(0,-1),
      (-1,-1),(-1,0),(-1,1),(-1,2),(0,2),(1,2)] : List Cell).toFinset by decide +kernel]
    apply chain_poly
    unfold Edge
    decide +kernel
  obtain ⟨_,hc,sep,hd,_,_,_,_,_,_,hv⟩ := figure_two_layout
  have h := hole_ring hp hr sep hd hv
  rw [hc] at h
  exact h

/-- Every finite hole, even without the depth requirement, is one of the
seven drawn components. Each of these components is deep. -/
theorem figure_two_holes (t : Shape) :
    (Ordinary figureTwo t ↔ t = elbow ∨ ∃ z ∈ figureTwoUnits, t = {z}) ∧
    (Deep figureTwo t ↔ t = elbow ∨ ∃ z ∈ figureTwoUnits, t = {z}) := by
  obtain ⟨_,_,sep,hd,_,_,_,_,hr,_,hv⟩ := figure_two_layout
  have prescribed {t : Shape} : t = elbow ∨ (∃ z ∈ figureTwoUnits, t = {z}) → Deep figureTwo t := by
    rintro (rfl | ⟨z,hz,rfl⟩)
    · exact figure_two_ring.2.1
    have hz' : z ∈ figureTwoEmpty := mem_union_right _ hz
    refine ⟨(seed_deep sep hz).1,disjoint_sdiff.mono_left (singleton_subset_iff.mpr hz'),?_⟩
    intro u hu y hn
    obtain rfl := mem_singleton.mp hu
    by_cases hy : y ∈ figureTwoEmpty
    · rcases mem_union.mp hy with h | h
      · obtain ⟨v,hv₁,hv₂⟩ := near_iff_exists_mem_box.mp hn
        exact (disjoint_left.mp hd (mem_biUnion.mpr ⟨u,hz,hv₁⟩)
          (mem_biUnion.mpr ⟨y,h,hv₂⟩)).elim
      · exact .inl (mem_singleton.mpr (sep _ hz _ h hn).symm)
    · exact .inr (mem_sdiff.mpr ⟨mem_dil_verts.mpr ⟨u,hz',hn⟩,hy⟩)
  have locate : Ordinary figureTwo t → t = elbow ∨ ∃ z ∈ figureTwoUnits, t = {z} := by
    intro ht
    obtain ⟨z,hz⟩ := ht.1.1
    have hdil := ht.subset_of_rows sdiff_subset (dil_rows hr hv)
    have hz' : z ∈ figureTwoEmpty := by
      by_contra h
      exact disjoint_left.mp ht.2.1 hz (mem_sdiff.mpr ⟨hdil hz,h⟩)
    have same {v : Shape} (hv' : Deep figureTwo v) (hzv : z ∈ v) : t = v :=
      Finset.coe_injective (((ordinary_iff_gridComponent.mp ht).at_mem hz).trans
        ((ordinary_iff_gridComponent.mp hv'.ordinary).at_mem hzv).symm)
    rcases mem_union.mp hz' with he | h
    · exact .inl (same figure_two_ring.2.1 he)
    · exact .inr ⟨z,h,same (prescribed (.inr ⟨z,h,rfl⟩)) (mem_singleton_self _)⟩
  exact ⟨⟨locate,fun h => (prescribed h).ordinary⟩,⟨fun h => locate h.ordinary,prescribed⟩⟩

/-- The right panel is a polyomino with exactly seven deep holes, and no
polyomino of the same area can have more. -/
theorem figure_two_maximizer :
    Poly figureTwo ∧ figureTwo.card = 36 ∧ Has figureTwo 7 ∧ ¬ Has figureTwo 8 ∧
    capacity 36 = 7 ∧ ∀ q : Shape, Poly q → q.card = 36 → ∀ h, Has q h → h ≤ 7 := by
  obtain ⟨hp,_,hh⟩ := figure_two_ring
  have area : figureTwo.card = 36 := by
    have h := card_sdiff_add_card_eq_card (self_dil_verts figureTwoEmpty)
    obtain ⟨_,_,_,_,_,_,_,hd,_⟩ := figure_two_layout
    rw [hd,show figureTwoEmpty.card = 9 by decide +kernel] at h
    unfold figureTwo
    omega
  have cap : capacity 36 = 7 := by
    have lo : 7 ≤ capacity 36 := (capacity_spec_sq (by decide)).mpr (by decide)
    have hi : ¬ 8 ≤ capacity 36 := mt (capacity_spec_sq (by decide)).mp (by decide)
    omega
  have bound (q : Shape) (hq : Poly q) (he : q.card = 36) (h : ℕ) (hw : Has q h) : h ≤ 7 :=
    ((maximum_deep (n:=36) (by decide)).mp ⟨q,hq,hw,he⟩).trans cap.le
  exact ⟨hp,area,hh,fun h => (by decide : ¬ 8 ≤ 7) (bound _ hp area _ h),cap,bound⟩

end DeepHoles
