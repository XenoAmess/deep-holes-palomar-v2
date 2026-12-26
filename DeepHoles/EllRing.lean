module

public import DeepHoles.EllDefs
public import DeepHoles.BoxRing
public import DeepHoles.Four
public import DeepHoles.Padding

@[expose] public section

/-! A connected ring around the L tromino, with any compatible unit holes. -/
namespace DeepHoles
open Finset

private theorem elbow_poly : Poly elbow := by
  rw [show elbow = ([(1,0),(0,0),(0,1)] : List Cell).toFinset by decide +kernel]
  apply chain_poly
  unfold Edge
  decide +kernel

/-- The missing corner (2,2) of the square frame is replaced by (1,1). -/
private theorem elbow_shell_poly : Poly (dil (verts elbow) \ elbow) := by
  rw [show dil (verts elbow) \ elbow = ([(1,1),(2,1),(2,0),(2,-1),(1,-1),(0,-1),
    (-1,-1),(-1,0),(-1,1),(-1,2),(0,2),(1,2)] : List Cell).toFinset by decide +kernel]
  apply chain_poly
  unfold Edge
  decide +kernel

/-- Realize a layout of the L tromino and k isolated cells at every area
at or above the bound supplied by its two vertex projections. -/
theorem ell_attain {s : Shape} {k c r n : ℕ} (hs : GoodEll s k c r)
    (hn : 3*k+6+c+r ≤ n) :
    ∃ p : Shape, Poly p ∧ Has p (k+1) ∧ p.card = n ∧ Deep p elbow := by
  obtain ⟨hk,sep,hd,hr,hc,hv,cx,ry⟩ := hs
  obtain ⟨hp,ht,hh⟩ := hole_ring elbow_poly elbow_shell_poly sep hd hv
  have dis : Disjoint elbow s := by
    refine disjoint_left.mpr fun z hz hzs => ?_
    have h : z ∈ box z := mem_insert_self _ _
    exact disjoint_left.mp hd (mem_biUnion.mpr ⟨z,hzs,h⟩) (mem_biUnion.mpr ⟨z,hz,h⟩)
  have hcH : (elbow ∪ s).card = 3 + k := by
    rw [card_union_of_disjoint dis, elbow_shape.1, hk]
  have hcV : (verts (elbow ∪ s)).card = 8 + 4*k := by
    rw [show verts (elbow ∪ s) = verts elbow ∪ verts s from union_biUnion,
      card_union_of_disjoint hd.symm, verts_card sep, hk,
      show (verts elbow).card = 8 by decide +kernel]
  have area : (dil (verts (elbow ∪ s)) \ (elbow ∪ s)).card ≤ n := by
    have ne : (elbow ∪ s).Nonempty := elbow_poly.1.mono subset_union_left
    have e := (dil_eq_iff _ (nonempty_verts ne)).mpr ⟨hr,hc,hv⟩
    have f := card_sdiff_add_card_eq_card (self_dil_verts (elbow ∪ s))
    omega
  obtain ⟨q,hq,hqn,_,he⟩ := pad_exact hp area
  rw [hk] at hh
  obtain ⟨F,hF,hW⟩ := hh
  exact ⟨q,hq,⟨F,hF,fun t h => (he t).mpr (hW t h)⟩,hqn,(he elbow).mpr ht⟩

end DeepHoles
