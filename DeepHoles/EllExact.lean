module

public import DeepHoles.EllOdd
public import DeepHoles.EllField
public import DeepHoles.EllStripes
public import DeepHoles.BoxRing
public import DeepHoles.Four

@[expose] public section

/-! Exact projections and areas of the two explicit elbow layouts. -/
namespace DeepHoles
open Finset Expansion

/-- The polyomino is the dilation with precisely the prescribed cells removed.
Its area is computed before any extension by additional cells. -/
def ExactEll (s : Shape) (k c r : ℕ) : Prop :=
  let H := elbow ∪ s
  let V := verts H
  let P := dil V \ H
  GoodEll s k c r ∧ (xs V).card = c ∧ (ys V).card = r ∧
    V.card - H.card = 3*(k+1)+2 ∧ Poly P ∧ Deep P elbow ∧ Has P (k+1) ∧
    P.card = 3*k+6+c+r

/-- A full row and a full column certify both projections. With interval
columns the full row also connects the entire vertex set. -/
private theorem exact_of_cross {s : Shape} {k c r : ℕ} {x₀ x₁ y₀ y₁ z : ℤ}
    (hk : s.card = k) (sep : separated s) (hd : Disjoint (verts s) (verts elbow))
    (rows : RowIntervals (verts (elbow ∪ s))) (cols : ColIntervals (verts (elbow ∪ s)))
    (bounds : ∀ x y, (x,y) ∈ verts (elbow ∪ s) → x ∈ Ico x₀ x₁ ∧ y ∈ Ico y₀ y₁)
    (row : ∀ x ∈ Ico x₀ x₁, (x,z) ∈ verts (elbow ∪ s))
    (col : ∀ y ∈ Ico y₀ y₁, (z,y) ∈ verts (elbow ∪ s))
    (cx : (Ico x₀ x₁).card = c) (cy : (Ico y₀ y₁).card = r) : ExactEll s k c r := by
  let V := verts (elbow ∪ s)
  have hx : xs V = Ico x₀ x₁ := by
    ext x
    rw [mem_xs']
    exact ⟨fun ⟨y,h⟩ => (bounds x y h).1, fun h => ⟨z,row x h⟩⟩
  have hy : ys V = Ico y₀ y₁ := by
    ext y
    constructor
    · intro h
      obtain ⟨⟨x,w⟩,hw,rfl⟩ := mem_image.mp h
      exact (bounds x w hw).2
    · exact fun h => mem_image.mpr ⟨(z,y),col y h,rfl⟩
  have hv : Connected Near V := by
    refine connected_of_segments ?_ cols ?_
    · intro i j t hi hj lo up
      rw [hx,mem_Ico] at hi hj ⊢
      omega
    · intro x h h'
      rw [hx] at h h'
      exact ⟨z,z,row x h,row _ h',by omega,by omega⟩
  rw [← hx] at cx
  rw [← hy] at cy
  have he : Poly elbow := by
    rw [show elbow = ([(1,0),(0,0),(0,1)] : List Cell).toFinset by decide +kernel]
    apply chain_poly
    unfold Edge
    decide +kernel
  have hsh : Poly (dil (verts elbow) \ elbow) := by
    rw [show dil (verts elbow) \ elbow = ([(1,1),(2,1),(2,0),(2,-1),(1,-1),(0,-1),
      (-1,-1),(-1,0),(-1,1),(-1,2),(0,2),(1,2)] : List Cell).toFinset by decide +kernel]
    apply chain_poly
    unfold Edge
    decide +kernel
  obtain ⟨hp,ht,hh⟩ := hole_ring he hsh sep hd hv
  rw [hk] at hh
  have dis : Disjoint elbow s := by
    refine disjoint_left.mpr fun t ht hs => ?_
    have h : t ∈ box t := mem_insert_self _ _
    exact disjoint_left.mp hd (mem_biUnion.mpr ⟨t,hs,h⟩) (mem_biUnion.mpr ⟨t,ht,h⟩)
  have hcH : (elbow ∪ s).card = 3+k := by
    rw [card_union_of_disjoint dis, elbow_shape.1, hk]
  have hcV : V.card = 8+4*k := by
    rw [show V = verts elbow ∪ verts s from union_biUnion,
      card_union_of_disjoint hd.symm, verts_card sep, hk,
      show (verts elbow).card = 8 by decide +kernel]
  have ne : (elbow ∪ s).Nonempty := he.1.mono subset_union_left
  have area := (dil_eq_iff V (nonempty_verts ne)).mpr ⟨rows,cols,hv⟩
  have sub := card_sdiff_add_card_eq_card (self_dil_verts (elbow ∪ s))
  refine ⟨⟨hk,sep,hd,rows,cols,hv,cx.le,cy.le⟩,cx,cy,?_,hp,ht,hh,?_⟩
  all_goals unfold V at *; omega

/-- The two extra tips of the elbow extend the full row and column through
the origin. This includes the one-hole layout with a = b = 1. -/
theorem ell_odd_exact {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ExactEll (ellArray a b) (a*b-1) (2*a+1) (2*b+1) := by
  have region (x y : ℤ) : (x,y) ∈ verts (elbow ∪ ellArray a b) ↔
      2-2*(a:ℤ) ≤ x ∧ x ≤ 2 ∧ 2-2*(b:ℤ) ≤ y ∧ y ≤ 2 ∧
      (x < 2 ∨ 0 ≤ y) ∧ (y < 2 ∨ 0 ≤ x) ∧ (x < 2 ∨ y < 2) := by
    rw [show verts (elbow ∪ ellArray a b) = verts elbow ∪ verts (ellArray a b)
      from union_biUnion, mem_union, elbow_verts, ellArray_verts]
    omega
  refine exact_of_cross (x₀ := 2-2*(a:ℤ)) (x₁ := 3) (y₀ := 2-2*(b:ℤ)) (y₁ := 3)
    (z := 0) (ellArray_card ha hb) (ellArray_sep a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    rw [ellArray_verts] at hx
    rw [elbow_verts] at hy
    omega
  · intro y i j t hi hj lo up
    rw [region] at hi hj ⊢
    omega
  · intro x i j t hi hj lo up
    rw [region] at hi hj ⊢
    omega
  · intro x y h
    rw [region] at h
    rw [mem_Ico,mem_Ico]
    omega
  · intro x h
    rw [mem_Ico] at h
    rw [region]
    omega
  · intro y h
    rw [mem_Ico] at h
    rw [region]
    omega
  all_goals rw [Int.card_Ico]; omega

/-- The row and column at coordinate two survive both shifted boundary
strips and the removal of the final q interior cells in the top row. -/
theorem ell_even_exact {a b q : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hq : q+3 ≤ a) :
    ExactEll (cluster a b q) (a*b-3-q) (2*a) (2*b) := by
  have region (x y : ℤ) := mem_field ha hb hq x y
  unfold field at region
  obtain ⟨hk,sep,hd⟩ := stripe_pack ha hb hq
  refine exact_of_cross (x₀ := 0) (x₁ := 2*(a:ℤ)) (y₀ := 0) (y₁ := 2*(b:ℤ))
    (z := 2) hk sep hd ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y i j t hi hj lo up
    rw [region] at hi hj ⊢
    omega
  · intro x i j t hi hj lo up
    rw [region] at hi hj ⊢
    omega
  · intro x y h
    rw [region] at h
    rw [mem_Ico,mem_Ico]
    omega
  · intro x h
    rw [mem_Ico] at h
    rw [region]
    omega
  · intro y h
    rw [mem_Ico] at h
    rw [region]
    omega
  all_goals rw [Int.card_Ico]; omega

end DeepHoles
