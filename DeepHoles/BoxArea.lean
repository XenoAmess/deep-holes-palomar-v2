module

public import DeepHoles.BoxLower
public import DeepHoles.BoxRing
public import DeepHoles.BoxLayout
public import DeepHoles.BoxConnect
public import DeepHoles.BoxFormula
public import DeepHoles.BoxFour
public import DeepHoles.Stability
public import DeepHoles.Padding

@[expose] public section

/-! Exact area for a rectangle prescribed *inside* one deep component.
The same threshold works for the stronger problem in which the rectangle
is a whole hole and all remaining holes are single cells. -/
namespace DeepHoles
open Finset Grid

variable {n k u w : ℕ}

def WithRectangle (p : Shape) (k u w : ℕ) : Prop :=
  Has p (k+1) ∧ ∃ T : Shape, Deep p T ∧ ∃ x y : ℤ, rectAt x y u w ⊆ T

def PureRectangle (p : Shape) (k u w : ℕ) : Prop :=
  Has p (k+1) ∧ ¬ Has p (k+2) ∧
    ∃ (x y : ℤ) (s : Shape), s.card = k ∧
      (∀ T, Ordinary p T ↔ T = rectAt x y u w ∨ ∃ z ∈ s, T = {z}) ∧
      (∀ T, Deep p T ↔ T = rectAt x y u w ∨ ∃ z ∈ s, T = {z})

private theorem realize {x y : ℤ} {s : Shape} {c r : ℕ}
    (hu : 0 < u) (hw : 0 < w) (hs : separated s)
    (hd : Disjoint (verts s) (verts (rectAt x y u w)))
    (hk : s.card = k)
    (hv : Connected Near (verts (rectAt x y u w ∪ s)))
    (hr : RowIntervals (verts (rectAt x y u w ∪ s)))
    (hc : ColIntervals (verts (rectAt x y u w ∪ s)))
    (cx : (xs (verts (rectAt x y u w ∪ s))).card ≤ c)
    (ry : (ys (verts (rectAt x y u w ∪ s))).card ≤ r)
    (hn : 3*k+u+w+2+c+r ≤ n) :
    ∃ p : Shape, Poly p ∧ PureRectangle p k u w ∧ p.card = n := by
  let T := rectAt x y u w
  let H := T ∪ s
  let V := verts H
  let p := dil V \ H
  have ne : H.Nonempty := ⟨(x,y),mem_union_left _ (by rw [mem_rectAt]; dsimp; omega)⟩
  have hcV : V.card = (u+1)*(w+1)+4*k := by
    have e : V = verts T ∪ verts s := union_biUnion
    rw [e,card_union_of_disjoint hd.symm,verts_card hs,hk]
    rw [verts_rectAt _ _ hu hw,card_rectAt]
  have dis : Disjoint T s := by
    refine disjoint_left.mpr fun z hz hzs => ?_
    have h : z ∈ box z := mem_insert_self _ _
    exact disjoint_left.mp hd (mem_biUnion.mpr ⟨z,hzs,h⟩) (mem_biUnion.mpr ⟨z,hz,h⟩)
  have hcH : H.card = u*w+k := by rw [show H = T ∪ s from rfl,card_union_of_disjoint dis, hk,card_rectAt]
  have area : p.card ≤ n := by
    have e := (dil_eq_iff _ (nonempty_verts ne)).mpr ⟨hr,hc,hv⟩
    have f := card_sdiff_add_card_eq_card (self_dil_verts H)
    change (dil V \ H).card + H.card = (dil V).card at f
    rw [show (u+1)*(w+1) = u*w+u+w+1 by ring] at hcV
    change (dil V \ H).card ≤ n
    change (xs V).card ≤ c at cx
    change (ys V).card ≤ r at ry
    change (dil V).card = V.card + (xs V).card + (ys V).card + 1 at e
    omega
  obtain ⟨hp,_,hh⟩ := box_ring hu hw hs hd hv
  obtain ⟨q,hq,hqn,ho,he⟩ := pad_exact hp area
  have de (t : Shape) : Deep q t ↔ t = T ∨ ∃ z ∈ s, t = {z} :=
    (he _).trans (box_deep_iff hu hw hs hd hr hv)
  refine ⟨q,hq,⟨?_,?_,x,y,s,hk,fun t => (ho t).trans (box_ordinary_iff hu hw hs hd hr hv),de⟩,hqn⟩
  · rw [hk] at hh
    obtain ⟨F,hF,hW⟩ := hh
    exact ⟨F,hF,fun t ht => (he t).mpr (hW _ ht)⟩
  · rintro ⟨F,hF,hW⟩
    have sub : F ⊆ insert T (s.image (fun z => ({z} : Shape))) := by
      intro t ht
      rcases (de _).mp (hW _ ht) with h|⟨z,hz,rfl⟩
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert_of_mem (mem_image_of_mem _ hz)
    have h := card_le_card sub
    have hi := card_insert_le T (s.image (fun z => ({z} : Shape)))
    have hj := card_image_le (f := fun z => ({z} : Shape)) (s := s)
    omega

theorem pure_rectangle_iff (hu : 0 < u) (hw : 0 < w) :
    (∃ p : Shape, Poly p ∧ PureRectangle p k u w ∧ p.card = n) ↔ boxCost k u w ≤ n := by
  rw [box_cost_iff hu hw]
  constructor
  · rintro ⟨p,_,⟨hp,_,x,y,s,_,_,hd⟩,rfl⟩
    exact box_lower hu hw hp ((hd _).mpr (Or.inl rfl)) (Subset.refl (rectAt x y u w))
  rintro ⟨c,r,hc,hr,hk,hn⟩
  let i := reserve c (u+1)
  let j := reserve r (w+1)
  obtain ⟨s,hcard,ok,down⟩ := box_ideal (show i ≤ c/2 from Nat.sub_le _ _)
    (show j ≤ r/2 from Nat.sub_le _ _) hk
  have a : ∀ z ∈ s, i ≤ z.1 ∨ j ≤ z.2 := fun z hz => (ok z hz).2.2
  have hi : 2*i ≤ u+1+1 := by unfold i reserve; omega
  have hj : 2*j ≤ w+1+1 := by unfold j reserve; omega
  have hh := layout_connected (show 2 ≤ u+1 by omega) (show 2 ≤ w+1 by omega) hi hj a down
  obtain ⟨hs,sep,dis,cx,ry⟩ := layout_pack (show 2 ≤ u+1 by omega) (show 2 ≤ w+1 by omega)
    hc hr (show i = _ from rfl) (show j = _ from rfl) ok
  let x := -((u+1:ℕ):ℤ)
  let y := -((w+1:ℕ):ℤ)
  have hv : verts (rectAt x y u w ∪ s.image (loc i j)) = layout i j (u+1) (w+1) s := by
    rw [show verts (rectAt x y u w ∪ s.image (loc i j)) =
      verts (rectAt x y u w) ∪ verts (s.image (loc i j)) from union_biUnion,
      verts_rectAt _ _ hu hw]
    rfl
  exact realize (x := x) (y := y) hu hw sep (by rw [verts_rectAt _ _ hu hw]; exact dis)
    (hs.trans hcard) (by rw [hv]; exact hh) (by rw [hv]; exact layout_rows a down)
    (by rw [hv]; exact layout_cols a down) (by rw [hv]; exact cx) (by rw [hv]; exact ry) hn

theorem rectangle_area_iff (hu : 0 < u) (hw : 0 < w) :
    (∃ p : Shape, Poly p ∧ WithRectangle p k u w ∧ p.card = n) ↔ boxCost k u w ≤ n := by
  constructor
  · rintro ⟨p,_,⟨hp,T,ht,x,y,hs⟩,rfl⟩
    exact (box_cost_iff hu hw).mpr (box_lower hu hw hp ht hs)
  · intro hn
    obtain ⟨p,hp,⟨hs,_,x,y,_,_,_,he⟩,hn⟩ := (pure_rectangle_iff hu hw).mpr hn
    exact ⟨p,hp,⟨hs,_,(he _).mpr (.inl rfl),x,y,Subset.refl _⟩,hn⟩

end DeepHoles
