module

public import DeepHoles.BoxPacking
public import DeepHoles.Maximizers
public import DeepHoles.Minimum

@[expose] public section

/-! Lower bound when one of the deep components contains a prescribed rectangle. -/
namespace DeepHoles
open Finset

/-- The witnesses in Has need not include T. Adjoin T before charging the
actual projection sizes, and use one representative of every other witness. -/
theorem box_lower {p T : Shape} {x y : ℤ} {k u w : ℕ} (hu : 0 < u) (hw : 0 < w)
    (hp : Has p (k+1)) (ht : Deep p T) (hsub : rectAt x y u w ⊆ T) :
    ∃ c r : ℕ, u+1 ≤ c ∧ w+1 ≤ r ∧
      k + reserve c (u+1) * reserve r (w+1) ≤ c/2*(r/2) ∧
      3*k+u+w+2+c+r ≤ p.card := by
  obtain ⟨F,hF,hf⟩ := hp
  let G := insert T F
  have hm : T ∈ G := mem_insert_self _ _
  have hc : k+1 ≤ G.card := hF ▸ card_le_card (subset_insert T F)
  have hg : Witness p G := by
    intro t h
    rcases mem_insert.mp h with rfl|h
    · exact ht
    · exact hf t h
  have he : Witness p (G.erase T) := fun _ h => hg _ (mem_of_mem_erase h)
  obtain ⟨s,hs,hn,hss⟩ := pick_cells he
  have hk : k ≤ s.card := by rw [hn,card_erase_of_mem hm]; omega
  let V := verts (G.biUnion id)
  have hv : verts s ⊆ V := biUnion_subset_biUnion_of_subset_left box
    (hss.trans (biUnion_subset_biUnion_of_subset_left id (erase_subset T G)))
  have hr : verts (rectAt x y u w) ⊆ V := biUnion_subset_biUnion_of_subset_left box
    (fun _ ha => mem_biUnion.mpr ⟨T, hm, hsub ha⟩)
  have hd : Disjoint (verts s) (verts (rectAt x y u w)) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨q,hq,hzq⟩ := mem_biUnion.mp hz
    obtain ⟨t,h,Gt⟩ := mem_biUnion.mp (hss hq)
    exact disjoint_left.mp (deep_disjoint (he t h) ht (mem_erase.mp h).1)
      (mem_biUnion.mpr ⟨q,Gt,hzq⟩) (biUnion_subset_biUnion_of_subset_left box hsub hz')
  obtain ⟨cx,cy,cap⟩ := box_packing hs hv hu hw hr hd
  refine ⟨(xs V).card,(ys V).card,cx,cy,(Nat.add_le_add_right hk _).trans cap,?_⟩
  obtain ⟨ax,ay⟩ := rectAt_dims x y hu hw
  have hx : u ≤ (xs T).card := ax ▸ card_le_card (image_subset_image (f := Prod.fst) hsub)
  have hy : w ≤ (ys T).card := ay ▸ card_le_card (image_subset_image (f := Prod.snd) hsub)
  have hcharge := single_le_sum (f := fun t => (xs t).card + (ys t).card - 2)
    (fun _ _ => Nat.zero_le _) hm
  have hi := projection_increment hg
  obtain ⟨t,H⟩ := target_exists (show 0 < G.card by omega)
  obtain ⟨_,_,_,hb,ha⟩ := witness_constraints H hg
  unfold V
  omega

end DeepHoles
