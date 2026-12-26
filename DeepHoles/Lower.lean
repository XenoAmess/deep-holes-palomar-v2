module

public import DeepHoles.Separation
public import DeepHoles.Packing
public import DeepHoles.Expansion

@[expose] public section

/-! A lower bound for arbitrary finite sets of occupied cells. It measures
non-unit holes, projection excess and unused cells separately. -/
namespace DeepHoles
open Finset

def largeCount (F : Finset Shape) : ℕ := (F.filter fun s => 1 < s.card).card

theorem self_dil_verts (s : Shape) : s ⊆ dil (verts s) := by
  intro x hx
  exact mem_dil_verts.mpr ⟨x, hx, by unfold Near; omega⟩

theorem nonempty_verts {s : Shape} (hs : s.Nonempty) : (verts s).Nonempty := by
  obtain ⟨x,hx⟩ := hs
  exact ⟨x,mem_biUnion.mpr ⟨x,hx,by simp [box]⟩⟩

private theorem one_hole_increment {s : Shape} (hs : s.Nonempty) :
    s.card + 3 + (if 1 < s.card then 1 else 0) ≤ (verts s).card := by
  have v := verts_bound s hs
  have h₁ : 0 < (xs s).card := card_pos.mpr (hs.image _)
  have h₂ : 0 < (ys s).card := card_pos.mpr (hs.image _)
  split
  · rename_i h
    by_contra! hbad
    have hx : (xs s).card ≤ 1 := by omega
    have hy : (ys s).card ≤ 1 := by omega
    apply (not_le_of_gt h)
    refine card_le_one.mpr fun a ha b hb => Prod.ext ?_ ?_
    · exact card_le_one_iff.mp hx (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    · exact card_le_one_iff.mp hy (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  · omega

theorem holes_increment {p : Shape} {F : Finset Shape} (hw : Witness p F) :
    (F.biUnion id).card + 3*F.card + largeCount F ≤ (verts (F.biUnion id)).card := by
  induction F using Finset.induction_on with
  | empty => simp [largeCount]
  | @insert s F hn ih =>
    have h₀ := hw s (mem_insert_self s F)
    have hr : Witness p F := fun t ht => hw t (mem_insert_of_mem ht)
    have hd : Disjoint (verts s) (verts (F.biUnion id)) := by
      refine disjoint_left.mpr ?_
      intro z hz hv
      obtain ⟨x,hx,hz'⟩ := mem_biUnion.mp hv
      obtain ⟨t,ht,htx⟩ := mem_biUnion.mp hx
      have hne : s ≠ t := by rintro rfl; contradiction
      exact disjoint_left.mp (deep_disjoint h₀ (hr t ht) hne) hz
        (mem_biUnion.mpr ⟨x, htx, hz'⟩)
    have h₁ := ih hr
    have h₂ := one_hole_increment h₀.1.1
    have h₃ := card_union_le s (F.biUnion id)
    have he : largeCount (insert s F) =
        largeCount F + (if 1 < s.card then 1 else 0) := by
      unfold largeCount
      rw [filter_insert]
      split
      · rw [card_insert_of_notMem (by simp [hn])]
      · simp
    rw [he, card_insert_of_notMem hn, biUnion_insert, id_eq]
    have hu : verts (s ∪ F.biUnion id) = verts s ∪ verts (F.biUnion id) :=
      union_biUnion
    rw [hu,card_union_of_disjoint hd]
    omega

theorem forced_cells {p : Shape} {F : Finset Shape} (hw : Witness p F) :
    dil (verts (F.biUnion id)) \ F.biUnion id ⊆ p := by
  intro y hy
  obtain ⟨hy', hn⟩ := mem_sdiff.mp hy
  obtain ⟨x,hx,hnr⟩ := mem_dil_verts.mp hy'
  obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
  exact ((hw s hs).2.2 x hx y hnr).resolve_left
    (fun h => hn (mem_biUnion.mpr ⟨s,hs,h⟩))

theorem target_positive {h t : ℕ} (ht : target h t) : 0 < h := by
  have := ht.2.1
  omega

theorem witness_constraints {p : Shape} {F : Finset Shape} {t : ℕ}
    (ht : target F.card t) (hw : Witness p F) :
    let H := F.biUnion id
    let v := verts H
    H.Nonempty ∧ 2*t ≤ (xs v).card + (ys v).card ∧
    H.card + 3*F.card + largeCount F ≤ v.card ∧
    v.card + (xs v).card + (ys v).card + 1 ≤ (dil v).card ∧
    (dil v).card ≤ p.card + H.card := by
  let H := F.biUnion id
  obtain ⟨s,hsep,hc,hsub⟩ := pick_cells hw
  have hne : H.Nonempty := (card_pos.mp (hc.symm ▸ target_positive ht : 0 < s.card)).mono hsub
  have hv : verts s ⊆ verts H := biUnion_subset_biUnion_of_subset_left box hsub
  have pck := packing s _ hsep hv
  rw [hc] at pck
  refine ⟨hne, (packing_sum ht pck).1, holes_increment hw,
    dil_bound _ (nonempty_verts hne), ?_⟩
  exact (card_sdiff_add_card_eq_card (self_dil_verts H)).symm.le.trans
    (Nat.add_le_add_right (card_le_card (forced_cells hw)) _)

theorem defect_bound {p : Shape} {F : Finset Shape} {t : ℕ}
    (ht : target F.card t) (hw : Witness p F) :
    cost F.card t + largeCount F ≤ p.card := by
  obtain ⟨_,a,b,c,d⟩ := witness_constraints ht hw
  unfold cost
  omega

theorem area_lower {p : Shape} {h t : ℕ} (ht : target h t) (hw : Has p h) :
    cost h t ≤ p.card := by
  obtain ⟨F,rfl,hF⟩ := hw
  exact (Nat.le_add_right _ _).trans (defect_bound ht hF)

private theorem unit_union {p : Shape} {F : Finset Shape}
    (hw : Witness p F) (hu : largeCount F = 0) :
    separated (F.biUnion id) ∧ (F.biUnion id).card = F.card := by
  have hsmall (s : Shape) (hs : s ∈ F) : s.card ≤ 1 := by
    by_contra! h
    have hc : 0 < largeCount F := card_pos.mpr ⟨s, mem_filter.mpr ⟨hs,h⟩⟩
    omega
  constructor
  · intro x hx y hy hxy
    obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
    obtain ⟨u,hu,hy⟩ := mem_biUnion.mp hy
    obtain rfl := deep_eq (hw s hs) (hw u hu) hx hy hxy
    exact card_le_one_iff.mp (hsmall s hs) hx hy
  · obtain ⟨s,_,hc,hsub⟩ := pick_cells hw
    have hi : Function.Injective (fun x : Cell => ({x} : Shape)) := by
      intro x y he
      simpa using he
    have hh : (F.biUnion id).image (fun x => ({x} : Shape)) ⊆ F := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨u,hu,hxu⟩ := mem_biUnion.mp hx
      have eq : ({x} : Shape) = u := eq_of_subset_of_card_le (singleton_subset_iff.mpr hxu)
        (by rw [card_singleton]; exact hsmall u hu)
      exact eq.symm ▸ hu
    have hupp := card_le_card hh
    rw [card_image_of_injective _ hi] at hupp
    exact le_antisymm hupp (hc ▸ card_le_card hsub)

theorem equality_data {p : Shape} {h t : ℕ} (ht : target h t)
    (hw : Has p h) (he : p.card = cost h t) :
    ∃ s : Shape, s.card = h ∧ separated s ∧ p = dil (verts s) \ s ∧
      (xs (verts s)).card + (ys (verts s)).card = 2*t ∧
      (dil (verts s)).card = (verts s).card + (xs (verts s)).card + (ys (verts s)).card + 1 := by
  obtain ⟨F,rfl,hF⟩ := hw
  obtain ⟨_,a,b,c,d⟩ := witness_constraints ht hF
  unfold cost at he
  have hu : largeCount F = 0 := by omega
  obtain ⟨hsep,hcard⟩ := unit_union hF hu
  refine ⟨F.biUnion id,hcard,hsep,?_,by omega,by omega⟩
  apply Eq.symm
  apply eq_of_subset_of_card_le (forced_cells hF)
  have := card_sdiff_add_card_eq_card (self_dil_verts (F.biUnion id))
  omega

end DeepHoles
