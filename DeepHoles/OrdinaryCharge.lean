module

public import DeepHoles.Expansion
public import DeepHoles.Escape

@[expose] public section

/-! Run counts and projection capacity for ordinary holes. -/
namespace DeepHoles
open Finset Expansion

private theorem ordinary_flip {p t : Shape} (h : Ordinary p t) :
    Ordinary (Expansion.flip p) (Expansion.flip t) := by
  refine ⟨⟨h.1.1.image _, ?_⟩, disjoint_left.mpr ?_, ?_⟩
  · rintro A ⟨⟨a,b⟩, hab, ha⟩ step ⟨x,y⟩ hxy
    refine h.1.2 (fun z => A z.swap) ⟨(b,a), mem_flip.mp hab, ha⟩ ?_ (y,x)
      (mem_flip.mp hxy)
    rintro ⟨u,v⟩ hu ⟨w,z⟩ hw hA e
    exact step (v,u) (mem_flip.mpr hu) (z,w) (mem_flip.mpr hw) hA e.symm
  · rintro ⟨x,y⟩ hx hy
    exact disjoint_left.mp h.2.1 (mem_flip.mp hx) (mem_flip.mp hy)
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ e
    exact (h.2.2 (y,x) (mem_flip.mp hx) (v,u) e.symm).imp mem_flip.mpr mem_flip.mpr

/-- Every hole cell has an occupied cell strictly to its left on the same row. -/
private theorem blocked_left {p t : Shape} {x y : ℤ} (h : Ordinary p t) (hx : (x,y) ∈ t) :
    ∃ a : ℤ, (a,y) ∈ p ∧ a < x := by
  let row := t.filter (fun z => z.2 = y)
  have hr : (x,y) ∈ row := mem_filter.mpr ⟨hx,rfl⟩
  obtain ⟨⟨b,c⟩, hb, hmin⟩ := row.exists_min_image Prod.fst ⟨_,hr⟩
  obtain ⟨ht, ec⟩ : (b,c) ∈ t ∧ c = y := mem_filter.mp hb
  subst c
  have hbx : b ≤ x := hmin _ hr
  refine ⟨b-1, ?_, by omega⟩
  refine (h.2.2 _ ht (b-1,y) (.inr ⟨rfl,.inr (by simp)⟩)).resolve_left ?_
  intro he
  have : b ≤ b-1 := hmin (b-1,y) (mem_filter.mpr ⟨he,rfl⟩)
  omega

/-- Mark one rightmost cell per hole. Each mark precedes an occupied run. -/
private theorem ordinary_marks {p : Shape} {F : Finset Shape}
    (ho : ∀ t ∈ F, Ordinary p t) :
    ∃ m : Shape, m ⊆ left p \ p ∧ m ⊆ F.biUnion id ∧ m.card = F.card := by
  have pick (t : ↥F) := t.val.exists_max_image Prod.fst (ho t t.property).1.1
  let f : ↥F → Cell := fun t => Classical.choose (pick t)
  have hf (t : ↥F) : f t ∈ t.val := (Classical.choose_spec (pick t)).1
  refine ⟨F.attach.image f, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, _, rfl⟩ := mem_image.mp hz
    have ht := ho t t.property
    refine mem_gap.mpr ⟨?_, disjoint_left.mp ht.2.1 (hf t)⟩
    refine (ht.2.2 _ (hf t) ((f t).1+1,(f t).2) (.inr ⟨rfl,.inl rfl⟩)).resolve_left ?_
    intro h
    have : (f t).1+1 ≤ (f t).1 := (Classical.choose_spec (pick t)).2 _ h
    omega
  · intro z hz
    obtain ⟨t, _, rfl⟩ := mem_image.mp hz
    exact mem_biUnion.mpr ⟨t.val, t.property, hf t⟩
  · have inj : Function.Injective f := by
      intro s t e
      have hs := ordinary_iff_gridComponent.mp (ho s s.property)
      have ht := ordinary_iff_gridComponent.mp (ho t t.property)
      exact Subtype.ext (coe_injective ((hs.at_mem (hf s)).trans
        (ht.at_mem (show f s ∈ t.val by rw [e]; exact hf t)).symm))
    rw [card_image_of_injective _ inj, card_attach]

private theorem ordinary_horizontal {p : Shape} {F : Finset Shape}
    (ho : ∀ t ∈ F, Ordinary p t) :
    (ys p).card + F.card ≤ (left p \ p).card ∧
    p.card + F.card ≤ (xs p).card * (ys p).card := by
  obtain ⟨m, hgap, hholes, hcard⟩ := ordinary_marks ho
  constructor
  · -- The cell before the first run of a row cannot belong to a hole.
    have sub : ys p ⊆ ys ((left p \ p) \ m) := by
      intro y hy
      obtain ⟨⟨x,b⟩, hx, rfl⟩ := mem_image.mp hy
      let row := p.filter (fun z => z.2 = b)
      have hr : (x,b) ∈ row := mem_filter.mpr ⟨hx,rfl⟩
      obtain ⟨⟨a,c⟩, ha, hmin⟩ := row.exists_min_image Prod.fst ⟨_,hr⟩
      obtain ⟨hp, ec⟩ : (a,c) ∈ p ∧ c = b := mem_filter.mp ha
      subst c
      have least (u : ℤ) (hu : (u,b) ∈ p) : a ≤ u := hmin (u,b) (mem_filter.mpr ⟨hu,rfl⟩)
      refine mem_image.mpr ⟨(a-1,b), mem_sdiff.mpr ⟨mem_gap.mpr ⟨by simpa using hp, ?_⟩, ?_⟩, rfl⟩
      · intro h
        have := least _ h
        omega
      · intro h
        obtain ⟨t, ht, hz⟩ := mem_biUnion.mp (hholes h)
        obtain ⟨u, hu, hlt⟩ := blocked_left (ho t ht) hz
        have := least _ hu
        omega
    have le : (ys p).card ≤ ((left p \ p) \ m).card := (card_le_card sub).trans card_image_le
    have := card_sdiff_add_card_eq_card hgap
    omega
  · have sub : p ∪ m ⊆ xs p ×ˢ ys p := by
      rintro ⟨x,y⟩ hz
      rcases mem_union.mp hz with hp | hm
      · exact mem_product.mpr ⟨mem_image_of_mem Prod.fst hp, mem_image_of_mem Prod.snd hp⟩
      obtain ⟨t, ht, hz⟩ := mem_biUnion.mp (hholes hm)
      obtain ⟨a, ha, _⟩ := blocked_left (ho t ht) hz
      obtain ⟨b, hb, _⟩ := blocked_left (ordinary_flip (ho t ht)) (mem_flip.mpr hz)
      exact mem_product.mpr ⟨mem_image.mpr ⟨(x,b),mem_flip.mp hb,rfl⟩,
        mem_image.mpr ⟨(a,y),ha,rfl⟩⟩
    have hd : Disjoint p m := disjoint_left.mpr fun _ hp hm => (mem_sdiff.mp (hgap hm)).2 hp
    simpa only [card_union_of_disjoint hd, card_product, hcard] using card_le_card sub

/-- Each ordinary hole forces an additional run on each axis and occupies at
least one vacant position in the product of the two occupied projections. -/
theorem ordinary_run_charge {p : Shape} {F : Finset Shape} (ho : ∀ t ∈ F, Ordinary p t) :
    (ys p).card + F.card ≤ (Expansion.left p \ p).card ∧
    (xs p).card + F.card ≤ (Expansion.left (Expansion.flip p) \ Expansion.flip p).card ∧
    p.card + F.card ≤ (xs p).card * (ys p).card := by
  obtain ⟨hrow, hbox⟩ := ordinary_horizontal ho
  refine ⟨hrow, ?_, hbox⟩
  have ht : ∀ t ∈ F.image Expansion.flip, Ordinary (Expansion.flip p) t := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    exact ordinary_flip (ho s hs)
  have inj : Function.Injective Expansion.flip := by
    intro s t e
    ext ⟨x,y⟩
    rw [← mem_flip, ← mem_flip (s := t), e]
  simpa only [ys_flip, card_image_of_injective F inj] using (ordinary_horizontal ht).1

end DeepHoles
