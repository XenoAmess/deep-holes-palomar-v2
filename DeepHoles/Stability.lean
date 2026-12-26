module

public import DeepHoles.Maximizers
public import DeepHoles.Minimum
public import DeepHoles.Four

@[expose] public section

/-! A second representative in a large hole forces the projection cost of
one more hole. This gives an absolute bound, independent of the area. -/
namespace DeepHoles
open Finset

private theorem axis_small {s : Shape} (hs : s.Nonempty)
    (f : Cell → ℤ) (hb : ∀ x ∈ s, ∀ y ∈ s, f y ≤ f x + 1) :
    (s.image f).card ≤ 2 := by
  obtain ⟨x,hx,hl⟩ := s.exists_min_image f hs
  apply le_trans _ (card_le_two (a := f x) (b := f x + 1))
  apply card_le_card
  intro v hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have := hl y hy
  have := hb x hx y hy
  simp only [mem_insert,mem_singleton]
  omega

private theorem two_in_one {p s : Shape} {F : Finset Shape} (hw : Witness p F)
    (hs : s ∈ F) (hl : 5 ≤ (xs s).card + (ys s).card) :
    ∃ u : Shape, separated u ∧ u.card = F.card + 1 ∧ u ⊆ F.biUnion id := by
  have hex : ∃ x ∈ s, ∃ y ∈ s, ¬ Near x y := by
    by_contra! hn
    have h₁ : (xs s).card ≤ 2 :=
      axis_small (hw s hs).1.1 Prod.fst (fun x hx y hy => (hn x hx y hy).2.1)
    have h₂ : (ys s).card ≤ 2 :=
      axis_small (hw s hs).1.1 Prod.snd (fun x hx y hy => (hn x hx y hy).2.2.2)
    omega
  obtain ⟨x,hx,y,hy,hfar⟩ := hex
  have hrest : Witness p (F.erase s) := fun _ hu => hw _ (mem_of_mem_erase hu)
  obtain ⟨v,hv,hc,hsub⟩ := pick_cells hrest
  have cross (a : Cell) (ha : a ∈ s) (b : Cell) (hb : b ∈ v) : ¬ Near a b := by
    obtain ⟨u,hu,hbu⟩ := mem_biUnion.mp (hsub hb)
    exact fun h => (mem_erase.mp hu).1 (deep_eq (hw s hs) (hrest u hu) ha hbu h).symm
  have rev {a b : Cell} (h : Near a b) : Near b a := by unfold Near at *; omega
  have diff (a : Cell) (ha : a ∈ s) : a ∉ v :=
    fun hb => cross a ha a hb (by unfold Near; omega)
  have hne : x ≠ y := by rintro rfl; exact hfar (by unfold Near; omega)
  refine ⟨insert x (insert y v), ?_, ?_, ?_⟩
  · intro a ha b hb hn
    simp only [mem_insert] at ha hb
    rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb
    · rfl
    · exact (hfar hn).elim
    · exact (cross _ hx _ hb hn).elim
    · exact (hfar (rev hn)).elim
    · rfl
    · exact (cross _ hy _ hb hn).elim
    · exact (cross _ hx _ ha (rev hn)).elim
    · exact (cross _ hy _ ha (rev hn)).elim
    · exact hv _ ha _ hb hn
  · rw [card_insert_of_notMem (by simp [hne,diff _ hx]),card_insert_of_notMem (diff _ hy),
      hc,card_erase_add_one hs]
  · exact insert_subset_iff.mpr ⟨mem_biUnion.mpr ⟨s,hs,hx⟩,insert_subset_iff.mpr
      ⟨mem_biUnion.mpr ⟨s,hs,hy⟩,hsub.trans (biUnion_subset_biUnion_of_subset_left id
        (erase_subset s F))⟩⟩

theorem large_hole_threshold {p s : Shape} {F : Finset Shape} (hw : Witness p F)
    (hs : s ∈ F) (hl : 5 ≤ (xs s).card + (ys s).card) :
    g (F.card+1) ≤ p.card := by
  obtain ⟨u,hsep,hu,hsub⟩ := two_in_one hw hs hl
  let H := F.biUnion id
  obtain ⟨t,ht⟩ := target_exists (Nat.succ_pos F.card)
  have hpack := packing u (verts H) hsep (biUnion_subset_biUnion_of_subset_left box hsub)
  rw [hu] at hpack
  have hproj := (packing_sum ht hpack).1
  have hsum : (xs s).card + (ys s).card - 2 ≤
      ∑ z ∈ F, ((xs z).card + (ys z).card - 2) :=
    single_le_sum (f := fun z => (xs z).card + (ys z).card - 2) (fun _ _ => Nat.zero_le _) hs
  have hv := projection_increment hw
  have hd := dil_bound _ (nonempty_verts ((card_pos.mp (by omega : 0 < u.card)).mono hsub))
  have hc := card_sdiff_add_card_eq_card (self_dil_verts H)
  have hp := card_le_card (forced_cells hw)
  rw [g_eq ht,cost]
  dsimp [H] at *
  omega

/-- The conclusion applies to every deep hole, without assuming that the
given witness family has already enumerated that hole. -/
theorem maximizer_hole_size {p s : Shape} (hp : Poly p) (hm : Has p (capacity p.card))
    (hs : Deep p s) : (xs s).card + (ys s).card ≤ 4 ∧ s.card ≤ 4 := by
  obtain ⟨F,hc,hw⟩ := hm
  have hn := card_pos.mpr hp.1
  have hbad : ¬ Feasible p.card (F.card+1) := by rw [maximum_deep hn]; omega
  have hmem : s ∈ F := by
    by_contra h
    apply hbad
    refine ⟨p,hp,⟨insert s F,card_insert_of_notMem h,?_⟩,rfl⟩
    intro u hu
    rcases mem_insert.mp hu with rfl | hh
    · exact hs
    · exact hw u hh
  have hd : (xs s).card + (ys s).card ≤ 4 := by
    by_contra! h
    exact hbad (feasible_iff.mpr (large_hole_threshold hw hmem h))
  have hr : s ⊆ xs s ×ˢ ys s :=
    fun _ hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  have he := card_le_card hr
  rw [card_product] at he
  have ham : 4*((xs s).card*(ys s).card) ≤ ((xs s).card+(ys s).card)^2 := by
    nlinarith [sq_nonneg (((xs s).card : ℤ) - (ys s).card)]
  have hsq := Nat.pow_le_pow_left hd 2
  exact ⟨hd, by omega⟩

theorem sharp_four : IsGreatest
    {m : ℕ | ∃ p s : Shape, Poly p ∧ Has p (capacity p.card) ∧ Deep p s ∧ s.card = m} 4 := by
  constructor
  · obtain ⟨p,s,hp,hc,hs,he,h₁⟩ := four_example
    refine ⟨p,s,hp,?_,hs,he⟩
    rw [hc,h₁]
    exact ⟨{s},rfl,by simpa [Witness] using hs⟩
  · rintro m ⟨p,s,hp,hm,hs,rfl⟩
    exact (maximizer_hole_size hp hm hs).2

end DeepHoles
