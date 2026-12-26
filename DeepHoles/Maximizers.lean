module

public import DeepHoles.Lower
public import DeepHoles.Inverse

@[expose] public section

/-! Reconstruction from the hole components and the area left over at fixed capacity. -/
namespace DeepHoles
open Finset

/-- Different members cannot touch even at a corner. -/
def SeparatedFamily (F : Finset Shape) : Prop :=
  (∀ s ∈ F, Poly s) ∧
  ∀ s ∈ F, ∀ u ∈ F, ∀ x ∈ s, ∀ y ∈ u, Near x y → s = u

variable {F : Finset Shape} {p E : Shape} {h t n : ℕ}

theorem SeparatedFamily.forced_witness (hf : SeparatedFamily F) :
    Witness (dil (verts (F.biUnion id)) \ F.biUnion id) F := by
  intro s hs
  have sub : s ⊆ F.biUnion id := fun _ hx => mem_biUnion.mpr ⟨s, hs, hx⟩
  refine ⟨hf.1 s hs, disjoint_sdiff.mono_left sub, ?_⟩
  intro x hx y hn
  by_cases hy : y ∈ F.biUnion id
  · obtain ⟨u, hu, hy⟩ := mem_biUnion.mp hy
    obtain rfl := hf.2 s hs u hu x hx y hy hn
    exact .inl hy
  · exact .inr (mem_sdiff.mpr ⟨mem_dil_verts.mpr ⟨x, sub hx, hn⟩, hy⟩)

/-- The extra cells are determined uniquely once the family is specified. -/
theorem extra_cells_eq (he : p = (dil (verts (F.biUnion id)) \ F.biUnion id) ∪ E)
    (hd : Disjoint E (dil (verts (F.biUnion id)))) :
    p \ dil (verts (F.biUnion id)) = E := by
  rw [he, union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr sdiff_subset,
    empty_union, sdiff_eq_self_of_disjoint hd]

/-- An exact decomposition valid even for the empty family and disconnected p. -/
theorem witness_iff_family : Witness p F ↔ SeparatedFamily F ∧ ∃ E : Shape,
    p = (dil (verts (F.biUnion id)) \ F.biUnion id) ∪ E ∧
    Disjoint E (dil (verts (F.biUnion id))) := by
  constructor
  · intro hw
    refine ⟨⟨fun s hs => (hw s hs).1,
      fun s hs u hu _ hx _ hy => deep_eq (hw s hs) (hw u hu) hx hy⟩,
      p \ dil (verts (F.biUnion id)), ?_, disjoint_sdiff.symm⟩
    apply Subset.antisymm _ (union_subset (forced_cells hw) sdiff_subset)
    intro x hx
    by_cases h : x ∈ dil (verts (F.biUnion id))
    · refine mem_union.mpr (.inl (mem_sdiff.mpr ⟨h, ?_⟩))
      intro hu
      obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hu
      exact disjoint_left.mp (hw s hs).2.1 hxs hx
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hx, h⟩))
  · rintro ⟨hf, E, rfl, hd⟩ s hs
    obtain ⟨hp, hdis, hstep⟩ := hf.forced_witness s hs
    have sub : s ⊆ dil (verts (F.biUnion id)) :=
      fun _ hx => self_dil_verts _ (mem_biUnion.mpr ⟨s, hs, hx⟩)
    exact ⟨hp, disjoint_union_right.mpr ⟨hdis, hd.symm.mono_left sub⟩,
      fun x hx y hn => (hstep x hx y hn).imp_right (fun h => mem_union.mpr (.inl h))⟩

theorem has_iff_family (he : p.card = n) (ht : target h t) :
    Has p h ↔ ∃ F : Finset Shape, F.card = h ∧ SeparatedFamily F ∧ ∃ E : Shape,
      p = (dil (verts (F.biUnion id)) \ F.biUnion id) ∪ E ∧
      Disjoint E (dil (verts (F.biUnion id))) ∧ E.card + largeCount F ≤ n - cost h t := by
  constructor
  · rintro ⟨F, rfl, hw⟩
    obtain ⟨hf, E, eq, hd⟩ := witness_iff_family.mp hw
    refine ⟨F, rfl, hf, E, eq, hd, ?_⟩
    rw [eq, card_union_of_disjoint (hd.symm.mono_left sdiff_subset)] at he
    have := defect_bound ht hf.forced_witness
    omega
  · rintro ⟨F, hc, hf, E, eq, hd, _⟩
    exact ⟨F, hc, witness_iff_family.mpr ⟨hf, E, eq, hd⟩⟩

theorem ceil_twice_sqrt_succ (ht : target h t) :
    ⌈2 * Real.sqrt (h+1 : ℕ)⌉₊ ≤ t+1 := by
  have hh := target_positive ht
  have ht2 : 2 ≤ t := by
    by_contra! hsmall
    have := Nat.pow_le_pow_left (show t ≤ 1 by omega) 2
    have := ht.2.2
    omega
  exact ceil_twice_sqrt_le.mpr (by nlinarith [ht.2.2])

/-- At positive capacity the next threshold is at most five cells farther. -/
theorem capacity_slack (hn : 0 < n) (ht : target h t) (hm : h = capacity n) :
    n - cost h t ≤ 4 := by
  have hnext : ¬ cost (h+1) ⌈2 * Real.sqrt (h+1 : ℕ)⌉₊ ≤ n :=
    mt (capacity_spec_ceil hn).mpr (by omega)
  have := ceil_twice_sqrt_succ ht
  unfold cost at *
  omega

theorem maximizer_iff (hp : Poly p) (he : p.card = n) (ht : target h t)
    (hm : h = capacity n) :
    Has p h ↔ ∃ F : Finset Shape, F.card = h ∧ SeparatedFamily F ∧ ∃ E : Shape,
      p = (dil (verts (F.biUnion id)) \ F.biUnion id) ∪ E ∧
      Disjoint E (dil (verts (F.biUnion id))) ∧
      E.card + largeCount F ≤ n - cost h t ∧ n - cost h t ≤ 4 := by
  have hs := capacity_slack (he ▸ card_pos.mpr hp.1) ht hm
  simpa only [hs, and_true] using has_iff_family he ht

/-- Charge the row and column excess of every hole separately. -/
theorem projection_increment (hw : Witness p F) :
    (F.biUnion id).card + 3*F.card + (∑ s ∈ F, ((xs s).card + (ys s).card - 2)) ≤
      (verts (F.biUnion id)).card := by
  have hd : (F : Set Shape).PairwiseDisjoint verts :=
    fun s hs u hu => deep_disjoint (hw s hs) (hw u hu)
  have he : verts (F.biUnion id) = F.biUnion verts := biUnion_biUnion F id box
  rw [he, card_biUnion hd]
  have hb : (F.biUnion id).card ≤ ∑ s ∈ F, s.card := card_biUnion_le
  have hsum : (∑ s ∈ F, (s.card + 3 + ((xs s).card + (ys s).card - 2))) ≤
      ∑ s ∈ F, (verts s).card := by
    apply sum_le_sum
    intro s hs
    have ne := (hw s hs).1.1
    have hx : 0 < (xs s).card := card_pos.mpr (ne.image _)
    have hy : 0 < (ys s).card := card_pos.mpr (ne.image _)
    have := verts_bound s ne
    omega
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at hsum
  omega

/-- Excess cells, excess total span of the individual holes, and excess span of
their joint vertex set all draw on the same area deficit. -/
theorem projection_budget_full (ht : target F.card t) (hw : Witness p F) :
    (p \ dil (verts (F.biUnion id))).card +
      (∑ s ∈ F, ((xs s).card + (ys s).card - 2)) +
      ((xs (verts (F.biUnion id))).card + (ys (verts (F.biUnion id))).card - 2*t) ≤
      p.card - cost F.card t := by
  obtain ⟨_, E, he, hd⟩ := witness_iff_family.mp hw
  have hc : p.card = (dil (verts (F.biUnion id)) \ F.biUnion id).card + E.card := by
    rw [he, card_union_of_disjoint (hd.symm.mono_left sdiff_subset)]
  rw [extra_cells_eq he hd]
  obtain ⟨_, hb, _, hdil, _⟩ := witness_constraints ht hw
  have hi := projection_increment hw
  have hj := card_sdiff_add_card_eq_card (self_dil_verts (F.biUnion id))
  unfold cost
  omega

theorem projection_budget (ht : target F.card t) (hw : Witness p F) :
    (p \ dil (verts (F.biUnion id))).card + (∑ s ∈ F, ((xs s).card + (ys s).card - 2)) ≤
      p.card - cost F.card t :=
  (Nat.le_add_right _ _).trans (projection_budget_full ht hw)

end DeepHoles
