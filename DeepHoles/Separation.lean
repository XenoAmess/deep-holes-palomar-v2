module

public import DeepHoles.Basic

@[expose] public section

/-! Vertices, king neighborhoods, and representatives of distinct deep components. -/
namespace DeepHoles
open Finset

theorem mem_box_iff {x y : Cell} :
    y ∈ box x ↔ x.1 ≤ y.1 ∧ y.1 ≤ x.1+1 ∧ x.2 ≤ y.2 ∧ y.2 ≤ x.2+1 := by
  simp only [box, mem_insert, mem_singleton, Prod.ext_iff]
  omega

theorem mem_back_iff {x y : Cell} : y ∈ back x ↔ x ∈ box y := by
  simp only [back, mem_insert, mem_singleton, Prod.ext_iff, mem_box_iff]
  omega

theorem near_of_mem_box {x y z : Cell} (hx : z ∈ box x) (hy : z ∈ box y) :
    Near x y := by
  rw [mem_box_iff] at hx hy
  unfold Near
  omega

theorem near_iff_exists_mem_box {x y : Cell} :
    Near x y ↔ ∃ z ∈ box x, z ∈ box y := by
  constructor
  · intro hn
    unfold Near at hn
    refine ⟨(max x.1 y.1, max x.2 y.2), ?_, ?_⟩ <;> rw [mem_box_iff] <;> omega
  · rintro ⟨z, hx, hy⟩
    exact near_of_mem_box hx hy

theorem mem_dil_verts {s : Shape} {y : Cell} :
    y ∈ dil (verts s) ↔ ∃ x ∈ s, Near x y := by
  constructor
  · intro hy
    obtain ⟨z, hz, hzy⟩ := mem_biUnion.mp hy
    obtain ⟨x, hx, hxz⟩ := mem_biUnion.mp hz
    exact ⟨x, hx, near_of_mem_box hxz (mem_back_iff.mp hzy)⟩
  · rintro ⟨x, hx, hn⟩
    obtain ⟨z, hxz, hyz⟩ := near_iff_exists_mem_box.mp hn
    exact mem_biUnion.mpr ⟨z, mem_biUnion.mpr ⟨x, hx, hxz⟩, mem_back_iff.mpr hyz⟩

/-- An empty component meeting a deep hole stays in it along every edge step. -/
private theorem deep_subset_of_common {p s t : Shape} {x : Cell}
    (hs : Deep p s) (ht : Deep p t) (hx : x ∈ s) (hy : x ∈ t) : s ⊆ t := by
  have hall := hs.1.2 (fun z => z ∈ t) ⟨x, hx, hy⟩
  apply Finset.subset_iff.mpr
  apply hall
  intro u _ v hv hu he
  have hn : Near u v := by
    unfold Edge at he
    unfold Near
    omega
  exact (ht.2.2 u hu v hn).resolve_right (disjoint_left.mp hs.2.1 hv)

theorem deep_eq {p s t : Shape} {x y : Cell} (hs : Deep p s) (ht : Deep p t)
    (hx : x ∈ s) (hy : y ∈ t) (hn : Near x y) : s = t := by
  have hys := (hs.2.2 x hx y hn).resolve_right (disjoint_left.mp ht.2.1 hy)
  exact Subset.antisymm (deep_subset_of_common hs ht hys hy)
    (deep_subset_of_common ht hs hy hys)

theorem deep_disjoint {p s t : Shape} (hs : Deep p s) (ht : Deep p t)
    (hne : s ≠ t) : Disjoint (verts s) (verts t) := by
  apply disjoint_left.mpr
  intro z hzs hzt
  obtain ⟨x, hx, hxz⟩ := mem_biUnion.mp hzs
  obtain ⟨y, hy, hyz⟩ := mem_biUnion.mp hzt
  exact hne (deep_eq hs ht hx hy (near_of_mem_box hxz hyz))

theorem box_card (x : Cell) : (box x).card = 4 := by
  unfold box
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  all_goals
    simp only [mem_insert, mem_singleton, Prod.ext_iff]
    omega

theorem verts_card {s : Shape} (hs : separated s) : (verts s).card = 4 * s.card := by
  have hd : (s : Set Cell).PairwiseDisjoint box := by
    intro x hx y hy hne
    exact disjoint_left.mpr fun _ hxz hyz => hne (hs x hx y hy (near_of_mem_box hxz hyz))
  rw [verts, card_biUnion hd]
  simp [box_card, Nat.mul_comm]

/-- Choosing one cell from each deep hole gives a separated set of the same size. -/
theorem pick_cells {p : Shape} {F : Finset Shape} (hw : Witness p F) :
    ∃ s : Shape, separated s ∧ s.card = F.card ∧ s ⊆ F.biUnion id := by
  let f : ↥F → Cell := fun t => Classical.choose (hw t t.property).1.1
  have hf (t : ↥F) : f t ∈ t.val := Classical.choose_spec (hw t t.property).1.1
  have eq_of_near (s t : ↥F) (hn : Near (f s) (f t)) : s = t :=
    Subtype.ext (deep_eq (hw s s.property) (hw t t.property) (hf s) (hf t) hn)
  refine ⟨F.attach.image f, ?_, ?_, ?_⟩
  · intro x hx y hy hn
    obtain ⟨s, _, rfl⟩ := mem_image.mp hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hy
    exact congrArg f (eq_of_near s t hn)
  · have hinj : Function.Injective f := by
      intro s t h
      apply eq_of_near
      rw [h]
      unfold Near
      omega
    rw [card_image_of_injective _ hinj, card_attach]
  · intro x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨t.val, t.property, hf t⟩

end DeepHoles
