module

public import DeepHoles.EllGrid

@[expose] public section

/-!
The two shifted boundary strips leave space for the L-shaped hole. Their
centers and the unshifted interior centers have pairwise disjoint boxes.
-/
namespace DeepHoles
open Finset

private theorem indices_card {a b q : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hq : q+3 ≤ a) :
    (indices a b q).card = a*b-3-q := by
  unfold indices
  rw [card_sdiff_of_subset]
  · rw [card_erase_of_mem, card_erase_of_mem, card_erase_of_mem, card_product,
      card_product, card_range, card_range, Nat.card_Ico, card_singleton, Nat.mul_one]
    · omega
    all_goals
      simp only [mem_erase, Ne, Prod.mk.injEq, mem_product, mem_range]
      omega
  · rintro ⟨i, j⟩ hij
    simp only [mem_product, mem_Ico, mem_singleton] at hij
    simp only [mem_erase, Ne, Prod.mk.injEq, mem_product, mem_range]
    omega

private theorem stripe_near_eq {a b q : ℕ} {u v : ℕ × ℕ}
    (hu : u ∈ indices a b q) (hv : v ∈ indices a b q)
    (hn : Near (stripe u) (stripe v)) : u = v := by
  obtain ⟨i, j⟩ := u
  obtain ⟨k, l⟩ := v
  have hi := (mem_indices.mp hu).2.2.1
  have hk := (mem_indices.mp hv).2.2.1
  simp only [Near, stripe] at hn
  rw [Prod.mk.injEq]
  split_ifs at hn <;> omega

/-- After removing three corners and the final q positions in the top row,
the remaining centers give a separated packing disjoint from the elbow. -/
theorem stripe_pack {a b q : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hq : q+3 ≤ a) :
    (cluster a b q).card = a*b-3-q ∧ separated (cluster a b q) ∧
      Disjoint (verts (cluster a b q)) (verts elbow) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cluster
    rw [card_image_of_injOn, indices_card ha hb hq]
    intro u hu v hv he
    apply stripe_near_eq hu hv
    rw [he]
    unfold Near
    omega
  · intro p hp r hr hn
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hr
    exact congrArg stripe (stripe_near_eq hu hv hn)
  · apply disjoint_left.mpr
    rintro ⟨x, y⟩ hp he
    obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hp
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hp
    have hi := (mem_indices.mp hij).2.2.1
    rw [elbow_verts] at he
    simp only [mem_box_iff, stripe] at hx
    split_ifs at hx <;> omega

end DeepHoles
