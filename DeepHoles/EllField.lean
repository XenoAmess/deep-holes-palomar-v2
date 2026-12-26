module

public import DeepHoles.EllGrid

@[expose] public section

namespace DeepHoles
open Finset

/-- The vertex set fills a rectangle except for two short corners and
the omitted portion of the top two rows. -/
theorem mem_field {a b q : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hq : q+3 ≤ a) (x y : ℤ) :
    (x,y) ∈ field a b q ↔
      0 ≤ x ∧ x < 2*(a:ℤ) ∧ 0 ≤ y ∧ y < 2*(b:ℤ) ∧
      (x < 2 → y ≤ 2*(b:ℤ)-2) ∧ (y < 2 → x ≤ 2*(a:ℤ)-2) ∧
      (y ≥ 2*(b:ℤ)-2 → x < 2*((a:ℤ)-q)) := by
  have split_field : (x,y) ∈ field a b q ↔ (x,y) ∈ verts elbow ∨
      ∃ i j : ℕ, (i,j) ∈ indices a b q ∧ (x,y) ∈ box (stripe (i,j)) := by
    constructor
    · intro h
      obtain ⟨p,hp,hbox⟩ := mem_biUnion.mp h
      rcases mem_union.mp hp with he|hc
      · exact Or.inl (mem_biUnion.mpr ⟨p,he,hbox⟩)
      · obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hc
        exact Or.inr ⟨i,j,hij,hbox⟩
    · rintro (he|⟨i,j,hij,hbox⟩)
      · obtain ⟨p,hp,hbox⟩ := mem_biUnion.mp he
        exact mem_biUnion.mpr ⟨p,mem_union_left _ hp,hbox⟩
      · exact mem_biUnion.mpr ⟨_,mem_union_right _ (mem_image_of_mem stripe hij),hbox⟩
  rw [split_field, elbow_verts]
  constructor
  · rintro (he|⟨i,j,hij,hbox⟩)
    · omega
    · rw [mem_indices] at hij
      rw [mem_box_iff] at hbox
      by_cases hi : i = 0
      · simp only [stripe,hi,ite_true] at hbox
        omega
      by_cases hj : j = 0
      · simp only [stripe,hi,hj,ite_false,ite_true] at hbox
        omega
      · simp only [stripe,hi,hj,ite_false] at hbox
        omega
  · rintro ⟨hx,hxa,hy,hyb,hl,hd,ht⟩
    by_cases hxy : 2 ≤ x ∧ 2 ≤ y
    · refine Or.inr ⟨x.toNat/2,y.toNat/2,mem_indices.mpr (by omega),?_⟩
      have hi : x.toNat/2 ≠ 0 := by omega
      have hj : y.toNat/2 ≠ 0 := by omega
      simp only [mem_box_iff,stripe,hi,hj,ite_false]
      omega
    by_cases hleft : 3 ≤ y
    · refine Or.inr ⟨0,(y-1).toNat/2,mem_indices.mpr (by omega),?_⟩
      simp only [mem_box_iff,stripe,ite_true]
      omega
    by_cases hbot : 3 ≤ x
    · refine Or.inr ⟨(x-1).toNat/2,0,mem_indices.mpr (by omega),?_⟩
      have hi : (x-1).toNat/2 ≠ 0 := by omega
      simp only [mem_box_iff,stripe,hi,ite_false,ite_true]
      omega
    exact Or.inl (by omega)

end DeepHoles
