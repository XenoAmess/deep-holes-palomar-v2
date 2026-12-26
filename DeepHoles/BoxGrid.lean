module

public import DeepHoles.BoxDefs
public import DeepHoles.Expansion

@[expose] public section

namespace DeepHoles
open Finset
namespace Grid

abbrev Slots := Finset (ℕ × ℕ)

def loc (i j : ℕ) (z : ℕ × ℕ) : Cell := (2*(z.1:ℤ) - 2*i, 2*(z.2:ℤ) - 2*j)

def corner (m l : ℕ) : Shape := rectAt (-(m:ℤ)) (-(l:ℤ)) m l

def layout (i j m l : ℕ) (s : Slots) : Shape := corner m l ∪ verts (s.image (loc i j))

def Down (i j : ℕ) (s : Slots) : Prop :=
  ∀ z ∈ s, ∀ q : ℕ × ℕ, q.1 ≤ z.1 → q.2 ≤ z.2 → i ≤ q.1 ∨ j ≤ q.2 → q ∈ s

theorem mem_corner {x y : ℤ} {m l : ℕ} :
    (x,y) ∈ corner m l ↔ -(m:ℤ) ≤ x ∧ x < 0 ∧ -(l:ℤ) ≤ y ∧ y < 0 := by
  simp only [corner, mem_rectAt]; omega

theorem mem_layout {x y : ℤ} {i j m l : ℕ} {s : Slots} :
    (x,y) ∈ layout i j m l s ↔ (x,y) ∈ corner m l ∨
      ∃ z ∈ s, (x,y) ∈ box (loc i j z) := by
  rw [layout,mem_union,verts,mem_biUnion]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact ⟨z,hz,h⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨_,mem_image_of_mem _ hz,h⟩

end Grid
end DeepHoles
