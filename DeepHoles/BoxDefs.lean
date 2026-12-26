module

public import DeepHoles.Separation

@[expose] public section

/-! A distinguished rectangular subregion of an empty component. -/
namespace DeepHoles
open Finset

def rectAt (x y : ℤ) (w h : ℕ) : Shape :=
  Ico x (x + (w : ℤ)) ×ˢ Ico y (y + (h : ℤ))

def reserve (c m : ℕ) : ℕ := c/2 - (c-m)/2

theorem mem_rectAt {x y : ℤ} {w h : ℕ} {p : Cell} :
    p ∈ rectAt x y w h ↔
      (x ≤ p.1 ∧ p.1 < x + w) ∧ (y ≤ p.2 ∧ p.2 < y + h) := by
  simp [rectAt]

theorem card_rectAt (x y : ℤ) (w h : ℕ) : (rectAt x y w h).card = w*h := by
  simp [rectAt, Int.card_Ico]

theorem verts_rectAt (x y : ℤ) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    verts (rectAt x y w h) = rectAt x y (w+1) (h+1) := by
  ext p
  rw [verts, mem_biUnion, mem_rectAt]
  constructor
  · rintro ⟨q,hq,hp⟩
    rw [mem_rectAt] at hq
    rw [mem_box_iff] at hp
    omega
  · intro hp
    refine ⟨(min p.1 (x+w-1),min p.2 (y+h-1)),?_,?_⟩
    · rw [mem_rectAt]; dsimp; omega
    · rw [mem_box_iff]; dsimp; omega

theorem rectAt_dims (x y : ℤ) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    (xs (rectAt x y w h)).card = w ∧ (ys (rectAt x y w h)).card = h := by
  have h₁ : xs (rectAt x y w h) = Ico x (x+(w:ℤ)) := by
    ext i
    simp only [xs,mem_image,mem_rectAt,mem_Ico]
    exact ⟨by rintro ⟨_,h',rfl⟩; exact h'.1, fun hi => ⟨(i,y),⟨hi,by dsimp; omega⟩,rfl⟩⟩
  have h₂ : ys (rectAt x y w h) = Ico y (y+(h:ℤ)) := by
    ext j
    simp only [ys,mem_image,mem_rectAt,mem_Ico]
    exact ⟨by rintro ⟨_,h',rfl⟩; exact h'.2, fun hj => ⟨(x,j),⟨by dsimp; omega,hj⟩,rfl⟩⟩
  simp [h₁,h₂,Int.card_Ico]

end DeepHoles
