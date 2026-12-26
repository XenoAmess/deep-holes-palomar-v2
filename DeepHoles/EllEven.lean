module

public import DeepHoles.EllStripes
public import DeepHoles.EllField

@[expose] public section

namespace DeepHoles
open Finset Expansion

theorem ell_even {a b q : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hq : q+3 ≤ a) :
    ∃ s : Shape, GoodEll s (a*b-3-q) (2*a) (2*b) := by
  have e := mem_field ha hb hq
  have hx : xs (field a b q) = Ico 0 (2*(a:ℤ)) := by
    ext x
    rw [mem_xs',mem_Ico]
    constructor
    · rintro ⟨y,h⟩
      rw [e] at h
      omega
    · intro h
      exact ⟨2,(e _ _).mpr (by omega)⟩
  have hy : ys (field a b q) ⊆ Ico 0 (2*(b:ℤ)) := by
    intro y h
    obtain ⟨⟨x,z⟩,hz,rfl⟩ := mem_image.mp h
    rw [e] at hz
    rw [mem_Ico]
    dsimp
    omega
  have hr : RowIntervals (field a b q) := by
    intro y u v x h₁ h₂ lo hi
    rw [e] at h₁ h₂ ⊢
    omega
  have hc : ColIntervals (field a b q) := by
    intro x u v y h₁ h₂ lo hi
    rw [e] at h₁ h₂ ⊢
    omega
  have hv : Connected Near (field a b q) := by
    refine connected_of_segments ?_ hc ?_
    · intro x y z h₁ h₂ lo hi
      rw [hx,mem_Ico] at h₁ h₂ ⊢
      omega
    · intro x h₁ h₂
      rw [hx,mem_Ico] at h₁ h₂
      exact ⟨2,2,(e _ _).mpr (by omega),(e _ _).mpr (by omega),by decide,by decide⟩
  obtain ⟨h₁,h₂,h₃⟩ := stripe_pack ha hb hq
  refine ⟨_,h₁,h₂,h₃,hr,hc,hv,?_,?_⟩
  · change (xs (field a b q)).card ≤ _
    rw [hx,Int.card_Ico]
    omega
  · have h := card_le_card hy
    rw [Int.card_Ico] at h
    exact h.trans (by omega)

end DeepHoles
