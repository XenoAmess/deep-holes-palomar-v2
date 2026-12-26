module

public import DeepHoles.BoxGrid

@[expose] public section

/-! A lower ideal of available slots gives a connected layout. -/
namespace DeepHoles
open Finset
namespace Grid

private theorem corner_connected {m l : ℕ} : Connected Near (corner m l) := by
  rintro A ⟨⟨x,y⟩,h,a⟩ step ⟨u,v⟩ g
  have hi : (u,y) ∈ corner m l := by
    rw [mem_corner] at h g ⊢
    omega
  have row : Expansion.Segment (fun k => (k,y) ∈ corner m l) := by
    intro _ _ _ h₁ h₂ _ _
    rw [mem_corner] at h₁ h₂ ⊢
    omega
  have col : Expansion.Segment (fun k => (u,k) ∈ corner m l) := by
    intro _ _ _ h₁ h₂ _ _
    rw [mem_corner] at h₁ h₂ ⊢
    omega
  have mid := row.propagate (fun k => A (k,y)) h a
    (fun _ _ h₁ h₂ b _ _ => step _ h₁ _ h₂ b (by unfold Near; dsimp; omega)) hi
  exact col.propagate (fun k => A (u,k)) hi mid
    (fun _ _ h₁ h₂ b _ _ => step _ h₁ _ h₂ b (by unfold Near; dsimp; omega)) g

/-- Reduce any slot to a minimal slot. Its lower left vertex is at most
one king step from the rectangular corner, even at an odd overhang. -/
theorem layout_connected {i j m l : ℕ} {s : Slots} (hm : 2 ≤ m) (hl : 2 ≤ l)
    (hi : 2*i ≤ m+1) (hj : 2*j ≤ l+1)
    (ok : ∀ z ∈ s, i ≤ z.1 ∨ j ≤ z.2) (down : Down i j s) :
    Connected Near (layout i j m l s) := by
  rintro A ⟨p,hp,ha⟩ step q hq
  let V := layout i j m l s
  let o : Cell := (-1,-1)
  have ho : o ∈ corner m l := mem_corner.mpr (by omega)
  have sub : corner m l ⊆ V := subset_union_left
  have pass {v w : Cell} (hv : v ∈ V) (hw : w ∈ V) (hn : Near v w) : A v ↔ A w :=
    ⟨fun h => step v hv w hw h hn,fun h => step w hw v hv h
      ⟨hn.2.1,hn.1,hn.2.2.2,hn.2.2.1⟩⟩
  have core {v : Cell} (hv : v ∈ corner m l) : A v ↔ A o := by
    have cs := fun a (h₁ : a ∈ corner m l) b (h₂ : b ∈ corner m l) =>
      step a (sub h₁) b (sub h₂)
    exact ⟨fun h => corner_connected A ⟨v,hv,h⟩ cs o ho,
      fun h => corner_connected A ⟨o,ho,h⟩ cs v hv⟩
  have block {z : ℕ × ℕ} (hz : z ∈ s) {v : Cell} (hv : v ∈ box (loc i j z)) :
      v ∈ V := mem_union.mpr (.inr (mem_biUnion.mpr ⟨_,mem_image_of_mem _ hz,hv⟩))
  have base {z : ℕ × ℕ} (hz : z ∈ s) : loc i j z ∈ V :=
    block hz (by simp [box])
  have anchor (z : ℕ × ℕ) (hz : z ∈ s) : A (loc i j z) ↔ A o := by
    induction z using WellFounded.induction (measure (fun z : ℕ × ℕ => z.1+z.2)).wf with
    | h z ih =>
      have h := ok z hz
      by_cases e : z.1 ≤ i ∧ z.2 ≤ j
      · let v : Cell := (max (-(m:ℤ)) (min (-1) (loc i j z).1),
                         max (-(l:ℤ)) (min (-1) (loc i j z).2))
        have hv : v ∈ corner m l := mem_corner.mpr (by omega)
        exact (pass (base hz) (sub hv) (by simp only [Near,v,loc]; omega)).trans (core hv)
      obtain ⟨w,hw₁,hw₂,hw₃,hw₄,hw₅⟩ : ∃ w : ℕ × ℕ, w.1 ≤ z.1 ∧ w.2 ≤ z.2 ∧
          (i ≤ w.1 ∨ j ≤ w.2) ∧ w.1+w.2 < z.1+z.2 ∧ z.1 ≤ w.1+1 ∧ z.2 ≤ w.2+1 := by
        by_cases h₁ : i < z.1
        · exact ⟨(z.1-1,z.2),by dsimp; omega⟩
        · exact ⟨(z.1,z.2-1),by dsimp; omega⟩
      have hw := down z hz w hw₁ hw₂ hw₃
      let v : Cell := ((loc i j w).1+1,(loc i j w).2+1)
      have hv : v ∈ V := block hw (by simp [v,box])
      refine (pass (base hz) hv ?_).trans ((pass hv (base hw) ?_).trans (ih w hw₄ hw))
      · simp only [Near,v,loc]
        omega
      · simp only [Near,v]
        omega
  have all (v : Cell) (hv : v ∈ V) : A v ↔ A o := by
    rcases mem_layout.mp hv with h | ⟨z,hz,h⟩
    · exact core h
    · refine (pass hv (base hz) ?_).trans (anchor z hz)
      rw [mem_box_iff] at h
      unfold Near
      omega
  exact (all q hq).mpr ((all p hp).mp ha)

end Grid
end DeepHoles
