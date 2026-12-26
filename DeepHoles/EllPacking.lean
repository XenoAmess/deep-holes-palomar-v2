module

public import DeepHoles.BoxConsequences
public import DeepHoles.EllDefs

@[expose] public section

/-! A distinguished L triomino excludes one, two or three places in the packing bound. -/
namespace DeepHoles
open Finset

/-- The row and column opposite the missing cell in the bounding square. -/
private theorem elbow_strips {T : Shape} (hp : Poly T) (he : IsElbow T) :
    ∃ x y a b : ℤ, x ≤ a ∧ a ≤ x+1 ∧ y ≤ b ∧ b ≤ y+1 ∧
      rectAt x b 2 1 ⊆ T ∧ rectAt a y 1 2 ⊆ T := by
  obtain ⟨x,xe⟩ := two_lines hp Prod.fst (by intro a b e; unfold Edge at e; omega) he.2.1
  obtain ⟨y,ye⟩ := two_lines hp Prod.snd (by intro a b e; unfold Edge at e; omega) he.2.2
  have sub : T ⊆ rectAt x y 2 2 := by
    intro z hz
    rw [mem_rectAt]
    have := xe z hz
    have := ye z hz
    omega
  have hmiss : (rectAt x y 2 2 \ T).card = 1 := by
    rw [card_sdiff_of_subset sub,card_rectAt,he.1]
  obtain ⟨⟨u,v⟩,eq⟩ := card_eq_one.mp hmiss
  have hm := (mem_sdiff.mp (show (u,v) ∈ rectAt x y 2 2 \ T by rw [eq]; simp)).1
  rw [mem_rectAt] at hm
  have rest (z : Cell) (hz : z ∈ rectAt x y 2 2) (hne : z ≠ (u,v)) : z ∈ T := by
    by_contra h
    have hz' := mem_sdiff.mpr ⟨hz,h⟩
    rw [eq,mem_singleton] at hz'
    exact hne hz'
  refine ⟨x,y,2*x+1-u,2*y+1-v,by omega,by omega,by omega,by omega,?_,?_⟩
  all_goals
    intro z hz
    rw [mem_rectAt] at hz
    apply rest
    · rw [mem_rectAt]; omega
    · rw [Ne,Prod.ext_iff]; omega

/-- Complete the missing corner without changing either projection.
At most one of the separated cells can use that corner. -/
private theorem elbow_even {s v T : Shape} (hs : separated s) (hv : verts s ⊆ v)
    (ht : verts T ⊆ v) (hd : Disjoint (verts s) (verts T))
    {x y a b : ℤ} (ha : x ≤ a) (ha' : a ≤ x+1) (hb : y ≤ b) (hb' : b ≤ y+1)
    (row : verts (rectAt x b 2 1) ⊆ verts T) (col : verts (rectAt a y 1 2) ⊆ verts T)
    (hc : (xs v).card % 2 = 0) (hr : (ys v).card % 2 = 0) :
    s.card + 3 ≤ (xs v).card/2 * ((ys v).card/2) := by
  rw [verts_rectAt _ _ (by decide : 0 < 2) (by decide : 0 < 1)] at row
  rw [verts_rectAt _ _ (by decide : 0 < 1) (by decide : 0 < 2)] at col
  let q : Cell := (3*x+2-2*a,3*y+2-2*b)
  have miss (p : Cell) (hp : p ∈ verts (rectAt x y 2 2)) (hn : p ∉ verts T) : p = q := by
    rw [verts_rectAt _ _ (by decide) (by decide),mem_rectAt] at hp
    have h₁ : p ∉ rectAt x b 3 2 := fun h => hn (row h)
    have h₂ : p ∉ rectAt a y 2 3 := fun h => hn (col h)
    rw [mem_rectAt] at h₁ h₂
    rw [Prod.ext_iff]
    dsimp [q]
    omega
  have full : verts (rectAt x y 2 2) ⊆ insert q v := by
    intro p hp
    by_cases h : p ∈ verts T
    · exact mem_insert_of_mem (ht h)
    exact mem_insert.mpr (.inl (miss p hp h))
  have hqx : q.1 ∈ xs v :=
    mem_image.mpr ⟨(q.1,b),ht (row (by rw [mem_rectAt]; dsimp [q]; omega)),rfl⟩
  have hqy : q.2 ∈ ys v :=
    mem_image.mpr ⟨(a,q.2),ht (col (by rw [mem_rectAt]; dsimp [q]; omega)),rfl⟩
  let t := s.filter (fun z => q ∉ box z)
  have count : s.card ≤ t.card + 1 := by
    have small : (s.filter (fun z => q ∈ box z)).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro z hz w hw
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      obtain ⟨hw,hw'⟩ := mem_filter.mp hw
      exact hs z hz w hw (near_of_mem_box hz' hw')
    have := card_filter_add_card_filter_not (s := s) (fun z => q ∈ box z)
    unfold t
    omega
  have sub : t ⊆ s := filter_subset _ _
  have sub' : verts t ⊆ verts s := biUnion_subset_biUnion_of_subset_left box sub
  have sep : separated t := fun z hz w hw => hs z (sub hz) w (sub hw)
  have hv' : verts t ⊆ insert q v := fun _ h => mem_insert_of_mem (hv (sub' h))
  have dis : Disjoint (verts t) (verts (rectAt x y 2 2)) := by
    refine disjoint_left.mpr ?_
    intro p hp hp'
    have eq := miss p hp' (disjoint_left.mp hd (sub' hp))
    obtain ⟨z,hz,hpz⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hz).2 (eq ▸ hpz)
  obtain ⟨cx,cy,bound⟩ := box_packing sep hv' (by decide : 0 < 2) (by decide : 0 < 2) full dis
  have ex : xs (insert q v) = xs v := by rw [xs,image_insert]; exact insert_eq_of_mem hqx
  have ey : ys (insert q v) = ys v := by rw [ys,image_insert]; exact insert_eq_of_mem hqy
  rw [ex] at cx
  rw [ey] at cy
  rw [ex,ey,show reserve (xs v).card (2+1) = 2 by unfold reserve; omega,
    show reserve (ys v).card (2+1) = 2 by unfold reserve; omega] at bound
  omega

theorem ell_packing {s v T : Shape} (hs : separated s) (hv : verts s ⊆ v)
    (hp : Poly T) (he : IsElbow T) (ht : verts T ⊆ v)
    (hd : Disjoint (verts s) (verts T)) :
    3 ≤ (xs v).card ∧ 3 ≤ (ys v).card ∧
      s.card + (if (xs v).card % 2 = 0 ∧ (ys v).card % 2 = 0 then 3
        else if (xs v).card % 2 = 0 ∨ (ys v).card % 2 = 0 then 2 else 1) ≤
          (xs v).card/2 * ((ys v).card/2) := by
  obtain ⟨x,y,a,b,ha,ha',hb,hb',h₁,h₂⟩ := elbow_strips hp he
  have row : verts (rectAt x b 2 1) ⊆ verts T := biUnion_subset_biUnion_of_subset_left box h₁
  have col : verts (rectAt a y 1 2) ⊆ verts T := biUnion_subset_biUnion_of_subset_left box h₂
  obtain ⟨cx,_,hrow⟩ := box_packing hs hv (by decide : 0 < 2) (by decide : 0 < 1)
    (row.trans ht) (hd.mono_right row)
  obtain ⟨_,cy,hcol⟩ := box_packing hs hv (by decide : 0 < 1) (by decide : 0 < 2)
    (col.trans ht) (hd.mono_right col)
  refine ⟨cx,cy,?_⟩
  split
  · next h => exact elbow_even hs hv ht hd ha ha' hb hb' row col h.1 h.2
  rw [show reserve (ys v).card (1+1) = 1 by unfold reserve; omega, Nat.mul_one] at hrow
  rw [show reserve (xs v).card (1+1) = 1 by unfold reserve; omega, Nat.one_mul] at hcol
  unfold reserve at hrow hcol
  split <;> omega

end DeepHoles
