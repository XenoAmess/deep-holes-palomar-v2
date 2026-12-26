module

public import DeepHoles.Cross

@[expose] public section

namespace DeepHoles
open Finset

/-- Translation by (1,1) carries the negative expansion to the positive one,
so their sharpness criteria agree. -/
theorem verts_eq_iff (s : Shape) (hs : s.Nonempty) :
    (verts s).card = s.card + (xs s).card + (ys s).card + 1 ↔
      RowIntervals s ∧ ColIntervals s ∧ Connected Near s := by
  rw [Expansion.verts_count, dil_eq_iff s hs]

/-- Each point can move horizontally to the full column. That column
connects the two rows by vertical steps. -/
private theorem edge_connected_of_full_col {v : Shape} {x : ℤ}
    (hfull : ∀ y ∈ ys v, (x,y) ∈ v) (hr : RowIntervals v) (hc : ColIntervals v) :
    Connected Edge v := by
  rintro A ⟨⟨a,b⟩,hp,ha⟩ step ⟨c,d⟩ hq
  have horizontal (y i j : ℤ) (hi : (i,y) ∈ v) (hj : (j,y) ∈ v)
      (hai : A (i,y)) : A (j,y) := by
    have hrow : Expansion.Segment (fun z => (z,y) ∈ v) := hr y
    refine hrow.propagate (fun z => A (z,y)) hi hai ?_ hj
    intro m n hm hn ham hmn hnm
    by_cases he : m = n
    · exact he ▸ ham
    exact step _ hm _ hn ham (Or.inr ⟨rfl,by dsimp; omega⟩)
  have hb := hfull b (mem_image_of_mem Prod.snd hp)
  have hd := hfull d (mem_image_of_mem Prod.snd hq)
  have hcol : Expansion.Segment (fun z => (x,z) ∈ v) := hc x
  apply horizontal d x c hd hq
  refine hcol.propagate (fun z => A (x,z)) hb (horizontal b a x hp hb ha) ?_ hd
  intro m n hm hn ham hmn hnm
  by_cases he : m = n
  · exact he ▸ ham
  exact step _ hm _ hn ham (Or.inl ⟨rfl,by dsimp; omega⟩)

theorem edge_connected_of_cross {s : Shape} {t : ℕ} (hs : separated s) (ht : target s.card t)
    (he : (xs (verts s)).card + (ys (verts s)).card = 2*t)
    (hr : RowIntervals (verts s)) (hc : ColIntervals (verts s)) :
    Connected Edge (verts s) := by
  obtain ⟨_,_,_,_,_,hfull⟩ := has_cross hs ht he
  exact edge_connected_of_full_col hfull hr hc

/-- At the sharp projection sum, the interval property gives edge
connectivity as well as two full lines in each direction. -/
theorem full_cross {s : Shape} {t : ℕ} (hs : separated s) (ht : target s.card t)
    (he : (xs (verts s)).card + (ys (verts s)).card = 2*t)
    (hr : RowIntervals (verts s)) (hc : ColIntervals (verts s)) :
    2 ≤ (fullRows (verts s)).card ∧ 2 ≤ (fullCols (verts s)).card ∧
      Connected Edge (verts s) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hrows,hcols⟩ := cross_bounds hs ht he
  exact ⟨hrows,hcols,edge_connected_of_cross hs ht he hr hc⟩

end DeepHoles
