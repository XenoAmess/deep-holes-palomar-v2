module

public import DeepHoles.Components
public import DeepHoles.Expansion
public import DeepHoles.Connectivity

@[expose] public section

/-! Horizontal escape excludes additional finite holes, including shallow holes. -/
namespace DeepHoles
open Finset

/-- A finite four-neighbor component of the empty cells, with no corner restriction. -/
def Ordinary (p v : Shape) : Prop :=
  Poly v ∧ Disjoint v p ∧ ∀ x ∈ v, ∀ y, Edge x y → y ∈ v ∨ y ∈ p

theorem ordinary_iff_gridComponent {p v : Shape} :
    Ordinary p v ↔ GridComponent (↑p)ᶜ v := by
  rw [gridComponent_iff_finite]
  constructor
  · rintro ⟨hp, hd, step⟩
    exact ⟨hp, fun _ hx => disjoint_left.mp hd hx,
      fun x hx y hy e => (step x hx y e).resolve_right hy⟩
  · rintro ⟨hp, hd, step⟩
    refine ⟨hp, disjoint_left.mpr fun _ hx => hd hx, ?_⟩
    intro x hx y e
    by_cases hy : y ∈ p
    · exact .inr hy
    · exact .inl (step x hx y hy e)

theorem Deep.ordinary {p v : Shape} (h : Deep p v) : Ordinary p v :=
  ordinary_iff_gridComponent.mpr ((deep_iff_emptyComponent p v).mp h).1

/-- A finite hole cannot escape along a row. Its leftmost and rightmost cells
in that row have occupied exterior neighbors, forcing the hole into any
row-convex superset of the occupied cells. -/
theorem Ordinary.subset_of_rows {p v d : Shape} (hv : Ordinary p v)
    (sub : p ⊆ d) (hr : RowIntervals d) : v ⊆ d := by
  rintro ⟨x, y⟩ hx
  let row := v.filter (fun z => z.2 = y)
  have hxy : (x,y) ∈ row := mem_filter.mpr ⟨hx, rfl⟩
  have ne : row.Nonempty := ⟨_, hxy⟩
  obtain ⟨⟨a,u⟩, ha, hmin⟩ := row.exists_min_image Prod.fst ne
  obtain ⟨⟨b,w⟩, hb, hmax⟩ := row.exists_max_image Prod.fst ne
  obtain ⟨ha', eu⟩ : (a,u) ∈ v ∧ u = y := mem_filter.mp ha
  obtain ⟨hb', ew⟩ : (b,w) ∈ v ∧ w = y := mem_filter.mp hb
  subst u w
  have hl : (a-1,y) ∈ p := by
    refine (hv.2.2 _ ha' (a-1,y) (.inr ⟨rfl, .inr (by simp)⟩)).resolve_left ?_
    intro h
    have hle : a ≤ a-1 := hmin (a-1,y) (mem_filter.mpr ⟨h, rfl⟩)
    omega
  have hu : (b+1,y) ∈ p := by
    refine (hv.2.2 _ hb' (b+1,y) (.inr ⟨rfl, .inl rfl⟩)).resolve_left ?_
    intro h
    have hle : b+1 ≤ b := hmax (b+1,y) (mem_filter.mpr ⟨h, rfl⟩)
    omega
  have hax : a ≤ x := hmin _ hxy
  have hxb : x ≤ b := hmax _ hxy
  exact hr y _ _ x (sub hl) (sub hu) (by omega) (by omega)

/-- When the full region has interval rows, each ordinary hole after removing
separated cells is forced to consist of a single removed cell. -/
theorem Ordinary.eq_seed {s d v : Shape} (hv : Ordinary (d \ s) v)
    (sep : separated s) (hr : RowIntervals d) : ∃ x ∈ s, v = {x} := by
  have hd : v ⊆ d := hv.subset_of_rows sdiff_subset hr
  have hs : v ⊆ s := by
    intro x hx
    by_contra h
    exact disjoint_left.mp hv.2.1 hx (mem_sdiff.mpr ⟨hd hx, h⟩)
  obtain ⟨x, hx⟩ := hv.1.1
  refine ⟨x, hs hx, eq_singleton_iff_unique_mem.mpr ⟨hx, ?_⟩⟩
  apply hv.1.2 (· = x) ⟨x, hx, rfl⟩
  rintro a ha b hb rfl e
  exact (sep a (hs ha) b (hs hb) (by unfold Edge at e; unfold Near; omega)).symm

theorem ordinary_iff_rows {s v : Shape} (sep : separated s)
    (hr : RowIntervals (dil (verts s))) :
    Ordinary (dil (verts s) \ s) v ↔ ∃ x ∈ s, v = {x} := by
  constructor
  · exact fun h => h.eq_seed sep hr
  · rintro ⟨x, hx, rfl⟩
    exact (seed_deep sep hx).ordinary

/-- For the extremal hypotheses only row intervals and connectivity are needed
for horizontal escape. Column intervals are retained for the symmetric interface. -/
theorem ordinary_iff {s v : Shape} (sep : separated s) (hr : RowIntervals (verts s))
    (_hc : ColIntervals (verts s)) (hn : Connected Near (verts s)) :
    Ordinary (dil (verts s) \ s) v ↔ ∃ x ∈ s, v = {x} := by
  exact ordinary_iff_rows sep (dil_rows hr hn)

theorem deep_singleton_iff {s v : Shape} (sep : separated s) (hr : RowIntervals (verts s))
    (hc : ColIntervals (verts s)) (hn : Connected Near (verts s)) :
    Deep (dil (verts s) \ s) v ↔ ∃ x ∈ s, v = {x} := by
  constructor
  · exact fun h => (ordinary_iff sep hr hc hn).mp h.ordinary
  · rintro ⟨x, hx, rfl⟩
    exact seed_deep sep hx

end DeepHoles
