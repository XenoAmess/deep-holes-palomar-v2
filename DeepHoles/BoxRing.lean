module

public import DeepHoles.BoxDefs
public import DeepHoles.Maximizers
public import DeepHoles.Escape

@[expose] public section

/-! Connectivity of the forced cells for isolated holes with connected rings. -/
namespace DeepHoles
open Finset

def shell (t : Shape) : Shape := dil (verts t) \ t

theorem shell_subset {p t : Shape} (h : Deep p t) : shell t ⊆ p := by
  intro z hz
  obtain ⟨hd, hn⟩ := mem_sdiff.mp hz
  obtain ⟨x, hx, near⟩ := mem_dil_verts.mp hd
  exact (h.2.2 x hx z near).resolve_left hn

private theorem shell_meet {t u : Shape} {v w : Cell}
    (hd : Disjoint (verts t) (verts u))
    (hv : v ∈ verts t) (hw : w ∈ verts u) (hn : Near v w) :
    ∃ z ∈ shell t, z ∈ shell u := by
  let z : Cell := (min v.1 w.1, min v.2 w.2)
  unfold Near at hn
  have hvz : v ∈ box z := by rw [mem_box_iff]; dsimp [z]; omega
  have hwz : w ∈ box z := by rw [mem_box_iff]; dsimp [z]; omega
  refine ⟨z,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v,hv,mem_back_iff.mpr hvz⟩, ?_⟩,
    mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w,hw,mem_back_iff.mpr hwz⟩, ?_⟩⟩
  · exact fun hz => disjoint_left.mp hd (mem_biUnion.mpr ⟨z,hz,hwz⟩) hw
  · exact fun hz => disjoint_left.mp hd hv (mem_biUnion.mpr ⟨z,hz,hvz⟩)

/-- Propagate an edge component first within each ring and then along adjacent
vertices. The common cell is outside both holes by vertex separation. -/
theorem poly_shells {F : Finset Shape} (hf : SeparatedFamily F)
    (hn : F.Nonempty) (hp : ∀ t ∈ F, Poly (shell t))
    (hv : Connected Near (verts (F.biUnion id))) : Poly (shell (F.biUnion id)) := by
  have hw : Witness (shell (F.biUnion id)) F := hf.forced_witness
  have locate {v : Cell} (h : v ∈ verts (F.biUnion id)) : ∃ t ∈ F, v ∈ verts t := by
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp h
    obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
    exact ⟨t,ht,mem_biUnion.mpr ⟨x,hxt,he⟩⟩
  have locate_ring {z : Cell} (h : z ∈ shell (F.biUnion id)) :
      ∃ v ∈ verts (F.biUnion id), ∃ t ∈ F, v ∈ verts t ∧ z ∈ shell t := by
    obtain ⟨hd, hnz⟩ := mem_sdiff.mp h
    obtain ⟨v,hv',he⟩ := mem_biUnion.mp hd
    obtain ⟨t,ht,hvt⟩ := locate hv'
    exact ⟨v,hv',t,ht,hvt,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨v,hvt,he⟩,
      fun hz => hnz (mem_biUnion.mpr ⟨t,ht,hz⟩)⟩⟩
  constructor
  · obtain ⟨t,ht⟩ := hn
    exact (hp t ht).1.mono (shell_subset (hw t ht))
  intro A hA step
  have inside (t : Shape) (ht : t ∈ F) (h : ∃ z ∈ shell t, A z) :
      ∀ z ∈ shell t, A z := by
    have sub := shell_subset (hw t ht)
    exact (hp t ht).2 A h (fun x hx y hy => step x (sub hx) y (sub hy))
  let B := fun v => ∃ t ∈ F, v ∈ verts t ∧ ∃ z ∈ shell t, A z
  have start : ∃ v ∈ verts (F.biUnion id), B v := by
    obtain ⟨z,hz,h⟩ := hA
    obtain ⟨v,hv',t,ht,hvt,hr⟩ := locate_ring hz
    exact ⟨v,hv',t,ht,hvt,z,hr,h⟩
  have advance : ∀ v ∈ verts (F.biUnion id), ∀ w ∈ verts (F.biUnion id),
      B v → Near v w → B w := by
    rintro v _ w hw' ⟨t,ht,hvt,h⟩ near
    obtain ⟨u,hu,hwu⟩ := locate hw'
    refine ⟨u,hu,hwu,?_⟩
    by_cases eq : t = u
    · exact eq ▸ h
    obtain ⟨z,hzt,hzu⟩ := shell_meet (deep_disjoint (hw t ht) (hw u hu) eq) hvt hwu near
    exact ⟨z,hzu,inside t ht h z hzt⟩
  intro z hz
  obtain ⟨v,hv',t,ht,hvt,hzt⟩ := locate_ring hz
  obtain ⟨u,hu,hvu,h⟩ := hv B start advance v hv'
  have eq : u = t := by
    by_contra ne
    exact disjoint_left.mp (deep_disjoint (hw u hu) (hw t ht) ne) hvu hvt
  exact inside t ht (eq ▸ h) z hzt

/-- An edge-closed predicate is constant on any horizontal or vertical segment. -/
private theorem along_segment {s : Shape} {A : Cell → Prop}
    (step : ∀ x ∈ s, ∀ y ∈ s, A x → Edge x y → A y)
    {l r i j : ℤ} (f : ℤ → Cell)
    (adj : ∀ a b, a ≤ b+1 → b ≤ a+1 → a = b ∨ Edge (f a) (f b))
    (sub : ∀ a, l ≤ a → a ≤ r → f a ∈ s)
    (hi : l ≤ i ∧ i ≤ r) (hj : l ≤ j ∧ j ≤ r) : A (f i) ↔ A (f j) := by
  have sg : Expansion.Segment (fun k => l ≤ k ∧ k ≤ r) := by
    intro a b k ha hb h₁ h₂
    exact ⟨ha.1.trans h₁,h₂.trans hb.2⟩
  have move : ∀ a b, (l ≤ a ∧ a ≤ r) → (l ≤ b ∧ b ≤ r) → A (f a) →
      a ≤ b+1 → b ≤ a+1 → A (f b) := by
    intro a b ha hb h h₁ h₂
    rcases adj a b h₁ h₂ with rfl | e
    · exact h
    · exact step _ (sub a ha.1 ha.2) _ (sub b hb.1 hb.2) h e
  exact ⟨fun h => sg.propagate (fun k => A (f k)) hi h move hj,
    fun h => sg.propagate (fun k => A (f k)) hj h move hi⟩

private theorem rect_poly {x y : ℤ} {u w : ℕ} (hu : 0 < u) (hw : 0 < w) :
    Poly (rectAt x y u w) := by
  refine ⟨⟨(x,y),by rw [mem_rectAt]; dsimp; omega⟩,?_⟩
  intro A hA step
  have corner (p : Cell) (hp : p ∈ rectAt x y u w) : A p ↔ A (x,y) := by
    rw [mem_rectAt] at hp
    refine Iff.trans (b := A (x,p.2)) ?_ ?_
    · apply along_segment (l := x) (r := x+u-1) (i := p.1) (j := x)
        step (fun k => (k,p.2))
      · intro a b _ _; unfold Edge; dsimp; omega
      · intro a _ _; rw [mem_rectAt]; dsimp; omega
      · omega
      · omega
    · apply along_segment (l := y) (r := y+w-1) (i := p.2) (j := y)
        step (fun k => (x,k))
      · intro a b _ _; unfold Edge; dsimp; omega
      · intro a _ _; rw [mem_rectAt]; dsimp; omega
      · omega
      · omega
  obtain ⟨p,hp,h⟩ := hA
  exact fun q hq => (corner q hq).mpr ((corner p hp).mp h)

private theorem mem_shell_rect {x y : ℤ} {u w : ℕ} (hu : 0 < u) (hw : 0 < w)
    {p : Cell} : p ∈ shell (rectAt x y u w) ↔
    (x-1 ≤ p.1 ∧ p.1 ≤ x+u) ∧ (y-1 ≤ p.2 ∧ p.2 ≤ y+w) ∧
    (p.1 = x-1 ∨ p.1 = x+u ∨ p.2 = y-1 ∨ p.2 = y+w) := by
  rw [shell, mem_sdiff, mem_dil_verts, mem_rectAt]
  constructor
  · rintro ⟨⟨q,hq,h⟩, hn⟩
    rw [mem_rectAt] at hq
    unfold Near at h
    omega
  · intro h
    refine ⟨⟨(min (max x p.1) (x+u-1),min (max y p.2) (y+w-1)),?_,?_⟩,by omega⟩
    · rw [mem_rectAt]; dsimp; omega
    · unfold Near; dsimp; omega

/-- A rectangular hole has four complete sides of occupied cells, with corners. -/
theorem shell_rect_poly {x y : ℤ} {u w : ℕ} (hu : 0 < u) (hw : 0 < w) :
    Poly (shell (rectAt x y u w)) := by
  refine ⟨⟨(x-1,y-1),by rw [mem_shell_rect hu hw]; dsimp; omega⟩,?_⟩
  intro A hA step
  have row {i j : ℤ} (he : j = y-1 ∨ j = y+w) (hi : x-1 ≤ i ∧ i ≤ x+u) :
      A (i,j) ↔ A (x-1,j) := by
    apply along_segment (l := x-1) (r := x+u) (i := i) (j := x-1)
      step (fun k => (k,j))
    · intro a b _ _; unfold Edge; dsimp; omega
    · intro a _ _; rw [mem_shell_rect hu hw]; dsimp; omega
    · exact hi
    · omega
  have col {i j : ℤ} (he : i = x-1 ∨ i = x+u) (hj : y-1 ≤ j ∧ j ≤ y+w) :
      A (i,j) ↔ A (i,y-1) := by
    apply along_segment (l := y-1) (r := y+w) (i := j) (j := y-1)
      step (fun k => (i,k))
    · intro a b _ _; unfold Edge; dsimp; omega
    · intro a _ _; rw [mem_shell_rect hu hw]; dsimp; omega
    · exact hj
    · omega
  have corner (p : Cell) (hp : p ∈ shell (rectAt x y u w)) :
      A p ↔ A (x-1,y-1) := by
    obtain ⟨hi,hj,he⟩ := (mem_shell_rect hu hw).mp hp
    by_cases h : p.1 = x-1 ∨ p.1 = x+u
    · exact (col h hj).trans (row (.inl rfl) hi)
    · exact (row (Or.resolve_left (or_assoc.symm.mp he) h) hi).trans (col (.inl rfl) hj)
  obtain ⟨p,hp,h⟩ := hA
  exact fun q hq => (corner q hq).mpr ((corner p hp).mp h)

private theorem rect_one (z : Cell) : rectAt z.1 z.2 1 1 = {z} := by
  ext p
  rw [mem_rectAt,mem_singleton,Prod.ext_iff]
  omega

private def plusUnits (T s : Shape) : Finset Shape :=
  insert T (s.image (fun z => ({z} : Shape)))

private theorem mem_plusUnits {T s t : Shape} :
    t ∈ plusUnits T s ↔ t = T ∨ ∃ z ∈ s, t = {z} := by
  rw [plusUnits,mem_insert,mem_image]
  exact or_congr Iff.rfl (exists_congr (fun z => and_congr Iff.rfl eq_comm))

private theorem union_plusUnits (T s : Shape) : (plusUnits T s).biUnion id = T ∪ s := by
  ext p
  simp only [plusUnits,biUnion_insert,id_eq,mem_union,mem_biUnion,mem_image]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,h⟩
    rwa [mem_singleton.mp h]
  · intro h
    exact ⟨{p},⟨p,h,rfl⟩,mem_singleton_self _⟩

private theorem sep_plusUnits {T s : Shape} (ht : Poly T)
    (hs : separated s) (hd : Disjoint (verts s) (verts T)) :
    SeparatedFamily (plusUnits T s) := by
  have hsep (p : Cell) (hp : p ∈ s) (q : Cell) (hq : q ∈ T) : ¬Near p q := by
    intro h
    obtain ⟨v,hv,hw⟩ := near_iff_exists_mem_box.mp h
    exact disjoint_left.mp hd (mem_biUnion.mpr ⟨p,hp,hv⟩) (mem_biUnion.mpr ⟨q,hq,hw⟩)
  constructor
  · intro t ht'
    rcases mem_plusUnits.mp ht' with rfl | ⟨z,_,rfl⟩
    · exact ht
    · rw [← rect_one z]
      exact rect_poly (by decide) (by decide)
  intro a ha b hb x hx y hy h
  rcases mem_plusUnits.mp ha with rfl | ⟨z,hz,rfl⟩
  · rcases mem_plusUnits.mp hb with rfl | ⟨v,hv,rfl⟩
    · rfl
    · obtain rfl := mem_singleton.mp hy
      exact (hsep _ hv _ hx (by unfold Near at *; omega)).elim
  · obtain rfl := mem_singleton.mp hx
    rcases mem_plusUnits.mp hb with rfl | ⟨v,hv,rfl⟩
    · exact (hsep _ hz _ hy h).elim
    · obtain rfl := mem_singleton.mp hy
      rw [hs _ hz _ hv h]

private theorem card_plusUnits {T s : Shape} (hd : Disjoint (verts s) (verts T)) :
    (plusUnits T s).card = s.card + 1 := by
  have fresh : T ∉ s.image (fun z => ({z} : Shape)) := by
    intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have hz' : z ∈ box z := mem_insert_self _ _
    exact disjoint_left.mp hd (mem_biUnion.mpr ⟨z,hz,hz'⟩)
      (mem_biUnion.mpr ⟨z,mem_singleton_self _,hz'⟩)
  rw [plusUnits,card_insert_of_notMem fresh,card_image_of_injective _ singleton_injective]

/-- Join the outer ring of a prescribed hole to the rings of isolated unit holes.
Only the prescribed hole and its own outer ring need separate connectivity proofs. -/
theorem hole_ring {s T : Shape} (htp : Poly T) (hsh : Poly (dil (verts T) \ T))
    (hs : separated s) (hd : Disjoint (verts s) (verts T))
    (hv : Connected Near (verts (T ∪ s))) :
    Poly (dil (verts (T ∪ s)) \ (T ∪ s)) ∧
    Deep (dil (verts (T ∪ s)) \ (T ∪ s)) T ∧
    Has (dil (verts (T ∪ s)) \ (T ∪ s)) (s.card+1) := by
  have hf := sep_plusUnits htp hs hd
  have ht : T ∈ plusUnits T s := mem_insert_self _ _
  have hp : ∀ t ∈ plusUnits T s, Poly (shell t) := by
    intro t h
    rcases mem_plusUnits.mp h with h | ⟨z,_,rfl⟩
    · rw [h]
      exact hsh
    · rw [← rect_one z]
      exact shell_rect_poly (by decide) (by decide)
  have hwit := hf.forced_witness
  rw [union_plusUnits] at hwit
  refine ⟨?_,hwit _ ht,plusUnits T s,card_plusUnits hd,hwit⟩
  rw [← union_plusUnits]
  exact poly_shells hf ⟨_,ht⟩ hp (by rw [union_plusUnits]; exact hv)

/-- Removing a rectangle and separated unit cells leaves a polyomino whenever
the combined vertex set is king-connected. Each removed set is a deep hole. -/
theorem box_ring {s : Shape} {x y : ℤ} {u w : ℕ} (hu : 0 < u) (hw : 0 < w)
    (hs : separated s) (hd : Disjoint (verts s) (verts (rectAt x y u w)))
    (hv : Connected Near (verts (rectAt x y u w ∪ s))) :
    Poly (dil (verts (rectAt x y u w ∪ s)) \ (rectAt x y u w ∪ s)) ∧
    Deep (dil (verts (rectAt x y u w ∪ s)) \ (rectAt x y u w ∪ s)) (rectAt x y u w) ∧
    Has (dil (verts (rectAt x y u w ∪ s)) \ (rectAt x y u w ∪ s)) (s.card+1) :=
  hole_ring (rect_poly hu hw) (shell_rect_poly hu hw) hs hd hv

private theorem prescribed_deep {s t : Shape} {x y : ℤ} {u w : ℕ} (hu : 0 < u)
    (hw : 0 < w) (hs : separated s) (hd : Disjoint (verts s) (verts (rectAt x y u w)))
    (h : t = rectAt x y u w ∨ ∃ z ∈ s, t = {z}) :
    Deep (dil (verts (rectAt x y u w ∪ s)) \ (rectAt x y u w ∪ s)) t := by
  have hwit := (sep_plusUnits (rect_poly hu hw) hs hd).forced_witness
  rw [union_plusUnits] at hwit
  exact hwit t (mem_plusUnits.mpr h)

/-- If the combined vertices have interval rows, every additional empty cell
can escape to the exterior. This excludes additional shallow holes as well. -/
theorem box_ordinary_iff {s t : Shape} {x y : ℤ} {u w : ℕ} (hu : 0 < u) (hw : 0 < w)
    (hs : separated s) (hd : Disjoint (verts s) (verts (rectAt x y u w)))
    (hr : RowIntervals (verts (rectAt x y u w ∪ s)))
    (hv : Connected Near (verts (rectAt x y u w ∪ s))) :
    Ordinary (dil (verts (rectAt x y u w ∪ s)) \ (rectAt x y u w ∪ s)) t ↔
    t = rectAt x y u w ∨ ∃ z ∈ s, t = {z} := by
  constructor
  · intro ht
    have ht' := ht.subset_of_rows sdiff_subset (dil_rows hr hv)
    obtain ⟨z,hz⟩ := ht.1.1
    have hz' : z ∈ rectAt x y u w ∪ s := by
      by_contra hn
      exact disjoint_left.mp ht.2.1 hz (mem_sdiff.mpr ⟨ht' hz,hn⟩)
    rw [← union_plusUnits] at hz'
    obtain ⟨v,hv',hzv⟩ := mem_biUnion.mp hz'
    have h := mem_plusUnits.mp hv'
    have ho := (prescribed_deep hu hw hs hd h).ordinary
    have same : (↑t : Set Cell) = ↑v :=
      ((ordinary_iff_gridComponent.mp ht).at_mem hz).trans
        ((ordinary_iff_gridComponent.mp ho).at_mem hzv).symm
    rwa [show t = v from Finset.coe_injective same]
  · exact fun h => (prescribed_deep hu hw hs hd h).ordinary

theorem box_deep_iff {s t : Shape} {x y : ℤ} {u w : ℕ} (hu : 0 < u) (hw : 0 < w)
    (hs : separated s) (hd : Disjoint (verts s) (verts (rectAt x y u w)))
    (hr : RowIntervals (verts (rectAt x y u w ∪ s)))
    (hv : Connected Near (verts (rectAt x y u w ∪ s))) :
    Deep (dil (verts (rectAt x y u w ∪ s)) \ (rectAt x y u w ∪ s)) t ↔
    t = rectAt x y u w ∨ ∃ z ∈ s, t = {z} :=
  ⟨fun h => (box_ordinary_iff hu hw hs hd hr hv).mp h.ordinary,
    prescribed_deep hu hw hs hd⟩

end DeepHoles
