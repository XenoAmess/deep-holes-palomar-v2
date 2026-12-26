module

public import DeepHoles.Basic
public import DeepHoles.Separation

@[expose] public section

/-! Connectivity and deep-hole witnesses for isolated seed cells, and area padding. -/
namespace DeepHoles
open Finset

private theorem edge_reverse {x y : Cell} (he : Edge x y) : Edge y x := by
  unfold Edge at *
  omega

private theorem attach {p : Shape} {x y : Cell} (hp : Poly p)
    (hy : y ∈ p) (he : Edge y x) : Poly (insert x p) := by
  refine ⟨insert_nonempty _ _, ?_⟩
  intro A hA step
  have hx : x ∈ insert x p := mem_insert_self _ _
  have start : ∃ a ∈ p, A a := by
    obtain ⟨a, ha, h⟩ := hA
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨y, hy, step _ hx _ (mem_insert_of_mem hy) h (edge_reverse he)⟩
    · exact ⟨a, ha, h⟩
  have allp := hp.2 A start (fun a ha b hb =>
    step a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact step y (mem_insert_of_mem hy) _ hx (allp y hy) he
  · exact allp a ha

/-- A cell strictly to the right of the whole polyomino cannot lie in a deep hole. -/
private theorem preserve_deep {p t : Shape} {x : Cell}
    (ht : Deep p t) (hx : ∀ a ∈ p, a.1 < x.1) : Deep (insert x p) t := by
  refine ⟨ht.1, disjoint_left.mpr ?_, ?_⟩
  · intro a ha h
    rcases mem_insert.mp h with rfl | h
    · obtain ⟨u, hu, hmax⟩ := t.exists_max_image Prod.fst ht.1.1
      have right : (u.1+1, u.2) ∈ p := by
        rcases ht.2.2 u hu (u.1+1, u.2) (by unfold Near; dsimp; omega) with hh | hh
        · have := hmax _ hh
          dsimp at this
          omega
        · exact hh
      have h₁ := hmax a ha
      have h₂ := hx _ right
      dsimp at h₂
      omega
    · exact disjoint_left.mp ht.2.1 ha h
  · intro a ha b hab
    exact (ht.2.2 a ha b hab).imp_right mem_insert_of_mem

/-- Grow by one edge-attached cell at a time, keeping every designated deep hole. -/
theorem pad {p : Shape} {h n : ℕ} (hp : Poly p) (hw : Has p h) (hn : p.card ≤ n) :
    ∃ q : Shape, Poly q ∧ Has q h ∧ q.card = n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨p, hp, hw, rfl⟩
  | succ n _ ih =>
    obtain ⟨q, hq, ⟨F, hF, hW⟩, hcard⟩ := ih
    obtain ⟨y, hy, hmax⟩ := q.exists_max_image Prod.fst hq.1
    let x : Cell := (y.1+1, y.2)
    have hx : ∀ a ∈ q, a.1 < x.1 := fun a ha => Int.lt_add_one_iff.mpr (hmax a ha)
    have hnew : x ∉ q := fun hmem => lt_irrefl _ (hx x hmem)
    refine ⟨insert x q, attach hq hy (.inr ⟨rfl, .inl rfl⟩), ⟨F, hF, ?_⟩, ?_⟩
    · exact fun t ht => preserve_deep (hW t ht) hx
    · rw [card_insert_of_notMem hnew, hcard]

/-- The eight cells around an omitted center. -/
private def OnRing (c x : Cell) : Prop := Near c x ∧ c ≠ x

private theorem ring_mem {s : Shape} {c x : Cell} (sep : separated s) (hc : c ∈ s)
    (hx : OnRing c x) : x ∈ dil (verts s) \ s :=
  mem_sdiff.mpr ⟨mem_dil_verts.mpr ⟨c, hc, hx.1⟩, fun h => hx.2 (sep c hc x h hx.1)⟩

private theorem ring_constant {A : Cell → Prop} {c : Cell}
    (step : ∀ a b, OnRing c a → OnRing c b → Edge a b → (A a ↔ A b)) :
    ∀ x, OnRing c x → (A x ↔ A (c.1-1,c.2-1)) := by
  let a : Cell := (c.1-1,c.2-1)
  let b : Cell := (c.1,  c.2-1)
  let d : Cell := (c.1+1,c.2-1)
  let e : Cell := (c.1+1,c.2)
  let f : Cell := (c.1+1,c.2+1)
  let g : Cell := (c.1,  c.2+1)
  let h : Cell := (c.1-1,c.2+1)
  let i : Cell := (c.1-1,c.2)
  have hb : A b ↔ A a := by
    apply step <;> simp [OnRing, Near, Edge, ne_eq, Prod.ext_iff, b, a] <;> omega
  have hd : A d ↔ A b := by
    apply step <;> simp [OnRing, Near, Edge, ne_eq, Prod.ext_iff, d, b] <;> omega
  have he : A e ↔ A d := by
    apply step <;> simp [OnRing, Near, Edge, ne_eq, Prod.ext_iff, e, d] <;> omega
  have hf : A f ↔ A e := by
    apply step <;> simp [OnRing, Near, Edge, ne_eq, Prod.ext_iff, f, e] <;> omega
  have hg : A g ↔ A f := by
    apply step <;> simp [OnRing, Near, Edge, ne_eq, Prod.ext_iff, g, f] <;> omega
  have hh : A h ↔ A g := by
    apply step <;> simp [OnRing, Near, Edge, ne_eq, Prod.ext_iff, h, g] <;> omega
  have hi : A i ↔ A h := by
    apply step <;> simp [OnRing, Near, Edge, ne_eq, Prod.ext_iff, i, h] <;> omega
  intro x hx
  have cases : x = a ∨ x = b ∨ x = d ∨ x = e ∨ x = f ∨ x = g ∨ x = h ∨ x = i := by
    simp only [OnRing, Near, ne_eq, Prod.ext_iff, a, b, d, e, f, g, h, i] at hx ⊢
    omega
  change A x ↔ A a
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hi, hh, hg, hf, he, hd, hb]

/-- Nearby vertices on distinct seeds determine a cell in both rings. -/
private theorem meet_rings {c d v w : Cell} (hn : ¬ Near c d)
    (hv : v ∈ box c) (hw : w ∈ box d) (hvw : Near v w) :
    ∃ z, OnRing c z ∧ OnRing d z := by
  let z : Cell := (min v.1 w.1, min v.2 w.2)
  unfold Near at hvw
  have hc := near_of_mem_box hv (show v ∈ box z by rw [mem_box_iff]; dsimp [z]; omega)
  have hd := near_of_mem_box hw (show w ∈ box z by rw [mem_box_iff]; dsimp [z]; omega)
  refine ⟨z, ⟨hc, ?_⟩, ⟨hd, ?_⟩⟩
  · intro h
    rw [← h] at hd
    unfold Near at hd hn
    omega
  · intro h
    exact hn (h ▸ hc : Near c d)

private theorem from_ring {s : Shape} {x : Cell} (hx : x ∈ dil (verts s) \ s) :
    ∃ c ∈ s, OnRing c x := by
  obtain ⟨hy, h⟩ := mem_sdiff.mp hx
  obtain ⟨c, hc, hcx⟩ := mem_dil_verts.mp hy
  exact ⟨c, hc, hcx, fun he => h (he ▸ hc)⟩

/-- Connectivity of the seed vertices lifts to edge connectivity of their punctured
dilation. On each ring we propagate to its southwest corner, then between rings. -/
theorem seed_poly {s : Shape} (hne : s.Nonempty) (sep : separated s)
    (hc : Connected Near (verts s)) : Poly (dil (verts s) \ s) := by
  constructor
  · obtain ⟨c, hc⟩ := hne
    refine ⟨(c.1-1,c.2-1), ring_mem sep hc ?_⟩
    simp [OnRing, Near, ne_eq, Prod.ext_iff]
    omega
  intro A hA step
  have full (c : Cell) (hc : c ∈ s) (x : Cell) (hx : OnRing c x) :
      A x ↔ A (c.1-1,c.2-1) := by
    refine ring_constant ?_ x hx
    intro a b ha hb he
    have ha' := ring_mem sep hc ha
    have hb' := ring_mem sep hc hb
    exact ⟨fun h => step a ha' b hb' h he, fun h => step b hb' a ha' h (edge_reverse he)⟩
  let B : Cell → Prop := fun v => ∃ c ∈ s, v ∈ box c ∧ A (c.1-1,c.2-1)
  have start : ∃ v ∈ verts s, B v := by
    obtain ⟨x, hx, h⟩ := hA
    obtain ⟨c, hc, hcx⟩ := from_ring hx
    have hv : c ∈ box c := mem_insert_self _ _
    exact ⟨c, mem_biUnion.mpr ⟨c, hc, hv⟩, c, hc, hv, (full c hc x hcx).mp h⟩
  have advance : ∀ v ∈ verts s, ∀ w ∈ verts s, B v → Near v w → B w := by
    rintro v _ w hw ⟨c, hc, hv, h⟩ hvw
    obtain ⟨d, hd, hw⟩ := mem_biUnion.mp hw
    refine ⟨d, hd, hw, ?_⟩
    by_cases hcd : c = d
    · exact hcd ▸ h
    obtain ⟨z, hcz, hdz⟩ := meet_rings (fun hn => hcd (sep c hc d hd hn)) hv hw hvw
    exact (full d hd z hdz).mp ((full c hc z hcz).mpr h)
  intro x hx
  obtain ⟨d, hd, hdx⟩ := from_ring hx
  have hv : d ∈ box d := mem_insert_self _ _
  obtain ⟨c, hc, hdc, h⟩ := hc B start advance d (mem_biUnion.mpr ⟨d, hd, hv⟩)
  have eq := sep c hc d hd (near_of_mem_box hdc hv)
  exact (full d hd x hdx).mpr (eq ▸ h)

/-- Each isolated seed is surrounded on every side and at every corner. -/
theorem seed_deep {s : Shape} (sep : separated s) {c : Cell} (hc : c ∈ s) :
    Deep (dil (verts s) \ s) {c} := by
  refine ⟨⟨singleton_nonempty _, ?_⟩, disjoint_left.mpr ?_, ?_⟩
  · intro A hA _ a ha
    obtain ⟨x, hx, h⟩ := hA
    rwa [mem_singleton.mp ha, ← mem_singleton.mp hx]
  · intro x hx hp
    exact (mem_sdiff.mp hp).2 ((mem_singleton.mp hx).symm ▸ hc)
  · intro x hx y hxy
    rw [mem_singleton.mp hx] at hxy
    by_cases hy : y ∈ s
    · exact .inl (mem_singleton.mpr (sep c hc y hy hxy).symm)
    · exact .inr (mem_sdiff.mpr ⟨mem_dil_verts.mpr ⟨c, hc, hxy⟩, hy⟩)

/-- The singletons at the seeds form a family of deep holes. -/
theorem seed_has {s : Shape} (sep : separated s) : Has (dil (verts s) \ s) s.card := by
  refine ⟨s.image (fun c => ({c} : Shape)), card_image_of_injective _ singleton_injective, ?_⟩
  intro t ht
  obtain ⟨c, hc, rfl⟩ := mem_image.mp ht
  exact seed_deep sep hc

end DeepHoles
