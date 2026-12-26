module

public import DeepHoles.Basic

@[expose] public section

/-! Four-neighbour components of arbitrary (possibly infinite) lattice sets. -/

namespace DeepHoles

/-- Vertices reached from a starting cell by a finite sequence of edge steps in A. -/
def gridComponent (A : Set Cell) (x : Cell) : Set Cell :=
  {y | x ∈ A ∧ Relation.ReflTransGen (fun u v => Edge u v ∧ v ∈ A) x y}

def GridComponent (A B : Set Cell) : Prop :=
  ∃ x ∈ A, B = gridComponent A x

variable {A B : Set Cell} {x y z : Cell}

theorem mem_gridComponent (hx : x ∈ A) : x ∈ gridComponent A x :=
  ⟨hx, .refl⟩

theorem gridComponent_subset (A : Set Cell) (x : Cell) : gridComponent A x ⊆ A := by
  rintro y ⟨hx, h⟩
  rcases h.cases_tail with rfl | ⟨_, _, _, hy⟩
  · exact hx
  · exact hy

theorem gridComponent_step (h : y ∈ gridComponent A x) (hz : z ∈ A) (e : Edge y z) :
    z ∈ gridComponent A x :=
  ⟨h.1, h.2.tail ⟨e, hz⟩⟩

theorem gridComponent_trans (h : y ∈ gridComponent A x) (k : z ∈ gridComponent A y) :
    z ∈ gridComponent A x :=
  ⟨h.1, h.2.trans k.2⟩

theorem gridComponent_symm (h : y ∈ gridComponent A x) : x ∈ gridComponent A y := by
  rcases h with ⟨hx, path⟩
  induction path with
  | refl => exact mem_gridComponent hx
  | @tail a b path e ih =>
    have ha := gridComponent_subset A x (show a ∈ gridComponent A x from ⟨hx, path⟩)
    have er : Edge b a := by
      have := e.1
      unfold Edge at *
      omega
    exact gridComponent_trans (gridComponent_step (mem_gridComponent e.2) ha er) ih

theorem gridComponent_eq (h : y ∈ gridComponent A x) :
    gridComponent A x = gridComponent A y :=
  Set.Subset.antisymm (fun _ k => gridComponent_trans (gridComponent_symm h) k)
    (fun _ k => gridComponent_trans h k)

theorem GridComponent.at_mem (h : GridComponent A B) (hy : y ∈ B) :
    B = gridComponent A y := by
  obtain ⟨_, _, rfl⟩ := h
  exact gridComponent_eq hy

theorem GridComponent.subset (h : GridComponent A B) : B ⊆ A := by
  obtain ⟨_, _, rfl⟩ := h
  exact gridComponent_subset _ _

/-- Every path stays inside a set which contains its start and is closed under steps. -/
theorem gridComponent_induction {D : Cell → Prop} (d : D x)
    (step : ∀ u ∈ A, ∀ v ∈ A, D u → Edge u v → D v)
    (path : y ∈ gridComponent A x) : D y := by
  rcases path with ⟨hx, h⟩
  induction h with
  | refl => exact d
  | @tail u v path e ih =>
    exact step u (gridComponent_subset A x ⟨hx, path⟩) v e.2 ih e.1

theorem poly_iff_paths (s : Shape) :
    Poly s ↔ s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, y ∈ gridComponent s x := by
  constructor
  · intro hs
    refine ⟨hs.1, fun x hx => hs.2 (· ∈ gridComponent s x)
      ⟨x, hx, mem_gridComponent hx⟩ ?_⟩
    exact fun _ _ _ hy h e => gridComponent_step h hy e
  · rintro ⟨hne, paths⟩
    refine ⟨hne, ?_⟩
    rintro D ⟨x, hx, h⟩ step y hy
    exact gridComponent_induction (A := s) h step (paths x hx y hy)

theorem gridComponent_iff_finite (A : Set Cell) (s : Shape) :
    GridComponent A s ↔ Poly s ∧ (↑s : Set Cell) ⊆ A ∧
      ∀ x ∈ s, ∀ y ∈ A, Edge x y → y ∈ s := by
  constructor
  · intro h
    obtain ⟨x, hx, hxe⟩ := show GridComponent A s from h
    have hs : x ∈ s := by change x ∈ (s : Set Cell); rw [hxe]; exact mem_gridComponent hx
    refine ⟨⟨⟨x, hs⟩, ?_⟩, h.subset, ?_⟩
    · rintro D ⟨u, hu, d⟩ step v hv
      have path : v ∈ gridComponent A u := h.at_mem hu ▸ (show v ∈ (s : Set Cell) from hv)
      refine (gridComponent_induction (D := fun z => z ∈ s ∧ D z)
        ⟨hu, d⟩ ?_ path).2
      intro i _ j hj di e
      have hij : i ∈ gridComponent A u := by rw [← h.at_mem hu]; exact di.1
      have js : j ∈ s := by
        change j ∈ (s : Set Cell)
        rw [h.at_mem hu]
        exact gridComponent_step hij hj e
      exact ⟨js, step i di.1 j js di.2 e⟩
    · intro u hu v hv e
      change v ∈ (s : Set Cell)
      rw [h.at_mem hu]
      exact gridComponent_step (mem_gridComponent (h.subset hu)) hv e
  · rintro ⟨⟨⟨x, hx⟩, conn⟩, sub, step⟩
    refine ⟨x, sub hx, Set.Subset.antisymm ?_ ?_⟩
    · exact fun y hy => conn (· ∈ gridComponent A x) ⟨x, hx, mem_gridComponent (sub hx)⟩
        (fun _ _ _ hv path e => gridComponent_step path (sub hv) e) y hy
    · exact fun _ path => gridComponent_induction (D := (· ∈ s)) hx
        (fun u _ v hv hu e => step u hu v hv e) path

/-- Only cells sharing a vertex can meet, including opposite cells at a corner.
The quantifier includes infinite components and all other holes. -/
theorem deep_iff_emptyComponent (p s : Shape) :
    Deep p s ↔ GridComponent (↑p)ᶜ s ∧
      ∀ T, GridComponent (↑p)ᶜ T → T ≠ ↑s → ∀ x ∈ s, ∀ y ∈ T, ¬Near x y := by
  constructor
  · rintro ⟨poly, dis, guard⟩
    have h : GridComponent (↑p)ᶜ s := by
      refine (gridComponent_iff_finite _ _).mpr ⟨poly, fun _ hx =>
        Finset.disjoint_left.mp dis hx, ?_⟩
      intro x hx y hy e
      exact (guard x hx y (by unfold Edge at e; unfold Near; omega)).resolve_right hy
    refine ⟨h, ?_⟩
    intro T ht ne x hx y hy n
    have ys := (guard x hx y n).resolve_right (ht.subset hy)
    exact ne ((ht.at_mem hy).trans (h.at_mem ys).symm)
  · rintro ⟨h, sep⟩
    refine ⟨((gridComponent_iff_finite _ _).mp h).1,
      Finset.disjoint_left.mpr (fun _ hx => h.subset hx), ?_⟩
    intro x hx y n
    by_cases hp : y ∈ p
    · exact Or.inr hp
    have ht : GridComponent (↑p)ᶜ (gridComponent (↑p)ᶜ y) := ⟨y, hp, rfl⟩
    have hy : y ∈ gridComponent (↑p)ᶜ y := mem_gridComponent hp
    have eq : gridComponent (↑p)ᶜ y = ↑s := by
      by_contra ne
      exact sep _ ht ne x hx y hy n
    exact Or.inl (show y ∈ (s : Set Cell) from eq ▸ hy)

end DeepHoles
