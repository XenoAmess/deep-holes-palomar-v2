module

public import DeepHoles.Components
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
The planar interpretation of the lattice model. A point is interior to a set of
closed tiles exactly when all its incident tiles are present. This description
works even for infinite tile sets, in particular the set of empty cells.
-/

namespace DeepHoles

open Set

abbrev Plane := ℝ × ℝ

/-- A closed unit square, indexed by its lower left corner. -/
def tile (x : Cell) : Set Plane :=
  Icc (x.1 : ℝ) (x.1 + 1) ×ˢ Icc (x.2 : ℝ) (x.2 + 1)

def tiles (A : Set Cell) : Set Plane := ⋃ x ∈ A, tile x

/-- Points incident only to cells from A. -/
def region (A : Set Cell) : Set Plane := {z | ∀ x, z ∈ tile x → x ∈ A}

private def core (x : Cell) : Set Plane :=
  Ioo (x.1 : ℝ) (x.1 + 1) ×ˢ Ioo (x.2 : ℝ) (x.2 + 1)

variable {A B : Set Cell} {x y : Cell} {z : Plane}

private theorem tile_cover (z : Plane) : ∃ x, z ∈ tile x :=
  ⟨(⌊z.1⌋, ⌊z.2⌋), ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

private theorem core_nonempty (x : Cell) : (core x).Nonempty :=
  (nonempty_Ioo.mpr (by linarith : (x.1 : ℝ) < x.1 + 1)).prod
    (nonempty_Ioo.mpr (by linarith : (x.2 : ℝ) < x.2 + 1))

private theorem core_sub (x : Cell) : core x ⊆ tile x :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩

private theorem closure_core (x : Cell) : closure (core x) = tile x := by
  unfold core tile
  rw [closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by linarith)]

private theorem axis_unique {a b : ℤ} {r : ℝ}
    (h : r ∈ Ioo (a : ℝ) (a + 1)) (k : r ∈ Icc (b : ℝ) (b + 1)) : a = b := by
  have ab : a < b + 1 := by exact_mod_cast h.1.trans_le k.2
  have ba : b < a + 1 := by exact_mod_cast k.1.trans_lt h.2
  omega

private theorem core_region (hx : x ∈ A) : core x ⊆ region A := by
  intro z hz y hy
  have eq := Prod.ext (axis_unique hz.1 hy.1) (axis_unique hz.2 hy.2)
  exact eq ▸ hx

private noncomputable def window (r : ℝ) : Set ℝ := Ioo ((⌈r⌉ : ℝ) - 1) (⌊r⌋ + 1)

private theorem mem_window (r : ℝ) : r ∈ window r :=
  ⟨by linarith [Int.ceil_lt_add_one r], Int.lt_floor_add_one r⟩

private theorem axis_window {a : ℤ} {r t : ℝ} (ht : t ∈ window r)
    (ha : t ∈ Icc (a : ℝ) (a + 1)) : r ∈ Icc (a : ℝ) (a + 1) := by
  have lower : a < ⌊r⌋ + 1 := by exact_mod_cast ha.1.trans_lt ht.2
  have upper : ⌈r⌉ < a + 1 + 1 := by
    have := ht.1.trans_le ha.2
    exact_mod_cast (show (⌈r⌉ : ℝ) < (a : ℝ) + 1 + 1 by linarith)
  refine ⟨Int.le_floor.mp (by omega), ?_⟩
  exact_mod_cast (Int.ceil_le.mp (show ⌈r⌉ ≤ a + 1 by omega))

theorem isOpen_region (A : Set Cell) : IsOpen (region A) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro z hz
  refine ⟨window z.1 ×ˢ window z.2, ?_, isOpen_Ioo.prod isOpen_Ioo,
    mem_window _, mem_window _⟩
  exact fun _ ht x hx => hz x ⟨axis_window ht.1 hx.1, axis_window ht.2 hx.2⟩

theorem region_compl (A : Set Cell) : region Aᶜ = (tiles A)ᶜ := by
  ext z
  simp [region, tiles, imp_not_comm]

theorem region_sub_tiles (A : Set Cell) : region A ⊆ tiles A := by
  intro z hz
  obtain ⟨x, hx⟩ := tile_cover z
  exact mem_iUnion₂_of_mem (hz x hx) hx

theorem closure_region (A : Set Cell) : closure (region A) = tiles A := by
  apply Set.Subset.antisymm
  · apply closure_minimal (region_sub_tiles A)
    rw [← isOpen_compl_iff, ← region_compl]
    exact isOpen_region _
  · refine iUnion₂_subset fun x hx => ?_
    rw [← closure_core]
    exact closure_mono (core_region hx)

theorem region_eq_interior (A : Set Cell) : region A = interior (tiles A) := by
  have h := closure_region Aᶜ
  rw [region_compl, closure_compl] at h
  rw [← compl_compl A, region_compl, ← h, compl_compl, compl_compl]

theorem region_injective : Function.Injective region := by
  suffices ∀ A : Set Cell, ∀ x, x ∈ A ↔ core x ⊆ region A by
    intro A B eq
    ext x
    rw [this A x, this B x, eq]
  intro A x
  refine ⟨core_region, ?_⟩
  intro h
  obtain ⟨z, hz⟩ := core_nonempty x
  exact h hz x (core_sub x hz)

theorem region_bounded_iff (A : Set Cell) :
    Bornology.IsBounded (region A) ↔ A.Finite := by
  constructor
  · intro h
    have cl := h.closure
    rw [closure_region, isBounded_iff_bddBelow_bddAbove] at cl
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := cl
    refine (finite_Icc (⌈a.1⌉, ⌈a.2⌉) (⌊b.1⌋, ⌊b.2⌋)).subset ?_
    intro x hx
    have pt : ((x.1 : ℝ), (x.2 : ℝ)) ∈ tiles A :=
      mem_iUnion₂_of_mem hx
        ⟨⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩,
          ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩⟩
    exact ⟨⟨Int.ceil_le.mpr (ha pt).1, Int.ceil_le.mpr (ha pt).2⟩,
      ⟨Int.le_floor.mpr (hb pt).1, Int.le_floor.mpr (hb pt).2⟩⟩
  · intro h
    have c : IsCompact (tiles A) :=
      h.isCompact_biUnion (fun _ _ => isCompact_Icc.prod isCompact_Icc)
    exact c.isBounded.subset (region_sub_tiles A)

private theorem axis_near {a b : ℤ} {r : ℝ} (h : r ∈ Icc (a : ℝ) (a + 1))
    (k : r ∈ Icc (b : ℝ) (b + 1)) : a ≤ b + 1 := by
  exact_mod_cast h.1.trans k.2

private theorem axis_meet {a b : ℤ} (h : a ≤ b + 1) (k : b ≤ a + 1) :
    ∃ r : ℝ, r ∈ Icc (a : ℝ) (a + 1) ∧ r ∈ Icc (b : ℝ) (b + 1) := by
  refine ⟨max (a : ℝ) b, ⟨le_max_left _ _, max_le (by linarith) ?_⟩,
    ⟨le_max_right _ _, max_le ?_ (by linarith)⟩⟩
  · exact_mod_cast k
  · exact_mod_cast h

theorem near_iff_tile_inter (x y : Cell) : Near x y ↔ (tile x ∩ tile y).Nonempty := by
  constructor
  · rintro ⟨ab, ba, cd, dc⟩
    obtain ⟨r, hr, kr⟩ := axis_meet ab ba
    obtain ⟨s, hs, ks⟩ := axis_meet cd dc
    exact ⟨(r, s), ⟨hr, hs⟩, kr, ks⟩
  · rintro ⟨_, hx, hy⟩
    exact ⟨axis_near hx.1 hy.1, axis_near hy.1 hx.1,
      axis_near hx.2 hy.2, axis_near hy.2 hx.2⟩

/-- Distinct components have disjoint interiors. Their boundaries meet precisely
when one of their closed squares meets a closed square of the other component. -/
theorem frontier_disjoint_iff (d : Disjoint A B) :
    Disjoint (frontier (region A)) (frontier (region B)) ↔
      ∀ x ∈ A, ∀ y ∈ B, ¬Near x y := by
  rw [(isOpen_region A).frontier_eq, (isOpen_region B).frontier_eq,
    closure_region, closure_region, Set.disjoint_left]
  constructor
  · intro h x hx y hy n
    obtain ⟨z, zx, zy⟩ := (near_iff_tile_inter x y).mp n
    exact h ⟨mem_iUnion₂_of_mem hx zx, fun k => Set.disjoint_left.mp d (k y zy) hy⟩
      ⟨mem_iUnion₂_of_mem hy zy, fun k => Set.disjoint_left.mp d hx (k x zx)⟩
  · intro h z hz kz
    obtain ⟨x, hx, zx⟩ := mem_iUnion₂.mp hz.1
    obtain ⟨y, hy, zy⟩ := mem_iUnion₂.mp kz.1
    exact h x hx y hy ((near_iff_tile_inter _ _).mpr ⟨z, zx, zy⟩)

private theorem axis_pair {a b : ℤ} (e : a + 1 = b ∨ b + 1 = a) :
    ∃ r : ℝ, r ∈ Icc (a : ℝ) (a + 1) ∧ r ∈ Icc (b : ℝ) (b + 1) ∧
      ∀ c : ℤ, r ∈ Icc (c : ℝ) (c + 1) → c = a ∨ c = b := by
  obtain ⟨r, hr, kr⟩ := axis_meet (a := a) (b := b) (by omega) (by omega)
  refine ⟨r, hr, kr, ?_⟩
  intro c hc
  have := axis_near hc hr
  have := axis_near hr hc
  have := axis_near hc kr
  have := axis_near kr hc
  omega

/-- Each shared edge contains a point incident to exactly those two cells. -/
private theorem edge_point (hx : x ∈ A) (hy : y ∈ A) (e : Edge x y) :
    ∃ z ∈ region A, z ∈ tile x ∧ z ∈ tile y := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩⟩ := core_nonempty x
  rcases e with ⟨eq, e⟩ | ⟨eq, e⟩
  · obtain ⟨r, hr, kr, pair⟩ := axis_pair e
    have ax := Ioo_subset_Icc_self ha
    refine ⟨(a, r), ?_, ⟨ax, hr⟩, ⟨?_, kr⟩⟩
    · intro c hc
      have ex := axis_unique ha hc.1
      rcases pair c.2 hc.2 with ec | ec
      · exact (Prod.ext ex ec.symm : x = c) ▸ hx
      · exact (Prod.ext (eq.symm.trans ex) ec.symm : y = c) ▸ hy
    · rw [← eq]; exact ax
  · obtain ⟨r, hr, kr, pair⟩ := axis_pair e
    have by' := Ioo_subset_Icc_self hb
    refine ⟨(r, b), ?_, ⟨hr, by'⟩, ⟨kr, ?_⟩⟩
    · intro c hc
      have ey := axis_unique hb hc.2
      rcases pair c.1 hc.1 with ec | ec
      · exact (Prod.ext ec.symm ey : x = c) ▸ hx
      · exact (Prod.ext ec.symm (eq.symm.trans ey) : y = c) ▸ hy
    · rw [← eq]; exact by'

private theorem region_mono (h : A ⊆ B) : region A ⊆ region B :=
  fun _ hz x hx => h (hz x hx)

/-- Even at a lattice vertex the incident cells belong to one four-neighbour
component, since an intermediate cell with the two mixed coordinates is present. -/
private theorem incident_component (hz : z ∈ region A) (hx : z ∈ tile x) :
    z ∈ region (gridComponent A x) := by
  intro y hy
  have n := (near_iff_tile_inter x y).mpr ⟨z, hx, hy⟩
  let c : Cell := (x.1, y.2)
  have hc : c ∈ A := hz c ⟨hx.1, hy.2⟩
  have hxc : c ∈ gridComponent A x := by
    by_cases h : x.2 = y.2
    · have eq : c = x := Prod.ext rfl h.symm
      rw [eq]
      exact mem_gridComponent (hz x hx)
    · exact gridComponent_step (mem_gridComponent (hz x hx)) hc
        (Or.inl ⟨rfl, by unfold Near at n; dsimp [c]; omega⟩)
  by_cases h : x.1 = y.1
  · have eq : c = y := Prod.ext h rfl
    exact eq ▸ hxc
  · exact gridComponent_step hxc (hz y hy)
      (Or.inr ⟨rfl, by unfold Near at n; dsimp [c]; omega⟩)

private theorem component_sub_region (hz : z ∈ region A) (hx : z ∈ tile x) :
    connectedComponentIn (region A) z ⊆ region (gridComponent A x) := by
  let C := gridComponent A x
  have dis : Disjoint (region C) (region (A \ C)) := by
    refine Set.disjoint_left.mpr ?_
    intro u hu ku
    obtain ⟨y, hy⟩ := tile_cover u
    exact (ku y hy).2 (hu y hy)
  have split : region A ⊆ region C ∪ region (A \ C) := by
    intro u hu
    by_cases h : u ∈ region C
    · exact Or.inl h
    · refine Or.inr (fun y hy => ⟨hu y hy, ?_⟩)
      intro yc
      have eq : C = gridComponent A y := gridComponent_eq yc
      exact h (eq.symm ▸ incident_component hu hy)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isOpen_region C) (isOpen_region (A \ C)) dis
    ((connectedComponentIn_subset _ _).trans split)
    ⟨z, mem_connectedComponentIn hz, incident_component hz hx⟩

private theorem piece_sub_component (hx : x ∈ A) {u : Plane}
    (hu : u ∈ connectedComponentIn (region A) z) (hu' : u ∈ tile x) :
    tile x ∩ region A ⊆ connectedComponentIn (region A) z := by
  have hp : IsPreconnected (core x) := isPreconnected_Ioo.prod isPreconnected_Ioo
  have h : IsPreconnected (tile x ∩ region A) :=
    hp.subset_closure (subset_inter (core_sub x) (core_region hx))
      (by rw [closure_core]; exact inter_subset_left)
  rw [connectedComponentIn_eq hu]
  exact h.subset_connectedComponentIn
    ⟨hu', connectedComponentIn_subset _ _ hu⟩ inter_subset_right

/-- The component of a point in the planar interior is exactly the interior of
the tiles reachable from any incident cell. No finiteness hypothesis is used. -/
theorem connectedComponentIn_region (hz : z ∈ region A) (hx : z ∈ tile x) :
    connectedComponentIn (region A) z = region (gridComponent A x) := by
  refine Set.Subset.antisymm (component_sub_region hz hx) ?_
  have hp : ∀ y ∈ gridComponent A x, tile y ∩ region A ⊆ connectedComponentIn (region A) z := by
    intro y path
    refine gridComponent_induction
      (D := fun c => tile c ∩ region A ⊆ connectedComponentIn (region A) z)
      (piece_sub_component (hz x hx) (mem_connectedComponentIn hz) hx) ?_ path
    intro a ha b hb k e
    obtain ⟨u, hu, ua, ub⟩ := edge_point ha hb e
    exact piece_sub_component hb (k ⟨ua, hu⟩) ub
  intro u hu
  obtain ⟨y, hy⟩ := tile_cover u
  exact hp y (hu y hy) ⟨hy, region_mono (gridComponent_subset A x) hu⟩

/-- Nonempty component in the subspace topology. -/
def PlaneComponent (U V : Set Plane) : Prop :=
  ∃ z ∈ U, V = connectedComponentIn U z

theorem planeComponent_iff {V : Set Plane} :
    PlaneComponent (region A) V ↔ ∃ B, GridComponent A B ∧ V = region B := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx⟩ := tile_cover z
    exact ⟨gridComponent A x, ⟨x, hz x hx, rfl⟩, connectedComponentIn_region hz hx⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨z, hz⟩ := core_nonempty x
    have hu := core_region hx hz
    exact ⟨z, hu, (connectedComponentIn_region hu (core_sub x hz)).symm⟩

theorem planeComponent_region_iff :
    PlaneComponent (region A) (region B) ↔ GridComponent A B := by
  rw [planeComponent_iff]
  constructor
  · rintro ⟨C, hC, e⟩
    rw [region_injective e]
    exact hC
  · exact fun h => ⟨B, h, rfl⟩

theorem poly_iff_isConnected_interior (p : Shape) :
    Poly p ↔ IsConnected (interior (tiles p)) := by
  rw [← region_eq_interior]
  have self : Poly p ↔ GridComponent (↑p) p := by
    rw [gridComponent_iff_finite]
    exact ⟨fun h => ⟨h, subset_rfl, fun _ _ _ hy _ => hy⟩, fun h => h.1⟩
  rw [self, ← planeComponent_region_iff]
  constructor
  · rintro ⟨z, hz, eq⟩
    exact ⟨⟨z, hz⟩, eq.symm ▸ isPreconnected_connectedComponentIn⟩
  · rintro ⟨⟨z, hz⟩, h⟩
    exact ⟨z, hz, (h.connectedComponentIn hz).symm⟩

/-- A bounded connected component of the complement of the closed polyomino,
with frontier disjoint from that of every other component, bounded or not. -/
def PlaneDeep (p : Shape) (U : Set Plane) : Prop :=
  PlaneComponent (tiles p)ᶜ U ∧ Bornology.IsBounded U ∧
    ∀ V, PlaneComponent (tiles p)ᶜ V → V ≠ U → Disjoint (frontier U) (frontier V)

private theorem component_disjoint (h : GridComponent A B) {C : Set Cell}
    (k : GridComponent A C) (ne : C ≠ B) : Disjoint B C :=
  Set.disjoint_left.mpr fun _ hb hc => ne ((k.at_mem hc).trans (h.at_mem hb).symm)

theorem deep_iff_planeDeep (p s : Shape) : Deep p s ↔ PlaneDeep p (region s) := by
  rw [deep_iff_emptyComponent]
  unfold PlaneDeep
  rw [← region_compl, planeComponent_region_iff, region_bounded_iff]
  constructor
  · rintro ⟨h, sep⟩
    refine ⟨h, s.finite_toSet, ?_⟩
    intro V hv ne
    obtain ⟨C, hc, rfl⟩ := planeComponent_iff.mp hv
    have ne' : C ≠ ↑s := fun e => ne (congrArg region e)
    exact (frontier_disjoint_iff (component_disjoint h hc ne')).mpr (sep C hc ne')
  · rintro ⟨h, _, sep⟩
    refine ⟨h, ?_⟩
    intro C hc ne
    have ne' : region C ≠ region s := fun e => ne (region_injective e)
    exact (frontier_disjoint_iff (component_disjoint h hc ne)).mp
      (sep (region C) (planeComponent_region_iff.mpr hc) ne')

/-- Conversely no bounded, separated planar component is lost when passing to
finite sets of lattice squares. -/
theorem planeDeep_iff_exists {p : Shape} {U : Set Plane} :
    PlaneDeep p U ↔ ∃ s : Shape, Deep p s ∧ U = region s := by
  constructor
  · intro h
    have hc := h.1
    rw [← region_compl, planeComponent_iff] at hc
    obtain ⟨B, _, rfl⟩ := hc
    have fin := (region_bounded_iff B).mp h.2.1
    refine ⟨fin.toFinset, (deep_iff_planeDeep _ _).mpr ?_, ?_⟩
    · rw [fin.coe_toFinset]
      exact h
    · rw [fin.coe_toFinset]
  · rintro ⟨s, hs, rfl⟩
    exact (deep_iff_planeDeep p s).mp hs

theorem deep_bijOn (p : Shape) :
    Set.BijOn (fun s : Shape => region s) {s | Deep p s} {U | PlaneDeep p U} := by
  refine ⟨fun s h => (deep_iff_planeDeep p s).mp h, ?_, ?_⟩
  · exact fun _ _ _ _ eq => Finset.coe_injective (region_injective eq)
  · intro U h
    obtain ⟨s, hs, rfl⟩ := planeDeep_iff_exists.mp h
    exact ⟨s, hs, rfl⟩

/-- `Has` counts at least h distinct planar holes satisfying the strong
separation condition. There can be additional components. -/
theorem has_iff_planeDeep (p : Shape) (h : ℕ) :
    Has p h ↔ ∃ U : Fin h → Set Plane, Function.Injective U ∧ ∀ i, PlaneDeep p (U i) := by
  constructor
  · rintro ⟨F, card, witness⟩
    let f := (Finset.equivFinOfCardEq card).symm
    refine ⟨fun i => region (f i).val, ?_, ?_⟩
    · intro i j e
      exact f.injective (Subtype.ext (Finset.coe_injective (region_injective e)))
    · exact fun i => (deep_iff_planeDeep _ _).mp (witness _ (f i).property)
  · rintro ⟨U, inj, holes⟩
    choose s hs eq using fun i => planeDeep_iff_exists.mp (holes i)
    have si : Function.Injective s := by
      intro i j h
      apply inj
      rw [eq i, eq j, h]
    refine ⟨Finset.univ.image s, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ si, Finset.card_univ, Fintype.card_fin]
    · intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact hs i

/-- All bounded complement components, including shallow holes, are represented. -/
theorem bounded_component_iff (p : Shape) (U : Set Plane) :
    PlaneComponent (tiles p)ᶜ U ∧ Bornology.IsBounded U ↔
      ∃ s : Shape, GridComponent (↑p)ᶜ s ∧ U = region s := by
  rw [← region_compl, planeComponent_iff]
  constructor
  · rintro ⟨⟨B, hc, rfl⟩, hb⟩
    have fin := (region_bounded_iff B).mp hb
    exact ⟨fin.toFinset, by rw [fin.coe_toFinset]; exact hc, by rw [fin.coe_toFinset]⟩
  · rintro ⟨s, hc, rfl⟩
    exact ⟨⟨s, hc, rfl⟩, (region_bounded_iff _).mpr s.finite_toSet⟩

private theorem grid_line (f : ℤ → Cell) (line : ∀ i, f i ∈ A)
    (step : ∀ i, Edge (f i) (f (i + 1))) (i j : ℤ) :
    f j ∈ gridComponent A (f i) := by
  refine Int.inductionOn' j i (mem_gridComponent (line i)) ?_ ?_
  · exact fun k _ h => gridComponent_step h (line _) (step k)
  · intro k _ h
    have e : Edge (f (k - 1)) (f k) := by simpa using step (k - 1)
    exact gridComponent_step h (line _) (by unfold Edge at e ⊢; omega)

/-- Outside any box containing p, all empty cells can reach one another via
a row and a column missing p. All other components are trapped inside the box. -/
theorem existsUnique_infinite_empty (p : Shape) :
    ∃! C, GridComponent (↑p)ᶜ C ∧ C.Infinite := by
  obtain ⟨a, ha⟩ := p.finite_toSet.bddBelow
  obtain ⟨b, hb⟩ := p.finite_toSet.bddAbove
  let o : Cell := (b.1 + 1, b.2 + 1)
  have outX : o.1 ∉ Icc a.1 b.1 := fun h => (lt_add_one _).not_ge h.2
  have outY : o.2 ∉ Icc a.2 b.2 := fun h => (lt_add_one _).not_ge h.2
  have emptyX : ∀ r ∉ Icc a.1 b.1, ∀ s, (r,s) ∈ (↑p : Set Cell)ᶜ :=
    fun r hr s h => hr ⟨(ha h).1, (hb h).1⟩
  have emptyY : ∀ s ∉ Icc a.2 b.2, ∀ r, (r,s) ∈ (↑p : Set Cell)ᶜ :=
    fun s hs r h => hs ⟨(ha h).2, (hb h).2⟩
  have col : ∀ r ∉ Icc a.1 b.1, ∀ i j, (r,j) ∈ gridComponent (↑p)ᶜ (r,i) :=
    fun r hr => grid_line (fun s => (r,s)) (emptyX r hr)
      (fun _ => Or.inl ⟨rfl, Or.inl rfl⟩)
  have row : ∀ s ∉ Icc a.2 b.2, ∀ i j, (j,s) ∈ gridComponent (↑p)ᶜ (i,s) :=
    fun s hs => grid_line (fun r => (r,s)) (emptyY s hs)
      (fun _ => Or.inr ⟨rfl, Or.inl rfl⟩)
  let C := gridComponent (↑p)ᶜ o
  have cover : (Icc a b)ᶜ ⊆ C := by
    rintro ⟨r,s⟩ h
    by_cases hr : r ∈ Icc a.1 b.1
    · have hs : s ∉ Icc a.2 b.2 := fun k => h ⟨⟨hr.1, k.1⟩, ⟨hr.2, k.2⟩⟩
      exact gridComponent_trans (col _ outX o.2 s) (row s hs o.1 r)
    · exact gridComponent_trans (row _ outY o.1 r) (col r hr o.2 s)
  refine ⟨C, ⟨⟨o, emptyX _ outX _, rfl⟩, ?_⟩, ?_⟩
  · intro fin
    obtain ⟨m, hm⟩ := fin.bddAbove
    have h : m.1 + 1 ≤ m.1 := (hm (row _ outY o.1 (m.1 + 1))).1
    omega
  · rintro B ⟨comp, inf⟩
    obtain ⟨x, hx, hout⟩ := Set.not_subset.mp
      (show ¬B ⊆ Icc a b from fun h => inf ((finite_Icc a b).subset h))
    exact (comp.at_mem hx).trans (gridComponent_eq (cover hout)).symm

/-- The complement of a finite collection of closed cells has just one
unbounded connected component. -/
theorem existsUnique_unbounded_component (p : Shape) :
    ∃! U, PlaneComponent (tiles p)ᶜ U ∧ ¬Bornology.IsBounded U := by
  obtain ⟨C, ⟨hc, hi⟩, unique⟩ := existsUnique_infinite_empty p
  rw [← region_compl]
  refine ⟨region C, ⟨planeComponent_region_iff.mpr hc,
    fun h => hi ((region_bounded_iff C).mp h)⟩, ?_⟩
  rintro U ⟨h, inf⟩
  obtain ⟨B, hb, rfl⟩ := planeComponent_iff.mp h
  exact congrArg region (unique B ⟨hb, fun h => inf ((region_bounded_iff B).mpr h)⟩)

/-- Exact counting in the planar model, including the case of zero holes. -/
theorem exact_iff_planeDeep (p : Shape) (h : ℕ) :
    Has p h ∧ ¬ Has p (h + 1) ↔ Nonempty (Fin h ≃ {U // PlaneDeep p U}) := by
  constructor
  · rintro ⟨⟨F, card, witness⟩, upper⟩
    have allHoles : (↑F : Set Shape) = {s | Deep p s} := by
      ext s
      refine ⟨witness s, ?_⟩
      intro hs
      by_contra absent
      apply upper
      refine ⟨insert s F, by rw [Finset.card_insert_of_notMem absent, card], ?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | hin
      · exact hs
      · exact witness t hin
    have bij := deep_bijOn p
    rw [← allHoles] at bij
    exact ⟨(Finset.equivFinOfCardEq card).symm.trans (bij.equiv _)⟩
  · rintro ⟨e⟩
    refine ⟨(has_iff_planeDeep _ _).mpr ⟨fun i => (e i).val,
      Subtype.val_injective.comp e.injective, fun i => (e i).property⟩, ?_⟩
    intro extra
    obtain ⟨U, inj, holes⟩ := (has_iff_planeDeep _ _).mp extra
    let f : Fin (h + 1) → Fin h := fun i => e.symm ⟨U i, holes i⟩
    have fi : Function.Injective f :=
      fun _ _ he => inj (congrArg Subtype.val (e.symm.injective he))
    have impossible := Fintype.card_le_of_injective f fi
    rw [Fintype.card_fin, Fintype.card_fin] at impossible
    omega

end DeepHoles
