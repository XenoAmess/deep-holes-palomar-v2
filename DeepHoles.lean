module

public import DeepHoles.Appendix
public import DeepHoles.EllExact
public import DeepHoles.FigureOne
public import DeepHoles.FigureTwo
public import DeepHoles.FullCross
public import DeepHoles.Interfaces
public import DeepHoles.OrdinarySeven
public import DeepHoles.Parity
public import DeepHoles.Rings
public import DeepHoles.ShapeCongruence
public import DeepHoles.Spectrum
public import DeepHoles.Topology
public import DeepHoles.Cross
public import DeepHoles.Uniqueness
public import DeepHoles.Stability
public import DeepHoles.PublishedCounts
public import DeepHoles.Residues

@[expose] public section

/-! Endpoints in the original planar formulation. The combinatorial
classification, stability estimates and numerical comparisons are imported above. -/
namespace DeepHoles

def Planar (p : Shape) (h : ℕ) : Prop :=
  IsConnected (interior (tiles p)) ∧
    ∃ U : Fin h → Set Plane, Function.Injective U ∧ ∀ i, PlaneDeep p (U i)

theorem planar_iff (p : Shape) (h : ℕ) : Planar p h ↔ Poly p ∧ Has p h := by
  rw [Planar,poly_iff_isConnected_interior,has_iff_planeDeep]

theorem planar_area (n h : ℕ) :
    (∃ p : Shape, Planar p h ∧ p.card = n) ↔
      3*h + 2*⌈2 * Real.sqrt h⌉₊ + 1 ≤ n := by
  simpa only [Feasible,planar_iff,and_assoc,g] using (feasible_iff (n := n) (h := h))

theorem planar_exact {h : ℕ} (hh : 0 < h) (n : ℕ) :
    (∃ p : Shape, IsConnected (interior (tiles p)) ∧
      Nonempty (Fin h ≃ {U // PlaneDeep p U}) ∧ p.card = n) ↔
      3*h + 2*⌈2 * Real.sqrt h⌉₊ + 1 ≤ n := by
  simpa only [← poly_iff_isConnected_interior,← exact_iff_planeDeep,and_assoc,g]
    using (exact_area_iff (n := n) hh)

theorem planar_max {n : ℕ} (hn : 0 < n) (h : ℕ) :
    (∃ p : Shape, Planar p h ∧ p.card = n) ↔ h ≤ capacity n :=
  (planar_area n h).trans (capacity_spec_ceil hn).symm

theorem planar_extremizers {p : Shape} {h t : ℕ} (ht : target h t) :
    Planar p h ∧ (∀ q : Shape, Planar q h → p.card ≤ q.card) ↔
      ∃ s : Shape, s.card = h ∧ separated s ∧
      (xs (verts s)).card + (ys (verts s)).card = 2*t ∧
      RowIntervals (verts s) ∧ ColIntervals (verts s) ∧ p = dil (verts s) \ s := by
  simpa only [Minimizes,planar_iff,and_assoc,and_imp] using (extremal_iff_intervals (p := p) ht)

theorem planar_small_holes {p : Shape} (hm : Planar p (capacity p.card))
    {U : Set Plane} (hd : PlaneDeep p U) :
    ∃ s : Shape, U = region s ∧ (xs s).card + (ys s).card ≤ 4 ∧ s.card ≤ 4 := by
  obtain ⟨hp,hw⟩ := (planar_iff _ _).mp hm
  obtain ⟨s,hs,he⟩ := planeDeep_iff_exists.mp hd
  exact ⟨s,he,maximizer_hole_size hp hw hs⟩

theorem planar_rectangle {k u w n : ℕ} (hu : 0 < u) (hw : 0 < w) :
    (∃ p : Shape, Planar p (k+1) ∧
      (∃ T : Shape, PlaneDeep p (region T) ∧ ∃ x y : ℤ, rectAt x y u w ⊆ T) ∧
      p.card = n) ↔ boxCost k u w ≤ n := by
  simpa only [planar_iff, ← deep_iff_planeDeep, WithRectangle, and_assoc]
    using (rectangle_area_iff (n:=n) (k:=k) hu hw)

theorem planar_four_at_area {n k t : ℕ} (hn : 0 < n) (hm : k+1 = capacity n)
    (ht : target (k+1) t) :
    (∃ p s : Shape, Planar p (capacity n) ∧ p.card = n ∧
      PlaneDeep p (region s) ∧ s.card = 4) ↔
    (n = cost (k+1) t + 4 ∨
      (n = cost (k+1) t + 2 ∧ k+1+3 ≤ t/2*((t+1)/2))) := by
  simpa only [planar_iff, ← deep_iff_planeDeep, and_assoc] using four_at_area hn hm ht

theorem square_examples :
    capacity 58 = 13 ∧ capacity 61 = 14 ∧ boxCost 12 2 2 = 58 ∧ boxCost 13 2 2 = 62 := by
  have a := capacity_spec (n:=58) (by decide) (show target 13 8 by unfold target; decide)
  have b := capacity_spec (n:=58) (by decide) (show target 14 8 by unfold target; decide)
  have c := capacity_spec (n:=61) (by decide) (show target 14 8 by unfold target; decide)
  have d := capacity_spec (n:=61) (by decide) (show target 15 8 by unfold target; decide)
  unfold cost at a b c d
  exact ⟨by omega, by omega, by decide +kernel, by decide +kernel⟩

end DeepHoles
