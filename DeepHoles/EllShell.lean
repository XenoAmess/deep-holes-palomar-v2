module

public import DeepHoles.SpectrumShapes
public import DeepHoles.Four
public import DeepHoles.Symmetry

@[expose] public section

/-! Edge connectivity of the shell of an arbitrary L tromino. -/

namespace DeepHoles
open Finset

/-- Choose the signs of the coordinate axes according to the missing corner. -/
private theorem orient_elbow {s : Shape} (hp : Poly s) (he : IsElbow s) :
    Congruent elbow s := by
  obtain ⟨x, y, z, hz, rfl⟩ := ell_description hp he
  rw [mem_rectAt] at hz
  have corners : z = (x,y) ∨ z = (x+1,y) ∨ z = (x,y+1) ∨ z = (x+1,y+1) := by
    simp only [Prod.ext_iff]
    omega
  rcases corners with rfl | rfl | rfl | rfl
  · refine ⟨⟨false, true, true, (x+1,y+1)⟩, ?_⟩
    intro p
    simp [elbow, mem_rectAt, ne_eq, Prod.ext_iff, LatticeMotion.act]
    omega
  · refine ⟨⟨false, false, true, (x,y+1)⟩, ?_⟩
    intro p
    simp [elbow, mem_rectAt, ne_eq, Prod.ext_iff, LatticeMotion.act]
    omega
  · refine ⟨⟨false, true, false, (x+1,y)⟩, ?_⟩
    intro p
    simp [elbow, mem_rectAt, ne_eq, Prod.ext_iff, LatticeMotion.act]
    omega
  · refine ⟨⟨false, false, false, (x,y)⟩, ?_⟩
    intro p
    simp [elbow, mem_rectAt, ne_eq, Prod.ext_iff, LatticeMotion.act]
    omega

private theorem shell_transport {s t : Shape} (h : Congruent s t)
    (hs : Poly (dil (verts s) \ s)) : Poly (dil (verts t) \ t) := by
  obtain ⟨m, hm⟩ := h
  have shell (a : Cell) :
      a ∈ dil (verts s) \ s ↔ m.act a ∈ dil (verts t) \ t := by
    rw [mem_sdiff, mem_sdiff, hm a, mem_dil_verts, mem_dil_verts]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ⟨b, hb, hn⟩
      exact ⟨m.act b, (hm b).mp hb, (m.near_iff b a).mpr hn⟩
    · rintro ⟨c, hc, hn⟩
      obtain ⟨b, rfl⟩ := m.bijective.2 c
      exact ⟨b, (hm b).mpr hc, (m.near_iff b a).mp hn⟩
  have edge (a b : Cell) (e : Edge a b) : Edge (m.act a) (m.act b) := by
    rcases m with ⟨sw, fx, fy, d⟩
    unfold Edge at e
    cases sw <;> cases fx <;> cases fy <;> simp [LatticeMotion.act, Edge] <;> omega
  constructor
  · obtain ⟨a, ha⟩ := hs.1
    exact ⟨m.act a, (shell a).mp ha⟩
  · rintro A ⟨x, hx, hA⟩ step y hy
    obtain ⟨a, rfl⟩ := m.bijective.2 x
    obtain ⟨b, rfl⟩ := m.bijective.2 y
    refine hs.2 (A ∘ m.act) ⟨a, (shell a).mpr hx, hA⟩ ?_ b ((shell b).mpr hy)
    intro u hu v hv h e
    exact step _ ((shell u).mp hu) _ ((shell v).mp hv) h (edge u v e)

/-- Every L tromino has an edge-connected shell, independently of its location
and of which of the four corners of its bounding square is missing. -/
theorem elbow_shell {s : Shape} (hp : Poly s) (he : IsElbow s) :
    Poly (dil (verts s) \ s) := by
  apply shell_transport (orient_elbow hp he)
  rw [show dil (verts elbow) \ elbow = ([(1,1),(2,1),(2,0),(2,-1),(1,-1),(0,-1),
    (-1,-1),(-1,0),(-1,1),(-1,2),(0,2),(1,2)] : List Cell).toFinset by decide +kernel]
  apply chain_poly
  unfold Edge
  decide +kernel

end DeepHoles
