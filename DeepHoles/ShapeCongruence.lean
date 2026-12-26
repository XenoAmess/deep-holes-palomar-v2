module

public import DeepHoles.SpectrumShapes
public import DeepHoles.Symmetry

@[expose] public section

/-! Lattice isometries reducing each possible hole to a fixed representative. -/

namespace DeepHoles
open Finset

theorem congruent_rectAt (x y x' y' : ℤ) (u w : ℕ) :
    Congruent (rectAt x y u w) (rectAt x' y' u w) := by
  refine ⟨⟨false, false, false, (x'-x, y'-y)⟩, fun p => ?_⟩
  rw [mem_rectAt, mem_rectAt]
  dsimp [LatticeMotion.act]
  omega

theorem congruent_rectAt_swap (x y x' y' : ℤ) (u w : ℕ) :
    Congruent (rectAt x y u w) (rectAt x' y' w u) := by
  refine ⟨⟨true, false, false, (x'-y, y'-x)⟩, fun p => ?_⟩
  rw [mem_rectAt, mem_rectAt]
  dsimp [LatticeMotion.act]
  omega

/-- Orient a two-point interval so the marked endpoint goes to 1. -/
private theorem orient_interval {a z : ℤ} (hz : a ≤ z ∧ z < a+2) :
    ∃ (b : Bool) (d : ℤ), ∀ t : ℤ,
      let u := (if b then -t else t) + d
      ((a ≤ t ∧ t < a+2) ↔ (0 ≤ u ∧ u < 2)) ∧ (t = z ↔ u = 1) := by
  by_cases h : z = a
  · exact ⟨true, a+1, fun t => by dsimp; omega⟩
  · exact ⟨false, -a, fun t => by dsimp; omega⟩

/-- Reflect the two coordinate intervals independently, taking the missing
corner to (1,1). -/
theorem congruent_elbow {s : Shape} (hs : Poly s) (he : IsElbow s) :
    Congruent s elbow := by
  obtain ⟨x,y,⟨i,j⟩,hz,rfl⟩ := ell_description hs he
  simp only [mem_rectAt, Nat.cast_ofNat] at hz
  obtain ⟨b,d,hx⟩ := orient_interval hz.1
  obtain ⟨c,e,hy⟩ := orient_interval hz.2
  refine ⟨⟨false,b,c,(d,e)⟩, ?_⟩
  rintro ⟨r,t⟩
  simp only [mem_erase, ne_eq, Prod.mk.injEq, mem_rectAt, Nat.cast_ofNat,
    (hx r).1, (hx r).2, (hy t).1, (hy t).2, elbow, mem_insert, mem_singleton]
  simp [LatticeMotion.act]
  omega

/-- A connected shape of total span at most four reduces to one of the five
representatives in the single-hole spectrum. -/
theorem five_shapes_congruent {s : Shape} (hs : Poly s)
    (hp : (xs s).card + (ys s).card ≤ 4) :
    Congruent s (rectAt 0 0 1 1) ∨ Congruent s (rectAt 0 0 2 1) ∨
    Congruent s (rectAt 0 0 3 1) ∨ Congruent s elbow ∨ Congruent s (rectAt 0 0 2 2) := by
  rcases five_shapes hs hp with he | ⟨u,w,x,y,hu,hw,huw,rfl⟩
  · exact .inr (.inr (.inr (.inl (congruent_elbow hs he))))
  have cases : (u = 1 ∧ w = 1) ∨ (u = 2 ∧ w = 1) ∨ (u = 1 ∧ w = 2) ∨
      (u = 3 ∧ w = 1) ∨ (u = 1 ∧ w = 3) ∨ (u = 2 ∧ w = 2) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl (congruent_rectAt _ _ _ _ _ _)
  · exact .inr (.inl (congruent_rectAt _ _ _ _ _ _))
  · exact .inr (.inl (congruent_rectAt_swap _ _ _ _ _ _))
  · exact .inr (.inr (.inl (congruent_rectAt _ _ _ _ _ _)))
  · exact .inr (.inr (.inl (congruent_rectAt_swap _ _ _ _ _ _)))
  · exact .inr (.inr (.inr (.inr (congruent_rectAt _ _ _ _ _ _))))

theorem maximizer_hole_congruent {p s : Shape} (hp : Poly p)
    (hm : Has p (capacity p.card)) (hs : Deep p s) :
    Congruent s (rectAt 0 0 1 1) ∨ Congruent s (rectAt 0 0 2 1) ∨
    Congruent s (rectAt 0 0 3 1) ∨ Congruent s elbow ∨ Congruent s (rectAt 0 0 2 2) :=
  five_shapes_congruent hs.1 (maximizer_hole_size hp hm hs).1

end DeepHoles
