module

public import DeepHoles.BoxDefs
public import DeepHoles.Expansion

@[expose] public section

namespace DeepHoles
open Finset

def elbow : Shape := {(0,0),(0,1),(1,0)}

def IsElbow (T : Shape) : Prop :=
  T.card = 3 ∧ (xs T).card = 2 ∧ (ys T).card = 2

theorem elbow_shape : IsElbow elbow := by
  unfold IsElbow xs ys elbow
  decide +kernel

theorem elbow_verts {x y : ℤ} :
    (x,y) ∈ verts elbow ↔ 0 ≤ x ∧ x ≤ 2 ∧ 0 ≤ y ∧ y ≤ 2 ∧ (x < 2 ∨ y < 2) := by
  simp only [elbow, verts, biUnion_insert, singleton_biUnion, mem_union, mem_box_iff]
  omega

def GoodEll (s : Shape) (k c r : ℕ) : Prop :=
  s.card = k ∧ separated s ∧ Disjoint (verts s) (verts elbow) ∧
  RowIntervals (verts (elbow ∪ s)) ∧ ColIntervals (verts (elbow ∪ s)) ∧
  Connected Near (verts (elbow ∪ s)) ∧
  (xs (verts (elbow ∪ s))).card ≤ c ∧ (ys (verts (elbow ∪ s))).card ≤ r

end DeepHoles
