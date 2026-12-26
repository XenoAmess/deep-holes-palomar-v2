module

public import Mathlib.Order.Interval.Finset.Nat
public import DeepHoles.EllDefs

@[expose] public section

namespace DeepHoles
open Finset

def stripe (z : ℕ × ℕ) : Cell :=
  if z.1 = 0 then (0,2*(z.2:ℤ)+1) else if z.2 = 0 then (2*(z.1:ℤ)+1,0)
  else (2*(z.1:ℤ),2*(z.2:ℤ))

def indices (a b q : ℕ) : Finset (ℕ × ℕ) :=
  (((((range a ×ˢ range b).erase (0,0)).erase (0,b-1)).erase (a-1,0)) \ (Ico (a-q) a ×ˢ {b-1}))

def cluster (a b q : ℕ) : Shape := (indices a b q).image stripe

def field (a b q : ℕ) := verts (elbow ∪ cluster a b q)

theorem mem_indices {a b q i j : ℕ} :
    (i,j) ∈ indices a b q ↔ i < a ∧ j < b ∧ (0 < i ∨ 0 < j) ∧
    (j+1 < b ∨ i < a-q) ∧ (i=0 → j+1 < b) ∧ (j=0 → i+1 < a) := by
  simp only [indices,mem_sdiff,mem_erase,Ne,Prod.mk.injEq,mem_product,mem_range,mem_Ico,mem_singleton]
  omega

end DeepHoles
