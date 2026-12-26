module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Lattice model. Empty components are separated at all four corners of each cell. -/
namespace DeepHoles
open Finset
abbrev Cell := ℤ × ℤ
abbrev Shape := Finset Cell

def Edge (x y : Cell) : Prop :=
  (x.1 = y.1 ∧ (x.2+1 = y.2 ∨ y.2+1 = x.2)) ∨
  (x.2 = y.2 ∧ (x.1+1 = y.1 ∨ y.1+1 = x.1))

def Near (x y : Cell) : Prop :=
  x.1 ≤ y.1+1 ∧ y.1 ≤ x.1+1 ∧ x.2 ≤ y.2+1 ∧ y.2 ≤ x.2+1

def Connected (adj : Cell → Cell → Prop) (s : Shape) : Prop :=
  ∀ A : Cell → Prop, (∃ x ∈ s, A x) →
    (∀ x ∈ s, ∀ y ∈ s, A x → adj x y → A y) → ∀ x ∈ s, A x

def Poly (p : Shape) : Prop := p.Nonempty ∧ Connected Edge p

def Deep (p s : Shape) : Prop :=
  Poly s ∧ Disjoint s p ∧ ∀ x ∈ s, ∀ y, Near x y → y ∈ s ∨ y ∈ p

def Witness (p : Shape) (F : Finset Shape) : Prop := ∀ s ∈ F, Deep p s

def Has (p : Shape) (h : ℕ) : Prop := ∃ F : Finset Shape, F.card = h ∧ Witness p F

def box (x : Cell) : Shape := {x, (x.1+1,x.2), (x.1,x.2+1), (x.1+1,x.2+1)}
def back (x : Cell) : Shape := {(x.1-1,x.2-1), (x.1,x.2-1), (x.1-1,x.2), x}
def verts (s : Shape) : Shape := s.biUnion box
def dil (s : Shape) : Shape := s.biUnion back
def xs (s : Shape) := s.image Prod.fst
def ys (s : Shape) := s.image Prod.snd
def separated (s : Shape) : Prop := ∀ x ∈ s, ∀ y ∈ s, Near x y → x = y

def target (h t : ℕ) : Prop := 0 < t ∧ (t-1)^2 < 4*h ∧ 4*h ≤ t^2
def cost (h t : ℕ) := 3*h+2*t+1
def UniformParity (s : Shape) : Prop := ∀ x ∈ s, ∀ y ∈ s, x.1 % 2 = y.1 % 2 ∧ x.2 % 2 = y.2 % 2
end DeepHoles
