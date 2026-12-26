module
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
/- Statements for https://doi.org/10.5281/zenodo.25649331. Only Solution imports the proofs. -/
namespace DeepHoles -- DeepHoles.Basic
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
namespace DeepHoles -- DeepHoles.Separation
open Finset
theorem mem_box_iff {x y : Cell} : y ∈ box x ↔ x.1 ≤ y.1 ∧ y.1 ≤ x.1+1 ∧ x.2 ≤ y.2 ∧ y.2 ≤ x.2+1 := by sorry
theorem mem_back_iff {x y : Cell} : y ∈ back x ↔ x ∈ box y := by sorry
theorem near_of_mem_box {x y z : Cell} (hx : z ∈ box x) (hy : z ∈ box y) : Near x y := by sorry
theorem near_iff_exists_mem_box {x y : Cell} : Near x y ↔ ∃ z ∈ box x, z ∈ box y := by sorry
theorem mem_dil_verts {s : Shape} {y : Cell} : y ∈ dil (verts s) ↔ ∃ x ∈ s, Near x y := by sorry
theorem deep_eq {p s t : Shape} {x y : Cell} (hs : Deep p s) (ht : Deep p t) (hx : x ∈ s) (hy : y ∈ t) (hn : Near x y) : s = t := by sorry
theorem deep_disjoint {p s t : Shape} (hs : Deep p s) (ht : Deep p t) (hne : s ≠ t) : Disjoint (verts s) (verts t) := by sorry
theorem box_card (x : Cell) : (box x).card = 4 := by sorry
theorem verts_card {s : Shape} (hs : separated s) : (verts s).card = 4 * s.card := by sorry
theorem pick_cells {p : Shape} {F : Finset Shape} (hw : Witness p F) : ∃ s : Shape, separated s ∧ s.card = F.card ∧ s ⊆ F.biUnion id := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Packing
open Finset
theorem packing (s v : Shape) (sep : separated s) (hv : verts s ⊆ v) : s.card ≤ (xs v).card / 2 * ((ys v).card / 2) := by sorry
theorem packing_sum {h t c r : ℕ} (ht : target h t) (hp : h ≤ c/2*(r/2)) : 2*t ≤ c+r ∧ (c+r = 2*t → c%2 = 0 ∧ r%2 = 0) := by sorry
theorem packing_full {h t c r : ℕ} (ht : target h t) (hp : h ≤ c/2*(r/2)) (hh : h = t/2*((t+1)/2)) (he : c+r = 2*t) : (c = 2*(t/2) ∧ r = 2*((t+1)/2)) ∨ (r = 2*(t/2) ∧ c = 2*((t+1)/2)) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Expansion
open Finset
def RowIntervals (s : Shape) : Prop :=
  ∀ y a b z : ℤ, (a,y) ∈ s → (b,y) ∈ s → a ≤ z → z ≤ b → (z,y) ∈ s
def ColIntervals (s : Shape) : Prop :=
  ∀ x a b z : ℤ, (x,a) ∈ s → (x,b) ∈ s → a ≤ z → z ≤ b → (x,z) ∈ s
namespace Expansion
def flip (s : Shape) : Shape := s.image Prod.swap
def left (s : Shape) : Shape := s ∪ s.image fun p => (p.1-1,p.2)
variable {s : Shape} {x y : ℤ}
theorem mem_flip : (x,y) ∈ flip s ↔ (y,x) ∈ s := by sorry
theorem flip_card (s : Shape) : (flip s).card = s.card := by sorry
theorem ys_flip (s : Shape) : ys (flip s) = xs s := by sorry
theorem xs_flip (s : Shape) : xs (flip s) = ys s := by sorry
theorem mem_left : (x,y) ∈ left s ↔ (x,y) ∈ s ∨ (x+1,y) ∈ s := by sorry
theorem mem_xs' : x ∈ xs s ↔ ∃ z, (x,z) ∈ s := by sorry
theorem mem_xs_left : x ∈ xs (left s) ↔ x ∈ xs s ∨ x+1 ∈ xs s := by sorry
theorem mem_gap : (x,y) ∈ left s \ s ↔ (x+1,y) ∈ s ∧ (x,y) ∉ s := by sorry
theorem mem_xgap : x ∈ xs (left s) \ xs s ↔ x+1 ∈ xs s ∧ x ∉ xs s := by sorry
theorem gap_ys (s : Shape) : ys (left s \ s) = ys s := by sorry
theorem left_count (s : Shape) : (left s \ s).card + s.card = (left s).card := by sorry
theorem xleft_count (s : Shape) : (xs (left s) \ xs s).card + (xs s).card = (xs (left s)).card := by sorry
theorem left_bound (s : Shape) : s.card + (ys s).card ≤ (left s).card := by sorry
theorem xleft_bound (s : Shape) (hs : s.Nonempty) : (xs s).card + 1 ≤ (xs (left s)).card := by sorry
theorem dil_mem : (x,y) ∈ dil s ↔ (x,y) ∈ s ∨ (x+1,y) ∈ s ∨ (x,y+1) ∈ s ∨ (x+1,y+1) ∈ s := by sorry
theorem dil_factor (s : Shape) : dil s = flip (left (flip (left s))) := by sorry
theorem dil_count (s : Shape) : (dil s).card = (left (flip (left s))).card := by sorry
theorem verts_count (s : Shape) : (verts s).card = (dil s).card := by sorry
end Expansion
open Expansion
theorem dil_bound (s : Shape) (hs : s.Nonempty) : s.card + (xs s).card + (ys s).card + 1 ≤ (dil s).card := by sorry
theorem verts_bound (s : Shape) (hs : s.Nonempty) : s.card + (xs s).card + (ys s).card + 1 ≤ (verts s).card := by sorry
namespace Expansion
def Segment (A : ℤ → Prop) : Prop :=
  ∀ a b z, A a → A b → a ≤ z → z ≤ b → A z
theorem projection_segment {s : Shape} (hc : Connected Near s) (f : Cell → ℤ) (hf : ∀ p q, Near p q → f q ≤ f p + 1) : Segment (· ∈ s.image f) := by sorry
theorem seg_Icc {t : Finset ℤ} (hne : t.Nonempty) (h : Segment (· ∈ t)) : ∃ a : ℤ, t = Icc a (a + t.card - 1) := by sorry
end Expansion
theorem xs_interval {s : Shape} (hs : s.Nonempty) (hc : Connected Near s) : ∃ a : ℤ, xs s = Icc a (a + (xs s).card - 1) := by sorry
theorem ys_interval {s : Shape} (hs : s.Nonempty) (hc : Connected Near s) : ∃ a : ℤ, ys s = Icc a (a + (ys s).card - 1) := by sorry
namespace Expansion
def Bridges (s : Shape) : Prop :=
  ∀ x : ℤ, x ∈ xs s → x+1 ∈ xs s →
    ∃ a b : ℤ, (x,a) ∈ s ∧ (x+1,b) ∈ s ∧ a ≤ b+1 ∧ b ≤ a+1
theorem bridges_of_connected {s : Shape} (hc : Connected Near s) : Bridges s := by sorry
theorem Segment.join {A B : ℤ → Prop} (hA : Segment A) (hB : Segment B) (link : (∃ i, A i) → (∃ j, B j) → ∃ i j, A i ∧ B j ∧ i ≤ j+1 ∧ j ≤ i+1) : Segment (fun i => A i ∨ B i) := by sorry
theorem Segment.grow {A : ℤ → Prop} (h : Segment A) : Segment (fun i => A i ∨ A (i+1)) := by sorry
theorem left_cols {s : Shape} (h : ColIntervals s) (hb : Bridges s) : ColIntervals (left s) := by sorry
theorem flip_connected {s : Shape} (hc : Connected Near s) : Connected Near (flip s) := by sorry
theorem cols_flip {s : Shape} : ColIntervals (flip s) ↔ RowIntervals s := by sorry
theorem rows_flip {s : Shape} : RowIntervals (flip s) ↔ ColIntervals s := by sorry
theorem left_rows {s : Shape} (h : RowIntervals s) : RowIntervals (left s) := by sorry
end Expansion
theorem dil_rows {s : Shape} (hr : RowIntervals s) (hc : Connected Near s) : RowIntervals (dil s) := by sorry
namespace Expansion
theorem segment_iff_unique {A : ℤ → Prop} (t : Finset ℤ) (ht : ∀ i, A i → i ∈ t) : Segment A ↔ ∀ i j, A (i+1) → ¬ A i → A (j+1) → ¬ A j → i = j := by sorry
theorem left_eq_iff (s : Shape) : (left s).card = s.card + (ys s).card ↔ RowIntervals s := by sorry
theorem xleft_eq_iff (s : Shape) (hs : s.Nonempty) : (xs (left s)).card = (xs s).card + 1 ↔ Segment (· ∈ xs s) := by sorry
theorem dil_steps (s : Shape) (hs : s.Nonempty) : (dil s).card = s.card + (xs s).card + (ys s).card + 1 ↔ RowIntervals s ∧ Segment (· ∈ xs s) ∧ ColIntervals (left s) := by sorry
theorem Segment.propagate {A : ℤ → Prop} (h : Segment A) (B : ℤ → Prop) {i j : ℤ} (hi : A i) (hB : B i) (step : ∀ a b, A a → A b → B a → a ≤ b+1 → b ≤ a+1 → B b) (hj : A j) : B j := by sorry
theorem bridges_of_left_cols {s : Shape} (h : ColIntervals (left s)) : Bridges s := by sorry
theorem connected_of_segments {s : Shape} (hxs : Segment (· ∈ xs s)) (hcol : ColIntervals s) (hbr : Bridges s) : Connected Near s := by sorry
theorem dil_flip (s : Shape) : dil (flip s) = flip (dil s) := by sorry
end Expansion
theorem dil_eq_iff (s : Shape) (hs : s.Nonempty) : (dil s).card = s.card + (xs s).card + (ys s).card + 1 ↔ RowIntervals s ∧ ColIntervals s ∧ Connected Near s := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Lower
open Finset
def largeCount (F : Finset Shape) : ℕ := (F.filter fun s => 1 < s.card).card
theorem self_dil_verts (s : Shape) : s ⊆ dil (verts s) := by sorry
theorem nonempty_verts {s : Shape} (hs : s.Nonempty) : (verts s).Nonempty := by sorry
theorem holes_increment {p : Shape} {F : Finset Shape} (hw : Witness p F) : (F.biUnion id).card + 3*F.card + largeCount F ≤ (verts (F.biUnion id)).card := by sorry
theorem forced_cells {p : Shape} {F : Finset Shape} (hw : Witness p F) : dil (verts (F.biUnion id)) \ F.biUnion id ⊆ p := by sorry
theorem target_positive {h t : ℕ} (ht : target h t) : 0 < h := by sorry
theorem witness_constraints {p : Shape} {F : Finset Shape} {t : ℕ}
    (ht : target F.card t) (hw : Witness p F) :
    let H := F.biUnion id
    let v := verts H
    H.Nonempty ∧ 2*t ≤ (xs v).card + (ys v).card ∧
    H.card + 3*F.card + largeCount F ≤ v.card ∧
    v.card + (xs v).card + (ys v).card + 1 ≤ (dil v).card ∧
    (dil v).card ≤ p.card + H.card := by sorry
theorem defect_bound {p : Shape} {F : Finset Shape} {t : ℕ} (ht : target F.card t) (hw : Witness p F) : cost F.card t + largeCount F ≤ p.card := by sorry
theorem area_lower {p : Shape} {h t : ℕ} (ht : target h t) (hw : Has p h) : cost h t ≤ p.card := by sorry
theorem equality_data {p : Shape} {h t : ℕ} (ht : target h t) (hw : Has p h) (he : p.card = cost h t) : ∃ s : Shape, s.card = h ∧ separated s ∧ p = dil (verts s) \ s ∧ (xs (verts s)).card + (ys (verts s)).card = 2*t ∧ (dil (verts s)).card = (verts s).card + (xs (verts s)).card + (ys (verts s)).card + 1 := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Construction
open Finset
namespace Rows
def rect (x y : ℤ) (w h : ℕ) : Shape :=
  Ico x (x + (w : ℤ)) ×ˢ Ico y (y + (h : ℤ))
def block (x y : ℤ) (w h : ℕ) : Shape :=
  (rect 0 0 w h).image fun p => (x + 2*p.1, y + 2*p.2)
theorem mem_block {x y : ℤ} {w h : ℕ} {p : Cell} : p ∈ block x y w h ↔ ∃ i j : ℤ, (0 ≤ i ∧ i < w) ∧ (0 ≤ j ∧ j < h) ∧ x + 2*i = p.1 ∧ y + 2*j = p.2 := by sorry
def array (b a r d : ℕ) : Shape :=
  block 0 0 b a ∪ block d (2*a) r 1
theorem dimensions {h t : ℕ} (ht : target h t) : ∃ b a : ℕ, b = t/2 ∧ a+1 = (t+1)/2 ∧ b+a+1 = t ∧ 0 < b ∧ b*a < h ∧ h ≤ b*a+b := by sorry
end Rows
open Rows
theorem exists_seed_pair {h t : ℕ} (ht : target h t) (hs : h < (t/2)*((t+1)/2)) : (∃ s : Shape, s.card = h ∧ separated s ∧ Connected Near (verts s) ∧ (dil (verts s)).card = cost h t + h ∧ UniformParity s) ∧ (∃ s : Shape, s.card = h ∧ separated s ∧ Connected Near (verts s) ∧ (dil (verts s)).card = cost h t + h ∧ ¬ UniformParity s) := by sorry
theorem exists_seed {h t : ℕ} (ht : target h t) : ∃ s : Shape, s.card = h ∧ separated s ∧ Connected Near (verts s) ∧ (dil (verts s)).card = cost h t + h := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Connectivity
open Finset
theorem pad {p : Shape} {h n : ℕ} (hp : Poly p) (hw : Has p h) (hn : p.card ≤ n) : ∃ q : Shape, Poly q ∧ Has q h ∧ q.card = n := by sorry
theorem seed_poly {s : Shape} (hne : s.Nonempty) (sep : separated s) (hc : Connected Near (verts s)) : Poly (dil (verts s) \ s) := by sorry
theorem seed_deep {s : Shape} (sep : separated s) {c : Cell} (hc : c ∈ s) : Deep (dil (verts s) \ s) {c} := by sorry
theorem seed_has {s : Shape} (sep : separated s) : Has (dil (verts s) \ s) s.card := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Inverse
theorem ceil_twice_sqrt_le {h t : ℕ} : ⌈2 * Real.sqrt h⌉₊ ≤ t ↔ 4*h ≤ t^2 := by sorry
theorem target_iff_ceil {h t : ℕ} (hh : 0 < h) : target h t ↔ ⌈2 * Real.sqrt h⌉₊ = t := by sorry
theorem target_exists {h : ℕ} (hh : 0 < h) : ∃ t, target h t := by sorry
noncomputable def upper (n : ℕ) : ℕ :=
  ⌊(3*(n : ℝ)+5-4*Real.sqrt (3*n+1))/9⌋₊
theorem upper_spec_real {n h : ℕ} (hn : 0 < n) : h ≤ upper n ↔ 3*(h : ℝ)+1+4*Real.sqrt h ≤ n := by sorry
theorem upper_spec {n h : ℕ} (hn : 0 < n) : h ≤ upper n ↔ 3*h+1 ≤ n ∧ 16*h ≤ (n-(3*h+1))^2 := by sorry
theorem le_upper_of_cost {n h : ℕ} (hn : 0 < n) (hc : cost h ⌈2 * Real.sqrt h⌉₊ ≤ n) : h ≤ upper n := by sorry
theorem cost_le_succ_of_le_upper {n h : ℕ} (hn : 0 < n) (hu : h ≤ upper n) : cost h ⌈2 * Real.sqrt h⌉₊ ≤ n+1 := by sorry
noncomputable def capacity (n : ℕ) : ℕ :=
  if cost (upper n) ⌈2 * Real.sqrt (upper n)⌉₊ ≤ n then upper n else upper n - 1
theorem capacity_spec_ceil {n h : ℕ} (hn : 0 < n) : h ≤ capacity n ↔ cost h ⌈2 * Real.sqrt h⌉₊ ≤ n := by sorry
theorem capacity_spec {n h t : ℕ} (hn : 0 < n) (ht : target h t) : h ≤ capacity n ↔ cost h t ≤ n := by sorry
theorem capacity_spec_sq {n h : ℕ} (hn : 0 < n) : h ≤ capacity n ↔ 3*h+1 ≤ n ∧ 4*h ≤ ((n-(3*h+1))/2)^2 := by sorry
theorem upper_33 : upper 33 = 7 := by sorry
theorem capacity_33 : capacity 33 = 6 := by sorry
theorem capacity_bounds (n : ℕ) : capacity n ≤ upper n ∧ upper n ≤ capacity n + 1 := by sorry
theorem capacity_gap_iff {n : ℕ} (hn : 0 < n) : capacity n < upper n ↔ ∃ h r : ℕ, r^2 < 4*h ∧ 16*h ≤ (2*r+1)^2 ∧ n = 3*h+2*(r+1) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Minimum
open Finset
-- The coefficient of Real.sqrt is the real numeral 2.
theorem g._proof_1 : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
noncomputable def g (h : ℕ) := 3*h + 2*⌈(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast g._proof_1)) * Real.sqrt h⌉₊ + 1
def Minimizes (p : Shape) (h : ℕ) : Prop :=
  Poly p ∧ Has p h ∧ ∀ q : Shape, Poly q → Has q h → p.card ≤ q.card
def Feasible (n h : ℕ) : Prop := ∃ p : Shape, Poly p ∧ Has p h ∧ p.card = n
theorem g_eq {h t : ℕ} (ht : target h t) : g h = cost h t := by sorry
theorem min_of_seed {h t : ℕ} {s : Shape} (ht : target h t) (hs : s.card = h) (hsep : separated s) (hc : Connected Near (verts s)) (hd : (dil (verts s)).card = cost h t + h) : Minimizes (dil (verts s) \ s) h ∧ (dil (verts s) \ s).card = cost h t := by sorry
theorem singleton_start : Feasible 1 0 := by sorry
theorem attain (h : ℕ) : Feasible (g h) h := by sorry
theorem minimum_area {p : Shape} {h : ℕ} (hp : Poly p) (hw : Has p h) : g h ≤ p.card := by sorry
theorem minimizes_iff {p : Shape} {h : ℕ} : Minimizes p h ↔ Poly p ∧ Has p h ∧ p.card = g h := by sorry
theorem feasible_iff {n h : ℕ} : Feasible n h ↔ g h ≤ n := by sorry
theorem maximum_deep {n h : ℕ} (hn : 0 < n) : Feasible n h ↔ h ≤ capacity n := by sorry
theorem at_33 : Feasible 33 6 ∧ ¬ Feasible 33 7 ∧ g 7 = 34 := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.PublishedCounts
def offsetFits (a k j : ℕ) : Prop :=
  (0 < j → 3*j+2 ≤ k) ∧ (2*a+1 < j → 3*j+4 ≤ k) ∧
  (4*a+3 < j → 3*j+6 ≤ k) ∧ (6*a+5 < j → 3*j+8 ≤ k)
theorem capacity_block_iff (a k j : ℕ) (hj : j ≤ 8*a+8) : (2*a+1)^2+j ≤ capacity (12*a^2+20*a+8+k) ↔ offsetFits a k j := by sorry
theorem construction31_counts (a k : ℕ) :
    let N := capacity (12*a^2+20*a+8+k)
    let b := (2*a+1)^2
    (k ≤ 4 → N = b) ∧
    (5 ≤ k → k ≤ 7 → N = b+1) ∧
    (8 ≤ k → k ≤ 6*a+5 → N = b+((k-2)/3)) ∧
    (6*a+6 ≤ k → k ≤ 6*a+9 → N = b+(2*a+1)) ∧
    (6*a+10 ≤ k → k ≤ 6*a+12 → N = b+(2*a+2)) ∧
    (6*a+13 ≤ k → k ≤ 12*a+13 → N = b+(2+(k-10)/3)) ∧
    (12*a+14 ≤ k → k ≤ 12*a+17 → N = b+(4*a+3)) ∧
    (12*a+18 ≤ k → k ≤ 12*a+20 → N = b+(4*a+4)) ∧
    (12*a+21 ≤ k → k ≤ 18*a+21 → N = b+(4+(k-18)/3)) ∧
    (18*a+22 ≤ k → k ≤ 18*a+25 → N = b+(6*a+5)) ∧
    (18*a+26 ≤ k → k ≤ 18*a+28 → N = b+(6*a+6)) ∧
    (18*a+29 ≤ k → k ≤ 24*a+31 → N = b+(6+(k-26)/3)) := by sorry
theorem prop610_correction (a k : ℕ) (hl : 12*a+18 ≤ k) (hu : k ≤ 12*a+19) : capacity (12*a^2+20*a+8+k) = (2*a+1)^2+4*a+4 := by sorry
theorem prop31_correction (a k : ℕ) (hu : k ≤ 24*a+31) :
    let N := capacity (12*a^2+20*a+8+k)
    let b := (2*a+1)^2
    b ≤ N ∧ (3*N+9 < 3*b+k ↔ 18*a+25 ≤ k ∧ k%3 = 1) ∧ 3*b+k ≤ 3*N+10 := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Residues
def blockArea (a k : ℕ) := 12*a^2 + 20*a + 8 + k
def gapOffsets (a k : ℕ) : Prop :=
  (4 ≤ k ∧ k ≤ 3*a+1 ∧ k%3 = 1) ∨
  (6*a+9 ≤ k ∧ k ≤ 9*a+9 ∧ k%3 = 0) ∨
  (12*a+17 ≤ k ∧ k ≤ 15*a+17 ∧ k%3 = 2) ∨
  (18*a+25 ≤ k ∧ k ≤ 21*a+25 ∧ k%3 = 1)
theorem capacity_gap_offsets {a k : ℕ} (hk : k ≤ 24*a+31) : capacity (blockArea a k) < upper (blockArea a k) ↔ gapOffsets a k := by sorry
instance gapOffsetsDecidable (a k : ℕ) : Decidable (gapOffsets a k) := by
  unfold gapOffsets
  infer_instance
theorem capacity_by_offsets {a k : ℕ} (hk : k ≤ 24*a+31) : capacity (blockArea a k) = upper (blockArea a k) - (if gapOffsets a k then 1 else 0) := by sorry
theorem upper_floor (n : ℕ) : (upper n : ℤ) = ⌊(n : ℝ)/3 - 4/9 * Real.sqrt (3*n+1) + 5/9⌋ := by sorry
theorem capacity_floor_by_offsets {a k : ℕ} (hk : k ≤ 24*a+31) :
    let n := blockArea a k
    (capacity n : ℤ) =
      ⌊(n : ℝ)/3 - 4/9 * Real.sqrt (3*n+1) + 5/9⌋ - (if gapOffsets a k then 1 else 0) := by sorry
def listed68 (a k : ℕ) : Prop :=
  k ≤ 3 ∨
  (5 ≤ k ∧ k ≤ 6) ∨
  (8 ≤ k ∧ k ≤ 4*a+3 ∧ k%3 ≠ 1) ∨
  (4*a+4 ≤ k ∧ k ≤ 6*a+7) ∨
  k = 6*a+10 ∨
  (6*a+13 ≤ k ∧ k ≤ 9*a+8 ∧ k%3 ≠ 0) ∨
  (9*a+10 ≤ k ∧ k ≤ 12*a+16) ∨
  (12*a+18 ≤ k ∧ k ≤ 12*a+19) ∨
  (12*a+21 ≤ k ∧ k ≤ 16*a+8 ∧ k%3 ≠ 2) ∨
  (16*a+19 ≤ k ∧ k ≤ 18*a+23) ∨
  k = 18*a+26 ∨
  (18*a+29 ≤ k ∧ k ≤ 20*a+24 ∧ k%3 ≠ 1) ∨
  (20*a+25 ≤ k ∧ k ≤ 24*a+31)
theorem conflict68_iff (a k : ℕ) : listed68 a k ∧ capacity (blockArea a k) ≠ upper (blockArea a k) ↔ ∃ s : ℕ, s ≤ a/3 ∧ k + 3*s = 21*a+25 := by sorry
theorem conflict68 {a s : ℕ} (hs : s ≤ a/3) :
    let k := 21*a+25-3*s
    listed68 a k ∧ upper (blockArea a k) = capacity (blockArea a k)+1 := by sorry
theorem capacity67 {a k : ℕ} (h₁ : 20*a+25 ≤ k) (h₂ : k ≤ 24*a+31) : (capacity (blockArea a k) : ℤ) = (2*(a : ℤ)+1)^2 + 6 + ((k : ℤ)-26)/3 := by sorry
theorem capacity67_floor {a k : ℕ} (h₁ : 20*a+25 ≤ k) (h₂ : k ≤ 24*a+31) : (capacity (blockArea a k) : ℤ) = (2*(a : ℤ)+1)^2 + 6 + ⌊((k : ℝ)-26)/3⌋ := by sorry
theorem conflict68_values {a s : ℕ} (hs : s ≤ a/3) :
    let n := blockArea a (21*a+25-3*s)
    capacity n = 4*a^2 + 11*a + 6 - s ∧ upper n = 4*a^2 + 11*a + 7 - s := by sorry
theorem capacity_small {n : ℕ} (hn : 0 < n) (hs : n ≤ 7) : capacity n = 0 ∧ upper n = 0 := by sorry
theorem block_coordinates {n : ℕ} (hn : 8 ≤ n) : ∃! c : ℕ × ℕ, n = blockArea c.1 c.2 ∧ c.2 ≤ 24*c.1+31 := by sorry
theorem first_conflict68 : IsLeast {n : ℕ | ∃ a k : ℕ, n = blockArea a k ∧ listed68 a k ∧ capacity n ≠ upper n} 33 := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Appendix
theorem gap_row_one (a k : ℕ) : (4 ≤ k ∧ k ≤ 3*a+1 ∧ k%3 = 1 ↔ ∃! j : ℕ, 1 ≤ j ∧ j ≤ a ∧ k = 3*j+2*1-1) ∧ (∀ j : ℕ, 1 ≤ j → j ≤ a → k = 3*j+2*1-1 → upper (blockArea a k) = (2*a+1)^2+j ∧ target ((2*a+1)^2+j) (2*(2*a+1)+1)) := by sorry
theorem gap_row_two (a k : ℕ) : (6*a+9 ≤ k ∧ k ≤ 9*a+9 ∧ k%3 = 0 ↔ ∃! j : ℕ, 2*a+2 ≤ j ∧ j ≤ 3*a+2 ∧ k = 3*j+2*2-1) ∧ (∀ j : ℕ, 2*a+2 ≤ j → j ≤ 3*a+2 → k = 3*j+2*2-1 → upper (blockArea a k) = (2*a+1)^2+j ∧ target ((2*a+1)^2+j) (2*(2*a+1)+2)) := by sorry
theorem gap_row_three (a k : ℕ) : (12*a+17 ≤ k ∧ k ≤ 15*a+17 ∧ k%3 = 2 ↔ ∃! j : ℕ, 4*a+4 ≤ j ∧ j ≤ 5*a+4 ∧ k = 3*j+2*3-1) ∧ (∀ j : ℕ, 4*a+4 ≤ j → j ≤ 5*a+4 → k = 3*j+2*3-1 → upper (blockArea a k) = (2*a+1)^2+j ∧ target ((2*a+1)^2+j) (2*(2*a+1)+3)) := by sorry
theorem gap_row_four (a k : ℕ) : (18*a+25 ≤ k ∧ k ≤ 21*a+25 ∧ k%3 = 1 ↔ ∃! j : ℕ, 6*a+6 ≤ j ∧ j ≤ 7*a+6 ∧ k = 3*j+2*4-1) ∧ (∀ j : ℕ, 6*a+6 ≤ j → j ≤ 7*a+6 → k = 3*j+2*4-1 → upper (blockArea a k) = (2*a+1)^2+j ∧ target ((2*a+1)^2+j) (2*(2*a+1)+4)) := by sorry
theorem block_thresholds (a j : ℕ) :
    let G := g ((2*a+1)^2+j)
    (1 ≤ j → j ≤ 2*a+1 → G = blockArea a (3*j+2)) ∧
    (2*a+2 ≤ j → j ≤ 4*a+3 → G = blockArea a (3*j+4)) ∧
    (4*a+4 ≤ j → j ≤ 6*a+5 → G = blockArea a (3*j+6)) ∧
    (6*a+6 ≤ j → j ≤ 8*a+8 → G = blockArea a (3*j+8)) := by sorry
theorem block_threshold_endpoints (a : ℕ) : g ((2*a+1)^2) = blockArea a 0 ∧ (2*a+1)^2 + (8*a+8) = (2*a+3)^2 ∧ g ((2*a+3)^2) = blockArea a (24*a+32) ∧ blockArea a (24*a+32) = blockArea (a+1) 0 := by sorry
theorem block_threshold_step (a j : ℕ) (hj : j < 8*a+8) : g ((2*a+1)^2+(j+1)) = g ((2*a+1)^2+j) + (if j = 0 ∨ j = 2*a+1 ∨ j = 4*a+3 ∨ j = 6*a+5 then 5 else 3) := by sorry
theorem capacity_short (a k : ℕ) :
    let j := capacity (blockArea a k) - (2*a+1)^2
    (k ≤ 4 → j = 0) ∧
    (5 ≤ k → k ≤ 6*a+5 → j = (k-2)/3) ∧
    (6*a+6 ≤ k → k ≤ 6*a+9 → j = 2*a+1) ∧
    (6*a+10 ≤ k → k ≤ 12*a+13 → j = (k-4)/3) ∧
    (12*a+14 ≤ k → k ≤ 12*a+17 → j = 4*a+3) ∧
    (12*a+18 ≤ k → k ≤ 18*a+21 → j = (k-6)/3) ∧
    (18*a+22 ≤ k → k ≤ 18*a+25 → j = 6*a+5) ∧
    (18*a+26 ≤ k → k ≤ 24*a+31 → j = (k-8)/3) := by sorry
theorem construction31_overlap (a k : ℕ) : ((5 ≤ k ∧ k ≤ 7) ∧ (6*a+6 ≤ k ∧ k ≤ 6*a+9) ↔ a = 0 ∧ (k = 6 ∨ k = 7)) ∧ (a = 0 → k = 6 ∨ k = 7 → capacity (blockArea a k) = 2) := by sorry
theorem prop31_sharp (a k : ℕ) (hk : k ≤ 24*a+31) :
    let N : ℝ := capacity (blockArea a k)
    let b : ℝ := (2*(a : ℝ)+1)^2
    b + k/3 - 10/3 ≤ N ∧
    (b + k/3 - 10/3 = N ↔ 18*a+25 ≤ k ∧ k%3 = 1) := by sorry
theorem prop31_equality_witness (a : ℕ) : (2*(a : ℝ)+1)^2 + (18*a+25)/3 - 10/3 = capacity (blockArea a (18*a+25)) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.BoxDefs
open Finset
def rectAt (x y : ℤ) (w h : ℕ) : Shape :=
  Ico x (x + (w : ℤ)) ×ˢ Ico y (y + (h : ℤ))
def reserve (c m : ℕ) : ℕ := c/2 - (c-m)/2
theorem mem_rectAt {x y : ℤ} {w h : ℕ} {p : Cell} : p ∈ rectAt x y w h ↔ (x ≤ p.1 ∧ p.1 < x + w) ∧ (y ≤ p.2 ∧ p.2 < y + h) := by sorry
theorem card_rectAt (x y : ℤ) (w h : ℕ) : (rectAt x y w h).card = w*h := by sorry
theorem verts_rectAt (x y : ℤ) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) : verts (rectAt x y w h) = rectAt x y (w+1) (h+1) := by sorry
theorem rectAt_dims (x y : ℤ) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) : (xs (rectAt x y w h)).card = w ∧ (ys (rectAt x y w h)).card = h := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.EllDefs
open Finset
def elbow : Shape := {(0,0),(0,1),(1,0)}
def IsElbow (T : Shape) : Prop :=
  T.card = 3 ∧ (xs T).card = 2 ∧ (ys T).card = 2
theorem elbow_shape : IsElbow elbow := by sorry
theorem elbow_verts {x y : ℤ} : (x,y) ∈ verts elbow ↔ 0 ≤ x ∧ x ≤ 2 ∧ 0 ≤ y ∧ y ≤ 2 ∧ (x < 2 ∨ y < 2) := by sorry
def GoodEll (s : Shape) (k c r : ℕ) : Prop :=
  s.card = k ∧ separated s ∧ Disjoint (verts s) (verts elbow) ∧
  RowIntervals (verts (elbow ∪ s)) ∧ ColIntervals (verts (elbow ∪ s)) ∧
  Connected Near (verts (elbow ∪ s)) ∧
  (xs (verts (elbow ∪ s))).card ≤ c ∧ (ys (verts (elbow ∪ s))).card ≤ r
end DeepHoles
namespace DeepHoles -- DeepHoles.EllOdd
open Finset
def ellArray (a b : ℕ) : Shape :=
  ((rectAt 0 0 a b).erase (0,0)).image (fun z => (-2*z.1, -2*z.2))
theorem ellArray_card {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : (ellArray a b).card = a*b-1 := by sorry
theorem ellArray_sep (a b : ℕ) : separated (ellArray a b) := by sorry
theorem ellArray_verts {x y : ℤ} {a b : ℕ} : (x,y) ∈ verts (ellArray a b) ↔ 2-2*(a:ℤ) ≤ x ∧ x ≤ 1 ∧ 2-2*(b:ℤ) ≤ y ∧ y ≤ 1 ∧ (x < 0 ∨ y < 0) := by sorry
theorem ell_odd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : ∃ s : Shape, GoodEll s (a*b-1) (2*a+1) (2*b+1) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.EllGrid
open Finset
def stripe (z : ℕ × ℕ) : Cell :=
  if z.1 = 0 then (0,2*(z.2:ℤ)+1) else if z.2 = 0 then (2*(z.1:ℤ)+1,0)
  else (2*(z.1:ℤ),2*(z.2:ℤ))
def indices (a b q : ℕ) : Finset (ℕ × ℕ) :=
  (((((range a ×ˢ range b).erase (0,0)).erase (0,b-1)).erase (a-1,0)) \ (Ico (a-q) a ×ˢ {b-1}))
def cluster (a b q : ℕ) : Shape := (indices a b q).image stripe
def field (a b q : ℕ) := verts (elbow ∪ cluster a b q)
theorem mem_indices {a b q i j : ℕ} : (i,j) ∈ indices a b q ↔ i < a ∧ j < b ∧ (0 < i ∨ 0 < j) ∧ (j+1 < b ∨ i < a-q) ∧ (i=0 → j+1 < b) ∧ (j=0 → i+1 < a) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.EllField
open Finset
theorem mem_field {a b q : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hq : q+3 ≤ a) (x y : ℤ) : (x,y) ∈ field a b q ↔ 0 ≤ x ∧ x < 2*(a:ℤ) ∧ 0 ≤ y ∧ y < 2*(b:ℤ) ∧ (x < 2 → y ≤ 2*(b:ℤ)-2) ∧ (y < 2 → x ≤ 2*(a:ℤ)-2) ∧ (y ≥ 2*(b:ℤ)-2 → x < 2*((a:ℤ)-q)) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.EllStripes
open Finset
theorem stripe_pack {a b q : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hq : q+3 ≤ a) : (cluster a b q).card = a*b-3-q ∧ separated (cluster a b q) ∧ Disjoint (verts (cluster a b q)) (verts elbow) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Maximizers
open Finset
def SeparatedFamily (F : Finset Shape) : Prop :=
  (∀ s ∈ F, Poly s) ∧
  ∀ s ∈ F, ∀ u ∈ F, ∀ x ∈ s, ∀ y ∈ u, Near x y → s = u
variable {F : Finset Shape} {p E : Shape} {h t n : ℕ}
theorem SeparatedFamily.forced_witness (hf : SeparatedFamily F) : Witness (dil (verts (F.biUnion id)) \ F.biUnion id) F := by sorry
theorem extra_cells_eq (he : p = (dil (verts (F.biUnion id)) \ F.biUnion id) ∪ E) (hd : Disjoint E (dil (verts (F.biUnion id)))) : p \ dil (verts (F.biUnion id)) = E := by sorry
theorem witness_iff_family : Witness p F ↔ SeparatedFamily F ∧ ∃ E : Shape, p = (dil (verts (F.biUnion id)) \ F.biUnion id) ∪ E ∧ Disjoint E (dil (verts (F.biUnion id))) := by sorry
theorem has_iff_family (he : p.card = n) (ht : target h t) : Has p h ↔ ∃ F : Finset Shape, F.card = h ∧ SeparatedFamily F ∧ ∃ E : Shape, p = (dil (verts (F.biUnion id)) \ F.biUnion id) ∪ E ∧ Disjoint E (dil (verts (F.biUnion id))) ∧ E.card + largeCount F ≤ n - cost h t := by sorry
theorem ceil_twice_sqrt_succ (ht : target h t) : ⌈2 * Real.sqrt (h+1 : ℕ)⌉₊ ≤ t+1 := by sorry
theorem capacity_slack (hn : 0 < n) (ht : target h t) (hm : h = capacity n) : n - cost h t ≤ 4 := by sorry
theorem maximizer_iff (hp : Poly p) (he : p.card = n) (ht : target h t) (hm : h = capacity n) : Has p h ↔ ∃ F : Finset Shape, F.card = h ∧ SeparatedFamily F ∧ ∃ E : Shape, p = (dil (verts (F.biUnion id)) \ F.biUnion id) ∪ E ∧ Disjoint E (dil (verts (F.biUnion id))) ∧ E.card + largeCount F ≤ n - cost h t ∧ n - cost h t ≤ 4 := by sorry
theorem projection_increment (hw : Witness p F) : (F.biUnion id).card + 3*F.card + (∑ s ∈ F, ((xs s).card + (ys s).card - 2)) ≤ (verts (F.biUnion id)).card := by sorry
theorem projection_budget_full (ht : target F.card t) (hw : Witness p F) : (p \ dil (verts (F.biUnion id))).card + (∑ s ∈ F, ((xs s).card + (ys s).card - 2)) + ((xs (verts (F.biUnion id))).card + (ys (verts (F.biUnion id))).card - 2*t) ≤ p.card - cost F.card t := by sorry
theorem projection_budget (ht : target F.card t) (hw : Witness p F) : (p \ dil (verts (F.biUnion id))).card + (∑ s ∈ F, ((xs s).card + (ys s).card - 2)) ≤ p.card - cost F.card t := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Components
def gridComponent (A : Set Cell) (x : Cell) : Set Cell :=
  {y | x ∈ A ∧ Relation.ReflTransGen (fun u v => Edge u v ∧ v ∈ A) x y}
def GridComponent (A B : Set Cell) : Prop :=
  ∃ x ∈ A, B = gridComponent A x
variable {A B : Set Cell} {x y z : Cell}
theorem mem_gridComponent (hx : x ∈ A) : x ∈ gridComponent A x := by sorry
theorem gridComponent_subset (A : Set Cell) (x : Cell) : gridComponent A x ⊆ A := by sorry
theorem gridComponent_step (h : y ∈ gridComponent A x) (hz : z ∈ A) (e : Edge y z) : z ∈ gridComponent A x := by sorry
theorem gridComponent_trans (h : y ∈ gridComponent A x) (k : z ∈ gridComponent A y) : z ∈ gridComponent A x := by sorry
theorem gridComponent_symm (h : y ∈ gridComponent A x) : x ∈ gridComponent A y := by sorry
theorem gridComponent_eq (h : y ∈ gridComponent A x) : gridComponent A x = gridComponent A y := by sorry
theorem GridComponent.at_mem (h : GridComponent A B) (hy : y ∈ B) : B = gridComponent A y := by sorry
theorem GridComponent.subset (h : GridComponent A B) : B ⊆ A := by sorry
theorem gridComponent_induction {D : Cell → Prop} (d : D x) (step : ∀ u ∈ A, ∀ v ∈ A, D u → Edge u v → D v) (path : y ∈ gridComponent A x) : D y := by sorry
theorem poly_iff_paths (s : Shape) : Poly s ↔ s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, y ∈ gridComponent s x := by sorry
theorem gridComponent_iff_finite (A : Set Cell) (s : Shape) : GridComponent A s ↔ Poly s ∧ (↑s : Set Cell) ⊆ A ∧ ∀ x ∈ s, ∀ y ∈ A, Edge x y → y ∈ s := by sorry
theorem deep_iff_emptyComponent (p s : Shape) : Deep p s ↔ GridComponent (↑p)ᶜ s ∧ ∀ T, GridComponent (↑p)ᶜ T → T ≠ ↑s → ∀ x ∈ s, ∀ y ∈ T, ¬Near x y := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Escape
open Finset
def Ordinary (p v : Shape) : Prop :=
  Poly v ∧ Disjoint v p ∧ ∀ x ∈ v, ∀ y, Edge x y → y ∈ v ∨ y ∈ p
theorem ordinary_iff_gridComponent {p v : Shape} : Ordinary p v ↔ GridComponent (↑p)ᶜ v := by sorry
theorem Deep.ordinary {p v : Shape} (h : Deep p v) : Ordinary p v := by sorry
theorem Ordinary.subset_of_rows {p v d : Shape} (hv : Ordinary p v) (sub : p ⊆ d) (hr : RowIntervals d) : v ⊆ d := by sorry
theorem Ordinary.eq_seed {s d v : Shape} (hv : Ordinary (d \ s) v) (sep : separated s) (hr : RowIntervals d) : ∃ x ∈ s, v = {x} := by sorry
theorem ordinary_iff_rows {s v : Shape} (sep : separated s) (hr : RowIntervals (dil (verts s))) : Ordinary (dil (verts s) \ s) v ↔ ∃ x ∈ s, v = {x} := by sorry
theorem ordinary_iff {s v : Shape} (sep : separated s) (hr : RowIntervals (verts s)) (_hc : ColIntervals (verts s)) (hn : Connected Near (verts s)) : Ordinary (dil (verts s) \ s) v ↔ ∃ x ∈ s, v = {x} := by sorry
theorem deep_singleton_iff {s v : Shape} (sep : separated s) (hr : RowIntervals (verts s)) (hc : ColIntervals (verts s)) (hn : Connected Near (verts s)) : Deep (dil (verts s) \ s) v ↔ ∃ x ∈ s, v = {x} := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.BoxRing
open Finset
def shell (t : Shape) : Shape := dil (verts t) \ t
theorem shell_subset {p t : Shape} (h : Deep p t) : shell t ⊆ p := by sorry
theorem poly_shells {F : Finset Shape} (hf : SeparatedFamily F) (hn : F.Nonempty) (hp : ∀ t ∈ F, Poly (shell t)) (hv : Connected Near (verts (F.biUnion id))) : Poly (shell (F.biUnion id)) := by sorry
theorem shell_rect_poly {x y : ℤ} {u w : ℕ} (hu : 0 < u) (hw : 0 < w) : Poly (shell (rectAt x y u w)) := by sorry
theorem hole_ring {s T : Shape} (htp : Poly T) (hsh : Poly (dil (verts T) \ T)) (hs : separated s) (hd : Disjoint (verts s) (verts T)) (hv : Connected Near (verts (T ∪ s))) : Poly (dil (verts (T ∪ s)) \ (T ∪ s)) ∧ Deep (dil (verts (T ∪ s)) \ (T ∪ s)) T ∧ Has (dil (verts (T ∪ s)) \ (T ∪ s)) (s.card+1) := by sorry
theorem box_ring {s : Shape} {x y : ℤ} {u w : ℕ} (hu : 0 < u) (hw : 0 < w) (hs : separated s) (hd : Disjoint (verts s) (verts (rectAt x y u w))) (hv : Connected Near (verts (rectAt x y u w ∪ s))) : Poly (dil (verts (rectAt x y u w ∪ s)) \ (rectAt x y u w ∪ s)) ∧ Deep (dil (verts (rectAt x y u w ∪ s)) \ (rectAt x y u w ∪ s)) (rectAt x y u w) ∧ Has (dil (verts (rectAt x y u w ∪ s)) \ (rectAt x y u w ∪ s)) (s.card+1) := by sorry
theorem box_ordinary_iff {s t : Shape} {x y : ℤ} {u w : ℕ} (hu : 0 < u) (hw : 0 < w) (hs : separated s) (hd : Disjoint (verts s) (verts (rectAt x y u w))) (hr : RowIntervals (verts (rectAt x y u w ∪ s))) (hv : Connected Near (verts (rectAt x y u w ∪ s))) : Ordinary (dil (verts (rectAt x y u w ∪ s)) \ (rectAt x y u w ∪ s)) t ↔ t = rectAt x y u w ∨ ∃ z ∈ s, t = {z} := by sorry
theorem box_deep_iff {s t : Shape} {x y : ℤ} {u w : ℕ} (hu : 0 < u) (hw : 0 < w) (hs : separated s) (hd : Disjoint (verts s) (verts (rectAt x y u w))) (hr : RowIntervals (verts (rectAt x y u w ∪ s))) (hv : Connected Near (verts (rectAt x y u w ∪ s))) : Deep (dil (verts (rectAt x y u w ∪ s)) \ (rectAt x y u w ∪ s)) t ↔ t = rectAt x y u w ∨ ∃ z ∈ s, t = {z} := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Four
open Finset
theorem chain_poly {x : Cell} {l : List Cell} (h : (x :: l).IsChain Edge) : Poly (x :: l).toFinset := by sorry
theorem four_example : ∃ p s : Shape, Poly p ∧ p.card = 12 ∧ Deep p s ∧ s.card = 4 ∧ capacity 12 = 1 := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.EllExact
open Finset Expansion
def ExactEll (s : Shape) (k c r : ℕ) : Prop :=
  let H := elbow ∪ s
  let V := verts H
  let P := dil V \ H
  GoodEll s k c r ∧ (xs V).card = c ∧ (ys V).card = r ∧
    V.card - H.card = 3*(k+1)+2 ∧ Poly P ∧ Deep P elbow ∧ Has P (k+1) ∧
    P.card = 3*k+6+c+r
theorem ell_odd_exact {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : ExactEll (ellArray a b) (a*b-1) (2*a+1) (2*b+1) := by sorry
theorem ell_even_exact {a b q : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hq : q+3 ≤ a) : ExactEll (cluster a b q) (a*b-3-q) (2*a) (2*b) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Padding
open Finset
theorem pad_exact {p : Shape} {n : ℕ} (hp : Poly p) (hn : p.card ≤ n) : ∃ q : Shape, Poly q ∧ q.card = n ∧ (∀ v, Ordinary q v ↔ Ordinary p v) ∧ (∀ v, Deep q v ↔ Deep p v) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Equality
open Finset
def Pattern (s : Shape) (h t : ℕ) : Prop :=
  s.card = h ∧ separated s ∧
  (xs (verts s)).card + (ys (verts s)).card = 2*t ∧
  RowIntervals (verts s) ∧ ColIntervals (verts s) ∧ Connected Near (verts s)
theorem Pattern.even {s : Shape} {h t : ℕ} (hs : Pattern s h t) (ht : target h t) : (xs (verts s)).card % 2 = 0 ∧ (ys (verts s)).card % 2 = 0 := by sorry
theorem extremal_iff {p : Shape} {h t : ℕ} (ht : target h t) : Minimizes p h ↔ ∃ s, Pattern s h t ∧ p = dil (verts s) \ s := by sorry
def PureUnits (p : Shape) (h : ℕ) : Prop :=
  ∃ s : Shape, s.card = h ∧ (∀ v : Shape, Ordinary p v ↔ ∃ x ∈ s, v = {x}) ∧
    (∀ v : Shape, Deep p v ↔ ∃ x ∈ s, v = {x})
theorem extremal_holes {p : Shape} {h : ℕ} (hh : 0 < h) (hm : Minimizes p h) : PureUnits p h := by sorry
theorem PureUnits.has {p : Shape} {h : ℕ} (hu : PureUnits p h) : Has p h := by sorry
theorem PureUnits.exactly {p : Shape} {h : ℕ} (hu : PureUnits p h) : Has p h ∧ ¬ Has p (h+1) := by sorry
theorem pure_area_iff {h n : ℕ} (hh : 0 < h) : (∃ p : Shape, Poly p ∧ PureUnits p h ∧ p.card = n) ↔ g h ≤ n := by sorry
theorem exact_area_iff {h n : ℕ} (hh : 0 < h) : (∃ p : Shape, Poly p ∧ Has p h ∧ ¬ Has p (h+1) ∧ p.card = n) ↔ g h ≤ n := by sorry
theorem seed_centers {s : Shape} {h : ℕ} (hh : 0 < h) (hs : s.card = h) (hsep : separated s) (hm : Minimizes (dil (verts s) \ s) h) : ∀ x : Cell, x ∈ s ↔ Deep (dil (verts s) \ s) {x} := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Cross
open Finset
def fullRows (v : Shape) : Finset ℤ :=
  (ys v).filter fun y => ∀ x ∈ xs v, (x, y) ∈ v
def fullCols (v : Shape) : Finset ℤ :=
  (xs v).filter fun x => ∀ y ∈ ys v, (x, y) ∈ v
def missing (v : Shape) : Shape := (xs v ×ˢ ys v) \ v
theorem missing_card (v : Shape) : (missing v).card = (xs v).card * (ys v).card - v.card := by sorry
theorem verts_row_even {s : Shape} (hs : separated s) (y : ℤ) : ((verts s).filter fun p => p.2 = y).card % 2 = 0 := by sorry
namespace Cross
open Expansion
end Cross
open Cross
theorem row_deficit {s : Shape} (hs : separated s) (hw : (xs (verts s)).card % 2 = 0) {y : ℤ} (hy : y ∈ ys (verts s) \ fullRows (verts s)) : 2 ≤ ((missing (verts s)).filter fun p => p.2 = y).card := by sorry
theorem verts_col_even {s : Shape} (hs : separated s) (x : ℤ) : ((verts s).filter fun p => p.1 = x).card % 2 = 0 := by sorry
theorem col_deficit {s : Shape} (hs : separated s) (hh : (ys (verts s)).card % 2 = 0) {x : ℤ} (hx : x ∈ xs (verts s) \ fullCols (verts s)) : 2 ≤ ((missing (verts s)).filter fun p => p.1 = x).card := by sorry
theorem missing_rows {s : Shape} (hs : separated s) (hw : (xs (verts s)).card % 2 = 0) : 2 * ((ys (verts s)).card - (fullRows (verts s)).card) ≤ (missing (verts s)).card := by sorry
theorem missing_cols {s : Shape} (hs : separated s) (hw : (ys (verts s)).card % 2 = 0) : 2 * ((xs (verts s)).card - (fullCols (verts s)).card) ≤ (missing (verts s)).card := by sorry
theorem cross_bounds {s : Shape} {t : ℕ} (hs : separated s) (ht : target s.card t) (he : (xs (verts s)).card + (ys (verts s)).card = 2*t) : ∃ a b : ℕ, (ys (verts s)).card = 2*a ∧ (xs (verts s)).card = 2*b ∧ a+b = t ∧ s.card ≤ a*b ∧ a*b - s.card < min a b ∧ (missing (verts s)).card = 4*(a*b - s.card) ∧ (missing (verts s)).card ≤ 4*(min a b - 1) ∧ 2*a - 2*(a*b - s.card) ≤ (fullRows (verts s)).card ∧ 2*b - 2*(a*b - s.card) ≤ (fullCols (verts s)).card ∧ 2 ≤ (fullRows (verts s)).card ∧ 2 ≤ (fullCols (verts s)).card := by sorry
theorem has_cross {s : Shape} {t : ℕ} (hs : separated s) (ht : target s.card t) (he : (xs (verts s)).card + (ys (verts s)).card = 2*t) : ∃ x ∈ xs (verts s), ∃ y ∈ ys (verts s), (∀ z ∈ xs (verts s), (z, y) ∈ verts s) ∧ (∀ z ∈ ys (verts s), (x, z) ∈ verts s) := by sorry
theorem fullRows_segment {v : Shape} (hc : ColIntervals v) : Expansion.Segment (· ∈ fullRows v) := by sorry
theorem fullCols_segment {v : Shape} (hr : RowIntervals v) : Expansion.Segment (· ∈ fullCols v) := by sorry
theorem connected_of_cross {s : Shape} {t : ℕ} (hs : separated s) (ht : target s.card t) (he : (xs (verts s)).card + (ys (verts s)).card = 2*t) (hr : RowIntervals (verts s)) (hc : ColIntervals (verts s)) : Connected Near (verts s) := by sorry
theorem extremal_iff_intervals {p : Shape} {h t : ℕ} (ht : target h t) : Minimizes p h ↔ ∃ s : Shape, s.card = h ∧ separated s ∧ (xs (verts s)).card + (ys (verts s)).card = 2*t ∧ RowIntervals (verts s) ∧ ColIntervals (verts s) ∧ p = dil (verts s) \ s := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Symmetry
open Finset
theorem separated_verts_injective {s u : Shape} (hs : separated s) (hu : separated u) (hv : verts s = verts u) : s = u := by sorry
def rectangleCenters (a b : ℤ) (w h : ℕ) : Shape :=
  (Icc a (a + 2 * w - 1) ×ˢ Icc b (b + 2 * h - 1)).filter
    (fun x => (x.1 - a) % 2 = 0 ∧ (x.2 - b) % 2 = 0)
theorem rectangleCenters_separated (a b : ℤ) (w h : ℕ) : separated (rectangleCenters a b w h) := by sorry
theorem rectangleCenters_verts (a b : ℤ) (w h : ℕ) : verts (rectangleCenters a b w h) = Icc a (a + 2 * w - 1) ×ˢ Icc b (b + 2 * h - 1) := by sorry
theorem centers_of_rectangle {s : Shape} (hs : separated s) {a b : ℤ} {w h : ℕ} (hv : verts s = Icc a (a + 2 * w - 1) ×ˢ Icc b (b + 2 * h - 1)) : s = rectangleCenters a b w h := by sorry
structure LatticeMotion where
  swapAxes : Bool
  flipX : Bool
  flipY : Bool
  shift : Cell
def LatticeMotion.act (m : LatticeMotion) (x : Cell) : Cell :=
  let y := if m.swapAxes then (x.2, x.1) else x
  ((if m.flipX then -y.1 else y.1) + m.shift.1,
   (if m.flipY then -y.2 else y.2) + m.shift.2)
def Congruent (p q : Shape) : Prop :=
  ∃ m : LatticeMotion, ∀ x : Cell, x ∈ p ↔ m.act x ∈ q
theorem LatticeMotion.bijective (m : LatticeMotion) : Function.Bijective m.act := by sorry
def LatticeMotion.inverse (m : LatticeMotion) : LatticeMotion :=
  let tx := if m.flipX then m.shift.1 else -m.shift.1
  let ty := if m.flipY then m.shift.2 else -m.shift.2
  if m.swapAxes then ⟨true, m.flipY, m.flipX, (ty, tx)⟩
  else ⟨false, m.flipX, m.flipY, (tx, ty)⟩
theorem LatticeMotion.act_inverse (m : LatticeMotion) (x : Cell) : m.act (m.inverse.act x) = x := by sorry
def LatticeMotion.comp (m n : LatticeMotion) : LatticeMotion :=
  ⟨m.swapAxes.xor n.swapAxes, m.flipX.xor (if m.swapAxes then n.flipY else n.flipX),
    m.flipY.xor (if m.swapAxes then n.flipX else n.flipY), m.act n.shift⟩
theorem LatticeMotion.comp_act (m n : LatticeMotion) (x : Cell) : (m.comp n).act x = m.act (n.act x) := by sorry
theorem Congruent.refl (p : Shape) : Congruent p p := by sorry
theorem Congruent.symm {p q : Shape} (h : Congruent p q) : Congruent q p := by sorry
theorem Congruent.trans {p q r : Shape} (h : Congruent p q) (h' : Congruent q r) : Congruent p r := by sorry
theorem congruent_equivalence : Equivalence Congruent := by sorry
def sqDist (x y : Cell) : ℤ := (x.1 - y.1)^2 + (x.2 - y.2)^2
theorem LatticeMotion.sqDist_act (m : LatticeMotion) (x y : Cell) : sqDist (m.act x) (m.act y) = sqDist x y := by sorry
theorem latticeMotion_of_sqDist {f : Cell → Cell} (hf : ∀ x y, sqDist (f x) (f y) = sqDist x y) : ∃ m : LatticeMotion, m.act = f := by sorry
theorem congruent_iff_sqDist (p q : Shape) : Congruent p q ↔ ∃ f : Cell → Cell, (∀ x y, sqDist (f x) (f y) = sqDist x y) ∧ ∀ x, x ∈ p ↔ f x ∈ q := by sorry
theorem LatticeMotion.near_iff (m : LatticeMotion) (x y : Cell) : Near (m.act x) (m.act y) ↔ Near x y := by sorry
theorem LatticeMotion.parity_iff (m : LatticeMotion) (x y : Cell) : ((m.act x).1 % 2 = (m.act y).1 % 2 ∧ (m.act x).2 % 2 = (m.act y).2 % 2) ↔ (x.1 % 2 = y.1 % 2 ∧ x.2 % 2 = y.2 % 2) := by sorry
theorem LatticeMotion.deep_singleton_iff {p q : Shape} {m : LatticeMotion} (hm : ∀ x, x ∈ p ↔ m.act x ∈ q) (x : Cell) : Deep p {x} ↔ Deep q {m.act x} := by sorry
theorem congr_centers {p q s u : Shape} (hc : Congruent p q) (hs : ∀ x : Cell, x ∈ s ↔ Deep p {x}) (hu : ∀ x : Cell, x ∈ u ↔ Deep q {x}) : UniformParity s ↔ UniformParity u := by sorry
theorem congr_rectangles {s u : Shape} (hs : separated s) (hu : separated u) (vs : verts s = xs (verts s) ×ˢ ys (verts s)) (vu : verts u = xs (verts u) ×ˢ ys (verts u)) (sx : ∃ a : ℤ, xs (verts s) = Icc a (a + (xs (verts s)).card - 1)) (sy : ∃ a : ℤ, ys (verts s) = Icc a (a + (ys (verts s)).card - 1)) (ux : ∃ a : ℤ, xs (verts u) = Icc a (a + (xs (verts u)).card - 1)) (uy : ∃ a : ℤ, ys (verts u) = Icc a (a + (ys (verts u)).card - 1)) (hdim : ((xs (verts s)).card = (xs (verts u)).card ∧ (ys (verts s)).card = (ys (verts u)).card) ∨ ((xs (verts s)).card = (ys (verts u)).card ∧ (ys (verts s)).card = (xs (verts u)).card)) : Congruent (dil (verts s) \ s) (dil (verts u) \ u) := by sorry
end DeepHoles
namespace DeepHoles.FigureOne -- DeepHoles.FigureOne
open Finset
def centers (x : ℤ) : Shape :=
  insert (x,5) (({1,3,5} : Finset ℤ) ×ˢ {1,3})
def occupied (x : ℤ) : Shape :=
  ((Icc 0 6 ×ˢ Icc 0 4) ∪ (Icc (x-1) (x+1) ×ˢ Icc 5 6)) \ centers x
theorem expands (x : ℤ) (hx : x = 1 ∨ x = 2) : occupied x = dil (verts (centers x)) \ centers x := by sorry
theorem minimizers (x : ℤ) (hx : x = 1 ∨ x = 2) : (centers x).card = 7 ∧ (occupied x).card = 34 ∧ Minimizes (occupied x) 7 ∧ (∀ s : Shape, Ordinary (occupied x) s ↔ ∃ z ∈ centers x, s = {z}) ∧ (∀ s : Shape, Deep (occupied x) s ↔ ∃ z ∈ centers x, s = {z}) := by sorry
theorem noncongruent : ¬ Congruent (occupied 1) (occupied 2) := by sorry
end DeepHoles.FigureOne
namespace DeepHoles -- DeepHoles.FigureTwo
open Finset Expansion
def figureTwoUnits : Shape := {(0,3),(3,0),(2,2),(2,4),(4,2),(4,4)}
def figureTwoEmpty : Shape := elbow ∪ figureTwoUnits
def figureTwo : Shape := dil (verts figureTwoEmpty) \ figureTwoEmpty
theorem figure_two_layout : figureTwoUnits = cluster 3 3 0 ∧ figureTwoUnits.card = 6 ∧ separated figureTwoUnits ∧ Disjoint (verts figureTwoUnits) (verts elbow) ∧ (verts elbow).card = 8 ∧ (verts figureTwoUnits).card = 24 ∧ (verts figureTwoEmpty).card = 32 ∧ (dil (verts figureTwoEmpty)).card = 45 ∧ RowIntervals (verts figureTwoEmpty) ∧ ColIntervals (verts figureTwoEmpty) ∧ Connected Near (verts figureTwoEmpty) := by sorry
theorem figure_two_panels (x y : ℤ) : ((x-1,y-1) ∈ verts figureTwoEmpty ↔ 1 ≤ x ∧ x ≤ 6 ∧ 1 ≤ y ∧ y ≤ 6 ∧ (x = 6 → 3 ≤ y) ∧ (y = 6 → 3 ≤ x)) ∧ ((x-1,y-1) ∈ dil (verts figureTwoEmpty) ↔ 0 ≤ x ∧ x ≤ 6 ∧ 0 ≤ y ∧ y ≤ 6 ∧ (x = 6 → 2 ≤ y) ∧ (y = 6 → 2 ≤ x)) := by sorry
theorem figure_two_holes (t : Shape) : (Ordinary figureTwo t ↔ t = elbow ∨ ∃ z ∈ figureTwoUnits, t = {z}) ∧ (Deep figureTwo t ↔ t = elbow ∨ ∃ z ∈ figureTwoUnits, t = {z}) := by sorry
theorem figure_two_maximizer : Poly figureTwo ∧ figureTwo.card = 36 ∧ Has figureTwo 7 ∧ ¬ Has figureTwo 8 ∧ capacity 36 = 7 ∧ ∀ q : Shape, Poly q → q.card = 36 → ∀ h, Has q h → h ≤ 7 := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.FullCross
open Finset
theorem verts_eq_iff (s : Shape) (hs : s.Nonempty) : (verts s).card = s.card + (xs s).card + (ys s).card + 1 ↔ RowIntervals s ∧ ColIntervals s ∧ Connected Near s := by sorry
theorem edge_connected_of_cross {s : Shape} {t : ℕ} (hs : separated s) (ht : target s.card t) (he : (xs (verts s)).card + (ys (verts s)).card = 2*t) (hr : RowIntervals (verts s)) (hc : ColIntervals (verts s)) : Connected Edge (verts s) := by sorry
theorem full_cross {s : Shape} {t : ℕ} (hs : separated s) (ht : target s.card t) (he : (xs (verts s)).card + (ys (verts s)).card = 2*t) (hr : RowIntervals (verts s)) (hc : ColIntervals (verts s)) : 2 ≤ (fullRows (verts s)).card ∧ 2 ≤ (fullCols (verts s)).card ∧ Connected Edge (verts s) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.EllEven
open Finset Expansion
theorem ell_even {a b q : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hq : q+3 ≤ a) : ∃ s : Shape, GoodEll s (a*b-3-q) (2*a) (2*b) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.BoxPacking
open Finset
theorem box_packing {s v : Shape} (hs : separated s) (hv : verts s ⊆ v) {x y : ℤ} {u w : ℕ} (hu : 0 < u) (hw : 0 < w) (ht : verts (rectAt x y u w) ⊆ v) (hd : Disjoint (verts s) (verts (rectAt x y u w))) : u+1 ≤ (xs v).card ∧ w+1 ≤ (ys v).card ∧ s.card + reserve (xs v).card (u+1) * reserve (ys v).card (w+1) ≤ (xs v).card/2 * ((ys v).card/2) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.BoxLower
open Finset
theorem box_lower {p T : Shape} {x y : ℤ} {k u w : ℕ} (hu : 0 < u) (hw : 0 < w) (hp : Has p (k+1)) (ht : Deep p T) (hsub : rectAt x y u w ⊆ T) : ∃ c r : ℕ, u+1 ≤ c ∧ w+1 ≤ r ∧ k + reserve c (u+1) * reserve r (w+1) ≤ c/2*(r/2) ∧ 3*k+u+w+2+c+r ≤ p.card := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.BoxGrid
open Finset
namespace Grid
abbrev Slots := Finset (ℕ × ℕ)
def loc (i j : ℕ) (z : ℕ × ℕ) : Cell := (2*(z.1:ℤ) - 2*i, 2*(z.2:ℤ) - 2*j)
def corner (m l : ℕ) : Shape := rectAt (-(m:ℤ)) (-(l:ℤ)) m l
def layout (i j m l : ℕ) (s : Slots) : Shape := corner m l ∪ verts (s.image (loc i j))
def Down (i j : ℕ) (s : Slots) : Prop :=
  ∀ z ∈ s, ∀ q : ℕ × ℕ, q.1 ≤ z.1 → q.2 ≤ z.2 → i ≤ q.1 ∨ j ≤ q.2 → q ∈ s
theorem mem_corner {x y : ℤ} {m l : ℕ} : (x,y) ∈ corner m l ↔ -(m:ℤ) ≤ x ∧ x < 0 ∧ -(l:ℤ) ≤ y ∧ y < 0 := by sorry
theorem mem_layout {x y : ℤ} {i j m l : ℕ} {s : Slots} : (x,y) ∈ layout i j m l s ↔ (x,y) ∈ corner m l ∨ ∃ z ∈ s, (x,y) ∈ box (loc i j z) := by sorry
end Grid
end DeepHoles
namespace DeepHoles -- DeepHoles.BoxIdeal
open Finset
theorem box_ideal {a b i j k : ℕ} (hi : i ≤ a) (hj : j ≤ b) (hk : k + i*j ≤ a*b) : ∃ s : Finset (ℕ × ℕ), s.card = k ∧ (∀ z ∈ s, z.1 < a ∧ z.2 < b ∧ (i ≤ z.1 ∨ j ≤ z.2)) ∧ (∀ z ∈ s, ∀ q : ℕ × ℕ, q.1 ≤ z.1 → q.2 ≤ z.2 → i ≤ q.1 ∨ j ≤ q.2 → q ∈ s) := by sorry
end DeepHoles
namespace DeepHoles.Grid -- DeepHoles.BoxLayout
open Finset
variable {i j m l : ℕ} {s : Slots}
theorem layout_rows (ok : ∀ z ∈ s, i ≤ z.1 ∨ j ≤ z.2) (down : Down i j s) : RowIntervals (layout i j m l s) := by sorry
theorem layout_cols (ok : ∀ z ∈ s, i ≤ z.1 ∨ j ≤ z.2) (down : Down i j s) : ColIntervals (layout i j m l s) := by sorry
theorem layout_pack {c r : ℕ} (hm : 2 ≤ m) (hl : 2 ≤ l) (hc : m ≤ c) (hr : l ≤ r) (hi : i = reserve c m) (hj : j = reserve r l) (ok : ∀ z ∈ s, z.1 < c/2 ∧ z.2 < r/2 ∧ (i ≤ z.1 ∨ j ≤ z.2)) : (s.image (loc i j)).card = s.card ∧ separated (s.image (loc i j)) ∧ Disjoint (verts (s.image (loc i j))) (corner m l) ∧ (xs (layout i j m l s)).card ≤ c ∧ (ys (layout i j m l s)).card ≤ r := by sorry
end DeepHoles.Grid
namespace DeepHoles -- DeepHoles.BoxConnect
open Finset
namespace Grid
theorem layout_connected {i j m l : ℕ} {s : Slots} (hm : 2 ≤ m) (hl : 2 ≤ l) (hi : 2*i ≤ m+1) (hj : 2*j ≤ l+1) (ok : ∀ z ∈ s, i ≤ z.1 ∨ j ≤ z.2) (down : Down i j s) : Connected Near (layout i j m l s) := by sorry
end Grid
end DeepHoles
namespace DeepHoles -- DeepHoles.BoxFormula
def boxHalf (A B N : ℕ) : ℕ :=
  let d := max (max A B) ((N-1).sqrt + 1)
  d + ((N-1)/d + 1)
def pieceCost (k u w ε η : ℕ) : ℕ :=
  let A := (u+2-ε)/2
  let B := (w+2-η)/2
  2 * boxHalf A B (k+A*B) + ε + η
def boxCost (k u w : ℕ) : ℕ :=
  3*k+u+w+2 + min (min (pieceCost k u w 0 0) (pieceCost k u w 0 1))
    (min (pieceCost k u w 1 0) (pieceCost k u w 1 1))
theorem boxHalf_optimal {A B N a b : ℕ} (hn : 0 < N) (ha : A ≤ a) (hb : B ≤ b) (hp : N ≤ a*b) : boxHalf A B N ≤ a+b := by sorry
theorem boxHalf_attain {A B N : ℕ} (hn : 0 < N) (hp : A*B ≤ N) : ∃ a b : ℕ, A ≤ a ∧ B ≤ b ∧ N ≤ a*b ∧ a+b = boxHalf A B N := by sorry
theorem box_cost_iff {k u w n : ℕ} (hu : 0 < u) (hw : 0 < w) : boxCost k u w ≤ n ↔ ∃ c r : ℕ, u+1 ≤ c ∧ w+1 ≤ r ∧ k + reserve c (u+1) * reserve r (w+1) ≤ c/2*(r/2) ∧ 3*k+u+w+2+c+r ≤ n := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.BoxFour
theorem balanced_slots (t : ℕ) : 4*(t/2*((t+1)/2)) ≤ t^2 ∧ t^2 ≤ 4*(t/2*((t+1)/2))+1 := by sorry
theorem partial_slack {n h t : ℕ} (hn : 0 < n) (hm : h = capacity n) (ht : target h t) (hpartial : h < t/2*((t+1)/2)) : n ≤ cost h t + 2 := by sorry
theorem box_four_iff {n k t : ℕ} (hn : 0 < n) (hm : k+1 = capacity n) (ht : target (k+1) t) : (∃ c r : ℕ, 2+1 ≤ c ∧ 2+1 ≤ r ∧ k + reserve c (2+1) * reserve r (2+1) ≤ c/2*(r/2) ∧ 3*k+2+2+2+c+r ≤ n) ↔ (n = cost (k+1) t + 4 ∨ (n = cost (k+1) t + 2 ∧ k+1+3 ≤ t/2*((t+1)/2))) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Stability
open Finset
theorem large_hole_threshold {p s : Shape} {F : Finset Shape} (hw : Witness p F) (hs : s ∈ F) (hl : 5 ≤ (xs s).card + (ys s).card) : g (F.card+1) ≤ p.card := by sorry
theorem maximizer_hole_size {p s : Shape} (hp : Poly p) (hm : Has p (capacity p.card)) (hs : Deep p s) : (xs s).card + (ys s).card ≤ 4 ∧ s.card ≤ 4 := by sorry
theorem sharp_four : IsGreatest {m : ℕ | ∃ p s : Shape, Poly p ∧ Has p (capacity p.card) ∧ Deep p s ∧ s.card = m} 4 := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.BoxArea
open Finset Grid
variable {n k u w : ℕ}
def WithRectangle (p : Shape) (k u w : ℕ) : Prop :=
  Has p (k+1) ∧ ∃ T : Shape, Deep p T ∧ ∃ x y : ℤ, rectAt x y u w ⊆ T
def PureRectangle (p : Shape) (k u w : ℕ) : Prop :=
  Has p (k+1) ∧ ¬ Has p (k+2) ∧
    ∃ (x y : ℤ) (s : Shape), s.card = k ∧
      (∀ T, Ordinary p T ↔ T = rectAt x y u w ∨ ∃ z ∈ s, T = {z}) ∧
      (∀ T, Deep p T ↔ T = rectAt x y u w ∨ ∃ z ∈ s, T = {z})
theorem pure_rectangle_iff (hu : 0 < u) (hw : 0 < w) : (∃ p : Shape, Poly p ∧ PureRectangle p k u w ∧ p.card = n) ↔ boxCost k u w ≤ n := by sorry
theorem rectangle_area_iff (hu : 0 < u) (hw : 0 < w) : (∃ p : Shape, Poly p ∧ WithRectangle p k u w ∧ p.card = n) ↔ boxCost k u w ≤ n := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.BoxConsequences
open Finset
theorem box_unit (k : ℕ) : boxCost k 1 1 = g (k+1) := by sorry
theorem two_lines {s : Shape} (hs : Poly s) (f : Cell → ℤ) (step : ∀ x y : Cell, Edge x y → f y ≤ f x+1) (hc : (s.image f).card = 2) : ∃ i : ℤ, ∀ x ∈ s, i ≤ f x ∧ f x ≤ i+1 := by sorry
theorem four_is_square {s : Shape} (hs : Poly s) (hc : s.card = 4) (hp : (xs s).card + (ys s).card ≤ 4) : ∃ x y : ℤ, s = rectAt x y 2 2 := by sorry
theorem four_at_area {n k t : ℕ} (hn : 0 < n) (hm : k+1 = capacity n) (ht : target (k+1) t) : (∃ p s : Shape, Poly p ∧ Has p (capacity n) ∧ p.card = n ∧ Deep p s ∧ s.card = 4) ↔ (n = cost (k+1) t + 4 ∨ (n = cost (k+1) t + 2 ∧ k+1+3 ≤ t/2*((t+1)/2))) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.EllPacking
open Finset
theorem ell_packing {s v T : Shape} (hs : separated s) (hv : verts s ⊆ v) (hp : Poly T) (he : IsElbow T) (ht : verts T ⊆ v) (hd : Disjoint (verts s) (verts T)) : 3 ≤ (xs v).card ∧ 3 ≤ (ys v).card ∧ s.card + (if (xs v).card % 2 = 0 ∧ (ys v).card % 2 = 0 then 3 else if (xs v).card % 2 = 0 ∨ (ys v).card % 2 = 0 then 2 else 1) ≤ (xs v).card/2 * ((ys v).card/2) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.EllLower
open Finset
theorem ell_lower {p T : Shape} {k : ℕ} (hp : Has p (k+1)) (ht : Deep p T) (he : IsElbow T) : ∃ c r : ℕ, 3 ≤ c ∧ 3 ≤ r ∧ k + (if c%2=0 ∧ r%2=0 then 3 else if c%2=0 ∨ r%2=0 then 2 else 1) ≤ c/2*(r/2) ∧ 3*k+6+c+r ≤ p.card := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.EllRing
open Finset
theorem ell_attain {s : Shape} {k c r n : ℕ} (hs : GoodEll s k c r) (hn : 3*k+6+c+r ≤ n) : ∃ p : Shape, Poly p ∧ Has p (k+1) ∧ p.card = n ∧ Deep p elbow := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.SpectrumArithmetic
open Finset
variable {n k t : ℕ}
def places (t : ℕ) := t/2*((t+1)/2)
theorem place_bounds (ht : target (k+1) t) : 2 ≤ t ∧ k+1 ≤ places t ∧ places t < k+1+t/2 := by sorry
theorem places_upper {c r : ℕ} (h : c+r ≤ 2*t+1) : c/2*(r/2) ≤ places t := by sorry
def RectPossible (n u w : ℕ) : Prop :=
  ∃ (p : Shape) (x y : ℤ), Poly p ∧ Has p (capacity n) ∧ p.card = n ∧ Deep p (rectAt x y u w)
theorem rect_possible_iff {u w : ℕ} (hm : k+1 = capacity n) (hu : 0 < u) (hw : 0 < w) : RectPossible n u w ↔ boxCost k u w ≤ n := by sorry
theorem rect_rotate {u w : ℕ} (hm : k+1 = capacity n) (hu : 0 < u) (hw : 0 < w) : RectPossible n u w ↔ RectPossible n w u := by sorry
theorem unit_at_area (hn : 0 < n) (hm : k+1 = capacity n) : RectPossible n 1 1 := by sorry
theorem domino_at_area (hm : k+1 = capacity n) (ht : target (k+1) t) : RectPossible n 2 1 ↔ cost (k+1) t + 2 ≤ n ∨ (n = cost (k+1) t + 1 ∧ k+1+1 ≤ places t) := by sorry
theorem bar_at_area (hn : 0 < n) (hm : k+1 = capacity n) (ht : target (k+1) t) : RectPossible n 3 1 ↔ n = cost (k+1) t + 4 ∨ (n = cost (k+1) t + 2 ∧ k+1+1 ≤ places t) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.SpectrumShapes
open Finset
theorem five_shapes {s : Shape} (hs : Poly s) (hp : (xs s).card + (ys s).card ≤ 4) : IsElbow s ∨ ∃ (u w : ℕ) (x y : ℤ), 0 < u ∧ 0 < w ∧ u+w ≤ 4 ∧ s = rectAt x y u w := by sorry
theorem ell_description {s : Shape} (hs : Poly s) (he : IsElbow s) : ∃ (x y : ℤ) (z : Cell), z ∈ rectAt x y 2 2 ∧ s = (rectAt x y 2 2).erase z := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Spectrum
def EllPossible (n : ℕ) : Prop :=
  ∃ p s : Shape, Poly p ∧ Has p (capacity n) ∧ p.card = n ∧ Deep p s ∧ IsElbow s
theorem ell_at_area {n k t : ℕ} (hn : 0 < n) (hm : k+1 = capacity n) (ht : target (k+1) t) : EllPossible n ↔ n = cost (k+1) t + 4 ∨ (n = cost (k+1) t + 2 ∧ k+1+2 ≤ places t) := by sorry
theorem single_hole_spectrum {n k t : ℕ} (hn : 0 < n) (hm : k+1 = capacity n) (ht : target (k+1) t) : RectPossible n 1 1 ∧ (RectPossible n 2 1 ↔ cost (k+1) t + 2 ≤ n ∨ (n = cost (k+1) t + 1 ∧ k+1+1 ≤ places t)) ∧ (RectPossible n 3 1 ↔ n = cost (k+1) t + 4 ∨ (n = cost (k+1) t + 2 ∧ k+1+1 ≤ places t)) ∧ (EllPossible n ↔ n = cost (k+1) t + 4 ∨ (n = cost (k+1) t + 2 ∧ k+1+2 ≤ places t)) ∧ (RectPossible n 2 2 ↔ n = cost (k+1) t + 4 ∨ (n = cost (k+1) t + 2 ∧ k+1+3 ≤ places t)) := by sorry
theorem spectrum_examples {h : ℕ} (lo : 13 ≤ h) (hi : h ≤ 16) : target h 8 ∧ capacity (3*h+19) = h ∧ cost h 8 + 2 = 3*h+19 ∧ places 8 = 16 := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Interfaces
theorem packing_all {s v : Shape} (hs : separated s) (hv : verts s ⊆ v) : s.card ≤ (xs v).card/2 * ((ys v).card/2) ∧ 2*⌈2*Real.sqrt s.card⌉₊ ≤ (xs v).card+(ys v).card ∧ ((xs v).card+(ys v).card = 2*⌈2*Real.sqrt s.card⌉₊ → (xs v).card%2 = 0 ∧ (ys v).card%2 = 0) := by sorry
theorem places_floor (t : ℕ) : places t = t^2/4 := by sorry
theorem root_rounding {N : ℕ} (h : 0 < N) : (N-1).sqrt + 1 = ⌈Real.sqrt N⌉₊ := by sorry
theorem quotient_rounding {N d : ℕ} (h : 0 < N) (hd : 0 < d) : (N-1)/d+1 = ⌈(N:ℝ)/d⌉₊ := by sorry
theorem half_rounding {u e : ℕ} (he : e ≤ 1) (hu : 0 < u) : (u+2-e)/2 = ⌈((u:ℝ)+1-e)/2⌉₊ := by sorry
theorem box_half_formula (A B N : ℕ) (h : 0 < N) :
    boxHalf A B N =
      let d := max (max A B) ⌈Real.sqrt N⌉₊
      d + ⌈(N:ℝ)/d⌉₊ := by sorry
theorem numerical_thresholds : g 0 = 1 ∧ g 1 = 8 ∧ g 2 = 13 ∧ g 6 = 29 ∧ g 7 = 34 := by sorry
theorem continuous_interval (h : ℕ) : 3*(h:ℝ)+1+4*Real.sqrt h ≤ (g h:ℝ) ∧ (g h:ℝ) < 3*(h:ℝ)+3+4*Real.sqrt h := by sorry
theorem adjacent_thresholds (h : ℕ) : g h + 3 ≤ g (h+1) ∧ (0 < h → g (h+1) ≤ g h + 5) := by sorry
theorem surplus_interval {n h : ℕ} (hn : 0 < n) (hm : h = capacity n) (hh : 0 < h) : g h ≤ n ∧ n < g (h+1) ∧ n-g h < g (h+1)-g h ∧ g (h+1)-g h ≤ 5 := by sorry
theorem inverse_indicator (n : ℕ) : capacity n = upper n - (if n < g (upper n) then 1 else 0) := by sorry
theorem square_threshold (m : ℕ) : g (m^2) = 3*m^2+4*m+1 ∧ (g (m^2):ℝ) = 3*((m^2:ℕ):ℝ)+1+4*Real.sqrt (m^2:ℕ) := by sorry
theorem capacity_density (ε : ℝ) (he : 0 < ε) : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → |(capacity n:ℝ)/n - 1/3| < ε := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.OrdinaryExample
open Finset
namespace OrdinaryExample
end OrdinaryExample
open OrdinaryExample
theorem ordinary_corner : ∃ (p : Shape) (F : Finset Shape), Poly p ∧ p.card = 25 ∧ F.card = 7 ∧ (∀ t : Shape, Ordinary p t ↔ t ∈ F) ∧ ∃ x y z : Cell, x ≠ y ∧ {x} ∈ F ∧ {y} ∈ F ∧ z ∈ box x ∧ z ∈ box y ∧ ¬ Deep p {x} ∧ ¬ Deep p {y} := by sorry
theorem ordinary_example : ∃ (p : Shape) (F : Finset Shape), Poly p ∧ p.card = 25 ∧ F.card = 7 ∧ ∀ t : Shape, Ordinary p t ↔ t ∈ F := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.OrdinaryCharge
open Finset Expansion
theorem ordinary_run_charge {p : Shape} {F : Finset Shape} (ho : ∀ t ∈ F, Ordinary p t) : (ys p).card + F.card ≤ (Expansion.left p \ p).card ∧ (xs p).card + F.card ≤ (Expansion.left (Expansion.flip p) \ Expansion.flip p).card ∧ p.card + F.card ≤ (xs p).card * (ys p).card := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.OrdinaryRuns
open Finset Expansion
theorem connected_run_bound {p : Shape} (hp : Poly p) : (left p \ p).card + (left (Expansion.flip p) \ Expansion.flip p).card ≤ p.card + 1 := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.OrdinarySeven
theorem ordinary_seven_lower {p : Shape} {F : Finset Shape} (hp : Poly p) (hF : 7 ≤ F.card) (ho : ∀ t ∈ F, Ordinary p t) : 25 ≤ p.card := by sorry
theorem ordinary_seven_minimum : IsLeast {n : ℕ | ∃ (p : Shape) (F : Finset Shape), Poly p ∧ p.card = n ∧ F.card = 7 ∧ ∀ t : Shape, Ordinary p t ↔ t ∈ F} 25 := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Parity
open Finset
def parityCell (x : Cell) : Cell := (x.1 % 2, x.2 % 2)
def parityClasses (s : Shape) : Shape := s.image parityCell
theorem LatticeMotion.parityClasses_card (m : LatticeMotion) (s : Shape) : (parityClasses (s.image m.act)).card = (parityClasses s).card := by sorry
theorem congr_centers_parity_card {p q s u : Shape} (hc : Congruent p q) (hs : ∀ x : Cell, x ∈ s ↔ Deep p {x}) (hu : ∀ x : Cell, x ∈ u ↔ Deep q {x}) : (parityClasses s).card = (parityClasses u).card := by sorry
namespace Rows
theorem block_parity (x y : ℤ) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) : parityClasses (block x y w h) = {(x % 2, y % 2)} := by sorry
theorem array_parity {b a r : ℕ} (hb : 0 < b) (ha : 0 < a) (hr : 0 < r) (d : ℕ) : parityClasses (array b a r d) = {(0, 0), ((d : ℤ) % 2, 0)} := by sorry
theorem array_parity_counts {b a r : ℕ} (hb : 0 < b) (ha : 0 < a) (hr : 0 < r) : (parityClasses (array b a r 0)).card = 1 ∧ (parityClasses (array b a r 1)).card = 2 := by sorry
theorem partial_parity_counts {h t : ℕ} (ht : target h t) (hs : h < (t/2)*((t+1)/2)) : ∃ b a r : ℕ, b = t/2 ∧ a+1 = t-b ∧ 0 < a ∧ 0 < r ∧ r < b ∧ h = b*a+r ∧ (parityClasses (array b a r 0)).card = 1 ∧ (parityClasses (array b a r 1)).card = 2 := by sorry
end Rows
end DeepHoles
namespace DeepHoles -- DeepHoles.EllShell
open Finset
theorem elbow_shell {s : Shape} (hp : Poly s) (he : IsElbow s) : Poly (dil (verts s) \ s) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Rings
open Finset
variable {F : Finset Shape}
theorem SeparatedFamily.shell_union (hf : SeparatedFamily F) : shell (F.biUnion id) = F.biUnion shell := by sorry
theorem outside_dil_ray {V : Shape} (hr : RowIntervals V) (hv : Connected Near V) {x y : ℤ} (hz : (x,y) ∉ dil V) : (∀ n : ℕ, (x+n,y) ∉ dil V) ∨ (∀ n : ℕ, (x-n,y) ∉ dil V) := by sorry
theorem rings_exact (hf : SeparatedFamily F) (hn : F.Nonempty) (hp : ∀ t ∈ F, Poly (shell t)) (hr : RowIntervals (verts (F.biUnion id))) (hv : Connected Near (verts (F.biUnion id))) : Poly (shell (F.biUnion id)) ∧ (∀ t, Ordinary (shell (F.biUnion id)) t ↔ t ∈ F) ∧ (∀ t, Deep (shell (F.biUnion id)) t ↔ t ∈ F) := by sorry
theorem mixed_rings_exact (hf : SeparatedFamily F) (hn : F.Nonempty) (hs : ∀ t ∈ F, (∃ (x y : ℤ) (u w : ℕ), t = rectAt x y u w) ∨ IsElbow t) (hr : RowIntervals (verts (F.biUnion id))) (hv : Connected Near (verts (F.biUnion id))) : Poly (shell (F.biUnion id)) ∧ (∀ t, Ordinary (shell (F.biUnion id)) t ↔ t ∈ F) ∧ (∀ t, Deep (shell (F.biUnion id)) t ↔ t ∈ F) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.ShapeCongruence
open Finset
theorem congruent_rectAt (x y x' y' : ℤ) (u w : ℕ) : Congruent (rectAt x y u w) (rectAt x' y' u w) := by sorry
theorem congruent_rectAt_swap (x y x' y' : ℤ) (u w : ℕ) : Congruent (rectAt x y u w) (rectAt x' y' w u) := by sorry
theorem congruent_elbow {s : Shape} (hs : Poly s) (he : IsElbow s) : Congruent s elbow := by sorry
theorem five_shapes_congruent {s : Shape} (hs : Poly s) (hp : (xs s).card + (ys s).card ≤ 4) : Congruent s (rectAt 0 0 1 1) ∨ Congruent s (rectAt 0 0 2 1) ∨ Congruent s (rectAt 0 0 3 1) ∨ Congruent s elbow ∨ Congruent s (rectAt 0 0 2 2) := by sorry
theorem maximizer_hole_congruent {p s : Shape} (hp : Poly p) (hm : Has p (capacity p.card)) (hs : Deep p s) : Congruent s (rectAt 0 0 1 1) ∨ Congruent s (rectAt 0 0 2 1) ∨ Congruent s (rectAt 0 0 3 1) ∨ Congruent s elbow ∨ Congruent s (rectAt 0 0 2 2) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Topology
open Set
abbrev Plane := ℝ × ℝ
def tile (x : Cell) : Set Plane :=
  Icc (x.1 : ℝ) (x.1 + 1) ×ˢ Icc (x.2 : ℝ) (x.2 + 1)
def tiles (A : Set Cell) : Set Plane := ⋃ x ∈ A, tile x
def region (A : Set Cell) : Set Plane := {z | ∀ x, z ∈ tile x → x ∈ A}
variable {A B : Set Cell} {x y : Cell} {z : Plane}
theorem isOpen_region (A : Set Cell) : IsOpen (region A) := by sorry
theorem region_compl (A : Set Cell) : region Aᶜ = (tiles A)ᶜ := by sorry
theorem region_sub_tiles (A : Set Cell) : region A ⊆ tiles A := by sorry
theorem closure_region (A : Set Cell) : closure (region A) = tiles A := by sorry
theorem region_eq_interior (A : Set Cell) : region A = interior (tiles A) := by sorry
theorem region_injective : Function.Injective region := by sorry
theorem region_bounded_iff (A : Set Cell) : Bornology.IsBounded (region A) ↔ A.Finite := by sorry
theorem near_iff_tile_inter (x y : Cell) : Near x y ↔ (tile x ∩ tile y).Nonempty := by sorry
theorem frontier_disjoint_iff (d : Disjoint A B) : Disjoint (frontier (region A)) (frontier (region B)) ↔ ∀ x ∈ A, ∀ y ∈ B, ¬Near x y := by sorry
theorem connectedComponentIn_region (hz : z ∈ region A) (hx : z ∈ tile x) : connectedComponentIn (region A) z = region (gridComponent A x) := by sorry
def PlaneComponent (U V : Set Plane) : Prop :=
  ∃ z ∈ U, V = connectedComponentIn U z
theorem planeComponent_iff {V : Set Plane} : PlaneComponent (region A) V ↔ ∃ B, GridComponent A B ∧ V = region B := by sorry
theorem planeComponent_region_iff : PlaneComponent (region A) (region B) ↔ GridComponent A B := by sorry
theorem poly_iff_isConnected_interior (p : Shape) : Poly p ↔ IsConnected (interior (tiles p)) := by sorry
def PlaneDeep (p : Shape) (U : Set Plane) : Prop :=
  PlaneComponent (tiles p)ᶜ U ∧ Bornology.IsBounded U ∧
    ∀ V, PlaneComponent (tiles p)ᶜ V → V ≠ U → Disjoint (frontier U) (frontier V)
theorem deep_iff_planeDeep (p s : Shape) : Deep p s ↔ PlaneDeep p (region s) := by sorry
theorem planeDeep_iff_exists {p : Shape} {U : Set Plane} : PlaneDeep p U ↔ ∃ s : Shape, Deep p s ∧ U = region s := by sorry
theorem deep_bijOn (p : Shape) : Set.BijOn (fun s : Shape => region s) {s | Deep p s} {U | PlaneDeep p U} := by sorry
theorem has_iff_planeDeep (p : Shape) (h : ℕ) : Has p h ↔ ∃ U : Fin h → Set Plane, Function.Injective U ∧ ∀ i, PlaneDeep p (U i) := by sorry
theorem bounded_component_iff (p : Shape) (U : Set Plane) : PlaneComponent (tiles p)ᶜ U ∧ Bornology.IsBounded U ↔ ∃ s : Shape, GridComponent (↑p)ᶜ s ∧ U = region s := by sorry
theorem existsUnique_infinite_empty (p : Shape) : ∃! C, GridComponent (↑p)ᶜ C ∧ C.Infinite := by sorry
theorem existsUnique_unbounded_component (p : Shape) : ∃! U, PlaneComponent (tiles p)ᶜ U ∧ ¬Bornology.IsBounded U := by sorry
theorem exact_iff_planeDeep (p : Shape) (h : ℕ) : Has p h ∧ ¬ Has p (h + 1) ↔ Nonempty (Fin h ≃ {U // PlaneDeep p U}) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles.Uniqueness
open Finset
def UniqueMinimum (h : ℕ) : Prop :=
  ∀ p q : Shape, Minimizes p h → Minimizes q h → Congruent p q
theorem unique_full {h t : ℕ} (ht : target h t) (hh : h = t/2*((t+1)/2)) : UniqueMinimum h := by sorry
theorem nonunique_partial {h t : ℕ} (ht : target h t) (hh : h < t/2*((t+1)/2)) : ∃ p q, Minimizes p h ∧ Minimizes q h ∧ ¬ Congruent p q := by sorry
theorem full_iff {h t : ℕ} (ht : target h t) : h = t/2*((t+1)/2) ↔ ∃ m : ℕ, 0 < m ∧ (h = m^2 ∨ h = m*(m+1)) := by sorry
theorem uniqueness {h : ℕ} (hh : 0 < h) : UniqueMinimum h ↔ ∃ m : ℕ, 0 < m ∧ (h = m^2 ∨ h = m*(m+1)) := by sorry
end DeepHoles
namespace DeepHoles -- DeepHoles
def Planar (p : Shape) (h : ℕ) : Prop :=
  IsConnected (interior (tiles p)) ∧
    ∃ U : Fin h → Set Plane, Function.Injective U ∧ ∀ i, PlaneDeep p (U i)
theorem planar_iff (p : Shape) (h : ℕ) : Planar p h ↔ Poly p ∧ Has p h := by sorry
theorem planar_area (n h : ℕ) : (∃ p : Shape, Planar p h ∧ p.card = n) ↔ 3*h + 2*⌈2 * Real.sqrt h⌉₊ + 1 ≤ n := by sorry
theorem planar_exact {h : ℕ} (hh : 0 < h) (n : ℕ) : (∃ p : Shape, IsConnected (interior (tiles p)) ∧ Nonempty (Fin h ≃ {U // PlaneDeep p U}) ∧ p.card = n) ↔ 3*h + 2*⌈2 * Real.sqrt h⌉₊ + 1 ≤ n := by sorry
theorem planar_max {n : ℕ} (hn : 0 < n) (h : ℕ) : (∃ p : Shape, Planar p h ∧ p.card = n) ↔ h ≤ capacity n := by sorry
theorem planar_extremizers {p : Shape} {h t : ℕ} (ht : target h t) : Planar p h ∧ (∀ q : Shape, Planar q h → p.card ≤ q.card) ↔ ∃ s : Shape, s.card = h ∧ separated s ∧ (xs (verts s)).card + (ys (verts s)).card = 2*t ∧ RowIntervals (verts s) ∧ ColIntervals (verts s) ∧ p = dil (verts s) \ s := by sorry
theorem planar_small_holes {p : Shape} (hm : Planar p (capacity p.card)) {U : Set Plane} (hd : PlaneDeep p U) : ∃ s : Shape, U = region s ∧ (xs s).card + (ys s).card ≤ 4 ∧ s.card ≤ 4 := by sorry
theorem planar_rectangle {k u w n : ℕ} (hu : 0 < u) (hw : 0 < w) : (∃ p : Shape, Planar p (k+1) ∧ (∃ T : Shape, PlaneDeep p (region T) ∧ ∃ x y : ℤ, rectAt x y u w ⊆ T) ∧ p.card = n) ↔ boxCost k u w ≤ n := by sorry
theorem planar_four_at_area {n k t : ℕ} (hn : 0 < n) (hm : k+1 = capacity n) (ht : target (k+1) t) : (∃ p s : Shape, Planar p (capacity n) ∧ p.card = n ∧ PlaneDeep p (region s) ∧ s.card = 4) ↔ (n = cost (k+1) t + 4 ∨ (n = cost (k+1) t + 2 ∧ k+1+3 ≤ t/2*((t+1)/2))) := by sorry
theorem square_examples : capacity 58 = 13 ∧ capacity 61 = 14 ∧ boxCost 12 2 2 = 58 ∧ boxCost 13 2 2 = 62 := by sorry
end DeepHoles
