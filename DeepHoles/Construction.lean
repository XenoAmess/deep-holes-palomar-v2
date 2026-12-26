module

public import DeepHoles.Basic

@[expose] public section

/-!
Sharp constructions from a rectangular array of centers and one final row.
Coordinates are chosen so that the bottom left center is the origin. When
the final row is shorter, it can also start one lattice unit to the right.
-/
namespace DeepHoles
open Finset

namespace Rows

def rect (x y : ℤ) (w h : ℕ) : Shape :=
  Ico x (x + (w : ℤ)) ×ˢ Ico y (y + (h : ℤ))

private theorem mem_rect {x y : ℤ} {w h : ℕ} {p : Cell} :
    p ∈ rect x y w h ↔
      (x ≤ p.1 ∧ p.1 < x + w) ∧ (y ≤ p.2 ∧ p.2 < y + h) := by
  simp [rect]

private theorem card_rect (x y : ℤ) (w h : ℕ) : (rect x y w h).card = w * h := by
  simp [rect, Int.card_Ico]

def block (x y : ℤ) (w h : ℕ) : Shape :=
  (rect 0 0 w h).image fun p => (x + 2*p.1, y + 2*p.2)

private theorem card_block (x y : ℤ) (w h : ℕ) : (block x y w h).card = w * h := by
  unfold block
  rw [card_image_of_injective, card_rect]
  intro p q hpq
  simp only [Prod.mk.injEq] at hpq
  exact Prod.ext (by omega) (by omega)

theorem mem_block {x y : ℤ} {w h : ℕ} {p : Cell} :
    p ∈ block x y w h ↔
      ∃ i j : ℤ, (0 ≤ i ∧ i < w) ∧ (0 ≤ j ∧ j < h) ∧
        x + 2*i = p.1 ∧ y + 2*j = p.2 := by
  obtain ⟨px, py⟩ := p
  simp [block, mem_rect, and_assoc]

private theorem mem_corners {p q : Cell} : p ∈ box q ↔
    (q.1 ≤ p.1 ∧ p.1 ≤ q.1 + 1) ∧ (q.2 ≤ p.2 ∧ p.2 ≤ q.2 + 1) := by
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  simp only [box, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

private theorem mem_backwards {p q : Cell} : p ∈ back q ↔
    (p.1 ≤ q.1 ∧ q.1 ≤ p.1 + 1) ∧ (p.2 ≤ q.2 ∧ q.2 ≤ p.2 + 1) := by
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  simp only [back, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

private theorem verts_block (x y : ℤ) (w h : ℕ) :
    verts (block x y w h) = rect x y (2*w) (2*h) := by
  ext p
  rw [verts, mem_biUnion, mem_rect]
  constructor
  · rintro ⟨q, hq, hp⟩
    obtain ⟨i, j, hi, hj, hx, hy⟩ := mem_block.mp hq
    rw [mem_corners] at hp
    omega
  · intro hp
    let i := (p.1 - x) / 2
    let j := (p.2 - y) / 2
    refine ⟨(x + 2*i, y + 2*j), mem_block.mpr ⟨i, j, ?_, ?_, rfl, rfl⟩, ?_⟩
    · unfold i
      omega
    · unfold j
      omega
    · rw [mem_corners]
      dsimp [i, j]
      omega

private theorem dil_rect (x y : ℤ) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    dil (rect x y w h) = rect (x-1) (y-1) (w+1) (h+1) := by
  ext p
  rw [dil, mem_biUnion, mem_rect]
  constructor
  · rintro ⟨q, hq, hp⟩
    rw [mem_rect] at hq
    rw [mem_backwards] at hp
    omega
  · intro hp
    refine ⟨(max x p.1, max y p.2), ?_, ?_⟩
    · rw [mem_rect]
      dsimp
      omega
    · rw [mem_backwards]
      dsimp
      omega

private theorem interval_iff {lo hi i : ℤ} (P : ℤ → Prop) (hi' : lo ≤ i ∧ i < hi)
    (step : ∀ j, lo ≤ j → j + 1 < hi → (P (j+1) ↔ P j)) : P i ↔ P lo := by
  suffices ∀ n : ℕ, lo + n < hi → (P (lo + n) ↔ P lo) by
    have e : lo + (↑(i - lo).toNat : ℤ) = i := by omega
    simpa only [e] using this (i - lo).toNat (by omega)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    rw [Int.natCast_succ, ← add_assoc]
    exact (step _ (by omega) (by omega)).trans (ih (by omega))

private theorem rect_iff {x y : ℤ} {w h : ℕ} {p q : Cell} {A : Cell → Prop}
    (hp : p ∈ rect x y w h) (hq : q ∈ rect x y w h)
    (step : ∀ u ∈ rect x y w h, ∀ v ∈ rect x y w h, Near u v → (A u ↔ A v)) :
    A p ↔ A q := by
  have corner : ∀ u ∈ rect x y w h, A u ↔ A (x, y) := by
    rintro ⟨i, j⟩ hu
    obtain ⟨hi, hj⟩ := mem_rect.mp hu
    dsimp at hi hj
    refine (interval_iff (fun z => A (z,j)) hi ?_).trans
      (interval_iff (fun z => A (x,z)) hj ?_)
    · intro k hlo hhi
      apply step
      · rw [mem_rect]
        dsimp
        omega
      · rw [mem_rect]
        dsimp
        omega
      · unfold Near
        dsimp
        omega
    · intro k hlo hhi
      apply step
      · rw [mem_rect]
        dsimp
        omega
      · rw [mem_rect]
        dsimp
        omega
      · unfold Near
        dsimp
        omega
  exact (corner p hp).trans (corner q hq).symm

private theorem near_iff {s : Shape} {A : Cell → Prop}
    (step : ∀ u ∈ s, ∀ v ∈ s, A u → Near u v → A v) :
    ∀ u ∈ s, ∀ v ∈ s, Near u v → (A u ↔ A v) := by
  intro u hu v hv hn
  exact ⟨fun h => step u hu v hv h hn, fun h => step v hv u hu h
    ⟨hn.2.1, hn.1, hn.2.2.2, hn.2.2.1⟩⟩

private theorem connected_rect (x y : ℤ) (w h : ℕ) : Connected Near (rect x y w h) := by
  rintro A ⟨p, hp, ha⟩ step q hq
  exact (rect_iff hp hq (near_iff step)).mp ha

private theorem connected_pair {b a r d : ℕ} (ha : 0 < a) (hr : 0 < r)
    (hd : d + 2*r ≤ 2*b) :
    Connected Near (rect 0 0 (2*b) (2*a) ∪ rect d (2*a) (2*r) 2) := by
  rintro A ⟨p, hp, ha'⟩ step q hq
  have lower : ((d : ℤ), 2*(a : ℤ)-1) ∈ rect 0 0 (2*b) (2*a) := by
    rw [mem_rect]
    dsimp
    omega
  have upper : ((d : ℤ), 2*(a : ℤ)) ∈ rect d (2*a) (2*r) 2 := by
    rw [mem_rect]
    dsimp
    omega
  have bridge := near_iff step _ (mem_union_left _ lower) _ (mem_union_right _ upper)
    (by unfold Near; dsimp; omega)
  have link : ∀ z ∈ rect 0 0 (2*b) (2*a) ∪ rect d (2*a) (2*r) 2,
      A z ↔ A ((d : ℤ), 2*(a : ℤ)) := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · refine (rect_iff hz lower ?_).trans bridge
      exact fun _ hu _ hv => near_iff step _ (mem_union_left _ hu) _ (mem_union_left _ hv)
    · refine rect_iff hz upper ?_
      exact fun _ hu _ hv => near_iff step _ (mem_union_right _ hu) _ (mem_union_right _ hv)
  exact (link q hq).mpr ((link p hp).mp ha')

/-- A full lower array and the row immediately above, offset by d. -/
def array (b a r d : ℕ) : Shape :=
  block 0 0 b a ∪ block d (2*a) r 1

private theorem card_array (b a r d : ℕ) : (array b a r d).card = b*a + r := by
  unfold array
  rw [card_union_of_disjoint, card_block, card_block, Nat.mul_one]
  rw [disjoint_left]
  intro p hl hu
  obtain ⟨i, j, hi, hj, hx, hy⟩ := mem_block.mp hl
  obtain ⟨k, l, hk, hl, hu, hv⟩ := mem_block.mp hu
  omega

private theorem separated_block (x y : ℤ) (w h : ℕ) : separated (block x y w h) := by
  intro p hp q hq hn
  obtain ⟨i, j, hi, hj, hx, hy⟩ := mem_block.mp hp
  obtain ⟨k, l, hk, hl, hu, hv⟩ := mem_block.mp hq
  unfold Near at hn
  exact Prod.ext (by omega) (by omega)

private theorem separated_array (b a r d : ℕ) : separated (array b a r d) := by
  intro p hp q hq hn
  rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hq with hq | hq
  · exact separated_block _ _ _ _ p hp q hq hn
  · obtain ⟨i, j, hi, hj, hx, hy⟩ := mem_block.mp hp
    obtain ⟨k, l, hk, hl, hu, hv⟩ := mem_block.mp hq
    unfold Near at hn
    omega
  · obtain ⟨i, j, hi, hj, hx, hy⟩ := mem_block.mp hp
    obtain ⟨k, l, hk, hl, hu, hv⟩ := mem_block.mp hq
    unfold Near at hn
    omega
  · exact separated_block _ _ _ _ p hp q hq hn

private theorem verts_array (b a r d : ℕ) :
    verts (array b a r d) = rect 0 0 (2*b) (2*a) ∪ rect d (2*a) (2*r) 2 := by
  unfold array verts
  rw [union_biUnion]
  exact congrArg₂ (· ∪ ·) (verts_block _ _ _ _) (verts_block _ _ _ _)

/-- The backward expansions overlap exactly in the first row of the upper part. -/
private theorem dil_array {b a r d : ℕ} (ha : 0 < a) (hr : 0 < r)
    (hd : d + 2*r ≤ 2*b) :
    dil (verts (array b a r d)) =
      rect (-1) (-1) (2*b+1) (2*a+1) ∪ rect ((d : ℤ)-1) (2*a) (2*r+1) 2 := by
  rw [verts_array, dil, union_biUnion]
  change dil _ ∪ dil _ = _
  rw [dil_rect _ _ (by omega) (by omega), dil_rect _ _ (by omega) (by omega)]
  ext p
  simp only [mem_union, mem_rect]
  omega

private theorem card_dil_array {b a r d : ℕ} (ha : 0 < a) (hr : 0 < r)
    (hd : d + 2*r ≤ 2*b) :
    (dil (verts (array b a r d))).card = cost (b*a + r) (b+a+1) + (b*a + r) := by
  rw [dil_array ha hr hd, card_union_of_disjoint, card_rect, card_rect]
  · unfold cost
    ring
  · rw [disjoint_left]
    intro p hl hu
    rw [mem_rect] at hl hu
    omega

private theorem aligned (b a r : ℕ) : UniformParity (array b a r 0) := by
  have even : ∀ p ∈ array b a r 0, p.1 % 2 = 0 ∧ p.2 % 2 = 0 := by
    intro p hp
    rcases mem_union.mp hp with hp | hp <;>
      obtain ⟨i, j, hi, hj, hx, hy⟩ := mem_block.mp hp <;> omega
  intro p hp q hq
  exact ⟨(even p hp).1.trans (even q hq).1.symm, (even p hp).2.trans (even q hq).2.symm⟩

private theorem shifted {b a r : ℕ} (hb : 0 < b) (ha : 0 < a) (hr : 0 < r) :
    ¬ UniformParity (array b a r 1) := by
  intro h
  have hl : ((0 : ℤ), (0 : ℤ)) ∈ array b a r 1 := by
    apply mem_union_left
    exact mem_block.mpr ⟨0, 0, by omega, by omega, rfl, rfl⟩
  have hu : ((1 : ℤ), 2*(a : ℤ)) ∈ array b a r 1 := by
    apply mem_union_right
    exact mem_block.mpr ⟨0, 0, by omega, by omega, rfl, by simp⟩
  exact absurd (h _ hl _ hu).1 (by simp)

theorem dimensions {h t : ℕ} (ht : target h t) :
    ∃ b a : ℕ, b = t/2 ∧ a+1 = (t+1)/2 ∧ b+a+1 = t ∧ 0 < b ∧
      b*a < h ∧ h ≤ b*a+b := by
  obtain ⟨ht, hlo, hhi⟩ := ht
  have ht2 : 2 ≤ t := by
    by_contra hn
    have e : t = 1 := by omega
    subst t
    simp at hlo hhi
    omega
  suffices ∀ b a : ℕ, b = t/2 → a+1 = (t+1)/2 → b*a < h ∧ h ≤ b*a+b by
    exact ⟨t/2, (t+1)/2-1, rfl, by omega, by omega, by omega, this _ _ rfl (by omega)⟩
  intro b a hb ha
  have ht' : t-1 = b+a := by omega
  have ht'' : t = b+a+1 := by omega
  rw [ht'] at hlo
  rw [ht''] at hhi
  have cases : b = a ∨ b = a+1 := by omega
  rcases cases with rfl | rfl
  · constructor
    · nlinarith
    · by_contra hn
      have := Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)
      nlinarith
  · constructor <;> nlinarith

end Rows

open Rows

/-- A non-full array has two optimal placements distinguished by center parity. -/
theorem exists_seed_pair {h t : ℕ} (ht : target h t) (hs : h < (t/2)*((t+1)/2)) :
    (∃ s : Shape, s.card = h ∧ separated s ∧ Connected Near (verts s) ∧
      (dil (verts s)).card = cost h t + h ∧ UniformParity s) ∧
    (∃ s : Shape, s.card = h ∧ separated s ∧ Connected Near (verts s) ∧
      (dil (verts s)).card = cost h t + h ∧ ¬ UniformParity s) := by
  obtain ⟨b, a, hb, ha, ht', hb', hlo, _⟩ := dimensions ht
  rw [← hb, ← ha, Nat.mul_succ] at hs
  have ha' : 0 < a := by
    by_contra hn
    have e : a = 0 := by omega
    subst a
    simp at hlo hs
    omega
  let r := h - b*a
  have hr : 0 < r := by omega
  have h0 : 0 + 2*r ≤ 2*b := by omega
  have h1 : 1 + 2*r ≤ 2*b := by omega
  have hh : h = b*a + r := by omega
  rw [hh, ← ht']
  constructor
  · refine ⟨array b a r 0, card_array _ _ _ _, separated_array _ _ _ _, ?_,
      card_dil_array ha' hr h0, aligned _ _ _⟩
    rw [verts_array]
    exact connected_pair ha' hr h0
  · refine ⟨array b a r 1, card_array _ _ _ _, separated_array _ _ _ _, ?_,
      card_dil_array ha' hr h1, shifted hb' ha' hr⟩
    rw [verts_array]
    exact connected_pair ha' hr h1

/-- The area bound is attained by a full array or by shortening its final row. -/
theorem exists_seed {h t : ℕ} (ht : target h t) :
    ∃ s : Shape, s.card = h ∧ separated s ∧ Connected Near (verts s) ∧
      (dil (verts s)).card = cost h t + h := by
  by_cases hs : h < (t/2)*((t+1)/2)
  · obtain ⟨s, hc, hsep, hconn, hdil, _⟩ := (exists_seed_pair ht hs).1
    exact ⟨s, hc, hsep, hconn, hdil⟩
  obtain ⟨b, a, hb, ha, ht', hb', _, hhi⟩ := dimensions ht
  rw [← hb, ← ha, Nat.mul_succ] at hs
  have hh : h = b*(a+1) := by rw [Nat.mul_succ]; omega
  rw [hh, ← ht']
  refine ⟨block 0 0 b (a+1), card_block _ _ _ _, separated_block _ _ _ _, ?_, ?_⟩
  · rw [verts_block]
    exact connected_rect _ _ _ _
  · rw [verts_block, dil_rect _ _ (by omega) (by omega), card_rect]
    unfold cost
    ring

end DeepHoles
