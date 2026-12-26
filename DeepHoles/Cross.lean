module

public import DeepHoles.Equality

@[expose] public section

/-!
Full rows and columns at the minimum projection sum. Fullness is relative to
the occupied coordinate projections. No interval or connectivity assumption
is needed for these counts.
-/
namespace DeepHoles
open Finset

def fullRows (v : Shape) : Finset ℤ :=
  (ys v).filter fun y => ∀ x ∈ xs v, (x, y) ∈ v

def fullCols (v : Shape) : Finset ℤ :=
  (xs v).filter fun x => ∀ y ∈ ys v, (x, y) ∈ v

def missing (v : Shape) : Shape := (xs v ×ˢ ys v) \ v

theorem missing_card (v : Shape) :
    (missing v).card = (xs v).card * (ys v).card - v.card := by
  rw [missing, card_sdiff_of_subset, card_product]
  intro p hp
  exact mem_product.mpr ⟨mem_image_of_mem Prod.fst hp, mem_image_of_mem Prod.snd hp⟩

/-- Each box that meets a line contributes a disjoint pair. -/
theorem verts_row_even {s : Shape} (hs : separated s) (y : ℤ) :
    ((verts s).filter fun p => p.2 = y).card % 2 = 0 := by
  let T := s.filter fun p => p.2 ≤ y ∧ y ≤ p.2+1
  let row : Cell → Shape := fun p => {(p.1, y), (p.1+1, y)}
  have sub (p : Cell) (hp : p ∈ T) : row p ⊆ box p := by
    obtain ⟨_, hy⟩ := mem_filter.mp hp
    intro q hq
    simp only [row, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> rw [mem_box_iff] <;> dsimp <;> omega
  have hd : (T : Set Cell).PairwiseDisjoint row := by
    intro p hp q hq hne
    exact disjoint_left.mpr fun _ hu hv => hne
      (hs p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
        (near_of_mem_box (sub p hp hu) (sub q hq hv)))
  have he : ((verts s).filter fun p => p.2 = y) = T.biUnion row := by
    ext ⟨x, z⟩
    rw [mem_filter, verts, mem_biUnion, mem_biUnion]
    constructor
    · rintro ⟨⟨p, hp, hq⟩, rfl⟩
      rw [mem_box_iff] at hq
      dsimp at hq
      refine ⟨p, mem_filter.mpr ⟨hp, hq.2.2⟩, ?_⟩
      simp [row]
      omega
    · rintro ⟨p, hp, hq⟩
      refine ⟨⟨p, (mem_filter.mp hp).1, sub p hp hq⟩, ?_⟩
      simp only [row, mem_insert, mem_singleton, Prod.mk.injEq] at hq
      omega
  have hr : ∀ p ∈ T, (row p).card = 2 := by
    intro p _
    apply card_pair
    simp
  rw [he, card_biUnion hd, sum_const_nat hr]
  omega

namespace Cross
open Expansion

private theorem flip_verts (s : Shape) : verts (flip s) = flip (verts s) := by
  ext ⟨x, y⟩
  rw [mem_flip, verts, verts, mem_biUnion, mem_biUnion]
  constructor
  · rintro ⟨⟨a, b⟩, hp, hv⟩
    refine ⟨(b, a), mem_flip.mp hp, ?_⟩
    rw [mem_box_iff] at hv ⊢
    exact ⟨hv.2.2.1, hv.2.2.2, hv.1, hv.2.1⟩
  · rintro ⟨⟨a, b⟩, hp, hv⟩
    refine ⟨(b, a), mem_flip.mpr hp, ?_⟩
    rw [mem_box_iff] at hv ⊢
    exact ⟨hv.2.2.1, hv.2.2.2, hv.1, hv.2.1⟩

private theorem flip_sep {s : Shape} (hs : separated s) : separated (flip s) := by
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hn
  have eq := hs (b, a) (mem_flip.mp hp) (d, c) (mem_flip.mp hq)
    ⟨hn.2.2.1, hn.2.2.2, hn.1, hn.2.1⟩
  exact congrArg Prod.swap eq

private theorem full_flip (v : Shape) : fullRows (flip v) = fullCols v := by
  ext x
  simp only [fullRows, fullCols, mem_filter, xs_flip, ys_flip, mem_flip]

private theorem flip_line (v : Shape) (x : ℤ) :
    ((flip v).filter fun p => p.2 = x).card = (v.filter fun p => p.1 = x).card := by
  rw [← flip_card (v.filter fun p => p.1 = x)]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_flip]

private theorem flip_missing (v : Shape) : missing (flip v) = flip (missing v) := by
  ext ⟨a, b⟩
  rw [mem_flip]
  simp only [missing, mem_sdiff, mem_product, xs_flip, ys_flip, mem_flip, and_comm]

private theorem missing_flip (v : Shape) : (missing (flip v)).card = (missing v).card := by
  rw [flip_missing, flip_card]

private theorem split_row {v : Shape} {y : ℤ} (hy : y ∈ ys v) :
    ((missing v).filter fun p => p.2 = y).card +
      (v.filter fun p => p.2 = y).card = (xs v).card := by
  let L : Shape := xs v ×ˢ {y}
  have sub : (v.filter fun p => p.2 = y) ⊆ L := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem Prod.fst hp, mem_singleton.mpr he⟩
  have he : ((missing v).filter fun p => p.2 = y) = L \ (v.filter fun p => p.2 = y) := by
    ext ⟨x, z⟩
    by_cases hz : z = y
    · subst z
      simp [missing, L, hy]
    · simp [missing, L, hz, Ne.symm hz]
  rw [he, card_sdiff_add_card_eq_card sub, card_product, card_singleton, Nat.mul_one]

end Cross
open Cross

/-- An incomplete row has at least two missing points when the width is even. -/
theorem row_deficit {s : Shape} (hs : separated s) (hw : (xs (verts s)).card % 2 = 0)
    {y : ℤ} (hy : y ∈ ys (verts s) \ fullRows (verts s)) :
    2 ≤ ((missing (verts s)).filter fun p => p.2 = y).card := by
  obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
  have hpos : 0 < ((missing (verts s)).filter fun p => p.2 = y).card := by
    apply card_pos.mpr
    by_contra he
    apply hn
    refine mem_filter.mpr ⟨hy, ?_⟩
    intro x hx
    by_contra hxy
    exact he ⟨(x, y), mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩⟩
  have hsum := split_row hy
  have heven := verts_row_even hs y
  omega

theorem verts_col_even {s : Shape} (hs : separated s) (x : ℤ) :
    ((verts s).filter fun p => p.1 = x).card % 2 = 0 := by
  have h := verts_row_even (flip_sep hs) x
  rwa [flip_verts, flip_line] at h

theorem col_deficit {s : Shape} (hs : separated s) (hh : (ys (verts s)).card % 2 = 0)
    {x : ℤ} (hx : x ∈ xs (verts s) \ fullCols (verts s)) :
    2 ≤ ((missing (verts s)).filter fun p => p.1 = x).card := by
  have h := row_deficit (flip_sep hs) (by rwa [flip_verts, Expansion.xs_flip]) (y := x)
    (by rwa [flip_verts, Expansion.ys_flip, full_flip])
  rwa [flip_verts, flip_missing, flip_line] at h

theorem missing_rows {s : Shape} (hs : separated s) (hw : (xs (verts s)).card % 2 = 0) :
    2 * ((ys (verts s)).card - (fullRows (verts s)).card) ≤ (missing (verts s)).card := by
  let v := verts s
  let N := ys v \ fullRows v
  let f := fun y : ℤ => ((missing v).filter fun p => p.2 = y).card
  have low := card_nsmul_le_sum N f 2 (fun _ hy => row_deficit hs hw hy)
  have up : ∑ y ∈ N, f y ≤ ∑ y ∈ ys v, f y := sum_le_sum_of_subset sdiff_subset
  have tot : (missing v).card = ∑ y ∈ ys v, f y := by
    apply card_eq_sum_card_fiberwise (f := Prod.snd)
    exact fun _ hp => (mem_product.mp (mem_sdiff.mp hp).1).2
  have hcard : N.card = (ys v).card - (fullRows v).card :=
    card_sdiff_of_subset (filter_subset _ _)
  change N.card * 2 ≤ _ at low
  rw [hcard, Nat.mul_comm] at low
  exact low.trans (up.trans tot.ge)

theorem missing_cols {s : Shape} (hs : separated s) (hw : (ys (verts s)).card % 2 = 0) :
    2 * ((xs (verts s)).card - (fullCols (verts s)).card) ≤ (missing (verts s)).card := by
  have h := missing_rows (flip_sep hs) (by rwa [flip_verts, Expansion.xs_flip])
  rwa [flip_verts, Expansion.ys_flip, full_flip, missing_flip] at h

private theorem deficit_lt_left {h t a b : ℕ} (ht : target h t)
    (hs : a+b = t) (hp : h ≤ a*b) : a*b - h < a := by
  have hb : 0 < b := by
    by_contra hn
    have e : b = 0 := by omega
    rw [e, Nat.mul_zero] at hp
    have := ht.2.1
    omega
  have amgm (x y : ℕ) : 4*(x*y) ≤ (x+y)^2 := by
    nlinarith [sq_nonneg ((x : ℤ) - y)]
  have he : a+(b-1) = t-1 := by omega
  have lower := amgm a (b-1)
  rw [he, Nat.mul_sub, Nat.mul_one] at lower
  have := ht.2.1
  omega

/-- At the sharp projection sum the unused capacity is strictly less than
either half-dimension. Each unit of that capacity can spoil at most two rows
and at most two columns. At least two full lines survive in each direction. -/
theorem cross_bounds {s : Shape} {t : ℕ} (hs : separated s) (ht : target s.card t)
    (he : (xs (verts s)).card + (ys (verts s)).card = 2*t) :
    ∃ a b : ℕ, (ys (verts s)).card = 2*a ∧ (xs (verts s)).card = 2*b ∧
      a+b = t ∧ s.card ≤ a*b ∧ a*b - s.card < min a b ∧
      (missing (verts s)).card = 4*(a*b - s.card) ∧
      (missing (verts s)).card ≤ 4*(min a b - 1) ∧
      2*a - 2*(a*b - s.card) ≤ (fullRows (verts s)).card ∧
      2*b - 2*(a*b - s.card) ≤ (fullCols (verts s)).card ∧
      2 ≤ (fullRows (verts s)).card ∧ 2 ≤ (fullCols (verts s)).card := by
  have hp := packing s (verts s) hs (fun _ h => h)
  obtain ⟨hx, hy⟩ := (packing_sum ht hp).2 he
  let a := (ys (verts s)).card / 2
  let b := (xs (verts s)).card / 2
  have ha : (ys (verts s)).card = 2*a := by omega
  have hb : (xs (verts s)).card = 2*b := by omega
  have hab : a+b = t := by omega
  have hcap : s.card ≤ a*b := by rw [Nat.mul_comm]; exact hp
  have hda := deficit_lt_left ht hab hcap
  have hdb : a*b - s.card < b := by
    rw [Nat.mul_comm]
    exact deficit_lt_left ht (by omega) hp
  have hmiss : (missing (verts s)).card = 4*(a*b - s.card) := by
    rw [missing_card, verts_card hs, ha, hb, Nat.mul_sub]
    congr 1
    ring
  have hr := missing_rows hs hx
  have hc := missing_cols hs hy
  exact ⟨a, b, ha, hb, hab, hcap, by omega, hmiss, by omega,
    by omega, by omega, by omega, by omega⟩

/-- A full row and a full column intersect in the vertex set. -/
theorem has_cross {s : Shape} {t : ℕ} (hs : separated s) (ht : target s.card t)
    (he : (xs (verts s)).card + (ys (verts s)).card = 2*t) :
    ∃ x ∈ xs (verts s), ∃ y ∈ ys (verts s),
      (∀ z ∈ xs (verts s), (z, y) ∈ verts s) ∧
      (∀ z ∈ ys (verts s), (x, z) ∈ verts s) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hr, hc⟩ := cross_bounds hs ht he
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (fullRows (verts s)).card by omega)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (fullCols (verts s)).card by omega)
  obtain ⟨hy, hrow⟩ := mem_filter.mp hy
  obtain ⟨hx, hcol⟩ := mem_filter.mp hx
  exact ⟨x, hx, y, hy, hrow, hcol⟩

theorem fullRows_segment {v : Shape} (hc : ColIntervals v) :
    Expansion.Segment (· ∈ fullRows v) := by
  intro a b z ha hb haz hzb
  obtain ⟨ha, fa⟩ := mem_filter.mp ha
  obtain ⟨_, fb⟩ := mem_filter.mp hb
  have hz : ∀ x ∈ xs v, (x, z) ∈ v := fun x hx => hc x a b z (fa x hx) (fb x hx) haz hzb
  obtain ⟨p, hp, _⟩ := mem_image.mp ha
  exact mem_filter.mpr ⟨mem_image_of_mem Prod.snd (hz p.1 (mem_image_of_mem Prod.fst hp)), hz⟩

theorem fullCols_segment {v : Shape} (hr : RowIntervals v) :
    Expansion.Segment (· ∈ fullCols v) := by
  rw [← full_flip]
  exact fullRows_segment (Expansion.cols_flip.mpr hr)

/-- Under sharp projection sum the line-interval conditions alone already
force connectivity. The full row joins every pair of consecutive columns. -/
theorem connected_of_cross {s : Shape} {t : ℕ} (hs : separated s) (ht : target s.card t)
    (he : (xs (verts s)).card + (ys (verts s)).card = 2*t)
    (hr : RowIntervals (verts s)) (hc : ColIntervals (verts s)) :
    Connected Near (verts s) := by
  obtain ⟨_, _, y, _, hy, _⟩ := has_cross hs ht he
  refine Expansion.connected_of_segments ?_ hc ?_
  · intro a b z ha hb haz hzb
    exact mem_image_of_mem Prod.fst (hr y a b z (hy a ha) (hy b hb) haz hzb)
  · intro x hx hx'
    exact ⟨y, y, hy x hx, hy _ hx', by omega, by omega⟩

/-- Extremality can be tested using projection counts, separation and
line intervals, without a separate connectivity check. -/
theorem extremal_iff_intervals {p : Shape} {h t : ℕ} (ht : target h t) :
    Minimizes p h ↔ ∃ s : Shape, s.card = h ∧ separated s ∧
      (xs (verts s)).card + (ys (verts s)).card = 2*t ∧
      RowIntervals (verts s) ∧ ColIntervals (verts s) ∧ p = dil (verts s) \ s := by
  rw [extremal_iff ht]
  constructor
  · rintro ⟨s, ⟨hs, hsep, he, hr, hc, _⟩, hp⟩
    exact ⟨s, hs, hsep, he, hr, hc, hp⟩
  · rintro ⟨s, hs, hsep, he, hr, hc, hp⟩
    have hn := connected_of_cross hsep (hs.symm ▸ ht) he hr hc
    exact ⟨s, ⟨hs, hsep, he, hr, hc, hn⟩, hp⟩

end DeepHoles
