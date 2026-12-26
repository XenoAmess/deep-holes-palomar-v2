module

public import DeepHoles.Construction
public import DeepHoles.Symmetry

@[expose] public section

/-! The exact residue counts in the nonuniqueness argument of Section 3. -/

namespace DeepHoles
open Finset

def parityCell (x : Cell) : Cell := (x.1 % 2, x.2 % 2)

def parityClasses (s : Shape) : Shape := s.image parityCell

private theorem parityCell_idem (x : Cell) : parityCell (parityCell x) = parityCell x := by
  simp only [parityCell, Int.emod_emod]

/-- Applying a lattice motion to representatives and reducing again permutes
the occupied residue classes onto those of the image. -/
theorem LatticeMotion.parityClasses_card (m : LatticeMotion) (s : Shape) :
    (parityClasses (s.image m.act)).card = (parityClasses s).card := by
  have he (x y : Cell) :
      parityCell (m.act x) = parityCell (m.act y) ↔ parityCell x = parityCell y := by
    simp only [parityCell, Prod.mk.injEq, m.parity_iff]
  have rep (x : Cell) : parityCell (m.act (parityCell x)) = parityCell (m.act x) :=
    (he _ _).mpr (parityCell_idem x)
  symm
  apply card_bij (fun x _ => parityCell (m.act x))
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [rep]
    exact mem_image_of_mem _ (mem_image_of_mem _ hx)
  · intro z hz w hw h
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    obtain ⟨y, _, rfl⟩ := mem_image.mp hw
    rw [rep, rep] at h
    exact (he x y).mp h
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    exact ⟨parityCell x, mem_image_of_mem _ hx, rep x⟩

/-- For congruent occupied shapes, count the classes of their single-cell
deep holes, regardless of whether other types of holes are present. -/
theorem congr_centers_parity_card {p q s u : Shape} (hc : Congruent p q)
    (hs : ∀ x : Cell, x ∈ s ↔ Deep p {x}) (hu : ∀ x : Cell, x ∈ u ↔ Deep q {x}) :
    (parityClasses s).card = (parityClasses u).card := by
  obtain ⟨m, hm⟩ := hc
  have hu' : u = s.image m.act := by
    ext x
    obtain ⟨y, rfl⟩ := m.bijective.2 x
    rw [m.bijective.1.mem_finset_image, hs, hu, m.deep_singleton_iff hm]
  rw [hu', m.parityClasses_card]

namespace Rows

/-- A nonempty rectangular array occupies precisely its base-point class. -/
theorem block_parity (x y : ℤ) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    parityClasses (block x y w h) = {(x % 2, y % 2)} := by
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨i, j, _, _, hx, hy⟩ := mem_block.mp hp
    simp only [parityCell, Prod.mk.injEq]
    omega
  · rintro rfl
    have hxy : (x, y) ∈ block x y w h :=
      mem_block.mpr ⟨0, 0, by omega, by omega, by simp, by simp⟩
    exact mem_image_of_mem parityCell hxy

/-- The lower rows occupy (0,0). The nonempty last row contributes (d mod 2,0). -/
theorem array_parity {b a r : ℕ} (hb : 0 < b) (ha : 0 < a) (hr : 0 < r) (d : ℕ) :
    parityClasses (array b a r d) = {(0, 0), ((d : ℤ) % 2, 0)} := by
  have hu (s t : Shape) : parityClasses (s ∪ t) = parityClasses s ∪ parityClasses t :=
    image_union s t
  rw [array, hu, block_parity _ _ hb ha, block_parity _ _ hr (by decide)]
  simp

/-- The two placements used for a short last row have one and two classes. -/
theorem array_parity_counts {b a r : ℕ} (hb : 0 < b) (ha : 0 < a) (hr : 0 < r) :
    (parityClasses (array b a r 0)).card = 1 ∧
    (parityClasses (array b a r 1)).card = 2 := by
  rw [array_parity hb ha hr, array_parity hb ha hr]
  decide

/-- For every non-full target take b columns, a complete rows and r cells
in the last row. The total height in the notation of the paper is a+1. -/
theorem partial_parity_counts {h t : ℕ} (ht : target h t) (hs : h < (t/2)*((t+1)/2)) :
    ∃ b a r : ℕ, b = t/2 ∧ a+1 = t-b ∧ 0 < a ∧ 0 < r ∧ r < b ∧ h = b*a+r ∧
      (parityClasses (array b a r 0)).card = 1 ∧
      (parityClasses (array b a r 1)).card = 2 := by
  obtain ⟨b, a, hb, ha, ht', hb', hlo, _⟩ := dimensions ht
  rw [← hb, ← ha, Nat.mul_succ] at hs
  have ha' : 0 < a := by
    by_contra hn
    have e : a = 0 := by omega
    rw [e, Nat.mul_zero] at hs hlo
    omega
  exact ⟨b, a, h-b*a, hb, by omega, ha', by omega, by omega, by omega,
    array_parity_counts hb' ha' (by omega)⟩

end Rows
end DeepHoles
