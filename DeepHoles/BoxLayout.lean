module

public import DeepHoles.BoxGrid
public import DeepHoles.BoxIdeal
public import DeepHoles.Lower

@[expose] public section

/-!
End the large block just before the origin on both axes.
The untrimmed part of a row of slots always meets the large block
or is a single interval in its own right. The same holds by transposition.
-/
namespace DeepHoles.Grid
open Finset
variable {i j m l : ℕ} {s : Slots}

private theorem negative {x y : ℤ} (ok : ∀ z ∈ s, i ≤ z.1 ∨ j ≤ z.2)
    (hp : (x,y) ∈ layout i j m l s) (hx : x < 0) (hy : y < 0) :
    (x,y) ∈ corner m l := by
  rcases mem_layout.mp hp with p | ⟨z,hz,h⟩
  · exact p
  · have := ok z hz
    simp only [mem_box_iff,loc] at h
    omega

theorem layout_rows (ok : ∀ z ∈ s, i ≤ z.1 ∨ j ≤ z.2) (down : Down i j s) :
    RowIntervals (layout i j m l s) := by
  intro y a b x ha hb hax hxb
  by_cases hn : x < 0 ∧ y < 0
  · have := mem_corner.mp (negative ok ha (by omega) hn.2)
    exact mem_layout.mpr (.inl (mem_corner.mpr (by omega)))
  rcases mem_layout.mp hb with hb | ⟨z,hz,hb⟩
  · have := mem_corner.mp hb
    omega
  have low : -2*(i:ℤ) ≤ x := by
    rcases mem_layout.mp ha with ha | ⟨u,_,ha⟩
    · have := mem_corner.mp ha
      omega
    · simp only [mem_box_iff,loc] at ha
      omega
  simp only [mem_box_iff,loc] at hb
  let d := (x + 2*(i:ℤ)).toNat/2
  have hd : (2:ℤ)*d - 2*i ≤ x ∧ x ≤ 2*(d:ℤ)-2*i+1 := by unfold d; omega
  have hs := down z hz (d,z.2) (by dsimp; omega) le_rfl (by dsimp; omega)
  refine mem_layout.mpr (.inr ⟨_,hs,?_⟩)
  simp only [mem_box_iff,loc]
  omega

theorem layout_cols (ok : ∀ z ∈ s, i ≤ z.1 ∨ j ≤ z.2) (down : Down i j s) :
    ColIntervals (layout i j m l s) := by
  have eq (x y : ℤ) : (x,y) ∈ layout i j m l s ↔
      (y,x) ∈ layout j i l m (s.image Prod.swap) := by
    rw [mem_layout, mem_layout,mem_corner,mem_corner]
    apply or_congr (by omega)
    constructor
    · rintro ⟨z,hz,h⟩
      refine ⟨z.swap,mem_image_of_mem _ hz,?_⟩
      simp only [mem_box_iff,loc,Prod.fst_swap,Prod.snd_swap] at *
      omega
    · rintro ⟨p,hp,h⟩
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      refine ⟨z,hz,?_⟩
      simp only [mem_box_iff,loc,Prod.fst_swap,Prod.snd_swap] at *
      omega
  have ok' : ∀ z ∈ s.image Prod.swap, j ≤ z.1 ∨ i ≤ z.2 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact (ok a ha).symm
  have d' : Down j i (s.image Prod.swap) := by
    intro z hz p h₁ h₂ hh
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨p.swap,down a ha p.swap h₂ h₁ hh.symm,Prod.swap_swap _⟩
  intro x a b z h₁ h₂ h₃ h₄
  exact (eq x z).mpr (layout_rows ok' d' x a b z ((eq x a).mp h₁) ((eq x b).mp h₂) h₃ h₄)

private theorem entry_bounds {c : ℕ} (hm : 2 ≤ m) (hc : m ≤ c) :
    let a := reserve c m
    a ≤ c/2 ∧ 2*a ≤ m+1 ∧ m ≤ 2*a + c%2 := by
  dsimp [reserve]
  omega

theorem layout_pack {c r : ℕ} (hm : 2 ≤ m) (hl : 2 ≤ l) (hc : m ≤ c) (hr : l ≤ r)
    (hi : i = reserve c m) (hj : j = reserve r l)
    (ok : ∀ z ∈ s, z.1 < c/2 ∧ z.2 < r/2 ∧ (i ≤ z.1 ∨ j ≤ z.2)) :
    (s.image (loc i j)).card = s.card ∧ separated (s.image (loc i j)) ∧
    Disjoint (verts (s.image (loc i j))) (corner m l) ∧
    (xs (layout i j m l s)).card ≤ c ∧ (ys (layout i j m l s)).card ≤ r := by
  have inj : Function.Injective (loc i j) := by
    intro a b h
    simp only [loc,Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have he := entry_bounds hm hc
  have hf := entry_bounds hl hr
  let X := 2*((c/2:ℕ):ℤ)-2*i-c
  let Y := 2*((r/2:ℕ):ℤ)-2*j-r
  have sub : layout i j m l s ⊆ rectAt X Y c r := by
    rintro ⟨x,y⟩ h
    simp only [mem_rectAt, X, Y]
    rcases mem_layout.mp h with h | ⟨z,hz,h⟩
    · have := mem_corner.mp h
      omega
    · have := ok z hz
      simp only [mem_box_iff,loc] at h
      omega
  obtain ⟨hx,hy⟩ := rectAt_dims X Y (show 0 < c by omega) (show 0 < r by omega)
  refine ⟨card_image_of_injective _ inj,?_,?_,(card_le_card (image_subset_image sub)).trans hx.le,
    (card_le_card (image_subset_image sub)).trans hy.le⟩
  · intro a ha b hb hn
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    obtain ⟨q,_,rfl⟩ := mem_image.mp hb
    simp only [loc,Near] at hn
    exact congrArg _ (show p = q from Prod.ext (by omega) (by omega))
  · refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ h h'
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have := (ok q hq).2.2
    simp only [mem_box_iff,loc] at h
    rw [mem_corner] at h'
    omega

end DeepHoles.Grid
