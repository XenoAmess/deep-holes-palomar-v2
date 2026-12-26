module

public import DeepHoles.BoxDefs

@[expose] public section

/-! Packing unit holes around a rectangular obstruction, in ranks of occupied
vertex coordinates. The rank parity may be chosen independently on each axis. -/
namespace DeepHoles
open Finset

private def place (a : Finset ℤ) (x : ℤ) := (a.filter (· < x)).card

private theorem place_lt {a : Finset ℤ} {x y : ℤ} (hx : x ∈ a) (hxy : x < y) :
    place a x < place a y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,hzx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hzx.trans hxy⟩
  · intro h
    exact lt_irrefl x (mem_filter.mp (h (mem_filter.mpr ⟨hx,hxy⟩))).2

private theorem place_next {a : Finset ℤ} {x : ℤ} (hx : x ∈ a) :
    place a (x+1) = place a x + 1 := by
  have he : a.filter (· < x+1) = insert x (a.filter (· < x)) := by
    ext z
    simp only [mem_insert, mem_filter]
    rcases eq_or_ne z x with rfl | h
    · simp [hx]
    · simp [h, show z < x+1 ↔ z < x by omega]
  rw [place, he, card_insert_of_notMem (by simp), place]

private theorem place_run {a : Finset ℤ} {x : ℤ} {m : ℕ}
    (h : Ico x (x + m) ⊆ a) (i : ℕ) (hi : i ≤ m) :
    place a (x + i) = place a x + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Int.natCast_succ, ← add_assoc, place_next (h (mem_Ico.mpr (by omega))),
      ih (by omega)]
    omega

/-- In an even projection take the parity of the first obstructed coordinate.
In an odd projection take odd ranks to keep the cover of minimum size. -/
private theorem axis_cover {a : Finset ℤ} {x : ℤ} {m : ℕ}
    (h : Ico x (x + m) ⊆ a) :
    m ≤ a.card ∧ ∃ b : Finset ℤ, b.card ≤ a.card/2 ∧
      (∀ z ∈ a, z+1 ∈ a → z ∈ b ∨ z+1 ∈ b) ∧
      reserve a.card m ≤ (b ∩ Ico x (x+m)).card := by
  have hm : m ≤ a.card := by simpa [Int.card_Ico] using card_le_card h
  let p : ℕ := if a.card % 2 = 0 then place a x % 2 else 1
  let b := a.filter (fun z => place a z % 2 = p)
  have hp : p ≤ 1 ∧ (a.card % 2 ≠ 0 → p = 1) := by
    unfold p
    split <;> omega
  refine ⟨hm,b,?_,?_,?_⟩
  · rw [← card_range (a.card/2)]
    apply card_le_card_of_injOn (fun z => place a z / 2)
    · intro z hz
      obtain ⟨hz,hp'⟩ := mem_filter.mp hz
      have hlt : place a z < a.card :=
        card_lt_card (filter_ssubset.mpr ⟨z,hz,lt_irrefl _⟩)
      exact mem_range.mpr (by dsimp; omega)
    · intro z hz y hy eq
      obtain ⟨hz,hpz⟩ := mem_filter.mp hz
      obtain ⟨hy,hpy⟩ := mem_filter.mp hy
      dsimp at eq
      rcases lt_trichotomy z y with h₁ | h₁ | h₁
      · have := place_lt hz h₁
        omega
      · exact h₁
      · have := place_lt hy h₁
        omega
  · intro z hz hnext
    by_cases he : place a z % 2 = p
    · exact Or.inl (mem_filter.mpr ⟨hz,he⟩)
    · exact Or.inr (mem_filter.mpr ⟨hnext,by rw [place_next hz]; omega⟩)
  · let d : ℕ := if place a x % 2 = p then 0 else 1
    have hd : d ≤ 1 ∧ (a.card % 2 = 0 → d = 0) ∧ (place a x + d) % 2 = p := by
      unfold d p
      split_ifs <;> omega
    rw [← card_range (reserve a.card m)]
    apply card_le_card_of_injOn (fun i : ℕ => x + ↑(d + 2*i))
    · intro i hi
      have hi' := mem_range.mp hi
      unfold reserve at hi'
      have lt : d + 2*i < m := by omega
      have hm' : x + ↑(d + 2*i) ∈ Ico x (x + m) := mem_Ico.mpr (by omega)
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨h hm', by rw [place_run h _ lt.le]; omega⟩,hm'⟩
    · intro i _ j _ he
      dsimp at he
      omega

/-- A rectangle consumes the product of the guaranteed parity counts, in
addition to one marked vertex for each separate single cell. -/
theorem box_packing {s v : Shape} (hs : separated s) (hv : verts s ⊆ v)
    {x y : ℤ} {u w : ℕ} (hu : 0 < u) (hw : 0 < w)
    (ht : verts (rectAt x y u w) ⊆ v)
    (hd : Disjoint (verts s) (verts (rectAt x y u w))) :
    u+1 ≤ (xs v).card ∧ w+1 ≤ (ys v).card ∧
      s.card + reserve (xs v).card (u+1) * reserve (ys v).card (w+1) ≤
        (xs v).card/2 * ((ys v).card/2) := by
  rw [verts_rectAt x y hu hw] at ht hd
  have hx : Ico x (x + ↑(u+1)) ⊆ xs v := by
    intro z hz
    exact mem_image_of_mem Prod.fst (ht (show (z,y) ∈ rectAt x y (u+1) (w+1) from
      mem_product.mpr ⟨hz,mem_Ico.mpr (by dsimp; omega)⟩))
  have hy : Ico y (y + ↑(w+1)) ⊆ ys v := by
    intro z hz
    exact mem_image_of_mem Prod.snd (ht (show (x,z) ∈ rectAt x y (u+1) (w+1) from
      mem_product.mpr ⟨mem_Ico.mpr (by dsimp; omega),hz⟩))
  obtain ⟨hx',X,hXC,hX,hXR⟩ := axis_cover hx
  obtain ⟨hy',Y,hYC,hY,hYR⟩ := axis_cover hy
  refine ⟨hx',hy',?_⟩
  have pick (p : Cell) (hp : p ∈ s) : ∃ q ∈ box p, q ∈ X ×ˢ Y := by
    have h₀ : p ∈ v := hv (mem_biUnion.mpr ⟨p,hp,by simp [box]⟩)
    have h₁ : (p.1+1,p.2+1) ∈ v := hv (mem_biUnion.mpr ⟨p,hp,by simp [box]⟩)
    have u₁ := hX p.1 (mem_image_of_mem Prod.fst h₀) (mem_image_of_mem Prod.fst h₁)
    have u₂ := hY p.2 (mem_image_of_mem Prod.snd h₀) (mem_image_of_mem Prod.snd h₁)
    rcases u₁ with ha | ha <;> rcases u₂ with hb | hb
    · exact ⟨p,by simp [box],mem_product.mpr ⟨ha,hb⟩⟩
    · exact ⟨(p.1,p.2+1),by simp [box],mem_product.mpr ⟨ha,hb⟩⟩
    · exact ⟨(p.1+1,p.2),by simp [box],mem_product.mpr ⟨ha,hb⟩⟩
    · exact ⟨(p.1+1,p.2+1),by simp [box],mem_product.mpr ⟨ha,hb⟩⟩
  let t := rectAt x y (u+1) (w+1)
  have cells : s.card ≤ ((X ×ˢ Y) \ t).card := by
    let f : ↥s → Cell := fun p => Classical.choose (pick p p.property)
    have hf (p : ↥s) : f p ∈ box p.val ∧ f p ∈ X ×ˢ Y :=
      Classical.choose_spec (pick p p.property)
    rw [← card_attach (s := s)]
    apply card_le_card_of_injOn f
    · intro p _
      exact mem_sdiff.mpr ⟨(hf p).2,
        disjoint_left.mp hd (mem_biUnion.mpr ⟨p.val,p.property,(hf p).1⟩)⟩
    · intro p _ q _ he
      exact Subtype.ext (hs p.val p.property q.val q.property
        (near_of_mem_box (he ▸ (hf p).1 : f q ∈ box p.val) (hf q).1))
  have rectangle : reserve (xs v).card (u+1) * reserve (ys v).card (w+1) ≤
      ((X ×ˢ Y) ∩ t).card := by
    unfold t rectAt
    rw [product_inter_product, card_product]
    exact Nat.mul_le_mul hXR hYR
  refine (Nat.add_le_add cells rectangle).trans ?_
  rw [card_sdiff_add_card_inter,card_product]
  exact Nat.mul_le_mul hXC hYC

end DeepHoles
