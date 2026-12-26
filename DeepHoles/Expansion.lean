module

public import DeepHoles.Basic

@[expose] public section

/-!
One lattice step along an axis adds one point per maximal run in each line.
In the two-step bound the intermediate projection also grows by at least one.
-/
namespace DeepHoles
open Finset

def RowIntervals (s : Shape) : Prop :=
  ∀ y a b z : ℤ, (a,y) ∈ s → (b,y) ∈ s → a ≤ z → z ≤ b → (z,y) ∈ s

def ColIntervals (s : Shape) : Prop :=
  ∀ x a b z : ℤ, (x,a) ∈ s → (x,b) ∈ s → a ≤ z → z ≤ b → (x,z) ∈ s

namespace Expansion

def flip (s : Shape) : Shape := s.image Prod.swap
def left (s : Shape) : Shape := s ∪ s.image fun p => (p.1-1,p.2)

variable {s : Shape} {x y : ℤ}

theorem mem_flip : (x,y) ∈ flip s ↔ (y,x) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, h', he⟩ := mem_image.mp h
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
    exact he.1 ▸ he.2 ▸ h'
  · exact fun h => mem_image.mpr ⟨(y,x), h, rfl⟩

theorem flip_card (s : Shape) : (flip s).card = s.card :=
  card_image_of_injective s Prod.swap_injective

theorem ys_flip (s : Shape) : ys (flip s) = xs s := by
  rw [ys, flip, image_image]
  rfl

theorem xs_flip (s : Shape) : xs (flip s) = ys s := by
  rw [xs, flip, image_image]
  rfl

theorem mem_left : (x,y) ∈ left s ↔ (x,y) ∈ s ∨ (x+1,y) ∈ s := by
  rw [left, mem_union]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, h', he⟩ := mem_image.mp h
    simp only [Prod.mk.injEq] at he
    rwa [show x+1 = a by omega, ← he.2]
  · exact fun h => mem_image.mpr ⟨(x+1,y), h, by simp⟩

theorem mem_xs' : x ∈ xs s ↔ ∃ z, (x,z) ∈ s := by
  simp [xs]

theorem mem_xs_left : x ∈ xs (left s) ↔ x ∈ xs s ∨ x+1 ∈ xs s := by
  simp only [mem_xs', mem_left, exists_or]

theorem mem_gap : (x,y) ∈ left s \ s ↔ (x+1,y) ∈ s ∧ (x,y) ∉ s := by
  rw [mem_sdiff, mem_left]
  tauto

theorem mem_xgap : x ∈ xs (left s) \ xs s ↔ x+1 ∈ xs s ∧ x ∉ xs s := by
  rw [mem_sdiff, mem_xs_left]
  tauto

theorem gap_ys (s : Shape) : ys (left s \ s) = ys s := by
  ext y
  constructor
  · intro h
    obtain ⟨⟨x,b⟩, hm, rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,(mem_gap.mp hm).1,rfl⟩
  · intro h
    obtain ⟨⟨x,b⟩, hm, rfl⟩ := mem_image.mp h
    let row := s.filter (fun p => p.2 = b)
    have hne : row.Nonempty := ⟨(x,b), mem_filter.mpr ⟨hm,rfl⟩⟩
    obtain ⟨⟨a,c⟩, hr, hmin⟩ := exists_min_image row Prod.fst hne
    obtain ⟨ha, rfl⟩ : (a,c) ∈ s ∧ c = b := mem_filter.mp hr
    refine mem_image.mpr ⟨(a-1,c), mem_gap.mpr ⟨by simpa using ha, ?_⟩, rfl⟩
    intro ht
    have := hmin (a-1,c) (mem_filter.mpr ⟨ht,rfl⟩)
    dsimp at this
    omega

theorem left_count (s : Shape) : (left s \ s).card + s.card = (left s).card :=
  card_sdiff_add_card_eq_card subset_union_left

theorem xleft_count (s : Shape) :
    (xs (left s) \ xs s).card + (xs s).card = (xs (left s)).card :=
  card_sdiff_add_card_eq_card fun _ h => mem_xs_left.mpr (Or.inl h)

theorem left_bound (s : Shape) : s.card + (ys s).card ≤ (left s).card := by
  have h : (ys s).card ≤ (left s \ s).card := by
    rw [← gap_ys s]
    exact card_image_le
  have := left_count s
  omega

theorem xleft_bound (s : Shape) (hs : s.Nonempty) :
    (xs s).card + 1 ≤ (xs (left s)).card := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image (xs s) id (hs.image _)
  have hn : (xs (left s) \ xs s).Nonempty := by
    refine ⟨a-1, mem_xgap.mpr ⟨by simpa using ha, ?_⟩⟩
    intro h
    have : a ≤ a-1 := hmin _ h
    omega
  have := card_pos.mpr hn
  have := xleft_count s
  omega

theorem dil_mem : (x,y) ∈ dil s ↔
    (x,y) ∈ s ∨ (x+1,y) ∈ s ∨ (x,y+1) ∈ s ∨ (x+1,y+1) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, ha, hp⟩ := mem_biUnion.mp h
    simp only [back, mem_insert, mem_singleton, Prod.mk.injEq] at hp
    rcases hp with h|h|h|h
    · exact .inr (.inr (.inr (by rwa [show x+1 = a by omega, show y+1 = b by omega])))
    · exact .inr (.inr (.inl (by rwa [h.1, show y+1 = b by omega])))
    · exact .inr (.inl (by rwa [show x+1 = a by omega, h.2]))
    · exact .inl (by rwa [h.1,h.2])
  · rintro (h|h|h|h)
    · exact mem_biUnion.mpr ⟨_,h,by simp [back]⟩
    · exact mem_biUnion.mpr ⟨_,h,by simp [back]⟩
    · exact mem_biUnion.mpr ⟨_,h,by simp [back]⟩
    · exact mem_biUnion.mpr ⟨_,h,by simp [back]⟩

theorem dil_factor (s : Shape) : dil s = flip (left (flip (left s))) := by
  ext ⟨x,y⟩
  simp only [dil_mem, mem_flip, mem_left, or_assoc]

theorem dil_count (s : Shape) : (dil s).card = (left (flip (left s))).card := by
  rw [dil_factor, flip_card]

theorem verts_count (s : Shape) : (verts s).card = (dil s).card := by
  let f : Cell → Cell := fun p => (p.1+1,p.2+1)
  have h : verts s = (dil s).image f := by
    ext p
    simp only [verts, dil, mem_image, mem_biUnion]
    constructor
    · rintro ⟨⟨a,b⟩, hm, hp⟩
      simp only [box, mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact ⟨(a-1,b-1), ⟨_,hm,by simp [back]⟩,by simp [f]⟩
      · exact ⟨(a,b-1), ⟨_,hm,by simp [back]⟩,by simp [f]⟩
      · exact ⟨(a-1,b), ⟨_,hm,by simp [back]⟩,by simp [f]⟩
      · exact ⟨(a,b), ⟨_,hm,by simp [back]⟩,rfl⟩
    · rintro ⟨p, ⟨⟨a,b⟩,hm,hp⟩,rfl⟩
      refine ⟨_,hm,?_⟩
      simp only [back, mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> simp [box, f]
  rw [h, card_image_of_injective]
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [f] using h

end Expansion
open Expansion

theorem dil_bound (s : Shape) (hs : s.Nonempty) :
    s.card + (xs s).card + (ys s).card + 1 ≤ (dil s).card := by
  rw [dil_count]
  have h := left_bound (Expansion.flip (left s))
  rw [flip_card, ys_flip] at h
  have := left_bound s
  have := xleft_bound s hs
  omega

theorem verts_bound (s : Shape) (hs : s.Nonempty) :
    s.card + (xs s).card + (ys s).card + 1 ≤ (verts s).card := by
  rw [verts_count]
  exact dil_bound s hs

namespace Expansion

/-- Membership of an integer interval, also allowing the empty set. -/
def Segment (A : ℤ → Prop) : Prop :=
  ∀ a b z, A a → A b → a ≤ z → z ≤ b → A z

theorem projection_segment {s : Shape} (hc : Connected Near s)
    (f : Cell → ℤ) (hf : ∀ p q, Near p q → f q ≤ f p + 1) :
    Segment (· ∈ s.image f) := by
  intro a b z ha hb haz hzb
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  by_contra hn
  have hn' : ∀ x ∈ s, f x ≠ z := fun x hx he => hn (mem_image.mpr ⟨x,hx,he⟩)
  have he := hn' p hp
  have hi := hc (fun x => f x < z) ⟨p,hp,by omega⟩ (by
    intro x hx y hy hlt hadj
    have := hf x y hadj
    have := hn' y hy
    omega) q hq
  omega

theorem seg_Icc {t : Finset ℤ} (hne : t.Nonempty) (h : Segment (· ∈ t)) :
    ∃ a : ℤ, t = Icc a (a + t.card - 1) := by
  let a := t.min' hne
  let b := t.max' hne
  have ha : a ∈ t := t.min'_mem hne
  have hb : b ∈ t := t.max'_mem hne
  have hab : a ≤ b := t.min'_le _ hb
  have he : t = Icc a b := by
    ext x
    rw [mem_Icc]
    exact ⟨fun hx => ⟨t.min'_le _ hx, t.le_max' _ hx⟩, fun hx => h _ _ _ ha hb hx.1 hx.2⟩
  have hc : t.card = (b+1-a).toNat := by rw [he, Int.card_Icc]
  refine ⟨a,?_⟩
  rwa [show a + (t.card : ℤ) - 1 = b by omega]

end Expansion

theorem xs_interval {s : Shape} (hs : s.Nonempty) (hc : Connected Near s) :
    ∃ a : ℤ, xs s = Icc a (a + (xs s).card - 1) :=
  seg_Icc (hs.image _) (projection_segment hc Prod.fst (fun _ _ h => h.2.1))

theorem ys_interval {s : Shape} (hs : s.Nonempty) (hc : Connected Near s) :
    ∃ a : ℤ, ys s = Icc a (a + (ys s).card - 1) :=
  seg_Icc (hs.image _) (projection_segment hc Prod.snd (fun _ _ h => h.2.2.2))

namespace Expansion

/-- Two occupied consecutive columns allow a king step between them. -/
def Bridges (s : Shape) : Prop :=
  ∀ x : ℤ, x ∈ xs s → x+1 ∈ xs s →
    ∃ a b : ℤ, (x,a) ∈ s ∧ (x+1,b) ∈ s ∧ a ≤ b+1 ∧ b ≤ a+1

theorem bridges_of_connected {s : Shape} (hc : Connected Near s) : Bridges s := by
  intro x hx hx'
  obtain ⟨a,ha⟩ := mem_xs'.mp hx
  obtain ⟨b,hb⟩ := mem_xs'.mp hx'
  by_contra hn
  have he := hc (fun p => p.1 ≤ x) ⟨(x,a),ha,le_rfl⟩ (by
    rintro ⟨c,d⟩ hp ⟨e,f⟩ hq hle hadj
    simp only [Near] at hadj
    dsimp at hle ⊢
    by_contra hg
    have ep : c = x := by omega
    have eq : e = x+1 := by omega
    rw [ep] at hp
    rw [eq] at hq
    exact hn ⟨d,f,hp,hq,hadj.2.2⟩) (x+1,b) hb
  dsimp at he
  omega

theorem Segment.join {A B : ℤ → Prop} (hA : Segment A) (hB : Segment B)
    (link : (∃ i, A i) → (∃ j, B j) →
      ∃ i j, A i ∧ B j ∧ i ≤ j+1 ∧ j ≤ i+1) :
    Segment (fun i => A i ∨ B i) := by
  intro a b z ha hb haz hzb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact Or.inl (hA a b z ha hb haz hzb)
  · obtain ⟨i,j,hi,hj,hij,hji⟩ := link ⟨a,ha⟩ ⟨b,hb⟩
    by_cases h : z ≤ i
    · exact Or.inl (hA a i z ha hi haz h)
    · exact Or.inr (hB j b z hj hb (by omega) hzb)
  · obtain ⟨i,j,hi,hj,hij,hji⟩ := link ⟨b,hb⟩ ⟨a,ha⟩
    by_cases h : z ≤ j
    · exact Or.inr (hB a j z ha hj haz h)
    · exact Or.inl (hA i b z hi hb (by omega) hzb)
  · exact Or.inr (hB a b z ha hb haz hzb)

theorem Segment.grow {A : ℤ → Prop} (h : Segment A) :
    Segment (fun i => A i ∨ A (i+1)) := by
  apply h.join
  · intro a b z ha hb haz hzb
    exact h _ _ _ ha hb (by omega) (by omega)
  · rintro ⟨i,hi⟩ _
    exact ⟨i,i-1,hi,by simpa using hi,by omega,by omega⟩

theorem left_cols {s : Shape} (h : ColIntervals s) (hb : Bridges s) :
    ColIntervals (left s) := by
  intro x
  have h₁ : Segment (fun i => (x,i) ∈ s) := h x
  have h₂ : Segment (fun i => (x+1,i) ∈ s) := h (x+1)
  simp only [mem_left]
  exact h₁.join h₂ (fun hx hx' => hb x (mem_xs'.mpr hx) (mem_xs'.mpr hx'))

theorem flip_connected {s : Shape} (hc : Connected Near s) :
    Connected Near (flip s) := by
  rintro A ⟨⟨a,b⟩,hp,hA⟩ step ⟨c,d⟩ hq
  refine hc (fun p => A p.swap) ⟨(b,a),mem_flip.mp hp,hA⟩ ?_ (d,c) (mem_flip.mp hq)
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv hA' hn
  exact step (y,x) (mem_flip.mpr hxy) (v,u) (mem_flip.mpr huv) hA'
    ⟨hn.2.2.1,hn.2.2.2,hn.1,hn.2.1⟩

theorem cols_flip {s : Shape} : ColIntervals (flip s) ↔ RowIntervals s := by
  simp only [ColIntervals, RowIntervals, mem_flip]

theorem rows_flip {s : Shape} : RowIntervals (flip s) ↔ ColIntervals s := by
  simp only [ColIntervals, RowIntervals, mem_flip]

theorem left_rows {s : Shape} (h : RowIntervals s) : RowIntervals (left s) := by
  intro y
  have hh : Segment (fun i => (i,y) ∈ s) := h y
  simp only [mem_left]
  exact hh.grow

end Expansion

theorem dil_rows {s : Shape} (hr : RowIntervals s) (hc : Connected Near s) :
    RowIntervals (dil s) := by
  have he : dil s = left (Expansion.flip (left (Expansion.flip s))) := by
    ext ⟨x,y⟩
    simp only [dil_mem, mem_left, mem_flip]
    tauto
  rw [he]
  exact left_rows (rows_flip.mpr (left_cols (cols_flip.mpr hr)
    (bridges_of_connected (flip_connected hc))))

namespace Expansion

/-- A finite subset of a line is an interval precisely when there is at most
one lattice point immediately preceding a run. -/
theorem segment_iff_unique {A : ℤ → Prop} (t : Finset ℤ) (ht : ∀ i, A i → i ∈ t) :
    Segment A ↔ ∀ i j, A (i+1) → ¬ A i → A (j+1) → ¬ A j → i = j := by
  constructor
  · intro h i j hi hi' hj hj'
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (hj' (h _ _ _ hi hj (by omega) (by omega))).elim
    · exact hij
    · exact (hi' (h _ _ _ hj hi (by omega) (by omega))).elim
  · classical
    intro h a b z ha hb haz hzb
    by_contra hn
    obtain ⟨i,hi,hmin⟩ := exists_min_image (t.filter A) id
      ⟨a,mem_filter.mpr ⟨ht a ha,ha⟩⟩
    have him : i ≤ a := hmin a (mem_filter.mpr ⟨ht a ha,ha⟩)
    have hi' : ¬ A (i-1) := by
      intro hk
      have : i ≤ i-1 := hmin _ (mem_filter.mpr ⟨ht _ hk,hk⟩)
      omega
    obtain ⟨j,hj,hmin'⟩ := exists_min_image (t.filter (fun k => A k ∧ z ≤ k)) id
      ⟨b,mem_filter.mpr ⟨ht b hb,hb,hzb⟩⟩
    obtain ⟨_,haj,hlj⟩ := mem_filter.mp hj
    have hlt : z < j := lt_of_le_of_ne hlj (fun he => hn (he.symm ▸ haj))
    have hj' : ¬ A (j-1) := by
      intro hk
      have : j ≤ j-1 := hmin' _ (mem_filter.mpr ⟨ht _ hk,hk,by omega⟩)
      omega
    have := h (i-1) (j-1) (by simpa using (mem_filter.mp hi).2) hi'
      (by simpa using haj) hj'
    omega

theorem left_eq_iff (s : Shape) :
    (left s).card = s.card + (ys s).card ↔ RowIntervals s := by
  have he : (left s).card = s.card + (ys s).card ↔
      ((left s \ s).image Prod.snd).card = (left s \ s).card := by
    change _ ↔ (ys (left s \ s)).card = _
    rw [gap_ys]
    have := left_count s
    omega
  rw [he, card_image_iff]
  have hseg (y : ℤ) := segment_iff_unique (A := fun i => (i,y) ∈ s) (xs s)
    (fun i hi => mem_xs'.mpr ⟨y,hi⟩)
  constructor
  · intro h y
    apply (hseg y).mpr
    intro i j hi hi' hj hj'
    exact congrArg Prod.fst (h (x₁ := (i,y)) (x₂ := (j,y))
      (mem_gap.mpr ⟨hi,hi'⟩) (mem_gap.mpr ⟨hj,hj'⟩) rfl)
  · rintro h ⟨i,y⟩ hi ⟨j,z⟩ hj hyz
    change y = z at hyz
    subst z
    obtain ⟨ha,hb⟩ := mem_gap.mp hi
    obtain ⟨hc,hd⟩ := mem_gap.mp hj
    exact Prod.ext ((hseg y).mp (h y) i j ha hb hc hd) rfl

theorem xleft_eq_iff (s : Shape) (hs : s.Nonempty) :
    (xs (left s)).card = (xs s).card + 1 ↔ Segment (· ∈ xs s) := by
  have he : (xs (left s)).card = (xs s).card + 1 ↔
      (xs (left s) \ xs s).card ≤ 1 := by
    have := xleft_count s
    have := xleft_bound s hs
    omega
  rw [he, card_le_one, segment_iff_unique (xs s) (fun _ h => h)]
  simp only [mem_xgap, and_imp]
  exact ⟨fun h i j hi ni hj nj => h i hi ni j hj nj,
    fun h i hi ni j hj nj => h i j hi ni hj nj⟩

theorem dil_steps (s : Shape) (hs : s.Nonempty) :
    (dil s).card = s.card + (xs s).card + (ys s).card + 1 ↔
    RowIntervals s ∧ Segment (· ∈ xs s) ∧ ColIntervals (left s) := by
  rw [dil_count, ← rows_flip, ← left_eq_iff (flip (left s)), ← left_eq_iff,
    ← xleft_eq_iff s hs, flip_card, ys_flip]
  have h := left_bound (flip (left s))
  rw [flip_card, ys_flip] at h
  have := left_bound s
  have := xleft_bound s hs
  omega

theorem Segment.propagate {A : ℤ → Prop} (h : Segment A) (B : ℤ → Prop)
    {i j : ℤ} (hi : A i) (hB : B i)
    (step : ∀ a b, A a → A b → B a → a ≤ b+1 → b ≤ a+1 → B b) (hj : A j) :
    B j := by
  revert hj
  refine Int.inductionOn' (motive := fun k => A k → B k) j i (fun _ => hB) ?_ ?_
  · intro k hik ih hk
    have hh := h i (k+1) k hi hk hik (by omega)
    exact step k (k+1) hh hk (ih hh) (by omega) (by omega)
  · intro k hki ih hk
    have hh := h (k-1) i k hk hi (by omega) hki
    exact step k (k-1) hh hk (ih hh) (by omega) (by omega)

/-- On a column of the horizontal expansion, the first step from one
original column to the other gives a bridge, possibly diagonal. -/
theorem bridges_of_left_cols {s : Shape} (h : ColIntervals (left s)) : Bridges s := by
  intro x hx hx'
  obtain ⟨a,ha⟩ := mem_xs'.mp hx
  obtain ⟨b,hb⟩ := mem_xs'.mp hx'
  by_contra hn
  have seg : Segment (fun i => (x,i) ∈ left s) := h x
  have hb' : (x,b) ∈ s := seg.propagate (fun i => (x,i) ∈ s)
    (mem_left.mpr (Or.inl ha)) ha (by
      intro i j _ hj hi hij hji
      rcases mem_left.mp hj with h'|h'
      · exact h'
      · exact (hn ⟨i,j,hi,h',hij,hji⟩).elim) (mem_left.mpr (Or.inr hb))
  exact hn ⟨b,b,hb',hb,by omega,by omega⟩

theorem connected_of_segments {s : Shape} (hxs : Segment (· ∈ xs s))
    (hcol : ColIntervals s) (hbr : Bridges s) : Connected Near s := by
  rintro A ⟨⟨a,b⟩,hp,hA⟩ step ⟨c,d⟩ hq
  let full := fun x => ∀ y, (x,y) ∈ s → A (x,y)
  have column (x y : ℤ) (hxy : (x,y) ∈ s) (hA' : A (x,y)) : full x := by
    have h : Segment (fun i => (x,i) ∈ s) := hcol x
    intro z hz
    exact h.propagate (fun i => A (x,i)) hxy hA' (fun i j hi hj ai hij hji =>
      step (x,i) hi (x,j) hj ai ⟨by dsimp; omega,by dsimp; omega,hij,hji⟩) hz
  have hfull : full c := hxs.propagate full (mem_xs'.mpr ⟨b,hp⟩) (column a b hp hA) (by
    intro i j hi hj hfi hij hji
    rcases lt_trichotomy i j with hlt|heq|hlt
    · have eq : j = i+1 := by omega
      subst j
      obtain ⟨y,z,hy,hz,hyz,hzy⟩ := hbr i hi hj
      exact column _ _ hz (step _ hy _ hz (hfi y hy)
        ⟨by dsimp; omega,by dsimp; omega,hyz,hzy⟩)
    · exact heq ▸ hfi
    · have eq : i = j+1 := by omega
      subst i
      obtain ⟨y,z,hy,hz,hyz,hzy⟩ := hbr j hj hi
      exact column _ _ hy (step _ hz _ hy (hfi z hz)
        ⟨by dsimp; omega,by dsimp; omega,hzy,hyz⟩)) (mem_xs'.mpr ⟨d,hq⟩)
  exact hfull d hq

theorem dil_flip (s : Shape) : dil (flip s) = flip (dil s) := by
  ext ⟨x,y⟩
  simp only [dil_mem, mem_flip]
  tauto

end Expansion

/-- Sharpness in both orders forces the original rows and columns to be
intervals. The intermediate column condition enforces king connectivity. -/
theorem dil_eq_iff (s : Shape) (hs : s.Nonempty) :
    (dil s).card = s.card + (xs s).card + (ys s).card + 1 ↔
      RowIntervals s ∧ ColIntervals s ∧ Connected Near s := by
  constructor
  · intro he
    obtain ⟨hr,hxs,hleft⟩ := (dil_steps s hs).mp he
    have hcol : ColIntervals s := by
      apply rows_flip.mp
      apply ((dil_steps (Expansion.flip s) (hs.image _)).mp ?_).1
      rw [dil_flip, flip_card, flip_card, xs_flip, ys_flip]
      omega
    exact ⟨hr,hcol,connected_of_segments hxs hcol (bridges_of_left_cols hleft)⟩
  · rintro ⟨hr,hcol,hc⟩
    exact (dil_steps s hs).mpr ⟨hr,projection_segment hc Prod.fst (fun _ _ h => h.2.1),
      left_cols hcol (bridges_of_connected hc)⟩

end DeepHoles
