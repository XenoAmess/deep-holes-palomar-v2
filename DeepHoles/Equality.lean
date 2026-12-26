module

public import DeepHoles.Minimum
public import DeepHoles.Padding

@[expose] public section

/-! Every extremizer comes from a set of separated cells. The converse
includes connectivity of the resulting polyomino and the absence of extra holes. -/
namespace DeepHoles
open Finset

def Pattern (s : Shape) (h t : ℕ) : Prop :=
  s.card = h ∧ separated s ∧
  (xs (verts s)).card + (ys (verts s)).card = 2*t ∧
  RowIntervals (verts s) ∧ ColIntervals (verts s) ∧ Connected Near (verts s)

theorem Pattern.even {s : Shape} {h t : ℕ} (hs : Pattern s h t) (ht : target h t) :
    (xs (verts s)).card % 2 = 0 ∧ (ys (verts s)).card % 2 = 0 := by
  have hp := packing s _ hs.2.1 (Finset.Subset.refl (verts s))
  rw [hs.1] at hp
  exact (packing_sum ht hp).2 hs.2.2.1

theorem extremal_iff {p : Shape} {h t : ℕ} (ht : target h t) :
    Minimizes p h ↔ ∃ s, Pattern s h t ∧ p = dil (verts s) \ s := by
  constructor
  · intro hm
    obtain ⟨_,hw,he⟩ := minimizes_iff.mp hm
    obtain ⟨s,hs,hsep,he',hxy,hd⟩ := equality_data ht hw (he.trans (g_eq ht))
    have hn : s.Nonempty := card_pos.mp (by rw [hs]; exact target_positive ht)
    exact ⟨s,⟨hs,hsep,hxy,(dil_eq_iff _ (nonempty_verts hn)).mp hd⟩,he'⟩
  · rintro ⟨s,⟨hs,hsep,hxy,hr,hc,hn⟩,rfl⟩
    have hne : s.Nonempty := card_pos.mp (by rw [hs]; exact target_positive ht)
    have hd := (dil_eq_iff _ (nonempty_verts hne)).mpr ⟨hr,hc,hn⟩
    rw [verts_card hsep] at hd
    exact (min_of_seed ht hs hsep hn (by unfold cost; omega)).1

def PureUnits (p : Shape) (h : ℕ) : Prop :=
  ∃ s : Shape, s.card = h ∧ (∀ v : Shape, Ordinary p v ↔ ∃ x ∈ s, v = {x}) ∧
    (∀ v : Shape, Deep p v ↔ ∃ x ∈ s, v = {x})

theorem extremal_holes {p : Shape} {h : ℕ} (hh : 0 < h)
    (hm : Minimizes p h) : PureUnits p h := by
  obtain ⟨t,ht⟩ := target_exists hh
  obtain ⟨s,⟨hs,hsep,_,hr,hc,hn⟩,rfl⟩ := (extremal_iff ht).mp hm
  exact ⟨s,hs,fun _ => ordinary_iff hsep hr hc hn,fun _ => deep_singleton_iff hsep hr hc hn⟩

theorem PureUnits.has {p : Shape} {h : ℕ} (hu : PureUnits p h) : Has p h := by
  obtain ⟨s,rfl,_,hu⟩ := hu
  refine ⟨s.image (fun x => ({x} : Shape)), card_image_of_injective _ singleton_injective, ?_⟩
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact (hu _).mpr ⟨x,hx,rfl⟩

theorem PureUnits.exactly {p : Shape} {h : ℕ} (hu : PureUnits p h) :
    Has p h ∧ ¬ Has p (h+1) := by
  refine ⟨hu.has,?_⟩
  obtain ⟨s,rfl,_,hu⟩ := hu
  rintro ⟨F,hF,hw⟩
  have sub : F ⊆ s.image (fun x => ({x} : Shape)) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := (hu v).mp (hw v hv)
    exact mem_image_of_mem _ hx
  have hle := (card_le_card sub).trans card_image_le
  omega

theorem pure_area_iff {h n : ℕ} (hh : 0 < h) :
    (∃ p : Shape, Poly p ∧ PureUnits p h ∧ p.card = n) ↔ g h ≤ n := by
  constructor
  · rintro ⟨p,hp,hu,rfl⟩
    exact minimum_area hp hu.has
  · intro hn
    obtain ⟨p,hp,hw,he⟩ := attain h
    obtain ⟨s,hs,ho,hd⟩ := extremal_holes hh (minimizes_iff.mpr ⟨hp,hw,he⟩)
    obtain ⟨q,hq,hc,h₁,h₂⟩ := pad_exact hp (he.le.trans hn)
    exact ⟨q,hq,⟨s,hs,fun v => (h₁ v).trans (ho v),fun v => (h₂ v).trans (hd v)⟩,hc⟩

theorem exact_area_iff {h n : ℕ} (hh : 0 < h) :
    (∃ p : Shape, Poly p ∧ Has p h ∧ ¬ Has p (h+1) ∧ p.card = n) ↔ g h ≤ n := by
  constructor
  · rintro ⟨p,hp,hw,_,rfl⟩
    exact minimum_area hp hw
  · intro hn
    obtain ⟨p,hp,hu,hc⟩ := (pure_area_iff hh).mpr hn
    exact ⟨p,hp,hu.has,hu.exactly.2,hc⟩

theorem seed_centers {s : Shape} {h : ℕ} (hh : 0 < h) (hs : s.card = h)
    (hsep : separated s) (hm : Minimizes (dil (verts s) \ s) h) :
    ∀ x : Cell, x ∈ s ↔ Deep (dil (verts s) \ s) {x} := by
  obtain ⟨u,hu,_,hd⟩ := extremal_holes hh hm
  have sub : s ⊆ u := by
    intro x hx
    simpa using (hd _).mp (seed_deep hsep hx)
  have he : s = u := eq_of_subset_of_card_le sub (by omega)
  intro x
  rw [hd]
  simp [he]

end DeepHoles
