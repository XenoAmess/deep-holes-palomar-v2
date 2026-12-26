module

public import DeepHoles.Lower
public import DeepHoles.Construction
public import DeepHoles.Connectivity
public import DeepHoles.Inverse

@[expose] public section

/-! The minimum and inverse, including zero holes and the small-area boundary. -/
namespace DeepHoles
open Finset

noncomputable def g (h : ℕ) := 3*h + 2*⌈2 * Real.sqrt h⌉₊ + 1

def Minimizes (p : Shape) (h : ℕ) : Prop :=
  Poly p ∧ Has p h ∧ ∀ q : Shape, Poly q → Has q h → p.card ≤ q.card

def Feasible (n h : ℕ) : Prop := ∃ p : Shape, Poly p ∧ Has p h ∧ p.card = n

theorem g_eq {h t : ℕ} (ht : target h t) : g h = cost h t := by
  rw [g, (target_iff_ceil (target_positive ht)).mp ht, cost]

theorem min_of_seed {h t : ℕ} {s : Shape} (ht : target h t)
    (hs : s.card = h) (hsep : separated s) (hc : Connected Near (verts s))
    (hd : (dil (verts s)).card = cost h t + h) :
    Minimizes (dil (verts s) \ s) h ∧ (dil (verts s) \ s).card = cost h t := by
  have hne : s.Nonempty := card_pos.mp (hs.symm ▸ target_positive ht : 0 < s.card)
  have hn := card_sdiff_add_card_eq_card (self_dil_verts s)
  have he : (dil (verts s) \ s).card = cost h t := by omega
  refine ⟨⟨seed_poly hne hsep hc, hs ▸ seed_has hsep, ?_⟩, he⟩
  exact fun _ _ hw => he.le.trans (area_lower ht hw)

theorem singleton_start : Feasible 1 0 := by
  refine ⟨{(0,0)}, ⟨singleton_nonempty _, ?_⟩, ⟨∅,rfl,by simp [Witness]⟩, rfl⟩
  intro A hA _ x hx
  obtain ⟨y,hy,h⟩ := hA
  rwa [mem_singleton.mp hx, ← mem_singleton.mp hy]

theorem attain (h : ℕ) : Feasible (g h) h := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simpa [g] using singleton_start
  obtain ⟨t,ht⟩ := target_exists hh
  obtain ⟨s,hs,hsep,hc,hd⟩ := exists_seed ht
  obtain ⟨hm,he⟩ := min_of_seed ht hs hsep hc hd
  exact ⟨_,hm.1,hm.2.1,he.trans (g_eq ht).symm⟩

theorem minimum_area {p : Shape} {h : ℕ} (hp : Poly p) (hw : Has p h) :
    g h ≤ p.card := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simpa [g] using card_pos.mpr hp.1
  obtain ⟨t,ht⟩ := target_exists hh
  rw [g_eq ht]
  exact area_lower ht hw

theorem minimizes_iff {p : Shape} {h : ℕ} :
    Minimizes p h ↔ Poly p ∧ Has p h ∧ p.card = g h := by
  constructor
  · rintro ⟨hp,hw,hm⟩
    obtain ⟨q,hq,hu,he⟩ := attain h
    exact ⟨hp,hw,le_antisymm ((hm q hq hu).trans he.le) (minimum_area hp hw)⟩
  · rintro ⟨hp,hw,he⟩
    exact ⟨hp,hw,fun _ hq hu => he.le.trans (minimum_area hq hu)⟩

theorem feasible_iff {n h : ℕ} : Feasible n h ↔ g h ≤ n := by
  constructor
  · rintro ⟨p,hp,hw,rfl⟩
    exact minimum_area hp hw
  · intro he
    obtain ⟨p,hp,hw,hc⟩ := attain h
    exact pad hp hw (hc.le.trans he)

theorem maximum_deep {n h : ℕ} (hn : 0 < n) :
    Feasible n h ↔ h ≤ capacity n :=
  feasible_iff.trans (capacity_spec_ceil hn).symm

theorem at_33 : Feasible 33 6 ∧ ¬ Feasible 33 7 ∧ g 7 = 34 := by
  rw [maximum_deep (by decide), maximum_deep (by decide), capacity_33,
    g_eq (show target 7 6 by unfold target; decide)]
  decide

end DeepHoles
