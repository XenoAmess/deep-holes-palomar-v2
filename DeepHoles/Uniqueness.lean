module

public import DeepHoles.Equality
public import DeepHoles.Symmetry

@[expose] public section

/-! Rigidity at a full rectangle, and two inequivalent placements otherwise. -/
namespace DeepHoles
open Finset

def UniqueMinimum (h : ℕ) : Prop :=
  ∀ p q : Shape, Minimizes p h → Minimizes q h → Congruent p q

private theorem full_data {s : Shape} {h t : ℕ} (ht : target h t) (hs : Pattern s h t)
    (hh : h = t/2*((t+1)/2)) :
    verts s = xs (verts s) ×ˢ ys (verts s) ∧
    (((xs (verts s)).card = 2*(t/2) ∧ (ys (verts s)).card = 2*((t+1)/2)) ∨
     ((ys (verts s)).card = 2*(t/2) ∧ (xs (verts s)).card = 2*((t+1)/2))) := by
  have hp := packing s _ hs.2.1 (Finset.Subset.refl (verts s))
  rw [hs.1] at hp
  have hd := packing_full ht hp hh hs.2.2.1
  refine ⟨eq_of_subset_of_card_le ?_ ?_,hd⟩
  · intro x hx
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  · rw [card_product,verts_card hs.2.1,hs.1,hh]
    rcases hd with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;> rw [hx,hy] <;> exact le_of_eq (by ring)

theorem unique_full {h t : ℕ} (ht : target h t) (hh : h = t/2*((t+1)/2)) :
    UniqueMinimum h := by
  intro p q h₁ h₂
  obtain ⟨s,hs,rfl⟩ := (extremal_iff ht).mp h₁
  obtain ⟨u,hu,rfl⟩ := (extremal_iff ht).mp h₂
  obtain ⟨vs,ds⟩ := full_data ht hs hh
  obtain ⟨vu,du⟩ := full_data ht hu hh
  have ns := nonempty_verts (s := s) (card_pos.mp (by rw [hs.1]; exact target_positive ht))
  have nu := nonempty_verts (s := u) (card_pos.mp (by rw [hu.1]; exact target_positive ht))
  have cs := hs.2.2.2.2.2
  have cu := hu.2.2.2.2.2
  apply congr_rectangles hs.2.1 hu.2.1 vs vu
    (xs_interval ns cs) (ys_interval ns cs) (xs_interval nu cu) (ys_interval nu cu)
  omega

theorem nonunique_partial {h t : ℕ} (ht : target h t) (hh : h < t/2*((t+1)/2)) :
    ∃ p q, Minimizes p h ∧ Minimizes q h ∧ ¬ Congruent p q := by
  obtain ⟨⟨s,hs,ss,cs,ds,us⟩,⟨u,hu,su,cu,du,uu⟩⟩ := exists_seed_pair ht hh
  have hm := (min_of_seed ht hs ss cs ds).1
  have hn := (min_of_seed ht hu su cu du).1
  refine ⟨_,_,hm,hn,fun he => uu ?_⟩
  exact (congr_centers he (seed_centers (target_positive ht) hs ss hm)
    (seed_centers (target_positive ht) hu su hn)).mp us

theorem full_iff {h t : ℕ} (ht : target h t) :
    h = t/2*((t+1)/2) ↔ ∃ m : ℕ, 0 < m ∧ (h = m^2 ∨ h = m*(m+1)) := by
  constructor
  · intro he
    have := target_positive ht
    refine ⟨t/2, ?_, ?_⟩
    · by_contra! h0
      rw [show t/2 = 0 by omega, zero_mul] at he
      omega
    · rcases (show (t+1)/2 = t/2 ∨ (t+1)/2 = t/2+1 by omega) with h | h
      · exact Or.inl (by rw [he, h, sq])
      · exact Or.inr (by rw [he, h])
  · rintro ⟨m,hm,rfl|rfl⟩
    · have h' : target (m^2) (2*m) := by
        refine ⟨by omega, ?_, by nlinarith⟩
        have hle : (2*m-1)^2 < (2*m)^2 :=
          (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr (by omega)
        nlinarith
      have he := (target_iff_ceil (target_positive ht)).mp ht
      rw [(target_iff_ceil (target_positive h')).mp h'] at he
      rw [← he, show (2*m)/2 = m by omega, show (2*m+1)/2 = m by omega, sq]
    · have h' : target (m*(m+1)) (2*m+1) := by
        refine ⟨by omega, ?_, by nlinarith⟩
        rw [Nat.add_sub_cancel]
        nlinarith
      have he := (target_iff_ceil (target_positive ht)).mp ht
      rw [(target_iff_ceil (target_positive h')).mp h'] at he
      rw [← he, show (2*m+1)/2 = m by omega, show (2*m+1+1)/2 = m+1 by omega]

theorem uniqueness {h : ℕ} (hh : 0 < h) :
    UniqueMinimum h ↔ ∃ m : ℕ, 0 < m ∧ (h = m^2 ∨ h = m*(m+1)) := by
  obtain ⟨t,ht⟩ := target_exists hh
  rw [← full_iff ht]
  refine ⟨fun hu => ?_, unique_full ht⟩
  have hle : h ≤ t/2*((t+1)/2) := by
    rcases (show t = 2*(t/2) ∨ t = 2*(t/2)+1 by omega) with he | he
    · rw [show (t+1)/2 = t/2 by omega]
      have h₂ := ht.2.2
      rw [he] at h₂
      nlinarith
    · rw [show (t+1)/2 = t/2+1 by omega]
      have h₂ := ht.2.2
      rw [he] at h₂
      nlinarith
  by_contra hne
  obtain ⟨p,q,hp,hq,hbad⟩ := nonunique_partial ht (lt_of_le_of_ne hle hne)
  exact hbad (hu p q hp hq)

end DeepHoles
