module

public import DeepHoles.EllEven
public import DeepHoles.EllOdd
public import DeepHoles.EllLower
public import DeepHoles.EllRing
public import DeepHoles.SpectrumArithmetic
public import DeepHoles.SpectrumShapes

@[expose] public section

namespace DeepHoles

def EllPossible (n : ℕ) : Prop :=
  ∃ p s : Shape, Poly p ∧ Has p (capacity n) ∧ p.card = n ∧ Deep p s ∧ IsElbow s

theorem ell_at_area {n k t : ℕ} (hn : 0 < n) (hm : k+1 = capacity n) (ht : target (k+1) t) :
    EllPossible n ↔ n = cost (k+1) t + 4 ∨
      (n = cost (k+1) t + 2 ∧ k+1+2 ≤ places t) := by
  obtain ⟨ht2,fit,small⟩ := place_bounds ht
  constructor
  · rintro ⟨p,s,_,hh,rfl,hs,he⟩
    rw [← hm] at hh
    obtain ⟨c,r,_,_,hp,ha⟩ := ell_lower hh hs he
    have hsl := capacity_slack hn ht hm
    by_cases four : p.card = cost (k+1) t + 4
    · exact Or.inl four
    have hsum : c+r ≤ 2*t+1 := by unfold cost at *; omega
    have hu := places_upper hsum
    have h₁ := packing_sum (c:=c) (r:=r) ht (by split_ifs at hp <;> omega)
    have h₂ : k+1 < places t := by split_ifs at hp <;> omega
    have h₃ := partial_slack hn hm ht h₂
    obtain ⟨hc,hr⟩ := h₁.2 (by unfold cost at *; omega)
    rw [ite_eq_left ⟨hc,hr⟩] at hp
    unfold cost at *
    omega
  · intro h
    suffices ∃ (s : Shape) (c r : ℕ), GoodEll s k c r ∧ 3*k+6+c+r ≤ n by
      obtain ⟨s,c,r,hs,ha⟩ := this
      obtain ⟨p,hp,hh,hc,hd⟩ := ell_attain hs ha
      exact ⟨p,elbow,hp,hm ▸ hh,hc,hd,elbow_shape⟩
    rcases h with h|⟨h,d⟩
    · have eq : k+1 = places t := by
        by_contra hne
        have := partial_slack hn hm ht (show k+1 < places t by omega)
        omega
      obtain ⟨s,hs⟩ := ell_odd (show 1 ≤ t/2 by omega) (show 1 ≤ (t+1)/2 by omega)
      rw [show t/2*((t+1)/2)-1 = k by unfold places at eq; omega] at hs
      exact ⟨s,_,_,hs,by unfold cost at h; omega⟩
    · let q := places t - (k+1+2)
      obtain ⟨s,hs⟩ := ell_even (show 3 ≤ t/2 by omega) (show 3 ≤ (t+1)/2 by omega)
        (show q+3 ≤ t/2 by unfold q; omega)
      rw [show t/2*((t+1)/2)-3-q = k by unfold q; unfold places at *; omega] at hs
      exact ⟨s,_,_,hs,by unfold cost at h; omega⟩

/-- The complete list is existential for each shape separately. -/
theorem single_hole_spectrum {n k t : ℕ} (hn : 0 < n) (hm : k+1 = capacity n)
    (ht : target (k+1) t) :
    RectPossible n 1 1 ∧
    (RectPossible n 2 1 ↔ cost (k+1) t + 2 ≤ n ∨
      (n = cost (k+1) t + 1 ∧ k+1+1 ≤ places t)) ∧
    (RectPossible n 3 1 ↔ n = cost (k+1) t + 4 ∨
      (n = cost (k+1) t + 2 ∧ k+1+1 ≤ places t)) ∧
    (EllPossible n ↔ n = cost (k+1) t + 4 ∨
      (n = cost (k+1) t + 2 ∧ k+1+2 ≤ places t)) ∧
    (RectPossible n 2 2 ↔ n = cost (k+1) t + 4 ∨
      (n = cost (k+1) t + 2 ∧ k+1+3 ≤ places t)) := by
  refine ⟨unit_at_area hn hm,domino_at_area hm ht,bar_at_area hn hm ht,ell_at_area hn hm ht,?_⟩
  rw [rect_possible_iff hm (by decide) (by decide),box_cost_iff (by decide) (by decide)]
  exact box_four_iff hn hm ht

theorem spectrum_examples {h : ℕ} (lo : 13 ≤ h) (hi : h ≤ 16) :
    target h 8 ∧ capacity (3*h+19) = h ∧ cost h 8 + 2 = 3*h+19 ∧ places 8 = 16 := by
  have hn : 0 < 3*h+19 := by omega
  have ht : target h 8 := by unfold target; omega
  have a := capacity_spec hn ht
  refine ⟨ht,?_,by unfold cost; omega,by unfold places; decide⟩
  obtain ⟨t,ht'⟩ := target_exists (show 0 < h+1 by omega)
  have t8 : 8 ≤ t := by
    by_contra! he
    have := Nat.pow_le_pow_left (show t ≤ 7 by omega) 2
    have := ht'.2.2
    omega
  have b := capacity_spec hn ht'
  unfold cost at *
  omega

end DeepHoles
