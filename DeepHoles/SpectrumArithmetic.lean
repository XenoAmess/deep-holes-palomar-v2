module

public import DeepHoles.BoxConsequences

@[expose] public section

namespace DeepHoles
open Finset

variable {n k t : ℕ}

/-- The number of places in the most balanced array of half-spans. -/
def places (t : ℕ) := t/2*((t+1)/2)

theorem place_bounds (ht : target (k+1) t) :
    2 ≤ t ∧ k+1 ≤ places t ∧ places t < k+1+t/2 := by
  have ht2 : 2 ≤ t := by
    by_contra! he
    have := Nat.pow_le_pow_left (show t ≤ 1 by omega) 2
    have := ht.2.2
    omega
  obtain ⟨h₁,h₂⟩ := balanced_slots t
  have hh := ht.2.2
  have hl := ht.2.1
  have := (balanced_slots (t-1)).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t), show (t-1)/2 = (t+1)/2-1 by omega,
      Nat.sub_mul, one_mul, mul_comm ((t+1)/2)] at this
  unfold places
  omega

theorem places_upper {c r : ℕ} (h : c+r ≤ 2*t+1) : c/2*(r/2) ≤ places t := by
  have ham : 4*(c/2*(r/2)) ≤ (c/2+r/2)^2 := by
    generalize c/2 = a
    generalize r/2 = b
    nlinarith only [sq_nonneg ((a:ℤ)-b)]
  have := Nat.pow_le_pow_left (show c/2+r/2 ≤ t by omega) 2
  have := (balanced_slots t).2
  unfold places
  omega

def RectPossible (n u w : ℕ) : Prop :=
  ∃ (p : Shape) (x y : ℤ), Poly p ∧ Has p (capacity n) ∧ p.card = n ∧ Deep p (rectAt x y u w)

theorem rect_possible_iff {u w : ℕ} (hm : k+1 = capacity n) (hu : 0 < u) (hw : 0 < w) :
    RectPossible n u w ↔ boxCost k u w ≤ n := by
  unfold RectPossible
  rw [← hm]
  constructor
  · rintro ⟨p,x,y,hp,hh,hc,hd⟩
    exact (rectangle_area_iff hu hw).mp ⟨p,hp,⟨hh,_,hd,x,y,Subset.rfl⟩,hc⟩
  · intro h
    obtain ⟨p,hp,⟨hh,_,x,y,_,_,_,he⟩,hc⟩ := (pure_rectangle_iff hu hw).mpr h
    exact ⟨p,x,y,hp,hh,hc,(he _).mpr (Or.inl rfl)⟩

theorem rect_rotate {u w : ℕ} (hm : k+1 = capacity n) (hu : 0 < u) (hw : 0 < w) :
    RectPossible n u w ↔ RectPossible n w u := by
  rw [rect_possible_iff hm hu hw, rect_possible_iff hm hw hu, box_cost_iff hu hw, box_cost_iff hw hu]
  constructor <;> rintro ⟨c,r,hc,hr,hp,ha⟩ <;> refine ⟨r,c,hr,hc,?_,by omega⟩ <;>
    rwa [mul_comm (reserve r _),mul_comm (r/2)]

theorem unit_at_area (hn : 0 < n) (hm : k+1 = capacity n) :
    RectPossible n 1 1 := by
  rw [rect_possible_iff hm (by decide) (by decide), box_unit, show g (k+1) = cost (k+1) ⌈2 * Real.sqrt (k+1 : ℕ)⌉₊ from rfl, ← capacity_spec_ceil hn]
  omega

theorem domino_at_area (hm : k+1 = capacity n) (ht : target (k+1) t) :
    RectPossible n 2 1 ↔ cost (k+1) t + 2 ≤ n ∨
      (n = cost (k+1) t + 1 ∧ k+1+1 ≤ places t) := by
  obtain ⟨ht2,fit,small⟩ := place_bounds ht
  rw [rect_possible_iff hm (by decide) (by decide), box_cost_iff (by decide) (by decide)]
  unfold cost
  constructor
  · rintro ⟨c,r,hc,hr,hp,ha⟩
    rw [show reserve r (1+1) = 1 by unfold reserve; omega, mul_one] at hp
    have := packing_sum (c:=c) (r:=r) ht (by unfold reserve at hp; omega)
    by_cases h : c+r=2*t
    · have := (this.2 h).1
      have := places_upper (t:=t) (c:=c) (r:=r) (by omega)
      unfold reserve at hp
      omega
    omega
  · unfold places at *
    rintro (h|⟨h,d⟩)
    · refine ⟨2*(t/2)+1,2*((t+1)/2),by omega,by omega,?_,by omega⟩
      rw [show reserve (2*(t/2)+1) (2+1) = 1 by unfold reserve; omega,
          show reserve (2*((t+1)/2)) (1+1) = 1 by unfold reserve; omega,
          show (2*(t/2)+1)/2 = t/2 by omega,show (2*((t+1)/2))/2 = (t+1)/2 by omega]
      omega
    · refine ⟨2*((t+1)/2),2*(t/2),by omega,by omega,?_,by omega⟩
      rw [show reserve (2*((t+1)/2)) (2+1) = 2 by unfold reserve; omega,
          show reserve (2*(t/2)) (1+1) = 1 by unfold reserve; omega,
          show (2*(t/2))/2 = t/2 by omega,show (2*((t+1)/2))/2 = (t+1)/2 by omega,
          mul_comm ((t+1)/2)]
      omega

theorem bar_at_area (hn : 0 < n) (hm : k+1 = capacity n) (ht : target (k+1) t) :
    RectPossible n 3 1 ↔ n = cost (k+1) t + 4 ∨
      (n = cost (k+1) t + 2 ∧ k+1+1 ≤ places t) := by
  obtain ⟨ht2,fit,small⟩ := place_bounds ht
  rw [rect_possible_iff hm (by decide) (by decide), box_cost_iff (by decide) (by decide)]
  constructor
  · rintro ⟨c,r,hc,hr,hp,ha⟩
    rw [show reserve r (1+1) = 1 by unfold reserve; omega, mul_one,
        show reserve c (3+1) = 2 by unfold reserve; omega] at hp
    have := (packing_sum (c:=c) (r:=r) ht (by omega)).1
    have hs := capacity_slack hn ht hm
    by_cases he : n = cost (k+1) t + 4
    · exact Or.inl he
    have h := places_upper (c:=c) (r:=r) (t:=t) (by unfold cost at *; omega)
    have small' := partial_slack hn hm ht (by unfold places at h; omega)
    unfold cost at *
    omega
  · unfold cost places at *
    rintro (h|⟨h,d⟩)
    · refine ⟨2*((t+1)/2+1),2*(t/2),by omega,by omega,?_,by omega⟩
      rw [show reserve (2*((t+1)/2+1)) (3+1) = 2 by unfold reserve; omega,
          show reserve (2*(t/2)) (1+1) = 1 by unfold reserve; omega,
          show (2*(t/2))/2 = t/2 by omega,show (2*((t+1)/2+1))/2 = (t+1)/2+1 by omega,
          mul_comm ((t+1)/2+1),Nat.mul_add,Nat.mul_one]
      omega
    · refine ⟨2*((t+1)/2),2*(t/2),by omega,by omega,?_,by omega⟩
      rw [show reserve (2*((t+1)/2)) (3+1) = 2 by unfold reserve; omega,
          show reserve (2*(t/2)) (1+1) = 1 by unfold reserve; omega,
          show (2*(t/2))/2 = t/2 by omega,show (2*((t+1)/2))/2 = (t+1)/2 by omega,
          mul_comm ((t+1)/2)]
      omega

end DeepHoles
