module

public import DeepHoles.Basic
public import DeepHoles.Inverse

@[expose] public section

/-! A four-cell deep hole in an extremal polyomino of area twelve. -/

namespace DeepHoles
open Finset

/-- Reading an edge path as a finite set gives a polyomino. -/
theorem chain_poly {x : Cell} {l : List Cell}
    (h : (x :: l).IsChain Edge) : Poly (x :: l).toFinset := by
  induction l generalizing x with
  | nil =>
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    refine ⟨singleton_nonempty x, ?_⟩
    rintro A ⟨u, hu, ha⟩ _ v hv
    rwa [mem_singleton.mp hv, ← mem_singleton.mp hu]
  | cons y l ih =>
    obtain ⟨e, tail⟩ := List.isChain_cons_cons.mp h
    have old := ih tail
    have hy : y ∈ (y :: l).toFinset := by simp
    rw [List.toFinset_cons]
    refine ⟨insert_nonempty _ _, ?_⟩
    rintro A ⟨a, ha, hA⟩ step
    have start : ∃ u ∈ (y :: l).toFinset, A u := by
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨y, hy, step _ (mem_insert_self _ _) _ (mem_insert_of_mem hy) hA e⟩
      · exact ⟨a, ha, hA⟩
    have all := old.2 A start (fun u hu v hv =>
      step u (mem_insert_of_mem hu) v (mem_insert_of_mem hv))
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact step y (mem_insert_of_mem hy) _ (mem_insert_self _ _) (all y hy)
        (by unfold Edge at e ⊢; omega)
    · exact all b hb

private def frame : Shape := ([(0,0), (1,0), (2,0), (3,0), (3,1), (3,2),
  (3,3), (2,3), (1,3), (0,3), (0,2), (0,1)] : List Cell).toFinset

private def center : Shape := ([(1,1), (2,1), (2,2), (1,2)] : List Cell).toFinset

/-- The twelve boundary cells of the four-by-four square surround one deep
two-by-two hole, attaining the maximum deep-hole count for area twelve. -/
theorem four_example :
    ∃ p s : Shape, Poly p ∧ p.card = 12 ∧ Deep p s ∧ s.card = 4 ∧ capacity 12 = 1 := by
  refine ⟨frame, center, ?_, by decide, ⟨?_, by decide, ?_⟩, by decide, ?_⟩
  · unfold frame
    apply chain_poly
    unfold Edge
    decide
  · unfold center
    apply chain_poly
    unfold Edge
    decide
  · have inner : ∀ x ∈ center, 1 ≤ x.1 ∧ x.1 ≤ 2 ∧ 1 ≤ x.2 ∧ x.2 ≤ 2 := by decide
    have cover : ∀ a ∈ Icc (0 : ℤ) 3, ∀ b ∈ Icc (0 : ℤ) 3,
        (a,b) ∈ center ∨ (a,b) ∈ frame := by decide
    rintro x hx ⟨a,b⟩ near
    have := inner x hx
    unfold Near at near
    exact cover a (mem_Icc.mpr (by omega)) b (mem_Icc.mpr (by omega))
  · have h₁ : 1 ≤ capacity 12 := (capacity_spec_sq (by decide)).mpr (by decide)
    have h₂ : ¬ 2 ≤ capacity 12 := mt (capacity_spec_sq (by decide)).mp (by decide)
    omega

end DeepHoles
