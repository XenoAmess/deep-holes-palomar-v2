module

public import DeepHoles.Expansion

@[expose] public section

/-! An edge-connected polyomino has at most one more row and column
run in total than it has cells. -/
namespace DeepHoles
open Finset Expansion

private theorem left_insert (s : Shape) (x y : ℤ) :
    left (insert (x,y) s) = insert (x,y) (insert (x-1,y) (left s)) := by
  unfold left
  rw [image_insert, insert_union, union_insert]

private theorem left_insert_le (s : Shape) (x y : ℤ) :
    (left (insert (x,y) s)).card ≤ (left s).card + 2 := by
  rw [left_insert]
  have := card_insert_le (x,y) (insert (x-1,y) (left s))
  have := card_insert_le (x-1,y) (left s)
  omega

private theorem left_insert_neighbor {s : Shape} {x y a : ℤ}
    (ha : (a,y) ∈ s) (he : a+1 = x ∨ x+1 = a) :
    (left (insert (x,y) s)).card ≤ (left s).card + 1 := by
  rw [left_insert]
  rcases he with he|he
  · have h : (x-1,y) ∈ left s := mem_left.mpr (.inl (by rwa [show x-1 = a by omega]))
    rw [insert_eq_of_mem h]
    exact card_insert_le _ _
  · have h : (x,y) ∈ left s := mem_left.mpr (.inr (by rwa [he]))
    rw [insert_eq_of_mem (mem_insert_of_mem h)]
    exact card_insert_le _ _

/-- In the direction of the shared edge's normal, the two expansions
already overlap in at least one cell. -/
private theorem left_insert_edge {s : Shape} {p q : Cell} (hp : p ∈ s) (he : Edge p q) :
    (left (insert q s)).card + (left (Expansion.flip (insert q s))).card ≤
    (left s).card + (left (Expansion.flip s)).card + 3 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨x,y⟩ := q
  rw [show Expansion.flip (insert (x,y) s) = insert (y,x) (Expansion.flip s) by
    simp only [Expansion.flip, image_insert, Prod.swap_prod_mk]]
  simp only [Edge] at he
  rcases he with ⟨rfl,h⟩|⟨rfl,h⟩
  · have := left_insert_neighbor (mem_flip.mpr hp) h
    have := left_insert_le s a y
    omega
  · have := left_insert_neighbor hp h
    have := left_insert_le (Expansion.flip s) b x
    omega

/-- The total number of maximal horizontal and vertical runs is at most
the number of cells plus one. -/
theorem connected_run_bound {p : Shape} (hp : Poly p) :
    (left p \ p).card + (left (Expansion.flip p) \ Expansion.flip p).card ≤ p.card + 1 := by
  have grow (n : ℕ) (hn : n+1 ≤ p.card) :
      ∃ s : Shape, s ⊆ p ∧ s.card = n+1 ∧
        (left s).card + (left (Expansion.flip s)).card ≤ 3*s.card+1 := by
    induction n with
    | zero =>
      obtain ⟨⟨a,b⟩,ha⟩ := hp.1
      refine ⟨{(a,b)}, singleton_subset_iff.mpr ha, card_singleton _, ?_⟩
      have h := left_insert_le ∅ a b
      have h' := left_insert_le ∅ b a
      simp [Expansion.flip, left] at h h' ⊢
      omega
    | succ n ih =>
      obtain ⟨s,hs,hc,hb⟩ := ih (by omega)
      have cross : ∃ x ∈ s, ∃ y ∈ p, y ∉ s ∧ Edge x y := by
        by_contra h
        obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
        have hps : p ⊆ s := by
          intro z hz
          apply hp.2 (· ∈ s) ⟨a, hs ha, ha⟩ _ z hz
          intro x _ y hy hx he
          by_contra hys
          exact h ⟨x,hx,y,hy,hys,he⟩
        have := card_le_card hps
        omega
      obtain ⟨x,hx,y,hy,hys,he⟩ := cross
      refine ⟨insert y s, insert_subset hy hs, ?_, ?_⟩
      · rw [card_insert_of_notMem hys,hc]
      · rw [card_insert_of_notMem hys]
        have := left_insert_edge hx he
        omega
  have hpos := card_pos.mpr hp.1
  obtain ⟨s,hs,hc,hb⟩ := grow (p.card-1) (by omega)
  have he : s = p := eq_of_subset_of_card_le hs (by omega)
  rw [he, ← left_count, ← left_count (Expansion.flip p), flip_card] at hb
  omega

end DeepHoles
