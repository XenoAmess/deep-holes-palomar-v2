module

public import DeepHoles.Connectivity
public import DeepHoles.Escape

@[expose] public section

/-! Eastward extension preserves both finite empty components and their depth. -/

namespace DeepHoles
open Finset

/-- An ordinary hole is strictly left of the rightmost occupied column. -/
private theorem hole_left {p v : Shape} {k : ℤ} (h : Ordinary p v)
    (bound : ∀ u ∈ p, u.1 ≤ k) : ∀ a ∈ v, a.1 < k := by
  obtain ⟨u, hu, hmax⟩ := v.exists_max_image Prod.fst h.1.1
  have east : (u.1+1, u.2) ∈ p := by
    refine (h.2.2 u hu (u.1+1,u.2) (.inr ⟨rfl, .inl rfl⟩)).resolve_left ?_
    intro he
    have hle : u.1 + 1 ≤ u.1 := hmax _ he
    omega
  have hle : u.1 + 1 ≤ k := bound _ east
  intro a ha
  have := hmax a ha
  omega

/-- Any finite hole next to the extra cell would have to contain
its western neighbor, which was already occupied. -/
private theorem ordinary_extend {p : Shape} {y : Cell} (hy : y ∈ p)
    (bound : ∀ u ∈ p, u.1 ≤ y.1) (v : Shape) :
    Ordinary (insert (y.1+1,y.2) p) v ↔ Ordinary p v := by
  let x : Cell := (y.1+1, y.2)
  change Ordinary (insert x p) v ↔ Ordinary p v
  constructor
  · intro h
    have right : ∀ u ∈ insert x p, u.1 ≤ x.1 := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact le_rfl
      · exact le_trans (bound u hu) (Int.le_add_one le_rfl)
    refine ⟨h.1, disjoint_left.mpr (fun _ ha hb =>
      disjoint_left.mp h.2.1 ha (mem_insert_of_mem hb)), ?_⟩
    intro a ha b e
    refine (h.2.2 a ha b e).imp_right ?_
    intro hb
    rcases mem_insert.mp hb with rfl | hb
    · have hlt : a.1 < y.1+1 := hole_left h right a ha
      have heq : a = y := by
        simp only [x, Edge] at e
        rw [Prod.ext_iff]
        omega
      exact False.elim (disjoint_left.mp h.2.1 ha (mem_insert_of_mem (heq.symm ▸ hy)))
    · exact hb
  · intro h
    refine ⟨h.1, disjoint_left.mpr ?_, fun a ha b e =>
      (h.2.2 a ha b e).imp_right mem_insert_of_mem⟩
    intro a ha hb
    rcases mem_insert.mp hb with rfl | hb
    · have hlt : y.1+1 < y.1 := hole_left h bound _ ha
      omega
    · exact disjoint_left.mp h.2.1 ha hb

/-- The new cell is beyond even the corner neighborhood of the old holes. -/
private theorem deep_extend {p : Shape} {y : Cell} (hy : y ∈ p)
    (bound : ∀ u ∈ p, u.1 ≤ y.1) (v : Shape) :
    Deep (insert (y.1+1,y.2) p) v ↔ Deep p v := by
  constructor
  · intro h
    have old := (ordinary_extend hy bound v).mp h.ordinary
    refine ⟨h.1, old.2.1, ?_⟩
    intro a ha b near
    refine (h.2.2 a ha b near).imp_right ?_
    intro hb
    rcases mem_insert.mp hb with rfl | hb
    · have hlt := hole_left old bound a ha
      have hle : y.1+1 ≤ a.1+1 := near.2.1
      omega
    · exact hb
  · intro h
    have new := (ordinary_extend hy bound v).mpr h.ordinary
    exact ⟨h.1, new.2.1, fun a ha b near =>
      (h.2.2 a ha b near).imp_right mem_insert_of_mem⟩

private theorem poly_extend {p : Shape} {y : Cell} (hp : Poly p) (hy : y ∈ p) :
    Poly (insert (y.1+1,y.2) p) := by
  let x : Cell := (y.1+1, y.2)
  let q : Shape := insert x p
  have start : y ∈ gridComponent q y := mem_gridComponent (mem_insert_of_mem hy)
  have old := hp.2 (· ∈ gridComponent q y) ⟨y, hy, start⟩
    (fun _ _ _ hb h e => gridComponent_step h (mem_insert_of_mem hb) e)
  have allq : ∀ u ∈ q, u ∈ gridComponent q y := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact gridComponent_step start (mem_insert_self _ _) (.inr ⟨rfl, .inl rfl⟩)
    · exact old u hu
  exact (poly_iff_paths q).mpr ⟨insert_nonempty _ _, fun u hu v hv =>
    gridComponent_trans (gridComponent_symm (allq u hu)) (allq v hv)⟩

/-- Extension to every larger area without changing the ordinary or deep holes. -/
theorem pad_exact {p : Shape} {n : ℕ} (hp : Poly p) (hn : p.card ≤ n) :
    ∃ q : Shape, Poly q ∧ q.card = n ∧ (∀ v, Ordinary q v ↔ Ordinary p v) ∧
      (∀ v, Deep q v ↔ Deep p v) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨p, hp, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | succ n _ ih =>
    obtain ⟨q, hq, card, ho, hd⟩ := ih
    obtain ⟨y, hy, bound⟩ := q.exists_max_image Prod.fst hq.1
    have fresh : (y.1+1,y.2) ∉ q := by
      intro h
      have hle : y.1+1 ≤ y.1 := bound _ h
      omega
    exact ⟨_, poly_extend hq hy, by rw [card_insert_of_notMem fresh, card],
      fun v => (ordinary_extend hy bound v).trans (ho v),
      fun v => (deep_extend hy bound v).trans (hd v)⟩

end DeepHoles
