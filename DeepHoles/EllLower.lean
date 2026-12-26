module

public import DeepHoles.EllPacking
public import DeepHoles.Maximizers
public import DeepHoles.Minimum

@[expose] public section

/-! Area lower bound with one distinguished L-shaped triomino hole. -/
namespace DeepHoles
open Finset

/-- Charge the two extra projection units of the elbow and pack one
representative of each other deep component away from its vertices. -/
theorem ell_lower {p T : Shape} {k : ℕ}
    (hp : Has p (k+1)) (ht : Deep p T) (he : IsElbow T) :
    ∃ c r : ℕ, 3 ≤ c ∧ 3 ≤ r ∧
      k + (if c%2=0 ∧ r%2=0 then 3 else if c%2=0 ∨ r%2=0 then 2 else 1) ≤
        c/2*(r/2) ∧ 3*k+6+c+r ≤ p.card := by
  obtain ⟨F,hF,hf⟩ := hp
  let G := insert T F
  have hm : T ∈ G := mem_insert_self _ _
  have hc : k+1 ≤ G.card := hF ▸ card_le_card (subset_insert T F)
  have hg : Witness p G := by
    intro t h
    rcases mem_insert.mp h with rfl|h
    · exact ht
    · exact hf t h
  have ho : Witness p (G.erase T) := fun _ h => hg _ (mem_of_mem_erase h)
  obtain ⟨s,hs,hn,hss⟩ := pick_cells ho
  have hk : k ≤ s.card := by rw [hn,card_erase_of_mem hm]; omega
  let V := verts (G.biUnion id)
  have hv : verts s ⊆ V := biUnion_subset_biUnion_of_subset_left box
    (hss.trans (biUnion_subset_biUnion_of_subset_left id (erase_subset T G)))
  have hr : verts T ⊆ V := biUnion_subset_biUnion_of_subset_left box
    (fun _ ha => mem_biUnion.mpr ⟨T, hm, ha⟩)
  have hd : Disjoint (verts s) (verts T) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨q,hq,hzq⟩ := mem_biUnion.mp hz
    obtain ⟨t,h,Gt⟩ := mem_biUnion.mp (hss hq)
    exact disjoint_left.mp (deep_disjoint (ho t h) ht (mem_erase.mp h).1)
      (mem_biUnion.mpr ⟨q,Gt,hzq⟩) hz'
  obtain ⟨cx,cy,cap⟩ := ell_packing hs hv ht.1 he hr hd
  refine ⟨(xs V).card,(ys V).card,cx,cy,(Nat.add_le_add_right hk _).trans cap,?_⟩
  have hcharge := single_le_sum (f := fun t => (xs t).card + (ys t).card - 2)
    (fun _ _ => Nat.zero_le _) hm
  rw [he.2.1,he.2.2] at hcharge
  have hi := projection_increment hg
  obtain ⟨t,H⟩ := target_exists (show 0 < G.card by omega)
  obtain ⟨_,_,_,hb,ha⟩ := witness_constraints H hg
  unfold V
  omega

end DeepHoles
