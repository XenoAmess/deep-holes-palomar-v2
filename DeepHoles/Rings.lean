module

public import DeepHoles.BoxRing
public import DeepHoles.EllShell

@[expose] public section

/-! Reconstruction from the rings around a separated family of holes. -/
namespace DeepHoles
open Finset

variable {F : Finset Shape}

/-- The forced occupied cells are exactly the union of the individual rings. -/
theorem SeparatedFamily.shell_union (hf : SeparatedFamily F) :
    shell (F.biUnion id) = F.biUnion shell := by
  ext z
  constructor
  · intro hz
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hz
    obtain ⟨x,hx,hnear⟩ := mem_dil_verts.mp hd
    obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨t,ht,mem_sdiff.mpr ⟨mem_dil_verts.mpr ⟨x,hxt,hnear⟩,
      fun hzt => hn (mem_biUnion.mpr ⟨t,ht,hzt⟩)⟩⟩
  · intro hz
    obtain ⟨t,ht,hzt⟩ := mem_biUnion.mp hz
    exact shell_subset (hf.forced_witness t ht) hzt

/-- From a cell outside the dilation, at least one horizontal ray stays outside. -/
theorem outside_dil_ray {V : Shape} (hr : RowIntervals V) (hv : Connected Near V)
    {x y : ℤ} (hz : (x,y) ∉ dil V) :
    (∀ n : ℕ, (x+n,y) ∉ dil V) ∨ (∀ n : ℕ, (x-n,y) ∉ dil V) := by
  by_cases h : ∃ n : ℕ, (x+n,y) ∈ dil V
  · obtain ⟨n,hn⟩ := h
    exact .inr fun m hm => hz (dil_rows hr hv y _ _ x hm hn (by omega) (by omega))
  · exact .inl fun n hn => h ⟨n,hn⟩

/-- King connectivity joins the rings. Interval rows exclude every additional
finite component of the complement, even one that would fail the depth condition. -/
theorem rings_exact (hf : SeparatedFamily F) (hn : F.Nonempty)
    (hp : ∀ t ∈ F, Poly (shell t)) (hr : RowIntervals (verts (F.biUnion id)))
    (hv : Connected Near (verts (F.biUnion id))) :
    Poly (shell (F.biUnion id)) ∧
    (∀ t, Ordinary (shell (F.biUnion id)) t ↔ t ∈ F) ∧
    (∀ t, Deep (shell (F.biUnion id)) t ↔ t ∈ F) := by
  have hw : Witness (shell (F.biUnion id)) F := hf.forced_witness
  have mem {t : Shape} (ht : Ordinary (shell (F.biUnion id)) t) : t ∈ F := by
    have sub := ht.subset_of_rows sdiff_subset (dil_rows hr hv)
    obtain ⟨z,hz⟩ := ht.1.1
    have hH : z ∈ F.biUnion id := by
      by_contra he
      exact disjoint_left.mp ht.2.1 hz (mem_sdiff.mpr ⟨sub hz,he⟩)
    obtain ⟨u,hu,hzu⟩ := mem_biUnion.mp hH
    have same : (↑t : Set Cell) = ↑u :=
      ((ordinary_iff_gridComponent.mp ht).at_mem hz).trans
        ((ordinary_iff_gridComponent.mp (hw u hu).ordinary).at_mem hzu).symm
    rwa [show t = u from Finset.coe_injective same]
  exact ⟨poly_shells hf hn hp hv, fun t => ⟨mem,fun ht => (hw t ht).ordinary⟩,
    fun t => ⟨fun ht => mem ht.ordinary,hw t⟩⟩

/-- The construction works for any mixture of rectangles and L triominoes,
in arbitrary orientations and with any positive rectangle dimensions. -/
theorem mixed_rings_exact (hf : SeparatedFamily F) (hn : F.Nonempty)
    (hs : ∀ t ∈ F, (∃ (x y : ℤ) (u w : ℕ), t = rectAt x y u w) ∨ IsElbow t)
    (hr : RowIntervals (verts (F.biUnion id))) (hv : Connected Near (verts (F.biUnion id))) :
    Poly (shell (F.biUnion id)) ∧
    (∀ t, Ordinary (shell (F.biUnion id)) t ↔ t ∈ F) ∧
    (∀ t, Deep (shell (F.biUnion id)) t ↔ t ∈ F) := by
  refine rings_exact hf hn ?_ hr hv
  intro t ht
  have hp := hf.1 t ht
  rcases hs t ht with ⟨x,y,u,w,rfl⟩ | he
  · have h := card_pos.mpr hp.1
    rw [card_rectAt] at h
    exact shell_rect_poly (Nat.pos_of_mul_pos_right h) (Nat.pos_of_mul_pos_left h)
  · exact elbow_shell hp he

end DeepHoles
