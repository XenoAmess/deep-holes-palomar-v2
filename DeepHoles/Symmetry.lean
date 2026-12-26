module

public import DeepHoles.Basic

@[expose] public section

/-!
Separated centres can be recovered uniquely from their vertex set.
A rectangle of even side lengths forces the regular array, and congruence
of its vertex rectangle determines congruence of the punctured shape.
-/
namespace DeepHoles
open Finset

private theorem box_bounds (x y : Cell) :
    y ∈ box x ↔ x.1 ≤ y.1 ∧ y.1 ≤ x.1 + 1 ∧ x.2 ≤ y.2 ∧ y.2 ≤ x.2 + 1 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp only [box, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

private theorem back_box (x y : Cell) : y ∈ back x ↔ x ∈ box y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp only [back, mem_insert, mem_singleton, Prod.mk.injEq, box_bounds]
  omega

private theorem descend_center {s u : Shape} {x : Cell}
    (hs : separated s) (hv : verts s = verts u) (hx : x ∈ s \ u) :
    ∃ y ∈ u \ s, y.1 + y.2 < x.1 + x.2 := by
  obtain ⟨hxs, hxu⟩ := mem_sdiff.mp hx
  have hxv : x ∈ verts s := mem_biUnion.mpr ⟨x, hxs, by simp [box]⟩
  rw [hv] at hxv
  obtain ⟨y, hyu, hyx⟩ := mem_biUnion.mp hxv
  rw [box_bounds] at hyx
  have hne : x ≠ y := by rintro rfl; contradiction
  have hys : y ∉ s := fun hys => hne (hs x hxs y hys (by unfold Near; omega))
  refine ⟨y, mem_sdiff.mpr ⟨hyu,hys⟩, ?_⟩
  by_contra! h
  exact hne (Prod.ext (by omega) (by omega))

/-- A least coordinate sum in the symmetric difference cannot be covered
by the other tiling without a smaller discrepancy. -/
theorem separated_verts_injective {s u : Shape} (hs : separated s) (hu : separated u)
    (hv : verts s = verts u) : s = u := by
  by_contra hne
  have hn : ((s \ u) ∪ (u \ s)).Nonempty := by
    by_contra hempty
    apply hne
    ext x
    exact ⟨fun h => by
      by_contra h'
      exact hempty ⟨x, mem_union.mpr (.inl (mem_sdiff.mpr ⟨h,h'⟩))⟩,
      fun h => by
      by_contra h'
      exact hempty ⟨x, mem_union.mpr (.inr (mem_sdiff.mpr ⟨h,h'⟩))⟩⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image _ (fun x : Cell => x.1 + x.2) hn
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨y,hy,hlt⟩ := descend_center hs hv hx
    exact hlt.not_ge (hmin y (mem_union.mpr (.inr hy)))
  · obtain ⟨y,hy,hlt⟩ := descend_center hu hv.symm hx
    exact hlt.not_ge (hmin y (mem_union.mpr (.inl hy)))

/-- Lower left corners of the regular array based at (a,b). -/
def rectangleCenters (a b : ℤ) (w h : ℕ) : Shape :=
  (Icc a (a + 2 * w - 1) ×ˢ Icc b (b + 2 * h - 1)).filter
    (fun x => (x.1 - a) % 2 = 0 ∧ (x.2 - b) % 2 = 0)

private theorem mem_rectangleCenters {a b : ℤ} {w h : ℕ} {x : Cell} :
    x ∈ rectangleCenters a b w h ↔
      ((a ≤ x.1 ∧ x.1 ≤ a + 2 * w - 1) ∧ (b ≤ x.2 ∧ x.2 ≤ b + 2 * h - 1)) ∧
        (x.1 - a) % 2 = 0 ∧ (x.2 - b) % 2 = 0 := by
  simp only [rectangleCenters, mem_filter, mem_product, mem_Icc]

theorem rectangleCenters_separated (a b : ℤ) (w h : ℕ) :
    separated (rectangleCenters a b w h) := by
  intro x hx y hy hn
  rw [mem_rectangleCenters] at hx hy
  unfold Near at hn
  exact Prod.ext (by omega) (by omega)

theorem rectangleCenters_verts (a b : ℤ) (w h : ℕ) :
    verts (rectangleCenters a b w h) =
      Icc a (a + 2 * w - 1) ×ˢ Icc b (b + 2 * h - 1) := by
  ext x
  simp only [verts, mem_biUnion, mem_rectangleCenters, box_bounds, mem_product, mem_Icc]
  constructor
  · rintro ⟨y, hy, hx⟩
    omega
  · intro hx
    refine ⟨(x.1 - (x.1 - a) % 2, x.2 - (x.2 - b) % 2), ?_⟩
    dsimp
    omega

/-- All separated arrays tiling an even rectangle are regular, also for zero sides. -/
theorem centers_of_rectangle {s : Shape} (hs : separated s) {a b : ℤ} {w h : ℕ}
    (hv : verts s = Icc a (a + 2 * w - 1) ×ˢ Icc b (b + 2 * h - 1)) :
    s = rectangleCenters a b w h :=
  separated_verts_injective hs (rectangleCenters_separated a b w h)
    (hv.trans (rectangleCenters_verts a b w h).symm)

/-- A signed permutation of the two axes followed by a lattice translation. -/
structure LatticeMotion where
  swapAxes : Bool
  flipX : Bool
  flipY : Bool
  shift : Cell

def LatticeMotion.act (m : LatticeMotion) (x : Cell) : Cell :=
  let y := if m.swapAxes then (x.2, x.1) else x
  ((if m.flipX then -y.1 else y.1) + m.shift.1,
   (if m.flipY then -y.2 else y.2) + m.shift.2)

/-- Congruence of occupied cells with translations, rotations and reflections. -/
def Congruent (p q : Shape) : Prop :=
  ∃ m : LatticeMotion, ∀ x : Cell, x ∈ p ↔ m.act x ∈ q

theorem LatticeMotion.bijective (m : LatticeMotion) : Function.Bijective m.act := by
  constructor
  · intro x y he
    rcases m with ⟨s,u,v,d⟩
    cases s <;> cases u <;> cases v <;> simp [act] at he <;>
      exact Prod.ext (by omega) (by omega)
  · intro y
    let x := (if m.flipX then -(y.1 - m.shift.1) else y.1 - m.shift.1,
              if m.flipY then -(y.2 - m.shift.2) else y.2 - m.shift.2)
    refine ⟨if m.swapAxes then (x.2,x.1) else x, ?_⟩
    dsimp [act, x]
    cases m.swapAxes <;> cases m.flipX <;> cases m.flipY <;>
      apply Prod.ext <;> simp

/-- In the inverse map the two sign bits must follow the permuted coordinates. -/
def LatticeMotion.inverse (m : LatticeMotion) : LatticeMotion :=
  let tx := if m.flipX then m.shift.1 else -m.shift.1
  let ty := if m.flipY then m.shift.2 else -m.shift.2
  if m.swapAxes then ⟨true, m.flipY, m.flipX, (ty, tx)⟩
  else ⟨false, m.flipX, m.flipY, (tx, ty)⟩

theorem LatticeMotion.act_inverse (m : LatticeMotion) (x : Cell) :
    m.act (m.inverse.act x) = x := by
  rcases m with ⟨s,u,v,d⟩
  cases s <;> cases u <;> cases v <;> apply Prod.ext <;> simp [inverse, act]

/-- Composition in function order, applying n before m. -/
def LatticeMotion.comp (m n : LatticeMotion) : LatticeMotion :=
  ⟨m.swapAxes.xor n.swapAxes, m.flipX.xor (if m.swapAxes then n.flipY else n.flipX),
    m.flipY.xor (if m.swapAxes then n.flipX else n.flipY), m.act n.shift⟩

private theorem affine_sign_comp (s t : Bool) (x b c : ℤ) :
    (if s.xor t then -x else x) + ((if s then -b else b) + c) =
    (if s then -((if t then -x else x) + b) else (if t then -x else x) + b) + c := by
  cases s <;> cases t <;> simp <;> omega

theorem LatticeMotion.comp_act (m n : LatticeMotion) (x : Cell) :
    (m.comp n).act x = m.act (n.act x) := by
  rcases m with ⟨s,u,v,d⟩
  rcases n with ⟨t,a,b,e⟩
  cases s <;> cases t <;> apply Prod.ext <;>
    dsimp [comp, act] <;> exact affine_sign_comp _ _ _ _ _

theorem Congruent.refl (p : Shape) : Congruent p p := by
  refine ⟨⟨false, false, false, (0,0)⟩, ?_⟩
  simp [LatticeMotion.act]

theorem Congruent.symm {p q : Shape} (h : Congruent p q) : Congruent q p := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m.inverse, fun x => ?_⟩
  rw [hm, m.act_inverse]

theorem Congruent.trans {p q r : Shape} (h : Congruent p q) (h' : Congruent q r) :
    Congruent p r := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨m.comp n, fun x => ?_⟩
  rw [m.comp_act, ← hm, ← hn]

theorem congruent_equivalence : Equivalence Congruent :=
  ⟨Congruent.refl, Congruent.symm, Congruent.trans⟩

/-- Squared Euclidean distance on the integer lattice. -/
def sqDist (x y : Cell) : ℤ := (x.1 - y.1)^2 + (x.2 - y.2)^2

theorem LatticeMotion.sqDist_act (m : LatticeMotion) (x y : Cell) :
    sqDist (m.act x) (m.act y) = sqDist x y := by
  rcases m with ⟨s,u,v,d⟩
  cases s <;> cases u <;> cases v <;> simp [sqDist, act] <;> ring

private lemma unit_axis (x y : ℤ) (h : x^2 + y^2 = 1) :
    ((x = 1 ∨ x = -1) ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) := by
  have hx : x = 1 ∨ x = -1 ∨ x = 0 := by
    have hu : x ≤ 1 := by by_contra! h'; nlinarith [sq_nonneg y]
    have hl : -1 ≤ x := by by_contra! h'; nlinarith [sq_nonneg y]
    omega
  rcases hx with rfl | rfl | rfl
  · exact .inl ⟨.inl rfl, by nlinarith⟩
  · exact .inl ⟨.inr rfl, by nlinarith⟩
  · right
    refine ⟨rfl, ?_⟩
    have heq : (y - 1) * (y + 1) = 0 := by linarith
    rcases mul_eq_zero.mp heq with heq | heq <;> omega

private lemma undo_sign {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ b : Bool, ∀ z d t : ℤ, (z - d) * s = t → (if b then -t else t) + d = z := by
  rcases hs with rfl | rfl
  · exact ⟨false, by simp⟩
  · refine ⟨true, ?_⟩
    simp

/-- The images of the origin and the two unit vectors determine every
distance-preserving lattice map, without assuming surjectivity. -/
theorem latticeMotion_of_sqDist {f : Cell → Cell}
    (hf : ∀ x y, sqDist (f x) (f y) = sqDist x y) :
    ∃ m : LatticeMotion, m.act = f := by
  let d := f (0,0)
  let u := f (1,0)
  let v := f (0,1)
  have dot (x y : Cell) :
      ((f x).1 - d.1) * ((f y).1 - d.1) + ((f x).2 - d.2) * ((f y).2 - d.2) =
        x.1 * y.1 + x.2 * y.2 := by
    have hxy := hf x y
    have hx := hf x (0,0)
    have hy := hf y (0,0)
    dsimp [sqDist, d] at hxy hx hy ⊢
    linarith
  have hu : (u.1 - d.1)^2 + (u.2 - d.2)^2 = 1 :=
    by simpa [sqDist, d, u] using hf (1,0) (0,0)
  have hv : (v.1 - d.1)^2 + (v.2 - d.2)^2 = 1 :=
    by simpa [sqDist, d, v] using hf (0,1) (0,0)
  have horth : (u.1 - d.1)*(v.1 - d.1) + (u.2 - d.2)*(v.2 - d.2) = 0 :=
    by simpa [u,v] using dot (1,0) (0,1)
  rcases unit_axis _ _ hu with ⟨hu₁,hu₂⟩ | ⟨hu₁,hu₂⟩ <;>
    rcases unit_axis _ _ hv with ⟨hv₁,hv₂⟩ | ⟨hv₁,hv₂⟩
  · rcases hu₁ with hu₁ | hu₁ <;> rcases hv₁ with hv₁ | hv₁ <;>
      simp [hu₁,hu₂,hv₁,hv₂] at horth
  · obtain ⟨b,hb⟩ := undo_sign hu₁
    obtain ⟨c,hc⟩ := undo_sign hv₂
    refine ⟨⟨false,b,c,d⟩, ?_⟩
    funext x
    apply Prod.ext
    · apply hb
      simpa [hu₂, u] using dot x (1,0)
    · apply hc
      simpa [hv₁, v] using dot x (0,1)
  · obtain ⟨b,hb⟩ := undo_sign hv₁
    obtain ⟨c,hc⟩ := undo_sign hu₂
    refine ⟨⟨true,b,c,d⟩, ?_⟩
    funext x
    apply Prod.ext
    · apply hb
      simpa [hv₂, v] using dot x (0,1)
    · apply hc
      simpa [hu₁, u] using dot x (1,0)
  · rcases hu₂ with hu₂ | hu₂ <;> rcases hv₂ with hv₂ | hv₂ <;>
      simp [hu₁,hu₂,hv₁,hv₂] at horth

theorem congruent_iff_sqDist (p q : Shape) :
    Congruent p q ↔ ∃ f : Cell → Cell, (∀ x y, sqDist (f x) (f y) = sqDist x y) ∧
      ∀ x, x ∈ p ↔ f x ∈ q := by
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m.act,m.sqDist_act,hm⟩
  · rintro ⟨f,hf,hpq⟩
    obtain ⟨m,rfl⟩ := latticeMotion_of_sqDist hf
    exact ⟨m,hpq⟩

theorem LatticeMotion.near_iff (m : LatticeMotion) (x y : Cell) :
    Near (m.act x) (m.act y) ↔ Near x y := by
  rcases m with ⟨s,u,v,d⟩
  cases s <;> cases u <;> cases v <;> simp [act, Near] <;> omega

theorem LatticeMotion.parity_iff (m : LatticeMotion) (x y : Cell) :
    ((m.act x).1 % 2 = (m.act y).1 % 2 ∧ (m.act x).2 % 2 = (m.act y).2 % 2) ↔
      (x.1 % 2 = y.1 % 2 ∧ x.2 % 2 = y.2 % 2) := by
  rcases m with ⟨s,u,v,d⟩
  cases s <;> cases u <;> cases v <;> simp [act] <;> omega

private theorem isolated_iff (p : Shape) (x : Cell) :
    Deep p {x} ↔ x ∉ p ∧ ∀ y, Near x y → y = x ∨ y ∈ p := by
  have hp : Poly {x} := by
    refine ⟨singleton_nonempty _, ?_⟩
    intro A hn _
    simp only [mem_singleton, exists_eq_left] at hn
    simpa
  simp [Deep, hp]

theorem LatticeMotion.deep_singleton_iff {p q : Shape} {m : LatticeMotion}
    (hm : ∀ x, x ∈ p ↔ m.act x ∈ q) (x : Cell) :
    Deep p {x} ↔ Deep q {m.act x} := by
  rw [isolated_iff, isolated_iff, hm x]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h y hy
    obtain ⟨z,rfl⟩ := m.bijective.2 y
    rw [m.bijective.1.eq_iff, ← hm]
    exact h z ((m.near_iff _ _).mp hy)
  · intro h y hy
    rw [← m.bijective.1.eq_iff, hm y]
    exact h _ ((m.near_iff _ _).mpr hy)

/-- The set of singleton deep holes is determined by the occupied shape.
Having only one residue class modulo two is an isometry invariant. -/
theorem congr_centers {p q s u : Shape} (hc : Congruent p q)
    (hs : ∀ x : Cell, x ∈ s ↔ Deep p {x}) (hu : ∀ x : Cell, x ∈ u ↔ Deep q {x}) :
    UniformParity s ↔ UniformParity u := by
  obtain ⟨m, hm⟩ := hc
  have hsu (x : Cell) : x ∈ s ↔ m.act x ∈ u := by
    rw [hs, hu, m.deep_singleton_iff hm]
  constructor
  · intro h x hx y hy
    obtain ⟨a,rfl⟩ := m.bijective.2 x
    obtain ⟨b,rfl⟩ := m.bijective.2 y
    exact (m.parity_iff _ _).mpr (h a ((hsu _).mpr hx) b ((hsu _).mpr hy))
  · intro h x hx y hy
    exact (m.parity_iff _ _).mp (h _ ((hsu _).mp hx) _ ((hsu _).mp hy))

/-- For motions with no sign changes, the same map acts on cells and vertices
in lower-left-corner coordinates. -/
private theorem congr_of_box_map {s u : Shape} (hs : separated s) (hu : separated u)
    (m : LatticeMotion) (hbox : ∀ x y, m.act y ∈ box (m.act x) ↔ y ∈ box x)
    (hv : ∀ x, x ∈ verts s ↔ m.act x ∈ verts u) :
    Congruent (dil (verts s) \ s) (dil (verts u) \ u) := by
  have ht : separated (s.image m.act) := by
    intro x hx y hy hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact congrArg m.act (hs _ ha _ hb ((m.near_iff _ _).mp hn))
  have he : s.image m.act = u := by
    apply separated_verts_injective ht hu
    ext x
    obtain ⟨y,rfl⟩ := m.bijective.2 x
    rw [← hv]
    simp only [verts, mem_biUnion]
    constructor
    · rintro ⟨z,hz,hbox'⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact ⟨a,ha,(hbox _ _).mp hbox'⟩
    · rintro ⟨a,ha,hbox'⟩
      exact ⟨m.act a,mem_image_of_mem _ ha,(hbox _ _).mpr hbox'⟩
  refine ⟨m,fun x => ?_⟩
  rw [mem_sdiff, mem_sdiff]
  apply and_congr
  · simp only [dil, mem_biUnion, back_box]
    constructor
    · rintro ⟨y,hy,hxy⟩
      exact ⟨m.act y,(hv _).mp hy,(hbox _ _).mpr hxy⟩
    · rintro ⟨z,hz,hxz⟩
      obtain ⟨y,rfl⟩ := m.bijective.2 z
      exact ⟨y,(hv _).mpr hz,(hbox _ _).mp hxz⟩
  · rw [← he]
    simp [m.bijective.1.mem_finset_image]

/-- Full vertex rectangles with matching side lengths, in either order,
yield congruent occupied shapes. The side lengths need not be supplied as even. -/
theorem congr_rectangles {s u : Shape} (hs : separated s) (hu : separated u)
    (vs : verts s = xs (verts s) ×ˢ ys (verts s))
    (vu : verts u = xs (verts u) ×ˢ ys (verts u))
    (sx : ∃ a : ℤ, xs (verts s) = Icc a (a + (xs (verts s)).card - 1))
    (sy : ∃ a : ℤ, ys (verts s) = Icc a (a + (ys (verts s)).card - 1))
    (ux : ∃ a : ℤ, xs (verts u) = Icc a (a + (xs (verts u)).card - 1))
    (uy : ∃ a : ℤ, ys (verts u) = Icc a (a + (ys (verts u)).card - 1))
    (hdim : ((xs (verts s)).card = (xs (verts u)).card ∧
        (ys (verts s)).card = (ys (verts u)).card) ∨
      ((xs (verts s)).card = (ys (verts u)).card ∧
        (ys (verts s)).card = (xs (verts u)).card)) :
    Congruent (dil (verts s) \ s) (dil (verts u) \ u) := by
  obtain ⟨a,ha⟩ := sx
  obtain ⟨b,hb⟩ := sy
  obtain ⟨c,hc⟩ := ux
  obtain ⟨d,hd⟩ := uy
  have hs' (x : Cell) : x ∈ verts s ↔
      (a ≤ x.1 ∧ x.1 ≤ a + (xs (verts s)).card - 1) ∧
      (b ≤ x.2 ∧ x.2 ≤ b + (ys (verts s)).card - 1) := by
    exact (Finset.ext_iff.mp (vs.trans (congrArg₂ Finset.product ha hb)) x).trans
      (mem_product.trans (and_congr mem_Icc mem_Icc))
  have hu' (x : Cell) : x ∈ verts u ↔
      (c ≤ x.1 ∧ x.1 ≤ c + (xs (verts u)).card - 1) ∧
      (d ≤ x.2 ∧ x.2 ≤ d + (ys (verts u)).card - 1) := by
    exact (Finset.ext_iff.mp (vu.trans (congrArg₂ Finset.product hc hd)) x).trans
      (mem_product.trans (and_congr mem_Icc mem_Icc))
  rcases hdim with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · apply congr_of_box_map hs hu ⟨false,false,false,(c-a,d-b)⟩
    · intro x y
      simp [box_bounds, LatticeMotion.act]
      omega
    · intro x
      rw [hs',hu',hx,hy]
      simp [LatticeMotion.act]
      omega
  · apply congr_of_box_map hs hu ⟨true,false,false,(c-b,d-a)⟩
    · intro x y
      simp [box_bounds, LatticeMotion.act]
      omega
    · intro x
      rw [hs',hu',hx,hy]
      simp [LatticeMotion.act]
      omega

end DeepHoles
