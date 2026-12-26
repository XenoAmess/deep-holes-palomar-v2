module

public import DeepHoles.Basic

@[expose] public section

/-! Capacity of disjoint unit-cell vertex blocks and the sharp projection bounds. -/
namespace DeepHoles
open Finset

/-- Zero-based rank in one occupied coordinate projection. -/
private def axisRank (u : Finset ℤ) (x : ℤ) : ℕ := (u.filter (· < x)).card

private theorem axisRank_lt {u : Finset ℤ} {x y : ℤ} (hx : x ∈ u) (hxy : x < y) :
    axisRank u x < axisRank u y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz, hzx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz, hzx.trans hxy⟩
  · intro h
    exact lt_irrefl x (mem_filter.mp (h (mem_filter.mpr ⟨hx, hxy⟩))).2

private theorem axisRank_room {u : Finset ℤ} {x : ℤ} (hx : x ∈ u) (hx' : x+1 ∈ u) :
    axisRank u x / 2 < u.card / 2 := by
  have h := axisRank_lt hx (show x < x+1 by omega)
  have he : axisRank u (x+1) < u.card :=
    card_lt_card (filter_ssubset.mpr ⟨x+1, hx', lt_irrefl _⟩)
  omega

private theorem axisRank_close {u : Finset ℤ} {x y : ℤ} (hx : x ∈ u) (hx' : x+1 ∈ u)
    (h : axisRank u x / 2 = axisRank u y / 2) : y ≤ x+1 := by
  by_contra! hfar
  have h₁ := axisRank_lt hx (show x < x+1 by omega)
  have h₂ := axisRank_lt hx' hfar
  omega

/-- Assign each cell a pair of ranks divided by two. Each projected rank has
room for its successor. A collision would force the two cells to be near. -/
theorem packing (s v : Shape) (sep : separated s) (hv : verts s ⊆ v) :
    s.card ≤ (xs v).card / 2 * ((ys v).card / 2) := by
  have ends (x : Cell) (hx : x ∈ s) :
      x.1 ∈ xs v ∧ x.1+1 ∈ xs v ∧ x.2 ∈ ys v ∧ x.2+1 ∈ ys v := by
    have h₀ : x ∈ v := hv (mem_biUnion.mpr ⟨x, hx, by simp [box]⟩)
    have h₁ : (x.1+1, x.2+1) ∈ v := hv (mem_biUnion.mpr ⟨x, hx, by simp [box]⟩)
    exact ⟨mem_image_of_mem Prod.fst h₀, mem_image_of_mem Prod.fst h₁,
           mem_image_of_mem Prod.snd h₀, mem_image_of_mem Prod.snd h₁⟩
  rw [← card_range ((xs v).card / 2), ← card_range ((ys v).card / 2), ← card_product]
  refine card_le_card_of_injOn (fun x : Cell =>
    (axisRank (xs v) x.1 / 2, axisRank (ys v) x.2 / 2)) ?_ ?_
  · intro x hx
    obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := ends x hx
    exact mem_product.mpr ⟨mem_range.mpr (axisRank_room hx₀ hx₁),
                           mem_range.mpr (axisRank_room hy₀ hy₁)⟩
  · intro x hx y hy he
    obtain ⟨hx₀, hx₁, hx₂, hx₃⟩ := ends x hx
    obtain ⟨hy₀, hy₁, hy₂, hy₃⟩ := ends y hy
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    exact sep x hx y hy ⟨axisRank_close hy₀ hy₁ he₁.symm, axisRank_close hx₀ hx₁ he₁,
                          axisRank_close hy₂ hy₃ he₂.symm, axisRank_close hx₂ hx₃ he₂⟩

private theorem packing_amgm (a b : ℕ) : 4 * (a*b) ≤ (a+b)^2 := by
  nlinarith [sq_nonneg ((a : ℤ) - b)]

/-- At the minimum projection sum no rank is lost to rounding on either axis. -/
theorem packing_sum {h t c r : ℕ} (ht : target h t) (hp : h ≤ c/2*(r/2)) :
    2*t ≤ c+r ∧ (c+r = 2*t → c%2 = 0 ∧ r%2 = 0) := by
  have lower : (t-1)^2 < (c/2 + r/2)^2 :=
    lt_of_lt_of_le ht.2.1 ((Nat.mul_le_mul_left 4 hp).trans (packing_amgm _ _))
  have hs : t ≤ c/2 + r/2 := by
    by_contra! hlow
    exact (not_le_of_gt lower) (Nat.pow_le_pow_left (by omega) 2)
  omega

private theorem packing_ordered {a b d e : ℕ} (hs : a+b = d+e)
    (hab : a ≤ b) (hde : d ≤ e) (hed : e ≤ d+1) (hp : d*e ≤ a*b) :
    a = d ∧ b = e := by
  suffices d ≤ a by omega
  by_contra! h
  -- For equal sums, the product deficit d*e - a*b factors as (d-a)*(e-a).
  have hlt : 0 < ((d : ℤ) - a) * ((e : ℤ) - a) := mul_pos (by omega) (by omega)
  nlinarith [congrArg (fun x => a*x) hs]

/-- At full capacity and minimum sum the two sizes are forced up to exchange. -/
theorem packing_full {h t c r : ℕ} (ht : target h t) (hp : h ≤ c/2*(r/2))
    (hh : h = t/2*((t+1)/2)) (he : c+r = 2*t) :
    (c = 2*(t/2) ∧ r = 2*((t+1)/2)) ∨ (r = 2*(t/2) ∧ c = 2*((t+1)/2)) := by
  obtain ⟨hc, hr⟩ := (packing_sum ht hp).2 he
  rw [hh] at hp
  have hde : t/2 ≤ (t+1)/2 := by omega
  have hed : (t+1)/2 ≤ t/2+1 := by omega
  rcases le_total c r with hcr | hrc
  · have := packing_ordered (by omega) (by omega) hde hed hp
    omega
  · rw [mul_comm (c/2)] at hp
    have := packing_ordered (by omega) (by omega) hde hed hp
    omega

end DeepHoles
