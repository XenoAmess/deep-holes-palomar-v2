module

public import DeepHoles.BoxArea

@[expose] public section

namespace DeepHoles
open Finset

/-- A prescribed single cell imposes no extra condition when h is positive. -/
theorem box_unit (k : ℕ) : boxCost k 1 1 = g (k+1) := by
  have eq (n : ℕ) : boxCost k 1 1 ≤ n ↔ g (k+1) ≤ n := by
    rw [← rectangle_area_iff (by decide : 0 < 1) (by decide : 0 < 1), ← feasible_iff]
    constructor
    · rintro ⟨p,hp,⟨hh,_⟩,hn⟩
      exact ⟨p,hp,hh,hn⟩
    · rintro ⟨p,hp,⟨F,hc,hw⟩,hn⟩
      obtain ⟨T,hT⟩ := card_pos.mp (show 0 < F.card by omega)
      obtain ⟨⟨x,y⟩,h⟩ := (hw _ hT).1.1
      refine ⟨p,hp,⟨⟨F,hc,hw⟩,T,hw _ hT,x,y,?_⟩,hn⟩
      rintro ⟨u,v⟩ hh
      simp only [mem_rectAt] at hh
      rwa [show u = x by omega,show v = y by omega]
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

theorem two_lines {s : Shape} (hs : Poly s) (f : Cell → ℤ)
    (step : ∀ x y : Cell, Edge x y → f y ≤ f x+1)
    (hc : (s.image f).card = 2) :
    ∃ i : ℤ, ∀ x ∈ s, i ≤ f x ∧ f x ≤ i+1 := by
  obtain ⟨a,ha,lo⟩ := s.exists_min_image f hs.1
  have ex : ∃ b ∈ s, f b = f a+1 := by
    by_contra! he
    have eq := hs.2 (fun x => f x = f a) ⟨a,ha,rfl⟩ (by
      intro x _ y hy hx h
      have := step x y h
      have := lo y hy
      have := he y hy
      omega)
    have sub : s.image f ⊆ {f a} := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_singleton.mpr (eq x hx)
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨b,hb,he⟩ := ex
  have sub : ({f a, f b} : Finset ℤ) ⊆ s.image f :=
    insert_subset (mem_image_of_mem _ ha) (singleton_subset_iff.mpr (mem_image_of_mem _ hb))
  have eq := eq_of_subset_of_card_le sub (by rw [hc,card_pair (show f a ≠ f b by omega)])
  refine ⟨f a, fun x hx => ?_⟩
  have h : f x ∈ s.image f := mem_image_of_mem f hx
  rw [← eq,mem_insert,mem_singleton] at h
  omega

theorem four_is_square {s : Shape} (hs : Poly s) (hc : s.card = 4)
    (hp : (xs s).card + (ys s).card ≤ 4) :
    ∃ x y : ℤ, s = rectAt x y 2 2 := by
  have hm : s ⊆ xs s ×ˢ ys s :=
    fun _ hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  have h := card_le_card hm
  rw [hc,card_product] at h
  have eq : (xs s).card = (ys s).card := by
    have h₁ := Nat.pow_le_pow_left hp 2
    nlinarith
  have hx : (xs s).card = 2 := by
    by_contra! hbad
    have := Nat.mul_le_mul (by omega : (xs s).card ≤ 1) (by omega : (ys s).card ≤ 1)
    omega
  obtain ⟨x,xe⟩ := two_lines hs Prod.fst (by intro a b e; unfold Edge at e; omega) hx
  obtain ⟨y,ye⟩ := two_lines hs Prod.snd (by intro a b e; unfold Edge at e; omega) (eq ▸ hx : (ys s).card = 2)
  refine ⟨x,y,eq_of_subset_of_card_le ?_ (by rw [card_rectAt,hc])⟩
  intro z hz
  rw [mem_rectAt]
  have := xe z hz
  have := ye z hz
  omega

/-- Complete characterization of the areas allowing a four-cell hole in
a maximizer. The extremal question is existential, not universal. -/
theorem four_at_area {n k t : ℕ} (hn : 0 < n) (hm : k+1 = capacity n)
    (ht : target (k+1) t) :
    (∃ p s : Shape, Poly p ∧ Has p (capacity n) ∧ p.card = n ∧ Deep p s ∧ s.card = 4) ↔
    (n = cost (k+1) t + 4 ∨
      (n = cost (k+1) t + 2 ∧ k+1+3 ≤ t/2*((t+1)/2))) := by
  rw [← box_four_iff hn hm ht, ← box_cost_iff (by decide : 0 < 2) (by decide : 0 < 2)]
  constructor
  · rintro ⟨p,s,hp,hh,rfl,hs,he⟩
    obtain ⟨x,y,hxy⟩ := four_is_square hs.1 he (maximizer_hole_size hp hh hs).1
    rw [← hm] at hh
    exact (rectangle_area_iff (by decide) (by decide)).mp
      ⟨p,hp,⟨hh,s,hs,x,y,hxy.ge⟩,rfl⟩
  · intro hc
    obtain ⟨p,hp,⟨hh,_,x,y,_,_,_,he⟩,hn⟩ :=
      (pure_rectangle_iff (by decide) (by decide)).mpr hc
    rw [← hm]
    exact ⟨p,_,hp,hh,hn,(he _).mpr (.inl rfl),card_rectAt x y 2 2⟩

end DeepHoles
