module

public import DeepHoles.OrdinaryExample
public import DeepHoles.OrdinaryCharge
public import DeepHoles.OrdinaryRuns

@[expose] public section

/-! Independent verification of the seven-hole numerical comparison. -/
namespace DeepHoles

theorem ordinary_seven_lower {p : Shape} {F : Finset Shape} (hp : Poly p)
    (hF : 7 ≤ F.card) (ho : ∀ t ∈ F, Ordinary p t) : 25 ≤ p.card := by
  by_contra! hn
  have := connected_run_bound hp
  obtain ⟨h₁,h₂,h₃⟩ := ordinary_run_charge ho
  let x := (xs p).card
  let y := (ys p).card
  have hs : x+y+13 ≤ p.card := by unfold x y; omega
  have hm : 4*(x*y) ≤ (x+y)^2 := by nlinarith only [sq_nonneg ((x:ℤ)-y)]
  have hu : (x+y)^2 ≤ 11*(x+y) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  change p.card+F.card ≤ x*y at h₃
  omega

theorem ordinary_seven_minimum :
    IsLeast {n : ℕ | ∃ (p : Shape) (F : Finset Shape), Poly p ∧ p.card = n ∧ F.card = 7 ∧
       ∀ t : Shape, Ordinary p t ↔ t ∈ F} 25 := by
  refine ⟨ordinary_example,?_⟩
  rintro n ⟨p,F,hp,rfl,hF,ho⟩
  exact ordinary_seven_lower hp hF.ge (fun t => (ho t).mpr)

end DeepHoles
