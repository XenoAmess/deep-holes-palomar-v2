module

public import DeepHoles.BoxDefs
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! The projection problem with one prescribed rectangle requires four
integer evaluations, indexed by the parities of the projection lengths. -/
namespace DeepHoles

/-- The least half-span sum with side constraints A,B and product bound N.
For N positive, the expressions with N−1 compute ceilings using integer operations. -/
def boxHalf (A B N : ℕ) : ℕ :=
  let d := max (max A B) ((N-1).sqrt + 1)
  d + ((N-1)/d + 1)

/-- Least sum of projection lengths for one pair of parities. -/
def pieceCost (k u w ε η : ℕ) : ℕ :=
  let A := (u+2-ε)/2
  let B := (w+2-η)/2
  2 * boxHalf A B (k+A*B) + ε + η

def boxCost (k u w : ℕ) : ℕ :=
  3*k+u+w+2 + min (min (pieceCost k u w 0 0) (pieceCost k u w 0 1))
    (min (pieceCost k u w 1 0) (pieceCost k u w 1 1))

private theorem ceil_div_spec {d N t : ℕ} (hd : 0 < d) (hn : 0 < N) :
    (N-1)/d + 1 ≤ t ↔ N ≤ d*t := by
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hd, mul_comm t d]
  omega

/-- The larger side must be at least d. If the smaller side is below d,
balancing to d without changing the sum cannot decrease the product. -/
theorem boxHalf_optimal {A B N a b : ℕ} (hn : 0 < N)
    (ha : A ≤ a) (hb : B ≤ b) (hp : N ≤ a*b) : boxHalf A B N ≤ a+b := by
  let X := max a b
  let Y := min a b
  let d := max (max A B) ((N-1).sqrt + 1)
  have hxy : N ≤ X*Y := by rw [show X*Y = a*b from max_mul_min a b]; exact hp
  have hex : N ≤ X*X := hxy.trans (Nat.mul_le_mul_left _ (by unfold X Y; omega))
  have hs := Nat.sqrt_lt.mpr (show N-1 < X*X by omega)
  have hd : 0 < d := by unfold d; omega
  have hdx : d ≤ X := by unfold d X at *; omega
  have hss := Nat.sqrt_lt.mp (show (N-1).sqrt < d by unfold d; omega)
  have hproduct : N ≤ d * (X + Y - d) := by
    by_cases h : d ≤ Y
    · exact le_trans (by omega : N ≤ d*d) (Nat.mul_le_mul_left d (by omega))
    · have he : X+Y-d+d = X+Y := by omega
      have hm := mul_nonneg (sub_nonneg.mpr (show (d:ℤ) ≤ X by omega))
        (sub_nonneg.mpr (show (Y:ℤ) ≤ d by omega))
      nlinarith
  have hq := (ceil_div_spec hd hn).mpr hproduct
  change d + ((N-1)/d + 1) ≤ a+b
  unfold X Y at *
  omega

/-- The two computed sides can be oriented to respect the prescribed widths. -/
theorem boxHalf_attain {A B N : ℕ} (hn : 0 < N) (hp : A*B ≤ N) :
    ∃ a b : ℕ, A ≤ a ∧ B ≤ b ∧ N ≤ a*b ∧ a+b = boxHalf A B N := by
  let d := max (max A B) ((N-1).sqrt + 1)
  let e := (N-1)/d + 1
  have hd : 0 < d := by unfold d; omega
  have he : N ≤ d*e := (ceil_div_spec hd hn).mp le_rfl
  have hm : min A B ≤ e := by
    by_cases h : d = max A B
    · apply Nat.le_of_mul_le_mul_left _ hd
      rw [h, max_mul_min]
      exact hp.trans (h ▸ he)
    · have hs : d = (N-1).sqrt + 1 := by unfold d at *; omega
      have ht : min A B ≤ (N-1).sqrt := by unfold d at *; omega
      apply ht.trans
      by_contra! hbad
      rw [hs] at he
      have hlo : (N-1).sqrt * (N-1).sqrt < N := by have := Nat.sqrt_le (N-1); omega
      nlinarith
  change ∃ a b : ℕ, A ≤ a ∧ B ≤ b ∧ N ≤ a*b ∧ a+b = d+e
  rcases le_total B A with h|h
  · exact ⟨d,e,by unfold d; omega,by omega,he,rfl⟩
  · exact ⟨e,d,by omega,by unfold d; omega,by rwa [mul_comm],add_comm _ _⟩

private theorem piece_attain {k u w ε η : ℕ} (hu : 0 < u) (hw : 0 < w)
    (hε : ε ≤ 1) (hη : η ≤ 1) :
    ∃ c r : ℕ, u+1 ≤ c ∧ w+1 ≤ r ∧
      k + reserve c (u+1) * reserve r (w+1) ≤ c/2*(r/2) ∧
      c+r = pieceCost k u w ε η := by
  let A := (u+2-ε)/2
  let B := (w+2-η)/2
  have hab : 0 < A*B := Nat.mul_pos (by unfold A; omega) (by unfold B; omega)
  obtain ⟨a,b,ha,hb,hp,hs⟩ := boxHalf_attain
    (show 0 < k+A*B by omega) (show A*B ≤ k+A*B by omega)
  have hr : reserve (2*a+ε) (u+1) = A := by unfold reserve; unfold A at *; omega
  have hw' : reserve (2*b+η) (w+1) = B := by unfold reserve; unfold B at *; omega
  refine ⟨2*a+ε,2*b+η,by unfold A at ha; omega,by unfold B at hb; omega,?_,?_⟩
  · rwa [hr,hw', show (2*a+ε)/2 = a by omega, show (2*b+η)/2 = b by omega]
  · change _ = 2 * boxHalf A B (k + A*B) + ε + η
    omega

private theorem piece_optimal {c r k u w : ℕ} (hu : 0 < u) (hw : 0 < w)
    (hx : u+1 ≤ c) (hy : w+1 ≤ r)
    (hp : k + reserve c (u+1) * reserve r (w+1) ≤ c/2*(r/2)) :
    pieceCost k u w (c%2) (r%2) ≤ c+r := by
  let A := (u+2-c%2)/2
  let B := (w+2-r%2)/2
  have hab : 0 < A*B := Nat.mul_pos (by unfold A; omega) (by unfold B; omega)
  have hu' : reserve c (u+1) = A := by unfold reserve A; omega
  have hw' : reserve r (w+1) = B := by unfold reserve B; omega
  rw [hu',hw'] at hp
  have hs := boxHalf_optimal (show 0 < k+A*B by omega)
    (show A ≤ c/2 by unfold A; omega) (show B ≤ r/2 by unfold B; omega) hp
  change 2 * boxHalf A B (k+A*B) + c%2 + r%2 ≤ c+r
  omega

theorem box_cost_iff {k u w n : ℕ} (hu : 0 < u) (hw : 0 < w) :
    boxCost k u w ≤ n ↔
      ∃ c r : ℕ, u+1 ≤ c ∧ w+1 ≤ r ∧
        k + reserve c (u+1) * reserve r (w+1) ≤ c/2*(r/2) ∧
        3*k+u+w+2+c+r ≤ n := by
  simp only [boxCost, add_min, min_le_iff]
  constructor
  · have attain (ε η : ℕ) (hε : ε ≤ 1) (hη : η ≤ 1)
        (hle : 3*k+u+w+2 + pieceCost k u w ε η ≤ n) :
        ∃ c r : ℕ, u+1 ≤ c ∧ w+1 ≤ r ∧
          k + reserve c (u+1) * reserve r (w+1) ≤ c/2*(r/2) ∧
          3*k+u+w+2+c+r ≤ n := by
      obtain ⟨c,r,hc,hr,hp,he⟩ := piece_attain (k := k) hu hw hε hη
      exact ⟨c,r,hc,hr,hp,by omega⟩
    rintro ((h|h)|(h|h)) <;> exact attain _ _ (by decide) (by decide) h
  · rintro ⟨c,r,hc,hr,hp,hn⟩
    have hs := piece_optimal hu hw hc hr hp
    rcases (show c%2 = 0 ∨ c%2 = 1 by omega) with h|h <;>
      rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with g|g <;>
      rw [h,g] at hs <;> omega

end DeepHoles
