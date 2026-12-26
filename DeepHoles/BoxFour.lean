module

public import DeepHoles.BoxDefs
public import DeepHoles.Maximizers

@[expose] public section

/-! Arithmetic criterion for a square four-cell deep hole at fixed capacity. -/

namespace DeepHoles

theorem balanced_slots (t : ℕ) :
    4*(t/2*((t+1)/2)) ≤ t^2 ∧ t^2 ≤ 4*(t/2*((t+1)/2))+1 := by
  have sum : t/2 + (t+1)/2 = t := by omega
  rcases (show (t+1)/2 = t/2 ∨ (t+1)/2 = t/2+1 by omega) with he | he <;>
    rw [he] at sum ⊢ <;> constructor <;> nlinarith

/-- If another slot is available at the same rank sum then the next
area threshold is only three cells away. -/
theorem partial_slack {n h t : ℕ} (hn : 0 < n) (hm : h = capacity n)
    (ht : target h t) (hpartial : h < t/2*((t+1)/2)) : n ≤ cost h t + 2 := by
  have hnext : target (h+1) t :=
    ⟨ht.1, by have := ht.2.1; omega, by have := (balanced_slots t).1; omega⟩
  have hbad : ¬cost (h+1) t ≤ n := mt (capacity_spec hn hnext).mpr (by omega)
  unfold cost at *
  omega

/-- A four-cell hole can occur on the last cell of a five-cell step,
or on the last cell of a three-cell step with at least three spare slots. -/
theorem box_four_iff {n k t : ℕ} (hn : 0 < n) (hm : k+1 = capacity n)
    (ht : target (k+1) t) :
    (∃ c r : ℕ, 2+1 ≤ c ∧ 2+1 ≤ r ∧
      k + reserve c (2+1) * reserve r (2+1) ≤ c/2*(r/2) ∧ 3*k+2+2+2+c+r ≤ n) ↔
    (n = cost (k+1) t + 4 ∨
      (n = cost (k+1) t + 2 ∧ k+1+3 ≤ t/2*((t+1)/2))) := by
  obtain ⟨hbal, hround⟩ := balanced_slots t
  have fit : k+1 ≤ t/2*((t+1)/2) := by have := ht.2.2; omega
  constructor
  · rintro ⟨c, r, hc, hr, hp, ha⟩
    by_cases four : n = cost (k+1) t + 4
    · exact .inl four
    right
    have hslack := capacity_slack hn ht hm
    have hsum : c+r ≤ 2*t+1 := by unfold cost at *; omega
    have cpos : 1 ≤ reserve c (2+1) := by unfold reserve; omega
    have rpos : 1 ≤ reserve r (2+1) := by unfold reserve; omega
    have space : k+1 ≤ c/2*(r/2) :=
      le_trans (Nat.add_le_add_left (by simpa using Nat.mul_le_mul cpos rpos) k) hp
    have hmin : 2*t ≤ 2*(c/2)+2*(r/2) :=
      (packing_sum ht (c := 2*(c/2)) (r := 2*(r/2)) (by simpa using space)).1
    have hab : c/2*(r/2) ≤ t/2*((t+1)/2) := by
      have he : c/2+r/2 = t := by omega
      have amgm (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
        nlinarith only [sq_nonneg ((a : ℤ)-b)]
      have ham := amgm (c/2) (r/2)
      rw [he] at ham
      omega
    -- At most one projection can be odd, so the reservation costs at least two.
    have hdouble : 2 ≤ reserve c (2+1)*reserve r (2+1) := by
      rcases (show c%2 = 0 ∨ r%2 = 0 by omega) with he | he
      · rw [show reserve c (2+1) = 2 by unfold reserve; omega]
        omega
      · rw [show reserve r (2+1) = 2 by unfold reserve; omega]
        omega
    have hsmall := partial_slack hn hm ht (by omega)
    have he : c+r = 2*t := by unfold cost at hsmall; omega
    obtain ⟨hce, hre⟩ := (packing_sum ht space).2 he
    rw [show reserve c (2+1) = 2 by unfold reserve; omega,
        show reserve r (2+1) = 2 by unfold reserve; omega] at hp
    unfold cost at hsmall ⊢
    omega
  · have ht2 : 2 ≤ t := by
      by_contra! ht'
      have := Nat.pow_le_pow_left (show t ≤ 1 by omega) 2
      have := ht.2.2
      omega
    rintro (four | ⟨two, room⟩)
    · refine ⟨2*(t/2)+1, 2*((t+1)/2)+1, by omega, by omega, ?_, ?_⟩
      · rw [show reserve (2*(t/2)+1) (2+1) = 1 by unfold reserve; omega,
            show reserve (2*((t+1)/2)+1) (2+1) = 1 by unfold reserve; omega,
            show (2*(t/2)+1)/2 = t/2 by omega,
            show (2*((t+1)/2)+1)/2 = (t+1)/2 by omega]
        simpa using fit
      · unfold cost at four
        omega
    · have ht4 : 4 ≤ t := by
        by_contra! ht'
        have := Nat.pow_le_pow_left (show t ≤ 3 by omega) 2
        omega
      refine ⟨2*(t/2), 2*((t+1)/2), by omega, by omega, ?_, ?_⟩
      · rw [show reserve (2*(t/2)) (2+1) = 2 by unfold reserve; omega,
            show reserve (2*((t+1)/2)) (2+1) = 2 by unfold reserve; omega,
            show (2*(t/2))/2 = t/2 by omega,
            show (2*((t+1)/2))/2 = (t+1)/2 by omega]
        omega
      · unfold cost at two
        omega

end DeepHoles
