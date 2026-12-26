module

public import DeepHoles.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
The integer threshold and the real relaxation. All statements in this file
refer only to the cost function, independently of its geometric realization.
-/

namespace DeepHoles

/-- An arithmetic predicate for comparing the rounded square root with any integer. -/
theorem ceil_twice_sqrt_le {h t : ℕ} :
    ⌈2 * Real.sqrt h⌉₊ ≤ t ↔ 4*h ≤ t^2 := by
  rw [Nat.ceil_le, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg h)]
  norm_num
  exact_mod_cast Iff.rfl

theorem target_iff_ceil {h t : ℕ} (hh : 0 < h) :
    target h t ↔ ⌈2 * Real.sqrt h⌉₊ = t := by
  unfold target
  rw [← not_le (a := 4*h), ← ceil_twice_sqrt_le, ← ceil_twice_sqrt_le]
  have hp : 0 < ⌈2 * Real.sqrt h⌉₊ := Nat.ceil_pos.mpr (by positivity)
  omega

theorem target_exists {h : ℕ} (hh : 0 < h) : ∃ t, target h t :=
  ⟨_, (target_iff_ceil hh).mpr rfl⟩

private theorem target_pos_h {h t : ℕ} (ht : target h t) : 0 < h := by
  have := ht.2.1
  omega

/-- The upper bound from Baralić–Uppal, (21), for positive areas. -/
noncomputable def upper (n : ℕ) : ℕ :=
  ⌊(3*(n : ℝ)+5-4*Real.sqrt (3*n+1))/9⌋₊

theorem upper_spec_real {n h : ℕ} (hn : 0 < n) :
    h ≤ upper n ↔ 3*(h : ℝ)+1+4*Real.sqrt h ≤ n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3*n+1 by positivity)
  have ht := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) h)
  have hp : 0 ≤ Real.sqrt (3*n+1) - 2 := by
    nlinarith [Real.sqrt_nonneg (3*n+1)]
  unfold upper
  rw [Nat.le_floor_iff (by nlinarith [sq_nonneg (Real.sqrt (3*n+1)-2)])]
  calc
    _ ↔ (3*Real.sqrt h)^2 ≤ (Real.sqrt (3*n+1)-2)^2 := by
      constructor <;> intro hx <;> linarith
    _ ↔ 3*Real.sqrt h ≤ Real.sqrt (3*n+1)-2 :=
      sq_le_sq₀ (by positivity) hp
    _ ↔ (3*Real.sqrt h + 2)^2 ≤ (Real.sqrt (3*n+1))^2 := by
      rw [sq_le_sq₀ (by positivity) (by positivity)]
      constructor <;> intro hx <;> linarith
    _ ↔ _ := by constructor <;> intro hx <;> linarith

theorem upper_spec {n h : ℕ} (hn : 0 < n) :
    h ≤ upper n ↔ 3*h+1 ≤ n ∧ 16*h ≤ (n-(3*h+1))^2 := by
  rw [upper_spec_real hn]
  by_cases hb : 3*h+1 ≤ n
  · have hb' : 3*(h : ℝ)+1 ≤ n := by exact_mod_cast hb
    rw [and_iff_right hb, ← le_sub_iff_add_le', ← sq_le_sq₀ (by positivity)
      (sub_nonneg.mpr hb'), mul_pow, Real.sq_sqrt (Nat.cast_nonneg h)]
    have he : (n : ℝ)-(3*h+1) = ((n-(3*h+1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hb]
      push_cast
      rfl
    rw [he]
    norm_num
    exact_mod_cast Iff.rfl
  · have hb' : (n : ℝ) < 3*h+1 := by exact_mod_cast lt_of_not_ge hb
    simp only [hb, false_and, iff_false]
    linarith [Real.sqrt_nonneg h]

theorem le_upper_of_cost {n h : ℕ} (hn : 0 < n)
    (hc : cost h ⌈2 * Real.sqrt h⌉₊ ≤ n) : h ≤ upper n := by
  apply (upper_spec_real hn).mpr
  unfold cost at hc
  have hc' : 3*(h : ℝ)+2*⌈2 * Real.sqrt h⌉₊+1 ≤ n := by exact_mod_cast hc
  linarith [Nat.le_ceil (2*Real.sqrt h)]

theorem cost_le_succ_of_le_upper {n h : ℕ} (hn : 0 < n) (hu : h ≤ upper n) :
    cost h ⌈2 * Real.sqrt h⌉₊ ≤ n+1 := by
  obtain ⟨hb, hu'⟩ := (upper_spec hn).mp hu
  let t := ⌈2 * Real.sqrt h⌉₊
  change cost h t ≤ n+1
  unfold cost
  by_cases hh : 0 < h
  · have ht : target h t := (target_iff_ceil hh).mpr rfl
    have hex : (2*(t-1))^2 < (n-(3*h+1))^2 := by
      rw [mul_pow]
      linarith [ht.2.1]
    have := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hex
    omega
  · have ht : t ≤ 0 := ceil_twice_sqrt_le.mpr (by omega)
    omega

/-- The arithmetic inverse of the exact threshold, with zero permitted. -/
noncomputable def capacity (n : ℕ) : ℕ :=
  if cost (upper n) ⌈2 * Real.sqrt (upper n)⌉₊ ≤ n then upper n else upper n - 1

theorem capacity_spec_ceil {n h : ℕ} (hn : 0 < n) :
    h ≤ capacity n ↔ cost h ⌈2 * Real.sqrt h⌉₊ ≤ n := by
  have smaller (hlt : h < upper n) : cost h ⌈2 * Real.sqrt h⌉₊ ≤ n := by
    have hm : ⌈2 * Real.sqrt h⌉₊ ≤ ⌈2 * Real.sqrt (upper n)⌉₊ := by
      apply ceil_twice_sqrt_le.mpr
      exact le_trans (Nat.mul_le_mul_left 4 hlt.le) (ceil_twice_sqrt_le.mp le_rfl)
    have hc := cost_le_succ_of_le_upper hn (le_refl (upper n))
    unfold cost at hc ⊢
    omega
  unfold capacity
  split
  · constructor
    · intro he
      rcases he.eq_or_lt with rfl | hl
      · assumption
      · exact smaller hl
    · exact le_upper_of_cost hn
  · constructor
    · intro he
      rcases Nat.eq_zero_or_pos h with rfl | hh
      · simpa [cost] using (show 1 ≤ n from hn)
      · exact smaller (by omega)
    · intro hc
      have := le_upper_of_cost hn hc
      by_cases he : h = upper n
      · subst h
        contradiction
      · omega

theorem capacity_spec {n h t : ℕ} (hn : 0 < n) (ht : target h t) :
    h ≤ capacity n ↔ cost h t ≤ n := by
  rw [capacity_spec_ceil hn, (target_iff_ceil (target_pos_h ht)).mp ht]

/-- An integer-only test for exact feasibility, compared with `upper_spec`. -/
theorem capacity_spec_sq {n h : ℕ} (hn : 0 < n) :
    h ≤ capacity n ↔ 3*h+1 ≤ n ∧ 4*h ≤ ((n-(3*h+1))/2)^2 := by
  rw [capacity_spec_ceil hn, ← ceil_twice_sqrt_le]
  unfold cost
  omega

theorem upper_33 : upper 33 = 7 := by
  have h₇ : 7 ≤ upper 33 := (upper_spec (by decide)).mpr (by decide)
  have h₈ : ¬ 8 ≤ upper 33 := mt (upper_spec (by decide)).mp (by decide)
  omega

theorem capacity_33 : capacity 33 = 6 := by
  have h₆ : 6 ≤ capacity 33 := (capacity_spec (by decide)
    (show target 6 5 by unfold target; decide)).mpr (by decide)
  have h₇ : ¬ 7 ≤ capacity 33 := mt (capacity_spec (by decide)
    (show target 7 6 by unfold target; decide)).mp (by decide)
  omega

theorem capacity_bounds (n : ℕ) :
    capacity n ≤ upper n ∧ upper n ≤ capacity n + 1 := by
  unfold capacity
  split <;> omega

/-- Write the ceiling as `r+1`. The two strictness conventions are important:
a square at the lower end belongs to the previous interval. -/
theorem capacity_gap_iff {n : ℕ} (hn : 0 < n) :
    capacity n < upper n ↔
      ∃ h r : ℕ, r^2 < 4*h ∧ 16*h ≤ (2*r+1)^2 ∧ n = 3*h+2*(r+1) := by
  constructor
  · intro hgap
    have hu : 0 < upper n := by omega
    obtain ⟨t, ht⟩ := target_exists hu
    have hlo := cost_le_succ_of_le_upper hn (le_refl (upper n))
    rw [(target_iff_ceil hu).mp ht] at hlo
    have hhi := mt (capacity_spec hn ht).mpr (not_le.mpr hgap)
    unfold cost at hlo hhi
    obtain ⟨hb, hp⟩ := (upper_spec hn).mp (le_refl (upper n))
    have ht' := ht.1
    refine ⟨upper n, t-1, ht.2.1, ?_, by omega⟩
    rwa [show 2*(t-1)+1 = n-(3*upper n+1) by omega]
  · rintro ⟨h, r, hr, hp, rfl⟩
    have ht : target h (r+1) := by
      refine ⟨by omega, by simpa using hr, ?_⟩
      nlinarith
    have hu : h ≤ upper (3*h+2*(r+1)) := by
      apply (upper_spec hn).mpr
      exact ⟨by omega, by rwa [show 3*h+2*(r+1)-(3*h+1) = 2*r+1 by omega]⟩
    have hc : ¬ h ≤ capacity (3*h+2*(r+1)) := by
      rw [capacity_spec hn ht]
      unfold cost
      omega
    omega

end DeepHoles
