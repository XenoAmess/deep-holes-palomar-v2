module

public import DeepHoles.Spectrum

@[expose] public section

/-! Literal forms of the rounding, boundary and numerical statements. -/
namespace DeepHoles

theorem packing_all {s v : Shape} (hs : separated s) (hv : verts s ⊆ v) :
    s.card ≤ (xs v).card/2 * ((ys v).card/2) ∧
    2*⌈2*Real.sqrt s.card⌉₊ ≤ (xs v).card+(ys v).card ∧
    ((xs v).card+(ys v).card = 2*⌈2*Real.sqrt s.card⌉₊ →
      (xs v).card%2 = 0 ∧ (ys v).card%2 = 0) := by
  have hp := packing s v hs hv
  refine ⟨hp,?_⟩
  by_cases h : 0 < s.card
  · exact packing_sum ((target_iff_ceil h).mpr rfl) hp
  · rw [show s.card = 0 by omega]
    norm_num
    intro ex ey; simp [ex,ey]

theorem places_floor (t : ℕ) : places t = t^2/4 := by
  have := balanced_slots t
  unfold places
  omega

theorem root_rounding {N : ℕ} (h : 0 < N) :
    (N-1).sqrt + 1 = ⌈Real.sqrt N⌉₊ := by
  have e (t : ℕ) : (N-1).sqrt + 1 ≤ t ↔ ⌈Real.sqrt N⌉₊ ≤ t := by
    rw [Nat.succ_le_iff, Nat.sqrt_lt, Nat.ceil_le, Real.sqrt_le_iff,
      and_iff_right (Nat.cast_nonneg _), sq]
    have : N-1 < t*t ↔ N ≤ t*t := by omega
    rw [this]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

theorem quotient_rounding {N d : ℕ} (h : 0 < N) (hd : 0 < d) :
    (N-1)/d+1 = ⌈(N:ℝ)/d⌉₊ := by
  have e (t : ℕ) : (N-1)/d+1 ≤ t ↔ ⌈(N:ℝ)/d⌉₊ ≤ t := by
    rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hd, Nat.ceil_le, div_le_iff₀ (by positivity),
      show N-1 < t*d ↔ N ≤ t*d by omega]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

theorem half_rounding {u e : ℕ} (he : e ≤ 1) (hu : 0 < u) :
    (u+2-e)/2 = ⌈((u:ℝ)+1-e)/2⌉₊ := by
  have h := quotient_rounding (show 0 < u+1-e by omega) (show 0 < 2 by decide)
  rw [Nat.cast_sub (by omega : e ≤ u+1)] at h
  push_cast at h
  rw [← h]
  omega

theorem box_half_formula (A B N : ℕ) (h : 0 < N) :
    boxHalf A B N =
      let d := max (max A B) ⌈Real.sqrt N⌉₊
      d + ⌈(N:ℝ)/d⌉₊ := by
  unfold boxHalf
  rw [← root_rounding h]
  dsimp
  rw [quotient_rounding h (by omega : 0 < max (max A B) ((N-1).sqrt + 1))]

theorem numerical_thresholds :
    g 0 = 1 ∧ g 1 = 8 ∧ g 2 = 13 ∧ g 6 = 29 ∧ g 7 = 34 := by
  rw [g_eq (show target 1 2 by unfold target; decide),
      g_eq (show target 2 3 by unfold target; decide),
      g_eq (show target 6 5 by unfold target; decide),
      g_eq (show target 7 6 by unfold target; decide)]
  simp [g,cost]

theorem continuous_interval (h : ℕ) :
    3*(h:ℝ)+1+4*Real.sqrt h ≤ (g h:ℝ) ∧ (g h:ℝ) < 3*(h:ℝ)+3+4*Real.sqrt h := by
  have hl := Nat.le_ceil (2*Real.sqrt h)
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 2*Real.sqrt h by positivity)
  unfold g
  push_cast
  constructor <;> linarith

theorem adjacent_thresholds (h : ℕ) :
    g h + 3 ≤ g (h+1) ∧ (0 < h → g (h+1) ≤ g h + 5) := by
  have low : ⌈2*Real.sqrt h⌉₊ ≤ ⌈2*Real.sqrt (h+1:ℕ)⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by push_cast; linarith)) (by norm_num))
  unfold g
  refine ⟨by omega, fun hh => ?_⟩
  have := ceil_twice_sqrt_succ ((target_iff_ceil hh).mpr rfl)
  omega

theorem surplus_interval {n h : ℕ} (hn : 0 < n) (hm : h = capacity n) (hh : 0 < h) :
    g h ≤ n ∧ n < g (h+1) ∧ n-g h < g (h+1)-g h ∧ g (h+1)-g h ≤ 5 := by
  have eq (x : ℕ) : x ≤ capacity n ↔ g x ≤ n := capacity_spec_ceil hn
  have lo := (eq h).mp hm.le
  have hi := mt (eq (h+1)).mpr (by omega)
  have := (adjacent_thresholds h).2 hh
  omega

theorem inverse_indicator (n : ℕ) :
    capacity n = upper n - (if n < g (upper n) then 1 else 0) := by
  unfold capacity
  change (if g (upper n) ≤ n then _ else _) = _
  split_ifs <;> omega

theorem square_threshold (m : ℕ) :
    g (m^2) = 3*m^2+4*m+1 ∧
    (g (m^2):ℝ) = 3*((m^2:ℕ):ℝ)+1+4*Real.sqrt (m^2:ℕ) := by
  have e : Real.sqrt (m^2:ℕ) = m := by rw [Nat.cast_pow,Real.sqrt_sq (by positivity)]
  have h : ⌈2*Real.sqrt (m^2:ℕ)⌉₊ = 2*m := by
    rw [e, ← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_mul, Nat.ceil_natCast]
  unfold g
  rw [h,e]
  constructor
  · ring
  · push_cast
    ring

/-- A direct check of the density quoted in the introduction. -/
theorem capacity_density (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → |(capacity n:ℝ)/n - 1/3| < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (4/ε)
  have hm' : 4 < (m:ℝ)*ε := (div_lt_iff₀ he).mp hm
  refine ⟨(m+1)^2, fun n hn => ?_⟩
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have ho : (0:ℝ) < n := by exact_mod_cast hp
  have hl : (m:ℝ)+1 ≤ Real.sqrt n := by
    have hh : (m+1:ℝ)^2 ≤ n := by exact_mod_cast hn
    rw [← Real.sq_sqrt ho.le] at hh
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hh
  have hroot : 1 ≤ Real.sqrt n := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hmul : 4*Real.sqrt n < n*ε := by
    have h := mul_lt_mul_of_pos_left
      (show 4 < Real.sqrt n * ε by nlinarith) (show 0 < Real.sqrt n by linarith)
    rw [← mul_assoc,← sq,Real.sq_sqrt ho.le] at h
    linarith
  let h := capacity n
  have hn₁ := (upper_spec (h:=h) hp).mp (capacity_bounds n).1
  have hn₂ : n < g (h+1) := lt_of_not_ge (mt (capacity_spec_ceil (h:=h+1) hp).mpr
    (by unfold h; omega))
  have hn₃ : (n:ℝ) < g (h+1) := by exact_mod_cast hn₂
  have hs := Real.sqrt_le_sqrt (show ((h+1:ℕ):ℝ) ≤ n by exact_mod_cast (show h+1 ≤ n by omega))
  have hcost := (continuous_interval (h+1)).2
  push_cast at hcost hs
  have hle : 3*(h:ℝ)+1 ≤ n := by exact_mod_cast hn₁.1
  change |(h:ℝ)/n - 1/3| < ε
  rw [abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ ho,sub_lt_iff_lt_add,div_lt_iff₀ ho]
  constructor <;> linarith

end DeepHoles
