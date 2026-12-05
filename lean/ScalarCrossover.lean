import Mathlib
namespace PC005536Research
theorem scalarCrossover (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ d : ℕ, D ≤ d →
      C * (1 + Real.log (Real.log (d : ℝ))) ≤ ε * Real.log (d : ℝ) := by
  let T : ℝ := max 1 (2 * C / ε)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hdiv : 2 * C / ε ≤ T := le_max_right _ _
  have hTε : 2 * C ≤ ε * T := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hdiv
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (T ^ 2))
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro d hd
  have hNdNat : N ≤ d := le_trans (le_max_right _ _) hd
  have hNd : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast hNdNat
  have hExp : Real.exp (T ^ 2) ≤ (d : ℝ) := le_trans hN.le hNd
  let x : ℝ := Real.log (d : ℝ)
  have hlog : T ^ 2 ≤ x := by
    simpa only [x, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hExp
  have hx : 0 < x := lt_of_lt_of_le (pow_pos hT0 _) hlog
  let s : ℝ := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.2 hx
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx.le
  have hTs : T ≤ s := by
    by_contra! h
    have hp : 0 < (T - s) * (T + s) :=
      mul_pos (sub_pos.mpr h) (add_pos hT0 hs)
    nlinarith [hs_sq, hlog]
  have hlogs : Real.log x ≤ 2 * (s - 1) := by
    calc
      Real.log x = 2 * Real.log s := by
        rw [← hs_sq, Real.log_pow]
        norm_num
      _ ≤ 2 * (s - 1) := by
        linarith [Real.log_le_sub_one_of_pos hs]
  change C * (1 + Real.log x) ≤ ε * x
  calc
    C * (1 + Real.log x) ≤ C * (2 * s) :=
      mul_le_mul_of_nonneg_left (by linarith) hC
    _ = (2 * C) * s := by ring
    _ ≤ (ε * s) * s :=
      mul_le_mul_of_nonneg_right
        (hTε.trans (mul_le_mul_of_nonneg_left hTs hε.le)) hs.le
    _ = ε * x := by rw [← hs_sq]; ring
#print axioms scalarCrossover

open Complex.HadamardThreeLines

/-- The fixed half-radius version of the interpolation step suffices for
the registered sublogarithmic target. The boundary estimates must be
proved separately from the physical matrix definitions. -/
theorem halfStripDerivative (F : ℂ → ℂ) (g B : ℝ) (hg : 1 ≤ g)
    (hd : Differentiable ℂ F)
    (hB : ∀ z : ℂ, |z.re| ≤ 1 → ‖F z‖ ≤ B)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ 1)
    (hpos : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ g)
    (hneg : ∀ z : ℂ, z.re = -1 → ‖F z‖ ≤ g) :
    ‖deriv F 0‖ ≤ 2 * Real.sqrt g := by
  have hbpos : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change 0 ≤ z.re ∧ z.re ≤ 1 at hz
    exact hB z (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)
  have hbneg : BddAbove ((norm ∘ F) '' verticalClosedStrip (-1) 0) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change -1 ≤ z.re ∧ z.re ≤ 0 at hz
    exact hB z (abs_le.mpr ⟨hz.1, by linarith [hz.2]⟩)
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2 : ℝ),
      ‖F z‖ ≤ Real.sqrt g := by
    intro z hz
    have hn : ‖z‖ = (1 / 2 : ℝ) := by
      simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hzre : |z.re| ≤ (1 / 2 : ℝ) := by
      rw [← hn]
      exact Complex.abs_re_le_norm z
    have hzlo := (abs_le.mp hzre).1
    have hzhi := (abs_le.mp hzre).2
    rw [Real.sqrt_eq_rpow]
    by_cases hzr : 0 ≤ z.re
    · have hzstrip : z ∈ verticalClosedStrip 0 1 := by
        change 0 ≤ z.re ∧ z.re ≤ 1
        exact ⟨hzr, by linarith⟩
      have hi := norm_le_interp_of_mem_verticalClosedStrip'
        (f := F) (a := (1 : ℝ)) (b := g) (l := (0 : ℝ)) (u := 1)
        (by norm_num) hzstrip hd.diffContOnCl hbpos
        (fun w hw => h0 w (by simpa using hw))
        (fun w hw => hpos w (by simpa using hw))
      simp only [sub_zero, div_one, Real.one_rpow, one_mul] at hi
      exact hi.trans (Real.rpow_le_rpow_of_exponent_le hg hzhi)
    · have hzstrip : z ∈ verticalClosedStrip (-1) 0 := by
        change -1 ≤ z.re ∧ z.re ≤ 0
        exact ⟨by linarith, le_of_not_ge hzr⟩
      have hi := norm_le_interp_of_mem_verticalClosedStrip'
        (f := F) (a := g) (b := (1 : ℝ)) (l := (-1 : ℝ)) (u := 0)
        (by norm_num) hzstrip hd.diffContOnCl hbneg
        (fun w hw => hneg w (by simpa using hw))
        (fun w hw => h0 w (by simpa using hw))
      simp only [sub_neg_eq_add, zero_add, zero_sub, neg_neg, div_one,
        Real.one_rpow, mul_one] at hi
      exact hi.trans (Real.rpow_le_rpow_of_exponent_le hg (by linarith))
  calc
    ‖deriv F 0‖ ≤ Real.sqrt g / (1 / 2 : ℝ) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (by norm_num) hd.diffContOnCl hsphere
    _ = 2 * Real.sqrt g := by ring

/-- Explicit uniform threshold for the weaker square-root-log rate estimate. -/
theorem sqrtCrossover (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ d : ℕ, D ≤ d →
      1 ≤ Real.log (d : ℝ) ∧
      C * Real.sqrt (Real.log (d : ℝ)) ≤ ε * Real.log (d : ℝ) := by
  let T : ℝ := max 1 (C / ε)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hTε : C ≤ ε * T := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp (le_max_right 1 (C / ε))
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (T ^ 2))
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro d hd
  have hNd : (N : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (le_trans (le_max_right 2 N) hd)
  let x : ℝ := Real.log (d : ℝ)
  have hlog : T ^ 2 ≤ x := by
    simpa only [x, Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_trans hN.le hNd)
  have hx1 : 1 ≤ x := by nlinarith [hT1, hlog]
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  let s : ℝ := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.2 hx
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx.le
  have hTs : T ≤ s := by
    by_contra! h
    have hp : 0 < (T - s) * (T + s) :=
      mul_pos (sub_pos.mpr h) (add_pos hT0 hs)
    nlinarith [hs_sq, hlog]
  refine ⟨hx1, ?_⟩
  change C * s ≤ ε * x
  calc
    C * s ≤ (ε * s) * s :=
      mul_le_mul_of_nonneg_right
        (hTε.trans (mul_le_mul_of_nonneg_left hTs hε.le)) hs.le
    _ = ε * x := by rw [← hs_sq]; ring

#print axioms halfStripDerivative
#print axioms sqrtCrossover

end PC005536Research
