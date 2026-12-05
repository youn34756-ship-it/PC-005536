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
end PC005536Research
