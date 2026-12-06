import Mathlib

section OfficialDefinitions
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
namespace PC005536

abbrev Support (a b : ℕ) := Fin a × Fin b
abbrev Side (a r : ℕ) := Fin a × Fin r

def extendByIdentity {a b : ℕ} (V : Matrix (Support a b) (Support a b) ℂ) (r s : ℕ) :
    Matrix (Side a r × Side b s) (Side a r × Side b s) ℂ :=
  fun i j =>
    if i.1.2 = j.1.2 ∧ i.2.2 = j.2.2 then
      V (i.1.1, i.2.1) (j.1.1, j.2.1)
    else 0

def actOnState {m n : Type*} [Fintype m] [Fintype n]
    (V : Matrix (m × n) (m × n) ℂ) (ψ : Matrix m n ℂ) : Matrix m n ℂ :=
  fun i j => (V *ᵥ (fun k => ψ k.1 k.2)) (i, j)

def reducedEigenvalues {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (ψ : Matrix m n ℂ) : m → ℝ :=
  (Matrix.isHermitian_mul_conjTranspose_self ψ).eigenvalues

def schmidtSum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (ψ : Matrix m n ℂ) : ℝ :=
  ∑ i, Real.sqrt (reducedEigenvalues ψ i)

def SpectralStrengthLE {a b : ℕ} (V : Matrix (Support a b) (Support a b) ℂ) (g : ℝ) : Prop :=
  ∀ (r s : ℕ) (x : Side a r → ℂ) (y : Side b s → ℂ),
    (∑ i, ‖x i‖ ^ 2) = 1 → (∑ j, ‖y j‖ ^ 2) = 1 →
    schmidtSum (actOnState (extendByIdentity V r s) (fun i j => x i * y j)) ≤ g

def vonNeumannEntropy {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (ψ : Matrix m n ℂ) : ℝ :=
  -(∑ i, reducedEigenvalues ψ i * Real.log (reducedEigenvalues ψ i))

def entropyAlongEvolution {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (V : Matrix (m × n) (m × n) ℂ) (ψ : Matrix m n ℂ) (t : ℝ) : ℝ :=
  vonNeumannEntropy (actOnState (NormedSpace.exp ((-Complex.I * (t : ℂ)) • V)) ψ)

end PC005536
end
end OfficialDefinitions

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


section FiniteCompression

open scoped BigOperators
variable {ι : Type*} [Fintype ι]

noncomputable def kernelTerm (x : ι → ℝ) (M : ι → ι → ℂ)
    (i j : ι) (z : ℂ) : ℂ :=
  (x i : ℂ) * (x j : ℂ) * M i j *
    Complex.exp (((Real.log (x i) - Real.log (x j) : ℝ) : ℂ) * z)

noncomputable def stripKernel (x : ι → ℝ) (M : ι → ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, ∑ j, kernelTerm x M i j z

theorem kernelTerm_norm (x : ι → ℝ) (M : ι → ι → ℂ)
    (hx : ∀ i, 0 ≤ x i) (i j : ι) (z : ℂ) :
    ‖kernelTerm x M i j z‖ =
      x i * x j * ‖M i j‖ *
        Real.exp ((Real.log (x i) - Real.log (x j)) * z.re) := by
  simp [kernelTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hx i), abs_of_nonneg (hx j), Complex.norm_exp, Complex.mul_re]

theorem stripKernel_hasDerivAt (x : ι → ℝ) (M : ι → ι → ℂ) (z : ℂ) :
    HasDerivAt (stripKernel x M)
      (∑ i, ∑ j, kernelTerm x M i j z *
        ((Real.log (x i) - Real.log (x j) : ℝ) : ℂ)) z := by
  classical
  unfold stripKernel
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  let a : ℂ := ((Real.log (x i) - Real.log (x j) : ℝ) : ℂ)
  have ha : HasDerivAt (fun w : ℂ => a * w) a z := by
    simpa [id] using ((hasDerivAt_id z).const_mul a)
  change HasDerivAt
    (fun w : ℂ => (x i : ℂ) * (x j : ℂ) * M i j * Complex.exp (a * w))
    ((x i : ℂ) * (x j : ℂ) * M i j * Complex.exp (a * z) * a) z
  simpa only [mul_assoc] using
    (ha.cexp.const_mul ((x i : ℂ) * (x j : ℂ) * M i j))

theorem stripKernel_bounded (x : ι → ℝ) (M : ι → ι → ℂ)
    (hx : ∀ i, 0 ≤ x i) :
    ∃ B : ℝ, ∀ z : ℂ, |z.re| ≤ 1 → ‖stripKernel x M z‖ ≤ B := by
  classical
  refine ⟨∑ i, ∑ j, x i * x j * ‖M i j‖ *
    Real.exp |Real.log (x i) - Real.log (x j)|, ?_⟩
  intro z hz
  calc
    ‖stripKernel x M z‖ ≤ ∑ i, ∑ j, ‖kernelTerm x M i j z‖ := by
      unfold stripKernel
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [kernelTerm_norm x M hx]
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (mul_nonneg (hx i) (hx j)) (norm_nonneg _))
      apply Real.exp_le_exp.mpr
      calc
        (Real.log (x i) - Real.log (x j)) * z.re ≤
            |(Real.log (x i) - Real.log (x j)) * z.re| := le_abs_self _
        _ = |Real.log (x i) - Real.log (x j)| * |z.re| := abs_mul _ _
        _ ≤ |Real.log (x i) - Real.log (x j)| :=
          mul_le_of_le_one_right (abs_nonneg _) hz

theorem stripKernel_right (x : ι → ℝ) (M : ι → ι → ℂ) (g : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hn : ∑ i, (x i)^2 = 1)
    (hrow : ∀ i, ∑ j, ‖M i j‖ ≤ g) (z : ℂ) (hz : z.re = 1) :
    ‖stripKernel x M z‖ ≤ g := by
  classical
  have hterm (i j : ι) : ‖kernelTerm x M i j z‖ ≤ (x i)^2 * ‖M i j‖ := by
    by_cases hi : x i = 0
    · simp [kernelTerm, hi]
    by_cases hj : x j = 0
    · simp [kernelTerm, hj]
      <;> positivity
    have hi' : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hi)
    have hj' : 0 < x j := lt_of_le_of_ne (hx j) (Ne.symm hj)
    apply le_of_eq
    rw [kernelTerm_norm x M hx, hz, mul_one, Real.exp_sub,
      Real.exp_log hi', Real.exp_log hj']
    field_simp [hj]
    <;> ring
  calc
    ‖stripKernel x M z‖ ≤ ∑ i, ∑ j, ‖kernelTerm x M i j z‖ := by
      unfold stripKernel
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, (x i)^2 * (∑ j, ‖M i j‖) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ ≤ ∑ i, (x i)^2 * g := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
    _ = g := by rw [← Finset.sum_mul, hn, one_mul]

theorem stripKernel_left (x : ι → ℝ) (M : ι → ι → ℂ) (g : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hn : ∑ i, (x i)^2 = 1)
    (hcol : ∀ j, ∑ i, ‖M i j‖ ≤ g) (z : ℂ) (hz : z.re = -1) :
    ‖stripKernel x M z‖ ≤ g := by
  classical
  have hterm (i j : ι) : ‖kernelTerm x M i j z‖ ≤ (x j)^2 * ‖M i j‖ := by
    by_cases hi : x i = 0
    · simp [kernelTerm, hi]
      <;> positivity
    by_cases hj : x j = 0
    · simp [kernelTerm, hj]
    have hi' : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hi)
    have hj' : 0 < x j := lt_of_le_of_ne (hx j) (Ne.symm hj)
    apply le_of_eq
    rw [kernelTerm_norm x M hx, hz]
    rw [show (Real.log (x i) - Real.log (x j)) * (-1) =
      Real.log (x j) - Real.log (x i) by ring,
      Real.exp_sub, Real.exp_log hi', Real.exp_log hj']
    field_simp [hi]
    <;> ring
  calc
    ‖stripKernel x M z‖ ≤ ∑ i, ∑ j, ‖kernelTerm x M i j z‖ := by
      unfold stripKernel
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, (x j)^2 * ‖M i j‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ∑ j, (x j)^2 * (∑ i, ‖M i j‖) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ j, (x j)^2 * g := by
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _)
    _ = g := by rw [← Finset.sum_mul, hn, one_mul]

theorem stripKernel_middle (x : ι → ℝ) (M : ι → ι → ℂ)
    (hx : ∀ i, 0 ≤ x i) (hn : ∑ i, (x i)^2 = 1)
    (hquad : ∀ u : ι → ℂ, (∑ i, ‖u i‖ ^ 2) = 1 →
      ‖∑ i, ∑ j, (starRingEnd ℂ) (u i) * M i j * u j‖ ≤ 1)
    (z : ℂ) (hz : z.re = 0) : ‖stripKernel x M z‖ ≤ 1 := by
  classical
  let u : ι → ℂ := fun i => (x i : ℂ) * Complex.exp (-(Real.log (x i) : ℂ) * z)
  have hu (i : ι) : ‖u i‖ = x i := by
    simp [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx i),
      Complex.norm_exp, Complex.mul_re, hz]
  have hun : ∑ i, ‖u i‖ ^ 2 = 1 := by simpa only [hu] using hn
  have hcz : (starRingEnd ℂ) z = -z := by
    apply Complex.ext <;> simp [hz]
  have hcu (i : ι) : (starRingEnd ℂ) (u i) =
      (x i : ℂ) * Complex.exp ((Real.log (x i) : ℂ) * z) := by
    dsimp [u]
    rw [map_mul, ← Complex.exp_conj, map_mul]
    simp [hcz]
  have heq : stripKernel x M z =
      ∑ i, ∑ j, (starRingEnd ℂ) (u i) * M i j * u j := by
    unfold stripKernel
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hcu]
    unfold kernelTerm
    dsimp [u]
    rw [show ((Real.log (x i) - Real.log (x j) : ℝ) : ℂ) * z =
      (Real.log (x i) : ℂ) * z + -(Real.log (x j) : ℂ) * z by push_cast; ring,
      Complex.exp_add]
    ring
  rw [heq]
  exact hquad u hun

/-- Finite compression estimate, now with explicit matrix sums and boundary proofs.
The three matrix assumptions are isolated, not assumed for the official theorem. -/
theorem finiteCompressionDerivative (x : ι → ℝ) (M : ι → ι → ℂ) (g : ℝ)
    (hg : 1 ≤ g) (hx : ∀ i, 0 ≤ x i) (hn : ∑ i, (x i)^2 = 1)
    (hrow : ∀ i, ∑ j, ‖M i j‖ ≤ g)
    (hcol : ∀ j, ∑ i, ‖M i j‖ ≤ g)
    (hquad : ∀ u : ι → ℂ, (∑ i, ‖u i‖ ^ 2) = 1 →
      ‖∑ i, ∑ j, (starRingEnd ℂ) (u i) * M i j * u j‖ ≤ 1) :
    ‖∑ i, ∑ j, (x i : ℂ) * (x j : ℂ) * M i j *
      ((Real.log (x i) - Real.log (x j) : ℝ) : ℂ)‖ ≤ 2 * Real.sqrt g := by
  obtain ⟨B, hB⟩ := stripKernel_bounded x M hx
  have hd : Differentiable ℂ (stripKernel x M) :=
    fun z => (stripKernel_hasDerivAt x M z).differentiableAt
  have hh := halfStripDerivative (stripKernel x M) g B hg hd hB
    (stripKernel_middle x M hx hn hquad)
    (stripKernel_right x M g hx hn hrow)
    (stripKernel_left x M g hx hn hcol)
  rw [(stripKernel_hasDerivAt x M 0).deriv] at hh
  simpa [kernelTerm] using hh

#print axioms finiteCompressionDerivative
end FiniteCompression


section MatrixBridge
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace
open Matrix

variable {ι p q m : Type*}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype p] [DecidableEq p]
variable [Fintype q] [DecidableEq q]
variable [Fintype m] [DecidableEq m]

/-- An isometric embedding cannot increase the Euclidean operator norm. -/
theorem orthonormalColumns_norm_le_one (E : Matrix p ι ℂ)
    (hE : Eᴴ * E = 1) : ‖E‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self E
  rw [hE] at h
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp
  nlinarith [norm_nonneg E]

theorem compress_norm_le_one (E : Matrix p ι ℂ) (H : Matrix p p ℂ)
    (hE : Eᴴ * E = 1) (hH : ‖H‖ ≤ 1) : ‖Eᴴ * H * E‖ ≤ 1 := by
  have he := orthonormalColumns_norm_le_one E hE
  calc
    ‖Eᴴ * H * E‖ ≤ ‖Eᴴ * H‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Eᴴ‖ * ‖H‖) * ‖E‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      calc
        ‖E‖ * ‖H‖ * ‖E‖ ≤ (1 : ℝ) * 1 * 1 := by gcongr
        _ = 1 := by norm_num

theorem hermitian_row_bound_of_col (M : Matrix ι ι ℂ) (g : ℝ)
    (hM : M.IsHermitian) (hcol : ∀ j, ∑ i, ‖M i j‖ ≤ g) :
    ∀ i, ∑ j, ‖M i j‖ ≤ g := by
  intro i
  calc
    (∑ j, ‖M i j‖) = ∑ j, ‖M j i‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← hM.apply i j, norm_star]
    _ ≤ g := hcol i

theorem quadratic_form_norm_le_one (M : Matrix ι ι ℂ) (hM : ‖M‖ ≤ 1)
    (u : ι → ℂ) (hu : ∑ i, ‖u i‖ ^ 2 = 1) :
    ‖∑ i, ∑ j, (starRingEnd ℂ) (u i) * M i j * u j‖ ≤ 1 := by
  let v : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm u
  let w : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm (M *ᵥ v)
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact hu
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have hw : ‖w‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_mulVec M v
    change ‖w‖ ≤ ‖M‖ * ‖v‖ at h
    rw [hv, mul_one] at h
    exact h.trans hM
  calc
    ‖∑ i, ∑ j, (starRingEnd ℂ) (u i) * M i j * u j‖ =
        ‖⟪v, w⟫_ℂ‖ := by
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (∑ i, ∑ j, (starRingEnd ℂ) (u i) * M i j * u j) =
        ∑ i, (∑ j, M i j * u j) * star (u i)
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change star (u i) * M i j * u j = M i j * u j * star (u i)
      ring
    _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm v w
    _ ≤ 1 := by simpa [hv] using hw

/-- Identity on ancillary factors, allowing any regrouping of the indices. -/
noncomputable def blockLift (V : Matrix p p ℂ) (e : m ≃ p × q) : Matrix m m ℂ :=
  fun i j => if (e i).2 = (e j).2 then V (e i).1 (e j).1 else 0

theorem blockLift_mulVec (V : Matrix p p ℂ) (e : m ≃ p × q)
    (x : m → ℂ) (i : p) (j : q) :
    (blockLift V e *ᵥ x) (e.symm (i,j)) =
      (V *ᵥ (fun k => x (e.symm (k,j)))) i := by
  classical
  change (∑ l : m, blockLift V e (e.symm (i,j)) l * x l) =
    ∑ k : p, V i k * x (e.symm (k,j))
  rw [← Equiv.sum_comp e.symm (fun l : m => blockLift V e (e.symm (i,j)) l * x l)]
  simp [blockLift, Fintype.sum_prod_type, ite_mul, eq_comm]

theorem blockLift_norm_le (V : Matrix p p ℂ) (e : m ≃ p × q) :
    ‖blockLift V e‖ ≤ ‖V‖ := by
  classical
  let K := blockLift V e
  change ‖K‖ ≤ ‖V‖
  rw [← Matrix.l2_opNorm_toEuclideanCLM K]
  let T : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m :=
    Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) K
  change ‖T‖ ≤ ‖V‖
  refine T.opNorm_le_bound (norm_nonneg V) ?_
  intro x
  let y : EuclideanSpace ℂ m := T x
  change ‖y‖ ≤ ‖V‖ * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg y) (mul_nonneg (norm_nonneg V) (norm_nonneg x))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hs (j : q) :
      (∑ i : p, ‖(V *ᵥ (fun k => x (e.symm (k,j)))) i‖ ^ 2) ≤
        ‖V‖ ^ 2 * ∑ i : p, ‖x (e.symm (i,j))‖ ^ 2 := by
    let z : EuclideanSpace ℂ p :=
      (EuclideanSpace.equiv p ℂ).symm (fun k => x (e.symm (k,j)))
    let w : EuclideanSpace ℂ p := (EuclideanSpace.equiv p ℂ).symm (V *ᵥ z)
    have hw : ‖w‖ ≤ ‖V‖ * ‖z‖ := Matrix.l2_opNorm_mulVec V z
    have hw2 := (sq_le_sq₀ (norm_nonneg w)
      (mul_nonneg (norm_nonneg V) (norm_nonneg z))).mpr hw
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hw2
    exact hw2
  have hy (i : m) : y i = (K *ᵥ x) i := by
    change (WithLp.ofLp ((Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) K) x)) i = _
    rw [Matrix.ofLp_toEuclideanCLM]
  calc
    (∑ i : m, ‖y i‖ ^ 2) =
        ∑ j : q, ∑ i : p, ‖(V *ᵥ (fun k => x (e.symm (k,j)))) i‖ ^ 2 := by
      rw [← Equiv.sum_comp e.symm (fun i : m => ‖y i‖ ^ 2), Fintype.sum_prod_type,
        Finset.sum_comm]
      simp_rw [hy, K, blockLift_mulVec]
    _ ≤ ∑ j : q, ‖V‖ ^ 2 * ∑ i : p, ‖x (e.symm (i,j))‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => hs j
    _ = ‖V‖ ^ 2 * ∑ i : m, ‖x i‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      calc
        (∑ i : p, ∑ j : q, ‖x (e.symm (i,j))‖ ^ 2) =
            ∑ ij : p × q, ‖x (e.symm ij)‖ ^ 2 := by rw [Fintype.sum_prod_type]
        _ = ∑ i : m, ‖x i‖ ^ 2 := Equiv.sum_comp e.symm (fun i : m => ‖x i‖ ^ 2)

#print axioms orthonormalColumns_norm_le_one
#print axioms compress_norm_le_one
#print axioms hermitian_row_bound_of_col
#print axioms quadratic_form_norm_le_one
#print axioms blockLift_mulVec
#print axioms blockLift_norm_le
end MatrixBridge


section SchmidtBridge
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Matrix

variable {m n k : Type*}
variable [Fintype m] [DecidableEq m]
variable [Fintype n] [DecidableEq n]
variable [Fintype k] [DecidableEq k]

/-- Diagonal of the left Gram matrix in terms of amplitude norms. -/
theorem gram_diag_re (A : Matrix m n ℂ) (i : m) :
    ((A * Aᴴ) i i).re = ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.mul_apply]
  change Complex.reCLM (∑ j, A i j * star (A i j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (A i j * (starRingEnd ℂ) (A i j)).re = _
  have h := congrArg Complex.re (Complex.mul_conj' (A i j))
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using h

theorem gram_eigenvalues_sum (A : Matrix m n ℂ) :
    (∑ i, (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i) =
      ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  let h := Matrix.isHermitian_mul_conjTranspose_self A
  have ht := h.trace_eq_sum_eigenvalues
  calc
    (∑ i, h.eigenvalues i) =
        Complex.reCLM (∑ i, (h.eigenvalues i : ℂ)) := by simp [map_sum]
    _ = Complex.reCLM (A * Aᴴ).trace := congrArg Complex.reCLM ht.symm
    _ = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
      unfold Matrix.trace
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => gram_diag_re A i)

theorem leftSchmidtRows (A : Matrix m n ℂ) :
    ∃ U : Matrix m m ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (Uᴴ * A) * (Uᴴ * A)ᴴ =
        Matrix.diagonal (fun i => ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i : ℂ)) := by
  let h := Matrix.isHermitian_mul_conjTranspose_self A
  let U := h.eigenvectorUnitary
  refine ⟨(U : Matrix m m ℂ), ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self U
  · exact Unitary.coe_mul_star_self U
  · have hd := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hd
    change (U : Matrix m m ℂ)ᴴ * (A * Aᴴ) * (U : Matrix m m ℂ) =
      Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) at hd
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.mul_assoc] using hd

noncomputable def colL2 (A : Matrix m n ℂ) (j : n) : ℝ :=
  Real.sqrt (∑ i, ‖A i j‖ ^ 2)

noncomputable def rowL2 (A : Matrix m n ℂ) (i : m) : ℝ :=
  Real.sqrt (∑ j, ‖A i j‖ ^ 2)

theorem colL2_le_opNorm (A : Matrix m n ℂ) (j : n) : colL2 A j ≤ ‖A‖ := by
  classical
  let v : EuclideanSpace ℂ n :=
    (EuclideanSpace.equiv n ℂ).symm (Pi.single j 1)
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i, ‖(Pi.single j (1 : ℂ) : n → ℂ) i‖ ^ 2) = 1
    simp [Pi.single_apply, apply_ite]
  have h := Matrix.l2_opNorm_mulVec A v
  rw [hv, mul_one, EuclideanSpace.norm_eq] at h
  change Real.sqrt (∑ i, ‖(A *ᵥ Pi.single j 1) i‖ ^ 2) ≤ ‖A‖ at h
  simpa [colL2, Matrix.mulVec_single_one] using h

theorem rowL2_mul_le (A : Matrix m n ℂ) (Y : Matrix n k ℂ) (i : m) :
    rowL2 (A * Y) i ≤ ‖Y‖ * rowL2 A i := by
  let v : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (fun j => star (A i j))
  let w : EuclideanSpace ℂ k := (EuclideanSpace.equiv k ℂ).symm (Yᴴ *ᵥ v)
  have hv : ‖v‖ = rowL2 A i := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ j, ‖star (A i j)‖ ^ 2) = _
    simp [rowL2, norm_star]
  have hentry (j : k) : w j = star ((A * Y) i j) := by
    change (∑ l, star (Y l j) * star (A i l)) = star (∑ l, A i l * Y l j)
    simp [star_sum, star_mul]
  have hw : ‖w‖ = rowL2 (A * Y) i := by
    rw [EuclideanSpace.norm_eq]
    simp [rowL2, hentry, norm_star]
  have h := Matrix.l2_opNorm_mulVec Yᴴ v
  change ‖w‖ ≤ ‖Yᴴ‖ * ‖v‖ at h
  rwa [hw, Matrix.l2_opNorm_conjTranspose, hv] at h

theorem diagonalProduct_le (E : Matrix k m ℂ) (F : Matrix m k ℂ) :
    (∑ i, ‖(E * F) i i‖) ≤ ∑ j, colL2 E j * rowL2 F j := by
  calc
    (∑ i, ‖(E * F) i i‖) ≤ ∑ i, ∑ j, ‖E i j‖ * ‖F j i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.mul_apply]
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => E i j * F j i)
    _ = ∑ j, ∑ i, ‖E i j‖ * ‖F j i‖ := Finset.sum_comm
    _ ≤ ∑ j, colL2 E j * rowL2 F j := by
      apply Finset.sum_le_sum
      intro j _
      exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖E i j‖) (fun i => ‖F j i‖)

/-- Nuclear diagonal bound for arbitrary contractions; a direct consequence
of left Gram diagonalization and Cauchy--Schwarz. -/
theorem diagonalCompression_le_schmidtSum (A : Matrix m n ℂ)
    (X : Matrix m k ℂ) (Y : Matrix n k ℂ) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    (∑ i, ‖(Xᴴ * A * Y) i i‖) ≤
      ∑ j, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues j) := by
  obtain ⟨U, hU, hU', hD⟩ := leftSchmidtRows A
  let D : Matrix m n ℂ := Uᴴ * A
  let E : Matrix k m ℂ := Xᴴ * U
  let F : Matrix m k ℂ := D * Y
  have hUnorm : ‖U‖ ≤ 1 := orthonormalColumns_norm_le_one U hU
  have hEnorm : ‖E‖ ≤ 1 := by
    calc
      ‖E‖ ≤ ‖Xᴴ‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖X‖ * ‖U‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ 1 := by
        calc
          ‖X‖ * ‖U‖ ≤ (1 : ℝ) * 1 := by gcongr
          _ = 1 := by norm_num
  have hrow (j : m) : rowL2 D j =
      Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues j) := by
    have hh := gram_diag_re D j
    change D * Dᴴ = _ at hD
    rw [hD, Matrix.diagonal_apply_eq, Complex.ofReal_re] at hh
    rw [rowL2, ← hh]
  have hF (j : m) : rowL2 F j ≤ rowL2 D j := by
    calc
      rowL2 F j ≤ ‖Y‖ * rowL2 D j := rowL2_mul_le D Y j
      _ ≤ 1 * rowL2 D j :=
        mul_le_mul_of_nonneg_right hY (Real.sqrt_nonneg _)
      _ = rowL2 D j := one_mul _
  have hEF : E * F = Xᴴ * A * Y := by
    dsimp [E, F, D]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ (A * Y), hU', Matrix.one_mul]
  calc
    (∑ i, ‖(Xᴴ * A * Y) i i‖) =
        ∑ i, ‖(E * F) i i‖ := by rw [hEF]
    _ ≤ ∑ j, colL2 E j * rowL2 F j := diagonalProduct_le E F
    _ ≤ ∑ j, rowL2 D j := by
      apply Finset.sum_le_sum
      intro j _
      have hc := (colL2_le_opNorm E j).trans hEnorm
      calc
        colL2 E j * rowL2 F j ≤ 1 * rowL2 F j :=
          mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
        _ = rowL2 F j := one_mul _
        _ ≤ rowL2 D j := hF j
    _ = _ := Finset.sum_congr rfl (fun j _ => hrow j)

#print axioms gram_eigenvalues_sum
#print axioms leftSchmidtRows
#print axioms diagonalCompression_le_schmidtSum
end SchmidtBridge


section EntropyRateBridge
open scoped BigOperators Matrix Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The antisymmetry of the imaginary part converts the logarithmic
commutator sum into the usual von Neumann entropy rate expression. -/
theorem logarithmic_sum_im (x : ι → ℝ) (M : Matrix ι ι ℂ)
    (hM : M.IsHermitian) :
    (∑ i, ∑ j, (x i : ℂ) * (x j : ℂ) * M i j *
      ((Real.log (x i) - Real.log (x j) : ℝ) : ℂ)).im =
      2 * ∑ i, ∑ j, x i * x j * (M i j).im * Real.log (x i) := by
  let A : ℝ := ∑ i, ∑ j, x i * x j * (M i j).im * Real.log (x i)
  let B : ℝ := ∑ i, ∑ j, x i * x j * (M i j).im * Real.log (x j)
  have hskew (i j : ι) : (M j i).im = -(M i j).im := by
    have h := congrArg Complex.im (hM.apply j i)
    simpa using h.symm
  have hB : B = -A := by
    calc
      B = ∑ i, ∑ j, x j * x i * (M j i).im * Real.log (x i) := by
        unfold B
        exact Finset.sum_comm
      _ = ∑ i, ∑ j, -(x i * x j * (M i j).im * Real.log (x i)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hskew]
        ring
      _ = -A := by simp [A, Finset.sum_neg_distrib]
  have hterm (i j : ι) :
      ((x i : ℂ) * (x j : ℂ) * M i j *
        ((Real.log (x i) - Real.log (x j) : ℝ) : ℂ)).im =
      x i * x j * (M i j).im * (Real.log (x i) - Real.log (x j)) := by
    simp [Complex.mul_im, Complex.mul_re]
    <;> ring
  calc
    (∑ i, ∑ j, (x i : ℂ) * (x j : ℂ) * M i j *
      ((Real.log (x i) - Real.log (x j) : ℝ) : ℂ)).im = A - B := by
      change Complex.imCLM (∑ i, ∑ j, (x i : ℂ) * (x j : ℂ) * M i j *
        ((Real.log (x i) - Real.log (x j) : ℝ) : ℂ)) = _
      simp only [map_sum, Complex.imCLM_apply, hterm, mul_sub, Finset.sum_sub_distrib, A, B]
    _ = 2 * A := by rw [hB]; ring

theorem matrixEntropyRateBound (x : ι → ℝ) (M : Matrix ι ι ℂ) (g : ℝ)
    (hg : 1 ≤ g) (hx : ∀ i, 0 ≤ x i) (hn : ∑ i, (x i)^2 = 1)
    (hM : M.IsHermitian) (hop : ‖M‖ ≤ 1)
    (hcol : ∀ j, ∑ i, ‖M i j‖ ≤ g) :
    |(-4 : ℝ) * ∑ i, ∑ j, x i * x j * (M i j).im * Real.log (x i)| ≤
      4 * Real.sqrt g := by
  have hrow := hermitian_row_bound_of_col M g hM hcol
  have hnorm := finiteCompressionDerivative x M g hg hx hn hrow hcol
    (quadratic_form_norm_le_one M hop)
  have hi := (Complex.abs_im_le_norm
    (∑ i, ∑ j, (x i : ℂ) * (x j : ℂ) * M i j *
      ((Real.log (x i) - Real.log (x j) : ℝ) : ℂ))).trans hnorm
  rw [logarithmic_sum_im x M hM, abs_mul] at hi
  norm_num at hi
  rw [abs_mul]
  norm_num
  linarith

/-- Uniform epsilon statement at the level of the explicit matrix rate.
Connecting the official entropy derivative to this expression is still
a separate mathematical formalization obligation. -/
theorem matrixEntropyRateCrossover (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ d : ℕ, D ≤ d →
    ∀ x : ι → ℝ, ∀ M : Matrix ι ι ℂ,
      (∀ i, 0 ≤ x i) → (∑ i, (x i)^2 = 1) →
      M.IsHermitian → ‖M‖ ≤ 1 →
      (∀ j, ∑ i, ‖M i j‖ ≤ Real.log (d : ℝ)) →
      |(-4 : ℝ) * ∑ i, ∑ j, x i * x j * (M i j).im * Real.log (x i)| ≤
        ε * Real.log (d : ℝ) := by
  obtain ⟨D, hD, h⟩ := sqrtCrossover 4 ε (by norm_num) hε
  refine ⟨D, hD, ?_⟩
  intro d hd x M hx hn hM hop hcol
  exact (matrixEntropyRateBound x M _ (h d hd).1 hx hn hM hop hcol).trans (h d hd).2

#print axioms logarithmic_sum_im
#print axioms matrixEntropyRateBound
#print axioms matrixEntropyRateCrossover
end EntropyRateBridge


section EntropyScalarRemainder
open scoped BigOperators

/-- Global quadratic remainder at a strictly positive reference eigenvalue.
The comparison at zero needs a different estimate. -/
theorem positiveEntropy_remainder (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    0 ≤ y * Real.log y - x * Real.log x - (Real.log x + 1) * (y - x) ∧
    y * Real.log y - x * Real.log x - (Real.log x + 1) * (y - x)
      ≤ (y - x)^2 / x := by
  rcases eq_or_lt_of_le hy with rfl | hy
  · simp only [zero_mul, zero_sub]
    constructor
    · nlinarith
    · rw [show (-x)^2 / x = x by field_simp [hx.ne'] <;> ring]
      nlinarith
  · let u := y / x
    have hu : 0 < u := div_pos hy hx
    have hyu : y = x * u := by dsimp [u]; field_simp [hx.ne'] <;> ring
    have hl : Real.log y = Real.log x + Real.log u := by
      conv_lhs => rw [hyu]
      exact Real.log_mul hx.ne' hu.ne'
    have he : y * Real.log y - x * Real.log x -
        (Real.log x + 1) * (y - x) =
          x * (u * Real.log u - u + 1) := by
      rw [hl, hyu]
      ring
    rw [he]
    constructor
    · exact mul_nonneg hx.le (by linarith [Real.self_sub_one_le_mul_log hu.le])
    · have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) hu.le
      have hq : u * Real.log u - u + 1 ≤ (u - 1)^2 := by nlinarith
      calc
        x * (u * Real.log u - u + 1) ≤ x * (u - 1)^2 :=
          mul_le_mul_of_nonneg_left hq hx.le
        _ = (y - x)^2 / x := by rw [hyu]; field_simp [hx.ne'] <;> ring

/-- At zero, the scalar entropy is little-o of the square root.
A power bound with no logarithm or real power remains useful for spectral sums. -/
theorem smallEntropy_root_bound (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    |y * Real.log y| ≤ 4 * Real.sqrt y * Real.sqrt (Real.sqrt y) := by
  rcases eq_or_lt_of_le hy with rfl | hy
  · simp
  let a := Real.sqrt y
  let b := Real.sqrt a
  have ha0 : 0 < a := Real.sqrt_pos.2 hy
  have hb0 : 0 < b := Real.sqrt_pos.2 ha0
  have ha2 : a^2 = y := Real.sq_sqrt hy.le
  have hb2 : b^2 = a := Real.sq_sqrt ha0.le
  have hb4 : b^4 = y := by rw [show b^4 = (b^2)^2 by ring, hb2, ha2]
  have hl : Real.log y = 4 * Real.log b := by
    rw [← hb4, Real.log_pow]
    norm_num
  have hlog : - Real.log b ≤ b⁻¹ - 1 := by
    simpa only [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.mpr hb0)
  have hlog' : b * (- Real.log b) ≤ 1 := by
    calc
      b * (- Real.log b) ≤ b * (b⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hlog hb0.le
      _ = 1 - b := by field_simp [hb0.ne'] <;> ring
      _ ≤ 1 := by linarith
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hy.le (Real.log_nonpos hy.le hy1)), hl]
  change -(y * (4 * Real.log b)) ≤ 4 * a * b
  rw [← hb4, ← hb2]
  calc
    -(b^4 * (4 * Real.log b)) = (4 * b^3) * (b * (- Real.log b)) := by ring
    _ ≤ (4 * b^3) * 1 := mul_le_mul_of_nonneg_left hlog' (by positivity)
    _ = 4 * b^2 * b := by ring

/-- An epsilon version, valid uniformly over the unit interval. -/
theorem zeroEntropy_remainder (ε y : ℝ) (hε : 0 < ε) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    |y * Real.log y| ≤ ε * Real.sqrt y + (4 / ε) * y := by
  let a := Real.sqrt y
  let b := Real.sqrt a
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2 = y := Real.sq_sqrt hy
  have hb2 : b^2 = a := Real.sq_sqrt ha
  have h : 4 * b ≤ ε + (4 / ε) * a := by
    have hsq : 0 ≤ (2*b - ε)^2 := sq_nonneg _
    have hh : 4*b*ε ≤ ε*ε + 4*a := by nlinarith [hb2]
    have hm : (ε + (4 / ε) * a) * ε = ε*ε + 4*a := by
      field_simp [hε.ne']
    apply (mul_le_mul_iff_of_pos_right hε).mp
    rw [hm]
    exact hh
  calc
    |y * Real.log y| ≤ 4 * a * b := smallEntropy_root_bound y hy hy1
    _ = a * (4 * b) := by ring
    _ ≤ a * (ε + (4 / ε) * a) := mul_le_mul_of_nonneg_left h ha
    _ = ε * Real.sqrt y + (4 / ε) * y := by
      change a * (ε + 4 / ε * a) = ε * a + 4 / ε * y
      rw [← ha2]
      ring

#print axioms positiveEntropy_remainder
#print axioms smallEntropy_root_bound
#print axioms zeroEntropy_remainder
end EntropyScalarRemainder


section WeightedEntropy
open scoped BigOperators Topology
open Filter Asymptotics
variable {ι : Type*} [Fintype ι]

/-- A probability-weighted logarithmic remainder, with no eigenvalue ordering. -/
theorem weightedPositiveRemainder (w p : ι → ℝ) (a : ℝ) (ha : 0 < a)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, w i = 1) :
    |(∑ i, w i * (p i * Real.log (p i))) - a * Real.log a -
       (Real.log a + 1) * ((∑ i, w i * p i) - a)| ≤
      (∑ i, w i * (p i - a)^2) / a := by
  classical
  let R : ι → ℝ := fun i =>
    p i * Real.log (p i) - a * Real.log a - (Real.log a + 1) * (p i - a)
  have heq : (∑ i, w i * (p i * Real.log (p i))) - a * Real.log a -
      (Real.log a + 1) * ((∑ i, w i * p i) - a) = ∑ i, w i * R i := by
    have hterm (i : ι) : w i * R i =
        w i * (p i * Real.log (p i)) - w i * (a * Real.log a) -
          (Real.log a + 1) * (w i * p i - w i * a) := by
      dsimp [R]
      ring
    have hconst (b : ℝ) : (∑ i, w i * b) = b := by rw [← Finset.sum_mul, hn, one_mul]
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hconst (a * Real.log a), hconst a]
  rw [heq, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (positiveEntropy_remainder a (p i) ha (hp i)).1)]
  calc
    (∑ i, w i * R i) ≤ ∑ i, w i * ((p i - a)^2 / a) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (positiveEntropy_remainder a (p i) ha (hp i)).2 (hw i)
    _ = _ := by simp_rw [← mul_div_assoc, ← Finset.sum_div]

theorem weightedSqrt_le (w p : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, w i = 1) :
    (∑ i, w i * Real.sqrt (p i)) ≤ Real.sqrt (∑ i, w i * p i) := by
  classical
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * Real.sqrt (p i))
  have h1 (i : ι) : Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (p i)) =
      w i * Real.sqrt (p i) := by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have h2 (i : ι) : (Real.sqrt (w i) * Real.sqrt (p i))^2 = w i * p i := by
    rw [mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hp i)]
  simp_rw [h1, Real.sq_sqrt (hw _), h2, hn, Real.sqrt_one, one_mul] at h
  exact h

theorem weightedZeroRemainder (w p : ι → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hn : ∑ i, w i = 1) :
    |∑ i, w i * (p i * Real.log (p i))| ≤
      ε * Real.sqrt (∑ i, w i * p i) + (4 / ε) * (∑ i, w i * p i) := by
  classical
  calc
    |∑ i, w i * (p i * Real.log (p i))| ≤
        ∑ i, w i * |p i * Real.log (p i)| := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw _)] using
        norm_sum_le Finset.univ (fun i => w i * (p i * Real.log (p i)))
    _ ≤ ∑ i, w i * (ε * Real.sqrt (p i) + (4 / ε) * p i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (zeroEntropy_remainder ε (p i) hε (hp i) (hp1 i)) (hw i)
    _ = ε * (∑ i, w i * Real.sqrt (p i)) + (4 / ε) * (∑ i, w i * p i) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1 <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intros <;> ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (weightedSqrt_le w p hw hp hn) hε.le) le_rfl

/-- The positive-row remainder is little-o whenever the variance is little-o. -/
theorem weightedPositive_hasDerivAt (w p : ℝ → ι → ℝ) (a b : ℝ)
    (ha : 0 < a) (hw : ∀ t i, 0 ≤ w t i) (hp : ∀ t i, 0 ≤ p t i)
    (hn : ∀ t, ∑ i, w t i = 1)
    (h0 : (∑ i, w 0 i * (p 0 i * Real.log (p 0 i))) = a * Real.log a)
    (hm0 : (∑ i, w 0 i * p 0 i) = a)
    (hm : HasDerivAt (fun t => ∑ i, w t i * p t i) b 0)
    (hv : (fun t : ℝ => ∑ i, w t i * (p t i - a)^2) =o[𝓝 0] (fun t => t)) :
    HasDerivAt (fun t => ∑ i, w t i * (p t i * Real.log (p t i)))
      ((Real.log a + 1) * b) 0 := by
  let f : ℝ → ℝ := fun t => ∑ i, w t i * (p t i * Real.log (p t i))
  let m : ℝ → ℝ := fun t => ∑ i, w t i * p t i
  let r : ℝ → ℝ := fun t => f t - a * Real.log a - (Real.log a + 1) * (m t - a)
  have hR : r =o[𝓝 0] (fun t : ℝ => t) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hv.def (show 0 < c * a by positivity)] with t ht
    have h := weightedPositiveRemainder (w t) (p t) a ha (hw t) (hp t) (hn t)
    have hnon : 0 ≤ ∑ i, w t i * (p t i - a)^2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw t i) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnon] at ht
    change ‖r t‖ ≤ c * ‖t‖
    rw [Real.norm_eq_abs]
    exact h.trans ((div_le_iff₀ ha).mpr (by nlinarith [ht, norm_nonneg t]))
  have hr0 : r 0 = 0 := by simp [r, f, m, h0, hm0]
  have hrd : HasDerivAt r 0 0 := by
    apply HasDerivAt.of_isLittleO
    simpa [hr0] using hR
  have hmd : HasDerivAt m b 0 := hm
  have h1 := hrd.add (((hmd.sub_const a).const_mul (Real.log a + 1)).add_const (a * Real.log a))
  convert h1 using 1
  · ext t
    simp [r]
    ring
  · ring

/-- No differentiability of individual eigenvalues is used for a zero row.
The moment is quadratic while its square root is at most linear in time. -/
theorem weightedZero_hasDerivAt (w p : ℝ → ι → ℝ)
    (hw : ∀ t i, 0 ≤ w t i) (hp : ∀ t i, 0 ≤ p t i) (hp1 : ∀ t i, p t i ≤ 1)
    (hn : ∀ t, ∑ i, w t i = 1)
    (h0 : (∑ i, w 0 i * (p 0 i * Real.log (p 0 i))) = 0)
    (hm : (fun t : ℝ => ∑ i, w t i * p t i) =o[𝓝 0] (fun t => t))
    (hs : (fun t : ℝ => Real.sqrt (∑ i, w t i * p t i)) =O[𝓝 0] (fun t => t)) :
    HasDerivAt (fun t => ∑ i, w t i * (p t i * Real.log (p t i))) 0 0 := by
  obtain ⟨C, hC⟩ := hs.isBigOWith
  have hC' : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply HasDerivAt.of_isLittleO
  simp only [h0, sub_zero, smul_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ := c / (2 * max 1 C)
  have hδ : 0 < δ := div_pos hc (by positivity)
  have hδC : δ * max 1 C = c / 2 := by
    dsimp [δ]
    field_simp [hC'.ne']
  have hμ : 0 < c * δ / 8 := by positivity
  filter_upwards [hC.bound, hm.def hμ] with t htC htM
  have hh := weightedZeroRemainder (w t) (p t) δ hδ (hw t) (hp t) (hp1 t) (hn t)
  have hM : 0 ≤ ∑ i, w t i * p t i := Finset.sum_nonneg fun i _ => mul_nonneg (hw t i) (hp t i)
  rw [Real.norm_eq_abs, abs_of_nonneg hM] at htM
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at htC
  rw [Real.norm_eq_abs]
  refine hh.trans ?_
  have hC2 : Real.sqrt (∑ i, w t i * p t i) ≤ max 1 C * ‖t‖ :=
    htC.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hA := mul_le_mul_of_nonneg_left hC2 hδ.le
  have hB := mul_le_mul_of_nonneg_left htM (show 0 ≤ 4 / δ by positivity)
  have hA' : δ * Real.sqrt (∑ i, w t i * p t i) ≤ (c / 2) * ‖t‖ := by
    simpa only [← mul_assoc, hδC] using hA
  have hB' : (4 / δ) * (∑ i, w t i * p t i) ≤ (c / 2) * ‖t‖ := by
    refine hB.trans_eq ?_
    field_simp [hδ.ne']
    <;> ring
  linarith

#print axioms weightedPositiveRemainder
#print axioms weightedZeroRemainder
#print axioms weightedPositive_hasDerivAt
#print axioms weightedZero_hasDerivAt
end WeightedEntropy


section SchmidtFrame
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Matrix
variable {m n k : Type*}
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Fintype k] [DecidableEq k]

/-- A matrix with a diagonal Gram matrix bounded by one is a contraction. -/
theorem contraction_of_gram_diagonal (Y : Matrix n m ℂ) (q : m → ℂ)
    (h : Yᴴ * Y = Matrix.diagonal q) (hq : ∀ i, ‖q i‖ ≤ 1) : ‖Y‖ ≤ 1 := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self Y
  rw [h, Matrix.l2_opNorm_diagonal] at hh
  have hq' : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hq
  nlinarith [norm_nonneg Y]

/-- Zero rows are kept explicitly; their right Schmidt columns are zero.
This avoids any choice of an orthonormal completion in a smaller space. -/
noncomputable def rightSchmidtFrame (D : Matrix m n ℂ) (x : m → ℝ) : Matrix n m ℂ :=
  Matrix.of fun j i => star (D i j) / (x i : ℂ)

theorem zeroRow_of_gram_diagonal (D : Matrix m n ℂ) (x : m → ℝ)
    (hD : D * Dᴴ = Matrix.diagonal (fun i => (((x i)^2 : ℝ) : ℂ)))
    (i : m) (hi : x i = 0) : ∀ j, D i j = 0 := by
  intro j
  have h := gram_diag_re D i
  -- The diagonal is complex-valued; the squares are embedded in C.
  rw [hD, Matrix.diagonal_apply_eq, Complex.ofReal_re, hi] at h
  simp only [zero_pow (by decide : 2 ≠ 0)] at h
  have hz : ‖D i j‖ ^ 2 ≤ 0 := by
    calc
      ‖D i j‖ ^ 2 ≤ ∑ l, ‖D i l‖ ^ 2 :=
        Finset.single_le_sum (f := fun l => ‖D i l‖^2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
      _ = 0 := h.symm
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (D i j)])

theorem rightSchmidtFrame_star (D : Matrix m n ℂ) (x : m → ℝ) (i : m) (j : n) :
    star (rightSchmidtFrame D x j i) = D i j / (x i : ℂ) := by
  change (starRingEnd ℂ) ((starRingEnd ℂ) (D i j) / (x i : ℂ)) =
    D i j / (x i : ℂ)
  simp

theorem rightSchmidtFrame_gram (D : Matrix m n ℂ) (x : m → ℝ)
    (hD : D * Dᴴ = Matrix.diagonal (fun i => (((x i)^2 : ℝ) : ℂ))) :
    (rightSchmidtFrame D x)ᴴ * rightSchmidtFrame D x =
      Matrix.diagonal (fun i => if x i = 0 then 0 else 1) := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, rightSchmidtFrame_star]
  have he : (∑ l, D i l / (x i : ℂ) * rightSchmidtFrame D x l j) =
      (D * Dᴴ) i j / ((x i : ℂ) * (x j : ℂ)) := by
    rw [Matrix.mul_apply, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    change D i l / (x i : ℂ) * (star (D j l) / (x j : ℂ)) =
      (D i l * star (D j l)) / ((x i : ℂ) * (x j : ℂ))
    ring
  rw [he]
  rw [hD]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_pow]
    by_cases hi : x i = 0
    · simp [hi]
    · have hi' : (x i : ℂ) ≠ 0 := by exact_mod_cast hi
      simp [hi, pow_two, hi']
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem rightSchmidtFrame_norm_le (D : Matrix m n ℂ) (x : m → ℝ)
    (hD : D * Dᴴ = Matrix.diagonal (fun i => (((x i)^2 : ℝ) : ℂ))) :
    ‖rightSchmidtFrame D x‖ ≤ 1 := by
  classical
  apply contraction_of_gram_diagonal _ _ (rightSchmidtFrame_gram D x hD)
  intro i
  split_ifs <;> norm_num

theorem schmidtFrame_reconstruct (D : Matrix m n ℂ) (x : m → ℝ)
    (hD : D * Dᴴ = Matrix.diagonal (fun i => (((x i)^2 : ℝ) : ℂ))) :
    Matrix.diagonal (fun i => (x i : ℂ)) * (rightSchmidtFrame D x)ᴴ = D := by
  classical
  ext i j
  rw [Matrix.diagonal_mul, Matrix.conjTranspose_apply, rightSchmidtFrame_star]
  by_cases hi : x i = 0
  · simp [hi, zeroRow_of_gram_diagonal D x hD i hi j]
  · have hi' : (x i : ℂ) ≠ 0 := by exact_mod_cast hi
    field_simp [hi']

/-- Tensor products of corresponding columns (with right conjugation). -/
noncomputable def productFrame (X : Matrix m k ℂ) (Y : Matrix n k ℂ) :
    Matrix (m × n) k ℂ :=
  Matrix.of fun ij l => X ij.1 l * star (Y ij.2 l)

theorem productFrame_gram (X : Matrix m k ℂ) (Y : Matrix n k ℂ) (hX : Xᴴ * X = 1) :
    (productFrame X Y)ᴴ * productFrame X Y =
      Matrix.diagonal (fun i => star ((Yᴴ * Y) i i)) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, productFrame, Matrix.of_apply,
    star_mul, star_star, Fintype.sum_prod_type]
  have hf (a : m) (b : n) :
      (Y b i * star (X a i)) * (X a j * star (Y b j)) =
      (star (X a i) * X a j) * (Y b i * star (Y b j)) := by ring
  simp_rw [hf, ← Finset.mul_sum, ← Finset.sum_mul]
  change (Xᴴ * X) i j * (∑ b, Y b i * star (Y b j)) = _
  rw [hX]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.one_apply_eq, one_mul, Matrix.diagonal_apply_eq, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

/-- Version that includes zero columns. -/
theorem productFrame_norm_le_of_diag (X : Matrix m k ℂ) (Y : Matrix n k ℂ)
    (hX : Xᴴ * X = 1) (q : k → ℂ) (hY : Yᴴ * Y = Matrix.diagonal q)
    (hq : ∀ i, ‖q i‖ ≤ 1) : ‖productFrame X Y‖ ≤ 1 := by
  classical
  apply contraction_of_gram_diagonal _ _ (productFrame_gram X Y hX)
  intro i
  rw [hY, Matrix.diagonal_apply_eq, norm_star]
  exact hq i

theorem compress_norm_le_of_contraction (E : Matrix m k ℂ) (H : Matrix m m ℂ)
    (hE : ‖E‖ ≤ 1) (hH : ‖H‖ ≤ 1) : ‖Eᴴ * H * E‖ ≤ 1 := by
  calc
    ‖Eᴴ * H * E‖ ≤ ‖Eᴴ * H‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Eᴴ‖ * ‖H‖) * ‖E‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      calc
        ‖E‖ * ‖H‖ * ‖E‖ ≤ (1 : ℝ) * 1 * 1 := by gcongr
        _ = 1 := by norm_num

#print axioms rightSchmidtFrame_gram
#print axioms schmidtFrame_reconstruct
#print axioms productFrame_gram
#print axioms productFrame_norm_le_of_diag
#print axioms compress_norm_le_of_contraction
end SchmidtFrame


section SpectralMoments
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
open Matrix Filter Asymptotics
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

noncomputable def spectrumWeights (W : Matrix m m ℂ) (i j : m) : ℝ :=
  ‖W i j‖ ^ 2

theorem spectrumWeights_row (W : Matrix m m ℂ) (hW : W * Wᴴ = 1) (i : m) :
    ∑ j, spectrumWeights W i j = 1 := by
  have h := gram_diag_re W i
  rw [hW, Matrix.one_apply_eq, Complex.one_re] at h
  exact h.symm

theorem spectrumWeights_col (W : Matrix m m ℂ) (hW : Wᴴ * W = 1) (j : m) :
    ∑ i, spectrumWeights W i j = 1 := by
  have h := gram_diag_re Wᴴ j
  rw [Matrix.conjTranspose_conjTranspose, hW, Matrix.one_apply_eq, Complex.one_re] at h
  simpa [spectrumWeights, Matrix.conjTranspose_apply, norm_star] using h.symm

theorem spectrumMoment_diag (W : Matrix m m ℂ) (p : m → ℝ) (i : m) :
    ((W * Matrix.diagonal (fun j => (p j : ℂ)) * Wᴴ) i i).re =
      ∑ j, spectrumWeights W i j * p j := by
  rw [Matrix.mul_apply]
  change Complex.reCLM (∑ j, (W * Matrix.diagonal (fun j => (p j : ℂ))) i j * star (W i j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  change (W i j * (p j : ℂ) * star (W i j)).re = ‖W i j‖^2 * p j
  rw [show W i j * (p j : ℂ) * star (W i j) =
    W i j * star (W i j) * (p j : ℂ) by ring]
  have h := Complex.mul_conj' (W i j)
  change W i j * star (W i j) = (‖W i j‖ : ℂ)^2 at h
  rw [h, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Variance around an initial diagonal entry is controlled by the
squared row norm of the density-matrix perturbation, with no spectral
ordering or differentiability of eigenvectors. -/
theorem spectrumVariance_le (G W : Matrix m m ℂ) (a p : m → ℝ)
    (hW : Wᴴ * W = 1)
    (hG : G = W * Matrix.diagonal (fun j => (p j : ℂ)) * Wᴴ)
    (i : m) :
    (∑ j, spectrumWeights W i j * (p j - a i)^2) ≤
      ∑ j, ‖(G - Matrix.diagonal (fun j => (a j : ℂ))) i j‖ ^ 2 := by
  let D : Matrix m m ℂ := Matrix.diagonal (fun j => (a j : ℂ))
  let L := G - D
  have hWN := orthonormalColumns_norm_le_one W hW
  have hLW : L * W = W * Matrix.diagonal (fun j => (p j : ℂ)) - D * W := by
    dsimp [L]
    rw [Matrix.sub_mul, hG, Matrix.mul_assoc _ Wᴴ W, hW, Matrix.mul_one]
  have hentry (j : m) : (L * W) i j = W i j * ((p j - a i : ℝ) : ℂ) := by
    rw [hLW, Matrix.sub_apply, Matrix.mul_diagonal]
    dsimp [D]
    rw [Matrix.diagonal_mul]
    push_cast
    ring
  have hrow : rowL2 (L * W) i ≤ rowL2 L i := by
    calc
      rowL2 (L * W) i ≤ ‖W‖ * rowL2 L i := rowL2_mul_le L W i
      _ ≤ 1 * rowL2 L i := mul_le_mul_of_nonneg_right hWN (Real.sqrt_nonneg _)
      _ = _ := one_mul _
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mpr hrow
  unfold rowL2 at hs
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hs
  simp_rw [hentry, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hs
  exact hs

theorem weightedEntropy_at_reference (w p : m → ℝ) (a : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1)
    (hz : ∑ j, w j * (p j - a)^2 = 0) :
    (∑ j, w j * (p j * Real.log (p j))) = a * Real.log a := by
  classical
  have hterm (j : m) : w j * (p j - a)^2 = 0 := by
    exact le_antisymm ((Finset.single_le_sum
      (f := fun k => w k * (p k - a)^2)
      (fun k _ => mul_nonneg (hw k) (sq_nonneg _)) (Finset.mem_univ j)).trans_eq hz)
      (mul_nonneg (hw j) (sq_nonneg _))
  calc
    (∑ j, w j * (p j * Real.log (p j))) = ∑ j, w j * (a * Real.log a) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases mul_eq_zero.mp (hterm j) with hj | hj
      · simp [hj]
      · have hpa : p j = a := by nlinarith
        rw [hpa]
    _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

theorem weightedEntropy_sum_rows (W : Matrix m m ℂ) (hW : Wᴴ * W = 1)
    (p : m → ℝ) :
    (∑ i, ∑ j, spectrumWeights W i j * (p j * Real.log (p j))) =
      ∑ j, p j * Real.log (p j) := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, spectrumWeights_col W hW, one_mul]

theorem squareNorm_littleO {f : ℝ → ℂ} (hf : f =O[𝓝 0] (fun t : ℝ => t)) :
    (fun t => ‖f t‖ ^ 2) =o[𝓝 0] (fun t : ℝ => t) := by
  have h := hf.norm_left.mul hf.norm_left
  have h' : (fun t => ‖f t‖ ^ 2) =O[𝓝 0] (fun t : ℝ => t^2) := by
    simpa only [pow_two] using h
  exact h'.trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))

theorem rowSq_littleO (A : ℝ → Matrix m n ℂ)
    (hA : ∀ i j, (fun t => A t i j) =O[𝓝 0] (fun t : ℝ => t)) (i : m) :
    (fun t => ∑ j, ‖A t i j‖ ^ 2) =o[𝓝 0] (fun t : ℝ => t) := by
  exact IsLittleO.fun_sum fun j _ => squareNorm_littleO (hA i j)

theorem rowRoot_bigO (A : ℝ → Matrix m n ℂ)
    (hA : ∀ i j, (fun t => A t i j) =O[𝓝 0] (fun t : ℝ => t)) (i : m) :
    (fun t => rowL2 (A t) i) =O[𝓝 0] (fun t : ℝ => t) := by
  classical
  have hsum : (fun t => ∑ j, ‖A t i j‖) =O[𝓝 0] (fun t : ℝ => t) :=
    IsBigO.fun_sum fun j _ => (hA i j).norm_left
  refine (IsBigO.of_norm_le ?_).trans hsum
  intro t
  unfold rowL2
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_le_iff).2
  constructor
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)

#print axioms spectrumMoment_diag
#print axioms spectrumVariance_le
#print axioms weightedEntropy_at_reference
#print axioms rowSq_littleO
#print axioms rowRoot_bigO
end SpectralMoments


section GramEntropyDerivative
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
open Matrix Filter Asymptotics
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

noncomputable def gramRate (B C : Matrix m n ℂ) : Matrix m m ℂ := C * Bᴴ + B * Cᴴ

theorem gramEntry_hasDerivAt (B : ℝ → Matrix m n ℂ) (C : Matrix m n ℂ)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (C i j) 0) (i k : m) :
    HasDerivAt (fun t => (B t * (B t)ᴴ) i k) (gramRate (B 0) C i k) 0 := by
  classical
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hB i j).mul (hB k j).star)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, gramRate,
    Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using h

theorem gramRate_diag_re (B C : Matrix m n ℂ) (i : m) :
    (gramRate B C i i).re = 2 * ∑ j, (C i j * star (B i j)).re := by
  have he (j : n) : (B i j * star (C i j)).re = (C i j * star (B i j)).re := by
    simp [Complex.mul_re, Complex.mul_im]
    <;> ring
  change Complex.reCLM ((∑ j, C i j * star (B i j)) +
    ∑ j, B i j * star (C i j)) = _
  rw [map_add]
  simp only [map_sum, Complex.reCLM_apply, he, two_mul]

theorem gramRow_zero (B : Matrix m n ℂ) (a : m → ℝ)
    (h : B * Bᴴ = Matrix.diagonal (fun i => (a i : ℂ)))
    (i : m) (hi : a i = 0) : ∀ j, B i j = 0 := by
  intro j
  have hsum := gram_diag_re B i
  rw [h, Matrix.diagonal_apply_eq, Complex.ofReal_re, hi] at hsum
  have hh := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => ‖B i j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [← hsum] at hh
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (B i j)])

/-- This proves differentiability of the spectral entropy along an arbitrary
differentiable normalized amplitude path. The supplied spectral
decompositions need not be differentiable or continuous in time. -/
theorem gramEntropy_hasDerivAt (B : ℝ → Matrix m n ℂ) (C : Matrix m n ℂ)
    (p : ℝ → m → ℝ) (W : ℝ → Matrix m m ℂ) (a : m → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (C i j) 0)
    (hp : ∀ t i, 0 ≤ p t i) (hn : ∀ t, ∑ i, p t i = 1)
    (hW : ∀ t, (W t)ᴴ * W t = 1) (hW' : ∀ t, W t * (W t)ᴴ = 1)
    (hG : ∀ t, B t * (B t)ᴴ = W t * Matrix.diagonal (fun i => (p t i : ℂ)) * (W t)ᴴ)
    (h0 : B 0 * (B 0)ᴴ = Matrix.diagonal (fun i => (a i : ℂ))) :
    HasDerivAt (fun t => -(∑ j, p t j * Real.log (p t j)))
      (-(∑ i, Real.log (a i) * (gramRate (B 0) C i i).re)) 0 := by
  classical
  let w : m → ℝ → m → ℝ := fun i t j => spectrumWeights (W t) i j
  let G : ℝ → Matrix m m ℂ := fun t => B t * (B t)ᴴ
  let L : ℝ → Matrix m m ℂ := fun t => G t - G 0
  let R : m → ℝ := fun i => (gramRate (B 0) C i i).re
  have hw (i : m) : ∀ t j, 0 ≤ w i t j := fun _ _ => sq_nonneg _
  have hwrow (i : m) : ∀ t, ∑ j, w i t j = 1 := fun t => spectrumWeights_row (W t) (hW' t) i
  have hp1 (t : ℝ) (j : m) : p t j ≤ 1 := by
    calc
      p t j ≤ ∑ k, p t k := Finset.single_le_sum (fun k _ => hp t k) (Finset.mem_univ j)
      _ = 1 := hn t
  have hm (i : m) (t : ℝ) : (∑ j, w i t j * p t j) = (G t i i).re := by
    change _ = ((B t * (B t)ᴴ) i i).re
    rw [hG t]
    exact (spectrumMoment_diag (W t) (p t) i).symm
  have hm0 (i : m) : ∑ j, w i 0 j * p 0 j = a i := by
    rw [hm, show G 0 = _ from h0, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  have hmd (i : m) : HasDerivAt (fun t => ∑ j, w i t j * p t j) (R i) 0 := by
    have hh := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (gramEntry_hasDerivAt B C hB i i))
    change HasDerivAt (fun t => (G t i i).re) (R i) 0 at hh
    simpa only [hm] using hh
  have hL (i j : m) : (fun t => L t i j) =O[𝓝 0] (fun t : ℝ => t) := by
    simpa only [L, Matrix.sub_apply, sub_zero] using
      (gramEntry_hasDerivAt B C hB i j).isBigO_sub
  have hv (i : m) (t : ℝ) : (∑ j, w i t j * (p t j - a i)^2) ≤
      ∑ j, ‖L t i j‖ ^ 2 := by
    have hh := spectrumVariance_le (G t) (W t) a (p t) (hW t) (hG t) i
    simpa only [L, show G 0 = _ from h0] using hh
  have hf0 (i : m) : (∑ j, w i 0 j * (p 0 j * Real.log (p 0 j))) =
      a i * Real.log (a i) := by
    apply weightedEntropy_at_reference _ _ _ (hw i 0) (hwrow i 0)
    have hh := hv i 0
    simp [L] at hh
    exact le_antisymm hh (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw i 0 j) (sq_nonneg _))
  have hvar (i : m) : (fun t => ∑ j, w i t j * (p t j - a i)^2)
      =o[𝓝 0] (fun t : ℝ => t) := by
    refine (IsBigO.of_norm_le (g := fun t => ∑ j, ‖L t i j‖ ^ 2) ?_).trans_isLittleO
      (rowSq_littleO L hL i)
    intro t
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw i t j) (sq_nonneg _))]
    exact hv i t
  have hrow (i : m) : HasDerivAt (fun t => ∑ j, w i t j * (p t j * Real.log (p t j)))
      ((Real.log (a i) + 1) * R i) 0 := by
    rcases eq_or_lt_of_le (ha i) with hi | hi
    · have hi0 : a i = 0 := hi.symm
      have hzero := gramRow_zero (B 0) a h0 i hi0
      have hRi : R i = 0 := by
        dsimp [R]
        rw [gramRate_diag_re]
        simp [hzero]
      have hdiff (j : n) : (fun t => B t i j) =O[𝓝 0] (fun t : ℝ => t) := by
        simpa only [hzero j, sub_zero] using (hB i j).isBigO_sub
      have hmEq (t : ℝ) : (∑ j, w i t j * p t j) = ∑ j, ‖B t i j‖^2 := by
        rw [hm]
        exact gram_diag_re (B t) i
      have hmsmall : (fun t => ∑ j, w i t j * p t j) =o[𝓝 0] (fun t : ℝ => t) := by
        simp_rw [hmEq]
        exact IsLittleO.fun_sum fun j _ => squareNorm_littleO (hdiff j)
      have hroot : (fun t => Real.sqrt (∑ j, w i t j * p t j)) =O[𝓝 0] (fun t : ℝ => t) := by
        let A : ℝ → Matrix m n ℂ := fun t => Matrix.of fun k j => if k = i then B t k j else 0
        have hA (k : m) (j : n) : (fun t => A t k j) =O[𝓝 0] (fun t : ℝ => t) := by
          by_cases hk : k = i
          · subst k
            simpa [A] using hdiff j
          · simpa only [A, Matrix.of_apply, if_neg hk] using
              (isBigO_zero (fun t : ℝ => t) (𝓝 (0 : ℝ)) : (fun _ : ℝ => (0 : ℂ)) =O[𝓝 0] (fun t : ℝ => t))
        have hh := rowRoot_bigO A hA i
        simpa [A, rowL2, hmEq] using hh
      have hf00 : (∑ j, w i 0 j * (p 0 j * Real.log (p 0 j))) = 0 := by
        simpa [hi0] using hf0 i
      simpa only [hRi, mul_zero] using
        weightedZero_hasDerivAt (w i) p (hw i) hp hp1 (hwrow i) hf00 hmsmall hroot
    · exact weightedPositive_hasDerivAt (w i) p (a i) (R i) hi (hw i) hp
        (hwrow i) (hf0 i) (hm0 i) (hmd i) (hvar i)
  have hsumR : (∑ i, R i) = 0 := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hmd i)
    have he (t : ℝ) : (∑ i, ∑ j, w i t j * p t j) = 1 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      change (∑ j, (∑ i, spectrumWeights (W t) i j) * p t j) = 1
      simp_rw [spectrumWeights_col (W t) (hW t), one_mul]
      exact hn t
    simp_rw [he] at hh
    exact hh.unique (hasDerivAt_const 0 (1 : ℝ))
  have hf := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hrow i)).neg
  have he (t : ℝ) : (∑ i, ∑ j, w i t j * (p t j * Real.log (p t j))) =
      ∑ j, p t j * Real.log (p t j) := weightedEntropy_sum_rows (W t) (hW t) (p t)
  simp_rw [he, add_mul, one_mul, Finset.sum_add_distrib, hsumR, add_zero] at hf
  exact hf

#print axioms gramEntry_hasDerivAt
#print axioms gramRate_diag_re
#print axioms gramEntropy_hasDerivAt
end GramEntropyDerivative


section EvolutionBridge
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
open Matrix NormedSpace
variable {m n k : Type*}
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Fintype k] [DecidableEq k]

noncomputable def ampAct (H : Matrix (m × n) (m × n) ℂ) (A : Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j => (H *ᵥ (fun q => A q.1 q.2)) (i,j)

noncomputable def ampEvolve (H : Matrix (m × n) (m × n) ℂ) (A : Matrix m n ℂ)
    (t : ℝ) : Matrix m n ℂ :=
  ampAct (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) A

theorem ampAct_one (A : Matrix m n ℂ) : ampAct 1 A = A := by
  ext i j
  simp [ampAct]

theorem ampAct_smul (c : ℂ) (H : Matrix (m × n) (m × n) ℂ) (A : Matrix m n ℂ) :
    ampAct (c • H) A = c • ampAct H A := by
  ext i j
  simp [ampAct, Matrix.smul_mulVec]

theorem ampEvolve_zero (H : Matrix (m × n) (m × n) ℂ) (A : Matrix m n ℂ) :
    ampEvolve H A 0 = A := by
  simp [ampEvolve, ampAct_one]

noncomputable def ampActEntryCLM (A : Matrix m n ℂ) (i : m) (j : n) :
    Matrix (m × n) (m × n) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => ampAct H A i j
      map_add' := by
        intro H K
        simp [ampAct, Matrix.add_mulVec]
      map_smul' := by
        intro c H
        simp [ampAct_smul, Matrix.smul_apply] }

theorem ampEvolve_hasDerivAt (H : Matrix (m × n) (m × n) ℂ) (A : Matrix m n ℂ)
    (i : m) (j : n) :
    HasDerivAt (fun t => ampEvolve H A t i j)
      (-Complex.I * ampAct H A i j) 0 := by
  let K : Matrix (m × n) (m × n) ℂ := (-Complex.I) • H
  let L := ampActEntryCLM A i j
  have he : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • K)) K 0 := by
    simpa using hasDerivAt_exp_smul_const K (0 : ℂ)
  have hL := L.hasFDerivAt.comp_hasDerivAt 0 he
  have hR := hL.comp_ofReal (z := 0)
  have hsc (t : ℝ) : (t : ℂ) • K = (-Complex.I * (t : ℂ)) • H := by
    simp [K, smul_smul, mul_comm]
  change HasDerivAt (fun t : ℝ => ampAct (NormedSpace.exp ((t : ℂ) • K)) A i j)
    (ampAct K A i j) 0 at hR
  have hd : ampAct K A i j = -Complex.I * ampAct H A i j := by
    change ampAct ((-Complex.I) • H) A i j = _
    rw [ampAct_smul, Matrix.smul_apply, smul_eq_mul]
  simp only [hsc, hd] at hR
  exact hR

theorem ampEvolve_unitary (H : Matrix (m × n) (m × n) ℂ)
    (hH : H.IsHermitian) (t : ℝ) :
    let U := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  let K : Matrix (m × n) (m × n) ℂ := (-Complex.I * (t : ℂ)) • H
  have hK : Kᴴ = -K := by
    dsimp [K]
    rw [Matrix.conjTranspose_smul, hH.eq]
    congr 1
    simp [Complex.star_def]
  have hs : (NormedSpace.exp K)ᴴ = NormedSpace.exp (-K) := by
    change star (NormedSpace.exp K) = _
    rw [NormedSpace.star_exp]
    change NormedSpace.exp Kᴴ = _
    rw [hK]
  change (NormedSpace.exp K)ᴴ * NormedSpace.exp K = 1 ∧
    NormedSpace.exp K * (NormedSpace.exp K)ᴴ = 1
  rw [hs]
  have hb (x : Matrix (m × n) (m × n) ℂ) :
      x ∈ Metric.eball 0 (NormedSpace.expSeries ℂ (Matrix (m × n) (m × n) ℂ)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball]
    exact edist_lt_top _ _
  constructor
  · rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.refl K).neg_left (hb (-K)) (hb K), neg_add_cancel, NormedSpace.exp_zero]
  · rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.refl K).neg_right (hb K) (hb (-K)), add_neg_cancel, NormedSpace.exp_zero]

theorem unitary_mulVec_norm (U : Matrix k k ℂ) (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1) (v : EuclideanSpace ℂ k) :
    ‖(EuclideanSpace.equiv k ℂ).symm (U *ᵥ v)‖ = ‖v‖ := by
  let w : EuclideanSpace ℂ k := (EuclideanSpace.equiv k ℂ).symm (U *ᵥ v)
  change ‖w‖ = ‖v‖
  have hUn := orthonormalColumns_norm_le_one U hU
  have hUcn : ‖Uᴴ‖ ≤ 1 := by simpa [Matrix.l2_opNorm_conjTranspose] using hUn
  have h1 : ‖w‖ ≤ ‖v‖ := by
    calc
      ‖w‖ ≤ ‖U‖ * ‖v‖ := Matrix.l2_opNorm_mulVec U v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hUn (norm_nonneg _)
      _ = _ := one_mul _
  have hv : (EuclideanSpace.equiv k ℂ).symm (Uᴴ *ᵥ w) = v := by
    apply (EuclideanSpace.equiv k ℂ).injective
    change Uᴴ *ᵥ (U *ᵥ v) = (EuclideanSpace.equiv k ℂ) v
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    rfl
  have h2 : ‖v‖ ≤ ‖w‖ := by
    calc
      ‖v‖ = ‖(EuclideanSpace.equiv k ℂ).symm (Uᴴ *ᵥ w)‖ := congrArg norm hv.symm
      _ ≤ ‖Uᴴ‖ * ‖w‖ := Matrix.l2_opNorm_mulVec Uᴴ w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hUcn (norm_nonneg _)
      _ = _ := one_mul _
  exact le_antisymm h1 h2

theorem ampEvolve_normalized (H : Matrix (m × n) (m × n) ℂ)
    (hH : H.IsHermitian) (A : Matrix m n ℂ)
    (hn : ∑ i, ∑ j, ‖A i j‖ ^ 2 = 1) (t : ℝ) :
    ∑ i, ∑ j, ‖ampEvolve H A t i j‖ ^ 2 = 1 := by
  let U := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)
  let v : EuclideanSpace ℂ (m × n) :=
    (EuclideanSpace.equiv (m × n) ℂ).symm (fun q => A q.1 q.2)
  obtain ⟨hU, hU'⟩ := ampEvolve_unitary H hH t
  have he := congrArg (fun r : ℝ => r^2) (unitary_mulVec_norm U hU hU' v)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at he
  change (∑ q : m × n, ‖(U *ᵥ (fun q => A q.1 q.2)) q‖^2) =
    ∑ q : m × n, ‖A q.1 q.2‖^2 at he
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  exact he.trans hn

theorem fixedLeft_hasDerivAt (X : Matrix m m ℂ) (A : ℝ → Matrix m n ℂ) (C : Matrix m n ℂ)
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (C i j) 0) (i : m) (j : n) :
    HasDerivAt (fun t => (X * A t) i j) ((X * C) i j) 0 := by
  simpa only [Matrix.mul_apply] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hA k j).const_mul (X i k))

#print axioms ampEvolve_hasDerivAt
#print axioms ampEvolve_unitary
#print axioms ampEvolve_normalized
#print axioms fixedLeft_hasDerivAt
end EvolutionBridge


section PhysicalCompression
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Matrix
variable {m n k : Type*}
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Fintype k] [DecidableEq k]

theorem frameAdjoint_apply (X : Matrix m k ℂ) (Y : Matrix n k ℂ)
    (A : Matrix m n ℂ) (i : k) :
    ((productFrame X Y)ᴴ *ᵥ (fun q => A q.1 q.2)) i =
      (Xᴴ * A * Y) i i := by
  change (∑ q : m × n, star ((productFrame X Y) q i) * A q.1 q.2) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
    productFrame, Matrix.of_apply, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem frame_reconstruct (X : Matrix m k ℂ) (Y : Matrix n k ℂ)
    (x : k → ℝ) (A : Matrix m n ℂ)
    (hA : A = X * Matrix.diagonal (fun i => (x i : ℂ)) * Yᴴ) :
    (fun q : m × n => A q.1 q.2) = productFrame X Y *ᵥ (fun i => (x i : ℂ)) := by
  funext q
  rw [hA, Matrix.mul_apply]
  change (∑ i, (X * Matrix.diagonal (fun i => (x i : ℂ))) q.1 i * star (Y q.2 i)) =
    ∑ i, (productFrame X Y) q i * (x i : ℂ)
  simp only [Matrix.mul_diagonal, productFrame, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem compressed_action (X : Matrix m k ℂ) (Y : Matrix n k ℂ)
    (H : Matrix (m × n) (m × n) ℂ) (x : k → ℝ) (A : Matrix m n ℂ)
    (hA : A = X * Matrix.diagonal (fun i => (x i : ℂ)) * Yᴴ) (i : k) :
    (((productFrame X Y)ᴴ * H * productFrame X Y) *ᵥ (fun j => (x j : ℂ))) i =
      (Xᴴ * ampAct H A * Y) i i := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← frame_reconstruct X Y x A hA]
  exact frameAdjoint_apply X Y (ampAct H A) i

theorem compressed_column (X : Matrix m k ℂ) (Y : Matrix n k ℂ)
    (H : Matrix (m × n) (m × n) ℂ) (i j : k) :
    ((productFrame X Y)ᴴ * H * productFrame X Y) i j =
      (Xᴴ * ampAct H (Matrix.of fun a b => X a j * star (Y b j)) * Y) i i := by
  have he := frameAdjoint_apply X Y (ampAct H (Matrix.of fun a b => X a j * star (Y b j))) i
  rw [← he]
  have hcol : ((productFrame X Y)ᴴ * H * productFrame X Y).col j =
      ((productFrame X Y)ᴴ * H * productFrame X Y) *ᵥ Pi.single j 1 := by
    rw [Matrix.mulVec_single_one]
  have hh := congrFun hcol i
  change ((productFrame X Y)ᴴ * H * productFrame X Y) i j = _ at hh
  rw [hh, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  rfl

theorem column_norm_sum (X : Matrix m k ℂ) (j : k) :
    (∑ i, ‖X i j‖ ^ 2) = ((Xᴴ * X) j j).re := by
  have h := gram_diag_re Xᴴ j
  simpa [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_apply, norm_star] using h.symm

theorem compressed_spectral_bound (X : Matrix m k ℂ) (Y : Matrix n k ℂ) (x : k → ℝ)
    (H : Matrix (m × n) (m × n) ℂ) (g : ℝ) (hg : 0 ≤ g)
    (hX : Xᴴ * X = 1)
    (hY : Yᴴ * Y = Matrix.diagonal (fun i => if x i = 0 then 0 else 1))
    (hSpec : ∀ u : m → ℂ, ∀ v : n → ℂ,
      (∑ i, ‖u i‖ ^ 2) = 1 → (∑ j, ‖v j‖ ^ 2) = 1 →
      (∑ i, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self
        (ampAct H (Matrix.of fun a b => u a * v b))).eigenvalues i)) ≤ g)
    (j : k) :
    ∑ i, ‖((productFrame X Y)ᴴ * H * productFrame X Y) i j‖ ≤ g := by
  classical
  have hXn := orthonormalColumns_norm_le_one X hX
  have hYn := contraction_of_gram_diagonal Y _ hY (fun i => by split_ifs <;> norm_num)
  by_cases hj : x j = 0
  · have hsum := column_norm_sum Y j
    rw [hY, Matrix.diagonal_apply_eq, if_pos hj, Complex.zero_re] at hsum
    have hzero (b : n) : Y b j = 0 := by
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun i => ‖Y i j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      rw [hsum] at h
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Y b j)])
    have hterm (i : k) : ((productFrame X Y)ᴴ * H * productFrame X Y) i j = 0 := by
      rw [Matrix.mul_apply]
      simp [productFrame, hzero]
    simpa [hterm] using hg
  · have hu := column_norm_sum X j
    rw [hX, Matrix.one_apply_eq, Complex.one_re] at hu
    have hv := column_norm_sum Y j
    rw [hY, Matrix.diagonal_apply_eq, if_neg hj, Complex.one_re] at hv
    let A : Matrix m n ℂ := ampAct H (Matrix.of fun a b => X a j * star (Y b j))
    have hS := hSpec (fun a => X a j) (fun b => star (Y b j)) hu
      (by simpa only [norm_star] using hv)
    calc
      (∑ i, ‖((productFrame X Y)ᴴ * H * productFrame X Y) i j‖) =
        ∑ i, ‖(Xᴴ * A * Y) i i‖ := by
          exact Finset.sum_congr rfl (fun i _ => congrArg norm (compressed_column X Y H i j))
      _ ≤ ∑ i, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i) :=
        diagonalCompression_le_schmidtSum A X Y hXn hYn
      _ ≤ g := hS

theorem gramRate_compressed (X : Matrix m m ℂ) (Y : Matrix n m ℂ)
    (H : Matrix (m × n) (m × n) ℂ) (x : m → ℝ) (A : Matrix m n ℂ)
    (hA : A = X * Matrix.diagonal (fun i => (x i : ℂ)) * Yᴴ)
    (hX : Xᴴ * X = 1) (i : m) :
    (gramRate (Xᴴ * A) (Xᴴ * ((-Complex.I) • ampAct H A)) i i).re =
      2 * ∑ j, x i * x j * (((productFrame X Y)ᴴ * H * productFrame X Y) i j).im := by
  let M := (productFrame X Y)ᴴ * H * productFrame X Y
  let B := Xᴴ * A
  let C := Xᴴ * ((-Complex.I) • ampAct H A)
  have hB : B = Matrix.diagonal (fun i => (x i : ℂ)) * Yᴴ := by
    dsimp [B]
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hX, Matrix.one_mul]
  have hC : C = (-Complex.I) • (Xᴴ * ampAct H A) := by
    simp [C, Matrix.mul_smul]
  have hCy : C * Y = (-Complex.I) • (Xᴴ * ampAct H A * Y) := by
    rw [hC, Matrix.smul_mul]
  have hdiag : (C * Bᴴ) i i =
      (-Complex.I) * (M *ᵥ (fun j => (x j : ℂ))) i * (x i : ℂ) := by
    rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, hCy, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal]
    simp only [Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal]
    rw [← compressed_action X Y H x A hA i]
  change (gramRate B C i i).re = _
  rw [gramRate_diag_re, ← show ((C * Bᴴ) i i).re = (∑ j, (C i j * star (B i j)).re) by
    rw [Matrix.mul_apply]
    change Complex.reCLM (∑ j, C i j * star (B i j)) = _
    rw [map_sum]
    rfl, hdiag]
  congr 1
  rw [show ((-Complex.I) * (M *ᵥ (fun j => (x j : ℂ))) i * (x i : ℂ)).re =
    x i * ((M *ᵥ (fun j => (x j : ℂ))) i).im by simp [Complex.mul_re, Complex.mul_im]; ring]
  change x i * Complex.imCLM (∑ j, M i j * (x j : ℂ)) = _
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_im, M]
  <;> ring

#print axioms frameAdjoint_apply
#print axioms frame_reconstruct
#print axioms compressed_spectral_bound
#print axioms gramRate_compressed
end PhysicalCompression


section JointEntropyTheorem
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Matrix
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

noncomputable def gramEig (A : Matrix m n ℂ) : m → ℝ :=
  (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues

noncomputable def gramUnitary (A : Matrix m n ℂ) : Matrix.unitaryGroup m ℂ :=
  (Matrix.isHermitian_mul_conjTranspose_self A).eigenvectorUnitary

open scoped ComplexOrder in
theorem gramEig_nonneg (A : Matrix m n ℂ) (i : m) : 0 ≤ gramEig A i :=
  (Matrix.posSemidef_self_mul_conjTranspose A).eigenvalues_nonneg i

theorem gramEig_spectral (A : Matrix m n ℂ) :
    A * Aᴴ = (gramUnitary A : Matrix m m ℂ) *
      Matrix.diagonal (fun i => (gramEig A i : ℂ)) *
      (gramUnitary A : Matrix m m ℂ)ᴴ := by
  have h := (Matrix.isHermitian_mul_conjTranspose_self A).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- Full ancillary-independent physical theorem at arbitrary normalized spectral
cap g >= 1.  The registered epsilon-log(d) theorem is its specialization. -/
theorem jointEntropyRateBound (H : Matrix (m × n) (m × n) ℂ) (A : Matrix m n ℂ) (g : ℝ)
    (hg : 1 ≤ g) (hH : H.IsHermitian) (hHn : ‖H‖ ≤ 1)
    (hSpec : ∀ u : m → ℂ, ∀ v : n → ℂ,
      (∑ i, ‖u i‖ ^ 2) = 1 → (∑ j, ‖v j‖ ^ 2) = 1 →
      (∑ i, Real.sqrt (gramEig (ampAct H (Matrix.of fun a b => u a * v b)) i)) ≤ g)
    (hA : ∑ i, ∑ j, ‖A i j‖ ^ 2 = 1) :
    ∃ rate : ℝ,
      HasDerivAt (fun t => -(∑ i, gramEig (ampEvolve H A t) i *
        Real.log (gramEig (ampEvolve H A t) i))) rate 0 ∧
      |rate| ≤ 4 * Real.sqrt g := by
  classical
  let a : m → ℝ := gramEig A
  let x : m → ℝ := fun i => Real.sqrt (a i)
  have ha : ∀ i, 0 ≤ a i := gramEig_nonneg A
  have hx : ∀ i, 0 ≤ x i := fun _ => Real.sqrt_nonneg _
  have hx2 (i : m) : (x i)^2 = a i := Real.sq_sqrt (ha i)
  have hxn : ∑ i, (x i)^2 = 1 := by
    simp_rw [hx2, a, gramEig, gram_eigenvalues_sum]
    exact hA
  obtain ⟨X, hX, hX', hD0⟩ := leftSchmidtRows A
  let D : Matrix m n ℂ := Xᴴ * A
  let Y : Matrix n m ℂ := rightSchmidtFrame D x
  let E := productFrame X Y
  let M := Eᴴ * H * E
  have hD : D * Dᴴ = Matrix.diagonal (fun i => (((x i)^2 : ℝ) : ℂ)) := by
    simpa only [hx2, a, gramEig] using hD0
  have hY : Yᴴ * Y = Matrix.diagonal (fun i => if x i = 0 then 0 else 1) :=
    rightSchmidtFrame_gram D x hD
  have hDrec : Matrix.diagonal (fun i => (x i : ℂ)) * Yᴴ = D :=
    schmidtFrame_reconstruct D x hD
  have hArec : A = X * Matrix.diagonal (fun i => (x i : ℂ)) * Yᴴ := by
    rw [Matrix.mul_assoc, hDrec]
    dsimp [D]
    rw [← Matrix.mul_assoc, hX', Matrix.one_mul]
  have hEn : ‖E‖ ≤ 1 :=
    productFrame_norm_le_of_diag X Y hX _ hY (fun i => by split_ifs <;> norm_num)
  have hMn : ‖M‖ ≤ 1 := compress_norm_le_of_contraction E H hEn hHn
  have hMH : M.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul E hH
  have hcol : ∀ j, ∑ i, ‖M i j‖ ≤ g :=
    compressed_spectral_bound X Y x H g (zero_le_one.trans hg) hX hY hSpec
  let T : ℝ → Matrix m n ℂ := ampEvolve H A
  let B : ℝ → Matrix m n ℂ := fun t => Xᴴ * T t
  let C : Matrix m n ℂ := Xᴴ * ((-Complex.I) • ampAct H A)
  let p : ℝ → m → ℝ := fun t => gramEig (T t)
  let U : ℝ → Matrix m m ℂ := fun t => gramUnitary (T t)
  let W : ℝ → Matrix m m ℂ := fun t => Xᴴ * U t
  have hB0 : B 0 = D := by simp [B, T, D, ampEvolve_zero]
  have hB (i : m) (j : n) : HasDerivAt (fun t => B t i j) (C i j) 0 := by
    apply fixedLeft_hasDerivAt Xᴴ T ((-Complex.I) • ampAct H A)
    intro i j
    simpa [T, Matrix.smul_apply, smul_eq_mul] using ampEvolve_hasDerivAt H A i j
  have hp (t : ℝ) (i : m) : 0 ≤ p t i := gramEig_nonneg (T t) i
  have hpN (t : ℝ) : ∑ i, p t i = 1 := by
    change (∑ i, gramEig (T t) i) = 1
    unfold gramEig
    rw [gram_eigenvalues_sum]
    exact ampEvolve_normalized H hH A hA t
  have hU (t : ℝ) : (U t)ᴴ * U t = 1 := Unitary.coe_star_mul_self (gramUnitary (T t))
  have hU' (t : ℝ) : U t * (U t)ᴴ = 1 := Unitary.coe_mul_star_self (gramUnitary (T t))
  have hW (t : ℝ) : (W t)ᴴ * W t = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc X Xᴴ, hX', Matrix.one_mul, hU]
  have hW' (t : ℝ) : W t * (W t)ᴴ = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (U t) (U t)ᴴ, hU', Matrix.one_mul, hX]
  have hG (t : ℝ) : B t * (B t)ᴴ =
      W t * Matrix.diagonal (fun i => (p t i : ℂ)) * (W t)ᴴ := by
    have hh := gramEig_spectral (T t)
    change T t * (T t)ᴴ = U t * Matrix.diagonal (fun i => (p t i : ℂ)) * (U t)ᴴ at hh
    calc
      B t * (B t)ᴴ = Xᴴ * (T t * (T t)ᴴ) * X := by
        simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = W t * Matrix.diagonal (fun i => (p t i : ℂ)) * (W t)ᴴ := by
        rw [hh]
        simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hG0 : B 0 * (B 0)ᴴ = Matrix.diagonal (fun i => (a i : ℂ)) := by
    rw [hB0]
    exact hD0
  have hder := gramEntropy_hasDerivAt B C p W a ha hB hp hpN hW hW' hG hG0
  let rate : ℝ := (-4 : ℝ) * ∑ i, ∑ j, x i * x j * (M i j).im * Real.log (x i)
  have hlog (i : m) : Real.log (a i) = 2 * Real.log (x i) := by
    rw [← hx2 i, Real.log_pow]
    norm_num
  have hR (i : m) : (gramRate (B 0) C i i).re =
      2 * ∑ j, x i * x j * (M i j).im := by
    rw [hB0]
    exact gramRate_compressed X Y H x A hArec hX i
  have hrate : -(∑ i, Real.log (a i) * (gramRate (B 0) C i i).re) = rate := by
    unfold rate
    simp_rw [hlog, hR, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨rate, ?_, ?_⟩
  · rw [hrate] at hder
    exact hder
  · exact matrixEntropyRateBound x M g hg hx hxn hMH hMn hcol

#print axioms jointEntropyRateBound
end JointEntropyTheorem

end PC005536Research

open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
namespace PC005536
set_option maxHeartbeats 1000000 in
theorem vonNeumann_crossover_sublogarithmic :
    ∀ ε : ℝ, 0 < ε →
    ∃ D : ℕ, 2 ≤ D ∧ ∀ d : ℕ, D ≤ d →
      ∀ (a b r s : ℕ), min a b ≤ d →
      ∀ V : Matrix (Support a b) (Support a b) ℂ, V.IsHermitian →
        ‖V‖ ≤ 1 → SpectralStrengthLE V (Real.log (d : ℝ)) →
      ∀ ψ : Matrix (Side a r) (Side b s) ℂ, (∑ i, ∑ j, ‖ψ i j‖ ^ 2) = 1 →
        ∃ rate : ℝ,
          HasDerivWithinAt (entropyAlongEvolution (extendByIdentity V r s) ψ) rate (Set.Ici 0) 0 ∧
          |rate| ≤ ε * Real.log (d : ℝ) := by
  intro ε hε
  obtain ⟨D, hD, hbound⟩ := PC005536Research.sqrtCrossover 4 ε (by norm_num) hε
  refine ⟨D, hD, ?_⟩
  intro d hd a b r s _ V hV hop hSpec ψ hψ
  let H := extendByIdentity V r s
  let e : (Side a r × Side b s) ≃ (Support a b × (Fin r × Fin s)) :=
    { toFun := fun q => ((q.1.1,q.2.1),(q.1.2,q.2.2))
      invFun := fun q => ((q.1.1,q.2.1),(q.1.2,q.2.2))
      left_inv := by intro q; rfl
      right_inv := by intro q; rfl }
  have he : H = PC005536Research.blockLift V e := by
    ext i j
    simp [H, extendByIdentity, PC005536Research.blockLift, e, Prod.mk.injEq]
  have hHn : ‖H‖ ≤ 1 := by
    rw [he]
    exact (PC005536Research.blockLift_norm_le V e).trans hop
  have hHH : H.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases h : i.1.2 = j.1.2 ∧ i.2.2 = j.2.2
    · have h' : j.1.2 = i.1.2 ∧ j.2.2 = i.2.2 := ⟨h.1.symm, h.2.symm⟩
      simp only [H, extendByIdentity, if_pos h, if_pos h']
      exact hV.apply _ _
    · have h' : ¬ (j.1.2 = i.1.2 ∧ j.2.2 = i.2.2) := fun k => h ⟨k.1.symm,k.2.symm⟩
      simp [H, extendByIdentity, h, h']
  obtain ⟨rate, hr, hrate⟩ :=
    PC005536Research.jointEntropyRateBound H ψ (Real.log (d : ℝ))
      (hbound d hd).1 hHH hHn (by
        intro u v hu hv
        exact hSpec r s u v hu hv) hψ
  refine ⟨rate, ?_, hrate.trans (hbound d hd).2⟩
  exact hr.hasDerivWithinAt

#print axioms vonNeumann_crossover_sublogarithmic
end PC005536
