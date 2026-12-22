module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Moments.Covariance
public import Schwarz1978.Basic.Analysis.SecondOrderTaylor
public import Schwarz1978.Basic.Probability.ExponentialFamily.Basic

/-!
# Exponential families: the derivatives of the log-partition function

In the interior of the natural parameter space of a finite-dimensional statistic, the statistic has
exponential moments, the integrals `∫ exp ⟪θ, T x⟫ g(x) dν(x)` can be differentiated under the
integral sign, the first derivative of the log-partition function is the mean of the statistic, and
the second is its covariance.

## Main results

* `ExponentialFamily.exists_integrable_exp_add_norm`: exponential moments in the interior.
* `ExponentialFamily.hasFDerivAt_logPartition`: the gradient is the mean.
* `ExponentialFamily.hasFDerivAt_mean`: the matrix of the second derivatives is the covariance
  matrix.
* `ExponentialFamily.exists_quadratic_bounds`: Taylor's formula of the second order, as two
  quadratic bounds near a point. -/

@[expose] public section

open MeasureTheory Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace ExponentialFamily

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure 𝓧} {T : 𝓧 → E} {θ : E}

/-- The mean of the statistic under the member of the family with parameter `θ`. -/
noncomputable def mean (ν : Measure 𝓧) (T : 𝓧 → E) (θ : E) : E :=
  ∫ x, T x ∂(ν.tilted fun x ↦ ⟪θ, T x⟫)

section Moments

variable [FiniteDimensional ℝ E]

/-- **Exponential moments.** At an interior point `θ` of the natural parameter space,
`exp (⟪θ, T x⟫ + ε ‖T x‖)` is integrable for some `ε > 0`. -/
theorem exists_integrable_exp_add_norm (hT : AEStronglyMeasurable T ν)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) :
    ∃ ε > 0, Integrable (fun x ↦ exp (⟪θ, T x⟫ + ε * ‖T x‖)) ν := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior θ hθ
  set d := Module.finrank ℝ E with hd
  let e := stdOrthonormalBasis ℝ E
  set δ : ℝ := r / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hmem : ∀ i, ∀ s : ℝ, |s| = 1 → θ + (s * δ) • e i ∈ naturalParameterSpace ν T := by
    intro i s hs
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, e.orthonormal.1 i, mul_one,
      Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos hδ0]
    linarith
  refine ⟨δ / (d + 1), by positivity, ?_⟩
  have hint : Integrable (fun x ↦ exp ⟪θ, T x⟫ + ∑ i, (exp ⟪θ + ((1 : ℝ) * δ) • e i, T x⟫ +
      exp ⟪θ + ((-1 : ℝ) * δ) • e i, T x⟫)) ν := by
    refine Integrable.add (interior_subset hθ) (integrable_finsetSum _ fun i _ ↦ ?_)
    exact (hmem i 1 (by simp)).add (hmem i (-1) (by simp))
  refine Integrable.mono' hint ?_ ?_
  · exact continuous_exp.comp_aestronglyMeasurable
      ((hT.const_inner).add (hT.norm.const_mul _))
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_exp]
  have hnonneg : ∀ i, 0 ≤ exp ⟪θ + ((1 : ℝ) * δ) • e i, T x⟫ +
      exp ⟪θ + ((-1 : ℝ) * δ) • e i, T x⟫ := fun i ↦ by positivity
  have hnorm : ‖T x‖ ≤ ∑ i, |⟪e i, T x⟫| := by
    calc ‖T x‖ = ‖∑ i, ⟪e i, T x⟫ • e i‖ := by rw [e.sum_repr' (T x)]
      _ ≤ ∑ i, ‖⟪e i, T x⟫ • e i‖ := norm_sum_le _ _
      _ = ∑ i, |⟪e i, T x⟫| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, e.orthonormal.1 i, mul_one, Real.norm_eq_abs]
  rcases isEmpty_or_nonempty (Fin d) with hemp | hne
  · have : ‖T x‖ ≤ 0 := by simpa using hnorm
    have h0 : ‖T x‖ = 0 := le_antisymm this (norm_nonneg _)
    rw [h0, mul_zero, add_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hnonneg i)
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |⟪e i, T x⟫|)
      Finset.univ_nonempty
    have h1 : δ / (d + 1) * ‖T x‖ ≤ δ * |⟪e i, T x⟫| := by
      have : ∑ i, |⟪e i, T x⟫| ≤ d * |⟪e i, T x⟫| := by
        calc ∑ i, |⟪e i, T x⟫| ≤ ∑ _i : Fin d, |⟪e i, T x⟫| :=
              Finset.sum_le_sum fun j hj ↦ hi j hj
          _ = d * |⟪e i, T x⟫| := by simp
      calc δ / (d + 1) * ‖T x‖ ≤ δ / (d + 1) * ((d + 1) * |⟪e i, T x⟫|) := by
            gcongr
            refine hnorm.trans (this.trans ?_)
            gcongr; linarith
        _ = δ * |⟪e i, T x⟫| := by field_simp
    have h2 : exp (⟪θ, T x⟫ + δ * |⟪e i, T x⟫|) ≤ exp ⟪θ + ((1 : ℝ) * δ) • e i, T x⟫ +
        exp ⟪θ + ((-1 : ℝ) * δ) • e i, T x⟫ := by
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases abs_cases ⟪e i, T x⟫ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · rw [one_mul]
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [show δ * -⟪e i, T x⟫ = -1 * δ * ⟪e i, T x⟫ by ring]
        exact le_add_of_nonneg_left (exp_pos _).le
    calc exp (⟪θ, T x⟫ + δ / (d + 1) * ‖T x‖) ≤ exp (⟪θ, T x⟫ + δ * |⟪e i, T x⟫|) := by gcongr
      _ ≤ _ := h2
      _ ≤ ∑ i, (exp ⟪θ + ((1 : ℝ) * δ) • e i, T x⟫ + exp ⟪θ + ((-1 : ℝ) * δ) • e i, T x⟫) :=
          Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ i)
      _ ≤ _ := le_add_of_nonneg_left (exp_pos _).le

omit [FiniteDimensional ℝ E] in
/-- A power is dominated by an exponential. -/
theorem pow_mul_exp_le {ε : ℝ} (hε : 0 < ε) (k : ℕ) (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k * exp (u + ε / 2 * t) ≤ (k.factorial * (2 / ε) ^ k) * exp (u + ε * t) := by
  have h := pow_div_factorial_le_exp (ε / 2 * t) (by positivity) k
  have h1 : t ^ k = (k.factorial * (2 / ε) ^ k) * ((ε / 2 * t) ^ k / k.factorial) := by
    have : (2 / ε) ^ k * (ε / 2) ^ k = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm 2 ε, div_self (by positivity), one_pow]
    rw [mul_pow]
    field_simp
    rw [mul_comm] at this
    calc t ^ k = 1 * t ^ k := (one_mul _).symm
      _ = _ := by rw [← this]; ring
  rw [h1, show u + ε * t = (ε / 2 * t) + (u + ε / 2 * t) by ring, exp_add (ε / 2 * t), mul_assoc,
    mul_assoc, mul_assoc]
  gcongr

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At an interior point of the natural parameter space, functions of polynomial growth in the
statistic are integrable. -/
theorem integrable_exp_smul (hT : AEStronglyMeasurable T ν)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) {g : 𝓧 → F} (hg : AEStronglyMeasurable g ν)
    {C : ℝ} {k : ℕ} (hC : ∀ x, ‖g x‖ ≤ C * ‖T x‖ ^ k) :
    Integrable (fun x ↦ exp ⟪θ, T x⟫ • g x) ν := by
  obtain ⟨ε, hε, hint⟩ := exists_integrable_exp_add_norm hT hθ
  refine Integrable.mono' (hint.const_mul (|C| * (k.factorial * (2 / ε) ^ k))) ?_ ?_
  · exact (continuous_exp.comp_aestronglyMeasurable hT.const_inner).smul hg
  filter_upwards with x
  rw [norm_smul, Real.norm_eq_abs, abs_exp]
  calc exp ⟪θ, T x⟫ * ‖g x‖ ≤ exp (⟪θ, T x⟫ + ε / 2 * ‖T x‖) * (|C| * ‖T x‖ ^ k) := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact (hC x).trans (by gcongr; exact le_abs_self C)
    _ = |C| * (‖T x‖ ^ k * exp (⟪θ, T x⟫ + ε / 2 * ‖T x‖)) := by ring
    _ ≤ |C| * ((k.factorial * (2 / ε) ^ k) * exp (⟪θ, T x⟫ + ε * ‖T x‖)) := by
        exact mul_le_mul_of_nonneg_left (pow_mul_exp_le hε k _ (norm_nonneg (T x))) (abs_nonneg C)
    _ = _ := by ring

/-- **Differentiation under the integral sign**, for functions of polynomial growth in the
statistic. -/
theorem hasFDerivAt_integral_exp_smul (hT : AEStronglyMeasurable T ν)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) {g : 𝓧 → F} (hg : AEStronglyMeasurable g ν)
    {C : ℝ} {k : ℕ} (hC : ∀ x, ‖g x‖ ≤ C * ‖T x‖ ^ k) :
    HasFDerivAt (fun θ' ↦ ∫ x, exp ⟪θ', T x⟫ • g x ∂ν)
      (∫ x, exp ⟪θ, T x⟫ • (innerSL ℝ (T x)).smulRight (g x) ∂ν) θ := by
  obtain ⟨ε, hε, hint⟩ := exists_integrable_exp_add_norm hT hθ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F' := fun θ' x ↦ exp ⟪θ', T x⟫ • (innerSL ℝ (T x)).smulRight (g x))
    (s := Metric.ball θ (ε / 2))
    (bound := fun x ↦ |C| * ((k + 1).factorial * (2 / ε) ^ (k + 1)) *
      exp (⟪θ, T x⟫ + ε * ‖T x‖)) (Metric.ball_mem_nhds θ (by positivity)) ?_
    (integrable_exp_smul hT hθ hg hC) ?_ ?_ (hint.const_mul _) ?_
  · exact Eventually.of_forall fun θ' ↦
      (continuous_exp.comp_aestronglyMeasurable hT.const_inner).smul hg
  · refine (continuous_exp.comp_aestronglyMeasurable hT.const_inner).smul ?_
    have hcont : Continuous fun p : (E →L[ℝ] ℝ) × F ↦ p.1.smulRight p.2 := by fun_prop
    exact hcont.comp_aestronglyMeasurable
      (((innerSL ℝ).continuous.comp_aestronglyMeasurable hT).prodMk hg)
  · filter_upwards with x θ' hθ'
    rw [norm_smul, Real.norm_eq_abs, abs_exp, ContinuousLinearMap.norm_smulRight_apply,
      innerSL_apply_norm]
    have h1 : ⟪θ', T x⟫ ≤ ⟪θ, T x⟫ + ε / 2 * ‖T x‖ := by
      have : ⟪θ' - θ, T x⟫ ≤ ε / 2 * ‖T x‖ := by
        refine (real_inner_le_norm _ _).trans ?_
        gcongr
        rw [Metric.mem_ball, dist_eq_norm] at hθ'
        exact hθ'.le
      rw [inner_sub_left] at this
      linarith
    calc exp ⟪θ', T x⟫ * (‖T x‖ * ‖g x‖)
        ≤ exp (⟪θ, T x⟫ + ε / 2 * ‖T x‖) * (‖T x‖ * (|C| * ‖T x‖ ^ k)) := by
          gcongr
          exact (hC x).trans (by gcongr; exact le_abs_self C)
      _ = |C| * (‖T x‖ ^ (k + 1) * exp (⟪θ, T x⟫ + ε / 2 * ‖T x‖)) := by ring
      _ ≤ |C| * (((k + 1).factorial * (2 / ε) ^ (k + 1)) * exp (⟪θ, T x⟫ + ε * ‖T x‖)) := by
          exact mul_le_mul_of_nonneg_left (pow_mul_exp_le hε (k + 1) _ (norm_nonneg (T x)))
            (abs_nonneg C)
      _ = _ := by ring
  · filter_upwards with x θ' _
    have h1 : HasFDerivAt (fun θ' : E ↦ ⟪θ', T x⟫) (innerSL ℝ (T x)) θ' := by
      have := (innerSL ℝ (T x)).hasFDerivAt (x := θ')
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      simp [real_inner_comm]
    have h2 := (h1.exp).smul_const (g x)
    refine h2.congr_fderiv ?_
    ext v
    simp [smul_smul]

end Moments

section Derivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The mean and the covariance -/

/-- An integral with respect to a member of the family, as a quotient of integrals with respect to
the base measure. -/
theorem integral_tilted_eq_smul (g : 𝓧 → F) :
    ∫ x, g x ∂(ν.tilted fun x ↦ ⟪θ, T x⟫) =
      (∫ x, exp ⟪θ, T x⟫ ∂ν)⁻¹ • ∫ x, exp ⟪θ, T x⟫ • g x ∂ν := by
  rw [integral_tilted, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_smul]
  rw [div_eq_inv_mul]

variable [FiniteDimensional ℝ E]

/-- At an interior point of the natural parameter space, functions of polynomial growth in the
statistic have a mean. -/
theorem integrable_tilted_of_growth (hT : AEStronglyMeasurable T ν)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) {g : 𝓧 → F} (hg : AEStronglyMeasurable g ν)
    {C : ℝ} {k : ℕ} (hC : ∀ x, ‖g x‖ ≤ C * ‖T x‖ ^ k) :
    Integrable g (ν.tilted fun x ↦ ⟪θ, T x⟫) :=
  (integrable_tilted_iff (interior_subset hθ) g).2 (integrable_exp_smul hT hθ hg hC)

/-- At an interior point of the natural parameter space, the linear functions of the statistic have
second moments. -/
theorem memLp_two_inner (hT : AEStronglyMeasurable T ν)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) (v : E) :
    MemLp (fun x ↦ ⟪v, T x⟫) 2 (ν.tilted fun x ↦ ⟪θ, T x⟫) := by
  have hm : AEStronglyMeasurable (fun x ↦ ⟪v, T x⟫) ν := hT.const_inner
  rw [memLp_two_iff_integrable_sq (hm.mono_ac (tilted_absolutelyContinuous _ _))]
  refine integrable_tilted_of_growth hT hθ (hm.pow 2) (C := ‖v‖ ^ 2) (k := 2) fun x ↦ ?_
  rw [norm_pow, ← mul_pow]
  gcongr
  exact norm_inner_le_norm v (T x)

/-- At an interior point of the natural parameter space, the statistic has a mean. -/
theorem integrable_statistic (hT : AEStronglyMeasurable T ν)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) :
    Integrable T (ν.tilted fun x ↦ ⟪θ, T x⟫) :=
  integrable_tilted_of_growth hT hθ hT (C := 1) (k := 1) fun x ↦ by simp

theorem inner_mean (hT : AEStronglyMeasurable T ν)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) (v : E) :
    ⟪v, mean ν T θ⟫ = ∫ x, ⟪v, T x⟫ ∂(ν.tilted fun x ↦ ⟪θ, T x⟫) :=
  (integral_inner (integrable_statistic hT hθ) v).symm

/-- **The gradient of the log-partition function is the mean of the statistic.** -/
theorem hasFDerivAt_logPartition [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) :
    HasFDerivAt (logPartition ν T) (innerSL ℝ (mean ν T θ)) θ := by
  have hZ := hasFDerivAt_integral_exp_smul hT hθ (g := fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const (C := 1) (k := 0) (fun x ↦ by simp)
  simp only [smul_eq_mul, mul_one] at hZ
  have hpos : 0 < ∫ x, exp ⟪θ, T x⟫ ∂ν := integral_exp_pos (interior_subset hθ)
  refine (hZ.log hpos.ne').congr_fderiv ?_
  ext v
  have hint : Integrable (fun x ↦ exp ⟪θ, T x⟫ • (innerSL ℝ (T x)).smulRight (1 : ℝ)) ν := by
    refine integrable_exp_smul hT hθ ?_ (C := 1) (k := 1) fun x ↦ ?_
    · have hcont : Continuous fun p : E →L[ℝ] ℝ ↦ p.smulRight (1 : ℝ) := by fun_prop
      exact hcont.comp_aestronglyMeasurable ((innerSL ℝ).continuous.comp_aestronglyMeasurable hT)
    · rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]; simp
  rw [smul_apply, ContinuousLinearMap.integral_apply hint, innerSL_apply_apply,
    real_inner_comm, inner_mean hT hθ, integral_tilted_eq_smul]
  simp [real_inner_comm]

/-- **The matrix of the second derivatives of the log-partition function is the covariance matrix of
the statistic**: the derivative of the gradient at `θ` is a linear map `H` such that `⟪H u, v⟫` is
the covariance of `⟪u, T⟫` and `⟪v, T⟫` under the member of the family with parameter `θ`. -/
theorem hasFDerivAt_mean [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) :
    ∃ H : E →L[ℝ] E, HasFDerivAt (mean ν T) H θ ∧ ∀ u v, ⟪H u, v⟫ =
      cov[fun x ↦ ⟪u, T x⟫, fun x ↦ ⟪v, T x⟫; ν.tilted fun x ↦ ⟪θ, T x⟫] := by
  have hZ := hasFDerivAt_integral_exp_smul hT hθ (g := fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const (C := 1) (k := 0) (fun x ↦ by simp)
  simp only [smul_eq_mul, mul_one] at hZ
  have hM := hasFDerivAt_integral_exp_smul hT hθ (g := T) hT (C := 1) (k := 1)
    (fun x ↦ by simp)
  have hpos : 0 < ∫ x, exp ⟪θ, T x⟫ ∂ν := integral_exp_pos (interior_subset hθ)
  have hmean : mean ν T = fun θ' ↦ (∫ x, exp ⟪θ', T x⟫ ∂ν)⁻¹ • ∫ x, exp ⟪θ', T x⟫ • T x ∂ν := by
    funext θ'
    exact integral_tilted_eq_smul T
  have hinv : HasFDerivAt (fun θ' ↦ (∫ x, exp ⟪θ', T x⟫ ∂ν)⁻¹) _ θ :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt θ hZ
  have hint1 : Integrable (fun x ↦ exp ⟪θ, T x⟫ • (innerSL ℝ (T x)).smulRight (1 : ℝ)) ν := by
    refine integrable_exp_smul hT hθ ?_ (C := 1) (k := 1) fun x ↦ ?_
    · have hcont : Continuous fun p : E →L[ℝ] ℝ ↦ p.smulRight (1 : ℝ) := by fun_prop
      exact hcont.comp_aestronglyMeasurable ((innerSL ℝ).continuous.comp_aestronglyMeasurable hT)
    · rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]; simp
  have hint2 : Integrable (fun x ↦ exp ⟪θ, T x⟫ • (innerSL ℝ (T x)).smulRight (T x)) ν := by
    refine integrable_exp_smul hT hθ ?_ (C := 1) (k := 2) fun x ↦ ?_
    · have hcont : Continuous fun p : (E →L[ℝ] ℝ) × E ↦ p.1.smulRight p.2 := by fun_prop
      exact hcont.comp_aestronglyMeasurable
        (((innerSL ℝ).continuous.comp_aestronglyMeasurable hT).prodMk hT)
    · rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, one_mul, sq]
  have hderiv := hinv.smul hM
  have hfun : ((fun θ' ↦ (∫ x, exp ⟪θ', T x⟫ ∂ν)⁻¹) • fun θ' ↦ ∫ x, exp ⟪θ', T x⟫ • T x ∂ν) =
      mean ν T := hmean.symm
  rw [hfun] at hderiv
  refine ⟨_, hderiv, fun u v ↦ ?_⟩
  have hprob : IsProbabilityMeasure (ν.tilted fun x ↦ ⟪θ, T x⟫) :=
    isProbabilityMeasure_tilted (interior_subset hθ)
  rw [covariance_eq_sub (memLp_two_inner hT hθ u) (memLp_two_inner hT hθ v)]
  have h1 : ∫ x, ⟪u, T x⟫ ∂(ν.tilted fun x ↦ ⟪θ, T x⟫) =
      (∫ x, exp ⟪θ, T x⟫ ∂ν)⁻¹ * ∫ x, exp ⟪θ, T x⟫ * ⟪u, T x⟫ ∂ν := integral_tilted_eq_smul _
  have h2 : ∫ x, ⟪v, T x⟫ ∂(ν.tilted fun x ↦ ⟪θ, T x⟫) =
      (∫ x, exp ⟪θ, T x⟫ ∂ν)⁻¹ * ∫ x, exp ⟪θ, T x⟫ * ⟪v, T x⟫ ∂ν := integral_tilted_eq_smul _
  have h3 : ∫ x, ((fun x ↦ ⟪u, T x⟫) * fun x ↦ ⟪v, T x⟫) x ∂(ν.tilted fun x ↦ ⟪θ, T x⟫) =
      (∫ x, exp ⟪θ, T x⟫ ∂ν)⁻¹ * ∫ x, exp ⟪θ, T x⟫ * (⟪u, T x⟫ * ⟪v, T x⟫) ∂ν :=
    integral_tilted_eq_smul _
  have hTint : Integrable (fun x ↦ exp ⟪θ, T x⟫ • T x) ν :=
    integrable_exp_smul hT hθ hT (C := 1) (k := 1) (fun x ↦ by simp)
  have h4 : ⟪∫ x, exp ⟪θ, T x⟫ • T x ∂ν, v⟫ = ∫ x, exp ⟪θ, T x⟫ * ⟪v, T x⟫ ∂ν := by
    rw [real_inner_comm, ← integral_inner hTint]
    simp_rw [real_inner_smul_right]
  have h5 : (∫ x, exp ⟪θ, T x⟫ • (innerSL ℝ (T x)).smulRight (1 : ℝ) ∂ν) u =
      ∫ x, exp ⟪θ, T x⟫ * ⟪u, T x⟫ ∂ν := by
    rw [ContinuousLinearMap.integral_apply hint1]
    simp [real_inner_comm]
  have h6 : ⟪(∫ x, exp ⟪θ, T x⟫ • (innerSL ℝ (T x)).smulRight (T x) ∂ν) u, v⟫ =
      ∫ x, exp ⟪θ, T x⟫ * (⟪u, T x⟫ * ⟪v, T x⟫) ∂ν := by
    rw [ContinuousLinearMap.integral_apply hint2, real_inner_comm,
      ← integral_inner (hint2.apply_continuousLinearMap u)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [real_inner_smul_right, real_inner_comm]
  rw [h3, h1, h2]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
    real_inner_smul_left, h4, h6, h5, smul_eq_mul]
  ring

end Derivatives

end ExponentialFamily
