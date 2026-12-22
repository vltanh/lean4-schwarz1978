module

public import Mathlib.Analysis.Convex.Intrinsic
public import Schwarz1978.Basic.Probability.ExponentialFamily.Submodel
public import Schwarz1978.Defs

/-!
# The Koopman–Darmois family (Section 2, p. 462)

The observations have the density `f(x, θ) = exp (θ · y(x) - b(θ))`. The definitions of the paper
are those of `Schwarz1978.Basic.Probability.ExponentialFamily` for the space `ℝᴷ`.

## Main results

* `convex_naturalSpace`: `Θ` is convex.
* `isProbabilityMeasure_law`: `f(·, θ)` is a probability density.
* `prod_f`: the likelihood depends on the data only through the averaged statistic `Y`.
* `strictConcaveOn_logLikelihood`: `Y · θ - b(θ)` is strictly concave.
* `hessian_b`: the matrix of second-order derivatives of `b` is the covariance matrix of `y`, and it
  is positive definite.
-/

@[expose] public section

namespace Schwarz1978

open MeasureTheory ProbabilityTheory Filter Topology Module ExponentialFamily
open scoped RealInnerProductSpace ENNReal NNReal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {K : ℕ} {ν : Measure 𝓧}
  {y : 𝓧 → EuclideanSpace ℝ (Fin K)} {θ : EuclideanSpace ℝ (Fin K)}

theorem b_eq_logPartition (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) :
    b ν y = logPartition ν y := rfl

theorem naturalSpace_eq (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) :
    naturalSpace ν y = naturalParameterSpace ν y := rfl

theorem IsKoopmanDarmois.neZero (hf : IsKoopmanDarmois ν y) : NeZero ν := ⟨hf.ne_zero⟩

theorem IsKoopmanDarmois.aestronglyMeasurable (hf : IsKoopmanDarmois ν y) :
    AEStronglyMeasurable y ν := hf.measurable.aestronglyMeasurable

/-- (`s2:convex`) The natural parameter space `Θ` is a convex subset of the `K`-dimensional
Euclidean space. -/
theorem convex_naturalSpace (hf : IsKoopmanDarmois ν y) : Convex ℝ (naturalSpace ν y) :=
  convex_naturalParameterSpace hf.aestronglyMeasurable

/-- The function `f(·, θ)` is a probability density with respect to `ν` for each `θ` in `Θ`. -/
theorem integral_f (hf : IsKoopmanDarmois ν y) (hθ : θ ∈ naturalSpace ν y) :
    ∫ x, f ν y x θ ∂ν = 1 :=
  have := hf.neZero
  integral_exp_sub_logPartition hθ

theorem law_eq_tilted (hf : IsKoopmanDarmois ν y) (hθ : θ ∈ naturalSpace ν y) :
    law ν y θ = ν.tilted fun x ↦ ⟪θ, y x⟫ :=
  have := hf.neZero
  (tilted_eq_withDensity hθ).symm

theorem isProbabilityMeasure_law (hf : IsKoopmanDarmois ν y) (hθ : θ ∈ naturalSpace ν y) :
    IsProbabilityMeasure (law ν y θ) := by
  have := hf.neZero
  rw [law_eq_tilted hf hθ]
  exact isProbabilityMeasure_tilted hθ

omit [MeasurableSpace 𝓧] in
theorem smul_average (y : 𝓧 → EuclideanSpace ℝ (Fin K)) {n : ℕ} (x : Fin n → 𝓧) :
    (n : ℝ) • average y x = ∑ i, y (x i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [average, smul_inv_smul₀ (by positivity)]

/-- (`s2:sufficient`) **The likelihood depends on the observations only through** `Y`, and is
`exp ((Y · θ - b(θ)) n)`. -/
theorem prod_f (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) (θ : EuclideanSpace ℝ (Fin K))
    {n : ℕ} (x : Fin n → 𝓧) :
    ∏ i, f ν y (x i) θ = Real.exp ((⟪average y x, θ⟫ - b ν y θ) * n) := by
  simp only [f]
  rw [← Real.exp_sum, Finset.sum_sub_distrib, ← inner_sum, ← smul_average, inner_smul_right,
    real_inner_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf

/-- (`lem:3:concave`) `Y · θ - b(θ)` is strictly concave, since the covariance matrix of `y` is
positive definite. The paper prints "strictly convex" (p. 463). -/
theorem strictConcaveOn_logLikelihood (hf : IsKoopmanDarmois ν y)
    (Y : EuclideanSpace ℝ (Fin K)) :
    StrictConcaveOn ℝ (naturalSpace ν y) fun θ ↦ ⟪Y, θ⟫ - b ν y θ := by
  have := hf.neZero
  have h1 : ConcaveOn ℝ (naturalSpace ν y) fun θ ↦ ⟪Y, θ⟫ :=
    (innerSL ℝ Y).toLinearMap.concaveOn (convex_naturalSpace hf)
  exact h1.sub_strictConvexOn
    (strictConvexOn_logPartition_of_covariance hf.aestronglyMeasurable hf.full)

/-- (`lem:3:cov`) **The matrix of second-order derivatives of** `b` **is the covariance matrix of**
`y`, in the interior of `Θ`, and it is positive definite. The gradient of `b` is the mean of `y`. -/
theorem hessian_b (hf : IsKoopmanDarmois ν y) (hθ : θ ∈ interior (naturalSpace ν y)) :
    (∀ θ' ∈ interior (naturalSpace ν y),
      HasFDerivAt (b ν y) (innerSL ℝ (∫ x, y x ∂(law ν y θ'))) θ') ∧
    ∃ H : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K),
      HasFDerivAt (fun θ' ↦ ∫ x, y x ∂(law ν y θ')) H θ ∧
      (∀ u v, ⟪H u, v⟫ = cov[fun x ↦ ⟪u, y x⟫, fun x ↦ ⟪v, y x⟫; law ν y θ]) ∧
      ∀ v ≠ 0, 0 < ⟪H v, v⟫ := by
  have := hf.neZero
  have hmean : ∀ θ' ∈ interior (naturalSpace ν y),
      mean ν y θ' = ∫ x, y x ∂(law ν y θ') := fun θ' hθ' ↦ by
    rw [law_eq_tilted hf (interior_subset hθ')]; rfl
  refine ⟨fun θ' hθ' ↦ ?_, ?_⟩
  · rw [← hmean θ' hθ']
    exact hasFDerivAt_logPartition hf.aestronglyMeasurable hθ'
  · obtain ⟨H, hH, hcov⟩ := hasFDerivAt_mean hf.aestronglyMeasurable hθ
    rw [← law_eq_tilted hf (interior_subset hθ)] at hcov
    refine ⟨H, hH.congr_of_eventuallyEq ?_, hcov, fun v hv ↦ ?_⟩
    · filter_upwards [isOpen_interior.mem_nhds hθ] with θ' hθ'
      exact (hmean θ' hθ').symm
    · have h2 := memLp_two_inner hf.aestronglyMeasurable hθ v
      have h3 := variance_inner_pos hf.aestronglyMeasurable hf.full hθ hv
      rw [← law_eq_tilted hf (interior_subset hθ)] at h2 h3
      rw [hcov, covariance_self h2.aemeasurable]
      exact h3

end Schwarz1978
