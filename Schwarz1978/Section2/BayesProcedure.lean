module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Schwarz1978.Basic.MeasureTheory.MeasurableArgmin
public import Schwarz1978.Basic.MeasureTheory.PiWithDensity
public import Schwarz1978.Section2.Models

/-!
# The Bayes solution (Section 2, p. 462)

With a fixed penalty for guessing the wrong model, the Bayes solution selects the model that is a
posteriori most probable, which by Bayes' formula is the model `j` that maximizes `S(Y, n, j)`.

## Main definitions

* `weight`: `αⱼ ∫ ∏ f(xᵢ, θ) dμⱼ(θ)`, the a posteriori probability of the model `j` up to a factor
  that does not depend on `j`.
* `posterior`: the a posteriori probability of a model, `weight` divided by the sum of the weights.
* `posteriorLoss`: the a posteriori expected loss of a guess, up to the same factor.

## Main results

* `lintegral_posterior`: Bayes' formula, which identifies `posterior` as the conditional probability
  of the model given the observations.
* `isBayesSolution_iff_posteriorLoss`: the Bayes solutions for a bounded loss function.
* `isBayesSolution_iff_posterior`: the Bayes solutions for a fixed penalty select the model that is
  a posteriori most probable.
* `bayes_solution`: they choose the `j` that maximizes `S(Y, n, j)`. -/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace ENNReal NNReal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {K : ℕ} {ν : Measure 𝓧}
  {y : 𝓧 → EuclideanSpace ℝ (Fin K)} {n : ℕ}

/-! ### The likelihood as a density of the sample -/

/-- The likelihood `∏ f(xᵢ, θ)` as an extended nonnegative number. -/
noncomputable def likelihood (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) (x : Fin n → 𝓧)
    (θ : EuclideanSpace ℝ (Fin K)) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, f ν y (x i) θ)

theorem prod_f_pos (x : Fin n → 𝓧) (θ : EuclideanSpace ℝ (Fin K)) : 0 < ∏ i, f ν y (x i) θ :=
  Finset.prod_pos fun _ _ ↦ Real.exp_pos _

theorem measurable_f (hf : IsKoopmanDarmois ν y) :
    Measurable fun p : 𝓧 × EuclideanSpace ℝ (Fin K) ↦ f ν y p.1 p.2 :=
  Real.measurable_exp.comp
    ((Measurable.inner measurable_snd (hf.measurable.comp measurable_fst)).sub
      ((measurable_b hf).comp measurable_snd))

theorem measurable_likelihood (hf : IsKoopmanDarmois ν y) :
    Measurable fun p : (Fin n → 𝓧) × EuclideanSpace ℝ (Fin K) ↦ likelihood ν y p.1 p.2 := by
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦ ?_)
  have h : Measurable fun p : (Fin n → 𝓧) × EuclideanSpace ℝ (Fin K) ↦ (p.1 i, p.2) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact (measurable_f hf).comp h

theorem measurable_likelihood_left (hf : IsKoopmanDarmois ν y) (θ : EuclideanSpace ℝ (Fin K)) :
    Measurable fun x : Fin n → 𝓧 ↦ likelihood ν y x θ := by
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦ ?_)
  have h : Measurable fun x : Fin n → 𝓧 ↦ (x i, θ) :=
    (measurable_pi_apply i).prodMk measurable_const
  exact (measurable_f hf).comp h

theorem measurable_likelihood_right (hf : IsKoopmanDarmois ν y) (x : Fin n → 𝓧) :
    Measurable fun θ ↦ likelihood ν y x θ := by
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦ ?_)
  have h : Measurable fun θ : EuclideanSpace ℝ (Fin K) ↦ (x i, θ) :=
    measurable_const.prodMk measurable_id
  exact (measurable_f hf).comp h

variable {θ θ' : EuclideanSpace ℝ (Fin K)}

/-- The law of one observation under `θ'` has the density `f(x, θ') / f(x, θ)` with respect to the
one under `θ`. -/
theorem law_eq_withDensity_law (hf : IsKoopmanDarmois ν y) (θ θ' : EuclideanSpace ℝ (Fin K)) :
    law ν y θ' = (law ν y θ).withDensity
      fun x ↦ ENNReal.ofReal (f ν y x θ' / f ν y x θ) := by
  have h1 : ∀ θ, Measurable fun x ↦ f ν y x θ := fun θ ↦
    (measurable_f hf).comp (measurable_id.prodMk measurable_const)
  have h3 : Measurable fun x ↦ ENNReal.ofReal (f ν y x θ' / f ν y x θ) :=
    ((h1 θ').div (h1 θ)).ennreal_ofReal
  rw [law, law, ← withDensity_mul _ (h1 θ).ennreal_ofReal h3]
  congr 1
  funext x
  have h2 : 0 < f ν y x θ := Real.exp_pos _
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul h2.le, mul_div_cancel₀ _ h2.ne']

theorem pi_law_eq_withDensity (hf : IsKoopmanDarmois ν y) (hθ : θ ∈ naturalSpace ν y)
    (hθ' : θ' ∈ naturalSpace ν y) :
    Measure.pi (fun _ : Fin n ↦ law ν y θ') = (Measure.pi fun _ : Fin n ↦ law ν y θ).withDensity
      fun x ↦ (likelihood ν y x θ)⁻¹ * likelihood ν y x θ' := by
  have := isProbabilityMeasure_law hf hθ
  have := isProbabilityMeasure_law hf hθ'
  have h1 : ∀ θ, Measurable fun x ↦ f ν y x θ := fun θ ↦
    (measurable_f hf).comp (measurable_id.prodMk measurable_const)
  have h2 := law_eq_withDensity_law hf θ θ'
  have : SigmaFinite ((law ν y θ).withDensity fun x ↦ ENNReal.ofReal (f ν y x θ' / f ν y x θ)) := by
    rw [← h2]; infer_instance
  have h4 : Measurable fun x ↦ ENNReal.ofReal (f ν y x θ' / f ν y x θ) :=
    ((h1 θ').div (h1 θ)).ennreal_ofReal
  rw [h2, Measure.pi_withDensity _ h4]
  congr 1
  funext x
  have h3 := prod_f_pos (ν := ν) (y := y) x θ
  have h5 : ∀ i ∈ Finset.univ, 0 ≤ f ν y (x i) θ' / f ν y (x i) θ := fun i _ ↦
    (div_pos (Real.exp_pos _) (Real.exp_pos _)).le
  rw [← ENNReal.ofReal_prod_of_nonneg h5,
    Finset.prod_div_distrib, likelihood, likelihood, ← ENNReal.ofReal_inv_of_pos h3,
    ← ENNReal.ofReal_mul (inv_pos.2 h3).le, div_eq_inv_mul]

theorem likelihood_ne_zero (x : Fin n → 𝓧) (θ : EuclideanSpace ℝ (Fin K)) :
    likelihood ν y x θ ≠ 0 := by
  rw [likelihood, Ne, ENNReal.ofReal_eq_zero, not_le]
  exact prod_f_pos x θ

theorem likelihood_ne_top (x : Fin n → 𝓧) (θ : EuclideanSpace ℝ (Fin K)) :
    likelihood ν y x θ ≠ ∞ := ENNReal.ofReal_ne_top

/-- The laws of the sample for the different parameters have the same null sets. -/
theorem ae_pi_law_iff (hf : IsKoopmanDarmois ν y) (hθ : θ ∈ naturalSpace ν y)
    {p : (Fin n → 𝓧) → Prop} :
    (∀ θ' ∈ naturalSpace ν y, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ law ν y θ'), p x) ↔
      ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ law ν y θ), p x := by
  refine ⟨fun h ↦ h θ hθ, fun h θ' hθ' ↦ ?_⟩
  rw [pi_law_eq_withDensity hf hθ hθ']
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-! ### The a posteriori probabilities -/

variable {J : Type*} [Fintype J] {m : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {α : J → ℝ≥0}
  {μ : J → Measure (EuclideanSpace ℝ (Fin K))}

/-- `αⱼ ∫ ∏ f(xᵢ, θ) dμⱼ(θ)`, the a posteriori probability of the model `j` up to a factor that does
not depend on `j`. -/
noncomputable def weight (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) (α : J → ℝ≥0)
    (μ : J → Measure (EuclideanSpace ℝ (Fin K))) (x : Fin n → 𝓧) (j : J) : ℝ≥0∞ :=
  α j * ∫⁻ θ, likelihood ν y x θ ∂(μ j)

/-- The a posteriori probability of the model `j`, given the observations `x`. -/
noncomputable def posterior (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) (α : J → ℝ≥0)
    (μ : J → Measure (EuclideanSpace ℝ (Fin K))) (x : Fin n → 𝓧) (j : J) : ℝ≥0∞ :=
  weight ν y α μ x j / ∑ i, weight ν y α μ x i

/-- The a posteriori expected loss of the guess `i`, up to a factor that does not depend on `i`. -/
noncomputable def posteriorLoss (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) (α : J → ℝ≥0)
    (μ : J → Measure (EuclideanSpace ℝ (Fin K))) (L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞)
    (x : Fin n → 𝓧) (i : J) : ℝ≥0∞ :=
  ∑ j, α j * ∫⁻ θ, L j θ i * likelihood ν y x θ ∂(μ j)

omit [Fintype J] in
theorem measurable_weight (hf : IsKoopmanDarmois ν y) [∀ j, SFinite (μ j)] (j : J) :
    Measurable fun x : Fin n → 𝓧 ↦ weight ν y α μ x j :=
  (measurable_likelihood hf).lintegral_prod_right'.const_mul _

theorem measurable_posteriorLoss (hf : IsKoopmanDarmois ν y) [∀ j, SFinite (μ j)]
    {L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞} (hL : ∀ j i, Measurable fun θ ↦ L j θ i) (i : J) :
    Measurable fun x : Fin n → 𝓧 ↦ posteriorLoss ν y α μ L x i :=
  Finset.measurable_sum _ fun j _ ↦ (Measurable.lintegral_prod_right'
    (((hL j i).comp measurable_snd).mul (measurable_likelihood hf))).const_mul _

/-- **Bayes' formula for integrals.** For a nonnegative function of the model, the parameter and the
observations, the integral over the joint distribution is the integral of the function weighted by
the likelihood, first over the parameter and then over the observations. -/
theorem sum_lintegral_pi_law (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hθ : θ ∈ naturalSpace ν y)
    {g : J → EuclideanSpace ℝ (Fin K) → (Fin n → 𝓧) → ℝ≥0∞}
    (hg : ∀ j, Measurable (Function.uncurry (g j))) :
    ∑ j, α j * ∫⁻ θ, ∫⁻ x, g j θ x ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) ∂(μ j) =
      ∫⁻ x, (likelihood ν y x θ)⁻¹ * ∑ j, α j * ∫⁻ θ', g j θ' x * likelihood ν y x θ' ∂(μ j)
        ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) := by
  have := isProbabilityMeasure_law hf hθ
  have hprob := fun j ↦ (hμ j).isProbabilityMeasure
  have hl : Measurable fun x : Fin n → 𝓧 ↦ (likelihood ν y x θ)⁻¹ :=
    (measurable_likelihood_left hf θ).inv
  have hgl : ∀ j, Measurable fun p : (Fin n → 𝓧) × EuclideanSpace ℝ (Fin K) ↦
      g j p.2 p.1 * likelihood ν y p.1 p.2 := fun j ↦
    ((hg j).comp measurable_swap).mul (measurable_likelihood hf)
  have hterm : ∀ j, Measurable fun x : Fin n → 𝓧 ↦ (likelihood ν y x θ)⁻¹ *
      (α j * ∫⁻ θ', g j θ' x * likelihood ν y x θ' ∂(μ j)) := fun j ↦
    hl.mul ((hgl j).lintegral_prod_right'.const_mul _)
  simp_rw [Finset.mul_sum]
  rw [lintegral_finsetSum _ fun j _ ↦ hterm j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∫⁻ θ', ∫⁻ x, g j θ' x ∂(Measure.pi fun _ : Fin n ↦ law ν y θ') ∂(μ j) =
      ∫⁻ θ', ∫⁻ x, (likelihood ν y x θ)⁻¹ * (g j θ' x * likelihood ν y x θ')
        ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) ∂(μ j) := by
    refine lintegral_congr_ae (((hμ j).ae_mem hf).mono fun θ' hθ' ↦ ?_)
    have h3 : Measurable (g j θ') := (hg j).comp (measurable_const.prodMk measurable_id)
    have h4 : Measurable fun x : Fin n → 𝓧 ↦ (likelihood ν y x θ)⁻¹ * likelihood ν y x θ' :=
      hl.mul (measurable_likelihood_left hf θ')
    beta_reduce
    rw [pi_law_eq_withDensity hf hθ hθ'.2, lintegral_withDensity_eq_lintegral_mul _ h4 h3]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, mul_assoc, mul_comm (likelihood ν y x θ')]
  have h5 : AEMeasurable (Function.uncurry fun (θ' : EuclideanSpace ℝ (Fin K)) (x : Fin n → 𝓧) ↦
      (likelihood ν y x θ)⁻¹ * (g j θ' x * likelihood ν y x θ'))
      ((μ j).prod (Measure.pi fun _ : Fin n ↦ law ν y θ)) :=
    ((hl.comp measurable_snd).mul ((hgl j).comp measurable_swap)).aemeasurable
  rw [h1, lintegral_lintegral_swap h5, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (likelihood_ne_zero x θ)), mul_left_comm]

/-- With probability one, all weights are finite. -/
theorem ae_weight_ne_top (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hθ : θ ∈ naturalSpace ν y) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ law ν y θ), ∀ j, weight ν y α μ x j ≠ ∞ := by
  have hprob := fun j ↦ (hμ j).isProbabilityMeasure
  have hm : Measurable fun x : Fin n → 𝓧 ↦ (likelihood ν y x θ)⁻¹ :=
    (measurable_likelihood_left hf θ).inv
  have h1 := sum_lintegral_pi_law (α := α) (n := n) (g := fun _ _ _ ↦ 1) hf hμ hθ fun i ↦
    measurable_const
  have h2 : ∑ j, (α j : ℝ≥0∞) * ∫⁻ θ, ∫⁻ _x, 1 ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) ∂(μ j) ≠
      ∞ := by
    refine ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
    have : ∫⁻ θ, ∫⁻ _x, 1 ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) ∂(μ i) = 1 := by
      rw [← measure_univ (μ := μ i), ← lintegral_one]
      refine lintegral_congr_ae (((hμ i).ae_mem hf).mono fun θ hθ ↦ ?_)
      have := isProbabilityMeasure_law hf hθ.2
      simp
    rw [this]; exact ENNReal.one_ne_top
  rw [h1] at h2
  simp only [one_mul] at h2
  have h3 := ae_lt_top (f := fun x : Fin n → 𝓧 ↦ (likelihood ν y x θ)⁻¹ * ∑ i, weight ν y α μ x i)
    (hm.mul (Finset.measurable_sum _ fun i _ ↦ measurable_weight hf i)) h2
  filter_upwards [h3] with x hx j htop
  have hx' : (likelihood ν y x θ)⁻¹ * ∑ i, weight ν y α μ x i < ∞ := hx
  rw [ENNReal.sum_eq_top.2 ⟨j, Finset.mem_univ j, htop⟩,
    ENNReal.mul_top (ENNReal.inv_ne_zero.2 (likelihood_ne_top x θ))] at hx'
  exact hx'.false

/-- The mean loss as an integral of the a posteriori expected loss. -/
theorem risk_eq (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hθ : θ ∈ naturalSpace ν y)
    [MeasurableSpace J] [MeasurableSingletonClass J] {L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞}
    (hL : ∀ j i, Measurable fun θ ↦ L j θ i) {δ : (Fin n → 𝓧) → J} (hδ : Measurable δ) :
    risk ν y α μ L δ = ∫⁻ x, (likelihood ν y x θ)⁻¹ * posteriorLoss ν y α μ L x (δ x)
      ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) := by
  refine sum_lintegral_pi_law (g := fun j θ x ↦ L j θ (δ x)) hf hμ hθ fun j ↦ ?_
  have h : Measurable (Function.uncurry fun (i : J) (θ : EuclideanSpace ℝ (Fin K)) ↦ L j θ i) :=
    measurable_from_prod_countable_right fun i ↦ hL j i
  exact h.comp ((hδ.comp measurable_snd).prodMk measurable_fst)

/-- (`s2:bayes-formula`) **Bayes' formula.** For a set `B` of samples, the integral of the a
posteriori probability of the model `j` over the event that the sample is in `B` is the probability
that `j` is the true model and the sample is in `B`. -/
theorem lintegral_posterior (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (j : J) {B : Set (Fin n → 𝓧)}
    (hB : MeasurableSet B) :
    ∑ i, α i *
        ∫⁻ θ, ∫⁻ x in B, posterior ν y α μ x j ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) ∂(μ i) =
      α j * ∫⁻ θ, (Measure.pi fun _ : Fin n ↦ law ν y θ) B ∂(μ j) := by
  classical
  have hprob := fun j ↦ (hμ j).isProbabilityMeasure
  obtain ⟨θ, hθ⟩ := ((hμ j).ae_mem hf).exists
  have := isProbabilityMeasure_law hf hθ.2
  have hlm : Measurable fun x : Fin n → 𝓧 ↦ (likelihood ν y x θ)⁻¹ :=
    (measurable_likelihood_left hf θ).inv
  have hpm : Measurable fun x : Fin n → 𝓧 ↦ posterior ν y α μ x j :=
    (measurable_weight hf j).div (Finset.measurable_sum _ fun i _ ↦ measurable_weight hf i)
  -- the right-hand side
  have hR := sum_lintegral_pi_law (α := α) (n := n)
    (g := fun i _ x ↦ if i = j then B.indicator 1 x else 0) hf hμ hθ.2 fun i ↦ by
      by_cases hij : i = j
      · simp only [hij, ite_true]
        exact ((measurable_one.indicator hB).comp measurable_snd)
      · simp only [hij, ite_false]; exact measurable_const
  have hL := sum_lintegral_pi_law (α := α) (n := n)
    (g := fun _ _ x ↦ B.indicator (fun x ↦ posterior ν y α μ x j) x) hf hμ hθ.2 fun i ↦
      (hpm.indicator hB).comp measurable_snd
  simp only [lintegral_indicator hB] at hL
  rw [hL]
  have hRl : ∑ i, α i * ∫⁻ θ, ∫⁻ x, (if i = j then B.indicator 1 x else 0)
      ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) ∂(μ i) =
      α j * ∫⁻ θ, (Measure.pi fun _ : Fin n ↦ law ν y θ) B ∂(μ j) := by
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, lintegral_indicator_one hB]
    · intro i _ hij; simp [hij]
    · simp
  rw [← hRl, hR]
  have hfin : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ law ν y θ), ∑ i, weight ν y α μ x i ≠ ∞ :=
    (ae_weight_ne_top hf hμ hθ.2).mono fun x hx ↦ ENNReal.sum_ne_top.2 fun i _ ↦ hx i
  refine lintegral_congr_ae (hfin.mono fun x hx ↦ ?_)
  refine congrArg (fun t ↦ (likelihood ν y x θ)⁻¹ * t) ?_
  have h4 : ∀ i, α i * ∫⁻ θ', posterior ν y α μ x j * likelihood ν y x θ' ∂(μ i) =
      posterior ν y α μ x j * weight ν y α μ x i := fun i ↦ by
    rw [lintegral_const_mul _ (measurable_likelihood_right hf x), weight, mul_left_comm]
  have h6 : ∑ i, posterior ν y α μ x j * weight ν y α μ x i = weight ν y α μ x j := by
    rw [← Finset.mul_sum, posterior]
    by_cases h0 : ∑ i, weight ν y α μ x i = 0
    · rw [h0, mul_zero, (Finset.sum_eq_zero_iff.1 h0) j (Finset.mem_univ j)]
    · rw [ENNReal.div_mul_cancel h0 hx]
  by_cases hxB : x ∈ B
  · simp_rw [Set.indicator_of_mem hxB, h4]
    rw [h6, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
    simp [weight]
  · simp [Set.indicator_of_notMem hxB]

/-! ### The Bayes solutions -/

variable [MeasurableSpace J] [MeasurableSingletonClass J]

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- The mean loss is finite for a bounded loss function. -/
theorem risk_ne_top (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j))
    {L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞} {C : ℝ≥0} (hL : ∀ j θ i, L j θ i ≤ C)
    (δ : (Fin n → 𝓧) → J) : risk ν y α μ L δ ≠ ∞ := by
  refine ENNReal.sum_ne_top.2 fun j _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top
    (ENNReal.coe_ne_top (r := C)) ?_)
  have := (hμ j).isProbabilityMeasure
  calc ∫⁻ θ, ∫⁻ x, L j θ (δ x) ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) ∂(μ j)
      ≤ ∫⁻ _θ, (C : ℝ≥0∞) ∂(μ j) := by
        refine lintegral_mono_ae (((hμ j).ae_mem hf).mono fun θ hθ ↦ ?_)
        have := isProbabilityMeasure_law hf hθ.2
        calc ∫⁻ x, L j θ (δ x) ∂(Measure.pi fun _ : Fin n ↦ law ν y θ)
            ≤ ∫⁻ _x, (C : ℝ≥0∞) ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) :=
              lintegral_mono fun x ↦ hL _ _ _
          _ = C := by simp
    _ = C := by simp

/-- **The Bayes solutions for a bounded loss function** are the rules that, with probability one,
make the a posteriori expected loss least. -/
theorem isBayesSolution_iff_posteriorLoss (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j))
    {L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞} (hLm : ∀ j i, Measurable fun θ ↦ L j θ i)
    {C : ℝ≥0} (hL : ∀ j θ i, L j θ i ≤ C) {δ : (Fin n → 𝓧) → J} (hδ : Measurable δ) :
    IsBayesSolution ν y α μ L δ ↔
      ∀ θ ∈ naturalSpace ν y, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ law ν y θ), ∀ i,
        posteriorLoss ν y α μ L x (δ x) ≤ posteriorLoss ν y α μ L x i := by
  have hprob := fun j ↦ (hμ j).isProbabilityMeasure
  -- the sample space is not empty, and neither is the set of models
  have hX : Nonempty 𝓧 := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hf.ne_zero (Measure.eq_zero_of_isEmpty ν)
  have hJ : Nonempty J := ⟨δ fun _ ↦ hX.some⟩
  obtain ⟨θ, hθ⟩ := ((hμ hJ.some).ae_mem hf).exists
  rw [ae_pi_law_iff hf hθ.2]
  set R : J → (Fin n → 𝓧) → ℝ≥0∞ := fun i x ↦
    (likelihood ν y x θ)⁻¹ * posteriorLoss ν y α μ L x i with hR
  have hRm : ∀ i, Measurable (R i) := fun i ↦
    (measurable_likelihood_left hf θ).inv.mul
      (measurable_posteriorLoss hf hLm i)
  have hRfin : ∀ i, ∫⁻ x, R i x ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) ≠ ∞ := fun i ↦ by
    rw [← risk_eq hf hμ hθ.2 hLm (measurable_const : Measurable fun _ : Fin n → 𝓧 ↦ i)]
    exact risk_ne_top hf hμ hL _
  have key := lintegral_choice_le_iff hRm hRfin hδ
  have hcancel : ∀ x i, R (δ x) x ≤ R i x ↔
      posteriorLoss ν y α μ L x (δ x) ≤ posteriorLoss ν y α μ L x i := fun x i ↦
    ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.2 (likelihood_ne_top x θ))
      (ENNReal.inv_ne_top.2 (likelihood_ne_zero x θ))
  simp only [hcancel] at key
  rw [← key, IsBayesSolution]
  simp only [hδ, true_and]
  refine forall₂_congr fun δ' hδ' ↦ ?_
  rw [risk_eq hf hμ hθ.2 hLm hδ, risk_eq hf hμ hθ.2 hLm hδ']

variable [DecidableEq J]

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- For a fixed penalty `c`, the a posteriori expected loss of the guess `i` and `c` times the
weight of the model `i` add up to `c` times the sum of all weights. -/
theorem posteriorLoss_add_weight (c : ℝ≥0) (x : Fin n → 𝓧) (i : J) :
    posteriorLoss ν y α μ (fun j _ i ↦ if i = j then 0 else (c : ℝ≥0∞)) x i +
      c * weight ν y α μ x i = c * ∑ j, weight ν y α μ x j := by
  rw [posteriorLoss, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ weight ν y α μ x j) (Finset.mem_univ i), mul_add,
    Finset.mul_sum]
  simp only [ite_true, zero_mul, lintegral_zero, mul_zero, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [(Finset.ne_of_mem_erase hj).symm, ite_false]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, weight]
  ring

/-- **With a fixed penalty for guessing the wrong model**, the Bayes solutions are the rules that,
with probability one, select a model of the largest weight. -/
theorem isBayesSolution_iff_weight (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) {c : ℝ≥0} (hc : 0 < c)
    {δ : (Fin n → 𝓧) → J} (hδ : Measurable δ) :
    IsBayesSolution ν y α μ (fun j _ i ↦ if i = j then 0 else (c : ℝ≥0∞)) δ ↔
      ∀ θ ∈ naturalSpace ν y, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ law ν y θ), ∀ j,
        weight ν y α μ x j ≤ weight ν y α μ x (δ x) := by
  rw [isBayesSolution_iff_posteriorLoss (L := fun j _ i ↦ if i = j then 0 else (c : ℝ≥0∞)) (C := c)
    hf hμ (fun j i ↦ measurable_const) (fun j θ i ↦ by split_ifs <;> simp) hδ]
  refine forall₂_congr fun θ hθ ↦ eventually_congr ?_
  filter_upwards [ae_weight_ne_top (α := α) (n := n) hf hμ hθ] with x hx
  refine forall_congr' fun j ↦ ?_
  have h1 := posteriorLoss_add_weight (ν := ν) (y := y) (α := α) (μ := μ) c x j
  have h2 := posteriorLoss_add_weight (ν := ν) (y := y) (α := α) (μ := μ) c x (δ x)
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hT : (c : ℝ≥0∞) * ∑ j, weight ν y α μ x j ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sum_ne_top.2 fun i _ ↦ hx i)
  set a := posteriorLoss ν y α μ (fun j _ i ↦ if i = j then 0 else (c : ℝ≥0∞)) x j
  set a' := posteriorLoss ν y α μ (fun j _ i ↦ if i = j then 0 else (c : ℝ≥0∞)) x (δ x)
  have ha : a ≠ ∞ := ne_top_of_le_ne_top hT (h1 ▸ le_self_add)
  have ha' : a' ≠ ∞ := ne_top_of_le_ne_top hT (h2 ▸ le_self_add)
  have hw : ∀ i, (c : ℝ≥0∞) * weight ν y α μ x i ≠ ∞ := fun i ↦
    ENNReal.mul_ne_top ENNReal.coe_ne_top (hx i)
  have h3 : a + c * weight ν y α μ x j = a' + c * weight ν y α μ x (δ x) := h1.trans h2.symm
  constructor
  · intro h
    by_contra hlt
    refine (ENNReal.add_lt_add_of_le_of_lt ha' h ?_).ne h3.symm
    exact (ENNReal.mul_lt_mul_iff_right hc0 ENNReal.coe_ne_top).2 (not_le.1 hlt)
  · intro h
    by_contra hlt
    refine (ENNReal.add_lt_add_of_lt_of_le (hw j) (not_le.1 hlt) ?_).ne h3
    exact (ENNReal.mul_le_mul_iff_right hc0 ENNReal.coe_ne_top).2 h

omit [MeasurableSpace J] [MeasurableSingletonClass J] [DecidableEq J] in
/-- One model is a posteriori at least as probable as another one if and only if its weight is at
least as large. -/
theorem posterior_le_posterior_iff (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hα : ∀ j, 0 < α j) {x : Fin n → 𝓧}
    (hx : ∀ j, weight ν y α μ x j ≠ ∞) (i j : J) :
    posterior ν y α μ x i ≤ posterior ν y α μ x j ↔ weight ν y α μ x i ≤ weight ν y α μ x j := by
  have hpos : weight ν y α μ x j ≠ 0 := by
    have := (hμ j).isProbabilityMeasure
    refine mul_ne_zero (by exact_mod_cast (hα j).ne') ?_
    rw [Ne, lintegral_eq_zero_iff (measurable_likelihood_right hf x)]
    intro h0
    obtain ⟨θ', hθ'⟩ := h0.exists
    exact likelihood_ne_zero x θ' hθ'
  have h0 : ∑ i, weight ν y α μ x i ≠ 0 := fun h ↦
    hpos (Finset.sum_eq_zero_iff.1 h j (Finset.mem_univ j))
  have htop : ∑ i, weight ν y α μ x i ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ ↦ hx i
  rw [posterior, posterior, ENNReal.div_le_iff h0 htop, ENNReal.div_mul_cancel h0 htop]

/-- (`s2:posterior`) **The Bayes solution consists of selecting the model that is a posteriori most
probable**, with a fixed penalty for guessing the wrong model. -/
theorem isBayesSolution_iff_posterior (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hα : ∀ j, 0 < α j) {c : ℝ≥0}
    (hc : 0 < c) {δ : (Fin n → 𝓧) → J} (hδ : Measurable δ) :
    IsBayesSolution ν y α μ (fun j _ i ↦ if i = j then 0 else (c : ℝ≥0∞)) δ ↔
      ∀ θ ∈ naturalSpace ν y, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ law ν y θ), ∀ j,
        posterior ν y α μ x j ≤ posterior ν y α μ x (δ x) := by
  rw [isBayesSolution_iff_weight hf hμ hc hδ]
  refine forall₂_congr fun θ hθ ↦ eventually_congr ?_
  filter_upwards [ae_weight_ne_top (α := α) (n := n) hf hμ hθ] with x hx
  exact forall_congr' fun j ↦ (posterior_le_posterior_iff hf hμ hα hx j (δ x)).symm

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [DecidableEq J] in
/-- The weight of a model is `exp S(Y, n, j)` when it is finite. -/
theorem weight_eq_exp_S (hf : IsKoopmanDarmois ν y) {j : J}
    (hμ : IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hα : 0 < α j) {x : Fin n → 𝓧}
    (hx : weight ν y α μ x j ≠ ∞) :
    weight ν y α μ x j =
      ENNReal.ofReal (Real.exp (S ν y (m j) (α j) (μ j) (average y x) n)) := by
  have hprob := hμ.isProbabilityMeasure
  have hα0 : (α j : ℝ≥0∞) ≠ 0 := by exact_mod_cast hα.ne'
  have hα' : (0 : ℝ) < α j := hα
  have hfin : ∫⁻ θ, likelihood ν y x θ ∂(μ j) ≠ ∞ := fun h ↦ hx (by
    rw [weight, h, ENNReal.mul_top hα0])
  have hl : ∀ θ, likelihood ν y x θ =
      ENNReal.ofReal (Real.exp ((⟪average y x, θ⟫ - b ν y θ) * n)) := fun θ ↦ by
    rw [likelihood, prod_f]
  simp_rw [hl] at hfin
  have hm : AEStronglyMeasurable (fun θ ↦ Real.exp ((⟪average y x, θ⟫ - b ν y θ) * n)) (μ j) :=
    (Real.measurable_exp.comp ((measurable_logLikelihood hf _).mul_const _)).aestronglyMeasurable
  have hint : Integrable (fun θ ↦ Real.exp ((⟪average y x, θ⟫ - b ν y θ) * n)) (μ j) :=
    (lintegral_ofReal_ne_top_iff_integrable hm
      (Eventually.of_forall fun θ ↦ (Real.exp_pos _).le)).1 hfin
  have hpos := integral_exp_pos hint
  rw [S_eq_log hf hμ, Real.exp_log (by positivity), weight]
  simp_rw [hl]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun θ ↦ (Real.exp_pos _).le),
    ENNReal.ofReal_mul hα'.le, ENNReal.ofReal_coe_nnreal]

/-- (`s2:bayes-solution`) **The Bayes solution chooses the `j` that maximizes `S(Y, n, j)`**: with a
fixed penalty for guessing the wrong model, a rule is a Bayes solution if and only if, with
probability one, it chooses a `j` that maximizes `S(Y, n, j)`. -/
theorem bayes_solution (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hα : ∀ j, 0 < α j) {c : ℝ≥0}
    (hc : 0 < c) {δ : (Fin n → 𝓧) → J} (hδ : Measurable δ) :
    IsBayesSolution ν y α μ (fun j _ i ↦ if i = j then 0 else (c : ℝ≥0∞)) δ ↔
      ∀ θ ∈ naturalSpace ν y, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ law ν y θ), ∀ j,
        S ν y (m j) (α j) (μ j) (average y x) n ≤
          S ν y (m (δ x)) (α (δ x)) (μ (δ x)) (average y x) n := by
  rw [isBayesSolution_iff_posterior hf hμ hα hc hδ]
  refine forall₂_congr fun θ hθ ↦ eventually_congr ?_
  filter_upwards [ae_weight_ne_top (α := α) (n := n) hf hμ hθ] with x hx
  refine forall_congr' fun j ↦ ?_
  rw [posterior_le_posterior_iff hf hμ hα hx, weight_eq_exp_S hf (hμ j) (hα j) (hx j),
    weight_eq_exp_S hf (hμ (δ x)) (hα (δ x)) (hx (δ x)),
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp]

end Schwarz1978
