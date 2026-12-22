module

public import Mathlib.Probability.Independence.Integration

/-!
# Products of measures with densities

The product of measures with densities with respect to probability measures has the product of the
densities as its density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {ι 𝓧 : Type*} [Fintype ι] [MeasurableSpace 𝓧]

/-- The product of the measures with density `p` with respect to a probability measure `P` has the
density `x ↦ ∏ i, p (x i)` with respect to the product of copies of `P`. -/
theorem MeasureTheory.Measure.pi_withDensity (P : Measure 𝓧) [IsProbabilityMeasure P] {p : 𝓧 → ℝ≥0∞}
    (hp : Measurable p) [SigmaFinite (P.withDensity p)] :
    Measure.pi (fun _ : ι ↦ P.withDensity p) =
      (Measure.pi fun _ : ι ↦ P).withDensity fun x ↦ ∏ i, p (x i) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hm : ∀ i, Measurable ((s i).indicator p) := fun i ↦ hp.indicator (hs i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h1 : (fun x : ι → 𝓧 ↦ (Set.univ.pi s).indicator (fun x ↦ ∏ i, p (x i)) x) =
      fun x ↦ ∏ i, (s i).indicator p (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [h1, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : ι → 𝓧) ↦ (s i).indicator p (x i))
    (iIndepFun_pi (X := fun i ↦ (s i).indicator p) fun i ↦ (hm i).aemeasurable)
    fun i ↦ (hm i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact (measurePreserving_eval (fun _ : ι ↦ P) i).lintegral_comp (hm i)
