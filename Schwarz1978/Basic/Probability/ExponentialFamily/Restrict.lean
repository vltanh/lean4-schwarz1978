module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Schwarz1978.Basic.Probability.ExponentialFamily.Basic

/-!
# Exponential families: the restriction to an affine subspace

The members of an exponential family whose parameters lie in an affine subspace `θ₀ + D` form an
exponential family again: its base measure is the member with parameter `θ₀`, its statistic is the
orthogonal projection of `T` to `D`, and its parameters are the vectors of `D`.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped RealInnerProductSpace ENNReal

namespace ExponentialFamily

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure 𝓧} {T : 𝓧 → E} {θ₀ : E} (D : Submodule ℝ E) [D.HasOrthogonalProjection]

/-- The statistic of the family restricted to the parameters `θ₀ + D`. -/
noncomputable def restrictStatistic (T : 𝓧 → E) (x : 𝓧) : D := D.orthogonalProjectionOnto (T x)

omit [MeasurableSpace 𝓧] in
theorem inner_restrictStatistic (u : D) (x : 𝓧) :
    ⟪u, restrictStatistic D T x⟫ = ⟪(u : E), T x⟫ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u (T x)

theorem aestronglyMeasurable_restrictStatistic (hT : AEStronglyMeasurable T ν) :
    AEStronglyMeasurable (restrictStatistic D T) (ν.tilted fun x ↦ ⟪θ₀, T x⟫) :=
  (D.orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable hT).mono_ac
    (tilted_absolutelyContinuous _ _)

/-- The natural parameter space of the restricted family. -/
theorem mem_naturalParameterSpace_restrict (h₀ : θ₀ ∈ naturalParameterSpace ν T) (u : D) :
    u ∈ naturalParameterSpace (ν.tilted fun x ↦ ⟪θ₀, T x⟫) (restrictStatistic D T) ↔
      θ₀ + u ∈ naturalParameterSpace ν T := by
  rw [mem_naturalParameterSpace, mem_naturalParameterSpace, integrable_tilted_iff h₀]
  refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul]
  rw [inner_restrictStatistic, inner_add_left, exp_add]

/-- The log-partition function of the restricted family. -/
theorem logPartition_restrict [NeZero ν] (h₀ : θ₀ ∈ naturalParameterSpace ν T) {u : D}
    (hu : θ₀ + u ∈ naturalParameterSpace ν T) :
    logPartition (ν.tilted fun x ↦ ⟪θ₀, T x⟫) (restrictStatistic D T) u =
      logPartition ν T (θ₀ + u) - logPartition ν T θ₀ := by
  have h : (fun x ↦ exp ⟪u, restrictStatistic D T x⟫) = fun x ↦ exp ⟪(u : E), T x⟫ := by
    funext x; rw [inner_restrictStatistic]
  rw [logPartition, h, integral_exp_tilted]
  have h' : (fun x ↦ exp (((fun x ↦ ⟪θ₀, T x⟫) + fun x ↦ ⟪(u : E), T x⟫) x)) =
      fun x ↦ exp ⟪θ₀ + u, T x⟫ := by
    funext x; rw [Pi.add_apply, inner_add_left]
  rw [h', log_div (integral_exp_pos hu).ne' (integral_exp_pos h₀).ne']
  rfl

/-- A property of the base measure that holds almost everywhere for a member of the family holds
almost everywhere for the base measure, and conversely. -/
theorem ae_tilted_iff (h₀ : θ₀ ∈ naturalParameterSpace ν T) {p : 𝓧 → Prop} :
    (∀ᵐ x ∂(ν.tilted fun x ↦ ⟪θ₀, T x⟫), p x) ↔ ∀ᵐ x ∂ν, p x :=
  ⟨fun h ↦ (absolutelyContinuous_tilted h₀).ae_le h,
    fun h ↦ (tilted_absolutelyContinuous _ _).ae_le h⟩

end ExponentialFamily
