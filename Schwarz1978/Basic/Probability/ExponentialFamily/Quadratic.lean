module

public import Mathlib.Probability.Moments.Variance
public import Schwarz1978.Basic.Probability.ExponentialFamily.Derivatives

/-!
# Exponential families: quadratic bounds from the covariance matrix

If no nonzero linear function of the statistic is almost everywhere constant, the covariance matrix
is positive definite in the interior of the natural parameter space, and Taylor's formula puts the
log-partition function, minus its linear part at a point, between two multiples of the squared
distance near the point.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology ProbabilityTheory Asymptotics
open scoped RealInnerProductSpace ENNReal

/-- A continuous quadratic form that is positive away from zero is bounded below by a positive
multiple of the squared norm. More generally, one that is larger than `l ‖v‖²` away from zero is at
least `(l + δ) ‖v‖²` for some `δ > 0`. -/
theorem exists_pos_mul_sq_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (H : E →L[ℝ] E) {l : ℝ}
    (hpos : ∀ v : E, v ≠ 0 → l * ‖v‖ ^ 2 < ⟪H v, v⟫) :
    ∃ δ > 0, ∀ v : E, (l + δ) * ‖v‖ ^ 2 ≤ ⟪H v, v⟫ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, fun v ↦ by simp [Subsingleton.elim v 0]⟩
  have hcont : Continuous fun v : E ↦ ⟪H v, v⟫ := H.continuous.inner continuous_id
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.continuousOn
  have hw1 : ‖w‖ = 1 := by simpa using hw
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw1
  refine ⟨⟪H w, w⟫ - l, by have := hpos w hw0; rw [hw1] at this; linarith, fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, hv'.ne']
  have h := hmin hmem
  simp only [mem_ofPred_eq, map_smul, real_inner_smul_left, real_inner_smul_right] at h
  calc (l + (⟪H w, w⟫ - l)) * ‖v‖ ^ 2 = ⟪H w, w⟫ * ‖v‖ ^ 2 := by ring
    _ ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪H v, v⟫)) * ‖v‖ ^ 2 := by gcongr
    _ = ⟪H v, v⟫ := by field_simp

namespace ExponentialFamily

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ν : Measure 𝓧} {T : 𝓧 → E} {θ : E}

/-- **The covariance matrix is positive definite** if no nonzero linear function of the statistic is
almost everywhere constant. -/
theorem variance_inner_pos [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hfull : ∀ v : E, v ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ = c)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) {v : E} (hv : v ≠ 0) :
    0 < Var[fun x ↦ ⟪v, T x⟫; ν.tilted fun x ↦ ⟪θ, T x⟫] := by
  have hprob : IsProbabilityMeasure (ν.tilted fun x ↦ ⟪θ, T x⟫) :=
    isProbabilityMeasure_tilted (interior_subset hθ)
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 ↦ ?_
  have hL := memLp_two_inner hT hθ v
  have hev : eVar[fun x ↦ ⟪v, T x⟫; ν.tilted fun x ↦ ⟪θ, T x⟫] = 0 := by
    rw [← hL.ofReal_variance_eq, ← h0, ENNReal.ofReal_zero]
  have hae := (evariance_eq_zero_iff hL.aemeasurable).1 hev
  exact hfull v hv _ ((absolutelyContinuous_tilted (interior_subset hθ)).ae_le hae)

/-- There are positive `λ₁`, `λ₂` such that all the eigenvalues of the covariance matrix lie
strictly between `2 λ₂` and `2 λ₁`. -/
theorem exists_eigenvalue_bounds [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hfull : ∀ v : E, v ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ = c)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) :
    ∃ l₁ > 0, ∃ l₂ > 0, ∀ v : E, v ≠ 0 →
      2 * l₂ * ‖v‖ ^ 2 < Var[fun x ↦ ⟪v, T x⟫; ν.tilted fun x ↦ ⟪θ, T x⟫] ∧
      Var[fun x ↦ ⟪v, T x⟫; ν.tilted fun x ↦ ⟪θ, T x⟫] < 2 * l₁ * ‖v‖ ^ 2 := by
  obtain ⟨H, -, hH⟩ := hasFDerivAt_mean hT hθ
  have hvar : ∀ v, ⟪H v, v⟫ = Var[fun x ↦ ⟪v, T x⟫; ν.tilted fun x ↦ ⟪θ, T x⟫] := fun v ↦ by
    rw [hH, covariance_self (memLp_two_inner hT hθ v).aemeasurable]
  obtain ⟨δ, hδ, hlow⟩ := exists_pos_mul_sq_norm_le H (l := 0) fun v hv ↦ by
    rw [zero_mul, hvar]; exact variance_inner_pos hT hfull hθ hv
  refine ⟨(‖H‖ + 1) / 2, by positivity, δ / 4, by positivity, fun v hv ↦ ?_⟩
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [← hvar]
  constructor
  · refine lt_of_lt_of_le ?_ (hlow v)
    have : 0 < ‖v‖ ^ 2 := by positivity
    nlinarith
  · calc ⟪H v, v⟫ ≤ ‖H v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ‖H‖ * ‖v‖ * ‖v‖ := by gcongr; exact H.le_opNorm v
      _ < 2 * ((‖H‖ + 1) / 2) * ‖v‖ ^ 2 := by
        have : 0 < ‖v‖ ^ 2 := by positivity
        nlinarith

/-- **The Taylor expansion of the log-partition function.** If `2 λ₁` and `2 λ₂` are larger and
smaller than all the eigenvalues of the covariance matrix at `θ`, then near `θ` the log-partition
function minus its linear part lies strictly between `λ₂ ‖h‖²` and `λ₁ ‖h‖²`. -/
theorem eventually_quadratic_bounds [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) {l₁ l₂ : ℝ}
    (hl : ∀ v : E, v ≠ 0 →
      2 * l₂ * ‖v‖ ^ 2 < Var[fun x ↦ ⟪v, T x⟫; ν.tilted fun x ↦ ⟪θ, T x⟫] ∧
      Var[fun x ↦ ⟪v, T x⟫; ν.tilted fun x ↦ ⟪θ, T x⟫] < 2 * l₁ * ‖v‖ ^ 2) :
    ∀ᶠ h in 𝓝 (0 : E), h ≠ 0 →
      l₂ * ‖h‖ ^ 2 < logPartition ν T (θ + h) - logPartition ν T θ - ⟪mean ν T θ, h⟫ ∧
      logPartition ν T (θ + h) - logPartition ν T θ - ⟪mean ν T θ, h⟫ < l₁ * ‖h‖ ^ 2 := by
  obtain ⟨H, hderiv, hH⟩ := hasFDerivAt_mean hT hθ
  have hvar : ∀ v, ⟪H v, v⟫ = Var[fun x ↦ ⟪v, T x⟫; ν.tilted fun x ↦ ⟪θ, T x⟫] := fun v ↦ by
    rw [hH, covariance_self (memLp_two_inner hT hθ v).aemeasurable]
  obtain ⟨δ, hδ, hlow⟩ := exists_pos_mul_sq_norm_le H (l := 2 * l₂) fun v hv ↦ by
    rw [hvar]; exact (hl v hv).1
  obtain ⟨δ', hδ', hupp⟩ := exists_pos_mul_sq_norm_le (-H) (l := -(2 * l₁)) fun v hv ↦ by
    rw [neg_apply, inner_neg_left, hvar]; linarith [(hl v hv).2]
  have h1 : ∀ᶠ x in 𝓝 θ, HasFDerivAt (logPartition ν T) (innerSL ℝ (mean ν T x)) x := by
    filter_upwards [isOpen_interior.mem_nhds hθ] with x hx
    exact hasFDerivAt_logPartition hT hx
  have h2 : HasFDerivAt (fun x ↦ innerSL ℝ (mean ν T x)) ((innerSL ℝ).comp H) θ :=
    (innerSL ℝ).hasFDerivAt.comp θ hderiv
  have hT2 := isLittleO_taylor_two h1 h2 fun u v ↦ by
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [hH, hH, covariance_comm]
  rw [isLittleO_iff] at hT2
  have hε : 0 < min δ δ' / 4 := by positivity
  filter_upwards [hT2 hε] with h hh hne
  have hn : 0 < ‖h‖ ^ 2 := by have := norm_pos_iff.2 hne; positivity
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Real.norm_eq_abs] at hh
  rw [abs_of_pos hn] at hh
  have hlo := hlow h
  have hup := hupp h
  rw [neg_apply, inner_neg_left] at hup
  have hm1 : min δ δ' ≤ δ := min_le_left _ _
  have hm2 : min δ δ' ≤ δ' := min_le_right _ _
  obtain ⟨ha, hb⟩ := abs_le.1 hh
  constructor <;> nlinarith

end ExponentialFamily
