module

public import Schwarz1978.Basic.Analysis.ConcaveDecay
public import Schwarz1978.Basic.Probability.ExponentialFamily.Quadratic
public import Schwarz1978.Basic.Probability.ExponentialFamily.Restrict

/-!
# Bounds for the log-partition function around a point

At an interior point `θ` of the natural parameter space of a family whose statistic satisfies no
affine relation, the log-partition function minus its linear part at `θ` lies between two positive
multiples of `‖h‖²` for small `h`, and grows at least linearly in `‖h‖` for the others. The same
holds along a subspace `D`, for a parameter `θ₀` that is only interior relative to `θ₀ + D`.

## Main results

* `ExponentialFamily.exists_bounds`: the bounds at an interior point, with the mean as the slope.
* `ExponentialFamily.exists_bounds_restrict`: the bounds along `θ₀ + D`.
* `ExponentialFamily.exists_covariance_restrict`: the covariance matrix along `θ₀ + D`.
* `ExponentialFamily.strictConvexOn_logPartition_of_covariance`: strict convexity.
* `ExponentialFamily.exists_bounds_of_isMaxOn`: the bounds for `⟪Y, θ⟫ - b(θ)` around the point
  where it is largest on `θ₀ + D`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace ExponentialFamily

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ν : Measure 𝓧} {T : 𝓧 → E} {θ θ₀ Y : E}

/-- **Quadratic and linear bounds** for the log-partition function minus its linear part at an
interior point `θ` of the natural parameter space. -/
theorem exists_bounds [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hfull : ∀ v : E, v ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ = c)
    (hθ : θ ∈ interior (naturalParameterSpace ν T)) :
    ∃ l₁ > 0, ∃ l₂ > 0, ∃ r > 0, (∀ h, ‖h‖ ≤ r → θ + h ∈ naturalParameterSpace ν T) ∧
      (∀ h, h ≠ 0 → ‖h‖ ≤ r →
        l₂ * ‖h‖ ^ 2 < logPartition ν T (θ + h) - logPartition ν T θ - ⟪mean ν T θ, h⟫ ∧
        logPartition ν T (θ + h) - logPartition ν T θ - ⟪mean ν T θ, h⟫ < l₁ * ‖h‖ ^ 2) ∧
      ∀ h, θ + h ∈ naturalParameterSpace ν T → r ≤ ‖h‖ →
        l₂ * r * ‖h‖ ≤ logPartition ν T (θ + h) - logPartition ν T θ - ⟪mean ν T θ, h⟫ := by
  obtain ⟨l₁, hl₁, l₂, hl₂, hl⟩ := exists_eigenvalue_bounds hT hfull hθ
  have hin : ∀ᶠ h in 𝓝 (0 : E), θ + h ∈ naturalParameterSpace ν T := by
    have : Tendsto (fun h : E ↦ θ + h) (𝓝 0) (𝓝 θ) := by
      have hc : Continuous fun h : E ↦ θ + h := by fun_prop
      simpa only [add_zero] using hc.tendsto 0
    exact this (mem_interior_iff_mem_nhds.1 hθ)
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff.1
    (hin.and (eventually_quadratic_bounds hT hθ hl))
  have hb : ∀ h : E, ‖h‖ ≤ r' / 2 → _ := fun h hh ↦
    hball (y := h) (by rw [dist_zero_right]; linarith)
  refine ⟨l₁, hl₁, l₂, hl₂, r' / 2, by positivity, fun h hh ↦ (hb h hh).1,
    fun h hne hh ↦ (hb h hh).2 hne, fun h hmem hh ↦ ?_⟩
  have hr : 0 < r' / 2 := by positivity
  have hconc : ConcaveOn ℝ (naturalParameterSpace ν T)
      fun θ' ↦ ⟪mean ν T θ, θ'⟫ - logPartition ν T θ' := by
    have h1 : ConcaveOn ℝ (naturalParameterSpace ν T) fun θ' ↦ ⟪mean ν T θ, θ'⟫ :=
      ((innerSL ℝ (mean ν T θ)).toLinearMap.concaveOn (convex_naturalParameterSpace hT))
    exact h1.sub (convexOn_logPartition hT)
  have hdecay := hconc.le_sub_mul_norm_div (x₀ := θ) (r := r' / 2) (δ := l₂ * (r' / 2) ^ 2)
    (interior_subset hθ) hr (fun x hx hxr ↦ ?_) hmem (by simpa using hh)
  · simp only [add_sub_cancel_left, inner_add_right] at hdecay
    have : l₂ * (r' / 2) ^ 2 * (‖h‖ / (r' / 2)) = l₂ * (r' / 2) * ‖h‖ := by field_simp
    linarith
  · have hne : x - θ ≠ 0 := by rw [← norm_pos_iff, hxr]; exact hr
    have h2 := ((hb (x - θ) hxr.le).2 hne).1
    rw [hxr, add_sub_cancel, inner_sub_right] at h2
    linarith

/-- The statistic of the restricted family satisfies no affine relation either. -/
theorem full_restrictStatistic (D : Submodule ℝ E)
    (hfull : ∀ v : E, v ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ = c)
    (h₀ : θ₀ ∈ naturalParameterSpace ν T) (v : D) (hv : v ≠ 0) (c : ℝ) :
    ¬ ∀ᵐ x ∂(ν.tilted fun x ↦ ⟪θ₀, T x⟫), ⟪v, restrictStatistic D T x⟫ = c := by
  rw [ae_tilted_iff h₀]
  simp_rw [inner_restrictStatistic]
  exact hfull v (by simpa using hv) c

/-- A parameter that is interior relative to `θ₀ + D` is an interior point of the natural parameter
space of the restricted family. -/
theorem zero_mem_interior_restrict (D : Submodule ℝ E) (h₀ : θ₀ ∈ naturalParameterSpace ν T)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hD : ∀ u ∈ D, ‖u‖ < r₀ → θ₀ + u ∈ naturalParameterSpace ν T) :
    (0 : D) ∈ interior
      (naturalParameterSpace (ν.tilted fun x ↦ ⟪θ₀, T x⟫) (restrictStatistic D T)) := by
  refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨r₀, hr₀, fun u hu ↦ ?_⟩)
  rw [mem_naturalParameterSpace_restrict D h₀]
  exact hD u u.2 (by simpa using hu)

/-- The member of the restricted family with the parameter `0` is the member `θ₀` of the family. -/
theorem tilted_restrict_zero [NeZero ν] (D : Submodule ℝ E) (h₀ : θ₀ ∈ naturalParameterSpace ν T) :
    ((ν.tilted fun x ↦ ⟪θ₀, T x⟫).tilted fun x ↦ ⟪(0 : D), restrictStatistic D T x⟫) =
      ν.tilted fun x ↦ ⟪θ₀, T x⟫ := by
  have hprob : IsProbabilityMeasure (ν.tilted fun x ↦ ⟪θ₀, T x⟫) := isProbabilityMeasure_tilted h₀
  simp_rw [inner_zero_left]
  exact tilted_const _ 0

/-- The statistic of the restricted family is square-integrable. -/
theorem memLp_restrictStatistic [NeZero ν] (hT : AEStronglyMeasurable T ν) (D : Submodule ℝ E)
    (h₀ : θ₀ ∈ naturalParameterSpace ν T) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hD : ∀ u ∈ D, ‖u‖ < r₀ → θ₀ + u ∈ naturalParameterSpace ν T) :
    MemLp (restrictStatistic D T) 2 (ν.tilted fun x ↦ ⟪θ₀, T x⟫) := by
  have hTD := aestronglyMeasurable_restrictStatistic (θ₀ := θ₀) D hT
  rw [memLp_two_iff_integrable_sq_norm hTD]
  have h := integrable_tilted_of_growth hTD (zero_mem_interior_restrict D h₀ hr₀ hD)
    (hTD.norm.pow 2) (C := 1) (k := 2) fun x ↦ by simp
  rwa [tilted_restrict_zero D h₀] at h

/-- The covariance matrix of the statistic of the restricted family is positive definite. -/
theorem exists_covariance_restrict [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hfull : ∀ v : E, v ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ = c) (D : Submodule ℝ E)
    (h₀ : θ₀ ∈ naturalParameterSpace ν T) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hD : ∀ u ∈ D, ‖u‖ < r₀ → θ₀ + u ∈ naturalParameterSpace ν T) :
    ∃ H : D →L[ℝ] D, (H : D →ₗ[ℝ] D).IsSymmetric ∧ (∀ v ≠ 0, 0 < ⟪H v, v⟫) ∧
      ∀ v, ⟪H v, v⟫ =
        Var[fun x ↦ ⟪restrictStatistic D T x, v⟫; ν.tilted fun x ↦ ⟪θ₀, T x⟫] := by
  have hprob : IsProbabilityMeasure (ν.tilted fun x ↦ ⟪θ₀, T x⟫) := isProbabilityMeasure_tilted h₀
  have hTD := aestronglyMeasurable_restrictStatistic (θ₀ := θ₀) D hT
  have h0 := zero_mem_interior_restrict D h₀ hr₀ hD
  obtain ⟨H, -, hH⟩ := hasFDerivAt_mean hTD h0
  rw [tilted_restrict_zero D h₀] at hH
  have hvar : ∀ v, ⟪H v, v⟫ =
      Var[fun x ↦ ⟪v, restrictStatistic D T x⟫; ν.tilted fun x ↦ ⟪θ₀, T x⟫] := fun v ↦ by
    rw [hH, covariance_self hTD.const_inner.aemeasurable]
  refine ⟨H, fun u v ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe]
    rw [hH, real_inner_comm, hH, covariance_comm]
  · have h := variance_inner_pos hTD (full_restrictStatistic D hfull h₀) h0 hv
    rw [tilted_restrict_zero D h₀] at h
    rwa [hvar]
  · rw [hvar]
    simp_rw [real_inner_comm v]

/-- **The bounds along a subspace** `D`, for a parameter `θ₀` that is interior relative to `θ₀ + D`,
with the mean of the statistic of the restricted family as the slope. -/
theorem exists_bounds_restrict [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hfull : ∀ v : E, v ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ = c) (D : Submodule ℝ E)
    (h₀ : θ₀ ∈ naturalParameterSpace ν T) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hD : ∀ u ∈ D, ‖u‖ < r₀ → θ₀ + u ∈ naturalParameterSpace ν T) {g : D}
    (hg : g = ∫ x, restrictStatistic D T x ∂(ν.tilted fun x ↦ ⟪θ₀, T x⟫)) :
    ∃ l₁ > 0, ∃ l₂ > 0, ∃ r > 0,
      (∀ h : D, ‖h‖ ≤ r → θ₀ + h ∈ naturalParameterSpace ν T) ∧
      (∀ h : D, h ≠ 0 → ‖h‖ ≤ r →
        l₂ * ‖h‖ ^ 2 < logPartition ν T (θ₀ + h) - logPartition ν T θ₀ - ⟪g, h⟫ ∧
        logPartition ν T (θ₀ + h) - logPartition ν T θ₀ - ⟪g, h⟫ < l₁ * ‖h‖ ^ 2) ∧
      ∀ h : D, θ₀ + h ∈ naturalParameterSpace ν T → r ≤ ‖h‖ →
        l₂ * r * ‖h‖ ≤ logPartition ν T (θ₀ + h) - logPartition ν T θ₀ - ⟪g, h⟫ := by
  have hprob : IsProbabilityMeasure (ν.tilted fun x ↦ ⟪θ₀, T x⟫) := isProbabilityMeasure_tilted h₀
  have h0 := zero_mem_interior_restrict D h₀ hr₀ hD
  obtain ⟨l₁, hl₁, l₂, hl₂, r, hr, hmem, hquad, hlin⟩ :=
    exists_bounds (aestronglyMeasurable_restrictStatistic D hT)
      (full_restrictStatistic D hfull h₀) h0
  have hB0 : logPartition (ν.tilted fun x ↦ ⟪θ₀, T x⟫) (restrictStatistic D T) 0 = 0 := by
    rw [logPartition_restrict D h₀ (by simpa using h₀)]; simp
  have hmean : mean (ν.tilted fun x ↦ ⟪θ₀, T x⟫) (restrictStatistic D T) 0 = g := by
    rw [mean, tilted_restrict_zero D h₀, hg]
  simp only [zero_add, hB0, sub_zero, hmean] at hmem hquad hlin
  refine ⟨l₁, hl₁, l₂, hl₂, r, hr, fun h hhr ↦ ?_, fun h hne hhr ↦ ?_, fun h hhΘ hhr ↦ ?_⟩
  · exact (mem_naturalParameterSpace_restrict D h₀ h).1 (hmem h hhr)
  · have hin := (mem_naturalParameterSpace_restrict D h₀ h).1 (hmem h hhr)
    have := hquad h hne hhr
    rwa [logPartition_restrict D h₀ hin] at this
  · have := hlin h ((mem_naturalParameterSpace_restrict D h₀ h).2 hhΘ) hhr
    rwa [logPartition_restrict D h₀ hhΘ] at this

/-- The bounds along a subspace `D`, for vectors of the whole space. -/
theorem exists_bounds_submodel [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hfull : ∀ v : E, v ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ = c) (D : Submodule ℝ E)
    (h₀ : θ₀ ∈ naturalParameterSpace ν T) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hD : ∀ u ∈ D, ‖u‖ < r₀ → θ₀ + u ∈ naturalParameterSpace ν T) :
    ∃ g : E, ∃ l₁ > 0, ∃ l₂ > 0, ∃ r > 0,
      (∀ h ∈ D, ‖h‖ ≤ r → θ₀ + h ∈ naturalParameterSpace ν T) ∧
      (∀ h ∈ D, h ≠ 0 → ‖h‖ ≤ r →
        l₂ * ‖h‖ ^ 2 < logPartition ν T (θ₀ + h) - logPartition ν T θ₀ - ⟪g, h⟫ ∧
        logPartition ν T (θ₀ + h) - logPartition ν T θ₀ - ⟪g, h⟫ < l₁ * ‖h‖ ^ 2) ∧
      ∀ h ∈ D, θ₀ + h ∈ naturalParameterSpace ν T → r ≤ ‖h‖ →
        l₂ * r * ‖h‖ ≤ logPartition ν T (θ₀ + h) - logPartition ν T θ₀ - ⟪g, h⟫ := by
  obtain ⟨l₁, hl₁, l₂, hl₂, r, hr, h1, h2, h3⟩ := exists_bounds_restrict hT hfull D h₀ hr₀ hD rfl
  exact ⟨_, l₁, hl₁, l₂, hl₂, r, hr, fun h hh ↦ h1 ⟨h, hh⟩,
    fun h hh hne ↦ h2 ⟨h, hh⟩ (by simpa using hne), fun h hh ↦ h3 ⟨h, hh⟩⟩

/-- **The log-partition function is strictly convex because the covariance matrix is positive
definite**: at an inner point of a segment, it exceeds its linear part by the bounds along the
segment. The point need not be interior to the natural parameter space, only relative to the
segment. The strictness comes from the covariance matrix; the bounds far from the point use the
convexity of the function (`convexOn_logPartition`). -/
theorem strictConvexOn_logPartition_of_covariance [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hfull : ∀ v : E, v ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ = c) :
    StrictConvexOn ℝ (naturalParameterSpace ν T) (logPartition ν T) := by
  have hconv := convex_naturalParameterSpace hT
  refine ⟨hconv, fun x hx z hz hne a c ha hc hac ↦ ?_⟩
  set p := a • x + c • z with hp
  have hpN : p ∈ naturalParameterSpace ν T := hconv hx hz ha.le hc.le hac
  have hv : z - x ≠ 0 := sub_ne_zero.2 hne.symm
  have hv0 : 0 < ‖z - x‖ := norm_pos_iff.2 hv
  -- the point is interior relative to the segment
  have hseg : ∀ t : ℝ, -c ≤ t → t ≤ a → p + t • (z - x) ∈ naturalParameterSpace ν T := by
    intro t h1 h2
    have h3 : p + t • (z - x) = (a - t) • x + (c + t) • z := by
      rw [hp, smul_sub, sub_smul, add_smul]; abel
    rw [h3]
    exact hconv hx hz (by linarith) (by linarith) (by linarith)
  obtain ⟨g, l₁, -, l₂, hl₂, r, hr, -, hquad, hlin⟩ := exists_bounds_submodel (θ₀ := p) hT hfull
    (Submodule.span ℝ {z - x}) hpN (r₀ := min a c * ‖z - x‖) (by positivity) (by
      intro u hu hur
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [norm_smul, mul_lt_mul_iff_left₀ hv0, Real.norm_eq_abs, abs_lt] at hur
      exact hseg t (by linarith [min_le_right a c]) (by linarith [min_le_left a c]))
  have hlt : ∀ t : ℝ, t ≠ 0 → p + t • (z - x) ∈ naturalParameterSpace ν T →
      logPartition ν T p + t * ⟪g, z - x⟫ < logPartition ν T (p + t • (z - x)) := by
    intro t ht hmem
    have hu : t • (z - x) ∈ Submodule.span ℝ {z - x} := Submodule.mem_span_singleton.2 ⟨t, rfl⟩
    have hu0 : t • (z - x) ≠ 0 := smul_ne_zero ht hv
    have hpos : 0 < ‖t • (z - x)‖ := norm_pos_iff.2 hu0
    rw [← real_inner_smul_right]
    rcases le_total ‖t • (z - x)‖ r with hr' | hr'
    · have h1 := (hquad _ hu hu0 hr').1
      have h2 : 0 < l₂ * ‖t • (z - x)‖ ^ 2 := by positivity
      linarith
    · have h1 := hlin _ hu hmem hr'
      have h2 : 0 < l₂ * r * ‖t • (z - x)‖ := by positivity
      linarith
  have hxp : p + (-c) • (z - x) = x := by
    rw [hp, neg_smul, smul_sub]
    calc _ = (a + c) • x := by rw [add_smul]; abel
      _ = x := by rw [hac, one_smul]
  have hzp : p + a • (z - x) = z := by
    rw [hp, smul_sub]
    calc _ = (a + c) • z := by rw [add_smul]; abel
      _ = z := by rw [hac, one_smul]
  have h1 := hlt (-c) (neg_ne_zero.2 hc.ne') (by rwa [hxp])
  have h2 := hlt a ha.ne' (by rwa [hzp])
  rw [hxp] at h1
  rw [hzp] at h2
  simp only [smul_eq_mul]
  have h3 := mul_lt_mul_of_pos_left h1 ha
  have h4 := mul_lt_mul_of_pos_left h2 hc
  have h5 : logPartition ν T p = a * logPartition ν T p + c * logPartition ν T p := by
    rw [← add_mul, hac, one_mul]
  linarith

/-- **The bounds around a maximum.** If `⟪Y, θ⟫ - b(θ)` is largest on `θ₀ + D` at `θ₀`, which is
interior relative to `θ₀ + D`, it lies below its maximum by an amount between two positive multiples
of the square of the distance to `θ₀` near `θ₀`, and by at least a multiple of the distance away
from `θ₀`. -/
theorem exists_bounds_of_isMaxOn [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hfull : ∀ v : E, v ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ = c) (D : Submodule ℝ E)
    (h₀ : θ₀ ∈ naturalParameterSpace ν T) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hD : ∀ u ∈ D, ‖u‖ < r₀ → θ₀ + u ∈ naturalParameterSpace ν T)
    (hmax : ∀ u ∈ D, θ₀ + u ∈ naturalParameterSpace ν T →
      ⟪Y, θ₀ + u⟫ - logPartition ν T (θ₀ + u) ≤ ⟪Y, θ₀⟫ - logPartition ν T θ₀) :
    ∃ l₁ > 0, ∃ l₂ > 0, ∃ r > 0,
      (∀ h ∈ D, ‖h‖ ≤ r → θ₀ + h ∈ naturalParameterSpace ν T) ∧
      (∀ h ∈ D, h ≠ 0 → ‖h‖ ≤ r →
        ⟪Y, θ₀⟫ - logPartition ν T θ₀ - l₁ * ‖h‖ ^ 2 <
          ⟪Y, θ₀ + h⟫ - logPartition ν T (θ₀ + h) ∧
        ⟪Y, θ₀ + h⟫ - logPartition ν T (θ₀ + h) <
          ⟪Y, θ₀⟫ - logPartition ν T θ₀ - l₂ * ‖h‖ ^ 2) ∧
      ∀ h ∈ D, θ₀ + h ∈ naturalParameterSpace ν T → r ≤ ‖h‖ →
        ⟪Y, θ₀ + h⟫ - logPartition ν T (θ₀ + h) ≤
          ⟪Y, θ₀⟫ - logPartition ν T θ₀ - l₂ * r * ‖h‖ := by
  obtain ⟨g, l₁, hl₁, l₂, hl₂, r, hr, hmem, hquad, hlin⟩ :=
    exists_bounds_submodel hT hfull D h₀ hr₀ hD
  -- the gradient of `⟪Y, θ⟫ - b(θ)` along `D` vanishes at the maximum
  have hle : ∀ u ∈ D, ⟪Y, u⟫ ≤ ⟪g, u⟫ := by
    intro u hu
    rcases eq_or_ne u 0 with rfl | hne
    · simp
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hne
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set t : ℝ := min (r / ‖u‖) (ε / (l₁ * ‖u‖ ^ 2)) with ht
    have ht0 : 0 < t := by positivity
    have htu : ‖t • u‖ = t * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have h1 : t * ‖u‖ ≤ r := by
      calc t * ‖u‖ ≤ r / ‖u‖ * ‖u‖ := by gcongr; exact min_le_left _ _
        _ = r := by field_simp
    have h2 : t * (l₁ * ‖u‖ ^ 2) ≤ ε := by
      calc t * (l₁ * ‖u‖ ^ 2) ≤ ε / (l₁ * ‖u‖ ^ 2) * (l₁ * ‖u‖ ^ 2) := by
            gcongr; exact min_le_right _ _
        _ = ε := by field_simp
    have hDt : t • u ∈ D := D.smul_mem t hu
    have h3 := (hquad _ hDt (smul_ne_zero ht0.ne' hne) (htu.trans_le h1)).2
    have h4 := hmax _ hDt (hmem _ hDt (htu.trans_le h1))
    rw [inner_add_right] at h4
    rw [htu, inner_smul_right] at h3
    rw [inner_smul_right] at h4
    have h5 : t * ⟪Y, u⟫ < t * (⟪g, u⟫ + ε) := by nlinarith
    exact lt_of_mul_lt_mul_left h5 ht0.le
  have heq : ∀ u ∈ D, ⟪g, u⟫ = ⟪Y, u⟫ := fun u hu ↦ by
    have h1 := hle u hu
    have h2 := hle (-u) (D.neg_mem hu)
    rw [inner_neg_right, inner_neg_right] at h2
    linarith
  refine ⟨l₁, hl₁, l₂, hl₂, r, hr, hmem, fun h hh hne hhr ↦ ?_, fun h hh hhΘ hhr ↦ ?_⟩
  · have := hquad h hh hne hhr
    rw [heq h hh] at this
    rw [inner_add_right]
    constructor <;> linarith
  · have := hlin h hh hhΘ hhr
    rw [heq h hh] at this
    rw [inner_add_right]
    linarith

end ExponentialFamily
