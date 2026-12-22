module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Lebesgue measure on an affine subspace

For an affine subspace `m` of dimension `k` of a Euclidean space, the restriction of the
`k`-dimensional Euclidean Hausdorff measure to `m` is the image of Lebesgue measure on the direction
of `m` under `u ↦ θ₀ + u`, for each point `θ₀` of `m`.

## Main results

* `AffineSubspace.map_add_volume_direction`: the statement above.
* `AffineSubspace.integral_exp_neg_mul_sq_norm_sub`: the Gaussian integral over `m`.
* `AffineSubspace.restrict_euclideanHausdorffMeasure_eq_zero`: another affine subspace that does not
  contain `m` meets `m` in a null set.
-/

@[expose] public section

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : AffineSubspace ℝ E} {θ₀ : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem isometry_add_direction (m : AffineSubspace ℝ E) (θ₀ : E) :
    Isometry fun u : m.direction ↦ θ₀ + (u : E) :=
  (IsometryEquiv.addLeft θ₀).isometry.comp isometry_subtypeVal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem add_mem_iff_mem_direction (h₀ : θ₀ ∈ m) {v : E} : θ₀ + v ∈ m ↔ v ∈ m.direction := by
  rw [add_comm, ← vadd_eq_add, vadd_mem_iff_mem_direction v h₀]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem range_add_direction (h₀ : θ₀ ∈ m) :
    Set.range (fun u : m.direction ↦ θ₀ + (u : E)) = m := by
  ext θ
  constructor
  · rintro ⟨u, rfl⟩
    exact (add_mem_iff_mem_direction h₀).2 u.2
  · intro hθ
    exact ⟨⟨θ - θ₀, vsub_mem_direction hθ h₀⟩, by simp⟩

/-- **Lebesgue measure on an affine subspace** is the image of Lebesgue measure on its direction. -/
theorem map_add_volume_direction (h₀ : θ₀ ∈ m) :
    (volume : Measure m.direction).map (fun u : m.direction ↦ θ₀ + (u : E)) =
      μHE[finrank ℝ m.direction].restrict (m : Set E) := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    (isometry_add_direction m θ₀).map_euclideanHausdorffMeasure, range_add_direction h₀]

omit [FiniteDimensional ℝ E] in
theorem measurableEmbedding_add_direction [CompleteSpace m.direction] (θ₀ : E) :
    MeasurableEmbedding fun u : m.direction ↦ θ₀ + (u : E) :=
  (isometry_add_direction m θ₀).isClosedEmbedding.measurableEmbedding

theorem setIntegral_eq_integral_direction (h₀ : θ₀ ∈ m) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : E → F) :
    ∫ θ in (m : Set E), φ θ ∂μHE[finrank ℝ m.direction] = ∫ u : m.direction, φ (θ₀ + u) := by
  rw [← map_add_volume_direction h₀, (measurableEmbedding_add_direction θ₀).integral_map]

/-- **The Gaussian integral over an affine subspace.** -/
theorem integral_exp_neg_mul_sq_norm_sub (h₀ : θ₀ ∈ m) {l : ℝ} (hl : 0 < l) :
    ∫ θ in (m : Set E), Real.exp (-l * ‖θ - θ₀‖ ^ 2) ∂μHE[finrank ℝ m.direction] =
      (Real.pi / l) ^ ((finrank ℝ m.direction : ℝ) / 2) := by
  rw [setIntegral_eq_integral_direction h₀, ← GaussianFourier.integral_rexp_neg_mul_sq_norm hl]
  simp

theorem integrable_exp_neg_mul_sq_norm_sub (h₀ : θ₀ ∈ m) {l : ℝ} (hl : 0 < l) :
    Integrable (fun θ ↦ Real.exp (-l * ‖θ - θ₀‖ ^ 2))
      (μHE[finrank ℝ m.direction].restrict (m : Set E)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_neg_mul_sq_norm_sub h₀ hl]
  positivity

/-- An affine subspace that does not contain `m` meets `m` in a null set. -/
theorem restrict_euclideanHausdorffMeasure_eq_zero {s : AffineSubspace ℝ E} (hs : ¬ m ≤ s) :
    μHE[finrank ℝ m.direction].restrict (m : Set E) (s : Set E) = 0 := by
  rcases ((m : Set E) ∩ s).eq_empty_or_nonempty with he | ⟨θ₀, h₀, h₀s⟩
  · rw [Measure.restrict_apply (s.isClosed_of_finiteDimensional).measurableSet, Set.inter_comm, he,
      measure_empty]
  · rw [← map_add_volume_direction h₀, (measurableEmbedding_add_direction θ₀).map_apply]
    have hset : (fun u : m.direction ↦ θ₀ + (u : E)) ⁻¹' (s : Set E) =
        (Submodule.comap m.direction.subtype s.direction : Set m.direction) := by
      ext u
      exact add_mem_iff_mem_direction h₀s
    rw [hset]
    refine Measure.addHaar_submodule _ _ fun htop ↦ hs fun θ hθ ↦ ?_
    have hu : (⟨θ - θ₀, vsub_mem_direction hθ h₀⟩ : m.direction) ∈
        Submodule.comap m.direction.subtype s.direction := htop ▸ Submodule.mem_top
    have := (add_mem_iff_mem_direction h₀s).2 (Submodule.mem_comap.1 hu)
    simpa using this

end AffineSubspace
