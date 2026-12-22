module

public import Schwarz1978.Basic.Probability.ExponentialFamily.Submodel
public import Schwarz1978.Section2.Models

/-!
# When the maximum is attained (Section 3, p. 463)

The proof of Lemma 3 says that `Y · θ - b(θ)` "is easily seen to attain its maximum". For an open
natural parameter space, the maximum over a model is attained if and only if no direction `v ≠ 0` of
the model has `v · y(x) ≤ v · Y` for almost all `x`.

## Main results

* `exists_isMaxOn_of_not_ae_le`: the maximum over a model is attained if there is no such direction.
* `maximum_attained_iff`: the characterization.
-/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology Module ExponentialFamily AffineSubspace
open scoped RealInnerProductSpace ENNReal NNReal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {K : ℕ} {ν : Measure 𝓧}
  {y : 𝓧 → EuclideanSpace ℝ (Fin K)} {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))}
  {Y θ₀ θ₁ : EuclideanSpace ℝ (Fin K)}

theorem inner_projection_direction (u : m.direction) (Y : EuclideanSpace ℝ (Fin K)) :
    ⟪m.direction.orthogonalProjectionOnto Y, u⟫ = ⟪Y, (u : EuclideanSpace ℝ (Fin K))⟫ := by
  rw [real_inner_comm, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm]

/-- The maximum of the likelihood over a model corresponds to the maximum for the family restricted
to the model. -/
theorem isMaxOn_restrict_iff (hf : IsKoopmanDarmois ν y) (h₁ : θ₁ ∈ (m : Set _) ∩ naturalSpace ν y)
    {u₀ : m.direction} (hu₀ : θ₁ + u₀ ∈ naturalSpace ν y) :
    IsMaxOn (fun u ↦ ⟪m.direction.orthogonalProjectionOnto Y, u⟫ -
        logPartition (ν.tilted fun x ↦ ⟪θ₁, y x⟫) (restrictStatistic m.direction y) u)
      (naturalParameterSpace (ν.tilted fun x ↦ ⟪θ₁, y x⟫) (restrictStatistic m.direction y)) u₀ ↔
    IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) (θ₁ + u₀) := by
  have := hf.neZero
  have hval : ∀ u : m.direction, θ₁ + u ∈ naturalSpace ν y →
      ⟪m.direction.orthogonalProjectionOnto Y, u⟫ -
        logPartition (ν.tilted fun x ↦ ⟪θ₁, y x⟫) (restrictStatistic m.direction y) u =
      (⟪Y, θ₁ + u⟫ - b ν y (θ₁ + u)) - (⟪Y, θ₁⟫ - b ν y θ₁) := fun u hu ↦ by
    rw [inner_projection_direction, logPartition_restrict _ h₁.2 hu, inner_add_right,
      b_eq_logPartition]
    ring
  constructor
  · rintro h θ ⟨hθm, hθ⟩
    have hdir : θ - θ₁ ∈ m.direction := vsub_mem_direction hθm h₁.1
    have hadd : θ₁ + (θ - θ₁) = θ := by abel
    have hθ' : θ₁ + (θ - θ₁) ∈ naturalSpace ν y := by rw [hadd]; exact hθ
    have h2 := h ((mem_naturalParameterSpace_restrict m.direction h₁.2 ⟨θ - θ₁, hdir⟩).2 hθ')
    simp only [Set.mem_ofPred_eq] at h2 ⊢
    rw [hval _ hu₀, hval ⟨θ - θ₁, hdir⟩ hθ'] at h2
    simp only [hadd] at h2
    linarith
  · intro h u hu
    have hu' := (mem_naturalParameterSpace_restrict m.direction h₁.2 u).1 hu
    have h2 := h ⟨(add_mem_iff_mem_direction h₁.1).2 u.2, hu'⟩
    simp only [Set.mem_ofPred_eq] at h2 ⊢
    rw [hval _ hu₀, hval u hu']
    linarith

theorem not_ae_le_restrict_iff (h₁ : θ₁ ∈ naturalSpace ν y) :
    (∀ v : m.direction, v ≠ 0 → ¬ ∀ᵐ x ∂(ν.tilted fun x ↦ ⟪θ₁, y x⟫),
      ⟪v, restrictStatistic m.direction y x⟫ ≤
        ⟪v, m.direction.orthogonalProjectionOnto Y⟫) ↔
    ∀ v ∈ m.direction, v ≠ 0 → ¬ ∀ᵐ x ∂ν, ⟪v, y x⟫ ≤ ⟪v, Y⟫ := by
  have key : ∀ v : m.direction, (∀ᵐ x ∂(ν.tilted fun x ↦ ⟪θ₁, y x⟫),
      ⟪v, restrictStatistic m.direction y x⟫ ≤ ⟪v, m.direction.orthogonalProjectionOnto Y⟫) ↔
      ∀ᵐ x ∂ν, ⟪(v : EuclideanSpace ℝ (Fin K)), y x⟫ ≤ ⟪(v : EuclideanSpace ℝ (Fin K)), Y⟫ :=
    fun v ↦ by
      rw [ae_tilted_iff h₁]
      simp_rw [inner_restrictStatistic, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  constructor
  · intro h v hv hne
    rw [← key ⟨v, hv⟩]
    exact h ⟨v, hv⟩ (by simpa using hne)
  · intro h v hne
    rw [key v]
    exact h v v.2 (by simpa using hne)

/-- The maximum of `Y · θ - b(θ)` over a model is attained if no direction `v ≠ 0` of the model has
`v · y(x) ≤ v · Y` for almost all `x`. -/
theorem exists_isMaxOn_of_not_ae_le (hf : IsKoopmanDarmois ν y)
    (hm : ((m : Set _) ∩ naturalSpace ν y).Nonempty)
    (hY : ∀ v ∈ m.direction, v ≠ 0 → ¬ ∀ᵐ x ∂ν, ⟪v, y x⟫ ≤ ⟪v, Y⟫) :
    ∃ θ₀ ∈ (m : Set _) ∩ naturalSpace ν y,
      IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀ := by
  have := hf.neZero
  obtain ⟨θ₁, h₁⟩ := hm
  have hprob : IsProbabilityMeasure (ν.tilted fun x ↦ ⟪θ₁, y x⟫) := isProbabilityMeasure_tilted h₁.2
  obtain ⟨u₀, hu₀, hmax⟩ := exists_isMaxOn
    (aestronglyMeasurable_restrictStatistic (θ₀ := θ₁) m.direction hf.aestronglyMeasurable)
    ((not_ae_le_restrict_iff h₁.2).2 hY)
    ⟨0, (mem_naturalParameterSpace_restrict m.direction h₁.2 0).2 (by
      rw [ZeroMemClass.coe_zero, add_zero]; exact h₁.2)⟩
  have hu₀' := (mem_naturalParameterSpace_restrict m.direction h₁.2 u₀).1 hu₀
  exact ⟨θ₁ + u₀, ⟨(add_mem_iff_mem_direction h₁.1).2 u₀.2, hu₀'⟩,
    (isMaxOn_restrict_iff hf h₁ hu₀').1 hmax⟩

/-- A model in an open natural parameter space is its own relative interior. -/
theorem intrinsicInterior_model (hΘ : IsOpen (naturalSpace ν y)) :
    intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y) = (m : Set _) ∩ naturalSpace ν y := by
  refine Set.Subset.antisymm intrinsicInterior_subset fun θ hθ ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΘ θ hθ.2
  refine mem_intrinsicInterior_iff_exists_ball.2 ⟨hθ, r, hr, fun u hu hur ↦ ⟨?_, hball ?_⟩⟩
  · exact (add_mem_iff_mem_direction hθ.1).2
      (direction_le (affineSpan_le.2 Set.inter_subset_left) hu)
  · simpa [dist_eq_norm] using hur

/-- (`lem:3:attained`) **When the maximum is attained.** When the natural parameter space is open,
the hypothesis of the proposition holds exactly for the `Y` such that no direction `v ≠ 0` of the
model has `v · y(x) ≤ v · Y` for almost all `x`. -/
theorem maximum_attained_iff (hf : IsKoopmanDarmois ν y) (hΘ : IsOpen (naturalSpace ν y))
    (hm : ((m : Set _) ∩ naturalSpace ν y).Nonempty) (Y : EuclideanSpace ℝ (Fin K)) :
    (∃ θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y),
      IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) ↔
    ∀ v ∈ m.direction, v ≠ 0 → ¬ ∀ᵐ x ∂ν, ⟪v, y x⟫ ≤ ⟪v, Y⟫ := by
  have := hf.neZero
  rw [intrinsicInterior_model hΘ]
  refine ⟨?_, exists_isMaxOn_of_not_ae_le hf hm⟩
  rintro ⟨θ₀, h₀, hmax⟩
  have hprob : IsProbabilityMeasure (ν.tilted fun x ↦ ⟪θ₀, y x⟫) := isProbabilityMeasure_tilted h₀.2
  have h0 : θ₀ + ((0 : m.direction) : EuclideanSpace ℝ (Fin K)) = θ₀ := by simp
  refine (not_ae_le_restrict_iff h₀.2).1 fun v hv ↦ ?_
  exact not_ae_inner_le_of_isMaxOn (θ₀ := 0)
    (aestronglyMeasurable_restrictStatistic (θ₀ := θ₀) m.direction hf.aestronglyMeasurable)
    (full_restrictStatistic m.direction hf.full h₀.2)
    ((mem_naturalParameterSpace_restrict m.direction h₀.2 0).2 (by rw [h0]; exact h₀.2))
    ((isMaxOn_restrict_iff hf h₀ (by rw [h0]; exact h₀.2)).2 (by rw [h0]; exact hmax)) hv

end Schwarz1978
