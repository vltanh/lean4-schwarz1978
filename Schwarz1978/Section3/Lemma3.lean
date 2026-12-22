module

public import Schwarz1978.Basic.Analysis.IntrinsicInterior
public import Schwarz1978.Basic.Probability.ExponentialFamily.Submodel
public import Schwarz1978.Section2.Family

/-!
# Lemma 3 (Section 3, p. 463)

Near its maximum on a model, `Y · θ - b(θ)` lies between two quadratic functions; away from the
maximum, `exp (Y · θ - b(θ))` stays below a constant `ρ < e^A`.
-/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology Module ExponentialFamily
open scoped RealInnerProductSpace ENNReal NNReal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {K : ℕ} {ν : Measure 𝓧}
  {y : 𝓧 → EuclideanSpace ℝ (Fin K)} {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))}
  {Y θ₀ : EuclideanSpace ℝ (Fin K)}

/-- The supremum over a model is the value at a point where the maximum is attained. -/
theorem supLogLikelihood_eq (hθ₀ : θ₀ ∈ (m : Set _) ∩ naturalSpace ν y)
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    supLogLikelihood ν y m Y = ⟪Y, θ₀⟫ - b ν y θ₀ :=
  IsGreatest.csSup_eq ⟨⟨θ₀, hθ₀, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hmax hθ⟩

/-- **The Taylor expansion at the maximum and the bound outside a neighborhood** (the proof of
Lemma 3). Near the point `θ₀` of the relative interior of the model where `Y · θ - b(θ)` is largest,
this function lies between two quadratic functions; outside the neighborhood it lies below the
maximum by at least a positive multiple of the distance to `θ₀`. -/
theorem exists_neighborhood (hf : IsKoopmanDarmois ν y)
    (hθ₀ : θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y))
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    ∃ l₁ > 0, ∃ l₂ > 0, ∃ r > 0, ∀ θ ∈ (m : Set _) ∩ naturalSpace ν y,
      (θ ≠ θ₀ → ‖θ - θ₀‖ ≤ r →
        ⟪Y, θ₀⟫ - b ν y θ₀ - l₁ * ‖θ - θ₀‖ ^ 2 < ⟪Y, θ⟫ - b ν y θ ∧
        ⟪Y, θ⟫ - b ν y θ < ⟪Y, θ₀⟫ - b ν y θ₀ - l₂ * ‖θ - θ₀‖ ^ 2) ∧
      (r ≤ ‖θ - θ₀‖ → ⟪Y, θ⟫ - b ν y θ ≤ ⟪Y, θ₀⟫ - b ν y θ₀ - l₂ * r * ‖θ - θ₀‖) := by
  have := hf.neZero
  obtain ⟨h₀, r₀, hr₀, hball⟩ := mem_intrinsicInterior_iff_exists_ball.1 hθ₀
  set s := (m : Set (EuclideanSpace ℝ (Fin K))) ∩ naturalSpace ν y with hs
  have h₀s : θ₀ ∈ affineSpan ℝ s := subset_affineSpan ℝ s h₀
  have hsm : affineSpan ℝ s ≤ m := affineSpan_le.2 Set.inter_subset_left
  have hmem : ∀ u ∈ (affineSpan ℝ s).direction, θ₀ + u ∈ m := fun u hu ↦ hsm (by
    rw [add_comm]; exact AffineSubspace.vadd_mem_of_mem_direction hu h₀s)
  obtain ⟨l₁, hl₁, l₂, hl₂, r, hr, -, hquad, hlin⟩ :=
    exists_bounds_of_isMaxOn (Y := Y) hf.aestronglyMeasurable hf.full (affineSpan ℝ s).direction
      h₀.2 hr₀ (fun u hu hur ↦ (hball u hu hur).2)
      (fun u hu huΘ ↦ hmax ⟨hmem u hu, huΘ⟩)
  refine ⟨l₁, hl₁, l₂, hl₂, r, hr, fun θ hθ ↦ ?_⟩
  have hdir : θ - θ₀ ∈ (affineSpan ℝ s).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ s hθ) h₀s
  have hadd : θ₀ + (θ - θ₀) = θ := by abel
  refine ⟨fun hne hle ↦ ?_, fun hle ↦ ?_⟩
  · have := hquad _ hdir (sub_ne_zero.2 hne) hle
    rwa [hadd] at this
  · have := hlin _ hdir (by rw [hadd]; exact hθ.2) hle
    rwa [hadd] at this

/-- **Lemma 3** (`lem:3`). For some `0 < ρ < e^A`, where `A = sup (Y · θ - b(θ))`, and some positive
`λ₁` and `λ₂`, wherever `exp (Y · θ - b(θ)) > ρ` in the model, except at the point `θ₀` where the
maximum is attained, `A - λ₁ ‖θ - θ₀‖² < Y · θ - b(θ) < A - λ₂ ‖θ - θ₀‖²`.

The paper does not except the point `θ₀`, where the three terms are equal.

Departure from the paper: the paper says that the maximum "is easily seen" to be attained. This is
false in general, and is a hypothesis here, with `θ₀` in the relative interior of the model.
`maximum_attained_iff` says when it holds, for an open natural parameter space. -/
theorem lemma3 (hf : IsKoopmanDarmois ν y)
    (hθ₀ : θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y))
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    ∃ ρ l₁ l₂ : ℝ, 0 < ρ ∧ ρ < Real.exp (supLogLikelihood ν y m Y) ∧ 0 < l₁ ∧ 0 < l₂ ∧
      ∀ θ ∈ (m : Set _) ∩ naturalSpace ν y, ρ < Real.exp (⟪Y, θ⟫ - b ν y θ) → θ ≠ θ₀ →
        supLogLikelihood ν y m Y - l₁ * ‖θ - θ₀‖ ^ 2 < ⟪Y, θ⟫ - b ν y θ ∧
        ⟪Y, θ⟫ - b ν y θ < supLogLikelihood ν y m Y - l₂ * ‖θ - θ₀‖ ^ 2 := by
  obtain ⟨l₁, hl₁, l₂, hl₂, r, hr, hbound⟩ := exists_neighborhood hf hθ₀ hmax
  rw [supLogLikelihood_eq (intrinsicInterior_subset hθ₀) hmax]
  refine ⟨Real.exp (⟪Y, θ₀⟫ - b ν y θ₀ - l₂ * r ^ 2), l₁, l₂, Real.exp_pos _,
    Real.exp_lt_exp.2 (by have : 0 < l₂ * r ^ 2 := by positivity
                          linarith), hl₁, hl₂, fun θ hθ hρ hne ↦ ?_⟩
  refine (hbound θ hθ).1 hne ?_
  by_contra hlt
  have h1 := (hbound θ hθ).2 (not_le.1 hlt).le
  have h2 : l₂ * r * r ≤ l₂ * r * ‖θ - θ₀‖ := by have := not_le.1 hlt; gcongr
  have h3 := Real.exp_lt_exp.1 hρ
  nlinarith

end Schwarz1978
