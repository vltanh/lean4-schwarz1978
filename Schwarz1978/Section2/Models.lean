module

public import Schwarz1978.Basic.Analysis.IntrinsicInterior
public import Schwarz1978.Basic.MeasureTheory.AffineSubspace
public import Schwarz1978.Basic.Probability.ExponentialFamily.Maximum
public import Schwarz1978.Section2.Family

/-!
# The models and the a priori distribution (Section 2, p. 462)

The competing models are the sets `mⱼ ∩ Θ`, with affine subspaces `mⱼ`. The conditional a priori
distribution `μⱼ` has a density with respect to the `kⱼ`-dimensional Lebesgue measure on `mⱼ ∩ Θ`,
bounded and locally bounded away from zero.

## Main results

* `inter_eq_or_finrank_lt`: the intersection of two distinct affine subspaces is one of them, or is
  empty, or has a smaller dimension than both.
* `mutuallySingular_prior`: the a priori distributions for distinct models are mutually singular.
* `not_absolutelyContinuous_prior`: the a priori distribution `∑ αⱼ μⱼ` is not absolutely continuous
  when one of the models has a dimension less than `K`.
* `IsModelPrior.exists_le_smul`, `IsModelPrior.exists_smul_le`: the bounds for the density as bounds
  between measures.
-/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology Module ExponentialFamily AffineSubspace
open scoped RealInnerProductSpace ENNReal NNReal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {K : ℕ} {ν : Measure 𝓧}
  {y : 𝓧 → EuclideanSpace ℝ (Fin K)}

/-! ### Measurability -/

theorem measurableSet_naturalSpace (hf : IsKoopmanDarmois ν y) :
    MeasurableSet (naturalSpace ν y) := by
  have h : naturalSpace ν y = {θ | invLikelihood ν y 0 θ < ∞} := by
    ext θ
    exact (invLikelihood_lt_top_iff hf.aestronglyMeasurable).symm
  rw [h]
  exact measurableSet_lt (lowerSemicontinuous_invLikelihood hf.aestronglyMeasurable).measurable
    measurable_const

theorem measurable_b (hf : IsKoopmanDarmois ν y) : Measurable (b ν y) := by
  have h : b ν y = fun θ ↦ Real.log (invLikelihood ν y 0 θ).toReal := by
    funext θ
    rw [b, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
      (Real.continuous_exp.comp_aestronglyMeasurable hf.aestronglyMeasurable.const_inner)]
    simp [invLikelihood]
  rw [h]
  exact Real.measurable_log.comp
    (lowerSemicontinuous_invLikelihood hf.aestronglyMeasurable).measurable.ennreal_toReal

theorem measurable_logLikelihood (hf : IsKoopmanDarmois ν y) (Y : EuclideanSpace ℝ (Fin K)) :
    Measurable fun θ ↦ ⟪Y, θ⟫ - b ν y θ :=
  (continuous_const.inner continuous_id).measurable.sub (measurable_b hf)

theorem measurableSet_model (m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))) :
    MeasurableSet (m : Set (EuclideanSpace ℝ (Fin K))) :=
  m.isClosed_of_finiteDimensional.measurableSet

/-! ### Affine subspaces -/

/-- The intersection of two distinct linear manifolds either is one of them, or has lower dimension
than both. An empty intersection, whose dimension is `-1` by convention, is listed apart. -/
theorem inter_eq_or_finrank_lt {m₁ m₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} :
    m₁ ⊓ m₂ = m₁ ∨ m₁ ⊓ m₂ = m₂ ∨ m₁ ⊓ m₂ = ⊥ ∨
      (finrank ℝ (m₁ ⊓ m₂).direction < finrank ℝ m₁.direction ∧
        finrank ℝ (m₁ ⊓ m₂).direction < finrank ℝ m₂.direction) := by
  by_cases h : m₁ ⊓ m₂ = ⊥
  · exact Or.inr (Or.inr (Or.inl h))
  have hne : ((m₁ ⊓ m₂ : AffineSubspace ℝ _) : Set (EuclideanSpace ℝ (Fin K))).Nonempty :=
    (nonempty_iff_ne_bot _).2 h
  have key : ∀ m' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K)), m₁ ⊓ m₂ ≤ m' → m₁ ⊓ m₂ ≠ m' →
      finrank ℝ (m₁ ⊓ m₂).direction < finrank ℝ m'.direction := by
    intro m' hle hne'
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (direction_le hle) fun heq ↦ hne' ?_)
    exact eq_of_direction_eq_of_nonempty_of_le heq hne hle
  by_cases h1 : m₁ ⊓ m₂ = m₁
  · exact Or.inl h1
  by_cases h2 : m₁ ⊓ m₂ = m₂
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (Or.inr ⟨key m₁ inf_le_left h1, key m₂ inf_le_right h2⟩))

/-! ### The conditional a priori distributions -/

variable {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {μ : Measure (EuclideanSpace ℝ (Fin K))}

theorem restrict_model_inter (hf : IsKoopmanDarmois ν y) (d : ℕ) :
    (μHE[d] : Measure (EuclideanSpace ℝ (Fin K))).restrict ((m : Set _) ∩ naturalSpace ν y) =
      (μHE[d].restrict (m : Set _)).restrict (naturalSpace ν y) := by
  rw [Measure.restrict_restrict (measurableSet_naturalSpace hf), Set.inter_comm]

theorem IsModelPrior.absolutelyContinuous (hf : IsKoopmanDarmois ν y)
    (hμ : IsModelPrior (naturalSpace ν y) m μ) :
    μ ≪ μHE[finrank ℝ m.direction].restrict (m : Set _) := by
  obtain ⟨g, -, hg, -⟩ := hμ.exists_density
  rw [hg, restrict_model_inter hf]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- The a priori distribution is concentrated on the model. -/
theorem IsModelPrior.ae_mem (hf : IsKoopmanDarmois ν y)
    (hμ : IsModelPrior (naturalSpace ν y) m μ) : ∀ᵐ θ ∂μ, θ ∈ (m : Set _) ∩ naturalSpace ν y := by
  obtain ⟨g, -, hg, -⟩ := hμ.exists_density
  rw [hg]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem ((measurableSet_model m).inter (measurableSet_naturalSpace hf)))

theorem IsModelPrior.restrict_eq (hf : IsKoopmanDarmois ν y)
    (hμ : IsModelPrior (naturalSpace ν y) m μ) :
    μ.restrict ((m : Set _) ∩ naturalSpace ν y) = μ :=
  Measure.restrict_eq_self_of_ae_mem (hμ.ae_mem hf)

/-- The integral in `S(Y, n, j)`, without the factor `αⱼ`, over the whole space. -/
theorem S_eq_log (hf : IsKoopmanDarmois ν y) (hμ : IsModelPrior (naturalSpace ν y) m μ) (α : ℝ)
    (Y : EuclideanSpace ℝ (Fin K)) (n : ℕ) :
    S ν y m α μ Y n = Real.log (α * ∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂μ) := by
  rw [S, hμ.restrict_eq hf, integral_const_mul]

/-- The density of the a priori distribution is bounded. -/
theorem IsModelPrior.exists_le_smul (hf : IsKoopmanDarmois ν y)
    (hμ : IsModelPrior (naturalSpace ν y) m μ) :
    ∃ C : ℝ≥0, 0 < C ∧ μ ≤ C • μHE[finrank ℝ m.direction].restrict (m : Set _) := by
  obtain ⟨g, -, hg, ⟨C, hC⟩, -⟩ := hμ.exists_density
  refine ⟨C + 1, by positivity, ?_⟩
  calc μ = (μHE[finrank ℝ m.direction].restrict (m ∩ naturalSpace ν y)).withDensity g := hg
    _ ≤ (μHE[finrank ℝ m.direction].restrict (m ∩ naturalSpace ν y)).withDensity
          fun _ ↦ ((C + 1 : ℝ≥0) : ℝ≥0∞) := by
        refine withDensity_mono ?_
        filter_upwards [ae_restrict_mem ((measurableSet_model m).inter
          (measurableSet_naturalSpace hf))] with θ hθ
        exact (hC θ hθ).trans (by exact_mod_cast le_add_of_nonneg_right zero_le_one)
    _ = (C + 1) • μHE[finrank ℝ m.direction].restrict (m ∩ naturalSpace ν y) := by
        rw [withDensity_const]; rfl
    _ ≤ (C + 1) • μHE[finrank ℝ m.direction].restrict (m : Set _) := by
        gcongr
        exact Set.inter_subset_left

/-- The model spans the affine subspace `m`, since the a priori distribution has a density. -/
theorem IsModelPrior.affineSpan_eq (hf : IsKoopmanDarmois ν y)
    (hμ : IsModelPrior (naturalSpace ν y) m μ) :
    affineSpan ℝ ((m : Set _) ∩ naturalSpace ν y) = m := by
  have := hμ.isProbabilityMeasure
  refine le_antisymm (affineSpan_le.2 Set.inter_subset_left) ?_
  by_contra hle
  have h0 := hμ.absolutelyContinuous hf (restrict_euclideanHausdorffMeasure_eq_zero hle)
  have h1 : ∀ᵐ θ ∂μ, θ ∉ (affineSpan ℝ ((m : Set _) ∩ naturalSpace ν y) : Set _) :=
    measure_eq_zero_iff_ae_notMem.1 h0
  obtain ⟨θ, hθ, hθ'⟩ := ((hμ.ae_mem hf).and h1).exists
  exact hθ' (subset_affineSpan ℝ _ hθ)

/-- Around a point `θ₀` of the relative interior of the model, the model contains a neighborhood of
`θ₀` in `m` in which the density of the a priori distribution is bounded away from zero. -/
theorem IsModelPrior.exists_smul_le (hf : IsKoopmanDarmois ν y)
    (hμ : IsModelPrior (naturalSpace ν y) m μ) {θ₀ : EuclideanSpace ℝ (Fin K)}
    (hθ₀ : θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y)) :
    ∃ c : ℝ≥0, 0 < c ∧ ∃ δ > 0, (∀ θ ∈ m, ‖θ - θ₀‖ < δ → θ ∈ naturalSpace ν y) ∧
      ∀ δ' ≤ δ, c • (μHE[finrank ℝ m.direction].restrict (m : Set _)).restrict
        (Metric.ball θ₀ δ') ≤ μ := by
  obtain ⟨h₀, r, hr, hball⟩ := mem_intrinsicInterior_iff_exists_ball.1 hθ₀
  rw [hμ.affineSpan_eq hf] at hball
  obtain ⟨g, -, hg, -, hloc⟩ := hμ.exists_density
  obtain ⟨c, hc, hev⟩ := hloc θ₀ h₀
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  have hin : ∀ θ ∈ m, ‖θ - θ₀‖ < min r r' → θ ∈ naturalSpace ν y := fun θ hθ hlt ↦ by
    have := (hball (θ - θ₀) (vsub_mem_direction hθ h₀.1) (hlt.trans_le (min_le_left _ _))).2
    simpa using this
  refine ⟨c, hc, min r r', lt_min hr hr', hin, fun δ' hδ' ↦ ?_⟩
  have hsub : Metric.ball θ₀ δ' ∩ (m : Set _) ⊆ (m : Set _) ∩ naturalSpace ν y := fun θ hθ ↦
    ⟨hθ.2, hin θ hθ.2 (lt_of_lt_of_le (by simpa [dist_eq_norm] using hθ.1) hδ')⟩
  have hms : MeasurableSet (Metric.ball θ₀ δ' ∩ (m : Set _)) :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_model m)
  rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet]
  calc c • μHE[finrank ℝ m.direction].restrict (Metric.ball θ₀ δ' ∩ (m : Set _))
      = (μHE[finrank ℝ m.direction].restrict (Metric.ball θ₀ δ' ∩ (m : Set _))).withDensity
          fun _ ↦ (c : ℝ≥0∞) := by rw [withDensity_const]; rfl
    _ ≤ (μHE[finrank ℝ m.direction].restrict (Metric.ball θ₀ δ' ∩ (m : Set _))).withDensity g := by
        refine withDensity_mono ?_
        filter_upwards [ae_restrict_mem hms] with θ hθ
        exact hball' (lt_of_lt_of_le (by simpa using hθ.1) (hδ'.trans (min_le_right _ _))) (hsub hθ)
    _ ≤ (μHE[finrank ℝ m.direction].restrict (m ∩ naturalSpace ν y)).withDensity g := by
        refine Measure.le_iff.2 fun s hs ↦ ?_
        rw [withDensity_apply _ hs, withDensity_apply _ hs]
        exact lintegral_mono' (Measure.restrict_mono le_rfl (Measure.restrict_mono hsub le_rfl))
          le_rfl
    _ = μ := hg.symm

/-- (`s2:orthogonal`) **Mutual orthogonality**: the a priori distributions for two distinct models
are mutually singular. -/
theorem mutuallySingular_prior (hf : IsKoopmanDarmois ν y)
    {m₁ m₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))}
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin K))} (h₁ : IsModelPrior (naturalSpace ν y) m₁ μ₁)
    (h₂ : IsModelPrior (naturalSpace ν y) m₂ μ₂) (hne : m₁ ≠ m₂) : μ₁ ⟂ₘ μ₂ := by
  have key : ∀ {m₁ m₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))}
      {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin K))}, IsModelPrior (naturalSpace ν y) m₁ μ₁ →
      IsModelPrior (naturalSpace ν y) m₂ μ₂ → ¬ m₁ ≤ m₂ → μ₁ ⟂ₘ μ₂ := by
    intro m₁ m₂ μ₁ μ₂ h₁ h₂ hle
    refine ⟨m₂, measurableSet_model m₂,
      h₁.absolutelyContinuous hf (restrict_euclideanHausdorffMeasure_eq_zero hle), ?_⟩
    exact (h₂.ae_mem hf).mono fun θ hθ ↦ by simpa using hθ.1
  by_cases hle : m₁ ≤ m₂
  · exact (key h₂ h₁ fun h ↦ hne (le_antisymm hle h)).symm
  · exact key h₁ h₂ hle

/-- (`s1:not-ac`) **The a priori distribution is not absolutely continuous** when it gives positive
probability to a model of a dimension less than `K`. -/
theorem not_absolutelyContinuous_prior (hf : IsKoopmanDarmois ν y) {J : Type*} [Fintype J]
    {m : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {α : J → ℝ≥0}
    {μ : J → Measure (EuclideanSpace ℝ (Fin K))}
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) {j : J} (hα : 0 < α j)
    (hj : finrank ℝ (m j).direction < K) : ¬ (∑ i, α i • μ i) ≪ volume := by
  intro hac
  have hprob := (hμ j).isProbabilityMeasure
  have htop : m j ≠ ⊤ := by
    rintro h
    rw [h, direction_top, finrank_top, finrank_euclideanSpace_fin] at hj
    exact hj.false
  have h0 := hac (Measure.addHaar_affineSubspace volume (m j) htop)
  rw [sum_apply, Finset.sum_eq_zero_iff] at h0
  have h1 := h0 j (Finset.mem_univ j)
  have h2 : μ j (m j) = 1 := by
    rw [prob_compl_eq_zero_iff (measurableSet_model _) |>.symm]
    exact ((hμ j).ae_mem hf).mono fun θ hθ ↦ by simpa using hθ.1
  rw [smul_apply, h2] at h1
  simp only [smul_eq_zero, one_ne_zero, or_false] at h1
  exact hα.ne' h1

end Schwarz1978
