module

public import Mathlib.MeasureTheory.Measure.Support
public import Schwarz1978.Section3.Maximum
public import Schwarz1978.Section3.Procedure

/-!
# The introduction (Section 1, p. 461)

## Main results

* `maxLikelihood_mono`, `maxLikelihood_lt`: the maximum likelihood principle leads to choosing the
  highest possible dimension.
* `bayes_estimator_tendsto`: maximum likelihood estimators are large-sample limits of Bayes
  estimators.
* `tendsto_S_div`: the leading term of `S(Y, n, j)` is the maximum of the likelihood.
* `leading_term_support`: the leading term depends on the a priori distribution only through its
  support.
* `second_term`: the second-order term reflects the singularities of the a priori distribution.
-/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology Module ExponentialFamily AffineSubspace
open scoped RealInnerProductSpace ENNReal NNReal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {K : ℕ} {ν : Measure 𝓧}
  {y : 𝓧 → EuclideanSpace ℝ (Fin K)}

/-! ### Maximum likelihood leads to the highest dimension -/

/-- (`s1:ml-highest`) **The maximum likelihood principle leads to choosing the highest possible
dimension**: the maximum of the likelihood over a model is at least the one over each model that it
contains. -/
theorem maxLikelihood_mono (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K))
    {m₁ m₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} (h : m₁ ≤ m₂) {n : ℕ} (x : Fin n → 𝓧) :
    maxLikelihood ν y m₁ x ≤ maxLikelihood ν y m₂ x :=
  biSup_mono fun _ hθ ↦ ⟨h hθ.1, hθ.2⟩

theorem prod_ofReal_f (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) {n : ℕ} (x : Fin n → 𝓧)
    (θ : EuclideanSpace ℝ (Fin K)) :
    ∏ i, ENNReal.ofReal (f ν y (x i) θ) =
      ENNReal.ofReal (Real.exp ((⟪average y x, θ⟫ - b ν y θ) * n)) := by
  have h : ∀ i ∈ Finset.univ, 0 ≤ f ν y (x i) θ := fun i _ ↦ (Real.exp_pos _).le
  rw [← prod_f, ENNReal.ofReal_prod_of_nonneg h]

/-- The maximum of the likelihood, when it is attained. -/
theorem maxLikelihood_eq {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))}
    {θ₀ : EuclideanSpace ℝ (Fin K)} {n : ℕ} {x : Fin n → 𝓧}
    (h₀ : θ₀ ∈ (m : Set _) ∩ naturalSpace ν y)
    (hmax : IsMaxOn (fun θ ↦ ⟪average y x, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    maxLikelihood ν y m x =
      ENNReal.ofReal (Real.exp ((⟪average y x, θ₀⟫ - b ν y θ₀) * n)) := by
  refine le_antisymm (iSup₂_le fun θ hθ ↦ ?_) ?_
  · rw [prod_ofReal_f]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (hmax hθ) (Nat.cast_nonneg n)))
  · rw [← prod_ofReal_f]
    exact le_iSup₂ (f := fun θ (_ : θ ∈ (m : Set _) ∩ naturalSpace ν y) ↦
      ∏ i, ENNReal.ofReal (f ν y (x i) θ)) θ₀ h₀

/-- The larger model has a strictly larger maximum unless the maximum likelihood estimator of the
larger model is in the smaller one. -/
theorem maxLikelihood_lt (hf : IsKoopmanDarmois ν y)
    {m₁ m₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} (h : m₁ ≤ m₂) {n : ℕ} (hn : 0 < n)
    {x : Fin n → 𝓧} {θ₁ θ₂ : EuclideanSpace ℝ (Fin K)}
    (h₁ : θ₁ ∈ (m₁ : Set _) ∩ naturalSpace ν y) (h₂ : θ₂ ∈ (m₂ : Set _) ∩ naturalSpace ν y)
    (hmax₁ : IsMaxOn (fun θ ↦ ⟪average y x, θ⟫ - b ν y θ) ((m₁ : Set _) ∩ naturalSpace ν y) θ₁)
    (hmax₂ : IsMaxOn (fun θ ↦ ⟪average y x, θ⟫ - b ν y θ) ((m₂ : Set _) ∩ naturalSpace ν y) θ₂)
    (hne : θ₂ ∉ m₁) : maxLikelihood ν y m₁ x < maxLikelihood ν y m₂ x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁₂ : θ₁ ∈ (m₂ : Set _) ∩ naturalSpace ν y := ⟨h h₁.1, h₁.2⟩
  have hconc : StrictConcaveOn ℝ ((m₂ : Set _) ∩ naturalSpace ν y)
      fun θ ↦ ⟪average y x, θ⟫ - b ν y θ :=
    (strictConcaveOn_logLikelihood hf _).subset Set.inter_subset_right
      (m₂.convex.inter (convex_naturalSpace hf))
  have hlt : ⟪average y x, θ₁⟫ - b ν y θ₁ < ⟪average y x, θ₂⟫ - b ν y θ₂ := by
    refine lt_of_le_of_ne (hmax₂ h₁₂) fun heq ↦ hne ?_
    have hmax₁' : IsMaxOn (fun θ ↦ ⟪average y x, θ⟫ - b ν y θ)
        ((m₂ : Set _) ∩ naturalSpace ν y) θ₁ := fun θ hθ ↦ (hmax₂ hθ).trans heq.ge
    rw [← hconc.eq_of_isMaxOn hmax₁' hmax₂ h₁₂ h₂]
    exact h₁.1
  rw [maxLikelihood_eq h₁ hmax₁, maxLikelihood_eq h₂ hmax₂,
    ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_right hlt hn'

/-! ### Bayes estimators and maximum likelihood -/

variable {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {μ : Measure (EuclideanSpace ℝ (Fin K))}
  {Y θ₀ : EuclideanSpace ℝ (Fin K)}

/-- Away from its maximum, `Y · θ - b(θ)` lies below it by at least a multiple of the distance. -/
theorem exists_linear_decay (hf : IsKoopmanDarmois ν y)
    (h₀ : θ₀ ∈ (m : Set _) ∩ naturalSpace ν y)
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ κ > 0, ∀ θ ∈ (m : Set _) ∩ naturalSpace ν y, ε ≤ ‖θ - θ₀‖ →
      ⟪Y, θ⟫ - b ν y θ ≤ ⟪Y, θ₀⟫ - b ν y θ₀ - κ * ‖θ - θ₀‖ := by
  have := hf.neZero
  have hconv : Convex ℝ ((m : Set _) ∩ naturalSpace ν y) := m.convex.inter (convex_naturalSpace hf)
  have hconc : StrictConcaveOn ℝ ((m : Set _) ∩ naturalSpace ν y) fun θ ↦ ⟪Y, θ⟫ - b ν y θ :=
    (strictConcaveOn_logLikelihood hf Y).subset Set.inter_subset_right hconv
  -- the bound on the sphere of radius `ε`
  obtain ⟨η, hη, hsphere⟩ : ∃ η > 0, ∀ θ ∈ (m : Set _) ∩ naturalSpace ν y, ‖θ - θ₀‖ = ε →
      ⟪Y, θ⟫ - b ν y θ ≤ ⟪Y, θ₀⟫ - b ν y θ₀ - η := by
    by_cases hne : ∃ θ ∈ (m : Set _) ∩ naturalSpace ν y, ‖θ - θ₀‖ = ε
    · obtain ⟨θ', hθ', hθ'ε⟩ := hne
      have hcomp : IsCompact (Metric.sphere θ₀ ε ∩ (m : Set _)) :=
        (isCompact_sphere θ₀ ε).inter_right m.isClosed_of_finiteDimensional
      have hmem : θ' ∈ Metric.sphere θ₀ ε ∩ (m : Set _) :=
        ⟨by simpa [dist_eq_norm] using hθ'ε, hθ'.1⟩
      obtain ⟨θ₁, hθ₁, hmin⟩ := ((lowerSemicontinuous_invLikelihood (Y := Y)
        hf.aestronglyMeasurable).lowerSemicontinuousOn _).exists_isMinOn ⟨θ', hmem⟩ hcomp
      have hθ₁Θ : θ₁ ∈ naturalSpace ν y := (invLikelihood_lt_top_iff hf.aestronglyMeasurable).1
        (lt_of_le_of_lt (hmin hmem)
          ((invLikelihood_lt_top_iff hf.aestronglyMeasurable).2 hθ'.2))
      have hθ₁s : θ₁ ∈ (m : Set _) ∩ naturalSpace ν y := ⟨hθ₁.2, hθ₁Θ⟩
      have hdist : ‖θ₁ - θ₀‖ = ε := by simpa [dist_eq_norm] using hθ₁.1
      have hlt : ⟪Y, θ₁⟫ - b ν y θ₁ < ⟪Y, θ₀⟫ - b ν y θ₀ := by
        refine lt_of_le_of_ne (hmax hθ₁s) fun heq ↦ hε.ne' ?_
        have hmax₁ : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₁ :=
          fun θ hθ ↦ (hmax hθ).trans heq.ge
        rw [← hdist, hconc.eq_of_isMaxOn hmax₁ hmax hθ₁s h₀, sub_self, norm_zero]
      refine ⟨_, sub_pos.2 hlt, fun θ hθ hθε ↦ ?_⟩
      have h1 : invLikelihood ν y Y θ₁ ≤ invLikelihood ν y Y θ :=
        hmin ⟨by simpa [dist_eq_norm] using hθε, hθ.1⟩
      rw [invLikelihood_eq hθ₁Θ, invLikelihood_eq hθ.2,
        ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff] at h1
      rw [sub_sub_cancel]
      exact h1
    · push Not at hne
      exact ⟨1, one_pos, fun θ hθ hθε ↦ absurd hθε (hne θ hθ)⟩
  refine ⟨η / ε, by positivity, fun θ hθ hθε ↦ ?_⟩
  have := hconc.concaveOn.le_sub_mul_norm_div h₀ hε hsphere hθ hθε
  rwa [show η / ε * ‖θ - θ₀‖ = η * (‖θ - θ₀‖ / ε) by ring]

/-- Below its maximum, `Y · θ - b(θ)` exceeds any given value on a relatively open part of the
model. -/
theorem exists_isOpen_lt (hf : IsKoopmanDarmois ν y) (h₀ : θ₀ ∈ (m : Set _) ∩ naturalSpace ν y)
    {c : ℝ} (hc : c < ⟪Y, θ₀⟫ - b ν y θ₀) :
    ∃ W : Set (EuclideanSpace ℝ (Fin K)), IsOpen W ∧
      (W ∩ ((m : Set _) ∩ naturalSpace ν y)).Nonempty ∧
      ∀ θ ∈ W ∩ ((m : Set _) ∩ naturalSpace ν y), c < ⟪Y, θ⟫ - b ν y θ := by
  have := hf.neZero
  set s := (m : Set (EuclideanSpace ℝ (Fin K))) ∩ naturalSpace ν y with hs
  have hconv : Convex ℝ s := m.convex.inter (convex_naturalSpace hf)
  have hconc : ConcaveOn ℝ s fun θ ↦ ⟪Y, θ⟫ - b ν y θ :=
    (strictConcaveOn_logLikelihood hf Y).concaveOn.subset Set.inter_subset_right hconv
  obtain ⟨θ₁, hθ₁⟩ := Set.Nonempty.intrinsicInterior hconv ⟨θ₀, h₀⟩
  obtain ⟨h₁, r₀, hr₀, hball⟩ := mem_intrinsicInterior_iff_exists_ball.1 hθ₁
  obtain ⟨g, l₁, hl₁, l₂, hl₂, r, hr, hmem, hquad, -⟩ :=
    exists_bounds_submodel hf.aestronglyMeasurable hf.full (affineSpan ℝ s).direction h₁.2 hr₀
      fun u hu hur ↦ (hball u hu hur).2
  -- a lower bound near `θ₁`
  set B : ℝ := (‖Y‖ + ‖g‖) * r + l₁ * r ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hlow : ∀ u ∈ (affineSpan ℝ s).direction, ‖u‖ ≤ r →
      ⟪Y, θ₁⟫ - b ν y θ₁ - B ≤ ⟪Y, θ₁ + u⟫ - b ν y (θ₁ + u) := by
    intro u hu hur
    have hin1 : |⟪Y, u⟫| ≤ ‖Y‖ * r := (abs_real_inner_le_norm _ _).trans (by gcongr)
    have hin2 : |⟪g, u⟫| ≤ ‖g‖ * r := (abs_real_inner_le_norm _ _).trans (by gcongr)
    have h3 : b ν y (θ₁ + u) - b ν y θ₁ - ⟪g, u⟫ ≤ l₁ * r ^ 2 := by
      rcases eq_or_ne u 0 with rfl | hne
      · simp only [add_zero, sub_self, inner_zero_right]; positivity
      · refine (hquad u hu hne hur).2.le.trans ?_
        gcongr
    rw [inner_add_right]
    linarith [(abs_le.1 hin1).1, (abs_le.1 hin2).2]
  set A := ⟪Y, θ₀⟫ - b ν y θ₀ with hA
  set G : ℝ := |A - (⟪Y, θ₁⟫ - b ν y θ₁)| + B + 1 with hG
  have hG0 : 0 < G := by positivity
  set t : ℝ := min 1 ((A - c) / (2 * G)) with ht
  have hAc : 0 < A - c := sub_pos.2 hc
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have htG : t * G < A - c := by
    calc t * G ≤ (A - c) / (2 * G) * G := by gcongr; exact min_le_right _ _
      _ = (A - c) / 2 := by field_simp
      _ < A - c := by linarith
  set θt := (1 - t) • θ₀ + t • θ₁ with hθt
  have hθts : θt ∈ s := hconv h₀ h₁ (by linarith) ht0.le (by ring)
  refine ⟨Metric.ball θt (t * min r r₀), Metric.isOpen_ball,
    ⟨θt, Metric.mem_ball_self (by positivity), hθts⟩, fun θ ⟨hθb, hθs⟩ ↦ ?_⟩
  have hdir : θ - θt ∈ (affineSpan ℝ s).direction :=
    vsub_mem_direction (subset_affineSpan ℝ s hθs) (subset_affineSpan ℝ s hθts)
  set u := t⁻¹ • (θ - θt) with hu
  have hudir : u ∈ (affineSpan ℝ s).direction := Submodule.smul_mem _ _ hdir
  have hunorm : ‖u‖ < min r r₀ := by
    have h4 : ‖θ - θt‖ < t * min r r₀ := by simpa [dist_eq_norm] using hθb
    rw [hu, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht0, inv_mul_lt_iff₀ ht0]
    exact h4
  have h1u : θ₁ + u ∈ s := hball u hudir (hunorm.trans_le (min_le_right _ _))
  have hθeq : θ = (1 - t) • θ₀ + t • (θ₁ + u) := by
    rw [smul_add, hu, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, hθt]; abel
  have h5 := hconc.2 h₀ h1u (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
  rw [← hθeq] at h5
  simp only [smul_eq_mul] at h5
  have h6 := hlow u hudir (hunorm.le.trans (min_le_left _ _))
  have h7 : t * (⟪Y, θ₁⟫ - b ν y θ₁ - B) ≤ t * (⟪Y, θ₁ + u⟫ - b ν y (θ₁ + u)) := by gcongr
  have h8 : t * (A - (⟪Y, θ₁⟫ - b ν y θ₁)) ≤ t * |A - (⟪Y, θ₁⟫ - b ν y θ₁)| := by
    gcongr; exact le_abs_self _
  have h9 : t * G = t * |A - (⟪Y, θ₁⟫ - b ν y θ₁)| + t * B + t := by rw [hG]; ring
  nlinarith

/-- (`s1:bayes-estimators`) **Bayes estimators and maximum likelihood**. Within one model, for an a
priori distribution `μ` that vanishes on no relatively open part of the model, the mean of the a
posteriori distribution, the Bayes estimator for the squared error, tends to the maximum likelihood
estimator, for fixed `Y` for which there is one. -/
theorem bayes_estimator_tendsto (hf : IsKoopmanDarmois ν y) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ θ ∂μ, θ ∈ (m : Set _) ∩ naturalSpace ν y)
    (hpos : ∀ s : Set (EuclideanSpace ℝ (Fin K)), IsOpen s →
      (s ∩ ((m : Set _) ∩ naturalSpace ν y)).Nonempty → μ s ≠ 0)
    (hθ₀ : θ₀ ∈ (m : Set _) ∩ naturalSpace ν y)
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    Tendsto (fun n : ℕ ↦ (∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂μ)⁻¹ •
      ∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) • θ ∂μ) atTop (𝓝 θ₀) := by
  set A := ⟪Y, θ₀⟫ - b ν y θ₀ with hA
  set w : ℕ → EuclideanSpace ℝ (Fin K) → ℝ := fun n θ ↦ Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) with hw
  have hwm : ∀ n, Measurable (w n) := fun n ↦
    Real.measurable_exp.comp ((measurable_logLikelihood hf Y).mul_const _)
  have hw0 : ∀ n θ, 0 < w n θ := fun n θ ↦ Real.exp_pos _
  have hwle : ∀ n, ∀ᵐ θ ∂μ, w n θ ≤ Real.exp (A * n) := fun n ↦ hμ.mono fun θ hθ ↦
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hmax hθ) (Nat.cast_nonneg n))
  have hwi : ∀ n, Integrable (w n) μ := fun n ↦
    Integrable.of_bound (hwm n).aestronglyMeasurable (Real.exp (A * n)) ((hwle n).mono fun θ hθ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hw0 n θ)]; exact hθ)
  have hZ : ∀ n, 0 < ∫ θ, w n θ ∂μ := fun n ↦ integral_exp_pos (hwi n)
  -- the weighted distance to `θ₀`, near `θ₀` and away from it
  have hdist : ∀ ε > 0, ∃ κ > 0, ∀ n : ℕ, 0 < n → ∀ᵐ θ ∂μ,
      w n θ * ‖θ - θ₀‖ ≤ ε * w n θ + κ⁻¹ * Real.exp (A * n - (n - 1) * (κ * ε)) := by
    intro ε hε
    obtain ⟨κ, hκ, hdecay⟩ := exists_linear_decay hf hθ₀ hmax hε
    refine ⟨κ, hκ, fun n hn ↦ hμ.mono fun θ hθ ↦ ?_⟩
    rcases le_or_gt ‖θ - θ₀‖ ε with h | h
    · have h1 : w n θ * ‖θ - θ₀‖ ≤ w n θ * ε := by gcongr
      have h2 : 0 < κ⁻¹ * Real.exp (A * n - (n - 1) * (κ * ε)) := by positivity
      linarith
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 := hdecay θ hθ h.le
      set ρ := ‖θ - θ₀‖ with hρ
      have h2 : w n θ ≤ Real.exp (A * n - (n - 1) * (κ * ε)) * Real.exp (-(κ * ρ)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h3 : (⟪Y, θ⟫ - b ν y θ) * n ≤ (A - κ * ρ) * n := by gcongr
        have h4 : ((n : ℝ) - 1) * (κ * ε) ≤ (n - 1) * (κ * ρ) := by
          have : (0 : ℝ) ≤ n - 1 := by linarith
          gcongr
        nlinarith
      have h5 : Real.exp (-(κ * ρ)) * ρ ≤ κ⁻¹ := by
        have h6 := Real.add_one_le_exp (κ * ρ)
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← div_eq_mul_inv, le_div_iff₀ hκ]
        linarith
      calc w n θ * ρ ≤ Real.exp (A * n - (n - 1) * (κ * ε)) * Real.exp (-(κ * ρ)) * ρ := by
            have : 0 ≤ ρ := norm_nonneg _
            gcongr
        _ = Real.exp (A * n - (n - 1) * (κ * ε)) * (Real.exp (-(κ * ρ)) * ρ) := by ring
        _ ≤ Real.exp (A * n - (n - 1) * (κ * ε)) * κ⁻¹ := by gcongr
        _ ≤ _ := by
          have : 0 < ε * w n θ := mul_pos hε (hw0 n θ)
          linarith
  have hdm : ∀ n, AEStronglyMeasurable (fun θ ↦ w n θ * ‖θ - θ₀‖) μ := fun n ↦
    ((hwm n).mul (measurable_id.sub_const θ₀).norm).aestronglyMeasurable
  have hdi : ∀ n : ℕ, 0 < n → Integrable (fun θ ↦ w n θ * ‖θ - θ₀‖) μ := fun n hn ↦ by
    obtain ⟨κ, hκ, hb⟩ := hdist 1 one_pos
    refine Integrable.mono' (((hwi n).const_mul 1).add (integrable_const
      (κ⁻¹ * Real.exp (A * n - (n - 1) * (κ * 1))))) (hdm n) ((hb n hn).mono fun θ hθ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 n θ).le (norm_nonneg _))]
    exact hθ
  have hvi : ∀ n : ℕ, 0 < n → Integrable (fun θ ↦ w n θ • (θ - θ₀)) μ := fun n hn ↦
    Integrable.mono (hdi n hn) ((hwm n).smul (measurable_id.sub_const θ₀)).aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by
        rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm])
  have herr : ∀ n : ℕ, 0 < n → ‖(∫ θ, w n θ ∂μ)⁻¹ • ∫ θ, w n θ • θ ∂μ - θ₀‖ ≤
      (∫ θ, w n θ ∂μ)⁻¹ * ∫ θ, w n θ * ‖θ - θ₀‖ ∂μ := by
    intro n hn
    have h1 : ∫ θ, w n θ • θ ∂μ = ∫ θ, w n θ • (θ - θ₀) ∂μ + (∫ θ, w n θ ∂μ) • θ₀ := by
      rw [← integral_smul_const, ← integral_add (hvi n hn) ((hwi n).smul_const θ₀)]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      simp only
      rw [smul_sub, sub_add_cancel]
    rw [h1, smul_add, inv_smul_smul₀ (hZ n).ne', add_sub_cancel_right, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos (hZ n)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 (hZ n)).le
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    simp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw0 n θ)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (norm_nonneg _),
    fun a ha ↦ ?_⟩
  obtain ⟨κ, hκ, hb⟩ := hdist (a / 2) (half_pos ha)
  set η := κ * (a / 2) with hη
  have hη0 : 0 < η := by positivity
  -- the integral of the likelihood is at least a multiple of `exp (n (A - η / 2))`
  obtain ⟨W, hWo, hWne, hWlt⟩ := exists_isOpen_lt (Y := Y) (c := A - η / 2) hf hθ₀ (by
    rw [← hA]; linarith)
  have hp : 0 < μ.real W := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.2 (hpos W hWo hWne), measure_lt_top _ _⟩
  have hZlow : ∀ n : ℕ, Real.exp ((A - η / 2) * n) * μ.real W ≤ ∫ θ, w n θ ∂μ := fun n ↦ by
    calc Real.exp ((A - η / 2) * n) * μ.real W
        = ∫ _θ in W, Real.exp ((A - η / 2) * n) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ θ in W, w n θ ∂μ := by
          refine integral_mono_ae (integrable_const _) (hwi n).restrict ?_
          filter_upwards [ae_restrict_mem hWo.measurableSet, ae_restrict_of_ae hμ] with θ h1 h2
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hWlt θ ⟨h1, h2⟩).le
            (Nat.cast_nonneg n))
      _ ≤ ∫ θ, w n θ ∂μ :=
          setIntegral_le_integral (hwi n) (Eventually.of_forall fun θ ↦ (hw0 n θ).le)
  have hlim : Tendsto (fun n : ℕ ↦ κ⁻¹ * Real.exp η / μ.real W * Real.exp (-(η / 2) * n)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(η / 2)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (by
        rw [Real.exp_lt_one_iff]; linarith)
    have h2 := h1.const_mul (κ⁻¹ * Real.exp η / μ.real W)
    rw [mul_zero] at h2
    refine h2.congr fun n ↦ ?_
    rw [← Real.exp_natCast_mul, mul_comm (n : ℝ)]
  filter_upwards [hlim.eventually_lt_const (half_pos ha), eventually_gt_atTop 0] with n hn hn0
  refine (herr n hn0).trans_lt ?_
  have h1 : ∫ θ, w n θ * ‖θ - θ₀‖ ∂μ ≤
      a / 2 * ∫ θ, w n θ ∂μ + κ⁻¹ * Real.exp (A * n - (n - 1) * η) := by
    calc ∫ θ, w n θ * ‖θ - θ₀‖ ∂μ
        ≤ ∫ θ, (a / 2 * w n θ + κ⁻¹ * Real.exp (A * n - (n - 1) * η)) ∂μ :=
          integral_mono_ae (hdi n hn0) (((hwi n).const_mul _).add (integrable_const _)) (hb n hn0)
      _ = _ := by
          rw [integral_add ((hwi n).const_mul _) (integrable_const _), integral_const_mul]
          simp
  have h2 : (∫ θ, w n θ ∂μ)⁻¹ * (κ⁻¹ * Real.exp (A * n - (n - 1) * η)) ≤
      κ⁻¹ * Real.exp η / μ.real W * Real.exp (-(η / 2) * n) := by
    rw [inv_mul_le_iff₀ (hZ n)]
    have h3 : Real.exp (A * n - (n - 1) * η) =
        Real.exp ((A - η / 2) * n) * Real.exp η * Real.exp (-(η / 2) * n) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc κ⁻¹ * Real.exp (A * n - (n - 1) * η)
        = Real.exp ((A - η / 2) * n) * μ.real W *
            (κ⁻¹ * Real.exp η / μ.real W * Real.exp (-(η / 2) * n)) := by
          rw [h3]; field_simp
      _ ≤ _ := by gcongr; exact hZlow n
  calc (∫ θ, w n θ ∂μ)⁻¹ * ∫ θ, w n θ * ‖θ - θ₀‖ ∂μ
      ≤ (∫ θ, w n θ ∂μ)⁻¹ * (a / 2 * ∫ θ, w n θ ∂μ + κ⁻¹ * Real.exp (A * n - (n - 1) * η)) :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.2 (hZ n)).le
    _ = a / 2 + (∫ θ, w n θ ∂μ)⁻¹ * (κ⁻¹ * Real.exp (A * n - (n - 1) * η)) := by
        have := (hZ n).ne'
        field_simp
    _ < a := by linarith

/-! ### The leading term and the second-order term -/

/-- (`s1:leading-term`) **The leading term is the maximum of the likelihood**: `S(Y, n, j) / n`
tends to `sup (Y · θ - b(θ))` for fixed `Y` as in the proposition. -/
theorem tendsto_S_div (hf : IsKoopmanDarmois ν y) (hμ : IsModelPrior (naturalSpace ν y) m μ) {α : ℝ}
    (hα : 0 < α) (hθ₀ : θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y))
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    Tendsto (fun n : ℕ ↦ S ν y m α μ Y n / n) atTop (𝓝 (supLogLikelihood ν y m Y)) := by
  obtain ⟨C, hC⟩ := proposition hf hμ hα hθ₀ hmax
  have h1 : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ C / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C
  have h3 : Tendsto (fun n : ℕ ↦ C / n + finrank ℝ m.direction / 2 * (Real.log n / n)) atTop
      (𝓝 0) := by
    simpa using h2.add (h1.const_mul ((finrank ℝ m.direction : ℝ) / 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ h3
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h4 := abs_le.1 (hC n hn)
  rw [Real.norm_eq_abs, show S ν y m α μ Y n / n - supLogLikelihood ν y m Y =
    (S ν y m α μ Y n - n * supLogLikelihood ν y m Y) / n by field_simp, abs_div,
    abs_of_pos hn0, ← mul_div_assoc, ← add_div]
  gcongr
  have h5 : 0 ≤ (finrank ℝ m.direction : ℝ) / 2 * Real.log n := by positivity
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2]

/-- (`s1:support`) **The leading term depends on the prior only through its support**: for an a
priori distribution `μ` on the interior of the natural parameter space, `(1/n) log ∫ exp ((Y · θ -
b(θ)) n) dμ(θ)` tends to the supremum of `Y · θ - b(θ)` over the part of the support of `μ` in this
interior, if the function is bounded above there. -/
theorem leading_term_support (hf : IsKoopmanDarmois ν y) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ θ ∂μ, θ ∈ interior (naturalSpace ν y))
    (hbdd : BddAbove ((fun θ ↦ ⟪Y, θ⟫ - b ν y θ) '' (μ.support ∩ interior (naturalSpace ν y)))) :
    Tendsto (fun n : ℕ ↦ Real.log (∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂μ) / n) atTop
      (𝓝 (sSup ((fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ''
        (μ.support ∩ interior (naturalSpace ν y))))) := by
  have := hf.neZero
  set φ : EuclideanSpace ℝ (Fin K) → ℝ := fun θ ↦ ⟪Y, θ⟫ - b ν y θ with hφ
  set A := sSup (φ '' (μ.support ∩ interior (naturalSpace ν y))) with hA
  have hae : ∀ᵐ θ ∂μ, θ ∈ μ.support ∩ interior (naturalSpace ν y) := by
    filter_upwards [hμ, Measure.support_mem_ae (μ := μ)] with θ h1 h2 using ⟨h2, h1⟩
  have hle : ∀ᵐ θ ∂μ, Real.exp (φ θ) ≤ Real.exp A := hae.mono fun θ hθ ↦
    Real.exp_le_exp.2 (le_csSup hbdd ⟨θ, hθ, rfl⟩)
  have h0 : ∀ᵐ θ ∂μ, 0 ≤ Real.exp (φ θ) := Eventually.of_forall fun θ ↦ (Real.exp_pos _).le
  have hm : AEStronglyMeasurable (fun θ ↦ Real.exp (φ θ)) μ :=
    (Real.measurable_exp.comp (measurable_logLikelihood hf Y)).aestronglyMeasurable
  have hbU : IsBoundedUnder (· ≤ ·) (ae μ) fun θ ↦ Real.exp (φ θ) := ⟨_, hle⟩
  -- the essential supremum of the likelihood is its supremum over the support
  have hsup : essSup (fun θ ↦ Real.exp (φ θ)) μ = Real.exp A := by
    refine le_antisymm ?_ ?_
    · exact essSup_le_of_ae_le _ hle (isCoboundedUnder_le_of_eventually_le _ h0)
    · refine le_of_forall_lt fun c hc ↦ ?_
      rcases le_or_gt c 0 with hc0 | hc0
      · obtain ⟨θ, hθ⟩ := (ae_le_essSup hbU).exists
        exact hc0.trans_lt ((Real.exp_pos _).trans_le hθ)
      obtain ⟨c', hc1, hc2⟩ := exists_between hc
      have hc'0 : 0 < c' := hc0.trans hc1
      have hne : (φ '' (μ.support ∩ interior (naturalSpace ν y))).Nonempty := by
        obtain ⟨θ, hθ⟩ := hae.exists; exact ⟨_, θ, hθ, rfl⟩
      obtain ⟨_, ⟨θ, ⟨hθs, hθi⟩, rfl⟩, hθ⟩ := exists_lt_of_lt_csSup hne
        ((Real.log_lt_iff_lt_exp hc'0).2 hc2)
      have hcont : ContinuousAt φ θ :=
        (continuous_const.inner continuous_id).continuousAt.sub
          (hasFDerivAt_logPartition hf.aestronglyMeasurable hθi).continuousAt
      have hnhds : {θ' | c' < Real.exp (φ θ')} ∈ 𝓝 θ :=
        (hcont.eventually_const_lt hθ).mono fun θ' h ↦ (Real.log_lt_iff_lt_exp hc'0).1 h
      have hpos := (Measure.mem_support_iff_forall θ).1 hθs _ hnhds
      refine hc1.trans_le ?_
      by_contra hlt
      exact hpos.ne' (ae_iff.1 ((ae_lt_of_essSup_lt (not_le.1 hlt) hbU).mono fun θ' h ↦
        not_lt.2 h.le) |>.symm ▸ by simp)
  have h1 := tendsto_integral_pow_rpow_inv_essSup hm h0 hle
  rw [hsup] at h1
  have h2 := h1.log (Real.exp_pos A).ne'
  rw [Real.log_exp] at h2
  refine h2.congr' ?_
  filter_upwards with n
  have hpow : ∀ θ, Real.exp (φ θ) ^ n = Real.exp (φ θ * n) := fun θ ↦ by
    rw [← Real.exp_natCast_mul, mul_comm]
  simp_rw [hpow]
  have hint : Integrable (fun θ ↦ Real.exp (φ θ * n)) μ := by
    simpa only [hpow] using integrable_pow_of_bounded hm h0 hle n
  rw [Real.log_rpow (integral_exp_pos hint), inv_mul_eq_div]

/-- (`s1:second-term`) **The second-order term reflects the singularities of the a priori
distribution.** For the a priori distribution `∑ αⱼ μⱼ` and fixed `Y` as in the proposition, the
logarithm of `∑ⱼ exp S(Y, n, j)`, the integral of the likelihood, is `n A - ½ k log n` up to a
bounded amount, where `A` is the largest supremum and `k` the least dimension of a model that has
it. -/
theorem second_term (hf : IsKoopmanDarmois ν y) {J : Type*} [Fintype J]
    {m : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {α : J → ℝ≥0}
    {μ : J → Measure (EuclideanSpace ℝ (Fin K))}
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hα : ∀ j, 0 < α j)
    (hY : ∀ j, ∃ θ₀ ∈ intrinsicInterior ℝ ((m j : Set _) ∩ naturalSpace ν y),
      IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m j : Set _) ∩ naturalSpace ν y) θ₀) {j : J}
    (hj : ∀ i, supLogLikelihood ν y (m i) Y < supLogLikelihood ν y (m j) Y ∨
      supLogLikelihood ν y (m i) Y = supLogLikelihood ν y (m j) Y ∧
        finrank ℝ (m j).direction ≤ finrank ℝ (m i).direction) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → |Real.log (∑ i, Real.exp (S ν y (m i) (α i) (μ i) Y n)) -
      (n * supLogLikelihood ν y (m j) Y - finrank ℝ (m j).direction / 2 * Real.log n)| ≤ C := by
  have hprop : ∀ i, ∃ C : ℝ, ∀ n : ℕ, 0 < n → |S ν y (m i) (α i) (μ i) Y n -
      (n * supLogLikelihood ν y (m i) Y - finrank ℝ (m i).direction / 2 * Real.log n)| ≤ C := by
    intro i
    obtain ⟨θ₀, hθ₀, hmax⟩ := hY i
    exact proposition hf (hμ i) (by exact_mod_cast hα i) hθ₀ hmax
  choose C hC using hprop
  -- the terms of the other models are at most that of the model `j`, up to a bounded factor
  have hdiff : ∀ i, ∃ D : ℝ, ∀ n : ℕ, 0 < n →
      (n * supLogLikelihood ν y (m i) Y - finrank ℝ (m i).direction / 2 * Real.log n) -
      (n * supLogLikelihood ν y (m j) Y - finrank ℝ (m j).direction / 2 * Real.log n) ≤ D := by
    intro i
    rcases hj i with h | ⟨h, hk⟩
    · have h1 := (tendsto_mul_sub_log (sub_pos.2 h)
        ((finrank ℝ (m j).direction : ℝ) - finrank ℝ (m i).direction))
      obtain ⟨D, hD⟩ := bddBelow_range_of_tendsto_atTop_atTop h1
      refine ⟨-D, fun n _ ↦ ?_⟩
      have h2 := hD ⟨n, rfl⟩
      simp only at h2
      linarith
    · refine ⟨0, fun n hn ↦ ?_⟩
      have h3 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      have h4 : (finrank ℝ (m j).direction : ℝ) ≤ finrank ℝ (m i).direction := by exact_mod_cast hk
      rw [h]
      nlinarith
  choose D hD using hdiff
  set E : ℝ := ∑ i, Real.exp (C i + D i) with hE
  have hE1 : 0 < E := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  refine ⟨max (C j) (Real.log E), fun n hn ↦ ?_⟩
  set Q := n * supLogLikelihood ν y (m j) Y - finrank ℝ (m j).direction / 2 * Real.log n with hQ
  have hlo : Real.exp (Q - C j) ≤ ∑ i, Real.exp (S ν y (m i) (α i) (μ i) Y n) := by
    refine le_trans (Real.exp_le_exp.2 ?_) (Finset.single_le_sum
      (f := fun i ↦ Real.exp (S ν y (m i) (α i) (μ i) Y n)) (fun i _ ↦ (Real.exp_pos _).le)
      (Finset.mem_univ j))
    linarith [(abs_le.1 (hC j n hn)).1]
  have hup : ∑ i, Real.exp (S ν y (m i) (α i) (μ i) Y n) ≤ Real.exp Q * E := by
    rw [hE, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith [(abs_le.1 (hC i n hn)).2, hD i n hn]
  have hpos := (Real.exp_pos _).trans_le hlo
  have h1 := Real.log_le_log (Real.exp_pos _) hlo
  have h2 := Real.log_le_log hpos hup
  rw [Real.log_exp] at h1
  rw [Real.log_mul (Real.exp_pos _).ne' hE1.ne', Real.log_exp] at h2
  rw [abs_le]
  constructor
  · linarith [le_max_left (C j) (Real.log E)]
  · linarith [le_max_right (C j) (Real.log E)]

end Schwarz1978
