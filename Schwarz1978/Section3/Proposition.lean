module

public import Schwarz1978.Section2.Models
public import Schwarz1978.Section3.Lemma1
public import Schwarz1978.Section3.Lemma2
public import Schwarz1978.Section3.Lemma3

/-!
# The proposition (Section 3, pp. 462-463)

`S(Y, n, j) = n sup (Y · θ - b(θ)) - ½ kⱼ log n + R` with a remainder `R` bounded in `n`. The proof
combines the lemmas and the bounds for the density of the a priori distribution.

## Main results

* `proposition`: the proposition, for `Y` such that the maximum is attained in the relative interior
  of the model.
* `S_sub_S_bounded`: the terms of the expansion do not depend on the a priori distribution.
-/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology Module ExponentialFamily AffineSubspace
open scoped RealInnerProductSpace ENNReal NNReal

variable {K : ℕ} {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))}
  {θ₀ : EuclideanSpace ℝ (Fin K)}

/-! ### Gaussian integrals over a neighborhood -/

theorem restrict_model_ball_pos (h₀ : θ₀ ∈ m) {δ : ℝ} (hδ : 0 < δ) :
    0 < μHE[finrank ℝ m.direction].restrict (m : Set _) (Metric.ball θ₀ δ) := by
  rw [← map_add_volume_direction h₀, (measurableEmbedding_add_direction θ₀).map_apply]
  have : (fun u : m.direction ↦ θ₀ + (u : EuclideanSpace ℝ (Fin K))) ⁻¹' Metric.ball θ₀ δ =
      Metric.ball 0 δ := by
    ext u; simp [dist_eq_norm]
  rw [this]
  exact Metric.measure_ball_pos _ _ hδ

theorem integrable_exp_quadratic (h₀ : θ₀ ∈ m) (A : ℝ) {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : 0 < n) :
    Integrable (fun θ ↦ Real.exp ((A - l * ‖θ - θ₀‖ ^ 2) * n))
      (μHE[finrank ℝ m.direction].restrict (m : Set _)) := by
  simp_rw [exp_mul_eq]
  exact (integrable_exp_neg_mul_sq_norm_sub h₀ (by positivity : 0 < n * l)).const_mul _

/-- By Lemma 2, the integral of Lemma 1 may be restricted to a neighborhood of `θ₀`. -/
theorem tendsto_log_integral_ball (h₀ : θ₀ ∈ m) (A : ℝ) {l : ℝ} (hl : 0 < l) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      Real.log (∫ θ in (m : Set _), Real.exp ((A - l * ‖θ - θ₀‖ ^ 2) * n)
        ∂μHE[finrank ℝ m.direction]) -
      Real.log (∫ θ in Metric.ball θ₀ δ, Real.exp ((A - l * ‖θ - θ₀‖ ^ 2) * n)
        ∂(μHE[finrank ℝ m.direction].restrict (m : Set _)))) atTop (𝓝 0) := by
  set M := μHE[finrank ℝ m.direction].restrict (m : Set (EuclideanSpace ℝ (Fin K))) with hM
  set h : EuclideanSpace ℝ (Fin K) → ℝ := fun θ ↦ A - l * ‖θ - θ₀‖ ^ 2 with hh
  have hcont : Continuous h := by fun_prop
  have hi : ∀ n : ℕ, 0 < n → Integrable (fun θ ↦ Real.exp (h θ * n)) M := fun n hn ↦
    integrable_exp_quadratic h₀ A hl hn
  have hi1 : Integrable (fun θ ↦ Real.exp (h θ)) M := by simpa using hi 1 one_pos
  have hM0 : NeZero M := ⟨fun h0 ↦ (restrict_model_ball_pos h₀ hδ).ne' (by rw [← hM, h0]; rfl)⟩
  have hprob : IsProbabilityMeasure (M.tilted h) := isProbabilityMeasure_tilted hi1
  have hball : ∀ θ, Real.exp (A - l * δ ^ 2) < Real.exp (h θ) ↔ θ ∈ Metric.ball θ₀ δ := fun θ ↦ by
    rw [Real.exp_lt_exp, Metric.mem_ball, dist_eq_norm, hh]
    constructor
    · intro hlt
      refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
      have : l * ‖θ - θ₀‖ ^ 2 < l * δ ^ 2 := by linarith
      exact lt_of_mul_lt_mul_left this hl.le
    · intro hlt
      have : l * ‖θ - θ₀‖ ^ 2 < l * δ ^ 2 := by gcongr
      linarith
  have hball' : ∀ θ, Real.exp (A - l * (δ / 2) ^ 2) < Real.exp (h θ) →
      Real.exp (A - l * δ ^ 2) < Real.exp (h θ) := fun θ hlt ↦ by
    refine lt_trans (Real.exp_lt_exp.2 ?_) hlt
    have : 0 < l * δ ^ 2 := by positivity
    nlinarith
  have hc : 0 < (M.tilted h).real {θ | Real.exp (A - l * (δ / 2) ^ 2) < Real.exp (h θ)} := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.2 fun h0 ↦ ?_, measure_lt_top _ _⟩
    refine (restrict_model_ball_pos h₀ (half_pos hδ)).ne' ?_
    refine measure_mono_null (fun θ hθ ↦ ?_) (absolutelyContinuous_tilted hi1 h0)
    refine Real.exp_lt_exp.2 ?_
    have h1 : ‖θ - θ₀‖ < δ / 2 := by simpa [dist_eq_norm] using hθ
    have : l * ‖θ - θ₀‖ ^ 2 < l * (δ / 2) ^ 2 := by gcongr
    simp only [hh]; linarith
  have h2 := lemma2_indicator (P := M.tilted h) (U := fun θ ↦ Real.exp (h θ))
    (Real.continuous_exp.comp hcont).aestronglyMeasurable
    (Eventually.of_forall fun θ ↦ (Real.exp_pos _).le) (B := Real.exp A)
    (Eventually.of_forall fun θ ↦ Real.exp_le_exp.2 (by
      have : 0 ≤ l * ‖θ - θ₀‖ ^ 2 := by positivity
      simp only [hh]; linarith))
    (Real.exp_pos (A - l * δ ^ 2)) (Real.exp_lt_exp.2 (by
      have : 0 < l * δ ^ 2 := by positivity
      nlinarith : A - l * δ ^ 2 < A - l * (δ / 2) ^ 2)) hc
  refine (tendsto_add_atTop_iff_nat 1).1 (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hZ : 0 < ∫ θ, Real.exp (h θ) ∂M := integral_exp_pos hi1
  have e1 : ∫ θ, Real.exp (h θ) ^ n ∂(M.tilted h) =
      (∫ θ, Real.exp (h θ) ∂M)⁻¹ * ∫ θ, Real.exp (h θ * (n + 1 : ℕ)) ∂M := by
    rw [integral_tilted, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    simp only [smul_eq_mul]
    rw [← Real.exp_natCast_mul, div_mul_eq_mul_div, ← Real.exp_add, div_eq_inv_mul]
    congr 2; push_cast; ring
  have e2 : ∫ θ, (if Real.exp (A - l * δ ^ 2) < Real.exp (h θ) then Real.exp (h θ) else 0) ^ n
        ∂(M.tilted h) =
      (∫ θ, Real.exp (h θ) ∂M)⁻¹ *
        ∫ θ in Metric.ball θ₀ δ, Real.exp (h θ * (n + 1 : ℕ)) ∂M := by
    rw [integral_tilted, ← integral_const_mul, ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    by_cases hθ : θ ∈ Metric.ball θ₀ δ
    · simp only [smul_eq_mul, Set.indicator_of_mem hθ, (hball θ).2 hθ, ite_true]
      rw [← Real.exp_natCast_mul, div_mul_eq_mul_div, ← Real.exp_add, div_eq_inv_mul]
      congr 2; push_cast; ring
    · have hnot := mt (hball θ).1 hθ
      simp only [smul_eq_mul, Set.indicator_of_notMem hθ, hnot, ite_false, zero_pow hn.ne', mul_zero]
  have hp1 : 0 < ∫ θ, Real.exp (h θ * (n + 1 : ℕ)) ∂M := integral_exp_pos (hi _ n.succ_pos)
  have hMb : NeZero (M.restrict (Metric.ball θ₀ δ)) :=
    ⟨fun h0 ↦ (restrict_model_ball_pos h₀ hδ).ne' (Measure.restrict_eq_zero.1 h0)⟩
  have hp2 : 0 < ∫ θ in Metric.ball θ₀ δ, Real.exp (h θ * (n + 1 : ℕ)) ∂M :=
    integral_exp_pos (hi _ n.succ_pos).restrict
  rw [e1, e2, Real.log_mul (inv_pos.2 hZ).ne' hp1.ne', Real.log_mul (inv_pos.2 hZ).ne' hp2.ne']
  ring

/-! ### The proposition -/

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {ν : Measure 𝓧} {y : 𝓧 → EuclideanSpace ℝ (Fin K)}
  {μ : Measure (EuclideanSpace ℝ (Fin K))} {Y : EuclideanSpace ℝ (Fin K)}

/-- Near the maximum in the relative interior of the model, the likelihood is close to its
maximum. -/
theorem exists_ball_lt_exp (hf : IsKoopmanDarmois ν y)
    (hθ₀ : θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y))
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) {c : ℝ}
    (hc : c < Real.exp (⟪Y, θ₀⟫ - b ν y θ₀)) :
    ∃ δ > 0, ∀ θ ∈ (m : Set _) ∩ naturalSpace ν y, ‖θ - θ₀‖ < δ →
      c < Real.exp (⟪Y, θ⟫ - b ν y θ) := by
  obtain ⟨l₁, hl₁, l₂, hl₂, r, hr, hbound⟩ := exists_neighborhood hf hθ₀ hmax
  have hcont : Continuous fun θ : EuclideanSpace ℝ (Fin K) ↦
      Real.exp (⟪Y, θ₀⟫ - b ν y θ₀ - l₁ * ‖θ - θ₀‖ ^ 2) := by fun_prop
  have hev : ∀ᶠ θ in 𝓝 θ₀, c < Real.exp (⟪Y, θ₀⟫ - b ν y θ₀ - l₁ * ‖θ - θ₀‖ ^ 2) :=
    (hcont.tendsto θ₀).eventually_const_lt (by simpa using hc)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min r δ, lt_min hr hδ, fun θ hθ hlt ↦ ?_⟩
  rcases eq_or_ne θ θ₀ with rfl | hne
  · exact hc
  · refine (hball (by simpa [dist_eq_norm] using hlt.trans_le (min_le_right _ _))).trans ?_
    exact Real.exp_lt_exp.2 ((hbound θ hθ).1 hne (hlt.le.trans (min_le_left _ _))).1

/-- The integral in `S(Y, n, j)`, without the factor `αⱼ`, over the whole space. -/
theorem S_eq (hf : IsKoopmanDarmois ν y) (hμ : IsModelPrior (naturalSpace ν y) m μ) (α : ℝ)
    (Y : EuclideanSpace ℝ (Fin K)) (n : ℕ) :
    S ν y m α μ Y n = Real.log (α * ∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂μ) := by
  rw [S, hμ.restrict_eq hf, integral_const_mul]

theorem ae_exp_le (hf : IsKoopmanDarmois ν y) (hμ : IsModelPrior (naturalSpace ν y) m μ)
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    ∀ᵐ θ ∂μ, Real.exp (⟪Y, θ⟫ - b ν y θ) ≤ Real.exp (⟪Y, θ₀⟫ - b ν y θ₀) :=
  (hμ.ae_mem hf).mono fun _ hθ ↦ Real.exp_le_exp.2 (hmax hθ)

theorem integrable_exp_mul (hf : IsKoopmanDarmois ν y) (hμ : IsModelPrior (naturalSpace ν y) m μ)
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) (n : ℕ) :
    Integrable (fun θ ↦ Real.exp ((⟪Y, θ⟫ - b ν y θ) * n)) μ := by
  have := hμ.isProbabilityMeasure
  have h := integrable_pow_of_bounded (P := μ) (V := fun θ ↦ Real.exp (⟪Y, θ⟫ - b ν y θ))
    (Real.measurable_exp.comp (measurable_logLikelihood hf Y)).aestronglyMeasurable
    (Eventually.of_forall fun θ ↦ (Real.exp_pos _).le) (ae_exp_le hf hμ hmax) n
  simpa only [← Real.exp_natCast_mul, mul_comm] using h

/-- The combination of the three lemmas: the remainder is bounded for all large `n`. -/
theorem eventually_abs_remainder_le (hf : IsKoopmanDarmois ν y)
    (hμ : IsModelPrior (naturalSpace ν y) m μ)
    (hθ₀ : θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y))
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |Real.log (∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂μ) -
        (n * supLogLikelihood ν y m Y - finrank ℝ m.direction / 2 * Real.log n)| ≤ C := by
  have hprob := hμ.isProbabilityMeasure
  have h₀ := intrinsicInterior_subset hθ₀
  set k := finrank ℝ m.direction with hk
  set M := μHE[k].restrict (m : Set (EuclideanSpace ℝ (Fin K))) with hM
  set A := supLogLikelihood ν y m Y with hA
  have hAeq : A = ⟪Y, θ₀⟫ - b ν y θ₀ := supLogLikelihood_eq h₀ hmax
  set U : EuclideanSpace ℝ (Fin K) → ℝ := fun θ ↦ Real.exp (⟪Y, θ⟫ - b ν y θ) with hU
  have hUpow : ∀ (n : ℕ) θ, U θ ^ n = Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) := fun n θ ↦ by
    rw [hU, ← Real.exp_natCast_mul, mul_comm]
  have hUm : Measurable U := Real.measurable_exp.comp (measurable_logLikelihood hf Y)
  have hU0 : ∀ᵐ θ ∂μ, 0 ≤ U θ := Eventually.of_forall fun θ ↦ (Real.exp_pos _).le
  have hUB := ae_exp_le hf hμ hmax
  have hUi := integrable_exp_mul hf hμ hmax
  obtain ⟨ρ, l₁, l₂, hρ, hρA, hl₁, hl₂, h3⟩ := lemma3 hf hθ₀ hmax
  obtain ⟨c, hρc, hcA⟩ := exists_between hρA
  obtain ⟨δ₁, hδ₁, hball⟩ := exists_ball_lt_exp hf hθ₀ hmax (c := c) (by rw [← hAeq]; exact hcA)
  obtain ⟨c₀, hc₀, δ₂, hδ₂, hin, hlow⟩ := hμ.exists_smul_le hf hθ₀
  obtain ⟨C₀, hC₀, hupp⟩ := hμ.exists_le_smul hf
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hlow' := hlow δ (min_le_right _ _)
  have haeM : ∀ᵐ θ ∂M.restrict (Metric.ball θ₀ δ), θ ∈ (m : Set _) ∩ naturalSpace ν y ∧
      ‖θ - θ₀‖ < δ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae (ae_restrict_mem (measurableSet_model m))] with θ h1 h2
    have h1' : ‖θ - θ₀‖ < δ := by simpa [dist_eq_norm] using h1
    exact ⟨⟨h2, hin θ h2 (h1'.trans_le (min_le_right _ _))⟩, h1'⟩
  have hcU : 0 < μ.real {θ | c < U θ} := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    have h1 : M.restrict (Metric.ball θ₀ δ) {θ | c < U θ} = M (Metric.ball θ₀ δ) := by
      rw [← Measure.restrict_apply_univ (Metric.ball θ₀ δ)]
      refine measure_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [haeM] with θ hθ
      exact iff_of_true (hball θ hθ.1 (hθ.2.trans_le (min_le_left _ _))) trivial
    refine lt_of_lt_of_le ?_ (hlow' _)
    rw [smul_apply, h1, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_pos (by exact_mod_cast hc₀.ne') (restrict_model_ball_pos h₀.1 hδ).ne'
  -- the upper bound: by Lemma 2 only the part where `U > ρ` counts
  have h2 := lemma2_indicator hUm.aestronglyMeasurable hU0 hUB hρ hρc hcU
  have hup : ∀ᶠ n : ℕ in atTop, Real.log (∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂μ) ≤
      n * A - k / 2 * Real.log n + (k / 2 * Real.log (Real.pi / l₂) + Real.log C₀ + 1) := by
    filter_upwards [h2.eventually_lt_const one_pos, eventually_gt_atTop 0] with n hn hn0
    simp_rw [hUpow] at hn
    set W : EuclideanSpace ℝ (Fin K) → ℝ := fun θ ↦ if ρ < U θ then U θ else 0 with hW
    have hWle : ∀ᵐ θ ∂μ, W θ ^ n ≤ Real.exp ((A - l₂ * ‖θ - θ₀‖ ^ 2) * n) := by
      filter_upwards [hμ.ae_mem hf] with θ hθ
      by_cases hUρ : ρ < U θ
      · simp only [hW, hUρ, ite_true]
        rw [hUpow]
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))
        rcases eq_or_ne θ θ₀ with heq | hne
        · simp [heq, hAeq]
        · exact (h3 θ hθ hUρ hne).2.le
      · simp only [hW, hUρ, ite_false, zero_pow hn0.ne']
        exact (Real.exp_pos _).le
    have hGi := integrable_exp_quadratic h₀.1 A hl₂ hn0
    have hGi' : Integrable (fun θ ↦ Real.exp ((A - l₂ * ‖θ - θ₀‖ ^ 2) * n)) (C₀ • M) :=
      hGi.smul_measure_nnreal
    have hWpos : 0 < ∫ θ, W θ ^ n ∂μ := by
      have hWm : Measurable W := Measurable.ite (measurableSet_lt measurable_const hUm) hUm
        measurable_const
      have hW0 : ∀ᵐ θ ∂μ, 0 ≤ W θ := Eventually.of_forall fun θ ↦ by
        simp only [hW]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
      have hWB : ∀ᵐ θ ∂μ, W θ ≤ Real.exp (⟪Y, θ₀⟫ - b ν y θ₀) := by
        filter_upwards [hUB] with θ hθ
        simp only [hW]; split_ifs <;> [exact hθ; exact (Real.exp_pos _).le]
      have hc0 : 0 < c := hρ.trans hρc
      refine lt_of_lt_of_le ?_
        (pow_mul_measureReal_le_integral_pow hWm.aestronglyMeasurable hW0 hWB hc0.le n)
      have : {θ | c < W θ} = {θ | c < U θ} := by
        ext θ
        simp only [hW, Set.mem_ofPred_eq]
        by_cases hUρ : ρ < U θ
        · simp [hUρ]
        · simp only [hUρ, ite_false]
          exact ⟨fun h ↦ absurd h (not_lt.2 hc0.le), fun h ↦ absurd (hρc.trans h) hUρ⟩
      rw [this]
      positivity
    have hWG : ∫ θ, W θ ^ n ∂μ ≤ C₀ * ∫ θ, Real.exp ((A - l₂ * ‖θ - θ₀‖ ^ 2) * n) ∂M := by
      calc ∫ θ, W θ ^ n ∂μ ≤ ∫ θ, Real.exp ((A - l₂ * ‖θ - θ₀‖ ^ 2) * n) ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun θ ↦ by
              simp only [hW]; split_ifs <;> positivity) (hGi'.mono_measure hupp) hWle
        _ ≤ ∫ θ, Real.exp ((A - l₂ * ‖θ - θ₀‖ ^ 2) * n) ∂(C₀ • M) :=
            integral_mono_measure hupp (Eventually.of_forall fun θ ↦ (Real.exp_pos _).le) hGi'
        _ = _ := by rw [integral_smul_nnreal_measure]; rfl
    have h1 := (lemma1 h₀.1 one_pos A hl₂ hn0).2.2
    simp only [one_mul, Real.log_one, add_zero] at h1
    have hC₀' : (0 : ℝ) < C₀ := hC₀
    have hG0 : 0 < ∫ θ, Real.exp ((A - l₂ * ‖θ - θ₀‖ ^ 2) * n) ∂M := by
      have hM0 : NeZero M := ⟨fun h0 ↦ (restrict_model_ball_pos h₀.1 hδ).ne' (by
        rw [← hk, ← hM, h0]; rfl)⟩
      exact integral_exp_pos hGi
    have h4 := Real.log_le_log hWpos hWG
    rw [Real.log_mul hC₀'.ne' hG0.ne', h1] at h4
    linarith
  -- the lower bound: in a neighborhood of `θ₀`, `U` exceeds the Gaussian density of Lemma 3
  have hlo : ∀ᶠ n : ℕ in atTop, n * A - k / 2 * Real.log n +
      (k / 2 * Real.log (Real.pi / l₁) + Real.log c₀ - 1) ≤
      Real.log (∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂μ) := by
    filter_upwards [(tendsto_log_integral_ball h₀.1 A hl₁ hδ).eventually_lt_const one_pos,
      eventually_gt_atTop 0] with n hn hn0
    have h1 := (lemma1 h₀.1 one_pos A hl₁ hn0).2.2
    simp only [one_mul, Real.log_one, add_zero] at h1
    rw [h1] at hn
    have hGi := (integrable_exp_quadratic h₀.1 A hl₁ hn0).restrict (s := Metric.ball θ₀ δ)
    have hMb : NeZero (M.restrict (Metric.ball θ₀ δ)) :=
      ⟨fun h0 ↦ (restrict_model_ball_pos h₀.1 hδ).ne' (Measure.restrict_eq_zero.1 h0)⟩
    have hG0 : 0 < ∫ θ in Metric.ball θ₀ δ, Real.exp ((A - l₁ * ‖θ - θ₀‖ ^ 2) * n) ∂M :=
      integral_exp_pos hGi
    have hc₀' : (0 : ℝ) < c₀ := hc₀
    have hle : c₀ * ∫ θ in Metric.ball θ₀ δ, Real.exp ((A - l₁ * ‖θ - θ₀‖ ^ 2) * n) ∂M ≤
        ∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂μ := by
      calc c₀ * ∫ θ in Metric.ball θ₀ δ, Real.exp ((A - l₁ * ‖θ - θ₀‖ ^ 2) * n) ∂M
          = ∫ θ, Real.exp ((A - l₁ * ‖θ - θ₀‖ ^ 2) * n) ∂(c₀ • M.restrict (Metric.ball θ₀ δ)) := by
            rw [integral_smul_nnreal_measure]; rfl
        _ ≤ ∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂(c₀ • M.restrict (Metric.ball θ₀ δ)) := by
            refine integral_mono_ae hGi.smul_measure_nnreal ((hUi n).mono_measure hlow') ?_
            refine Measure.ae_smul_measure ?_ c₀
            filter_upwards [haeM] with θ hθ
            refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))
            rcases eq_or_ne θ θ₀ with heq | hne
            · simp [heq, hAeq]
            · exact (h3 θ hθ.1 (hρc.trans (hball θ hθ.1 (hθ.2.trans_le (min_le_left _ _)))) hne).1.le
        _ ≤ _ := integral_mono_measure hlow'
            (Eventually.of_forall fun θ ↦ (Real.exp_pos _).le) (hUi n)
    have h4 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul hc₀'.ne' hG0.ne'] at h4
    linarith
  refine ⟨max (k / 2 * Real.log (Real.pi / l₂) + Real.log C₀ + 1)
    (-(k / 2 * Real.log (Real.pi / l₁) + Real.log c₀ - 1)), ?_⟩
  filter_upwards [hup, hlo] with n h5 h6
  rw [abs_le]
  constructor
  · have := le_max_right (k / 2 * Real.log (Real.pi / l₂) + Real.log C₀ + 1)
      (-(k / 2 * Real.log (Real.pi / l₁) + Real.log c₀ - 1))
    linarith
  · have := le_max_left (k / 2 * Real.log (Real.pi / l₂) + Real.log C₀ + 1)
      (-(k / 2 * Real.log (Real.pi / l₁) + Real.log c₀ - 1))
    linarith

/-- **Proposition** (`prop:main`). `S(Y, n, j) = n sup (Y · θ - b(θ)) - ½ kⱼ log n + R`, where the
remainder `R` is bounded in `n`, for each `Y` for which the supremum over the model `mⱼ ∩ Θ` is
attained at a point of its relative interior. -/
theorem proposition (hf : IsKoopmanDarmois ν y) (hμ : IsModelPrior (naturalSpace ν y) m μ) {α : ℝ}
    (hα : 0 < α) (hθ₀ : θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y))
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      |S ν y m α μ Y n -
        (n * supLogLikelihood ν y m Y - finrank ℝ m.direction / 2 * Real.log n)| ≤ C := by
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨C, hC⟩ := eventually_abs_remainder_le hf hμ hθ₀ hmax
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  set R : ℕ → ℝ := fun n ↦ S ν y m α μ Y n -
    (n * supLogLikelihood ν y m Y - finrank ℝ m.direction / 2 * Real.log n) with hR
  have hbig : ∀ n, N ≤ n → |R n| ≤ C + |Real.log α| := fun n hn ↦ by
    have h1 := hN n hn
    have hpos : 0 < ∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂μ :=
      integral_exp_pos (integrable_exp_mul hf hμ hmax n)
    simp only [hR]
    rw [S_eq hf hμ, Real.log_mul hα.ne' hpos.ne']
    calc _ = |(Real.log (∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂μ) -
          (n * supLogLikelihood ν y m Y - finrank ℝ m.direction / 2 * Real.log n)) +
            Real.log α| := congrArg abs (by ring)
      _ ≤ _ := (abs_add_le _ _).trans (by gcongr)
  refine ⟨C + |Real.log α| + ∑ n ∈ Finset.range N, |R n|, fun n _ ↦ ?_⟩
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, |R n| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases le_or_gt N n with hn | hn
  · exact (hbig n hn).trans (by linarith)
  · have h1 := Finset.single_le_sum (f := fun n ↦ |R n|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 hn)
    have h2 : 0 ≤ C + |Real.log α| := (abs_nonneg _).trans (hbig N le_rfl)
    exact h1.trans (by linarith)

/-- (`s1:prior-free`) **The terms of the expansion do not depend on the a priori distribution**: for
fixed `Y`, two a priori distributions on the same model give values of `S` that differ by a bounded
amount. -/
theorem S_sub_S_bounded (hf : IsKoopmanDarmois ν y) (hμ : IsModelPrior (naturalSpace ν y) m μ)
    {μ' : Measure (EuclideanSpace ℝ (Fin K))} (hμ' : IsModelPrior (naturalSpace ν y) m μ') {α α' : ℝ}
    (hα : 0 < α) (hα' : 0 < α') (hθ₀ : θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y))
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → |S ν y m α μ Y n - S ν y m α' μ' Y n| ≤ C := by
  obtain ⟨C, hC⟩ := proposition hf hμ hα hθ₀ hmax
  obtain ⟨C', hC'⟩ := proposition hf hμ' hα' hθ₀ hmax
  refine ⟨C + C', fun n hn ↦ ?_⟩
  have h1 := abs_le.1 (hC n hn)
  have h2 := abs_le.1 (hC' n hn)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Schwarz1978
