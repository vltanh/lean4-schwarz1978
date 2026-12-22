module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Schwarz1978.Section3.Proposition

/-!
# The proposition needs its hypothesis (Section 3, pp. 462-463)

The paper states the proposition for every `Y`, and says that `Y · θ - b(θ)` "is easily seen to
attain its maximum". Two families of dimension one show that the remainder can be unbounded.

* For observations with two values and `Y` equal to one of them, the supremum is not attained. With
  the logistic density as the a priori density, `S(Y, n) = -log (n + 1)`, while the supremum is `0`.
* For the measure `x⁻⁴ dx` on `(1, ∞)` the natural parameter space is `(-∞, 0]`, and for `Y = 2` the
  maximum is attained at the boundary point `0`. With the a priori density `e^θ`, the value of
  `S(Y, n)` is at most `n A - log (n / 2 + 1)`.

## Main results

* `proposition_counterexample_not_attained`
* `proposition_counterexample_boundary`
-/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace ENNReal NNReal

/-! ### The one-dimensional parameter space -/

/-- The real number `t` as a point of the one-dimensional parameter space. -/
noncomputable def point (t : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t

theorem inner_eq (θ θ' : EuclideanSpace ℝ (Fin 1)) : ⟪θ, θ'⟫ = θ' 0 * θ 0 := by
  simp [PiLp.inner_apply]

theorem point_apply (t : ℝ) : point t 0 = t := by simp [point]

theorem measurable_point : Measurable point := by
  have h : Measurable fun (t : ℝ) (_ : Fin 1) ↦ t := Measurable.of_eval fun _ ↦ measurable_id
  have hp : point = MeasurableEquiv.toLp 2 (Fin 1 → ℝ) ∘ fun (t : ℝ) (_ : Fin 1) ↦ t := by
    funext t
    ext i
    rw [Subsingleton.elim i 0, point_apply]
    rfl
  rw [hp]
  exact (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp h

theorem measurePreserving_coord :
    MeasurePreserving fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0 :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

theorem finrank_direction_top :
    finrank ℝ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 1))).direction = 1 := by
  rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]

/-- A continuous positive bounded density on a set `Θ` of the line gives an a priori distribution as
in Section 2, for the model that is the whole line. -/
theorem isModelPrior_line {Θ : Set (EuclideanSpace ℝ (Fin 1))} {I : Set ℝ} (hI : MeasurableSet I)
    (hΘ : ∀ θ, θ ∈ Θ ↔ θ 0 ∈ I) {g : ℝ → ℝ} (hg : Continuous g) (hpos : ∀ t, 0 < g t) {C : ℝ}
    (hC : ∀ t ∈ I, g t ≤ C) (hint : IntegrableOn g I) (hone : ∫ t in I, g t = 1) :
    IsModelPrior Θ ⊤ ((volume.restrict Θ).withDensity fun θ ↦ ENNReal.ofReal (g (θ 0))) := by
  have hcoord : Continuous fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0 := by fun_prop
  have hΘ' : Θ = (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) ⁻¹' I := Set.ext hΘ
  have hgm : Measurable fun t ↦ ENNReal.ofReal (g t) := hg.measurable.ennreal_ofReal
  refine ⟨⟨?_⟩, fun θ ↦ ENNReal.ofReal (g (θ 0)), hgm.comp hcoord.measurable, ?_,
    ⟨C.toNNReal, fun θ hθ ↦ ?_⟩, fun θ _ ↦ ⟨(g (θ 0) / 2).toNNReal, ?_, ?_⟩⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hΘ',
      measurePreserving_coord.setLIntegral_comp_preimage hI hgm,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t ↦ (hpos t).le), hone,
      ENNReal.ofReal_one]
  · rw [finrank_direction_top, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      AffineSubspace.top_coe, Set.univ_inter]
  · exact ENNReal.ofReal_le_ofReal (hC _ ((hΘ θ).1 hθ.2))
  · rw [Real.toNNReal_pos]; exact half_pos (hpos _)
  · refine nhdsWithin_le_nhds ?_
    filter_upwards [(hg.comp hcoord).continuousAt.eventually_const_lt (half_lt_self (hpos (θ 0)))]
      with θ' hθ'
    exact ENNReal.ofReal_le_ofReal (le_of_lt hθ')

theorem integral_prior_line {Θ : Set (EuclideanSpace ℝ (Fin 1))} {I : Set ℝ}
    (hΘ : ∀ θ, θ ∈ Θ ↔ θ 0 ∈ I) {g : ℝ → ℝ} (hg : Continuous g) (hpos : ∀ t, 0 < g t)
    (φ : ℝ → ℝ) :
    ∫ θ, φ (θ 0) ∂((volume.restrict Θ).withDensity fun θ ↦ ENNReal.ofReal (g (θ 0))) =
      ∫ t in I, g t * φ t := by
  have hcoord : Continuous fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0 := by fun_prop
  have hΘ' : Θ = (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) ⁻¹' I := Set.ext hΘ
  have hemb : MeasurableEmbedding fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0 :=
    ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
      (MeasurableEquiv.funUnique (Fin 1) ℝ)).measurableEmbedding
  have hm : Measurable fun θ : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (g (θ 0)) :=
    (hg.measurable.comp hcoord.measurable).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun θ ↦ ENNReal.ofReal_lt_top), hΘ',
    ← measurePreserving_coord.setIntegral_preimage_emb hemb]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hpos _).le]

/-! ### The supremum is not attained -/

/-- The probability `e^t / (1 + e^t)`. -/
noncomputable def logistic (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

theorem logistic_pos (t : ℝ) : 0 < logistic t := by unfold logistic; positivity

theorem logistic_lt_one (t : ℝ) : logistic t < 1 := by
  unfold logistic
  rw [div_lt_one (by positivity)]
  linarith

theorem hasDerivAt_logistic (t : ℝ) :
    HasDerivAt logistic (logistic t * (1 - logistic t)) t := by
  have h1 : HasDerivAt (fun t ↦ 1 + Real.exp t) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_add 1
  have h2 := (Real.hasDerivAt_exp t).div h1 (by positivity)
  refine h2.congr_deriv ?_
  unfold logistic
  field_simp

theorem continuous_logistic : Continuous logistic :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_logistic t).continuousAt

theorem tendsto_logistic_atBot : Tendsto logistic atBot (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.div (Real.tendsto_exp_atBot.const_add 1) (by norm_num)
  simp only [add_zero, div_one] at h
  exact h

theorem tendsto_logistic_atTop : Tendsto logistic atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ ↦ (Real.exp (-t) + 1)⁻¹) atTop (𝓝 1) := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.add_const 1).inv₀ (by norm_num))
    simpa using this
  refine h.congr fun t ↦ ?_
  unfold logistic
  rw [Real.exp_neg]
  field_simp

theorem integrable_logistic_deriv : Integrable fun t ↦ logistic t * (1 - logistic t) := by
  have hcont : Continuous fun t ↦ logistic t * (1 - logistic t) :=
    continuous_logistic.mul (continuous_const.sub continuous_logistic)
  refine integrable_of_intervalIntegral_norm_bounded (l := atTop) (a := fun n : ℕ ↦ -(n : ℝ))
    (b := fun n : ℕ ↦ (n : ℝ)) 1 (fun n ↦ hcont.integrableOn_Ioc)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    (Eventually.of_forall fun n ↦ ?_)
  have h1 : ∀ t, ‖logistic t * (1 - logistic t)‖ = logistic t * (1 - logistic t) := fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (logistic_pos t) (sub_pos.2 (logistic_lt_one t)))]
  simp_rw [h1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_logistic t)
    (hcont.intervalIntegrable _ _)]
  linarith [logistic_pos (-(n : ℝ)), logistic_lt_one (n : ℝ)]

/-- `∫ p(t)ⁿ p'(t) dt = 1 / (n + 1)` for the logistic function `p`. -/
theorem integral_logistic_pow (n : ℕ) :
    ∫ t, logistic t * (1 - logistic t) * logistic t ^ n = 1 / (n + 1) := by
  have h1 : ∀ t, HasDerivAt (fun t ↦ logistic t ^ (n + 1) / (n + 1))
      (logistic t * (1 - logistic t) * logistic t ^ n) t := fun t ↦ by
    have := ((hasDerivAt_logistic t).pow (n + 1)).div_const ((n : ℝ) + 1)
    refine this.congr_deriv ?_
    push_cast
    field_simp
  have hint : Integrable fun t ↦ logistic t * (1 - logistic t) * logistic t ^ n := by
    refine integrable_logistic_deriv.mono' ((continuous_logistic.mul
      (continuous_const.sub continuous_logistic)).mul
        (continuous_logistic.pow n)).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have h2 := mul_pos (logistic_pos t) (sub_pos.2 (logistic_lt_one t))
    have h3 := pow_pos (logistic_pos t) n
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos h2 h3)]
    exact mul_le_of_le_one_right h2.le (pow_le_one₀ (logistic_pos t).le (logistic_lt_one t).le)
  rw [integral_of_hasDerivAt_of_tendsto h1 hint
    ((tendsto_logistic_atBot.pow (n + 1)).div_const _)
    ((tendsto_logistic_atTop.pow (n + 1)).div_const _)]
  simp

/-- The statistic of the family of two-valued observations. -/
noncomputable def coinStatistic (x : Bool) : EuclideanSpace ℝ (Fin 1) := point (if x then 1 else 0)

theorem coin_b (θ : EuclideanSpace ℝ (Fin 1)) :
    b Measure.count coinStatistic θ = Real.log (1 + Real.exp (θ 0)) := by
  rw [b, integral_fintype Integrable.of_finite]
  simp [inner_eq, coinStatistic, point_apply, measureReal_def, add_comm]

theorem coin_logLikelihood (θ : EuclideanSpace ℝ (Fin 1)) :
    ⟪coinStatistic true, θ⟫ - b Measure.count coinStatistic θ = Real.log (logistic (θ 0)) := by
  rw [coin_b, logistic, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, inner_eq,
    coinStatistic, point_apply]
  simp

theorem coin_naturalSpace : naturalSpace Measure.count coinStatistic = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ Integrable.of_finite

theorem coin_isKoopmanDarmois : IsKoopmanDarmois Measure.count coinStatistic := by
  refine ⟨Measure.count_ne_zero'' , measurable_of_finite _, fun v hv c h ↦ hv ?_⟩
  rw [Measure.ae_count_iff] at h
  have h1 := h true
  have h2 := h false
  simp only [inner_eq, coinStatistic, point_apply, ite_true, one_mul] at h1 h2
  simp only [Bool.false_eq_true, ite_false, zero_mul] at h2
  ext i
  rw [Subsingleton.elim i 0, h1, ← h2]
  simp

theorem coin_sup :
    supLogLikelihood Measure.count coinStatistic ⊤ (coinStatistic true) = 0 := by
  rw [supLogLikelihood, coin_naturalSpace, AffineSubspace.top_coe, Set.univ_inter]
  simp_rw [coin_logLikelihood]
  refine IsLUB.csSup_eq ⟨?_, fun B hB ↦ ?_⟩ ⟨_, 0, trivial, rfl⟩
  · rintro _ ⟨θ, -, rfl⟩
    exact Real.log_nonpos (logistic_pos _).le (logistic_lt_one _).le
  · have h1 : Tendsto (fun t ↦ Real.log (logistic t)) atTop (𝓝 0) := by
      simpa using tendsto_logistic_atTop.log one_ne_zero
    refine le_of_tendsto h1 (Eventually.of_forall fun t ↦ hB ⟨point t, trivial, ?_⟩)
    simp only [point_apply]

/-- `½ log n - log (a n + 1)` is unbounded below for `a > 0`. -/
theorem not_bounded_log {a : ℝ} (ha : 0 < a) {R : ℕ → ℝ}
    (hR : ∀ n : ℕ, 0 < n → R n ≤ 1 / 2 * Real.log n - Real.log (a * n + 1)) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 0 < n → |R n| ≤ C := by
  rintro ⟨C, hC⟩
  have h1 : Tendsto (fun n : ℕ ↦ 1 / 2 * Real.log n + Real.log a) atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)).atTop_add tendsto_const_nhds
  obtain ⟨n, hn, hn0⟩ := ((h1.eventually_gt_atTop C).and (eventually_gt_atTop 0)).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h2 : Real.log a + Real.log n ≤ Real.log (a * n + 1) := by
    rw [← Real.log_mul ha.ne' hn'.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have h3 := (abs_le.1 (hC n hn0)).1
  have h4 := hR n hn0
  linarith

/-- (`prop:main:not-attained`) **The proposition can fail if the supremum is not attained**: for a
family of two-valued observations and an a priori distribution as in Section 2, the remainder is
unbounded when all observations have the same value `x`, so that `Y = y(x)`. -/
theorem proposition_counterexample_not_attained :
    ∃ (ν : Measure Bool) (y : Bool → EuclideanSpace ℝ (Fin 1))
      (μ : Measure (EuclideanSpace ℝ (Fin 1))) (x : Bool),
      IsKoopmanDarmois ν y ∧ naturalSpace ν y = Set.univ ∧
      IsModelPrior (naturalSpace ν y) ⊤ μ ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
        |S ν y ⊤ 1 μ (y x) n - (n * supLogLikelihood ν y ⊤ (y x) - 1 / 2 * Real.log n)| ≤ C := by
  have hcont : Continuous fun t ↦ logistic t * (1 - logistic t) :=
    continuous_logistic.mul (continuous_const.sub continuous_logistic)
  have hpos : ∀ t, 0 < logistic t * (1 - logistic t) := fun t ↦
    mul_pos (logistic_pos t) (sub_pos.2 (logistic_lt_one t))
  have hΘ : ∀ θ, θ ∈ naturalSpace Measure.count coinStatistic ↔ θ 0 ∈ (Set.univ : Set ℝ) := by
    simp [coin_naturalSpace]
  have hprior := isModelPrior_line MeasurableSet.univ hΘ hcont hpos (C := 1)
    (fun t _ ↦ by nlinarith [logistic_pos t, logistic_lt_one t])
    integrable_logistic_deriv.integrableOn (by
      rw [Measure.restrict_univ]; simpa using integral_logistic_pow 0)
  refine ⟨Measure.count, coinStatistic, _, true, coin_isKoopmanDarmois, coin_naturalSpace, hprior,
    not_bounded_log one_pos fun n hn ↦ ?_⟩
  have hS : S Measure.count coinStatistic ⊤ 1
      ((volume.restrict (naturalSpace Measure.count coinStatistic)).withDensity fun θ ↦
        ENNReal.ofReal (logistic (θ 0) * (1 - logistic (θ 0)))) (coinStatistic true) n =
      -Real.log (n + 1) := by
    rw [S_eq_log coin_isKoopmanDarmois hprior, one_mul]
    have h1 : ∀ θ : EuclideanSpace ℝ (Fin 1), Real.exp ((⟪coinStatistic true, θ⟫ -
        b Measure.count coinStatistic θ) * n) = logistic (θ 0) ^ n := fun θ ↦ by
      rw [coin_logLikelihood, mul_comm, Real.exp_natCast_mul, Real.exp_log (logistic_pos _)]
    simp_rw [h1]
    rw [integral_prior_line hΘ hcont hpos fun t ↦ logistic t ^ n,
      Measure.restrict_univ, integral_logistic_pow, one_div, Real.log_inv]
  rw [hS, coin_sup, one_mul]
  linarith

/-! ### The maximum is attained at a boundary point -/

/-- The measure `x⁻⁴ dx` on `(1, ∞)`. -/
noncomputable def tailMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi 1)).withDensity fun x ↦ ENNReal.ofReal (x ^ (-4 : ℝ))

theorem integrable_tail_iff (g : ℝ → ℝ) :
    Integrable g tailMeasure ↔ IntegrableOn (fun x ↦ x ^ (-4 : ℝ) * g x) (Set.Ioi 1) := by
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ (-4 : ℝ)) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [tailMeasure, integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top), IntegrableOn]
  refine integrable_congr ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
  have : (0 : ℝ) < x := one_pos.trans hx
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem integral_tail (g : ℝ → ℝ) :
    ∫ x, g x ∂tailMeasure = ∫ x in Set.Ioi 1, x ^ (-4 : ℝ) * g x := by
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ (-4 : ℝ)) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [tailMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
  have : (0 : ℝ) < x := one_pos.trans hx
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem ae_tail : ∀ᵐ x ∂tailMeasure, 1 < x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem mem_tail_naturalSpace (θ : EuclideanSpace ℝ (Fin 1)) :
    θ ∈ naturalSpace tailMeasure point ↔ θ 0 ∈ Set.Iic (0 : ℝ) := by
  have h0 : IntegrableOn (fun x : ℝ ↦ x ^ (-4 : ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have hdef : θ ∈ naturalSpace tailMeasure point ↔
      Integrable (fun x ↦ Real.exp (x * θ 0)) tailMeasure := by
    simp only [naturalSpace, Set.mem_ofPred_eq, inner_eq, point_apply]
  rw [hdef, integrable_tail_iff, Set.mem_Iic]
  constructor
  · intro h
    by_contra hθ
    have ht : 0 < θ 0 := not_le.1 hθ
    -- `e^(tx) ≥ (tx)⁴ / 24`, so the integrand is at least a positive constant
    have hle : ∀ x ∈ Set.Ioi (1 : ℝ), θ 0 ^ 4 / 24 ≤ x ^ (-4 : ℝ) * Real.exp (x * θ 0) := by
      intro x hx
      have hx0 : (0 : ℝ) < x := one_pos.trans hx
      have h1 := Real.pow_div_factorial_le_exp (x * θ 0) (by positivity) 4
      have h2 : x ^ (-4 : ℝ) = (x ^ 4)⁻¹ := by
        rw [Real.rpow_neg hx0.le]; norm_cast
      rw [h2, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) h1
      norm_num [Nat.factorial]
      ring
    have h3 : IntegrableOn (fun _ : ℝ ↦ θ 0 ^ 4 / 24) (Set.Ioi 1) := by
      refine Integrable.mono' h aestronglyMeasurable_const
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hle x hx
    rw [integrableOn_const_iff] at h3
    simp [ht.ne'] at h3
  · intro ht
    refine Integrable.mono' h0 ((measurable_id.pow_const _).mul
      (Real.measurable_exp.comp (measurable_id.mul_const _))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
    have hx0 : (0 : ℝ) < x := one_pos.trans hx
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonneg_of_nonpos hx0.le ht))

theorem tail_integral_one : ∫ _x, (1 : ℝ) ∂tailMeasure = 1 / 3 := by
  rw [integral_tail]
  simp only [mul_one]
  rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

theorem tail_integral_id : ∫ x, x ∂tailMeasure = 1 / 2 := by
  rw [integral_tail]
  have : ∫ x in Set.Ioi (1 : ℝ), x ^ (-4 : ℝ) * x = ∫ x in Set.Ioi (1 : ℝ), x ^ (-3 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : (0 : ℝ) < x := one_pos.trans hx
    rw [← Real.rpow_add_one hx0.ne']
    norm_num
  rw [this, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

theorem tail_integrable_id : Integrable (fun x : ℝ ↦ x) tailMeasure := by
  refine Integrable.of_integral_ne_zero ?_
  rw [tail_integral_id]; norm_num

theorem tail_ne_zero : tailMeasure ≠ 0 := by
  intro h
  have := tail_integral_one
  rw [h] at this
  norm_num at this

instance isFiniteMeasure_tail : IsFiniteMeasure tailMeasure := by
  have h : Integrable (fun _ : ℝ ↦ (1 : ℝ)) tailMeasure :=
    Integrable.of_integral_ne_zero (by rw [tail_integral_one]; norm_num)
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h

theorem tail_isKoopmanDarmois : IsKoopmanDarmois tailMeasure point := by
  refine ⟨tail_ne_zero, measurable_point, fun v hv c h ↦ ?_⟩
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; rw [Subsingleton.elim i 0, h0]; simp)
  simp only [inner_eq, point_apply] at h
  -- the statistic would be almost surely equal to `c / v`, a null event
  have h1 : ∀ᵐ x ∂tailMeasure, x ∈ ({c / v 0} : Set ℝ) := h.mono fun x hx ↦ by
    rw [Set.mem_singleton_iff, eq_div_iff hv0]; exact hx
  have h2 : tailMeasure {c / v 0} = 0 :=
    (withDensity_absolutelyContinuous _ _) (measure_mono_null Set.inter_subset_left
      (Real.volume_singleton) |> fun h ↦ by
        rw [Measure.restrict_apply (measurableSet_singleton _)]; exact h)
  have h3 : tailMeasure Set.univ = 0 := by
    rw [← Set.union_compl_self ({c / v 0} : Set ℝ)]
    exact measure_union_null h2 (ae_iff.1 h1)
  exact tail_ne_zero (Measure.measure_univ_eq_zero.1 h3)

/-- `b(θ) ≥ b(0) + (3/2) θ`, since the mean of the statistic at `θ = 0` is `3/2`. -/
theorem tail_b_ge {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ naturalSpace tailMeasure point) :
    b tailMeasure point 0 + 3 / 2 * θ 0 ≤ b tailMeasure point θ := by
  have h0 : b tailMeasure point 0 = Real.log (1 / 3) := by
    rw [b, ← tail_integral_one]; simp
  have hint : Integrable (fun x ↦ Real.exp (x * θ 0)) tailMeasure := by
    simpa only [naturalSpace, Set.mem_ofPred_eq, inner_eq, point_apply] using hθ
  have hb : b tailMeasure point θ = Real.log (∫ x, Real.exp (x * θ 0) ∂tailMeasure) := by
    simp only [b, inner_eq, point_apply]
  -- the tangent of the exponential function at `(3/2) θ`
  have h1 : Real.exp (3 / 2 * θ 0) * (1 / 3) ≤ ∫ x, Real.exp (x * θ 0) ∂tailMeasure := by
    have h2 : ∀ x : ℝ, Real.exp (3 / 2 * θ 0) * ((1 - 3 / 2 * θ 0) + θ 0 * x) ≤
        Real.exp (x * θ 0) := fun x ↦ by
      have h3 := Real.add_one_le_exp (x * θ 0 - 3 / 2 * θ 0)
      calc Real.exp (3 / 2 * θ 0) * ((1 - 3 / 2 * θ 0) + θ 0 * x)
          ≤ Real.exp (3 / 2 * θ 0) * Real.exp (x * θ 0 - 3 / 2 * θ 0) := by
            gcongr; linarith
        _ = _ := by rw [← Real.exp_add]; ring_nf
    have h4 : ∫ x, Real.exp (3 / 2 * θ 0) * ((1 - 3 / 2 * θ 0) + θ 0 * x) ∂tailMeasure =
        Real.exp (3 / 2 * θ 0) * (1 / 3) := by
      have h5 : ∫ _x, (1 - 3 / 2 * θ 0) ∂tailMeasure = (1 - 3 / 2 * θ 0) * (1 / 3) := by
        rw [← tail_integral_one, ← integral_const_mul]; simp
      rw [integral_const_mul, integral_add (integrable_const _) (tail_integrable_id.const_mul _),
        integral_const_mul, tail_integral_id, h5]
      ring
    rw [← h4]
    exact integral_mono (((integrable_const _).add (tail_integrable_id.const_mul _)).const_mul _)
      hint h2
  rw [h0, hb]
  have h6 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h6
  linarith

/-- (`prop:main:boundary`) **The proposition can fail if the supremum is attained only at a
boundary point of `Θ`.** -/
theorem proposition_counterexample_boundary :
    ∃ (ν : Measure ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 1))
      (μ : Measure (EuclideanSpace ℝ (Fin 1))) (x : ℝ),
      IsKoopmanDarmois ν y ∧ IsModelPrior (naturalSpace ν y) ⊤ μ ∧
      (∃ θ₀ ∈ naturalSpace ν y,
        IsMaxOn (fun θ ↦ ⟪y x, θ⟫ - b ν y θ) (naturalSpace ν y) θ₀) ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
        |S ν y ⊤ 1 μ (y x) n - (n * supLogLikelihood ν y ⊤ (y x) - 1 / 2 * Real.log n)| ≤ C := by
  have hprior := isModelPrior_line measurableSet_Iic mem_tail_naturalSpace Real.continuous_exp
    Real.exp_pos (C := 1) (fun t ht ↦ Real.exp_le_one_iff.2 ht)
    (by simpa using integrableOn_exp_mul_Iic one_pos 0)
    (by simpa using integral_exp_mul_Iic one_pos 0)
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ naturalSpace tailMeasure point :=
    (mem_tail_naturalSpace 0).2 (by simp)
  have hle : ∀ θ ∈ naturalSpace tailMeasure point,
      ⟪point 2, θ⟫ - b tailMeasure point θ ≤ -b tailMeasure point 0 + 1 / 2 * θ 0 := fun θ hθ ↦ by
    have := tail_b_ge hθ
    rw [inner_eq, point_apply]
    linarith
  have hmax : IsMaxOn (fun θ ↦ ⟪point 2, θ⟫ - b tailMeasure point θ)
      (naturalSpace tailMeasure point) 0 := fun θ hθ ↦ by
    have h1 := hle θ hθ
    have h2 : θ 0 ≤ 0 := (mem_tail_naturalSpace θ).1 hθ
    simp only [Set.mem_ofPred_eq, inner_zero_right, zero_sub]
    linarith
  refine ⟨tailMeasure, point, _, 2, tail_isKoopmanDarmois, hprior, ⟨0, h0, hmax⟩,
    not_bounded_log (a := 1 / 2) (by norm_num) fun n hn ↦ ?_⟩
  set A := -b tailMeasure point 0 with hA
  have hsup : supLogLikelihood tailMeasure point ⊤ (point 2) = A := by
    have h0' : (0 : EuclideanSpace ℝ (Fin 1)) ∈
        ((⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 1))) : Set _) ∩
          naturalSpace tailMeasure point := ⟨trivial, h0⟩
    rw [supLogLikelihood_eq h0' (hmax.of_subset Set.inter_subset_right), inner_zero_right, zero_sub]
  have hprob := hprior.isProbabilityMeasure
  have hS : S tailMeasure point ⊤ 1
      ((volume.restrict (naturalSpace tailMeasure point)).withDensity fun θ ↦
        ENNReal.ofReal (Real.exp (θ 0))) (point 2) n ≤ n * A - Real.log (1 / 2 * n + 1) := by
    rw [S_eq_log tail_isKoopmanDarmois hprior, one_mul]
    have hmax' := hmax.of_subset (s := ((⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 1))) : Set _) ∩
      naturalSpace tailMeasure point) Set.inter_subset_right
    have hi := integrable_exp_mul tail_isKoopmanDarmois hprior hmax' n
    have hn2 : (0 : ℝ) < 1 / 2 * n + 1 := by positivity
    have hint : ∫ θ : EuclideanSpace ℝ (Fin 1), Real.exp (n * A) * Real.exp (1 / 2 * n * θ 0)
        ∂((volume.restrict (naturalSpace tailMeasure point)).withDensity
          fun θ ↦ ENNReal.ofReal (Real.exp (θ 0))) = Real.exp (n * A) * (1 / (1 / 2 * n + 1)) := by
      rw [integral_const_mul, integral_prior_line mem_tail_naturalSpace
        Real.continuous_exp Real.exp_pos fun t ↦ Real.exp (1 / 2 * n * t)]
      have h3 : ∀ t : ℝ, Real.exp t * Real.exp (1 / 2 * n * t) = Real.exp ((1 / 2 * n + 1) * t) :=
        fun t ↦ by rw [← Real.exp_add]; ring_nf
      simp_rw [h3]
      rw [integral_exp_mul_Iic hn2]
      simp
    have hle' : ∫ θ, Real.exp ((⟪point 2, θ⟫ - b tailMeasure point θ) * n)
        ∂((volume.restrict (naturalSpace tailMeasure point)).withDensity
          fun θ ↦ ENNReal.ofReal (Real.exp (θ 0))) ≤ Real.exp (n * A) * (1 / (1 / 2 * n + 1)) := by
      rw [← hint]
      refine integral_mono_ae hi (Integrable.of_integral_ne_zero ?_) ?_
      · rw [hint]; positivity
      · refine (hprior.ae_mem tail_isKoopmanDarmois).mono fun θ hθ ↦ ?_
        simp only
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h4 := mul_le_mul_of_nonneg_right (hle θ hθ.2) (Nat.cast_nonneg n)
        linarith
    refine (Real.log_le_log (integral_exp_pos hi) hle').trans (le_of_eq ?_)
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, one_div, Real.log_inv]
    ring
  rw [hsup]
  linarith

end Schwarz1978
