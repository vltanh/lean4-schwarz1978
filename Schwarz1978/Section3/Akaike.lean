module

public import Schwarz1978.Section3.LargeSample

/-!
# Akaike's criterion is not asymptotically optimal (Section 3, p. 463)

When a model `i` contains the true model `l`, the maximum of the log-likelihood over `i` exceeds the
one over `l` by more than any given constant with a probability that stays away from zero. The
penalties of Akaike's criterion for the two models differ by the constant `kᵢ - kₗ`, so that the
criterion fails to choose the true model with a probability that stays away from zero.

## Main results

* `liminf_measure_ne_pos`: the probability of a wrong choice stays away from zero.
* `exists_measurable_choice`: a measurable rule that maximizes the criterion exists.
* `akaike_asymptotically_optimal_iff`: Akaike's criterion is asymptotically optimal if and only if
  no model contains another one. -/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology Module ExponentialFamily ProbabilityTheory AffineSubspace
open scoped RealInnerProductSpace ENNReal NNReal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {K : ℕ} {ν : Measure 𝓧}
  {y : 𝓧 → EuclideanSpace ℝ (Fin K)} {θ : EuclideanSpace ℝ (Fin K)}

/-! ### The larger model wins with a positive probability -/

/-- The elementary bound `t / √n - l t² ≤ 1 / (4 l n)`. -/
theorem div_sqrt_sub_le {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    n * ((√n)⁻¹ * t - l * t ^ 2) ≤ 1 / (4 * l) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := mul_sub_mul_sq_le hl (√n)⁻¹ t
  rw [inv_pow, Real.sq_sqrt hn'.le] at h
  calc n * ((√n)⁻¹ * t - l * t ^ 2) ≤ n * ((n : ℝ)⁻¹ / (4 * l)) := by gcongr
    _ = 1 / (4 * l) := by field_simp

/-- If the model `i` contains the true model `l` and has a larger dimension, there is a nonempty
open set such that Akaike's criterion prefers `i` to `l` when the normalized sum lies in it. -/
theorem exists_isOpen_criterion_lt (hf : IsKoopmanDarmois ν y)
    {l i : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} (hle : l < i)
    (hθ : θ ∈ intrinsicInterior ℝ (naturalSpace ν y)) (hl : θ ∈ l)
    (hi : i.direction ≤ dir ν y) :
    ∃ G : Set (dir ν y), IsOpen G ∧ G.Nonempty ∧ ∀ᶠ n in atTop, ∀ x : Fin n → 𝓧,
      normalizedSum (law ν y θ) (proj ν y) n x ∈ G →
        criterion ν y 1 l x < criterion ν y 1 i x := by
  obtain ⟨l₁, hl₁, l₂, hl₂, r, hr, hmem, hexp⟩ := exists_expansion hf hθ
  have hΘ := intrinsicInterior_subset hθ
  -- a direction of the larger model orthogonal to the true one
  obtain ⟨u, hui, hul⟩ := IsConcreteLE.exists_of_lt (direction_lt_of_nonempty hle ⟨θ, hl⟩)
  set v₀ := u - l.direction.starProjection u with hv₀
  have hv₀i : v₀ ∈ i.direction := i.direction.sub_mem hui
    (direction_le hle.le (l.direction.starProjection_apply_mem u))
  have hv₀l : ∀ w ∈ l.direction, ⟪v₀, w⟫ = 0 := fun w hw ↦
    l.direction.starProjection_inner_eq_zero u w hw
  have hv₀0 : v₀ ≠ 0 := fun h ↦ hul (by
    rw [sub_eq_zero.1 h]; exact l.direction.starProjection_apply_mem u)
  set v : dir ν y := ⟨v₀, hi hv₀i⟩ with hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 fun h ↦ hv₀0 (congrArg Subtype.val h)
  -- a multiple of the direction for which the gain exceeds the difference of the penalties
  set k : ℝ := (finrank ℝ i.direction : ℝ) - finrank ℝ l.direction with hk
  obtain ⟨s, hs, hgain⟩ : ∃ s : ℝ, 0 < s ∧
      1 / (4 * l₂) + k < s * (2 * l₁ * s * ‖v‖ ^ 2 - ‖v‖) - l₁ * s ^ 2 * ‖v‖ ^ 2 := by
    have h1 : Tendsto (fun s : ℝ ↦ s * (l₁ * ‖v‖ ^ 2 * s - ‖v‖)) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _
        (tendsto_id.const_mul_atTop (by positivity)))
    obtain ⟨s, h2, h3⟩ := ((h1.eventually_gt_atTop (1 / (4 * l₂) + k)).and
      (eventually_gt_atTop 0)).exists
    refine ⟨s, h3, h2.trans_le (le_of_eq ?_)⟩
    ring
  refine ⟨Metric.ball ((2 * l₁ * s) • v) 1, Metric.isOpen_ball,
    ⟨_, Metric.mem_ball_self one_pos⟩, ?_⟩
  have h1 : Tendsto (fun n : ℕ ↦ √n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, h1.eventually_ge_atTop (s * ‖v‖ / r),
    h1.eventually_ge_atTop (1 / (l₂ * r))] with n hn hn1 hn2 x hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsq2 : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt hn'.le
  rw [normalizedSum_eq ν y θ hn, Metric.mem_ball, dist_eq_norm] at hx
  set W := score ν y θ x with hW
  set A := ⟪average y x, θ⟫ - b ν y θ with hA
  set e := √(n : ℝ) • W - (2 * l₁ * s) • v with he
  have hWe : ∀ h : dir ν y, ⟪W, h⟫ = (√(n : ℝ))⁻¹ * (2 * l₁ * s * ⟪v, h⟫ + ⟪e, h⟫) := fun h ↦ by
    have : √(n : ℝ) • W = (2 * l₁ * s) • v + e := by rw [he]; abel
    have h2 : W = (√(n : ℝ))⁻¹ • ((2 * l₁ * s) • v + e) := by
      rw [← this, inv_smul_smul₀ hsq.ne']
    rw [h2, real_inner_smul_left, inner_add_left, real_inner_smul_left]
  -- the supremum over the true model
  have hupper : ∀ θ' ∈ (l : Set _) ∩ naturalSpace ν y,
      ⟪average y x, θ'⟫ - b ν y θ' ≤ A + (1 / (4 * l₂)) / n := by
    rintro θ' ⟨hl', hΘ'⟩
    obtain ⟨h, rfl⟩ := exists_eq_add hΘ hΘ'
    have hdir : (h : EuclideanSpace ℝ (Fin K)) ∈ l.direction :=
      (add_mem_iff_mem_direction hl).1 hl'
    have h0 : ⟪v, h⟫ = 0 := hv₀l h hdir
    have h2 : ⟪W, h⟫ ≤ (√(n : ℝ))⁻¹ * ‖h‖ := by
      rw [hWe, h0, mul_zero, zero_add]
      gcongr
      calc ⟪e, h⟫ ≤ ‖e‖ * ‖h‖ := real_inner_le_norm _ _
        _ ≤ 1 * ‖h‖ := by gcongr
        _ = ‖h‖ := one_mul _
    rcases le_total ‖h‖ r with hr' | hr'
    · have h3 := ((hexp n x).1 h hr').2
      have h4 := div_sqrt_sub_le hl₂ hn ‖h‖
      have h5 : (√(n : ℝ))⁻¹ * ‖h‖ - l₂ * ‖h‖ ^ 2 ≤ (1 / (4 * l₂)) / n := by
        rw [le_div_iff₀ hn', mul_comm]; exact h4
      linarith
    · have h3 := (hexp n x).2 h hΘ' hr'
      have h4 : (√(n : ℝ))⁻¹ ≤ l₂ * r := by
        rw [inv_le_comm₀ hsq (by positivity), ← one_div]; exact hn2
      have h5 : (√(n : ℝ))⁻¹ * ‖h‖ ≤ l₂ * r * ‖h‖ := by gcongr
      have h6 : 0 ≤ (1 / (4 * l₂)) / (n : ℝ) := by positivity
      linarith
  -- a parameter of the larger model
  set h₁ : dir ν y := (s * (√(n : ℝ))⁻¹) • v with hh₁
  have hnorm : ‖h₁‖ = s * (√(n : ℝ))⁻¹ * ‖v‖ := by
    rw [hh₁, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hh₁r : ‖h₁‖ ≤ r := by
    rw [hnorm, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hsq, mul_comm r]
    rwa [div_le_iff₀ hr] at hn1
  have hin : θ + (h₁ : EuclideanSpace ℝ (Fin K)) ∈ (i : Set _) ∩ naturalSpace ν y :=
    ⟨(add_mem_iff_mem_direction (hle.le hl)).2 (i.direction.smul_mem _ hv₀i), hmem h₁ hh₁r⟩
  have hlower : n * A + (s * (2 * l₁ * s * ‖v‖ ^ 2 - ‖v‖) - l₁ * s ^ 2 * ‖v‖ ^ 2) ≤
      n * (⟪average y x, θ + h₁⟫ - b ν y (θ + h₁)) := by
    have h3 := ((hexp n x).1 h₁ hh₁r).1
    have h4 : -‖v‖ ≤ ⟪e, v⟫ := by
      have h5 : |⟪e, v⟫| ≤ 1 * ‖v‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
      linarith [(abs_le.1 h5).1]
    have h6 : ⟪W, h₁⟫ = s * (n : ℝ)⁻¹ * (2 * l₁ * s * ‖v‖ ^ 2 + ⟪e, v⟫) := by
      rw [hh₁, real_inner_smul_right, hWe, real_inner_self_eq_norm_sq]
      have : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hn'.le]
      rw [← this]; ring
    have h7 : l₁ * ‖h₁‖ ^ 2 = (n : ℝ)⁻¹ * (l₁ * s ^ 2 * ‖v‖ ^ 2) := by
      rw [hnorm, mul_pow, mul_pow, inv_pow, hsq2]; ring
    calc n * A + (s * (2 * l₁ * s * ‖v‖ ^ 2 - ‖v‖) - l₁ * s ^ 2 * ‖v‖ ^ 2)
        ≤ n * A + (s * (2 * l₁ * s * ‖v‖ ^ 2 + ⟪e, v⟫) - l₁ * s ^ 2 * ‖v‖ ^ 2) := by
          gcongr; linarith
      _ = n * (A + (⟪W, h₁⟫ - l₁ * ‖h₁‖ ^ 2)) := by
          rw [h6, h7]; field_simp
      _ ≤ _ := by gcongr
  refine (criterion_le hupper).trans_lt (lt_of_lt_of_le ?_ (le_criterion hin 1))
  rw [EReal.coe_lt_coe_iff]
  have h8 : n * (A + (1 / (4 * l₂)) / n) = n * A + 1 / (4 * l₂) := by field_simp
  rw [h8]
  linarith

/-- **The probability of a wrong choice stays away from zero** when a model contains the true one.
-/
theorem liminf_measure_ne_pos (hf : IsKoopmanDarmois ν y)
    (hθ : θ ∈ intrinsicInterior ℝ (naturalSpace ν y)) {J : Type*}
    {m : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {l i : J} (hle : m l < m i)
    (hl : θ ∈ m l) (hi : (m i).direction ≤ dir ν y) {δ : ∀ n : ℕ, (Fin n → 𝓧) → J}
    (hchoice : ∀ (n : ℕ) (x : Fin n → 𝓧) i,
      criterion ν y 1 (m i) x ≤ criterion ν y 1 (m (δ n x)) x) :
    0 < liminf (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ law ν y θ) {x | δ n x ≠ l}) atTop := by
  have := hf.neZero
  have := isProbabilityMeasure_law hf (intrinsicInterior_subset hθ)
  obtain ⟨G, hG, hGne, hev⟩ := exists_isOpen_criterion_lt hf hle hθ hl hi
  obtain ⟨h₀, r₀, hr₀, hball⟩ := mem_intrinsicInterior_iff_exists_ball.1 hθ
  obtain ⟨H, hsymm, hpos, hH⟩ := exists_covariance_restrict hf.aestronglyMeasurable hf.full
    (dir ν y) h₀ hr₀ hball
  rw [← law_eq_tilted hf h₀] at hH
  refine (exists_pos_eventually_le_normalizedSum (measurable_proj hf) (memLp_proj hf hθ) hsymm hpos
    hH hG hGne).trans_le (liminf_le_liminf ?_)
  filter_upwards [hev] with n hn
  refine measure_mono fun x hx heq ↦ ?_
  have h := hchoice n x i
  rw [heq] at h
  exact absurd (hn x hx) (not_lt.2 h)

/-! ### The least mean loss -/

/-- The maximum of the likelihood is a measurable function of the observations. -/
theorem measurable_maxLikelihood (hf : IsKoopmanDarmois ν y)
    (m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))) (n : ℕ) :
    Measurable fun x : Fin n → 𝓧 ↦ maxLikelihood ν y m x := by
  have h1 : LowerSemicontinuous fun Y : EuclideanSpace ℝ (Fin K) ↦
      ⨆ θ ∈ (m : Set _) ∩ naturalSpace ν y, ENNReal.ofReal (Real.exp ((⟪Y, θ⟫ - b ν y θ) * n)) := by
    refine lowerSemicontinuous_biSup fun θ _ ↦ Continuous.lowerSemicontinuous ?_
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have h2 : Measurable fun x : Fin n → 𝓧 ↦ average y x := by
    have h : Measurable fun x : Fin n → 𝓧 ↦ ∑ i, y (x i) :=
      Finset.measurable_sum _ fun i _ ↦ hf.measurable.comp (measurable_pi_apply i)
    exact h.const_smul (n : ℝ)⁻¹
  have h3 : (fun x : Fin n → 𝓧 ↦ maxLikelihood ν y m x) =
      (fun Y ↦ ⨆ θ ∈ (m : Set _) ∩ naturalSpace ν y,
        ENNReal.ofReal (Real.exp ((⟪Y, θ⟫ - b ν y θ) * n))) ∘ fun x ↦ average y x := by
    funext x
    simp only [maxLikelihood, prod_ofReal_f, Function.comp]
  rw [h3]
  exact h1.measurable.comp h2

theorem measurable_criterion (hf : IsKoopmanDarmois ν y) (c : ℝ)
    (m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))) (n : ℕ) :
    Measurable fun x : Fin n → 𝓧 ↦ criterion ν y c m x := by
  have h1 : Monotone fun t : EReal ↦ t - ((finrank ℝ m.direction * c : ℝ) : EReal) :=
    fun _ _ h ↦ EReal.sub_le_sub h le_rfl
  exact h1.measurable.comp (ENNReal.log_monotone.measurable.comp (measurable_maxLikelihood hf m n))

variable {J : Type*} [Fintype J] {m : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {α : J → ℝ≥0}
  {μ : J → Measure (EuclideanSpace ℝ (Fin K))} [MeasurableSpace J]
  {L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞}

/-- There is a measurable rule that maximizes the criterion. -/
theorem exists_measurable_choice [Nonempty J] (hf : IsKoopmanDarmois ν y)
    (m : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))) (c : ℝ) (n : ℕ) :
    ∃ δ : (Fin n → 𝓧) → J, Measurable δ ∧ ∀ x i,
      criterion ν y c (m i) x ≤ criterion ν y c (m (δ x)) x := by
  obtain ⟨δ, hδ, h⟩ := exists_measurable_argmin (R := fun j (x : Fin n → 𝓧) ↦
    -criterion ν y c (m j) x) fun j ↦ (measurable_criterion hf c (m j) n).neg
  exact ⟨δ, hδ, fun x i ↦ EReal.neg_le_neg_iff.1 (h x i)⟩

variable [MeasurableSingletonClass J]

/-- **The least mean loss tends to zero.** -/
theorem tendsto_iInf_risk [Nonempty J] (hf : IsKoopmanDarmois ν y) (hm : Function.Injective m)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j))
    (hint : ∀ j, ((m j : Set _) ∩ intrinsicInterior ℝ (naturalSpace ν y)).Nonempty)
    (hL : IsBoundedLoss L) :
    Tendsto (fun n : ℕ ↦ ⨅ (δ : (Fin n → 𝓧) → J) (_ : Measurable δ), risk ν y α μ L δ) atTop
      (𝓝 0) := by
  choose δ hδ hchoice using fun n : ℕ ↦
    exists_measurable_choice (𝓧 := 𝓧) hf m (1 / 2 * Real.log n) n
  have h := tendsto_risk (α := α) (c := fun n : ℕ ↦ 1 / 2 * Real.log n) hf hm hμ hint hL
    half_log_div (Or.inl ((Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))) hδ hchoice
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n ↦ zero_le)
    fun n ↦ iInf₂_le (δ n) (hδ n)

/-- (`s3:akaike`) **Akaike's criterion is not asymptotically optimal** when one of the models
contains another one. When no model contains another one, it is asymptotically optimal in the sense
of `IsAsymptoticallyOptimal`. As for Schwarz's procedure, every model is assumed to meet the
relative interior of `Θ`.

Departure from the paper: the paper infers the claim from its proposition and from the difference of
the penalties. For fixed `Y` the two criteria choose the same models for all large `n`
(`criteria_eventually_agree`), so that the proposition does not give the claim. The proof shows for
random observations, by the central limit theorem, that the probability of not choosing the true
model does not tend to zero when another model contains it. -/
theorem akaike_asymptotically_optimal_iff (hf : IsKoopmanDarmois ν y) (hm : Function.Injective m)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hα : ∀ j, 0 < α j)
    (hint : ∀ j, ((m j : Set _) ∩ intrinsicInterior ℝ (naturalSpace ν y)).Nonempty)
    (hL : IsBoundedLoss L) {δ : ∀ n : ℕ, (Fin n → 𝓧) → J} (hδ : ∀ n, Measurable (δ n))
    (hchoice : ∀ (n : ℕ) (x : Fin n → 𝓧) i,
      criterion ν y 1 (m i) x ≤ criterion ν y 1 (m (δ n x)) x) :
    IsAsymptoticallyOptimal ν y α μ L δ ↔ ∀ i j, m i ≤ m j → i = j := by
  constructor
  · intro hopt l i hle
    by_contra hne
    have hlt : m l < m i := lt_of_le_of_ne hle fun h ↦ hne (hm h)
    have : Nonempty J := ⟨l⟩
    obtain ⟨c, C, hc, hcC⟩ := hL.wrong
    -- the mean loss tends to zero
    have h1 : Tendsto (fun n ↦ risk ν y α μ L (δ n)) atTop (𝓝 0) := by
      have h := hopt.add (tendsto_iInf_risk (α := α) hf hm hμ hint hL)
      rw [add_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n ↦ zero_le)
        fun n ↦ le_tsub_add
    -- but the probability of a wrong choice does not
    have h2 : 0 < ∫⁻ θ, liminf (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ law ν y θ)
        {x | δ n x ≠ l}) atTop ∂(μ l) := by
      have := (hμ l).isProbabilityMeasure
      refine pos_iff_ne_zero.2 fun h0 ↦ ?_
      have hm : AEMeasurable (fun θ ↦ liminf (fun n : ℕ ↦
          (Measure.pi fun _ : Fin n ↦ law ν y θ) {x | δ n x ≠ l}) atTop) (μ l) :=
        AEMeasurable.liminf (f := fun n θ ↦
          (Measure.pi fun _ : Fin n ↦ law ν y θ) {x | δ n x ≠ l}) fun n ↦
          aemeasurable_pi_law hf (hμ l) (measurableSet_ne (hδ n) l)
      have hae := (lintegral_eq_zero_iff' hm).1 h0
      have hidir : (m i).direction ≤ dir ν y := by
        have h := (hμ i).affineSpan_eq hf
        rw [← h]
        exact direction_le (affineSpan_mono ℝ Set.inter_subset_right)
      obtain ⟨θ, h3, h4, h5⟩ := (hae.and ((ae_mem_intrinsicInterior hf (hμ l) (hint l)).and
        ((hμ l).ae_mem hf))).exists
      exact (liminf_measure_ne_pos hf h4 hlt h5.1 hidir hchoice).ne' h3
    have hαc : (α l : ℝ≥0∞) * c ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (hα l).ne') (by exact_mod_cast hc.ne')
    have h3 : Tendsto (fun n ↦ ∫⁻ θ, (Measure.pi fun _ : Fin n ↦ law ν y θ) {x | δ n x ≠ l} ∂(μ l))
        atTop (𝓝 0) := by
      have h4 := ENNReal.Tendsto.const_mul (a := ((α l : ℝ≥0∞) * c)⁻¹) h1
        (Or.inr (ENNReal.inv_ne_top.2 hαc))
      rw [mul_zero] at h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun n ↦ zero_le)
        fun n ↦ ?_
      rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hαc)
        (Or.inl (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)), mul_comm, mul_assoc]
      exact le_risk (fun j θ i h ↦ (hcC j θ i h).1) (hδ n) l
    have h4 := lintegral_liminf_le' (u := atTop) (μ := μ l) (f := fun n θ ↦
      (Measure.pi fun _ : Fin n ↦ law ν y θ) {x | δ n x ≠ l}) fun n ↦
      aemeasurable_pi_law hf (hμ l) (measurableSet_ne (hδ n) l)
    rw [h3.liminf_eq] at h4
    exact absurd h2 (not_lt.2 h4)
  · intro h
    have h1 := tendsto_risk (α := α) (c := fun _ ↦ 1) hf hm hμ hint hL
      tendsto_one_div_atTop_nhds_zero_nat (Or.inr h) hδ hchoice
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n ↦ zero_le)
      fun n ↦ tsub_le_self

end Schwarz1978
