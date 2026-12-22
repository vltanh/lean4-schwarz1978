module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Schwarz1978.Basic.Probability.ExponentialFamily.Basic

/-!
# Exponential families: when the likelihood attains its maximum

For a vector `Y`, the function `θ ↦ ⟪Y, θ⟫ - b θ` on the natural parameter space is, up to the factor
`n`, the log-likelihood of `n` observations whose statistic has the average `Y`. It attains its maximum
if and only if no nonzero vector `v` satisfies `⟪v, T x⟫ ≤ ⟪v, Y⟫` for almost all `x`: the point `Y`
lies on no supporting hyperplane of the distribution of the statistic, and not beyond one.

The sufficiency needs no assumption on the family. The proof minimizes the lower semicontinuous
function `θ ↦ ∫ exp ⟪θ, T x - Y⟫ dν(x)`, with values in `[0, ∞]`: along a sequence of parameters that
tends to infinity without increasing it, a limit direction `v` would have `⟪v, T x⟫ ≤ ⟪v, Y⟫` almost
everywhere.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace ExponentialFamily

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure 𝓧} {T : 𝓧 → E} {Y θ θ₀ θ₁ : E}

/-- The reciprocal of the likelihood per observation, `∫ exp ⟪θ, T x - Y⟫ dν(x)`, as an extended
number. -/
noncomputable def invLikelihood (ν : Measure 𝓧) (T : 𝓧 → E) (Y θ : E) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (exp ⟪θ, T x - Y⟫) ∂ν

theorem invLikelihood_eq (hθ : θ ∈ naturalParameterSpace ν T) [NeZero ν] :
    invLikelihood ν T Y θ = ENNReal.ofReal (exp (-(⟪Y, θ⟫ - logPartition ν T θ))) := by
  have h : ∀ x, exp ⟪θ, T x - Y⟫ = exp (-⟪Y, θ⟫) * exp ⟪θ, T x⟫ := fun x ↦ by
    rw [← exp_add, inner_sub_right, real_inner_comm θ Y]; ring_nf
  rw [invLikelihood]
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal (hθ.const_mul _)
    (Eventually.of_forall fun x ↦ by positivity), integral_const_mul, neg_sub, exp_sub,
    exp_logPartition hθ, exp_neg, div_eq_inv_mul]

theorem invLikelihood_lt_top_iff (hT : AEStronglyMeasurable T ν) :
    invLikelihood ν T Y θ < ∞ ↔ θ ∈ naturalParameterSpace ν T := by
  have h : ∀ x, exp ⟪θ, T x⟫ = exp ⟪Y, θ⟫ * exp ⟪θ, T x - Y⟫ := fun x ↦ by
    rw [← exp_add, inner_sub_right, real_inner_comm θ Y]; ring_nf
  have hm : AEStronglyMeasurable (fun x ↦ exp ⟪θ, T x - Y⟫) ν :=
    continuous_exp.comp_aestronglyMeasurable (hT.sub aestronglyMeasurable_const).const_inner
  rw [mem_naturalParameterSpace]
  simp_rw [h]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.2 (exp_pos _).ne')]
  constructor
  · intro hlt
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ (exp_pos _).le)]
    exact hlt
  · intro hint
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ (exp_pos _).le)).1 hint.2

/-- The reciprocal of the likelihood is lower semicontinuous, by Fatou's lemma. -/
theorem lowerSemicontinuous_invLikelihood (hT : AEStronglyMeasurable T ν) :
    LowerSemicontinuous (invLikelihood ν T Y) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro θ
  have hm : ∀ θ : E, AEMeasurable (fun x ↦ ENNReal.ofReal (exp ⟪θ, T x - Y⟫)) ν := fun θ ↦
    (continuous_exp.comp_aestronglyMeasurable
      (hT.sub aestronglyMeasurable_const).const_inner).aemeasurable.ennreal_ofReal
  refine le_trans (le_of_eq ?_) (lintegral_liminf_le' hm)
  refine lintegral_congr fun x ↦ ?_
  have hcont : Continuous fun θ : E ↦ ENNReal.ofReal (exp ⟪θ, T x - Y⟫) :=
    ENNReal.continuous_ofReal.comp (continuous_exp.comp (continuous_id.inner continuous_const))
  exact (hcont.tendsto θ).liminf_eq.symm

/-- On a segment, the reciprocal of the likelihood is at most its larger value at the ends. -/
theorem invLikelihood_segment_le (hT : AEStronglyMeasurable T ν) {B : ℝ≥0∞}
    (h₀ : invLikelihood ν T Y θ₀ ≤ B) (h₁ : invLikelihood ν T Y θ₁ ≤ B) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hac : a + c = 1) : invLikelihood ν T Y (a • θ₀ + c • θ₁) ≤ B := by
  have hm : ∀ θ : E, AEMeasurable (fun x ↦ ENNReal.ofReal (exp ⟪θ, T x - Y⟫)) ν := fun θ ↦
    (continuous_exp.comp_aestronglyMeasurable
      (hT.sub aestronglyMeasurable_const).const_inner).aemeasurable.ennreal_ofReal
  calc invLikelihood ν T Y (a • θ₀ + c • θ₁)
      ≤ ∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (exp ⟪θ₀, T x - Y⟫) +
          ENNReal.ofReal c * ENNReal.ofReal (exp ⟪θ₁, T x - Y⟫)) ∂ν := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hc,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hc hac
    _ = ENNReal.ofReal a * invLikelihood ν T Y θ₀ + ENNReal.ofReal c * invLikelihood ν T Y θ₁ := by
        rw [lintegral_add_left' ((hm θ₀).const_mul _), lintegral_const_mul'' _ (hm θ₀),
          lintegral_const_mul'' _ (hm θ₁)]
        rfl
    _ ≤ ENNReal.ofReal a * B + ENNReal.ofReal c * B := by gcongr
    _ = B := by rw [← add_mul, ← ENNReal.ofReal_add ha hc, hac, ENNReal.ofReal_one, one_mul]

variable [FiniteDimensional ℝ E]

/-- If no nonzero `v` has `⟪v, T x⟫ ≤ ⟪v, Y⟫` for almost all `x`, the parameters with at least a given
likelihood form a bounded set. -/
theorem isBounded_invLikelihood_le (hT : AEStronglyMeasurable T ν)
    (hY : ∀ v : E, v ≠ 0 → ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ ≤ ⟪v, Y⟫)
    (h₁ : θ₁ ∈ naturalParameterSpace ν T) :
    Bornology.IsBounded {θ | invLikelihood ν T Y θ ≤ invLikelihood ν T Y θ₁} := by
  by_contra hunb
  set B := invLikelihood ν T Y θ₁ with hB
  have hBtop : B < ∞ := (invLikelihood_lt_top_iff hT).2 h₁
  -- a sequence of parameters that tends to infinity
  have hseq : ∀ n : ℕ, ∃ θ, invLikelihood ν T Y θ ≤ B ∧ (n : ℝ) + 1 < ‖θ - θ₁‖ := by
    intro n
    by_contra hcon
    push Not at hcon
    refine hunb ((Metric.isBounded_closedBall (x := θ₁) (r := (n : ℝ) + 1)).subset fun θ hθ ↦ ?_)
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hcon θ hθ
  choose s hs hsn using hseq
  have hpos : ∀ n, 0 < ‖s n - θ₁‖ := fun n ↦ lt_trans (by positivity) (hsn n)
  -- its directions have a limit point `v`
  have hdir : ∀ n, ‖s n - θ₁‖⁻¹ • (s n - θ₁) ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne']
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hdir
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  -- along the direction `v` the reciprocal of the likelihood stays bounded
  have hray : ∀ t : ℝ, 0 ≤ t → invLikelihood ν T Y (θ₁ + t • v) ≤ B := by
    intro t ht
    have hlim' : Tendsto (fun n ↦ θ₁ + t • (‖s (φ n) - θ₁‖⁻¹ • (s (φ n) - θ₁))) atTop
        (𝓝 (θ₁ + t • v)) := (hlim.const_smul t).const_add θ₁
    have hlsc := (lowerSemicontinuous_iff_isClosed_preimage.1
      (lowerSemicontinuous_invLikelihood (Y := Y) hT)) B
    refine hlsc.mem_of_tendsto hlim' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge t
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : t ≤ ‖s (φ n) - θ₁‖ := by
      have h2 : (N : ℝ) ≤ φ n := by exact_mod_cast hn.trans (hφ.id_le n)
      linarith [hsn (φ n)]
    have h3 : t * ‖s (φ n) - θ₁‖⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]; exact (div_le_one (hpos _)).2 h1
    have h4 : θ₁ + t • (‖s (φ n) - θ₁‖⁻¹ • (s (φ n) - θ₁)) =
        (1 - t * ‖s (φ n) - θ₁‖⁻¹) • θ₁ + (t * ‖s (φ n) - θ₁‖⁻¹) • s (φ n) := by
      rw [smul_smul, smul_sub, sub_smul, one_smul]; abel
    change invLikelihood ν T Y _ ≤ B
    rw [h4]
    exact invLikelihood_segment_le hT le_rfl (hs _) (by linarith)
      (mul_nonneg ht (inv_nonneg.2 (norm_nonneg _))) (by ring)
  -- which forces `⟪v, T x⟫ ≤ ⟪v, Y⟫` almost everywhere
  refine hY v hv0 ?_
  have hm : ∀ θ : E, AEMeasurable (fun x ↦ ENNReal.ofReal (exp ⟪θ, T x - Y⟫)) ν := fun θ ↦
    (continuous_exp.comp_aestronglyMeasurable
      (hT.sub aestronglyMeasurable_const).const_inner).aemeasurable.ennreal_ofReal
  have hfatou : ∫⁻ x, liminf (fun n : ℕ ↦ ENNReal.ofReal (exp ⟪θ₁ + (n : ℝ) • v, T x - Y⟫)) atTop ∂ν
      ≤ B := by
    refine (lintegral_liminf_le' fun n ↦ hm _).trans ?_
    exact liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hray n (Nat.cast_nonneg n))
  have hfin := ae_lt_top' (AEMeasurable.liminf fun n ↦ hm _) (hfatou.trans_lt hBtop).ne
  filter_upwards [hfin] with x hx
  by_contra hcon
  push Not at hcon
  have hpos' : 0 < ⟪v, T x - Y⟫ := by rw [inner_sub_right]; linarith
  have htop : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (exp ⟪θ₁ + (n : ℝ) • v, T x - Y⟫)) atTop
      (𝓝 ∞) := by
    refine ENNReal.tendsto_ofReal_atTop.comp (tendsto_exp_atTop.comp ?_)
    simp_rw [inner_add_left, real_inner_smul_left]
    exact tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const hpos')
  rw [htop.liminf_eq] at hx
  exact lt_irrefl _ hx

/-- **Existence of the maximum of the likelihood.** If no nonzero `v` has `⟪v, T x⟫ ≤ ⟪v, Y⟫` for almost
all `x`, then `θ ↦ ⟪Y, θ⟫ - b θ` attains its maximum on the natural parameter space. -/
theorem exists_isMaxOn [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hY : ∀ v : E, v ≠ 0 → ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ ≤ ⟪v, Y⟫)
    (hne : (naturalParameterSpace ν T).Nonempty) :
    ∃ θ₀ ∈ naturalParameterSpace ν T,
      IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - logPartition ν T θ) (naturalParameterSpace ν T) θ₀ := by
  obtain ⟨θ₁, h₁⟩ := hne
  have hlsc := lowerSemicontinuous_invLikelihood (Y := Y) hT
  have hclosed : IsClosed {θ | invLikelihood ν T Y θ ≤ invLikelihood ν T Y θ₁} :=
    lowerSemicontinuous_iff_isClosed_preimage.1 hlsc _
  have hcomp := Metric.isCompact_of_isClosed_isBounded hclosed
    (isBounded_invLikelihood_le hT hY h₁)
  obtain ⟨θ₀, hθ₀, hmin⟩ := (hlsc.lowerSemicontinuousOn _).exists_isMinOn
    ⟨θ₁, le_refl (invLikelihood ν T Y θ₁)⟩ hcomp
  have hθ₀' : θ₀ ∈ naturalParameterSpace ν T :=
    (invLikelihood_lt_top_iff hT).1 (lt_of_le_of_lt hθ₀ ((invLikelihood_lt_top_iff hT).2 h₁))
  refine ⟨θ₀, hθ₀', fun θ hθ ↦ ?_⟩
  have hle : invLikelihood ν T Y θ₀ ≤ invLikelihood ν T Y θ := by
    rcases le_total (invLikelihood ν T Y θ) (invLikelihood ν T Y θ₁) with h | h
    · exact hmin h
    · exact le_trans hθ₀ h
  rw [invLikelihood_eq hθ₀', invLikelihood_eq hθ, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le,
    exp_le_exp, neg_le_neg_iff] at hle
  exact hle

omit [FiniteDimensional ℝ E] in
/-- If the likelihood attains its maximum and no nonzero linear function of the statistic is almost
everywhere constant, then no nonzero `v` has `⟪v, T x⟫ ≤ ⟪v, Y⟫` for almost all `x`: otherwise the
likelihood would not decrease in the direction `v`, against strict concavity. -/
theorem not_ae_inner_le_of_isMaxOn [NeZero ν] (hT : AEStronglyMeasurable T ν)
    (hfull : ∀ v : E, v ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ = c)
    (h₀ : θ₀ ∈ naturalParameterSpace ν T)
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - logPartition ν T θ) (naturalParameterSpace ν T) θ₀)
    {v : E} (hv : v ≠ 0) : ¬ ∀ᵐ x ∂ν, ⟪v, T x⟫ ≤ ⟪v, Y⟫ := by
  intro hle
  have hmono : invLikelihood ν T Y (θ₀ + v) ≤ invLikelihood ν T Y θ₀ := by
    refine lintegral_mono_ae (hle.mono fun x hx ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
    rw [inner_add_left, inner_sub_right v]
    linarith
  have h1 : θ₀ + v ∈ naturalParameterSpace ν T :=
    (invLikelihood_lt_top_iff hT).1 (hmono.trans_lt ((invLikelihood_lt_top_iff hT).2 h₀))
  rw [invLikelihood_eq h1, invLikelihood_eq h₀, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le,
    exp_le_exp, neg_le_neg_iff] at hmono
  have hne : θ₀ ≠ θ₀ + v := fun h ↦ hv (by simpa using h.symm)
  have hs := (strictConvexOn_logPartition hT hfull).2 h₀ h1 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • θ₀ + (1 / 2 : ℝ) • (θ₀ + v) ∈ naturalParameterSpace ν T :=
    convex_naturalParameterSpace hT h₀ h1 (by norm_num) (by norm_num) (by norm_num)
  have hm := hmax hmid
  simp only [mem_ofPred_eq, inner_add_right, real_inner_smul_right, smul_eq_mul] at hm hs hmono
  linarith

end ExponentialFamily
