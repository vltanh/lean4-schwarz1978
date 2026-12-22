module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The power means of a bounded function tend to its essential supremum

For a bounded nonnegative function `V` on a probability space, `(∫ Vⁿ)^(1/n)` tends to the essential
supremum of `V`. This is the limit of the `Lⁿ` norms as `n → ∞`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The power `Vⁿ` of a bounded nonnegative measurable function on a finite measure space is
integrable. -/
theorem integrable_pow_of_bounded [IsFiniteMeasure P] {V : Ω → ℝ} (hV : AEStronglyMeasurable V P)
    {B : ℝ} (h0 : ∀ᵐ ω ∂P, 0 ≤ V ω) (hB : ∀ᵐ ω ∂P, V ω ≤ B) (n : ℕ) :
    Integrable (fun ω ↦ V ω ^ n) P := by
  refine Integrable.of_bound (hV.pow n) (B ^ n) ?_
  filter_upwards [h0, hB] with ω h1 h2
  rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg h1]
  gcongr

/-- If `V` exceeds `c ≥ 0` with positive probability `p`, then `∫ Vⁿ ≥ cⁿ p`. -/
theorem pow_mul_measureReal_le_integral_pow [IsFiniteMeasure P] {V : Ω → ℝ}
    (hV : AEStronglyMeasurable V P) {B : ℝ} (h0 : ∀ᵐ ω ∂P, 0 ≤ V ω) (hB : ∀ᵐ ω ∂P, V ω ≤ B)
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : c ^ n * P.real {ω | c < V ω} ≤ ∫ ω, V ω ^ n ∂P := by
  have hint := integrable_pow_of_bounded hV h0 hB n
  have hmeas : NullMeasurableSet {ω | c < V ω} P :=
    nullMeasurableSet_lt aemeasurable_const hV.aemeasurable
  calc c ^ n * P.real {ω | c < V ω} = ∫ _ in {ω | c < V ω}, c ^ n ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in {ω | c < V ω}, V ω ^ n ∂P := by
        refine setIntegral_mono_on₀ (integrable_const _).integrableOn hint.integrableOn hmeas ?_
        intro ω hω
        exact pow_le_pow_left₀ hc (le_of_lt hω) n
    _ ≤ ∫ ω, V ω ^ n ∂P := setIntegral_le_integral hint (h0.mono fun ω h ↦ pow_nonneg h n)

/-- Below its essential supremum, a bounded function takes larger values with positive
probability. -/
theorem measureReal_pos_of_lt_essSup [IsProbabilityMeasure P] {V : Ω → ℝ} (h0 : ∀ᵐ ω ∂P, 0 ≤ V ω)
    {c : ℝ} (hc : c < essSup V P) : 0 < P.real {ω | c < V ω} := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨pos_iff_ne_zero.2 fun h ↦ ?_, measure_lt_top _ _⟩
  have hle : V ≤ᵐ[P] fun _ ↦ c := by
    rw [EventuallyLE, ae_iff]
    simpa using h
  exact absurd (essSup_le_of_ae_le c hle (isCoboundedUnder_le_of_eventually_le _ h0)) (not_le.2 hc)

/-- **The limit of the `Lⁿ` norms.** For a bounded nonnegative function `V` on a probability space,
`(∫ Vⁿ)^(1/n) → ess sup V`. -/
theorem tendsto_integral_pow_rpow_inv_essSup [IsProbabilityMeasure P] {V : Ω → ℝ}
    (hV : AEStronglyMeasurable V P) {B : ℝ} (h0 : ∀ᵐ ω ∂P, 0 ≤ V ω) (hB : ∀ᵐ ω ∂P, V ω ≤ B) :
    Tendsto (fun n : ℕ ↦ (∫ ω, V ω ^ n ∂P) ^ ((n : ℝ)⁻¹)) atTop (𝓝 (essSup V P)) := by
  set s := essSup V P with hs
  have hbdd : IsBoundedUnder (· ≤ ·) (ae P) V := isBoundedUnder_of_eventually_le hB
  have hle : ∀ᵐ ω ∂P, V ω ≤ s := ae_le_essSup hbdd
  have hs0 : 0 ≤ s := by
    obtain ⟨ω, h1, h2⟩ := (h0.and hle).exists
    exact h1.trans h2
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hupper : ∀ᶠ n : ℕ in atTop, (∫ ω, V ω ^ n ∂P) ^ ((n : ℝ)⁻¹) ≤ s := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 : ∫ ω, V ω ^ n ∂P ≤ s ^ n := by
      calc ∫ ω, V ω ^ n ∂P ≤ ∫ _, s ^ n ∂P := by
            refine integral_mono_ae (integrable_pow_of_bounded hV h0 hB n) (integrable_const _) ?_
            filter_upwards [h0, hle] with ω h1 h2
            exact pow_le_pow_left₀ h1 h2 n
        _ = s ^ n := by simp
    have h2 : 0 ≤ ∫ ω, V ω ^ n ∂P := integral_nonneg_of_ae (h0.mono fun ω h ↦ pow_nonneg h n)
    calc (∫ ω, V ω ^ n ∂P) ^ ((n : ℝ)⁻¹) ≤ (s ^ n) ^ ((n : ℝ)⁻¹) := by gcongr
      _ = s := Real.pow_rpow_inv_natCast hs0 hn.ne'
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ hupper.mono fun n hn ↦ hn.trans_lt ha⟩
  rcases lt_or_ge a 0 with ha0 | ha0
  · filter_upwards with n
    exact ha0.trans_le (Real.rpow_nonneg
      (integral_nonneg_of_ae (h0.mono fun ω h ↦ pow_nonneg h n)) _)
  obtain ⟨c, hac, hcs⟩ := exists_between ha
  have hc0 : 0 < c := ha0.trans_lt hac
  have hp := measureReal_pos_of_lt_essSup h0 hcs
  have hlim : Tendsto (fun n : ℕ ↦ c * P.real {ω | c < V ω} ^ ((n : ℝ)⁻¹)) atTop (𝓝 c) := by
    have := (Real.continuousAt_const_rpow hp.ne' (b := 0)).tendsto.comp hinv
    simpa using this.const_mul c
  filter_upwards [(tendsto_order.1 hlim).1 a hac, eventually_gt_atTop 0] with n hn hn0
  refine hn.trans_le ?_
  have h1 := pow_mul_measureReal_le_integral_pow hV h0 hB hc0.le n
  calc c * P.real {ω | c < V ω} ^ ((n : ℝ)⁻¹)
      = (c ^ n * P.real {ω | c < V ω}) ^ ((n : ℝ)⁻¹) := by
        rw [Real.mul_rpow (by positivity) hp.le, Real.pow_rpow_inv_natCast hc0.le hn0.ne']
    _ ≤ (∫ ω, V ω ^ n ∂P) ^ ((n : ℝ)⁻¹) := by gcongr

end MeasureTheory
