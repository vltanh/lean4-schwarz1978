module

public import Schwarz1978.Basic.MeasureTheory.PowerMean

/-!
# Lemma 2 (Section 3, p. 463)

The logarithms of the `n`-th moments of two bounded nonnegative random variables that agree where
either exceeds some `ρ` below the supremum differ by an amount that tends to zero.
-/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The case of Lemma 2 to which the paper reduces it: `V` is `U` where `U > ρ` and vanishes where
`U ≤ ρ`. -/
theorem lemma2_indicator {U : Ω → ℝ} (hU : AEStronglyMeasurable U P) (h0 : ∀ᵐ ω ∂P, 0 ≤ U ω)
    {B : ℝ} (hB : ∀ᵐ ω ∂P, U ω ≤ B) {ρ : ℝ} (hρ : 0 < ρ) {c : ℝ} (hρc : ρ < c)
    (hc : 0 < P.real {ω | c < U ω}) :
    Tendsto (fun n : ℕ ↦ Real.log (∫ ω, U ω ^ n ∂P) -
      Real.log (∫ ω, (if ρ < U ω then U ω else 0) ^ n ∂P)) atTop (𝓝 0) := by
  set V : Ω → ℝ := fun ω ↦ if ρ < U ω then U ω else 0 with hVdef
  have hV : AEStronglyMeasurable V P := by
    have hs : NullMeasurableSet {ω | ρ < U ω} P := hU.aemeasurable.nullMeasurable measurableSet_Ioi
    exact (hU.indicator₀ hs).congr (Eventually.of_forall fun ω ↦ by
      simp [hVdef, Set.indicator_apply])
  have hV0 : ∀ᵐ ω ∂P, 0 ≤ V ω := h0.mono fun ω h ↦ by
    simp only [hVdef]; split_ifs <;> [exact h; exact le_rfl]
  have hVU : ∀ᵐ ω ∂P, V ω ≤ U ω := h0.mono fun ω h ↦ by
    simp only [hVdef]; split_ifs <;> [exact le_rfl; exact h]
  have hVB : ∀ᵐ ω ∂P, V ω ≤ B := by filter_upwards [hVU, hB] with ω h1 h2 using h1.trans h2
  -- `sup V > ρ`
  have hsup : ρ < essSup V P := by
    by_contra hle
    have hlt : essSup V P < c := (not_lt.1 hle).trans_lt hρc
    have hbdd : IsBoundedUnder (· ≤ ·) (ae P) V := ⟨B, hVB⟩
    have := ae_lt_of_essSup_lt hlt hbdd
    refine hc.ne' ?_
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 this)
    have h1 : ρ < U ω := hρc.trans hω
    simp only [hVdef, Set.mem_ofPred_eq, ite_eq_left h1, not_lt]
    exact le_of_lt hω
  -- `E(Vⁿ) ≤ E(Uⁿ) ≤ E(Vⁿ) + ρⁿ`
  have hiU := integrable_pow_of_bounded hU h0 hB
  have hiV := integrable_pow_of_bounded hV hV0 hVB
  have hle1 : ∀ n, ∫ ω, V ω ^ n ∂P ≤ ∫ ω, U ω ^ n ∂P := fun n ↦
    integral_mono_ae (hiV n) (hiU n) (by
      filter_upwards [hVU, hV0] with ω h1 h2 using pow_le_pow_left₀ h2 h1 n)
  have hle2 : ∀ n, ∫ ω, U ω ^ n ∂P ≤ ∫ ω, V ω ^ n ∂P + ρ ^ n := fun n ↦ by
    calc ∫ ω, U ω ^ n ∂P ≤ ∫ ω, (V ω ^ n + ρ ^ n) ∂P := by
          refine integral_mono_ae (hiU n) ((hiV n).add (integrable_const _)) ?_
          filter_upwards [h0, hV0] with ω h1 h2
          by_cases h : ρ < U ω
          · have : V ω = U ω := ite_eq_left h
            simp only [this]
            have := pow_pos hρ n
            linarith
          · have h3 := pow_le_pow_left₀ h1 (not_lt.1 h) n
            have h4 := pow_nonneg h2 n
            linarith
      _ = _ := by rw [integral_add (hiV n) (integrable_const _)]; simp
  -- `(E(Vⁿ))^(1/n) → sup V > ρ`, hence `ρⁿ / E(Vⁿ) → 0`
  have hLn := tendsto_integral_pow_rpow_inv_essSup hV hV0 hVB
  obtain ⟨c', hc'1, hc'2⟩ := exists_between hsup
  have hc'0 : 0 < c' := hρ.trans hc'1
  have hpow : ∀ᶠ n : ℕ in atTop, c' ^ n < ∫ ω, V ω ^ n ∂P := by
    filter_upwards [hLn.eventually_const_lt hc'2, eventually_gt_atTop 0] with n hn hn0
    have hE : 0 ≤ ∫ ω, V ω ^ n ∂P := integral_nonneg_of_ae (hV0.mono fun ω h ↦ pow_nonneg h n)
    calc c' ^ n < ((∫ ω, V ω ^ n ∂P) ^ ((n : ℝ)⁻¹)) ^ n :=
          pow_lt_pow_left₀ hn hc'0.le hn0.ne'
      _ = _ := Real.rpow_inv_natCast_pow hE hn0.ne'
  have hratio : Tendsto (fun n : ℕ ↦ ρ ^ n / ∫ ω, V ω ^ n ∂P) atTop (𝓝 0) := by
    have hgeo : Tendsto (fun n : ℕ ↦ (ρ / c') ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hc'0).2 hc'1)
    refine squeeze_zero' ?_ ?_ hgeo
    · filter_upwards [hpow] with n hn
      exact div_nonneg (by positivity) ((pow_pos hc'0 n).trans hn).le
    · filter_upwards [hpow] with n hn
      rw [div_pow]
      have := pow_pos hc'0 n
      gcongr
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (1 + ρ ^ n / ∫ ω, V ω ^ n ∂P)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + ρ ^ n / ∫ ω, V ω ^ n ∂P) atTop (𝓝 1) := by
      simpa using hratio.const_add 1
    simpa using h1.log one_ne_zero
  refine squeeze_zero' ?_ ?_ hlog
  · filter_upwards [hpow] with n hn
    exact sub_nonneg.2 (Real.log_le_log ((pow_pos hc'0 n).trans hn) (hle1 n))
  · filter_upwards [hpow] with n hn
    have hpos : 0 < ∫ ω, V ω ^ n ∂P := (pow_pos hc'0 n).trans hn
    rw [sub_le_iff_le_add, ← Real.log_mul (by positivity) hpos.ne']
    refine Real.log_le_log (hpos.trans_le (hle1 n)) ((hle2 n).trans (le_of_eq ?_))
    field_simp

/-- **Lemma 2** (`lem:2`). If two bounded nonnegative random variables `U` and `V` agree where
either exceeds `ρ`, for some `0 < ρ < sup U`, then `log E(Uⁿ) - log E(Vⁿ) → 0`. The supremum is the
essential one: the lemma is false for the supremum over all points, if `U` exceeds `ρ` only on a
null set. -/
theorem lemma2 {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hU0 : ∀ᵐ ω ∂P, 0 ≤ U ω) (hV0 : ∀ᵐ ω ∂P, 0 ≤ V ω) {B : ℝ} (hUB : ∀ᵐ ω ∂P, U ω ≤ B)
    (hVB : ∀ᵐ ω ∂P, V ω ≤ B) {ρ : ℝ} (hρ : 0 < ρ) (hρU : ρ < essSup U P)
    (hUV : ∀ᵐ ω ∂P, ρ < U ω ∨ ρ < V ω → U ω = V ω) :
    Tendsto (fun n : ℕ ↦ Real.log (∫ ω, U ω ^ n ∂P) - Real.log (∫ ω, V ω ^ n ∂P)) atTop
      (𝓝 0) := by
  obtain ⟨c, hc1, hc2⟩ := exists_between hρU
  have hcU : 0 < P.real {ω | c < U ω} := measureReal_pos_of_lt_essSup hU0 hc2
  have hcV : 0 < P.real {ω | c < V ω} := by
    refine hcU.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [hUV] with ω h hω
    have h1 : c < U ω := hω
    exact (h (Or.inl (hc1.trans h1)) ▸ h1 : c < V ω)
  have h1 := lemma2_indicator hU.aestronglyMeasurable hU0 hUB hρ hc1 hcU
  have h2 := lemma2_indicator hV.aestronglyMeasurable hV0 hVB hρ hc1 hcV
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr fun n ↦ ?_
  have : ∫ ω, (if ρ < U ω then U ω else 0) ^ n ∂P = ∫ ω, (if ρ < V ω then V ω else 0) ^ n ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hUV] with ω h
    by_cases h1 : ρ < U ω ∨ ρ < V ω
    · rw [h h1]
    · have ha : ¬ ρ < U ω := fun h' ↦ h1 (Or.inl h')
      have hb : ¬ ρ < V ω := fun h' ↦ h1 (Or.inr h')
      simp only [ha, hb, ite_false]
  rw [this]; ring

/-- Lemma 2 in the form that the proof of the proposition uses: only the part where `U > ρ` counts.
The supremum of `U` exceeds `ρ` because `U > c` with a positive probability. This is the case of the
lemma from which its proof starts, `lemma2_indicator`, stated here as an application of the lemma,
which the proposition cites. -/
theorem lemma2_restrict {U : Ω → ℝ} (hU : AEStronglyMeasurable U P) (hU0 : ∀ᵐ ω ∂P, 0 ≤ U ω) {B : ℝ}
    (hUB : ∀ᵐ ω ∂P, U ω ≤ B) {ρ c : ℝ} (hρ : 0 < ρ) (hρc : ρ < c) (hc : 0 < P.real {ω | c < U ω}) :
    Tendsto (fun n : ℕ ↦ Real.log (∫ ω, U ω ^ n ∂P) -
      Real.log (∫ ω, (if ρ < U ω then U ω else 0) ^ n ∂P)) atTop (𝓝 0) := by
  have hsup : c ≤ essSup U P := by
    by_contra hlt
    refine hc.ne' ((measureReal_eq_zero_iff).2 (measure_eq_zero_iff_ae_notMem.2 ?_))
    filter_upwards [ae_le_essSup (isBoundedUnder_of_eventually_le hUB)] with ω h
    exact not_lt.2 (h.trans (not_le.1 hlt).le)
  have hV : AEMeasurable (fun ω ↦ if ρ < U ω then U ω else 0) P :=
    (Measurable.ite measurableSet_Ioi measurable_id measurable_const).comp_aemeasurable
      hU.aemeasurable
  refine lemma2 (B := B) hU.aemeasurable hV hU0 ?_ hUB ?_ hρ (hρc.trans_le hsup)
    (Eventually.of_forall fun ω h ↦ ?_)
  · filter_upwards [hU0] with ω h
    split_ifs <;> [exact h; exact le_rfl]
  · filter_upwards [hU0, hUB] with ω h0 h
    split_ifs <;> [exact h; exact h0.trans h]
  · by_cases hρU : ρ < U ω
    · simp [hρU]
    · simp only [hρU, ite_false] at h
      exact absurd (h.resolve_left id) (not_lt.2 hρ.le)

end Schwarz1978
