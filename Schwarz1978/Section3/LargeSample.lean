module

public import Mathlib.Analysis.Convex.Measure
public import Schwarz1978.Basic.Probability.SampleMean
public import Schwarz1978.Section2.BayesProcedure
public import Schwarz1978.Section3.Comparison

/-!
# Large samples (Section 1, pp. 461-462, and Section 3, p. 463)

For almost every parameter `θ` of the model `l`, a criterion `log M - k cₙ` chooses the model `l`
with a probability that tends to one, when `cₙ → ∞` and `cₙ / n → 0`. Hence the mean loss of
Schwarz's procedure tends to zero, and the procedure is asymptotically optimal.

## Main definitions

* `score`: the difference between the observed and the expected statistic, along `Θ`.

## Main results

* `tendsto_measure_ne`: the probability of a wrong choice tends to zero.
* `tendsto_risk`: the mean loss tends to zero.
* `schwarz_asymptotically_optimal`: Schwarz's procedure is asymptotically optimal.
-/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology Module ExponentialFamily ProbabilityTheory AffineSubspace
open scoped RealInnerProductSpace ENNReal NNReal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {K : ℕ} {ν : Measure 𝓧}
  {y : 𝓧 → EuclideanSpace ℝ (Fin K)}

/-! ### The log-likelihood around the true parameter -/

/-- The linear subspace of the differences of parameters. -/
noncomputable abbrev dir (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin K)) := (affineSpan ℝ (naturalSpace ν y)).direction

/-- The statistic along `Θ`: the orthogonal projection of `y` onto the differences of parameters. -/
noncomputable abbrev proj (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) : 𝓧 → dir ν y :=
  restrictStatistic (dir ν y) y

/-- The difference between the average of the statistic along `Θ` and its expectation under `θ`. -/
noncomputable def score (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K))
    (θ : EuclideanSpace ℝ (Fin K)) {n : ℕ} (x : Fin n → 𝓧) : dir ν y :=
  (dir ν y).orthogonalProjectionOnto (average y x) - ∫ z, proj ν y z ∂(law ν y θ)

theorem measurable_proj (hf : IsKoopmanDarmois ν y) : Measurable (proj ν y) :=
  (dir ν y).orthogonalProjectionOnto.continuous.measurable.comp hf.measurable

/-- The normalized sum is `√n` times the score. -/
theorem normalizedSum_eq (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K))
    (θ : EuclideanSpace ℝ (Fin K)) {n : ℕ} (hn : 0 < n) (x : Fin n → 𝓧) :
    normalizedSum (law ν y θ) (proj ν y) n x = √n • score ν y θ x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (√n)⁻¹ * n = √n := by
    rw [inv_mul_eq_div, Real.div_sqrt]
  have h1 : (dir ν y).orthogonalProjectionOnto (average y x) =
      (n : ℝ)⁻¹ • ∑ i, proj ν y (x i) := by
    rw [average, map_smul, map_sum]
    rfl
  rw [normalizedSum, score, h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_sub, smul_smul, smul_smul, h]
  congr 2
  rw [← div_eq_mul_inv, Real.sqrt_div_self]

theorem norm_normalizedSum (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K))
    (θ : EuclideanSpace ℝ (Fin K)) {n : ℕ} (hn : 0 < n) (x : Fin n → 𝓧) :
    ‖normalizedSum (law ν y θ) (proj ν y) n x‖ = √n * ‖score ν y θ x‖ := by
  rw [normalizedSum_eq ν y θ hn, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

variable {θ : EuclideanSpace ℝ (Fin K)}

/-- **The log-likelihood around a parameter** `θ` that is interior relative to `Θ`: up to its value
at `θ`, it lies between `⟪W, h⟫ - l₁ ‖h‖²` and `⟪W, h⟫ - l₂ ‖h‖²` at `θ + h` for small `h`, where
`W` is the score, and is at most `⟪W, h⟫ - l₂ r ‖h‖` for the others. -/
theorem exists_expansion (hf : IsKoopmanDarmois ν y)
    (hθ : θ ∈ intrinsicInterior ℝ (naturalSpace ν y)) :
    ∃ l₁ > 0, ∃ l₂ > 0, ∃ r > 0, (∀ h : dir ν y, ‖h‖ ≤ r → θ + h ∈ naturalSpace ν y) ∧
      ∀ (n : ℕ) (x : Fin n → 𝓧),
        (∀ h : dir ν y, ‖h‖ ≤ r →
          ⟪average y x, θ⟫ - b ν y θ + (⟪score ν y θ x, h⟫ - l₁ * ‖h‖ ^ 2) ≤
            ⟪average y x, θ + h⟫ - b ν y (θ + h) ∧
          ⟪average y x, θ + h⟫ - b ν y (θ + h) ≤
            ⟪average y x, θ⟫ - b ν y θ + (⟪score ν y θ x, h⟫ - l₂ * ‖h‖ ^ 2)) ∧
        ∀ h : dir ν y, θ + h ∈ naturalSpace ν y → r ≤ ‖h‖ →
          ⟪average y x, θ + h⟫ - b ν y (θ + h) ≤
            ⟪average y x, θ⟫ - b ν y θ + (⟪score ν y θ x, h⟫ - l₂ * r * ‖h‖) := by
  have := hf.neZero
  obtain ⟨h₀, r₀, hr₀, hball⟩ := mem_intrinsicInterior_iff_exists_ball.1 hθ
  obtain ⟨l₁, hl₁, l₂, hl₂, r, hr, hmem, hquad, hlin⟩ :=
    exists_bounds_restrict hf.aestronglyMeasurable hf.full (dir ν y) h₀ hr₀ hball rfl
  rw [← law_eq_tilted hf h₀] at hquad hlin
  have hW : ∀ (n : ℕ) (x : Fin n → 𝓧) (h : dir ν y), ⟪score ν y θ x, h⟫ =
      ⟪average y x, (h : EuclideanSpace ℝ (Fin K))⟫ -
        ⟪∫ z, proj ν y z ∂(law ν y θ), h⟫ := fun n x h ↦ by
    rw [score, inner_sub_left, real_inner_comm,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm]
  refine ⟨l₁, hl₁, l₂, hl₂, r, hr, hmem, fun n x ↦ ⟨fun h hhr ↦ ?_, fun h hhΘ hhr ↦ ?_⟩⟩
  · rw [hW, inner_add_right]
    rcases eq_or_ne h 0 with rfl | hne
    · simp
    · have h1 := hquad h hne hhr
      change _ < b ν y (θ + h) - b ν y θ - _ ∧ b ν y (θ + h) - b ν y θ - _ < _ at h1
      constructor <;> linarith [h1.1, h1.2]
  · rw [hW, inner_add_right]
    have h1 := hlin h hhΘ hhr
    change _ ≤ b ν y (θ + h) - b ν y θ - _ at h1
    linarith

/-- The parameters of `Θ` are `θ + h` with `h` in `dir ν y`. -/
theorem exists_eq_add (hθ : θ ∈ naturalSpace ν y) {θ' : EuclideanSpace ℝ (Fin K)}
    (hθ' : θ' ∈ naturalSpace ν y) : ∃ h : dir ν y, θ' = θ + h :=
  ⟨⟨θ' - θ, vsub_mem_direction (subset_affineSpan ℝ _ hθ') (subset_affineSpan ℝ _ hθ)⟩, by simp⟩

/-- The elementary bound `w t - l t² ≤ w² / (4 l)`. -/
theorem mul_sub_mul_sq_le {l : ℝ} (hl : 0 < l) (w t : ℝ) : w * t - l * t ^ 2 ≤ w ^ 2 / (4 * l) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (w - 2 * l * t)]

variable {l i : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))}

/-- **A model that does not contain the true parameter** has a smaller criterion than the true model
unless the normalized sum is of the order `√n`. -/
theorem exists_threshold_of_notMem (hf : IsKoopmanDarmois ν y)
    (hθ : θ ∈ intrinsicInterior ℝ (naturalSpace ν y)) (hl : θ ∈ l) (hi : θ ∉ i) {c : ℕ → ℝ}
    (hc : Tendsto (fun n : ℕ ↦ c n / n) atTop (𝓝 0)) :
    ∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧ ∀ᶠ n in atTop, ∀ x : Fin n → 𝓧,
      criterion ν y (c n) l x ≤ criterion ν y (c n) i x →
        a n ≤ ‖normalizedSum (law ν y θ) (proj ν y) n x‖ := by
  obtain ⟨l₁, -, l₂, hl₂, r, hr, -, hexp⟩ := exists_expansion hf hθ
  have hΘ := intrinsicInterior_subset hθ
  -- the distance from `θ` to the model
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1
    (i.isClosed_of_finiteDimensional.isOpen_compl) θ hi
  set ρ := min ρ' r with hρdef
  have hρ : 0 < ρ := lt_min hρ' hr
  have hdist : ∀ h : dir ν y, θ + h ∈ i → ρ ≤ ‖h‖ := fun h hh ↦ by
    by_contra hlt
    exact hball (by simpa [dist_eq_norm] using (not_le.1 hlt).trans_le (min_le_left _ _)) hh
  set ε := l₂ * ρ / 2 with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨fun n ↦ √n * ε, (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
    hε0, ?_⟩
  have hc2 : Tendsto (fun n : ℕ ↦ ((finrank ℝ l.direction : ℝ) - finrank ℝ i.direction) *
      (c n / n)) atTop (𝓝 0) := by
    simpa using hc.const_mul ((finrank ℝ l.direction : ℝ) - finrank ℝ i.direction)
  filter_upwards [eventually_gt_atTop 0, hc2.eventually_lt_const (mul_pos hε0 hρ)]
    with n hn hcn x hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hlt
  rw [norm_normalizedSum ν y θ hn, not_le] at hlt
  have hW : ‖score ν y θ x‖ < ε := lt_of_mul_lt_mul_left hlt (Real.sqrt_nonneg _)
  -- the likelihood is smaller at each parameter of the model
  have hbound : ∀ θ' ∈ (i : Set _) ∩ naturalSpace ν y,
      ⟪average y x, θ'⟫ - b ν y θ' ≤ ⟪average y x, θ⟫ - b ν y θ - ε * ρ := by
    rintro θ' ⟨hi', hΘ'⟩
    obtain ⟨h, rfl⟩ := exists_eq_add hΘ hΘ'
    have h1 := hdist h hi'
    have h2 : ⟪score ν y θ x, h⟫ ≤ ε * ‖h‖ :=
      (real_inner_le_norm _ _).trans (by gcongr)
    have h3 : ⟪average y x, θ + h⟫ - b ν y (θ + h) ≤
        ⟪average y x, θ⟫ - b ν y θ + (⟪score ν y θ x, h⟫ - l₂ * ρ * ‖h‖) := by
      rcases le_total ‖h‖ r with hr' | hr'
      · refine ((hexp n x).1 h hr').2.trans ?_
        have : l₂ * ρ * ‖h‖ ≤ l₂ * ‖h‖ ^ 2 := by
          rw [pow_two, ← mul_assoc]; gcongr
        linarith
      · refine ((hexp n x).2 h hΘ' hr').trans ?_
        have : l₂ * ρ * ‖h‖ ≤ l₂ * r * ‖h‖ := by gcongr; exact min_le_right _ _
        linarith
    have h4 : ε * ρ ≤ ε * ‖h‖ := by gcongr
    have h5 : l₂ * ρ * ‖h‖ = 2 * (ε * ‖h‖) := by rw [hε]; ring
    linarith
  have h6 := ((le_criterion ⟨hl, hΘ⟩ (c n)).trans hx).trans (criterion_le hbound)
  rw [EReal.coe_le_coe_iff] at h6
  rw [mul_div_assoc', div_lt_iff₀ hn'] at hcn
  nlinarith

/-- **A model that contains the true one** has a smaller criterion unless the square of the
normalized sum is of the order of the penalty. -/
theorem exists_threshold_of_lt (hf : IsKoopmanDarmois ν y)
    (hθ : θ ∈ intrinsicInterior ℝ (naturalSpace ν y)) (hl : θ ∈ l)
    (hlt : finrank ℝ l.direction < finrank ℝ i.direction) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) :
    ∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧ ∀ᶠ n in atTop, ∀ x : Fin n → 𝓧,
      criterion ν y (c n) l x ≤ criterion ν y (c n) i x →
        a n ≤ ‖normalizedSum (law ν y θ) (proj ν y) n x‖ := by
  obtain ⟨l₁, -, l₂, hl₂, r, hr, -, hexp⟩ := exists_expansion hf hθ
  have hΘ := intrinsicInterior_subset hθ
  have h1 : Tendsto (fun n : ℕ ↦ √n * (l₂ * r)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)
  have h2 : Tendsto (fun n : ℕ ↦ √(c n * (4 * l₂))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hc.atTop_mul_const (by positivity))
  refine ⟨fun n ↦ min (√n * (l₂ * r)) √(c n * (4 * l₂)), tendsto_atTop.2 fun B ↦ ?_, ?_⟩
  · filter_upwards [tendsto_atTop.1 h1 B, tendsto_atTop.1 h2 B] with n hn1 hn2 using le_min hn1 hn2
  filter_upwards [eventually_gt_atTop 0, hc.eventually_gt_atTop 0] with n hn hcn x hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hlt'
  rw [not_le, lt_min_iff] at hlt'
  obtain ⟨hlt1, hlt2⟩ := hlt'
  have hsq : n * ‖score ν y θ x‖ ^ 2 < c n * (4 * l₂) := by
    rw [norm_normalizedSum ν y θ hn, Real.lt_sqrt (by positivity), mul_pow,
      Real.sq_sqrt hn'.le] at hlt2
    exact hlt2
  rw [norm_normalizedSum ν y θ hn] at hlt1
  have hW : ‖score ν y θ x‖ < l₂ * r := lt_of_mul_lt_mul_left hlt1 (Real.sqrt_nonneg _)
  have hbound : ∀ θ' ∈ (i : Set _) ∩ naturalSpace ν y,
      ⟪average y x, θ'⟫ - b ν y θ' ≤
        ⟪average y x, θ⟫ - b ν y θ + ‖score ν y θ x‖ ^ 2 / (4 * l₂) := by
    rintro θ' ⟨-, hΘ'⟩
    obtain ⟨h, rfl⟩ := exists_eq_add hΘ hΘ'
    have h2 : ⟪score ν y θ x, h⟫ ≤ ‖score ν y θ x‖ * ‖h‖ := real_inner_le_norm _ _
    rcases le_total ‖h‖ r with hr' | hr'
    · have := ((hexp n x).1 h hr').2
      linarith [mul_sub_mul_sq_le hl₂ ‖score ν y θ x‖ ‖h‖]
    · have := (hexp n x).2 h hΘ' hr'
      have h3 : ‖score ν y θ x‖ * ‖h‖ ≤ l₂ * r * ‖h‖ := by gcongr
      have h4 : 0 ≤ ‖score ν y θ x‖ ^ 2 / (4 * l₂) := by positivity
      linarith
  have h6 := ((le_criterion ⟨hl, hΘ⟩ (c n)).trans hx).trans (criterion_le hbound)
  rw [EReal.coe_le_coe_iff, mul_add] at h6
  have h7 : n * (‖score ν y θ x‖ ^ 2 / (4 * l₂)) < c n := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; exact hsq
  have h8 : (finrank ℝ l.direction : ℝ) + 1 ≤ finrank ℝ i.direction := by exact_mod_cast hlt
  nlinarith

/-! ### The probability of a wrong choice -/

/-- The statistic along `Θ` is square-integrable under a parameter that is interior relative to
`Θ`. -/
theorem memLp_proj (hf : IsKoopmanDarmois ν y) (hθ : θ ∈ intrinsicInterior ℝ (naturalSpace ν y)) :
    MemLp (proj ν y) 2 (law ν y θ) := by
  have := hf.neZero
  obtain ⟨h₀, r₀, hr₀, hball⟩ := mem_intrinsicInterior_iff_exists_ball.1 hθ
  rw [law_eq_tilted hf h₀]
  exact memLp_restrictStatistic hf.aestronglyMeasurable (dir ν y) h₀ hr₀ hball

/-- The normalized sum exceeds bounds that tend to infinity with a probability that tends to
zero. -/
theorem tendsto_measure_threshold (hf : IsKoopmanDarmois ν y)
    (hθ : θ ∈ intrinsicInterior ℝ (naturalSpace ν y)) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ law ν y θ)
      {x | a n ≤ ‖normalizedSum (law ν y θ) (proj ν y) n x‖}) atTop (𝓝 0) := by
  have := isProbabilityMeasure_law hf (intrinsicInterior_subset hθ)
  obtain ⟨V, hV, hcheb⟩ := exists_measureReal_normalizedSum_le (memLp_proj hf hθ)
  have h1 : Tendsto (fun n ↦ V / a n ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp ha)
  have h2 : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ law ν y θ).real
      {x | a n ≤ ‖normalizedSum (law ν y θ) (proj ν y) n x‖}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ h1
    filter_upwards [ha.eventually_gt_atTop 0] with n hn using hcheb n (a n) hn
  rw [← ENNReal.tendsto_toReal_iff (fun n ↦ measure_ne_top _ _) ENNReal.zero_ne_top]
  simpa [measureReal_def] using h2

variable {J : Type*} [Fintype J] {m : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))}

/-- **The probability of a wrong choice tends to zero** for each parameter `θ` of the model `l` that
is interior relative to `Θ` and lies in no other model, except in models that contain the model `l`.
The penalty satisfies `cₙ / n → 0`, and `cₙ → ∞` unless there are no such models. -/
theorem tendsto_measure_ne (hf : IsKoopmanDarmois ν y) (hm : Function.Injective m) {l : J}
    (hθ : θ ∈ intrinsicInterior ℝ (naturalSpace ν y)) (hl : θ ∈ m l)
    (hmem : ∀ i, θ ∈ m i → m l ≤ m i) {c : ℕ → ℝ}
    (hc : Tendsto (fun n : ℕ ↦ c n / n) atTop (𝓝 0))
    (hc' : Tendsto c atTop atTop ∨ ∀ i, m l ≤ m i → l = i) {δ : ∀ n : ℕ, (Fin n → 𝓧) → J}
    (hchoice : ∀ (n : ℕ) (x : Fin n → 𝓧) i,
      criterion ν y (c n) (m i) x ≤ criterion ν y (c n) (m (δ n x)) x) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ law ν y θ) {x | δ n x ≠ l}) atTop (𝓝 0) := by
  classical
  have key : ∀ i, ∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧ (i ≠ l → ∀ᶠ n in atTop, ∀ x : Fin n → 𝓧,
      criterion ν y (c n) (m l) x ≤ criterion ν y (c n) (m i) x →
        a n ≤ ‖normalizedSum (law ν y θ) (proj ν y) n x‖) := by
    intro i
    rcases eq_or_ne i l with heq | hne
    · exact ⟨fun n ↦ n, tendsto_natCast_atTop_atTop, fun h ↦ absurd heq h⟩
    by_cases hi : θ ∈ m i
    · have hle := hmem i hi
      have hlt : m l < m i := lt_of_le_of_ne hle fun h ↦ hne (hm h).symm
      have hfin : finrank ℝ (m l).direction < finrank ℝ (m i).direction :=
        Submodule.finrank_lt_finrank_of_lt (direction_lt_of_nonempty hlt ⟨θ, hl⟩)
      obtain ⟨a, ha, h⟩ := exists_threshold_of_lt hf hθ hl hfin
        (hc'.resolve_right fun h ↦ hne (h i hle).symm)
      exact ⟨a, ha, fun _ ↦ h⟩
    · obtain ⟨a, ha, h⟩ := exists_threshold_of_notMem hf hθ hl hi hc
      exact ⟨a, ha, fun _ ↦ h⟩
  choose a ha hbad using key
  have hsum : Tendsto (fun n : ℕ ↦ ∑ i, (Measure.pi fun _ : Fin n ↦ law ν y θ)
      {x | a i n ≤ ‖normalizedSum (law ν y θ) (proj ν y) n x‖}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_measure_threshold hf hθ (ha i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n ↦ zero_le) ?_
  have hev : ∀ᶠ n in atTop, ∀ i, i ≠ l → ∀ x : Fin n → 𝓧,
      criterion ν y (c n) (m l) x ≤ criterion ν y (c n) (m i) x →
        a i n ≤ ‖normalizedSum (law ν y θ) (proj ν y) n x‖ := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases h : i = l
    · exact Eventually.of_forall fun n hne ↦ absurd h hne
    · exact (hbad i h).mono fun n hn _ ↦ hn
  filter_upwards [hev] with n hn
  refine le_trans (measure_mono (t := ⋃ i ∈ (Finset.univ : Finset J),
    {x | a i n ≤ ‖normalizedSum (law ν y θ) (proj ν y) n x‖}) fun x hx ↦ ?_)
    (measure_biUnion_finset_le _ _)
  simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
  exact ⟨δ n x, hn _ hx x (hchoice n x l)⟩

/-! ### Almost every parameter of a model -/

/-- Almost every parameter of a model that meets the relative interior of `Θ` lies in it. -/
theorem ae_mem_intrinsicInterior (hf : IsKoopmanDarmois ν y)
    {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {μ : Measure (EuclideanSpace ℝ (Fin K))}
    (hμ : IsModelPrior (naturalSpace ν y) m μ)
    (hint : ((m : Set _) ∩ intrinsicInterior ℝ (naturalSpace ν y)).Nonempty) :
    ∀ᵐ θ ∂μ, θ ∈ intrinsicInterior ℝ (naturalSpace ν y) := by
  obtain ⟨θ₁, h₁m, h₁⟩ := hint
  set s : Set m.direction := {u | θ₁ + (u : EuclideanSpace ℝ (Fin K)) ∈ naturalSpace ν y} with hs
  have hconv : Convex ℝ s := by
    intro u hu v hv a c ha hc hac
    have h := convex_naturalSpace hf hu hv ha hc hac
    have h2 : a • (θ₁ + (u : EuclideanSpace ℝ (Fin K))) + c • (θ₁ + v) =
        θ₁ + ((a • u + c • v : m.direction) : EuclideanSpace ℝ (Fin K)) := by
      rw [smul_add, smul_add, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
      calc _ = (a + c) • θ₁ + (a • (u : EuclideanSpace ℝ (Fin K)) + c • v) := by
            rw [add_smul]; abel
        _ = _ := by rw [hac, one_smul]
    rwa [h2] at h
  have hmem : ∀ u : m.direction, u ∈ interior s →
      θ₁ + (u : EuclideanSpace ℝ (Fin K)) ∈ intrinsicInterior ℝ (naturalSpace ν y) := by
    intro u hu
    -- a point of `s` beyond `u`
    have hcont : ContinuousAt (fun t : ℝ ↦ t • u) 1 := by fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝 1, t • u ∈ s :=
      hcont.eventually (by
        simpa only [one_smul] using eventually_mem_set.2 (mem_interior_iff_mem_nhds.1 hu))
    obtain ⟨t, ht, ht1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1))).exists
    have ht0 : (0 : ℝ) < t := one_pos.trans ht1
    have hconv := convex_naturalSpace hf
    refine hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      h₁ (subset_intrinsicClosure ht) ⟨1 - t⁻¹, t⁻¹, sub_pos.2 (inv_lt_one_of_one_lt₀ ht1),
        inv_pos.2 ht0, by ring, ?_⟩
    rw [Submodule.coe_smul, smul_add, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul, sub_smul,
      one_smul]
    abel
  have h1 : ∀ᵐ u : m.direction, θ₁ + (u : EuclideanSpace ℝ (Fin K)) ∈ naturalSpace ν y →
      θ₁ + (u : EuclideanSpace ℝ (Fin K)) ∈ intrinsicInterior ℝ (naturalSpace ν y) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Convex.addHaar_frontier volume hconv)]
      with u hu hus
    refine hmem u ?_
    by_contra hni
    exact hu ⟨subset_closure hus, hni⟩
  have h2 : ∀ᵐ θ ∂(μHE[finrank ℝ m.direction].restrict (m : Set (EuclideanSpace ℝ (Fin K)))),
      θ ∈ naturalSpace ν y → θ ∈ intrinsicInterior ℝ (naturalSpace ν y) := by
    rw [← map_add_volume_direction h₁m, (measurableEmbedding_add_direction θ₁).ae_map_iff]
    exact h1
  filter_upwards [(hμ.absolutelyContinuous hf).ae_le h2, hμ.ae_mem hf] with θ h hθ using h hθ.2

omit [Fintype J] in
/-- Almost every parameter of a model lies in no other model, except in those that contain the
model. -/
theorem ae_le_of_mem [Finite J] (hf : IsKoopmanDarmois ν y) {l : J}
    {μ : Measure (EuclideanSpace ℝ (Fin K))} (hμ : IsModelPrior (naturalSpace ν y) (m l) μ) :
    ∀ᵐ θ ∂μ, ∀ i, θ ∈ m i → m l ≤ m i := by
  refine ae_all_iff.2 fun i ↦ ?_
  by_cases hle : m l ≤ m i
  · exact Eventually.of_forall fun _ _ ↦ hle
  · have h0 := hμ.absolutelyContinuous hf (restrict_euclideanHausdorffMeasure_eq_zero hle)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with θ hθ h using absurd h hθ

/-- The probability of a set of samples is a measurable function of the parameter. -/
theorem aemeasurable_pi_law (hf : IsKoopmanDarmois ν y)
    {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {μ : Measure (EuclideanSpace ℝ (Fin K))}
    (hμ : IsModelPrior (naturalSpace ν y) m μ) {n : ℕ} {A : Set (Fin n → 𝓧)}
    (hA : MeasurableSet A) :
    AEMeasurable (fun θ ↦ (Measure.pi fun _ : Fin n ↦ law ν y θ) A) μ := by
  have := hμ.isProbabilityMeasure
  obtain ⟨θ₁, h₁⟩ := (hμ.ae_mem hf).exists
  have := isProbabilityMeasure_law hf h₁.2
  have h1 : Measurable fun x : Fin n → 𝓧 ↦ (likelihood ν y x θ₁)⁻¹ :=
    (measurable_likelihood_left hf θ₁).inv
  have h2 : Measurable fun p : (Fin n → 𝓧) × EuclideanSpace ℝ (Fin K) ↦
      (likelihood ν y p.1 θ₁)⁻¹ := h1.comp measurable_fst
  have h3 : Measurable fun p : (Fin n → 𝓧) × EuclideanSpace ℝ (Fin K) ↦
      (likelihood ν y p.1 θ₁)⁻¹ * likelihood ν y p.1 p.2 := h2.mul (measurable_likelihood hf)
  have h : Measurable fun θ ↦ ∫⁻ x in A, (likelihood ν y x θ₁)⁻¹ * likelihood ν y x θ
      ∂(Measure.pi fun _ : Fin n ↦ law ν y θ₁) := h3.lintegral_prod_left'
  refine ⟨_, h, ?_⟩
  filter_upwards [hμ.ae_mem hf] with θ hθ
  rw [pi_law_eq_withDensity hf h₁.2 hθ.2, withDensity_apply _ hA]

/-! ### The mean loss -/

variable {α : J → ℝ≥0} {μ : J → Measure (EuclideanSpace ℝ (Fin K))} [MeasurableSpace J]
  [MeasurableSingletonClass J] {L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞}

omit [Fintype J] in
theorem measurableSet_ne {n : ℕ} {δ : (Fin n → 𝓧) → J} (hδ : Measurable δ) (l : J) :
    MeasurableSet {x | δ x ≠ l} := (hδ (measurableSet_singleton l)).compl

/-- The mean loss is at most a multiple of the probability of a wrong choice. -/
theorem risk_le (hL : ∀ j θ, L j θ j = 0) {C : ℝ≥0} (hC : ∀ j θ i, i ≠ j → L j θ i ≤ C) {n : ℕ}
    {δ : (Fin n → 𝓧) → J} (hδ : Measurable δ) :
    risk ν y α μ L δ ≤ ∑ j, α j * (C * ∫⁻ θ, (Measure.pi fun _ : Fin n ↦ law ν y θ)
      {x | δ x ≠ j} ∂(μ j)) := by
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun θ ↦ ?_
  dsimp only
  rw [← lintegral_indicator_const (measurableSet_ne hδ j)]
  refine lintegral_mono fun x ↦ ?_
  by_cases h : δ x = j
  · simp [h, hL]
  · simpa [Set.indicator, h] using hC j θ (δ x) h

/-- The mean loss is at least a multiple of the probability of a wrong choice. -/
theorem le_risk {c : ℝ≥0} (hc : ∀ j θ i, i ≠ j → c ≤ L j θ i) {n : ℕ} {δ : (Fin n → 𝓧) → J}
    (hδ : Measurable δ) (j : J) :
    α j * (c * ∫⁻ θ, (Measure.pi fun _ : Fin n ↦ law ν y θ) {x | δ x ≠ j} ∂(μ j)) ≤
      risk ν y α μ L δ := by
  refine le_trans (mul_le_mul_right ?_ _)
    (Finset.single_le_sum (f := fun j ↦ (α j : ℝ≥0∞) * ∫⁻ θ, ∫⁻ x, L j θ (δ x)
      ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) ∂(μ j)) (fun j _ ↦ zero_le) (Finset.mem_univ j))
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun θ ↦ ?_
  dsimp only
  rw [← lintegral_indicator_const (measurableSet_ne hδ j)]
  refine lintegral_mono fun x ↦ ?_
  by_cases h : δ x = j
  · simp [h]
  · simpa [Set.indicator, h] using hc j θ (δ x) h

/-- **The mean loss tends to zero** for a criterion whose penalty `cₙ` satisfies `cₙ / n → 0`, and
`cₙ → ∞` unless no model contains another one. -/
theorem tendsto_risk (hf : IsKoopmanDarmois ν y) (hm : Function.Injective m)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j))
    (hint : ∀ j, ((m j : Set _) ∩ intrinsicInterior ℝ (naturalSpace ν y)).Nonempty)
    (hL : IsBoundedLoss L) {c : ℕ → ℝ} (hc : Tendsto (fun n : ℕ ↦ c n / n) atTop (𝓝 0))
    (hc' : Tendsto c atTop atTop ∨ ∀ l i, m l ≤ m i → l = i) {δ : ∀ n : ℕ, (Fin n → 𝓧) → J}
    (hδ : ∀ n, Measurable (δ n))
    (hchoice : ∀ (n : ℕ) (x : Fin n → 𝓧) i,
      criterion ν y (c n) (m i) x ≤ criterion ν y (c n) (m (δ n x)) x) :
    Tendsto (fun n ↦ risk ν y α μ L (δ n)) atTop (𝓝 0) := by
  obtain ⟨c₀, C, -, hC⟩ := hL.wrong
  have h1 : ∀ j, Tendsto (fun n ↦ ∫⁻ θ, (Measure.pi fun _ : Fin n ↦ law ν y θ) {x | δ n x ≠ j}
      ∂(μ j)) atTop (𝓝 0) := by
    intro j
    have := (hμ j).isProbabilityMeasure
    have h := tendsto_lintegral_of_dominated_convergence' (μ := μ j) (f := fun _ ↦ 0)
      (F := fun n θ ↦ (Measure.pi fun _ : Fin n ↦ law ν y θ) {x | δ n x ≠ j}) (fun _ ↦ 1)
      (fun n ↦ aemeasurable_pi_law hf (hμ j) (measurableSet_ne (hδ n) j))
      (fun n ↦ ((hμ j).ae_mem hf).mono fun θ hθ ↦ by
        have := isProbabilityMeasure_law hf hθ.2
        exact prob_le_one)
      (by simp) ?_
    · simpa using h
    filter_upwards [ae_mem_intrinsicInterior hf (hμ j) (hint j), (hμ j).ae_mem hf,
      ae_le_of_mem hf (hμ j)] with θ h1 h2 h3
    exact tendsto_measure_ne hf hm h1 h2.1 h3 hc (hc'.imp_right fun h ↦ h j) hchoice
  have h2 : Tendsto (fun n ↦ ∑ j, α j * (C * ∫⁻ θ, (Measure.pi fun _ : Fin n ↦ law ν y θ)
      {x | δ n x ≠ j} ∂(μ j))) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun j _ ↦ ENNReal.Tendsto.const_mul (a := (α j : ℝ≥0∞))
      (ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (h1 j) (Or.inr ENNReal.coe_ne_top))
      (Or.inr ENNReal.coe_ne_top)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n ↦ zero_le)
    fun n ↦ risk_le hL.right (fun j θ i h ↦ (hC j θ i h).2) (hδ n)

/-- (`s1:large-sample`) **Schwarz's procedure is a large-sample version of the Bayes procedures.**
Under the assumptions of Section 2, the rule that maximizes `log M(X₁, …, Xₙ) - ½ kⱼ log n` is
asymptotically optimal, whatever the a priori distribution and the bounded loss function are, if
every model meets the relative interior of `Θ`, as it does when `Θ` is open. The paper does not
state this condition.

The least mean loss tends to zero (`tendsto_iInf_risk`), so that the theorem says that the mean loss
of the procedure does too. This holds for every penalty `kⱼ cₙ` with `cₙ → ∞` and `cₙ / n → 0`
(`tendsto_risk`). What singles out `½ log n` is `penalty_bounded_iff`.

Departure from the paper: the paper derives the procedure from its proposition, whose remainder is
bounded for fixed `Y` only, while for random observations `Y` depends on `n`. The proof shows
instead that the procedure chooses the true model with a probability that tends to one, by bounds
for the likelihood around the true parameter and Chebyshev's inequality. A version of the
proposition with bounds that are uniform in `Y` does not repair the step in general: it needs a
maximum in the relative interior of every model for `Y` near the mean of the statistic, which can
fail when `Θ` is not open. The bounds used here need only an upper bound for the wrong models. -/
theorem schwarz_asymptotically_optimal (hf : IsKoopmanDarmois ν y) (hm : Function.Injective m)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j))
    (hint : ∀ j, ((m j : Set _) ∩ intrinsicInterior ℝ (naturalSpace ν y)).Nonempty)
    (hL : IsBoundedLoss L) {δ : ∀ n : ℕ, (Fin n → 𝓧) → J} (hδ : ∀ n, Measurable (δ n))
    (hchoice : ∀ (n : ℕ) (x : Fin n → 𝓧) i,
      criterion ν y (1 / 2 * Real.log n) (m i) x ≤
        criterion ν y (1 / 2 * Real.log n) (m (δ n x)) x) :
    IsAsymptoticallyOptimal ν y α μ L δ := by
  have h := tendsto_risk (α := α) (c := fun n : ℕ ↦ 1 / 2 * Real.log n) hf hm hμ hint hL
    half_log_div (Or.inl ((Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))) hδ hchoice
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n ↦ zero_le)
    fun n ↦ tsub_le_self

end Schwarz1978
