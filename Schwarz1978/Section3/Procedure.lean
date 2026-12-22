module

public import Schwarz1978.Section3.Proposition

/-!
# The procedure for fixed `Y` (Section 1, p. 461, Section 2, p. 462, and Section 3, p. 463)

The proposition turns the Bayes solution, which chooses the largest `S(Y, n, j)`, into the procedure
that chooses the largest `n sup (Y · θ - b(θ)) - ½ kⱼ log n`.

## Main results

* `penalty_bounded_iff`: the penalty `½ kⱼ log n` is the only one, up to a bounded amount, that
  stays within a bounded distance of `S(Y, n, j)`.
* `eventually_criterion_le_iff`: for fixed `Y` and large `n`, a criterion with a penalty `kⱼ cₙ`
  prefers the model with the larger supremum and, between two models with the same supremum, the one
  of the smaller dimension.
* `bayes_eventually_schwarz`: for fixed `Y` and large `n`, the choice of the Bayes solution
  maximizes Schwarz's criterion.
* `criteria_eventually_agree`: for fixed `Y` and large `n`, Schwarz's and Akaike's criteria choose
  the same models.
* `other_losses`: the Bayes solution for other loss functions. -/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace ENNReal NNReal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {K : ℕ} {ν : Measure 𝓧}
  {y : 𝓧 → EuclideanSpace ℝ (Fin K)}

/-! ### The term `½ kⱼ log n` -/

/-- (`s1:penalty`) **The term `½ kⱼ log n`**. Among the criteria `n sup (Y · θ - b(θ)) - kⱼ cₙ`,
those with `cₙ = ½ log n` up to a bounded amount, and no others, stay within a bounded distance of
`S(Y, n, j)`, for a model of positive dimension and fixed `Y` as in the proposition. That no other
penalty will do is an addition to the paper. -/
theorem penalty_bounded_iff (hf : IsKoopmanDarmois ν y)
    {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {μ : Measure (EuclideanSpace ℝ (Fin K))}
    (hμ : IsModelPrior (naturalSpace ν y) m μ) {α : ℝ} (hα : 0 < α)
    (hk : 0 < finrank ℝ m.direction) {Y θ₀ : EuclideanSpace ℝ (Fin K)}
    (hθ₀ : θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y))
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) (c : ℕ → ℝ) :
    (∃ C : ℝ, ∀ n : ℕ, 0 < n →
      |S ν y m α μ Y n - (n * supLogLikelihood ν y m Y - finrank ℝ m.direction * c n)| ≤ C) ↔
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → |c n - 1 / 2 * Real.log n| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := proposition hf hμ hα hθ₀ hmax
  have hk' : (0 : ℝ) < finrank ℝ m.direction := by exact_mod_cast hk
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨(C + C₀) / finrank ℝ m.direction, fun n hn ↦ ?_⟩
    have h1 := abs_le.1 (hC n hn)
    have h2 := abs_le.1 (hC₀ n hn)
    rw [abs_le, ← neg_div, div_le_iff₀ hk', le_div_iff₀ hk']
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · rintro ⟨C, hC⟩
    refine ⟨C₀ + finrank ℝ m.direction * C, fun n hn ↦ ?_⟩
    have h1 := abs_le.1 (hC n hn)
    have h2 := abs_le.1 (hC₀ n hn)
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Comparisons for large `n` -/

theorem tendsto_mul_sub_log {a : ℝ} (ha : 0 < a) (d : ℝ) :
    Tendsto (fun n : ℕ ↦ n * a - d / 2 * Real.log n) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ a - d / 2 * (Real.log n / n)) atTop (𝓝 a) := by
    simpa using (h1.const_mul (d / 2)).const_sub a
  refine (tendsto_natCast_atTop_atTop.atTop_mul_pos ha h2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- For a penalty `cₙ > 0` with `cₙ / n → 0` and large `n`, `n a - k c ≤ n a' - k' c` holds if and
only if `a < a'`, or `a = a'` and `k' ≤ k`. -/
theorem eventually_le_iff {c : ℕ → ℝ} (hc : ∀ᶠ n in atTop, 0 < c n)
    (hc' : Tendsto (fun n : ℕ ↦ c n / n) atTop (𝓝 0)) (a a' : ℝ) (k k' : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n * a - k * c n ≤ n * a' - k' * c n ↔ a < a' ∨ a = a' ∧ k' ≤ k) := by
  have key : ∀ {a a' : ℝ} (k k' : ℕ), a < a' → ∀ᶠ n : ℕ in atTop,
      n * a - k * c n < n * a' - k' * c n := by
    intro a a' k k' h
    have h2 : Tendsto (fun n : ℕ ↦ ((k' : ℝ) - k) * (c n / n)) atTop (𝓝 0) := by
      simpa using hc'.const_mul ((k' : ℝ) - k)
    filter_upwards [h2.eventually_lt_const (sub_pos.2 h), eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h3 := mul_lt_mul_of_pos_left hn hn'
    have h4 : (n : ℝ) * (((k' : ℝ) - k) * (c n / n)) = (k' - k) * c n := by field_simp
    rw [h4] at h3
    linarith
  rcases lt_trichotomy a a' with h | rfl | h
  · filter_upwards [key k k' h] with n hn
    exact iff_of_true hn.le (Or.inl h)
  · filter_upwards [hc] with n hn
    simp only [lt_irrefl, true_and, false_or, sub_le_sub_iff_left]
    rw [mul_le_mul_iff_left₀ hn, Nat.cast_le]
  · filter_upwards [key k' k h] with n hn
    exact iff_of_false (not_le.2 hn) (by rintro (h' | ⟨h', -⟩) <;> linarith)

theorem half_log_pos : ∀ᶠ n : ℕ in atTop, 0 < 1 / 2 * Real.log n := by
  filter_upwards [eventually_gt_atTop 1] with n hn
  have := Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
  positivity

theorem half_log_div : Tendsto (fun n : ℕ ↦ 1 / 2 * Real.log n / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  simpa only [mul_div_assoc, mul_zero] using h1.const_mul (1 / 2)

variable {J : Type*} [Fintype J] {m : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {α : J → ℝ≥0}
  {μ : J → Measure (EuclideanSpace ℝ (Fin K))} {Y : EuclideanSpace ℝ (Fin K)}

/-- (`s3:parsimony`) **The principle of parsimony.** For fixed `Y` and large `n`, a criterion with a
penalty `kⱼ cₙ`, where `cₙ > 0` and `cₙ / n → 0`, prefers the model with the larger supremum and,
between two models with the same supremum, the one of the smaller dimension. Schwarz's criterion has
`cₙ = ½ log n`, and Akaike's has `cₙ = 1`. -/
theorem eventually_criterion_le_iff {c : ℕ → ℝ} (hc : ∀ᶠ n in atTop, 0 < c n)
    (hc' : Tendsto (fun n : ℕ ↦ c n / n) atTop (𝓝 0)) (ν : Measure 𝓧)
    (y : 𝓧 → EuclideanSpace ℝ (Fin K)) (m : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin K)))
    (Y : EuclideanSpace ℝ (Fin K)) :
    ∀ᶠ n : ℕ in atTop, ∀ i j,
      (n * supLogLikelihood ν y (m i) Y - finrank ℝ (m i).direction * c n ≤
        n * supLogLikelihood ν y (m j) Y - finrank ℝ (m j).direction * c n ↔
      supLogLikelihood ν y (m i) Y < supLogLikelihood ν y (m j) Y ∨
        supLogLikelihood ν y (m i) Y = supLogLikelihood ν y (m j) Y ∧
          finrank ℝ (m j).direction ≤ finrank ℝ (m i).direction) :=
  eventually_all.2 fun _ ↦ eventually_all.2 fun _ ↦ eventually_le_iff hc hc' _ _ _ _

/-- For fixed `Y` and large `n`, Schwarz's and Akaike's criteria choose the same models. -/
theorem criteria_eventually_agree (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K))
    (m : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))) (Y : EuclideanSpace ℝ (Fin K)) :
    ∀ᶠ n : ℕ in atTop, ∀ j,
      (∀ i, n * supLogLikelihood ν y (m i) Y - finrank ℝ (m i).direction * (1 / 2 * Real.log n) ≤
        n * supLogLikelihood ν y (m j) Y - finrank ℝ (m j).direction * (1 / 2 * Real.log n)) ↔
      ∀ i, n * supLogLikelihood ν y (m i) Y - finrank ℝ (m i).direction * (1 : ℝ) ≤
        n * supLogLikelihood ν y (m j) Y - finrank ℝ (m j).direction * (1 : ℝ) := by
  filter_upwards [eventually_criterion_le_iff half_log_pos half_log_div ν y m Y,
    eventually_criterion_le_iff (c := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ one_pos)
      tendsto_one_div_atTop_nhds_zero_nat ν y m Y] with n h1 h2 j
  exact forall_congr' fun i ↦ (h1 i j).trans (h2 i j).symm

/-- For fixed `Y` as in the proposition and large `n`, `S(Y, n, i) ≤ S(Y, n, j)` only if the model
`j` has the larger supremum, or the same one and at most the same dimension. -/
theorem eventually_of_S_le (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hα : ∀ j, 0 < α j)
    (hY : ∀ j, ∃ θ₀ ∈ intrinsicInterior ℝ ((m j : Set _) ∩ naturalSpace ν y),
      IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m j : Set _) ∩ naturalSpace ν y) θ₀) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ i j, S ν y (m i) (α i) (μ i) Y n ≤ S ν y (m j) (α j) (μ j) Y n + B →
      supLogLikelihood ν y (m i) Y < supLogLikelihood ν y (m j) Y ∨
        supLogLikelihood ν y (m i) Y = supLogLikelihood ν y (m j) Y ∧
          finrank ℝ (m j).direction ≤ finrank ℝ (m i).direction := by
  refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
  obtain ⟨θi, hθi, hmaxi⟩ := hY i
  obtain ⟨θj, hθj, hmaxj⟩ := hY j
  obtain ⟨Ci, hCi⟩ := proposition hf (hμ i) (α := α i) (by exact_mod_cast hα i) hθi hmaxi
  obtain ⟨Cj, hCj⟩ := proposition hf (hμ j) (α := α j) (by exact_mod_cast hα j) hθj hmaxj
  by_cases hlex : supLogLikelihood ν y (m i) Y < supLogLikelihood ν y (m j) Y ∨
      supLogLikelihood ν y (m i) Y = supLogLikelihood ν y (m j) Y ∧
        finrank ℝ (m j).direction ≤ finrank ℝ (m i).direction
  · exact Eventually.of_forall fun _ _ ↦ hlex
  · -- otherwise `S(Y, n, i) - S(Y, n, j)` tends to infinity
    push Not at hlex
    have hdiv : Tendsto (fun n : ℕ ↦
        n * (supLogLikelihood ν y (m i) Y - supLogLikelihood ν y (m j) Y) -
          ((finrank ℝ (m i).direction : ℝ) - finrank ℝ (m j).direction) / 2 * Real.log n)
        atTop atTop := by
      rcases hlex.1.lt_or_eq with h | h
      · exact tendsto_mul_sub_log (sub_pos.2 h) _
      · have hd : (finrank ℝ (m i).direction : ℝ) < finrank ℝ (m j).direction := by
          exact_mod_cast hlex.2 h.symm
        have h1 : Tendsto (fun n : ℕ ↦ ((finrank ℝ (m j).direction : ℝ) -
            finrank ℝ (m i).direction) / 2 * Real.log n) atTop atTop :=
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
            (by linarith)
        refine h1.congr fun n ↦ ?_
        rw [h]; ring
    filter_upwards [hdiv.eventually_gt_atTop (Ci + Cj + B), eventually_gt_atTop 0] with n hn hn0 hS
    have h1 := abs_le.1 (hCi n hn0)
    have h2 := abs_le.1 (hCj n hn0)
    exfalso
    linarith [h1.1, h2.2]

/-- (`s1:procedure`) **The procedure as a large-sample version of the Bayes solution**. For fixed
`Y` as in the proposition and all large `n`, a model that maximizes `S(Y, n, j)` also maximizes `n
sup (Y · θ - b(θ)) - ½ kⱼ log n`. -/
theorem bayes_eventually_schwarz (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hα : ∀ j, 0 < α j)
    (hY : ∀ j, ∃ θ₀ ∈ intrinsicInterior ℝ ((m j : Set _) ∩ naturalSpace ν y),
      IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m j : Set _) ∩ naturalSpace ν y) θ₀) :
    ∀ᶠ n : ℕ in atTop, ∀ j,
      (∀ i, S ν y (m i) (α i) (μ i) Y n ≤ S ν y (m j) (α j) (μ j) Y n) →
      ∀ i, n * supLogLikelihood ν y (m i) Y - finrank ℝ (m i).direction / 2 * Real.log n ≤
        n * supLogLikelihood ν y (m j) Y - finrank ℝ (m j).direction / 2 * Real.log n := by
  filter_upwards [eventually_of_S_le hf hμ hα hY 0,
    eventually_criterion_le_iff half_log_pos half_log_div ν y m Y] with n h1 h2 j hj i
  have h3 := (h2 i j).2 (h1 i j (by simpa using hj i))
  calc _ = n * supLogLikelihood ν y (m i) Y -
        finrank ℝ (m i).direction * (1 / 2 * Real.log n) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

/-- (`s2:other-losses`) **Other loss functions.** Let the loss depend on `θ` and on the guess,
vanish for the right guess and stay between two fixed positive bounds for all wrong ones. For fixed
`Y` as in the proposition, if one model `j` is preferred by Schwarz's criterion to all others for
large `n`, that is, has a larger supremum than each other model, or the same one and a smaller
dimension, then for all large `n` it also has a smaller a posteriori expected loss (up to the common
factor of the a posteriori distribution) than each other guess.

The paper states this without a condition on `Y`. With two models that tie, it fails: if the loss
for confusing the two is much larger than the others, the best guess can be a third model, which has
neither the largest supremum nor the largest criterion. For random observations,
`schwarz_asymptotically_optimal` holds for all these losses. -/
theorem other_losses (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hα : ∀ j, 0 < α j)
    (hY : ∀ j, ∃ θ₀ ∈ intrinsicInterior ℝ ((m j : Set _) ∩ naturalSpace ν y),
      IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m j : Set _) ∩ naturalSpace ν y) θ₀)
    {L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞} (hL : IsBoundedLoss L) {j : J}
    (hj : ∀ i ≠ j, supLogLikelihood ν y (m i) Y < supLogLikelihood ν y (m j) Y ∨
      supLogLikelihood ν y (m i) Y = supLogLikelihood ν y (m j) Y ∧
        finrank ℝ (m j).direction < finrank ℝ (m i).direction) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≠ j,
      ∑ l, α l * ∫⁻ θ, L l θ j * ENNReal.ofReal (Real.exp ((⟪Y, θ⟫ - b ν y θ) * n)) ∂(μ l) <
      ∑ l, α l * ∫⁻ θ, L l θ i * ENNReal.ofReal (Real.exp ((⟪Y, θ⟫ - b ν y θ) * n)) ∂(μ l) := by
  classical
  obtain ⟨c, C, hc, hbd⟩ := hL.wrong
  have hc' : (0 : ℝ) < c := hc
  have hC : (0 : ℝ) ≤ C := C.2
  -- the integrals, as real numbers
  set I : J → ℕ → ℝ := fun l n ↦ ∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂(μ l) with hI
  have hint : ∀ l (n : ℕ),
      Integrable (fun θ ↦ Real.exp ((⟪Y, θ⟫ - b ν y θ) * n)) (μ l) := fun l n ↦ by
    obtain ⟨θ₀, -, hmax⟩ := hY l
    exact integrable_exp_mul hf (hμ l) hmax n
  have hIpos : ∀ l n, 0 < I l n := fun l n ↦ by
    have := (hμ l).isProbabilityMeasure
    exact integral_exp_pos (hint l n)
  have hIl : ∀ l (n : ℕ), ∫⁻ θ, ENNReal.ofReal (Real.exp ((⟪Y, θ⟫ - b ν y θ) * n)) ∂(μ l) =
      ENNReal.ofReal (I l n) := fun l n ↦
    (ofReal_integral_eq_lintegral_ofReal (hint l n)
      (Eventually.of_forall fun θ ↦ (Real.exp_pos _).le)).symm
  have hSI : ∀ l n, S ν y (m l) (α l) (μ l) Y n = Real.log (α l * I l n) := fun l n ↦
    S_eq_log hf (hμ l) _ Y n
  -- the weights of the other models are small compared with that of `j`
  set N : ℝ := (Fintype.card J : ℝ) with hN
  have hNpos : 0 < N := by
    have : Nonempty J := ⟨j⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  set B : ℝ := Real.log (N * (C + 1) / c) with hB
  filter_upwards [eventually_of_S_le hf hμ hα hY B] with n hn i hij
  have hwl : ∀ l ≠ j, N * (C + 1) * (α l * I l n) < c * (α j * I j n) := by
    intro l hl
    by_contra hle
    have h1 : S ν y (m j) (α j) (μ j) Y n ≤ S ν y (m l) (α l) (μ l) Y n + B := by
      have hαj : (0 : ℝ) < α j := hα j
      have hαl : (0 : ℝ) < α l := hα l
      have hIj := hIpos j n
      have hIl' := hIpos l n
      rw [hSI, hSI, hB, ← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [mul_div_assoc', le_div_iff₀ hc']
      linarith [not_lt.1 hle]
    rcases hn j l h1 with h2 | ⟨h2, h3⟩
    · rcases hj l hl with h4 | ⟨h4, -⟩ <;> linarith
    · rcases hj l hl with h4 | ⟨-, h4⟩
      · linarith
      · omega
  -- the loss of the guess `j`
  have hup : ∑ l, α l * ∫⁻ θ, L l θ j * ENNReal.ofReal (Real.exp ((⟪Y, θ⟫ - b ν y θ) * n)) ∂(μ l) ≤
      ∑ l ∈ Finset.univ.erase j, ENNReal.ofReal (C * (α l * I l n)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [hL.right, zero_mul, lintegral_zero, mul_zero, zero_add]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hlj : j ≠ l := (Finset.ne_of_mem_erase hl).symm
    calc α l * ∫⁻ θ, L l θ j * ENNReal.ofReal (Real.exp ((⟪Y, θ⟫ - b ν y θ) * n)) ∂(μ l)
        ≤ α l * ∫⁻ θ, C * ENNReal.ofReal (Real.exp ((⟪Y, θ⟫ - b ν y θ) * n)) ∂(μ l) := by
          gcongr with θ; exact (hbd l θ j hlj).2
      _ = ENNReal.ofReal (C * (α l * I l n)) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, hIl,
            ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (NNReal.coe_nonneg (α l)),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
          ring
  -- the loss of the guess `i`
  have hlo : ENNReal.ofReal (c * (α j * I j n)) ≤
      ∑ l, α l * ∫⁻ θ, L l θ i * ENNReal.ofReal (Real.exp ((⟪Y, θ⟫ - b ν y θ) * n)) ∂(μ l) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun l ↦ α l * ∫⁻ θ, L l θ i *
      ENNReal.ofReal (Real.exp ((⟪Y, θ⟫ - b ν y θ) * n)) ∂(μ l)) (fun _ _ ↦ zero_le)
      (Finset.mem_univ j))
    calc ENNReal.ofReal (c * (α j * I j n))
        = α j * ∫⁻ θ, c * ENNReal.ofReal (Real.exp ((⟪Y, θ⟫ - b ν y θ) * n)) ∂(μ j) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, hIl,
            ENNReal.ofReal_mul hc'.le, ENNReal.ofReal_mul (NNReal.coe_nonneg (α j)),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
          ring
      _ ≤ _ := by gcongr with θ; exact (hbd j θ i hij).1
  refine hup.trans_lt (lt_of_lt_of_le ?_ hlo)
  rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦
    mul_nonneg hC (mul_nonneg (NNReal.coe_nonneg (α l)) (hIpos l n).le)]
  have hαj : (0 : ℝ) < α j := hα j
  refine (ENNReal.ofReal_lt_ofReal_iff (by have := hIpos j n; positivity)).2 ?_
  have h5 : ∀ l ∈ Finset.univ.erase j, C * (α l * I l n) ≤ c * (α j * I j n) / N := by
    intro l hl
    rw [le_div_iff₀ hNpos]
    have h6 := hwl l (Finset.ne_of_mem_erase hl)
    have h7 : 0 ≤ (α l : ℝ) * I l n := mul_nonneg (NNReal.coe_nonneg (α l)) (hIpos l n).le
    nlinarith [mul_nonneg hNpos.le h7]
  refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ _ h5) ?_
  have hcard : ((Finset.univ.erase j).card : ℝ) < N := by
    rw [hN]
    exact_mod_cast Finset.card_lt_univ_of_notMem (Finset.notMem_erase j Finset.univ)
  rw [nsmul_eq_mul]
  have h8 : 0 < c * (α j * I j n) / N := by have := hIpos j n; positivity
  calc _ < N * (c * (α j * I j n) / N) := mul_lt_mul_of_pos_right hcard h8
    _ = _ := by field_simp

end Schwarz1978
