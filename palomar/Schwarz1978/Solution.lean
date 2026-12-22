module

public import Schwarz1978.Section3.Akaike
public import Schwarz1978.Section3.Counterexamples

/-! # Schwarz 1978: the theorems of the Challenge, proved

Each theorem of `Schwarz1978.Challenge`, word for word, with its proof from the library. -/

@[expose] public section

namespace Schwarz1978Challenge

open Schwarz1978 MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace ENNReal NNReal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {K : ℕ} {ν : Measure 𝓧}
  {y : 𝓧 → EuclideanSpace ℝ (Fin K)}

/-! ## The proposition and its lemmas (Section 3) -/

/-- **Proposition.** `S(Y, n, j) = n sup (Y · θ - b(θ)) - ½ kⱼ log n + R`, where the remainder `R`
is bounded in `n`, for each `Y` for which the supremum over the model `mⱼ ∩ Θ` is attained at a
point of its relative interior. The paper states it for every `Y`; in that generality it is false,
by the two counterexamples below. -/
theorem proposition (hf : IsKoopmanDarmois ν y)
    {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {μ : Measure (EuclideanSpace ℝ (Fin K))}
    (hμ : IsModelPrior (naturalSpace ν y) m μ) {α : ℝ} (hα : 0 < α)
    {Y θ₀ : EuclideanSpace ℝ (Fin K)}
    (hθ₀ : θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y))
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      |S ν y m α μ Y n -
        (n * supLogLikelihood ν y m Y - finrank ℝ m.direction / 2 * Real.log n)| ≤ C :=
  _root_.Schwarz1978.proposition hf hμ hα hθ₀ hmax

/-- When the natural parameter space is open, the hypothesis of the proposition holds exactly for
the `Y` such that no direction `v ≠ 0` of the model has `v · y(x) ≤ v · Y` for almost all `x`. -/
theorem maximum_attained_iff (hf : IsKoopmanDarmois ν y) (hΘ : IsOpen (naturalSpace ν y))
    {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))}
    (hm : ((m : Set _) ∩ naturalSpace ν y).Nonempty) (Y : EuclideanSpace ℝ (Fin K)) :
    (∃ θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y),
      IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) ↔
    ∀ v ∈ m.direction, v ≠ 0 → ¬ ∀ᵐ x ∂ν, ⟪v, y x⟫ ≤ ⟪v, Y⟫ :=
  _root_.Schwarz1978.maximum_attained_iff hf hΘ hm Y

/-- The proposition can fail if the supremum is not attained: for a family of two-valued
observations and an a priori distribution as in Section 2, the remainder is unbounded when all
observations have the same value `x`, so that `Y = y(x)`. -/
theorem proposition_counterexample_not_attained :
    ∃ (ν : Measure Bool) (y : Bool → EuclideanSpace ℝ (Fin 1))
      (μ : Measure (EuclideanSpace ℝ (Fin 1))) (x : Bool),
      IsKoopmanDarmois ν y ∧ naturalSpace ν y = Set.univ ∧
      IsModelPrior (naturalSpace ν y) ⊤ μ ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
        |S ν y ⊤ 1 μ (y x) n - (n * supLogLikelihood ν y ⊤ (y x) - 1 / 2 * Real.log n)| ≤ C :=
  _root_.Schwarz1978.proposition_counterexample_not_attained

/-- The proposition can fail if the supremum is attained only at a boundary point of `Θ`. -/
theorem proposition_counterexample_boundary :
    ∃ (ν : Measure ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 1))
      (μ : Measure (EuclideanSpace ℝ (Fin 1))) (x : ℝ),
      IsKoopmanDarmois ν y ∧ IsModelPrior (naturalSpace ν y) ⊤ μ ∧
      (∃ θ₀ ∈ naturalSpace ν y,
        IsMaxOn (fun θ ↦ ⟪y x, θ⟫ - b ν y θ) (naturalSpace ν y) θ₀) ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
        |S ν y ⊤ 1 μ (y x) n - (n * supLogLikelihood ν y ⊤ (y x) - 1 / 2 * Real.log n)| ≤ C :=
  _root_.Schwarz1978.proposition_counterexample_boundary

/-- **Lemma 1.** If `Y · θ - b(θ)` is `A - λ ‖θ - θ₀‖²` and `μⱼ` is Lebesgue measure on `mⱼ`, the
integral is `αⱼ (π / (n λ))^(kⱼ/2) e^(n A)`, the supremum is `A`, and the proposition holds with
`R = ½ kⱼ log (π / λ) + log αⱼ`. -/
theorem lemma1 {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))}
    {θ₀ : EuclideanSpace ℝ (Fin K)} (hθ₀ : θ₀ ∈ m) {α : ℝ} (hα : 0 < α) (A : ℝ) {l : ℝ}
    (hl : 0 < l) {n : ℕ} (hn : 0 < n) :
    ∫ θ in (m : Set _), α * Real.exp ((A - l * ‖θ - θ₀‖ ^ 2) * n) ∂μHE[finrank ℝ m.direction] =
      α * (Real.pi / (n * l)) ^ ((finrank ℝ m.direction : ℝ) / 2) * Real.exp (n * A) ∧
    sSup ((fun θ ↦ A - l * ‖θ - θ₀‖ ^ 2) '' (m : Set _)) = A ∧
    Real.log (∫ θ in (m : Set _), α * Real.exp ((A - l * ‖θ - θ₀‖ ^ 2) * n)
        ∂μHE[finrank ℝ m.direction]) =
      n * A - finrank ℝ m.direction / 2 * Real.log n +
        (finrank ℝ m.direction / 2 * Real.log (Real.pi / l) + Real.log α) :=
  _root_.Schwarz1978.lemma1 hθ₀ hα A hl hn

/-- **Lemma 2.** If two bounded nonnegative random variables `U` and `V` agree where either exceeds
`ρ`, for some `0 < ρ < sup U`, then `log E(Uⁿ) - log E(Vⁿ) → 0`. The supremum is the essential one:
`U` and `V` may differ arbitrarily where neither exceeds `ρ`, which decides the limit if `U ≤ ρ`
almost surely. -/
theorem lemma2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hU0 : ∀ᵐ ω ∂P, 0 ≤ U ω)
    (hV0 : ∀ᵐ ω ∂P, 0 ≤ V ω) {B : ℝ} (hUB : ∀ᵐ ω ∂P, U ω ≤ B) (hVB : ∀ᵐ ω ∂P, V ω ≤ B) {ρ : ℝ}
    (hρ : 0 < ρ) (hρU : ρ < essSup U P) (hUV : ∀ᵐ ω ∂P, ρ < U ω ∨ ρ < V ω → U ω = V ω) :
    Tendsto (fun n : ℕ ↦ Real.log (∫ ω, U ω ^ n ∂P) - Real.log (∫ ω, V ω ^ n ∂P)) atTop
      (𝓝 0) :=
  _root_.Schwarz1978.lemma2 hU hV hU0 hV0 hUB hVB hρ hρU hUV

/-- **Lemma 3.** For some `0 < ρ < e^A`, where `A = sup (Y · θ - b(θ))`, and some positive `λ₁` and
`λ₂`, wherever `exp (Y · θ - b(θ)) > ρ` in the model, except at the point `θ₀` where the maximum is
attained, `A - λ₁ ‖θ - θ₀‖² < Y · θ - b(θ) < A - λ₂ ‖θ - θ₀‖²`. At `θ₀`, which the paper does not
except, the three terms are equal. The hypothesis on `Y` is that of the proposition. -/
theorem lemma3 (hf : IsKoopmanDarmois ν y)
    {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {Y θ₀ : EuclideanSpace ℝ (Fin K)}
    (hθ₀ : θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y))
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    ∃ ρ l₁ l₂ : ℝ, 0 < ρ ∧ ρ < Real.exp (supLogLikelihood ν y m Y) ∧ 0 < l₁ ∧ 0 < l₂ ∧
      ∀ θ ∈ (m : Set _) ∩ naturalSpace ν y, ρ < Real.exp (⟪Y, θ⟫ - b ν y θ) → θ ≠ θ₀ →
        supLogLikelihood ν y m Y - l₁ * ‖θ - θ₀‖ ^ 2 < ⟪Y, θ⟫ - b ν y θ ∧
        ⟪Y, θ⟫ - b ν y θ < supLogLikelihood ν y m Y - l₂ * ‖θ - θ₀‖ ^ 2 :=
  _root_.Schwarz1978.lemma3 hf hθ₀ hmax

/-! ## The Bayes solution and its large-sample version (Sections 1 and 2) -/

variable {J : Type*} [Fintype J] {m : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {α : J → ℝ≥0}
  {μ : J → Measure (EuclideanSpace ℝ (Fin K))}

/-- **The Bayes solution** (p. 462). With a fixed penalty for guessing the wrong model, a rule is a
Bayes solution if and only if, with probability one, it chooses a `j` that maximizes `S(Y, n, j)`.
-/
theorem bayes_solution [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hα : ∀ j, 0 < α j) {c : ℝ≥0}
    (hc : 0 < c) {n : ℕ} {δ : (Fin n → 𝓧) → J} (hδ : Measurable δ) :
    IsBayesSolution ν y α μ (fun j _ i ↦ if i = j then 0 else (c : ℝ≥0∞)) δ ↔
      ∀ θ ∈ naturalSpace ν y, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ law ν y θ), ∀ j,
        S ν y (m j) (α j) (μ j) (average y x) n ≤
          S ν y (m (δ x)) (α (δ x)) (μ (δ x)) (average y x) n :=
  _root_.Schwarz1978.bayes_solution hf hμ hα hc hδ

/-- **The term `½ kⱼ log n`** (p. 461). Among the criteria `n sup (Y · θ - b(θ)) - kⱼ cₙ`, those
with `cₙ = ½ log n` up to a bounded amount, and no others, stay within a bounded distance of `S(Y,
n, j)`, for a model of positive dimension and fixed `Y` as in the proposition. Akaike's `cₙ = 1`
does not. That no other penalty will do is an addition to the paper. -/
theorem penalty_bounded_iff (hf : IsKoopmanDarmois ν y)
    {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {μ : Measure (EuclideanSpace ℝ (Fin K))}
    (hμ : IsModelPrior (naturalSpace ν y) m μ) {α : ℝ} (hα : 0 < α)
    (hk : 0 < finrank ℝ m.direction) {Y θ₀ : EuclideanSpace ℝ (Fin K)}
    (hθ₀ : θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y))
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) (c : ℕ → ℝ) :
    (∃ C : ℝ, ∀ n : ℕ, 0 < n →
      |S ν y m α μ Y n - (n * supLogLikelihood ν y m Y - finrank ℝ m.direction * c n)| ≤ C) ↔
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → |c n - 1 / 2 * Real.log n| ≤ C :=
  _root_.Schwarz1978.penalty_bounded_iff hf hμ hα hk hθ₀ hmax c

/-- **The procedure as a large-sample version of the Bayes solution** (pp. 461-462). For fixed `Y`
as in the proposition and all large `n`, a model that maximizes `S(Y, n, j)` also maximizes `n sup
(Y · θ - b(θ)) - ½ kⱼ log n`. For fixed `Y` the same holds for each penalty `kⱼ cₙ` with `cₙ > 0`
and `cₙ / n → 0`, Akaike's included; the procedures differ for random observations, below. -/
theorem bayes_eventually_schwarz (hf : IsKoopmanDarmois ν y)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hα : ∀ j, 0 < α j)
    {Y : EuclideanSpace ℝ (Fin K)}
    (hY : ∀ j, ∃ θ₀ ∈ intrinsicInterior ℝ ((m j : Set _) ∩ naturalSpace ν y),
      IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m j : Set _) ∩ naturalSpace ν y) θ₀) :
    ∀ᶠ n : ℕ in atTop, ∀ j,
      (∀ i, S ν y (m i) (α i) (μ i) Y n ≤ S ν y (m j) (α j) (μ j) Y n) →
      ∀ i, n * supLogLikelihood ν y (m i) Y - finrank ℝ (m i).direction / 2 * Real.log n ≤
        n * supLogLikelihood ν y (m j) Y - finrank ℝ (m j).direction / 2 * Real.log n :=
  _root_.Schwarz1978.bayes_eventually_schwarz hf hμ hα hY

/-- **Bayes estimators and maximum likelihood** (p. 461). Within one model, for an a priori
distribution `μ` that vanishes on no relatively open part of the model, the mean of the a posteriori
distribution, the Bayes estimator for the squared error, tends to the maximum likelihood estimator,
for fixed `Y` for which there is one. -/
theorem bayes_estimator_tendsto (hf : IsKoopmanDarmois ν y)
    {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {μ : Measure (EuclideanSpace ℝ (Fin K))}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ θ ∂μ, θ ∈ (m : Set _) ∩ naturalSpace ν y)
    (hpos : ∀ s : Set (EuclideanSpace ℝ (Fin K)), IsOpen s →
      (s ∩ ((m : Set _) ∩ naturalSpace ν y)).Nonempty → μ s ≠ 0)
    {Y θ₀ : EuclideanSpace ℝ (Fin K)}
    (hθ₀ : θ₀ ∈ (m : Set _) ∩ naturalSpace ν y)
    (hmax : IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) :
    Tendsto (fun n : ℕ ↦ (∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂μ)⁻¹ •
      ∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) • θ ∂μ) atTop (𝓝 θ₀) :=
  _root_.Schwarz1978.bayes_estimator_tendsto hf hμ hpos hθ₀ hmax

/-! ## The comparison with Akaike's criterion (Section 3) -/

variable [MeasurableSpace J] [MeasurableSingletonClass J]

/-- **Schwarz's procedure is asymptotically optimal**, for random observations and every loss
function that stays between two positive bounds for the wrong guesses, if every model meets the
relative interior of the natural parameter space, as it does when this space is open. The paper does
not state this condition. The least mean loss tends to zero, so that the theorem says that the mean
loss of the procedure does too. This holds for every penalty `kⱼ cₙ` with `cₙ → ∞` and `cₙ / n → 0`;
`penalty_bounded_iff` singles out `½ log n`. -/
theorem schwarz_asymptotically_optimal (hf : IsKoopmanDarmois ν y) (hm : Function.Injective m)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j))
    (hint : ∀ j, ((m j : Set _) ∩ intrinsicInterior ℝ (naturalSpace ν y)).Nonempty)
    {L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞} (hL : IsBoundedLoss L)
    {δ : ∀ n : ℕ, (Fin n → 𝓧) → J} (hδ : ∀ n, Measurable (δ n))
    (hchoice : ∀ (n : ℕ) (x : Fin n → 𝓧) i,
      criterion ν y (1 / 2 * Real.log n) (m i) x ≤
        criterion ν y (1 / 2 * Real.log n) (m (δ n x)) x) :
    IsAsymptoticallyOptimal ν y α μ L δ :=
  _root_.Schwarz1978.schwarz_asymptotically_optimal hf hm hμ hint hL hδ hchoice

/-- **Akaike's criterion is not asymptotically optimal** (p. 463) when one of the models contains
another one. The paper states this without a condition; with this definition of optimality, the
criterion is asymptotically optimal when no model contains another one. As above, every model is
assumed to meet the relative interior of the natural parameter space. -/
theorem akaike_asymptotically_optimal_iff (hf : IsKoopmanDarmois ν y) (hm : Function.Injective m)
    (hμ : ∀ j, IsModelPrior (naturalSpace ν y) (m j) (μ j)) (hα : ∀ j, 0 < α j)
    (hint : ∀ j, ((m j : Set _) ∩ intrinsicInterior ℝ (naturalSpace ν y)).Nonempty)
    {L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞} (hL : IsBoundedLoss L)
    {δ : ∀ n : ℕ, (Fin n → 𝓧) → J} (hδ : ∀ n, Measurable (δ n))
    (hchoice : ∀ (n : ℕ) (x : Fin n → 𝓧) i,
      criterion ν y 1 (m i) x ≤ criterion ν y 1 (m (δ n x)) x) :
    IsAsymptoticallyOptimal ν y α μ L δ ↔ ∀ i j, m i ≤ m j → i = j :=
  _root_.Schwarz1978.akaike_asymptotically_optimal_iff hf hm hμ hα hint hL hδ hchoice

end Schwarz1978Challenge
