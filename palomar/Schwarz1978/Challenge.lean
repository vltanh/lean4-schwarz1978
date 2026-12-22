module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Schwarz 1978: the statements of record

The main results of G. Schwarz, "Estimating the dimension of a model", Annals of Statistics 6
(1978), 461-464, <https://doi.org/10.1214/aos/1176344136>, with `sorry` proofs, importing only
Mathlib. -/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace ENNReal NNReal

-- BEGIN SHARED DEFINITIONS

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {K : ℕ}

/-- `b(θ) = log ∫ exp (θ · y(x)) dν(x)`, which makes `exp (θ · y(x) - b(θ))` a probability density
with respect to `ν`. -/
noncomputable def b (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K))
    (θ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  Real.log (∫ x, Real.exp ⟪θ, y x⟫ ∂ν)

/-- The natural parameter space `Θ`: the parameters for which `exp (θ · y(x))` has a finite
integral. -/
def naturalSpace (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) :
    Set (EuclideanSpace ℝ (Fin K)) :=
  {θ | Integrable (fun x ↦ Real.exp ⟪θ, y x⟫) ν}

/-- The density `f(x, θ) = exp (θ · y(x) - b(θ))` of one observation. -/
noncomputable def f (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) (x : 𝓧)
    (θ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  Real.exp (⟪θ, y x⟫ - b ν y θ)

/-- The law of one observation: the measure with density `f(x, θ)` with respect to `ν`. -/
noncomputable def law (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K))
    (θ : EuclideanSpace ℝ (Fin K)) : Measure 𝓧 :=
  ν.withDensity fun x ↦ ENNReal.ofReal (f ν y x θ)

/-- The averaged statistic `Y = (1/n) ∑ y(Xᵢ)`. -/
noncomputable def average (y : 𝓧 → EuclideanSpace ℝ (Fin K)) {n : ℕ} (x : Fin n → 𝓧) :
    EuclideanSpace ℝ (Fin K) :=
  (n : ℝ)⁻¹ • ∑ i, y (x i)

/-- The base measure and the statistic of a Koopman–Darmois family with a `K`-dimensional statistic:
the measure is not zero, the statistic is measurable, and no linear function of it, except zero, is
constant almost everywhere. The last condition makes the covariance matrix of `y` positive definite,
as the paper uses it on p. 463. -/
structure IsKoopmanDarmois (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) : Prop where
  ne_zero : ν ≠ 0
  measurable : Measurable y
  full : ∀ v ≠ 0, ∀ c : ℝ, ¬ ∀ᵐ x ∂ν, ⟪v, y x⟫ = c

/-- The assumption on the conditional a priori distribution `μ` of the parameter, given a model
`m ∩ Θ` with an affine subspace `m` of dimension `k`: `μ` is a probability measure on `m ∩ Θ` with a
density with respect to the `k`-dimensional Lebesgue measure, bounded and locally bounded away from
zero throughout `m ∩ Θ`. -/
structure IsModelPrior (Θ : Set (EuclideanSpace ℝ (Fin K)))
    (m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))) (μ : Measure (EuclideanSpace ℝ (Fin K))) :
    Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  exists_density : ∃ g : EuclideanSpace ℝ (Fin K) → ℝ≥0∞, Measurable g ∧
    μ = (μHE[finrank ℝ m.direction].restrict (m ∩ Θ)).withDensity g ∧
    (∃ C : ℝ≥0, ∀ θ ∈ (m : Set _) ∩ Θ, g θ ≤ C) ∧
    ∀ θ ∈ (m : Set _) ∩ Θ, ∃ c : ℝ≥0, 0 < c ∧ ∀ᶠ θ' in 𝓝[(m : Set _) ∩ Θ] θ, c ≤ g θ'

/-- `S(Y, n, j) = log ∫ αⱼ exp ((Y · θ - b(θ)) n) dμⱼ(θ)`, the integral over the model `mⱼ ∩ Θ`. Its
value is `0` if the integral diverges. -/
noncomputable def S (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K))
    (m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))) (α : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin K))) (Y : EuclideanSpace ℝ (Fin K)) (n : ℕ) : ℝ :=
  Real.log (∫ θ in (m : Set _) ∩ naturalSpace ν y, α * Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) ∂μ)

/-- The supremum of `Y · θ - b(θ)` over the model `m ∩ Θ`. Its value is `0` if the function is
unbounded. -/
noncomputable def supLogLikelihood (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K))
    (m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))) (Y : EuclideanSpace ℝ (Fin K)) : ℝ :=
  sSup ((fun θ ↦ ⟪Y, θ⟫ - b ν y θ) '' ((m : Set _) ∩ naturalSpace ν y))

/-- `M(X₁, …, Xₙ)`: the supremum of the likelihood `∏ f(Xᵢ, θ)` over the model `m ∩ Θ`. -/
noncomputable def maxLikelihood (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K))
    (m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))) {n : ℕ} (x : Fin n → 𝓧) : ℝ≥0∞ :=
  ⨆ θ ∈ (m : Set _) ∩ naturalSpace ν y, ∏ i, ENNReal.ofReal (f ν y (x i) θ)

/-- The criterion `log M(X₁, …, Xₙ) - k c`, where `k` is the dimension of the model. Akaike's
criterion has `c = 1`, and Schwarz's has `c = ½ log n`. -/
noncomputable def criterion (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) (c : ℝ)
    (m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))) {n : ℕ} (x : Fin n → 𝓧) : EReal :=
  ENNReal.log (maxLikelihood ν y m x) - ((finrank ℝ m.direction * c : ℝ) : EReal)

variable {J : Type*} [Fintype J]

/-- The mean loss of a rule `δ` that guesses a model from `n` observations. The model `j` has the
probability `αⱼ`, the parameter `θ` has the law `μⱼ` given the model, the observations are
independent with the density `f(x, θ)`, and `L j θ i` is the loss for the guess `i`. The weights
`αⱼ` need not sum to one. -/
noncomputable def risk (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) (α : J → ℝ≥0)
    (μ : J → Measure (EuclideanSpace ℝ (Fin K)))
    (L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞) {n : ℕ} (δ : (Fin n → 𝓧) → J) : ℝ≥0∞ :=
  ∑ j, α j * ∫⁻ θ, ∫⁻ x, L j θ (δ x) ∂(Measure.pi fun _ : Fin n ↦ law ν y θ) ∂(μ j)

/-- A loss function that vanishes for the right guess and stays between two fixed positive bounds
for all wrong ones. -/
structure IsBoundedLoss (L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞) : Prop where
  measurable : ∀ j i, Measurable fun θ ↦ L j θ i
  right : ∀ j θ, L j θ j = 0
  wrong : ∃ c C : ℝ≥0, 0 < c ∧ ∀ j θ i, i ≠ j → c ≤ L j θ i ∧ L j θ i ≤ C

variable [MeasurableSpace J]

/-- A Bayes solution: a measurable rule whose mean loss is the least of all measurable rules. -/
def IsBayesSolution (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) (α : J → ℝ≥0)
    (μ : J → Measure (EuclideanSpace ℝ (Fin K)))
    (L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞) {n : ℕ} (δ : (Fin n → 𝓧) → J) : Prop :=
  Measurable δ ∧ ∀ δ' : (Fin n → 𝓧) → J, Measurable δ' → risk ν y α μ L δ ≤ risk ν y α μ L δ'

/-- A procedure, that is, a rule for each number `n` of observations, is asymptotically optimal if
its mean loss exceeds the least one by an amount that tends to zero. The paper uses the term without
a definition. This is a weak requirement: a procedure that fails it is far from optimal, and more
than one procedure meets it. -/
def IsAsymptoticallyOptimal (ν : Measure 𝓧) (y : 𝓧 → EuclideanSpace ℝ (Fin K)) (α : J → ℝ≥0)
    (μ : J → Measure (EuclideanSpace ℝ (Fin K)))
    (L : J → EuclideanSpace ℝ (Fin K) → J → ℝ≥0∞) (δ : ∀ n : ℕ, (Fin n → 𝓧) → J) : Prop :=
  Tendsto (fun n ↦ risk ν y α μ L (δ n) -
    ⨅ (δ' : (Fin n → 𝓧) → J) (_ : Measurable δ'), risk ν y α μ L δ') atTop (𝓝 0)

-- END SHARED DEFINITIONS

end Schwarz1978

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
        (n * supLogLikelihood ν y m Y - finrank ℝ m.direction / 2 * Real.log n)| ≤ C := by
  sorry

/-- When the natural parameter space is open, the hypothesis of the proposition holds exactly for
the `Y` such that no direction `v ≠ 0` of the model has `v · y(x) ≤ v · Y` for almost all `x`. -/
theorem maximum_attained_iff (hf : IsKoopmanDarmois ν y) (hΘ : IsOpen (naturalSpace ν y))
    {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))}
    (hm : ((m : Set _) ∩ naturalSpace ν y).Nonempty) (Y : EuclideanSpace ℝ (Fin K)) :
    (∃ θ₀ ∈ intrinsicInterior ℝ ((m : Set _) ∩ naturalSpace ν y),
      IsMaxOn (fun θ ↦ ⟪Y, θ⟫ - b ν y θ) ((m : Set _) ∩ naturalSpace ν y) θ₀) ↔
    ∀ v ∈ m.direction, v ≠ 0 → ¬ ∀ᵐ x ∂ν, ⟪v, y x⟫ ≤ ⟪v, Y⟫ := by
  sorry

/-- The proposition can fail if the supremum is not attained: for a family of two-valued
observations and an a priori distribution as in Section 2, the remainder is unbounded when all
observations have the same value `x`, so that `Y = y(x)`. -/
theorem proposition_counterexample_not_attained :
    ∃ (ν : Measure Bool) (y : Bool → EuclideanSpace ℝ (Fin 1))
      (μ : Measure (EuclideanSpace ℝ (Fin 1))) (x : Bool),
      IsKoopmanDarmois ν y ∧ naturalSpace ν y = Set.univ ∧
      IsModelPrior (naturalSpace ν y) ⊤ μ ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
        |S ν y ⊤ 1 μ (y x) n - (n * supLogLikelihood ν y ⊤ (y x) - 1 / 2 * Real.log n)| ≤ C := by
  sorry

/-- The proposition can fail if the supremum is attained only at a boundary point of `Θ`. -/
theorem proposition_counterexample_boundary :
    ∃ (ν : Measure ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 1))
      (μ : Measure (EuclideanSpace ℝ (Fin 1))) (x : ℝ),
      IsKoopmanDarmois ν y ∧ IsModelPrior (naturalSpace ν y) ⊤ μ ∧
      (∃ θ₀ ∈ naturalSpace ν y,
        IsMaxOn (fun θ ↦ ⟪y x, θ⟫ - b ν y θ) (naturalSpace ν y) θ₀) ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
        |S ν y ⊤ 1 μ (y x) n - (n * supLogLikelihood ν y ⊤ (y x) - 1 / 2 * Real.log n)| ≤ C := by
  sorry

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
        (finrank ℝ m.direction / 2 * Real.log (Real.pi / l) + Real.log α) := by
  sorry

/-- **Lemma 2.** If two bounded nonnegative random variables `U` and `V` agree where either exceeds
`ρ`, for some `0 < ρ < sup U`, then `log E(Uⁿ) - log E(Vⁿ) → 0`. The supremum is the essential one:
`U` and `V` may differ arbitrarily where neither exceeds `ρ`, which decides the limit if `U ≤ ρ`
almost surely. -/
theorem lemma2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hU0 : ∀ᵐ ω ∂P, 0 ≤ U ω)
    (hV0 : ∀ᵐ ω ∂P, 0 ≤ V ω) {B : ℝ} (hUB : ∀ᵐ ω ∂P, U ω ≤ B) (hVB : ∀ᵐ ω ∂P, V ω ≤ B) {ρ : ℝ}
    (hρ : 0 < ρ) (hρU : ρ < essSup U P) (hUV : ∀ᵐ ω ∂P, ρ < U ω ∨ ρ < V ω → U ω = V ω) :
    Tendsto (fun n : ℕ ↦ Real.log (∫ ω, U ω ^ n ∂P) - Real.log (∫ ω, V ω ^ n ∂P)) atTop
      (𝓝 0) := by
  sorry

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
        ⟪Y, θ⟫ - b ν y θ < supLogLikelihood ν y m Y - l₂ * ‖θ - θ₀‖ ^ 2 := by
  sorry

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
          S ν y (m (δ x)) (α (δ x)) (μ (δ x)) (average y x) n := by
  sorry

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
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → |c n - 1 / 2 * Real.log n| ≤ C := by
  sorry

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
        n * supLogLikelihood ν y (m j) Y - finrank ℝ (m j).direction / 2 * Real.log n := by
  sorry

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
      ∫ θ, Real.exp ((⟪Y, θ⟫ - b ν y θ) * n) • θ ∂μ) atTop (𝓝 θ₀) := by
  sorry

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
    IsAsymptoticallyOptimal ν y α μ L δ := by
  sorry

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
    IsAsymptoticallyOptimal ν y α μ L δ ↔ ∀ i j, m i ≤ m j → i = j := by
  sorry

end Schwarz1978Challenge
