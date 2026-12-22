module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The definitions of Schwarz (1978)

The block between the two marker comments is copied word for word into the Challenge.
-/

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
