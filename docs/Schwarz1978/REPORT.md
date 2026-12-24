# Audit of the paper and the formalization

Paper: Gideon Schwarz, *Estimating the dimension of a model*, Annals of Statistics 6 (1978), 461-464,
<https://doi.org/10.1214/aos/1176344136>. The audit was made against the pages of the journal; there is no TeX
source. Page, section and result numbers are the paper's. The claims of its running text have labels of this
project, listed in [`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- Every claim of the paper that has a precise statement is stated and proved, the ones that are false as printed in
  corrected form (Sections 3 and 4). The fact on `L^n` norms that the proof of Lemma 2 cites is proved in
  the library (Section 2).
- `lake build` succeeds. The only `sorry`s are those of the Challenge, by design, and there is no `axiom`.
  [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice)
  and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts the Solution against the Challenge, with the kernels of Lean and NanoDa.
- The proofs follow the paper's, except at the steps listed with their reasons in Section 7.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | The proposition can fail for those `Y` for which the maximum of the likelihood is not attained in the relative interior of the model (E3); "easily seen to attain its maximum" is false in general, and "strictly convex" should be "strictly concave" (E6); the strict inequalities of Lemma 3 fail at `θ₀` (E5); the remark on other losses fails for `Y` with ties (E2) |
| Gaps | The proposition, for fixed `Y`, does not give the validity of the procedure for random observations (E1), nor the claim on Akaike's criterion (E7). Both claims hold under conditions (Section 4) |
| Missing hypotheses | A maximum in the relative interior of the model; a statistic of which no linear function, except zero, is constant; for random observations, models that meet the relative interior of the parameter space; for the claim on Akaike's criterion, a model that contains another one; strictly positive a priori weights of the models (Section 4, with counterexamples) |
| Redundant hypotheses | The a priori density need only be bounded near the maximum, and a few conditions of the setting are not needed by single results (Section 5) |
| Use of cited results | The one result used in a proof is applied correctly, with the essential supremum (E4) |

For the values of `Y` in the interior of the convex support of the statistic, and a regular family, the
proposition and its lemmas are right, up to the point `θ₀` in Lemma 3. For an open natural parameter space, the procedure
is valid for large samples, by another argument than the paper's (E1), and Akaike's criterion is not asymptotically
optimal when one model contains another one (E7).

## 2. Results from prior work and how the paper uses them

### Proved in the library

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| `(E Vⁿ)^(1/n) → sup V` for a bounded `V ≥ 0` | proof of Lemma 2, p. 463 | "a well-known fact on Lₙ norms", without a reference | [`MeasureTheory.tendsto_integral_pow_rpow_inv_essSup`](../../Schwarz1978/Basic/MeasureTheory/PowerMean.lean#L60) | the textbook one: the upper bound is immediate, and the integral over the set where `V` exceeds a number `c < sup V` gives the lower one |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The natural parameter space is convex | p. 462 | [`Schwarz1978.convex_naturalSpace`](../../Schwarz1978/Section2/Family.lean#L46), by the convexity of the exponential function |
| Bayes' formula | p. 462 | [`Schwarz1978.lintegral_posterior`](../../Schwarz1978/Section2/BayesProcedure.lean#L252), by Tonelli's theorem |
| The value of the Gaussian integral | Lemma 1 | from Mathlib, on the direction of the model |
| The second derivatives of `b` are the covariances of `y` | p. 463 ("as is well known") | [`Schwarz1978.hessian_b`](../../Schwarz1978/Section2/Family.lean#L97), by differentiation under the integral sign |
| Taylor's formula of the second order | p. 463 | proved in [`Schwarz1978.Basic.Analysis.SecondOrderTaylor`](../../Schwarz1978/Basic/Analysis/SecondOrderTaylor.lean) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| The fact on `Lₙ` norms | Lemma 2 | correct, with the essential supremum (E4) |

The citations of Akaike (1974), Schwarz (1969, 1971) and Tong (1975) give context and are not used in proofs. The
paper says that its expansion "could be obtained from results in an earlier paper [3] as a special case", but proves
it directly.

## 3. Errors and gaps in the paper

### E1. The validity of the procedure for random observations (pp. 461-462)

The introduction announces that the validity of the procedure "as a large-sample version of Bayes procedures will be
established here for the case of independent, identically distributed observations, and linear models". What Section 3
proves is the proposition, whose remainder is bounded in `n` "for fixed Y". The averaged statistic `Y` of random
observations changes with `n`, and the bound on the remainder depends on `Y`, so a step is missing.

For fixed `Y` the proposition does give that the Bayes solution maximizes Schwarz's criterion for all large `n`
([`bayes_eventually_schwarz`](../../Schwarz1978/Section3/Procedure.lean#L189)), but it gives the same for every penalty `kⱼ cₙ` with `cₙ > 0` and `cₙ / n → 0`, that of
Akaike included ([`eventually_criterion_le_iff`](../../Schwarz1978/Section3/Procedure.lean#L120)). What singles out `½ kⱼ log n` is that `S(Y, n, j)` itself is
approximated up to a bounded amount ([`penalty_bounded_iff`](../../Schwarz1978/Section3/Procedure.lean#L40)).

The claim holds for random observations: the mean loss of the procedure exceeds the least one by an amount that tends to
zero ([`schwarz_asymptotically_optimal`](../../Schwarz1978/Section3/LargeSample.lean#L487)), if every model meets the relative interior of the natural parameter space
(Section 4). Since the least mean loss tends to zero itself, this says that the mean loss of the procedure does, and it
holds for every penalty `kⱼ cₙ` with `cₙ → ∞` and `cₙ / n → 0` ([`tendsto_risk`](../../Schwarz1978/Section3/LargeSample.lean#L436)). Haughton (1988) and Dudley and
Haughton (1997) closed the gap for parameters in the interior of `Θ`, by expansions with bounds that are uniform for `Y` near
the mean of the statistic (Section 10).

### E2. Other loss functions (p. 462)

"Actually, a loss that depends on θ and on the guess would yield the same asymptotic results, provided the loss function
stays between two fixed positive bounds for all wrong decisions." In the asymptotics of the paper, with `Y` fixed, this
fails when two models tie. For observations with the normal laws `N(θ, I)` in the plane, take the two axes and the
origin as models, `Y = (1, 1)`, and a priori distributions that treat the axes alike. Let the loss be `3` for confusing
the axes with each other and `1` for the other wrong guesses. The a posteriori probabilities of the axes are equal, and
that of the origin is negligible, so that for large `n` the guess with the least expected loss is the origin (about `1`
against `3/2`). It maximizes neither `S(Y, n, j)` nor Schwarz's criterion. (This example is not part of the Lean code.)

The remark holds when Schwarz's criterion prefers one model to all others for large `n` ([`other_losses`](../../Schwarz1978/Section3/Procedure.lean#L216)), and for random
observations, where ties have a probability that tends to zero ([`schwarz_asymptotically_optimal`](../../Schwarz1978/Section3/LargeSample.lean#L487), for every such loss).

### E3. The proposition (p. 462)

"For fixed Y and j, as n tends to ∞, S(Y, n, j) = n sup (Y · θ - b(θ)) - ½ kⱼ log n + R where the remainder R = R(Y, n,
j) is bounded in n for fixed Y and j." The proof assumes that the supremum is attained (E6) and expands around the
maximum. The proposition can fail in two ways:

- The supremum is not attained ([`proposition_counterexample_not_attained`](../../Schwarz1978/Section3/Counterexamples.lean#L236)). For observations with two values, take a
  sample of successes only, so that `Y` is the value of the statistic at a success. With the logistic density as the a
  priori density of the natural parameter, that is, with a uniform probability of success, the integral is
  `1 / (n + 1)`. Since the supremum is `0`, the remainder is `½ log n - log (n + 1)`, which is unbounded.
- The supremum is attained only at a boundary point of the natural parameter space
  ([`proposition_counterexample_boundary`](../../Schwarz1978/Section3/Counterexamples.lean#L421)). For the measure `x⁻⁴ dx` on `(1, ∞)` and the statistic `x`, the natural
  parameter space is `(-∞, 0]`, and the mean of `x` at `θ = 0` is `3/2`. For `Y = 2` the maximum is attained at `0`,
  where the slope is positive, and the integral is `e^(nA)`, with `A` the maximum, times a factor of the order `1/n`
  instead of `1/√n`.

In the first case the terms of the expansion depend on the a priori distribution, against the last sentence of the
abstract: if the probability of failure has the density `a u^(a-1)`, which as a density of the natural parameter is
`a u^a (1 - u)`, bounded and positive, the integral is `a B(a, n + 1)`, and `S(Y, n)` is `-a log n` up to a bounded
amount, for each `a > 0`. The proposition then holds for `a = ½` only. (This computation is not part of the Lean
code.) Lee (2026) makes the same observation for Dirichlet distributions (Section 10).

The proposition holds when the maximum is attained at a point of the relative interior of the model `mⱼ ∩ Θ`
([`proposition`](../../Schwarz1978/Section3/Proposition.lean#L323)). When the natural parameter space is open, this is so exactly if no direction `v ≠ 0` of the model has
`v · y(x) ≤ v · Y` for almost all `x` ([`maximum_attained_iff`](../../Schwarz1978/Section3/Maximum.lean#L118)), that is, if the projection of `Y` on the
direction of the model is interior to the convex support of the projected statistic.

### E4. The supremum in Lemma 2 (p. 463)

"If two bounded positive random variables U and V agree on the set where either exceeds ρ for some 0 < ρ < sup U". The
supremum has to be the essential one: if `U` exceeds `ρ` only on a null set, `U = ρ` and `V = ρ/2` elsewhere satisfy the
conditions, and `log E(Uⁿ) - log E(Vⁿ) = n log 2`. The proof uses the lemma for a variable `V` that vanishes on a set, so
that "positive" means "nonnegative". [`lemma2`](../../Schwarz1978/Section3/Lemma2.lean#L105) has both readings, and they do not affect the use of the lemma.

### E5. The strict inequalities of Lemma 3 (p. 463)

The inequalities `A - λ₁ ‖θ - θ₀‖² < Y · θ - b(θ) < A - λ₂ ‖θ - θ₀‖²` are claimed "wherever exp(Y · θ - b(θ)) > ρ", a
set that contains `θ₀`, where the three terms are equal. They hold for `θ ≠ θ₀` ([`lemma3`](../../Schwarz1978/Section3/Lemma3.lean#L73)). The use of the lemma is not
affected.

### E6. The maximum in the proof of Lemma 3 (p. 463)

"Therefore Y · θ - b(θ) is strictly convex, and is easily seen to attain its maximum." The function is strictly
concave. A strictly concave function need not attain its supremum, and this one does not in the first example of E3.
In the second example it does, at a point where the Taylor expansion has a term of the first order. This sentence is the
source of E3.

The matrix of second-order derivatives, from which the paper infers the concavity, exists in the interior of the
natural parameter space only. Strict concavity holds on all of it ([`strictConcaveOn_logLikelihood`](../../Schwarz1978/Section2/Family.lean#L86)), by the same
argument on the segments between two points.

### E7. Akaike's criterion (p. 463)

"If the assumptions we made in Section 2 are accepted, Akaike's criterion cannot be asymptotically optimal." The paper
infers this from its proposition and from the difference of the penalties. For fixed `Y`, however, both criteria choose
the same models for all large `n` ([`criteria_eventually_agree`](../../Schwarz1978/Section3/Procedure.lean#L133)), so that the proposition cannot separate them, and "for
large numbers of observations the procedures differ markedly from each other" is true of the values of the criteria
([`tendsto_penalty_sub`](../../Schwarz1978/Section3/Comparison.lean#L137)) and of the choices for random observations, not of the choices for fixed `Y`.

For random observations, and if every model meets the relative interior of the natural parameter space (Section 4), the
claim holds when one of the models contains another one and every model has a strictly positive a priori weight: under
the smaller model, a larger one is chosen with a probability that does not tend to zero. When no model contains another
one, Akaike's criterion is asymptotically optimal in the sense that its mean loss exceeds the least one by an amount that tends to zero
([`akaike_asymptotically_optimal_iff`](../../Schwarz1978/Section3/Akaike.lean#L245)). The word "optimal" has no definition in the paper. Section 6 says what depends on
the one chosen here.

### E8. Misprints

- p. 461, "beavior" for "behavior", "lower-dimentional" for "lower-dimensional".
- p. 462, "bounded away form zero" for "from zero"; "`S(y, n, j)`" for "`S(Y, n, j)`" at the start of Section 3.
- p. 463, "strictly convex" and "strict convexity" for "strictly concave" and "strict concavity" of
  `Y · θ - b(θ)` (E6).
- p. 464, reference [1], "A new look at the statistical identification model" for "A new look at the statistical model
  identification".

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Proposition, Lemma 3 | The maximum over the model is attained, at a point of its relative interior | E3, both proved in Lean | `hθ₀` and `hmax` of [`proposition`](../../Schwarz1978/Section3/Proposition.lean#L323) and [`lemma3`](../../Schwarz1978/Section3/Lemma3.lean#L73) |
| Section 2 | No linear function of the statistic, except zero, is constant almost everywhere. The paper calls the statistic "K-dimensional" and uses that its covariance matrix is positive definite | `y = 0` and a probability measure `ν`: the likelihood does not depend on `θ`, and `S(Y, n, j) = log αⱼ`. (Not part of the Lean code.) | the field `full` of [`IsKoopmanDarmois`](../../palomar/Schwarz1978/Challenge.lean#L58) |
| Validity of the procedure for random observations (E1) | Every model meets the relative interior of the natural parameter space | the example below | `hint` of [`schwarz_asymptotically_optimal`](../../Schwarz1978/Section3/LargeSample.lean#L487) and [`akaike_asymptotically_optimal_iff`](../../Schwarz1978/Section3/Akaike.lean#L245) |
| Akaike's criterion (E7) | One of the models contains another one | two lines in the plane: [`akaike_asymptotically_optimal_iff`](../../Schwarz1978/Section3/Akaike.lean#L245) | the right side of [`akaike_asymptotically_optimal_iff`](../../Schwarz1978/Section3/Akaike.lean#L245) |
| The Bayes solution, Akaike's criterion (E7) | The weights `αⱼ` are strictly positive. The paper calls `αⱼ` "the a priori probability of the jth model being the true one" and does not exclude the value zero | the examples below | `hα` of [`bayes_solution`](../../Schwarz1978/Section2/BayesProcedure.lean#L480) and [`akaike_asymptotically_optimal_iff`](../../Schwarz1978/Section3/Akaike.lean#L245), and of the results on `S(Y, n, j)` in Section 3 of the paper |

An example for the third row of the table: let the observations be integers `k ≥ 2`, with a base measure proportional to
`1 / (k log² k)`, and the statistic `(tₖ, tₖ²)` with `tₖ = exp (k²)`. The natural parameter space is the open lower half
plane with the points `(θ₁, 0)`, `θ₁ ≤ 0`. Take the origin and the whole plane as models. When the origin is
the true parameter, the logarithm of the largest observation `M` is of the order of `n`. The parameter
`(2L / t_M, -L / t_M²)`, with `L` about `log M + 2 log log M - log n`, whose exponential factor has its peak at `M`, gives `M` a
probability of the order `1/n` and leaves those of the smaller integers nearly unchanged, so that the logarithm of the
maximum of the likelihood exceeds its value at the origin by an amount of the order of `n`, more than the penalty `log n`. Schwarz's
criterion then chooses the plane with a probability that tends to one, while the least mean loss tends to zero: so does
the mean loss of the rule that chooses the origin if `log M > √n` or if Schwarz's criterion chooses it. (This example is not
part of the Lean code.)

Two examples for the last row, each with a point inside a line as the two models, the weight zero for the point and the
weight one for the line. (They are not part of the Lean code.)

- The Bayes solution. For the point, `S(Y, n, j)` is the logarithm of zero, which is `0` in Lean. In the first example of
  E3, a sample of successes only has the value `-log (n + 1)` for the line. It is negative, so that the point has the larger
  value, while the rule that always chooses the line has the mean loss zero and is a Bayes solution.
- Akaike's criterion. Wrong guesses under the point add nothing to the mean loss. For each parameter of the line outside
  the point, the criterion chooses the point with a probability that tends to zero, so that its mean loss tends to zero:
  it is asymptotically optimal, although the line contains the point.

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Proposition | The density of `μⱼ` is bounded on the whole model. It need only be bounded near the maximum: elsewhere the integrand is smaller by an exponential factor. The paper's proof also mentions "local boundedness" only. The same holds for the bound away from zero | kept, in [`IsModelPrior`](../../palomar/Schwarz1978/Challenge.lean#L67) |
| The Bayes solution | The densities of the a priori distributions, and that the statistic is `K`-dimensional | kept, in [`bayes_solution`](../../Schwarz1978/Section2/BayesProcedure.lean#L480), as part of the setting |
| Bayes estimators (p. 461) | A density: the a priori distribution need only give positive probability to each relatively open part of the model | dropped in [`bayes_estimator_tendsto`](../../Schwarz1978/Introduction.lean#L211) |
| Validity of the procedure | Positive weights `αⱼ` | dropped in [`schwarz_asymptotically_optimal`](../../Schwarz1978/Section3/LargeSample.lean#L487) |

## 6. How the formalization reads the paper

- The family. `b(θ)` is the logarithm of the integral of `exp (θ · y)`, and the natural parameter space `Θ` consists of
  all `θ` for which this integral is finite. The parameters are vectors of `EuclideanSpace ℝ (Fin K)`.
- The models. A "linear submanifold" `mⱼ` is an affine subspace, of the dimension `kⱼ` of its direction, which may be
  zero. The models are finitely many. The mutual orthogonality and the claims for random observations assume that they are
  distinct.
- The a priori distribution. A `kⱼ`-dimensional density is a density with respect to the `kⱼ`-dimensional Hausdorff
  measure, normalized as Lebesgue measure. "Locally bounded away from zero throughout `mⱼ ∩ Θ`" means that every point of
  `mⱼ ∩ Θ`, boundary points included, has a neighborhood in `mⱼ ∩ Θ` where the density is at least a positive constant.
- The suprema in the proposition and in the maximum of the likelihood are over `mⱼ ∩ Θ`.
- The maximum `M(X₁, …, Xₙ)` of the likelihood in the criteria of Schwarz and of Akaike is a supremum in `[0, ∞]`
  ([`maxLikelihood`](../../palomar/Schwarz1978/Challenge.lean#L90)), and `log M - kⱼ c` an extended real number ([`criterion`](../../palomar/Schwarz1978/Challenge.lean#L96)). The supremum can be
  infinite: for one normal observation with unknown mean and variance, the mean can equal the observation while the
  variance tends to zero. The criterion is then `+∞` for every penalty, so that models with an infinite supremum tie, also
  when their dimensions differ. [`schwarz_asymptotically_optimal`](../../Schwarz1978/Section3/LargeSample.lean#L487) and [`akaike_asymptotically_optimal_iff`](../../Schwarz1978/Section3/Akaike.lean#L245) are about every measurable rule that
  chooses, for every sample, a model with the largest value of the criterion. Such a rule may choose any of the models that tie.
- The weights `αⱼ` need not sum to one, since a common factor changes neither the Bayes solutions nor the comparisons.
- The Bayes solution is a measurable rule whose mean loss is the least of all measurable rules. [`bayes_solution`](../../Schwarz1978/Section2/BayesProcedure.lean#L480) says that
  these are the rules that maximize `S(Y, n, j)` with probability one, for every parameter.
- "Bounded in `n`" is a constant that is valid for every `n ≥ 1`.
- "Bayes estimators" of p. 461 are the means of the a posteriori distributions, the Bayes solutions for a squared error.
- "The leading term depends on the prior only through its support" is read as follows: for an a priori distribution on the
  interior of `Θ`, and if `Y · θ - b(θ)` is bounded above there, `(1/n) log` of the integral of the likelihood tends to the
  supremum over the support ([`leading_term_support`](../../Schwarz1978/Introduction.lean#L384)). That the second term reflects the
  singularities of the a priori distribution is the expansion for `∑ αⱼ μⱼ`, in which the least dimension of a model
  with the largest supremum occurs ([`second_term`](../../Schwarz1978/Introduction.lean#L443)).
- "Leans more towards lower-dimensional models (when there are 8 or more observations)": `½ log n > 1` exactly for
  `n ≥ 8` ([`one_lt_half_log_iff`](../../Schwarz1978/Section3/Comparison.lean#L92)), and then the model that Schwarz's criterion chooses has at most the dimension of the one
  that Akaike's chooses ([`finrank_le_of_criterion`](../../Schwarz1978/Section3/Comparison.lean#L114)).
- "Asymptotically optimal" ([`IsAsymptoticallyOptimal`](../../palomar/Schwarz1978/Challenge.lean#L130)): the mean loss exceeds the least mean loss by an amount that
  tends to zero. This is a weak requirement, which makes the negative statement on Akaike's criterion strong. The positive
  statements depend on it. If one asks instead that the ratio of the two mean losses tends to one, Akaike's criterion
  can fail also for models of which none contains another one. For normal observations in the plane with the identity as
  covariance matrix, take the models `{0}` and a line at distance 1 from `0`, with the probabilities ½ and the standard
  normal a priori distribution on the line. A numerical integration gives the ratios 1.23, 1.55 and 2.05 for 100, 400 and
  1600 observations. The ratio for Schwarz's criterion is close to one for this a priori distribution, but not in general:
  with standard deviation 10 on the line it tends to about 1.7. (These computations are not part of the Lean code.)
- "Leads to choosing the highest possible dimension" (p. 461) is read for nested models: the maximum of the likelihood over
  a model is at least that over each model it contains ([`maxLikelihood_mono`](../../Schwarz1978/Introduction.lean#L37)), and larger when the maximum over the larger model is not
  attained in the smaller one ([`maxLikelihood_lt`](../../Schwarz1978/Introduction.lean#L66)).
- "Valid beyond the Bayesian context" (p. 461) is read as two statements: the terms of the expansion do not depend on the
  a priori distribution ([`S_sub_S_bounded`](../../Schwarz1978/Section3/Proposition.lean#L356)), and for almost every fixed parameter of a model that meets the relative interior of `Θ`
  the procedure chooses this model with a probability that tends to one ([`tendsto_measure_ne`](../../Schwarz1978/Section3/LargeSample.lean#L264)).
- `S(Y, n, j)` and the supremum of `Y · θ - b(θ)` have the value `0` in Lean where they are infinite. The results that need finite values assume
  or prove them.
- [`finrank_le_of_criterion`](../../Schwarz1978/Section3/Comparison.lean#L114) assumes that the maxima of the likelihood over the two models are finite and positive.
- The paper prints `Y ∘ θ` for the scalar product, which the quotations here write `Y · θ`.

The corrections of statements are those of E2 to E7 and of Section 4.

## 7. Departures from the paper's proofs

The proofs of Lemmas 1 and 2, of the proposition and of the Bayes solution are the paper's. In the proposition, Lemma 2 is
applied to the integral of Lemma 1 through the probability measure with a density proportional to `exp (A - λ ‖θ - θ₀‖²)`,
and the number `ρ` comes from the quadratic bound on a sphere around `θ₀` and from concavity outside it.

| Result | The paper's argument | The formalization's | Why it is necessary | Finding |
| --- | --- | --- | --- | --- |
| [`schwarz_asymptotically_optimal`](../../Schwarz1978/Section3/LargeSample.lean#L487) | the proposition, whose expansion is that of the Bayes solution | Bounds of the likelihood around the true parameter, by the Taylor expansion and the concavity of the proof of Lemma 3, and Chebyshev's inequality for the averaged statistic. The probability of a wrong choice, and with it the mean loss, tends to zero | the remainder of the proposition is bounded for fixed `Y` only, and `Y` depends on `n`. A version that is uniform in `Y` does not repair the step in general: it needs a maximum in the relative interior of every model for `Y` near the mean of the statistic, which can fail when `Θ` is not open (example below). The estimates used here need only an upper bound for the wrong models | E1 |
| [`akaike_asymptotically_optimal_iff`](../../Schwarz1978/Section3/Akaike.lean#L245) | the proposition, and the difference between the penalties | The likelihoods of nested models are compared for random observations, by the same bounds and the central limit theorem | for fixed `Y` the two criteria choose the same models for all large `n` | E7 |
| [`lemma3`](../../Schwarz1978/Section3/Lemma3.lean#L73), and the proposition | the maximum "is easily seen" to be attained | that it is attained in the relative interior is a hypothesis; [`maximum_attained_iff`](../../Schwarz1978/Section3/Maximum.lean#L118) says when it holds | the claim is false in general | E3, E6 |
| [`lemma3`](../../Schwarz1978/Section3/Lemma3.lean#L73), [`strictConcaveOn_logLikelihood`](../../Schwarz1978/Section2/Family.lean#L86) | the covariance matrix of `y` at a point of `Θ` | the same argument for the family restricted to the model, whose statistic is the projection of `y`, or to a segment | a model or a segment may lie in the boundary of `Θ`, where `b` has no matrix of second-order derivatives | E6 |

An example for the first row: let the statistic have two independent components, one of the family of `x⁻⁴ dx` on `(1, ∞)`
(E3) and one normal with variance 1, so that `Θ = (-∞, 0] × ℝ`, and let one of the models be the diagonal
`{(t, t)}`. For the true parameter `(-ε, 5)` and `Y` near the mean of the statistic, the maximum over the diagonal is
attained only at its boundary point `t = 0`, where the slope is positive. (This example is not part of the Lean code.) Dudley and
Haughton (1997) also treat the models that do not contain the true parameter by bounds for probabilities (Section 10).

## 8. What each result depends on

From [`scripts/Audit.lean`](../../scripts/Audit.lean). Every result depends only on the three standard axioms.

| Result | Lean | Result from prior work used |
| --- | --- | --- |
| p. 461: maximum likelihood, highest dimension | [`Schwarz1978.maxLikelihood_mono`](../../Schwarz1978/Introduction.lean#L37) | none |
| p. 461: Bayes estimators and maximum likelihood | [`Schwarz1978.bayes_estimator_tendsto`](../../Schwarz1978/Introduction.lean#L211) | none |
| p. 461: singular a priori distributions | [`Schwarz1978.not_absolutelyContinuous_prior`](../../Schwarz1978/Section2/Models.lean#L210) | none |
| p. 461: the leading term | [`Schwarz1978.tendsto_S_div`](../../Schwarz1978/Introduction.lean#L355) | [`MeasureTheory.tendsto_integral_pow_rpow_inv_essSup`](../../Schwarz1978/Basic/MeasureTheory/PowerMean.lean#L60) |
| p. 461: the leading term and the support | [`Schwarz1978.leading_term_support`](../../Schwarz1978/Introduction.lean#L384) | [`MeasureTheory.tendsto_integral_pow_rpow_inv_essSup`](../../Schwarz1978/Basic/MeasureTheory/PowerMean.lean#L60) |
| p. 461: the second term | [`Schwarz1978.second_term`](../../Schwarz1978/Introduction.lean#L443) | [`MeasureTheory.tendsto_integral_pow_rpow_inv_essSup`](../../Schwarz1978/Basic/MeasureTheory/PowerMean.lean#L60) |
| p. 461: the procedure | [`Schwarz1978.bayes_eventually_schwarz`](../../Schwarz1978/Section3/Procedure.lean#L189) | [`MeasureTheory.tendsto_integral_pow_rpow_inv_essSup`](../../Schwarz1978/Basic/MeasureTheory/PowerMean.lean#L60) |
| p. 461: the term ½ kⱼ log n | [`Schwarz1978.penalty_bounded_iff`](../../Schwarz1978/Section3/Procedure.lean#L40) | [`MeasureTheory.tendsto_integral_pow_rpow_inv_essSup`](../../Schwarz1978/Basic/MeasureTheory/PowerMean.lean#L60) |
| p. 461: no dependence on the a priori distribution | [`Schwarz1978.S_sub_S_bounded`](../../Schwarz1978/Section3/Proposition.lean#L356) | [`MeasureTheory.tendsto_integral_pow_rpow_inv_essSup`](../../Schwarz1978/Basic/MeasureTheory/PowerMean.lean#L60) |
| p. 462: a large-sample version of Bayes procedures | [`Schwarz1978.schwarz_asymptotically_optimal`](../../Schwarz1978/Section3/LargeSample.lean#L487) | none |
| p. 462: Θ is convex | [`Schwarz1978.convex_naturalSpace`](../../Schwarz1978/Section2/Family.lean#L46) | none |
| p. 462: y is sufficient | [`Schwarz1978.prod_f`](../../Schwarz1978/Section2/Family.lean#L75) | none |
| p. 462: mutual orthogonality | [`Schwarz1978.mutuallySingular_prior`](../../Schwarz1978/Section2/Models.lean#L193) | none |
| p. 462: other losses | [`Schwarz1978.other_losses`](../../Schwarz1978/Section3/Procedure.lean#L216) | [`MeasureTheory.tendsto_integral_pow_rpow_inv_essSup`](../../Schwarz1978/Basic/MeasureTheory/PowerMean.lean#L60) |
| p. 462: the most probable model | [`Schwarz1978.isBayesSolution_iff_posterior`](../../Schwarz1978/Section2/BayesProcedure.lean#L439) | none |
| p. 462: Bayes' formula | [`Schwarz1978.lintegral_posterior`](../../Schwarz1978/Section2/BayesProcedure.lean#L252) | none |
| p. 462: the Bayes solution | [`Schwarz1978.bayes_solution`](../../Schwarz1978/Section2/BayesProcedure.lean#L480) | none |
| Proposition | [`Schwarz1978.proposition`](../../Schwarz1978/Section3/Proposition.lean#L323) | [`MeasureTheory.tendsto_integral_pow_rpow_inv_essSup`](../../Schwarz1978/Basic/MeasureTheory/PowerMean.lean#L60) |
| Lemma 1 | [`Schwarz1978.lemma1`](../../Schwarz1978/Section3/Lemma1.lean#L29) | none |
| Lemma 2 | [`Schwarz1978.lemma2`](../../Schwarz1978/Section3/Lemma2.lean#L105) | [`MeasureTheory.tendsto_integral_pow_rpow_inv_essSup`](../../Schwarz1978/Basic/MeasureTheory/PowerMean.lean#L60) |
| Lemma 3 | [`Schwarz1978.lemma3`](../../Schwarz1978/Section3/Lemma3.lean#L73) | none |
| p. 463: the covariance matrix | [`Schwarz1978.hessian_b`](../../Schwarz1978/Section2/Family.lean#L97) | none |
| p. 463: strict concavity | [`Schwarz1978.strictConcaveOn_logLikelihood`](../../Schwarz1978/Section2/Family.lean#L86) | none |
| p. 463: the maximum is attained | [`Schwarz1978.maximum_attained_iff`](../../Schwarz1978/Section3/Maximum.lean#L118) | none |
| p. 463: not attained | [`Schwarz1978.proposition_counterexample_not_attained`](../../Schwarz1978/Section3/Counterexamples.lean#L236) | none |
| p. 463: attained at the boundary | [`Schwarz1978.proposition_counterexample_boundary`](../../Schwarz1978/Section3/Counterexamples.lean#L421) | none |
| p. 463: parsimony | [`Schwarz1978.eventually_criterion_le_iff`](../../Schwarz1978/Section3/Procedure.lean#L120) | none |
| p. 463: 8 or more observations | [`Schwarz1978.one_lt_half_log_iff`](../../Schwarz1978/Section3/Comparison.lean#L92) | none |
| p. 463: lower-dimensional models | [`Schwarz1978.finrank_le_of_criterion`](../../Schwarz1978/Section3/Comparison.lean#L114) | none |
| p. 463: the procedures differ | [`Schwarz1978.tendsto_penalty_sub`](../../Schwarz1978/Section3/Comparison.lean#L137) | none |
| p. 463: Akaike's criterion | [`Schwarz1978.akaike_asymptotically_optimal_iff`](../../Schwarz1978/Section3/Akaike.lean#L245) | none |

[`scripts/route_check.py`](../../scripts/route_check.py) compares the results that each formal proof uses with those that the paper's argument uses. The
differences, each with its reason, are in [`route_differences.tsv`](route_differences.tsv).

## 9. Not formalized

- The examples of the first paragraph, the degree of a polynomial regression and the order of a Markov chain, which the
  paper mentions as typical problems and does not treat.
- That the expansion follows from the results of Schwarz (1971), which the paper says without details.
- What Schwarz (1969, 1971) show for sequential testing, to which the introduction refers.
- That no proof of the optimality of Akaike's criterion "seems to have been published", and the remark on the heuristics
  of Akaike and of Tong.

## 10. The paper in the literature

Searched on 2026-12-22: the web, Crossref, OpenAlex, arXiv and GitHub, for the works that the paper cites, works that
cite it and treat its proof or its claims, errata, and formalizations. The paper has tens of thousands of citations. The
works below are those that bear most directly on its proposition, its procedure and its claim on Akaike's criterion. Each
entry says when it rests on the abstract, on bibliographic data or on another work. No erratum was found.

### Before the paper

- H. Jeffreys, *Theory of Probability* (1939, p. 194), finds that the Bayes factor for a hypothesis without a new parameter
  has a factor that "increases like `n^(1/2)`", so that the critical value of the estimate, in units of its standard error,
  depends on `√(log n)` (quoted in E.-J. Wagenmakers and A. Ly, [History and nature of the Jeffreys–Lindley
  paradox](https://arxiv.org/abs/2111.10191)). For one parameter this is the term `½ log n` of the proposition.
- H. Rubin and J. Sethuraman (1965), *Bayes risk efficiency*, Sankhyā Ser. A 27, 347-356, published, puts the boundary of the
  test with the least mean loss at the distance `√(log n / n)` from the hypothesis (not read; according to the preprint of
  Datta, Polson, Sokolov and Zantedeschi below).
- C. S. Wallace and D. M. Boulton (1968), [An information measure for
  classification](https://doi.org/10.1093/comjnl/11.2.185), published, chose the number of classes by the length of a
  two-part description of the data. The paper does not mention it.
- G. Schwarz (1969), [A second-order approximation to optimal sampling regions](https://doi.org/10.1214/aoms/1177697828),
  and (1971), [A sequential Student test](https://doi.org/10.1214/aoms/1177693328), published, are the author's earlier
  works on Bayes procedures in sequential testing. The paper takes from them the idea that the second term shows the
  singularities of the a priori distribution (not read; according to the paper, p. 461).
- H. Akaike (1974), [A new look at the statistical model identification](https://doi.org/10.1109/tac.1974.1100705), published,
  gives the criterion with which the paper compares its own: up to the factor -2, the maximum of the logarithm of the
  likelihood minus the number of parameters. H. Tong (1975), [Determination of the order of a Markov chain by Akaike's
  information criterion](https://doi.org/10.2307/3212863), published, applied it to Markov chains (from its title and the
  paper).
- R. Shibata (1976), [Selection of the order of an autoregressive model by Akaike's information
  criterion](https://doi.org/10.1093/biomet/63.1.117), published, obtains the asymptotic distribution of the order that
  Akaike's criterion selects for autoregressions (from the abstract). The paper does not mention it.

### Concurrent work

- J. Rissanen (1978), [Modeling by shortest data description](https://doi.org/10.1016/0005-1098(78)90005-5), published in
  September 1978 and received in July 1976, a month before Schwarz's paper, which appeared in March 1978. From the length
  of a description of the data and the parameters it obtains a criterion for the structure of linear time series models. On
  the scale of the logarithm of the likelihood it has a term of `½ log N` for each parameter, and a further term with the
  second derivatives of the logarithm of the residual variance. Rissanen cites Schwarz's paper, and says that without the
  further term the two criteria "virtually coincide" (p. 471). Schwarz does not cite him.
- R. L. Kashyap (1977), [A Bayesian comparison of different classes of dynamic models using empirical
  data](https://doi.org/10.1109/tac.1977.1101594), published in October 1977, computes the a posteriori probabilities of
  classes of difference equations that are linear in their parameters. The rule with the least mean loss "is asymptotically
  consistent and gives a quantitative explanation for the 'principle of parsimony'" (from the abstract).
- H. Akaike (1977), *On entropy maximization principle*, in *Applications of Statistics* (P. R. Krishnaiah, ed.),
  published, has a criterion with a penalty of the order of `log n` for each parameter (not read; according to E. J. Hannan
  (1980), [The estimation of the order of an ARMA process](https://doi.org/10.1214/aos/1176345144), p. 1072).
- H. Akaike (1978), [A Bayesian analysis of the minimum AIC procedure](https://doi.org/10.1007/BF02480194), published,
  shows by a simple example that the minimum AIC procedure has an optimality of a minimax type (from the abstract).

### Since the paper

On the expansion and the procedure:

- D. M. A. Haughton (1988), [On the choice of a model to fit data from an exponential
  family](https://doi.org/10.1214/aos/1176350709), published, makes the proposition "more specific" and extends it to
  curved models. The expansion includes the next term and has "uniform bounds for `Y` in a compact neighborhood of `∇b(θ)`",
  where `θ` is the true parameter, and the criterion with the three leading terms chooses the correct model with a
  probability that tends to one (from the abstract). The paper also proves this for Schwarz's criterion (according to Dudley
  and Haughton). A small enough neighborhood of an interior mean value excludes the values of `Y` of E3.
- R. M. Dudley and D. Haughton (1997), [Information criteria for multiple data sets and restricted
  parameters](https://www3.stat.sinica.edu.tw/statistica/oldpdf/A7n22.pdf), published, proves in its Theorem 4.1 that for
  random observations from an exponential family, with the true parameter in the interior of `Θ`, the logarithm of the a
  posteriori probability of a model that contains this parameter is Schwarz's criterion up to a term common to all models and
  an amount that is bounded in probability, and that the other models are chosen with a probability that tends to zero exponentially. The models
  may be curved, and may have a boundary on which the maximum is attained, if they are not too thin there. This closes the
  gap of E1 for these parameters. The proof treats the models that do not contain the true parameter separately, by bounds for
  probabilities, as the formalization does (Section 7). The article only sketches it. The article also remarks (p. 275) that
  the model "that is a posteriori most probable" has to be read as the one with the highest a posteriori probability of being
  the smallest model that contains the parameter.
- D. S. Poskitt (1987), [Precision, complexity and Bayesian model
  determination](https://doi.org/10.1111/j.2517-6161.1987.tb01691.x), published, derives a criterion from a Bayes decision rule
  and shows its consistency (from the abstract), with a similar expansion and "a general utility function" (according to Dudley
  and Haughton), which bears on E2.
- R. E. Kass and L. Wasserman (1995), [A reference Bayesian test for nested hypotheses and its relationship to the Schwarz
  criterion](https://doi.org/10.2307/2291327), published, find an a priori distribution, normal with the information of one
  observation, for which the criterion approximates the logarithm of the Bayes factor of nested hypotheses with an error of
  the order `n^(-1/2)` in probability, instead of a bounded one (from the abstract). R. E. Kass and A. E. Raftery (1995),
  [Bayes factors](https://doi.org/10.1080/01621459.1995.10476572), published, review the subject (from the abstract).
- J. E. Cavanaugh and A. A. Neath (1999), [Generalizing the derivation of the Schwarz information
  criterion](https://doi.org/10.1080/03610929908832282), published, derive the criterion without the assumption of an
  exponential family (from the abstract).
- J. Datta, N. G. Polson, V. Sokolov and D. Zantedeschi (2026), [A new look at Bayesian testing](https://arxiv.org/abs/2602.11132), a
  preprint, treat the threshold of Bayes tests for regular models of one parameter and its scale `√(log n / n)`, after Rubin and
  Sethuraman, and connect it with Schwarz's penalty. M. Bogdan, A. Chakrabarti, F. Frommlet and J. K. Ghosh (2011),
  [Asymptotic Bayes-optimality under sparsity of some multiple testing procedures](https://arxiv.org/abs/1002.3501),
  published, characterize the thresholds for which the ratio of the mean loss to the least one tends to one, for many tests
  of normal means. Both bear on the sharper notion of optimality of Section 11.

On the values of `Y` of E3, and on models where the coefficient of `log n` is another one:

- C. K. Hsiao (1997), [Approximate Bayes factors when a mode occurs on the
  boundary](https://doi.org/10.1080/01621459.1997.10474017), published, gives Laplace's method for a maximum at the boundary of
  the parameter space and "a modification to the Schwarz criterion" (from the abstract), the subject of the second case of E3.
- S. E. Fienberg and A. Rinaldo (2012), [Maximum likelihood estimation in log-linear
  models](https://doi.org/10.1214/12-AOS986), published, give necessary and sufficient conditions for the maximum of the likelihood
  to be attained for log-linear models of contingency tables, the question behind E3 and E6 for these exponential families.
- G. Letac and H. Massam (2012), [Bayes factors and the geometry of discrete hierarchical loglinear
  models](https://doi.org/10.1214/12-AOS974), published, study the Bayes factor of such models under conjugate a priori
  distributions, for fixed data on a face of the convex support, when the weight `α` of the a priori distribution tends to
  zero. It behaves like a power of `α` given by the dimensions of the faces (from the abstract).
- A. Lee (2026), [Variance reduction methods for Dirichlet expectations](https://arxiv.org/abs/2604.04181), a preprint, extends
  Laplace's method to Dirichlet distributions and maxima on a face of the simplex (Theorem 3.1). The power of `n` contains the
  parameters of the distribution that belong to the zero coordinates. The text contrasts this with the criterion, which "relies
  on the assumption of an interior mode of the likelihood" (p. 8). This is the first case of E3 for the multinomial family.
- S. Lin (2017), [Ideal-theoretic strategies for asymptotic approximation of marginal likelihood
  integrals](https://doi.org/10.18409/jas.v8i1.47), published ([arXiv:1003.5338](https://arxiv.org/abs/1003.5338)), finds the coefficients of `log n` and `log log n` for analytic
  likelihoods and a priori densities from Newton polyhedra (Theorem 1.3), after S. Watanabe.
- D. Rusakov and D. Geiger (2005), [Asymptotic model selection for naive Bayesian
  networks](https://jmlr.org/papers/v6/rusakov05a.html), and M. Drton and M. Plummer (2017), [A Bayesian information criterion
  for singular models](https://doi.org/10.1111/rssb.12187), published, treat stratified exponential families and models whose
  Fisher information matrix may fail to be invertible. There the coefficient of `log n` can differ from half the dimension.

On the choice of the model and on Akaike's criterion:

- M. Stone (1979), [Comments on model selection criteria of Akaike and
  Schwarz](https://doi.org/10.1111/j.2517-6161.1979.tb01084.x), published, shows that "the comparison of the model selection
  criteria of Akaike and Schwarz is sensitive to the type of asymptotic analysis adopted" (from the abstract), which
  bears on E7.
- M. Woodroofe (1982), [On model selection and the arc sine laws](https://doi.org/10.1214/aos/1176345983), published, finds for
  nested models that "a popular technique may be expected to include about one superfluous parameter, even if the sample size
  is large" (from the abstract). According to Dudley and Haughton (1997, p. 266), Shibata (1976), Hannan (1980) and Woodroofe
  show that Akaike's criterion does not find the correct model with a probability that tends to one, the fact behind E7.
- R. Nishii (1984), [Asymptotic properties of criteria for selection of variables in multiple
  regression](https://doi.org/10.1214/aos/1176346522), published, obtains the asymptotic distribution of the selected model for
  normal linear regression, for Akaike's and Schwarz's criteria among others (from the abstract).
- E. J. Hannan and B. G. Quinn (1979), [The determination of the order of an
  autoregression](https://doi.org/10.1111/j.2517-6161.1979.tb01072.x), published, show that a strongly consistent choice of the
  order "can be based on the law of the iterated logarithm for the partial autocorrelations", and that it underestimates the
  order less than other strongly consistent procedures (from the abstract). The penalty of the criterion named after them is
  of the order of `log log n` for each parameter.
- I. Csiszár and P. C. Shields (2000), [The consistency of the BIC Markov order
  estimator](https://doi.org/10.1214/aos/1015957472), published, prove for one of the paper's two examples, the order of a
  Markov chain with a finite alphabet, that the criterion finds the order for all large samples almost surely, without a bound
  on the order known in advance. The Bayesian estimator, "of which the BIC estimator is regarded as an approximation, fails to
  be consistent for the uniformly distributed i.i.d. process" (from the abstract).
- Y. Yang (2005), [Can the strengths of AIC and BIC be shared? A conflict between model identification and regression
  estimation](https://doi.org/10.1093/biomet/92.4.937), published, shows that a criterion that finds the true model
  consistently cannot be optimal, in the sense of minimax rates, for the estimation of a regression function (from the
  abstract). Akaike's criterion is optimal for this other goal, which does not contradict the paper.

### Formalizations

No formalization of the paper was found, nor of the proposition for several affine models and fixed `Y`. The closest results
and other related formalizations, all in Lean 4 and none of them used or built here:

- [google-deepmind/formal-papers-2019](https://github.com/google-deepmind/formal-papers-2019) has a formalization, generated by AI
  according to its header, of J. W. Miller, [Asymptotic normality, concentration, and coverage of generalized
  posteriors](https://arxiv.org/abs/1907.09611). Its theorem `expFamily_bvm_laplace_and_concentration` gives, almost surely,
  Laplace's approximation of the integral of the likelihood, for independent observations from an exponential family with an
  open natural parameter space and an a priori density that is continuous and positive at the true parameter. Its logarithm is
  the expansion of the proposition, with the limit of the remainder, for random observations and the whole family as the model.
- [hansen-books-lean](https://github.com/djachoc/hansen-books-lean) proves a theorem of B. Hansen's *Econometrics* that is
  named after Schwarz: for general likelihoods, -2 times the logarithm of the integral differs from the criterion by an amount
  that is bounded in probability (`theorem_28_1`). The curvature of the likelihood near its maximum and the concentration of
  the a posteriori distribution are hypotheses.
- [slt](https://github.com/resolutionorg/slt) formalizes S. Watanabe's expansion of the integral of the likelihood for singular
  models (`free_energy_formula`), where the coefficient of `log n` need not be half the dimension.
- [google-deepmind/formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) has a formalization, generated by
  AI according to its header, of H. D. Nguyen and K. Hirose, [Consistency of the Bayesian information criterion for model
  selection in exploratory factor analysis](https://arxiv.org/abs/2604.07998), a preprint of 2026: the strong consistency of the criterion
  for Gaussian factor models.
- [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) has a library with exponential families and
  Laplace's method, also in several variables.
- [TauCeti](https://github.com/TauCetiProject/TauCeti) has a theory of exponential families, and its
  [roadmap](https://github.com/TauCetiProject/TauCetiRoadmap) states, without proofs, that Akaike's criterion overfits and that
  Schwarz's is consistent for nested Gaussian linear models.
- [lean4-rissanen1978](https://github.com/vltanh/lean4-rissanen1978), by the same maintainer, formalizes Rissanen's paper of the
  same year and compares its criterion with Schwarz's.

## 11. What's next

### Open directions

- The expansion for the exceptional `Y`. When the maximum is not attained in the relative interior, the coefficient of `log n`
  need not be `½ kⱼ` and can depend on the a priori distribution (E3). The aim is the expansion of `S(Y, n, j)` for `Y` in a face
  of the convex support, or for a maximum at a boundary point of the natural parameter space, in terms of the face and of the
  behavior of the a priori density. For observations with finitely many values and conjugate a priori distributions it
  follows from known theory (Lin 2017, and Lee 2026 for the simplex, Section 10). Hsiao (1997) treats a maximum at the
  boundary.
- A sharper notion of optimality. In the sense used here, every penalty `kⱼ cₙ` with `cₙ → ∞` and `cₙ / n → 0` is
  asymptotically optimal, so that the notion does not single out `½ log n` ([`tendsto_risk`](../../Schwarz1978/Section3/LargeSample.lean#L436)). The question is which penalties
  make the ratio to the least mean loss tend to one. For models without inclusions the answer depends on the a priori
  distribution, so that no fixed penalty has the property for all of them (Section 6). For tests of one parameter
  and for multiple tests of normal means there are answers (Rubin and Sethuraman 1965, Bogdan et al. 2011, Datta et al. 2026,
  Section 10).
- The condition that every model meets the relative interior of the natural parameter space (Section 4) is sufficient. For
  models inside the boundary, finite second moments of the statistic at almost every parameter of the model are enough for
  Schwarz's procedure. (On paper.)
- Losses with ties (E2). For fixed `Y` with ties, the Bayes solution for a general loss depends on the values of the loss.

### Simpler proofs

- Strict concavity. The equality case of the convexity of the exponential function shows directly that `b` is strictly convex on
  all of the natural parameter space, without derivatives ([`strictConvexOn_logPartition`](../../Schwarz1978/Basic/Probability/ExponentialFamily/Basic.lean#L127)). The paper's argument by the
  covariance matrix needs the restriction to segments at the boundary.
- Lemma 2 does not need the limit of the `Lₙ` norms: for `ρ < c < sup U`, `E(Vⁿ) ≥ cⁿ P(U > c)`, so that `ρⁿ / E(Vⁿ)` is at
  most `(ρ/c)ⁿ / P(U > c)`, which tends to zero. (On paper.)
- The proposition does not need Lemma 2 (on paper). Outside a ball of radius `r` around the maximum the integrand is at most
  `e^(nA - n λ₂ r²)`, which is negligible against `n^(-k/2) e^(nA)`, and in the ball the substitution `u = √n (θ - θ₀)`
  gives the integral of the Gaussian function between two constants.

### The formalization

- Haughton's expansion, with bounds that are uniform in `Y` and for curved models, would compare the procedure with the Bayes
  solution as the paper intends, for an open natural parameter space: up to a constant factor of the a posteriori expected
  loss.
- `Schwarz1978.Basic` holds general results that could go to Mathlib or to a library of statistics: the derivatives of the
  logarithm of the partition function of an exponential family on a Euclidean space, its strict convexity, the condition for
  the maximum of the likelihood to be attained, the limit of the `Lₙ` norms, a measurable choice among finitely many
  models, and Chebyshev's inequality and the central limit theorem for normalized sums of a vector-valued statistic.
