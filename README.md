# Schwarz 1978, in Lean

A Lean 4 formalization of G. Schwarz (1978), "Estimating the dimension of a model", Annals of Statistics 6, 461-464,
<https://doi.org/10.1214/aos/1176344136>, the paper that introduced the Bayesian information criterion (BIC).

The paper asks which of several models of different dimensions fits a set of observations. The maximum likelihood
principle always prefers the largest of nested models. The paper finds the Bayes solution of the problem for exponential families and
models given by affine subspaces, and expands it for many observations. The first two terms do not depend on the a priori
distribution, and give the rule: choose the model for which `log M - ½ k log n` is largest, where `M` is the supremum of
the likelihood over the model, a number in `[0, ∞]`, `k` the dimension of the model and `n` the number of observations.

Every claim of the paper that has a precise statement is stated and proved, as printed or, where it is false as printed,
in corrected form, with no assumed result. The central proposition is false as printed: it can fail for values of the
averaged statistic for which the likelihood has no maximum in the relative interior of the model. It is proved for all
others, and two counterexamples show how it fails. The validity of the rule for random observations is proved for models
that meet the relative interior of the parameter space, and that Akaike's criterion is not asymptotically optimal is
proved under the same condition, when one model contains another one and every model has a strictly positive a priori
weight. The characterization of the Bayes solution assumes strictly positive weights too.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1, p. 461: maximum likelihood, Bayes estimators, the terms of the expansion and the a priori distribution | proved, for nested models (maximum likelihood) and for `Y` with a maximum of the likelihood (the other claims) |
| Section 1, pp. 461-462: the procedure as a large-sample version of the Bayes solution | proved for fixed `Y`; for random observations, proved if every model meets the relative interior of the parameter space (E1) |
| Section 2, p. 462: the family, the models, the Bayes solution | proved, for strictly positive a priori weights; the remark on other loss functions in corrected form (E2) |
| Section 3, p. 462: the proposition | false as printed (E3); proved for every `Y` for which the maximum is attained in the relative interior of the model |
| Section 3, pp. 462-463: Lemmas 1 to 3 | proved; Lemma 3 under the hypothesis of the proposition and without the point `θ₀` (E5) |
| Section 3, p. 463: the comparison with Akaike's criterion | proved; that it is not asymptotically optimal, under the condition of E1, for strictly positive a priori weights and when one model contains another one (E7) |

What is not a mathematical claim of the paper, such as its remarks on the literature, is listed in
[`docs/Schwarz1978/REPORT.md`](docs/Schwarz1978/REPORT.md), Section 9.

## Main results

The theorems marked ★ are in the Challenge, [`palomar/Schwarz1978/Challenge.lean`](palomar/Schwarz1978/Challenge.lean), which states them in Mathlib's
vocabulary. `S(Y, n, j)` is the logarithm of the integral of the likelihood over the model `j`, multiplied by the a
priori weight `αⱼ` of the model, and `Y` is the averaged statistic.

| Paper | Lean | Statement |
| --- | --- | --- |
| Proposition, p. 462 | [`proposition`](Schwarz1978/Section3/Proposition.lean#L323) ★ | `S(Y, n, j) = n sup (Y · θ - b(θ)) - ½ kⱼ log n + R` with `R` bounded in `n`, for each `Y` for which the supremum over the model is attained at a point of its relative interior |
| p. 463 | [`maximum_attained_iff`](Schwarz1978/Section3/Maximum.lean#L118) ★ | for an open parameter space, these are the `Y` with no direction `v ≠ 0` of the model such that `v · y ≤ v · Y` almost everywhere |
| Proposition as printed | [`proposition_counterexample_not_attained`](Schwarz1978/Section3/Counterexamples.lean#L236) ★, [`proposition_counterexample_boundary`](Schwarz1978/Section3/Counterexamples.lean#L421) ★ | the remainder is unbounded in two examples: a sample of successes only, and a maximum at the boundary of the parameter space |
| Lemma 1, p. 462 | [`lemma1`](Schwarz1978/Section3/Lemma1.lean#L29) ★ | the proposition for a quadratic function and Lebesgue measure, with the value of `R` |
| Lemma 2, p. 463 | [`lemma2`](Schwarz1978/Section3/Lemma2.lean#L105) ★ | only the part of a bounded random variable above a level `ρ < sup U` counts for `log E(Uⁿ)`, up to an amount that tends to zero |
| Lemma 3, p. 463 | [`lemma3`](Schwarz1978/Section3/Lemma3.lean#L73) ★ | near its maximum, `Y · θ - b(θ)` lies between two quadratic functions |
| p. 462 | [`bayes_solution`](Schwarz1978/Section2/BayesProcedure.lean#L480) ★ | with a fixed penalty for a wrong guess, and if every `αⱼ > 0`, the Bayes solutions are the rules that maximize `S(Y, n, j)` with probability one |
| p. 461 | [`penalty_bounded_iff`](Schwarz1978/Section3/Procedure.lean#L40) ★ | the penalty `½ kⱼ log n` is the only one, up to a bounded amount, that stays within a bounded distance of `S(Y, n, j)` |
| p. 461 | [`bayes_eventually_schwarz`](Schwarz1978/Section3/Procedure.lean#L189) ★ | for fixed `Y` and large `n`, and if every `αⱼ > 0`, the choice of the Bayes solution maximizes Schwarz's criterion |
| pp. 461-462 | [`schwarz_asymptotically_optimal`](Schwarz1978/Section3/LargeSample.lean#L487) ★ | for random observations, and if every model meets the relative interior of the parameter space, the mean loss of the procedure exceeds the least one by an amount that tends to zero |
| p. 463 | [`akaike_asymptotically_optimal_iff`](Schwarz1978/Section3/Akaike.lean#L245) ★ | under the same condition, and if every `αⱼ > 0`, Akaike's criterion has this property if and only if no model contains another one |
| p. 461 | [`bayes_estimator_tendsto`](Schwarz1978/Introduction.lean#L211) ★ | within one model, for fixed `Y` with a maximum of the likelihood and an a priori distribution that gives positive mass to every nonempty relatively open part of the model, the mean of the a posteriori distribution tends to the maximum likelihood estimator |
| p. 461 | [`leading_term_support`](Schwarz1978/Introduction.lean#L384), [`second_term`](Schwarz1978/Introduction.lean#L443) | the leading term depends on the a priori distribution only through its support, and the second one shows the dimensions of the models |
| p. 461 | [`tendsto_measure_ne`](Schwarz1978/Section3/LargeSample.lean#L264) | for almost every fixed parameter of a model that meets the relative interior of the parameter space, the procedure chooses this model with a probability that tends to one |
| p. 463 | [`finrank_le_of_criterion`](Schwarz1978/Section3/Comparison.lean#L114) | with eight or more observations, Schwarz's criterion chooses a model of at most the dimension of the one that Akaike's chooses |

Every claim of the paper with its label is in [`docs/Schwarz1978/paper_routes.tsv`](docs/Schwarz1978/paper_routes.tsv), and the readings of the statements are in
[`docs/Schwarz1978/REPORT.md`](docs/Schwarz1978/REPORT.md), Section 6. "Asymptotically optimal", which the paper does not define, is read there in a weak
sense: every penalty `kⱼ cₙ` with `cₙ → ∞` and `cₙ / n → 0` has the property.

Two points on how to read these theorems:

- **The a priori weights are strictly positive** in the characterization of the Bayes solution and in the equivalence for
  Akaike's criterion. A model of weight zero has the integral zero, whose logarithm is `0` in Lean, so that it could have a
  larger `S(Y, n, j)` than a model whose value is negative. And wrong guesses under a model of weight zero add nothing to
  the mean loss, so that Akaike's criterion need not fail when only such a model is contained in another one. The proposition
  and the comparisons of `S(Y, n, j)` with the criterion also assume `αⱼ > 0`;
  [`schwarz_asymptotically_optimal`](Schwarz1978/Section3/LargeSample.lean#L487) does not.
- **The supremum `M` can be infinite**, and the criteria then have the value `+∞`, whatever the penalty. For one normal
  observation with unknown mean and variance, the mean can equal the observation while the variance tends to zero. Models
  with an infinite supremum therefore tie, also when their dimensions differ. The two theorems on random observations are
  about every measurable rule that chooses, for every sample, a model with the largest value of the criterion. Such a rule
  may choose any of the models that tie.

## What the audit found

| | Finding |
| --- | --- |
| E3, E6 | The proposition can fail when `Y · θ - b(θ)` has no maximum over the model, or only one at the boundary of the parameter space. The paper says that the maximum is "easily seen" to be attained. For a sample of successes only, the coefficient of `log n` depends on the a priori distribution |
| E7 | The claim that Akaike's criterion cannot be asymptotically optimal does not follow from the proposition: for fixed `Y` and large `n`, both criteria choose the same models. For random observations it holds, under the condition of E1 and for strictly positive a priori weights, when one model contains another one |
| E1 | The proposition, for fixed `Y`, does not give the validity of the procedure for random observations. The claim holds under a condition on the models that is automatic for an open parameter space |
| E2 | The remark on other loss functions fails for fixed `Y` when two models tie. It holds for random observations, under the condition of E1 |
| E4, E5 | The supremum of Lemma 2 is the essential one, and the strict inequalities of Lemma 3 fail at the point `θ₀` |

The full list, with the misprints, is in [`docs/Schwarz1978/REPORT.md`](docs/Schwarz1978/REPORT.md), Section 3. The formal proofs follow the paper's, except
at the steps listed with their reasons in its Section 7.

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
  [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's argument uses. The differences, with their
  reasons, are in [`docs/Schwarz1978/route_differences.tsv`](docs/Schwarz1978/route_differences.tsv).
- Comparator accepts the Solution against the Challenge.
- The statements, the proofs and the findings were checked against the journal's pages by AI reviewers other than their writer.
  No person has reviewed the proofs.

## Dependencies

Mathlib only.

## Palomar

The submission is in [`palomar/Schwarz1978/`](palomar/Schwarz1978): [`Challenge.lean`](palomar/Schwarz1978/Challenge.lean) states the theorems of record in Mathlib's vocabulary,
[`Solution.lean`](palomar/Schwarz1978/Solution.lean) proves them from the library, and [`comparator.json`](palomar/Schwarz1978/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Schwarz1978/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Schwarz1978/`](Schwarz1978) | the paper's library: `Defs` (the definitions of the Challenge), `Introduction`, `Section2` and `Section3` |
| [`Schwarz1978/Basic/`](Schwarz1978/Basic) | general mathematics: exponential families on a Euclidean space, the limit of the `Lₙ` norms, normalized sums, Taylor's formula |
| [`palomar/Schwarz1978/`](palomar/Schwarz1978) | the Palomar submission |
| [`docs/Schwarz1978/`](docs/Schwarz1978) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- D. M. A. Haughton (1988), <https://doi.org/10.1214/aos/1176350709>, made the expansion uniform near the true parameter and
  extended it to curved models. The criterion with the next term of the expansion finds the correct model with a probability
  that tends to one. R. M. Dudley and D. Haughton (1997), Statistica Sinica 7, 265-284, compared the criterion with the a
  posteriori probabilities for random observations.
- The closest formalizations are in [google-deepmind/formal-papers-2019](https://github.com/google-deepmind/formal-papers-2019)
  (Laplace's approximation for random observations from an exponential family, after J. W. Miller) and
  [hansen-books-lean](https://github.com/djachoc/hansen-books-lean) (the criterion for general likelihoods, with the
  regularity as a hypothesis). Neither is used here.
- The paper in the literature, and formalizations of related results: [`docs/Schwarz1978/REPORT.md`](docs/Schwarz1978/REPORT.md), Section 10; what could
  come next: Section 11.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of The-Anh Vu-Le,
  who maintains it. Details in [`docs/Schwarz1978/CREDITS.md`](docs/Schwarz1978/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
