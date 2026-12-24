# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper in a repository of its own, and
  whose standing choices for such work are the closest correct version of a claim that is false as printed, and
  fidelity to the paper before anything else.
- Formalization: Claude Code 2.1.354, in the VS Code extension, in one session. The model of the main session and of the
  sub-agents was Claude Opus 5.6 (`claude-opus-5-6`); Claude Haiku 5.5 (`claude-haiku-5-5`) tried to read a web page.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.2.
- Review: no person has reviewed the proofs. Sub-agents other than the writer (Claude Opus 5.6) checked the statements,
  the proofs, the findings and the account of the literature.

## First formalization (2026-12-22)

How it was made:

- The main session read the pages of the journal, which has no TeX source for the paper, wrote the inventory of its claims,
  and checked numerically the values of the averaged statistic for which the proposition fails and the error rates of
  the two criteria.
- The main session wrote the statements and the proofs: the theory of exponential families, the lemmas and the proposition,
  the Bayes solution, the claims of the introduction, the counterexamples, the results for random observations and the
  comparison with Akaike's criterion, and then the Challenge and the Solution.
- A sub-agent compared the statements and the Challenge with the pages of the journal. After its report two hypotheses were
  weakened, and [`penalty_bounded_iff`](../../Schwarz1978/Section3/Procedure.lean#L40) was added, which singles out the penalty `½ kⱼ log n`.
- A sub-agent compared the proofs with the paper's arguments. After its report [`finrank_le_of_criterion`](../../Schwarz1978/Section3/Comparison.lean#L114) assumed less, and the
  records of the departures were completed.
- The main session searched the literature and wrote the report. A sub-agent checked the findings, the departures and the
  README. It found that the text overstated where the proposition fails, and that a reason given for a departure was wrong.
- A sub-agent checked the account of the literature against its sources. It found that Rissanen cites the paper, and the works
  and formalizations closest to the results on random observations.
- One sub-agent tried to read a web page, and one checked ideas for further work. The latter found the works on
  maxima at the boundary of the parameter space of the probabilities (Lee 2026, Lin 2017) that the report cites.
- The main session ran the build, the audit, the route check and Comparator on the final commits.

Figures, from the start (2026-12-22 09:17 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-22 10:50 PST):

| | |
| --- | --- |
| Elapsed time | 1.6 h |
| Sub-agents | 6, at most 2 at once |
| Working time of the sub-agents, summed | 0.8 h |
| Tool calls | 227 by sub-agents, 270 by the main session |
| Tokens of the sub-agents | 0.24M output, 1.22M input, 10M cache reads |
| Tokens of the main session | 0.56M output, 1.63M input, 42M cache reads |
| Model calls | Claude Opus 5.6: 250; Claude Haiku 5.5: 2 |

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what came after that
commit: these credits, the metadata of the submission and the last checks.

## Revision after Palomar's editorial review (2026-12-24)

The review, which the maintainer passed on, asked that the README and the metadata state the strictly positive a priori weights, the
prior-weighted integrated likelihood, the limit of the a posteriori mean, and the models with an infinite supremum of the likelihood.
Claude Code 2.1.357 (Claude Opus 5.6), in another session, checked these points against the Lean statements and
the paper, and revised the README, [`REPORT.md`](REPORT.md) and the metadata. The Lean code did not change.
