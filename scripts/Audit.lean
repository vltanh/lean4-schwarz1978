module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the library, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Schwarz1978/`
-- (`Basic/` and the sections) and the paper's Solution in `palomar/`, but no Challenge, which holds
-- a copy of the paper's definitions under the library's names. Generate the lines with
--   { find Schwarz1978 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | LC_ALL=C sort
import all Schwarz1978.Basic.Analysis.ConcaveDecay
import all Schwarz1978.Basic.Analysis.IntrinsicInterior
import all Schwarz1978.Basic.Analysis.SecondOrderTaylor
import all Schwarz1978.Basic.MeasureTheory.AffineSubspace
import all Schwarz1978.Basic.MeasureTheory.MeasurableArgmin
import all Schwarz1978.Basic.MeasureTheory.PiWithDensity
import all Schwarz1978.Basic.MeasureTheory.PowerMean
import all Schwarz1978.Basic.Probability.ExponentialFamily.Basic
import all Schwarz1978.Basic.Probability.ExponentialFamily.Derivatives
import all Schwarz1978.Basic.Probability.ExponentialFamily.Maximum
import all Schwarz1978.Basic.Probability.ExponentialFamily.Quadratic
import all Schwarz1978.Basic.Probability.ExponentialFamily.Restrict
import all Schwarz1978.Basic.Probability.ExponentialFamily.Submodel
import all Schwarz1978.Basic.Probability.SampleMean
import all Schwarz1978.Defs
import all Schwarz1978.Introduction
import all Schwarz1978.Section2.BayesProcedure
import all Schwarz1978.Section2.Family
import all Schwarz1978.Section2.Models
import all Schwarz1978.Section3.Akaike
import all Schwarz1978.Section3.Comparison
import all Schwarz1978.Section3.Counterexamples
import all Schwarz1978.Section3.LargeSample
import all Schwarz1978.Section3.Lemma1
import all Schwarz1978.Section3.Lemma2
import all Schwarz1978.Section3.Lemma3
import all Schwarz1978.Section3.Maximum
import all Schwarz1978.Section3.Procedure
import all Schwarz1978.Section3.Proposition
import all Schwarz1978.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every result of the paper, this prints the axioms it depends on and the results from prior work
that it uses. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the library, each on its own line: a module that is missing
is still imported through the others, but without its proofs, and the audit then misses the axioms
and the routes inside them. CI checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label. The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("ext:Ln", ``MeasureTheory.tendsto_integral_pow_rpow_inv_essSup)]

/-- The results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("p. 461: maximum likelihood, highest dimension", ``Schwarz1978.maxLikelihood_mono),
   ("p. 461: Bayes estimators and maximum likelihood", ``Schwarz1978.bayes_estimator_tendsto),
   ("p. 461: singular a priori distributions", ``Schwarz1978.not_absolutelyContinuous_prior),
   ("p. 461: the leading term", ``Schwarz1978.tendsto_S_div),
   ("p. 461: the leading term and the support", ``Schwarz1978.leading_term_support),
   ("p. 461: the second term", ``Schwarz1978.second_term),
   ("p. 461: the procedure", ``Schwarz1978.bayes_eventually_schwarz),
   ("p. 461: the term ½ kⱼ log n", ``Schwarz1978.penalty_bounded_iff),
   ("p. 461: no dependence on the a priori distribution", ``Schwarz1978.S_sub_S_bounded),
   ("p. 462: a large-sample version of Bayes procedures",
     ``Schwarz1978.schwarz_asymptotically_optimal),
   ("p. 462: Θ is convex", ``Schwarz1978.convex_naturalSpace),
   ("p. 462: y is sufficient", ``Schwarz1978.prod_f),
   ("p. 462: mutual orthogonality", ``Schwarz1978.mutuallySingular_prior),
   ("p. 462: other losses", ``Schwarz1978.other_losses),
   ("p. 462: the most probable model", ``Schwarz1978.isBayesSolution_iff_posterior),
   ("p. 462: Bayes' formula", ``Schwarz1978.lintegral_posterior),
   ("p. 462: the Bayes solution", ``Schwarz1978.bayes_solution),
   ("Proposition", ``Schwarz1978.proposition),
   ("Lemma 1", ``Schwarz1978.lemma1),
   ("Lemma 2", ``Schwarz1978.lemma2),
   ("Lemma 3", ``Schwarz1978.lemma3),
   ("p. 463: the covariance matrix", ``Schwarz1978.hessian_b),
   ("p. 463: strict concavity", ``Schwarz1978.strictConcaveOn_logLikelihood),
   ("p. 463: the maximum is attained", ``Schwarz1978.maximum_attained_iff),
   ("p. 463: not attained", ``Schwarz1978.proposition_counterexample_not_attained),
   ("p. 463: attained at the boundary", ``Schwarz1978.proposition_counterexample_boundary),
   ("p. 463: parsimony", ``Schwarz1978.eventually_criterion_le_iff),
   ("p. 463: 8 or more observations", ``Schwarz1978.one_lt_half_log_iff),
   ("p. 463: lower-dimensional models", ``Schwarz1978.finrank_le_of_criterion),
   ("p. 463: the procedures differ", ``Schwarz1978.tendsto_penalty_sub),
   ("p. 463: Akaike's criterion", ``Schwarz1978.akaike_asymptotically_optimal_iff)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Schwarz1978/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Schwarz1978Challenge.proposition,
   ``Schwarz1978Challenge.maximum_attained_iff,
   ``Schwarz1978Challenge.proposition_counterexample_not_attained,
   ``Schwarz1978Challenge.proposition_counterexample_boundary,
   ``Schwarz1978Challenge.lemma1,
   ``Schwarz1978Challenge.lemma2,
   ``Schwarz1978Challenge.lemma3,
   ``Schwarz1978Challenge.bayes_solution,
   ``Schwarz1978Challenge.penalty_bounded_iff,
   ``Schwarz1978Challenge.bayes_eventually_schwarz,
   ``Schwarz1978Challenge.bayes_estimator_tendsto,
   ``Schwarz1978Challenge.schwarz_asymptotically_optimal,
   ``Schwarz1978Challenge.akaike_asymptotically_optimal_iff]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the library: under the root `Schwarz1978` (`Basic/`, the sections and
the Solution), but not the Challenge. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`Schwarz1978).isPrefixOf m && m != `Schwarz1978.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- Whether `s` has the form of a label of the paper's claims, as `prop:main`, `lem:3`, `s2:convex`
or `ext:Ln`. -/
meta def isLabel (s : String) : Bool :=
  match s.splitOn ":" with
  | kind :: _ :: _ => ["prop", "lem", "s1", "s2", "s3", "ext"].contains kind
  | _ => false

/-- The labels that the docstring of `c` names: its code spans of the form of a label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.any (fun ch => ch.isWhitespace || ch == ',') && isLabel part then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "none" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each listed result, its labels and the listed results it uses.
  let listed := paperResults ++ externalResults
  let results : NameSet := listed.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in listed do
    let labels ← docLabels env n
    let labels := if labels.isEmpty then #[label] else labels
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  -- The theorems with a label that `paperResults` does not list.
  let mut unlisted : Array String := #[]
  for c in library do
    if results.contains c || c.isInternalDetail then continue
    let labels ← docLabels env c
    unless labels.isEmpty do unlisted := unlisted.push s!"{labels[0]!}\t{c}"
  unless unlisted.isEmpty do
    logWarning ("theorems with a label that `paperResults` does not list:\n" ++
      "\n".intercalate unlisted.toList)
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
