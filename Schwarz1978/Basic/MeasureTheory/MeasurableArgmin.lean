module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-!
# Pointwise minimization of an integral over a finite set of choices

For finitely many measurable functions `R j`, there is a measurable choice `δ` of an index that makes
`R (δ x) x` least at each `x`. A measurable choice makes `∫ R (δ x) x` least among all measurable
choices if and only if it makes `R (δ x) x` least for almost every `x`.

## Main results

* `exists_measurable_argmin`: the measurable choice.
* `lintegral_choice_le_iff`: the characterization of the best choices.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [MeasurableSpace J]

/-- **A measurable choice of a least function** among finitely many measurable functions. -/
theorem exists_measurable_argmin [Nonempty J] {β : Type*} [LinearOrder β] [TopologicalSpace β]
    [OrderClosedTopology β] [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {R : J → Ω → β} (hR : ∀ j, Measurable (R j)) :
    ∃ δ : Ω → J, Measurable δ ∧ ∀ x i, R (δ x) x ≤ R i x := by
  classical
  let e := Fintype.equivFin J
  set A : J → Set Ω := fun j ↦ {x | ∀ i, R j x ≤ R i x} with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j ↦ by
    have : A j = ⋂ i, {x | R j x ≤ R i x} := by ext x; simp [hA]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hR j) (hR i)
  have hex : ∀ x, ∃ j, x ∈ A j ∧ ∀ i, x ∈ A i → e j ≤ e i := fun x ↦ by
    have hne : (Finset.univ.filter fun j ↦ x ∈ A j).Nonempty := by
      obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun j ↦ R j x) Finset.univ_nonempty
      exact ⟨j, by simpa [hA] using fun i ↦ hj i (Finset.mem_univ i)⟩
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ e hne
    exact ⟨j, by simpa using hj, fun i hi ↦ hmin i (by simpa using hi)⟩
  choose δ hδ hmin using hex
  refine ⟨δ, measurable_to_countable' fun j ↦ ?_, fun x i ↦ hδ x i⟩
  have : δ ⁻¹' {j} = A j ∩ ⋂ i, (A i ∩ {_x | e i < e j})ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt]
    constructor
    · rintro rfl
      exact ⟨hδ x, hmin x⟩
    · rintro ⟨h1, h2⟩
      exact e.injective (le_antisymm (hmin x j h1) (h2 _ (hδ x)))
  rw [this]
  exact (hAm j).inter (MeasurableSet.iInter fun i ↦ ((hAm i).inter (MeasurableSet.const _)).compl)

variable [MeasurableSingletonClass J]

theorem measurable_choice {β : Type*} [MeasurableSpace β] {R : J → Ω → β}
    (hR : ∀ j, Measurable (R j)) {δ : Ω → J} (hδ : Measurable δ) :
    Measurable fun x ↦ R (δ x) x := by
  have h : Measurable (Function.uncurry R) :=
    measurable_from_prod_countable_right fun j ↦ hR j
  exact h.comp (hδ.prodMk measurable_id)

/-- **The best choices** are those that are best at almost every point. -/
theorem lintegral_choice_le_iff [Nonempty J] {P : Measure Ω} {R : J → Ω → ℝ≥0∞}
    (hR : ∀ j, Measurable (R j)) (hfin : ∀ j, ∫⁻ x, R j x ∂P ≠ ∞) {δ : Ω → J} (hδ : Measurable δ) :
    (∀ δ' : Ω → J, Measurable δ' → ∫⁻ x, R (δ x) x ∂P ≤ ∫⁻ x, R (δ' x) x ∂P) ↔
      ∀ᵐ x ∂P, ∀ i, R (δ x) x ≤ R i x := by
  constructor
  · intro h
    obtain ⟨δ', hδ', hmin⟩ := exists_measurable_argmin hR
    have hle : ∀ x, R (δ' x) x ≤ R (δ x) x := fun x ↦ hmin x _
    have hfin' : ∫⁻ x, R (δ' x) x ∂P ≠ ∞ := by
      obtain ⟨j⟩ := ‹Nonempty J›
      exact ((lintegral_mono fun x ↦ hmin x j).trans_lt (hfin j).lt_top).ne
    have heq := ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hle) hfin'
      (measurable_choice hR hδ).aemeasurable (h δ' hδ')
    filter_upwards [heq] with x hx i
    have hx' : R (δ' x) x = R (δ x) x := hx
    rw [← hx']; exact hmin x i
  · intro h δ' _
    exact lintegral_mono_ae (h.mono fun x hx ↦ hx _)

end MeasureTheory
