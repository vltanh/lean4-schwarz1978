module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.CramerWold
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Normalized sums of independent vectors

For independent observations `x 1, …, x n` with the law `P` and a square-integrable statistic `T`
with values in a finite-dimensional Euclidean space, the normalized sum
`(1 / √n) ∑ (T (x i) - E T)` is bounded in probability, and, when no nonzero linear function of `T`
is constant, it visits each nonempty open set with a probability that stays away from zero.

## Main definitions

* `ProbabilityTheory.normalizedSum`: the normalized sum.

## Main results

* `ProbabilityTheory.exists_measureReal_normalizedSum_le`: Chebyshev's inequality.
* `ProbabilityTheory.tendstoInDistribution_normalizedSum`: the multivariate central limit theorem.
* `ProbabilityTheory.exists_pos_eventually_le_normalizedSum`: a lower bound for the probability of a
  nonempty open set.
-/

@[expose] public section

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace NNReal ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The normalized sum `(1 / √n) ∑ (T (x i) - E T)` of `n` observations. -/
noncomputable def normalizedSum (P : Measure 𝓧) (T : 𝓧 → E) (n : ℕ) (x : Fin n → 𝓧) : E :=
  (√n)⁻¹ • ∑ i, (T (x i) - ∫ z, T z ∂P)

omit [FiniteDimensional ℝ E] in
theorem measurable_normalizedSum [SecondCountableTopology E] {P : Measure 𝓧} {T : 𝓧 → E}
    (hT : Measurable T) (n : ℕ) : Measurable (normalizedSum P T n) := by
  unfold normalizedSum
  exact (Finset.measurable_sum _ fun i _ ↦
    (hT.comp (measurable_pi_apply i)).sub_const _).const_smul _

variable {P : Measure 𝓧} [IsProbabilityMeasure P] {T : 𝓧 → E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem inner_normalizedSum (hL : MemLp T 2 P) (v : E) {n : ℕ} (x : Fin n → 𝓧) :
    ⟪normalizedSum P T n x, v⟫ = (√n)⁻¹ * ∑ i, (⟪T (x i), v⟫ - ∫ z, ⟪T z, v⟫ ∂P) := by
  have h : ∫ z, ⟪T z, v⟫ ∂P = ⟪∫ z, T z ∂P, v⟫ := by
    simp_rw [real_inner_comm v]
    exact integral_inner (hL.integrable one_le_two) v
  rw [normalizedSum, real_inner_smul_left, sum_inner]
  simp_rw [inner_sub_left, h]

/-! ### Chebyshev's inequality -/

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The second moment of a linear function of the normalized sum is at most the variance of that
function of one observation. -/
theorem integral_sq_sum_sub_le {X : 𝓧 → ℝ} (hX : MemLp X 2 P) (n : ℕ) :
    Integrable (fun x : Fin n → 𝓧 ↦ ((√n)⁻¹ * ∑ i, (X (x i) - ∫ z, X z ∂P)) ^ 2)
        (Measure.pi fun _ ↦ P) ∧
      ∫ x : Fin n → 𝓧, ((√n)⁻¹ * ∑ i, (X (x i) - ∫ z, X z ∂P)) ^ 2 ∂(Measure.pi fun _ ↦ P) ≤
        Var[X; P] := by
  set Z : 𝓧 → ℝ := fun z ↦ X z - ∫ z, X z ∂P with hZ
  have hZL : MemLp Z 2 P := hX.sub (memLp_const _)
  have hZ0 : ∫ z, Z z ∂P = 0 := by
    rw [hZ, integral_sub (hX.integrable one_le_two) (integrable_const _)]; simp
  have hcomp : ∀ i : Fin n, MemLp (fun x : Fin n → 𝓧 ↦ Z (x i)) 2 (Measure.pi fun _ ↦ P) :=
    fun i ↦ hZL.comp_measurePreserving (measurePreserving_eval _ i)
  have hsum : MemLp (∑ i : Fin n, fun x : Fin n → 𝓧 ↦ Z (x i)) 2 (Measure.pi fun _ ↦ P) :=
    memLp_finsetSum' _ fun i _ ↦ hcomp i
  have hmean : ∫ x, (∑ i : Fin n, fun x : Fin n → 𝓧 ↦ Z (x i)) x ∂(Measure.pi fun _ ↦ P) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hcomp i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← hZ0]
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
    have h := integral_map (φ := Function.eval i) (f := Z) hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hZL.aestronglyMeasurable)
    rw [hmp.map_eq] at h
    exact h.symm
  have hvar := variance_sum_pi (μ := fun _ : Fin n ↦ P) (X := fun _ ↦ Z) fun _ ↦ hZL
  rw [variance_eq_integral hsum.aestronglyMeasurable.aemeasurable, hmean] at hvar
  have hvZ : Var[Z; P] = Var[X; P] := variance_sub_const hX.aestronglyMeasurable _
  have hfun : (fun x : Fin n → 𝓧 ↦ ((√n)⁻¹ * ∑ i, (X (x i) - ∫ z, X z ∂P)) ^ 2) =
      fun x ↦ (n : ℝ)⁻¹ * ((∑ i : Fin n, fun x : Fin n → 𝓧 ↦ Z (x i)) x) ^ 2 := by
    funext x
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.sum_apply]
  rw [hfun]
  refine ⟨hsum.integrable_sq.const_mul _, ?_⟩
  rw [integral_const_mul]
  simp only [sub_zero, hvZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hvar
  rw [hvar]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [variance_nonneg]
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [inv_mul_cancel_left₀ this]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Chebyshev's inequality for the normalized sum.** -/
theorem exists_measureReal_normalizedSum_le (hL : MemLp T 2 P) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (n : ℕ) (a : ℝ), 0 < a →
      (Measure.pi fun _ : Fin n ↦ P).real {x | a ≤ ‖normalizedSum P T n x‖} ≤ V / a ^ 2 := by
  let e := stdOrthonormalBasis ℝ E
  have hLe : ∀ j, MemLp (fun z ↦ ⟪T z, e j⟫) 2 P := fun j ↦ by
    simp_rw [real_inner_comm (e j)]
    exact hL.const_inner (e j)
  refine ⟨∑ j, Var[fun z ↦ ⟪T z, e j⟫; P], Finset.sum_nonneg fun j _ ↦ variance_nonneg _ _,
    fun n a ha ↦ ?_⟩
  have hsq : ∀ x : Fin n → 𝓧, ‖normalizedSum P T n x‖ ^ 2 =
      ∑ j, ((√n)⁻¹ * ∑ i, (⟪T (x i), e j⟫ - ∫ z, ⟪T z, e j⟫ ∂P)) ^ 2 := fun x ↦ by
    rw [← e.sum_sq_inner_left]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_normalizedSum hL]
  have hint : Integrable (fun x : Fin n → 𝓧 ↦ ‖normalizedSum P T n x‖ ^ 2)
      (Measure.pi fun _ ↦ P) := by
    simp_rw [hsq]
    exact integrable_finsetSum _ fun j _ ↦ (integral_sq_sum_sub_le (hLe j) n).1
  have hle : ∫ x : Fin n → 𝓧, ‖normalizedSum P T n x‖ ^ 2 ∂(Measure.pi fun _ ↦ P) ≤
      ∑ j, Var[fun z ↦ ⟪T z, e j⟫; P] := by
    simp_rw [hsq]
    rw [integral_finsetSum _ fun j _ ↦ (integral_sq_sum_sub_le (hLe j) n).1]
    exact Finset.sum_le_sum fun j _ ↦ (integral_sq_sum_sub_le (hLe j) n).2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x ↦ sq_nonneg ‖normalizedSum P T n x‖) hint (a ^ 2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx ↦ ?_) (sq_nonneg a))
    (hmarkov.trans hle)
  exact pow_le_pow_left₀ ha.le hx 2

/-! ### The multivariate central limit theorem -/

/-- Independent observations as the coordinates of a sequence. -/
theorem map_restrict_infinitePi (P : Measure 𝓧) [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ P).map (fun (ω : ℕ → 𝓧) (i : Fin n) ↦ ω i) =
      Measure.pi fun _ : Fin n ↦ P := by
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → 𝓧) ↦ ω i) (Measure.infinitePi fun _ : ℕ ↦ P) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have h := hind.precomp (g := fun i : Fin n ↦ (i : ℕ)) Fin.val_injective
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (measurable_pi_apply _).aemeasurable).1 h]
  congr 1
  funext i
  exact Measure.infinitePi_map_eval _ _

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **The multivariate central limit theorem.** The normalized sum converges in distribution to each
random vector `Z` whose linear functions `⟪Z, t⟫` are normal with mean zero and with the variance of
`⟪T, t⟫`. -/
theorem tendstoInDistribution_normalizedSum (hT : Measurable T) (hL : MemLp T 2 P) {Z : Ω' → E}
    (hZ : AEMeasurable Z P')
    (hZt : ∀ t, HasLaw (fun ω ↦ ⟪Z ω, t⟫) (gaussianReal 0 Var[fun z ↦ ⟪T z, t⟫; P].toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → 𝓧) ↦ normalizedSum P T n fun i : Fin n ↦ ω i) atTop
      Z (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ P) P' := by
  refine TendstoInDistribution.of_inner hZ (fun n ↦ ?_) fun t ↦ ?_
  · exact ((measurable_normalizedSum hT n).comp
      (Measurable.of_eval fun i ↦ measurable_pi_apply _)).aemeasurable
  have hLt : MemLp (fun z ↦ ⟪T z, t⟫) 2 P := by
    simp_rw [real_inner_comm t]
    exact hL.const_inner t
  have hTt : Measurable fun z ↦ ⟪T z, t⟫ :=
    (continuous_id.inner continuous_const).measurable.comp hT
  have hmp := fun k : ℕ ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) k
  have hident : ∀ k : ℕ, IdentDistrib (fun ω : ℕ → 𝓧 ↦ ⟪T (ω k), t⟫) (fun ω : ℕ → 𝓧 ↦ ⟪T (ω 0), t⟫)
      (Measure.infinitePi fun _ : ℕ ↦ P) (Measure.infinitePi fun _ : ℕ ↦ P) := fun k ↦
    { aemeasurable_fst := (hTt.comp (measurable_pi_apply k)).aemeasurable
      aemeasurable_snd := (hTt.comp (measurable_pi_apply 0)).aemeasurable
      map_eq := by
        have h : ∀ k : ℕ, (Measure.infinitePi fun _ : ℕ ↦ P).map (fun ω : ℕ → 𝓧 ↦ ⟪T (ω k), t⟫) =
            P.map fun z ↦ ⟪T z, t⟫ := fun k ↦ by
          have := Measure.map_map (μ := Measure.infinitePi fun _ : ℕ ↦ P) hTt (hmp k).measurable
          rw [(hmp k).map_eq] at this
          exact this.symm
        rw [h k, h 0] }
  have hE : ∫ ω, ⟪T (ω 0), t⟫ ∂(Measure.infinitePi fun _ : ℕ ↦ P) = ∫ z, ⟪T z, t⟫ ∂P := by
    have := integral_map (f := fun z ↦ ⟪T z, t⟫) (hmp 0).measurable.aemeasurable
      (by rw [(hmp 0).map_eq]; exact hLt.aestronglyMeasurable)
    rw [(hmp 0).map_eq] at this
    exact this.symm
  have hV : Var[fun ω : ℕ → 𝓧 ↦ ⟪T (ω 0), t⟫; Measure.infinitePi fun _ : ℕ ↦ P] =
      Var[fun z ↦ ⟪T z, t⟫; P] := by
    have := variance_map (μ := Measure.infinitePi fun _ : ℕ ↦ P) (Y := fun ω : ℕ → 𝓧 ↦ ω 0)
      (X := fun z ↦ ⟪T z, t⟫) hTt.aemeasurable (measurable_pi_apply 0).aemeasurable
    rw [Measure.infinitePi_map_eval] at this
    exact this.symm
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := Measure.infinitePi fun _ : ℕ ↦ P)
    (X := fun (k : ℕ) (ω : ℕ → 𝓧) ↦ ⟪T (ω k), t⟫) (Y := fun ω ↦ ⟪Z ω, t⟫) (P' := P')
    (by rw [hV]; exact hZt t) (hLt.comp_measurePreserving (hmp 0))
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ z ↦ ⟪T z, t⟫) fun _ ↦ hTt) hident
  convert hclt using 3 with n ω
  rw [inner_normalizedSum hL, hE, Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range
    (fun k ↦ ⟪T (ω k), t⟫)]
  simp

/-! ### The probability of an open set -/

theorem stdGaussian_ne_zero_of_isOpen {G : Set E} (hG : IsOpen G) (hne : G.Nonempty) :
    stdGaussian E G ≠ 0 := by
  have h1 : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hcont : Continuous fun x : Fin (finrank ℝ E) → ℝ ↦ ∑ i, x i • stdOrthonormalBasis ℝ E i := by
    fun_prop
  rw [stdGaussian, Measure.map_apply hcont.measurable hG.measurableSet]
  refine (hG.preimage hcont).measure_ne_zero _ ?_
  obtain ⟨z, hz⟩ := hne
  exact ⟨(stdOrthonormalBasis ℝ E).repr z, by
    simpa [(stdOrthonormalBasis ℝ E).sum_repr z] using hz⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- A positive definite form is `‖A v‖²` for a surjective symmetric linear map `A`. -/
theorem exists_symmetric_sqrt (H : E →L[ℝ] E) (hsymm : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ v ≠ 0, 0 < ⟪H v, v⟫) :
    ∃ A : E →L[ℝ] E, (∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) ∧ (∀ v, ‖A v‖ ^ 2 = ⟪H v, v⟫) ∧
      Function.Surjective A := by
  set d := finrank ℝ E
  let e := hsymm.eigenvectorBasis (n := d) rfl
  let l := hsymm.eigenvalues (n := d) rfl
  have he : ∀ i, H (e i) = l i • e i := fun i ↦ hsymm.apply_eigenvectorBasis rfl i
  have hl : ∀ i, 0 < l i := fun i ↦ by
    have h := hpos (e i) (e.orthonormal.ne_zero i)
    rwa [he, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
      mul_one] at h
  let A : E →L[ℝ] E := ∑ i, √(l i) • (innerSL ℝ (e i)).smulRight (e i)
  have hA : ∀ v, A v = ∑ i, (√(l i) * ⟪e i, v⟫) • e i := fun v ↦ by
    simp [A, smul_smul]
  have hAi : ∀ v i, ⟪e i, A v⟫ = √(l i) * ⟪e i, v⟫ := fun v i ↦ by
    rw [hA, e.orthonormal.inner_right_fintype]
  refine ⟨A, fun u v ↦ ?_, fun v ↦ ?_, fun z ↦ ?_⟩
  · rw [← e.sum_inner_mul_inner, ← e.sum_inner_mul_inner u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hAi, real_inner_comm (e i) (A u), hAi, real_inner_comm (e i) u]
    ring
  · rw [← e.sum_sq_inner_right, ← e.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ⟪H v, e i⟫ = l i * ⟪v, e i⟫ := by
      have := hsymm v (e i)
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [this, he, real_inner_smul_right]
    rw [hAi, h1, mul_pow, Real.sq_sqrt (hl i).le, real_inner_comm (e i) v]
    ring
  · refine ⟨∑ i, ((√(l i))⁻¹ * ⟪e i, z⟫) • e i, ?_⟩
    rw [hA]
    conv_rhs => rw [← e.sum_repr z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [e.orthonormal.inner_right_fintype, e.repr_apply_apply, mul_inv_cancel_left₀]
    exact (Real.sqrt_pos.2 (hl i)).ne'

/-- **The probability that the normalized sum lies in a nonempty open set stays away from zero**, if
no nonzero linear function of the statistic is constant. -/
theorem exists_pos_eventually_le_normalizedSum (hT : Measurable T) (hL : MemLp T 2 P)
    {H : E →L[ℝ] E} (hsymm : (H : E →ₗ[ℝ] E).IsSymmetric) (hpos : ∀ v ≠ 0, 0 < ⟪H v, v⟫)
    (hH : ∀ v, ⟪H v, v⟫ = Var[fun z ↦ ⟪T z, v⟫; P]) {G : Set E} (hG : IsOpen G)
    (hne : G.Nonempty) :
    0 < liminf (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P) {x | normalizedSum P T n x ∈ G})
      atTop := by
  obtain ⟨A, hAs, hA2, hAsurj⟩ := exists_symmetric_sqrt H hsymm hpos
  have hZt : ∀ t, HasLaw (fun ω ↦ ⟪A ω, t⟫) (gaussianReal 0 Var[fun z ↦ ⟪T z, t⟫; P].toNNReal)
      (stdGaussian E) := fun t ↦ by
    have h : (fun ω ↦ ⟪A ω, t⟫) = innerSL ℝ (A t) := by
      funext ω
      rw [hAs, innerSL_apply_apply, real_inner_comm]
    rw [h]
    refine ⟨(innerSL ℝ (A t)).continuous.aemeasurable, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm, hA2, hH]
  have hclt := tendstoInDistribution_normalizedSum hT hL (P' := stdGaussian E) (Z := A)
    A.continuous.aemeasurable hZt
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt.tendsto hG
  refine lt_of_lt_of_le ?_ (h.trans (le_of_eq ?_))
  · change 0 < (stdGaussian E).map A G
    rw [Measure.map_apply A.continuous.measurable hG.measurableSet, pos_iff_ne_zero]
    exact stdGaussian_ne_zero_of_isOpen (hG.preimage A.continuous) (hne.preimage hAsurj)
  · congr 1
    funext n
    have hr : Measurable fun (ω : ℕ → 𝓧) (i : Fin n) ↦ ω i :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    change (Measure.infinitePi fun _ : ℕ ↦ P).map
      (fun ω : ℕ → 𝓧 ↦ normalizedSum P T n fun i : Fin n ↦ ω i) G = _
    have hm := measurable_normalizedSum (P := P) hT n
    have h1 := Measure.map_apply (μ := Measure.infinitePi fun _ : ℕ ↦ P) hr (hm hG.measurableSet)
    rw [map_restrict_infinitePi] at h1
    exact (Measure.map_apply (hm.comp hr) hG.measurableSet).trans h1.symm

end ProbabilityTheory
