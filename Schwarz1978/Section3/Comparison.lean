module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Schwarz1978.Introduction

/-!
# The two criteria (Section 3, p. 463)

Akaike's criterion `log M(X₁, …, Xₙ) - k` and Schwarz's `log M(X₁, …, Xₙ) - ½ k log n` differ only
in the factor of the dimension `k`.

## Main results

* `criterion_eq`: the criterion, as `n sup (Y · θ - b(θ)) - k c`.
* `one_lt_half_log_iff`: the factor `½ log n` exceeds `1` for eight or more observations.
* `finrank_le_of_criterion`: for eight or more observations, Schwarz's criterion does not choose a
  model of a higher dimension than Akaike's.
* `tendsto_penalty_sub`: the difference of the penalties tends to infinity.
-/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Filter Topology Module ExponentialFamily
open scoped RealInnerProductSpace ENNReal NNReal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {K : ℕ} {ν : Measure 𝓧}
  {y : 𝓧 → EuclideanSpace ℝ (Fin K)} {m : AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))} {n : ℕ}

/-! ### The criterion and the supremum of the log-likelihood -/

theorem log_ofReal_exp (t : ℝ) : ENNReal.log (ENNReal.ofReal (Real.exp t)) = (t : EReal) := by
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos t), Real.log_exp]

/-- An upper bound for the log-likelihood per observation bounds the criterion. -/
theorem criterion_le {x : Fin n → 𝓧} {a c : ℝ}
    (h : ∀ θ ∈ (m : Set _) ∩ naturalSpace ν y, ⟪average y x, θ⟫ - b ν y θ ≤ a) :
    criterion ν y c m x ≤ ((n * a - finrank ℝ m.direction * c : ℝ) : EReal) := by
  have h1 : maxLikelihood ν y m x ≤ ENNReal.ofReal (Real.exp (n * a)) := by
    refine iSup₂_le fun θ hθ ↦ ?_
    rw [prod_ofReal_f]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h θ hθ) (Nat.cast_nonneg n)
  rw [criterion, EReal.coe_sub, ← log_ofReal_exp (n * a)]
  exact EReal.sub_le_sub (ENNReal.log_le_log h1) le_rfl

/-- The log-likelihood at a parameter of the model is a lower bound for the criterion. -/
theorem le_criterion {x : Fin n → 𝓧} {θ : EuclideanSpace ℝ (Fin K)}
    (hθ : θ ∈ (m : Set _) ∩ naturalSpace ν y) (c : ℝ) :
    ((n * (⟪average y x, θ⟫ - b ν y θ) - finrank ℝ m.direction * c : ℝ) : EReal) ≤
      criterion ν y c m x := by
  have h1 : ENNReal.ofReal (Real.exp (n * (⟪average y x, θ⟫ - b ν y θ))) ≤
      maxLikelihood ν y m x := by
    rw [mul_comm, ← prod_ofReal_f]
    exact le_iSup₂ (f := fun θ (_ : θ ∈ (m : Set _) ∩ naturalSpace ν y) ↦
      ∏ i, ENNReal.ofReal (f ν y (x i) θ)) θ hθ
  rw [criterion, EReal.coe_sub, ← log_ofReal_exp (n * _)]
  exact EReal.sub_le_sub (ENNReal.log_le_log h1) le_rfl

/-- **The criterion in terms of** `Y`: `log M(X₁, …, Xₙ) - k c = n sup (Y · θ - b(θ)) - k c`. -/
theorem criterion_eq {x : Fin n → 𝓧} (hm : ((m : Set _) ∩ naturalSpace ν y).Nonempty)
    (hbdd : BddAbove ((fun θ ↦ ⟪average y x, θ⟫ - b ν y θ) '' ((m : Set _) ∩ naturalSpace ν y)))
    (c : ℝ) :
    criterion ν y c m x =
      ((n * supLogLikelihood ν y m (average y x) - finrank ℝ m.direction * c : ℝ) : EReal) := by
  refine le_antisymm (criterion_le fun θ hθ ↦ le_csSup hbdd ⟨θ, hθ, rfl⟩) ?_
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  have hz' : z < n * supLogLikelihood ν y m (average y x) - finrank ℝ m.direction * c := by
    exact_mod_cast hz
  -- a parameter whose log-likelihood is close to the supremum
  have hex : ∃ θ ∈ (m : Set _) ∩ naturalSpace ν y,
      z < n * (⟪average y x, θ⟫ - b ν y θ) - finrank ℝ m.direction * c := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨θ, hθ⟩ := hm
      exact ⟨θ, hθ, by simpa using hz'⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (z + finrank ℝ m.direction * c) / n < supLogLikelihood ν y m (average y x) := by
      rw [div_lt_iff₀ hn']; linarith
    obtain ⟨-, ⟨θ, hθ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hm.image _) h1
    refine ⟨θ, hθ, ?_⟩
    rw [div_lt_iff₀ hn'] at hlt
    linarith
  obtain ⟨θ, hθ, hlt⟩ := hex
  exact (EReal.coe_le_coe_iff.2 hlt.le).trans (le_criterion hθ c)

/-! ### Eight or more observations -/

/-- (`s3:eight`) The factor `½ log n` of the dimension in Schwarz's criterion exceeds the factor `1`
in Akaike's if and only if there are at least eight observations. -/
theorem one_lt_half_log_iff (n : ℕ) : 1 < 1 / 2 * Real.log n ↔ 8 ≤ n := by
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor
  · intro h
    by_contra hn
    have hn7 : (n : ℝ) ≤ 7 := by exact_mod_cast (by omega : n ≤ 7)
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · norm_num at h
    have h3 : Real.log n ≤ Real.log 7 := Real.log_le_log (by exact_mod_cast hn0) hn7
    have h4 : Real.log 7 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).2 (by rw [he]; nlinarith)
    linarith
  · intro hn
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : 2 < Real.log n := (Real.lt_log_iff_exp_lt (by linarith)).2 (by rw [he]; nlinarith)
    linarith

/-- (`s3:leans`) **Schwarz's procedure leans more than Akaike's towards lower-dimensional models**
when there are eight or more observations: the model that it chooses has at most the dimension of
the one that Akaike's chooses. The maximum of the likelihood over each of the two models is assumed
finite, and the two models are not empty. -/
theorem finrank_le_of_criterion {J : Type*} {m : J → AffineSubspace ℝ (EuclideanSpace ℝ (Fin K))}
    (hn : 8 ≤ n) {x : Fin n → 𝓧} {j j' : J}
    (hne : ∀ i ∈ ({j, j'} : Set J), ((m i : Set _) ∩ naturalSpace ν y).Nonempty)
    (hbdd : ∀ i ∈ ({j, j'} : Set J), BddAbove
      ((fun θ ↦ ⟪average y x, θ⟫ - b ν y θ) '' ((m i : Set _) ∩ naturalSpace ν y)))
    (hj : ∀ i, criterion ν y (1 / 2 * Real.log n) (m i) x ≤
      criterion ν y (1 / 2 * Real.log n) (m j) x)
    (hj' : ∀ i, criterion ν y 1 (m i) x ≤ criterion ν y 1 (m j') x) :
    finrank ℝ (m j).direction ≤ finrank ℝ (m j').direction := by
  have h1 := hj j'
  have h2 := hj' j
  have hc := fun c : ℝ ↦ criterion_eq (c := c) (hne j (by simp)) (hbdd j (by simp))
  have hc' := fun c : ℝ ↦ criterion_eq (c := c) (hne j' (by simp)) (hbdd j' (by simp))
  rw [hc, hc', EReal.coe_le_coe_iff] at h1 h2
  have h3 := (one_lt_half_log_iff n).2 hn
  by_contra hlt
  have h4 : (finrank ℝ (m j').direction : ℝ) < finrank ℝ (m j).direction := by
    exact_mod_cast not_le.1 hlt
  nlinarith

/-- (`s3:differ`) **For large numbers of observations the procedures differ markedly from each
other**: for a model of positive dimension, the difference between the two criteria tends to
infinity. -/
theorem tendsto_penalty_sub (hk : 0 < finrank ℝ m.direction) :
    Tendsto (fun n : ℕ ↦ (finrank ℝ m.direction : ℝ) * (1 / 2 * Real.log n) -
      finrank ℝ m.direction * 1) atTop atTop := by
  have hk' : (0 : ℝ) < finrank ℝ m.direction := by exact_mod_cast hk
  have h : Tendsto (fun n : ℕ ↦ 1 / 2 * Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  exact tendsto_atTop_add_const_right _ _ (h.const_mul_atTop hk')

end Schwarz1978
