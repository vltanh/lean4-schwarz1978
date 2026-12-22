module

public import Schwarz1978.Basic.MeasureTheory.AffineSubspace
public import Schwarz1978.Defs

/-!
# Lemma 1 (Section 3, pp. 462-463)

The proposition when `Y · θ - b(θ)` is `A - λ ‖θ - θ₀‖²` and the a priori distribution of `θ` is
Lebesgue measure on the model: the integral is evaluated explicitly.
-/

@[expose] public section

namespace Schwarz1978

open MeasureTheory Module AffineSubspace
open scoped RealInnerProductSpace

variable {K : ℕ}

theorem exp_mul_eq (A l t : ℝ) (n : ℕ) :
    Real.exp ((A - l * t) * n) = Real.exp (n * A) * Real.exp (-(n * l) * t) := by
  rw [← Real.exp_add]; ring_nf

/-- **Lemma 1** (`lem:1`). If `Y · θ - b(θ)` is `A - λ ‖θ - θ₀‖²` and `μⱼ` is Lebesgue measure on
`mⱼ`, the integral is `αⱼ (π / (n λ))^(kⱼ/2) e^(n A)`, the supremum is `A`, and the proposition
holds with `R = ½ kⱼ log (π / λ) + log αⱼ`. -/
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
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hint : ∫ θ in (m : Set _), α * Real.exp ((A - l * ‖θ - θ₀‖ ^ 2) * n)
        ∂μHE[finrank ℝ m.direction] =
      α * (Real.pi / (n * l)) ^ ((finrank ℝ m.direction : ℝ) / 2) * Real.exp (n * A) := by
    simp_rw [exp_mul_eq]
    rw [integral_const_mul, integral_const_mul,
      integral_exp_neg_mul_sq_norm_sub hθ₀ (by positivity : 0 < n * l)]
    ring
  refine ⟨hint, ?_, ?_⟩
  · refine IsGreatest.csSup_eq ⟨⟨θ₀, hθ₀, by simp⟩, ?_⟩
    rintro _ ⟨θ, -, rfl⟩
    have : 0 ≤ l * ‖θ - θ₀‖ ^ 2 := by positivity
    simpa using this
  · have hpi : Real.pi / (n * l) = Real.pi / l / n := by field_simp
    rw [hint, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_rpow (by positivity), Real.log_exp, hpi,
      Real.log_div (by positivity) (by positivity)]
    ring

end Schwarz1978
