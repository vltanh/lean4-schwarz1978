module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Linear decay of a concave function away from its maximum

If a concave function lies below its value at a point `x₀` by at least `δ` on a sphere around `x₀`,
then outside the sphere it lies below that value by at least `δ` times the ratio of the distance to
the radius.
-/

@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A concave function that is at most `φ x₀ - δ` on the part of the sphere of radius `r` around `x₀`
inside its domain is at most `φ x₀ - δ ‖x - x₀‖ / r` outside the sphere. -/
theorem ConcaveOn.le_sub_mul_norm_div {s : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ s φ) {x₀ : E}
    (hx₀ : x₀ ∈ s) {r δ : ℝ} (hr : 0 < r)
    (hsphere : ∀ x ∈ s, ‖x - x₀‖ = r → φ x ≤ φ x₀ - δ) {x : E} (hx : x ∈ s)
    (hrx : r ≤ ‖x - x₀‖) : φ x ≤ φ x₀ - δ * (‖x - x₀‖ / r) := by
  have hd : 0 < ‖x - x₀‖ := hr.trans_le hrx
  set t : ℝ := r / ‖x - x₀‖ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hd).2 hrx
  have hz : (1 - t) • x₀ + t • x ∈ s := hφ.1 hx₀ hx (by linarith) ht0.le (by ring)
  have hz' : ((1 - t) • x₀ + t • x) - x₀ = t • (x - x₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hnorm : ‖((1 - t) • x₀ + t • x) - x₀‖ = r := by
    rw [hz', norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ht, div_mul_cancel₀ _ hd.ne']
  have h1 := hφ.2 hx₀ hx (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
  have h2 := hsphere _ hz hnorm
  simp only [smul_eq_mul] at h1
  have h3 : t * φ x ≤ t * φ x₀ - δ := by linarith
  have h4 : δ * (‖x - x₀‖ / r) = δ / t := by rw [ht]; field_simp
  rw [h4]
  have h5 : φ x = (t * φ x) / t := by field_simp
  rw [h5, show φ x₀ - δ / t = (t * φ x₀ - δ) / t by field_simp]
  gcongr
