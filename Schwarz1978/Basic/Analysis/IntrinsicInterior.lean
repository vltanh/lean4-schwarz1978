module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The intrinsic interior in terms of balls

A point `x` is in the intrinsic interior of `s` if and only if `s` contains it and every point
`x + u` with `u` small in the direction of the affine span of `s`.
-/

@[expose] public section

open AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}

theorem mem_intrinsicInterior_iff_exists_ball :
    x ∈ intrinsicInterior ℝ s ↔ x ∈ s ∧ ∃ r > 0, ∀ u ∈ (affineSpan ℝ s).direction, ‖u‖ < r →
      x + u ∈ s := by
  constructor
  · intro hx
    refine ⟨intrinsicInterior_subset hx, ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_intrinsicInterior.1 hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    refine ⟨r, hr, fun u hu hur ↦ ?_⟩
    have hmem : (z : E) + u ∈ affineSpan ℝ s := by
      rw [add_comm]; exact vadd_mem_of_mem_direction hu z.2
    have : (⟨(z : E) + u, hmem⟩ : affineSpan ℝ s) ∈ Metric.ball z r := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]; simpa using hur
    exact hball this
  · rintro ⟨hx, r, hr, hball⟩
    have hxs : x ∈ affineSpan ℝ s := subset_affineSpan ℝ s hx
    refine mem_intrinsicInterior.2 ⟨⟨x, hxs⟩, ?_, rfl⟩
    refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨r, hr, fun z hz ↦ ?_⟩)
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hz
    have := hball ((z : E) - x) (vsub_mem_direction z.2 hxs) hz
    simpa using this
