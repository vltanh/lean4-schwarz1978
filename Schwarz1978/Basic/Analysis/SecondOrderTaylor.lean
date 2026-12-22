module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The Taylor formula of the second order

For a real function on a normed space that is differentiable near a point, with a derivative that
is differentiable at the point, the error of the quadratic Taylor polynomial is `o(‖h‖²)`.
-/

@[expose] public section

open Filter Topology Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Taylor's formula of the second order**, with Peano's remainder. -/
theorem isLittleO_taylor_two {φ : E → ℝ} {φ' : E → E →L[ℝ] ℝ} {H : E →L[ℝ] E →L[ℝ] ℝ} {x₀ : E}
    (h1 : ∀ᶠ x in 𝓝 x₀, HasFDerivAt φ (φ' x) x) (h2 : HasFDerivAt φ' H x₀)
    (hsymm : ∀ u v, H u v = H v u) :
    (fun h ↦ φ (x₀ + h) - φ x₀ - φ' x₀ h - H h h / 2) =o[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
  rw [isLittleO_iff]
  intro ε hε
  have h2' := (hasFDerivAt_iff_isLittleO_nhds_zero.1 h2)
  rw [isLittleO_iff] at h2'
  have h2'' := h2' hε
  have h1' : ∀ᶠ h in 𝓝 (0 : E), HasFDerivAt φ (φ' (x₀ + h)) (x₀ + h) := by
    have : Tendsto (fun h : E ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
      simpa using (continuous_const.add continuous_id).tendsto (0 : E) (f := fun h : E ↦ x₀ + h)
    exact this.eventually h1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1'.and h2'')
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with h hh
  set R : E → ℝ := fun h ↦ φ (x₀ + h) - φ x₀ - φ' x₀ h - H h h / 2 with hR
  have hseg : ∀ z ∈ segment ℝ (0 : E) h, ‖z‖ ≤ ‖h‖ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    rw [smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hderiv : ∀ z ∈ segment ℝ (0 : E) h,
      HasFDerivWithinAt R (φ' (x₀ + z) - φ' x₀ - H z) (segment ℝ 0 h) z := by
    intro z hz
    have hzb : z ∈ Metric.ball (0 : E) r := by
      rw [mem_ball_zero_iff] at hh ⊢
      exact (hseg z hz).trans_lt hh
    have hd1 : HasFDerivAt (fun h ↦ φ (x₀ + h)) (φ' (x₀ + z)) z := by
      have := (hball z hzb).1.comp z ((hasFDerivAt_id z).const_add x₀)
      rwa [ContinuousLinearMap.comp_id] at this
    have hd2 : HasFDerivAt (fun h ↦ H h h) (H z + H.flip z) z := by
      have := H.hasFDerivAt (x := z) |>.clm_apply (hasFDerivAt_id z)
      rwa [ContinuousLinearMap.comp_id] at this
    have hd := ((hd1.sub_const (φ x₀)).sub (φ' x₀).hasFDerivAt).sub (hd2.const_mul (1 / 2 : ℝ))
    refine (hd.congr_fderiv ?_).hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · ext v
      simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
      rw [hsymm v z]; ring
    · exact Eventually.of_forall fun z ↦ by simp [hR]; ring
    · simp [hR]; ring
  have hbound : ∀ z ∈ segment ℝ (0 : E) h, ‖φ' (x₀ + z) - φ' x₀ - H z‖ ≤ ε * ‖h‖ := by
    intro z hz
    have hzb : z ∈ Metric.ball (0 : E) r := by
      rw [mem_ball_zero_iff] at hh ⊢
      exact (hseg z hz).trans_lt hh
    exact (hball z hzb).2.trans (by gcongr; exact hseg z hz)
  have := (convex_segment (𝕜 := ℝ) (0 : E) h).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbound (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have h0 : R 0 = 0 := by simp [hR]
  rw [h0, sub_zero, sub_zero] at this
  calc ‖R h‖ ≤ ε * ‖h‖ * ‖h‖ := this
    _ = ε * ‖‖h‖ ^ 2‖ := by rw [norm_pow, norm_norm]; ring
