import SomeBounds.Gaussian.GaussianStein.FirstOrderIBP

/-!
# Second-order Gaussian integration by parts on smooth fields

Apply first-order integration by parts to the fields (xᵀf − div f) f and
(Df) f. Symmetry of the second derivative makes the two derivatives of
the divergence cancel.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace GaussianStein

variable {n : ℕ} {f : Space n → Space n}

/-- The Gaussian Stein residual xᵀf − div f. -/
def residual (f : Space n → Space n) (x : Space n) : ℝ := ⟪x, f x⟫ - divergence f x

/-- The bilinear form (A,B) ↦ tr(AB) on endomorphisms. -/
def traceProd (n : ℕ) : Jacobian n →L[ℝ] Jacobian n →L[ℝ] ℝ :=
  ((traceL n).postcomp (Jacobian n)).comp
    (ContinuousLinearMap.compL ℝ (Space n) (Space n) (Space n))

/-- The Sobolev bounds give integrability of the right-hand side of the second-order identity. -/
theorem integrable_energy (h₀ : MemLp f 2 (stdGaussian _))
    (h₁ : MemLp (fderiv ℝ f) 2 (stdGaussian _)) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 + traceProd n (fderiv ℝ f x) (fderiv ℝ f x))
      (stdGaussian _) :=
  ((memLp_two_iff_integrable_sq_norm h₀.aestronglyMeasurable).mp h₀).add
    (memLp_one_iff_integrable.mp ((traceProd n).memLp_of_bilin 1 h₁ h₁))

private theorem residual_contDiff (hs : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (residual f) :=
  (contDiff_id.inner ℝ hs).sub ((traceL n).contDiff.comp (hs.fderiv_right (by simp)))

private theorem residual_compact (hc : HasCompactSupport f) : HasCompactSupport (residual f) := by
  have hi : HasCompactSupport (fun x ↦ ⟪x, f x⟫) := by
    refine hc.mono fun x hx he ↦ hx ?_
    exact (congrArg (fun v ↦ ⟪x, v⟫) he).trans (inner_zero_right x)
  exact hi.sub ((hc.fderiv ℝ).comp_left (map_zero (traceL n)))

/-- The residual of a smooth compactly supported field belongs to Gaussian L². -/
theorem residual_memLp_smooth (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (residual f) 2 (stdGaussian _) :=
  (residual_contDiff hs).continuous.memLp_of_hasCompactSupport (residual_compact hc)

private theorem integral_residual (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ x, residual f x ∂stdGaussian (Space n) = 0 := by
  have h₀ : MemLp f 2 (stdGaussian _) := hs.continuous.memLp_of_hasCompactSupport hc
  have h₁ := smooth_fderiv_memLp hs hc
  have hi := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1
    (IsGaussian.memLp_id (stdGaussian (Space n)) 2 (by simp)) h₀)
  have hd := ((traceL n).comp_memLp' h₁).integrable (by norm_num)
  exact (integral_sub hi hd).trans (sub_eq_zero.mpr
    (gaussianIBP_smooth (hs.of_le (by simp)) hc))

private theorem residual_smul {r : Space n → ℝ} {x : Space n}
    (hr : DifferentiableAt ℝ r x) (hf : DifferentiableAt ℝ f x) :
    residual (r • f) x = r x * residual f x - fderiv ℝ r x (f x) := by
  have htr : traceL n ((fderiv ℝ r x).smulRight (f x)) = fderiv ℝ r x (f x) :=
    LinearMap.trace_smulRight (fderiv ℝ r x).toLinearMap (f x)
  change ⟪x, r x • f x⟫ - traceL n (fderiv ℝ (r • f) x) =
    r x * (⟪x, f x⟫ - traceL n (fderiv ℝ f x)) - _
  rw [inner_smul_right, fderiv_smul hr hf, map_add, map_smul, smul_eq_mul, htr]
  ring

private theorem directional_residual (hs : ContDiff ℝ ∞ f) (x : Space n) :
    fderiv ℝ (residual f) x (f x) =
      ⟪x, fderiv ℝ f x (f x)⟫ + ‖f x‖ ^ 2 -
        traceL n (fderiv ℝ (fderiv ℝ f) x (f x)) := by
  have hf := (hs.differentiable (by simp) x).hasFDerivAt
  have hd := ((hs.fderiv_right (m := 1) (by simp)).differentiable_one x).hasFDerivAt
  have he := ((hasFDerivAt_id x).inner ℝ hf).sub ((traceL n).hasFDerivAt.comp x hd)
  rw [show fderiv ℝ (residual f) x = _ from he.fderiv]
  change (fderivInnerCLM ℝ (x, f x)) (f x, fderiv ℝ f x (f x)) - _ = _
  rw [fderivInnerCLM_apply, real_inner_self_eq_norm_sq]
  rfl

private theorem divergence_directional (hs : ContDiff ℝ ∞ f) (x : Space n) :
    divergence (fun y ↦ fderiv ℝ f y (f y)) x =
      traceProd n (fderiv ℝ f x) (fderiv ℝ f x) +
        traceL n (fderiv ℝ (fderiv ℝ f) x (f x)) := by
  have hf := (hs.differentiable (by simp) x).hasFDerivAt
  have hd := ((hs.fderiv_right (m := 1) (by simp)).differentiable_one x).hasFDerivAt
  have hsym : (fderiv ℝ (fderiv ℝ f) x).flip (f x) = fderiv ℝ (fderiv ℝ f) x (f x) := by
    ext v : 1
    exact (hs.contDiffAt.isSymmSndFDerivAt (by simp)).eq v (f x)
  change traceL n (fderiv ℝ (fun y ↦ fderiv ℝ f y (f y)) x) = _
  rw [(hd.clm_apply hf).fderiv, map_add, hsym]
  rfl

private theorem residual_sq (hs : ContDiff ℝ ∞ f) (x : Space n) :
    residual f x ^ 2 =
      (‖f x‖ ^ 2 + traceProd n (fderiv ℝ f x) (fderiv ℝ f x)) +
      (residual (residual f • f) x + residual (fun y ↦ fderiv ℝ f y (f y)) x) := by
  rw [residual_smul ((residual_contDiff hs).differentiable (by simp) x)
    (hs.differentiable (by simp) x), directional_residual hs,
    show residual (fun y ↦ fderiv ℝ f y (f y)) x =
      ⟪x, fderiv ℝ f x (f x)⟫ - divergence (fun y ↦ fderiv ℝ f y (f y)) x from rfl,
    divergence_directional hs]
  ring

/-- Bellec–Zhang's second-order identity for smooth, compactly supported vector fields. -/
theorem bellecZhang_smooth (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ x, residual f x ^ 2 ∂stdGaussian (Space n) =
      ∫ x, (‖f x‖ ^ 2 + traceProd n (fderiv ℝ f x) (fderiv ℝ f x)) ∂stdGaussian (Space n) := by
  have hu := (residual_contDiff hs).smul hs
  have hv : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x (f x)) :=
    (hs.fderiv_right (by simp)).clm_apply hs
  have huc : HasCompactSupport (residual f • f) := hc.smul_left
  have hvc : HasCompactSupport (fun x ↦ fderiv ℝ f x (f x)) := by
    refine hc.mono fun x hx he ↦ hx ?_
    exact (congrArg (fderiv ℝ f x) he).trans (map_zero _)
  have iu := (residual_memLp_smooth hu huc).integrable (by norm_num)
  have iv := (residual_memLp_smooth hv hvc).integrable (by norm_num)
  have ie := integrable_energy (hs.continuous.memLp_of_hasCompactSupport hc)
    (smooth_fderiv_memLp hs hc)
  simp_rw [residual_sq hs]
  refine (integral_add ie (iu.add iv)).trans ?_
  rw [integral_add' iu iv, integral_residual hu huc,
    integral_residual hv hvc, add_zero, add_zero]

end GaussianStein
