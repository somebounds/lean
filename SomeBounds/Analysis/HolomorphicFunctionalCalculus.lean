import Mathlib

/-!
# Holomorphic functional calculus on the character space

Extend the function from a neighbourhood of the spectrum to a compactly supported
real C¹ function F. In logarithmic coordinates the Cauchy–Riemann defect of F
vanishes near the spectrum, so we may multiply it by the resolvent and integrate.
After applying a character with value w on a, the integrand is the defect of the
divided difference of F at w, with its singularity removed. The rectangle formula
then reduces the integral to two circles, one enclosing the spectrum and one outside it.
-/

noncomputable section

namespace HolomorphicFunctionalCalculus

open Set Filter Topology Complex MeasureTheory Metric
open scoped Interval

private lemma extension_exists {K U : Set ℂ} {g : ℂ → ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hg : DifferentiableOn ℂ g U) :
    ∃ (F : ℂ → ℂ) (V : Set ℂ), ContDiff ℝ 1 F ∧ IsOpen V ∧ K ⊆ V ∧
      DifferentiableOn ℂ F V ∧ EqOn F g V ∧ Bornology.IsBounded (V ∪ Function.support F) := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  let W := thickening δ K
  have hW : IsOpen W := isOpen_thickening
  have hKW : K ⊆ W := self_subset_thickening hδ _
  have hWU : closure W ⊆ U := (closure_thickening_subset_cthickening δ K).trans hsub
  obtain ⟨V, hV, hKV, hVW⟩ := hK.exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hKW)
  obtain ⟨ψ, hψ, -, hs, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hW isClosed_closure hVW
  let F : ℂ → ℂ := fun z => (ψ z : ℂ) * g z
  have hvw : V ⊆ W := subset_closure.trans hVW
  have hfw : Function.support F ⊆ W := by
    rw [← hs]
    intro z hz he
    exact hz (by simp [F, he])
  have heq : EqOn F g V := by
    intro z hz
    simp [F, (hone z).mp (subset_closure hz)]
  refine ⟨F, V, ?_, hV, hKV, (hg.mono (hvw.trans (subset_closure.trans hWU))).congr heq,
    heq, hK.isBounded.thickening.subset (union_subset hvw hfw)⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ closure W
  · have hd : ContDiffAt ℝ 1 g z :=
      ((hg.analyticOnNhd hU z (hWU hz)).contDiffAt (n := 1)).restrict_scalars ℝ
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hψ.contDiffAt)).mul hd
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with x hx
    exact not_ne_iff.mp (fun h => hx (subset_closure (hfw h)))

/-- The integrand in the real rectangle formula. It vanishes for holomorphic functions. -/
private def defect (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  I • fderiv ℝ f z 1 - fderiv ℝ f z I

private lemma continuous_defect {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (defect f) := by
  have hc := hf.continuous_fderiv (by simp)
  unfold defect
  fun_prop

private lemma defect_zero {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    defect f z = 0 := by
  unfold defect
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

private lemma defect_mul_add {f h k : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hh : DifferentiableAt ℝ h z)
    (hk : DifferentiableAt ℂ k z) :
    defect (fun t => f t * h t + k t) z = f z * defect h z := by
  have hd := ((hf.hasFDerivAt.restrictScalars ℝ).mul hh.hasFDerivAt).add
    (hk.hasFDerivAt.restrictScalars ℝ)
  change defect (f * h + k) z = _
  unfold defect
  rw [hd.fderiv]
  simp
  ring

/-- Pull back the differential F(ζ) dζ under ζ = c + exp z. -/
private def liftExp (c : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ := exp z * F (c + exp z)

private lemma smooth_lift {F : ℂ → ℂ} (c : ℂ) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (liftExp c F) := by
  unfold liftExp
  fun_prop

private lemma smooth_dslope {F : ℂ → ℂ} {V : Set ℂ} {w : ℂ}
    (hF : ContDiff ℝ 1 F) (hV : IsOpen V) (hw : w ∈ V)
    (hd : DifferentiableOn ℂ F V) : ContDiff ℝ 1 (dslope F w) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = w
  · subst z
    have ha := ((Complex.differentiableOn_dslope (hV.mem_nhds hw)).mpr hd).analyticOnNhd hV w hw
    exact (ha.contDiffAt (n := 1)).restrict_scalars ℝ
  · have hc : ContDiffAt ℝ 1 (fun t : ℂ => (t - w)⁻¹ * (F t - F w)) z := by
      exact ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hz)).mul
        (hF.contDiffAt.sub contDiffAt_const)
    apply hc.congr_of_eventuallyEq
    filter_upwards [isOpen_ne_fun continuous_id (continuous_const (y := w)) |>.mem_nhds hz]
      with t ht
    rw [dslope_of_ne F (show t ≠ w from ht), slope_def_field, div_eq_inv_mul]

-- Multiplying by ζ - w before differentiating also covers ζ = w.
private lemma defect_identity {F : ℂ → ℂ} {V : Set ℂ} {w : ℂ}
    (hF : ContDiff ℝ 1 F) (hV : IsOpen V) (hw : w ∈ V)
    (hd : DifferentiableOn ℂ F V) (c z : ℂ) :
    defect (liftExp c F) z = (c + exp z - w) * defect (liftExp c (dslope F w)) z := by
  have he : liftExp c F = fun t =>
      (c + exp t - w) * liftExp c (dslope F w) t + exp t * F w := by
    funext t
    have h := sub_smul_dslope F w (c + exp t)
    rw [smul_eq_mul] at h
    unfold liftExp
    linear_combination -exp t * h
  rw [he]
  exact defect_mul_add (by fun_prop)
    ((smooth_lift c (smooth_dslope hF hV hw hd)).differentiable (by simp) z) (by fun_prop)

private lemma circle_lift (c : ℂ) (r : ℝ) (f : ℂ → ℂ) :
    I • (∫ y : ℝ in 0..2 * Real.pi, liftExp c f (r + y * I)) =
      ∮ z in C(c, Real.exp r), f z := by
  rw [← intervalIntegral.integral_smul]
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro y _
  simp only [liftExp, deriv_circleMap, circleMap, zero_add, ofReal_exp, exp_add, smul_eq_mul]
  ring

private lemma annulus_integral (c : ℂ) (r R : ℝ) {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ x : ℝ in r..R, ∫ y : ℝ in 0..2 * Real.pi, defect (liftExp c f) (x + y * I)) =
      (∮ z in C(c, Real.exp R), f z) - ∮ z in C(c, Real.exp r), f z := by
  have h := smooth_lift c hf
  have hrect := Complex.integral_boundary_rect_of_differentiableOn_real (liftExp c f)
    ⟨r, 0⟩ ⟨R, 2 * Real.pi⟩ (h.differentiable (by simp)).differentiableOn
    ((continuous_defect h).continuousOn.integrableOn_compact
      (isCompact_uIcc.reProdIm isCompact_uIcc))
  -- The horizontal integrals cancel by periodicity. The vertical ones trace the circles.
  rw [← circle_lift, ← circle_lift]
  simpa [defect, liftExp, exp_periodic _] using hrect.symm

private lemma circle_dslope {F : ℂ → ℂ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hzero : ∀ z ∈ sphere c R, F z = 0) (hw : w ∉ sphere c R) :
    (∮ z in C(c, R), dslope F w z) = -F w * ∮ z in C(c, R), (z - w)⁻¹ := by
  rw [← circleIntegral.integral_const_mul]
  refine circleIntegral.integral_congr hR.le fun z hz => ?_
  rw [dslope_of_ne F (ne_of_mem_of_not_mem hz hw), slope_def_field, hzero z hz,
    zero_sub, div_eq_mul_inv]

private lemma enclose {S : Set ℂ} (hs : Bornology.IsBounded S) :
    ∃ (c : ℂ) (R : ℝ), ∀ z ∈ S, 1 < dist z c ∧ dist z c < Real.exp R := by
  obtain ⟨B, hB, hb⟩ := hs.exists_pos_norm_lt
  let c : ℂ := ↑(B + 2)
  obtain ⟨D, hD, hd⟩ := hs.subset_ball_lt 0 c
  refine ⟨c, Real.log D, fun z hz => ⟨?_, by rw [Real.exp_log hD]; exact hd hz⟩⟩
  have hc : ‖c‖ = B + 2 := by
    unfold c
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have ht := norm_sub_norm_le c z
  rw [dist_comm, dist_eq_norm]
  linarith [hb z hz]

private lemma scalar_integral {F : ℂ → ℂ} {V : Set ℂ} {w c : ℂ} {R : ℝ}
    (hF : ContDiff ℝ 1 F) (hV : IsOpen V) (hw : w ∈ V) (hd : DifferentiableOn ℂ F V)
    (hen : ∀ z ∈ V ∪ Function.support F, 1 < dist z c ∧ dist z c < Real.exp R) :
    (∫ x : ℝ in 0..R, ∫ y : ℝ in 0..2 * Real.pi,
      defect (liftExp c (dslope F w)) (x + y * I)) = -F w * (2 * Real.pi * I) := by
  obtain ⟨hi, ho⟩ := hen w (Or.inl hw)
  have houter : ∀ z ∈ sphere c (Real.exp R), F z = 0 := by
    intro z hz
    exact not_ne_iff.mp fun hn => (hen z (Or.inr hn)).2.ne (mem_sphere.mp hz)
  have hinner : ∀ z ∈ sphere c 1, F z = 0 := by
    intro z hz
    exact not_ne_iff.mp fun hn => (hen z (Or.inr hn)).1.ne' (mem_sphere.mp hz)
  have hzero : (∮ z in C(c, 1), (z - w)⁻¹) = 0 := by
    have hd' : ∀ z ∈ closedBall c 1, DifferentiableAt ℂ (fun t => (t - w)⁻¹) z := by
      intro z hz
      have hn : z ≠ w := fun he => hi.not_ge (he ▸ mem_closedBall.mp hz)
      exact (differentiableAt_id.sub_const w).inv (sub_ne_zero.mpr hn)
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
      countable_empty (fun z hz => (hd' z hz).continuousAt.continuousWithinAt)
      fun z hz => hd' z (ball_subset_closedBall hz.1)
  rw [annulus_integral c 0 R (smooth_dslope hF hV hw hd), Real.exp_zero,
    circle_dslope (Real.exp_pos R) houter (fun h => ho.ne (mem_sphere.mp h)),
    circle_dslope zero_lt_one hinner (fun h => hi.ne' (mem_sphere.mp h)),
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball.mpr ho), hzero, mul_zero, sub_zero]

private lemma lift_holomorphic {F : ℂ → ℂ} {V : Set ℂ} {c z : ℂ}
    (hV : IsOpen V) (hd : DifferentiableOn ℂ F V) (hz : c + exp z ∈ V) :
    defect (liftExp c F) z = 0 := by
  apply defect_zero
  exact differentiableAt_exp.mul ((hd.differentiableAt (hV.mem_nhds hz)).comp z
    (differentiableAt_exp.const_add c))

section Algebra

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private def kernel (a : A) (c : ℂ) (F : ℂ → ℂ) (z : ℂ) : A :=
  defect (liftExp c F) z • resolvent a (c + exp z)

private lemma kernel_continuous {a : A} {F : ℂ → ℂ} {V : Set ℂ}
    (hF : ContDiff ℝ 1 F) (hV : IsOpen V) (hKV : spectrum ℂ a ⊆ V)
    (hd : DifferentiableOn ℂ F V) (c : ℂ) : Continuous (kernel a c F) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hc : Continuous (fun t => c + exp t) := by fun_prop
  -- Near the spectrum the scalar factor is identically zero.
  by_cases hz : c + exp z ∈ V
  · apply (continuousAt_const (y := (0 : A))).congr
    filter_upwards [hc.continuousAt (hV.mem_nhds hz)] with t ht
    simp [kernel, lift_holomorphic hV hd (show c + exp t ∈ V from ht)]
  · have hr : c + exp z ∈ resolventSet ℂ a :=
      spectrum.notMem_iff.mp (fun h => hz (hKV h))
    exact (continuous_defect (smooth_lift c hF)).continuousAt.smul
      ((spectrum.hasDerivAt_resolvent_const_left hr).continuousAt.comp
        (f := fun t => c + exp t) (hc.continuousAt (x := z)))

omit [CompleteSpace A] in
private lemma eval_resolvent (a : A) (χ : WeakDual.characterSpace ℂ A)
    {t : ℂ} (ht : t ∉ spectrum ℂ a) : (t - χ a) * χ (resolvent a t) = 1 := by
  have hu : t ∈ resolventSet ℂ a := spectrum.notMem_iff.mp ht
  have he : (algebraMap ℂ A t - a) * resolvent a t = 1 := by
    rw [spectrum.resolvent_eq hu]
    exact hu.unit.mul_inv
  have hm := congrArg (WeakDual.CharacterSpace.toAlgHom χ) he
  rw [map_mul, map_sub, AlgHom.commutes, map_one] at hm
  exact hm

omit [CompleteSpace A] in
private lemma eval_kernel {a : A} {F : ℂ → ℂ} {V : Set ℂ}
    (hF : ContDiff ℝ 1 F) (hV : IsOpen V) (hKV : spectrum ℂ a ⊆ V)
    (hd : DifferentiableOn ℂ F V) (χ : WeakDual.characterSpace ℂ A) (c z : ℂ) :
    χ (kernel a c F z) = defect (liftExp c (dslope F (χ a))) z := by
  have hw := hKV (WeakDual.CharacterSpace.apply_mem_spectrum χ a)
  unfold kernel
  rw [map_smul, smul_eq_mul]
  by_cases hz : c + exp z ∈ V
  · rw [lift_holomorphic hV hd hz, zero_mul,
      lift_holomorphic hV ((Complex.differentiableOn_dslope (hV.mem_nhds hw)).mpr hd) hz]
  · rw [defect_identity hF hV hw hd, mul_comm (c + exp z - χ a), mul_assoc,
      eval_resolvent a χ (fun h => hz (hKV h)), mul_one]

private lemma map_rectangle [NormedSpace ℝ A] (L : A →L[ℂ] ℂ)
    {f : ℂ → A} (hf : Continuous f) (R : ℝ) :
    L (∫ x : ℝ in 0..R, ∫ y : ℝ in 0..2 * Real.pi, f (x + y * I)) =
      ∫ x : ℝ in 0..R, ∫ y : ℝ in 0..2 * Real.pi, L (f (x + y * I)) := by
  have hi : Continuous (fun x : ℝ => ∫ y : ℝ in 0..2 * Real.pi, f (x + y * I)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  rw [← L.intervalIntegral_comp_comm (hi.intervalIntegrable 0 R)]
  apply intervalIntegral.integral_congr
  intro x _
  exact (L.intervalIntegral_comp_comm
    ((show Continuous (fun y : ℝ => f (x + y * I)) by fun_prop).intervalIntegrable _ _)).symm

end Algebra

/-- A holomorphic function on a neighbourhood of the spectrum acts on the Gelfand transform. -/
theorem gelfand_hfc_univ.{u} :
    ∀ (A : Type u) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
      (a : A) (U : Set ℂ) (g : ℂ → ℂ),
      IsOpen U → spectrum ℂ a ⊆ U → DifferentiableOn ℂ g U →
      ∃ b : A, ∀ χ : WeakDual.characterSpace ℂ A, χ b = g (χ a) := by
  intro A _ _ _ _ a U g hU hKU hg
  let _ := NormedSpace.restrictScalars ℝ ℂ A
  obtain ⟨F, V, hF, hV, hKV, hd, heq, hb⟩ :=
    extension_exists (spectrum.isCompact a) hU hKU hg
  obtain ⟨c, R, hen⟩ := enclose hb
  let J := ∫ x : ℝ in 0..R, ∫ y : ℝ in 0..2 * Real.pi, kernel a c F (x + y * I)
  refine ⟨(-(2 * Real.pi * I))⁻¹ • J, fun χ => ?_⟩
  have hw := hKV (WeakDual.CharacterSpace.apply_mem_spectrum χ a)
  let L : A →L[ℂ] ℂ := χ.val
  have hJ : χ J = -F (χ a) * (2 * Real.pi * I) := by
    change L J = _
    unfold J
    rw [map_rectangle L (kernel_continuous hF hV hKV hd c)]
    have he : ∀ z, L (kernel a c F z) = defect (liftExp c (dslope F (χ a))) z :=
      eval_kernel hF hV hKV hd χ c
    simp only [he]
    exact scalar_integral hF hV hw hd hen
  have hscale : -g (χ a) * (2 * Real.pi * I) = -(2 * Real.pi * I) * g (χ a) := by ring
  rw [map_smul, smul_eq_mul, hJ, heq hw, hscale,
    inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero])]

/-- The universe-zero form of the Gelfand holomorphic functional calculus. -/
theorem gelfand_hfc :
    ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
      (a : A) (U : Set ℂ) (g : ℂ → ℂ),
      IsOpen U → spectrum ℂ a ⊆ U → DifferentiableOn ℂ g U →
      ∃ b : A, ∀ χ : WeakDual.characterSpace ℂ A, χ b = g (χ a) :=
  gelfand_hfc_univ.{0}

end HolomorphicFunctionalCalculus
