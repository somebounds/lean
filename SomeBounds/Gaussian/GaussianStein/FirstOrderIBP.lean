import SomeBounds.Gaussian.GaussianStein.SobolevLipschitz
import SomeBounds.Vendor.FoML.ToMathlib.GaussianIntegrationByParts

/-!
# Gaussian integration by parts for locally Lipschitz vector fields

On a smooth field, sum the coordinate identities in the orthonormal basis.
Both integrals are continuous in the Gaussian Sobolev norm.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace GaussianStein

abbrev Jacobian (n : ℕ) := Space n →L[ℝ] Space n

/-- Trace as a continuous linear functional on endomorphisms. -/
def traceL (n : ℕ) : Jacobian n →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ (Space n)).comp
    LinearMap.toContinuousLinearMap.symm.toLinearMap).toContinuousLinearMap

variable {n : ℕ} {f : Space n → Space n}

/-- The divergence of a vector field. -/
def divergence (f : Space n → Space n) (x : Space n) : ℝ :=
  LinearMap.trace ℝ _ (fderiv ℝ f x).toLinearMap

/-- The locally Lipschitz class in Gaussian W¹,². -/
def SteinRegular (f : Space n → Space n) : Prop :=
  LocallyLipschitz f ∧ MemLp f 2 (stdGaussian _) ∧ MemLp (fderiv ℝ f) 2 (stdGaussian _)

private theorem integral_coordinate (hs : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin n) :
    ∫ x, x i * f x i ∂stdGaussian (Space n) =
      ∫ x, fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i) i ∂stdGaussian (Space n) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let b := EuclideanSpace.basisFun (Fin n) ℝ i
  let p : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hF := p.continuous.comp hs.continuous
  have hD : Continuous (fun x ↦ p (fderiv ℝ f x b)) :=
    p.continuous.comp ((hs.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨A, hA⟩ := (hc.comp_left (map_zero p)).exists_bound_of_continuous hF
  have hDc : HasCompactSupport (fun x ↦ p (fderiv ℝ f x b)) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Jacobian n ↦ p (L b)) (map_zero p)
  obtain ⟨B, hB⟩ := hDc.exists_bound_of_continuous hD
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  rw [← map_stdGaussianPi n, integral_map_equiv (MeasurableEquiv.toLp 2 (Fin n → ℝ)),
    integral_map_equiv (MeasurableEquiv.toLp 2 (Fin n → ℝ))]
  refine FoML.ToMathlib.integral_mul_stdGaussianPi_eq_integral_partial i
    (F := fun x ↦ p (f (e x))) (F' := fun x ↦ p (fderiv ℝ f (e x) b)) (C := max A B)
    (hF.comp e.continuous).measurable (hD.comp e.continuous).measurable ?_ ?_ ?_
  · intro x
    have he : HasDerivAt (fun t ↦ e (Function.update x i t)) b (x i) := by
      rw [show b = e (Pi.single i 1) from EuclideanSpace.basisFun_apply _ _ _]
      exact e.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_update x i (x i))
    have hd : HasFDerivAt f (fderiv ℝ f (e x)) (e (Function.update x i (x i))) := by
      rw [Function.update_eq_self]
      exact (hs.differentiable_one _).hasFDerivAt
    exact p.hasFDerivAt.comp_hasDerivAt _ (hd.comp_hasDerivAt _ he)
  · intro x
    rw [← Real.norm_eq_abs]
    exact (hA (e x)).trans ((le_max_left A B).trans
      (le_mul_of_one_le_right (hA0.trans (le_max_left _ _)) (by simp)))
  · intro x
    rw [← Real.norm_eq_abs]
    exact (hB (e x)).trans (le_max_right _ _)

/-- Gaussian integration by parts for compactly supported C¹ fields. -/
theorem gaussianIBP_smooth (hs : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ x, ⟪x, f x⟫ ∂stdGaussian (Space n) = ∫ x, divergence f x ∂stdGaussian (Space n) := by
  have hi (i : Fin n) : Integrable (fun x ↦ x i * f x i) (stdGaussian (Space n)) := by
    let p : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (p.continuous.mul (p.continuous.comp hs.continuous)).integrable_of_hasCompactSupport
      (hc.comp_left (map_zero p)).mul_left
  have hd (i : Fin n) : Integrable (fun x ↦
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i) i) (stdGaussian (Space n)) := by
    let p : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
    let b := EuclideanSpace.basisFun (Fin n) ℝ i
    exact (p.continuous.comp ((hs.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := b)))).integrable_of_hasCompactSupport
      ((hc.fderiv ℝ).comp_left (g := fun L : Jacobian n ↦ p (L b)) (map_zero p))
  have hinner (x : Space n) : ⟪x, f x⟫ = ∑ i, x i * f x i := by
    simp only [PiLp.inner_apply, Real.inner_apply]
  have htrace (x : Space n) : divergence f x =
      ∑ i, fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i) i := by
    rw [divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    simp only [EuclideanSpace.basisFun_inner, ContinuousLinearMap.coe_coe]
  simp_rw [hinner, htrace]
  rw [integral_finsetSum _ fun i _ ↦ hi i, integral_finsetSum _ fun i _ ↦ hd i]
  exact Finset.sum_congr rfl fun i _ ↦ integral_coordinate hs hc i

/-- An integrated continuous bilinear form is continuous in its two L² arguments. -/
theorem tendsto_integral_bilin {α E F ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} (B : E →L[ℝ] F →L[ℝ] ℝ)
    {u : ι → α → E} {v : ι → α → F} {a : α → E} {b : α → F}
    (hu : ∀ k, MemLp (u k) 2 μ) (hv : ∀ k, MemLp (v k) 2 μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (htu : Tendsto (fun k ↦ (hu k).toLp _) l (𝓝 (ha.toLp _)))
    (htv : Tendsto (fun k ↦ (hv k).toLp _) l (𝓝 (hb.toLp _))) :
    Tendsto (fun k ↦ ∫ x, B (u k x) (v k x) ∂μ) l (𝓝 (∫ x, B (a x) (b x) ∂μ)) := by
  have he {g : α → E} {h : α → F} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
      B.lpPairing μ 2 2 (hg.toLp _) (hh.toLp _) = ∫ x, B (g x) (h x) ∂μ := by
    rw [B.lpPairing_eq_integral]
    exact integral_congr_ae ((hg.coeFn_toLp.prodMk hh.coeFn_toLp).fun_comp
      (fun p : E × F ↦ B p.1 p.2))
  have h := ((B.lpPairing μ 2 2).continuous₂.tendsto _).comp (htu.prodMk_nhds htv)
  rw [← he ha hb]
  exact h.congr fun k ↦ he (hu k) (hv k)

private theorem tendsto_integral_trace {u : ℕ → Space n → Jacobian n} {a : Space n → Jacobian n}
    (hu : ∀ k, MemLp (u k) 2 (stdGaussian _)) (ha : MemLp a 2 (stdGaussian _))
    (ht : Tendsto (fun k ↦ eLpNorm (u k - a) 2 (stdGaussian _)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, traceL n (u k x) ∂stdGaussian (Space n)) atTop
      (𝓝 (∫ x, traceL n (a x) ∂stdGaussian (Space n))) := by
  let one : Space n → ℝ := fun _ ↦ 1
  have ho : MemLp one 2 (stdGaussian _) := memLp_const _
  let B : Jacobian n →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).comp (traceL n)
  have h := tendsto_integral_bilin (u := u) (v := fun _ ↦ one) (a := a) (b := one)
    B hu (fun _ ↦ ho) ha ho ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu a ha).mpr ht)
    tendsto_const_nhds
  simpa only [B, one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_one] using h

private theorem tendsto_integral_inner {g : ℕ → Space n → Space n}
    (hg : ∀ k, MemLp (g k) 2 (stdGaussian _)) (hf : MemLp f 2 (stdGaussian _))
    (ht : Tendsto (fun k ↦ eLpNorm (g k - f) 2 (stdGaussian _)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ z, ⟪z, g k z⟫ ∂stdGaussian (Space n)) atTop
      (𝓝 (∫ z, ⟪z, f z⟫ ∂stdGaussian (Space n))) := by
  have hz := IsGaussian.memLp_id (stdGaussian (Space n)) 2 (by simp)
  exact tendsto_integral_bilin (u := fun _ ↦ id) (v := g) (a := id) (b := f)
    (innerSL ℝ) (fun _ ↦ hz) hg hz hf tendsto_const_nhds
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg f hf).mpr ht)

/-- First-order Gaussian integration by parts in every dimension. -/
theorem gaussianIBP (N : ℕ) (f : Space N → Space N) (hf : SteinRegular f) :
    ∫ z, ⟪z, f z⟫ ∂stdGaussian (Space N) = ∫ z, divergence f z ∂stdGaussian (Space N) := by
  obtain ⟨hl, h₀, h₁⟩ := hf
  obtain ⟨g, hs, hc, ht, hd⟩ := exists_smooth_approx hl h₀ h₁
  let γ := stdGaussian (Space N)
  have hg (k) : MemLp (g k) 2 γ := (hs k).continuous.memLp_of_hasCompactSupport (hc k)
  have hD (k) := smooth_fderiv_memLp (hs k) (hc k)
  have ha := tendsto_integral_inner hg h₀ ht
  have hb := tendsto_integral_trace (u := fun k ↦ fderiv ℝ (g k)) hD h₁ hd
  have he (k) : (∫ z, ⟪z, g k z⟫ ∂γ) = ∫ z, divergence (g k) z ∂γ :=
    gaussianIBP_smooth ((hs k).of_le (by simp)) (hc k)
  have hb' : Tendsto (fun k ↦ ∫ z, divergence (g k) z ∂γ) atTop
      (𝓝 (∫ z, divergence f z ∂γ)) := hb
  exact tendsto_nhds_unique (ha.congr he) hb'

end GaussianStein
