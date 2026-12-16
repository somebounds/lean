import SomeBounds.Gaussian.GaussianStein.SmoothStein

/-!
# The Bellec–Zhang second-order Gaussian Stein identity

The smooth identity applied to differences shows that the residuals form
a Cauchy sequence in L². A common almost-everywhere convergent subsequence
identifies the limit, without assuming that xᵀf is square integrable.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace GaussianStein

variable {n : ℕ} {f : Space n → Space n}

private def energy (u : Lp (Space n) 2 (stdGaussian (Space n)))
    (A : Lp (Jacobian n) 2 (stdGaussian (Space n))) : ℝ :=
  ‖u‖ ^ 2 + (traceProd n).lpPairing (stdGaussian (Space n)) 2 2 A A

private theorem tendsto_quadratic {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {u : ι → E} {v : E} (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hu : Tendsto u l (𝓝 v)) : Tendsto (fun k ↦ B (u k) (u k)) l (𝓝 (B v v)) :=
  (B.continuous₂.tendsto (v, v)).comp (hu.prodMk_nhds hu)

private theorem quadratic_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) : B 0 0 = 0 := map_zero (B 0)

private theorem tendsto_energy {ι : Type*} {l : Filter ι}
    {u : ι → Lp (Space n) 2 (stdGaussian (Space n))}
    {A : ι → Lp (Jacobian n) 2 (stdGaussian (Space n))} {v B}
    (hu : Tendsto u l (𝓝 v)) (hA : Tendsto A l (𝓝 B)) :
    Tendsto (fun k ↦ energy (u k) (A k)) l (𝓝 (energy v B)) :=
  (hu.norm.pow 2).add (tendsto_quadratic
    ((traceProd n).lpPairing (stdGaussian (Space n)) 2 2) hA)

private theorem norm_sq_toLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : α → E} (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem norm_sq_real_toLp {u : Space n → ℝ} (hu : MemLp u 2 (stdGaussian _)) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 ∂stdGaussian (Space n) := by
  simp only [norm_sq_toLp hu, Real.norm_eq_abs, sq_abs]

private theorem energy_eq_integral (h₀ : MemLp f 2 (stdGaussian _))
    (h₁ : MemLp (fderiv ℝ f) 2 (stdGaussian _)) :
    energy (h₀.toLp _) (h₁.toLp _) =
      ∫ x, (‖f x‖ ^ 2 + traceProd n (fderiv ℝ f x) (fderiv ℝ f x)) ∂stdGaussian (Space n) := by
  have hi := (memLp_two_iff_integrable_sq_norm h₀.aestronglyMeasurable).mp h₀
  have hd := memLp_one_iff_integrable.mp ((traceProd n).memLp_of_bilin 1 h₁ h₁)
  rw [energy, norm_sq_toLp h₀, ContinuousLinearMap.lpPairing_eq_integral, integral_add hi hd]
  exact congrArg (_ + ·) (integral_congr_ae <| h₁.coeFn_toLp.fun_comp
    (fun L ↦ traceProd n L L))

private theorem smooth_norm_sq (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h₀ : MemLp f 2 (stdGaussian _)) (h₁ : MemLp (fderiv ℝ f) 2 (stdGaussian _)) :
    ‖(residual_memLp_smooth hs hc).toLp _‖ ^ 2 = energy (h₀.toLp _) (h₁.toLp _) := by
  rw [norm_sq_real_toLp, energy_eq_integral]
  exact bellecZhang_smooth hs hc

private theorem smooth_dist_sq {g : Space n → Space n}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs' : ContDiff ℝ ∞ g) (hc' : HasCompactSupport g)
    (hf : MemLp f 2 (stdGaussian _)) (hg : MemLp g 2 (stdGaussian _))
    (hDf : MemLp (fderiv ℝ f) 2 (stdGaussian _)) (hDg : MemLp (fderiv ℝ g) 2 (stdGaussian _)) :
    dist ((residual_memLp_smooth hs hc).toLp _) ((residual_memLp_smooth hs' hc').toLp _) ^ 2 =
      energy (hf.toLp _ - hg.toLp _) (hDf.toLp _ - hDg.toLp _) := by
  have hd : fderiv ℝ (f - g) = fderiv ℝ f - fderiv ℝ g := by
    funext x
    exact fderiv_sub (hs.differentiable (by simp) x) (hs'.differentiable (by simp) x)
  have hr : residual (f - g) = residual f - residual g := by
    funext x
    change ⟪x, (f - g) x⟫ - traceL n (fderiv ℝ (f - g) x) =
      (⟪x, f x⟫ - traceL n (fderiv ℝ f x)) - (⟪x, g x⟫ - traceL n (fderiv ℝ g x))
    rw [hd, Pi.sub_apply, Pi.sub_apply, inner_sub_right, map_sub]
    ring
  have hsr := hs.sub hs'
  have hcr := hc.sub hc'
  have hD := smooth_fderiv_memLp hsr hcr
  have hR := residual_memLp_smooth hsr hcr
  have hR' := (residual_memLp_smooth hs hc).sub (residual_memLp_smooth hs' hc')
  rw [dist_eq_norm, ← MemLp.toLp_sub, ← MemLp.toLp_sub, ← MemLp.toLp_sub,
    ← hR.toLp_congr hR' (EventuallyEq.of_eq hr),
    ← hD.toLp_congr (hDf.sub hDg) (EventuallyEq.of_eq hd)]
  exact smooth_norm_sq hsr hcr (hf.sub hg) hD

private theorem residual_cauchy {g : ℕ → Space n → Space n}
    (hs : ∀ k, ContDiff ℝ ∞ (g k)) (hc : ∀ k, HasCompactSupport (g k))
    (hg : ∀ k, MemLp (g k) 2 (stdGaussian _))
    (hd : ∀ k, MemLp (fderiv ℝ (g k)) 2 (stdGaussian _))
    {u : Lp (Space n) 2 (stdGaussian (Space n))}
    {A : Lp (Jacobian n) 2 (stdGaussian (Space n))}
    (hu : Tendsto (fun k ↦ (hg k).toLp _) atTop (𝓝 u))
    (hA : Tendsto (fun k ↦ (hd k).toLp _) atTop (𝓝 A)) :
    CauchySeq (fun k ↦ (residual_memLp_smooth (hs k) (hc k)).toLp _) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have ht := tendsto_energy ((hu.comp tendsto_fst).sub (hu.comp tendsto_snd))
    ((hA.comp tendsto_fst).sub (hA.comp tendsto_snd))
  have he : energy (u - u) (A - A) = 0 := by
    rw [sub_self, sub_self, energy, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_add]
    exact quadratic_zero ((traceProd n).lpPairing (stdGaussian (Space n)) 2 2)
  rw [he] at ht
  have h := ht.sqrt
  rw [Real.sqrt_zero] at h
  apply h.congr
  rintro ⟨i, j⟩
  dsimp only [Function.comp_apply]
  rw [← smooth_dist_sq (hs i) (hc i) (hs j) (hc j) (hg i) (hg j) (hd i) (hd j),
    Real.sqrt_sq dist_nonneg]

/-- A limit of the residuals in L² agrees almost everywhere with the
residual of the limit field. -/
private theorem residual_limit {g : ℕ → Space n → Space n}
    (hr : ∀ k, MemLp (residual (g k)) 2 (stdGaussian _))
    (ht : Tendsto (fun k ↦ eLpNorm (g k - f) 2 (stdGaussian _)) atTop (𝓝 0))
    (hd : Tendsto (fun k ↦ eLpNorm (fderiv ℝ (g k) - fderiv ℝ f) 2 (stdGaussian _)) atTop (𝓝 0))
    {R : Lp ℝ 2 (stdGaussian (Space n))}
    (hR : Tendsto (fun k ↦ (hr k).toLp _) atTop (𝓝 R)) :
    R =ᵐ[stdGaussian (Space n)] residual f := by
  have hm : TendstoInMeasure (stdGaussian (Space n)) (fun k ↦ residual (g k)) atTop R :=
    (tendstoInMeasure_of_tendsto_Lp hR).congr_left fun k ↦ (hr k).coeFn_toLp
  obtain ⟨p, hp, hu⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) ht).exists_seq_tendsto_ae
  obtain ⟨q, hq, hA⟩ := ((tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num) hd).comp hp.tendsto_atTop).exists_seq_tendsto_ae
  apply tendstoInMeasure_ae_unique (hm.comp (hp.tendsto_atTop.comp hq.tendsto_atTop))
  apply tendstoInMeasure_of_tendsto_ae (fun j ↦ (hr (p (q j))).aestronglyMeasurable)
  filter_upwards [hu, hA] with x hx hDx
  have hv := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) (hx.comp hq.tendsto_atTop)
  exact hv.sub (((traceL n).continuous.tendsto _).comp hDx)

private theorem residual_memLp_and_identity (hf : SteinRegular f) :
    MemLp (residual f) 2 (stdGaussian _) ∧
    (∫ x, residual f x ^ 2 ∂stdGaussian (Space n)) =
      ∫ x, (‖f x‖ ^ 2 + traceProd n (fderiv ℝ f x) (fderiv ℝ f x)) ∂stdGaussian (Space n) := by
  obtain ⟨hl, h₀, h₁⟩ := hf
  obtain ⟨g, hs, hc, ht, hd⟩ := exists_smooth_approx hl h₀ h₁
  have hg (k) : MemLp (g k) 2 (stdGaussian _) :=
    (hs k).continuous.memLp_of_hasCompactSupport (hc k)
  have hD (k) := smooth_fderiv_memLp (hs k) (hc k)
  have hr (k) := residual_memLp_smooth (hs k) (hc k)
  have hu := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg f h₀).mpr ht
  have hA := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hD _ h₁).mpr hd
  obtain ⟨R, hR⟩ := cauchySeq_tendsto_of_complete (residual_cauchy hs hc hg hD hu hA)
  have he := residual_limit hr ht hd hR
  have hmem := (memLp_congr_ae he).mp (Lp.memLp R)
  have hto : hmem.toLp _ = R := Lp.ext (hmem.coeFn_toLp.trans he.symm)
  refine ⟨hmem, ?_⟩
  rw [← norm_sq_real_toLp hmem, hto, ← energy_eq_integral h₀ h₁]
  have heq (k) := smooth_norm_sq (hs k) (hc k) (hg k) (hD k)
  exact tendsto_nhds_unique ((hR.norm.pow 2).congr heq) (tendsto_energy hu hA)

/-- A locally Lipschitz field in Gaussian W¹,² has a square-integrable Stein residual. -/
theorem residual_memLp (hf : SteinRegular f) :
    MemLp (residual f) 2 (stdGaussian _) :=
  (residual_memLp_and_identity hf).1

/-- The integrand on the left of the second-order identity is integrable. -/
theorem integrable_residual_sq (hf : SteinRegular f) :
    Integrable (fun x ↦ (⟪x, f x⟫ - divergence f x) ^ 2) (stdGaussian _) :=
  (residual_memLp hf).integrable_sq

/-- Bellec–Zhang's second-order Stein identity for locally Lipschitz fields
in Gaussian W¹,². The trace is taken after composing the Jacobian with itself. -/
theorem bellecZhang (N : ℕ) (f : Space N → Space N) (hf : SteinRegular f) :
    ∫ z, (⟪z, f z⟫ - divergence f z) ^ 2 ∂stdGaussian (Space N) =
      ∫ z, (‖f z‖ ^ 2 + LinearMap.trace ℝ _
        ((fderiv ℝ f z).toLinearMap ∘ₗ (fderiv ℝ f z).toLinearMap)) ∂stdGaussian (Space N) :=
  (residual_memLp_and_identity hf).2

/-- The second-order identity as a sum of two finite integrals. -/
theorem bellecZhang_split (hf : SteinRegular f) :
    ∫ z, (⟪z, f z⟫ - divergence f z) ^ 2 ∂stdGaussian (Space n) =
      (∫ z, ‖f z‖ ^ 2 ∂stdGaussian (Space n)) +
      ∫ z, LinearMap.trace ℝ _
        ((fderiv ℝ f z).toLinearMap ∘ₗ (fderiv ℝ f z).toLinearMap) ∂stdGaussian (Space n) := by
  rw [bellecZhang n f hf]
  exact integral_add ((memLp_two_iff_integrable_sq_norm hf.2.1.aestronglyMeasurable).mp hf.2.1)
    (memLp_one_iff_integrable.mp ((traceProd n).memLp_of_bilin 1 hf.2.2 hf.2.2))

end GaussianStein
