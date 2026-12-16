import SomeBounds.Gaussian.GaussianStein.Pinsker

/-!
# A joint Gaussian law and the product of its marginals

Before applying the linear map, the likelihood ratio is the conditional
normal density divided by the marginal density. The quadratic terms in its
logarithm have equal expectation. After the map, we apply the event bound
to a preimage, which also covers singular maps.
-/

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace GaussianStein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Apply `M` to the standard Gaussian vector in a correlated Gaussian pair. -/
def jointGaussLaw (M : E →L[ℝ] E) (α : E) (σ2 : ℝ) : Measure (E × ℝ) :=
  ((stdGaussian E).prod (gaussianReal 0 1)).map
    (fun z ↦ (M z.1, ⟪α, z.1⟫ + √(σ2 - ‖α‖ ^ 2) * z.2))

/-- Product of the two Gaussian marginals. -/
def indepGaussProduct (M : E →L[ℝ] E) (σ2 : ℝ) : Measure (E × ℝ) :=
  ((stdGaussian E).map M).prod (gaussianReal 0 σ2.toNNReal)

namespace Channel

private def draw (α : E) (v : ℝ) (z : E × ℝ) : E × ℝ :=
  (z.1, ⟪α, z.1⟫ + √v * z.2)

private abbrev base (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  (stdGaussian E).prod (gaussianReal 0 1)

private def ratio (m v s y : ℝ) : ℝ≥0∞ :=
  gaussianPDF m v.toNNReal y / gaussianPDF 0 s.toNNReal y

private theorem ratio_measurable {X : Type*} [MeasurableSpace X] {m y : X → ℝ}
    (hm : Measurable m) (hy : Measurable y) (v s : ℝ) :
    Measurable (fun x ↦ ratio (m x) v s (y x)) :=
  (measurable_uncurry_gaussianPDF.comp
    (hm.prodMk ((measurable_const (a := v.toNNReal)).prodMk hy))).div
      ((measurable_gaussianPDF _ _).comp hy)

private theorem conditional (m : ℝ) {v s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    (gaussianReal 0 1).map (fun z ↦ m + √v * z) =
      (gaussianReal 0 s.toNNReal).withDensity (ratio m v s) := by
  have hv' := (Real.toNNReal_pos.mpr hv).ne'
  have hs' := (Real.toNNReal_pos.mpr hs).ne'
  have he : (gaussianReal 0 1).map (fun z ↦ m + √v * z) = gaussianReal m v.toNNReal := by
    change (gaussianReal 0 1).map ((m + ·) ∘ (√v * ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hv.le, Real.coe_toNNReal _ hv.le]
  rw [he, gaussianReal_of_var_ne_zero _ hv', gaussianReal_of_var_ne_zero _ hs',
    ← withDensity_mul _ (measurable_gaussianPDF _ _)
      (show Measurable (ratio m v s) from
        ratio_measurable (measurable_const (a := m)) measurable_id v s)]
  congr 1
  ext y
  exact (ENNReal.mul_div_cancel (gaussianPDF_pos _ hs' y).ne' gaussianPDF_ne_top).symm

private theorem measurable_draw (α : E) (v : ℝ) : Measurable (draw α v) := by
  unfold draw
  fun_prop

private def density (α : E) (v s : ℝ) (z : E × ℝ) := ratio ⟪α, z.1⟫ v s z.2

private theorem measurable_density (α : E) (v s : ℝ) : Measurable (density α v s) :=
  ratio_measurable (m := fun z : E × ℝ ↦ ⟪α, z.1⟫) (by fun_prop) measurable_snd v s

private theorem joint_density (α : E) {v s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    (base E).map (draw α v) =
      ((stdGaussian E).prod (gaussianReal 0 s.toNNReal)).withDensity (density α v s) := by
  ext B hB
  rw [Measure.map_apply (measurable_draw _ _) hB, base,
    Measure.prod_apply ((measurable_draw _ _) hB), withDensity_apply _ hB,
    ← lintegral_indicator hB, lintegral_prod _ ((measurable_density _ _ _).indicator hB).aemeasurable]
  apply lintegral_congr
  intro x
  have hm : MeasurableSet (Prod.mk x ⁻¹' B) := hB.preimage (by fun_prop)
  have he := congrArg (fun μ : Measure ℝ ↦ μ (Prod.mk x ⁻¹' B)) (conditional ⟪α, x⟫ hv hs)
  rw [Measure.map_apply (by fun_prop) hm, withDensity_apply _ hm, ← lintegral_indicator hm] at he
  refine he.trans ?_
  apply lintegral_congr
  intro y
  by_cases hxy : (x, y) ∈ B <;> simp [Set.indicator, hxy, density]

private theorem log_pdf (m y : ℝ) {s : ℝ} (hs : 0 < s) :
    log (gaussianPDFReal m s.toNNReal y) =
      -(log (2 * π) + log s) / 2 - (y - m) ^ 2 / (2 * s) := by
  rw [gaussianPDFReal, Real.coe_toNNReal _ hs.le,
    log_mul (by positivity) (exp_pos _).ne', log_inv, log_sqrt (by positivity),
    log_mul (by positivity) hs.ne', log_exp]
  ring

private theorem log_ratio (m y : ℝ) {v s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    log (ratio m v s (m + √v * y)).toReal =
      -(1 / 2 : ℝ) * log (v / s) + (m + √v * y) ^ 2 / (2 * s) - y ^ 2 / 2 := by
  rw [ratio, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    log_div (gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr hv).ne').ne'
      (gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr hs).ne').ne',
    log_pdf _ _ hv, log_pdf _ _ hs, log_div hv.ne' hs.ne', add_sub_cancel_left,
    sub_zero, mul_pow, Real.sq_sqrt hv.le]
  field_simp
  ring

private theorem noise_moment :
    Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) ∧
    (∫ z, z ^ 2 ∂gaussianReal 0 1) = 1 := by
  refine ⟨(memLp_id_gaussianReal' 2 (by simp)).integrable_sq, ?_⟩
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
  simpa using h

private theorem output_moment (α : E) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z ↦ (draw α v z).2 ^ 2) (base E) ∧
    (∫ z, (draw α v z).2 ^ 2 ∂base E) = ‖α‖ ^ 2 + v := by
  let L := InnerProductSpace.toDual ℝ E α
  have hx := IsGaussian.memLp_dual (stdGaussian E) L 2 (by simp)
  have hy : MemLp (fun y ↦ √v * y) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).const_mul _
  have hm : MemLp (fun z ↦ L z.1 + √v * z.2) 2 (base E) :=
    (hx.comp_fst _).add (hy.comp_snd _)
  refine ⟨hm.integrable_sq, ?_⟩
  have he : (∫ z, L z.1 + √v * z.2 ∂base E) = 0 := by
    rw [integral_add ((hx.integrable (by norm_num)).comp_fst _)
      ((hy.integrable (by norm_num)).comp_snd _), integral_fun_fst L,
      integral_fun_snd (fun y ↦ √v * y), integral_const_mul,
      integral_strongDual_stdGaussian, integral_id_gaussianReal]
    simp
  have h := variance_add_prod hx hy
  rw [variance_eq_integral hm.aemeasurable, he, variance_dual_stdGaussian,
    variance_const_mul _ (fun t ↦ t), variance_fun_id_gaussianReal, Real.sq_sqrt hv.le] at h
  simpa [L, draw, base, InnerProductSpace.toDual_apply_apply] using h

private theorem entropy (α : E) {v s : ℝ} (hv : 0 < v) (hs : 0 < s)
    (he : ‖α‖ ^ 2 + v = s) :
    klDiv ((base E).map (draw α v)) ((stdGaussian E).prod (gaussianReal 0 s.toNNReal)) =
      ENNReal.ofReal (-(1 / 2 : ℝ) * log (v / s)) := by
  let P := (base E).map (draw α v)
  let Q := (stdGaussian E).prod (gaussianReal 0 s.toNNReal)
  let c := -(1 / 2 : ℝ) * log (v / s)
  have hm := (measurable_draw α v).aemeasurable (μ := base E)
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have hd : P = Q.withDensity (density α v s) := joint_density α hv hs
  have hac : P ≪ Q := hd.symm ▸ withDensity_absolutelyContinuous Q (density α v s)
  have hr : P.rnDeriv Q =ᵐ[Q] density α v s := by
    rw [hd]
    exact Measure.rnDeriv_withDensity Q (measurable_density α v s)
  have hl : (fun z ↦ llr P Q (draw α v z)) =ᵐ[base E]
      fun z ↦ c + (draw α v z).2 ^ 2 / (2 * s) - z.2 ^ 2 / 2 := by
    filter_upwards [ae_of_ae_map hm (hac.ae_le hr)] with z hz
    rw [llr, hz]
    exact log_ratio ⟪α, z.1⟫ z.2 hv hs
  obtain ⟨ho, ho'⟩ := output_moment α hv
  have hi : Integrable (fun z ↦ c + (draw α v z).2 ^ 2 / (2 * s)) (base E) :=
    (integrable_const _).add (ho.div_const _)
  have hn : Integrable (fun z ↦ z.2 ^ 2 / 2) (base E) :=
    (noise_moment.1.comp_snd _).div_const _
  have hi' : Integrable (llr P Q) P :=
    (integrable_map_measure (measurable_llr P Q).aestronglyMeasurable hm).mpr
      ((hi.sub hn).congr hl.symm)
  rw [klDiv_of_ac_of_integrable hac hi', probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_map hm (measurable_llr P Q).aestronglyMeasurable, integral_congr_ae hl,
    integral_sub hi hn, integral_add (integrable_const _) (ho.div_const _),
    integral_const, probReal_univ, one_smul, integral_div, ho', he, integral_div, base,
    integral_fun_snd (fun y : ℝ ↦ y ^ 2), noise_moment.2, probReal_univ, one_smul]
  congr 1
  dsimp only [c]
  field_simp
  ring

private theorem nonneg {t s : ℝ} (hs : 0 < s) (ha : t ^ 2 < s) :
    0 ≤ -(1 / 2 : ℝ) * log (1 - t ^ 2 / s) := by
  refine mul_nonneg_of_nonpos_of_nonpos (by norm_num) (log_nonpos ?_ ?_)
  · exact sub_nonneg.mpr ((div_lt_one hs).mpr ha).le
  · exact sub_le_self _ (by positivity)

end Channel

/-- The exact divergence before applying any linear map to the first coordinate. -/
theorem gaussianKL (α : E) (σ2 : ℝ) (hs : 0 < σ2) (ha : ‖α‖ ^ 2 < σ2) :
    klDiv (jointGaussLaw (ContinuousLinearMap.id ℝ E) α σ2)
      (indepGaussProduct (ContinuousLinearMap.id ℝ E) σ2) =
        ENNReal.ofReal (-(1 / 2 : ℝ) * Real.log (1 - ‖α‖ ^ 2 / σ2)) := by
  have he : 1 - ‖α‖ ^ 2 / σ2 = (σ2 - ‖α‖ ^ 2) / σ2 := by
    rw [sub_div, div_self hs.ne']
  rw [he, indepGaussProduct, show ⇑(ContinuousLinearMap.id ℝ E) = id from rfl, Measure.map_id]
  exact Channel.entropy α (sub_pos.mpr ha) hs (by ring)

/-- Pinsker after an arbitrary linear map on the vector coordinate. -/
theorem gaussianTV (M : E →L[ℝ] E) (α : E) (σ2 : ℝ) (hs : 0 < σ2) (ha : ‖α‖ ^ 2 < σ2)
    (B : Set (E × ℝ)) (hB : MeasurableSet B) :
    |(jointGaussLaw M α σ2).real B - (indepGaussProduct M σ2).real B| ≤
      √((1 / 2 : ℝ) * (-(1 / 2 : ℝ) * log (1 - ‖α‖ ^ 2 / σ2))) := by
  let I := ContinuousLinearMap.id ℝ E
  let P := jointGaussLaw I α σ2
  let Q := indepGaussProduct I σ2
  let T := Prod.map M (id : ℝ → ℝ)
  have hT : Measurable T := M.measurable.prodMap measurable_id
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      (Channel.measurable_draw α (σ2 - ‖α‖ ^ 2)).aemeasurable).mpr inferInstance
  have eQ : Q = (stdGaussian E).prod (gaussianReal 0 σ2.toNNReal) := by
    change ((stdGaussian E).map id).prod _ = _
    rw [Measure.map_id]
  have hQ : IsProbabilityMeasure Q := eQ.symm ▸ inferInstanceAs
    (IsProbabilityMeasure ((stdGaussian E).prod (gaussianReal 0 σ2.toNNReal)))
  have he : klDiv P Q = ENNReal.ofReal (-(1 / 2 : ℝ) * log (1 - ‖α‖ ^ 2 / σ2)) :=
    gaussianKL α σ2 hs ha
  have hf := klDiv_ne_top_iff.mp (show klDiv P Q ≠ ∞ by rw [he]; exact ENNReal.ofReal_ne_top)
  have hp : P.map T = jointGaussLaw M α σ2 := by
    change ((Channel.base E).map (Channel.draw α (σ2 - ‖α‖ ^ 2))).map T = _
    rw [Measure.map_map hT (Channel.measurable_draw _ _)]
    rfl
  have hq : Q.map T = indepGaussProduct M σ2 := by
    rw [eQ, ← Measure.map_prod_map _ _ M.measurable measurable_id, Measure.map_id]
    rfl
  have hn := Channel.nonneg hs ha
  rw [← hp, ← hq, map_measureReal_apply hT hB, map_measureReal_apply hT hB,
    ← ENNReal.toReal_ofReal hn, ← he]
  exact pinsker hf.1 hf.2 _ (hB.preimage hT)

/-- The joint-versus-product bound on Euclidean space, with the constant used
in the Gaussian decoupling premise. -/
theorem gaussianKLPinsker {p : ℕ} (M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (α : EuclideanSpace ℝ (Fin p)) (σ2 : ℝ) (hs : 0 < σ2) (ha : ‖α‖ ^ 2 < σ2)
    (B : Set (EuclideanSpace ℝ (Fin p) × ℝ)) (hB : MeasurableSet B) :
    |(jointGaussLaw M α σ2).real B - (indepGaussProduct M σ2).real B| ≤
      √(-(1 / 2 : ℝ) * log (1 - ‖α‖ ^ 2 / σ2)) := by
  refine (gaussianTV M α σ2 hs ha B hB).trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_of_le_one_left (Channel.nonneg hs ha) (by norm_num)

end GaussianStein
