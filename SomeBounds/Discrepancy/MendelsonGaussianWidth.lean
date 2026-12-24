import SomeBounds.Chaining.GenericChaining.MajorizingMeasures

/-!
# Finite widths from a bounded part of a Gaussian law

Mendelson, arXiv:1104.1508v1, Def. 2.6 and Thm. 2.7, p. 11.
Talagrand, Upper and Lower Bounds for Stochastic Processes, 2nd ed.,
Thm. 2.15.3, (2.177) and (2.181). We only need expected suprema on
finite sets. The quantitative Fernique inequality converts a common
probability bound into a dimension-free expectation estimate. All laws
below include singular covariances.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real GenericChaining
open scoped Classical ENNReal RealInnerProductSpace
namespace SomeBounds.Discrepancy.Mendelson.Gaussian

private def budget (c : ℝ≥0∞) :=
  ENNReal.ofReal (exp (Fernique.logRatio c)) +
    ∑' n : ℕ, ENNReal.ofReal (exp (-2⁻¹ * log (c / (1 - c)).toReal * 2 ^ n))

private lemma finite_budget {c : ℝ≥0∞} (hc : 2⁻¹ < c) (hc' : c < 1) : budget c < ∞ := by
  have ht : c < ∞ := by finiteness
  have hs : 1 - c < ∞ := lt_of_le_of_lt tsub_le_self (by simp)
  have hl : 1 - c < c := by
    refine ENNReal.sub_lt_of_lt_add hc'.le ?_
    rw [← two_mul]
    rwa [inv_eq_one_div, ENNReal.div_lt_iff (by simp) (by simp), mul_comm] at hc
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
  refine Summable.tsum_ofReal_lt_top <|
    Real.summable_exp_nat_mul_of_ge ?_ (fun i ↦ mod_cast (Nat.lt_pow_self (by simp)).le)
  refine mul_neg_of_neg_of_pos (by simp) (Real.log_pos ?_)
  rw [ENNReal.toReal_div, one_lt_div_iff]
  exact .inl ⟨ENNReal.toReal_pos (tsub_pos_iff_lt.mpr hc').ne' hs.ne,
    (ENNReal.toReal_lt_toReal hs.ne ht.ne).mpr hl⟩

/-- Depends only on a fixed mass strictly between one half and one. -/
def factor (c : ℝ≥0∞) := 1 + (budget c).toReal / √(Fernique.logRatio c)

lemma factor_pos (c : ℝ≥0∞) : 0 < factor c := by unfold factor; positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

private lemma mean_norm_le {μ : Measure E} [IsGaussian μ] (hm : ∫ x, id x ∂μ = 0)
    {c : ℝ≥0∞} (hc : 2⁻¹ < c) (hc' : c < 1) {a : ℝ} (ha : 0 < a)
    (hb : c ≤ μ {x | ‖x‖ ≤ a}) : ∫ x, ‖x‖ ∂μ ≤ factor c * a := by
  let l := Fernique.logRatio c
  have hl : 0 < l := Fernique.logRatio_pos hc hc'
  let f (x : E) := exp (l * a⁻¹ ^ 2 * ‖x‖ ^ 2)
  have h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ budget c :=
    lintegral_exp_mul_sq_norm_le_of_map_rotation_eq_self (IsGaussian.map_rotation_eq_self hm _) hb hc
  have ht := finite_budget hc hc'
  have hi : Integrable f μ := by
    refine ⟨by unfold f; fun_prop, ?_⟩
    simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs, f, Real.abs_exp]
      using h.trans_lt ht
  have hb' : ∫ x, f x ∂μ ≤ (budget c).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (exp_pos _).le)
      hi.aestronglyMeasurable]
    exact ENNReal.toReal_mono ht.ne h
  have hp (x : E) : ‖x‖ ≤ (a / √l) * f x := by
    let u := √l * a⁻¹ * ‖x‖
    have hu : u ≤ f x := by
      have he : u ^ 2 = l * a⁻¹ ^ 2 * ‖x‖ ^ 2 := by
        unfold u
        rw [mul_pow, mul_pow, sq_sqrt hl.le]
      unfold f
      rw [← he]
      nlinarith only [Real.add_one_le_exp (u ^ 2), sq_nonneg (u - 1)]
    calc
      _ = (a / √l) * u := by unfold u; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  have hs := integral_mono (IsGaussian.integrable_id (μ := μ)).norm (hi.const_mul (a / √l)) hp
  rw [integral_const_mul] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ a / √l)).trans ?_)
  change _ ≤ (1 + (budget c).toReal / √l) * a
  rw [add_mul, one_mul]
  exact le_add_of_nonneg_of_le ha.le (le_of_eq (by ring))

variable {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private lemma dual_sum (L : StrongDual ℝ (ι → ℝ)) (v : ι → ℝ) :
    L v = ∑ i, L (Pi.single i 1) * v i := by
  calc
    L v = L (∑ i, Pi.single i (v i)) := by rw [univ_sum_single]
    _ = _ := by
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      have he : Pi.single i (v i) = v i • (Pi.single i 1 : ι → ℝ) := by
        ext j
        simp [Pi.single_apply, mul_ite]
      rw [he, map_smul, smul_eq_mul, mul_comm]

private lemma var_dual {X : ι → Ω → ℝ} (hX : HasGaussianLaw (fun ω i => X i ω) P)
    (L : StrongDual ℝ (ι → ℝ)) :
    Var[fun ω => L (fun i => X i ω); P] =
      ∑ i, ∑ j, L (Pi.single i 1) * (L (Pi.single j 1) * cov[X i, X j; P]) := by
  rw [← covariance_self (hX.map_fun L).aemeasurable]
  have he : (fun ω => L (fun i => X i ω)) =
      (fun ω => ∑ i, L (Pi.single i 1) * X i ω) := funext fun ω => dual_sum L _
  rw [he, covariance_fun_sum_fun_sum (X := fun i ω => L (Pi.single i 1) * X i ω)
    (Y := fun i ω => L (Pi.single i 1) * X i ω)
    (fun i => (hX.eval i).memLp_two.const_mul _) (fun i => (hX.eval i).memLp_two.const_mul _)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]

omit [IsProbabilityMeasure P] in
private lemma mean {Z : ι → Ω → ℝ} (L : StrongDual ℝ (ι → ℝ))
    (hz : HasGaussianLaw (fun ω i => Z i ω) P) (hm : ∀ i, ∫ ω, Z i ω ∂P = 0) :
    ∫ ω, L (fun i => Z i ω) ∂P = 0 := by
  have he : (fun ω => L (fun i => Z i ω)) =
      (fun ω => ∑ i, L (Pi.single i 1) * Z i ω) := funext fun ω => dual_sum L _
  rw [he, integral_finsetSum _ (fun i _ => (hz.eval i).integrable.const_mul _)]
  simp [integral_const_mul, hm]

/-- Equality of centered finite Gaussian laws from their coordinate covariances. -/
private lemma same_law {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX : HasGaussianLaw (fun ω i => X i ω) P) (hY : HasGaussianLaw (fun ω i => Y i ω) Q)
    (hx : ∀ i, ∫ ω, X i ω ∂P = 0) (hy : ∀ i, ∫ ω, Y i ω ∂Q = 0)
    (hcov : ∀ i j, cov[X i, X j; P] = cov[Y i, Y j; Q]) :
    P.map (fun ω i => X i ω) = Q.map (fun ω i => Y i ω) := by
  apply Measure.ext_of_charFunDual
  ext L
  rw [hX.charFunDual_map_eq_fun L, hY.charFunDual_map_eq_fun L, mean (Z := X) L hX hx,
    mean (Z := Y) L hY hy, var_dual (X := X) hX, var_dual (X := Y) hY]
  simp_rw [hcov]


/-- Transfer a bound on a finite Gaussian vector to the Euclidean width
of any Gram representation, including repeated or zero vectors. -/
theorem finite_width [Nonempty ι] {d : ℕ} (v : ι → V d) {Z : ι → Ω → ℝ}
    (hZ : HasGaussianLaw (fun ω i => Z i ω) P) (hm : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (hv : ∀ i j, cov[Z i, Z j; P] = ⟪v i, v j⟫)
    {c : ℝ≥0∞} (hc : 2⁻¹ < c) (hc' : c < 1) {a : ℝ} (ha : 0 < a)
    (hb : c ≤ P {ω | ∀ i, |Z i ω| ≤ a}) :
    gaussWidth (Set.range v) ≤ factor c * a := by
  let L : V d →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i => innerSL ℝ (v i)
  let Y (i : ι) (x : V d) := ⟪v i, x⟫
  let ν := stdGaussian (V d)
  have hy : HasGaussianLaw (fun x i => Y i x) ν := IsGaussian.hasGaussianLaw_id.map_fun L
  have hmean (i : ι) : ∫ x, Y i x ∂ν = 0 := integral_strongDual_stdGaussian (innerSL ℝ (v i))
  have law : P.map (fun ω i => Z i ω) = ν.map L := by
    refine same_law (X := Z) (Y := Y) hZ hy hm hmean fun i j => ?_
    unfold Y ν
    rw [hv, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_stdGaussian, innerSL_apply_apply]
  have hmass : c ≤ ν.map L {x | ‖x‖ ≤ a} := by
    rw [← law, Measure.map_apply_of_aemeasurable hZ.aemeasurable (measurableSet_le
      measurable_norm measurable_const)]
    refine hb.trans (measure_mono fun ω hω => ?_)
    exact (pi_norm_le_iff_of_nonneg ha.le).mpr fun i => by simpa using hω i
  have : IsGaussian (ν.map L) := hy.isGaussian_map
  have hm0 : ∫ x, id x ∂ν.map L = 0 := by
    rw [integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    change ∫ x, L x ∂stdGaussian (V d) = 0
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]
  have hn := mean_norm_le hm0 hc hc' ha hmass
  rw [integral_map L.continuous.measurable.aemeasurable (by fun_prop)] at hn
  refine le_trans ?_ hn
  refine integral_mono (integrable_support (Set.range_nonempty v) (Set.finite_range v).isBounded)
    (L.integrable_comp IsGaussian.integrable_id).norm (fun x => ?_)
  apply support_le (Set.range_nonempty v)
  rintro _ ⟨i, rfl⟩
  rw [real_inner_comm (v i)]
  exact (le_abs_self (L x i)).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (L x) i)

end SomeBounds.Discrepancy.Mendelson.Gaussian
