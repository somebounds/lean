import SomeBounds.Vendor.FoML.ToMathlib.GaussianIntegrationByParts

/-!
# Stein factors for the standard normal distribution

For a standard normal `Z` with density `φ`, write `a x = E[(x - Z)₊]`
and `b x = E[(Z - x)₊]`. Splitting the solution
integral at `x` bounds its derivative by `2 * a x * b x / φ x`. A maximum
argument shows that this bound is largest at zero.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real FoML.ToMathlib

open scoped ContDiff

noncomputable section

namespace GaussianStein

/-- The smooth test functions in the normal Wasserstein bound. -/
def SteinTestClass (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∀ x, |f x| ≤ 2) ∧
  (∀ x, |deriv f x| ≤ √(2 / π)) ∧ (∀ x, |deriv (deriv f) x| ≤ 2)

namespace Normal

private abbrev γ := gaussianReal 0 1
private abbrev φ := gaussianPDFReal 0 1
private def P (x : ℝ) := γ.real (Iic x)
private def Q (x : ℝ) := γ.real (Ioi x)
private def a (x : ℝ) := φ x + x * P x
private def b (x : ℝ) := φ x - x * Q x

private theorem pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos _ _ _ one_ne_zero

private theorem peak (x : ℝ) : φ x ≤ φ 0 := by
  simp only [φ, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, exp_zero]
  refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

private theorem decay_pow (r : ℝ) :
    Tendsto (fun x : ℝ ↦ |x| ^ r * φ x) (cocompact ℝ) (𝓝 0) := by
  have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (a := 1 / 2) (by norm_num) r).const_mul (√(2 * π))⁻¹
  rw [mul_zero] at h
  refine h.congr (fun x ↦ ?_)
  simp only [φ, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  ring_nf

private theorem decay : Tendsto (fun x ↦ |x| * φ x) (cocompact ℝ) (𝓝 0) := by
  simpa only [rpow_one] using decay_pow 1

private theorem sum_prob (x : ℝ) : P x + Q x = 1 := by
  rw [P, Q, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  ring

private theorem reflect (x : ℝ) : P (-x) = Q x := by
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have hs : γ.map (fun z ↦ -z) = γ := by simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [P, Q, measureReal_congr (Ioi_ae_eq_Ici (μ := γ) (a := x))]
  conv_lhs => rw [← hs, map_measureReal_apply measurable_neg measurableSet_Iic]
  congr 1
  ext y
  simp

private theorem split {h : ℝ → ℝ} (hi : Integrable h γ) (x : ℝ) :
    (∫ z in Iic x, h z ∂γ) + (∫ z in Ioi x, h z ∂γ) = ∫ z, h z ∂γ := by
  rw [← compl_Iic, integral_add_compl measurableSet_Iic hi]

private theorem lower (h : ℝ → ℝ) (x : ℝ) :
    (∫ z in Iic x, h z ∂γ) = ∫ z in Iic x, h z * φ z := by
  rw [γ, gaussianReal_of_var_ne_zero _ one_ne_zero,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top) h measurableSet_Iic]
  simp only [toReal_gaussianPDF, smul_eq_mul, φ, mul_comm]

private theorem lower_deriv {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h γ) (x : ℝ) :
    HasDerivAt (fun y ↦ ∫ z in Iic y, h z ∂γ) (h x * φ x) x := by
  have hi' := (integrable_gaussianReal_zero_one_iff h).mp hi
  have hc' : Continuous (fun z ↦ h z * φ z) :=
    hc.mul (continuous_iff_continuousAt.mpr fun z ↦
      (hasDerivAt_gaussianPDFReal_zero_one z).continuousAt)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc'.intervalIntegrable 0 x)
    hc'.stronglyMeasurable.stronglyMeasurableAtFilter hc'.continuousAt
  apply (hd.add_const (∫ z in Iic 0, h z * φ z)).congr_of_eventuallyEq
  filter_upwards with y
  rw [lower, ← intervalIntegral.integral_Iic_sub_Iic hi'.integrableOn hi'.integrableOn,
    sub_add_cancel]

private theorem id_lower (x : ℝ) : (∫ z in Iic x, z ∂γ) = -φ x := by
  rw [lower]
  have hi := (integrable_gaussianReal_zero_one_iff _).mp integrable_id_and_sq_gaussianReal.1
  have h : ∀ y ∈ Iic x, HasDerivAt (fun t ↦ -φ t) (y * φ y) y :=
    fun y _ ↦ (hasDerivAt_gaussianPDFReal_zero_one y).neg.congr_deriv (by ring)
  have ht : Tendsto φ atBot (𝓝 0) := by
    simpa only [rpow_zero, one_mul] using (decay_pow 0).mono_left atBot_le_cocompact
  simpa using integral_Iic_of_hasDerivAt_of_tendsto' h hi.integrableOn ht.neg

private theorem id_upper (x : ℝ) : (∫ z in Ioi x, z ∂γ) = φ x := by
  have h := split integrable_id_and_sq_gaussianReal.1 x
  rw [id_lower, integral_id_gaussianReal] at h
  linarith

private theorem p_deriv (x : ℝ) : HasDerivAt P (φ x) x := by
  unfold P
  simpa only [setIntegral_const, smul_eq_mul, mul_one, one_mul] using
    lower_deriv (continuous_const (y := 1)) (integrable_const _) x

private theorem q_deriv (x : ℝ) : HasDerivAt Q (-φ x) x := by
  have he : Q = fun y ↦ 1 - P y := funext fun y ↦ by linarith [sum_prob y]
  rw [he]
  exact (p_deriv x).const_sub _

private theorem a_deriv (x : ℝ) : HasDerivAt a (P x) x := by
  refine ((hasDerivAt_gaussianPDFReal_zero_one x).add
    ((hasDerivAt_id' x).fun_mul (p_deriv x))).congr_deriv ?_
  simp only [φ]
  ring

private theorem b_deriv (x : ℝ) : HasDerivAt b (-Q x) x := by
  refine ((hasDerivAt_gaussianPDFReal_zero_one x).sub
    ((hasDerivAt_id' x).fun_mul (q_deriv x))).congr_deriv ?_
  simp only [φ]
  ring

/-- The difference has second derivative `2 * (φ 0 - φ x)` and vanishes
together with its first derivative at the origin. -/
private theorem quadratic_bound (x : ℝ) : a x + b x ≤ (2 + x ^ 2) * φ 0 := by
  let f := fun t : ℝ ↦ (2 + t ^ 2) * φ 0 - (a t + b t)
  let g := fun t : ℝ ↦ 2 * t * φ 0 - (P t - Q t)
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    refine (((((hasDerivAt_id' t).pow 2).const_add 2).mul_const (φ 0)).sub
      ((a_deriv t).add (b_deriv t))).congr_deriv ?_
    simp only [g]
    ring
  have hg (t : ℝ) : HasDerivAt g (2 * (φ 0 - φ t)) t := by
    refine ((((hasDerivAt_id' t).const_mul 2).mul_const (φ 0)).sub
      ((p_deriv t).sub (q_deriv t))).congr_deriv ?_
    ring
  have hc : ConvexOn ℝ univ f := convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf t).hasDerivWithinAt) (fun t _ ↦ (hg t).hasDerivWithinAt)
    (fun t _ ↦ mul_nonneg (by norm_num) (sub_nonneg.mpr (peak t)))
  have h0 : derivWithin f (Ioi 0) 0 = 0 := by
    rw [(hf 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)]
    have he : P 0 = Q 0 := by simpa using reflect 0
    simp [g, he]
  have h := hc.isMinOn_of_rightDeriv_eq_zero (by simp : (0 : ℝ) ∈ interior univ) h0
    (mem_univ x)
  have hf0 : f 0 = 0 := by simp [f, a, b]; ring
  exact sub_nonneg.mp (show 0 ≤ f x from hf0.ge.trans h)

/-- The product of the two truncated first moments is bounded by `φ 0 * φ x`.
For the difference `d`, we have
`t * d' t - 2 * d t = φ t * ((2 + t²) * φ 0 - (a t + b t)) ≥ 0`.
A positive maximum would contradict this inequality. -/
private theorem product_bound (x : ℝ) : a x * b x ≤ φ 0 * φ x := by
  let d (t : ℝ) := a t * b t - φ 0 * φ t
  have hd (t : ℝ) : HasDerivAt d (P t * b t - a t * Q t + t * φ 0 * φ t) t := by
    refine (((a_deriv t).fun_mul (b_deriv t)).sub
      ((hasDerivAt_gaussianPDFReal_zero_one t).const_mul (φ 0))).congr_deriv ?_
    simp only [φ]
    ring
  have hbound (t : ℝ) : d t ≤ |t| * φ t := by
    have hp : 0 ≤ P t := measureReal_nonneg
    have hq : 0 ≤ Q t := measureReal_nonneg
    have he : t * (P t - Q t) ≤ |t| := by
      calc
        _ ≤ |t * (P t - Q t)| := le_abs_self _
        _ = |t| * |P t - Q t| := abs_mul _ _
        _ ≤ |t| := mul_le_of_le_one_right (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [sum_prob t], by linarith [sum_prob t]⟩)
    dsimp only [d, a, b]
    linarith only [mul_le_mul_of_nonneg_right he (pos t).le,
      mul_le_mul_of_nonneg_right (peak t) (pos t).le,
      mul_nonneg (sq_nonneg t) (mul_nonneg hp hq)]
  by_contra! h
  have hx : 0 < d x := sub_pos.mpr h
  have hcont : Continuous d := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  obtain ⟨t, ht⟩ := hcont.exists_forall_ge' x
    ((decay.eventually (gt_mem_nhds hx)).mono fun t hlt ↦ (hbound t).trans hlt.le)
  have he := (show IsLocalMax d t from .of_forall ht).hasDerivAt_eq_zero (hd t)
  have hpos : 0 < d t := hx.trans_le (ht x)
  have hq := mul_le_mul_of_nonneg_right (quadratic_bound t) (pos t).le
  dsimp only [d, a, b] at hpos he hq
  linarith only [hpos, hq, congrArg (fun y ↦ t * y) he]

private theorem lower_gap (x : ℝ) : (∫ z in Iic x, x - z ∂γ) = a x := by
  rw [integral_sub (integrable_const _) integrable_id_and_sq_gaussianReal.1.restrict,
    setIntegral_const, smul_eq_mul, id_lower, a, P]
  ring

private theorem upper_gap (x : ℝ) : (∫ z in Ioi x, z - x ∂γ) = b x := by
  rw [integral_sub integrable_id_and_sq_gaussianReal.1.restrict (integrable_const _),
    setIntegral_const, smul_eq_mul, id_upper, b, Q]
  ring

private theorem a_nonneg (x : ℝ) : 0 ≤ a x := by
  rw [← lower_gap]
  exact setIntegral_nonneg measurableSet_Iic fun _ hz ↦ sub_nonneg.mpr hz

private theorem b_nonneg (x : ℝ) : 0 ≤ b x := by
  rw [← upper_gap]
  exact setIntegral_nonneg measurableSet_Ioi fun _ hz ↦ sub_nonneg.mpr (le_of_lt hz)

private theorem left_coeff (x : ℝ) : 0 ≤ P x + x * a x := by
  have hd (t : ℝ) : HasDerivAt (fun s ↦ P s + s * a s) (2 * a t) t := by
    refine ((p_deriv t).add ((hasDerivAt_id' t).fun_mul (a_deriv t))).congr_deriv ?_
    unfold a
    ring
  have hm := monotone_of_hasDerivAt_nonneg hd fun t ↦
    show 0 ≤ 2 * a t from mul_nonneg (by norm_num) (a_nonneg t)
  have hlim : Tendsto (fun t ↦ -(|t| * φ t)) atBot (𝓝 0) := by
    simpa using (decay.mono_left atBot_le_cocompact).neg
  apply le_of_tendsto hlim
  filter_upwards [eventually_le_atBot x] with t ht
  refine le_trans ?_ (hm ht)
  have hp : 0 ≤ P t := measureReal_nonneg
  dsimp only [a]
  linarith only [mul_le_mul_of_nonneg_right (neg_abs_le t) (pos t).le, hp,
    mul_nonneg (sq_nonneg t) hp]

private theorem right_coeff (x : ℝ) : 0 ≤ Q x - x * b x := by
  have he : φ (-x) = φ x := by simp [φ, gaussianPDFReal]
  simpa only [a, b, reflect, he, neg_mul, ← sub_eq_add_neg] using left_coeff (-x)

/- Split the centered test at `x`. Its two increments are bounded in
absolute value by `a x` and `b x`, respectively. -/
private def L (h : ℝ → ℝ) (x : ℝ) := ∫ z in Iic x, h x - h z ∂γ
private def R (h : ℝ → ℝ) (x : ℝ) := ∫ z in Ioi x, h x - h z ∂γ

variable {h : ℝ → ℝ}

private theorem lip (hl : LipschitzWith 1 h) (x z : ℝ) : |h x - h z| ≤ |x - z| := by
  simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using hl.norm_sub_le x z

private theorem lower_bound (hl : LipschitzWith 1 h) (hi : Integrable h γ) (x : ℝ) :
    |L h x| ≤ a x := by
  rw [L, ← lower_gap]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((integrable_const _).sub hi.restrict).abs
    ((integrable_const _).sub integrable_id_and_sq_gaussianReal.1.restrict) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
  exact (lip hl x z).trans_eq (abs_of_nonneg (sub_nonneg.mpr hz))

private theorem upper_bound (hl : LipschitzWith 1 h) (hi : Integrable h γ) (x : ℝ) :
    |R h x| ≤ b x := by
  rw [R, ← upper_gap]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((integrable_const _).sub hi.restrict).abs
    (integrable_id_and_sq_gaussianReal.1.restrict.sub (integrable_const _)) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact (lip hl x z).trans_eq (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hz))])

/-- The bounded solution obtained by integrating the centered test against the
normal density from minus infinity to the evaluation point. -/
def solution (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ z in Iic x, h z - (∫ t, h t ∂γ) ∂γ) / φ x

/-- The normal Stein equation for a continuous, integrable test. -/
theorem solution_deriv (hc : Continuous h) (hi : Integrable h (gaussianReal 0 1)) (x : ℝ) :
    HasDerivAt (solution h) (h x - (∫ t, h t ∂gaussianReal 0 1) + x * solution h x) x := by
  have hd := lower_deriv (hc.sub continuous_const) (hi.sub (integrable_const (∫ t, h t ∂γ))) x
  refine (hd.fun_div (hasDerivAt_gaussianPDFReal_zero_one x) (pos x).ne').congr_deriv ?_
  have hn := (pos x).ne'
  simp only [solution, φ, γ, Pi.sub_apply] at *
  field_simp
  ring

private theorem sum_increments (hi : Integrable h γ) (x : ℝ) :
    L h x + R h x = h x - ∫ t, h t ∂γ := by
  rw [L, R, split (h := fun z ↦ h x - h z) ((integrable_const _).sub hi) x,
    integral_sub (integrable_const _) hi]
  simp

private theorem solution_eq (hi : Integrable h γ) (x : ℝ) :
    φ x * solution h x = P x * R h x - Q x * L h x := by
  have hs := sum_increments hi x
  have he : (∫ z in Iic x, h z - (∫ t, h t ∂γ) ∂γ) =
      P x * (h x - ∫ t, h t ∂γ) - L h x := by
    rw [integral_sub hi.restrict (integrable_const _), L,
      integral_sub (integrable_const _) hi.restrict, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, P]
    ring
  rw [solution, mul_div_cancel₀ _ (pos x).ne', he, ← hs]
  linarith only [congrArg (fun y ↦ y * L h x) (sum_prob x)]

private theorem deriv_eq (hl : LipschitzWith 1 h) (hi : Integrable h γ) (x : ℝ) :
    φ x * deriv (solution h) x = b x * L h x + a x * R h x := by
  have hs := sum_increments hi x
  rw [(solution_deriv hl.continuous hi x).deriv, ← hs, a, b]
  linarith only [congrArg (fun y ↦ x * y) (solution_eq hi x)]

private theorem combination (hl : LipschitzWith 1 h) (hi : Integrable h γ) {x u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u * R h x - v * L h x| ≤ u * b x + v * a x := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
  exact add_le_add (mul_le_mul_of_nonneg_left (upper_bound hl hi x) hu)
    (mul_le_mul_of_nonneg_left (lower_bound hl hi x) hv)

private theorem weighted_sum (x : ℝ) : P x * b x + Q x * a x = φ x := by
  dsimp only [a, b]
  linarith only [congrArg (fun y ↦ y * φ x) (sum_prob x)]

private theorem solution_bound (hl : LipschitzWith 1 h) (hi : Integrable h γ) (x : ℝ) :
    |solution h x| ≤ 1 := by
  apply le_of_mul_le_mul_left _ (pos x)
  rw [mul_one, show φ x * |solution h x| = |φ x * solution h x| by
    rw [abs_mul, abs_of_pos (pos x)], solution_eq hi x]
  exact (combination hl hi (show 0 ≤ P x from measureReal_nonneg)
    (show 0 ≤ Q x from measureReal_nonneg)).trans_eq (weighted_sum x)

private theorem derivative_bound (hl : LipschitzWith 1 h) (hi : Integrable h γ) (x : ℝ) :
    |deriv (solution h) x| ≤ √(2 / π) := by
  have h0 : 2 * φ 0 ≤ √(2 / π) := by
    apply Real.le_sqrt_of_sq_le
    simp only [φ, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, exp_zero,
      mul_pow, inv_pow, sq_sqrt (by positivity : 0 ≤ 2 * π)]
    have := Real.pi_pos
    field_simp
    norm_num
  apply le_of_mul_le_mul_left _ (pos x)
  calc
    φ x * |deriv (solution h) x| = |b x * L h x + a x * R h x| := by
      rw [← deriv_eq hl hi x, abs_mul, abs_of_pos (pos x)]
    _ ≤ |b x * L h x| + |a x * R h x| := abs_add_le _ _
    _ ≤ b x * a x + a x * b x := by
      rw [abs_mul, abs_mul, abs_of_nonneg (b_nonneg x), abs_of_nonneg (a_nonneg x)]
      exact add_le_add (mul_le_mul_of_nonneg_left (lower_bound hl hi x) (b_nonneg x))
        (mul_le_mul_of_nonneg_left (upper_bound hl hi x) (a_nonneg x))
    _ ≤ φ x * √(2 / π) := by
      linarith only [product_bound x, mul_le_mul_of_nonneg_left h0 (pos x).le]

/-- Differentiating the Stein equation gives `f'' = h' + (f + x f')`.
The coefficients of the two increments in the parenthesis have opposite signs. -/
private theorem weighted_deriv_bound (hl : LipschitzWith 1 h) (hi : Integrable h γ) (x : ℝ) :
    |solution h x + x * deriv (solution h) x| ≤ 1 := by
  have he : φ x * (solution h x + x * deriv (solution h) x) =
      (P x + x * a x) * R h x - (Q x - x * b x) * L h x := by
    linarith only [solution_eq hi x, congrArg (fun y ↦ x * y) (deriv_eq hl hi x)]
  apply le_of_mul_le_mul_left _ (pos x)
  calc
    _ = |φ x * (solution h x + x * deriv (solution h) x)| := by
      rw [abs_mul, abs_of_pos (pos x)]
    _ ≤ φ x * 1 := by
      rw [he]
      refine (combination hl hi (left_coeff x) (right_coeff x)).trans ?_
      linarith only [weighted_sum x]

/-- A continuously differentiable 1-Lipschitz test has a twice continuously
differentiable Stein solution satisfying all three normal Stein factors. -/
theorem solution_mem (hc : ContDiff ℝ 1 h) (hl : LipschitzWith 1 h)
    (hi : Integrable h (gaussianReal 0 1)) : SteinTestClass (solution h) := by
  have hd := solution_deriv hc.continuous hi
  have he : deriv (solution h) = fun x ↦ h x - (∫ t, h t ∂γ) + x * solution h x :=
    funext fun x ↦ (hd x).deriv
  have hf : Differentiable ℝ (solution h) := fun x ↦ (hd x).differentiableAt
  have hc' : ContDiff ℝ 1 (solution h) := by
    refine contDiff_one_iff_deriv.mpr ⟨hf, ?_⟩
    rw [he]
    exact (hc.continuous.sub continuous_const).add (continuous_id.mul hf.continuous)
  refine ⟨?_, fun x ↦ (solution_bound hl hi x).trans (by norm_num), derivative_bound hl hi, ?_⟩
  · rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, he]
    exact ⟨hf, by simp, (hc.sub contDiff_const).add (contDiff_id.mul hc')⟩
  · intro x
    have hh := (hc.differentiable_one x).hasDerivAt
    have hs := ((hh.sub_const (∫ t, h t ∂γ)).add
      ((hasDerivAt_id' x).fun_mul (hf x).hasDerivAt)).deriv
    rw [he]
    erw [hs, one_mul]
    refine (abs_add_le _ _).trans ?_
    have h1 : |deriv h x| ≤ 1 := by
      simpa only [Real.norm_eq_abs, NNReal.coe_one] using norm_deriv_le_of_lipschitz (x₀ := x) hl
    linarith only [h1, weighted_deriv_bound hl hi x]

end Normal

end GaussianStein
