import Mathlib

open MeasureTheory ProbabilityTheory

namespace VonBahrEsseen

noncomputable def moment (x : ℝ) : ℝ := |x| ^ (3 / 2 : ℝ)

private noncomputable def slope (x : ℝ) : ℝ :=
  if 0 ≤ x then (3 / 2) * Real.sqrt |x| else -(3 / 2) * Real.sqrt |x|

private lemma moment_eq (x : ℝ) : moment x = Real.sqrt |x| ^ 3 := by
  rw [moment, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (abs_nonneg x)]
  norm_num

/-- On the positive half-line the Taylor remainder factors as
    (v - u)² (v + u/2), where u and v are the square roots at the endpoints. -/
private lemma sameSign (u v z : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (h : z ^ 2 = |v ^ 2 - u ^ 2|) :
    v ^ 3 ≤ u ^ 3 + (3 / 2) * u * (v ^ 2 - u ^ 2) + 2 * z ^ 3 := by
  have fac : z ^ 2 = |v - u| * (v + u) := by
    rwa [show v ^ 2 - u ^ 2 = (v - u) * (v + u) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ v + u)] at h
  have d : |v - u| ≤ v + u := abs_le.mpr ⟨by linarith, by linarith⟩
  have dz : |v - u| ≤ z := by
    nlinarith [mul_le_mul_of_nonneg_left d (abs_nonneg (v - u))]
  have bound : (v - u) ^ 2 * (v + u) ≤ z ^ 3 := calc
    _ = |v - u| * z ^ 2 := by rw [fac, ← mul_assoc, ← sq, sq_abs]
    _ ≤ z * z ^ 2 := mul_le_mul_of_nonneg_right dz (sq_nonneg z)
    _ = _ := by ring
  nlinarith [mul_nonneg (sq_nonneg (v - u)) hu, pow_nonneg hz 3]

/-- If the increment crosses zero, its absolute value is u² + v². -/
private lemma crossZero (u v z : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (h : z ^ 2 = u ^ 2 + v ^ 2) :
    v ^ 3 ≤ u ^ 3 + (3 / 2) * u * (-v ^ 2 - u ^ 2) + 2 * z ^ 3 := by
  have uz : u ≤ z := by nlinarith [sq_nonneg v]
  have vz : v ≤ z := by nlinarith [sq_nonneg u]
  have cubes : u ^ 3 + v ^ 3 ≤ z ^ 3 := calc
    _ ≤ z * (u ^ 2 + v ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right uz (sq_nonneg u),
        mul_le_mul_of_nonneg_right vz (sq_nonneg v)]
    _ = z ^ 3 := by rw [← h]; ring
  have mixed : 2 * u * v ^ 2 ≤ z ^ 3 := calc
    _ ≤ v * (u ^ 2 + v ^ 2) := by nlinarith [mul_nonneg hv (sq_nonneg (u - v))]
    _ ≤ z * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_right vz (by positivity)
    _ = z ^ 3 := by rw [← h]; ring
  nlinarith [pow_nonneg hu 3, pow_nonneg hz 3]

private lemma increment_nonneg (a b : ℝ) (ha : 0 ≤ a) :
    moment (a + b) ≤ moment a + slope a * b + 2 * moment b := by
  rw [moment_eq, moment_eq, moment_eq, slope, ite_eq_left ha, abs_of_nonneg ha]
  let u := Real.sqrt a
  let v := Real.sqrt |a + b|
  let z := Real.sqrt |b|
  have hu : u ^ 2 = a := Real.sq_sqrt ha
  have hv : v ^ 2 = |a + b| := Real.sq_sqrt (abs_nonneg _)
  have hz : z ^ 2 = |b| := Real.sq_sqrt (abs_nonneg _)
  change v ^ 3 ≤ u ^ 3 + (3 / 2) * u * b + 2 * z ^ 3
  rcases le_or_gt 0 (a + b) with h | h
  · rw [abs_of_nonneg h] at hv
    have hb : b = v ^ 2 - u ^ 2 := by linarith
    rw [hb] at hz ⊢
    exact sameSign _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hz
  · rw [abs_of_neg h] at hv
    have hb : b = -v ^ 2 - u ^ 2 := by linarith
    rw [abs_of_nonpos (by linarith : b ≤ 0)] at hz
    rw [hb]
    exact crossZero _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by linarith)

private lemma increment (a b : ℝ) :
    moment (a + b) ≤ moment a + slope a * b + 2 * moment b := by
  rcases le_or_gt 0 a with ha | ha
  · exact increment_nonneg a b ha
  · have h := increment_nonneg (-a) (-b) (by linarith)
    simpa only [← neg_add, moment, abs_neg, slope, ite_eq_left (neg_nonneg.mpr ha.le),
      ite_eq_right (not_le.mpr ha), mul_neg, neg_mul] using h

private lemma measurableSlope : Measurable slope := by
  unfold slope
  apply Measurable.ite (measurableSet_le measurable_const measurable_id) <;> fun_prop

private lemma integrableSlope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Integrable A μ) :
    Integrable (slope ∘ A) μ := by
  apply (((integrable_const (1 : ℝ)).add hA.abs).const_mul 2).mono'
    (measurableSlope.comp_aemeasurable hA.aemeasurable).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro w
  have h := Real.sq_sqrt (abs_nonneg (A w))
  have hs := Real.sqrt_nonneg |A w|
  change |slope (A w)| ≤ 2 * (1 + |A w|)
  unfold slope
  split <;> rw [abs_mul, abs_of_nonneg hs] <;> norm_num <;>
    nlinarith [sq_nonneg (Real.sqrt |A w| - 1)]

/-- The linear term in the increment has mean zero by independence and centering. -/
private lemma oneStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → ℝ} (ind : IndepFun A B μ) (hA : Integrable A μ) (hB : Integrable B μ)
    (center : ∫ w, B w ∂μ = 0)
    (mA : Integrable (fun w => moment (A w)) μ) (mB : Integrable (fun w => moment (B w)) μ) :
    (∫ w, moment (A w + B w) ∂μ) ≤ (∫ w, moment (A w) ∂μ) + 2 * ∫ w, moment (B w) ∂μ := by
  have independent : IndepFun (slope ∘ A) B μ := ind.comp measurableSlope measurable_id
  have mixed : Integrable (fun w => slope (A w) * B w) μ :=
    independent.integrable_mul (integrableSlope hA) hB
  have zero : (∫ w, slope (A w) * B w ∂μ) = 0 := by
    change (∫ w, (slope ∘ A) w * B w ∂μ) = 0
    rw [independent.integral_fun_mul_eq_mul_integral (integrableSlope hA).1 hB.1, center, mul_zero]
  have isum : Integrable (fun w => moment (A w) + slope (A w) * B w) μ := mA.add mixed
  calc
    _ ≤ ∫ w, moment (A w) + slope (A w) * B w + 2 * moment (B w) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => Real.rpow_nonneg (abs_nonneg _) _)
        ((mA.add mixed).add (mB.const_mul 2)) (Filter.Eventually.of_forall fun w => increment _ _)
    _ = _ := by rw [integral_add isum (mB.const_mul 2), integral_add mA mixed,
                    zero, add_zero, integral_const_mul]

/-- The von Bahr–Esseen inequality at exponent 3/2 for independent centered variables. -/
theorem sumBound {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ι → Ω → ℝ} (ind : iIndepFun U μ) (iu : ∀ i, Integrable (U i) μ)
    (im : ∀ i, Integrable (fun w => moment (U i w)) μ) (iz : ∀ i, (∫ w, U i w ∂μ) = 0)
    (s : Finset ι) :
    (∫ w, moment (∑ j ∈ s, U j w) ∂μ) ≤ 2 * ∑ j ∈ s, ∫ w, moment (U j w) ∂μ := by
  classical
  let p := ENNReal.ofReal (3 / 2)
  have p0 : p ≠ 0 := by norm_num [p]
  have pt : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have pr : p.toReal = 3 / 2 := ENNReal.toReal_ofReal (by norm_num)
  have lp i : MemLp (U i) p μ := by
    apply (integrable_norm_rpow_iff (iu i).1 p0 pt).1
    simpa only [pr, Real.norm_eq_abs, moment] using im i
  induction s using Finset.induction_on with
  | empty => norm_num [moment]
  | @insert i s his ih =>
    let A := ∑ j ∈ s, U j
    have ha : Integrable A μ := integrable_finsetSum' s fun j _ => iu j
    have ma : Integrable (fun w => moment (A w)) μ := by
      simpa only [pr, Real.norm_eq_abs, moment, A] using
        (memLp_finsetSum' s fun j _ => lp j).integrable_norm_rpow p0 pt
    have step := oneStep (ind.indepFun_finsetSum_of_notMem₀ (fun j => (iu j).aemeasurable) his)
      ha (iu i) (iz i) ma (im i)
    simp only [Finset.sum_apply] at step
    simp only [Finset.sum_insert his]
    simp_rw [add_comm (U i _) _]
    linarith

/-- The von Bahr–Esseen bound at exponent 3/2 for a product of probability measures. -/
theorem vonBahrEsseenAll {n : ℕ} {X : Type*} [MeasurableSpace X] (P : Fin n → Measure X)
    [∀ i, IsProbabilityMeasure (P i)] (Y : Fin n → X → ℝ) :
    (∀ i, Integrable (Y i) (P i)) →
    (∀ i, (∫ x, Y i x ∂P i) = 0) →
    (∀ i, Integrable (fun x => |Y i x|^(3/2 : ℝ)) (P i)) →
    (∫ w : Fin n → X, |∑ i, Y i (w i)|^(3/2 : ℝ) ∂Measure.pi P) ≤
      2 * ∑ i, ∫ x, |Y i x|^(3/2 : ℝ) ∂P i := by
  classical
  intro hY center moments
  let U (i : Fin n) (w : Fin n → X) := Y i (w i)
  let μ := Measure.pi P
  have iu i : Integrable (U i) μ :=
    integrable_comp_eval (μ := P) (X := fun _ : Fin n => X) (hY i)
  have im i : Integrable (fun w => moment (U i w)) μ :=
    integrable_comp_eval (μ := P) (X := fun _ : Fin n => X) (moments i)
  have iz i : (∫ w, U i w ∂μ) = 0 :=
    (integral_comp_eval (μ := P) (X := fun _ : Fin n => X) (i := i) (hY i).1).trans (center i)
  have ind : iIndepFun U μ := iIndepFun_pi (μ := P) (X := Y) (fun i => (hY i).aemeasurable)
  have marginal (i : Fin n) :
      (∫ w, moment (U i w) ∂μ) = ∫ x, moment (Y i x) ∂P i :=
    integral_comp_eval (μ := P) (X := fun _ : Fin n => X) (i := i)
      (f := fun x => moment (Y i x)) (moments i).1
  have bound := sumBound ind iu im iz Finset.univ
  simp_rw [marginal] at bound
  exact bound

end VonBahrEsseen
