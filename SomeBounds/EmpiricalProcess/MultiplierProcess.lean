import SomeBounds.Chaining.GenericChaining.MajorizingMeasures
import SomeBounds.Matrix.MatrixDeviation

/-!
# The empirical multiplier process

We prove the linear, sub-Gaussian case of Mendelson's multiplier inequality
(2016, Theorem 4.4) for independent pairs with possibly different laws.

Set the entire centered process to zero when the sum of squares of the
normalized multipliers exceeds twice the sample size. This costs at most
`exp (-n)` once for the whole index set. The modified process has sub-Gaussian
increments at every scale. Up to `√n` this follows from Bernstein's inequality
for products. Beyond `√n`, Cauchy–Schwarz leaves only the sum of squares of
the projections to control. We can therefore use the separable chaining
theorem directly, including when the covariance is singular.

The scalar Taylor estimate and the conversion from tails to exponential
moments follow the corresponding private lemmas in `MatrixDeviation`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real GenericChaining
open scoped RealInnerProductSpace

namespace MultiplierProcess

/-- The projection scale is measured in the covariance seminorm. -/
structure SubGaussianRows {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n p : ℕ} (ε : Ω → Fin n → V p) (Sig : V p →L[ℝ] V p) (K : ℝ) : Prop where
  K_ge : 1 ≤ K
  meas : ∀ i, Measurable (fun ω ↦ ε ω i)
  indep : iIndepFun (fun i ω ↦ ε ω i) P
  mean_zero : ∀ i (u : V p), ∫ ω, ⟪u, ε ω i⟫ ∂P = 0
  cov_eq : ∀ i (u v : V p), ∫ ω, ⟪u, ε ω i⟫ * ⟪v, ε ω i⟫ ∂P = ⟪u, Sig v⟫
  psi2_le : ∀ i (u : V p), HasPsi2Bound P (fun ω ↦ ⟪u, ε ω i⟫)
    (K * √(max 0 ⟪u, Sig u⟫))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n p : ℕ}

/-! ### Exponential moments at unit scale -/

private def UnitMoment (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  Integrable (fun ω ↦ exp ((X ω) ^ 2)) P ∧ ∫ ω, exp ((X ω) ^ 2) ∂P ≤ 2

/-- Division by a zero scale gives zero. The zero-scale clause of the
Orlicz bound then recovers the original variable almost surely. -/
private lemma normalize {X : Ω → ℝ} {a : ℝ} (h : HasPsi2Bound P X a) :
    UnitMoment P (fun ω ↦ X ω / a) ∧ ∀ᵐ ω ∂P, X ω = X ω / a * a := by
  rcases h.1.eq_or_lt with h0 | ha
  · subst a
    simpa [UnitMoment] using h.2.1 rfl
  exact ⟨h.2.2 ha, .of_forall fun ω ↦ (div_mul_cancel₀ _ ha.ne').symm⟩

omit [IsProbabilityMeasure P] in
/-- The two factors in a product may be dependent. -/
private lemma product_moment {X Y : Ω → ℝ} (hm : Measurable X) (hn : Measurable Y)
    (hx : UnitMoment P X) (hy : UnitMoment P Y) :
    Integrable (fun ω ↦ exp |X ω * Y ω|) P ∧ ∫ ω, exp |X ω * Y ω| ∂P ≤ 4 := by
  have hb (ω : Ω) : exp |X ω * Y ω| ≤ exp ((X ω) ^ 2) + exp ((Y ω) ^ 2) := by
    rw [abs_mul]
    rcases le_total |X ω| |Y ω| with h | h
    · refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
      simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right h (abs_nonneg (Y ω))
    · refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
      simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_left h (abs_nonneg (X ω))
  have hi : Integrable (fun ω ↦ exp ((X ω) ^ 2) + exp ((Y ω) ^ 2)) P := hx.1.add hy.1
  have he : Integrable (fun ω ↦ exp |X ω * Y ω|) P := by
    refine hi.mono' (by fun_prop) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_exp]
    exact hb ω
  refine ⟨he, (integral_mono he hi hb).trans ?_⟩
  rw [integral_add hx.1 hy.1]
  linarith [hx.2, hy.2]

omit [IsProbabilityMeasure P] in
private lemma first_moment {W : Ω → ℝ} (hm : Measurable W)
    (he : Integrable (fun ω ↦ exp |W ω|) P) :
    Integrable W P ∧ |∫ ω, W ω ∂P| ≤ ∫ ω, exp |W ω| ∂P := by
  have h (ω : Ω) : ‖W ω‖ ≤ exp |W ω| := by
    rw [Real.norm_eq_abs]
    linarith [add_one_le_exp |W ω|]
  have hi := he.mono' hm.aestronglyMeasurable (.of_forall h)
  rw [← Real.norm_eq_abs]
  exact ⟨hi, (norm_integral_le_integral_norm W).trans (integral_mono hi.norm he h)⟩

/-! ### Bernstein's inequality for the centered sum -/

/-- The quadratic Taylor remainder is integrable under one exponential moment. -/
private lemma exp_remainder (w l : ℝ) (hl : |l| ≤ 1 / 2) :
    exp (l * w) ≤ 1 + l * w + 8 * l ^ 2 * exp |w| := by
  have ht (x : ℝ) : |exp x - (1 + x)| ≤ x ^ 2 * exp |x| := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one] at h
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hw : w ^ 2 ≤ 8 * exp (|w| / 2) := by
    have h := pow_div_factorial_le_exp (|w| / 2) (by positivity) 2
    norm_num [Nat.factorial, div_pow, sq_abs] at h
    linarith
  have hlw : |l * w| ≤ |w| / 2 := by
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right hl (abs_nonneg w)]
  rw [← sub_le_iff_le_add']
  refine (le_abs_self _).trans ((ht _).trans ?_)
  calc
    _ = l ^ 2 * w ^ 2 * exp |l * w| := by rw [mul_pow]
    _ ≤ l ^ 2 * (8 * exp (|w| / 2)) * exp (|w| / 2) := by gcongr
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← exp_add, add_halves]
      ring

private def center (P : Measure Ω) (W : Ω → ℝ) (ω : Ω) : ℝ :=
  W ω - ∫ ω', W ω' ∂P

/-- Expand before centering. The linear Taylor term cancels the shift
in the logarithm of the moment generating function. -/
private lemma centered_cgf {W : Ω → ℝ} (hm : Measurable W)
    (hi : Integrable (fun ω ↦ exp |W ω|) P) (he : ∫ ω, exp |W ω| ∂P ≤ 4)
    {l : ℝ} (hl : |l| ≤ 1 / 2) :
    Integrable (fun ω ↦ exp (l * center P W ω)) P ∧ cgf (center P W) P l ≤ 32 * l ^ 2 := by
  have hw := (first_moment hm hi).1
  have hil : Integrable (fun ω ↦ exp (l * W ω)) P := by
    refine hi.mono' (by fun_prop) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_exp, exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  constructor
  · simp only [center, mul_sub, exp_sub]
    exact hil.div_const _
  have hlin : Integrable (fun ω ↦ 1 + l * W ω) P := (integrable_const _).add (hw.const_mul l)
  have hb : mgf W P l ≤ ∫ ω, 1 + l * W ω + 8 * l ^ 2 * exp |W ω| ∂P :=
    integral_mono hil (hlin.add (hi.const_mul _)) (fun ω ↦ exp_remainder (W ω) l hl)
  rw [integral_add hlin (hi.const_mul (8 * l ^ 2)),
    integral_add (integrable_const _) (hw.const_mul l), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hb
  change log (mgf (fun ω ↦ W ω - ∫ ω', W ω' ∂P) P l) ≤ _
  simp only [sub_eq_add_neg, mgf_add_const, log_mul (mgf_pos hil).ne' (exp_pos _).ne', log_exp]
  linarith [log_le_sub_one_of_pos (mgf_pos hil), mul_le_mul_of_nonneg_left he (sq_nonneg l)]

private def centeredSum (P : Measure Ω) (W : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, center P (W i) ω

/-- For `t ≤ √n`, both Bernstein exponents at `36 √n t` are at least
`9 t²` after dividing by `4 · 32`. -/
private lemma small_tail (W : Fin n → Ω → ℝ) (hind : iIndepFun W P)
    (hm : ∀ i, Measurable (W i))
    (he : ∀ i, Integrable (fun ω ↦ exp |W i ω|) P ∧ ∫ ω, exp |W i ω| ∂P ≤ 4)
    (hn : 0 < (n : ℝ)) {t : ℝ} (ht : 0 ≤ t) (htn : t ≤ √n) :
    P.real {ω | 36 * √n * t < |centeredSum P W ω|} ≤ 2 * exp (-9 * t ^ 2) := by
  let Y i := center P (W i)
  have hY : iIndepFun Y P := hind.comp (fun i x ↦ x - ∫ ω, W i ω ∂P)
    (fun _ ↦ measurable_id.sub measurable_const)
  have hmY (i) : Measurable (Y i) := (hm i).sub measurable_const
  have h (l : ℝ) (hl : |l| ≤ (2 * 32 * (1 / 32 : ℝ))⁻¹) (i : Fin n) :=
    centered_cgf (hm i) (he i).1 (he i).2 (hl.trans (by norm_num : _ ≤ 1 / (2 : ℝ)))
  have hc (l : ℝ) (hl : |l| ≤ (2 * 32 * (1 / 32 : ℝ))⁻¹) :
      cgf (∑ i, Y i) P l ≤ 32 * l ^ 2 * n := by
    rw [hY.cgf_sum hmY (fun i _ ↦ (h l hl i).1)]
    simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ cgf (Y i) P l)
      (32 * l ^ 2) (fun i _ ↦ (h l hl i).2)
  have hs : 0 ≤ 36 * √n * t := by positivity
  have hb := bernstein_two_sided_of_cgf_bound (by norm_num : (0 : ℝ) < 32) hn
    (by norm_num : (0 : ℝ) < 1 / 32) hc
    (fun l hl ↦ hY.integrable_exp_mul_sum hmY (fun i _ ↦ (h l hl i).1)) hs
  have hmin : 1152 * t ^ 2 ≤ min ((36 * √n * t) ^ 2 / n) (36 * √n * t / (1 / 32)) := by
    refine le_min ((le_div_iff₀ hn).mpr ?_) ?_
    · rw [mul_pow, mul_pow, sq_sqrt hn.le]
      linarith [mul_nonneg hn.le (sq_nonneg t)]
    · linarith [mul_le_mul_of_nonneg_right htn ht]
  refine (measureReal_mono ?_).trans (hb.trans ?_)
  · intro ω hω
    change 36 * √n * t ≤ |(∑ i, Y i) ω|
    rw [Finset.sum_apply]
    exact le_of_lt hω
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

/-! ### The exceptional event is common to every increment -/

/-- Independence gives a log moment of at most one per square. -/
private lemma squares_tail {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (hx : ∀ i, UnitMoment P (X i)) (s : ℝ) :
    P.real {ω | (n : ℝ) + s < ∑ i, X i ω ^ 2} ≤ exp (-s) := by
  let W (i : Fin n) (ω : Ω) := X i ω ^ 2
  have hw : iIndepFun W P := hind.comp (fun _ x ↦ x ^ 2) (by intro i; fun_prop)
  have hwm (i) : Measurable (W i) := (hm i).pow_const 2
  have hi (i) : Integrable (fun ω ↦ exp (1 * W i ω)) P := by
    simpa only [one_mul] using (hx i).1
  have hc : cgf (∑ i, W i) P 1 ≤ n := by
    rw [hw.cgf_sum hwm (fun i _ ↦ hi i)]
    have h (i : Fin n) : cgf (W i) P 1 ≤ 1 := by
      refine (log_le_sub_one_of_pos (mgf_pos (hi i))).trans ?_
      have hle : mgf (W i) P 1 ≤ 2 := by simpa only [mgf, one_mul] using (hx i).2
      linarith
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ cgf (W i) P 1)
      1 (fun i _ ↦ h i)
  have hb := measure_ge_le_exp_cgf ((n : ℝ) + s) zero_le_one
    (hw.integrable_exp_mul_sum hwm (s := Finset.univ) (fun i _ ↦ hi i))
  refine (measureReal_mono ?_).trans (hb.trans (exp_le_exp.mpr (by linarith)))
  intro ω hω
  change (n : ℝ) + s ≤ (∑ i, W i) ω
  rw [Finset.sum_apply]
  exact le_of_lt hω

private def good (X : Fin n → Ω → ℝ) : Set Ω :=
  {ω | ∑ i, X i ω ^ 2 ≤ 2 * (n : ℝ)}

/-- On the good event, a large deviation of the centered product requires
a large sum of squares of the second factor. -/
private lemma large_bound (x y m : Fin n → ℝ) (hm : ∀ i, |m i| ≤ 4)
    (hx : ∑ i, x i ^ 2 ≤ 2 * (n : ℝ)) {t : ℝ} (ht : √n ≤ t)
    (hy : ∑ i, y i ^ 2 ≤ (n : ℝ) + 9 * t ^ 2) :
    |∑ i, (x i * y i - m i)| ≤ 36 * √n * t := by
  have ht' := (sqrt_nonneg _).trans ht
  have hnt : (n : ℝ) ≤ √n * t := by
    simpa only [← sq, sq_sqrt (Nat.cast_nonneg n)] using
      mul_le_mul_of_nonneg_left ht (sqrt_nonneg (n : ℝ))
  have hnt' : (n : ℝ) ≤ t ^ 2 := by
    simpa only [sq_sqrt (Nat.cast_nonneg n)] using pow_le_pow_left₀ (sqrt_nonneg _) ht 2
  have hxy : |∑ i, x i * y i| ≤ 5 * √n * t := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y).trans ?_
    refine (mul_le_mul hx hy (by positivity) (by positivity)).trans ?_
    rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg n)]
    linarith [mul_le_mul_of_nonneg_left hnt' (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg t)]
  have hm' : |∑ i, m i| ≤ (n : ℝ) * 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ |m i|) 4 (fun i _ ↦ hm i)
  rw [Finset.sum_sub_distrib]
  exact (abs_sub _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma truncated_tail {X Y : Fin n → Ω → ℝ}
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hm : ∀ i, Measurable (X i)) (hm' : ∀ i, Measurable (Y i))
    (hx : ∀ i, UnitMoment P (X i)) (hy : ∀ i, UnitMoment P (Y i))
    (hn : 0 < (n : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 36 * √n * t <
      |(good X).indicator (centeredSum P (fun i ω ↦ X i ω * Y i ω)) ω|} ≤
        2 * exp (-9 * t ^ 2) := by
  let W (i : Fin n) (ω : Ω) := X i ω * Y i ω
  have hw (i) : Measurable (W i) := (hm i).mul (hm' i)
  have he (i) := product_moment (hm i) (hm' i) (hx i) (hy i)
  have hsub : {ω | 36 * √n * t < |(good X).indicator (centeredSum P W) ω|} ⊆
      good X ∩ {ω | 36 * √n * t < |centeredSum P W ω|} := by
    intro ω hω
    by_cases h : ω ∈ good X
    · exact ⟨h, by simpa only [Set.mem_ofPred_eq, Set.indicator_of_mem h] using hω⟩
    simp only [Set.mem_ofPred_eq, Set.indicator_of_notMem h, abs_zero] at hω
    exact (not_lt_of_ge (by positivity) hω).elim
  refine (measureReal_mono hsub).trans ?_
  rcases le_total t (√n) with h | h
  · have hi : iIndepFun W P := hind.comp (fun _ z ↦ z.1 * z.2) (by intro i; fun_prop)
    exact (measureReal_mono Set.inter_subset_right).trans (small_tail W hi hw he hn ht h)
  · have hi : iIndepFun Y P := hind.comp (fun _ z ↦ z.2) (fun _ ↦ measurable_snd)
    have hmW (i) : |∫ ω, W i ω ∂P| ≤ 4 := ((first_moment (hw i) (he i).1).2).trans (he i).2
    refine (measureReal_mono ?_).trans
      ((squares_tail hi hm' hy (9 * t ^ 2)).trans (by
        rw [neg_mul]
        exact le_mul_of_one_le_left (exp_pos _).le (by norm_num)))
    rintro ω ⟨hω, hs⟩
    change (n : ℝ) + 9 * t ^ 2 < ∑ i, Y i ω ^ 2
    exact lt_of_not_ge fun hY ↦ (large_bound (fun i ↦ X i ω) (fun i ↦ Y i ω)
      (fun i ↦ ∫ z, W i z ∂P) hmW hω h hY).not_gt hs

/-- Integrating the tail of `(X/L)²` against `exp` costs at most
`∫₀^∞ 8 exp(-8t) dt = 1` in addition to the constant term. -/
private lemma psi2_of_tail {X : Ω → ℝ} {L : ℝ} (hL : 0 < L) (hm : Measurable X)
    (h : ∀ t : ℝ, 0 ≤ t → P.real {ω | L * t < |X ω|} ≤ 8 * exp (-9 * t ^ 2)) :
    HasPsi2Bound P X L := by
  let f (ω : Ω) := (X ω / L) ^ 2
  have hf : Measurable f := by unfold f; fun_prop
  have hn : 0 ≤ᵐ[P] f := .of_forall fun ω => sq_nonneg _
  have hl := lintegral_comp_eq_lintegral_meas_lt_mul (g := exp) P hn hf.aemeasurable
    (fun t _ => continuous_exp.intervalIntegrable _ _) (.of_forall fun t => (exp_pos _).le)
  simp only [integral_exp, exp_zero] at hl
  have hb : (∫⁻ ω, ENNReal.ofReal (exp (f ω) - 1) ∂P) ≤ ENNReal.ofReal 1 := by
    rw [hl]
    calc
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (8 * exp (-8 * t)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht' : 0 ≤ t := le_of_lt ht
        have hp : P.real {ω | t < f ω} ≤ 8 * exp (-9 * t) := by
          have hs := h (√t) (sqrt_nonneg _)
          rw [sq_sqrt ht'] at hs
          refine (measureReal_mono ?_).trans hs
          intro ω hω
          change L * √t < |X ω|
          rw [← lt_div_iff₀' hL, ← abs_of_pos hL, ← abs_div, sqrt_lt ht' (abs_nonneg _),
            sq_abs]
          exact hω
        rw [← ofReal_measureReal (μ := P), ← ENNReal.ofReal_mul measureReal_nonneg]
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right hp (exp_pos t).le).trans ?_
        rw [mul_assoc, ← exp_add]
        exact le_of_eq (by ring_nf)
      _ = _ := by
        have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-8 : ℝ) < 0) 0).const_mul (8 : ℝ)
        rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity),
          integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-8 : ℝ) < 0)]
        norm_num
  have hp : ∀ᵐ ω ∂P, 0 ≤ exp (f ω) - 1 :=
    hn.mono fun ω hω => sub_nonneg.mpr (one_le_exp_iff.mpr hω)
  have hi : Integrable (fun ω => exp (f ω) - 1) P :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hp).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  have he : Integrable (fun ω => exp (f ω)) P := by
    have hsum : Integrable (fun ω => exp (f ω) - 1 + 1) P :=
      hi.add (integrable_const (1 : ℝ))
    simpa only [sub_add_cancel] using hsum
  refine ⟨hL.le, fun h0 => (hL.ne' h0).elim, fun _ => ⟨he, ?_⟩⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, ENNReal.ofReal_le_ofReal_iff zero_le_one,
    integral_sub he (integrable_const _), integral_const, probReal_univ, one_smul] at hb
  change ∫ ω, exp (f ω) ∂P ≤ 2
  linarith

/-! ### Restoring the two scales -/

private lemma rescale_product {X Y : Ω → ℝ} {a b : ℝ}
    (hm : Measurable X) (hm' : Measurable Y)
    (hx : HasPsi2Bound P X a) (hy : HasPsi2Bound P Y b) :
    Integrable (fun ω ↦ X ω * Y ω) P ∧
    (fun ω ↦ X ω * Y ω) =ᵐ[P] fun ω ↦ X ω / a * (Y ω / b) * (a * b) := by
  obtain ⟨ha, ha'⟩ := normalize hx
  obtain ⟨hb, hb'⟩ := normalize hy
  have he : (fun ω ↦ X ω * Y ω) =ᵐ[P] fun ω ↦ X ω / a * (Y ω / b) * (a * b) := by
    filter_upwards [ha', hb'] with ω h h'
    exact (congrArg₂ (· * ·) h h').trans (by ring)
  have hi := product_moment (hm.div_const a) (hm'.div_const b) ha hb
  have hw := (first_moment ((hm.div_const a).mul (hm'.div_const b)) hi.1).1
  exact ⟨(hw.mul_const (a * b)).congr he.symm, he⟩

omit [IsProbabilityMeasure P] in
/-- Centering commutes with the almost sure rescaling, even at scale zero. -/
private lemma rescale_sum {W U : Fin n → Ω → ℝ} {c : ℝ}
    (h : ∀ i, W i =ᵐ[P] fun ω ↦ U i ω * c) (G : Set Ω) :
    G.indicator (centeredSum P W) =ᵐ[P] fun ω ↦ G.indicator (centeredSum P U) ω * c := by
  have he (i) : (∫ ω, W i ω ∂P) = (∫ ω, U i ω ∂P) * c :=
    (integral_congr_ae (h i)).trans (integral_mul_const c (U i))
  have hall : ∀ᵐ ω ∂P, ∀ i, W i ω = U i ω * c := ae_all_iff.mpr h
  filter_upwards [hall] with ω hω
  by_cases hg : ω ∈ G
  · simp only [Set.indicator_of_mem hg, centeredSum, center, hω, he, Finset.sum_mul, sub_mul]
  simp [Set.indicator_of_notMem hg]

private def normalized (X : Fin n → Ω → ℝ) (a : ℝ) (i : Fin n) (ω : Ω) :=
  X i ω / a

private lemma truncated_product {X Y : Fin n → Ω → ℝ} {a b : ℝ}
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hm : ∀ i, Measurable (X i)) (hm' : ∀ i, Measurable (Y i))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i, HasPsi2Bound P (X i) a) (hy : ∀ i, HasPsi2Bound P (Y i) b)
    (hn : 0 < (n : ℝ)) :
    HasPsi2Bound P ((good (normalized X a)).indicator
      (centeredSum P (fun i ω ↦ X i ω * Y i ω))) (36 * √n * (a * b)) := by
  let A := normalized X a
  let B := normalized Y b
  let G := good A
  let W (i : Fin n) (ω : Ω) := X i ω * Y i ω
  let U (i : Fin n) (ω : Ω) := A i ω * B i ω
  have he : G.indicator (centeredSum P W) =ᵐ[P] fun ω ↦
      G.indicator (centeredSum P U) ω * (a * b) :=
    rescale_sum (fun i ↦ (rescale_product (hm i) (hm' i) (hx i) (hy i)).2) G
  rcases (mul_nonneg ha hb).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    refine ⟨le_rfl, fun _ ↦ ?_, fun h ↦ (lt_irrefl _ h).elim⟩
    filter_upwards [he] with ω hω
    exact hω.trans (by rw [← hz, mul_zero])
  have hmA (i) : Measurable (A i) := (hm i).div_const a
  have hmB (i) : Measurable (B i) := (hm' i).div_const b
  have hmG : MeasurableSet G := measurableSet_le
    (Finset.measurable_fun_sum _ (fun i _ ↦ (hmA i).pow_const 2)) measurable_const
  have hmW : Measurable (centeredSum P W) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ ((hm i).mul (hm' i)).sub measurable_const)
  have hi : iIndepFun (fun i ω ↦ (A i ω, B i ω)) P :=
    hind.comp (fun _ z ↦ (z.1 / a, z.2 / b)) (by intro i; fun_prop)
  apply psi2_of_tail (by positivity) (hmW.indicator hmG)
  intro t ht
  have ht' := truncated_tail hi hmA hmB (fun i ↦ (normalize (hx i)).1)
    (fun i ↦ (normalize (hy i)).1) hn ht
  refine le_trans ?_ (ht'.trans (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le))
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [he] with ω hω
  intro h
  change 36 * √n * (a * b) * t < |G.indicator (centeredSum P W) ω| at h
  rw [hω, abs_mul, abs_of_pos hp, mul_right_comm _ (a * b), mul_lt_mul_iff_left₀ hp] at h
  exact h

/-! ### Chaining in the covariance seminorm -/

variable {ε : Ω → Fin n → V p} {ξ : Ω → Fin n → ℝ} {S : V p →L[ℝ] V p} {K L : ℝ}

omit [IsProbabilityMeasure P] in
private lemma projection (hε : SubGaussianRows P ε (S.adjoint ∘L S) K)
    (i : Fin n) (u : V p) :
    HasPsi2Bound P (fun ω ↦ MatrixDeviation.rowMatApply (ε ω) u i) (K * ‖S u‖) := by
  change HasPsi2Bound P (fun ω ↦ ⟪ε ω i, u⟫) _
  simp_rw [real_inner_comm u _]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, max_eq_right (sq_nonneg _), sqrt_sq (norm_nonneg _)]
    using hε.psi2_le i u

/-- Integrability of each product lets us center the sample path as a
linear functional. This gives continuity simultaneously in all directions. -/
private def samplePath (P : Measure Ω) (ε : Ω → Fin n → V p) (ξ : Ω → Fin n → ℝ)
    (hi : ∀ i (u : V p), Integrable (fun ω ↦ ξ ω i * ⟪ε ω i, u⟫) P) (ω : Ω) :
    V p →ₗ[ℝ] ℝ where
  toFun u := centeredSum P (fun i z ↦ ξ z i * ⟪ε z i, u⟫) ω
  map_add' u v := by
    simp only [centeredSum, center, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [inner_add_right, mul_add, integral_add (hi i u) (hi i v)]
    ring
  map_smul' c u := by
    simp only [centeredSum, center, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [inner_smul_right, mul_left_comm _ c, integral_const_mul, mul_sub]

private lemma exceptional (hm : ∀ i, Measurable (fun ω ↦ ξ ω i))
    (hx : ∀ i, HasPsi2Bound P (fun ω ↦ ξ ω i) L)
    (hind : iIndepFun (fun i ω ↦ (ε ω i, ξ ω i)) P) :
    P.real (good (normalized (fun i ω ↦ ξ ω i) L))ᶜ ≤ exp (-(n : ℝ)) := by
  let X := normalized (fun i ω ↦ ξ ω i) L
  have hi : iIndepFun X P := hind.comp (fun _ z ↦ z.2 / L) (by intro i; fun_prop)
  have ht := squares_tail hi (fun i ↦ (hm i).div_const L)
    (fun i ↦ (normalize (hx i)).1) n
  refine (measureReal_mono ?_).trans ht
  intro ω hω
  change ¬ ∑ i, X i ω ^ 2 ≤ 2 * (n : ℝ) at hω
  change (n : ℝ) + n < ∑ i, X i ω ^ 2
  rw [← two_mul]
  exact lt_of_not_ge hω

private lemma process_tail (hε : SubGaussianRows P ε (S.adjoint ∘L S) K)
    (hL : 0 ≤ L) (hm : ∀ i, Measurable (fun ω ↦ ξ ω i))
    (hx : ∀ i, HasPsi2Bound P (fun ω ↦ ξ ω i) L)
    (hind : iIndepFun (fun i ω ↦ (ε ω i, ξ ω i)) P)
    {T : Set (V p)} (h0 : (0 : V p) ∈ T) (hT : Bornology.IsBounded T)
    (hn : 0 < (n : ℝ)) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∃ δ ∈ T, C_gc * (36 * √n * L * K) *
        (gaussWidth (S '' T) + u * setRad (S '' T)) <
        |∑ i : Fin n, (ξ ω i * ⟪ε ω i, δ⟫ - ∫ z, ξ z i * ⟪ε z i, δ⟫ ∂P)|} ≤
      exp (-(n : ℝ)) + 2 * exp (-u ^ 2) := by
  have hK := zero_le_one.trans hε.K_ge
  have hi (i) (δ : V p) : Integrable (fun ω ↦ ξ ω i * ⟪ε ω i, δ⟫) P :=
    (rescale_product (hm i) ((hε.meas i).inner measurable_const)
      (hx i) (projection hε i δ)).1
  let F := samplePath P ε ξ hi
  let G := good (normalized (fun i ω ↦ ξ ω i) L)
  let Z (t : T) := G.indicator (fun ω ↦ F ω t.val)
  let a : T := ⟨0, h0⟩
  have : Nonempty T := ⟨a⟩
  have hb := S.lipschitzWith.isBounded_image hT
  have hr := (norm_nonneg _).trans (norm_le_setRad hb (Set.mem_image_of_mem S h0))
  have hc (ω : Ω) : Continuous (fun t ↦ Z t ω) := by
    by_cases hg : ω ∈ G
    · simp only [Z, Set.indicator_of_mem hg]
      exact (F ω).continuous_of_finiteDimensional.comp continuous_subtype_val
    simp only [Z, Set.indicator_of_notMem hg]
    exact continuous_const
  have hz (ω : Ω) : Z a ω = 0 := by simp [Z, a]
  have hd (t : T) : ‖S t.val - S a.val‖ ≤ setRad (S '' T) := by
    simp only [a, map_zero, sub_zero]
    exact norm_le_setRad hb (Set.mem_image_of_mem S t.property)
  have hZ (s t : T) : HasPsi2Bound P (fun ω ↦ Z t ω - Z s ω)
      (36 * √n * L * K * ‖S t.val - S s.val‖) := by
    let d := t.val - s.val
    have hp : iIndepFun (fun i ω ↦ (ξ ω i, ⟪ε ω i, d⟫)) P :=
      hind.comp (fun _ z ↦ (z.2, ⟪z.1, d⟫)) (by intro i; fun_prop)
    have h := truncated_product hp hm (fun i ↦ (hε.meas i).inner measurable_const)
      hL (mul_nonneg hK (norm_nonneg (S d))) hx (fun i ↦ projection hε i d) hn
    unfold Z
    rw [← Set.indicator_sub, ← map_sub,
      show 36 * √n * L * K * ‖S (t.val - s.val)‖ = 36 * √n * (L * (K * ‖S d‖)) by
        unfold d; ring]
    simp only [← map_sub]
    exact h
  have h := genericChaining_separable (L := 36 * √n * L * K) Z (fun t ↦ S t.val) a
    (by positivity) hr hb
    (fun t ↦ Set.mem_image_of_mem S t.property) hc hz hZ hd hu
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add (exceptional hm hx hind) h))
  rintro ω ⟨δ, hδ, hω⟩
  by_cases hg : ω ∈ G
  · right
    refine ⟨⟨δ, hδ⟩, ?_⟩
    rw [show Z ⟨δ, hδ⟩ ω = F ω δ from Set.indicator_of_mem hg _]
    exact hω
  exact Or.inl hg

/-! ### Uniform multiplier bound -/

/-- The empirical multiplier inequality for sub-Gaussian rows and multipliers.
Within each row, the multiplier may depend on the design and have nonzero mean. -/
theorem multiplierProcess :
    ∃ C_M c_M : ℝ, 1 ≤ C_M ∧ 0 < c_M ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n p : ℕ} (ε : Ω → Fin n → V p) (ξ : Ω → Fin n → ℝ)
        (SigHalf : V p →L[ℝ] V p) (K Lξ : ℝ) (T : Set (V p)),
        SubGaussianRows P ε (ContinuousLinearMap.adjoint SigHalf ∘L SigHalf) K →
        0 ≤ Lξ → (∀ i, Measurable (fun ω ↦ ξ ω i)) →
        (∀ i, HasPsi2Bound P (fun ω ↦ ξ ω i) Lξ) →
        iIndepFun (fun i ω ↦ (ε ω i, ξ ω i)) P →
        (0 : V p) ∈ T → Bornology.IsBounded T →
        ∀ (s0 : ℕ) (v : ℝ), 1 ≤ v →
          P.real {ω | ∃ δ ∈ T, C_M * v * Real.sqrt n * Lξ * K *
              (gaussWidth (SigHalf '' T) + Real.sqrt ((2 : ℝ) ^ s0) * setRad (SigHalf '' T)) <
            |∑ i : Fin n, (ξ ω i * ⟪ε ω i, δ⟫ - ∫ ω', ξ ω' i * ⟪ε ω' i, δ⟫ ∂P)|} ≤
            4 * Real.exp (-c_M * min (v ^ 2 * (2 : ℝ) ^ s0) (n : ℝ)) := by
  refine ⟨36 * C_gc, 1, by linarith [one_le_C_gc], zero_lt_one, ?_⟩
  intro Ω _ P _ n p ε ξ S K L T hε hL hm hx hind h0 hT s0 v hv
  by_cases hn : n = 0
  · subst n
    simp [min_eq_right (by positivity : (0 : ℝ) ≤ v ^ 2 * 2 ^ s0)]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hv' := zero_le_one.trans hv
  have hK := zero_le_one.trans hε.K_ge
  have hw := gaussWidth_nonneg (Set.Nonempty.image S ⟨0, h0⟩)
    (S.lipschitzWith.isBounded_image hT)
  have hc := zero_le_one.trans one_le_C_gc
  let r := √((2 : ℝ) ^ s0)
  have hr : 0 ≤ r := sqrt_nonneg _
  have ht := process_tail hε hL hm hx hind h0 hT hn' (mul_nonneg hv' hr)
  refine (measureReal_mono ?_).trans (ht.trans ?_)
  · rintro ω ⟨δ, hδ, hω⟩
    refine ⟨δ, hδ, lt_of_le_of_lt ?_ hω⟩
    have hwidth := le_mul_of_one_le_left hw hv
    calc
      _ ≤ C_gc * (36 * √n * L * K) *
          (v * gaussWidth (S '' T) + v * r * setRad (S '' T)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hwidth _) (by positivity)
      _ = _ := by unfold r; ring
  · have hr2 : (v * r) ^ 2 = v ^ 2 * 2 ^ s0 := by
      rw [mul_pow, show r ^ 2 = (2 : ℝ) ^ s0 from sq_sqrt (by positivity)]
    rw [hr2, neg_one_mul]
    have h1 := exp_le_exp.mpr (neg_le_neg (min_le_left (v ^ 2 * 2 ^ s0) (n : ℝ)))
    have h2 := exp_le_exp.mpr (neg_le_neg (min_le_right (v ^ 2 * 2 ^ s0) (n : ℝ)))
    linarith [exp_pos (-min (v ^ 2 * 2 ^ s0) (n : ℝ))]

/-- The consumer's row predicate is inferred from the expected type.
The multiplier moment precedes measurability here to match the EIV premise. -/
theorem mendelsonMultiplier
    {Rows : ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω →
      ∀ {n p : ℕ}, (Ω → Fin n → V p) → (V p →L[ℝ] V p) → ℝ → Prop}
    (toRows : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {n p : ℕ} {ε : Ω → Fin n → V p} {S : V p →L[ℝ] V p} {K : ℝ},
      Rows P ε (S.adjoint ∘L S) K → SubGaussianRows P ε (S.adjoint ∘L S) K := by
        intro Ω _ P n p ε S K h
        exact ⟨h.K_ge, h.meas, h.indep, h.mean_zero, h.cov_eq, h.psi2_le⟩) :
    ∃ C_M c_M : ℝ, 1 ≤ C_M ∧ 0 < c_M ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n p : ℕ} (ε : Ω → Fin n → V p) (ξ : Ω → Fin n → ℝ)
        (SigHalf : V p →L[ℝ] V p) (K Lξ : ℝ) (T : Set (V p)),
        Rows P ε (ContinuousLinearMap.adjoint SigHalf ∘L SigHalf) K →
        0 ≤ Lξ → (∀ i, HasPsi2Bound P (fun ω ↦ ξ ω i) Lξ) →
        (∀ i, Measurable (fun ω ↦ ξ ω i)) →
        iIndepFun (fun i ω ↦ (ε ω i, ξ ω i)) P →
        (0 : V p) ∈ T → Bornology.IsBounded T →
        ∀ (s0 : ℕ) (v : ℝ), 1 ≤ v →
          P.real {ω | ∃ δ ∈ T, C_M * v * Real.sqrt n * Lξ * K *
              (gaussWidth (SigHalf '' T) + Real.sqrt ((2 : ℝ) ^ s0) * setRad (SigHalf '' T)) <
            |∑ i : Fin n, (ξ ω i * ⟪ε ω i, δ⟫ - ∫ ω', ξ ω' i * ⟪ε ω' i, δ⟫ ∂P)|} ≤
            4 * Real.exp (-c_M * min (v ^ 2 * (2 : ℝ) ^ s0) (n : ℝ)) := by
  obtain ⟨C, c, hC, hc, h⟩ := multiplierProcess
  refine ⟨C, c, hC, hc, ?_⟩
  intro Ω _ P _ n p ε ξ S K L T hε hL hx hm
  exact h P ε ξ S K L T (toRows hε) hL hm hx

end MultiplierProcess
