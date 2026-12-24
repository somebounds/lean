module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# The smoothed Hilbert norm after replacing one summand

A fresh summand x is independent of the original total w. All directional
variance terms in the increment bound are evaluated against the same w.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical ENNReal
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.HilbertStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p B q r t : ℝ} {x y w : E}

def energy (p B : ℝ) (w : E) := (p*B)^2 + ‖w‖^2

omit [InnerProductSpace ℝ E] in
lemma energy_pos (hp : 2 ≤ p) (hB : 0 < B) (w : E) : 0 < energy p B w := by
  have hp0 : 0 < p := by linarith
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (mul_pos hp0 hB)) (sq_nonneg _)

omit [InnerProductSpace ℝ E] in
lemma energy_le (hp : 2 ≤ p) (hB : 0 < B) (hd : ‖y-w‖ ≤ 2*B) :
    energy p B y ≤ Real.exp (4/p) * energy p B w := by
  have hp0 : 0 < p := by linarith
  let a := 2/p
  have ha : 0 ≤ a := by unfold a; positivity
  have he : a*(p*B) = 2*B := by unfold a; field_simp
  have hy : ‖y‖ ≤ ‖w‖ + a*(p*B) := by linarith [norm_sub_norm_le y w]
  have hr : energy p B y ≤ (a+1)^2 * energy p B w := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    have h2 := mul_nonneg ha (sq_nonneg (p*B - ‖w‖))
    have h3 := sq_nonneg (a*‖w‖)
    unfold energy
    linarith only [h1, h2, h3, mul_nonneg ha (add_nonneg (sq_nonneg (p*B)) (sq_nonneg ‖w‖))]
  apply hr.trans
  apply mul_le_mul_of_nonneg_right _ (energy_pos hp hB w).le
  rw [show 4/p = a+a by unfold a; ring, Real.exp_add, ← sq]
  exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp a) 2

omit [InnerProductSpace ℝ E] in
lemma energy_power (hp : 2 ≤ p) (hB : 0 < B) (hd : ‖y-w‖ ≤ 2*B)
    (hq : -(p/2) ≤ q) (hq' : q ≤ p/2) :
    energy p B y ^ q ≤ Real.exp 2 * energy p B w ^ q := by
  have hp0 : 0 < p := by linarith
  have hy := energy_pos hp hB y
  have hw := energy_pos hp hB w
  have hc (r : ℝ) (hr : r ≤ p/2) : 4/p*r ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
    linarith
  rcases le_total 0 q with h | h
  · have ht := Real.rpow_le_rpow hy.le (energy_le hp hB hd) h
    rw [Real.mul_rpow (Real.exp_pos _).le hw.le, ← Real.exp_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hc q hq'))
      (Real.rpow_nonneg hw.le _))
  · have hd' : ‖w-y‖ ≤ 2*B := (norm_sub_rev w y).le.trans hd
    have hh : Real.exp (-(4/p)) * energy p B w ≤ energy p B y := by
      rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _), mul_comm]
      exact energy_le hp hB hd'
    have ht := Real.rpow_le_rpow_of_nonpos (mul_pos (Real.exp_pos _) hw) hh h
    rw [Real.mul_rpow (Real.exp_pos _).le hw.le, ← Real.exp_mul, neg_mul, ← mul_neg] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hc (-q) (by linarith)))
      (Real.rpow_nonneg hw.le _))

lemma direction_sq (x : E) (hd : ‖y-w‖ ≤ 2*B) :
    ⟪x,y⟫ ^ 2 ≤ 2*⟪x,w⟫ ^ 2 + 8*B^2*‖x‖^2 := by
  have hh := (abs_real_inner_le_norm x (y-w)).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg x))
  rw [inner_sub_right] at hh
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hsq
  linarith only [hsq, sq_nonneg (⟪x,y⟫ - 2*⟪x,w⟫)]

def directional (p B : ℝ) (x y : E) :=
  ⟪x,y⟫ * energy p B y ^ ((p-2)/2)

def slope (p B : ℝ) (x y : E) :=
  ‖x‖^2 * energy p B y ^ ((p-2)/2) +
  (p-2) * ⟪x,y⟫^2 * energy p B y ^ ((p-2)/2-1)

lemma derivative (hp : 2 ≤ p) (hB : 0 < B) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => directional p B x (y + s • x))
      (slope p B x (y + t • x)) t := by
  have ha : HasDerivAt (fun s : ℝ => y + s • x) x t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const x).const_add y
  have hb := (hasDerivAt_const t x).inner ℝ ha
  rw [inner_zero_left, add_zero, real_inner_self_eq_norm_sq] at hb
  have hc := (ha.norm_sq.const_add ((p*B)^2)).rpow_const (p := (p-2)/2)
    (Or.inl (energy_pos hp hB (y+t • x)).ne')
  rw [real_inner_comm x (y+t • x)] at hc
  convert hb.mul hc using 1
  · rfl
  unfold slope energy
  ring

def majorant (p B : ℝ) (x w : E) :=
  Real.exp 2 * (‖x‖^2 * energy p B w ^ ((p-2)/2) +
    p * (2*⟪x,w⟫^2 + 8*B^2*‖x‖^2) * energy p B w ^ ((p-2)/2-1))

lemma slope_le (hp : 2 ≤ p) (hB : 0 < B) (x : E) (hd : ‖y-w‖ ≤ 2*B) :
    slope p B x y ≤ majorant p B x w := by
  have h1 := energy_power hp hB hd (q := (p-2)/2) (by linarith) (by linarith)
  have h2 := energy_power hp hB hd (q := (p-2)/2-1) (by linarith) (by linarith)
  have h3 := mul_le_mul (show p-2 ≤ p by linarith) (direction_sq x hd)
    (sq_nonneg _) (by linarith)
  unfold slope majorant
  have h4 := mul_le_mul h3 h2 (Real.rpow_nonneg (energy_pos hp hB y).le _) (by positivity)
  linarith only [h4, mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)]

/-- Start at y, the total with one original summand removed. Both the
original summand w-y and the new summand x have norm bounded by B. -/
theorem increment (hp : 2 ≤ p) (hB : 0 < B) (hx : ‖x‖ ≤ B) (hy : ‖y-w‖ ≤ B) :
    directional p B x (y+x) - directional p B x y ≤ majorant p B x w := by
  have hd := derivative hp hB x y
  have hc : Continuous (fun t : ℝ => directional p B x (y + t • x)) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _
    (fun t : ℝ => slope p B x (y + t • x)) (show (0:ℝ) < 1 by norm_num)
    hc.continuousOn (fun t _ => hd t)
  simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at he
  rw [← he]
  apply slope_le hp hB x
  rw [add_sub_right_comm]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg ht.1.le]
  linarith [mul_le_of_le_one_left (norm_nonneg x) ht.2.le]

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {F G : Ω → E} {U : I → Ω → E} {s : Finset I} {D C b : ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
lemma copy_expectation (hf : Measurable F) (hg : Measurable G) (hind : IndepFun F G μ)
    {f : E × E → ℝ} (hm : Measurable f)
    (hi : Integrable (fun z : Ω × Ω => f (F z.1,G z.2)) (μ.prod μ)) :
    (∫ x, f (F x, G x) ∂μ) = ∫ x, ∫ y, f (F x, G y) ∂μ ∂μ := by
  rw [← integral_map (hf.prodMk hg).aemeasurable hm.aestronglyMeasurable,
    hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.map_prod_map μ μ hf hg,
    integral_map (hf.prodMap hg).aemeasurable hm.aestronglyMeasurable]
  exact integral_prod _ hi

omit [InnerProductSpace ℝ E] [MeasurableSpace Ω] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
lemma row_bound (hu : ∀ i a, ‖U i a‖ ≤ B) (s : Finset I) (a : Ω) :
    ‖∑ i ∈ s, U i a‖ ≤ s.card • B :=
  (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ (fun i _ => hu i a))

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] in
lemma energy_int (hp : 2 ≤ p) (hB : 0 < B) (hf : Measurable F)
    (h : ∀ a, ‖F a‖ ≤ b) (hq : 0 ≤ q) :
    Integrable (fun a => energy p B (F a) ^ q) μ := by
  have hm : Measurable (fun a => energy p B (F a) ^ q) :=
    (measurable_const.add (hf.norm.pow_const (2:ℕ))).pow_const _
  refine Integrable.of_bound hm.aestronglyMeasurable (((p*B)^2+b^2)^q)
    (Filter.Eventually.of_forall fun a => ?_)
  have h0 := (energy_pos hp hB (F a)).le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
  exact Real.rpow_le_rpow h0 (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (h a) 2)) hq

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma directional_cont (hp : 2 ≤ p) :
    Continuous (fun z : E × E => directional p B z.1 z.2) := by
  have h : Continuous (fun z : E × E => energy p B z.2) :=
    continuous_const.add (continuous_snd.norm.pow 2)
  exact (continuous_fst.inner continuous_snd).mul
    ((Real.continuous_rpow_const (show 0 ≤ (p-2)/2 by linarith)).comp h)

lemma directional_int (hp : 2 ≤ p) (hB : 0 < B)
    (hf : Measurable F) (hg : Measurable G) (h : ∀ a, ‖F a‖ ≤ B) (k : ∀ a, ‖G a‖ ≤ b) :
    Integrable (fun a => directional p B (F a) (G a)) μ := by
  have hm : Measurable (fun a => ⟪F a,G a⟫) :=
    (continuous_fst.inner (𝕜 := ℝ) continuous_snd).measurable.comp (hf.prodMk hg)
  apply (energy_int (μ := μ) hp hB hg k (show 0 ≤ (p-2)/2 by linarith)).bdd_mul
    (c := B*b) hm.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun a => ?_
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (h a) (k a) (norm_nonneg _) hB.le)

lemma replace_one (hp : 2 ≤ p) (hB : 0 < B) (hf : Measurable F) (hg : Measurable G)
    (h : ∀ a, ‖F a‖ ≤ b) (k : ∀ a, ‖G a‖ ≤ B) (hind : IndepFun F G μ) :
    Integrable (fun a => ∫ t, directional p B (G t) (F a + G t) ∂μ) μ ∧
    (∫ a, directional p B (G a) (F a + G a) ∂μ) =
      ∫ a, ∫ t, directional p B (G t) (F a + G t) ∂μ ∂μ := by
  let f := fun z : E × E => directional p B z.2 (z.1 + z.2)
  have hm : Measurable f := (directional_cont (B := B) (E := E) hp).measurable.comp
    (measurable_snd.prodMk (measurable_fst.add measurable_snd))
  have hi : Integrable (fun z : Ω × Ω => f (F z.1,G z.2)) (μ.prod μ) :=
    directional_int hp hB (hg.comp measurable_snd)
      ((hf.comp measurable_fst).add (hg.comp measurable_snd)) (fun z => k z.2)
      (b := b+B) (fun z => (norm_add_le _ _).trans (add_le_add (h z.1) (k z.2)))
  exact ⟨hi.integral_prod_left, copy_expectation hf hg hind hm hi⟩

def meanBound (p B : ℝ) (w : E) (v d : ℝ) :=
  Real.exp 2 * (v * energy p B w ^ ((p-2)/2) +
    p * (2*d + 8*B^2*v) * energy p B w ^ ((p-2)/2-1))

omit [SecondCountableTopology E] in
lemma mean_majorant (hf : Measurable F) (h : ∀ a, ‖F a‖ ≤ B) (p : ℝ) (w : E) :
    Integrable (fun a => majorant p B (F a) w) μ ∧
    (∫ a, majorant p B (F a) w ∂μ) = meanBound p B w
      (∫ a, ‖F a‖^2 ∂μ) (∫ a, ⟪F a,w⟫^2 ∂μ) := by
  have hv : Integrable (fun a => ‖F a‖^2) μ := by
    refine Integrable.of_bound (hf.norm.pow_const (2:ℕ)).aestronglyMeasurable (B^2)
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h a) 2
  have hm : Measurable (fun a => ⟪F a,w⟫) :=
    (continuous_id.inner (𝕜 := ℝ) (continuous_const (y := w))).measurable.comp hf
  have hd : Integrable (fun a => ⟪F a,w⟫^2) μ := by
    refine Integrable.of_bound (hm.pow_const (2:ℕ)).aestronglyMeasurable ((B*‖w‖)^2)
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h a) (norm_nonneg _))) 2
  have h1 := hv.mul_const (energy p B w ^ ((p-2)/2))
  have h2 : Integrable (fun a => 2 * ⟪F a,w⟫^2 + 8*B^2*‖F a‖^2) μ :=
    (hd.const_mul _).add (hv.const_mul _)
  have h3 := (h2.const_mul p).mul_const (energy p B w ^ ((p-2)/2-1))
  refine ⟨(h1.add h3).const_mul _, ?_⟩
  unfold majorant meanBound
  rw [integral_const_mul, integral_add h1 h3, integral_mul_const, integral_mul_const,
    integral_const_mul, integral_add (hd.const_mul _) (hv.const_mul _), integral_const_mul,
    integral_const_mul]

lemma mean_increment (hp : 2 ≤ p) (hB : 0 < B) (hf : Measurable F) (h : ∀ a, ‖F a‖ ≤ B)
    (hc : ∀ z : E, ∫ a, ⟪F a,z⟫ ∂μ = 0) (hy : ‖y-w‖ ≤ B) :
    (∫ a, directional p B (F a) (y + F a) ∂μ) ≤
      meanBound p B w (∫ a, ‖F a‖^2 ∂μ) (∫ a, ⟪F a,w⟫^2 ∂μ) := by
  have h1 : Integrable (fun a => directional p B (F a) (y+F a)) μ :=
    directional_int hp hB hf (measurable_const.add hf) h (b := ‖y‖+B)
      (fun a => (norm_add_le _ _).trans (add_le_add le_rfl (h a)))
  have h2 : Integrable (fun a => directional p B (F a) y) μ :=
    directional_int hp hB hf measurable_const h (b := ‖y‖) (fun _ => le_rfl)
  obtain ⟨hi,he⟩ := mean_majorant (μ := μ) hf h p w
  have ht := integral_mono (h1.sub h2) hi (fun a => increment hp hB (h a) hy)
  have hz : (∫ a, directional p B (F a) y ∂μ) = 0 := by
    unfold directional
    rw [integral_mul_const, hc, zero_mul]
  change (∫ a, directional p B (F a) (y+F a) - directional p B (F a) y ∂μ) ≤ _ at ht
  rwa [integral_sub h1 h2, hz, sub_zero, he] at ht

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma sum_meanBound (s : Finset I) (v d : I → ℝ) (p B : ℝ) (w : E) :
    (∑ i ∈ s, meanBound p B w (v i) (d i)) =
      meanBound p B w (∑ i ∈ s, v i) (∑ i ∈ s, d i) := by
  unfold meanBound
  simp only [mul_add, add_mul, mul_sum, sum_mul, sum_add_distrib]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma weak_variance (hp : 2 ≤ p) (hB : 0 < B) {v d : ℝ} (hv : v ≤ C^2)
    (hd : d ≤ D^2 * ‖w‖^2) :
    meanBound p B w v d ≤ Real.exp 2 * (5*C^2 + 2*p*D^2) * energy p B w ^ ((p-2)/2) := by
  have hp0 : 0 < p := by linarith
  have he := energy_pos hp hB w
  have hv' : 8*p*B^2*v ≤ 4*C^2*energy p B w := by
    have ht : 8*p*B^2 ≤ 4*energy p B w := by
      unfold energy
      linarith only [mul_nonneg (show 0 ≤ p*(p-2) from mul_nonneg hp0.le (by linarith))
        (sq_nonneg B), sq_nonneg ‖w‖]
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ 8*p*B^2 by positivity),
      mul_le_mul_of_nonneg_right ht (sq_nonneg C)]
  have hd' : 2*p*d ≤ 2*p*D^2*energy p B w := by
    have hh : ‖w‖^2 ≤ energy p B w := le_add_of_nonneg_left (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*p by positivity),
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*p*D^2 by positivity)]
  have ha : (p * (2*d + 8*B^2*v)) / energy p B w ≤ 4*C^2 + 2*p*D^2 := by
    rw [div_le_iff₀ he]
    linarith only [hv', hd']
  unfold meanBound
  rw [Real.rpow_sub_one he.ne', ← mul_div_assoc, mul_div_right_comm, ← add_mul,
    mul_assoc (Real.exp 2) (5*C^2 + 2*p*D^2)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (by linarith only [hv, ha]) (Real.rpow_nonneg he.le _)

def row (s : Finset I) (U : I → Ω → E) (a : Ω) := ∑ i ∈ s, U i a

omit [InnerProductSpace ℝ E] in
lemma row_measurable (hm : ∀ i, Measurable (U i)) (s : Finset I) :
    Measurable (row s U) :=
  Finset.measurable_sum s (fun i _ => hm i)

omit [InnerProductSpace ℝ E] [IsProbabilityMeasure μ] in
lemma row_indep (hm : ∀ i, Measurable (U i)) (hind : iIndepFun U μ)
    (s : Finset I) (i : I) : IndepFun (row (s.erase i) U) (U i) μ := by
  have heq : row (s.erase i) U = ∑ j ∈ s.erase i, U j := by
    funext a
    rw [Finset.sum_apply]
    rfl
  rw [heq]
  exact hind.indepFun_finsetSum_of_notMem hm (notMem_erase i s)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableSpace Ω]
  [BorelSpace E] [SecondCountableTopology E] in
lemma row_erase (U : I → Ω → E) {i : I} (hi : i ∈ s) (a : Ω) :
    row (s.erase i) U a + U i a = row s U a :=
  sum_erase_add _ _ hi

def copied (μ : Measure Ω) (p B : ℝ) (s : Finset I) (U : I → Ω → E) (i : I) (a : Ω) :=
  ∫ t, directional p B (U i t) (row (s.erase i) U a + U i t) ∂μ

lemma copied_le (hp : 2 ≤ p) (hB : 0 < B) (hm : ∀ i, Measurable (U i))
    (hu : ∀ i a, ‖U i a‖ ≤ B) (hc : ∀ i z, ∫ a, ⟪U i a,z⟫ ∂μ = 0)
    (hv : ∑ i ∈ s, ∫ a, ‖U i a‖^2 ∂μ ≤ C^2)
    (hd : ∀ w : E, ∑ i ∈ s, ∫ a, ⟪U i a,w⟫^2 ∂μ ≤ D^2*‖w‖^2) (a : Ω) :
    (∑ i ∈ s, copied μ p B s U i a) ≤
      Real.exp 2 * (5*C^2 + 2*p*D^2) * energy p B (row s U a) ^ ((p-2)/2) := by
  refine le_trans ?_ (weak_variance hp hB hv (hd (row s U a)))
  rw [← sum_meanBound]
  refine sum_le_sum fun i hi => mean_increment hp hB (hm i) (hu i) (hc i) ?_
  rw [← row_erase U hi a, sub_add_cancel_left, norm_neg]
  exact hu i a

omit [MeasurableSpace E] [MeasurableSpace Ω] [BorelSpace E] [SecondCountableTopology E] in
lemma power_identity (hp : 2 ≤ p) (hB : 0 < B) (s : Finset I) (U : I → Ω → E) (a : Ω) :
    energy p B (row s U a) ^ (p/2) =
      (p*B)^2 * energy p B (row s U a) ^ ((p-2)/2) +
        ∑ i ∈ s, directional p B (U i a) (row s U a) := by
  unfold directional
  rw [← sum_mul, ← sum_inner, ← add_mul]
  change _ = ((p*B)^2 + ⟪row s U a,row s U a⟫) * _
  rw [real_inner_self_eq_norm_sq, show p/2 = 1 + (p-2)/2 by ring,
    Real.rpow_add (energy_pos hp hB (row s U a)), Real.rpow_one]
  rfl

/-- The smoothed moment of order p is controlled by the one of order p-2. -/
theorem recurrence (hp : 2 ≤ p) (hB : 0 < B) (hm : ∀ i, Measurable (U i))
    (hu : ∀ i a, ‖U i a‖ ≤ B) (hc : ∀ i z, ∫ a, ⟪U i a,z⟫ ∂μ = 0)
    (hind : iIndepFun U μ) (hv : ∑ i ∈ s, ∫ a, ‖U i a‖^2 ∂μ ≤ C^2)
    (hd : ∀ w : E, ∑ i ∈ s, ∫ a, ⟪U i a,w⟫^2 ∂μ ≤ D^2*‖w‖^2) :
    (∫ a, energy p B (row s U a) ^ (p/2) ∂μ) ≤
      ((p*B)^2 + Real.exp 2 * (5*C^2 + 2*p*D^2)) *
      ∫ a, energy p B (row s U a) ^ ((p-2)/2) ∂μ := by
  let g := fun i a => directional p B (U i a) (row s U a)
  have hr (s : Finset I) (a : Ω) : ‖row s U a‖ ≤ s.card • B := row_bound hu s a
  have hi (i) : Integrable (g i) μ :=
    directional_int hp hB (hm i) (row_measurable hm s) (hu i) (hr s)
  have hz := energy_int (μ := μ) hp hB (row_measurable hm s) (hr s)
    (show 0 ≤ (p-2)/2 by linarith)
  have hcop (i : I) := replace_one hp hB (row_measurable hm (s.erase i)) (hm i)
    (hr _) (hu i) (row_indep hm hind s i)
  have hi' (i : I) : Integrable (copied μ p B s U i) μ := (hcop i).1
  have htotal : (∫ a, ∑ i ∈ s, g i a ∂μ) = ∫ a, ∑ i ∈ s, copied μ p B s U i a ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hi' i)]
    refine sum_congr rfl fun i hmem => ?_
    have he := (hcop i).2
    simp_rw [row_erase U hmem] at he
    exact he
  have hsum := integral_mono (integrable_finsetSum s (fun i _ => hi' i))
    (hz.const_mul _) (copied_le hp hB hm hu hc hv hd)
  rw [integral_const_mul] at hsum
  simp_rw [power_identity hp hB s U]
  rw [integral_add (hz.const_mul _) (integrable_finsetSum s (fun i _ => hi i)),
    integral_const_mul, htotal, add_mul]
  exact add_le_add le_rfl hsum

lemma smooth_solve {f : Ω → ℝ} {c : ℝ} (hp : 2 ≤ p) (hf : ∀ a, 0 ≤ f a) (hc : 0 ≤ c)
    (hi : Integrable (fun a => f a ^ (p/2)) μ)
    (hj : Integrable (fun a => f a ^ ((p-2)/2)) μ)
    (h : (∫ a, f a ^ (p/2) ∂μ) ≤ c * ∫ a, f a ^ ((p-2)/2) ∂μ) :
    (∫ a, f a ^ (p/2) ∂μ) ^ p⁻¹ ≤ Real.sqrt c := by
  have hp0 : 0 < p := by linarith
  let q := (p-2)/p
  have hq : 0 ≤ q := div_nonneg (by linarith) hp0.le
  have hq1 : q ≤ 1 := (div_le_iff₀ hp0).mpr (by linarith)
  have he (a) : (f a ^ (p/2)) ^ q = f a ^ ((p-2)/2) := by
    rw [← Real.rpow_mul (hf a), show p/2*q = (p-2)/2 by unfold q; field_simp]
  have hgi : Integrable ((fun t : ℝ => t^q) ∘ (fun a => f a^(p/2))) μ := by
    simpa only [Function.comp_def, he] using hj
  have hn (a) : 0 ≤ f a ^ (p/2) := Real.rpow_nonneg (hf a) _
  have hlow := (Real.concaveOn_rpow hq hq1).le_map_integral
    (Real.continuous_rpow_const hq).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall hn) hi hgi
  simp only [he] at hlow
  have hrec := h.trans (mul_le_mul_of_nonneg_left hlow hc)
  let v := ∫ a, f a ^ (p/2) ∂μ
  have hv : 0 ≤ v := integral_nonneg hn
  rcases hv.eq_or_lt with h0 | hv
  · change v ^ p⁻¹ ≤ _
    rw [← h0, Real.zero_rpow (inv_ne_zero hp0.ne')]
    exact Real.sqrt_nonneg _
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hv q)
  change (v ^ p⁻¹)^2 * v ^ q ≤ c * v ^ q
  rw [← Real.rpow_two, ← Real.rpow_mul hv.le, ← Real.rpow_add hv,
    show p⁻¹ * 2 + q = 1 by unfold q; field_simp; ring, Real.rpow_one]
  exact hrec

/-- B bounds the summand norms, C² bounds the total second moment, and
D² bounds the total variance in each unit direction. -/
theorem moment (hp : 2 ≤ p) (hB : 0 ≤ B) (hm : ∀ i, Measurable (U i))
    (hu : ∀ i a, ‖U i a‖ ≤ B) (hc : ∀ i z, ∫ a, ⟪U i a,z⟫ ∂μ = 0)
    (hind : iIndepFun U μ) (hv : ∑ i ∈ s, ∫ a, ‖U i a‖^2 ∂μ ≤ C^2)
    (hd : ∀ w : E, ∑ i ∈ s, ∫ a, ⟪U i a,w⟫^2 ∂μ ≤ D^2*‖w‖^2) :
    (∫ a, ‖∑ i ∈ s, U i a‖ ^ p ∂μ) ^ p⁻¹ ≤
      Real.sqrt ((p*B)^2 + Real.exp 2 * (5*C^2 + 2*p*D^2)) := by
  have hp0 : 0 < p := by linarith
  rcases hB.eq_or_lt with h0 | hB
  · have hz (i : I) (a : Ω) : U i a = 0 :=
      norm_le_zero_iff.mp ((hu i a).trans_eq h0.symm)
    simp only [hz, sum_const_zero, norm_zero, Real.zero_rpow hp0.ne', integral_zero,
      Real.zero_rpow (inv_ne_zero hp0.ne')]
    exact Real.sqrt_nonneg _
  have hr (a : Ω) : ‖row s U a‖ ≤ s.card • B := row_bound hu s a
  have hm' := row_measurable hm s
  have hi := energy_int (μ := μ) hp hB hm' hr (show 0 ≤ p/2 by linarith)
  have hj := energy_int (μ := μ) hp hB hm' hr (show 0 ≤ (p-2)/2 by linarith)
  have hf (a : Ω) : 0 ≤ energy p B (row s U a) := (energy_pos hp hB _).le
  have hb := smooth_solve hp hf (by positivity) hi hj (recurrence hp hB hm hu hc hind hv hd)
  have hle (a : Ω) : ‖row s U a‖ ^ p ≤ energy p B (row s U a) ^ (p/2) := by
    calc
      _ = (‖row s U a‖ ^ (2:ℝ)) ^ (p/2) := by
        rw [← Real.rpow_mul (norm_nonneg _), show 2*(p/2) = p by ring]
      _ ≤ _ := by
        rw [Real.rpow_two]
        exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _)) (by linarith)
  have hn (a) : 0 ≤ ‖row s U a‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have hk : Integrable (fun a => ‖row s U a‖ ^ p) μ := by
    refine hi.mono' (hm'.norm.pow_const p).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (hn a)]
    exact hle a
  exact (Real.rpow_le_rpow (integral_nonneg hn) (integral_mono hk hi hle)
    (inv_nonneg.mpr hp0.le)).trans hb

end SomeBounds.Decoupling.HilbertStep
