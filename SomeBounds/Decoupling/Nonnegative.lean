module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A positive sum controlled by its mean and its largest term

Remove one variable before taking the expectation of its product with
the remaining sum to the power p - 1. The largest variable pays for
outcomes on which removing one term would change that power too much.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms

variable {p : ℝ} {I Ω : Type*}

lemma drop_bound {s y : ℝ} (hp : 1 < p) (hy : 0 ≤ y) (h : p*y ≤ s) :
    s^(p-1) ≤ Real.exp 1 * (s-y)^(p-1) := by
  have hq : 0 < p-1 := sub_pos.mpr hp
  have hsy : 0 ≤ s-y := by nlinarith
  have h1 : y ≤ (p-1)⁻¹ * (s-y) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hq]
    nlinarith
  have h2 : s ≤ Real.exp ((p-1)⁻¹) * (s-y) := by
    have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((p-1)⁻¹)) hsy
    linarith
  have h3 := Real.rpow_le_rpow (show 0 ≤ s by linarith) h2 hq.le
  rwa [Real.mul_rpow (Real.exp_pos _).le hsy, ← Real.exp_mul, inv_mul_cancel₀ hq.ne'] at h3

lemma split_power {s : Finset I} (hs : s.Nonempty) (hp : 1 < p)
    (Y : I → ℝ) (hy : ∀ i ∈ s, 0 ≤ Y i) :
    (∑ i ∈ s, Y i)^p ≤ (p * s.sup' hs Y)^p +
      Real.exp 1 * ∑ i ∈ s, Y i * (∑ j ∈ s.erase i, Y j)^(p-1) := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 ≤ ∑ i ∈ s, Y i := sum_nonneg hy
  have hm : 0 ≤ s.sup' hs Y := (hy _ hs.choose_spec).trans (le_sup' Y hs.choose_spec)
  have he (i : I) : 0 ≤ ∑ j ∈ s.erase i, Y j :=
    sum_nonneg fun j hj => hy _ (mem_of_mem_erase hj)
  by_cases h : (∑ i ∈ s, Y i) ≤ p * s.sup' hs Y
  · exact (Real.rpow_le_rpow hs0 h hp0.le).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le
        (sum_nonneg fun i hi => mul_nonneg (hy i hi) (Real.rpow_nonneg (he i) _))))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hh : (∑ i ∈ s, Y i)^p = (∑ i ∈ s, Y i) * (∑ i ∈ s, Y i)^(p-1) := by
    rw [← Real.rpow_one_add' hs0 (by linarith), show 1+(p-1)=p by ring]
  rw [hh,sum_mul,mul_sum]
  apply sum_le_sum
  intro i hi
  have hd := drop_bound hp (hy _ hi) ((mul_le_mul_of_nonneg_left
    (le_sup' Y hi) hp0.le).trans (le_of_not_ge h))
  have heq : (∑ j ∈ s, Y j) - Y i = ∑ j ∈ s.erase i, Y j :=
    sub_eq_iff_eq_add.mpr (sum_erase_add _ _ hi).symm
  rw [heq] at hd
  exact (mul_le_mul_of_nonneg_left hd (hy _ hi)).trans_eq (mul_left_comm _ _ _)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma int_power [IsFiniteMeasure μ] {F : Ω → ℝ} (hF : ∀ x, 0 ≤ F x) (hp : 0 ≤ p)
    (hi : MemLp F (ENNReal.ofReal p) μ) : Integrable (fun x => F x ^ p) μ := by
  simpa only [Real.norm_of_nonneg (hF _), ENNReal.toReal_ofReal hp] using
    hi.integrable_norm_rpow'

lemma previous_power {F : Ω → ℝ} (hF : ∀ x, 0 ≤ F x) (hp : 1 < p)
    (hi : MemLp F (ENNReal.ofReal p) μ) :
    (∫ x, F x ^ (p-1) ∂μ) ≤ ((∫ x, F x ^ p ∂μ) ^ p⁻¹) ^ (p-1) := by
  have hp0 : 0 < p := by linarith
  let q := p⁻¹ * (p-1)
  have hq : 0 ≤ q := mul_nonneg (by positivity) (by linarith)
  have hq1 : q ≤ 1 := by
    unfold q
    rw [← div_eq_inv_mul, div_le_iff₀ hp0]
    linarith
  have he (x) : (F x ^ p)^q = F x ^ (p-1) := by
    rw [← Real.rpow_mul (hF x)]
    simp only [q, ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul]
  have hgi : Integrable ((fun t : ℝ => t^q) ∘ (fun x => F x^p)) μ := by
    simp only [Function.comp_def, he]
    exact int_power hF (by linarith) (hi.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith)))
  have hn (x) : 0 ≤ F x ^ p := Real.rpow_nonneg (hF x) _
  have h := (Real.concaveOn_rpow hq hq1).le_map_integral
    (Real.continuous_rpow_const hq).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall hn) (int_power hF hp0.le hi) hgi
  simp only [he] at h
  rwa [← Real.rpow_mul (integral_nonneg hn)]

lemma absorb (hp : 1 < p) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^p ≤ b^p + c * a^(p-1)) : a ≤ b+c := by
  by_cases hs : a ≤ b
  · exact hs.trans (le_add_of_nonneg_right hc)
  have hba := lt_of_not_ge hs
  have hpos : 0 < a^(p-1) := Real.rpow_pos_of_pos (hb.trans_lt hba) _
  have he (x : ℝ) (hx : 0 ≤ x) : x^p = x*x^(p-1) := by
    rw [← Real.rpow_one_add' hx (by linarith), show 1+(p-1)=p by ring]
  rw [he a ha, he b hb] at h
  apply le_of_mul_le_mul_right _ hpos
  rw [add_mul]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hb hba.le (by linarith)) hb) le_rfl)

def row (s : Finset I) (Y : I → Ω → ℝ) (x : Ω) := ∑ i ∈ s, Y i x

def peak {s : Finset I} (hs : s.Nonempty) (Y : I → Ω → ℝ) (x : Ω) :=
  s.sup' hs (fun i => Y i x)

variable {Y : I → Ω → ℝ} {s : Finset I}

omit [MeasurableSpace Ω] in
lemma peak_le (hs : s.Nonempty) (hy : ∀ i x, 0 ≤ Y i x) (x : Ω) :
    0 ≤ peak hs Y x ∧ peak hs Y x ≤ row s Y x := by
  refine ⟨(hy hs.choose x).trans (le_sup' (fun j => Y j x) hs.choose_spec), ?_⟩
  exact sup'_le hs _ fun i hi =>
    single_le_sum (f := fun k => Y k x) (fun j _ => hy j x) hi

omit [IsProbabilityMeasure μ] in
lemma peak_lp (hs : s.Nonempty) (hy : ∀ i x, 0 ≤ Y i x) (hm : ∀ i, Measurable (Y i))
    (hi : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ) :
    MemLp (peak hs Y) (ENNReal.ofReal p) μ := by
  have hh : Measurable (peak hs Y) := by
    have heq : peak hs Y = s.sup' hs Y := by
      funext x
      exact (Finset.sup'_apply hs Y x).symm
    rw [heq]
    exact Finset.measurable_sup' hs fun j _ => hm j
  refine (memLp_finsetSum s (fun j _ => hi j)).mono' hh.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (peak_le hs hy x).1]
    exact (peak_le hs hy x).2

omit [IsProbabilityMeasure μ] in
lemma independent_rest (hind : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (s : Finset I) (i : I) (q : ℝ) :
    IndepFun (Y i) (fun x => row (s.erase i) Y x ^ q) μ := by
  have h := (hind.indepFun_finsetSum_of_notMem hm (notMem_erase i s)).symm
  have h' := h.comp measurable_id (measurable_id.pow_const q)
  have heq : row (s.erase i) Y = ∑ j ∈ s.erase i, Y j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [heq]
  exact h'

omit [MeasurableSpace Ω] in
lemma row_nn (hy : ∀ i x, 0 ≤ Y i x) (s : Finset I) (x : Ω) :
    0 ≤ row s Y x := sum_nonneg fun i _ => hy i x

lemma int_rest (hp : 1 < p) (hy : ∀ i x, 0 ≤ Y i x)
    (hi : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ) (s : Finset I) :
    Integrable (fun x => row s Y x ^ (p-1)) μ := by
  refine int_power (row_nn hy s) (by linarith) ?_
  exact (memLp_finsetSum s (fun i _ => hi i)).mono_exponent
    (ENNReal.ofReal_le_ofReal (by linarith))

lemma products (hp : 1 < p) (hy : ∀ i x, 0 ≤ Y i x) (hm : ∀ i, Measurable (Y i))
    (hi : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ) (hind : iIndepFun Y μ)
    (s : Finset I) :
    (∫ x, ∑ i ∈ s, Y i x * row (s.erase i) Y x ^ (p-1) ∂μ) ≤
      (∫ x, row s Y x ∂μ) * ((∫ x, row s Y x ^ p ∂μ) ^ p⁻¹) ^ (p-1) := by
  have iyi (i) := (hi i).integrable (ENNReal.one_le_ofReal.mpr hp.le)
  have hrest := int_rest hp hy hi
  rw [integral_finsetSum _ (f := fun i x => Y i x * row (s.erase i) Y x ^ (p-1))
    (fun i _ => (independent_rest hind hm s i (p-1)).integrable_mul
      (iyi i) (hrest (s.erase i)))]
  have he : (∫ x, row s Y x ∂μ) = ∑ i ∈ s, ∫ x, Y i x ∂μ :=
    integral_finsetSum _ (fun i _ => iyi i)
  rw [he, sum_mul]
  apply sum_le_sum
  intro i _
  rw [(independent_rest hind hm s i (p-1)).integral_fun_mul_eq_mul_integral
    (iyi i).aestronglyMeasurable (hrest _).aestronglyMeasurable]
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg (hy i))
  refine le_trans ?_ (previous_power (row_nn hy s) hp (memLp_finsetSum s (fun j _ => hi j)))
  refine integral_mono (hrest _) (hrest s) fun x => ?_
  exact Real.rpow_le_rpow (row_nn hy _ x)
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => hy j x) (by linarith)

/-- A row of independent nonnegative variables can have different laws.
The largest summand enters with coefficient p. The mean enters with coefficient e. -/
theorem positive_row (hs : s.Nonempty) (hp : 1 < p) (hy : ∀ i x, 0 ≤ Y i x)
    (hm : ∀ i, Measurable (Y i)) (hi : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ)
    (hind : iIndepFun Y μ) :
    (∫ x, row s Y x ^ p ∂μ) ^ p⁻¹ ≤
      p * (∫ x, peak hs Y x ^ p ∂μ) ^ p⁻¹ + Real.exp 1 * (∫ x, row s Y x ∂μ) := by
  have hp0 : 0 < p := by linarith
  have hn (x) := (peak_le hs hy x).1
  have ha : 0 ≤ ∫ x, row s Y x ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (row_nn hy s x) p
  have hb : 0 ≤ ∫ x, peak hs Y x ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hn x) p
  have hc : 0 ≤ ∫ x, row s Y x ∂μ := integral_nonneg (row_nn hy s)
  have hsint := int_power (row_nn hy s) hp0.le (memLp_finsetSum s (fun j _ => hi j))
  have hmInt := int_power hn hp0.le (peak_lp hs hy hm hi)
  let term := fun i x => Y i x * row (s.erase i) Y x ^ (p-1)
  have ht (i) : Integrable (term i) μ :=
    (independent_rest hind hm s i (p-1)).integrable_mul
      ((hi i).integrable (ENNReal.one_le_ofReal.mpr hp.le)) (int_rest hp hy hi _)
  have htInt := integrable_finsetSum s (fun i _ => ht i)
  have hle : (∫ x, row s Y x ^ p ∂μ) ≤
      ∫ x, p^p * (peak hs Y x)^p + Real.exp 1 * (∑ i ∈ s, term i x) ∂μ := by
    refine integral_mono hsint ((hmInt.const_mul _).add (htInt.const_mul _)) fun x => ?_
    rw [← Real.mul_rpow hp0.le (hn x)]
    exact split_power hs hp (fun i => Y i x) (fun j _ => hy j x)
  rw [integral_add (hmInt.const_mul _) (htInt.const_mul _), integral_const_mul,
    integral_const_mul] at hle
  apply absorb hp (by positivity) (by positivity) (by positivity)
  rw [Real.rpow_inv_rpow ha hp0.ne', Real.mul_rpow hp0.le (by positivity),
    Real.rpow_inv_rpow hb hp0.ne', mul_assoc (Real.exp 1)]
  exact hle.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (products hp hy hm hi hind s) (Real.exp_pos _).le))

omit [IsProbabilityMeasure μ] in
lemma peak_power (hs : s.Nonempty) (hp : 0 ≤ p) (hy : ∀ i x, 0 ≤ Y i x)
    (hm : ∀ i, Measurable (Y i)) (hi : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ)
    [IsFiniteMeasure μ] :
    (∫ x, peak hs Y x ^ p ∂μ) ≤ ∑ i ∈ s, ∫ x, Y i x ^ p ∂μ := by
  have hh (i) := int_power (hy i) hp (hi i)
  rw [← integral_finsetSum _ (fun i _ => hh i)]
  refine integral_mono (int_power (fun x => (peak_le hs hy x).1) hp (peak_lp hs hy hm hi))
    (integrable_finsetSum _ (fun i _ => hh i)) fun x => ?_
  obtain ⟨i,hi',he⟩ := exists_mem_eq_sup' hs (fun j => Y j x)
  rw [peak,he]
  exact single_le_sum (f := fun j => Y j x ^ p) (fun j _ => Real.rpow_nonneg (hy j x) _) hi'

lemma power_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + Real.exp 1 * b)^p ≤ (2*Real.exp 1)^p * (a^p+b^p) := by
  have hc : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  refine (Real.rpow_le_rpow (show 0 ≤ a + Real.exp 1 * b by positivity)
    (show a + Real.exp 1 * b ≤ 2*Real.exp 1 * max a b from ?_) hp.le).trans ?_
  · have h1 := mul_le_mul hc (le_max_left a b) ha (Real.exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_left (le_max_right a b) (Real.exp_pos 1).le
    linarith
  · rw [Real.mul_rpow (by positivity) (le_max_of_le_left ha)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total a b with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)

/-- This form can be iterated over independent rows. -/
theorem row_powers (hs : s.Nonempty) (hp : 1 < p) (hy : ∀ i x, 0 ≤ Y i x)
    (hm : ∀ i, Measurable (Y i)) (hi : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ)
    (hind : iIndepFun Y μ) :
    (∫ x, row s Y x ^ p ∂μ) ≤ (2*Real.exp 1)^p *
      ((∫ x, row s Y x ∂μ)^p + p^p * ∑ i ∈ s, ∫ x, Y i x ^ p ∂μ) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 ≤ ∫ x, row s Y x ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (row_nn hy s x) p
  have hb : 0 ≤ ∫ x, peak hs Y x ^ p ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (peak_le hs hy x).1 p
  have hc : 0 ≤ ∫ x, row s Y x ∂μ := integral_nonneg (row_nn hy s)
  have h := Real.rpow_le_rpow (by positivity) (positive_row hs hp hy hm hi hind) hp0.le
  rw [Real.rpow_inv_rpow ha hp0.ne'] at h
  refine (h.trans (power_pair (by positivity) hc hp0)).trans ?_
  rw [Real.mul_rpow hp0.le (by positivity), Real.rpow_inv_rpow hb hp0.ne']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (peak_power hs hp0.le hy hm hi)
    (by positivity))

variable {F : Ω → ℝ} {t r : ℝ}

/-- Separate the expectation below a threshold and apply Hölder above it. -/
lemma cut_mean (hp : 1 < p) (ht : 0 ≤ t) (hf : ∀ x, 0 ≤ F x) (hm : Measurable F)
    (hi : MemLp F (ENNReal.ofReal p) μ) :
    (∫ x, F x ∂μ) ≤ t + (∫ x, F x ^ p ∂μ) ^ p⁻¹ * (μ.real {x | t < F x})^(1-p⁻¹) := by
  let B := {x | t < F x}
  have hb : MeasurableSet B := measurableSet_lt measurable_const hm
  let g : Ω → ℝ := B.indicator 1
  let q := Real.conjExponent p
  have hq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hqn : q ≠ 0 := hq.symm.pos.ne'
  have hg : MemLp g (ENNReal.ofReal q) μ :=
    memLp_indicator_const _ hb.nullMeasurableSet _ (Or.inr (measure_ne_top _ _))
  have h0 (x) : 0 ≤ g x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hgq (x) : g x ^ q = g x := by
    by_cases hx : x ∈ B
    · simp [g, hx]
    · simp [g, hx, Real.zero_rpow hqn]
  have h1 : (∫ x, g x ∂μ) = μ.real B := integral_indicator_one hb
  have h2 : q⁻¹ = 1-p⁻¹ := by linarith [hq.inv_add_inv_eq_one]
  have hu := integral_mul_le_Lp_mul_Lq_of_nonneg hq (Filter.Eventually.of_forall hf)
    (Filter.Eventually.of_forall h0) hi hg
  simp only [one_div,hgq,h1,h2] at hu
  have hh := hi.integrable (ENNReal.one_le_ofReal.mpr hp.le)
  have heq : (fun x => F x * g x) = B.indicator F := by
    funext x
    by_cases hx : x ∈ B <;> simp [g,hx]
  have hprod : Integrable (fun x => F x * g x) μ := heq.symm ▸ hh.indicator hb
  have hstep : (∫ x, F x ∂μ) ≤ ∫ x, t + F x * g x ∂μ := by
    refine integral_mono hh ((integrable_const _).add hprod) fun x => ?_
    by_cases hx : x ∈ B
    · simpa only [g,Set.indicator_of_mem hx, Pi.one_apply, mul_one] using
        (le_add_of_nonneg_left ht : F x ≤ t + F x)
    · have hxt : F x ≤ t := le_of_not_gt hx
      simpa [g, hx] using hxt
  rw [integral_add (integrable_const _) hprod, integral_const, probReal_univ, one_smul] at hstep
  exact hstep.trans (add_le_add le_rfl hu)

/-- A threshold whose upper tail is sufficiently small can replace the mean. -/
theorem positive_threshold (hs : s.Nonempty) (hp : 1 < p) (hy : ∀ i x, 0 ≤ Y i x)
    (hm : ∀ i, Measurable (Y i)) (hi : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ)
    (hind : iIndepFun Y μ) (ht : 0 ≤ t)
    (hsmall : Real.exp 1 * (μ.real {x | t < row s Y x})^(1-p⁻¹) ≤ 1/2) :
    (∫ x, row s Y x ^ p ∂μ) ^ p⁻¹ ≤
      2 * (p * (∫ x, peak hs Y x ^ p ∂μ) ^ p⁻¹ + Real.exp 1 * t) := by
  have hcut := cut_mean hp ht (row_nn hy s) (Finset.measurable_fun_sum s (fun i _ => hm i))
    (memLp_finsetSum s (fun i _ => hi i))
  have hn : 0 ≤ ∫ x, row s Y x ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (row_nn hy s x) _
  have hh := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hn p⁻¹)
  linarith only [hh, positive_row hs hp hy hm hi hind, mul_le_mul_of_nonneg_left hcut (Real.exp_pos 1).le]

/-- This permits both r = 1 for positive kernels and r = 2 for centered kernels.
For a signed sum use its absolute value as F. -/
theorem cut_moment (hp : r < p) (hr : 1 ≤ r) (ht : 0 ≤ t) (hf : ∀ x, 0 ≤ F x)
    (hm : Measurable F) (hi : MemLp F (ENNReal.ofReal p) μ) :
    (∫ x, F x ^ r ∂μ) ^ r⁻¹ ≤ t +
      (∫ x, F x ^ p ∂μ) ^ p⁻¹ * (μ.real {x | t < F x})^(r⁻¹-p⁻¹) := by
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := hr0.trans hp
  have hq : 1 < p/r := (one_lt_div hr0).mpr hp
  have hq0 : 0 < p/r := by positivity
  have hF (x) : 0 ≤ F x ^ r := Real.rpow_nonneg (hf x) _
  have he (x) : (F x ^ r)^(p/r) = F x ^ p := by
    rw [← Real.rpow_mul (hf x), mul_div_cancel₀ _ hr0.ne']
  have hfq : MemLp (fun x => F x ^ r) (ENNReal.ofReal (p/r)) μ := by
    refine (integrable_norm_rpow_iff (hm.pow_const r).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top).mp ?_
    simpa only [Real.norm_of_nonneg (hF _), ENNReal.toReal_ofReal hq0.le, he] using
      int_power hf hp0.le hi
  have h := cut_mean hq (Real.rpow_nonneg ht r) hF (hm.pow_const r) hfq
  have heq : {x | t^r < F x ^ r} = {x | t < F x} := by
    ext x
    exact Real.rpow_lt_rpow_iff ht (hf x) hr0
  simp only [he, heq] at h
  have hn : 0 ≤ ∫ x, F x ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hf x) p
  have hz : 0 ≤ ∫ x, F x ^ r ∂μ := integral_nonneg hF
  have hu := Real.rpow_le_rpow hz h (inv_nonneg.mpr hr0.le)
  refine (hu.trans (Real.rpow_add_le_add_rpow (by positivity)
    (mul_nonneg (by positivity) (Real.rpow_nonneg measureReal_nonneg _))
    (by positivity) (inv_le_one_of_one_le₀ hr))).trans_eq ?_
  have h1 : (p/r)⁻¹ * r⁻¹ = p⁻¹ := by
    rw [inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hr0.ne', one_mul]
  have h2 : (1-(p/r)⁻¹)*r⁻¹ = r⁻¹-p⁻¹ := by rw [sub_mul, one_mul, h1]
  rw [Real.rpow_rpow_inv ht hr0.ne', Real.mul_rpow (by positivity)
    (Real.rpow_nonneg measureReal_nonneg _), ← Real.rpow_mul hn,
    ← Real.rpow_mul measureReal_nonneg, h1, h2]

/-- A strict upper tail at the threshold includes no atom at that threshold. -/
def quantile (μ : Measure Ω) (F : Ω → ℝ) (α : ℝ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ μ.real {x | u < F x} ≤ α}

variable {α : ℝ}

omit [IsProbabilityMeasure μ] in
theorem quantile_bounds [IsFiniteMeasure μ] (hp : 0 < p) (hα : 0 < α)
    (hf : ∀ x, 0 ≤ F x) (hi : MemLp F (ENNReal.ofReal p) μ) :
    0 ≤ quantile μ F α ∧ μ.real {x | quantile μ F α < F x} ≤ α ∧
    α^p⁻¹ * quantile μ F α ≤ (∫ x, F x ^ p ∂μ) ^ p⁻¹ := by
  let A := {u : ℝ | 0 ≤ u ∧ μ.real {x | u < F x} ≤ α}
  let M := ∫ x, F x ^ p ∂μ
  have hm : 0 ≤ M := integral_nonneg fun x => Real.rpow_nonneg (hf x) p
  have hαp : 0 < α^p⁻¹ := Real.rpow_pos_of_pos hα _
  let z := M^p⁻¹ / α^p⁻¹
  have hz : 0 ≤ z := by unfold z; positivity
  have high (u : ℝ) (hu : z < u) : u ∈ A := by
    have hpos := hz.trans_lt hu
    refine ⟨hpos.le, ?_⟩
    have h : M^p⁻¹ ≤ u * α^p⁻¹ := (div_lt_iff₀ hαp).mp hu |>.le
    have hpow := Real.rpow_le_rpow (by positivity) h hp.le
    rw [Real.rpow_inv_rpow hm hp.ne', Real.mul_rpow hpos.le hαp.le,
      Real.rpow_inv_rpow hα.le hp.ne'] at hpow
    have hs : {x | u < F x} ⊆ {x | u^p ≤ F x ^ p} :=
      fun x hx => Real.rpow_le_rpow hpos.le (le_of_lt hx) hp.le
    refine (measureReal_mono (μ := μ) hs (measure_ne_top _ _)).trans ?_
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hpos p)
    exact (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hf x) p)
      (int_power hf hp.le hi) (u^p)).trans hpow
  have ha : A.Nonempty := ⟨z+1,high _ (by linarith)⟩
  have hb : BddBelow A := ⟨0,fun _ hu => hu.1⟩
  change 0 ≤ sInf A ∧ μ.real {x | sInf A < F x} ≤ α ∧ α^p⁻¹ * sInf A ≤ M^p⁻¹
  refine ⟨le_csInf ha (fun _ hu => hu.1), ?_, ?_⟩
  · obtain ⟨u,hu,ht,hmem⟩ := exists_seq_tendsto_sInf ha hb
    let E := fun n => {x | u n < F x}
    have hmono : Monotone E := fun _ _ h _ h' => lt_of_le_of_lt (hu h) h'
    apply ENNReal.toReal_le_of_le_ofReal hα.le
    have hs : {x | sInf A < F x} ⊆ ⋃ n, E n := by
      intro x hx
      obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hx)).exists
      exact Set.mem_iUnion.mpr ⟨n,hn⟩
    refine (measure_mono hs).trans ?_
    rw [hmono.measure_iUnion]
    exact iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hα.le).mpr
      (hmem n).2
  · rw [mul_comm, ← le_div_iff₀ hαp]
    by_contra! h
    obtain ⟨u,hu,hb'⟩ := exists_between h
    exact (not_le.mpr hb') (csInf_le hb (high u hu))

/-- Replace the lowest moment in a maximum by a quantile. The cost of the
other terms is unchanged. The input A can stand for all the nonempty subsets. -/
theorem replace_lowest (hp : r < p) (hr : 1 ≤ r) (hf : ∀ x, 0 ≤ F x)
    (hm : Measurable F) (hi : MemLp F (ENNReal.ofReal p) μ)
    {A C : ℝ} (hc : 0 ≤ C) (hα : 0 < α) (hsmall : C*α^(r⁻¹-p⁻¹) ≤ 1/2)
    (h : (∫ x, F x ^ p ∂μ)^p⁻¹ ≤ max (C*(∫ x, F x ^ r ∂μ)^r⁻¹) A) :
    α^p⁻¹ * quantile μ F α ≤ (∫ x, F x ^ p ∂μ)^p⁻¹ ∧
    (∫ x, F x ^ p ∂μ)^p⁻¹ ≤ max (2*C*quantile μ F α) A := by
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := hr0.trans hp
  obtain ⟨ht,hq,hl⟩ := quantile_bounds hp0 hα hf hi
  refine ⟨hl, ?_⟩
  rcases le_max_iff.mp h with h|h
  · apply le_max_of_le_left
    have hlp : 0 ≤ ∫ x, F x ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hf x) _
    have he : 0 ≤ r⁻¹ - p⁻¹ := sub_nonneg.mpr (by
      simpa only [one_div] using one_div_le_one_div_of_le hr0 hp.le)
    have hu := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg hq he) hc).trans hsmall
    have h1 := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hlp p⁻¹)
    have h2 := mul_le_mul_of_nonneg_left (cut_moment hp hr ht hf hm hi) hc
    linarith only [h,h1,h2]
  · exact le_max_of_le_right h

lemma tail_level {C : ℝ} (hp : r < p) (hr : 0 < r) (hc : 0 < C) :
    0 < (2*C)^(-(r⁻¹-p⁻¹)⁻¹) ∧
      C * ((2*C)^(-(r⁻¹-p⁻¹)⁻¹))^(r⁻¹-p⁻¹) = 1/2 := by
  have h : 0 < r⁻¹-p⁻¹ := sub_pos.mpr (by simpa only [one_div] using one_div_lt_one_div_of_lt hr hp)
  refine ⟨by positivity, ?_⟩
  rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ h.ne', Real.rpow_neg_one,
    ← div_eq_mul_inv, div_eq_iff (by positivity)]
  ring

/-- A two-sided quantile and largest-summand estimate for arbitrary
independent nonnegative summands. -/
theorem positive_quantile (hs : s.Nonempty) (hp : 1 < p) (hy : ∀ i x, 0 ≤ Y i x)
    (hm : ∀ i, Measurable (Y i)) (hi : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ)
    (hind : iIndepFun Y μ) (hα : 0 < α) (hsmall : Real.exp 1 * α^(1-p⁻¹) ≤ 1/2) :
    max (α^p⁻¹ * quantile μ (row s Y) α) ((∫ x, peak hs Y x ^ p ∂μ)^p⁻¹) ≤
        (∫ x, row s Y x ^ p ∂μ) ^ p⁻¹ ∧
    (∫ x, row s Y x ^ p ∂μ) ^ p⁻¹ ≤ 2 * (p * (∫ x, peak hs Y x ^ p ∂μ) ^ p⁻¹ +
      Real.exp 1 * quantile μ (row s Y) α) := by
  have hp0 : 0 < p := by linarith
  have hiS : MemLp (row s Y) (ENNReal.ofReal p) μ := memLp_finsetSum s (fun i _ => hi i)
  obtain ⟨ht,hq,hl⟩ := quantile_bounds hp0 hα (row_nn hy s) hiS
  refine ⟨max_le hl ?_, positive_threshold hs hp hy hm hi hind ht ?_⟩
  · have hn (x) := (peak_le hs hy x).1
    have hlp : 0 ≤ ∫ x, peak hs Y x ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hn x) p
    apply Real.rpow_le_rpow hlp _ (by positivity)
    exact integral_mono (int_power hn hp0.le (peak_lp hs hy hm hi))
      (int_power (row_nn hy s) hp0.le hiS)
      (fun x => Real.rpow_le_rpow (hn x) (peak_le hs hy x).2 hp0.le)
  · have he : 0 ≤ 1-p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le)
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg hq he)
      (Real.exp_pos 1).le).trans hsmall

end SomeBounds.Decoupling.LargeTerms
