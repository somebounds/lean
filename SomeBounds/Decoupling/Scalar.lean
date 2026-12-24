module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Independent centered scalar sums

For any real p ≥ 2 the standard deviation enters with coefficient 2√p
and the sum of the p-th moments, after taking the p-th root, with
coefficient 2p. Apply the increment bound to a subsum maximizing the
p-th moment so that every sum with one variable removed has smaller or
equal p-th moment.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Scalar

variable {p x y z w : ℝ}

def score (p x : ℝ) := x * |x| ^ (p-2)

lemma score_odd (p x : ℝ) : score p (-x) = -score p x := by
  simp [score]

lemma score_nonneg (hp : 2 ≤ p) (hx : 0 ≤ x) : score p x = x ^ (p-1) := by
  unfold score
  rw [abs_of_nonneg hx, ← Real.rpow_one_add' hx (by linarith), show 1+(p-2)=p-1 by ring]

lemma score_positive (hp : 2 ≤ p) (hy : 0 ≤ y) (hxy : y ≤ x) (hw : x ≤ w) :
    score p x - score p y ≤ (p-1) * (x-y) * w ^ (p-2) := by
  rcases hxy.eq_or_lt with e | hxy
  · simp [e]
  rw [score_nonneg hp (hy.trans hxy.le), score_nonneg hp hy]
  have hd (t : ℝ) (ht : t ∈ Set.Ioo y x) :
      HasDerivAt (fun u : ℝ => u^(p-1)) ((p-1)*t^(p-2)) t := by
    have ht0 := hy.trans_lt ht.1
    simpa only [show p-1-1 = p-2 by ring] using
      Real.hasDerivAt_rpow_const (p := p-1) (Or.inl ht0.ne')
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope _ _ hxy
    (Real.continuous_rpow_const (show 0 ≤ p-1 by linarith)).continuousOn hd
  rw [← (eq_div_iff (sub_pos.mpr hxy).ne').mp he]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hy.trans hc.1.le) (hc.2.le.trans hw) (by linarith))
    (mul_nonneg (by linarith) (sub_nonneg.mpr hxy.le))

lemma score_upper (hp : 2 ≤ p) (hxy : y ≤ x) (hx : |x| ≤ w) (hy : |y| ≤ w) :
    score p x - score p y ≤ (p-1) * (x-y) * w ^ (p-2) := by
  rcases le_total 0 y with hy' | hy'
  · exact score_positive hp hy' hxy ((le_abs_self _).trans hx)
  rcases le_total x 0 with hx' | hx'
  · have h := score_positive hp (neg_nonneg.mpr hx') (neg_le_neg hxy)
      ((neg_le_abs y).trans hy)
    rw [score_odd, score_odd, neg_sub_neg, neg_sub_neg] at h
    exact h
  have h1 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg x) hx (show 0 ≤ p-2 by linarith)) hx'
  have h2 := mul_le_mul_of_nonpos_left
    (Real.rpow_le_rpow (abs_nonneg y) hy (show 0 ≤ p-2 by linarith)) hy'
  unfold score
  refine (sub_le_sub h1 h2).trans ?_
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (sub_nonneg.mpr hxy) (by linarith))
    (Real.rpow_nonneg ((abs_nonneg x).trans hx) _)

lemma score_step (hp : 2 ≤ p) (y z : ℝ) :
    z * (score p (y+z) - score p y) ≤ p * z^2 * (|y| + |z|) ^ (p-2) := by
  have h1 := abs_add_le y z
  have h2 : |y| ≤ |y| + |z| := le_add_of_nonneg_right (abs_nonneg _)
  have h3 : 0 ≤ z^2 * (|y|+|z|) ^ (p-2) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ((abs_nonneg _).trans h2) _)
  rcases le_total 0 z with hz | hz
  · have h := mul_le_mul_of_nonneg_left (score_upper hp (le_add_of_nonneg_right hz) h1 h2) hz
    linarith only [h, h3]
  · have h := mul_le_mul_of_nonpos_left (score_upper hp (add_le_of_nonpos_right hz) h2 h1) hz
    linarith only [h, h3]

lemma split_sq (hp : 2 ≤ p) (hx : 0 ≤ x) : x ^ p = x^2 * x^(p-2) := by
  rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hx (by norm_num) (by linarith),
    show 2+(p-2)=p by ring]

lemma small_step (hp : 2 ≤ p) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : p*z ≤ y) :
    (y+z) ^ (p-2) ≤ Real.exp 1 * y ^ (p-2) := by
  have hp0 : 0 < p := by linarith
  have h1 : z ≤ p⁻¹ * y := by
    rw [← div_eq_inv_mul, le_div_iff₀ hp0]
    linarith
  have h2 : y+z ≤ Real.exp p⁻¹ * y := by
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp p⁻¹) hy]
  have h3 := Real.rpow_le_rpow (add_nonneg hy hz) h2 (show 0 ≤ p-2 by linarith)
  rw [Real.mul_rpow (Real.exp_pos _).le hy, ← Real.exp_mul] at h3
  apply h3.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hy _)
  rw [Real.exp_le_exp, ← div_eq_inv_mul, div_le_iff₀ hp0]
  linarith

lemma large_step (hp : 2 ≤ p) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : y ≤ p*z) :
    p * z^2 * (y+z) ^ (p-2) ≤ (2*p)^p * z^p := by
  have hp0 : 0 ≤ p := by linarith
  have hp2 : 0 ≤ 2*p := by linarith
  have ha : p * z^2 ≤ (2*p*z)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hb : y+z ≤ 2*p*z := by nlinarith
  rw [← Real.mul_rpow hp2 hz, split_sq hp (mul_nonneg hp2 hz)]
  exact mul_le_mul ha (Real.rpow_le_rpow (add_nonneg hy hz) hb (by linarith))
    (Real.rpow_nonneg (add_nonneg hy hz) _) (sq_nonneg _)

/-- The summand z is independent of y. After taking expectations, its
product with score p y vanishes and the other product factors. -/
lemma increment (hp : 2 ≤ p) (y z : ℝ) :
    z * score p (y+z) ≤ z * score p y +
      (Real.exp 1 * p * (z^2 * |y|^(p-2)) + (2*p)^p * |z|^p) := by
  have h0 : 0 ≤ p := by linarith
  have hs := score_step hp y z
  have hn : 0 ≤ 2*p := by linarith
  rcases le_total (p*|z|) |y| with h | h
  · have h1 := mul_le_mul_of_nonneg_left (small_step hp (abs_nonneg _) (abs_nonneg _) h)
      (mul_nonneg h0 (sq_nonneg z))
    have h2 := mul_nonneg (Real.rpow_nonneg hn p) (Real.rpow_nonneg (abs_nonneg z) p)
    linarith only [hs, h1, h2]
  · have h1 := large_step hp (abs_nonneg _) (abs_nonneg _) h
    rw [sq_abs] at h1
    have h2 := mul_nonneg (mul_nonneg (Real.exp_pos 1).le h0)
      (mul_nonneg (sq_nonneg z) (Real.rpow_nonneg (abs_nonneg y) (p-2)))
    linarith only [hs, h1, h2]

lemma score_power (hp : 2 ≤ p) (x : ℝ) : |x| ^ p = x * score p x := by
  rw [split_sq hp (abs_nonneg x), sq_abs]
  unfold score
  ring

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F G : Ω → ℝ} {V : I → Ω → ℝ} {s : Finset I}

lemma abs_power_int (hi : MemLp F (ENNReal.ofReal p) μ) {q : ℝ} (hq : 0 ≤ q) (h : q ≤ p) :
    Integrable (fun x => |F x| ^ q) μ := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq] using
    (hi.mono_exponent (ENNReal.ofReal_le_ofReal h)).integrable_norm_rpow'

lemma sq_int (hp : 2 ≤ p) (hi : MemLp F (ENNReal.ofReal p) μ) :
    Integrable (fun x => F x ^ 2) μ := by
  simpa only [Real.rpow_two, sq_abs] using abs_power_int hi (by norm_num) hp

lemma score_int (hp : 2 ≤ p) (hi : MemLp F (ENNReal.ofReal p) μ) :
    Integrable (fun x => score p (F x)) μ := by
  have hcont : Continuous (score p) :=
    continuous_id.mul ((Real.continuous_rpow_const (show 0 ≤ p-2 by linarith)).comp
      continuous_abs)
  refine (abs_power_int hi (show 0 ≤ p-1 by linarith) (by linarith)).mono'
    (hcont.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [score, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (F x)) (p-2))]
  rw [← Real.rpow_one_add' (abs_nonneg (F x)) (by linarith), show 1+(p-2)=p-1 by ring]

lemma two_lower (hp : 2 ≤ p) (hi : MemLp F (ENNReal.ofReal p) μ) :
    (∫ x, |F x| ^ (p-2) ∂μ) ≤ ((∫ x, |F x| ^ p ∂μ) ^ p⁻¹) ^ (p-2) := by
  have hp0 : 0 < p := by linarith
  let q := p⁻¹ * (p-2)
  have hq : 0 ≤ q := mul_nonneg (by positivity) (by linarith)
  have hq1 : q ≤ 1 := by
    unfold q
    rw [← div_eq_inv_mul, div_le_iff₀ hp0]
    linarith
  have he (x) : (|F x| ^ p)^q = |F x| ^ (p-2) := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    simp only [q, ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul]
  have hgi : Integrable ((fun t : ℝ => t^q) ∘ (fun x => |F x|^p)) μ := by
    simp only [Function.comp_def, he]
    exact abs_power_int hi (by linarith) (by linarith)
  have hn (x) : 0 ≤ |F x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  have h := (Real.concaveOn_rpow hq hq1).le_map_integral
    (Real.continuous_rpow_const hq).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall hn) (abs_power_int hi hp0.le le_rfl) hgi
  simp only [he] at h
  rwa [← Real.rpow_mul (integral_nonneg hn)]

def incrementBound (p y z : ℝ) := z * score p y +
  (Real.exp 1 * p * (z^2 * |y|^(p-2)) + (2*p)^p * |z|^p)

lemma mean_incrementBound (hp : 2 ≤ p) (hi : MemLp F (ENNReal.ofReal p) μ)
    (hj : MemLp G (ENNReal.ofReal p) μ) (hind : IndepFun F G μ) (hc : ∫ x, F x ∂μ = 0) :
    Integrable (fun x => incrementBound p (G x) (F x)) μ ∧
    (∫ x, incrementBound p (G x) (F x) ∂μ) =
      Real.exp 1 * p * ((∫ x, F x^2 ∂μ) * ∫ x, |G x|^(p-2) ∂μ) +
      (2*p)^p * ∫ x, |F x|^p ∂μ := by
  have h0 : 0 ≤ p-2 := by linarith
  have h1 := hi.integrable (ENNReal.one_le_ofReal.mpr (by linarith))
  have h2 := score_int hp hj
  have h3 := sq_int hp hi
  have h4 := abs_power_int hj h0 (by linarith)
  have h5 := abs_power_int hi (show 0 ≤ p by linarith) le_rfl
  have hsc : Measurable (score p) :=
    (continuous_id.mul ((Real.continuous_rpow_const h0).comp continuous_abs)).measurable
  have hind1 : IndepFun F (fun x => score p (G x)) μ := hind.comp measurable_id hsc
  have hind2 : IndepFun (fun x => F x^2) (fun x => |G x|^(p-2)) μ :=
    hind.comp (measurable_id.pow_const (2:ℕ)) (continuous_abs.measurable.pow_const (p-2))
  have hu : Integrable (fun x => F x * score p (G x)) μ := hind1.integrable_mul h1 h2
  have hv : Integrable (fun x => Real.exp 1 * p * (F x^2 * |G x|^(p-2))) μ :=
    (hind2.integrable_mul h3 h4).const_mul (Real.exp 1 * p)
  have hw := h5.const_mul ((2*p)^p)
  have hsum : Integrable (fun x => Real.exp 1 * p * (F x^2 * |G x|^(p-2)) +
      (2*p)^p * |F x|^p) μ := hv.add hw
  refine ⟨hu.add hsum, ?_⟩
  unfold incrementBound
  rw [integral_add hu hsum, integral_add hv hw, integral_const_mul, integral_const_mul,
    hind1.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable,
    hind2.integral_fun_mul_eq_mul_integral h3.aestronglyMeasurable h4.aestronglyMeasurable,
    hc, zero_mul, zero_add]

def row (s : Finset I) (V : I → Ω → ℝ) (x : Ω) := ∑ i ∈ s, V i x

def moment (μ : Measure Ω) (p : ℝ) (F : Ω → ℝ) := ∫ x, |F x| ^ p ∂μ

omit [IsProbabilityMeasure μ] in
lemma moment_nn (μ : Measure Ω) (p : ℝ) (F : Ω → ℝ) : 0 ≤ moment μ p F :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

omit [IsProbabilityMeasure μ] in
lemma row_lp (hi : ∀ i, MemLp (V i) (ENNReal.ofReal p) μ) (s : Finset I) :
    MemLp (row s V) (ENNReal.ofReal p) μ :=
  memLp_finsetSum s (fun i _ => hi i)

omit [IsProbabilityMeasure μ] in
lemma indep_erase (hind : iIndepFun V μ) (hm : ∀ i, Measurable (V i)) (s : Finset I) (i : I) :
    IndepFun (V i) (row (s.erase i) V) μ := by
  have heq : row (s.erase i) V = ∑ j ∈ s.erase i, V j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [heq]
  exact (hind.indepFun_finsetSum_of_notMem hm (notMem_erase i s)).symm

omit [MeasurableSpace Ω] in
lemma row_step (hp : 2 ≤ p) (s : Finset I) (V : I → Ω → ℝ) (x : Ω) :
    |row s V x| ^ p ≤ ∑ i ∈ s, incrementBound p (row (s.erase i) V x) (V i x) := by
  rw [score_power hp, show row s V x = ∑ i ∈ s, V i x from rfl, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_erase_add s (fun j => V j x) hi]
  exact increment hp _ _

/-- The maximizing subsum is needed only through its comparison with
the sums obtained by dropping a single variable. -/
lemma row_moment (hp : 2 ≤ p) (hi : ∀ i, MemLp (V i) (ENNReal.ofReal p) μ)
    (hm : ∀ i, Measurable (V i)) (hind : iIndepFun V μ) (hc : ∀ i, ∫ x, V i x ∂μ = 0)
    (hmax : ∀ i ∈ s, moment μ p (row (s.erase i) V) ≤ moment μ p (row s V)) :
    moment μ p (row s V) ≤
      Real.exp 1 * p * ((∑ i ∈ s, ∫ x, V i x ^ 2 ∂μ) *
        (moment μ p (row s V) ^ p⁻¹) ^ (p-2)) +
      (2*p)^p * ∑ i ∈ s, moment μ p (V i) := by
  have hp0 : 0 < p := by linarith
  have hn (i : I) := mean_incrementBound hp (hi i) (row_lp hi (s.erase i))
    (indep_erase hind hm s i) (hc i)
  have hi' := abs_power_int (row_lp hi s) hp0.le le_rfl
  refine (integral_mono hi' (integrable_finsetSum s (fun i _ => (hn i).1))
    (row_step hp s V)).trans ?_
  rw [integral_finsetSum _ (fun i _ => (hn i).1), sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hmem
  rw [(hn i).2]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos 1).le hp0.le)
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun x => sq_nonneg (V i x))
  refine (two_lower hp (row_lp hi (s.erase i))).trans ?_
  exact Real.rpow_le_rpow (Real.rpow_nonneg (moment_nn μ p (row (s.erase i) V)) _)
    (Real.rpow_le_rpow (moment_nn μ p _) (hmax i hmem) (inv_nonneg.mpr hp0.le))
    (by linarith)

/-- Absorb the lower power without changing the constants on the two
terms. When b ≤ a replace only the last p-2 powers of b by those of a. -/
lemma absorb (hp : 2 ≤ p) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^p ≤ c^2 * a^(p-2) + b^p) : a ≤ c + b := by
  rcases le_or_gt a b with hab | hab
  · exact hab.trans (le_add_of_nonneg_left hc)
  have hn := Real.rpow_pos_of_pos (hb.trans_lt hab) (p-2)
  have h1 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hb hab.le (show 0 ≤ p-2 by linarith)) (sq_nonneg b)
  rw [split_sq hp ha, split_sq hp hb] at h
  have h2 : a^2 ≤ c^2+b^2 := by
    apply le_of_mul_le_mul_right _ hn
    rw [add_mul]
    exact h.trans (add_le_add le_rfl h1)
  nlinarith [mul_nonneg hc hb]

lemma solve_moment (hp : 2 ≤ p) {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (h : a ≤ Real.exp 1 * p * (v * (a ^ p⁻¹) ^ (p-2)) + (2*p)^p * b) :
    a ^ p⁻¹ ≤ 2 * Real.sqrt p * Real.sqrt v + 2*p * b ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hn : 0 ≤ 2*p := by linarith
  apply absorb hp (Real.rpow_nonneg ha _) (by positivity) (by positivity)
  rw [Real.rpow_inv_rpow ha hp0.ne', Real.mul_rpow hn (Real.rpow_nonneg hb _),
    Real.rpow_inv_rpow hb hp0.ne', mul_pow, mul_pow, Real.sq_sqrt hp0.le, Real.sq_sqrt hv]
  apply h.trans
  rw [← mul_assoc (Real.exp 1 * p) v]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) hp0.le) hv)
    (Real.rpow_nonneg (Real.rpow_nonneg ha _) _)) le_rfl

/-- Rosenthal's inequality with explicit constants for arbitrary independent
centered real variables in Lᵖ, including p = 2 and the empty sum. -/
theorem rosenthal (hp : 2 ≤ p) (hi : ∀ i, MemLp (V i) (ENNReal.ofReal p) μ)
    (hm : ∀ i, Measurable (V i)) (hind : iIndepFun V μ) (hc : ∀ i, ∫ x, V i x ∂μ = 0)
    (s : Finset I) :
    (∫ x, |∑ i ∈ s, V i x| ^ p ∂μ) ^ p⁻¹ ≤
      2 * Real.sqrt p * Real.sqrt (∑ i ∈ s, ∫ x, V i x^2 ∂μ) +
      2*p * (∑ i ∈ s, ∫ x, |V i x|^p ∂μ) ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨t, ht, hmax⟩ := exists_max_image s.powerset (fun t => moment μ p (row t V))
    (powerset_nonempty _)
  have hts := mem_powerset.mp ht
  have h1 := row_moment (s := t) hp hi hm hind hc
    (fun i _ => hmax _ (mem_powerset.mpr ((erase_subset i t).trans hts)))
  have hv (i : I) : 0 ≤ ∫ x, V i x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hb (i : I) := moment_nn μ p (V i)
  have h2 := solve_moment hp (moment_nn μ p (row t V)) (sum_nonneg fun i _ => hb i)
    (sum_nonneg fun i _ => hv i) h1
  have h3 := Real.rpow_le_rpow (moment_nn μ p (row s V))
    (hmax s (mem_powerset.mpr (Subset.refl s))) (inv_nonneg.mpr hp0.le)
  refine (h3.trans h2).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (sum_le_sum_of_subset_of_nonneg hts (fun i _ _ => hv i))) (by positivity)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sum_nonneg fun i _ => hb i)
      (sum_le_sum_of_subset_of_nonneg hts (fun i _ _ => hb i)) (inv_nonneg.mpr hp0.le))
      (by positivity)

end SomeBounds.Decoupling.Scalar
