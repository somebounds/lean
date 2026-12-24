import Mathlib

/-!
# Two scalar inequalities for the product of shifted moments
-/

noncomputable section
open Real Finset
namespace SomeBounds.Decoupling.MomentProduct

variable {p x y t : ℝ}

lemma growth (ht : 1 ≤ t) (hy : 1 ≤ |y|) :
    √t * |1+y| ≤ |1+t*y| := by
  have h : 1 ≤ y^2 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ zero_le_one hy 2
  have h₀ := mul_nonneg (sub_nonneg.mpr ht)
    (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le ht h))
  rw [← sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) (abs_nonneg _)) (abs_nonneg _),
    mul_pow,sq_sqrt (by linarith),sq_abs,sq_abs]
  linarith only [h₀]

lemma large_argument (hp : 0 < p) {b : ℝ} (hb : 1 ≤ b) (hy : 1 ≤ |y|) :
    b * |1+y| ^ p ≤ |1 + b ^ (2/p) * y| ^ p := by
  have hb₀ : 0 ≤ b := by linarith
  have ht := one_le_rpow hb (show 0 ≤ 2/p by positivity)
  have hh := rpow_le_rpow (mul_nonneg (sqrt_nonneg _) (abs_nonneg _)) (growth ht hy) hp.le
  rw [Real.mul_rpow (sqrt_nonneg _) (abs_nonneg _),Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Real.rpow_nonneg hb₀ _),← Real.rpow_mul hb₀,
    show 2/p * (1/2*p) = 1 by field_simp,Real.rpow_one] at hh
  exact hh

lemma small_nonnegative (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1) (ht : 1 ≤ t) (hp : 0 ≤ p) :
    (1+x)^p * (1+y)^p ≤ (1+(2*x+t*y))^p := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply rpow_le_rpow (by positivity) _ hp
  nlinarith

lemma nonnegative_product {I : Type*} (s : Finset I) (f : I → ℝ) (hn : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1+f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have h := mul_nonneg (hn i) (sum_nonneg (s := s) (fun j _ => hn j))
    have hm := mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (hn i))
    linarith only [h,hm]

end SomeBounds.Decoupling.MomentProduct
end

/-! The two-variable comparison for nonnegative independent summands. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal
namespace SomeBounds.Decoupling.MomentProduct
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ} {p : ℝ}

def shift (p x : ℝ) := |1+x| ^ p

def B (μ : Measure Ω) (p : ℝ) (X : Ω → ℝ) := ∫ ω, shift p (X ω) ∂μ

lemma shift_int (hp : 0 < p) (hx : MemLp X (ENNReal.ofReal p) μ) :
    Integrable (fun ω => shift p (X ω)) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs,Pi.add_apply,shift] using
    ((memLp_const (1:ℝ)).add hx).integrable_norm_rpow'

lemma shift_nn (p x : ℝ) : 0 ≤ shift p x := rpow_nonneg (abs_nonneg _) _

lemma shift_meas (p : ℝ) : Measurable (shift p) := by unfold shift; fun_prop

lemma one_le_B (hp : 0 < p) (hx : MemLp X (ENNReal.ofReal p) μ) (hn : 0 ≤ᵐ[μ] X) :
    1 ≤ B μ p X := by
  have h : (∫ _ : Ω, (1:ℝ) ∂μ) ≤ B μ p X := by
    apply integral_mono_ae (integrable_const _) (shift_int hp hx)
    filter_upwards [hn] with ω ho
    exact one_le_rpow ((le_add_of_nonneg_right ho).trans (le_abs_self _)) hp.le
  simpa using h

lemma upper_step (hp : 0 < p) (hx : MemLp X (ENNReal.ofReal p) μ)
    (hy : MemLp Y (ENNReal.ofReal p) μ) (hn : 0 ≤ᵐ[μ] X) (hk : 0 ≤ᵐ[μ] Y)
    (ind : IndepFun X Y μ) : B μ p (X + Y) ≤ B μ p X * B μ p Y := by
  have i := ind.comp (shift_meas p) (shift_meas p)
  have ix := shift_int hp hx
  have iy := shift_int hp hy
  unfold B
  erw [← i.integral_fun_mul_eq_mul_integral ix.aestronglyMeasurable iy.aestronglyMeasurable]
  refine integral_mono_ae (shift_int hp (hx.add hy)) (i.integrable_mul ix iy) ?_
  filter_upwards [hn,hk] with ω ho hω
  change 0 ≤ X ω at ho
  change 0 ≤ Y ω at hω
  change shift p (X ω + Y ω) ≤ shift p (X ω) * shift p (Y ω)
  unfold shift
  rw [← mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_nonneg (by positivity : 0 ≤ 1+X ω),
    abs_of_nonneg (by positivity : 0 ≤ 1+Y ω), abs_of_nonneg (by positivity)]
  exact rpow_le_rpow (by positivity) (by nlinarith) hp.le

/-- When Y is at most one, keep the random factor from X. When Y is
larger, replace that factor by its mean and use the quadratic identity. -/
lemma lower_step (hp : 0 < p) (hx : MemLp X (ENNReal.ofReal p) μ)
    (hy : MemLp Y (ENNReal.ofReal p) μ) (hn : 0 ≤ᵐ[μ] X) (hk : 0 ≤ᵐ[μ] Y)
    (my : Measurable Y) (ind : IndepFun X Y μ) {c : ℝ} (hc : 2 ≤ c) :
    B μ p X * B μ p Y ≤ B μ p (fun ω => c*X ω + B μ p X ^ (2/p)*Y ω) := by
  let b := B μ p X
  let t := b ^ (2/p)
  have hb : 1 ≤ b := one_le_B hp hx hn
  have ht : 1 ≤ t := one_le_rpow hb (by positivity)
  let g := (Set.Iic (1:ℝ)).indicator (shift p)
  have mg : Measurable g := (shift_meas p).indicator measurableSet_Iic
  have ig : Integrable (g ∘ Y) μ := by
    have he : g ∘ Y = (Y ⁻¹' Set.Iic 1).indicator (fun ω => shift p (Y ω)) := by
      ext ω
      simp [g,Set.indicator]
    rw [he]
    exact (shift_int hp hy).indicator (my measurableSet_Iic)
  have ix := shift_int hp hx
  have iy := shift_int hp hy
  have i := ind.comp (shift_meas p) mg
  let W := (shift p ∘ X) * (g ∘ Y) + fun ω => b * (shift p (Y ω) - g (Y ω))
  have iw : Integrable W μ := (i.integrable_mul ix ig).add ((iy.sub ig).const_mul b)
  have mean : (∫ ω, W ω ∂μ) = B μ p X * B μ p Y := by
    simp only [W,Pi.add_apply,Pi.mul_apply]
    erw [integral_add (i.integrable_mul ix ig) ((iy.sub ig).const_mul b),
        i.integral_fun_mul_eq_mul_integral ix.aestronglyMeasurable ig.aestronglyMeasurable,
        integral_const_mul,integral_sub iy ig]
    simp only [b,B,Function.comp_apply]
    ring
  rw [← mean]
  refine integral_mono_ae iw (shift_int hp ((hx.const_mul c).add (hy.const_mul t))) ?_
  filter_upwards [hn,hk] with ω ho hω
  change 0 ≤ X ω at ho
  change 0 ≤ Y ω at hω
  have hx' := mul_le_mul_of_nonneg_right hc ho
  have hy' := le_mul_of_one_le_left hω ht
  change shift p (X ω) * g (Y ω) + b * (shift p (Y ω) - g (Y ω)) ≤ shift p (c*X ω + t*Y ω)
  by_cases h : Y ω ≤ 1
  · rw [show g (Y ω) = shift p (Y ω) from Set.indicator_of_mem h _,sub_self,mul_zero,add_zero]
    unfold shift
    rw [abs_of_nonneg (by positivity : 0 ≤ 1+X ω),abs_of_nonneg (by positivity : 0 ≤ 1+Y ω)]
    refine (small_nonnegative ho hω h ht hp.le).trans ?_
    apply rpow_le_rpow (by linarith) _ hp.le
    exact (by linarith : 1+(2*X ω+t*Y ω) ≤ 1+(c*X ω+t*Y ω)).trans (le_abs_self _)
  · rw [show g (Y ω) = 0 from Set.indicator_of_notMem h _,mul_zero,zero_add,sub_zero]
    refine (large_argument hp hb ((le_of_not_ge h).trans (le_abs_self (Y ω)))).trans ?_
    apply rpow_le_rpow (abs_nonneg _) _ hp.le
    change |1+t*Y ω| ≤ |1+(c*X ω+t*Y ω)|
    rw [abs_of_nonneg (by linarith : 0 ≤ 1+t*Y ω)]
    exact (by linarith : 1+t*Y ω ≤ 1+(c*X ω+t*Y ω)).trans (le_abs_self _)

end SomeBounds.Decoupling.MomentProduct
end

/-! Iterate the same two-variable inequalities for either class of summands. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal
namespace SomeBounds.Decoupling.MomentProduct
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p : ℝ} {X : I → Ω → ℝ}

/-- Closure of the class and the two comparisons used in the induction.
The threshold in the lower comparison depends only on the first marginal. -/
structure Family (μ : Measure Ω) (p : ℝ) (good : (Ω → ℝ) → Prop) : Prop where
  zero : good 0
  scale : ∀ {U : Ω → ℝ} {c : ℝ}, good U → 0 ≤ c → good (fun ω => c * U ω)
  add : ∀ {U V : Ω → ℝ}, good U → good V → Measurable U → Measurable V →
    IndepFun U V μ → good (U+V)
  one : ∀ {U : Ω → ℝ}, good U → MemLp U (ENNReal.ofReal p) μ → 1 ≤ B μ p U
  raw : ∀ {U : Ω → ℝ}, good U → MemLp U (ENNReal.ofReal p) μ →
    (∫ ω, |U ω| ^ p ∂μ) ≤ B μ p U
  upper : ∀ {U V : Ω → ℝ}, good U → good V → Measurable U → Measurable V →
    MemLp U (ENNReal.ofReal p) μ → MemLp V (ENNReal.ofReal p) μ →
    IndepFun U V μ → B μ p (U+V) ≤ B μ p U * B μ p V
  lower : ∀ {U V : Ω → ℝ}, good U → good V → Measurable U → Measurable V →
    MemLp U (ENNReal.ofReal p) μ → MemLp V (ENNReal.ofReal p) μ →
    IndepFun U V μ → ∀ c : ℝ, 2 ≤ c →
    B μ p U * B μ p V ≤ B μ p (fun ω => c*U ω+B μ p U ^ (2/p)*V ω)

lemma raw_int {U : Ω → ℝ} (hp : 0 < p) (hu : MemLp U (ENNReal.ofReal p) μ) :
    Integrable (fun ω => |U ω| ^ p) μ := by
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp.le] using hu.integrable_norm_rpow'

lemma nonneg_family (μ : Measure Ω) [IsProbabilityMeasure μ] (hp : 0 < p) :
    Family μ p (fun U => 0 ≤ᵐ[μ] U) where
  zero := Filter.Eventually.of_forall fun _ => le_rfl
  scale h hc := h.mono fun _ hw => mul_nonneg hc hw
  add h k _ _ _ := (h.and k).mono fun _ hw => add_nonneg hw.1 hw.2
  one h hi := one_le_B hp hi h
  raw h hi := by
    refine integral_mono_ae (raw_int hp hi) (shift_int hp hi) ?_
    filter_upwards [h] with ω hω
    apply rpow_le_rpow (abs_nonneg _) _ hp.le
    rw [abs_of_nonneg hω]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_abs_self _)
  upper h k _ _ hi hj ind := upper_step hp hi hj h k ind
  lower h k _ mv hi hj ind _ hc := lower_step hp hi hj h k mv ind hc

/-- P is the product of the shifted marginal moments. -/
def product (μ : Measure Ω) (p : ℝ) (s : Finset I) (X : I → Ω → ℝ) :=
  ∏ i ∈ s, B μ p (X i)

variable {good : (Ω → ℝ) → Prop}

theorem iterate (fam : Family μ p good) (hp : 0 < p)
    (hg : ∀ i, good (X i)) (hm : ∀ i, Measurable (X i))
    (hx : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ) (ind : iIndepFun X μ) (s : Finset I) :
    good (∑ i ∈ s, X i) ∧ 1 ≤ product μ p s X ∧
    B μ p (∑ i ∈ s, X i) ≤ product μ p s X ∧
    product μ p s X ≤ B μ p (fun ω => 2 * product μ p s X ^ (2/p) * (∑ i ∈ s, X i) ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fam.zero, product, B, shift]
  | @insert i s hi ih =>
    let U := X i
    let V := ∑ j ∈ s, X j
    let a := B μ p U
    let b := product μ p s X
    have ha : 1 ≤ a := fam.one (hg i) (hx i)
    have hb : 1 ≤ b := ih.2.1
    have hab := one_le_mul_of_one_le_of_one_le ha hb
    have mv : Measurable V := by
      have he : V = fun ω => ∑ j ∈ s, X j ω := by ext; simp [V]
      rw [he]
      exact Finset.measurable_sum _ fun j _ => hm j
    have hv : MemLp V (ENNReal.ofReal p) μ := memLp_finsetSum' s (fun j _ => hx j)
    have indep : IndepFun U V μ := (ind.indepFun_finsetSum_of_notMem hm hi).symm
    have eq : product μ p (insert i s) X = a*b := prod_insert hi
    rw [eq,sum_insert hi]
    refine ⟨fam.add (hg i) ih.1 (hm i) mv indep, hab, ?_, ?_⟩
    · exact (fam.upper (hg i) ih.1 (hm i) mv (hx i) hv indep).trans
        (mul_le_mul_of_nonneg_left ih.2.2.1 (zero_le_one.trans ha))
    · let d := 2 * b ^ (2/p)
      have hd : 0 ≤ d := mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans hb) _)
      have m : Measurable (fun v : ℝ => d*v) := measurable_const.mul measurable_id
      have hc : 2 ≤ 2 * (a*b) ^ (2/p) :=
        le_mul_of_one_le_right (by norm_num) (one_le_rpow hab (by positivity))
      have h := fam.lower (hg i) (fam.scale ih.1 hd) (hm i) (m.comp mv) (hx i) (hv.const_mul d)
        (indep.comp measurable_id m) _ hc
      refine (mul_le_mul_of_nonneg_left ih.2.2.2 (zero_le_one.trans ha)).trans (h.trans_eq ?_)
      apply congrArg (B μ p)
      funext ω
      change 2 * (a*b) ^ (2/p) * U ω + a ^ (2/p) * (2 * b ^ (2/p) * V ω) =
        2 * (a*b) ^ (2/p) * (U ω + V ω)
      rw [mul_rpow (zero_le_one.trans ha) (zero_le_one.trans hb)]
      ring

end SomeBounds.Decoupling.MomentProduct
end

/-! From shifted products to the size of a scalar sum. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal
namespace SomeBounds.Decoupling.MomentProduct
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p : ℝ} {U : Ω → ℝ} {X : I → Ω → ℝ} {good : (Ω → ℝ) → Prop}

def lowerFactor (p : ℝ) : ℝ :=
  if 1 ≤ p then exp 1 - 1 else (exp p - 1) ^ p⁻¹

omit [IsProbabilityMeasure μ] in
lemma norm_eq (hp : 0 < p) (hu : MemLp U (ENNReal.ofReal p) μ) :
    lpNorm U (ENNReal.ofReal p) μ = (∫ ω, |U ω| ^ p ∂μ) ^ p⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]

omit [IsProbabilityMeasure μ] in
lemma norm_scale {c : ℝ} (hc : 0 ≤ c) :
    lpNorm (fun ω => c * U ω) (ENNReal.ofReal p) μ = c * lpNorm U (ENNReal.ofReal p) μ := by
  change lpNorm (c • U) _ _ = _
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hc]

lemma exp_inv (hp : 0 < p) : (exp p) ^ p⁻¹ = exp 1 := by
  rw [← Real.exp_mul, mul_inv_cancel₀ hp.ne']

lemma from_shift (hp : 0 < p) (hu : MemLp U (ENNReal.ofReal p) μ)
    (h : exp p ≤ B μ p U) :
    lowerFactor p ≤ lpNorm U (ENNReal.ofReal p) μ := by
  unfold lowerFactor
  split
  next hp' =>
    have h₁ : 1 ≤ ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp'
    have m : MemLp (1 : Ω → ℝ) (ENNReal.ofReal p) μ := memLp_const _
    have ht := lpNorm_add_le (g := U) m h₁
    rw [lpNorm_one' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
      probReal_univ, one_rpow, norm_eq hp (m.add hu)] at ht
    have hh := rpow_le_rpow (exp_pos p).le h (inv_nonneg.mpr hp.le)
    rw [exp_inv hp] at hh
    have hle : exp 1 ≤ 1 + lpNorm U (ENNReal.ofReal p) μ := hh.trans ht
    linarith
  next hp' =>
    have hi := raw_int hp hu
    have hle : B μ p U ≤ 1 + ∫ ω, |U ω| ^ p ∂μ := by
      calc
        _ ≤ ∫ ω, 1 + |U ω| ^ p ∂μ := by
          refine integral_mono (shift_int hp hu) ((integrable_const _).add hi) fun ω => ?_
          have ha := abs_add_le (1:ℝ) (U ω)
          rw [abs_one] at ha
          refine (rpow_le_rpow (abs_nonneg _) ha hp.le).trans ?_
          simpa only [one_rpow] using
            Real.rpow_add_le_add_rpow zero_le_one (abs_nonneg (U ω)) hp.le (le_of_not_ge hp')
        _ = _ := by rw [integral_add (integrable_const _) hi]; simp
    rw [norm_eq hp hu]
    apply rpow_le_rpow (sub_nonneg.mpr (Real.one_le_exp hp.le)) _ (by positivity)
    linarith

lemma at_unit_scale (fam : Family μ p good) (hp : 0 < p) (hg : ∀ i, good (X i))
    (hm : ∀ i, Measurable (X i)) (hx : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ)
    (ind : iIndepFun X μ) (s : Finset I) (eq : product μ p s X = exp p) :
    lowerFactor p ≤ 2 * exp 2 * lpNorm (∑ i ∈ s, X i) (ENNReal.ofReal p) μ ∧
    lpNorm (∑ i ∈ s, X i) (ENNReal.ofReal p) μ ≤ exp 1 := by
  obtain ⟨g, _, upper, lower⟩ := iterate fam hp hg hm hx ind s
  have hv := memLp_finsetSum' s (fun i _ => hx i)
  rw [eq, ← Real.exp_mul, mul_div_cancel₀ _ hp.ne'] at lower
  constructor
  · rw [← norm_scale (by positivity : 0 ≤ 2 * exp 2)]
    exact from_shift hp (hv.const_mul _) lower
  · rw [norm_eq hp hv, ← exp_inv hp]
    have h0 : 0 ≤ ∫ ω, |(∑ i ∈ s, X i) ω| ^ p ∂μ :=
      integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _
    exact rpow_le_rpow h0 ((fam.raw g hv).trans (upper.trans_eq eq)) (by positivity)

/-- The scale is determined by individual distributions. The factor in
the lower bound is uniform from order one onwards. -/
theorem comparison (fam : Family μ p good) (hp : 0 < p) (hg : ∀ i, good (X i))
    (hm : ∀ i, Measurable (X i)) (hx : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ)
    (ind : iIndepFun X μ) (s : Finset I) {t : ℝ} (ht : 0 < t)
    (eq : (∏ i ∈ s, ∫ ω, |1 + X i ω / t| ^ p ∂μ) = exp p) :
    lowerFactor p / (2 * exp 2) * t ≤ lpNorm (∑ i ∈ s, X i) (ENNReal.ofReal p) μ ∧
    lpNorm (∑ i ∈ s, X i) (ENNReal.ofReal p) μ ≤ exp 1 * t := by
  let Y i (ω : Ω) := t⁻¹ * X i ω
  have hi : iIndepFun Y μ := ind.comp (fun _ v => t⁻¹ * v) (fun _ => measurable_const.mul measurable_id)
  have he : product μ p s Y = exp p := by
    simpa only [product,B,shift,Y,div_eq_inv_mul] using eq
  have h := at_unit_scale fam hp (fun i => fam.scale (hg i) (inv_nonneg.mpr ht.le))
    (fun i => measurable_const.mul (hm i)) (fun i => (hx i).const_mul _) hi s he
  have hy : (∑ i ∈ s, Y i) = fun ω => t⁻¹ * (∑ i ∈ s, X i) ω := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  rw [hy,norm_scale (inv_nonneg.mpr ht.le),← div_eq_inv_mul] at h
  refine ⟨?_, (div_le_iff₀ ht).mp h.2⟩
  rw [← le_div_iff₀ ht,div_le_iff₀ (by positivity : 0 < 2 * exp 2),mul_comm _ (2 * exp 2)]
  exact h.1

end SomeBounds.Decoupling.MomentProduct
end

/-! Existence of a scale determined entirely by the marginal laws. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped ENNReal
namespace SomeBounds.Decoupling.MomentProduct
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p : ℝ} {U : Ω → ℝ} {X : I → Ω → ℝ} {good : (Ω → ℝ) → Prop}

lemma continuous_B (hp : 0 < p) (hu : MemLp U (ENNReal.ofReal p) μ) (K : ℝ) :
    ContinuousOn (fun r => B μ p (fun ω => r * U ω)) (Set.Icc 0 K) := by
  have h := shift_int hp (hu.norm.const_mul K)
  refine continuousOn_of_dominated (F := fun r ω => shift p (r * U ω))
    (fun r _ => (shift_int hp (hu.const_mul r)).aestronglyMeasurable) ?_ h ?_
  · intro r hr
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (shift_nn _ _)]
    refine rpow_le_rpow (abs_nonneg _) ?_ hp.le
    have ha := abs_add_le (1:ℝ) (r * U ω)
    rw [abs_one,abs_mul,abs_of_nonneg hr.1] at ha
    rw [Real.norm_eq_abs]
    exact ha.trans ((add_le_add_right (mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _)) _).trans
      (le_abs_self _))
  · refine Eventually.of_forall fun ω => Continuous.continuousOn ?_
    unfold shift
    exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr hp.le

theorem scale_exists (fam : Family μ p good) (hp : 0 < p)
    (hg : ∀ i, good (X i)) (hx : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ)
    {s : Finset I} (nonzero : ∃ j ∈ s, ¬ X j =ᵐ[μ] 0) :
    ∃ t > (0:ℝ), (∏ i ∈ s, ∫ ω, |1 + X i ω / t| ^ p ∂μ) = exp p := by
  classical
  obtain ⟨j,hj,hn⟩ := nonzero
  let a := ∫ ω, |X j ω| ^ p ∂μ
  have ha : 0 < a := by
    have nn : 0 ≤ fun ω => |X j ω| ^ p := fun _ => rpow_nonneg (abs_nonneg _) _
    refine lt_of_le_of_ne (integral_nonneg nn) fun eq => hn ?_
    have hz := (integral_eq_zero_iff_of_nonneg nn (raw_int hp (hx j))).mp eq.symm
    filter_upwards [hz] with ω hω
    exact abs_eq_zero.mp ((rpow_eq_zero (abs_nonneg _) hp.ne').mp hω)
  let K := (exp p / a) ^ p⁻¹
  have hK : 0 < K := by unfold K; positivity
  let H := fun r => ∏ i ∈ s, B μ p (fun ω => r * X i ω)
  have hc : ContinuousOn H (Set.Icc 0 K) := continuousOn_finsetProd s
    (fun i _ => continuous_B hp (hx i) K)
  have hzero : H 0 < exp p := by
    simpa [H,B,shift] using Real.one_lt_exp_iff.mpr hp
  have hlarge : exp p ≤ H K := by
    have bound := fam.raw (fam.scale (hg j) hK.le) ((hx j).const_mul K)
    simp only [abs_mul,abs_of_pos hK,mul_rpow hK.le (abs_nonneg _),integral_const_mul] at bound
    have eq : K ^ p * a = exp p := by
      unfold K
      rw [rpow_inv_rpow (by positivity) hp.ne',div_mul_cancel₀ _ ha.ne']
    have large : exp p ≤ B μ p (fun ω => K * X j ω) := eq.ge.trans bound
    unfold H
    rw [← mul_prod_erase _ _ hj]
    refine large.trans (le_mul_of_one_le_right ((exp_pos _).le.trans large) ?_)
    exact one_le_prod₀ fun i _ => fam.one (fam.scale (hg i) hK.le) ((hx i).const_mul K)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hK.le hc ⟨hzero.le, hlarge⟩
  have hr' : 0 < r := lt_of_le_of_ne hr.1 fun eq => hzero.ne (eq.symm ▸ he)
  refine ⟨r⁻¹, inv_pos.mpr hr', ?_⟩
  simpa only [div_eq_inv_mul,inv_inv,H,B,shift] using he

/-- Latała's comparison for nonnegative summands of any positive order.
The first alternative includes the empty sum. -/
theorem nonnegative_sums (hp : 0 < p) (hg : ∀ i, 0 ≤ᵐ[μ] X i)
    (hm : ∀ i, Measurable (X i)) (hx : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ)
    (ind : iIndepFun X μ) (s : Finset I) :
    (∀ i ∈ s, X i =ᵐ[μ] 0) ∨
    ∃ t > (0:ℝ), (∏ i ∈ s, ∫ ω, |1 + X i ω / t| ^ p ∂μ) = exp p ∧
      lowerFactor p / (2 * exp 2) * t ≤ lpNorm (∑ i ∈ s, X i) (ENNReal.ofReal p) μ ∧
      lpNorm (∑ i ∈ s, X i) (ENNReal.ofReal p) μ ≤ exp 1 * t := by
  by_cases h : ∀ i ∈ s, X i =ᵐ[μ] 0
  · exact Or.inl h
  push Not at h
  obtain ⟨t, ht, eq⟩ := scale_exists (nonneg_family μ hp) hp hg hx h
  exact Or.inr ⟨t, ht, eq, comparison (nonneg_family μ hp) hp hg hm hx ind s ht eq⟩

end SomeBounds.Decoupling.MomentProduct
end

/-! Average over four choices of sign. The monotonicity of the derivative
sum follows from convexity of the power of order p-1. -/
noncomputable section
open Real
namespace SomeBounds.Decoupling.MomentProduct
variable {p x y : ℝ}

lemma spread {S : Set ℝ} {g : ℝ → ℝ} (cv : ConvexOn ℝ S g)
    {a b c d : ℝ} (ha : a ∈ S) (hd : d ∈ S) (hab : a ≤ b) (hbd : b ≤ d)
    (sum : a+d = b+c) : g b + g c ≤ g a + g d := by
  rcases (hab.trans hbd).eq_or_lt with h | h
  · have h₁ : b = a := by linarith
    have h₂ : c = d := by linarith
    rw [h₁,h₂]
  let u := (d-b)/(d-a)
  let v := (b-a)/(d-a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hbd) (sub_nonneg.mpr h.le)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h.le)
  have hp := sub_pos.mpr h
  have he : u+v=1 := by unfold u v; field_simp; ring
  have h₁ := cv.2 ha hd hu hv he
  have h₂ := cv.2 ha hd hv hu ((add_comm _ _).trans he)
  simp only [smul_eq_mul] at h₁ h₂
  have hb : u*a+v*d=b := by unfold u v; field_simp; ring
  have hc : v*a+u*d=c := by
    linear_combination a * he + d * he - hb + sum
  rw [hb] at h₁
  rw [hc] at h₂
  linear_combination h₁ + h₂ + (g a + g d) * he

lemma abs_power_convex (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : ℝ => |x| ^ p) := by
  refine ⟨convex_univ,?_⟩
  intro a _ b _ u v hu hv huv
  refine le_trans ?_ ((convexOn_rpow hp).2 (Set.mem_Ici.mpr (abs_nonneg a))
    (Set.mem_Ici.mpr (abs_nonneg b)) hu hv huv)
  apply rpow_le_rpow (abs_nonneg _) _ (zero_le_one.trans hp)
  simpa only [smul_eq_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] using
    abs_add_le (u*a) (v*b)

def D (p x : ℝ) := |x| ^ (p-2) * x

lemma supporting (hp : 2 ≤ p) (x y : ℝ) :
    |x| ^ p + p * D p x * (y-x) ≤ |y| ^ p := by
  have cv := abs_power_convex (show 1 ≤ p by linarith)
  have hd := hasDerivAt_abs_rpow x (show 1 < p by linarith)
  unfold D
  rcases lt_trichotomy x y with h|h|h
  · have hl := cv.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h hd
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hl
    linarith
  · simp [h]
  · have hl := cv.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h hd
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hl
    linarith

def G (p b : ℝ) := D p (1+b) + D p (1-b)

lemma D_pos (hp : 2 ≤ p) (hx : 0 ≤ x) : D p x = x ^ (p-1) := by
  unfold D
  rw [abs_of_nonneg hx, mul_comm, ← Real.rpow_one_add' hx (by linarith),
    show 1+(p-2)=p-1 by ring]

lemma G_low (hp : 2 ≤ p) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    G p x = (1+x)^(p-1)+(1-x)^(p-1) := by
  rw [G, D_pos hp (by linarith : 0 ≤ 1+x), D_pos hp (by linarith : 0 ≤ 1-x)]

lemma G_high (hp : 2 ≤ p) (hx : 1 ≤ x) :
    G p x = (1+x)^(p-1)-(x-1)^(p-1) := by
  have ho : D p (1-x) = -D p (x-1) := by
    rw [← neg_sub x 1]
    simp only [D,abs_neg,mul_neg]
  rw [G,ho,D_pos hp (by linarith : 0 ≤ 1+x),D_pos hp (by linarith : 0 ≤ x-1)]
  exact (sub_eq_add_neg _ _).symm

lemma G_mono (hp : 2 ≤ p) (hx : 0 ≤ x) (h : x ≤ y) : G p x ≤ G p y := by
  have cv := convexOn_rpow (show 1 ≤ p-1 by linarith)
  have low (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : G p a ≤ G p b := by
    rw [G_low hp ha (hab.trans hb),G_low hp (ha.trans hab) hb,add_comm ((1+b)^(p-1))]
    exact spread cv (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
      (by linarith) (by linarith) (by ring)
  have high (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : G p a ≤ G p b := by
    rw [G_high hp ha,G_high hp (ha.trans hab)]
    have hi := spread cv (a := a-1) (b := 1+a) (c := b-1) (d := 1+b)
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
      (by linarith) (by linarith) (by ring)
    linarith
  rcases le_total y 1 with hy | hy
  · exact low x y hx h hy
  rcases le_total x 1 with hx' | hx'
  · exact (low x 1 hx hx' le_rfl).trans (high 1 y le_rfl hy)
  exact high x y hx' h

lemma G_abs (p b : ℝ) : G p |b| = G p b := by
  rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg hb]
  rw [abs_of_nonpos hb,G,G,sub_neg_eq_add,← sub_eq_add_neg,add_comm]

lemma four_signs (hp : 2 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    shift p (x+y) + shift p (-x-y) + shift p (x-y) + shift p (-x+y) ≤
      (shift p x + shift p (-x)) * (shift p y + shift p (-y)) := by
  have h := G_mono hp (abs_nonneg (x-y)) (abs_sub_le_iff.mpr
    ⟨show x-y ≤ x+y by linarith,by linarith⟩)
  rw [G_abs, G, G] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ p*(x*y) from mul_nonneg (by linarith) (mul_nonneg hx hy))
  have h₁ := supporting hp (1+(x+y)) ((1+x)*(1+y))
  have h₂ := supporting hp (1-(x+y)) ((1+ -x)*(1+ -y))
  have h₃ := supporting hp (1+(x-y)) ((1+x)*(1+ -y))
  have h₄ := supporting hp (1-(x-y)) ((1+ -x)*(1+y))
  rw [abs_mul,mul_rpow (abs_nonneg _) (abs_nonneg _)] at h₁ h₂ h₃ h₄
  unfold shift
  rw [show 1+(-x-y)=1-(x+y) by ring,show 1+(-x+y)=1-(x-y) by ring]
  linear_combination h₁+h₂+h₃+h₄+hh

end SomeBounds.Decoupling.MomentProduct
end

noncomputable section
open Real
namespace SomeBounds.Decoupling.MomentProduct
variable {p x y c b : ℝ}

def quad (g : ℝ × ℝ → ℝ) (x y : ℝ) :=
  g (x,y) + g (-x,y) + g (x,-y) + g (-x,-y)

lemma quad_abs (g : ℝ × ℝ → ℝ) (x y : ℝ) : quad g |x| |y| = quad g x y := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    simp [quad,abs_of_nonneg,abs_of_nonpos,hx,hy] <;> ring

lemma quad_upper (hp : 2 ≤ p) (x y : ℝ) :
    quad (fun u => shift p (u.1+u.2)) x y ≤ quad (fun u => shift p u.1 * shift p u.2) x y := by
  rw [← quad_abs, ← quad_abs (fun u => shift p u.1 * shift p u.2)]
  have h := four_signs hp (abs_nonneg x) (abs_nonneg y)
  simp only [quad,sub_eq_add_neg] at h ⊢
  linarith

lemma pair (hp : 2 ≤ p) (z : ℝ) (h : |x| ≤ |y|) :
    |z+x|^p + |z-x|^p ≤ |z+y|^p + |z-y|^p := by
  have cv := abs_power_convex (show 1 ≤ p by linarith)
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy,abs_le] at h
    rw [add_comm (|z+y|^p)]
    exact spread cv (Set.mem_univ _) (Set.mem_univ _) (by linarith) (by linarith) (by ring)
  · rw [abs_of_nonpos hy,abs_le] at h
    exact spread cv (Set.mem_univ _) (Set.mem_univ _) (by linarith) (by linarith) (by ring)

lemma midpoint (hp : 2 ≤ p) (z t : ℝ) :
    |z|^p + |z|^p ≤ |z+t|^p + |z-t|^p := by
  simpa using pair hp z (show |(0:ℝ)| ≤ |t| by simp)

lemma first_sign (hp : 2 ≤ p) (hc : 2 ≤ c) (hy : |y| ≤ 1) (x : ℝ) :
    shift p x * shift p y + shift p (-x) * shift p y ≤
      shift p (c*x+y) + shift p (c*(-x)+y) := by
  have ht : |(1+y)*x| ≤ |c*x| := by
    rw [abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le] at hy
    exact (abs_le.mpr ⟨by linarith,by linarith⟩ : |1+y| ≤ c).trans (le_abs_self _)
  have h := pair hp (1+y) ht
  rw [show 1+y+(1+y)*x=(1+x)*(1+y) by ring, show 1+y-(1+y)*x=(1+ -x)*(1+y) by ring,
    show 1+y+c*x=1+(c*x+y) by ring,show 1+y-c*x=1+(c*(-x)+y) by ring,
    abs_mul, abs_mul (1+ -x),mul_rpow (abs_nonneg _) (abs_nonneg _),
    mul_rpow (abs_nonneg _) (abs_nonneg _)] at h
  exact h

lemma second_sign (hp : 2 ≤ p) {t : ℝ} (ht : 1 ≤ t) (x y : ℝ) :
    shift p (x+y) + shift p (x+ -y) ≤ shift p (x+t*y) + shift p (x+t*(-y)) := by
  have h : |y| ≤ |t*y| := by
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (ht.trans (le_abs_self _))
  simpa only [shift, mul_neg, sub_eq_add_neg, add_assoc] using pair hp (1+x) h

lemma large_sign (hp : 2 ≤ p) (hb : 1 ≤ b) (hy : 1 ≤ |y|) (x : ℝ) :
    b * shift p y + b * shift p y ≤
      shift p (x+b^(2/p)*y) + shift p (-x+b^(2/p)*y) := by
  have h := large_argument (by linarith : 0 < p) hb hy
  have hm := midpoint hp (1+b^(2/p)*y) x
  rw [show 1+b^(2/p)*y+x = 1+(x+b^(2/p)*y) by ring,
    show 1+b^(2/p)*y-x = 1+(-x+b^(2/p)*y) by ring] at hm
  exact (add_le_add h h).trans hm

def cut (p b : ℝ) (u : ℝ × ℝ) :=
  if |u.2| ≤ 1 then shift p u.1 * shift p u.2 else b * shift p u.2

lemma quad_lower (hp : 2 ≤ p) (hc : 2 ≤ c) (hb : 1 ≤ b) (x y : ℝ) :
    quad (cut p b) x y ≤ quad (fun u => shift p (c*u.1+b^(2/p)*u.2)) x y := by
  by_cases h : |y| ≤ 1
  · have ht : 1 ≤ b^(2/p) := one_le_rpow hb (div_nonneg (by norm_num) (by linarith))
    have h₁ := first_sign hp hc h x
    have h₂ := first_sign hp hc (show |-y| ≤ 1 by rwa [abs_neg]) x
    have h₃ := second_sign hp ht (c*x) y
    have h₄ := second_sign hp ht (c*(-x)) y
    simp only [quad,cut,abs_neg,h,ite_true]
    linarith
  · have h₁ := large_sign hp hb (le_of_not_ge h) (c*x)
    have h₂ := large_sign hp hb (show 1 ≤ |-y| by rw [abs_neg]; exact le_of_not_ge h) (c*x)
    simp only [quad,cut,abs_neg,h,ite_false]
    simp only [mul_neg] at h₁ h₂ ⊢
    linarith

end SomeBounds.Decoupling.MomentProduct
end

/-! Independent symmetric coordinates are invariant under the four sign changes. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace SomeBounds.Decoupling.MomentProduct
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y U V : Ω → ℝ} {p : ℝ}

def Sym (μ : Measure Ω) (X : Ω → ℝ) := IdentDistrib X (-X) μ μ

lemma pair_law (h : IdentDistrib X U μ μ) (k : IdentDistrib Y V μ μ)
    (ind : IndepFun X Y μ) (ind' : IndepFun U V μ) :
    IdentDistrib (fun ω => (X ω,Y ω)) (fun ω => (U ω,V ω)) μ μ := by
  refine ⟨h.aemeasurable_fst.prodMk k.aemeasurable_fst,
    h.aemeasurable_snd.prodMk k.aemeasurable_snd, ?_⟩
  rw [ind.map_prod_eq_prod_map_map h.aemeasurable_fst k.aemeasurable_fst,
    ind'.map_prod_eq_prod_map_map h.aemeasurable_snd k.aemeasurable_snd,h.map_eq,k.map_eq]

lemma sym_add (h : Sym μ X) (k : Sym μ Y) (ind : IndepFun X Y μ) : Sym μ (X+Y) := by
  have ind' : IndepFun (-X) (-Y) μ := ind.comp measurable_neg measurable_neg
  have e := (pair_law h k ind ind').comp
    (show Measurable (fun u : ℝ × ℝ => u.1+u.2) by fun_prop)
  have eq : -(X+Y) = -X + -Y := by abel
  unfold Sym
  rw [eq]
  exact e

omit [IsProbabilityMeasure μ] in
lemma sym_scale (h : Sym μ X) (c : ℝ) : Sym μ (fun ω => c * X ω) := by
  have eq : -(fun ω => c * X ω) = fun ω => c * (-X) ω := by ext; simp
  unfold Sym
  rw [eq]
  exact IdentDistrib.const_mul h c

lemma quad_mean (h : Sym μ X) (k : Sym μ Y) (ind : IndepFun X Y μ)
    {g : ℝ × ℝ → ℝ} (mg : Measurable g) (ig : Integrable (fun ω => g (X ω,Y ω)) μ) :
    Integrable (fun ω => quad g (X ω) (Y ω)) μ ∧
    (∫ ω, quad g (X ω) (Y ω) ∂μ) = 4 * ∫ ω, g (X ω,Y ω) ∂μ := by
  have ix : IndepFun (-X) Y μ := ind.comp measurable_neg measurable_id
  have iy : IndepFun X (-Y) μ := ind.comp measurable_id measurable_neg
  have ixy : IndepFun (-X) (-Y) μ := ind.comp measurable_neg measurable_neg
  unfold Sym at h k
  have hx := (pair_law h (IdentDistrib.refl k.aemeasurable_fst) ind ix).comp mg
  have hy := (pair_law (IdentDistrib.refl h.aemeasurable_fst) k ind iy).comp mg
  have hxy := (pair_law h k ind ixy).comp mg
  have i₁ : Integrable (fun ω => g (-X ω,Y ω)) μ := hx.integrable_snd ig
  have i₂ : Integrable (fun ω => g (X ω,-Y ω)) μ := hy.integrable_snd ig
  have i₃ : Integrable (fun ω => g (-X ω,-Y ω)) μ := hxy.integrable_snd ig
  refine ⟨((ig.add i₁).add i₂).add i₃,?_⟩
  have ex := hx.integral_eq
  have ey := hy.integral_eq
  have exy := hxy.integral_eq
  simp only [Function.comp_apply,Pi.neg_apply] at ex ey exy
  unfold quad
  erw [integral_add ((ig.add i₁).add i₂) i₃,integral_add (ig.add i₁) i₂,integral_add ig i₁,
    ← ex,← ey,← exy]
  ring

lemma quad_compare (h : Sym μ X) (k : Sym μ Y) (ind : IndepFun X Y μ)
    {f g : ℝ × ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (i : Integrable (fun ω => f (X ω,Y ω)) μ) (j : Integrable (fun ω => g (X ω,Y ω)) μ)
    (le : ∀ x y, quad f x y ≤ quad g x y) :
    (∫ ω, f (X ω,Y ω) ∂μ) ≤ ∫ ω, g (X ω,Y ω) ∂μ := by
  obtain ⟨if', ef⟩ := quad_mean h k ind mf i
  obtain ⟨ig', eg⟩ := quad_mean h k ind mg j
  have hs := integral_mono if' ig' (fun ω => le (X ω) (Y ω))
  rw [ef,eg] at hs
  linarith

lemma sym_basics (hp : 2 ≤ p) (h : Sym μ X) (hx : MemLp X (ENNReal.ofReal p) μ) :
    1 ≤ B μ p X ∧ (∫ ω, |X ω|^p ∂μ) ≤ B μ p X := by
  have hp' : 0 < p := by linarith
  have i₁ := shift_int hp' hx
  have i₂ := shift_int hp' hx.neg
  have e : B μ p X = B μ p (-X) := (IdentDistrib.comp h (shift_meas p)).integral_eq
  have both {g : Ω → ℝ} (ig : Integrable g μ)
      (le : ∀ x, g x + g x ≤ shift p (X x) + shift p (-X x)) :
      (∫ x, g x ∂μ) ≤ B μ p X := by
    have hh := integral_mono (ig.add ig) (i₁.add i₂) le
    simp only [Pi.add_apply,Pi.neg_apply] at hh
    erw [integral_add ig ig,integral_add i₁ i₂] at hh
    unfold B at e ⊢
    linarith
  constructor
  · have hh := both (integrable_const (1:ℝ)) fun ω => by
      simpa [shift,sub_eq_add_neg] using midpoint hp 1 (X ω)
    simpa using hh
  · refine both (raw_int hp' hx) fun ω => ?_
    have hm := midpoint hp (X ω) 1
    rw [abs_sub_comm,add_comm (X ω) 1,sub_eq_add_neg] at hm
    exact hm

end SomeBounds.Decoupling.MomentProduct
end

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal
namespace SomeBounds.Decoupling.MomentProduct
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p : ℝ} {X Y : Ω → ℝ}

lemma sym_upper (hp : 2 ≤ p) (h : Sym μ X) (k : Sym μ Y)
    (hx : MemLp X (ENNReal.ofReal p) μ) (hy : MemLp Y (ENNReal.ofReal p) μ)
    (ind : IndepFun X Y μ) : B μ p (X + Y) ≤ B μ p X * B μ p Y := by
  have hp' : 0 < p := by linarith
  have i := ind.comp (shift_meas p) (shift_meas p)
  have ix := shift_int hp' hx
  have iy := shift_int hp' hy
  have comp := quad_compare h k ind
    (f := fun u => shift p (u.1+u.2)) (g := fun u => shift p u.1 * shift p u.2)
    ((shift_meas p).comp (measurable_fst.add measurable_snd))
    (((shift_meas p).comp measurable_fst).mul ((shift_meas p).comp measurable_snd))
    (shift_int hp' (hx.add hy)) (i.integrable_mul ix iy) (quad_upper hp)
  exact comp.trans_eq (i.integral_fun_mul_eq_mul_integral ix.aestronglyMeasurable
    iy.aestronglyMeasurable)

lemma cut_mean (hp : 0 < p) (hx : MemLp X (ENNReal.ofReal p) μ)
    (hy : MemLp Y (ENNReal.ofReal p) μ) (my : Measurable Y) (ind : IndepFun X Y μ) :
    Integrable (fun ω => cut p (B μ p X) (X ω, Y ω)) μ ∧
    (∫ ω, cut p (B μ p X) (X ω, Y ω) ∂μ) = B μ p X * B μ p Y := by
  let S := {y : ℝ | |y| ≤ 1}
  have ms : MeasurableSet S := measurableSet_le measurable_id.abs measurable_const
  let g := S.indicator (shift p)
  have mg : Measurable g := (shift_meas p).indicator ms
  have ig : Integrable (g ∘ Y) μ := by
    have eq : g ∘ Y = (Y ⁻¹' S).indicator (fun ω => shift p (Y ω)) := by
      ext ω
      simp [g,Set.indicator]
    rw [eq]
    exact (shift_int hp hy).indicator (my ms)
  have ix := shift_int hp hx
  have iy := shift_int hp hy
  have i := ind.comp (shift_meas p) mg
  have eq : (fun ω => cut p (B μ p X) (X ω, Y ω)) =
      (shift p ∘ X) * (g ∘ Y) + fun ω => B μ p X * (shift p (Y ω) - g (Y ω)) := by
    ext ω
    by_cases h : |Y ω| ≤ 1 <;> simp [cut,g,Set.indicator,S,h]
  rw [eq]
  refine ⟨(i.integrable_mul ix ig).add ((iy.sub ig).const_mul _),?_⟩
  change (∫ ω, (shift p ∘ X) ω * (g ∘ Y) ω +
    B μ p X * (shift p (Y ω) - g (Y ω)) ∂μ) = _
  erw [integral_add (i.integrable_mul ix ig) ((iy.sub ig).const_mul (B μ p X)),
    i.integral_fun_mul_eq_mul_integral ix.aestronglyMeasurable ig.aestronglyMeasurable,
    integral_const_mul,integral_sub iy ig]
  simp only [B,Function.comp_apply]
  ring

lemma sym_lower (hp : 2 ≤ p) (h : Sym μ X) (k : Sym μ Y)
    (hx : MemLp X (ENNReal.ofReal p) μ) (hy : MemLp Y (ENNReal.ofReal p) μ)
    (my : Measurable Y) (ind : IndepFun X Y μ) {c : ℝ} (hc : 2 ≤ c) :
    B μ p X * B μ p Y ≤ B μ p (fun ω => c*X ω + B μ p X ^ (2/p)*Y ω) := by
  have hp' : 0 < p := by linarith
  have hb := (sym_basics hp h hx).1
  obtain ⟨iw,he⟩ := cut_mean hp' hx hy my ind
  rw [← he]
  have mc : Measurable (cut p (B μ p X)) :=
    Measurable.ite (measurableSet_le measurable_snd.abs measurable_const)
      (((shift_meas p).comp measurable_fst).mul ((shift_meas p).comp measurable_snd))
      (measurable_const.mul ((shift_meas p).comp measurable_snd))
  exact quad_compare h k ind mc (g := fun u => shift p (c*u.1+B μ p X ^ (2/p)*u.2))
    ((shift_meas p).comp ((measurable_const.mul measurable_fst).add
      (measurable_const.mul measurable_snd))) iw
    (shift_int hp' ((hx.const_mul _).add (hy.const_mul _))) (quad_lower hp hc hb)

lemma sym_family (μ : Measure Ω) [IsProbabilityMeasure μ] (hp : 2 ≤ p) :
    Family μ p (Sym μ) where
  zero := by unfold Sym; rw [neg_zero]; exact IdentDistrib.refl aemeasurable_const
  scale h _ := sym_scale h _
  add h k _ _ ind := sym_add h k ind
  one h hi := (sym_basics hp h hi).1
  raw h hi := (sym_basics hp h hi).2
  upper h k _ _ hi hj ind := sym_upper hp h k hi hj ind
  lower h k _ my hi hj ind _ hc := sym_lower hp h k hi hj my ind hc

theorem symmetric_sums {Z : I → Ω → ℝ} (hp : 2 ≤ p)
    (hg : ∀ i, IdentDistrib (Z i) (-(Z i)) μ μ)
    (hm : ∀ i, Measurable (Z i)) (hx : ∀ i, MemLp (Z i) (ENNReal.ofReal p) μ)
    (ind : iIndepFun Z μ) (s : Finset I) :
    (∀ i ∈ s, Z i =ᵐ[μ] 0) ∨
    ∃ t > (0:ℝ), (∏ i ∈ s, ∫ ω, |1 + Z i ω / t| ^ p ∂μ) = exp p ∧
      (exp 1 - 1) / (2 * exp 2) * t ≤ lpNorm (∑ i ∈ s, Z i) (ENNReal.ofReal p) μ ∧
      lpNorm (∑ i ∈ s, Z i) (ENNReal.ofReal p) μ ≤ exp 1 * t := by
  have hp' : 0 < p := by linarith
  by_cases h : ∀ i ∈ s, Z i =ᵐ[μ] 0
  · exact Or.inl h
  push Not at h
  obtain ⟨t, ht, eq⟩ := scale_exists (sym_family μ hp) hp' hg hx h
  refine Or.inr ⟨t,ht,eq,?_⟩
  simpa only [lowerFactor, ite_eq_left (by linarith : 1 ≤ p)] using
    comparison (sym_family μ hp) hp' hg hm hx ind s ht eq

end SomeBounds.Decoupling.MomentProduct
end
