module

public import SomeBounds.Decoupling.Scalar
public import SomeBounds.Decoupling.HilbertStep
public import SomeBounds.Decoupling.FourTerms
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Conditioning on one of two independent rows

Use a single conditional Rosenthal bound for both rows. The outer
measure may include counting measure over the labels of columns.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal RealInnerProductSpace
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Conditioning

variable {Ω Ψ I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable {μ : Measure Ω} {ν : Measure Ψ}
variable {p A B C D : ℝ}

lemma norm_formula {f : Ω → ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hn : ∀ x, 0 ≤ f x) :
    lpNorm f (ENNReal.ofReal p) μ = (∫ x, f x^p ∂μ)^p⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_of_nonneg (hn _)]

lemma norm_power [IsFiniteMeasure μ] {f : Ω → ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hn : ∀ x, 0 ≤ f x) :
    Integrable (fun x => f x^p) μ := by
  simpa only [Real.norm_of_nonneg (hn _), ENNReal.toReal_ofReal hp.le] using
    hf.integrable_norm_rpow'

lemma mix [IsFiniteMeasure μ] {f g h : Ω → ℝ} {a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : Integrable f μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hh : MemLp h (ENNReal.ofReal p) μ) (hfn : ∀ x, 0 ≤ f x)
    (hgn : ∀ x, 0 ≤ g x) (hhn : ∀ x, 0 ≤ h x)
    (hle : ∀ᵐ x ∂μ, f x ^ p⁻¹ ≤ a * g x + b * h x) :
    (∫ x, f x ∂μ) ^ p⁻¹ ≤ a * (∫ x, g x ^ p ∂μ) ^ p⁻¹ + b * (∫ x, h x ^ p ∂μ) ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hmem : MemLp (a • g + b • h) (ENNReal.ofReal p) μ :=
    (hg.const_smul a).add (hh.const_smul b)
  have hn (x : Ω) : 0 ≤ (a • g + b • h) x :=
    add_nonneg (mul_nonneg ha (hgn x)) (mul_nonneg hb (hhn x))
  have hl : (∫ x, f x ∂μ) ≤ ∫ x, ((a • g + b • h) x)^p ∂μ := by
    refine integral_mono_ae hf (norm_power hp0 hmem hn) ?_
    filter_upwards [hle] with x hx
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hfn x) _) hx hp0.le
    rwa [Real.rpow_inv_rpow (hfn x) hp0.ne'] at h1
  have ht := lpNorm_add_le (hg.const_smul a) (g := b • h)
    (ENNReal.one_le_ofReal.mpr (by linarith))
  rw [lpNorm_const_smul, lpNorm_const_smul, norm_formula hp0 hg hgn,
    norm_formula hp0 hh hhn, norm_formula hp0 hmem hn] at ht
  simp only [coe_nnNorm, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at ht
  exact (Real.rpow_le_rpow (integral_nonneg hfn) hl (inv_nonneg.mpr hp0.le)).trans ht

/-- A real function on the two samples, with a common pointwise bound. -/
structure Bounded (A : ℝ) (f : Ω → Ψ → ℝ) : Prop where
  measurable : Measurable (Function.uncurry f)
  le : ∀ x y, |f x y| ≤ A

variable {f : Ω → Ψ → ℝ} {V : I → Ω → Ψ → ℝ}

def power (ν : Measure Ψ) (p : ℝ) (f : Ω → Ψ → ℝ) (x : Ω) :=
  ∫ y, |f x y| ^ p ∂ν

def total (s : Finset I) (V : I → Ω → Ψ → ℝ) (x : Ω) (y : Ψ) := ∑ i ∈ s, V i x y

lemma Bounded.section_measurable (h : Bounded A f) (x : Ω) : Measurable (f x) :=
  h.measurable.comp (measurable_const.prodMk measurable_id)

lemma Bounded.total (h : ∀ i, Bounded A (V i)) (s : Finset I) : Bounded (s.card • A) (total s V) := by
  constructor
  · exact Finset.measurable_sum s (fun i _ => (h i).measurable)
  · intro x y
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (sum_le_card_nsmul _ _ _ (fun i _ => (h i).le x y))

lemma Bounded.swap (h : Bounded A f) : Bounded A (fun y x => f x y) :=
  ⟨h.measurable.comp measurable_swap, fun y x => h.le x y⟩

omit [MeasurableSpace Ω] in
lemma power_nn (ν : Measure Ψ) (p : ℝ) (f : Ω → Ψ → ℝ) (x : Ω) :
    0 ≤ power ν p f x :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

variable [IsProbabilityMeasure ν]

lemma Bounded.section_lp (h : Bounded A f) (x : Ω) (p : ℝ) :
    MemLp (f x) (ENNReal.ofReal p) ν :=
  MemLp.of_bound (h.section_measurable x).aestronglyMeasurable A
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h.le x y)

lemma Bounded.power_measurable (h : Bounded A f) (ν : Measure Ψ) [IsProbabilityMeasure ν]
    (p : ℝ) : Measurable (power ν p f) := by
  have h1 := (h.measurable.norm.pow_const p).stronglyMeasurable.integral_prod_right' (ν := ν)
  unfold power
  simpa only [Real.norm_eq_abs, Function.uncurry_apply_pair] using h1.measurable

lemma Bounded.power_le (h : Bounded A f) (hp : 0 ≤ p) (x : Ω) :
    power ν p f x ≤ A^p := by
  have hi := Scalar.abs_power_int (h.section_lp (ν := ν) x p) hp le_rfl
  simpa only [power, integral_const, probReal_univ, one_smul] using
    integral_mono hi (integrable_const (A^p))
      (fun y => Real.rpow_le_rpow (abs_nonneg _) (h.le x y) hp)

section
variable [IsFiniteMeasure μ]

lemma Bounded.power_int (h : Bounded A f) (hp : 0 ≤ p) :
    Integrable (power ν p f) μ := by
  refine Integrable.of_bound (h.power_measurable ν p).aestronglyMeasurable (A^p)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (power_nn ν p f x)]
  exact h.power_le hp x

def termSum (ν : Measure Ψ) (p : ℝ) (s : Finset I) (V : I → Ω → Ψ → ℝ) (x : Ω) :=
  ∑ i ∈ s, power ν p (V i) x

omit [IsProbabilityMeasure ν] [MeasurableSpace Ω] in
lemma termSum_nn (ν : Measure Ψ) (p : ℝ) (s : Finset I) (V : I → Ω → Ψ → ℝ) (x : Ω) :
    0 ≤ termSum ν p s V x :=
  sum_nonneg fun i _ => power_nn ν p (V i) x

lemma termSum_root (h : ∀ i, Bounded A (V i)) (s : Finset I) {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) :
    MemLp (fun x => termSum ν q s V x ^ r) (ENNReal.ofReal p) μ := by
  have hm : Measurable (termSum ν q s V) :=
    Finset.measurable_sum s (fun i _ => (h i).power_measurable ν q)
  refine MemLp.of_bound (hm.pow_const r).aestronglyMeasurable ((s.card • (A^q))^r)
    (Filter.Eventually.of_forall fun x => ?_)
  have hn := termSum_nn ν q s V x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
  exact Real.rpow_le_rpow hn (sum_le_card_nsmul _ _ _ (fun i _ => (h i).power_le hq x)) hr

def spread (ν : Measure Ψ) (s : Finset I) (V : I → Ω → Ψ → ℝ) (x : Ω) :=
  Real.sqrt (termSum ν 2 s V x)

lemma spread_lp (h : ∀ i, Bounded A (V i)) (s : Finset I) (p : ℝ) :
    MemLp (spread ν s V) (ENNReal.ofReal p) μ := by
  unfold spread
  simpa only [Real.sqrt_eq_rpow] using termSum_root (μ := μ) (ν := ν) (p := p) h s
    (show (0:ℝ) ≤ 2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)

/-- Conditional Rosenthal. The outer measure need only be finite. -/
theorem conditional (hp : 2 ≤ p) (s : Finset I) (h : ∀ i, Bounded A (V i))
    (hind : ∀ᵐ x ∂μ, iIndepFun (fun i => V i x) ν)
    (hc : ∀ᵐ x ∂μ, ∀ i, ∫ y, V i x y ∂ν = 0) :
    (∫ x, power ν p (total s V) x ∂μ) ^ p⁻¹ ≤
      2 * Real.sqrt p * (∫ x, spread ν s V x ^ p ∂μ) ^ p⁻¹ +
      2*p * (∫ x, termSum ν p s V x ∂μ) ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hh := termSum_root (μ := μ) (ν := ν) (p := p) h s hp0.le (inv_nonneg.mpr hp0.le)
  have hg := spread_lp (μ := μ) (ν := ν) h s p
  have he (x : Ω) : (termSum ν p s V x ^ p⁻¹) ^ p = termSum ν p s V x :=
    Real.rpow_inv_rpow (termSum_nn ν p s V x) hp0.ne'
  have hm := mix (a := 2*Real.sqrt p) (b := 2*p) hp (by positivity) (by positivity)
    (Bounded.power_int (Bounded.total h s) hp0.le) hg hh (power_nn ν p (total s V))
    (fun _ => Real.sqrt_nonneg _) (fun x => Real.rpow_nonneg (termSum_nn ν p s V x) _)
  simp only [he] at hm
  apply hm
  filter_upwards [hind, hc] with x hx hcx
  have ht := Scalar.rosenthal hp (fun i => (h i).section_lp (ν := ν) x p)
    (fun i => (h i).section_measurable x) hx hcx s
  simpa only [power, total, spread, termSum, Real.rpow_two, sq_abs] using ht

end

lemma scaled_sum (hp : 0 < p) {a : ℝ} {f : J → ℝ} (ha : 0 ≤ a) (hf : ∀ j, 0 ≤ f j)
    (s : Finset J) :
    (∑ j ∈ s, (a * f j ^ p⁻¹) ^ p) ^ p⁻¹ = a * (∑ j ∈ s, f j) ^ p⁻¹ := by
  have he (j : J) : (a * f j ^ p⁻¹) ^ p = a^p * f j := by
    rw [Real.mul_rpow ha (Real.rpow_nonneg (hf j) _), Real.rpow_inv_rpow (hf j) hp.ne']
  simp only [he, ← mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg ha _) (sum_nonneg fun j _ => hf j),
    Real.rpow_rpow_inv ha hp.ne']

lemma sum_mix {f g h : J → ℝ} {a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j) (hh : ∀ j, 0 ≤ h j)
    (hle : ∀ j, f j ^ p⁻¹ ≤ a * g j ^ p⁻¹ + b * h j ^ p⁻¹) (s : Finset J) :
    (∑ j ∈ s, f j) ^ p⁻¹ ≤ a * (∑ j ∈ s, g j) ^ p⁻¹ + b * (∑ j ∈ s, h j) ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have ht := Real.Lp_add_le_of_nonneg s (f := fun j => a * g j ^ p⁻¹)
    (g := fun j => b * h j ^ p⁻¹) (show 1 ≤ p by linarith)
    (fun j _ => mul_nonneg ha (Real.rpow_nonneg (hg j) _))
    (fun j _ => mul_nonneg hb (Real.rpow_nonneg (hh j) _))
  simp only [one_div] at ht
  rw [scaled_sum hp0 ha hg, scaled_sum hp0 hb hh] at ht
  refine le_trans (Real.rpow_le_rpow (sum_nonneg fun j _ => hf j) ?_ (inv_nonneg.mpr hp0.le)) ht
  refine sum_le_sum fun j _ => ?_
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hf j) _) (hle j) hp0.le
  rwa [Real.rpow_inv_rpow (hf j) hp0.ne'] at h1

variable [IsProbabilityMeasure μ]

lemma Bounded.power_prod (h : Bounded A f) (hp : 0 ≤ p) :
    Integrable (fun z : Ω × Ψ => |f z.1 z.2| ^ p) (μ.prod ν) := by
  have hm : Measurable (fun z : Ω × Ψ => |f z.1 z.2| ^ p) := by
    simpa only [Function.uncurry, Real.norm_eq_abs] using h.measurable.norm.pow_const p
  refine Integrable.of_bound hm.aestronglyMeasurable (A^p)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (h.le z.1 z.2) hp

lemma Bounded.swap_integral (h : Bounded A f) (hp : 0 ≤ p) :
    (∫ x, power ν p f x ∂μ) = ∫ y, power μ p (fun y x => f x y) y ∂ν := by
  unfold power
  exact integral_integral_swap (h.power_prod hp)

variable {H : I → J → Ω → Ψ → ℝ}

def column (s : Finset I) (H : I → J → Ω → Ψ → ℝ) (j : J) (x : Ω) (y : Ψ) :=
  ∑ i ∈ s, H i j x y

def entries (H : I → J → Ω → Ψ → ℝ) (j : J) (i : I) (y : Ψ) (x : Ω) := H i j x y

def entryMass (μ : Measure Ω) (ν : Measure Ψ) (p : ℝ) (s : Finset I) (t : Finset J)
    (H : I → J → Ω → Ψ → ℝ) :=
  ∑ j ∈ t, ∫ y, termSum μ p s (entries H j) y ∂ν

def columnMass (μ : Measure Ω) (ν : Measure Ψ) (p : ℝ) (s : Finset I) (t : Finset J)
    (H : I → J → Ω → Ψ → ℝ) :=
  ∑ j ∈ t, ∫ y, spread μ s (entries H j) y ^ p ∂ν

/-- Apply the conditional estimate with the two samples interchanged,
then use Minkowski to sum over the column labels. -/
theorem column_estimate (hp : 2 ≤ p) (s : Finset I) (t : Finset J)
    (h : ∀ i j, Bounded A (H i j))
    (hind : ∀ j, ∀ᵐ y ∂ν, iIndepFun (fun i => entries H j i y) μ)
    (hc : ∀ j, ∀ᵐ y ∂ν, ∀ i, ∫ x, H i j x y ∂μ = 0) :
    (∫ x, termSum ν p t (column s H) x ∂μ) ^ p⁻¹ ≤
      2 * Real.sqrt p * columnMass μ ν p s t H ^ p⁻¹ +
      2*p * entryMass μ ν p s t H ^ p⁻¹ := by
  have hp0 : 0 ≤ p := by linarith
  have hb (j : J) : Bounded (s.card • A) (column s H j) :=
    Bounded.total (fun i => h i j) s
  have he (j : J) (i : I) : Bounded A (entries H j i) := (h i j).swap
  have ha (j : J) := conditional hp s (he j) (hind j) (hc j)
  unfold termSum
  rw [integral_finsetSum _ (fun j _ => (hb j).power_int hp0)]
  unfold columnMass entryMass
  apply sum_mix hp (by positivity) (by positivity)
  · exact fun j => integral_nonneg (power_nn ν p (column s H j))
  · exact fun j => integral_nonneg fun y => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  · exact fun j => integral_nonneg (termSum_nn μ p s (entries H j))
  · intro j
    rw [(hb j).swap_integral hp0]
    exact ha j

lemma cap_power {a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : a ≤ b) :
    a^p ≤ b^(p-2) * a^2 := by
  rw [Scalar.split_sq hp ha, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hb (by linarith)) (sq_nonneg _)

lemma termSum_int (h : ∀ i, Bounded A (V i)) (hp : 0 ≤ p) (s : Finset I) :
    Integrable (termSum ν p s V) μ :=
  integrable_finsetSum s (fun i _ => (h i).power_int hp)

lemma entryMass_le (hp : 2 ≤ p) (s : Finset I) (t : Finset J)
    (h : ∀ i j, Bounded A (H i j)) :
    entryMass μ ν p s t H ≤ A^(p-2) * entryMass μ ν 2 s t H := by
  have hp0 : 0 ≤ p := by linarith
  have he (j : J) (i : I) : Bounded A (entries H j i) := (h i j).swap
  unfold entryMass
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← integral_const_mul]
  refine integral_mono (termSum_int (he j) hp0 s) ((termSum_int (he j) (by norm_num) s).const_mul _)
    fun y => ?_
  unfold termSum
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold power
  rw [← integral_const_mul]
  have hi := (he j i).section_lp (ν := μ) y p
  refine integral_mono (Scalar.abs_power_int hi hp0 le_rfl)
    ((Scalar.abs_power_int hi (by norm_num) hp).const_mul _) fun x => ?_
  rw [Real.rpow_two]
  exact cap_power hp (abs_nonneg _) ((he j i).le y x)

lemma columnMass_le (hp : 2 ≤ p) (s : Finset I) (t : Finset J)
    (h : ∀ i j, Bounded A (H i j))
    (hb : ∀ j, ∀ᵐ y ∂ν, spread μ s (entries H j) y ≤ B) :
    columnMass μ ν p s t H ≤ B^(p-2) * entryMass μ ν 2 s t H := by
  have hp0 : 0 < p := by linarith
  have he (j : J) (i : I) : Bounded A (entries H j i) := (h i j).swap
  unfold columnMass entryMass
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← integral_const_mul]
  have hi := norm_power hp0 (spread_lp (μ := ν) (ν := μ) (he j) s p)
    (fun y => Real.sqrt_nonneg _)
  refine integral_mono_ae hi ((termSum_int (he j) (by norm_num) s).const_mul _) ?_
  filter_upwards [hb j] with y hy
  have ht := cap_power hp (show 0 ≤ spread μ s (entries H j) y from Real.sqrt_nonneg _) hy
  unfold spread at ht
  rw [Real.sq_sqrt (termSum_nn μ 2 s (entries H j) y)] at ht
  exact ht

def statistic (s : Finset I) (t : Finset J) (H : I → J → Ω → Ψ → ℝ) (z : Ω × Ψ) :=
  ∑ j ∈ t, ∑ i ∈ s, H i j z.1 z.2

/-- The two conditional scalar estimates reduce the moment bound to a
moment estimate for the conditional standard deviation. -/
lemma moment_of_spread {s : Finset I} {t : Finset J}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ i j, Bounded A (H i j))
    (hi : ∀ j, ∀ᵐ y ∂ν, iIndepFun (fun i => entries H j i y) μ)
    (hci : ∀ j, ∀ᵐ y ∂ν, ∀ i, ∫ x, H i j x y ∂μ = 0)
    (hj : ∀ᵐ x ∂μ, iIndepFun (fun j => column s H j x) ν)
    (hcj : ∀ᵐ x ∂μ, ∀ j, ∫ y, column s H j x y ∂ν = 0)
    (hb : ∀ j, ∀ᵐ y ∂ν, spread μ s (entries H j) y ≤ B)
    (hv : entryMass μ ν 2 s t H ≤ C^2)
    (hw : ∀ p : ℝ, 2 ≤ p → (∫ x, spread ν t (column s H) x ^ p ∂μ)^p⁻¹ ≤
      Real.sqrt ((p*B)^2 + Real.exp 2 * (5*C^2 + 2*p*D^2))) :
    FourTerms.MomentBound (μ.prod ν) (statistic s t H) 90 C D B A := by
  intro p hp
  have hp0 : 0 ≤ p := by linarith
  have hc (j : J) : Bounded (s.card • A) (column s H j) :=
    Bounded.total (fun i => h i j) s
  have hstat := (Bounded.total hc t).power_prod (μ := μ) (ν := ν) hp0
  refine ⟨hstat, ?_⟩
  change (∫ z, |total t (column s H) z.1 z.2| ^ p ∂μ.prod ν)^p⁻¹ ≤ _
  rw [integral_prod _ hstat]
  apply FourTerms.assemble hp hC hD hB hA (conditional hp t hc hj hcj)
    (hw p hp) (column_estimate hp s t h hi hci)
  · exact sum_nonneg fun j _ => integral_nonneg fun y => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  · exact (columnMass_le hp s t h hb).trans
      (mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hB _))
  · exact sum_nonneg fun j _ => integral_nonneg (termSum_nn μ p s (entries H j))
  · exact (entryMass_le hp s t h).trans (mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hA _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {U : I → Ω → E}

/-- Represent the conditional standard deviation by the norm of a sum of
independent centered row vectors. Only an almost sure identity is required. -/
theorem moment_of_rows {s : Finset I} {t : Finset J}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ i j, Bounded A (H i j))
    (hi : ∀ j, ∀ᵐ y ∂ν, iIndepFun (fun i => entries H j i y) μ)
    (hci : ∀ j, ∀ᵐ y ∂ν, ∀ i, ∫ x, H i j x y ∂μ = 0)
    (hj : ∀ᵐ x ∂μ, iIndepFun (fun j => column s H j x) ν)
    (hcj : ∀ᵐ x ∂μ, ∀ j, ∫ y, column s H j x y ∂ν = 0)
    (hb : ∀ j, ∀ᵐ y ∂ν, spread μ s (entries H j) y ≤ B)
    (hv : entryMass μ ν 2 s t H ≤ C^2)
    (hm : ∀ i, Measurable (U i)) (hu : ∀ i x, ‖U i x‖ ≤ B)
    (hc : ∀ i z, ∫ x, ⟪U i x,z⟫ ∂μ = 0) (hind : iIndepFun U μ)
    (hv' : ∑ i ∈ s, ∫ x, ‖U i x‖^2 ∂μ ≤ C^2)
    (hd : ∀ w : E, ∑ i ∈ s, ∫ x, ⟪U i x,w⟫^2 ∂μ ≤ D^2*‖w‖^2)
    (he : ∀ᵐ x ∂μ, spread ν t (column s H) x = ‖∑ i ∈ s, U i x‖) :
    FourTerms.MomentBound (μ.prod ν) (statistic s t H) 90 C D B A := by
  refine moment_of_spread hA hB hC hD h hi hci hj hcj hb hv fun p hp => ?_
  have heq : (∫ x, spread ν t (column s H) x ^ p ∂μ) =
      ∫ x, ‖∑ i ∈ s, U i x‖ ^ p ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [he] with x hx
    rw [hx]
  rw [heq]
  exact HilbertStep.moment hp hB hm hu hc hind hv' hd

end SomeBounds.Decoupling.Conditioning
