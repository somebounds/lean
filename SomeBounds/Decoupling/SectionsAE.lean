module

public import SomeBounds.Decoupling.Sections

/-!
# Order-two four-term bounds with a.e. uniform bound and bilinear supremum (Item 14)

Closes the two textbook interface steps from Giné, Latała, and Zinn (2000, Theorem 3.3, p. 19;
de la Peña–Giné §4.1.3):
1. Equivalence between the Hilbert-space operator inequality in `Kernels.Assumptions` and the
   textbook bilinear supremum `|∑ i j, E[h_{ij}(X_i, Y_j) f_i(X_i) g_j(Y_j)]| ≤ D` over
   `∑ i, E[f_i(X_i)^2] ≤ 1` and `∑ j, E[g_j(Y_j)^2] ≤ 1`.
2. Reduction of an almost-everywhere uniform bound `|h_{ij}(X_i, Y_j)| ≤ A` to a pointwise
   bounded representative by clamping to `[-A, A]` and applying Fubini.
-/

open Finset MeasureTheory ProbabilityTheory SomeBounds.Decoupling.Conditioning
open scoped Classical ENNReal RealInnerProductSpace
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Kernels

variable {Ω Ψ S T I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable [MeasurableSpace S] [MeasurableSpace T] [Fintype I] [Fintype J]
variable {μ : Measure Ω} {ν : Measure Ψ} {Q : J → Measure T}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [∀ j, IsProbabilityMeasure (Q j)]
variable {p A B C D : ℝ}
variable {k : I → J → S → T → ℝ} {X : I → Ω → S} {Y : J → Ψ → T}

/-- Clamp a kernel pointwise to `[-A, A]`. -/
def clip (A : ℝ) (k : I → J → S → T → ℝ) (i : I) (j : J) (u : S) (v : T) : ℝ :=
  max (-A) (min A (k i j u v))

omit [MeasurableSpace Ω] [MeasurableSpace Ψ] [MeasurableSpace S] [MeasurableSpace T]
  [Fintype I] [Fintype J] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [∀ j, IsProbabilityMeasure (Q j)] in
lemma clip_abs_le (hA : 0 ≤ A) (i : I) (j : J) (u : S) (v : T) :
    |clip A k i j u v| ≤ A := by
  rw [clip, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit [MeasurableSpace Ω] [MeasurableSpace Ψ] [MeasurableSpace S] [MeasurableSpace T]
  [Fintype I] [Fintype J] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [∀ j, IsProbabilityMeasure (Q j)] in
lemma clip_eq_of_abs_le {i : I} {j : J} {u : S} {v : T} (h : |k i j u v| ≤ A) :
    clip A k i j u v = k i j u v := by
  have ⟨h1, h2⟩ := abs_le.mp h
  rw [clip, min_eq_right h2, max_eq_right h1]

omit [MeasurableSpace Ω] [MeasurableSpace Ψ] [Fintype I] [Fintype J]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [∀ j, IsProbabilityMeasure (Q j)] in
lemma clip_bounded (hA : 0 ≤ A) (hm : ∀ i j, Measurable (Function.uncurry (k i j)))
    (i : I) (j : J) : Bounded A (clip A k i j) where
  measurable := measurable_const.max (measurable_const.min (hm i j))
  le u v := clip_abs_le hA i j u v

/-- Textbook bilinear supremum condition for the operator-norm scale `D` in
Giné–Latała–Zinn (2000), Theorem 3.3. -/
def BilinearBound (μ : Measure Ω) (ν : Measure Ψ) (X : I → Ω → S) (Y : J → Ψ → T)
    (k : I → J → S → T → ℝ) (D : ℝ) : Prop :=
  ∀ (f : I → S → ℝ) (g : J → T → ℝ),
    (∀ i, Measurable (f i)) → (∀ j, Measurable (g j)) →
    (∀ i, Integrable (fun x => (f i (X i x)) ^ 2) μ) →
    (∀ j, Integrable (fun y => (g j (Y j y)) ^ 2) ν) →
    (∑ i, ∫ x, (f i (X i x)) ^ 2 ∂μ ≤ 1) →
    (∑ j, ∫ y, (g j (Y j y)) ^ 2 ∂ν ≤ 1) →
    |∑ i, ∑ j, ∫ z, k i j (X i z.1) (Y j z.2) * f i (X i z.1) * g j (Y j z.2) ∂(μ.prod ν)| ≤ D

omit [IsProbabilityMeasure μ] in
/-- Combined finite-sum and integral Cauchy–Schwarz via elementary AM–GM. -/
private lemma sum_integral_mul_le {a b : I → Ω → ℝ}
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (ha2 : ∀ i, Integrable (fun x => (a i x) ^ 2) μ)
    (hb2 : ∀ i, Integrable (fun x => (b i x) ^ 2) μ) :
    |∑ i, ∫ x, a i x * b i x ∂μ| ≤
      Real.sqrt (∑ i, ∫ x, (a i x) ^ 2 ∂μ) * Real.sqrt (∑ i, ∫ x, (b i x) ^ 2 ∂μ) := by
  let Sa := ∑ i, ∫ x, (a i x) ^ 2 ∂μ
  let Sb := ∑ i, ∫ x, (b i x) ^ 2 ∂μ
  have hSa : 0 ≤ Sa := sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hSb : 0 ≤ Sb := sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hterm (t : ℝ) (ht : 0 < t) :
      2 * |∑ i, ∫ x, a i x * b i x ∂μ| ≤ t * Sa + t⁻¹ * Sb := by
    have hprod (i : I) : Integrable (fun x => |a i x * b i x|) μ := by
      have hdom : Integrable (fun x => (a i x) ^ 2 + (b i x) ^ 2) μ := (ha2 i).add (hb2 i)
      refine hdom.mono' (continuous_abs.measurable.comp ((ha i).mul (hb i))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      nlinarith [sq_nonneg (|a i x| - |b i x|), sq_abs (a i x), sq_abs (b i x)]
    have hbound (i : I) :
        2 * ∫ x, |a i x * b i x| ∂μ ≤
          t * ∫ x, (a i x) ^ 2 ∂μ + t⁻¹ * ∫ x, (b i x) ^ 2 ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((ha2 i).const_mul t) ((hb2 i).const_mul t⁻¹)]
      refine integral_mono ((hprod i).const_mul 2)
        (((ha2 i).const_mul t).add ((hb2 i).const_mul t⁻¹)) fun x => ?_
      rw [abs_mul]
      have hsq : 0 ≤ (Real.sqrt t * |a i x| - Real.sqrt t⁻¹ * |b i x|) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
        rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
      have hexp : (Real.sqrt t * |a i x| - Real.sqrt t⁻¹ * |b i x|) ^ 2 =
          t * (a i x) ^ 2 - 2 * (|a i x| * |b i x|) + t⁻¹ * (b i x) ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (inv_nonneg.mpr ht.le),
          sq_abs, sq_abs]
        have hmid : 2 * (Real.sqrt t * |a i x|) * (Real.sqrt t⁻¹ * |b i x|) =
            2 * (Real.sqrt t * Real.sqrt t⁻¹) * (|a i x| * |b i x|) := by ring
        rw [hmid, hmul, mul_one]
      linarith
    calc
      2 * |∑ i, ∫ x, a i x * b i x ∂μ|
          ≤ 2 * ∑ i, |∫ x, a i x * b i x ∂μ| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * ∑ i, ∫ x, |a i x * b i x| ∂μ :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum fun i _ => abs_integral_le_integral_abs) (by norm_num)
      _ = ∑ i, 2 * ∫ x, |a i x * b i x| ∂μ := mul_sum _ _ _
      _ ≤ ∑ i, (t * ∫ x, (a i x) ^ 2 ∂μ + t⁻¹ * ∫ x, (b i x) ^ 2 ∂μ) :=
            sum_le_sum fun i _ => hbound i
      _ = t * Sa + t⁻¹ * Sb := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  by_cases hSa0 : Sa = 0
  · have hzero : |∑ i, ∫ x, a i x * b i x ∂μ| ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set t := (Sb + 1) / |∑ i, ∫ x, a i x * b i x ∂μ|
      have ht : 0 < t := div_pos (by linarith) hpos
      have h := hterm t ht
      rw [hSa0, mul_zero, zero_add] at h
      have htinv : t⁻¹ * Sb = |∑ i, ∫ x, a i x * b i x ∂μ| * (Sb / (Sb + 1)) := by
        unfold t
        field_simp
      have hfrac : Sb / (Sb + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    exact hzero.trans (by positivity)
  · by_cases hSb0 : Sb = 0
    · have hzero : |∑ i, ∫ x, a i x * b i x ∂μ| ≤ 0 := by
        by_contra hpos
        push Not at hpos
        set t := |∑ i, ∫ x, a i x * b i x ∂μ| / (Sa + 1)
        have ht : 0 < t := div_pos hpos (by linarith)
        have h := hterm t ht
        rw [hSb0, mul_zero, add_zero] at h
        have hmul : t * Sa = |∑ i, ∫ x, a i x * b i x ∂μ| * (Sa / (Sa + 1)) := by
          unfold t; ring
        have hfrac : Sa / (Sa + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        nlinarith
      exact hzero.trans (by positivity)
    · have hSap : 0 < Sa := lt_of_le_of_ne hSa (Ne.symm hSa0)
      have hSbp : 0 < Sb := lt_of_le_of_ne hSb (Ne.symm hSb0)
      set t := Real.sqrt Sb / Real.sqrt Sa
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hSbp) (Real.sqrt_pos.mpr hSap)
      have h := hterm t ht
      have heq : t * Sa + t⁻¹ * Sb = 2 * (Real.sqrt Sa * Real.sqrt Sb) := by
        have hsa : Real.sqrt Sa ≠ 0 := (Real.sqrt_pos.mpr hSap).ne'
        have hsb : Real.sqrt Sb ≠ 0 := (Real.sqrt_pos.mpr hSbp).ne'
        unfold t
        field_simp
        rw [Real.sq_sqrt hSa, Real.sq_sqrt hSb]
        ring
      linarith

omit [∀ j, IsProbabilityMeasure (Q j)] in
private lemma prod_bilinear_eq (hA : 0 ≤ A) (hk : ∀ i j, Bounded A (k i j))
    (hx : ∀ i, Measurable (X i)) (hy : ∀ j, MeasurePreserving (Y j) ν (Q j))
    {f : I → S → ℝ} {g : J → T → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ j, Measurable (g j))
    (hf2 : ∀ i, Integrable (fun x => (f i (X i x)) ^ 2) μ)
    (hg2 : ∀ j, Integrable (fun y => (g j (Y j y)) ^ 2) ν) :
    (∑ i, ∑ j, ∫ z, k i j (X i z.1) (Y j z.2) * f i (X i z.1) * g j (Y j z.2) ∂(μ.prod ν)) =
      ∑ i, ∫ x, pairing k Q i (X i x) (vector Q g) * f i (X i x) ∂μ := by
  have hg_mem (j : J) : MemLp (g j) 2 (Q j) := by
    rw [memLp_two_iff_integrable_sq (hg j).aestronglyMeasurable]
    have hq : Integrable (fun v => (g j v) ^ 2) (Measure.map (Y j) ν) :=
      (integrable_map_measure (((hg j).pow_const 2).aestronglyMeasurable)
        (hy j).measurable.aemeasurable).mpr (hg2 j)
    rwa [(hy j).map_eq] at hq
  have hint_prod (i : I) (j : J) :
      Integrable (fun z : Ω × Ψ => k i j (X i z.1) (Y j z.2) * f i (X i z.1) * g j (Y j z.2))
        (μ.prod ν) := by
    have hdom : Integrable (fun z : Ω × Ψ =>
        A * ((f i (X i z.1)) ^ 2 + (g j (Y j z.2)) ^ 2)) (μ.prod ν) :=
      (((hf2 i).comp_fst ν).add ((hg2 j).comp_snd μ)).const_mul A
    have hmeas : Measurable (fun z : Ω × Ψ =>
        k i j (X i z.1) (Y j z.2) * f i (X i z.1) * g j (Y j z.2)) :=
      (((hk i j).measurable.comp ((hx i).prodMap (hy j).measurable)).mul
        ((hf i).comp ((hx i).comp measurable_fst))).mul
        ((hg j).comp ((hy j).measurable.comp measurable_snd))
    refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hk_le : |k i j (X i z.1) (Y j z.2)| ≤ A := (hk i j).le _ _
    have hfg : |f i (X i z.1)| * |g j (Y j z.2)| ≤ (f i (X i z.1)) ^ 2 + (g j (Y j z.2)) ^ 2 := by
      nlinarith [sq_nonneg (|f i (X i z.1)| - |g j (Y j z.2)|),
        sq_abs (f i (X i z.1)), sq_abs (g j (Y j z.2))]
    calc
      |k i j (X i z.1) (Y j z.2)| * |f i (X i z.1)| * |g j (Y j z.2)|
          = |k i j (X i z.1) (Y j z.2)| * (|f i (X i z.1)| * |g j (Y j z.2)|) := mul_assoc _ _ _
      _ ≤ A * ((f i (X i z.1)) ^ 2 + (g j (Y j z.2)) ^ 2) :=
            mul_le_mul hk_le hfg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA
  refine sum_congr rfl fun i _ => ?_
  have hinner (j : J) :
      (∫ z, k i j (X i z.1) (Y j z.2) * f i (X i z.1) * g j (Y j z.2) ∂(μ.prod ν)) =
        ∫ x, (∫ v, k i j (X i x) v * g j v ∂Q j) * f i (X i x) ∂μ := by
    rw [integral_prod _ (hint_prod i j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hrew : (fun y => k i j (X i x) (Y j y) * f i (X i x) * g j (Y j y)) =
        fun y => (k i j (X i x) (Y j y) * g j (Y j y)) * f i (X i x) := by
      ext y; ring
    rw [hrew, integral_mul_const]
    congr 1
    exact law (hy j) (((hk i j).section_measurable (X i x)).mul (hg j))
  have hint_x (j : J) :
      Integrable (fun x => (∫ v, k i j (X i x) v * g j v ∂Q j) * f i (X i x)) μ := by
    have h1 := (hint_prod i j).integral_prod_left
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hrew : (fun y => k i j (X i x) (Y j y) * f i (X i x) * g j (Y j y)) =
        fun y => (k i j (X i x) (Y j y) * g j (Y j y)) * f i (X i x) := by
      ext y; ring
    rw [hrew, integral_mul_const]
    congr 1
    exact law (hy j) (((hk i j).section_measurable (X i x)).mul (hg j))
  simp_rw [hinner]
  rw [← integral_finsetSum _ (fun j _ => hint_x j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← sum_mul]
  congr 1
  unfold pairing
  refine sum_congr rfl fun j _ => integral_congr_ae ?_
  filter_upwards [asL2_ae (hg_mem j)] with v hv
  change k i j (X i x) v * g j v = k i j (X i x) v * (asL2 (Q j) (g j) v)
  rw [hv]

omit [MeasurableSpace Ω] [MeasurableSpace Ψ] [Fintype I]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma pairing_measurable (hk : ∀ i j, Bounded A (k i j)) (i : I) (w : Space Q) :
    Measurable (fun u : S => pairing k Q i u w) := by
  unfold pairing
  refine Finset.measurable_sum _ fun j _ => ?_
  have hm : Measurable (fun z : S × T => k i j z.1 z.2 * w j z.2) :=
    (hk i j).measurable.mul ((Lp.stronglyMeasurable (w j)).measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace Ω] [MeasurableSpace Ψ] [Fintype I]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma pairing_abs_le (hk : ∀ i j, Bounded A (k i j)) (i : I) (w : Space Q)
    (u : S) : |pairing k Q i u w| ≤ A * ∑ j, ∫ v, |w j v| ∂Q j := by
  unfold pairing
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  have hw_int : Integrable (fun v => |w j v|) (Q j) :=
    ((Lp.memLp (w j)).integrable (by norm_num)).abs
  have hm : Measurable (fun v => |k i j u v * w j v|) :=
    continuous_abs.measurable.comp
      (((hk i j).section_measurable u).mul (Lp.stronglyMeasurable (w j)).measurable)
  have hint : Integrable (fun v => |k i j u v * w j v|) (Q j) :=
    (hw_int.const_mul A).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hk i j).le u v) (abs_nonneg _))
  exact integral_mono hint (hw_int.const_mul A) fun v => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hk i j).le u v) (abs_nonneg _)

omit [MeasurableSpace Ψ] [Fintype I] [IsProbabilityMeasure ν] in
private lemma pairing_sq_integrable (hA : 0 ≤ A) (hk : ∀ i j, Bounded A (k i j))
    (hx : ∀ i, Measurable (X i)) (i : I) (w : Space Q) :
    Integrable (fun x => pairing k Q i (X i x) w ^ 2) μ := by
  set M := A * ∑ j, ∫ v, |w j v| ∂Q j
  have hM : 0 ≤ M := mul_nonneg hA (sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
  refine (integrable_const (M ^ 2)).mono'
    (((pairing_measurable hk i w).comp (hx i)).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (pairing_abs_le hk i w (X i x)) 2

/-- Exact equivalence between the Hilbert-space operator inequality `(4)` in `Sections.lean`
and the textbook bilinear supremum over unit-`L²` test families in Giné–Latała–Zinn Thm 3.3. -/
theorem operator_iff_bilinear (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hk : ∀ i j, Bounded A (k i j)) (hx : ∀ i, Measurable (X i))
    (hy : ∀ j, MeasurePreserving (Y j) ν (Q j)) :
    (∀ w : Space Q, ∑ i, ∫ x, pairing k Q i (X i x) w ^ 2 ∂μ ≤ D ^ 2 * ‖w‖ ^ 2) ↔
      BilinearBound μ ν X Y k D := by
  constructor
  · intro hop f g hf hg hf2 hg2 hf1 hg1
    rw [prod_bilinear_eq hA hk hx hy hf hg hf2 hg2]
    have hg_mem (j : J) : MemLp (g j) 2 (Q j) := by
      rw [memLp_two_iff_integrable_sq (hg j).aestronglyMeasurable]
      have hq : Integrable (fun v => (g j v) ^ 2) (Measure.map (Y j) ν) :=
        (integrable_map_measure (((hg j).pow_const 2).aestronglyMeasurable)
          (hy j).measurable.aemeasurable).mpr (hg2 j)
      rwa [(hy j).map_eq] at hq
    have hw_norm : ‖vector Q g‖ ^ 2 ≤ 1 := by
      rw [vector_sq hg_mem]
      refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) hg1
      exact (law (hy j) ((hg j).pow_const 2)).symm
    have hcs := sum_integral_mul_le (μ := μ)
      (a := fun i x => pairing k Q i (X i x) (vector Q g))
      (b := fun i x => f i (X i x))
      (fun i => (pairing_measurable hk i (vector Q g)).comp (hx i))
      (fun i => (hf i).comp (hx i))
      (fun i => pairing_sq_integrable hA hk hx i (vector Q g))
      hf2
    have hleft : Real.sqrt (∑ i, ∫ x, pairing k Q i (X i x) (vector Q g) ^ 2 ∂μ) ≤ D := by
      refine (Real.sqrt_le_sqrt ((hop (vector Q g)).trans
        (mul_le_of_le_one_right (sq_nonneg D) hw_norm))).trans ?_
      rw [Real.sqrt_sq hD]
    have hright : Real.sqrt (∑ i, ∫ x, (f i (X i x)) ^ 2 ∂μ) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hf1
    exact hcs.trans (by
      simpa only [mul_one] using
        mul_le_mul hleft hright (Real.sqrt_nonneg _) hD)
  · intro hbil w
    set Sw := ∑ i, ∫ x, pairing k Q i (X i x) w ^ 2 ∂μ
    have hSw0 : 0 ≤ Sw := sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
    by_cases hSw : Sw = 0
    · rw [hSw]; positivity
    have hSw_pos : 0 < Sw := lt_of_le_of_ne hSw0 (Ne.symm hSw)
    by_cases hw0 : ‖w‖ = 0
    · have hwz : w = 0 := norm_eq_zero.mp hw0
      exfalso; apply hSw
      refine sum_eq_zero fun i _ => integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have hp0 : pairing k Q i (X i x) w = 0 := by
        rw [hwz]; unfold pairing
        refine sum_eq_zero fun j _ => integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (Q j)] with v hv
        change k i j (X i x) v * ((0 : Lp ℝ 2 (Q j)) v) = 0
        rw [hv, Pi.zero_apply, mul_zero]
      rw [hp0, zero_pow (by norm_num)]
      rfl
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    let f : I → S → ℝ := fun i u => pairing k Q i u w / Real.sqrt Sw
    let g : J → T → ℝ := fun j v => w j v / ‖w‖
    have hf : ∀ i, Measurable (f i) := fun i => (pairing_measurable hk i w).div_const _
    have hg : ∀ j, Measurable (g j) := fun j => (Lp.stronglyMeasurable (w j)).measurable.div_const _
    have hf2 : ∀ i, Integrable (fun x => (f i (X i x)) ^ 2) μ := fun i => by
      have heq : (fun x => (f i (X i x)) ^ 2) = fun x => pairing k Q i (X i x) w ^ 2 / Sw := by
        ext x; simp only [f, div_pow, Real.sq_sqrt hSw0]
      rw [heq]
      exact (pairing_sq_integrable hA hk hx i w).div_const Sw
    have hg2 : ∀ j, Integrable (fun y => (g j (Y j y)) ^ 2) ν := fun j => by
      have hq : Integrable (fun v => (g j v) ^ 2) (Q j) := by
        have heq : (fun v => (g j v) ^ 2) = fun v => (w j v) ^ 2 / ‖w‖ ^ 2 := by
          ext v; simp only [g, div_pow]
        rw [heq]
        exact ((Lp.memLp (w j)).integrable_sq).div_const (‖w‖ ^ 2)
      exact (hy j).integrable_comp_of_integrable hq
    have hf1 : ∑ i, ∫ x, (f i (X i x)) ^ 2 ∂μ ≤ 1 := by
      have heq (i : I) : (∫ x, (f i (X i x)) ^ 2 ∂μ) =
          (∫ x, pairing k Q i (X i x) w ^ 2 ∂μ) / Sw := by
        have h1 : (fun x => (f i (X i x)) ^ 2) = fun x => pairing k Q i (X i x) w ^ 2 / Sw := by
          ext x; simp only [f, div_pow, Real.sq_sqrt hSw0]
        rw [h1, integral_div]
      simp_rw [heq, ← sum_div]
      change Sw / Sw ≤ 1
      rw [div_self hSw_pos.ne']
    have hg1 : ∑ j, ∫ y, (g j (Y j y)) ^ 2 ∂ν ≤ 1 := by
      have heq (j : J) : (∫ y, (g j (Y j y)) ^ 2 ∂ν) = (∫ v, (w j v) ^ 2 ∂Q j) / ‖w‖ ^ 2 := by
        rw [law (hy j) ((hg j).pow_const 2)]
        have h1 : (fun v => (g j v) ^ 2) = fun v => (w j v) ^ 2 / ‖w‖ ^ 2 := by
          ext v; simp only [g, div_pow]
        rw [h1, integral_div]
      have hnorm_sq : ∑ j, ∫ v, (w j v) ^ 2 ∂Q j = ‖w‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine sum_congr rfl fun j _ => ?_
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [Real.inner_apply, sq]
      simp_rw [heq, ← sum_div, hnorm_sq, div_self (pow_ne_zero 2 hw_pos.ne')]
      exact le_rfl
    have hb := hbil f g hf hg hf2 hg2 hf1 hg1
    rw [prod_bilinear_eq hA hk hx hy hf hg hf2 hg2] at hb
    have hvg : ∀ i x, pairing k Q i (X i x) (vector Q g) = pairing k Q i (X i x) w / ‖w‖ := by
      intro i x
      have hg_mem (j : J) : MemLp (g j) 2 (Q j) := by
        have hq : Integrable (fun v => (g j v) ^ 2) (Q j) := by
          have h1 : (fun v => (g j v) ^ 2) = fun v => (w j v) ^ 2 / ‖w‖ ^ 2 := by
            ext v; simp only [g, div_pow]
          rw [h1]
          exact ((Lp.memLp (w j)).integrable_sq).div_const (‖w‖ ^ 2)
        exact (memLp_two_iff_integrable_sq (hg j).aestronglyMeasurable).mpr hq
      unfold pairing
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [asL2_ae (hg_mem j)] with v hv
      change k i j (X i x) v * (asL2 (Q j) (g j) v) = k i j (X i x) v * w j v / ‖w‖
      rw [hv]; simp only [g]; ring
    have heval : (∑ i, ∫ x, pairing k Q i (X i x) (vector Q g) * f i (X i x) ∂μ) =
        Real.sqrt Sw / ‖w‖ := by
      have hterm (i : I) :
          (∫ x, pairing k Q i (X i x) (vector Q g) * f i (X i x) ∂μ) =
            (∫ x, pairing k Q i (X i x) w ^ 2 ∂μ) / (‖w‖ * Real.sqrt Sw) := by
        have h1 : (fun x => pairing k Q i (X i x) (vector Q g) * f i (X i x)) =
            fun x => pairing k Q i (X i x) w ^ 2 / (‖w‖ * Real.sqrt Sw) := by
          ext x; rw [hvg i x]; simp only [f]; ring
        rw [h1, integral_div]
      simp_rw [hterm, ← sum_div]
      change Sw / (‖w‖ * Real.sqrt Sw) = Real.sqrt Sw / ‖w‖
      have hsa : Real.sqrt Sw ≠ 0 := (Real.sqrt_pos.mpr hSw_pos).ne'
      field_simp
      exact (Real.sq_sqrt hSw0).symm
    rw [heval, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hw_pos.le),
      div_le_iff₀ hw_pos] at hb
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg Sw) hb 2
    rwa [Real.sq_sqrt hSw0, mul_pow] at hsq

/-- Textbook Giné–Latała–Zinn (2000, Theorem 3.3) assumptions:
almost-everywhere uniform bound `|h_{ij}(X_i, Y_j)| ≤ A` and bilinear supremum `≤ D`. -/
structure TextbookAssumptions (μ : Measure Ω) (ν : Measure Ψ) (Q : J → Measure T)
    (X : I → Ω → S) (Y : J → Ψ → T) (k : I → J → S → T → ℝ) (A B C D : ℝ) : Prop where
  hA : 0 ≤ A
  hB : 0 ≤ B
  hC : 0 ≤ C
  hD : 0 ≤ D
  kmeas : ∀ i j, Measurable (Function.uncurry (k i j))
  bound_ae : ∀ i j, ∀ᵐ z ∂(μ.prod ν), |k i j (X i z.1) (Y j z.2)| ≤ A
  measurable : ∀ i, Measurable (X i)
  laws : ∀ j, MeasurePreserving (Y j) ν (Q j)
  indepX : iIndepFun X μ
  indepY : iIndepFun Y ν
  centerX : ∀ i j, ∀ᵐ v ∂Q j, ∫ x, k i j (X i x) v ∂μ = 0
  centerY : ∀ i j, ∀ᵐ x ∂μ, ∫ v, k i j (X i x) v ∂Q j = 0
  row : ∀ i, ∀ᵐ x ∂μ, rowVar k Q i (X i x) ≤ B ^ 2
  col : ∀ j, ∀ᵐ v ∂Q j, colVar k X μ j v ≤ B ^ 2
  total : ∑ i, ∫ x, rowVar k Q i (X i x) ∂μ ≤ C ^ 2
  bilinear : BilinearBound μ ν X Y k D

/-- Clamping an a.e.-bounded kernel to `[-A, A]` preserves all hypotheses of `Kernels.Assumptions`
via Fubini and `operator_iff_bilinear`. -/
theorem clip_assumptions (h : TextbookAssumptions μ ν Q X Y k A B C D) :
    Assumptions μ ν Q X Y (clip A k) A B C D := by
  have hk' : ∀ i j, Bounded A (clip A k i j) := clip_bounded h.hA h.kmeas
  have hprod_ae (i : I) (j : J) : ∀ᵐ p ∂(μ.prod (Q j)), |k i j (X i p.1) p.2| ≤ A := by
    have hmp : MeasurePreserving (Prod.map id (Y j)) (μ.prod ν) (μ.prod (Q j)) :=
      (MeasurePreserving.id μ).prod (h.laws j)
    have hS : MeasurableSet {p : Ω × T | |k i j (X i p.1) p.2| ≤ A} :=
      measurableSet_le (continuous_abs.measurable.comp
        ((h.kmeas i j).comp ((h.measurable i).prodMap measurable_id))) measurable_const
    rw [← hmp.map_eq]
    exact (ae_map_iff hmp.measurable.aemeasurable hS).mpr (h.bound_ae i j)
  have hxy (i : I) (j : J) : ∀ᵐ x ∂μ, ∀ᵐ v ∂Q j, clip A k i j (X i x) v = k i j (X i x) v := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hprod_ae i j)] with x hx
    filter_upwards [hx] with v hv
    exact clip_eq_of_abs_le hv
  have hyx (i : I) (j : J) : ∀ᵐ v ∂Q j, ∀ᵐ x ∂μ, clip A k i j (X i x) v = k i j (X i x) v := by
    have hswap : ∀ᵐ p ∂((Q j).prod μ), |k i j (X i p.2) p.1| ≤ A := by
      have hS : MeasurableSet {p : T × Ω | |k i j (X i p.2) p.1| ≤ A} :=
        measurableSet_le (continuous_abs.measurable.comp
          ((h.kmeas i j).comp (((h.measurable i).comp measurable_snd).prodMk measurable_fst)))
          measurable_const
      rw [← Measure.prod_swap]
      exact (ae_map_iff measurable_swap.aemeasurable hS).mpr (hprod_ae i j)
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with v hv
    filter_upwards [hv] with x hx
    exact clip_eq_of_abs_le hx
  have hrow_eq (i : I) : ∀ᵐ x ∂μ, rowVar (clip A k) Q i (X i x) = rowVar k Q i (X i x) := by
    filter_upwards [ae_all_iff.mpr fun j => hxy i j] with x hx
    unfold rowVar
    refine sum_congr rfl fun j _ => integral_congr_ae ?_
    filter_upwards [hx j] with v hv
    rw [hv]
  have hcol_eq (j : J) : ∀ᵐ v ∂Q j, colVar (clip A k) X μ j v = colVar k X μ j v := by
    filter_upwards [ae_all_iff.mpr fun i => hyx i j] with v hv
    unfold colVar
    refine sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [hv i] with x hx
    rw [hx]
  have hbil' : BilinearBound μ ν X Y (clip A k) D := by
    intro f g hf hg hf2 hg2 hf1 hg1
    have hcongr (i : I) (j : J) :
        (∫ z, clip A k i j (X i z.1) (Y j z.2) * f i (X i z.1) * g j (Y j z.2) ∂(μ.prod ν)) =
          ∫ z, k i j (X i z.1) (Y j z.2) * f i (X i z.1) * g j (Y j z.2) ∂(μ.prod ν) := by
      refine integral_congr_ae ?_
      filter_upwards [h.bound_ae i j] with z hz
      rw [clip_eq_of_abs_le hz]
    simp_rw [hcongr]
    exact h.bilinear f g hf hg hf2 hg2 hf1 hg1
  refine ⟨h.hA, h.hB, h.hC, h.hD, hk', h.measurable, h.laws, h.indepX, h.indepY, ?_, ?_, ?_, ?_, ?_,
    (operator_iff_bilinear h.hA h.hD hk' h.measurable h.laws).mpr hbil'⟩
  · intro i j
    filter_upwards [h.centerX i j, hyx i j] with v hv hveq
    rw [integral_congr_ae hveq, hv]
  · intro i j
    filter_upwards [h.centerY i j, hxy i j] with x hx hxeq
    rw [integral_congr_ae hxeq, hx]
  · intro i
    filter_upwards [h.row i, hrow_eq i] with x hx heq
    rwa [heq]
  · intro j
    filter_upwards [h.col j, hcol_eq j] with v hv heq
    rwa [heq]
  · refine (le_of_eq (sum_congr rfl fun i _ => integral_congr_ae (hrow_eq i))).trans h.total

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [∀ j, IsProbabilityMeasure (Q j)] in
private lemma Z_clip_ae_eq (h : TextbookAssumptions μ ν Q X Y k A B C D) :
    Z (clip A k) X Y =ᵐ[μ.prod ν] Z k X Y := by
  have hall : ∀ᵐ z ∂(μ.prod ν), ∀ i j, clip A k i j (X i z.1) (Y j z.2) = k i j (X i z.1) (Y j z.2) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
      filter_upwards [h.bound_ae i j] with z hz
      exact clip_eq_of_abs_le hz
  filter_upwards [hall] with z hz
  unfold Z Conditioning.statistic table
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hz i j

/-- Four-term `L^p` moment bound (Giné–Latała–Zinn 2000, Theorem 3.3) under a.e. uniform bound
and the textbook bilinear supremum hypothesis. -/
theorem four_terms_ae (h : TextbookAssumptions μ ν Q X Y k A B C D) :
    FourTerms.MomentBound (μ.prod ν) (Z k X Y) 90 C D B A := by
  have hm := four_terms (clip_assumptions h)
  have hae := Z_clip_ae_eq h
  intro p hp
  obtain ⟨hint, hle⟩ := hm p hp
  have hpow : (fun z => |Z (clip A k) X Y z| ^ p) =ᵐ[μ.prod ν] fun z => |Z k X Y z| ^ p := by
    filter_upwards [hae] with z hz; rw [hz]
  exact ⟨hint.congr hpow, by rwa [← integral_congr_ae hpow]⟩

/-- Explicit four-term `L^p` moment inequality (`p ≥ 2`) under `TextbookAssumptions`. -/
theorem moment_ae (h : TextbookAssumptions μ ν Q X Y k A B C D) (hp : 2 ≤ p) :
    (∫ z, |∑ j, ∑ i, k i j (X i z.1) (Y j z.2)| ^ p ∂μ.prod ν) ^ p⁻¹ ≤
      90 * (Real.sqrt p * C + p * D + p ^ (3 / 2 : ℝ) * B + p ^ 2 * A) :=
  (four_terms_ae h p hp).2

/-- Exponential tail bound (Giné–Latała–Zinn 2000, Theorem 3.3) under `TextbookAssumptions`. -/
theorem exponential_tail_ae (h : TextbookAssumptions μ ν Q X Y k A B C D) {t r : ℝ}
    (ht : 0 < t) (hr : 0 ≤ r)
    (rC : C = 0 ∨ r ≤ (t / C) ^ 2) (rD : D = 0 ∨ r ≤ t / D)
    (rB : B = 0 ∨ r ≤ (t / B) ^ (2 / 3 : ℝ)) (rA : A = 0 ∨ r ≤ Real.sqrt (t / A)) :
    (μ.prod ν).real {z | t ≤ |Z k X Y z|} ≤
      Real.exp (2 - r / (4 * Real.exp 1 * 90) ^ 2) :=
  FourTerms.tail (four_terms_ae h) (by norm_num) ht h.hC h.hD h.hB h.hA hr rC rD rB rA

/-- Explicit minimum-rate exponential tail bound for positive scales under `TextbookAssumptions`. -/
theorem tail_min_ae (h : TextbookAssumptions μ ν Q X Y k A B C D) {t : ℝ} (ht : 0 < t)
    (hC : 0 < C) (hD : 0 < D) (hB : 0 < B) (hA : 0 < A) :
    (μ.prod ν).real {z | t ≤ |Z k X Y z|} ≤ Real.exp (2 -
      min (min ((t / C) ^ 2) (t / D)) (min ((t / B) ^ (2 / 3 : ℝ)) (Real.sqrt (t / A))) /
        (4 * Real.exp 1 * 90) ^ 2) :=
  FourTerms.tail_min (four_terms_ae h) (by norm_num) ht hC hD hB hA

end SomeBounds.Decoupling.Kernels
