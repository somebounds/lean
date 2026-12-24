import Mathlib

/-! Products of nonnegative tangent variables. Work with extended expectations.
A conditional mean may vanish or be infinite on a set of positive probability. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal

namespace SomeBounds.Decoupling.Products

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℕ m} {X A : ℕ → Ω → ℝ≥0∞}

/-- A predictable version of each conditional mean. -/
structure Predict (P : Measure Ω) (ℱ : Filtration ℕ m) (X A : ℕ → Ω → ℝ≥0∞) : Prop where
  adapted : ∀ i, Measurable[ℱ (i+1)] (X i)
  known : ∀ i, Measurable[ℱ i] (A i)
  test : ∀ i (w : Ω → ℝ≥0∞), Measurable[ℱ i] w →
    (∫⁻ ω, w ω * X i ω ∂P) = ∫⁻ ω, w ω * A i ω ∂P

def correction (a : ℝ≥0∞) : ℝ≥0∞ := if a = ∞ then 1 else 0
def normalize (x a : ℝ≥0∞) := correction a + a⁻¹ * x

lemma mcorr : Measurable correction :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

lemma norm_le (a : ℝ≥0∞) : normalize a a ≤ 1 := by
  by_cases ha : a = ∞
  · simp [ha,normalize,correction]
  simp only [normalize,correction,ite_eq_right ha,zero_add]
  rw [mul_comm]
  exact ENNReal.mul_inv_le_one a

lemma recover {a x : ℝ≥0∞} (h : a = 0 → x = 0) : x ≤ normalize x a * a := by
  by_cases h0 : a = 0
  · simp [h h0]
  by_cases ha : a = ∞
  · simp [ha,normalize,correction]
  simp only [normalize,correction,ite_eq_right ha,zero_add]
  rw [mul_comm a⁻¹,mul_assoc,ENNReal.inv_mul_cancel h0 ha,mul_one]

def prefixProduct (X : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) := ∏ i ∈ range n, X i ω
def ratios (X A : ℕ → Ω → ℝ≥0∞) (i : ℕ) (ω : Ω) := normalize (X i ω) (A i ω)

variable (h : Predict P ℱ X A)
include h

lemma zero (i : ℕ) : ∀ᵐ ω ∂P, A i ω = 0 → X i ω = 0 := by
  let s := {ω | A i ω = 0}
  have hs : MeasurableSet[ℱ i] s := measurableSet_eq_fun (h.known i) measurable_const
  let w := s.indicator (fun _ => (1 : ℝ≥0∞))
  have hw : Measurable[ℱ i] w := measurable_const.indicator hs
  have he : (fun ω => w ω * A i ω) = fun _ => 0 := by
    ext ω
    by_cases ha : A i ω = 0 <;> simp [w,s,ha]
  have hz := h.test i w hw
  rw [he,lintegral_zero] at hz
  have hm := (hw.mono (ℱ.le _) le_rfl).mul ((h.adapted i).mono (ℱ.le _) le_rfl)
  filter_upwards [(lintegral_eq_zero_iff hm).mp hz] with ω heq ha
  simpa [w,s,ha] using heq

lemma ratio_meas (i : ℕ) : Measurable[ℱ (i+1)] (ratios X A i) := by
  have ha := (h.known i).mono (ℱ.mono (Nat.le_succ i)) le_rfl
  exact (mcorr.comp ha).add (ha.inv.mul (h.adapted i))

lemma normalize_test (i : ℕ) {w : Ω → ℝ≥0∞} (hw : Measurable[ℱ i] w) :
    (∫⁻ ω, w ω * ratios X A i ω ∂P) ≤ ∫⁻ ω, w ω ∂P := by
  have hm : Measurable[m] (fun ω => w ω * correction (A i ω)) := (hw.mul (mcorr.comp (h.known i))).mono (ℱ.le _) le_rfl
  have ht := h.test i (fun ω => w ω * (A i ω)⁻¹) (hw.mul (h.known i).inv)
  simp only [ratios,normalize,mul_add,← mul_assoc]
  rw [lintegral_add_left hm,ht,← lintegral_add_left hm]
  refine lintegral_mono fun ω => ?_
  simp only [mul_assoc,← mul_add]
  exact mul_le_of_le_one_right' (norm_le _)

lemma ratio_partial (n : ℕ) : Measurable[ℱ n] (prefixProduct (ratios X A) n) :=
  Finset.measurable_fun_prod (range n) fun i hi =>
    (ratio_meas h i).mono (ℱ.mono (mem_range.mp hi)) le_rfl

variable [IsProbabilityMeasure P]

lemma budget (n : ℕ) : (∫⁻ ω, prefixProduct (ratios X A) n ω ∂P) ≤ 1 := by
  induction n with
  | zero => simp [prefixProduct]
  | succ n ih =>
    simp only [prefixProduct,prod_range_succ]
    exact (normalize_test h n (ratio_partial h n)).trans ih

theorem comparison (n : ℕ) :
    (∫⁻ ω, prefixProduct X n ω ^ (1/2 : ℝ) ∂P) ≤ (∫⁻ ω, prefixProduct A n ω ∂P) ^ (1/2 : ℝ) := by
  have hm : Measurable (prefixProduct A n) :=
    Finset.measurable_fun_prod (range n) fun i _ => (h.known i).mono (ℱ.le _) le_rfl
  have hr := (ratio_partial h n).mono (ℱ.le _) le_rfl
  have hh : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq P hh
    (hr.pow_const (1/2 : ℝ)).aemeasurable (hm.pow_const (1/2 : ℝ)).aemeasurable
  have sq (x : ℝ≥0∞) : (x ^ (1/2 : ℝ)) ^ (2:ℝ) = x := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, sq] at cs
  refine le_trans (lintegral_mono_ae ?_) (cs.trans ?_)
  · filter_upwards [ae_all_iff.mpr (zero h)] with ω hz
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    unfold prefixProduct
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => recover (hz i)
  · have hb := ENNReal.rpow_le_rpow (budget h n) (by norm_num : (0:ℝ) ≤ 1/2)
    rw [ENNReal.one_rpow] at hb
    exact mul_le_of_le_one_left' hb

/-- For any companion with the conditional product law, only the common first
moments and conditional factorization of this product enter the comparison. -/
theorem companion {Y : ℕ → Ω → ℝ≥0∞} {G : MeasurableSpace Ω} (n : ℕ)
    (hind : ∀ t, MeasurableSet[G] t →
      (∫⁻ ω in t, prefixProduct Y n ω ∂P) = ∫⁻ ω in t, prefixProduct A n ω ∂P) :
    (∫⁻ ω, prefixProduct X n ω ^ (1/2 : ℝ) ∂P) ≤
      (∫⁻ ω, prefixProduct Y n ω ∂P) ^ (1/2 : ℝ) := by
  have he := hind univ MeasurableSet.univ
  rw [Measure.restrict_univ] at he
  rw [he]
  exact comparison h n

end SomeBounds.Decoupling.Products
end
