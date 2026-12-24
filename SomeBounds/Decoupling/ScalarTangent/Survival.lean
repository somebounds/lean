import Mathlib

/-! Probability of at least one large jump, compared with the corresponding
conditionally independent sample. Only the individual conditional means are used. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ProbabilityTheory

namespace SomeBounds.Decoupling.Survival
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

def alive (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := ∏ i ∈ range n, X i ω
def score (X A : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := alive A n ω * (2 - alive X n ω)

lemma alive_unit {X : ℕ → Ω → ℝ} (h : ∀ i ω, X i ω ∈ Icc (0:ℝ) 1)
    (n : ℕ) (ω : Ω) : alive X n ω ∈ Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun i _ => (h i ω).1,
   prod_le_one₀ (fun i _ => (h i ω).1) fun i _ => (h i ω).2⟩

lemma step {r u a x : ℝ} (hr : 0 ≤ r) (hu : u ≤ 1)
    (ha : a ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    r*a*(2-u*x) ≤ r*(2-u) + (r*a-r*x) := by
  have hax : a*x ≤ 1 := (mul_le_of_le_one_right ha.1 hx.2).trans ha.2
  have he : a*(2-u*x) ≤ (2-u)+(a-x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hax),
      mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hx.2)]
  convert! mul_le_mul_of_nonneg_left he hr using 1 <;> ring

variable [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {X A : ℕ → Ω → ℝ}

lemma unit_int {f : Ω → ℝ} (hm : Measurable f) (hu : ∀ ω, f ω ∈ Icc (0:ℝ) 1) :
    Integrable f P :=
  (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hu ω).1]
    exact (hu ω).2)

variable (hx : ∀ i ω, X i ω ∈ Icc (0:ℝ) 1) (ha : ∀ i ω, A i ω ∈ Icc (0:ℝ) 1)
  (mx : ∀ i, Measurable (X i)) (ma : ∀ i, Measurable[ℱ i] (A i))
  (hc : ∀ i, P[X i | ℱ i] =ᵐ[P] A i)
include hx ha mx ma

lemma score_int (n : ℕ) : Integrable (score X A n) P := by
  have mr : Measurable (alive A n) := Finset.measurable_fun_prod _ fun i _ =>
    (ma i).mono (ℱ.le _) le_rfl
  have mu : Measurable (alive X n) := Finset.measurable_fun_prod _ fun i _ => mx i
  refine (integrable_const (2:ℝ)).mono'
    (mr.mul (measurable_const.sub mu)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  obtain ⟨hr,hs⟩ := alive_unit ha n ω
  obtain ⟨hu,hv⟩ := alive_unit hx n ω
  change ‖alive A n ω * (2 - alive X n ω)‖ ≤ (2:ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr (by linarith))]
  nlinarith [mul_nonneg hr hu]

include hc
theorem score_bound (n : ℕ) : (∫ ω, score X A n ω ∂P) ≤ 1 := by
  induction n with
  | zero => norm_num [score,alive]
  | succ n ih =>
    have mr : Measurable[ℱ n] (alive A n) := Finset.measurable_fun_prod _ fun i hi =>
      (ma i).mono (ℱ.mono (le_of_lt (mem_range.mp hi))) le_rfl
    have hm := mr.mono (ℱ.le _) le_rfl
    have hru := alive_unit ha n
    have hrx : Integrable (alive A n * X n) P :=
      unit_int (hm.mul (mx n)) fun ω => ⟨mul_nonneg (hru ω).1 (hx n ω).1,
        (mul_le_of_le_one_right (hru ω).1 (hx n ω).2).trans (hru ω).2⟩
    have hra : Integrable (alive A n * A n) P :=
      unit_int (hm.mul ((ma n).mono (ℱ.le _) le_rfl)) fun ω => ⟨mul_nonneg (hru ω).1 (ha n ω).1,
        (mul_le_of_le_one_right (hru ω).1 (ha n ω).2).trans (hru ω).2⟩
    have he : (∫ ω, (alive A n * X n) ω ∂P) = ∫ ω, (alive A n * A n) ω ∂P := by
      rw [← integral_condExp (ℱ.le n) (f := alive A n * X n)]
      refine integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left mr.stronglyMeasurable
        hrx (unit_int (mx n) (hx n))).trans ?_)
      exact Filter.EventuallyEq.rfl.mul (hc n)
    have hu := score_int (P := P) hx ha mx ma n
    refine le_trans (integral_mono (score_int hx ha mx ma (n+1))
      (hu.add (hra.sub hrx)) ?_) ?_
    · intro ω
      simpa only [score,alive,prod_range_succ,Pi.add_apply,Pi.sub_apply,Pi.mul_apply] using
        step (hru ω).1 (alive_unit hx n ω).2 (ha n ω) (hx n ω)
    · rw [integral_add' hu (hra.sub hrx),integral_sub' hra hrx,he,sub_self,add_zero]
      exact ih

theorem first_jump (n : ℕ) :
    1 - (∫ ω, alive X n ω ∂P) ≤ 2 * (1 - ∫ ω, alive A n ω ∂P) := by
  have hr : Integrable (alive A n) P :=
    unit_int (Finset.measurable_fun_prod _ fun i _ => (ma i).mono (ℱ.le _) le_rfl) (alive_unit ha n)
  have hu : Integrable (alive X n) P :=
    unit_int (Finset.measurable_fun_prod _ fun i _ => mx i) (alive_unit hx n)
  have hh : (∫ ω, 2 * alive A n ω - alive X n ω ∂P) ≤ ∫ ω, score X A n ω ∂P := by
    refine integral_mono ((hr.const_mul 2).sub hu) (score_int hx ha mx ma n) fun ω => ?_
    change 2 * alive A n ω - alive X n ω ≤ alive A n ω * (2 - alive X n ω)
    nlinarith [mul_le_of_le_one_left (alive_unit hx n ω).1 (alive_unit ha n ω).2]
  rw [integral_sub (hr.const_mul 2) hu,integral_const_mul] at hh
  linarith [score_bound hx ha mx ma hc n]

end SomeBounds.Decoupling.Survival
end
