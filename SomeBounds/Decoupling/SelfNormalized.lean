import Mathlib
import SomeBounds.Concentration.MartingaleConcentration

/-! Self-normalized bounds for conditionally symmetric increments.
No moment assumptions on the increments are needed. -/

noncomputable section
open MeasureTheory Filter Real Finset
open scoped ProbabilityTheory

namespace SomeBounds.Decoupling.SelfNormalized
variable {Ω : Type*} {m : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℕ m} {d : ℕ → Ω → ℝ}

structure Symmetric (P : Measure Ω) (ℱ : Filtration ℕ m) (d : ℕ → Ω → ℝ) : Prop where
  meas : ∀ k, Measurable[ℱ (k+1)] (d k)
  law : ∀ k (g : ℝ → ℝ), Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
    P[fun ω => g (d k ω) | ℱ k] =ᵐ[P] P[fun ω => g (-d k ω) | ℱ k]

def S (d : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := ∑ i ∈ range n, d i ω
def Q (d : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := ∑ i ∈ range n, (d i ω)^2
def tilt (t x : ℝ) := exp (t*x - (t*x)^2/2)
def test (d : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :=
  exp (t*S d n ω - t^2/2*Q d n ω)

lemma pair_le (t x : ℝ) : tilt t x + tilt t (-x) ≤ 2 := by
  have hc := Real.cosh_le_exp_half_sq (t*x)
  rw [Real.cosh_eq] at hc
  unfold tilt
  rw [mul_neg,neg_sq,exp_sub,exp_sub,← add_div,div_le_iff₀ (exp_pos _)]
  linarith

lemma tilt_bound (t x : ℝ) : |tilt t x| ≤ 2 := by
  rw [abs_of_pos (show 0 < tilt t x from exp_pos _)]
  exact (le_add_of_nonneg_right (show 0 ≤ tilt t (-x) from (exp_pos _).le)).trans (pair_le t x)

lemma step (d : ℕ → Ω → ℝ) (t : ℝ) (k : ℕ) :
    test d t (k+1) = test d t k * (fun ω => tilt t (d k ω)) := by
  ext ω
  simp only [test,S,Q,tilt,sum_range_succ,Pi.mul_apply,← exp_add]
  ring_nf

variable [IsProbabilityMeasure P]

lemma tilt_int {f : Ω → ℝ} (mf : Measurable f) (t : ℝ) :
    Integrable (fun ω => tilt t (f ω)) P :=
  (integrable_const (2:ℝ)).mono' (by unfold tilt; fun_prop)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact tilt_bound _ _)

variable (h : Symmetric P ℱ d)
include h

lemma cond_le (t : ℝ) (k : ℕ) :
    ∀ᵐ ω ∂P, P[fun x => tilt t (d k x) | ℱ k] ω ≤ 1 := by
  have hm := (h.meas k).mono (ℱ.le _) le_rfl
  have hp := tilt_int (P := P) hm t
  have hn : Integrable (fun ω => tilt t (-d k ω)) P := tilt_int (P := P) hm.neg t
  have sym := h.law k (tilt t) (by unfold tilt; fun_prop) ⟨2,tilt_bound t⟩
  have hi := condExp_mono (m := ℱ k) (hp.add hn) (integrable_const (2:ℝ))
    (ae_of_all _ fun ω => pair_le t (d k ω))
  rw [condExp_const (ℱ.le k)] at hi
  filter_upwards [hi,sym,condExp_add hp hn (ℱ k)] with ω hb hs he
  rw [he,Pi.add_apply,← hs] at hb
  linarith

omit [IsProbabilityMeasure P] in
lemma adapted (t : ℝ) : StronglyAdapted ℱ (test d t) := by
  intro n
  have mX (i) (hi : i ∈ range n) : Measurable[ℱ n] (d i) :=
    (h.meas i).mono (ℱ.mono (mem_range.mp hi)) le_rfl
  have mS : Measurable[ℱ n] (S d n) := Finset.measurable_sum _ mX
  have mQ : Measurable[ℱ n] (Q d n) := Finset.measurable_sum _ fun i hi => (mX i hi).pow_const 2
  exact ((mS.const_mul t).sub (mQ.const_mul (t^2/2))).exp.stronglyMeasurable

lemma test_int (t : ℝ) (n : ℕ) : Integrable (test d t n) P := by
  induction n with
  | zero =>
    have h0 : test d t 0 = fun _ => 1 := by ext; simp [test,S,Q]
    rw [h0]
    exact integrable_const 1
  | succ n ih =>
    refine (ih.mul_const 2).mono' (((adapted h t _).mono (ℱ.le _)).aestronglyMeasurable) ?_
    refine ae_of_all P fun ω => ?_
    rw [step,Pi.mul_apply,Real.norm_eq_abs,abs_mul,
      abs_of_pos (show 0 < test d t n ω from exp_pos _)]
    exact mul_le_mul_of_nonneg_left (tilt_bound _ _) (exp_pos _).le

theorem exponential (t : ℝ) : Supermartingale (test d t) ℱ P := by
  refine supermartingale_nat (adapted h t) (test_int h t) fun k => ?_
  have hi := test_int h t (k+1)
  rw [step] at hi ⊢
  have hv := tilt_int (P := P) ((h.meas k).mono (ℱ.le _) le_rfl) t
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (adapted h t k) hi hv,cond_le h t k]
    with ω he hb
  rw [he,Pi.mul_apply]
  exact mul_le_of_le_one_right (exp_pos _).le hb

theorem crossing (t b : ℝ) :
    P.real {ω | ∃ n, b ≤ t*S d n ω - t^2/2*Q d n ω} ≤ exp (-b) := by
  have hu := MartingaleConcentration.ville (exponential h t)
    (fun _ _ => (exp_pos _).le) (exp_pos b)
  have h0 : test d t 0 = fun _ => 1 := by ext; simp [test,S,Q]
  rw [h0,integral_const,probReal_univ,one_smul,one_div,← exp_neg] at hu
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _)) hu
  rintro ω ⟨n,hn⟩
  exact ⟨n,exp_le_exp.mpr hn⟩

theorem upper {x v : ℝ} (hx : 0 < x) (hv : 0 < v) :
    P.real {ω | ∃ n, x ≤ S d n ω ∧ Q d n ω ≤ v} ≤ exp (-(x^2/(2*v))) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _)) (crossing h (x/v) (x^2/(2*v)))
  rintro ω ⟨n,hs,hq⟩
  refine ⟨n,?_⟩
  calc
    x^2/(2*v) = x/v*x - (x/v)^2/2*v := by field_simp; ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hs (by positivity))
      (mul_le_mul_of_nonneg_left hq (by positivity))

theorem ratio {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    P.real {ω | ∃ n, a ≤ S d n ω / Q d n ω ∧ v ≤ Q d n ω} ≤ exp (-(a^2*v/2)) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top P _)) (crossing h a (a^2*v/2))
  rintro ω ⟨n,hs,hq⟩
  have hl := (le_div_iff₀ (hv.trans_le hq)).mp hs
  exact ⟨n,by linarith [mul_le_mul_of_nonneg_left hl ha.le,
    mul_le_mul_of_nonneg_left hq (sq_nonneg a)]⟩

end SomeBounds.Decoupling.SelfNormalized
end
