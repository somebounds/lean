import Mathlib

/-! A small crossing probability controls an exponential moment of bounded
increments with deterministic conditional exponential moments. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset Real
open scoped ProbabilityTheory

namespace SomeBounds.Decoupling.SmallTail
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℕ m} {Z : ℕ → Ω → ℝ} {b : ℕ → ℝ} {L t s : ℝ}

def path (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := ∑ i ∈ range n, Z i ω
def denom (b : ℕ → ℝ) (n : ℕ) := ∏ i ∈ range n, b i
def weight (Z : ℕ → Ω → ℝ) (b : ℕ → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :=
  exp (t * path Z n ω) / denom b n

lemma den_ge (hb : ∀ i, 1 ≤ b i) (n : ℕ) : 1 ≤ denom b n :=
  Finset.one_le_prod₀ fun i _ => hb i

lemma path_adapt (hm : ∀ i, Measurable[ℱ (i+1)] (Z i)) : Adapted ℱ (path Z) :=
  fun n => Finset.measurable_fun_sum (range n) fun i hi =>
    (hm i).mono (ℱ.mono (mem_range.mp hi)) le_rfl

lemma next (Z : ℕ → Ω → ℝ) (b : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    weight Z b t (n+1) = (fun ω => weight Z b t n ω / b n) *
      (fun ω => exp (t * Z n ω)) := by
  ext ω
  simp only [weight,denom,path,sum_range_succ,prod_range_succ,mul_add,
    exp_add,Pi.mul_apply,div_eq_mul_inv,mul_inv_rev]
  ring

variable (hL : 0 ≤ L) (hz : ∀ i ω, |Z i ω| ≤ 2 * L)
  (hm : ∀ i, Measurable[ℱ (i+1)] (Z i)) (hb : ∀ i, 1 ≤ b i)

include hm
lemma adapted (b : ℕ → ℝ) (t : ℝ) : StronglyAdapted ℱ (weight Z b t) :=
  fun n => (((path_adapt hm n).const_mul t).exp.div_const _).stronglyMeasurable

variable [IsProbabilityMeasure P]
include hz

omit hm in
lemma exp_bound (t : ℝ) (i : ℕ) (ω : Ω) : ‖exp (t * Z i ω)‖ ≤ exp (|t| * (2 * L)) := by
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hz i ω) (abs_nonneg _)

lemma integrable (b : ℕ → ℝ) (t : ℝ) (n : ℕ) : Integrable (weight Z b t n) P := by
  induction n with
  | zero =>
    have he : weight Z b t 0 = fun _ => 1 := by ext; simp [weight,denom,path]
    rw [he]; exact integrable_const _
  | succ n ih =>
    have hc := (ih.div_const (b n)).mul_const (exp (|t| * (2 * L)))
    refine (hc.norm).mono' (((adapted hm b t _).mono (ℱ.le _)).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [next,Pi.mul_apply,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left ((exp_bound hz t n ω).trans (Real.le_norm_self _))
      (norm_nonneg _)

include hb
variable (hc : ∀ i, P[fun ω => exp (t * Z i ω) | ℱ i] =ᵐ[P] fun _ => b i)
include hc

theorem fair : Martingale (weight Z b t) ℱ P := by
  refine martingale_nat (adapted hm b t) (integrable hz hm b t) fun i => ?_
  have he : Integrable (fun ω => exp (t*Z i ω)) P :=
    (integrable_const (exp (|t| * (2*L)))).mono'
      ((((hm i).mono (ℱ.le _) le_rfl).const_mul t).exp.aestronglyMeasurable)
      (ae_of_all _ (exp_bound hz t i))
  have hi := integrable (P := P) hz hm b t (i+1)
  rw [next] at hi ⊢
  have hp : StronglyMeasurable[ℱ i] (fun ω => weight Z b t i ω / b i) :=
    ((adapted hm b t i).measurable.div_const _).stronglyMeasurable
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hp hi he,hc i] with ω heq hbi
  rw [heq,Pi.mul_apply,hbi,div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (hb i)))]

end SomeBounds.Decoupling.SmallTail
end
