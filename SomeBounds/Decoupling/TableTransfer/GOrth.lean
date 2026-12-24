import SomeBounds.Decoupling.TableTransfer.GBalls

/-!
# Orthogonality of distinct square-free Gaussian monomials
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {I B J : Type*} [Fintype I] [Fintype B] [Fintype J]

lemma square_mean : (∫ z : ℝ, z*z ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal_zero] at h
  simpa only [sub_zero,pow_two,NNReal.coe_one] using h

lemma square_int : Integrable (fun z : ℝ => z*z) (gaussianReal 0 1) := by
  have h : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by norm_num)
  simpa only [pow_two] using h.integrable_sq

def factorAt (s : Finset I) (i : I) (z : ℝ) := if i ∈ s then z else 1

def monoG (s : Finset I) (z : I → ℝ) := ∏ i, factorAt s i (z i)

omit [Fintype I] in
lemma factor_int (s t : Finset I) (i : I) :
    Integrable (fun z => factorAt s i z * factorAt t i z) (gaussianReal 0 1) := by
  have hi : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    GaussianMeasure.integrable_id_gaussianReal one_ne_zero
  by_cases h : i ∈ s <;> by_cases j : i ∈ t <;>
    simp only [factorAt,h,j,ite_true,ite_false,mul_one,one_mul]
  · exact square_int
  · exact hi
  · exact hi
  · exact integrable_const _

lemma mono_int (s t : Finset I) : Integrable (fun z => monoG s z * monoG t z) (cloud I) := by
  simp only [monoG,← prod_mul_distrib]
  exact Integrable.fintype_prod_dep (f := fun i z => factorAt s i z * factorAt t i z)
    (μ := fun _ => gaussianReal 0 1) (factor_int s t)

lemma orthogonal (s t : Finset I) :
    (∫ z, monoG s z * monoG t z ∂cloud I) = if s = t then 1 else 0 := by
  simp only [monoG,← prod_mul_distrib]
  change (∫ z, ∏ i, factorAt s i (z i) * factorAt t i (z i)
    ∂Measure.pi (fun _ => gaussianReal 0 1)) = _
  rw [integral_fintype_prod_eq_prod (fun i z => factorAt s i z * factorAt t i z)]
  split
  · subst t
    refine prod_eq_one fun i _ => ?_
    by_cases h : i ∈ s <;> simp [factorAt,h,square_mean]
  rename_i h
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext h)
  refine prod_eq_zero (mem_univ i) ?_
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [hs,ht,factorAt] at hi ⊢

end SomeBounds.Decoupling.Contraction
end
