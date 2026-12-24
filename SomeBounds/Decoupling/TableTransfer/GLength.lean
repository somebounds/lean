import SomeBounds.Decoupling.TableTransfer.GIsometry

/-!
# The mean length of the coefficient vector after Gaussian substitution
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {I B J : Type*} [Fintype I] [Fintype B] [Fintype J]

def lengthG (S : B → Finset I) (A : J → B → ℝ) (z : I → ℝ) :=
  Real.sqrt (∑ i, polynomial S (A i) z ^ 2)

def frobenius (A : J → B → ℝ) := Real.sqrt (∑ i, ∑ j, A i j ^ 2)

variable (S : B → Finset I) (A : J → B → ℝ)

lemma length_square (z : I → ℝ) :
    lengthG S A z ^ 2 = ∑ i, polynomial S (A i) z ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma length_even {j : ℕ} (hj : ∀ i, (S i).card = j) (z : I → ℝ) :
    lengthG S A (-z) = lengthG S A z := by
  unfold lengthG
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [poly_neg S _ hj,mul_pow,← pow_mul,mul_comm j 2,pow_mul]
  simp

lemma length_meas : Measurable (lengthG S A) := by
  have h (s : Finset I) : Measurable (monoG s) := by
    simp only [funext (mono_value s)]
    fun_prop
  unfold lengthG polynomial
  fun_prop

lemma length_sq_int : Integrable (fun z => lengthG S A z ^ 2) (cloud I) := by
  simp only [length_square]
  exact integrable_finsetSum _ (fun i _ => polynomial_int S (A i))

lemma length_int : Integrable (lengthG S A) (cloud I) :=
  ((memLp_two_iff_integrable_sq (length_meas S A).aestronglyMeasurable).mpr
    (length_sq_int S A)).integrable (by norm_num)

theorem length_mean (hs : Function.Injective S) :
    (∫ z, lengthG S A z ∂cloud I) ≤ frobenius A := by
  let w := ∫ z, lengthG S A z ∂cloud I
  have h := integral_mono (((length_int S A).const_mul (2*w)).sub (integrable_const (w^2)))
    (length_sq_int S A) (fun z => show 2*w*lengthG S A z - w^2 ≤ lengthG S A z ^ 2 from
      by nlinarith only [sq_nonneg (lengthG S A z - w)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub ((length_int S A).const_mul _) (integrable_const _),integral_const_mul] at h
  simp only [integral_const,probReal_univ,one_smul,length_square] at h
  rw [integral_finsetSum _ (fun i _ => polynomial_int S (A i))] at h
  simp only [isometry S _ hs] at h
  apply Real.le_sqrt_of_sq_le
  change 2*w*w - w^2 ≤ _ at h
  change w^2 ≤ _
  linarith only [h]

end SomeBounds.Decoupling.Contraction
end
