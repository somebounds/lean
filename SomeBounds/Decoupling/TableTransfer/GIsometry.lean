import SomeBounds.Decoupling.TableTransfer.GOrth

/-!
# The second moment after contracting any number of distinct axes
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {I B J : Type*} [Fintype I] [Fintype B] [Fintype J]

def polynomial (S : B → Finset I) (a : B → ℝ) (z : I → ℝ) :=
  ∑ i, a i * monoG (S i) z

variable (S : B → Finset I) (a : B → ℝ)

lemma expand_square (z : I → ℝ) :
    polynomial S a z ^ 2 =
      ∑ i, ∑ j, a i * a j * (monoG (S i) z * monoG (S j) z) := by
  simp only [polynomial,pow_two,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma polynomial_int :
    Integrable (fun z => polynomial S a z ^ 2) (cloud I) := by
  simp only [expand_square]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (mono_int (S i) (S j)).const_mul _

lemma isometry (hs : Function.Injective S) :
    (∫ z, polynomial S a z ^ 2 ∂cloud I) = ∑ i, a i ^ 2 := by
  simp only [expand_square]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (mono_int (S i) (S j)).const_mul (a i * a j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (mono_int (S i) (S j)).const_mul (a i * a j))]
  simp [integral_const_mul,orthogonal,hs.eq_iff,pow_two]

lemma mono_value (s : Finset I) (z : I → ℝ) : monoG s z = ∏ i ∈ s, z i := by
  simp [monoG,factorAt]

lemma mono_neg (s : Finset I) (z : I → ℝ) :
    monoG s (-z) = (-1 : ℝ)^s.card * monoG s z := by
  simp only [mono_value,Pi.neg_apply,prod_neg]

lemma poly_neg {j : ℕ} (hj : ∀ i, (S i).card = j) (z : I → ℝ) :
    polynomial S a (-z) = (-1 : ℝ)^j * polynomial S a z := by
  simp only [polynomial,mono_neg,hj,mul_sum]
  exact sum_congr rfl fun i _ => by ring

end SomeBounds.Decoupling.Contraction
end
