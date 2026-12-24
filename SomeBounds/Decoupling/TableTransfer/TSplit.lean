import SomeBounds.Decoupling.TableTransfer.TFiber

/-!
# Expand one multilinear map simultaneously in all its slots
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {T I : Type*} [Fintype T] {n : ℕ}
    (c : I → T → Fin n) (w : T → ℝ) (S : Finset I)

variable (g : I)

omit [Fintype T] in
lemma kernel_add [DecidableEq I] (x y : Inputs I n) (t : T) :
    kernel c S (y+x) t = ∑ J ∈ S.powerset, kernel c (S \ J) x t * kernel c J y t := by
  simp only [kernel,Pi.add_apply,PiLp.add_apply]
  rw [Finset.prod_add]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma co_add [DecidableEq I] (x y : Inputs I n) :
    co c w S g (y+x) = ∑ J ∈ S.powerset, co c (weight c w (S \ J) x) J g y := by
  ext i
  simp only [co,kernel_add,weight,WithLp.ofLp_sum,Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : c g t = i
  · simp [h,mul_sum,mul_assoc]
  simp [h]

def pieces [DecidableEq I] (S : Finset I) := S.powerset.erase ∅

lemma co_difference [DecidableEq I] (x y : Inputs I n) :
    co c w S g (y+x) - co c w S g x =
      ∑ J ∈ pieces S, co c (weight c w (S \ J) x) J g y := by
  rw [co_add,pieces,sum_erase_eq_sub (mem_powerset.mpr (empty_subset _))]
  congr 1
  ext
  simp [co,weight,kernel]

lemma co_scale (x : Inputs I n) (r : ℝ) :
    co c w S g (r • x) = r^S.card • co c w S g x := by
  ext i
  simp only [co,kernel,Pi.smul_apply,PiLp.smul_apply,
    smul_eq_mul,prod_mul_distrib,prod_const,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : c g t = i <;> simp [ht,mul_left_comm]

lemma co_scale_weight (x : Inputs I n) (r : ℝ) :
    co c (r • w) S g x = r • co c w S g x := by
  ext i
  simp only [co,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : c g t = i <;> simp [ht,mul_assoc]

end SomeBounds.Decoupling.TableTensor
end
