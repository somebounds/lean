import SomeBounds.Decoupling.TableTransfer.UTest
import SomeBounds.Decoupling.TableTransfer.UFree

/-!
# One pairing identity for deterministic tests and Gaussian inputs
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTransfer
open GaussianMeasure GaussianLipConcen
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth FixedRow

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) (d : D) (x : L → C) {p M : ℝ}

variable {f : BlockTests.unit P J} {v : Vectors D L C}

def free (I F : Finset D) := insert d (I \ F)

lemma pair_entry (hi : d ∉ I) (hf : F ⊆ I) (hm : Matches P z J d f v)
    (s : Contraction.Point (dim D L C)) (i : L) (u : D → L × C) :
    √(mass P (Function.update z d (i,x i)) (I \ F) u) *
      (∑ y : Choices F L C, √(weight P F y) *
        (h (join F (fixedPart u F,y)) *
          s (code z d x (free d I F) (i,join F (fixedPart u F,y))) *
          TableTensor.kernel (code z d x) J.parts v (i,join F (fixedPart u F,y)))) =
      s (encode (i,u)) * tested P h z J I d x f (i,u) := by
  have hd : d ∉ F := fun h => hi (hf h)
  unfold FixedRow.tested pairing FixedRow.coeff
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change _ = s (encode (i,u)) * (weight P F y *
    (√(mass P (Function.update z d (i,x i)) (I \ F) u) *
      h (join F (fixedPart u F,y))) * tensor J f.val y)
  by_cases he : mass P (Function.update z d (i,x i)) (I \ F) u = 0
  · simp [he]
  rw [free,free_code P z d x i he y hi,mul_right_comm (weight P F y),
    matched_product P z J d x hd u i y hm]
  ring

theorem paired (hi : d ∉ I) (hf : F ⊆ I) (hm : Matches P z J d f v)
    (s : Contraction.Point (dim D L C)) :
    TableTensor.evalAt (code z d x)
        (TableTensor.cut (code z d x) (coefficients P h z d x I) (free d I F) s)
        J.parts v =
      applyCoeffs (tested P h z J I d x f) (fun t => s (encode t)) := by
  rw [TableTensor.evalAt,applyCoeffs,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  let H := fun u => h u * s (code z d x (free d I F) (i,u)) *
    TableTensor.kernel (code z d x) J.parts v (i,u)
  refine Eq.trans ?_ ((split_sum P H (Function.update z d (i,x i)) hf).trans
    (sum_congr rfl fun u _ => pair_entry P h z J d x hi hf hm s i u))
  exact sum_congr rfl fun u _ => by simp [TableTensor.cut,coefficients,H,mul_assoc]

end SomeBounds.Decoupling.TableTransfer
end
