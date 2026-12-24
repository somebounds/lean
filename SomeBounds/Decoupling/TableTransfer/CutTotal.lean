import SomeBounds.Decoupling.TableTransfer.CutForm

/-!
# The sum of squares of the fixed tensor
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B : Finset D} (J : Finpartition F) {d : D}

variable (I : Finset D) (d : D) (x : L → C)

def frobenius := √(∑ i, square P h (Function.update z d (i,x i)) I)

lemma coeff_column (hf : F ⊆ I) (i : L) :
    (∑ y : Choices F L C, BlockTests.weight P F y * energy (coeff P h z I d x F y i)) =
      square P h (Function.update z d (i,x i)) I := by
  let q := Function.update z d (i,x i)
  have hn (u : D → L × C) : 0 ≤ ∏ j, fillMass P (Function.update z d (i,x i)) (I \ F) j (u j) := by
    refine prod_nonneg fun j _ => ?_
    unfold fillMass
    split
    · exact P.pos _ _ _
    unfold point
    split <;> norm_num
  have he : square P h q I =
      pair (fillMass P q (I \ F)) (fun u => square P h u F) := by
    unfold square
    rw [two_sums P _ q (show Disjoint F (I \ F) from disjoint_sdiff_self_right),
      union_sdiff_of_subset hf]
  change _ = square P h q I
  rw [he]
  simp only [energy,coeff,mul_pow,Real.sq_sqrt (hn _),square_energy,BlockTests.energy,
    pair,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun y _ => by unfold q; ring

lemma coeff_total (hf : F ⊆ I) :
    √(∑ y : Choices F L C, BlockTests.weight P F y *
      ∑ i, energy (coeff P h z I d x F y i)) = frobenius P h z I d x := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  simp only [coeff_column P h z I d x hf,frobenius]

end SomeBounds.Decoupling.FixedRow
end
