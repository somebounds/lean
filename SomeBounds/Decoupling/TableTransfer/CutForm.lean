import SomeBounds.Decoupling.TableTransfer.ProjMax

/-!
# The signed pairing for one fixed partition
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) {d : D}

variable (I : Finset D) (p : ℝ) (d : D) (x : L → C)

def coeff (F : Finset D) (y : Choices F L C) (i : L) (u : D → L × C) :=
  √(∏ j, fillMass P (Function.update z d (i,x i)) (I \ F) j (u j)) *
    h (join F (fixedPart u F,y))

def cut (F : Finset D) (ζ : Bits D L C) (y : Choices F L C) :=
  ∑ i, dot (coeff P h z I d x F y i) (ζ i)

def cutNorm (ζ : Bits D L C) := operatorNorm P J (cut P h z I d x F ζ)

def cutPrice (ζ : Bits D L C) := cost J p * cutNorm P h z J I d x ζ

lemma cut_eq (hf : F ⊆ I) (f : BlockTests.unit P J) (ζ : Bits D L C) :
    contraction P h z I p d x ζ ⟨⟨F,hf⟩,J,f⟩ =
      cost J p * pairing P J (cut P h z I d x F ζ) f.val := by
  change (∑ i, dot (residual P h z J (I \ F) p f d i (x i)) (ζ i)) = _
  simp only [dot,partialSum,residual,project,form_eq,cut,coeff,pairing,Finset.mul_sum,
    Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset (Choices F L C)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma cut_bound {p : ℝ} (hp : 2 ≤ p) (hf : F ⊆ I) (f : BlockTests.unit P J)
    (ζ : Bits D L C) :
    |contraction P h z I p d x ζ ⟨⟨F,hf⟩,J,f⟩| ≤ cutPrice P h z J I p d x ζ := by
  have hn : 0 ≤ cost J p := mul_nonneg (Real.sqrt_nonneg _) (cost_nn _ hp)
  rw [cut_eq,abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (test_le P J _ f.property) hn

lemma cut_nn {p : ℝ} (hp : 2 ≤ p) (ζ : Bits D L C) :
    0 ≤ cutPrice P h z J I p d x ζ :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (cost_nn _ hp)) (operator_nonneg P J _)

end SomeBounds.Decoupling.FixedRow
end
