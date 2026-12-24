import SomeBounds.Decoupling.TableTransfer.GaussAxes
import SomeBounds.Decoupling.TableTransfer.CutResult

/-!
# The Gaussian comparison on the original block tests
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

abbrev Axis (D L C : Type*) := L × (D → L × C)

def tested (f : BlockTests.unit P J) (a : Axis D L C) :=
  pairing P J (fun y => coeff P h z I d x F y a.1 a.2) f.val

def gaussianSlice (F : Finset D) (g : Axis D L C → ℝ) (y : Choices F L C) :=
  ∑ a : Axis D L C, g a * coeff P h z I d x F y a.1 a.2

def gaussianMean :=
  ∫ g, operatorNorm P J (gaussianSlice P h z I d x F g) ∂normals (Axis D L C)

lemma paired_signs (f : BlockTests.unit P J) (e : Bits D L C) :
    pairing P J (cut P h z I d x F e) f.val =
      ∑ i, dot (fun u => tested P h z J I d x f (i,u)) (e i) := by
  simp only [pairing,cut,dot,partialSum,tested,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma paired_gaussian (f : BlockTests.unit P J) (g : Axis D L C → ℝ) :
    pairing P J (gaussianSlice P h z I d x F g) f.val =
      applyCoeffs (tested P h z J I d x f) g := by
  simp only [pairing,gaussianSlice,applyCoeffs,tested,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mean_le_gaussian :
    meanAbs * bitMean (cutNorm P h z J I d x) ≤ gaussianMean P h z J I d x := by
  let := (unit_nonempty P J).to_subtype
  let r (a : Axis D L C) := operatorNorm P J (fun y => coeff P h z I d x F y a.1 a.2)
  have hb (f : BlockTests.unit P J) (a) : |tested P h z J I d x f a| ≤ r a :=
    test_le P J _ f.property
  have hs : cutNorm P h z J I d x = byRows (tested P h z J I d x) := by
    funext e
    unfold cutNorm operatorNorm byRows
    exact iSup_congr fun f => congrArg abs (paired_signs P h z J I d x f e)
  have hg (g) : operatorNorm P J (gaussianSlice P h z I d x F g) =
      gaussianSup (tested P h z J I d x) g :=
    iSup_congr fun f => congrArg abs (paired_gaussian P h z J I d x f g)
  rw [hs,gaussianMean]
  simp_rw [hg]
  exact compare_rows _ r hb

end SomeBounds.Decoupling.FixedRow
end
