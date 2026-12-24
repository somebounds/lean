import SomeBounds.Decoupling.TableTransfer.UMean

/-!
# The fixed-row estimate follows with a constant depending only on the order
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

theorem gaussian (p : ℝ) (hp : 2 ≤ p) :
    Gaussian P p (TableTensor.constant (Fintype.card D)) := by
  intro _ I d hi F hf J hj h z x M ht
  have hm : 0 ≤ M := (Real.sqrt_nonneg _).trans (ht (alone P I))
  have hq : 1 ≤ √p := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ p by linarith)
  rw [mean_eq P h z J d x hi hf hj hp]
  exact TableTensor.gaussian _ _ (coding z d x) hq hm
    (uniform P h z d x hi hp ht) (chosen J d hi hf hj)

end SomeBounds.Decoupling.TableTransfer
end
