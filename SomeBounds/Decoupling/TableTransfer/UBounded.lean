import SomeBounds.Decoupling.TableTransfer.UScale
import SomeBounds.Decoupling.TableTransfer.UPartition

/-!
# All tensor partition norms are bounded by the original deterministic tests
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

lemma last_input (i : Finset D) (hi : i ∉ J.parts) (v : Vectors D L C) :
    TableTensor.evalAt (code z d x) (coefficients P h z d x I) (insert i J.parts) v =
      TableTensor.evalAt (code z d x)
        (TableTensor.cut (code z d x) (coefficients P h z d x I) i (v i)) J.parts v := by
  rw [TableTensor.evalAt,TableTensor.evalAt]
  refine sum_congr rfl fun t _ => ?_
  rw [TableTensor.kernel,prod_insert hi,TableTensor.cut,TableTensor.kernel,mul_assoc]

lemma uniform (hi : d ∉ I) (hp : 2 ≤ p)
    (ht : ∀ a : Test P I, scale P h z I p d x a ≤ M) :
    TableTensor.Bounded (code z d x) (coefficients P h z d x I) (insert d I) (√p) M := by
  intro E hb
  obtain ⟨F,hf,J,rfl,ho⟩ := separate d hb
  rw [card_insert_of_notMem ho,TableTensor.op,Real.mul_iSup_of_nonneg (by positivity)]
  refine ciSup_le fun v => ?_
  obtain ⟨f,hm⟩ := pull_test P z J d v.property
  rw [last_input P h z J d x _ ho,paired P h z J d x hi hf hm]
  unfold encode
  rw [← flat_pair,Contraction.form]
  have he := (abs_real_inner_le_norm (flatten (tested P h z J I d x f))
    (v.val (free d I F))).trans (mul_le_of_le_one_right (norm_nonneg _) (v.property _))
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [vector_norm P h z J d x hf hp f]
  exact ht _

end SomeBounds.Decoupling.TableTransfer
end
