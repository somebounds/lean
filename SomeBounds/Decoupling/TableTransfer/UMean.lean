import SomeBounds.Decoupling.TableTransfer.UBounded

/-!
# The Gaussian mean is exactly the width of the selected block contraction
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

lemma flat_law (A : Type*) [Fintype A] :
    MeasurePreserving (@flatten A _) (normals A) (stdGaussianE (Fintype.card A)) := by
  let e := Fintype.equivFin A
  have hh : MeasurePreserving (fun g : A → ℝ => g ∘ e.symm) (normals A)
      (stdGaussianPi (Fintype.card A)) := by
    have he : (fun g : A → ℝ => g ∘ e.symm) =
        MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card A) => ℝ) e := by
      funext g j
      obtain ⟨a,rfl⟩ := e.surjective j
      simp only [Function.comp_apply,Equiv.symm_apply_apply,MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_apply]
    rw [he]
    exact measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) e
  have he : MeasurePreserving (EuclideanSpace.equiv (Fin (Fintype.card A)) ℝ).symm
      (stdGaussianPi (Fintype.card A)) (stdGaussianE (Fintype.card A)) :=
    ⟨(EuclideanSpace.equiv _ ℝ).symm.continuous.measurable,rfl⟩
  exact he.comp hh

lemma paired_slice (hi : d ∉ I) (hf : F ⊆ I) {f : BlockTests.unit P J}
    {v : Vectors D L C} (hm : Matches P z J d f v) (g : Axis D L C → ℝ) :
    pairing P J (gaussianSlice P h z I d x F g) f.val =
      TableTensor.evalAt (code z d x) (TableTensor.cut (code z d x)
        (coefficients P h z d x I) (free d I F) (flatten g)) J.parts v := by
  rw [paired_gaussian,paired P h z J d x hi hf hm]
  simp only [encode,unflatten]

theorem slice_norm (hi : d ∉ I) (hf : F ⊆ I) (g : Axis D L C → ℝ) :
    operatorNorm P J (gaussianSlice P h z I d x F g) =
      TableTensor.op (code z d x) (TableTensor.cut (code z d x)
        (coefficients P h z d x I) (free d I F) (flatten g)) J.parts := by
  let := (unit_nonempty P J).to_subtype
  apply le_antisymm
  · refine ciSup_le fun f => ?_
    obtain ⟨v,hv,hm⟩ := lift_test P z J d f
    rw [paired_slice P h z J d x hi hf hm]
    exact TableTensor.eval_le _ _ _ hv
  refine TableTensor.op_le _ _ _ fun v hv => ?_
  obtain ⟨f,hm⟩ := pull_test P z J d hv
  rw [← paired_slice P h z J d x hi hf hm]
  exact test_le _ _ _ f.property

theorem mean_eq (hi : d ∉ I) (hf : F ⊆ I) (hj : 2 ≤ J.parts.card) (hp : 2 ≤ p) :
    costOf J p * gaussianMean P h z J I d x =
      TableTensor.width (code z d x) (coefficients P h z d x I) J.parts (free d I F) (√p) := by
  rw [price J hp,gaussianMean,TableTensor.width,Contraction.avg]
  simp_rw [slice_norm P h z J d x hi hf]
  have he := flat_law (Axis D L C)
  have hint := TableTensor.slice_int (code z d x) (coefficients P h z d x I) J.parts
    (show free d I F ∉ J.parts from (chosen J d hi hf hj).apart)
  rw [← he.map_eq,integral_map he.measurable.aemeasurable
    (by rw [he.map_eq]; exact hint.aestronglyMeasurable)]

end SomeBounds.Decoupling.TableTransfer
end
