import SomeBounds.Decoupling.TableTransfer.ProjBlock

/-!
# An L² norm of a partially evaluated tensor is controlled by a partition norm
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) {d : D}

lemma project_norm (hb : B ≠ ∅) (hf : Disjoint F B) (f : BlockTests.unit P J) :
    √(square P (project P h J f.val) z B) ≤ sectionNorm P z (plus J hb hf) h := by
  let K := Finpartition.indiscrete (show B ≠ ⊥ from hb)
  rw [square_energy,← single_norm _ K (by simp [K]),operatorNorm]
  let := (unit_nonempty P K).to_subtype
  refine ciSup_le fun g => ?_
  let w := tensor K g.val
  have hw : BlockTests.energy P B w ≤ 1 := tensor_unit P K g.property
  have hu := form_le P h z (plus J hb hf) ⟨_,patch_unit P J hb hf f w hw⟩
  have hv : form P h z (plus J hb hf) (appendBlock J hb hf f.val w) =
      pairing P K (fun y => project P h J f.val (join B (fixedPart z B,y))) g.val := by
    unfold form
    simp only [patch_value _ J hb hf]
    simp_rw [← mul_assoc (h _) (evaluate J f.val _)]
    rw [project_pair P h z J hf]
    have hc := restricted z B (branch P)
      (fun y => project P h J f.val y * w (extract B y))
    refine hc.trans ?_
    simp only [pairing,extract_self,BlockTests.weight,branch,w,mul_assoc]
  exact (congrArg abs hv.symm).trans_le hu

lemma no_residual (f : BlockTests.unit P J) :
    √(square P (project P h J f.val) z ∅) ≤ sectionNorm P z J h := by
  have he : square P (project P h J f.val) z ∅ = (form P h z J f.val)^2 := by
    unfold square
    rw [show fillMass P z ∅ = (fun d => point (z d)) from funext (fun _ => by simp [fillMass])]
    exact start z (fun y => (form P h y J f.val)^2)
  rw [he,Real.sqrt_sq_eq_abs]
  exact form_le P h z J f

end SomeBounds.Decoupling.FixedRow
end
