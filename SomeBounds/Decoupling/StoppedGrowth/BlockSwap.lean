import SomeBounds.Decoupling.StoppedGrowth.BlockRestriction

/-!
# Viewing copies as independent rows

The decoupling theorem stores all copies of an observation together.
Transposing the array puts the copies in the row convention used for D.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {J I E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]

def unstack (x : I × J → E) (i : I) (j : J) := x (i,j)

lemma unstack_law (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (unstack (I := I) (J := J) (E := E))
      (iid (I × J) μ) (iid I (iid J μ)) := by
  have hm : Measurable (unstack (I := I) (J := J) (E := E)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_pi_apply (i,j)
  have hh := stack_law (I := I) (B := J) μ
  refine ⟨hm,?_⟩
  rw [← hh.map_eq,Measure.map_map hm hh.measurable]
  exact Measure.map_id

def transposeRows (x : I → J → E) (j : J) (i : I) := x i j

lemma transpose_law (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (transposeRows (I := I) (J := J) (E := E))
      (iid I (iid J μ)) (iid J (iid I μ)) :=
  (unstack_law (I := J) (J := I) μ).comp
    ((keep_law μ (Equiv.prodComm J I).toEmbedding).comp (stack_law (I := I) (B := J) μ))

end SomeBounds.Decoupling.StoppedBlocks
end
