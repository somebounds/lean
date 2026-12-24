import SomeBounds.Decoupling.UniformTail.PLabels

/-!
# The probability that at least one disjoint rectangle is large
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Packing
open Rectangular StrictWindow


variable {W S : Type*} [Fintype W] [MeasurableSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] (r : ℕ)

def flatten (y : Fin r → W → S) (v : Fin r × W) := y v.1 v.2

lemma flat_law : MeasurePreserving (flatten (W := W) (S := S) r)
    (law (Fin r) (law W ν)) (law (Fin r × W) ν) := by
  have hm : Measurable (flatten (W := W) (S := S) r) := by unfold flatten; fun_prop
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : flatten r ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun w => s (i,w))) := by
    ext y
    simp [flatten,Set.mem_pi]
  rw [he,law,Measure.pi_pi]
  simp only [law,Measure.pi_pi,Fintype.prod_prod_type]

def anyRow (c r : ℕ) (G : Set (W → S)) : Set (Pool W c r → S) :=
  ⋃ i : Fin r, {x | x ∘ row c i ∈ G}

lemma any_prob (c : ℕ) (G : Set (W → S)) (hg : MeasurableSet G) :
    (law (Pool W c r) ν).real (anyRow c r G) = 1 - (1 - (law W ν).real G)^r := by
  let u : Fin r × W ↪ Pool W c r := ⟨Sum.inr,Sum.inr_injective⟩
  let miss : Set (Fin r × W → S) := ⋂ i, {x | (fun w => x (i,w)) ∉ G}
  have hm : MeasurableSet miss := MeasurableSet.iInter fun i =>
    (hg.compl.preimage (Measurable.of_eval fun w => measurable_pi_apply (i,w)))
  have he : (anyRow c r G)ᶜ = (fun x => x ∘ u) ⁻¹' miss := by
    ext x
    simp [anyRow,miss,row,u,Function.comp_def]
    rfl
  have hf : flatten r ⁻¹' miss = Set.univ.pi (fun _ => Gᶜ) := by
    ext x
    simp [miss,flatten,Set.mem_pi]
  have ht : (law (Pool W c r) ν).real (anyRow c r G)ᶜ = (1 - (law W ν).real G)^r := by
    rw [he,Measure.real,(select_law ν u).measure_preimage hm.nullMeasurableSet,
      ← (flat_law ν r).measure_preimage hm.nullMeasurableSet,hf,law,Measure.pi_pi]
    simp only [prod_const,card_univ,Fintype.card_fin,ENNReal.toReal_pow]
    rw [← Measure.real,measureReal_compl hg,probReal_univ]
  have hm' : MeasurableSet (anyRow c r G) := MeasurableSet.iUnion fun i =>
    hg.preimage (Measurable.of_eval fun w => measurable_pi_apply (row c i w))
  rw [measureReal_compl hm',probReal_univ] at ht
  linarith

end SomeBounds.Decoupling.Packing
end
