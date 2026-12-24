import SomeBounds.Decoupling.UniformTail.WindowReal

/-!
# Fresh independent labels preserve the outer probability of a cylinder
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Packing
open Rectangular StrictWindow


variable {I J S : Type*} [Fintype I] [Fintype J] [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν]

omit [Fintype I] [Fintype J] in
lemma split_labels (u : J ↪ I) :
    ∃ e : I ≃ {i // i ∉ Set.range u} ⊕ J, ∀ j, e (u j) = Sum.inr j := by
  let r := Equiv.ofInjective u u.injective
  let v := ((Equiv.refl {i // i ∉ Set.range u}).sumCongr r).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ Set.range u)))
  refine ⟨v.symm,fun j => v.symm_apply_eq.mpr ?_⟩
  rfl

lemma cylinder (u : J ↪ I) (B : Set (J → S)) :
    (law J ν).real B ≤ (law I ν).real {x | x ∘ u ∈ B} := by
  obtain ⟨e,he⟩ := split_labels u
  let C := {i // i ∉ Set.range u}
  let f := (MeasurableEquiv.sumPiEquivProdPi (fun _ : C ⊕ J => S)).symm
  let g : (C → S) × (J → S) → I → S := fun z => f z ∘ e
  have hg : MeasurePreserving g ((law C ν).prod (law J ν)) (law I ν) :=
    (select_law ν e.toEmbedding).comp (measurePreserving_sumPiEquivProdPi_symm (fun _ => ν))
  let F := {x : I → S | x ∘ u ∈ B}
  have hi : 1 * (law J ν).real B ≤ ((law C ν).prod (law J ν)).real (g ⁻¹' F) := by
    apply fiber_prod _ _ _ _ zero_le_one
    intro z hz
    rw [← probReal_univ (μ := law C ν)]
    refine measureReal_mono fun y _ => ?_
    have hx : (g (y,z)) ∘ u = z := by
      funext j
      change f (y,z) (e (u j)) = z j
      rw [he]
      rfl
    change g (y,z) ∘ u ∈ B
    rwa [hx]
  rw [one_mul] at hi
  exact hi.trans (ENNReal.toReal_mono (measure_ne_top _ _) (hg.measure_preimage_le F))

end SomeBounds.Decoupling.Packing
end
