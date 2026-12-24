import SomeBounds.Decoupling.StoppedGrowth.BlockMix

/-!
# Relabel the slots of a kernel

The order of the slots used to write a partial sum can change between
blocks. A permutation of independent identically distributed coordinates
preserves both the centering conditions and the full row moment.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {J H E : Type*} [Fintype J] [Fintype H] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (J → E) → ℝ}

def relabel (e : J ≃ H) (g : (J → E) → ℝ) (x : H → E) := g (x ∘ e)

lemma Kernel.relabeling (hg : Kernel μ p g) (e : J ≃ H) :
    Kernel μ p (relabel e g) := by
  have ht := keep_law μ e.toEmbedding
  refine ⟨hg.meas.comp ht.measurable,hg.lp.comp_measurePreserving ht,?_⟩
  intro j
  filter_upwards [ht.quasiMeasurePreserving.ae (hg.zero (e.symm j))] with x hx
  refine Eq.trans ?_ hx
  let f := fun z => g (draw {e.symm j} (x ∘ e) z)
  have hf : Measurable f := hg.meas.comp
    ((draw_law (P := fun _ : J => μ) {e.symm j}).measurable.comp measurable_prodMk_left)
  have he := integral_map (μ := iid H μ) ht.measurable.aemeasurable hf.aestronglyMeasurable
  rw [ht.map_eq] at he
  refine Eq.trans ?_ he.symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  apply congrArg g
  funext l
  by_cases h : e l = j
  · have hh : l = e.symm j := e.eq_symm_apply.mpr h
    simp [draw,hh]
  have hh : l ≠ e.symm j := fun heq => h (e.eq_symm_apply.mp heq)
  simp [draw,h,hh]

omit [MeasurableSpace E] in
lemma box_relabel {I : Type*} [Fintype I] (e : J ≃ H) (g : (J → E) → ℝ) (x : H → I → E) :
    box I (relabel e g) x = box I g (x ∘ e) := by
  let f : (H → I) ≃ (J → I) := Equiv.arrowCongr e.symm (Equiv.refl I)
  exact Equiv.sum_comp f (fun k => g fun j => (x ∘ e) j (k j))

lemma Kernel.D_relabel (I : Type*) [Fintype I] (hg : Kernel μ p g)
    (hp : 1 ≤ p) (e : J ≃ H) : D I μ p (relabel e g) = D I μ p g := by
  have h := keep_law (iid I μ) e.toEmbedding
  have hf := (hg.blocks I hp).meas
  have he := integral_map (μ := iid H (iid I μ)) (f := fun x => |box I g x|^p)
    h.measurable.aemeasurable ((continuous_abs.measurable.comp hf).pow_const p).aestronglyMeasurable
  rw [h.map_eq] at he
  unfold D moment
  simp only [box_relabel]
  exact congrArg (fun z : ℝ => z ^ p⁻¹) he.symm

end SomeBounds.Decoupling.StoppedBlocks
end
