import SomeBounds.Decoupling.StoppedGrowth.BlockGrowth

/-!
# Read the blocks as one longer row

A choice in a long row is a block number paired with a position in that
block. The product indexing keeps the equality exact for all row lengths.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {J I B E : Type*} [Fintype J] [Fintype I] [Fintype B] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (J → E) → ℝ}

def stack (x : I → B → E) (i : I × B) := x i.1 i.2

lemma stack_law (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (stack (I := I) (B := B) (E := E))
      (iid I (iid B μ)) (iid (I × B) μ) := by
  have hm : Measurable (stack (I := I) (B := B) (E := E)) :=
    Measurable.of_eval fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  have he : (stack (I := I) (B := B) (E := E)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i => Set.pi Set.univ fun b => s (i,b)) := by
    ext x
    simp [Set.mem_pi,stack]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,Measure.pi_pi,Fintype.prod_prod_type]
  exact prod_congr rfl fun _ _ => Measure.pi_pi _ _

def joint (J I B : Type*) : ((J → I) × (J → B)) ≃ (J → I × B) where
  toFun k j := (k.1 j,k.2 j)
  invFun k := (fun j => (k j).1, fun j => (k j).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [MeasurableSpace E] in
lemma box_stack [MeasurableSpace E] (g : (J → E) → ℝ) (x : J → I → B → E) :
    box I (box B g) x = box (I × B) g (fun j => stack (x j)) := by
  unfold box
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (joint J I B) (fun k => g fun j => stack (x j) (k j))

lemma Kernel.product (I B : Type*) [Fintype I] [Fintype B] (hg : Kernel μ p g) (hp : 1 ≤ p) :
    moment (iid I (iid B μ)) p (box I (box B g)) =
    moment (iid (I × B) μ) p (box (I × B) g) := by
  have hm : MeasurePreserving (fun x : J → I → B → E => fun j => stack (x j))
      (iid J (iid I (iid B μ))) (iid J (iid (I × B) μ)) :=
    measurePreserving_pi _ _ (fun _ => stack_law μ)
  have hf := (hg.blocks (I × B) hp).meas
  have heq := integral_map (μ := iid J (iid I (iid B μ))) (f := fun x => |box (I × B) g x|^p)
    hm.measurable.aemeasurable ((continuous_abs.measurable.comp hf).pow_const p).aestronglyMeasurable
  rw [hm.map_eq] at heq
  unfold moment
  simp only [box_stack]
  exact heq.symm

def D (I : Type*) [Fintype I] (μ : Measure E) (p : ℝ) (g : (J → E) → ℝ) :=
  moment (iid I μ) p (box I g) ^ p⁻¹

lemma root_four {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p)
    (h : (4:ℝ)^p * a ≤ b) : a ^ p⁻¹ ≤ b ^ p⁻¹ / 4 := by
  have hp0 := zero_lt_one.trans_le hp
  rw [le_div_iff₀ (by norm_num),mul_comm,
    ← Real.rpow_le_rpow_iff (by positivity) (Real.rpow_nonneg hb _) hp0,
    Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul ha,← Real.rpow_mul hb,
    inv_mul_cancel₀ hp0.ne',Real.rpow_one,Real.rpow_one]
  exact h

/-- Grow every free row by the same factor. The original kernel need
only be measurable, in Lp, and centered in each slot almost everywhere. -/
theorem Kernel.product_growth (I B : Type*) [Fintype I] [Fintype B] [Nonempty J]
    (hg : Kernel μ p g) (hp : 1 ≤ p) (hu : p ≤ 2) (hi : 65536 ≤ Fintype.card I) :
    D B μ p g ≤ D (I × B) μ p g / 4 := by
  have he := (hg.blocks B hp).grow I hp hu hi
  rw [hg.product I B hp] at he
  unfold D
  exact root_four (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => by positivity) hp he

end SomeBounds.Decoupling.StoppedBlocks
end
