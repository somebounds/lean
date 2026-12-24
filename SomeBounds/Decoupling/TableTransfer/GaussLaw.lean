import SomeBounds.Decoupling.TableTransfer.CutBits

/-!
# Absolute first moment and sign invariance of independent Gaussian entries
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth


open SignContraction
def normal := gaussianReal 0 1

def meanAbs := ∫ t : ℝ, |t| ∂normal

lemma abs_int : Integrable (fun t : ℝ => |t|) normal := by
  have h : MemLp id 1 normal := by
    simpa only [ENNReal.coe_one,normal] using (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
  exact (memLp_one_iff_integrable.mp h).abs

lemma abs_pos : 0 < meanAbs := by
  rw [meanAbs,integral_pos_iff_support_of_nonneg (fun _ => abs_nonneg _) abs_int]
  have he : Function.support (fun t : ℝ => |t|) = ({0} : Set ℝ)ᶜ := by
    ext t
    simp [Function.mem_support]
  rw [he,normal,measure_compl (measurableSet_singleton _) (measure_ne_top _ _)]
  have hz : gaussianReal 0 1 {0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)
  simp [hz]

variable {A : Type*} [Fintype A]

def normals (A : Type*) [Fintype A] := Measure.pi (fun _ : A => normal)

lemma normal_eval (i : A) : MeasurePreserving (Function.eval i) (normals A) normal := by
  unfold normals normal
  exact measurePreserving_eval (fun _ => gaussianReal 0 1) i

lemma coord_int (i : A) : Integrable (fun g : A → ℝ => |g i|) (normals A) :=
  (normal_eval i).integrable_comp_of_integrable abs_int

lemma coord_mean (i : A) : (∫ g : A → ℝ, |g i| ∂normals A) = meanAbs := by
  rw [meanAbs,← (normal_eval i).map_eq,integral_map (normal_eval i).measurable.aemeasurable
    (by rw [(normal_eval i).map_eq]; exact abs_int.aestronglyMeasurable)]

def flip (e : A → Bool) (g : A → ℝ) := fun i => sign (e i) * g i

lemma flip_law (e : A → Bool) : MeasurePreserving (flip e) (normals A) (normals A) := by
  unfold normals normal
  apply measurePreserving_pi _ _ (f := fun i t => sign (e i) * t)
  intro i
  refine ⟨by fun_prop, ?_⟩
  cases e i
  · simp [sign,gaussianReal_map_neg]
  · simp [sign]

end SomeBounds.Decoupling.FixedRow
end
