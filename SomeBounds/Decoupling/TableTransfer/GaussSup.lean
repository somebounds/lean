import SomeBounds.Decoupling.TableTransfer.GaussCompare

/-!
# Measurability and integration for a bounded family of linear tests
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth


variable {A T : Type*} [Fintype A] (v : T → A → ℝ)
    (r : A → ℝ)

def gaussianSup (g : A → ℝ) := ⨆ t, |applyCoeffs (v t) g|

lemma test_bound (hv : ∀ t i, |v t i| ≤ r i) (g : A → ℝ) (t : T) :
    |applyCoeffs (v t) g| ≤ ∑ i, |g i| * r i := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv t i) (abs_nonneg _)

lemma test_bdd (hv : ∀ t i, |v t i| ≤ r i) (g : A → ℝ) :
    BddAbove (Set.range fun t => |applyCoeffs (v t) g|) :=
  ⟨_,by rintro _ ⟨t,rfl⟩; exact test_bound v r hv g t⟩

lemma gaussian_meas (hv : ∀ t i, |v t i| ≤ r i) :
    Measurable (gaussianSup v) := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_ciSup (f := fun t g => |applyCoeffs (v t) g|)
    (test_bdd v r hv) (fun _ => Continuous.lowerSemicontinuous (by unfold applyCoeffs; fun_prop))

variable [Nonempty T]

lemma gaussian_int (hv : ∀ t i, |v t i| ≤ r i) :
    Integrable (gaussianSup v) (normals A) := by
  have hi : Integrable (fun g => ∑ i, |g i| * r i) (normals A) :=
    integrable_finsetSum _ (f := fun i (g : A → ℝ) => |g i| * r i)
      fun i _ => (coord_int i).mul_const (r i)
  apply hi.mono' (gaussian_meas v r hv).aestronglyMeasurable
  filter_upwards with g
  have hn : 0 ≤ gaussianSup v g := Real.iSup_nonneg fun _ => abs_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact ciSup_le (test_bound v r hv g)

theorem compare_sup (hv : ∀ t i, |v t i| ≤ r i) :
    meanAbs * (𝔼 e, ⨆ t, |dot (v t) e|) ≤ ∫ g, gaussianSup v g ∂normals A :=
  normal_comparison v (gaussian_meas v r hv) (gaussian_int v r hv)
    (fun g t => le_ciSup (test_bdd v r hv g) t)

end SomeBounds.Decoupling.FixedRow
end
