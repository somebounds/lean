import SomeBounds.Decoupling.TableTransfer.GaussSup

/-!
# Flatten two indexing sets into one Gaussian axis
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth


variable {L A T : Type*} [Fintype L] [Fintype A] [Nonempty T]
    (v : T → L × A → ℝ) (r : L × A → ℝ)

def byRows (e : L → A → Bool) := ⨆ t, |∑ i, dot (fun u => v t (i,u)) (e i)|

theorem compare_rows (hv : ∀ t i, |v t i| ≤ r i) :
    meanAbs * bitMean (byRows v) ≤ ∫ g, gaussianSup v g ∂normals (L × A) := by
  refine le_trans ?_ (compare_sup v r hv)
  refine le_of_eq (congrArg (meanAbs * ·) ?_)
  let e : (L × A → Bool) ≃ (L → A → Bool) := Equiv.curry L A Bool
  have h : (𝔼 ζ, byRows v (e ζ)) = bitMean (byRows v) :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  rw [← h]
  refine Eq.trans (bit_instances (fun ζ => byRows v (e ζ)) (t :=
    @Pi.instFintype (L × A) (fun _ => Bool) (fun a b => Classical.propDecidable (a = b))
      inferInstance (fun _ => inferInstance))) ?_
  simp only [byRows,dot,partialSum,Fintype.sum_prod_type]
  rfl

end SomeBounds.Decoupling.FixedRow
end
