import SomeBounds.Decoupling.TableTransfer.GaussFold

/-!
# The comparison of a Rademacher supremum to a Gaussian supremum
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth


open SignContraction
variable {A T : Type*} [Fintype A]

def applyCoeffs (v g : A → ℝ) := ∑ i, g i * v i

lemma folding_int (v : A → ℝ) (e : A → Bool) :
    Integrable (fun g => applyCoeffs v (foldAbs e g)) (normals A) := by
  exact integrable_finsetSum _ (f := fun (i : A) (g : A → ℝ) => sign (e i) * |g i| * v i)
    fun i _ => ((coord_int i).const_mul (sign (e i))).mul_const (v i)

lemma folding_mean (v : A → ℝ) (e : A → Bool) :
    (∫ g, applyCoeffs v (foldAbs e g) ∂normals A) = meanAbs * dot v e := by
  unfold applyCoeffs foldAbs
  rw [integral_finsetSum _ (f := fun (i : A) (g : A → ℝ) => sign (e i) * |g i| * v i)
    (fun i _ => ((coord_int i).const_mul (sign (e i))).mul_const (v i))]
  simp only [integral_mul_const,integral_const_mul,coord_mean,dot,partialSum,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem normal_comparison [Nonempty T] (v : T → A → ℝ) {W : (A → ℝ) → ℝ}
    (hm : Measurable W) (hw : Integrable W (normals A))
    (hu : ∀ g t, |applyCoeffs (v t) g| ≤ W g) :
    meanAbs * (𝔼 e, ⨆ t, |dot (v t) e|) ≤ ∫ g, W g ∂normals A := by
  have hn (g) := (abs_nonneg _).trans (hu g (Classical.arbitrary T))
  rw [mul_expect,← folded_mean hm hw hn]
  refine expect_le_expect fun e _ => ?_
  rw [Real.mul_iSup_of_nonneg abs_pos.le]
  refine ciSup_le fun t => ?_
  rw [← abs_of_pos abs_pos,← abs_mul,← folding_mean]
  have hi := folding_int (v t) e
  refine (abs_integral_le_integral_abs (f := fun g => applyCoeffs (v t) (foldAbs e g))).trans ?_
  exact integral_mono hi.abs (folded_int hm hw hn e) fun g => hu _ t

end SomeBounds.Decoupling.FixedRow
end
