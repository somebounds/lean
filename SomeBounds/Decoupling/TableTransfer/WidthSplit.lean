import SomeBounds.Decoupling.TableTransfer.WidthSigns

/-!
# The contribution of the deleted entries
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {L C V : Type*} [Fintype L] [Fintype C] [AddCommGroup V] [Module ℝ V]
  (r : Row L C V) (N : Seminorm ℝ V) (v w : V)

lemma signs_add (e : L → Bool) (x : L → C) :
    withSigns r (v + w) e x = withSigns r v e x + withSigns r w e x := by
  simp only [withSigns,map_add,smul_add,sum_add_distrib]

lemma signs_le (e : L → Bool) (x : L → C) :
    N (withSigns r v e x) ≤ ∑ i, N (r.put i (x i) v) := by
  refine (semi_sum N _ _).trans_eq (sum_congr rfl fun i _ => ?_)
  rw [map_smul_eq_mul,Real.norm_eq_abs]
  cases h : e i <;> simp [SignContraction.sign]

lemma sum_entries (a : L → C → ℝ) :
    (∑ x, r.law x * ∑ i, a i (x i)) = ∑ i, ∑ c, r.mass i c * a i c := by
  have he (i : L) :
      pair r.mass (fun x => a i (x i)) = ∑ c, r.mass i c * a i c := by
    rw [← redraw _ _ i (r.total i)]
    simp only [Function.update_self,pair_const r.mass r.total]
  simp_rw [← he]
  simp only [pair,smul_eq_mul,Finset.mul_sum,Row.law]
  rw [sum_comm]

theorem split_cost :
    symMean r N (v + w) ≤ symMean r N v + ∑ i, ∑ c, r.mass i c * N (r.put i c w) := by
  have he (e : L → Bool) :
      (∑ x, r.law x * N (withSigns r (v + w) e x)) ≤
      (∑ x, r.law x * N (withSigns r v e x)) + ∑ i, ∑ c, r.mass i c * N (r.put i c w) := by
    rw [← sum_entries r (fun i c => N (r.put i c w)),← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add,signs_add]
    exact mul_le_mul_of_nonneg_left ((map_add_le_add N _ _).trans
      (add_le_add le_rfl (signs_le r N w e x))) (r.law_nn x)
  refine (Finset.expect_le_expect fun e _ => he e).trans_eq ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  rfl

end SomeBounds.Decoupling.RowWidth
end
