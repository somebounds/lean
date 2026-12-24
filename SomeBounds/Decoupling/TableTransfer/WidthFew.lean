import SomeBounds.Decoupling.TableTransfer.WidthSigns
import SomeBounds.Decoupling.TableTransfer.WidthInput

/-!
# At most p labels in the fresh row
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {I : Finset D} (J : Finpartition I) {d : D}
variable {p B : ℝ}

def entry (d : D) (i : L) (c : C) := sectionNorm P (Function.update z d (i,c)) J h

lemma entry_le (hd : d ∉ I) (x : L → C) :
    sectionNorm P z J ((P.row (E := ℝ) d).sumMap x h) ≤
    (Fintype.card L : ℝ) * peakRow (entry P h z J d) x := by
  rw [Row.sumMap,LinearMap.sum_apply]
  refine (semi_sum _ _ _).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [fix_eq P h z J hd]
  exact le_ciSup (f := fun j => entry P h z J d j (x j)) (Set.finite_range _).bddAbove i

lemma mean_max (hd : d ∉ I) :
    (P.row d).mean (sectionNorm P z J) h ≤ (Fintype.card L : ℝ) * rowMax P h z J d := by
  let r := P.row (E := ℝ) d
  let b := peakRow (entry P h z J d)
  have hs := average_root r.law (fun x => b x ^ 2) r.law_nn (row_total r) (fun _ => sq_nonneg _)
  have hn (x) : 0 ≤ b x := Real.iSup_nonneg fun _ => apply_nonneg _ _
  simp only [Real.sqrt_sq (hn _)] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (Fintype.card L)))
  rw [Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm (Fintype.card L : ℝ)]
  exact mul_le_mul_of_nonneg_left (entry_le P h z J hd x) (r.law_nn x)

lemma self_coarse : J ∈ coarser J I := by
  rw [coarser,mem_filter]
  exact ⟨mem_univ _,fun A hA => ⟨A,hA,Subset.rfl⟩⟩

lemma coarse_max (hp : 2 ≤ p) (d : D) :
    p * costOf J p * rowMax P h z J d ≤ coarseSum P h z I J d p := by
  refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun K _ =>
    mul_nonneg (cost_nn K hp) (apply_nonneg _ _)))
  exact single_le_sum (fun K _ => mul_nonneg (mul_nonneg (by linarith) (cost_nn K hp))
    (Real.sqrt_nonneg _)) (self_coarse J)

lemma few (hp : 2 ≤ p) (hn : (Fintype.card L : ℝ) ≤ p) (hd : d ∉ I) :
    costOf J p * (P.row d).mean (sectionNorm P z J) h ≤ coarseSum P h z I J d p := by
  refine le_trans ?_ (coarse_max P h z J hp d)
  rw [mul_right_comm p, mul_comm _ (costOf J p)]
  exact mul_le_mul_of_nonneg_left ((mean_max P h z J hd).trans
    (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))) (cost_nn J hp)

end SomeBounds.Decoupling.RowWidth
end
