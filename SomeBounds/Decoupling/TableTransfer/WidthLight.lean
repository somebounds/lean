import SomeBounds.Decoupling.TableTransfer.WidthMask
import SomeBounds.Decoupling.TableTransfer.WidthFew

/-!
# A common cutoff for every partition on a section
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {I : Finset D} (J : Finpartition I) {d : D}
variable {p b : ℝ}

def small (I : Finset D) (d : D) (p b : ℝ) (a : L × C) :=
  p^p * allAt P h (Function.update z d a) I p ≤ b^p

lemma all_power (hp : 2 ≤ p) :
    (costOf J p * sectionNorm P z J h)^p ≤ allAt P h z I p := by
  rw [cost_eq J hp (apply_nonneg _ _)]
  exact amount_le P h z J hp

lemma root_first (hp : 2 ≤ p) (hb : 0 < b)
    (hu : both P h z I d p ≤ b^p) (K : Finpartition (insert d I)) :
    costOf K p * sectionNorm P z K (cut h d (small P h z I d p b)) ≤ b := by
  refine (mul_le_mul_of_nonneg_left
    (contract P h z K d _ (mem_insert_self d I)) (cost_nn K hp)).trans ?_
  apply (Real.rpow_le_rpow_iff (mul_nonneg (cost_nn K hp) (apply_nonneg _ _))
    hb.le (by linarith : 0 < p)).mp
  exact (all_power P h z K hp).trans ((le_add_of_nonneg_right (fixed_nn P h z hp I d)).trans hu)

lemma root_second (hp : 2 ≤ p) (hd : d ∉ I) (hb : 0 < b) (a : L × C) :
    p * (costOf J p * sectionNorm P (Function.update z d a) J
      (cut h d (small P h z I d p b))) ≤ b := by
  rw [cut_entry P h z J d _ hd]
  split
  next he =>
    have hp₀ : 0 < p := by linarith
    have hv := mul_nonneg (cost_nn J hp)
      (apply_nonneg (sectionNorm P (Function.update z d a) J) h)
    apply (Real.rpow_le_rpow_iff (mul_nonneg hp₀.le hv) hb.le hp₀).mp
    rw [Real.mul_rpow hp₀.le hv]
    exact (mul_le_mul_of_nonneg_left (all_power P h _ J hp) (by positivity : 0 ≤ p^p)).trans he
  rw [mul_zero,mul_zero]
  exact hb.le

lemma below (hp : 2 ≤ p) (hb : 0 < b) {x y : ℝ} (hx : 0 ≤ x)
    (hy : b^p ≤ y) (hz : x^p ≤ y) :
    b^(p-1) * x ≤ y := by
  rcases le_or_gt x b with h | h
  · refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ b^(p-1))).trans ?_
    rw [← Real.rpow_add_one hb.ne',sub_add_cancel]
    exact hy
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb.le h.le
    (by linarith : 0 ≤ p-1)) hx).trans ?_
  rw [← Real.rpow_add_one (hb.trans h).ne',sub_add_cancel]
  exact hz

lemma big_entry (hp : 2 ≤ p) (hd : d ∉ I) (hb : 0 < b) (i : L) (c : C) :
    b^(p-1) * (costOf J p * sectionNorm P z J ((P.row (E := ℝ) d).put i c
      (cut h d (fun a => ¬ small P h z I d p b a)))) ≤
    p^p * allAt P h (Function.update z d (i,c)) I p := by
  rw [fix_eq P _ z J hd,cut_entry P h z J d _ hd]
  split
  next he =>
    refine below hp hb (mul_nonneg (cost_nn J hp) (apply_nonneg _ _))
      (le_of_not_ge he) ?_
    exact (all_power P h _ J hp).trans
      (le_mul_of_one_le_left (all_nn P h _ hp _) (Real.one_le_rpow (by linarith) (by linarith)))
  rw [mul_zero,mul_zero]
  exact mul_nonneg (by positivity) (all_nn P h _ hp _)

lemma big_total (hp : 2 ≤ p) (hd : d ∉ I) (hb : 0 < b) (hu : both P h z I d p ≤ b^p) :
    costOf J p * (∑ i, ∑ c, P.mass d i c * sectionNorm P z J ((P.row (E := ℝ) d).put i c
      (cut h d (fun a => ¬ small P h z I d p b a)))) ≤ b := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < b^(p-1))
  rw [← Real.rpow_add_one hb.ne',sub_add_cancel]
  refine le_trans ?_ ((le_add_of_nonneg_left (all_nn P h z hp (insert d I))).trans hu)
  rw [fixedRow,Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun c _ => ?_
  change b^(p-1) * (costOf J p * (P.mass d i c * _)) ≤ p^p * (P.mass d i c * _)
  rw [mul_left_comm (costOf J p),mul_left_comm _ (P.mass d i c),mul_left_comm (p^p)]
  exact mul_le_mul_of_nonneg_left (big_entry P h z J hp hd hb i c) (P.pos d i c)

end SomeBounds.Decoupling.RowWidth
end
