import SomeBounds.Decoupling.TableTransfer.WidthMax

/-!
# One-row symmetrization under a seminorm
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

open scoped BigOperators
variable {L C V : Type*} [Fintype L] [Fintype C] [AddCommGroup V] [Module ℝ V]
  (r : Row L C V) (N : Seminorm ℝ V) (v : V)

def withSigns (e : L → Bool) (x : L → C) :=
  ∑ i, SignContraction.sign (e i) • r.put i (x i) v

def symMean := 𝔼 e : L → Bool, ∑ x, r.law x * N (withSigns r v e x)

lemma row_total : ∑ x, r.law x = 1 := by
  simp only [Row.law,← Fintype.prod_sum,r.total,prod_const_one]

lemma semi_sum {A : Type*} (T : Finset A) (f : A → V) :
    N (∑ i ∈ T, f i) ≤ ∑ i ∈ T, N (f i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (map_add_le_add N _ _).trans (add_le_add le_rfl ih)

lemma row_zero (hc : r.centered v) : ∑ x, r.law x • r.sumMap x v = 0 := by
  simp only [Row.sumMap,LinearMap.sum_apply,smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  have he := replace_weight r.mass i (r.mass i) (fun x => r.put i (x i) v) (r.total i)
  simp only [Function.update_eq_self,Function.update_self,hc i] at he
  exact he.symm.trans (by simp [pair])

lemma ghost (hc : r.centered v) (x : L → C) :
    N (r.sumMap x v) ≤ ∑ y, r.law y * N (r.sumMap x v - r.sumMap y v) := by
  have he : ∑ y, r.law y • (r.sumMap x v - r.sumMap y v) = r.sumMap x v := by
    simp only [smul_sub,sum_sub_distrib,← Finset.sum_smul,row_total,row_zero r v hc,one_smul,sub_zero]
  refine (congrArg N he.symm).trans_le ((semi_sum N _ _).trans_eq ?_)
  exact sum_congr rfl fun y _ => by rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (r.law_nn _)]

def twins (e : L → Bool) : ((L → C) × (L → C)) ≃ ((L → C) × (L → C)) where
  toFun z := (fun i => if e i then z.1 i else z.2 i,fun i => if e i then z.2 i else z.1 i)
  invFun z := (fun i => if e i then z.1 i else z.2 i,fun i => if e i then z.2 i else z.1 i)
  left_inv z := by ext i <;> cases h : e i <;> simp [h]
  right_inv z := by ext i <;> cases h : e i <;> simp [h]

lemma twins_law (e : L → Bool) (z : (L → C) × (L → C)) :
    r.law (twins e z).1 * r.law (twins e z).2 = r.law z.1 * r.law z.2 := by
  simp only [Row.law,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases h : e i <;> simp [twins,h,mul_comm]

lemma twins_diff (e : L → Bool) (z : (L → C) × (L → C)) :
    r.sumMap (twins e z).1 v - r.sumMap (twins e z).2 v =
    withSigns r v e z.1 - withSigns r v e z.2 := by
  simp only [Row.sumMap,LinearMap.sum_apply,withSigns,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : e i <;> simp [twins,h,SignContraction.sign,sub_eq_add_neg,add_comm]

lemma reindex (e : L → Bool) :
    (∑ x, r.law x * ∑ y, r.law y * N (r.sumMap x v - r.sumMap y v)) =
    ∑ x, r.law x * ∑ y, r.law y * N (withSigns r v e x - withSigns r v e y) := by
  have he := (twins e).sum_comp (fun z : (L → C) × (L → C) =>
    r.law z.1 * r.law z.2 * N (r.sumMap z.1 v - r.sumMap z.2 v))
  simp only [twins_law,twins_diff,Fintype.sum_prod_type] at he
  simp only [Finset.mul_sum,← mul_assoc]
  exact he.symm

lemma twice (f : (L → C) → V) :
    (∑ x, r.law x * ∑ y, r.law y * N (f x - f y)) ≤ 2 * ∑ x, r.law x * N (f x) := by
  have he (x y) : N (f x - f y) ≤ N (f x) + N (f y) := by
    rw [sub_eq_add_neg]
    exact (map_add_le_add N _ _).trans_eq (by rw [map_neg_eq_map])
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (he x y) (r.law_nn y)) (r.law_nn x)).trans_eq ?_
  simp only [mul_add,sum_add_distrib,← Finset.sum_mul,row_total,one_mul,two_mul]

theorem symmetrize (hc : r.centered v) : r.mean N v ≤ 2 * symMean r N v := by
  rw [symMean,Finset.mul_expect]
  refine Finset.le_expect univ_nonempty fun e _ => ?_
  exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ghost r N v hc x) (r.law_nn x)).trans
    ((reindex r N v e).trans_le (twice r N (withSigns r v e)))

end SomeBounds.Decoupling.RowWidth
end
