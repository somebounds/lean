import SomeBounds.Decoupling.UniformTail.LLimit

/-!
# Bounding the product by a power using Bernoulli's inequality
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

lemma unit_nonneg (h : m ≤ j) : 0 ≤ unitCost m j := by
  have h' : (m:ℝ) ≤ j := by exact_mod_cast h
  exact div_nonneg (by linarith) (by positivity)

lemma unit_bound (m j : ℕ) : unitCost m j ≤ ((j:ℝ)/(j+1))^m := by
  have hl : -2 ≤ -(1/((j:ℝ)+1)) := by
    have := one_div_le_one_div_of_le zero_lt_one
      (show (1:ℝ) ≤ j+1 by simp)
    linarith
  have h := one_add_mul_le_pow hl m
  rw [show 1 + -(1/((j:ℝ)+1)) = (j:ℝ)/(j+1) by field_simp; ring] at h
  exact le_trans (le_of_eq (by unfold unitCost; field_simp; ring)) h

theorem limit_bound (hm : 1 ≤ m) (hb : m ≤ b) (hk : b ≤ k) :
    limitCost m b k ≤ ((b:ℝ)/k)^m := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hm.trans hb
  induction k, hk using Nat.le_induction with
  | base => simp [limitCost,div_self hp.ne']
  | succ j hj ih =>
    have hj' : 0 < (j:ℝ) := by exact_mod_cast (hm.trans hb).trans hj
    rw [limitCost,prod_Ico_succ_top hj]
    refine (mul_le_mul ih (unit_bound m j) (unit_nonneg (hb.trans hj)) (by positivity)).trans_eq ?_
    rw [← mul_pow,Nat.cast_add,Nat.cast_one]
    congr 1
    field_simp

end SomeBounds.Decoupling.OutsideWindow
end
