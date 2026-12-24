module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# Work backward from the last occupied block

A block value costs the variation on that block plus a quarter of
the following block value. Only the final block uses the stopped
quantity. Add the inequalities along the finite path before taking
any expectations.
-/
open Finset
open scoped Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks

variable {p a b c : ℝ}

lemma twice (hp : 1 ≤ p) (hu : p ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ 2*b) :
    a^p ≤ 4*b^p := by
  have hi := Real.rpow_le_rpow ha h (zero_le_one.trans hp)
  have hc : (2:ℝ)^p ≤ 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu).trans ?_
    norm_num [Real.rpow_two]
  rw [Real.mul_rpow (by norm_num) hb] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hb _))

lemma half (hp : 1 ≤ p) (ha : 0 ≤ a) (h : 2*a ≤ c) : a^p ≤ c^p/2 := by
  have hi := Real.rpow_le_rpow (by positivity) h (zero_le_one.trans hp)
  have hc : (2:ℝ) ≤ 2^p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp
  rw [Real.mul_rpow (by norm_num) ha] at hi
  linarith only [hi,mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ha p)]

lemma before (hp : 1 ≤ p) (hu : p ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : a ≤ b+c/4) : a^p ≤ 4*b^p + c^p/2 := by
  by_cases hs : a ≤ 2*b
  · exact (twice hp hu ha hb hs).trans (le_add_of_nonneg_right (by positivity))
  exact (half hp ha (by linarith : 2*a ≤ c)).trans (le_add_of_nonneg_left (by positivity))

lemma final_block (hp : 1 ≤ p) (hu : p ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : a ≤ b+c) : a^p ≤ 4*b^p + 4*c^p := by
  by_cases hs : a ≤ 2*b
  · exact (twice hp hu ha hb hs).trans (le_add_of_nonneg_right (by positivity))
  exact (twice hp hu ha hc (by linarith)).trans (le_add_of_nonneg_left (by positivity))

/-- A pathwise bound, uniform in the index of the last occupied block. -/
theorem backward (hp : 1 ≤ p) (hu : p ≤ 2) {A B : ℕ → ℝ} {n : ℕ} {L : ℝ}
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j) (hL : 0 ≤ L)
    (h : ∀ j < n, A j ≤ B j + A (j+1)/4) (hs : A n ≤ B n + L) :
    (∑ j ∈ range (n+1), A j ^ p) ≤ 8 * ((∑ j ∈ range (n+1), B j ^ p) + L^p) := by
  have h1 := sum_le_sum (s := range n) (fun j hj =>
    before hp hu (hA j) (hB j) (hA (j+1)) (h j (mem_range.mp hj)))
  simp only [sum_add_distrib,← mul_sum,div_eq_mul_inv,← sum_mul] at h1
  have h2 := final_block hp hu (hA n) (hB n) hL hs
  have h3 := sum_range_succ' (fun j => A j ^ p) n
  rw [sum_range_succ] at h3
  rw [sum_range_succ,sum_range_succ]
  linarith only [h1,h2,h3,Real.rpow_nonneg (hA 0) p]

end SomeBounds.Decoupling.StoppedBlocks
end
