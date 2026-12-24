import SomeBounds.Decoupling.UniformTail.LPowers

/-!
# How many independent rectangles suffice
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

variable {r d : ℕ}

def ceiling (K : ℝ) (r : ℕ) := 1 - (K-1)*(1/r)/K

lemma one_copy (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) (h : x < 1/2) :
    x^m < ceiling (2^m) 1 := by
  have hp : (2:ℝ)^m > 0 := by positivity
  refine lt_of_lt_of_eq (pow_lt_pow_left₀ h hx (Nat.ne_of_gt hm)) ?_
  rw [div_pow,one_pow,ceiling,Nat.cast_one]
  field_simp
  ring

lemma many_copies (hm : 2 ≤ m) {x y : ℝ} (hx : 0 ≤ x) (hy : 2 ≤ y)
    (h : x < y/(y+1)) : x^m < 1 - ((2:ℝ)^m-1)*(1/y)/2^m := by
  have hp : 0 < y := by linarith
  have hu : y/(y+1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine lt_of_le_of_lt (pow_le_pow_of_le_one hx (h.trans hu).le hm) ?_
  refine (pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0)).trans ?_
  have h₁ : (y/(y+1))^2 < 1 - 1/y := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ y-2 by linarith) (show 0 ≤ y+1 by linarith)]
  refine h₁.trans_le (sub_le_sub_left ?_ _)
  rw [div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ 1/y by positivity]

theorem slack (hm : 2 ≤ m) (hb : m ≤ b) (hd : 1 ≤ d) :
    limitCost m b (b+d) < ceiling (2^m) (b/d+1) := by
  have hc : (b:ℝ) < (d:ℝ)*(↑(b/d:ℕ)+1) := by exact_mod_cast Nat.lt_mul_div_succ b hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  apply lt_of_le_of_lt (limit_bound (by omega) hb (Nat.le_add_right b d))
  rw [Nat.cast_add]
  by_cases h : b/d = 0
  · rw [h,Nat.zero_add]
    refine one_copy (by omega) (by positivity) ?_
    rw [Nat.cast_eq_zero.mpr h] at hc
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [ceiling,Nat.cast_add,Nat.cast_one]
  refine many_copies hm (by positivity) (by
    have hh : 2 ≤ (b/d+1:ℕ) := Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr h)
    exact_mod_cast hh) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hc]

end SomeBounds.Decoupling.OutsideWindow
end
