import SomeBounds.Decoupling.UniformTail.UFactorial

/-!
# At least half of the expected retained tuples occur at sizes up to the target
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {j k b m N : ℕ}

def saved (m k i : ℕ) := if i ≤ k then C i m else 0

lemma saved_point (m k i : ℕ) :
    C i m * ((k:ℝ)+1) ≤ C i m * i + saved m k i * ((k:ℝ)+1-m) := by
  by_cases h : i ≤ k
  · rw [saved,ite_eq_left h]
    by_cases h' : m ≤ i
    · have hr : (m:ℝ) ≤ i := by exact_mod_cast h'
      linarith only [mul_le_mul_of_nonneg_left hr (Cnonneg i m)]
    rw [lowC (by omega : i < m)]
    simp
  rw [saved,ite_eq_right h,zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast show k+1 ≤ i by omega) (Cnonneg i m)

theorem saved_mean (hm : 1 ≤ m) (hk : 2*m ≤ k) (hn : k ≤ N) (hN : N ≤ 32*k) :
    C N m / 128^m / 2 ≤ mix N (saved m k) := by
  have hj : m+1 ≤ N := by omega
  have h := mix_le (N := N) (fun i _ => saved_point m k i)
  rw [mix_mul,binomial_mean (show m ≤ N by omega),mix_add,binomial_first hj,mix_mul] at h
  have h₁ : (N:ℝ) ≤ 32*k := by exact_mod_cast hN
  have h₂ : 2*(m:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ)+1-m := by linarith
  have he : (m:ℝ) + ((N:ℝ)-m)/128 ≤ ((k:ℝ)+1) - ((k:ℝ)+1-m)/2 := by linarith
  have hc : 0 ≤ C N m / 128^m := div_nonneg (Cnonneg ..) (by positivity)
  apply le_of_mul_le_mul_right _ hp
  linarith only [h,mul_le_mul_of_nonneg_left he hc]

end SomeBounds.Decoupling.UniformTail
end
