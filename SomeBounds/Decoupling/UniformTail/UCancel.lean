import SomeBounds.Decoupling.UniformTail.UAvg

/-!
# Cancelling the number of tuples
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {j k b m N : ℕ}

def B (m : ℕ) := (2:ℝ)^(64*m)

lemma Bpos (m : ℕ) : 0 < B m := by unfold B; positivity

lemma bit_constant (hm : 1 ≤ m) :
    (2*(128:ℝ)^m)^4*((3:ℝ)^(7*m))^2 ≤ B m := by
  have ht := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hm
  rw [pow_one] at ht
  have h1 := mul_le_mul_of_nonneg_right ht (show 0 ≤ (128:ℝ)^m by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 4)
    (sq_nonneg (3^(7*m):ℝ)))
  rw [← mul_pow,pow_mul (3:ℝ),← pow_mul (2*128:ℝ),Nat.mul_comm m 4,pow_mul,
    ← pow_mul ((3:ℝ)^7),Nat.mul_comm m 2,pow_mul,← mul_pow,B,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) m

lemma cancel_count {a x y : ℝ} (hm : 1 ≤ m) (ha : 0 < a)
    (h : (a/128^m/2)^4 * y ≤ (3^(7*m)*(a^2*x))^2) : y ≤ B m * x^2 := by
  have he : (a/128^m/2)^4 * (2*128^m)^4 = a^4 := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hi : y ≤ ((2*(128:ℝ)^m)^4*((3:ℝ)^(7*m))^2)*x^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (a/128^m/2)^4 by positivity)
    refine h.trans_eq ?_
    conv_rhs => rw [← mul_assoc,← mul_assoc,he]
    ring
  exact hi.trans (mul_le_mul_of_nonneg_right (bit_constant hm) (sq_nonneg _))

end SomeBounds.Decoupling.UniformTail
end
