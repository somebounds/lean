import SomeBounds.Decoupling.ScalarTangent.FairPath

/-!
# The copied walk

For a fixed original history x, the signs x_i y_i form a fair walk
as y varies. A quadratic majorant controls the square of its maximum.
-/
noncomputable section
open Function Finset
namespace SomeBounds.Decoupling.Tree

def walk (x y : Bits) (n : ℕ) := ∑ i ∈ range n, sign (x i) * sign (y i)

def high (x y : Bits) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (high x y n) |walk x y (n+1)|

lemma walk_le (x y : Bits) (n : ℕ) : |walk x y n| ≤ high x y n := by
  cases n with
  | zero => simp [walk,high]
  | succ n => exact le_max_right _ _

lemma high_nn (x y : Bits) (n : ℕ) : 0 ≤ high x y n :=
  (abs_nonneg _).trans (walk_le x y n)

lemma past_walk (x y : Bits) (n k : ℕ) (b : Bool) (h : k ≤ n) :
    walk x (addBit y n b) k = walk x y k := by
  unfold walk
  exact sum_congr rfl fun i hi => by
    rw [addBit, update_of_ne ((mem_range.mp hi).trans_le h).ne]

lemma past_high (x y : Bits) (n k : ℕ) (b : Bool) (h : k ≤ n) :
    high x (addBit y n b) k = high x y k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [high,past_walk _ _ _ _ _ h,ih (by omega),high]

lemma next_walk (x y : Bits) (n : ℕ) (b : Bool) :
    walk x (addBit y n b) (n+1) = walk x y n + sign (x n) * sign b := by
  rw [← past_walk x y n n b le_rfl]
  simp only [walk,sum_range_succ,addBit,update_self]

def major (s m : ℝ) : ℝ := 4*s^2 - 4*m*|s| + 2*m^2

lemma above_sq (s m : ℝ) : m^2 ≤ major s m := by
  unfold major
  nlinarith [sq_nonneg (2*|s| - m),sq_abs s]

lemma raise (s m : ℝ) : major s (max m |s|) ≤ major s m := by
  rcases le_total |s| m with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h]
  unfold major
  nlinarith [sq_nonneg (m - |s|)]

lemma one_step (s m t : ℝ) (hm : 0 ≤ m) (ht : t*t = 1) :
    (major (s+t) (max m |s+t|) + major (s-t) (max m |s-t|)) / 2 ≤ major s m + 4 := by
  refine le_trans (div_le_div_of_nonneg_right (add_le_add (raise _ m) (raise _ m))
    (show (0:ℝ) ≤ 2 by norm_num)) ?_
  have h : 2*|s| ≤ |s+t| + |s-t| := by
    have h' := abs_add_le (s+t) (s-t)
    rwa [show s+t+(s-t) = 2*s by ring,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at h'
  unfold major
  nlinarith [mul_le_mul_of_nonneg_left h hm]

def budget (x : Bits) (n : ℕ) (y : Bits) := major (walk x y n) (high x y n)

lemma fair_budget (x : Bits) (n : ℕ) : fair n (budget x n) ≤ 4 * n := by
  induction n with
  | zero => simp [fair,budget,walk,high,major]
  | succ n ih =>
    rw [fair]
    refine (fair_mono (g := fun y => 1 * budget x n y + 4) n ?_).trans ?_
    · intro y
      simp only [budget,high,past_high _ _ n n _ le_rfl,next_walk]
      have h := one_step (walk x y n) (high x y n) (sign (x n)) (high_nn x y n) (sign_sq _)
      simpa [sign,sub_eq_add_neg] using h
    rw [fair_affine]
    push_cast
    linarith

theorem fair_max_sq (x : Bits) (n : ℕ) : fair n (fun y => high x y n ^ 2) ≤ 4 * n :=
  (fair_mono (g := budget x n) n fun y => above_sq (walk x y n) (high x y n)).trans
    (fair_budget x n)

end SomeBounds.Decoupling.Tree
end
