import SomeBounds.Decoupling.ScalarTangent.TreeSums

/-!
# Failure already at the second moment

In the original sum x supplies both the predictable support and the
new sign. In the copy x still supplies the support and an independent
word y supplies all new signs. Both averages are uniform on words.
-/
noncomputable section
namespace SomeBounds.Decoupling.Tree

def originalSq (n : ℕ) := fair n fun x => ‖total n n x x‖ ^ 2
def copiedSq (n : ℕ) := fair n fun x => fair n fun y => ‖total n n x y‖ ^ 2

theorem original_sq (n : ℕ) : originalSq n = (n:ℝ)^2 := by
  simp only [originalSq,original,fair_const]

theorem given_history (n : ℕ) (x : Bits) :
    fair n (fun y => ‖total n n x y‖ ^ 2) ≤ 8 * n + 2 := by
  refine (fair_mono (g := fun y => 2 * (high x y n)^2 + 2) n ?_).trans ?_
  · intro y
    have hh := pow_le_pow_left₀ (norm_nonneg _) (copied n x y) 2
    nlinarith [sq_nonneg (high x y n - 1)]
  rw [fair_affine]
  linarith [fair_max_sq x n]

theorem copied_sq (n : ℕ) : copiedSq n ≤ 8 * n + 2 :=
  (fair_mono (g := fun _ => 8 * n + 2) n (given_history n)).trans (fair_const _ _).le

theorem failure (C : ℝ) : ∃ n : ℕ, C^2 * copiedSq n < originalSq n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (10 * C^2 + 1)
  have hp : 1 < (n:ℝ) := by nlinarith [sq_nonneg C]
  refine ⟨n,?_⟩
  rw [original_sq]
  calc
    _ ≤ C^2 * (8 * n + 2) := mul_le_mul_of_nonneg_left (copied_sq n) (sq_nonneg C)
    _ ≤ C^2 * (10 * n) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg C)
    _ < (n:ℝ)^2 := by
      nlinarith [mul_lt_mul_of_pos_right hn (show (0:ℝ) < n by linarith)]

end SomeBounds.Decoupling.Tree
end
