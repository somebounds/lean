import SomeBounds.Decoupling.ScalarTangent.WalkSquare

/-!
# A predictable family of vectors in a finite sup norm space

Each coordinate a receives increments through its first disagreement
with the original history x. The sign used in the increment may be x_i
or a fresh sign y_i, while its support is fixed by the past of x.
-/
noncomputable section
open Finset
open scoped Classical
namespace SomeBounds.Decoupling.Tree

def agrees {n : ℕ} (x : Bits) (a : Word n) (k : ℕ) := ∀ j < k, extend a j = x j

def response (n : ℕ) (x : Bits) (i : ℕ) (b : Bool) (a : Word n) : ℝ :=
  if agrees x a i then sign (extend a i) * sign b else 0

lemma predictable (n i : ℕ) (x z : Bits) (h : ∀ j < i, x j = z j) :
    response n x i = response n z i := by
  funext b a
  have e : agrees x a i ↔ agrees z a i :=
    ⟨fun hx j hj => (hx j hj).trans (h j hj),fun hz j hj => (hz j hj).trans (h j hj).symm⟩
  simp only [response,e]

lemma opposite (n i : ℕ) (x : Bits) : response n x i false = -response n x i true := by
  funext a
  by_cases h : agrees x a i <;> simp [response,h,sign]

def total (n k : ℕ) (x y : Bits) : Word n → ℝ :=
  ∑ i ∈ range k, response n x i (y i)

lemma agrees_total {n k : ℕ} {x : Bits} {a : Word n} (y : Bits) (h : agrees x a k) :
    total n k x y a = walk x y k := by
  rw [total,Finset.sum_apply,walk]
  refine sum_congr rfl fun i hi => ?_
  have ht : i < k := mem_range.mp hi
  have hp : agrees x a i := fun j hj => h j (hj.trans ht)
  rw [response,ite_eq_left hp,h i ht]

lemma response_abs (n i : ℕ) (x : Bits) (b : Bool) (a : Word n) :
    |response n x i b a| ≤ 1 := by
  unfold response
  split
  · rw [abs_mul,sign_abs,sign_abs,one_mul]
  norm_num

theorem original (n : ℕ) (x : Bits) : ‖total n n x x‖ = (n:ℝ) := by
  let a : Word n := fun i => x i.val
  have h : agrees x a n := fun j hj => by simp [extend,a,hj]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr
    intro b
    rw [total,Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have hv (i) (_hi : i ∈ range n) : ‖response n x i (x i) b‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact response_abs _ _ _ _ _
    simpa using sum_le_sum hv
  have hh := norm_le_pi_norm (total n n x x) a
  rw [agrees_total x h] at hh
  simpa [walk,sign_sq] using hh

lemma coordinate (n k : ℕ) (x y : Bits) (a : Word n) :
    |total n k x y a| ≤ high x y k + 1 := by
  induction k with
  | zero => simp [total,high]
  | succ k ih =>
    have hl : high x y k ≤ high x y (k+1) := le_max_left _ _
    have he : total n (k+1) x y a = total n k x y a + response n x k (y k) a := by
      simp [total,Finset.sum_range_succ]
    rw [he]
    by_cases h : agrees x a k
    · rw [agrees_total y h]
      exact (abs_add_le _ _).trans
        (add_le_add ((walk_le x y k).trans hl) (response_abs _ _ _ _ _))
    rw [response,ite_eq_right h,add_zero]
    exact ih.trans (by linarith)

theorem copied (n : ℕ) (x y : Bits) : ‖total n n x y‖ ≤ high x y n + 1 := by
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (high_nn _ _ _) zero_le_one)).mpr
  intro a
  rw [Real.norm_eq_abs]
  exact coordinate n n x y a

end SomeBounds.Decoupling.Tree
end
