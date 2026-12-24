import SomeBounds.Decoupling.UniformTail.LRatio

/-!
# The cost per subset
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

def unitCost (m j : ℕ) : ℝ := ((j:ℝ)+1-m)/(j+1)

def weight (N m j : ℕ) : ℝ := unitCost m j * (1 + m / ((N:ℝ)-j-m))

def cost (N m b k : ℕ) : ℝ := ∏ j ∈ Ico b k, weight N m j

lemma cost_step (hn : j+m < N) :
    ((j:ℝ)+1-m)/((N:ℝ)-j-m) * N.choose (j+1) = weight N m j * N.choose j := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_succ_right_eq N j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show j ≤ N by omega),Nat.cast_add,Nat.cast_one] at h
  have hp : 0 < (N:ℝ)-j-m := by
    have h' : (j:ℝ)+m < N := by exact_mod_cast hn
    linarith
  rw [weight,unitCost]
  field_simp
  linarith only [congrArg (fun x : ℝ => ((j:ℝ)+1-m)*x) h]

theorem normalize (hk : b ≤ k) (hn : k+m ≤ N) :
    ratio N m b k * N.choose k = cost N m b k * N.choose b := by
  induction k, hk using Nat.le_induction with
  | base => simp [ratio,cost]
  | succ j hj ih =>
    have he := ih (by omega)
    rw [ratio,prod_Ico_succ_top hj,cost,prod_Ico_succ_top hj]
    rw [mul_assoc,cost_step (by omega : j+m < N)]
    rw [mul_left_comm,← ratio,he,← cost]
    ring

end SomeBounds.Decoupling.OutsideWindow
end
