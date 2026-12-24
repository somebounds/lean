import SomeBounds.Decoupling.UniformTail.LSquares

/-!
# A lower bound for the increase of the sum of squares
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

lemma divide_step {x y z n a d : ℝ} (hd : d < a+1)
    (he : (a+1-d)^2*y = (n-2*a)*x+z)
    (hz : (n-a+1-d)*(a-d)*x ≤ z) :
    (n-a-d)*x ≤ (a+1-d)*y := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
  linarith only [he,hz]

theorem energy_step {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m)
    (hj : m ≤ j) (hn : j+m ≤ Fintype.card I) :
    ((Fintype.card I:ℝ)-j-m)*energy j f ≤ ((j:ℝ)+1-m)*energy (j+1) f := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine divide_step (by linarith) (balance hf hm) ?_
    simpa using energy_nonneg (m-1) (down f)
  | succ j hj ih =>
    have he : 1 ≤ j+1 := Nat.succ_pos _
    refine divide_step (by exact_mod_cast Nat.lt_succ_of_le (Nat.le_succ_of_le hj))
      (balance hf he) ?_
    have hc : 0 ≤ (Fintype.card I:ℝ)-j-m := by
      have h : (j:ℝ)+m ≤ Fintype.card I := by exact_mod_cast show j+m ≤ Fintype.card I by omega
      linarith
    have h := mul_le_mul_of_nonneg_left (ih (by omega)) hc
    have hr := residual hf he ((Fintype.card I:ℝ)-j-m)
    rw [Nat.add_sub_cancel] at hr ⊢
    push_cast at hr ⊢
    linarith only [h,hr]

end SomeBounds.Decoupling.OutsideWindow
end
