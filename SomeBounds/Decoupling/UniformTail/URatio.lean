import SomeBounds.Decoupling.UniformTail.UAvg

/-!
# Computing the finite population correction
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {j k b m N : ℕ}

lemma correction_step (hn : k+m < N) :
    1 + (m:ℝ)/((N:ℝ)-k-m) = C (N-k) m / C (N-(k+1)) m := by
  let j := N-(k+1)
  have hh : m ≤ j := by unfold j; omega
  have e : N-k = j+1 := by unfold j; omega
  have h : (N:ℝ)-k = (j:ℝ)+1 := by
    rw [← Nat.cast_sub (show k ≤ N by omega),e,Nat.cast_add,Nat.cast_one]
  have he := Cscale (Nat.le_succ_of_le hh)
  have hp := Cpos hh
  have hq : 0 < (j:ℝ)+1-m := by
    have : (m:ℝ) ≤ j := by exact_mod_cast hh
    linarith
  rw [h,e]
  change _ = C (j+1) m / C j m
  field_simp
  linarith only [he]

theorem correction (hk : b ≤ k) (hn : k+m ≤ N) :
    cost N m b k = limitCost m b k * (C (N-b) m / C (N-k) m) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hp := Cpos (show m ≤ N-b by omega)
    simp [cost,limitCost,div_self hp.ne']
  | succ k hk ih =>
    rw [cost,prod_Ico_succ_top hk,← cost,ih (by omega),OutsideWindow.weight,
      correction_step (by omega : k+m < N)]
    conv_rhs => lhs; rw [limitCost,prod_Ico_succ_top hk,← limitCost]
    have hp := Cpos (show m ≤ N-k by omega)
    have hq := Cpos (show m ≤ N-(k+1) by omega)
    field_simp

end SomeBounds.Decoupling.UniformTail
end
