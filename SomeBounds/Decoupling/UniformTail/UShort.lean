import SomeBounds.Decoupling.UniformTail.UCancel
import SomeBounds.Decoupling.UniformTail.UMono

/-!
# For small levels the cardinality bound suffices
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

omit [DecidableEq I] in
theorem tiny (f : Finset I → ℝ) (hk : k ≤ Fintype.card I) (h : k < 2*m)
    (hn : Fintype.card I ≤ 32*k) : moment k 4 f ≤ B m * (moment k 2 f)^2 := by
  have hc : C (Fintype.card I) k ≤ B m := by
    unfold C B
    exact_mod_cast (Nat.choose_le_two_pow (Fintype.card I) k).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show Fintype.card I ≤ 64*m by omega))
  have hpos := Cpos hk
  have hval (A : Finset I) (ha : A ∈ level I k) :
      f A ^ 2 ≤ C (Fintype.card I) k * moment k 2 f := by
    rw [second_eq,mul_div_cancel₀ _ hpos.ne']
    exact single_le_sum (f := fun B => (f B)^2) (fun _ _ => sq_nonneg _) ha
  have hp := moment_nn (show Even 2 by decide) k f
  rw [sq (moment _ _ _),← mul_assoc]
  change avg k (fun A => f A^4) ≤ _ * avg k (fun A => f A^2)
  rw [← avg_mul]
  refine avg_le fun A ha => ?_
  have he := (hval A ha).trans (mul_le_mul_of_nonneg_right hc hp)
  exact (show f A ^ 4 = f A ^ 2 * f A ^ 2 by ring).le.trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))

end SomeBounds.Decoupling.UniformTail
end
