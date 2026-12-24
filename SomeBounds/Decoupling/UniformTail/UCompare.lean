import SomeBounds.Decoupling.UniformTail.UMono
import SomeBounds.Decoupling.UniformTail.UAlgebra

/-!
# The ratio of the two normalized mean squares
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

lemma avg_bound {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m)
    (hb : m ≤ b) (hk : b ≤ k) (hn : k+m ≤ Fintype.card I) :
    moment b 2 f ≤ cost (Fintype.card I) m b k * moment k 2 f := by
  have hp := compare_energy hf hm hb hk hn
  have he : ratio (Fintype.card I) m b k * C (Fintype.card I) k =
      cost (Fintype.card I) m b k * C (Fintype.card I) b := normalize hk hn
  rw [second_eq,second_eq,← mul_div_assoc,div_le_div_iff₀
    (Cpos (show b ≤ Fintype.card I by omega)) (Cpos (show k ≤ Fintype.card I by omega))]
  refine (mul_le_mul_of_nonneg_right hp (Cnonneg ..)).trans_eq ?_
  rw [mul_right_comm,he,mul_right_comm]

lemma cost_nn (hb : m ≤ b) (hk : b ≤ k) (hn : k+m ≤ N) : 0 ≤ cost N m b k := by
  have hp : 0 < (N.choose b:ℝ) := Cpos (show b ≤ N by omega)
  apply nonneg_of_mul_nonneg_left _ hp
  rw [← normalize hk hn]
  exact mul_nonneg (ratio_nonneg hb hn) (by positivity)

end SomeBounds.Decoupling.UniformTail
end
