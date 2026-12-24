import SomeBounds.Decoupling.UniformTail.UAlgebra
import SomeBounds.Decoupling.UniformTail.UCancel

/-!
# The first absolute moment and the fourth moment
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] {j k b m N : ℕ}

lemma avg_interp (j : ℕ) (f : Finset I → ℝ) :
    (moment j 2 f)^4 ≤ (avg j (fun A => |f A|))^2 * (moment j 2 f * moment j 4 f) := by
  have h := avg_CS j (fun A => Real.sqrt |f A|) (fun A => Real.sqrt |f A| * |f A|)
  have h' := avg_CS j (fun A => |f A|) (fun A => (f A)^2)
  have ha (x : ℝ) : Real.sqrt |x| * (Real.sqrt |x| * |x|) = x^2 := by
    rw [← mul_assoc,← sq,Real.sq_sqrt (abs_nonneg _),← sq,sq_abs]
  simp only [ha,moment,mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs] at h
  simp only [moment,sq_abs,← pow_mul,show 2*2 = 4 from rfl] at h'
  have hh := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [mul_pow,← pow_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h' (sq_nonneg _))

lemma abs_bound {f : Finset I → ℝ} (h : moment j 4 f ≤ B m * (moment j 2 f)^2) :
    moment j 2 f ≤ B m * (avg j (fun A => |f A|))^2 := by
  have hp := moment_nn (show Even 2 by decide) j f
  rcases hp.eq_or_lt with hz|hp
  · rw [← hz]
    exact mul_nonneg (Bpos m).le (sq_nonneg _)
  have hu := mul_le_mul_of_nonneg_left h hp.le
  have hi := avg_interp j f
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  linarith only [hi,mul_le_mul_of_nonneg_left hu (sq_nonneg (avg j (fun A => |f A|)))]

end SomeBounds.Decoupling.UniformTail
end
