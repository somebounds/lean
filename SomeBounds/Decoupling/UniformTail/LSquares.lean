import SomeBounds.Decoupling.UniformTail.LCommute
import SomeBounds.Decoupling.UniformTail.LDelete

/-!
# Comparing sums of squares on successive levels
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

def energy (j : ℕ) (f : Finset I → ℝ) := ∑ A ∈ level I j, f A ^ 2

omit [DecidableEq I] in
lemma energy_nonneg (j : ℕ) (f : Finset I → ℝ) : 0 ≤ energy j f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma square_up {f : Finset I → ℝ} (hf : Consistent m f) (j : ℕ) :
    energy j (up f) = ((j:ℝ)-m)^2 * energy j f := by
  unfold energy
  rw [mul_sum]
  exact sum_congr rfl fun A ha => by rw [hf A,on_level.mp ha,mul_pow]

lemma mixed {f : Finset I → ℝ} (hf : Consistent m f) (hj : 1 ≤ j) :
    (∑ A ∈ level I (j-1), f A * down f A) = ((j:ℝ)-m) * energy j f := by
  rw [adjoint,Nat.sub_add_cancel hj,energy,mul_sum]
  exact sum_congr rfl fun A ha => by rw [hf A,on_level.mp ha,sq,mul_assoc]

theorem balance {f : Finset I → ℝ} (hf : Consistent m f) (hj : 1 ≤ j) :
    ((j:ℝ)+1-m)^2 * energy (j+1) f =
      ((Fintype.card I:ℝ)-2*j)*energy j f + energy (j-1) (down f) := by
  have h := adjoint (j-1) (down f) f
  rw [Nat.sub_add_cancel hj] at h
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,← square_up hf,energy,energy,energy]
  simp only [sq]
  rw [← adjoint j f (up f),h,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun A ha => by rw [commute,on_level.mp ha]; ring

lemma residual {f : Finset I → ℝ} (hf : Consistent m f) (hj : 1 ≤ j) (c : ℝ) :
    0 ≤ energy (j-1) (down f) - 2*c*(((j:ℝ)-m)*energy j f) + c^2*energy (j-1) f := by
  rw [← mixed hf hj,energy,energy,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_nonneg fun A _ => ?_
  linarith only [sq_nonneg (down f A - c*f A)]

end SomeBounds.Decoupling.OutsideWindow
end
