import SomeBounds.Decoupling.UniformTail.UAvg

/-!
# A normalized sum is preserved by a uniform deletion
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

def scaled (m : ℕ) (f : Finset I → ℝ) (A : Finset I) := f A / C A.card m

omit [Fintype I] in
lemma scale_up {f : Finset I → ℝ} (hf : Consistent m f) (A : Finset I) (ha : m < A.card) :
    up (scaled m f) A = (A.card:ℝ) * scaled m f A := by
  let j := A.card-1
  have hj : A.card = j+1 := by unfold j; omega
  have hm : m ≤ j := by omega
  have h : up (scaled m f) A = up f A / C j m := by
    rw [up,up,Finset.sum_div]
    exact sum_congr rfl fun i hi => by rw [scaled,card_erase_of_mem hi]
  rw [h,hf A,scaled,hj,Nat.cast_add,Nat.cast_one]
  have hp := Cpos hm
  have hq := Cpos (Nat.le_succ_of_le hm)
  field_simp
  linarith only [congrArg (fun z : ℝ => z * f A) (Cscale (Nat.le_succ_of_le hm))]

lemma avg_down (g : Finset I → ℝ) (hj : j+1 ≤ Fintype.card I)
    (hg : ∀ A ∈ level I (j+1), ((j:ℝ)+1)*g A ≤ up g A) :
    avg (j+1) g ≤ avg j g := by
  have hn : j ≤ Fintype.card I := by omega
  have hu := sum_le_sum hg
  have e := adjoint j g (fun _ => 1)
  have he : (∑ A ∈ level I j, g A * down (fun _ => 1) A) =
      ((Fintype.card I:ℝ)-j) * ∑ A ∈ level I j, g A := by
    rw [mul_sum]
    refine sum_congr rfl fun A ha => ?_
    rw [down,sum_const,card_compl,on_level.mp ha,nsmul_eq_mul,Nat.cast_sub hn,mul_one,mul_comm]
  simp only [he,mul_one] at e
  rw [← mul_sum,← e] at hu
  rw [avg,avg,div_le_div_iff₀ (Cpos hj) (Cpos hn)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (j:ℝ)+1)
  rw [mul_assoc _ (C _ (j+1)),Cstep hn]
  linarith only [mul_le_mul_of_nonneg_right hu (Cnonneg (Fintype.card I) j)]

end SomeBounds.Decoupling.UniformTail
end
