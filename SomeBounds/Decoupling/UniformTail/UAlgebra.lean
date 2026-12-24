import SomeBounds.Decoupling.UniformTail.UMono

/-!
# Algebra of expectations over uniformly chosen subsets
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] {j k b m N : ℕ}

lemma avg_add (j : ℕ) (f g : Finset I → ℝ) :
    avg j (fun A => f A + g A) = avg j f + avg j g := by
  simp only [avg,sum_add_distrib,add_div]

lemma avg_sub (j : ℕ) (f g : Finset I → ℝ) :
    avg j (fun A => f A - g A) = avg j f - avg j g := by
  simp only [avg,sum_sub_distrib,sub_div]

lemma avg_neg (j : ℕ) (f : Finset I → ℝ) :
    avg j (fun A => -f A) = -avg j f := by
  simp only [avg,sum_neg_distrib,neg_div]

lemma avg_CS (j : ℕ) (f g : Finset I → ℝ) :
    (avg j (fun A => f A * g A))^2 ≤ moment j 2 f * moment j 2 g := by
  simp only [moment,avg,div_pow,div_mul_div_comm,sq (C (Fintype.card I) j)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _)
    (mul_self_nonneg _)

def freq (j : ℕ) (P : Finset I → Prop) := avg j fun A => if P A then (1:ℝ) else 0

lemma freq_nn (j : ℕ) (P : Finset I → Prop) : 0 ≤ freq j P :=
  avg_nn fun _ _ => by split <;> norm_num

lemma freq_le (hj : j ≤ Fintype.card I) (P : Finset I → Prop) : freq j P ≤ 1 :=
  (avg_le (g := fun _ => 1) fun _ _ => by split <;> norm_num).trans_eq (avg_const hj 1)

lemma freq_CS (j : ℕ) (P : Finset I → Prop) (f : Finset I → ℝ) :
    (avg j (fun A => if P A then f A else 0))^2 ≤ freq j P * moment j 2 f := by
  have h := avg_CS j (fun A => if P A then (1:ℝ) else 0) f
  simpa only [ite_mul,one_mul,zero_mul,moment,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),
    freq] using h

end SomeBounds.Decoupling.UniformTail
end
