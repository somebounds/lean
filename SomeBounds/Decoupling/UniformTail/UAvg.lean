import SomeBounds.Decoupling.UniformTail.LWindow
import SomeBounds.Decoupling.Bonami

/-!
# Averages over subsets of a single size
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

def C (j m : ℕ) : ℝ := j.choose m

lemma Cpos (h : m ≤ j) : 0 < C j m := by
  unfold C
  exact_mod_cast Nat.choose_pos h

lemma Cnonneg (j m : ℕ) : 0 ≤ C j m := by unfold C; positivity

lemma Cstep (h : j ≤ N) : C N (j+1) * (j+1) = C N j * (N-(j:ℝ)) := by
  have e := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_succ_right_eq N j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_add,Nat.cast_one] at e
  exact e

lemma Cscale (h : m ≤ j+1) : C j m * (j+1) = C (j+1) m * ((j:ℝ)+1-m) := by
  have e := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_mul_succ_eq j m)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_add,Nat.cast_one] at e
  exact e

def avg (j : ℕ) (g : Finset I → ℝ) := (∑ A ∈ level I j, g A) / C (Fintype.card I) j

omit [DecidableEq I] in
lemma avg_mul (j : ℕ) (g : Finset I → ℝ) (c : ℝ) :
    avg j (fun A => c*g A) = c * avg j g := by rw [avg,← mul_sum,avg,mul_div_assoc]

omit [DecidableEq I] in
lemma avg_le {f g : Finset I → ℝ} (h : ∀ A ∈ level I j, f A ≤ g A) :
    avg j f ≤ avg j g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Cnonneg ..)

omit [DecidableEq I] in
lemma avg_nn {f : Finset I → ℝ} (h : ∀ A ∈ level I j, 0 ≤ f A) : 0 ≤ avg j f :=
  div_nonneg (sum_nonneg h) (Cnonneg ..)

omit [DecidableEq I] in
lemma avg_const (hj : j ≤ Fintype.card I) (c : ℝ) : avg j (fun _ : Finset I => c) = c := by
  rw [avg,sum_const,nsmul_eq_mul,level_size]
  exact mul_div_cancel_left₀ _ (Cpos hj).ne'

omit [DecidableEq I] in
lemma avg_congr {f g : Finset I → ℝ} (h : ∀ A ∈ level I j, f A = g A) :
    avg j f = avg j g := by rw [avg,sum_congr rfl h,avg]

end SomeBounds.Decoupling.UniformTail
end
