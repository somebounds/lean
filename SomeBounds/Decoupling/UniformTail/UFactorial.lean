import SomeBounds.Decoupling.UniformTail.UMix

/-!
# Retaining a prescribed subset of the labels
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {j k b m N : ℕ}

lemma lowC (h : j < m) : C j m = 0 := by simp [C,Nat.choose_eq_zero_of_lt h]

lemma shift_mass (hm : m ≤ N) (j : ℕ) :
    mass N (m+j)*C (m+j) m =
      mass (N-m) j * (C N m / 128^m) := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ)
    (Nat.choose_mul (n := N) (Nat.le_add_right m j))
  rw [Nat.add_sub_cancel_left,Nat.cast_mul,Nat.cast_mul] at h
  have hp : (128:ℝ)^(N-m)*128^m = 128^N := by rw [← pow_add,Nat.sub_add_cancel hm]
  rw [mass,mass,← hp,← Nat.sub_sub]
  unfold C
  field_simp
  linarith only [h]

theorem binomial_mean (hm : m ≤ N) :
    mix N (fun j => C j m) = C N m / 128^m := by
  unfold mix
  have h : N+1=m+(N-m+1) := by omega
  rw [show range (N+1) = range (m+(N-m+1)) by rw [← h],sum_range_add]
  rw [sum_eq_zero (s := range m) (fun i hi => by simp only [lowC (mem_range.mp hi),mul_zero]),
    zero_add,sum_congr rfl (fun i _ => shift_mass hm i),← sum_mul,mass_sum,one_mul]

lemma binomial_first (hm : m+1 ≤ N) :
    mix N (fun j => C j m * (j:ℝ)) = C N m / 128^m * (m + ((N:ℝ)-m)/128) := by
  have h (j : ℕ) : C j m * (j:ℝ) = C j m * m + C j (m+1) * (m+1) := by
    by_cases he : m ≤ j
    · rw [Cstep he]
      ring
    rw [lowC (by omega : j < m),lowC (by omega : j < m+1)]
    ring
  have h' : m ≤ N := by omega
  simp only [h]
  rw [mix_add,mix_mul,mix_mul,binomial_mean h',binomial_mean hm,div_mul_eq_mul_div _ _ ((m:ℝ)+1),
    Cstep h',pow_succ]
  ring

end SomeBounds.Decoupling.UniformTail
end
