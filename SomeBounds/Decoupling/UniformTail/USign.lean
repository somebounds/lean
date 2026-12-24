import SomeBounds.Decoupling.UniformTail.UDeviation

/-!
# A fixed fraction lies on each closed side of the mean
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] {j k b m N : ℕ}

def c (m : ℕ) := 1/(4*B m)

lemma c_pos (m : ℕ) : 0 < c m := by have := Bpos m; unfold c; positivity

lemma B_ge (m : ℕ) : 1 ≤ B m := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
lemma c_le (m : ℕ) : c m ≤ 1 :=
  (div_le_iff₀ (mul_pos (by norm_num) (Bpos m))).mpr (by linarith [B_ge m])

lemma sign_cost {f : Finset I → ℝ} (h : moment j 4 f ≤ B m * (moment j 2 f)^2)
    (ha : 0 ≤ avg j f) (hj : j ≤ Fintype.card I) :
    c m ≤ freq j (fun A => 0 ≤ f A) := by
  let P := fun A => 0 ≤ f A
  let g := fun A => if P A then f A else 0
  have h₀ : 0 ≤ avg j (fun A => |f A|) := avg_nn fun A _ => abs_nonneg _
  have h₁ : avg j (fun A => |f A|) ≤ 2*avg j g := by
    have he : avg j (fun A => |f A|) = avg j (fun A => 2*g A - f A) := by
      refine avg_congr fun A _ => ?_
      by_cases h' : 0 ≤ f A
      · rw [abs_of_nonneg h',show g A = f A from ite_eq_left h']
        ring
      rw [abs_of_neg (lt_of_not_ge h'),show g A = 0 from ite_eq_right h']
      ring
    rw [he,avg_sub,avg_mul]
    exact sub_le_self _ ha
  have hp := moment_nn (show Even 2 by decide) j f
  rcases hp.eq_or_lt with hz|hp
  · have he : ∀ A ∈ level I j, f A = 0 := by
      intro A ha'
      have hu : (f A)^2 ≤ energy j f :=
        single_le_sum (f := fun B => f B^2) (fun _ _ => sq_nonneg _) ha'
      rw [second_eq] at hz
      have hv := (div_eq_zero_iff.mp hz.symm).resolve_right (Cpos hj).ne'
      nlinarith
    refine (c_le m).trans_eq ?_
    rw [← avg_const hj 1]
    exact avg_congr fun A ha' => by simp [he A ha']
  have h₂ : (avg j (fun A => |f A|))^2 ≤ 4*(freq j P*moment j 2 f) := by
    have eu := pow_le_pow_left₀ h₀ h₁ 2
    rw [mul_pow] at eu
    rw [show (2:ℝ)^2 = 4 by norm_num] at eu
    exact eu.trans (mul_le_mul_of_nonneg_left (freq_CS j P f) (by norm_num : (0:ℝ) ≤ 4))
  rw [c,div_le_iff₀ (by have := Bpos m; positivity)]
  apply le_of_mul_le_mul_right _ hp
  have he := (abs_bound h).trans (mul_le_mul_of_nonneg_left h₂ (Bpos m).le)
  change _ ≤ freq j P * _ * _
  linarith only [he]

end SomeBounds.Decoupling.UniformTail
end
