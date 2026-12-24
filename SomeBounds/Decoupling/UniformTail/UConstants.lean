import SomeBounds.Decoupling.UniformTail.UApply

/-!
# A choice of constants for the whole order
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {m b k d r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {q u β : ℝ}

def cap (m : ℕ) : ℕ := 16*2^(64*m)

def gap (m : ℕ) := 1/(100 * (2:ℝ)^m * cap m)

def eta (m : ℕ) :=
  min ((gap m)^2 / B m) (min ((c m)^2/2) ((gap m)^2/((2:ℝ)^m)^2/(cap m)))

lemma cap_cast (m : ℕ) : (cap m:ℝ) = 16*B m := by simp [cap,B]
lemma cap_large (m : ℕ) : 2 ≤ cap m := by
  have hh : (2:ℝ) ≤ cap m := by rw [cap_cast]; linarith [B_ge m]
  exact_mod_cast hh
lemma cap_pos (m : ℕ) : 0 < (cap m:ℝ) := by rw [cap_cast]; linarith [B_ge m]
lemma gap_pos (m : ℕ) : 0 < gap m := by have := cap_pos m; unfold gap; positivity
lemma eta_pos (m : ℕ) : 0 < eta m := by
  have := cap_pos m
  have := Bpos m
  have := c_pos m
  have := gap_pos m
  unfold eta
  positivity

lemma cap_inverse (m : ℕ) : 1/(cap m:ℝ) = c m/4 := by
  rw [cap_cast,c]
  ring

lemma gap_identity (m : ℕ) :
    gap m * 2^m * (cap m:ℝ) = 1/100 := by
  have := cap_pos m
  rw [gap]
  field_simp

lemma gap_small (m : ℕ) :
    gap m * 2^m ≤ 1/100 ∧ gap m * (cap m:ℝ) ≤ 1/100 ∧ gap m ≤ 1/100 := by
  have hp : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have hc : (1:ℝ) ≤ cap m := by rw [cap_cast]; linarith [B_ge m]
  have hg := (gap_pos m).le
  have ha : gap m * 2^m ≤ 1/100 :=
    (le_mul_of_one_le_right (by positivity) hc).trans_eq (gap_identity m)
  refine ⟨ha,?_,(le_mul_of_one_le_right hg hp).trans ha⟩
  rw [← gap_identity m,mul_right_comm]
  exact le_mul_of_one_le_right (by positivity) hp

end SomeBounds.Decoupling.UniformTail
end
