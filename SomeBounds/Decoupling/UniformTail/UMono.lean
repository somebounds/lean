import SomeBounds.Decoupling.UniformTail.UConvex

/-!
# Below the middle level the original mean squares increase
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

omit [DecidableEq I] in
lemma second_eq (j : ℕ) (f : Finset I → ℝ) :
    moment j 2 f = energy j f / C (Fintype.card I) j := rfl

lemma rising {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m)
    (hj : m ≤ j) (hn : 2*(j+1) ≤ Fintype.card I) :
    moment j 2 f ≤ moment (j+1) 2 f := by
  have he := energy_step hf hm hj (by omega)
  have hh : (j:ℝ)+1 ≤ (Fintype.card I:ℝ)-j := by
    have : (j:ℝ)+1+j ≤ Fintype.card I := by exact_mod_cast show j+1+j ≤ Fintype.card I by omega
    linarith
  have h : 0 < (j:ℝ)+1-m := by
    have : (m:ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hw : ((Fintype.card I:ℝ)-j)*energy j f ≤ ((j:ℝ)+1)*energy (j+1) f := by
    apply le_of_mul_le_mul_left _ h
    have hr := mul_nonneg (sub_nonneg.mpr hh)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (energy_nonneg j f))
    linarith only [hr,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (j:ℝ)+1)]
  have h1 : j+1 ≤ Fintype.card I := by omega
  have h0 : j ≤ Fintype.card I := by omega
  rw [second_eq,second_eq,div_le_div_iff₀ (Cpos h0) (Cpos h1)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (j:ℝ)+1)
  rw [mul_assoc _ (C _ (j+1)),Cstep h0]
  linarith only [mul_le_mul_of_nonneg_left hw (Cnonneg (Fintype.card I) j)]

lemma rising_many {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m)
    (hj : m ≤ j) (hjk : j ≤ k) (hn : 2*k ≤ Fintype.card I) :
    moment j 2 f ≤ moment k 2 f := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (rising hf hm (hj.trans hk) hn)

end SomeBounds.Decoupling.UniformTail
end
