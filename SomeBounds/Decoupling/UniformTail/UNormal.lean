import SomeBounds.Decoupling.UniformTail.UMono
import SomeBounds.Decoupling.UniformTail.UFactorial

/-!
# Returning from the average per tuple to the ordinary sum
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

omit [Fintype I] in
lemma vanishes {f : Finset I → ℝ} (hf : Consistent m f) (A : Finset I) (ha : A.card < m) :
    f A = 0 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hz : up f A = 0 := sum_eq_zero fun i hi =>
      ih _ (erase_ssubset hi) ((card_erase_lt_of_mem hi).trans ha)
    rw [hf A] at hz
    have he : (A.card:ℝ) < m := by exact_mod_cast ha
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he.ne)

lemma to_scale {f : Finset I → ℝ} (hf : Consistent m f) (j p : ℕ) :
    moment j p f = (C j m)^p * moment j p (scaled m f) := by
  unfold moment
  rw [← avg_mul]
  refine avg_congr fun A ha => ?_
  rw [scaled,on_level.mp ha,← mul_pow]
  by_cases h : m ≤ j
  · rw [mul_div_cancel₀ _ (Cpos h).ne']
  rw [vanishes hf A (by rw [on_level.mp ha]; omega),zero_div,mul_zero]

theorem every_second {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m)
    (hk : m ≤ k) (hn : 2*k ≤ Fintype.card I) (j : ℕ) (hj : j ≤ Fintype.card I) :
    moment j 2 f ≤ C (Fintype.card I) m^2 * moment k 2 (scaled m f) := by
  have hc : ∀ l ≤ Fintype.card I, C l m ^ 2 ≤ C (Fintype.card I) m ^ 2 := by
    intro l hl
    apply pow_le_pow_left₀ (Cnonneg ..)
    unfold C
    exact_mod_cast Nat.choose_le_choose m hl
  have hp := moment_nn (show Even 2 by decide) k (scaled m f)
  by_cases h : j < m
  · rw [to_scale hf,lowC h]
    simpa using mul_nonneg (sq_nonneg (C (Fintype.card I) m)) hp
  rcases le_total k j with le|le
  · rw [to_scale hf]
    exact mul_le_mul (hc j hj) (scaled_mono hf (Or.inl rfl) hk le hj)
      (moment_nn (by decide) _ _) (sq_nonneg _)
  refine (rising_many hf hm (by omega) le hn).trans ?_
  rw [to_scale hf]
  exact mul_le_mul_of_nonneg_right (hc k (by omega)) hp

end SomeBounds.Decoupling.UniformTail
end
