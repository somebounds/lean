import SomeBounds.Decoupling.UniformTail.UMix
import SomeBounds.Decoupling.UniformTail.ULaw

/-!
# Independent bits give the binomial average of the uniform levels
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

lemma keep_sum (g : Finset I → ℝ) :
    (∑ x : I × Fin 7 → Bool, g (keep x)) =
      ∑ A ∈ (univ : Finset I).powerset, 127^(Fintype.card I-A.card)*g A := by
  rw [← sum_fiberwise_of_maps_to (g := keep) (s := univ)
    (t := (univ : Finset I).powerset) (fun x _ => mem_powerset.mpr (subset_univ _))]
  refine sum_congr rfl fun A _ => ?_
  rw [← keep_count A,sum_mul,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : keep x = A <;> simp [h]

theorem mixture (g : Finset I → ℝ) :
    (𝔼 x : I × Fin 7 → Bool, g (keep x)) = mix (Fintype.card I) (fun i => avg i g) := by
  rw [expect_eq_sum_div_card,keep_sum,card_univ,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,Nat.mul_comm,pow_mul,sum_powerset,card_univ,Finset.sum_div,mix]
  have ht : ((↑(2^7 : ℕ)):ℝ) = 128 := by norm_num
  rw [Nat.cast_pow,ht]
  refine sum_congr rfl fun i hi => ?_
  have hp := Cpos (Nat.le_of_lt_succ (mem_range.mp hi))
  change (∑ A ∈ level I i, 127^(Fintype.card I-A.card)*g A) / _ = _
  rw [sum_congr rfl (fun A ha =>
    show (127:ℝ)^(Fintype.card I-A.card)*g A = 127^(Fintype.card I-i)*g A by
      rw [on_level.mp ha]),← mul_sum,mass,avg]
  field_simp

end SomeBounds.Decoupling.UniformTail
end
