import SomeBounds.Decoupling.UniformTail.UBits

/-!
# The law of the retained set
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

def allBits (a : Fin 7 → Bool) : Prop := ∀ l, a l = true

lemma all_count (p : Prop) [Decidable p] :
    (∑ a : Fin 7 → Bool, if allBits a ↔ p then (1:ℝ) else 0) = if p then 1 else 127 := by
  have h (a : Fin 7 → Bool) : allBits a ↔ a = (fun _ => true) :=
    ⟨fun he => funext he, fun he => by subst a; intro; rfl⟩
  have ht : (∑ a : Fin 7 → Bool, if allBits a then (1:ℝ) else 0) = 1 := by
    simp [h]
  by_cases hp : p
  · simpa [hp] using ht
  have he (a : Fin 7 → Bool) :
      (if allBits a ↔ p then (1:ℝ) else 0) = 1 - if allBits a then (1:ℝ) else 0 := by
    by_cases ha : allBits a <;> simp [ha,hp]
  rw [sum_congr rfl (fun a _ => he a),sum_sub_distrib,ht,ite_eq_right hp,sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fun]
  norm_num

theorem keep_count (A : Finset I) :
    (∑ x : I × Fin 7 → Bool, if keep x = A then (1:ℝ) else 0) =
      127^(Fintype.card I - A.card) := by
  let g (i : I) (a : Fin 7 → Bool) : ℝ := if allBits a ↔ i ∈ A then 1 else 0
  have hx (x : I × Fin 7 → Bool) :
      (if keep x = A then (1:ℝ) else 0) = ∏ i : I, g i (Equiv.curry I (Fin 7) Bool x i) := by
    simp only [g,prod_boole,mem_univ,true_implies]
    have he : keep x = A ↔ ∀ i, allBits (Equiv.curry I (Fin 7) Bool x i) ↔ i ∈ A := by
      rw [Finset.ext_iff]
      simp only [keep,mem_filter,mem_univ,true_and,allBits]
      rfl
    simp only [he]
  rw [sum_congr rfl (fun x _ => hx x),
    Equiv.sum_comp (Equiv.curry I (Fin 7) Bool) (fun x => ∏ i, g i (x i)),
    ← Fintype.prod_sum g]
  have h (i : I) : (∑ a, g i a) = if i ∈ A then 1 else 127 := all_count (i ∈ A)
  rw [prod_congr rfl (fun i _ => h i),prod_ite,filter_notMem_eq_sdiff,
    prod_const_one,one_mul,prod_const,card_sdiff_of_subset (subset_univ _),card_univ]

end SomeBounds.Decoupling.UniformTail
end
