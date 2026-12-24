import SomeBounds.Decoupling.UniformTail.LAdjoint

/-!
# Commuting one insertion with one deletion
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

lemma erase_compl {A : Finset I} (i : I) :
    (A.erase i)ᶜ = insert i Aᶜ := by
  ext j
  by_cases h : j = i <;> simp [h]

lemma added (f : Finset I → ℝ) (A : Finset I) {i : I} (hi : i ∈ Aᶜ) :
    up f (insert i A) = f A + ∑ j ∈ A, f (insert i (A.erase j)) := by
  have hn := mem_compl.mp hi
  rw [up,sum_insert hn,erase_insert hn]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [erase_insert_of_ne (Ne.symm (ne_of_mem_of_not_mem hj hn))]

lemma removed (f : Finset I → ℝ) (A : Finset I) {j : I} (hj : j ∈ A) :
    down f (A.erase j) = f A + ∑ i ∈ Aᶜ, f (insert i (A.erase j)) := by
  rw [down,erase_compl,sum_insert (by simpa using hj),insert_erase hj]

theorem commute (f : Finset I → ℝ) (A : Finset I) :
    down (up f) A = ((Fintype.card I:ℝ)-2*A.card)*f A + up (down f) A := by
  rw [down]
  conv_rhs => rw [up]
  rw [sum_congr rfl (fun _ hi => added f A hi),sum_congr rfl (fun _ hj => removed f A hj)]
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_compl,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub (card_le_univ A),sum_comm (s := Aᶜ)]
  ring

end SomeBounds.Decoupling.OutsideWindow
end
