import SomeBounds.Decoupling.UniformTail.LAdjoint

/-!
# How often a summand survives one deletion
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

def Consistent (m : ℕ) (f : Finset I → ℝ) :=
  ∀ A, up f A = ((A.card:ℝ)-m)*f A

omit [Fintype I] in
lemma delete_one (A : Finset I) (e : Fin m ↪ I) (v : ℝ) :
    (∑ i ∈ A, if ∀ j, e j ∈ A.erase i then v else 0) =
      ((A.card:ℝ)-m)*(if ∀ j, e j ∈ A then v else 0) := by
  split_ifs with h
  · let R := univ.map e
    have hs : R ⊆ A := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact h j
    have hc : R.card = m := by simp [R]
    have he : A.filter (fun i => ∀ j, e j ∈ A.erase i) = A \ R := by
      ext i
      simp [R,h,mem_sdiff,eq_comm]
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,
      Nat.cast_sub (card_le_card hs),hc]
  rw [mul_zero]
  refine sum_eq_zero fun i _ => ite_eq_right (fun hv => ?_)
  exact h (fun j => (mem_erase.mp (hv j)).2)

theorem ordinary_consistent (w : (Fin m ↪ I) → ℝ) :
    Consistent m (fun A => ordinary A w) := by
  intro A
  simp only [up,ordinary,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  convert delete_one A i (w i) using 1
  · exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
  split_ifs <;> rfl

end SomeBounds.Decoupling.OutsideWindow
end
