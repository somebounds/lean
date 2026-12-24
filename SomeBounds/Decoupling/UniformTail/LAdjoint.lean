import SomeBounds.Decoupling.UniformTail.PStrict

/-!
# Addition and deletion of one label are adjoint on consecutive levels
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

def level (I : Type*) [Fintype I] (j : ℕ) : Finset (Finset I) :=
  univ.powersetCard j

omit [DecidableEq I] in
lemma on_level {A : Finset I} : A ∈ level I j ↔ A.card = j := by
  simp [level]

omit [DecidableEq I] in
lemma level_size : (level I j).card = (Fintype.card I).choose j := by
  simp [level]

def up (f : Finset I → ℝ) (A : Finset I) := ∑ i ∈ A, f (A.erase i)
def down (f : Finset I → ℝ) (A : Finset I) := ∑ i ∈ Aᶜ, f (insert i A)

lemma by_label (j : ℕ) (f g : Finset I → ℝ) (i : I) :
    (∑ A ∈ (level I j).filter (fun A => i ∈ Aᶜ), f A * g (insert i A)) =
      ∑ B ∈ (level I (j+1)).filter (fun B => i ∈ B), f (B.erase i) * g B := by
  refine sum_bij (fun A _ => insert i A) ?_ ?_ ?_ ?_
  · intro A ha
    obtain ⟨h,h'⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨on_level.mpr (by
      rw [card_insert_of_notMem (mem_compl.mp h'),on_level.mp h]),mem_insert_self ..⟩
  · intro A ha B hb he
    have he' := congrArg (fun T : Finset I => T.erase i) he
    simpa only [erase_insert (mem_compl.mp (mem_filter.mp ha).2),
      erase_insert (mem_compl.mp (mem_filter.mp hb).2)] using he'
  · intro B hb
    obtain ⟨h,h'⟩ := mem_filter.mp hb
    have := on_level.mp h
    exact ⟨B.erase i,mem_filter.mpr ⟨on_level.mpr (by
      have := card_erase_add_one h'
      omega),mem_compl.mpr (notMem_erase _ _)⟩,insert_erase h'⟩
  intro A ha
  rw [erase_insert (mem_compl.mp (mem_filter.mp ha).2)]

theorem adjoint (j : ℕ) (f g : Finset I → ℝ) :
    (∑ A ∈ level I j, f A * down g A) = ∑ B ∈ level I (j+1), up f B * g B := by
  have h := sum_congr (s₁ := (univ : Finset I)) rfl fun i _ => by_label j f g i
  simp only [sum_filter] at h
  rw [sum_comm,sum_comm (s := univ) (t := level I (j+1))] at h
  simpa only [down,up,mul_sum,sum_mul,← sum_filter,filter_mem_eq_inter,univ_inter] using h

end SomeBounds.Decoupling.OutsideWindow
end
