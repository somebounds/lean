import SomeBounds.Decoupling.TableTransfer.WidthNorm

/-!
# Deleting observations of one coordinate contracts each partition norm
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {I : Finset D} (J : Finpartition I)
variable (d : D) (u : L × C → Prop)

def cut (h : ArraySpace D L C ℝ) (d : D) (u : L × C → Prop) : ArraySpace D L C ℝ :=
  fun x => if u (x d) then h x else 0

def keepTest (f : Family J L C) : Family J L C := fun B x =>
  if hd : d ∈ B.val then
    if u (x ⟨d,hd⟩) then f B x else 0
  else f B x

omit [Fintype D] in
lemma keep_unit (f : BlockTests.unit P J) :
    keepTest J d u f.val ∈ BlockTests.unit P J := by
  intro B
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (weight_nn P B.val x))
    (f.property B)
  unfold keepTest
  split
  · split
    · exact le_rfl
    simp [sq_nonneg]
  exact le_rfl

omit [Fintype D] [Fintype L] [Fintype C] in
lemma keep_eval (hd : d ∈ I) (f : Family J L C) :
    evaluate J (keepTest J d u f) z = if u (z d) then evaluate J f z else 0 := by
  by_cases hu : u (z d)
  · rw [ite_eq_left hu]
    refine prod_congr rfl fun B hb => ?_
    rw [atBlock,atBlock,dite_eq_left hb,dite_eq_left hb]
    by_cases hB : d ∈ B <;> simp [keepTest,hB,hu]
  obtain ⟨B,hb,hB⟩ := J.exists_mem hd
  rw [ite_eq_right hu]
  exact prod_eq_zero hb (by simp [atBlock,hb,keepTest,hB,hu])

theorem contract (hd : d ∈ I) :
    sectionNorm P z J (cut h d u) ≤ sectionNorm P z J h := by
  rw [norm_eq,norm_form]
  let := (unit_nonempty P J).to_subtype
  refine ciSup_le fun f => ?_
  have he : form P (cut h d u) z J f.val = form P h z J (keepTest J d u f.val) := by
    apply congrArg (pair (fillMass P z I))
    funext x
    rw [keep_eval x J d u hd]
    by_cases hu : u (x d) <;> simp [cut,hu]
  rw [he]
  exact form_le P h z J ⟨_,keep_unit P J d u f⟩

lemma cut_entry (hd : d ∉ I) (a : L × C) :
    sectionNorm P (Function.update z d a) J (cut h d u) =
      if u a then sectionNorm P (Function.update z d a) J h else 0 := by
  rcases a with ⟨i,c⟩
  rw [← fix_eq P _ z J hd,← fix_eq P h z J hd]
  have he : (P.row (E := ℝ) d).put i c (cut h d u) =
      if u (i,c) then (P.row (E := ℝ) d).put i c h else 0 := by
    funext x
    change cut h d u (Function.update x d (i,c)) = _
    by_cases hu : u (i,c) <;> simp [cut,hu]
    rfl
  rw [he]
  split <;> simp

end SomeBounds.Decoupling.RowWidth
end
