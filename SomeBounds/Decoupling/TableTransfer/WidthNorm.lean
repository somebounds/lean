import SomeBounds.Decoupling.TableTransfer.WidthTests

/-!
# A section norm as a seminorm on the whole table
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {I : Finset D} (J : Finpartition I) {d : D}

def form (f : Family J L C) := pair (fillMass P z I) (fun x => h x * evaluate J f x)

lemma form_eq (f : Family J L C) :
    form P h z J f = pairing P J (fun y => h (join I (fixedPart z I,y))) f := by
  have he := restricted z I (branch P) (fun x => h x * evaluate J f x)
  refine he.trans ?_
  simp only [pairing,evaluate_join,BlockTests.weight,branch,mul_assoc]

lemma form_le (f : BlockTests.unit P J) :
    |form P h z J f.val| ≤ sliceNorm P J h (fixedPart z I) := by
  rw [form_eq]
  exact test_le _ _ _ f.property

lemma norm_form : sliceNorm P J h (fixedPart z I) =
    ⨆ f : BlockTests.unit P J, |form P h z J f.val| := by
  simp only [form_eq,sliceNorm,operatorNorm]

def sectionNorm : Seminorm ℝ (ArraySpace D L C ℝ) :=
  Seminorm.of (fun g => sliceNorm P J g (fixedPart z I))
    (by
      intro g k
      rw [norm_form]
      let := (unit_nonempty P J).to_subtype
      refine ciSup_le fun f => ?_
      have he : form P (g+k) z J f.val = form P g z J f.val + form P k z J f.val := by
        simp only [form,pair,Pi.add_apply,add_mul,smul_add,sum_add_distrib]
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add (form_le P g z J f) (form_le P k z J f)))
    (by
      intro a g
      rw [norm_form,norm_form,Real.mul_iSup_of_nonneg (norm_nonneg _)]
      refine iSup_congr fun f => ?_
      have he : form P (a • g) z J f.val = a * form P g z J f.val := by
        simp only [form,pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [he,abs_mul,Real.norm_eq_abs])

lemma norm_eq : sectionNorm P z J h = sliceNorm P J h (fixedPart z I) := rfl

lemma fix_eq (hd : d ∉ I) (i : L) (c : C) :
    sectionNorm P z J ((P.row (E := ℝ) d).put i c h) =
      sectionNorm P (Function.update z d (i,c)) J h := by
  simp only [norm_eq,sliceNorm]
  apply congrArg (operatorNorm P J)
  funext y
  apply congrArg h
  funext j
  by_cases hj : j = d
  · subst j
    simp [join,hd,fixedPart]
  simp [join,Function.update_of_ne hj,fixedPart]

lemma test_eq (hd : d ∉ I) (f : Family J L C) (v : L → C → ℝ) :
    form P ((P.row (E := ℝ) d).test v h) z J f = form P h z (fresh J hd) (extendTest J hd f v) := by
  have he := replace_weight (fillMass P z I) d (branch P d)
    (fun x => h x * evaluate (fresh J hd) (extendTest J hd f v) x) (fresh_total P z hd)
  rw [fresh_mass P z I d] at he
  refine Eq.trans ?_ he
  apply congrArg (pair (fillMass P z I))
  funext x
  simp only [Row.test,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
    Fintype.sum_prod_type,new_eval,Function.update_self,stable J hd,smul_eq_mul,Finset.sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
  change P.mass d i c * v i c * h (Function.update x d (i,c)) * evaluate J f x =
    P.mass d i c * (h (Function.update x d (i,c)) * (v i c * evaluate J f x))
  ring

theorem weak_le (hd : d ∉ I) :
    (P.row (E := ℝ) d).weak (sectionNorm P z J) h ≤ sectionNorm P z (fresh J hd) h := by
  rw [Row.weak_apply]
  refine Real.iSup_le ?_ (apply_nonneg _ _)
  intro v
  rw [norm_eq,norm_form]
  let := (unit_nonempty P J).to_subtype
  refine ciSup_le fun f => ?_
  rw [test_eq P h z J hd]
  exact form_le P h z (fresh J hd) ⟨_,new_unit J P hd _ _ f.property v.property⟩

end SomeBounds.Decoupling.RowWidth
end
