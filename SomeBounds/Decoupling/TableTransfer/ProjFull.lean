import SomeBounds.Decoupling.TableTransfer.ProjLimits

/-!
# The test with no residual coordinates recovers the original signed sum
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth


open SignContraction
variable {A L : Type*}

def exchangeBits (u : L → A) : ((L → A → Bool) × (L → Bool)) ≃
    ((L → A → Bool) × (L → Bool)) :=
  let g := fun p : (L → A → Bool) × (L → Bool) =>
    (fun i => Function.update (p.1 i) (u i) (p.2 i), fun i => p.1 i (u i))
  have hg : Function.Involutive g := by intro p; simp [g,Function.update_idem]
  ⟨g,g,hg,hg⟩

lemma select_signs [Fintype A] [Fintype L] (u : L → A) (G : (L → Bool) → ℝ) :
    (𝔼 ζ : L → A → Bool, G (fun i => ζ i (u i))) = 𝔼 e, G e := by
  have h := avg_eq (exchangeBits u) (fun p => G p.2)
  rw [← univ_product_univ,Finset.expect_product,Finset.expect_product] at h
  simpa only [exchangeBits,Equiv.coe_fn_mk,Fintype.expect_const] using h

variable {D C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) {d : D}

lemma form_at (hd : d ∉ F) (i : L) (c : C) (f : Family J L C) :
    form P ((P.row (E := ℝ) d).put i c h) z J f =
      form P h (Function.update z d (i,c)) J f := by
  rw [form_eq,form_eq]
  refine congrArg (fun g => pairing P J g f) ?_
  funext y
  apply congrArg h
  funext j
  by_cases hj : j = d
  · subst j
    simp [join,hd,fixedPart]
  simp [join,Function.update_of_ne hj,fixedPart]

lemma form_signed (hd : d ∉ F) (x : L → C) (e : L → Bool) (f : Family J L C) :
    form P (withSigns (P.row d) h e x) z J f =
      ∑ i, sign (e i) * form P h (Function.update z d (i,x i)) J f := by
  simp_rw [← form_at P h z J hd]
  simp only [form,withSigns,ProductWeights.pair,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,
    Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def fullTest (f : BlockTests.unit P J) : Test P F := ⟨⟨F,Subset.rfl⟩,J,f⟩

lemma full_dot (p : ℝ) (d : D) (i : L) (c : C) (f : BlockTests.unit P J)
    (e : (D → L × C) → Bool) :
    dot (coords P h z F p d i c (fullTest P J f)) e =
      sign (e (Function.update z d (i,c))) *
        (cost J p * form P h (Function.update z d (i,c)) J f.val) := by
  change dot (residual P h z J (F \ F) p f d i c) e = _
  rw [show F \ F = ∅ by simp,dot,partialSum,sum_eq_single (Function.update z d (i,c))]
  · simp [residual,fillMass,point,project]
  · intro u _ hu
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
    have he : (∏ k, fillMass P (Function.update z d (i,c)) ∅ k (u k)) = 0 :=
      prod_eq_zero (mem_univ j) (by simp [fillMass,point,hj])
    simp only [residual,he,Real.sqrt_zero,mul_zero,zero_mul]
  simp

end SomeBounds.Decoupling.FixedRow
end
