import SomeBounds.Decoupling.TableTransfer.GaussLaw

/-!
# Averaging the signs of a vector of half-normal variables
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth


open SignContraction
variable {A : Type*} [Fintype A]

def foldAbs (e : A → Bool) (g : A → ℝ) := fun i => sign (e i) * |g i|

def switchSigns (g : A → ℝ) : (A → Bool) ≃ (A → Bool) :=
  let f := fun (e : A → Bool) i => if 0 ≤ g i then e i else !e i
  have hf : Function.Involutive f := by
    intro e
    funext i
    by_cases hi : 0 ≤ g i <;> simp [f,hi]
  ⟨f,f,hf,hf⟩

omit [Fintype A] in
lemma switch_eq (e : A → Bool) (g : A → ℝ) :
    foldAbs e g = flip (switchSigns g e) g := by
  funext i
  rcases le_or_gt 0 (g i) with hi|hi
  · simp [foldAbs,flip,switchSigns,abs_of_nonneg hi,hi]
  · simp [foldAbs,flip,switchSigns,abs_of_neg hi,not_le.mpr hi]
    cases e i <;> simp [sign]

variable {W : (A → ℝ) → ℝ}

lemma sum_switch (g : A → ℝ) (W : (A → ℝ) → ℝ) :
    (∑ e, W (foldAbs e g)) = ∑ e, W (flip e g) := by
  simp_rw [switch_eq]
  exact Equiv.sum_comp (switchSigns g) (fun e => W (flip e g))

lemma folded_int (hm : Measurable W) (hw : Integrable W (normals A))
    (hn : ∀ g, 0 ≤ W g) (e : A → Bool) :
    Integrable (fun g => W (foldAbs e g)) (normals A) := by
  have h : Integrable (fun g => ∑ s, W (flip s g)) (normals A) :=
    integrable_finsetSum _ fun s _ => (flip_law s).integrable_comp_of_integrable hw
  apply h.mono' (hm.comp (show Measurable (foldAbs e) by unfold foldAbs; fun_prop)).aestronglyMeasurable
  filter_upwards with g
  change ‖W (foldAbs e g)‖ ≤ ∑ s, W (flip s g)
  rw [Real.norm_eq_abs,abs_of_nonneg (hn _),← sum_switch]
  exact single_le_sum (fun s _ => hn (foldAbs s g)) (mem_univ e)

lemma folded_mean (hm : Measurable W) (hw : Integrable W (normals A))
    (hn : ∀ g, 0 ≤ W g) :
    (𝔼 e, ∫ g, W (foldAbs e g) ∂normals A) = ∫ g, W g ∂normals A := by
  have hi (s : A → Bool) : (∫ g, W (flip s g) ∂normals A) = ∫ g, W g ∂normals A := by
    rw [← integral_map (flip_law s).measurable.aemeasurable
      (by rw [(flip_law s).map_eq]; exact hw.aestronglyMeasurable),(flip_law s).map_eq]
  rw [expect_eq_sum_div_card,
    ← integral_finsetSum _ (fun s _ => folded_int hm hw hn s)]
  simp_rw [sum_switch]
  rw [integral_finsetSum _ (f := fun s g => W (flip s g)) (fun s _ =>
    (flip_law s).integrable_comp_of_integrable hw),← expect_eq_sum_div_card]
  simp only [hi,Fintype.expect_const]

end SomeBounds.Decoupling.FixedRow
end
