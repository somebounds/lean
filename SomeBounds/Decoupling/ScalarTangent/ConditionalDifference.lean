import SomeBounds.Decoupling.ScalarTangent.NextPair
import SomeBounds.Decoupling.SelfNormalized

/-!
# Conditional symmetrization of an adapted real sequence

Subtract one independent draw from the next observation. Given
the enlarged past, the two entries are exchangeable. For a
decoupled copy of the difference, use two new draws at each step.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval
open scoped ENNReal ProbabilityTheory
namespace SomeBounds.Decoupling.Tangent.Pair

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℕ m} {d : ℕ → Ω → ℝ} {F : ℕ → Ω → I → ℝ}
  {ψ : I → I × I}

def gap (x : ℝ × ℝ) := x.1 - x.2
def difference (d : ℕ → Ω → ℝ) (F : ℕ → Ω → I → ℝ) (i : ℕ) :=
  gap ∘ pair d F i
def newDifference (ψ : I → I × I) (F : ℕ → Ω → I → ℝ) (i : ℕ) (z : Ω × Seeds) :=
  gap ∘ repeatPair ψ F i z

lemma gap_meas : Measurable gap := measurable_fst.sub measurable_snd

variable [IsProbabilityMeasure P] (h : ∀ i, Draw P (ℱ i) (d i) (F i))
    (hd : ∀ i, Measurable[ℱ (i+1)] (d i))
include h hd

lemma conditional_law (i : ℕ) {t : Set (Ω × Seeds)} (ht : MeasurableSet[enlarged ℱ i] t) :
    IdentDistrib (difference d F i) (fun z => -difference d F i z)
      ((P.prod uniforms).restrict t) ((P.prod uniforms).restrict t) := by
  have he : gap ∘ (Prod.swap ∘ pair d F i) = fun z => -difference d F i z := by
    funext z
    exact (neg_sub _ _).symm
  rw [← he]
  exact (exchange h hd i ht).comp gap_meas

theorem symmetric :
    SelfNormalized.Symmetric (P.prod uniforms) (enlarged ℱ) (difference d F) := by
  have hm (i) : Measurable[enlarged ℱ (i+1)] (difference d F i) :=
    gap_meas.comp (pair_meas h hd i)
  refine ⟨hm,?_⟩
  intro i g hg hb
  obtain ⟨C,hC⟩ := hb
  have hi : Integrable (fun z => g (difference d F i z)) (P.prod uniforms) :=
    (integrable_const C).mono' (hg.comp ((hm i).mono ((enlarged ℱ).le _) le_rfl)).aestronglyMeasurable
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hC _)
  have hj : Integrable (fun z => g (-difference d F i z)) (P.prod uniforms) :=
    (integrable_const C).mono'
      (hg.comp ((hm i).mono ((enlarged ℱ).le _) le_rfl).neg).aestronglyMeasurable
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hC _)
  refine ae_eq_condExp_of_forall_setIntegral_eq ((enlarged ℱ).le i) hj
    (fun _ _ _ => integrable_condExp.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  intro t ht _
  rw [setIntegral_condExp ((enlarged ℱ).le _) hi ht]
  exact ((conditional_law h hd i ht).comp hg).integral_eq

theorem draw_difference (hψ : MeasurePreserving ψ volume seeds₂) (i : ℕ) :
    Draw (P.prod uniforms) (enlarged ℱ i) (difference d F i) (newDifference ψ F i) := by
  have hh := draw h hψ hd i
  refine ⟨gap_meas.comp hh.meas,?_⟩
  intro s t hs ht
  exact hh.law (gap_meas hs) ht

omit h in
theorem symmetrize (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ (F : ℕ → Ω → I → ℝ) (ψ : I → I × I),
      (∀ i, Draw P (ℱ i) (d i) (F i)) ∧ MeasurePreserving ψ volume seeds₂ ∧
      SelfNormalized.Symmetric (P.prod uniforms) (enlarged ℱ) (difference d F) ∧
      ∀ i, Draw (P.prod uniforms) (enlarged ℱ i) (difference d F i) (newDifference ψ F i) := by
  obtain ⟨F,hF,_,_⟩ := construct (P := P) hd
  obtain ⟨ψ,hψ⟩ := split_seed
  exact ⟨F,ψ,hF,hψ,symmetric hF hd,draw_difference hF hd hψ⟩

end SomeBounds.Decoupling.Tangent.Pair
end
