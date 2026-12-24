import SomeBounds.Concentration.PermutationLaw
import SomeBounds.Concentration.PermutationAverages

/-!
# Integrating finite rank comparisons

At any fixed data vector all rank averages are finite. We take extended
expectations over the data, so no moment hypothesis on the loss is needed.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
noncomputable section
namespace SomeBounds.PermutationSymmetrization
open IndependentProcesses

section
variable {Ω X S U : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
  [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype U]
  {Pr : Measure Ω} {μ : Measure X} {ν : Measure S} {ρ : Measure U}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  {W : Ω → X} {π : Ω → S} {r : Ω → U}

lemma FlatLaw.expectation (hν : FlatLaw ν)
    (hl : MeasurePreserving (fun ω => (W ω, π ω)) Pr (μ.prod ν))
    (F : X → S → ℝ) (hm : ∀ s, Measurable fun x => F x s) (hp : ∀ x s, 0 ≤ F x s) :
    (∫⁻ ω, ENNReal.ofReal (F (W ω) (π ω)) ∂Pr) =
      ∫⁻ x, ENNReal.ofReal (finiteMean (F x)) ∂μ := by
  let Y (z : X × S) := ENNReal.ofReal (F z.1 z.2)
  have my : Measurable Y :=
    measurable_from_prod_countable_left fun s => ENNReal.measurable_ofReal.comp (hm s)
  change (∫⁻ ω, Y (W ω, π ω) ∂Pr) = _
  rw [← lintegral_map my hl.measurable, hl.map_eq, lintegral_prod _ my.aemeasurable]
  refine lintegral_congr (fun x => ?_)
  rw [← hν.integral, ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (Eventually.of_forall (hp x))]

lemma average_comparison (hν : FlatLaw ν) (hρ : FlatLaw ρ)
    (hl : MeasurePreserving (fun ω => (W ω, π ω)) Pr (μ.prod ν))
    (hr : MeasurePreserving (fun ω => (W ω, r ω)) Pr (μ.prod ρ))
    (F : X → S → ℝ) (A B : X → U → ℝ)
    (mf : ∀ s, Measurable fun x => F x s) (ma : ∀ s, Measurable fun x => A x s)
    (mb : ∀ s, Measurable fun x => B x s)
    (pf : ∀ x s, 0 ≤ F x s) (pa : ∀ x s, 0 ≤ A x s) (pb : ∀ x s, 0 ≤ B x s)
    (h : ∀ x, finiteMean (F x) ≤ finiteMean (fun s => (A x s + B x s)/2))
    {L : ℝ≥0∞}
    (ha : (∫⁻ ω, ENNReal.ofReal (A (W ω) (r ω)) ∂Pr) ≤ L)
    (hb : (∫⁻ ω, ENNReal.ofReal (B (W ω) (r ω)) ∂Pr) ≤ L) :
    (∫⁻ ω, ENNReal.ofReal (F (W ω) (π ω)) ∂Pr) ≤ L := by
  rw [hν.expectation hl F mf pf]
  rw [hρ.expectation hr A ma pa] at ha
  rw [hρ.expectation hr B mb pb] at hb
  have m (f : X → ℝ) (hf : Measurable f) : Measurable (fun x => ENNReal.ofReal (f x)) := ENNReal.measurable_ofReal.comp hf
  have mm (Y : X → U → ℝ) (my : ∀ s, Measurable fun x => Y x s) :
      Measurable (fun x => finiteMean (Y x)) :=
    (Finset.measurable_sum _ fun i _ => my i).div_const _
  have p (Y : X → U → ℝ) (py : ∀ x s, 0 ≤ Y x s) (x) : 0 ≤ finiteMean (Y x) :=
    div_nonneg (sum_nonneg fun s _ => py x s) (by positivity)
  have f0 x : 0 ≤ finiteMean (F x) :=
    div_nonneg (sum_nonneg fun s _ => pf x s) (by positivity)
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by simp) (by simp)).1
  rw [two_mul, two_mul, ← lintegral_add_left
    (m (fun x => finiteMean (F x)) ((Finset.measurable_sum _ fun i _ => mf i).div_const _)) _]
  refine le_trans ?_ (add_le_add ha hb)
  rw [← lintegral_add_left (m _ (mm A ma)) _]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_add (f0 x) (f0 x), ← ENNReal.ofReal_add (p A pa x) (p B pb x)]
  apply ENNReal.ofReal_le_ofReal
  have e : finiteMean (fun s => (A x s + B x s) / 2) =
      (finiteMean (A x) + finiteMean (B x)) / 2 := by
    unfold finiteMean
    rw [← sum_div, sum_add_distrib]
    ring
  linarith [h x]
end

end SomeBounds.PermutationSymmetrization
