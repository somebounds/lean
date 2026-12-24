import SomeBounds.Decoupling.NativeSample

/-!
# Convergence of both moments along the same sequence
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.NativeSections
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails

variable {D S : Type*} [MeasurableSpace S] {I : Finset D} {n : ℕ}

variable {ν : D → Fin n → Measure S} [∀ j k, IsProbabilityMeasure (ν j k)]
    {g : (D → Fin n) → (D → S) → ℝ}
open SectionMaximum ScalarSections
open Filter
open scoped Topology

variable [Fintype D] {M p : ℝ} {Q : ℕ → Questions S}

theorem original_limit (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M)
    (hq : Approximates ν g Q) (hp : 0 ≤ p) :
    Tendsto (fun a => ∫ X, ‖observed ν (questions D (Q a)) g X‖ ^ p ∂rows ν)
      atTop (𝓝 (∫ X, ‖original g X‖ ^ p ∂rows ν)) := by
  let B := (∑ _ : D → Fin n, M)
  refine tendsto_integral_of_dominated_convergence (fun _ => B ^ p) (fun a => ?_)
    (integrable_const _) (fun a => ?_) ?_
  · let T := H.input le_rfl (Q a)
    exact (encode_integrable ν T.cells (fun Y =>
      ‖statistic (table ν (questions D (Q a)) g) Y‖ ^ p)).aestronglyMeasurable
  · apply ae_of_all
    intro X
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp
    unfold observed
    exact (norm_sum_le _ _).trans (sum_le_sum fun l _ =>
      step_bound (Q a) hm hv l (selectLabels l X))
  have he : ∀ᵐ X ∂rows ν, ∀ l, Tendsto
      (fun a => step ν g (Q a) l (selectLabels l X)) atTop (𝓝 (g l (selectLabels l X))) :=
    ae_all_iff.mpr fun l => (selection_law ν l).quasiMeasurePreserving.ae (hq l)
  filter_upwards [he] with X hx
  rw [original,Finset.sum_apply]
  exact (tendsto_finsetSum univ fun l _ => hx l).norm.rpow_const (.inr hp)

variable [NeZero n]

theorem maximal_measurable (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M)
    (i : Index D) : AEStronglyMeasurable (maximal ν g i) (rows ν) := by
  obtain ⟨Q,hq⟩ := sequence H
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun a => (max_meas H (Q a) i).aestronglyMeasurable) (max_limit H hm hv hq i)

theorem cost_limit (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M)
    (hq : Approximates ν g Q) (hp : 0 ≤ p) (i : Index D) :
    Tendsto (fun a => ∫ X, maximum (H.input le_rfl (Q a)) i X ^ p ∂rows ν)
      atTop (𝓝 (∫ X, maximal ν g i X ^ p ∂rows ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => √((n : ℝ)^i.1.card * M^2) ^ p)
    (fun a => ((max_meas H (Q a) i).pow_const p).aestronglyMeasurable) (integrable_const _)
    (fun a => ae_of_all _ fun X => ?_) ?_
  · have hn := maximum_nn (H.input le_rfl (Q a)) i X
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
    exact Real.rpow_le_rpow hn (max_bound H (Q a) hm hv i X) hp
  exact (max_limit H hm hv hq i).mono fun X hx => hx.rpow_const (.inr hp)

end SomeBounds.Decoupling.NativeSections
