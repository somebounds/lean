import SomeBounds.Decoupling.NativeLimit

/-!
# From full product laws to sampled sections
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

omit [∀ j k, IsProbabilityMeasure (ν j k)] in
lemma splice_meas (I : Finset D) (x : D → S) : Measurable (splice I x) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j ∈ I
  · simp only [splice,dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [splice,dite_eq_right h]
    exact measurable_const

variable [Fintype D] {M : ℝ} {Q : ℕ → Questions S}

def Approximates (ν : D → Fin n → Measure S) (g : (D → Fin n) → (D → S) → ℝ)
    (Q : ℕ → Questions S) :=
  ∀ l, ∀ᵐ x ∂Measure.pi (laws ν l), Tendsto (fun a => step ν g (Q a) l x) atTop (𝓝 (g l x))

theorem sampled (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M)
    (hq : Approximates ν g Q) (i : Index D) (l : D → Fin n) :
    ∀ᵐ X ∂rows ν, Tendsto (fun a => normJ ν i.2 (kernelSection (step ν g (Q a)) i.1 l X))
      atTop (𝓝 (normJ ν i.2 (kernelSection g i.1 l X))) := by
  have hb : ∀ᵐ X ∂rows ν, ∀ k, ∀ᵐ y ∂law ν i.1 k, ‖kernelSection g i.1 l X k y‖ ≤ M :=
    ae_all_iff.mpr fun k => on_sections_ae (ν := ν) (I := i.1) (l := l) (k := k)
      (p := fun x => ‖g (splice i.1 l k) x‖ ≤ M) (hv (splice i.1 l k))
  have ht : ∀ᵐ X ∂rows ν, ∀ k, ∀ᵐ y ∂law ν i.1 k, Tendsto
      (fun a => kernelSection (step ν g (Q a)) i.1 l X k y) atTop
      (𝓝 (kernelSection g i.1 l X k y)) :=
    ae_all_iff.mpr fun k => on_sections_ae (ν := ν) (I := i.1) (l := l) (k := k)
      (p := fun x => Tendsto (fun a => step ν g (Q a) (splice i.1 l k) x) atTop
        (𝓝 (g (splice i.1 l k) x))) (hq (splice i.1 l k))
  filter_upwards [hb,ht] with X hb ht
  refine normJ_limit i.2 (M := M) (ν := ν) (h := kernelSection g i.1 l X)
    (f := fun a => kernelSection (step ν g (Q a)) i.1 l X) (fun a k => ?_) (fun k => ?_)
    (fun a k y => step_bound (Q a) hm hv (splice i.1 l k) (splice i.1 (selectLabels l X) y)) hb ht
  · rw [section_step]
    exact (grid H _).lift_lp _ _
  exact MemLp.of_bound ((H.measurable (splice i.1 l k)).comp_measurable
    (splice_meas i.1 (selectLabels l X))).aestronglyMeasurable M (hb k)

theorem max_limit [NeZero n] (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M)
    (hq : Approximates ν g Q) (i : Index D) :
    ∀ᵐ X ∂rows ν, Tendsto (fun a => maximum (H.input le_rfl (Q a)) i X)
      atTop (𝓝 (maximal ν g i X)) := by
  filter_upwards [ae_all_iff.mpr (sampled H hm hv hq i)] with X ht
  simp_rw [← step_max H, maximal]
  exact Tendsto.finset_sup'_nhds_apply univ_nonempty fun l _ => ht l

end SomeBounds.Decoupling.NativeSections
