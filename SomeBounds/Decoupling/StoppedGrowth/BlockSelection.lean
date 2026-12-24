import SomeBounds.Decoupling.StoppedGrowth.BlockScalar
import SomeBounds.Decoupling.StoppedU

/-!
# Resample one selected observation

A tuple containing the newest observation integrates to zero on
every event determined by the earlier observations.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {E H : Type*} [MeasurableSpace E] [Fintype H] {h b n : ℕ}
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (Fin h ⊕ H → E) → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → E} {T : Ω → ℕ} {k : ℕ} {f : (Fin k → E) → ℝ}

open ProbabilityTheory

def selected (i : Fin k ↪ Fin n) (f : (Fin k → E) → ℝ) (x : Fin n → E) :=
  f (x ∘ i)

lemma Kernel.selected_zero (hf : Kernel μ p f) (i : Fin k ↪ Fin n) (j : Fin k) :
    marginal (fun _ => μ) {i j} (selected i f) =ᵐ[iid (Fin n) μ] fun _ => 0 := by
  have ht := keep_law μ i
  filter_upwards [ht.quasiMeasurePreserving.ae (hf.zero j)] with x hx
  refine Eq.trans ?_ hx
  let v := fun z => f (draw {j} (x ∘ i) z)
  have hv : Measurable v := hf.meas.comp
    ((draw_law (P := fun _ : Fin k => μ) {j}).measurable.comp measurable_prodMk_left)
  have he := integral_map (μ := iid (Fin n) μ) ht.measurable.aemeasurable hv.aestronglyMeasurable
  rw [ht.map_eq] at he
  refine Eq.trans ?_ he.symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  apply congrArg f
  funext l
  simp [draw]

lemma Kernel.earlier_event (hf : Kernel μ p f) (hp : 1 ≤ p)
    {A : Set (Fin n → E)} (ha : MeasurableSet A) (i : Fin k ↪ Fin n) (j : Fin k)
    (he : ∀ x y, draw {i j} x y ∈ A ↔ x ∈ A) :
    (∫ x, A.indicator (selected i f) x ∂iid (Fin n) μ) = 0 := by
  have hi := (hf.lp.comp_measurePreserving (keep_law μ i)).integrable (ENNReal.one_le_ofReal.mpr hp)
  have hi' : Integrable (A.indicator (selected i f)) (iid (Fin n) μ) := hi.indicator ha
  rw [← integral_marginal {i j} hi']
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf.selected_zero i j] with x hx
  unfold marginal at *
  by_cases h : x ∈ A
  · simpa only [Set.indicator,he,ite_eq_left h,Pi.zero_apply] using hx
  simp only [Set.indicator,he,ite_eq_right h,integral_zero,Pi.zero_apply]

omit [IsProbabilityMeasure μ] in
lemma Source.obs (hx : Source P μ X) : StoppedU.Observations P X :=
  ⟨fun j => (hx.draws j).measurable,hx.indep⟩

omit [IsProbabilityMeasure μ] in
lemma Source.past_le (hx : Source P μ X) (b : ℕ) :
    StoppedU.past hx.obs b ≤ MeasurableSpace.comap (sample X b) inferInstance := by
  refine iSup_le fun j => iSup_le fun hj => ?_
  let : MeasurableSpace Ω := MeasurableSpace.comap (sample X b) inferInstance
  have hh : Measurable (sample X b) := Measurable.of_comap_le le_rfl
  exact ((measurable_pi_apply (⟨j,hj⟩ : Fin b)).comp hh).comap_le

omit [IsProbabilityMeasure μ] in
lemma Source.event (hx : Source P μ X) {s : Set Ω} (hs : MeasurableSet[StoppedU.past hx.obs b] s) :
    ∃ A : Set (Fin b → E), MeasurableSet A ∧ sample X b ⁻¹' A = s :=
  hx.past_le b s hs

end SomeBounds.Decoupling.StoppedBlocks
end
