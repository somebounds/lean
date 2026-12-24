import SomeBounds.Decoupling.StoppedGrowth.BlockNewest

/-!
# The ordinary sum is a martingale in the observation filtration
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

lemma Source.new_mean (hx : Source P μ X) (hf : Kernel μ p f) (hp : 1 ≤ p)
    {s : Set Ω} (hs : MeasurableSet[StoppedU.past hx.obs b] s)
    {i : Fin k ↪ Fin (b+1)} (hi : i ∈ newLabels k b) :
    (∫ ω in s, selected i f (sample X (b+1) ω) ∂P) = 0 := by
  obtain ⟨A,ha,rfl⟩ := hx.event hs
  obtain ⟨j,hj⟩ := newest hi
  let u : (Fin (b+1) → E) → Fin b → E := fun x l => x l.castSucc
  have hu : Measurable u := Measurable.of_eval (fun l => measurable_pi_apply _)
  have he (x y : Fin (b+1) → E) :
      draw {i j} x y ∈ u ⁻¹' A ↔ x ∈ u ⁻¹' A := by
    have eq : u (draw {i j} x y) = u x := by
      funext l
      simp [u,draw,hj]
    simp only [Set.mem_preimage,eq]
  have h := hf.earlier_event hp (hu ha) i j he
  have hm : Measurable ((u ⁻¹' A).indicator (selected i f)) :=
    (hf.meas.comp (keep_law μ i).measurable).indicator (hu ha)
  have hp' := hx.sample_law (b+1)
  have hh := integral_map (μ := P) hp'.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp'.map_eq,h] at hh
  rw [← integral_indicator ((hx.sample_law b).measurable ha)]
  refine Eq.trans ?_ hh.symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  rfl

variable [IsProbabilityMeasure P]

theorem Source.martingale (hx : Source P μ X) (hf : Kernel μ p f) (hp : 1 ≤ p)
    (hs : symmetricSlots f) : Martingale (stat X f) (StoppedU.past hx.obs) P := by
  have hi (n) := (hx.stat_lp hf n).integrable (ENNReal.one_le_ofReal.mpr hp)
  refine martingale_of_setIntegral_eq_succ (hx.stat_adapted hf) hi ?_
  intro b s ha
  symm
  rw [← sub_eq_zero,← integral_sub (hi (b+1)).integrableOn (hi b).integrableOn]
  simp_rw [increment_eq hs]
  rw [integral_finsetSum _ (fun i _ =>
    ((hx.selected_lp hf i).integrable (ENNReal.one_le_ofReal.mpr hp)).integrableOn)]
  exact sum_eq_zero fun i h => hx.new_mean hf hp ha h

end SomeBounds.Decoupling.StoppedBlocks
end
