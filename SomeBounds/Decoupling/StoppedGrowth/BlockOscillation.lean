import SomeBounds.Decoupling.StoppedGrowth.BlockPieces

/-!
# The fresh block estimate for a partially summed kernel

Restrict the old sample to the event of reaching the block. Summing
over all possible split positions bounds the entire oscillation by
terms with fewer original observations.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {E H : Type*} [MeasurableSpace E] [Fintype H] {h b n : ℕ}
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (Fin h ⊕ H → E) → ℝ}

lemma split_integral (n : ℕ) (A : Set (Fin b → E)) (hh : 0 < h)
    (hp : 1 ≤ p) (hg : Kernel μ p g) :
    (∫⁻ z, oscillationPower μ p g z.1 z.2 ∂(((iid (Fin b) μ).restrict A).prod (iid (Fin n) μ))) ≤
    ENNReal.ofReal ((h:ℝ)^p) *
      ∑ l : Fin h, ∫⁻ z, freshPeak μ p b (older g l z.1) z.2
        ∂(((iid (Fin b) μ).restrict A).prod (iid (Fin n) μ)) := by
  have hm (l) := peak_measurable b n l hg
  let c := ENNReal.ofReal ((h:ℝ)^p)
  have hs : Measurable (fun z : (Fin b → E) × (Fin n → E) =>
      c * ∑ l : Fin h, freshPeak μ p b (older g l z.1) z.2) :=
    measurable_const.mul (Finset.measurable_fun_sum univ (fun l _ => hm l))
  rw [← lintegral_finsetSum univ (fun l _ => hm l),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_prod _ (osc_measurable b n hg).aemeasurable,lintegral_prod _ hs.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (hg.pieces b n hp)] with x hx
  exact lintegral_mono_ae (hx.mono fun y hy => split_bound hh hp hy)

/-- The old sample has b observations, the fresh block has at most L*b,
and h arguments come from the original sequence. A can be any event
determined by the old observations. The supremum runs over all cutoffs
of the fresh block, including its two endpoints. -/
theorem full_oscillation (A : Set (Fin b → E)) (hh : 0 < h) (hp : 1 ≤ p)
    (hu : p ≤ 2) (hg : Kernel μ p g) {L : ℕ} (hL : 0 < L) (hn : n ≤ L*b) :
    (∫⁻ z, oscillationPower μ p g z.1 z.2 ∂(((iid (Fin b) μ).restrict A).prod (iid (Fin n) μ))) ≤
    ENNReal.ofReal ((h:ℝ)^p) *
      ∑ l : Fin h, ENNReal.ofReal (stretchCost (h-l.val) L p) *
        ∫⁻ x in A, ENNReal.ofReal (D (Fin b) μ p (older g l x) ^ p) ∂iid (Fin b) μ := by
  refine (split_integral n A hh hp hg).trans (mul_le_mul_right (sum_le_sum fun l _ => ?_) _)
  exact old_fresh A (Nat.sub_pos_of_lt l.isLt) hp hu
    (hg.relabeling (groupSlots l H)) hL hn

end SomeBounds.Decoupling.StoppedBlocks
end
