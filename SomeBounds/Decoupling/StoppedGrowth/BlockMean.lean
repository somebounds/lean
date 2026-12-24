import SomeBounds.Decoupling.StoppedGrowth.BlockTheorem

/-!
# A finite right hand side gives an integrable stopped sum of mean zero

The maximal inequality gives one integrable bound for every stopped
partial sum. Apply dominated convergence without truncating the right
hand side.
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

open ProbabilityTheory Filter
variable [IsProbabilityMeasure P]

lemma first_power (hp : 1 ≤ p) {z : ℝ≥0∞} (hz : z ≠ ∞)
    (x : ℝ) (he : ENNReal.ofReal (|x|^p) ≤ z) :
    ‖x‖ ≤ 1 + z.toReal := by
  rw [Real.norm_eq_abs]
  rcases le_total |x| 1 with h|h
  · exact h.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hh := ENNReal.toReal_mono hz he
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  have hi := Real.rpow_le_rpow_of_exponent_le h hp
  rw [Real.rpow_one] at hi
  exact (hi.trans hh).trans (le_add_of_nonneg_left zero_le_one)

theorem stopped_mean (hx : Source P μ X)
    (ht : IsStoppingTime (StoppedU.past hx.obs) (fun ω => (T ω : WithTop ℕ)))
    (hk : 2 ≤ k) (hs : symmetricSlots f) (hf : Kernel μ p f) (hp : 1 ≤ p) (hu : p ≤ 2)
    (hfin : terminal P μ p T X f ≠ ∞) :
    Integrable (fun ω => stat X f (T ω) ω) P ∧ (∫ ω, stat X f (T ω) ω ∂P) = 0 := by
  have hm := maximal_meas hx ht hs hf hp
  have hn := ne_top_of_le_ne_top (ENNReal.mul_ne_top (cost_finite p k) hfin)
    (stopped_maximal hx ht hk hs hf hp hu)
  let W := fun ω => 1 + (maximal p T X f ω).toReal
  have hw : Integrable W P := (integrable_const _).add
    (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hn)
  let Y := fun n ω => stat X f (min (T ω) n) ω
  have hY : Martingale Y (StoppedU.past hx.obs) P := stopped_martingale ht (hx.martingale hf hp hs)
  have lim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (nhds (stat X f (T ω) ω)) := by
    refine ae_of_all P fun ω => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (T ω)] with n h
    simp [Y,min_eq_left h]
  have dom (n : ℕ) : ∀ᵐ ω ∂P, ‖Y n ω‖ ≤ W ω := by
    filter_upwards [ae_lt_top hm hn] with ω h
    exact first_power hp h.ne _ (le_iSup
      (fun i => ENNReal.ofReal (|stat X f (min (T ω) i) ω|^p)) n)
  have meas (n) := (hY.integrable n).aestronglyMeasurable
  refine ⟨hw.mono' (aestronglyMeasurable_of_tendsto_ae atTop meas lim) ?_,?_⟩
  · filter_upwards [ae_all_iff.mpr dom] with ω h
    simpa [Y] using h (T ω)
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _ meas hw dom lim) ?_
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun n => ?_
  have he := hY.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  simpa [Y,stat_small X f (show 0 < k by omega)] using he

end SomeBounds.Decoupling.StoppedBlocks
end
