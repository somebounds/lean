import SomeBounds.Decoupling.StoppedGrowth.BlockAdvance

/-!
# A block reached by the stopping time

The older observations determine both the kernel and whether the block
is used. Restrict their law to that event. The fresh observations still
have their full product law.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {r n b : ℕ} {H E Y : Type*} [Fintype H] [MeasurableSpace E] [MeasurableSpace Y]
  {μ : Measure E} [IsProbabilityMeasure μ] {P : Measure Y}
  {p : ℝ} {G : Y → (Fin r ⊕ H → E) → ℝ}

lemma D_family (μ : Measure E) [IsProbabilityMeasure μ] (b : ℕ) (p : ℝ)
    {F : Y → (H → E) → ℝ} (hm : Measurable (Function.uncurry F)) :
    Measurable (fun y => D (Fin b) μ p (F y)) := by
  have he : Measurable (fun u : Y × (H → Fin b → E) => box (Fin b) (F u.1) u.2) := by
    refine Finset.measurable_fun_sum univ fun k _ => ?_
    exact hm.comp (measurable_fst.prodMk (Measurable.of_eval fun j =>
      (measurable_pi_apply (k j)).comp ((measurable_pi_apply j).comp measurable_snd)))
  have hp := (continuous_abs.measurable.comp he).pow_const p
  exact (hp.stronglyMeasurable.integral_prod_right' (ν := iid H (iid (Fin b) μ))).measurable.pow_const p⁻¹

omit [Fintype H] in
lemma advance_family (hm : Measurable (Function.uncurry G)) (q : Fin (n+1)) :
    Measurable (fun z : (Y × (Fin n → E)) × (H → E) => advance (G z.1.1) q z.1.2 z.2) := by
  refine Finset.measurable_fun_sum univ fun i _ => ?_
  by_cases hi : initial i q
  · simp only [ite_eq_left hi]
    refine hm.comp ((measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval ?_))
    intro j
    cases j with
    | inl l => exact (measurable_pi_apply (i l)).comp (measurable_snd.comp measurable_fst)
    | inr l => exact (measurable_pi_apply l).comp measurable_snd
  simp only [ite_eq_right hi]
  exact measurable_const

def freshPeak (μ : Measure E) (p : ℝ) (b : ℕ) (g : (Fin r ⊕ H → E) → ℝ) (x : Fin n → E) :=
  ⨆ q : Fin (n+1), ENNReal.ofReal (D (Fin b) μ p (advance g q x) ^ p)

/-- A may be the event of reaching the block. The cost for each
number r of fresh slots depends only on r, p and the block ratio. -/
theorem reached (A : Set Y) (hr : 0 < r) (hp : 1 ≤ p) (hu : p ≤ 2)
    (hm : Measurable (Function.uncurry G)) (hg : ∀ᵐ y ∂P, Kernel μ p (G y))
    {L : ℕ} (hL : 0 < L) (hn : n ≤ L*b) :
    (∫⁻ z, freshPeak μ p b (G z.1) z.2 ∂((P.restrict A).prod (iid (Fin n) μ))) ≤
    ENNReal.ofReal (stretchCost r L p) *
      ∫⁻ y in A, ENNReal.ofReal (D (Fin b) μ p (G y) ^ p) ∂P := by
  have hf : Measurable (fun z : Y × (Fin n → E) => freshPeak μ p b (G z.1) z.2) := by
    refine Measurable.iSup fun q => ?_
    have hd := D_family μ b p (F := fun z : Y × (Fin n → E) => advance (G z.1) q z.2)
      (advance_family hm q)
    exact (hd.pow_const p).ennreal_ofReal
  rw [lintegral_prod _ hf.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae ((ae_restrict_of_ae hg).mono fun y hy => mixed_D hr hp hu hy hL hn)

end SomeBounds.Decoupling.StoppedBlocks
end
