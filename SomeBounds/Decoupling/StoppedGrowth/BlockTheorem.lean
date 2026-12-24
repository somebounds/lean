import SomeBounds.Decoupling.StoppedGrowth.BlockMartingale
import SomeBounds.Decoupling.StoppedGrowth.BlockStopped

/-!
# The stopped maximal inequality for a symmetric canonical sum

The right hand side evaluates every partially summed kernel at the
original stopping time. The constant depends only on p and the order.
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

variable [IsProbabilityMeasure P]

theorem stopped_maximal (hx : Source P μ X)
    (ht : IsStoppingTime (StoppedU.past hx.obs) (fun ω => (T ω : WithTop ℕ)))
    (hk : 2 ≤ k) (hs : symmetricSlots f) (hf : Kernel μ p f) (hp : 1 ≤ p) (hu : p ≤ 2) :
    (∫⁻ ω, maximal p T X f ω ∂P) ≤ cost p k * terminal P μ p T X f := by
  rcases hp.eq_or_lt with rfl|h
  · rw [cost,ite_eq_left rfl,one_mul]
    exact maximal_one hx (hx.reached ht) (measurable_stop ht) hk hs hf
  exact with_endpoints hx (hx.reached ht) (measurable_stop ht) hk hs hf h hu
    (at_endpoints ht (hx.martingale hf h.le hs)) (endpoints_lp ht (hx.stat_lp hf))

lemma maximal_meas (hx : Source P μ X)
    (ht : IsStoppingTime (StoppedU.past hx.obs) (fun ω => (T ω : WithTop ℕ)))
    (hs : symmetricSlots f) (hf : Kernel μ p f) (hp : 1 ≤ p) :
    Measurable (maximal p T X f) := by
  have h := stopped_martingale ht (hx.martingale hf hp hs)
  refine Measurable.iSup fun s => ?_
  have hm := ((h.stronglyMeasurable s).mono ((StoppedU.past hx.obs).le s)).measurable
  exact ((continuous_abs.measurable.comp hm).pow_const p).ennreal_ofReal

end SomeBounds.Decoupling.StoppedBlocks
end
