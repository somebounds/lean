import SomeBounds.Decoupling.StoppedGrowth.BlockEndpoints

/-!
# Combine the martingale bound and the sum of changes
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

def cost (p : ℝ) (k : ℕ) :=
  (if p = 1 then 1 else 4 * (factor p + 1)) * iteration 65536 p k

lemma cost_finite (p : ℝ) (k : ℕ) : cost p k ≠ ∞ := by
  refine ENNReal.mul_ne_top ?_ (iteration_finite _ _ _)
  split
  · norm_num
  exact ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,by norm_num⟩)

theorem with_endpoints (hx : Source P μ X) (ht : ReachedBy X T) (hm : Measurable T)
    (hk : 2 ≤ k) (hs : symmetricSlots f) (hf : Kernel μ p f) (hp : 1 < p) (hu : p ≤ 2)
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} (hM : Martingale (ends T X f) ℱ P)
    (hl : ∀ j, MemLp (ends T X f j) (ENNReal.ofReal p) P) :
    (∫⁻ ω, maximal p T X f ω ∂P) ≤ cost p k * terminal P μ p T X f := by
  have hb := all_jumps hx ht hm hs hf hp.le hu
  have he := endpoints_bound hp hu hM (Filter.Eventually.of_forall
    (congrFun (ends_zero T X f hk))) hl (ends_cost μ T X hs hp.le)
  have hv : Measurable (allEndpoints p (ends T X f)) :=
    Measurable.iSup (endpoint_meas p hM)
  apply le_trans (lintegral_mono (maximal_path μ T X hk hs hp.le hu))
  rw [lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ∞),lintegral_add_left hv,
    cost,ite_eq_right hp.ne',mul_assoc,mul_assoc,add_mul,one_mul]
  exact mul_le_mul_right (add_le_add (he.trans (mul_le_mul_right hb _)) hb) _

end SomeBounds.Decoupling.StoppedBlocks
end
