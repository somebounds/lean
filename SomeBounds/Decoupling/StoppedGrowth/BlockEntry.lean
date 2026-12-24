import SomeBounds.Decoupling.StoppedGrowth.BlockRead
import SomeBounds.Decoupling.StoppedGrowth.BlockCombine

/-!
# The one-block inequality on the original sequence

Apply the product-law estimate on the event of reaching the block,
then express the right side on the original probability space.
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

omit [IsProbabilityMeasure μ] in
lemma Source.partial_meas (hx : Source P μ X) (hg : Kernel μ p g) (t : ℕ) :
    Measurable (Function.uncurry (partialAt X g t)) :=
  (old_family hg.meas (Fin.last t)).comp
    (((hx.sample_law t).measurable.comp measurable_fst).prodMk measurable_snd)

lemma Source.partial_kernel (hx : Source P μ X) (hg : Kernel μ p g) (hp : 1 ≤ p) (t : ℕ) :
    ∀ᵐ ω ∂P, Kernel μ p (partialAt X g t ω) :=
  (hx.sample_law t).quasiMeasurePreserving.ae (hg.partial_sum hp (Fin.last t))

lemma Source.old_integral (hx : Source P μ X) (hg : Kernel μ p g)
    {A : Set (Fin b → E)} (ha : MeasurableSet A) (he : ∀ ω, b ≤ T ω ↔ sample X b ω ∈ A)
    (l : Fin h) :
    (∫⁻ x in A, ENNReal.ofReal (D (Fin b) μ p (older g l x) ^ p) ∂iid (Fin b) μ) =
    ∫⁻ ω, if b ≤ T ω then ENNReal.ofReal (D (Fin b) μ p (older g l (sample X b ω)) ^ p)
          else 0 ∂P := by
  let v := fun x => ENNReal.ofReal (D (Fin b) μ p (older (b := b) g l x) ^ p)
  have hv : Measurable v := ((D_family μ b p (older_measurable b l hg)).pow_const p).ennreal_ofReal
  rw [← lintegral_indicator ha,← (hx.sample_law b).lintegral_comp (hv.indicator ha)]
  exact lintegral_congr fun ω => by simp [Set.indicator,v,he]

theorem Source.one_block (hx : Source P μ X) (ht : ReachedBy X T)
    (hh : 0 < h) (hp : 1 ≤ p) (hu : p ≤ 2) (hg : Kernel μ p g)
    {L : ℕ} (hL : 0 < L) (hn : n ≤ L*b) :
    (∫⁻ ω, if b ≤ T ω then blockValue X μ p g b n ω else 0 ∂P) ≤
    ∑ l : Fin h, costStep L p h l *
      ∫⁻ ω, if b ≤ T ω then ENNReal.ofReal (D (Fin b) μ p (older g l (sample X b ω)) ^ p)
          else 0 ∂P := by
  obtain ⟨A,ha,he⟩ := ht b
  have hi := hx.restricted ha he (osc_measurable b n hg)
  have hm := full_oscillation A hh hp hu hg hL hn
  refine le_trans ?_ (hi.le.trans (hm.trans_eq ?_))
  · refine lintegral_mono fun ω => ?_
    split
    · exact prefix_bound X b n ω
    exact le_rfl
  rw [mul_sum]
  exact sum_congr rfl fun l _ => by rw [costStep,mul_assoc,hx.old_integral hg ha he l]

end SomeBounds.Decoupling.StoppedBlocks
end
