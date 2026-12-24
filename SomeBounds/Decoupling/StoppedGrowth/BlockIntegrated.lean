import SomeBounds.Decoupling.StoppedGrowth.BlockActive
import SomeBounds.Decoupling.StoppedGrowth.BlockReached

/-!
# Integrate the backward inequality

The endpoint and oscillation on each block are measurable. Nonnegative
integration interchanges expectation and the sum over all reached
blocks, even when their number has infinite mean.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {J E Ω : Type*} [Fintype J] [MeasurableSpace E] [MeasurableSpace Ω]
  {μ : Measure E} [IsProbabilityMeasure μ] {P : Measure Ω} {p : ℝ}
  {F : ℕ → Ω → (J → E) → ℝ} {T : Ω → ℕ} {b : ℕ → ℕ}

def startValue (b : ℕ → ℕ) (μ : Measure E) (p : ℝ) (T : Ω → ℕ)
    (F : ℕ → Ω → (J → E) → ℝ) (j : ℕ) (ω : Ω) :=
  active b (T ω) (fun i => D (Fin (b i)) μ p (F (b i) ω) ^ p) j

def changeValue (b : ℕ → ℕ) (μ : Measure E) (p : ℝ) (T : Ω → ℕ)
    (F : ℕ → Ω → (J → E) → ℝ) (j : ℕ) (ω : Ω) :=
  active b (T ω) (fun i => oscillation μ p (fun s => F s ω) (b i) (b (i+1)) ^ p) j

def lastValue (μ : Measure E) (p : ℝ) (T : Ω → ℕ)
    (F : ℕ → Ω → (J → E) → ℝ) (ω : Ω) :=
  ENNReal.ofReal (D (Fin (T ω)) μ p (F (T ω) ω) ^ p)

lemma start_meas (b : ℕ → ℕ) (μ : Measure E) [IsProbabilityMeasure μ] (p : ℝ)
    (hm : ∀ s, Measurable (Function.uncurry (F s))) (ht : Measurable T) (j : ℕ) :
    Measurable (startValue b μ p T F j) :=
  Measurable.ite (measurableSet_le measurable_const ht)
    ((D_family μ _ p (hm (b j))).pow_const p).ennreal_ofReal measurable_const

lemma change_meas (b : ℕ → ℕ) (μ : Measure E) [IsProbabilityMeasure μ] (p : ℝ)
    (hm : ∀ s, Measurable (Function.uncurry (F s))) (ht : Measurable T) (j : ℕ) :
    Measurable (changeValue b μ p T F j) := by
  have he : Measurable (fun ω => oscillation μ p (fun s => F s ω) (b j) (b (j+1))) := by
    let X := fun s ω => D (Fin (b j)) μ p (F (b j) ω - F s ω)
    have hx (s) : Measurable (X s) :=
      D_family μ (b j) p (F := fun ω => F (b j) ω - F s ω) ((hm (b j)).sub (hm s))
    have ha := insert_nonempty (b j) (Icc (b j) (b (j+1)))
    have he : (fun ω => oscillation μ p (fun s => F s ω) (b j) (b (j+1))) =
        (insert (b j) (Icc (b j) (b (j+1)))).sup' ha X := by
      funext ω
      exact (Finset.sup'_apply ha X ω).symm
    rw [he]
    exact Finset.measurable_sup' ha fun s _ => hx s
  exact Measurable.ite (measurableSet_le measurable_const ht)
    (he.pow_const p).ennreal_ofReal measurable_const

theorem integrated_backward [Nonempty J] (hm : ∀ s, Measurable (Function.uncurry (F s)))
    (hf : ∀ s, ∀ᵐ ω ∂P, Kernel μ p (F s ω))
    (ht : Measurable T) (hp : 1 ≤ p) (hu : p ≤ 2)
    (hb : StrictMono b) (hs : ∀ j, 65536 * b j ≤ b (j+1)) :
    (∑' j, ∫⁻ ω, startValue b μ p T F j ω ∂P) ≤
    8 * ((∑' j, ∫⁻ ω, changeValue b μ p T F j ω ∂P) +
      ∫⁻ ω, lastValue μ p T F ω ∂P) := by
  have ha (j) := start_meas b μ p hm ht j
  have hd (j) := change_meas b μ p hm ht j
  have he : Measurable (fun ω => ∑' j, changeValue b μ p T F j ω) := by
    simp only [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_fun_sum s fun j _ => hd j
  rw [← lintegral_tsum (fun j => (ha j).aemeasurable),
      ← lintegral_tsum (fun j => (hd j).aemeasurable),
      ← lintegral_add_left he,← lintegral_const_mul' _ _ (by norm_num : (8:ℝ≥0∞) ≠ ∞)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_all_iff.mpr hf] with ω hω
  exact active_backward (F := fun s => F s ω) hω hp hu hb hs (T ω)

end SomeBounds.Decoupling.StoppedBlocks
end
