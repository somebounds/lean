import SomeBounds.Decoupling.StoppedGrowth.BlockMix
import SomeBounds.Decoupling.StoppedGrowth.BlockParameter

/-!
# The fresh part of a partially summed kernel

Take r new observations from one fresh sample and keep the slots H
free. The maximum is outside the average over the independent rows
for H, as required by the backward estimate.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {r n : ℕ} {H E : Type*} [Fintype H] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (Fin r ⊕ H → E) → ℝ}

def advance (g : (Fin r ⊕ H → E) → ℝ) (q : Fin (n+1)) (x : Fin n → E) (z : H → E) :=
  fresh (fixRows g z) q x

omit [MeasurableSpace E] in
lemma advance_eq {B : Type*} [Fintype B] (g : (Fin r ⊕ H → E) → ℝ)
    (q : Fin (n+1)) (x : Fin n → E) (y : H → B → E) :
    box B (advance g q x) y = fresh (frozen g y) q x := by
  unfold box advance fresh
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : initial i q
  · simp only [ite_eq_left hi]
    rfl
  simp only [ite_eq_right hi,sum_const_zero]

theorem mixed_fresh (hr : 0 < r) (hp : 1 ≤ p) (hu : p ≤ 2) (hg : Kernel μ p g)
    {b L : ℕ} (hL : 0 < L) (hn : n ≤ L*b) :
    (∫⁻ x, ⨆ q : Fin (n+1), ∫⁻ y, ENNReal.ofReal (|box (Fin b) (advance g q x) y|^p)
      ∂iid H (iid (Fin b) μ) ∂iid (Fin n) μ) ≤
    ENNReal.ofReal (stretchCost r L p) *
      ENNReal.ofReal (moment (iid (Fin b) μ) p (box (Fin b) g)) := by
  have ht := condition_fresh n hr hp hu (F := frozen g)
    (measurable_frozen (Fin b) hg.meas) (hg.freeze (Fin b) hp) hL hn
  simp only [advance_eq]
  rwa [hg.merge (Fin b) hp] at ht

/-- For each fixed collection of old observations this is the bound
for a single number of fresh slots, with L times as many fresh
observations as are available in each independent row. -/
theorem mixed_D (hr : 0 < r) (hp : 1 ≤ p) (hu : p ≤ 2) (hg : Kernel μ p g)
    {b L : ℕ} (hL : 0 < L) (hn : n ≤ L*b) :
    (∫⁻ x, ⨆ q : Fin (n+1), ENNReal.ofReal (D (Fin b) μ p (advance g q x) ^ p)
      ∂iid (Fin n) μ) ≤ ENNReal.ofReal (stretchCost r L p) *
        ENNReal.ofReal (D (Fin b) μ p g ^ p) := by
  simp only [power_D _ _ _ hp]
  refine le_trans ?_ (mixed_fresh hr hp hu hg hL hn)
  refine lintegral_mono fun x => iSup_mono fun q => ?_
  let f := fun y => |box (Fin b) (advance g q x) y|^p
  let P := iid H (iid (Fin b) μ)
  change ENNReal.ofReal (∫ y, f y ∂P) ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂P
  by_cases hi : Integrable f P
  · exact (ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun y => show 0 ≤ f y by unfold f; positivity)).le
  rw [integral_undef hi,ENNReal.ofReal_zero]
  exact bot_le

end SomeBounds.Decoupling.StoppedBlocks
end
