import SomeBounds.Decoupling.StoppedGrowth.BlockParameter
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sum over blocks and induct on the number of old slots

Let A be the starting moment on a reached block and B the moment of
its largest change. The change for h slots uses only starting moments
for fewer slots. These can be eliminated with the backward inequality.
All sums use extended nonnegative numbers.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

def costStep (L : ℕ) (p : ℝ) (h : ℕ) (l : Fin h) :=
  ENNReal.ofReal ((h:ℝ)^p) * ENNReal.ofReal (stretchCost (h-l.val) L p)

def iteration (L : ℕ) (p : ℝ) (h : ℕ) : ℝ≥0∞ :=
  ∑ l : Fin h, costStep L p h l * (8 * (iteration L p l.val + 1))
termination_by h
decreasing_by exact l.isLt

lemma iteration_finite (L : ℕ) (p : ℝ) (h : ℕ) : iteration L p h ≠ ∞ := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    rw [iteration]
    refine ENNReal.sum_ne_top.mpr fun l _ => ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (by norm_num) ?_)
    exact ENNReal.add_ne_top.mpr ⟨ih l.val l.isLt,by norm_num⟩

lemma exchange_blocks {h : ℕ} (c : Fin h → ℝ≥0∞) (A : ℕ → ℕ → ℝ≥0∞) :
    (∑' j, ∑ l : Fin h, c l * A l.val j) =
    ∑ l : Fin h, c l * ∑' j, A l.val j := by
  let f := fun (j : ℕ) (l : Fin h) => c l * A l.val j
  calc
    _ = ∑' j, ∑' l, f j l := tsum_congr fun j => (tsum_fintype (f j)).symm
    _ = ∑' l, ∑' j, f j l := tsum_comm
    _ = _ := by
      rw [tsum_fintype]
      exact sum_congr rfl fun _ _ => ENNReal.tsum_mul_left

theorem combine {k L : ℕ} {p : ℝ} {A B : ℕ → ℕ → ℝ≥0∞} {Z : ℕ → ℝ≥0∞}
    (ha : ∀ h < k, (∑' j, A h j) ≤ 8 * ((∑' j, B h j) + Z h))
    (hb : ∀ h ≤ k, ∀ j, B h j ≤ ∑ l : Fin h, costStep L p h l * A l.val j) :
    (∑' j, B k j) ≤ iteration L p k * ∑ h ∈ range k, Z h := by
  let R := ∑ h ∈ range k, Z h
  have hi (h : ℕ) (hh : h ≤ k) : (∑' j, B h j) ≤ iteration L p h * R := by
    induction h using Nat.strong_induction_on with
    | ind h ih =>
      refine (tsum_le_tsum (hb h hh)).trans ?_
      rw [exchange_blocks,iteration,sum_mul]
      refine sum_le_sum fun l _ => ?_
      have hl := l.isLt.trans_le hh
      have hz : Z l.val ≤ R :=
        single_le_sum (f := Z) (fun _ _ => bot_le) (mem_range.mpr hl)
      have ht := (ha l.val hl).trans (mul_le_mul_right (add_le_add (ih _ l.isLt hl.le) hz) 8)
      rw [mul_assoc,mul_assoc,add_mul,one_mul]
      exact mul_le_mul_right ht _
  exact hi k le_rfl

end SomeBounds.Decoupling.StoppedBlocks
end
