import SomeBounds.Decoupling.TableTransfer.CutTotal
import SomeBounds.Decoupling.TableTransfer.CutBits
import SomeBounds.Decoupling.TableTransfer.CutEmpty

/-!
# One or no input block by a second moment
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B : Finset D} (J : Finpartition F) {d : D}

variable (I : Finset D) (d : D) (x : L → C)

lemma cut_root (hf : F ⊆ I) :
    bitMean (cutNorm P h z J I d x) ≤ frobenius P h z I d x := by
  refine le_trans ?_ ((bit_hilbert (BlockTests.weight P F) (BlockTests.weight_nn P F)
    (coeff P h z I d x F)).trans_eq (coeff_total P h z I d x hf))
  unfold bitMean
  refine expect_le_expect fun ζ _ => ?_
  exact operator_le P J (cut P h z I d x F ζ)

variable {p K : ℝ}

omit [Fintype D] in
lemma few_cost (hp : 2 ≤ p) (hl : J.parts.card ≤ 1) : costOf J p ≤ √p := by
  rw [costOf,Real.sqrt_eq_rpow]
  have ht : (J.parts.card : ℝ) ≤ 1 := by exact_mod_cast hl
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

lemma cut_small (hp : 2 ≤ p) (hk : 1 ≤ K) (hf : F ⊆ I) (hl : J.parts.card ≤ 1) :
    costOf J p * bitMean (cutNorm P h z J I d x) ≤ K * scale P h z I p d x (alone P I) := by
  rw [alone_scale P h z I d x hp]
  have hn : 0 ≤ frobenius P h z I d x := Real.sqrt_nonneg _
  exact (mul_le_mul_of_nonneg_left (cut_root P h z J I d x hf) (cost_nn J hp)).trans
    ((mul_le_mul_of_nonneg_right (few_cost J hp hl) hn).trans
      (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) hn) hk))

end SomeBounds.Decoupling.FixedRow
end
