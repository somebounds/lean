import SomeBounds.Decoupling.TableTransfer.ProjNorm

/-!
# Pricing the residual block, including the case of no residual coordinates
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) {d : D}

def cost (J : Finpartition F) (p : ℝ) := √p * costOf J p

variable {p b : ℝ}

omit [Fintype D] in
lemma plus_cost (hp : 2 ≤ p) (hb : B ≠ ∅) (hf : Disjoint F B) :
    costOf (plus J hb hf) p = cost J p := by
  rw [cost,costOf,costOf,plus_size,Real.sqrt_eq_rpow,
    ← Real.rpow_add (by linarith : 0 < p)]
  push_cast
  congr 1
  ring

lemma measured (hp : 2 ≤ p) (hb : B ≠ ∅) (hf : Disjoint F B) (f : BlockTests.unit P J)
    (hu : ∀ K : Finpartition (F ∪ B), costOf K p * sectionNorm P z K h ≤ b) :
    cost J p * √(square P (project P h J f.val) z B) ≤ b := by
  have hm := hu (plus J hb hf)
  rw [plus_cost J hp hb hf] at hm
  exact (mul_le_mul_of_nonneg_left (project_norm P h z J hb hf f)
    (mul_nonneg (Real.sqrt_nonneg _) (cost_nn J hp))).trans hm

lemma pointwise (hp : 2 ≤ p) (hf : Disjoint F B) (f : BlockTests.unit P J)
    (hu : ∀ K : Finpartition (F ∪ B), p * (costOf K p * sectionNorm P z K h) ≤ b) :
    cost J p * √(square P (project P h J f.val) z B) ≤ b / √p := by
  have hp' : 0 < p := by linarith
  have hs : 0 < √p := Real.sqrt_pos.mpr hp'
  apply (le_div_iff₀ hs).mpr
  rcases eq_or_ne B ∅ with he|he
  · subst B
    rw [union_empty] at hu
    refine le_trans ?_ (hu J)
    rw [cost,mul_comm _ (√p),← mul_assoc,← mul_assoc,← sq,Real.sq_sqrt hp'.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (no_residual P h z J f) (cost_nn J hp)) hp'.le
  have hm := hu (plus J he hf)
  rw [plus_cost J hp he hf] at hm
  rw [mul_comm _ (√p)]
  refine le_trans ?_ hm
  exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨hp'.le, by nlinarith⟩)
    (mul_le_mul_of_nonneg_left (project_norm P h z J he hf f)
      (mul_nonneg hs.le (cost_nn J hp)))
    (mul_nonneg (mul_nonneg hs.le (cost_nn J hp)) (Real.sqrt_nonneg _)) hp'.le

end SomeBounds.Decoupling.FixedRow
end
