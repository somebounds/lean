import SomeBounds.Decoupling.TableTransfer.ProjCoeffs

/-!
# Two bounds on every residual vector, before drawing the row
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) {d : D}

variable {b p : ℝ}

lemma res_total (hp : 2 ≤ p) (hd : d ∉ I) (hf : F ⊆ I) (f : BlockTests.unit P J)
    (hu : ∀ K : Finpartition (insert d I), costOf K p * sectionNorm P z K h ≤ b) :
    (∑ i, ∑ c, P.mass d i c * energy (residual P h z J (I \ F) p f d i c)) ≤ b^2 := by
  let B := I \ F
  have hn : d ∉ B := fun hx => hd (mem_sdiff.mp hx).1
  have he : F ∪ insert d B = insert d I := by
    rw [union_insert,show F ∪ B = I from union_sdiff_of_subset hf]
  have hk : Disjoint F (insert d B) := disjoint_left.mpr (by
    intro i hi h
    rcases mem_insert.mp h with h|h
    · subst i
      exact hd (hf hi)
    exact (mem_sdiff.mp h).2 hi)
  have hl := measured P h z J hp (show insert d B ≠ ∅ by simp) hk f
    (by rw [he]; exact hu)
  have hnn := square_nn P (project P h J f.val) z (insert d B)
  have hg := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (cost_nn J hp)) (Real.sqrt_nonneg _)) hl 2
  rw [mul_pow,Real.sq_sqrt hnn,← add_square P _ z hn,Finset.mul_sum] at hg
  refine le_trans ?_ hg
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun c _ => by rw [residual_sq,mul_left_comm]; exact le_rfl

lemma res_entry (hp : 2 ≤ p) (hf : F ⊆ I) (f : BlockTests.unit P J)
    (hu : ∀ (K : Finpartition I) (a : L × C),
      p * (costOf K p * sectionNorm P (Function.update z d a) K h) ≤ b)
    (i : L) (c : C) :
    energy (residual P h z J (I \ F) p f d i c) ≤ (b / √p)^2 := by
  have hl := pointwise P h (Function.update z d (i,c)) J hp
    (show Disjoint F (I \ F) from disjoint_sdiff_self_right) f
    (by rw [union_sdiff_of_subset hf]; exact fun K => hu K _)
  have hg := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (cost_nn J hp)) (Real.sqrt_nonneg _)) hl 2
  rw [mul_pow,Real.sq_sqrt (square_nn _ _ _ _)] at hg
  rw [residual_sq]
  exact hg

abbrev Test (I : Finset D) := Σ F : {F : Finset D // F ⊆ I},
  Σ J : Finpartition F.val, BlockTests.unit P J

def coords (I : Finset D) (p : ℝ) (d : D) (i : L) (c : C) (a : Test P I) :=
  residual P h z a.2.1 (I \ a.1.val) p a.2.2 d i c

lemma population (hp : 2 ≤ p) (hd : d ∉ I)
    (hu : ∀ K : Finpartition (insert d I), costOf K p * sectionNorm P z K h ≤ b)
    (a : Test P I) :
    (∑ i, ∑ c, P.mass d i c * energy (coords P h z I p d i c a)) ≤ b^2 :=
  res_total P h z a.2.1 hp hd a.1.property a.2.2 hu

lemma radius (hp : 2 ≤ p)
    (hu : ∀ (K : Finpartition I) (a : L × C),
      p * (costOf K p * sectionNorm P (Function.update z d a) K h) ≤ b)
    (i : L) (c : C) (a : Test P I) :
    energy (coords P h z I p d i c a) ≤ (b / √p)^2 :=
  res_entry P h z a.2.1 hp a.1.property a.2.2 hu i c

end SomeBounds.Decoupling.FixedRow
end
