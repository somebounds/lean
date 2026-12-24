import SomeBounds.Decoupling.TableTransfer.WidthNorm

/-!
# The only first moment needed from one random row
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {I : Finset D} (J : Finpartition I) {d : D}

def amountAt (p : ℝ) := priceFactor p 0 J.parts.card * (sectionNorm P z J h) ^ p

def allAt (I : Finset D) (p : ℝ) := ∑ K : Finpartition I, amountAt P h z K p

def fixedRow (I : Finset D) (d : D) (p : ℝ) :=
  ∑ a : L × C, branch P d a * allAt P h (Function.update z d a) I p

def both (I : Finset D) (d : D) (p : ℝ) :=
  allAt P h z (insert d I) p + p^p * fixedRow P h z I d p

/-- The product measure and the set of labels are unchanged. Only row d is random.
The test vectors for the blocks of I are chosen after seeing that row. -/
def Width (P : Marginals D L C) (p R : ℝ) : Prop :=
  ∀ (I : Finset D) (J : Finpartition I), 2 ≤ J.parts.card →
    ∀ d, d ∉ I → ∀ g : ArraySpace D L C ℝ, (P.row d).centered g → ∀ z,
    priceFactor p 0 J.parts.card * ((P.row d).mean (sectionNorm P z J) g)^p ≤
    R^p * both P g z I d p

variable {p R : ℝ}

lemma price_nn (hp : 2 ≤ p) (k : ℕ) : 0 ≤ priceFactor p 0 k := by
  have hp₀ : 0 < p := by linarith
  unfold priceFactor
  positivity

lemma amount_nn (hp : 2 ≤ p) : 0 ≤ amountAt P h z J p :=
  mul_nonneg (price_nn hp _) (Real.rpow_nonneg (apply_nonneg _ _) _)

lemma all_nn (hp : 2 ≤ p) (I : Finset D) : 0 ≤ allAt P h z I p :=
  sum_nonneg fun K _ => amount_nn P h z K hp

lemma amount_le (hp : 2 ≤ p) : amountAt P h z J p ≤ allAt P h z I p :=
  single_le_sum (fun K _ => amount_nn P h z K hp) (mem_univ J)

lemma fixed_nn (hp : 2 ≤ p) (I : Finset D) (d : D) : 0 ≤ p^p * fixedRow P h z I d p :=
  mul_nonneg (Real.rpow_nonneg (by linarith) _) (sum_nonneg fun _ _ =>
    mul_nonneg (P.pos _ _ _) (all_nn P h _ hp _))

lemma both_nn (hp : 2 ≤ p) (I : Finset D) (d : D) : 0 ≤ both P h z I d p :=
  add_nonneg (all_nn P h z hp _) (fixed_nn P h z hp _ _)

lemma first_le (hp : 2 ≤ p) (hr : 1 ≤ R) (I : Finset D) (d : D) :
    allAt P h z (insert d I) p ≤ R^p * both P h z I d p :=
  (le_add_of_nonneg_right (fixed_nn P h z hp I d)).trans
    (le_mul_of_one_le_left (both_nn P h z hp _ _) (Real.one_le_rpow hr (by linarith)))

lemma root_bound (hd : d ∉ I) (hc : (P.row d).centered h) :
    (P.row d).mean (sectionNorm P z J) h ≤ √(square P h z (insert d I)) := by
  have ht : ∑ x, rowLaw P d x = 1 := by
    simp only [rowLaw,← Fintype.prod_sum,P.total,prod_const_one]
  rw [← average_square P h z hc hd]
  refine le_trans ?_ (average_root _ _ (fun x => (P.row (E := ℝ) d).law_nn x)
    ht (fun _ => square_nn _ _ _ _))
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ((P.row (E := ℝ) d).law_nn x)
  rw [square_energy]
  exact operator_le P J _

theorem mean_bound (hp : 2 ≤ p) (hr : 1 ≤ R) (hw : Width P p R)
    (hd : d ∉ I) (hc : (P.row d).centered h) :
    priceFactor p 0 J.parts.card * ((P.row d).mean (sectionNorm P z J) h)^p ≤
    R^p * both P h z I d p := by
  by_cases hj : 2 ≤ J.parts.card
  · exact hw I J hj d hd h hc z
  have hi : insert d I ≠ ⊥ := by simp
  let K := Finpartition.indiscrete hi
  have hk : K.parts.card = 1 := by simp [K]
  have he : sectionNorm P z K h = √(square P h z (insert d I)) := by
    rw [norm_eq,sliceNorm,single_norm _ _ rfl,square_energy]
  refine le_trans ?_ ((amount_le P h z K hp).trans (first_le P h z hp hr I d))
  unfold amountAt
  rw [hk,he]
  have hp₀ : 1 ≤ p := by linarith
  refine mul_le_mul ?_ (Real.rpow_le_rpow (apply_nonneg _ _) (root_bound P h z J hd hc)
    (by linarith)) (Real.rpow_nonneg (apply_nonneg _ _) _) (price_nn hp _)
  have hj' : J.parts.card ≤ 1 := by omega
  exact Real.rpow_le_rpow (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hp₀ (by gcongr)) (by linarith)

end SomeBounds.Decoupling.RowWidth
end
