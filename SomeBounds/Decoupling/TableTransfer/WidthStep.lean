import SomeBounds.Decoupling.TableTransfer.WidthMean

/-!
# The weak test and the individual entries in the one-row moment bound
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {I : Finset D} (J : Finpartition I) {d : D}
variable {p R : ℝ}

lemma weak_bound (hp : 2 ≤ p) (hr : 1 ≤ R) (hd : d ∉ I) :
    priceFactor p 0 J.parts.card * (p^(p/2) * ((P.row d).weak (sectionNorm P z J) h)^p) ≤
    R^p * both P h z I d p := by
  refine le_trans ?_ ((amount_le P h z (fresh J hd) hp).trans (first_le P h z hp hr I d))
  have hp₀ : 0 < p := by linarith
  rw [amountAt,new_size,price_test hp₀,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (apply_nonneg _ _) (weak_le P h z J hd) hp₀.le)
    (mul_nonneg (price_nn hp _) (by positivity))

lemma entry_bound (hp : 2 ≤ p) (hr : 1 ≤ R) (hd : d ∉ I) :
    priceFactor p 0 J.parts.card * (p^p * ∑ i, ∑ c, P.mass d i c *
      (sectionNorm P z J ((P.row (E := ℝ) d).put i c h))^p) ≤
    R^p * both P h z I d p := by
  refine le_trans ?_ (le_mul_of_one_le_left (both_nn P h z hp I d)
    (Real.one_le_rpow hr (by linarith)))
  refine le_trans ?_ (le_add_of_nonneg_left (all_nn P h z hp _))
  rw [mul_left_comm,fixedRow,Fintype.sum_prod_type]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun c _ => ?_
  rw [mul_left_comm,fix_eq P h z J hd]
  exact mul_le_mul_of_nonneg_left (amount_le P h _ J hp) (P.pos d i c)

def unitCost (p R : ℝ) := (1024:ℝ)^p * 3 * R^p

theorem part_step (hp : 2 ≤ p) (hr : 1 ≤ R) (hw : Width P p R)
    (hd : d ∉ I) (hc : (P.row d).centered h) (ho : OneRow (P.row (E := ℝ) d) p 1024) :
    ∑ x, rowLaw P d x * amountAt P ((P.row (E := ℝ) d).sumMap x h) z J p ≤
    unitCost p R * both P h z I d p := by
  have he := mul_le_mul_of_nonneg_left (ho (sectionNorm P z J) h hc)
    (price_nn hp J.parts.card)
  rw [mul_left_comm _ ((1024:ℝ)^p),mul_add (priceFactor p 0 J.parts.card),
    mul_add (priceFactor p 0 J.parts.card)] at he
  refine le_trans ?_ (he.trans ?_)
  · rw [Finset.mul_sum]
    exact le_of_eq (sum_congr rfl fun x _ => mul_left_comm _ _ _)
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mean_bound P h z J hp hr hw hd hc)
      (weak_bound P h z J hp hr hd)) (entry_bound P h z J hp hr hd)) (by positivity : 0 ≤ (1024:ℝ)^p)).trans_eq ?_
  unfold unitCost
  ring

def count (D : Type*) [Fintype D] : ℝ := (terms (univ : Finset D)).card

lemma card_le (I : Finset D) : (Fintype.card (Finpartition I) : ℝ) ≤ count D := by
  unfold count
  norm_cast
  rw [← card_univ]
  exact card_le_card_of_injOn (fun J => (⟨I,J⟩ : Index D))
    (fun _ _ => by simp [terms]) (fun _ _ _ _ h => by simpa using h)

lemma count_ge (D : Type*) [Fintype D] : 1 ≤ count D := by
  let : Nonempty (Finpartition (∅ : Finset D)) := ⟨Finpartition.empty _⟩
  exact le_trans (by exact_mod_cast Fintype.card_pos (α := Finpartition (∅ : Finset D)))
    (card_le (∅ : Finset D))

def stepCost (D : Type*) [Fintype D] (p R : ℝ) := count D * unitCost p R

theorem row_step (hp : 2 ≤ p) (hr : 1 ≤ R) (hw : Width P p R)
    (hd : d ∉ I) (hc : (P.row d).centered h) (ho : OneRow (P.row (E := ℝ) d) p 1024) :
    ∑ x, rowLaw P d x * allAt P ((P.row (E := ℝ) d).sumMap x h) z I p ≤
    stepCost D p R * both P h z I d p := by
  simp only [allAt,Finset.mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (fun K _ => part_step P h z K hp hr hw hd hc ho)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,stepCost,mul_assoc]
  have hr₀ : 0 ≤ R := by linarith
  exact mul_le_mul_of_nonneg_right (card_le I)
    (mul_nonneg (by unfold unitCost; positivity) (both_nn P h z hp _ _))

end SomeBounds.Decoupling.RowWidth
end
