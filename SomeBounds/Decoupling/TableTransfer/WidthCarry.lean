import SomeBounds.Decoupling.TableTransfer.WidthStep

/-!
# Carrying the fixed entries as a product sum
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {I : Finset D} {d : D}
variable (F : Finset D) {p R : ℝ}

def carry (I : Finset D) (p : ℝ) :=
  (p^p)^F.card * pair (fillMass P z F) (fun y => allAt P h y I p)

lemma swap (I : Finset D) (d : D) (p : ℝ) :
    (∑ x, rowLaw P d x * carry P ((P.row (E := ℝ) d).sumMap x h) z F I p) =
    (p^p)^F.card * pair (fillMass P z F) (fun y =>
      ∑ x, rowLaw P d x * allAt P ((P.row (E := ℝ) d).sumMap x h) y I p) := by
  simp only [carry,pair,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

lemma fixed_sum (hf : d ∉ F) (I : Finset D) (p : ℝ) :
    pair (fillMass P z F) (fun y => fixedRow P h y I d p) =
    pair (fillMass P z (insert d F)) (fun y => allAt P h y I p) := by
  have he := replace_weight (fillMass P z F) d (branch P d)
    (fun y => allAt P h y I p) (fresh_total P z hf)
  rw [fresh_mass] at he
  exact he

lemma move_both (hf : d ∉ F) (I : Finset D) (p a : ℝ) :
    (p^p)^F.card * pair (fillMass P z F) (fun y => a * both P h y I d p) =
    a * (carry P h z F (insert d I) p + carry P h z (insert d F) I p) := by
  rw [carry,carry,card_insert_of_notMem hf,pow_succ,← fixed_sum P h z F hf I p]
  simp only [pair,both,smul_eq_mul,mul_add,sum_add_distrib,Finset.mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring)
    (sum_congr rfl fun _ _ => by ring)

lemma pair_le (f g : ArraySpace D L C ℝ) (hb : ∀ y, f y ≤ g y) :
    pair (fillMass P z F) f ≤ pair (fillMass P z F) g := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x) (prod_nonneg fun j _ => ?_)
  by_cases hj : j ∈ F
  · simp only [fillMass,hj,↓reduceIte]
    exact P.pos j _ _
  simp only [fillMass,hj,↓reduceIte,point]
  split <;> norm_num

theorem carry_step (hp : 2 ≤ p) (hr : 1 ≤ R) (hw : Width P p R) (hf : d ∉ F)
    (hd : d ∉ I) (hc : (P.row d).centered h) (ho : OneRow (P.row (E := ℝ) d) p 1024) :
    ∑ x, rowLaw P d x * carry P ((P.row (E := ℝ) d).sumMap x h) z F I p ≤
    stepCost D p R * (carry P h z F (insert d I) p + carry P h z (insert d F) I p) := by
  rw [swap,← move_both P h z F hf I p]
  exact mul_le_mul_of_nonneg_left
    (pair_le P z F _ _ fun y => row_step P h y hp hr hw hd hc ho) (by positivity)

lemma prices (hp : 2 ≤ p) (k r : ℕ) :
    (p^p)^k * priceFactor p 0 r = priceFactor p k r := by
  induction k with
  | zero => rw [pow_zero,one_mul]
  | succ k ih => rw [pow_succ,mul_right_comm,ih,price_fixed (by linarith)]

lemma finish_cost (hp : 2 ≤ p) (I : Finset D) :
    carry P h z (univ \ I) I p = ∑ J : Finpartition I, summedTerm P h p ⟨I,J⟩ := by
  have hw : fillMass P z (univ \ I) = keep P I z := by
    funext j
    by_cases hj : j ∈ I <;> simp [fillMass,keep,hj]
  rw [carry,hw,sum_kept]
  simp only [allAt,amountAt,norm_eq,read_back,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [sectionSum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm]
  apply congrArg (outerWeight P I x * ·)
  rw [← mul_assoc,prices hp,sectionCost,priceFactor,
    Real.mul_rpow (by positivity) (slice_nn P J h x)]

theorem finish_le (hp : 2 ≤ p) (I : Finset D) :
    carry P h z (univ \ I) I p ≤ budget P h p :=
  (finish_cost P h z hp I).trans_le (one_subset P h hp I)

end SomeBounds.Decoupling.RowWidth
end
