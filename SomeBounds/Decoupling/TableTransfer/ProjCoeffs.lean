import SomeBounds.Decoupling.TableTransfer.ProjPrice
import SomeBounds.Decoupling.TableTransfer.RadSquares

/-!
# Coordinate vectors for the residual tests
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) {d : D}

omit [Fintype D] [Fintype L] in
lemma fill_update (hd : d ∉ B) (a : L × C) :
    Function.update (fillMass P z B) d (point a) = fillMass P (Function.update z d a) B := by
  funext i
  by_cases hi : i = d <;> simp [fillMass,hi,hd]

lemma freeze (hd : d ∉ B) (a : L × C) :
    square P h (Function.update z d a) B =
      pair (fillMass P z B) (fun u => h (Function.update u d a)^2) := by
  have he := replace_weight (fillMass P z B) d (point a)
    (fun u => h u ^ 2) (fresh_total P z hd)
  rw [fill_update P z hd] at he
  simp only [point,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',mem_univ,ite_true] at he
  exact he.symm

lemma add_square (hd : d ∉ B) :
    (∑ i, ∑ c, P.mass d i c * square P h (Function.update z d (i,c)) B) =
      square P h z (insert d B) := by
  rw [square,← add_coord _ _ _ hd]
  simp only [freeze P h z hd,integrateAt,pair,smul_eq_mul,Fintype.sum_prod_type,
    branch,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (D → L × C)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun c _ => by ring

def residual (B : Finset D) (p : ℝ) (f : BlockTests.unit P J) (d : D)
    (i : L) (c : C) (u : D → L × C) :=
  cost J p * √(∏ j, fillMass P (Function.update z d (i,c)) B j (u j)) *
    project P h J f.val u

lemma residual_sq (B : Finset D) (p : ℝ) (f : BlockTests.unit P J)
    (d : D) (i : L) (c : C) :
    energy (residual P h z J B p f d i c) =
      cost J p ^ 2 * square P (project P h J f.val) (Function.update z d (i,c)) B := by
  have hn (u : D → L × C) :
      0 ≤ ∏ j, fillMass P (Function.update z d (i,c)) B j (u j) := by
    refine prod_nonneg fun j _ => ?_
    unfold fillMass
    split
    · exact P.pos _ _ _
    unfold point
    split <;> norm_num
  simp only [energy,residual,mul_pow,Real.sq_sqrt (hn _),square,pair,smul_eq_mul,
    mul_assoc,Finset.mul_sum]

end SomeBounds.Decoupling.FixedRow
end
