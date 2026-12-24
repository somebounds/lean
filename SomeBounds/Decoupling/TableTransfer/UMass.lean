import SomeBounds.Decoupling.TableTransfer.TInduct
import SomeBounds.Decoupling.TableTransfer.GaussResult

/-!
# Split the square-root mass over two disjoint sets of coordinates
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTransfer
open GaussianMeasure GaussianLipConcen
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth FixedRow

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) (d : D) (x : L → C) {p M : ℝ}

variable (w : D → L × C → ℝ)

lemma expand_one (hd : d ∉ B) :
    pair (restrictPair B z w) (fun u => ∑ a, w d a • h (Function.update u d a)) =
      pair (restrictPair (insert d B) z w) h := by
  have he : Function.update (restrictPair B z w) d (w d) =
      restrictPair (insert d B) z w := by
    funext j
    by_cases hj : j = d <;> simp [hj,restrictPair]
  rw [← he]
  exact replace_weight _ _ _ _ (by
    simp only [restrictPair,hd,↓reduceIte,point]
    rw [sum_eq_single (z d)]
    · simp
    · intro a _ ha
      simp [ha]
    · simp)

lemma expand_two (hf : Disjoint F B) :
    pair (restrictPair B z w) (fun u => pair (restrictPair F u w) h) =
      pair (restrictPair (F ∪ B) z w) h := by
  induction F using Finset.induction_on generalizing h with
  | empty =>
    have ht (u : D → L × C) : pair (restrictPair ∅ u w) h = h u := by
      rw [show restrictPair ∅ u w = (fun j => point (u j)) from
        funext fun _ => by simp [restrictPair]]
      exact start u h
    simp only [ht,empty_union]
  | @insert j F hj ih =>
    obtain ⟨hb,hh⟩ := disjoint_insert_left.mp hf
    have hn : j ∉ F ∪ B := by simp [hj,hb]
    simp_rw [← expand_one h _ j w hj]
    rw [ih _ hh,expand_one _ _ _ _ hn,insert_union]

def mass (B : Finset D) (u : D → L × C) := ∏ j, fillMass P z B j (u j)

def rootMass (j : D) (a : L × C) := √(branch P j a)

lemma root_pair (B : Finset D) :
    pair (restrictPair B z (rootMass P)) h = ∑ u, √(mass P z B u) * h u := by
  unfold pair mass
  refine sum_congr rfl fun u _ => ?_
  have hn (j : D) (_ : j ∈ univ) : 0 ≤ fillMass P z B j (u j) := by
    unfold fillMass
    split
    · exact P.pos _ _ _
    unfold point
    split <;> norm_num
  rw [Real.sqrt_prod _ hn,smul_eq_mul]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ B
  · simp [restrictPair,rootMass,fillMass,hj]
  simp [restrictPair,fillMass,hj,point,apply_ite Real.sqrt]

omit [Fintype D] [Fintype L] in
lemma root_weight (y : Choices F L C) :
    (∏ j : F, rootMass P j.val (y j)) = √(weight P F y) := by
  unfold BlockTests.weight
  rw [Real.sqrt_prod _ (fun (j : F) _ => P.pos j (y j).1 (y j).2)]
  rfl

theorem split_sum (hf : F ⊆ I) :
    (∑ u, √(mass P z I u) * h u) =
      ∑ u, √(mass P z (I \ F) u) *
        ∑ y, √(weight P F y) * h (join F (fixedPart u F,y)) := by
  have he := expand_two h z (rootMass P) (show Disjoint F (I \ F) from
    disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset hf,root_pair,root_pair] at he
  rw [← he]
  simp_rw [restricted,root_weight]

end SomeBounds.Decoupling.TableTransfer
end
