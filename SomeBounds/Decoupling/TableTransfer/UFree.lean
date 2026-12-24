import SomeBounds.Decoupling.TableTransfer.UMass
import SomeBounds.Decoupling.TableTransfer.UPad

/-!
# The free block reads the label and all untested coordinates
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

omit [Fintype L] in
lemma outside {u : D → L × C} (hm : mass P z B u ≠ 0)
    {j : D} (hj : j ∉ B) : u j = z j := by
  by_contra he
  exact hm (prod_eq_zero (mem_univ j) (by simp [fillMass,hj,point,he]))

lemma free_code (i : L)
    {u : D → L × C} (hm : mass P (Function.update z d (i,x i)) (I \ F) u ≠ 0)
    (y : Choices F L C) (hi : d ∉ I) :
    code z d x (insert d (I \ F)) (i,join F (fixedPart u F,y)) = encode (i,u) := by
  have hu : u d = (i,x i) := by
    simpa using outside P _ hm (show d ∉ I \ F from fun h => hi (mem_sdiff.mp h).1)
  have he : padded z (insert d (I \ F))
      (Function.update (join F (fixedPart u F,y)) d (i,x i)) = u := by
    funext j
    by_cases hj : j = d
    · simp [hj,padded,hu]
    by_cases hb : j ∈ I \ F
    · have hn := (mem_sdiff.mp hb).2
      simp [padded,hj,hb,join,hn,fixedPart]
    have he := outside P _ hm hb
    simpa [padded,hj,hb] using he.symm
  simp only [code,he,hu]

def coefficients (I : Finset D) (t : Axis D L C) :=
  √(mass P (Function.update z d (t.1,x t.1)) I t.2) * h t.2

end SomeBounds.Decoupling.TableTransfer
end
