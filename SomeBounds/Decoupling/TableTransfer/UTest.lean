import SomeBounds.Decoupling.TableTransfer.UEmbed
import SomeBounds.Decoupling.TableTransfer.UPad

/-!
# Match the original block tests and the Euclidean inputs in both directions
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

abbrev Vectors (D L C : Type*) [Fintype D] [Fintype L] [Fintype C] :=
  TableTensor.Inputs (Finset D) (dim D L C)

def Matches (f : BlockTests.unit P J) (v : Vectors D L C) :=
  ∀ (b : J.parts) y, weight P b.val y * f.val b y =
    √(weight P b.val y) * v b.val (index z d b.val y)

lemma lift_test (f : BlockTests.unit P J) :
    ∃ v : Vectors D L C, TableTensor.unit v ∧ Matches P z J d f v := by
  let v : Vectors D L C := fun B =>
    if h : B ∈ J.parts then extend (index z d B) (weight P B) (f.val ⟨B,h⟩) else 0
  refine ⟨v,?_,?_⟩
  · intro B
    by_cases hB : B ∈ J.parts
    · simp only [v,dite_eq_left hB]
      exact extend_unit (weight_nn P B) (index_inj z d B) (f.property ⟨B,hB⟩)
    simp [v,hB]
  intro b y
  simp only [v,dite_eq_left b.property]
  exact extend_mul (weight_nn P b.val) (index_inj z d b.val) (f.val b) y

lemma pull_test {v : Vectors D L C} (hv : TableTensor.unit v) :
    ∃ f : BlockTests.unit P J, Matches P z J d f v := by
  let f : Family J L C := fun b => pull (index z d b.val) (weight P b.val) (v b.val)
  have hf : f ∈ BlockTests.unit P J :=
    fun b => pull_unit (weight_nn P _) (index_inj z d _) (hv b.val)
  exact ⟨⟨f,hf⟩,fun b y => pull_mul (weight_nn P _) _ y⟩

lemma input_product (hd : d ∉ F) (u : D → L × C) (i : L) (y : Choices F L C)
    (v : Vectors D L C) :
    TableTensor.kernel (code z d x) J.parts v (i,join F (fixedPart u F,y)) =
      ∏ b : J.parts, v b.val (index z d b.val (blocks J y b)) := by
  rw [TableTensor.kernel,← prod_attach]
  refine prod_congr rfl fun b _ => ?_
  have hn : d ∉ b.val := fun h => hd (J.le b.property h)
  have he : extract b.val (join F (fixedPart u F,y)) = blocks J y b := by
    funext j
    exact BlockTests.inner _ _ ⟨j.val,J.le b.property j.property⟩
  rw [code_input z d x hn]
  simp only [he]

theorem matched_product (hd : d ∉ F) (u : D → L × C) (i : L) (y : Choices F L C)
    {f : BlockTests.unit P J} {v : Vectors D L C} (hm : Matches P z J d f v) :
    weight P F y * tensor J f.val y =
      √(weight P F y) * TableTensor.kernel (code z d x) J.parts v
        (i,join F (fixedPart u F,y)) := by
  rw [input_product z J d x hd,weight_blocks P J y,
    Real.sqrt_prod _ (fun b _ => weight_nn P b.val _),tensor,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun b _ => hm b _

end SomeBounds.Decoupling.TableTransfer
end
