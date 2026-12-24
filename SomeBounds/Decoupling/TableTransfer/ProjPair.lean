import SomeBounds.Decoupling.TableTransfer.WidthResult

/-!
# Integrating disjoint sets of coordinates in two steps
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) {d : D}

def integrateAt (d : D) (z : D → L × C) :=
  ∑ a, branch P d a * h (Function.update z d a)

lemma add_coord (hd : d ∉ B) :
    pair (fillMass P z B) (integrateAt P h d) = pair (fillMass P z (insert d B)) h := by
  have he := replace_weight (fillMass P z B) d (branch P d) h (fresh_total P z hd)
  rw [fresh_mass] at he
  exact he

lemma two_sums (hf : Disjoint F B) :
    pair (fillMass P z B) (fun y => pair (fillMass P y F) h) =
    pair (fillMass P z (F ∪ B)) h := by
  induction F using Finset.induction_on generalizing h with
  | empty =>
    have ht (y : D → L × C) : pair (fillMass P y ∅) h = h y :=
      by
        rw [show fillMass P y ∅ = (fun d => point (y d)) from funext (fun _ => by simp [fillMass])]
        exact start y h
    simp only [ht,empty_union]
  | @insert i F hi ih =>
    have hb := Finset.disjoint_insert_left.mp hf
    have hn : i ∉ F ∪ B := by simp [hi,hb.1]
    simp_rw [← add_coord P h _ hi]
    rw [ih _ hb.2,add_coord _ _ _ hn,insert_union]

def project (f : Family J L C) (y : D → L × C) := form P h y J f

def extract (B : Finset D) (z : D → L × C) : Choices B L C := fun j => z j.val

omit [Fintype D] [Fintype C] [Fintype L] in
lemma extract_same (hf : Disjoint F B) (x : Choices F L C) :
    extract B (join F (fixedPart z F,x)) = extract B z := by
  funext j
  have hn : j.val ∉ F := fun hu => disjoint_left.mp hf hu j.property
  exact outer _ _ ⟨j.val,hn⟩

omit [Fintype D] [Fintype C] [Fintype L] in
lemma extract_self (x : Choices B L C) :
    extract B (join B (fixedPart z B,x)) = x := by
  funext j
  exact BlockTests.inner _ _ j

lemma keep_outer (hf : Disjoint F B) (g : Choices B L C → ℝ) :
    pair (fillMass P z F) (fun y => h y * g (extract B y)) =
      pair (fillMass P z F) h * g (extract B z) := by
  change pair (restrictPair F z (branch P)) _ = pair (restrictPair F z (branch P)) _ * _
  rw [restricted,restricted,Finset.sum_mul]
  exact sum_congr rfl fun x _ => by rw [extract_same z hf,mul_assoc]

lemma project_pair (hf : Disjoint F B) (f : Family J L C) (g : Choices B L C → ℝ) :
    pair (fillMass P z (F ∪ B)) (fun y => h y * evaluate J f y * g (extract B y)) =
      pair (fillMass P z B) (fun y => project P h J f y * g (extract B y)) := by
  rw [← two_sums P _ z hf]
  simp only [keep_outer P (fun y => h y * evaluate J f y) _ hf g]
  rfl

end SomeBounds.Decoupling.FixedRow
end
