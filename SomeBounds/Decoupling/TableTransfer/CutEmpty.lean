import SomeBounds.Decoupling.TableTransfer.CutForm

/-!
# The partition with the distinguished label and all slots in one block
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B : Finset D} (J : Finpartition F) {d : D}

variable (I : Finset D) (d : D) (x : L → C)

def alone : Test P I :=
  ⟨⟨∅,empty_subset _⟩,Finpartition.empty (Finset D),⟨fun _ _ => 0,fun _ => by simp⟩⟩

variable {p : ℝ}

lemma alone_entry (hp : 2 ≤ p) (i : L) :
    energy (coords P h z I p d i (x i) (alone P I)) =
      p * square P h (Function.update z d (i,x i)) I := by
  let K : Finpartition (∅ : Finset D) := Finpartition.empty (Finset D)
  let f : BlockTests.unit P K := ⟨fun _ _ => 0,fun _ => by simp⟩
  have hj : K.parts = ∅ := rfl
  have he : project P h K f.val = h := by
    funext y
    unfold project form
    rw [show fillMass P y ∅ = (fun j => point (y j)) from funext (fun _ => by simp [fillMass])]
    simp only [evaluate,hj,prod_empty,mul_one]
    exact start y h
  have hk : cost K p ^ 2 = p := by
    have hp₀ : 0 ≤ p := by linarith
    simp [cost,costOf,hj,Real.sq_sqrt hp₀]
  change energy (residual P h z K (I \ ∅) p f d i (x i)) = _
  rw [residual_sq,hk,he,sdiff_empty]

lemma alone_scale (hp : 2 ≤ p) :
    scale P h z I p d x (alone P I) =
    √p * √(∑ i, square P h (Function.update z d (i,x i)) I) := by
  simp only [scale,alone_entry P h z I d x hp,← Finset.mul_sum,
    Real.sqrt_mul (show 0 ≤ p by linarith)]

end SomeBounds.Decoupling.FixedRow
end
