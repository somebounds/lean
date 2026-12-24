import SomeBounds.Decoupling.StoppedGrowth.BlockSwap
import SomeBounds.Decoupling.StoppedGrowth.BlockMaximum

/-!
# The fresh sum on increasing tuples

Use the decoupling theorem with zero coefficients off the increasing
tuples. At cutoff q the decoupled sum is exactly the part of the row
array revealed by time q.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {m b : ℕ} {E : Type*}

def index (m b : ℕ) : (Fin m ↪ Fin b) ↪ (Fin m → Fin b) :=
  ⟨fun i => i,fun _ _ he => Function.Embedding.ext (congrFun he)⟩

def increasing (m b : ℕ) :=
  (univ.filter (fun i : Fin m ↪ Fin b => StrictMono i)).map (index m b)

def deadline (ji : Fin m × Fin b) := ji.2.val + 1

def initial (i : Fin m ↪ Fin b) (q : ℕ) : Prop :=
  StrictMono i ∧ ∀ j, (i j).val + 1 ≤ q

def freshKernel (g : (Fin m → E) → ℝ) (q : Fin (b+1))
    (i : Fin m ↪ Fin b) (x : Fin m → E) : ℝ :=
  if initial i q then g x else 0

def fresh (g : (Fin m → E) → ℝ) (q : Fin (b+1)) (x : Fin b → E) :=
  ∑ i : Fin m ↪ Fin b, if initial i q then g (fun j => x (i j)) else 0

lemma fresh_eq (g : (Fin m → E) → ℝ) (q : Fin (b+1)) (x : Fin b → E) :
    coupled (freshKernel g q) x = fresh g q x := rfl

lemma arrived_eq (m b q : ℕ) :
    arrived choices (increasing m b) deadline q =
      (univ.filter (fun i : Fin m ↪ Fin b => initial i q)).map (index m b) := by
  ext k
  simp only [arrived,increasing,mem_filter,mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,hu⟩
    exact ⟨i,⟨hi,hu⟩,rfl⟩
  · rintro ⟨i,⟨hi,hu⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,hu⟩

lemma copies_eq (g : (Fin m → E) → ℝ) (q : Fin (b+1)) (y : Fin b → Fin m → E) :
    decoupled (freshKernel g q) y =
      row (arrived choices (increasing m b) deadline q.val)
        (term (Fin b) g) (transposeRows y) := by
  rw [arrived_eq]
  unfold row decoupled orderedSum freshKernel
  rw [sum_map,sum_filter]
  rfl

lemma copies_bound (g : (Fin m → E) → ℝ) (q : Fin (b+1)) (y : Fin b → Fin m → E) :
    ‖decoupled (freshKernel g q) y‖ ≤
      running choices (increasing m b) (term (Fin b) g) deadline (b+1) (transposeRows y) := by
  rw [copies_eq,Real.norm_eq_abs]
  exact current (fun k => row (arrived choices (increasing m b) deadline k) (term (Fin b) g))
    q.isLt (transposeRows y)

lemma measurable_fresh [MeasurableSpace E] {g : (Fin m → E) → ℝ} (hg : Measurable g)
    (q : Fin (b+1)) (i : Fin m ↪ Fin b) : Measurable (freshKernel g q i) := by
  change Measurable (fun x => if initial i q then g x else 0)
  by_cases hi : initial i q
  · simp only [ite_eq_left hi]
    exact hg
  simp only [ite_eq_right hi]
  exact measurable_const

end SomeBounds.Decoupling.StoppedBlocks
end
