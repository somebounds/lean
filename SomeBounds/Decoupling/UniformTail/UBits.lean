import SomeBounds.Decoupling.UniformTail.UAvg

/-!
# Seven independent bits decide the inclusion of each label
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

open FiniteOrder

def keep (x : I × Fin 7 → Bool) := univ.filter fun i : I => ∀ l, x (i,l) = true

omit [DecidableEq I] in
lemma bits (w : (Fin m ↪ I) → ℝ) :
    OrderLE (7*m) (fun x : I × Fin 7 → Bool => ordinary (keep x) w) := by
  unfold ordinary
  refine OrderLE.sum _ _ fun e _ => OrderLE.term _
    ((univ.map e) ×ˢ (univ : Finset (Fin 7))) ?_ ?_
  · simp [mul_comm]
  intro x y h
  have he (j : Fin m) (l : Fin 7) : x (e j,l) = y (e j,l) :=
    h _ (mem_product.mpr ⟨mem_map.mpr ⟨j,mem_univ _,rfl⟩,mem_univ _⟩)
  simp only [keep,mem_filter,he]

end SomeBounds.Decoupling.UniformTail
end
