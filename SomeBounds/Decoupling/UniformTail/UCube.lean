import SomeBounds.Decoupling.UniformTail.UBits

/-!
# The fourth moment inequality for the bit representation
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

open FiniteOrder

lemma fourth_general {X : Type*} [Fintype X] [dec : DecidableEq X]
    (f : (X → Bool) → ℝ) (h : OrderLE m f) :
    (𝔼 x, f x ^ 4) ≤ ((3:ℝ)^m * (𝔼 x, f x ^ 2))^2 := by
  have hh := bonami_fourth f h
  unfold fourth second at hh
  have he := Subsingleton.elim dec (Classical.typeDecidableEq X)
  subst dec
  exact hh

theorem cube (w : (Fin m ↪ I) → ℝ) :
    (𝔼 x : I × Fin 7 → Bool, (ordinary (keep x) w)^4) ≤
      ((3:ℝ)^(7*m)*(𝔼 x : I × Fin 7 → Bool, (ordinary (keep x) w)^2))^2 :=
  fourth_general _ (bits w)


end SomeBounds.Decoupling.UniformTail
end
