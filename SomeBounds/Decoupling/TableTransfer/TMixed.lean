import SomeBounds.Decoupling.TableTransfer.TPatch
import SomeBounds.Decoupling.TableTransfer.TScale

/-!
# One choice of a fixed slot per nonempty subset bounds every translation
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}
variable [Fintype D] {C : ℝ} {R : ℕ → ℝ → ℝ → Prop}

theorem translated (a : Axis F) (hq : 0 < q) (hc : 1 ≤ C) (hk : 2 ≤ a.S.card) :
    Mixed (realized c q) F.card C (stepCost (Fintype.card (Finset D)) C)
      unit (vector c w a.S a.g q) (gauge c w F q) := by
  intro y hy
  let r := (pieces a.S).equivFin.symm
  have hne (J : ↥(pieces a.S)) : J.val.Nonempty :=
    nonempty_iff_ne_empty.mpr (mem_erase.mp J.property).1
  choose i hi using hne
  have hsub (J : ↥(pieces a.S)) := mem_powerset.mp (mem_erase.mp J.property).2
  let f (J : ↥(pieces a.S)) := expense c w a q y (i J)
  refine ⟨_,fun j => f (r j),?_,fun _ => expense_int c w a q y _,
    fun j => expense_lower c w a hq hk y (hsub (r j) (hi (r j))),?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast pieces_bound a.S)
      (by positivity : 0 ≤ C)) (pieces_cost _ hc)
  intro u hu z
  rw [Equiv.sum_comp r (fun J => f J z),← sub_le_iff_le_add',form,form,
    ← inner_sub_left,vector,add_comm u y,co_difference,sum_inner]
  conv_lhs => rw [← sum_attach]
  exact sum_le_sum fun J _ => patch_le c w a hq (hsub J) (hi J) hu hy z

end SomeBounds.Decoupling.TableTensor
end
