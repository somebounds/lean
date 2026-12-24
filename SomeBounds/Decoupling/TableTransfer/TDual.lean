import SomeBounds.Decoupling.TableTransfer.TTests

/-!
# Pass between a free block and a Euclidean norm
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {T I : Type*} [Fintype T] {n : ℕ}
    (c : I → T → Fin n) (w : T → ℝ) (S : Finset I)

lemma norm_le {z : Point n} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ u : Point n, ‖u‖ ≤ 1 → form z u ≤ a) : ‖z‖ ≤ a := by
  by_cases hz : z = 0
  · simpa [hz] using ha
  have hp := norm_pos_iff.mpr hz
  have hu : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  have hh := h _ hu
  rw [form,real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,
    inv_mul_cancel_left₀ hp.ne'] at hh
  exact hh

lemma merge_one [DecidableEq I] {g : I} (hg : g ∉ S) (x : Inputs I n) (z : Point n) :
    evalAt c (cut c w g z) S x = evalAt c w (insert g S) (Function.update x g z) := by
  unfold evalAt kernel cut
  refine sum_congr rfl fun t _ => ?_
  rw [prod_insert hg,Function.update_self]
  have he : (∏ i ∈ S, (Function.update x g z) i (c i t)) = ∏ i ∈ S, x i (c i t) :=
    prod_congr rfl fun i hi => by rw [Function.update_of_ne (show i ≠ g from ne_of_mem_of_not_mem hi hg)]
  rw [he,mul_assoc]

lemma cut_le [DecidableEq I] {g : I} (hg : g ∉ S) {z : Point n} (hz : ‖z‖ ≤ 1) :
    op c (cut c w g z) S ≤ op c w (insert g S) := by
  refine op_le c _ S fun x hx => ?_
  rw [merge_one c w S hg]
  refine eval_le c w _ fun i => ?_
  by_cases h : i = g
  · subst i
    simpa using hz
  rw [Function.update_of_ne h]
  exact hx _

lemma co_le [DecidableEq I] {g : I} (hg : g ∉ S) {x : Inputs I n} (hx : unit x) :
    ‖co c w S g x‖ ≤ op c w (insert g S) := by
  apply norm_le (op_pos _ _ _)
  intro z hz
  rw [pairing]
  exact (le_abs_self _).trans ((eval_le c _ S hx).trans (cut_le c w S hg hz))

lemma co_eval (g : I) (x : Inputs I n) (z : Point n) :
    |evalAt c (cut c w g z) S x| ≤ ‖co c w S g x‖ * ‖z‖ := by
  rw [← pairing]
  exact abs_real_inner_le_norm _ _

end SomeBounds.Decoupling.TableTensor
end
