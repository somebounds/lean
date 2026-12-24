import SomeBounds.Decoupling.TableTransfer.TDual

/-!
# The norm of a slice is Lipschitz in its fixed vector
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {T I : Type*} [Fintype T] {n : ℕ}
    (c : I → T → Fin n) (w : T → ℝ) (S : Finset I)

lemma eval_diff (g : I) (x : Inputs I n) (y z : Point n) :
    evalAt c (cut c w g (y-z)) S x =
      evalAt c (cut c w g y) S x - evalAt c (cut c w g z) S x := by
  simp only [← pairing,form,inner_sub_right]

lemma op_diff (g : I) (y z : Point n) :
    op c (cut c w g y) S ≤ op c (cut c w g z) S + op c (cut c w g (y-z)) S := by
  refine op_le c _ _ fun x hx => ?_
  have h := eval_le c (cut c w g (y-z)) S hx
  rw [eval_diff] at h
  linarith only [abs_sub_abs_le_abs_sub (evalAt c (cut c w g y) S x)
    (evalAt c (cut c w g z) S x),h,eval_le c (cut c w g z) S hx]

lemma reverse_diff (g : I) (y z : Point n) :
    op c (cut c w g (y-z)) S ≤ op c (cut c w g y) S + op c (cut c w g z) S := by
  refine op_le c _ _ fun x hx => ?_
  rw [eval_diff]
  exact (abs_sub _ _).trans (add_le_add (eval_le c _ _ hx) (eval_le c _ _ hx))

lemma op_hom (g : I) (y : Point n) (a : ℝ) :
    op c (cut c w g (a • y)) S ≤ |a| * op c (cut c w g y) S := by
  refine op_le c _ _ fun x hx => ?_
  have hb := eval_le c (cut c w g y) S hx
  rw [← pairing,form] at hb
  rw [← pairing,form,real_inner_smul_right,abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

lemma slice_le [DecidableEq I] {g : I} (hg : g ∉ S) (z : Point n) :
    op c (cut c w g z) S ≤ op c w (insert g S) * ‖z‖ := by
  refine op_le c _ _ fun x hx => ?_
  exact (co_eval c w S g x z).trans (mul_le_mul_of_nonneg_right (co_le c w S hg hx)
    (norm_nonneg _))

lemma slice_lip [DecidableEq I] {g : I} (hg : g ∉ S) :
    LipschitzWith (op c w (insert g S)).toNNReal (fun z => op c (cut c w g z) S) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  have h (a b : Point n) :=
    (op_diff c w S g a b).trans (add_le_add le_rfl (slice_le c w S hg (a-b)))
  have h' := h z y
  rw [norm_sub_rev] at h'
  rw [Real.dist_eq,Real.coe_toNNReal _ (op_pos _ _ _),dist_eq_norm,abs_le]
  constructor <;> linarith only [h',h y z]

lemma slice_int {g : I} (hg : g ∉ S) :
    Integrable (fun z => op c (cut c w g z) S) (stdGaussianE n) :=
  lipschitzE_integrable (op_pos _ _ _) (slice_lip c w S hg)

end SomeBounds.Decoupling.TableTensor
end
