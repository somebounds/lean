import SomeBounds.Decoupling.TableTransfer.TGrouped

/-!
# Testing on half balls controls all differences and keeps both signs
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {T I : Type*} [Fintype T] {n : ℕ}
    (c : I → T → Fin n) (w : T → ℝ) (S : Finset I)

abbrev Ball (I : Type*) (n : ℕ) := {x : Inputs I n // unit x}

def half (x : Ball I n) : Inputs I n := (1/2:ℝ) • x.val

lemma half_norm (x : Ball I n) (i : I) : ‖half x i‖ ≤ 1/2 := by
  rw [half,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  exact mul_le_of_le_one_right (by norm_num) (x.property i)

lemma half_unit (x : Ball I n) : unit (half x) :=
  fun _ => (half_norm x _).trans (by norm_num)

lemma half_diff (x y : Ball I n) : unit (half x - half y) := by
  intro i
  rw [Pi.sub_apply]
  exact (norm_sub_le _ _).trans ((add_le_add (half_norm _ _) (half_norm _ _)).trans (by norm_num))

lemma other_sign (hs : S.Nonempty) (x : Ball I n) :
    ∃ y : Ball I n, evalAt c w S y.val = -evalAt c w S x.val := by
  obtain ⟨i,hi⟩ := hs
  let y := Function.update x.val i (-(x.val i))
  have hy : unit y := by
    intro j
    by_cases h : j = i
    · simpa [y,h] using x.property i
    simpa [y,h] using x.property j
  refine ⟨⟨y,hy⟩,?_⟩
  change evalAt c w S y = _
  rw [evalAt,evalAt,← sum_neg_distrib]
  refine sum_congr rfl fun t _ => ?_
  have he : kernel c (S.erase i) y t = kernel c (S.erase i) x.val t :=
    prod_congr rfl fun j hj => by simp [y,(mem_erase.mp hj).1]
  unfold kernel at *
  rw [← mul_prod_erase S (fun j => y j (c j t)) hi,
      ← mul_prod_erase S (fun j => x.val j (c j t)) hi,he]
  simp [y]

lemma half_value (g : I) (q : ℝ) (x : Ball I n) (z : Point n) :
    form (vector c w S g q (half x)) z =
      ((1/2:ℝ)^S.card * q^S.card) * evalAt c (cut c w g z) S x.val := by
  rw [vector,half,co_scale,co_scale_weight,← pairing,form,form,real_inner_smul_left,
    real_inner_smul_left,mul_assoc]

end SomeBounds.Decoupling.TableTensor
end
