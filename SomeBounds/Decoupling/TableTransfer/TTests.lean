import SomeBounds.Decoupling.TableTransfer.GInduction

/-!
# Multilinear tests on arbitrary finite tables with repeated coordinates
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {T I : Type*} [Fintype T] {n : ℕ}
    (c : I → T → Fin n) (w : T → ℝ) (S : Finset I)

abbrev Inputs (I : Type*) (n : ℕ) := I → Point n

def unit (x : Inputs I n) := ∀ i, ‖x i‖ ≤ 1

def kernel (x : Inputs I n) (t : T) := ∏ i ∈ S, x i (c i t)

def evalAt (x : Inputs I n) := ∑ t, w t * kernel c S x t

def op := ⨆ x : {x : Inputs I n // unit x}, |evalAt c w S x.val|

lemma unit_zero : unit (0 : Inputs I n) := fun _ => by simp

instance unit_nonempty (I : Type*) (n : ℕ) : Nonempty {x : Inputs I n // unit x} :=
  ⟨⟨0,unit_zero⟩⟩

omit [Fintype T] in
lemma kernel_le {x : Inputs I n} (hx : unit x) (t : T) : |kernel c S x t| ≤ 1 := by
  rw [kernel,Finset.abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (x i) _).trans (hx i)

lemma op_pos : 0 ≤ op c w S := Real.iSup_nonneg fun _ => abs_nonneg _

lemma bound_eval {x : Inputs I n} (hx : unit x) :
    |evalAt c w S x| ≤ ∑ t, |w t| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (kernel_le c S hx t)

lemma eval_le {x : Inputs I n} (hx : unit x) :
    |evalAt c w S x| ≤ op c w S := by
  have hb : BddAbove (Set.range fun y : {x : Inputs I n // unit x} =>
      |evalAt c w S y.val|) := by
    refine ⟨∑ t, |w t|,?_⟩
    rintro _ ⟨y,rfl⟩
    exact bound_eval c w S y.property
  exact le_ciSup hb ⟨x,hx⟩

lemma op_le {b : ℝ} (hb : ∀ x, unit x → |evalAt c w S x| ≤ b) : op c w S ≤ b :=
  ciSup_le fun x => hb x.val x.property

def cut (g : I) (z : Point n) (t : T) := w t * z (c g t)

def co (g : I) (x : Inputs I n) : Point n :=
  WithLp.toLp 2 (fun j => ∑ t, if c g t = j then w t * kernel c S x t else 0)

lemma pairing (g : I) (x : Inputs I n) (z : Point n) :
    form (co c w S g x) z = evalAt c (cut c w g z) S x := by
  simp only [form,co,PiLp.inner_apply,Real.inner_apply,sum_mul]
  rw [sum_comm]
  unfold evalAt cut
  refine sum_congr rfl fun t _ => ?_
  simp [ite_mul]
  ring

end SomeBounds.Decoupling.TableTensor
end
