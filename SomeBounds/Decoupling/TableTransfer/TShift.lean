import SomeBounds.Decoupling.TableTransfer.TGrouped

/-!
# Flattening and translating the standard Gaussian input
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {T I : Type*} [Fintype T] {n : ℕ}
    (c : I → T → Fin n) (w : T → ℝ) (S : Finset I)

variable {b : ℕ} (e : I × Fin n ≃ Fin b) {s q H : ℝ}

def shiftInput (r : ℝ) (x : Inputs I n) (j : Fin b) :=
  r * x (e.symm j).1 (e.symm j).2

lemma shift_cost [Fintype I] (r : ℝ) {x : Inputs I n} (hx : unit x) :
    energy (shiftInput e r x) ≤ Fintype.card I * r^2 := by
  unfold energy
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine le_trans (sum_le_sum (g := fun _ => r^2) fun i _ => ?_) (by simp)
  simp only [shiftInput,Equiv.symm_apply_apply,mul_pow,← mul_sum]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  have h := pow_le_one₀ (norm_nonneg _) (hx i) (n := 2)
  simpa [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs] using h

lemma shift_value (hq : 0 < q) (hh : 0 < H) (hs : 0 < s)
    (x : Inputs I n) (z : Fin b → ℝ) :
    (s/(H*q)) • block e (z+shiftInput e (H*q/s) x) = (s/(H*q)) • block e z + x := by
  ext i j
  simp [block,shiftInput]
  field_simp

lemma block_neg (z : Fin b → ℝ) (r : ℝ) :
    r • block e (-z) = -(r • block e z) := by
  ext i j
  simp [block]

lemma block_meas : Measurable (block e) :=
  Measurable.of_eval fun i => (block_law e i).measurable

lemma co_cont (g : I) : Continuous (co c w S g) := by
  let f (x : Inputs I n) (j : Fin n) :=
    ∑ t, if c g t = j then w t * kernel c S x t else 0
  suffices Continuous f from (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp this
  refine continuous_pi fun j => continuous_finsetSum _ fun t _ => ?_
  by_cases h : c g t = j
  · simp only [h,ite_true,kernel]
    exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) (c i t)).comp (continuous_apply i))
  simp only [h,ite_false]
  exact continuous_const

end SomeBounds.Decoupling.TableTensor
end
