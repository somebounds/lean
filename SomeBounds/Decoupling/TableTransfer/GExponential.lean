import SomeBounds.Vendor.SLT.GaussianLipConcen

/-!
# A centered exponential bound for one Lipschitz function
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)
def avg {n : ℕ} (f : Point n → ℝ) := ∫ x, f x ∂stdGaussianE n

variable {n : ℕ} {d r : ℝ} {f : Point n → ℝ}

def tilted (d r : ℝ) (f : Point n → ℝ) (x : Point n) :=
  Real.exp (r/d * (f x - avg f) - 2*r^2)

lemma tilted_int (hf : LipschitzWith d.toNNReal f) (r : ℝ) :
    Integrable (tilted d r f) (stdGaussianE n) := by
  unfold tilted
  simp only [Real.exp_sub]
  exact (lipschitz_exp_centered_integrable_E hf (r/d)).div_const _

lemma tilted_mean (hn : 0 < n) (hd : 0 < d) (hf : LipschitzWith d.toNNReal f) (r : ℝ) :
    avg (tilted d r f) ≤ Real.exp (-(r^2)) := by
  let g := fun x => f x - avg f
  have hc : cgf g (stdGaussianE n) (r/d) ≤ r^2 := by
    have hh := lipschitz_cgf_bound hn (Real.toNNReal_pos.mpr hd) hf (r/d)
    refine le_trans hh ?_
    rw [Real.coe_toNNReal _ hd.le,div_pow,div_mul_cancel₀ _ (by positivity)]
    linarith [sq_nonneg r]
  have hp : 0 < mgf g (stdGaussianE n) (r/d) :=
    mgf_pos (lipschitz_exp_centered_integrable_E hf (r/d))
  have hu := (Real.log_le_iff_le_exp hp).mp hc
  unfold avg
  simp only [tilted,Real.exp_sub]
  rw [integral_div,div_le_iff₀ (Real.exp_pos _),← Real.exp_add,
      show -(r^2)+2*r^2 = r^2 by ring]
  exact hu

end SomeBounds.Decoupling.Contraction
end
