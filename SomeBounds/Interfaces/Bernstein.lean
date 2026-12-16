import SomeBounds.Matrix.HilbertOperatorBernstein
import SomeBounds.Matrix.MatBernIntrinsic
import SomeBounds.Matrix.MatrixBernsteinWrapper
import SomeBounds.Matrix.ComplexMatrixBernstein
import SomeBounds.Matrix.MatrixFreedman
import SomeBounds.Concentration.MartingaleConcentration
import SomeBounds.Chaining.DirksenMoments
import SomeBounds.Matrix.QuadraticDecoupling
import SomeBounds.Vendor.SLT.HansonWright

/-! # Bernstein and Bennett bounds

The aliases preserve the original hypotheses and argument order. Matrix Freedman
and Azuma use the maximal versions, with a finite time horizon. -/

noncomputable section
open MeasureTheory
namespace SomeBounds.Bernstein

def bernsteinTail (v L t : ℝ) := Real.exp (-t^2 / (2 * (v + L * t / 3)))

def bennettFunc (u : ℝ) := (1 + u) * Real.log (1 + u) - u

def bennettTail (v L t : ℝ) := Real.exp (-(v / L^2) * bennettFunc (L * t / v))

theorem bennettFunc_eq_hilbert (u : ℝ) :
    bennettFunc u = HilbertOperatorBernstein.bennettRate u := rfl

theorem bennettFunc_eq_martingale (u : ℝ) :
    bennettFunc u = MartingaleConcentration.bennett u := rfl

theorem bennettTail_eq_matrixFreedman (v L t : ℝ) :
    bennettTail v L t = MatrixFreedman.bennett v L t := rfl

theorem bernsteinTail_eq_matrixFreedman (v L t : ℝ) :
    bernsteinTail v L t = MatrixFreedman.bernstein v L t := by
  unfold bernsteinTail MatrixFreedman.bernstein
  simp only [← div_div, neg_div]

theorem bennettTail_le_bernsteinTail {v L t : ℝ} (hv : 0 < v) (hL : 0 < L) (ht : 0 ≤ t) :
    bennettTail v L t ≤ bernsteinTail v L t := by
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonpos_left
    (MartingaleConcentration.bernstein_le_bennett (x := L*t/v) (by positivity))
    (neg_nonpos.mpr (by positivity : 0 ≤ v / L^2))).trans_eq ?_
  field_simp

/-- Dirksen's row predicate is defined on sample spaces in universe zero. -/
theorem rowNormBernstein_dirksen_iff_quadratic {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {m n : ℕ} (ξ : Ω → Fin m → EuclideanSpace ℝ (Fin n))
    (S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (K cB : ℝ) :
    DirksenMoments.RowNormBernstein P ξ S K cB ↔
      QuadraticDecoupling.RowNormBernstein P ξ S K cB := Iff.rfl

/-! ## Independent sums and covariance operators -/

alias scalar := HilbertOperatorBernstein.scalar_bernstein
alias scalar_bennett := HilbertOperatorBernstein.scalar_bennett
alias hilbert := HilbertOperatorBernstein.hilbert_bernstein
alias hilbert_bennett := HilbertOperatorBernstein.hilbert_bennett
alias matrix_twoSided := MatrixBernstein.matrixBernstein_twoSided
alias matrix_intrinsic := IntrinsicBernstein.norm_intrinsic
alias matrix_intrinsic_sharp := HilbertOperatorBernstein.norm_intrinsic
alias complex_matrix_intrinsic := ComplexMatrixBernstein.complex_rectangular
alias hilbert_operator := HilbertOperatorBernstein.operator_bernstein
alias hilbert_operator_quantile := HilbertOperatorBernstein.operator_quantile
alias rkhs_whitened_covariance := HilbertOperatorBernstein.fischerSteinwart68

/-! ## Martingales -/

alias martingale_freedman := MartingaleConcentration.freedman
alias martingale_freedman_two_sided := MartingaleConcentration.freedman_two_sided
alias martingale_freedman_bennett := MartingaleConcentration.freedman_bennett
alias martingale_azuma := MartingaleConcentration.azuma
alias martingale_doob_L2 := MartingaleConcentration.doob_L2
alias martingale_robbins := MartingaleConcentration.robbins

alias matrix_freedman := MatrixFreedman.freedman_maximal
alias matrix_freedman_norm := MatrixFreedman.freedman_norm_maximal
alias matrix_freedman_intrinsic := MatrixFreedman.intrinsic_freedman
alias matrix_freedman_rectangular := MatrixFreedman.rectangular_freedman
alias matrix_azuma := MatrixFreedman.azuma_maximal
alias matrix_azuma_rectangular := MatrixFreedman.rectangular_azuma

end SomeBounds.Bernstein
