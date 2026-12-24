import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The centered squared norm as a selfadjoint Gram form

Let `ξ ω : Fin m → ℝ^d` be the rows of a random `m × d` matrix and write
`B_ω x = (⟪ξ ω i, x⟫)_i ∈ ℝ^m`. Then
`‖B_ω x‖² = ∑ i ⟪ξ ω i, x⟫² = ⟪x, G_ω x⟫` for the Gram matrix
`G_ω = ∑ i ξ ω i ξ ω iᵀ`. If every entry has a finite second moment, the
second-moment matrix `S = E G` exists, and
`E ‖B x‖² = ⟪x, S x⟫` by linearity of the integral. Hence
`M_ω = G_ω - S` is a single selfadjoint operator with
`⟪x, M_ω x⟫ = ‖B_ω x‖² - E ‖B x‖²` for every `ω` and every `x`. The identity is
deterministic. It has no exceptional `ω` or `x` and uses no independence. A
jointly Gaussian entry vector has finite second moments by Fernique's theorem.

This is the quadratic-form representation used in the net argument for
`eq:sparse1` in the SDID appendix. There, the
centered quadratic form `‖Bx‖² - E‖Bx‖²` is controlled through the norm of a
symmetric restriction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace GenericChaining

variable {m d : ℕ}

/-- A real `d × d` matrix as a continuous linear map on `ℝ^d`. -/
def matCLM (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun j => ∑ k, A j k * x k)
      map_add' := fun x y => by
        ext j
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext j
        simp [Finset.mul_sum, mul_left_comm] }

theorem matCLM_apply (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    matCLM A x j = ∑ k, A j k * x k := rfl

/-- The Euclidean inner product in coordinates. -/
theorem inner_eq_sum_mul (a x : EuclideanSpace ℝ (Fin d)) : ⟪a, x⟫ = ∑ j, a j * x j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem inner_matCLM (A : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, matCLM A y⟫ = ∑ j, ∑ k, x j * A j k * y k := by
  rw [inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matCLM_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A symmetric matrix gives a selfadjoint operator. -/
theorem isSelfAdjoint_matCLM {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ j k, A j k = A k j) :
    IsSelfAdjoint (matCLM A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, inner_matCLM, inner_matCLM, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hA]
  ring

/-- The Gram matrix `∑ i, y i y iᵀ` of the rows `y i`. -/
def gramMatrix (y : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k => ∑ i, y i j * y i k

/-- The second-moment matrix `E ∑ i, ξ i ξ iᵀ`. -/
def secondMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : Ω → Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k => ∫ ω, gramMatrix (ξ ω) j k ∂P

/-- The centered Gram operator `M_ω = G_ω - E G`. -/
def centeredGram {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : Ω → Fin m → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  matCLM (gramMatrix (ξ ω) - secondMoment P ξ)

/-- `‖B x‖² = ⟪x, G x⟫` in coordinates. -/
theorem sum_inner_sq_eq (y : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i, ⟪y i, x⟫ ^ 2 = ∑ j, ∑ k, x j * gramMatrix y j k * x k := by
  simp only [inner_eq_sum_mul, gramMatrix, sq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem norm_rows_sq (y : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (fun i => ⟪y i, x⟫) : EuclideanSpace ℝ (Fin m))‖ ^ 2 =
      ∑ i, ⟪y i, x⟫ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Ω → Fin m → EuclideanSpace ℝ (Fin d)}

/-- `E ‖B x‖² = ⟪x, S x⟫` when the entries have finite second moments. -/
theorem integral_sum_inner_sq (h2 : ∀ i j, MemLp (fun ω => ξ ω i j) 2 P)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ∑ i, ⟪ξ ω i, x⟫ ^ 2 ∂P = ∑ j, ∑ k, x j * secondMoment P ξ j k * x k := by
  have hint (j k : Fin d) : Integrable (fun ω => gramMatrix (ξ ω) j k) P :=
    integrable_finsetSum _ fun i _ => (h2 i j).integrable_mul (h2 i k)
  have hterm (j k : Fin d) : Integrable (fun ω => x j * gramMatrix (ξ ω) j k * x k) P :=
    ((hint j k).const_mul (x j)).mul_const (x k)
  simp_rw [sum_inner_sq_eq]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hterm j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hterm j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, integral_const_mul]
  rfl

/-- The centered Gram operator is selfadjoint for every `ω`. -/
theorem isSelfAdjoint_centeredGram (ω : Ω) : IsSelfAdjoint (centeredGram P ξ ω) := by
  refine isSelfAdjoint_matCLM fun j k => ?_
  simp only [Matrix.sub_apply, secondMoment, gramMatrix, mul_comm]

/-- **Centered Gram representation.** If every entry has a finite second
moment, then for every `ω` and every `x`,
`⟪x, M_ω x⟫ = ‖B_ω x‖² - E ‖B x‖²`. -/
theorem inner_centeredGram (h2 : ∀ i j, MemLp (fun ω => ξ ω i j) 2 P) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, centeredGram P ξ ω x⟫ =
      ‖(WithLp.toLp 2 (fun i => ⟪ξ ω i, x⟫) : EuclideanSpace ℝ (Fin m))‖ ^ 2 -
        ∫ ω', ‖(WithLp.toLp 2 (fun i => ⟪ξ ω' i, x⟫) : EuclideanSpace ℝ (Fin m))‖ ^ 2 ∂P := by
  simp_rw [norm_rows_sq]
  rw [integral_sum_inner_sq h2 x, sum_inner_sq_eq, centeredGram, inner_matCLM,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.sub_apply]
  ring

/-- Entries of a matrix with a Gaussian entry law have finite second moments. -/
theorem memLp_two_entry_of_hasLaw_gaussian
    {μ : Measure (EuclideanSpace ℝ (Fin m × Fin d))} [IsGaussian μ]
    (hG : HasLaw (fun ω => (WithLp.toLp 2 (fun ij : Fin m × Fin d => ξ ω ij.1 ij.2) :
      EuclideanSpace ℝ (Fin m × Fin d))) μ P) (i : Fin m) (j : Fin d) :
    MemLp (fun ω => ξ ω i j) 2 P := by
  have hg : MemLp (fun z : EuclideanSpace ℝ (Fin m × Fin d) => z (i, j)) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))
  rw [← hG.map_eq] at hg
  exact (memLp_map_measure_iff hg.aestronglyMeasurable hG.aemeasurable).mp hg

/-- **Gaussian consumer.** If the vector of all entries has a Gaussian law `μ`,
the representation holds with no further hypotheses. The rows may be dependent,
and neither centering nor a covariance bound is needed. -/
theorem inner_centeredGram_of_gaussian
    {μ : Measure (EuclideanSpace ℝ (Fin m × Fin d))} [IsGaussian μ]
    (hG : HasLaw (fun ω => (WithLp.toLp 2 (fun ij : Fin m × Fin d => ξ ω ij.1 ij.2) :
      EuclideanSpace ℝ (Fin m × Fin d))) μ P) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, centeredGram P ξ ω x⟫ =
      ‖(WithLp.toLp 2 (fun i => ⟪ξ ω i, x⟫) : EuclideanSpace ℝ (Fin m))‖ ^ 2 -
        ∫ ω', ‖(WithLp.toLp 2 (fun i => ⟪ξ ω' i, x⟫) : EuclideanSpace ℝ (Fin m))‖ ^ 2 ∂P :=
  inner_centeredGram (memLp_two_entry_of_hasLaw_gaussian hG) ω x

end GenericChaining
