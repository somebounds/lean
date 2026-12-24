import SomeBounds.Chaining.LocalizedQuadraticTail
import SomeBounds.Chaining.ProjectedGrid
import SomeBounds.Concentration.CenteredGram
import SomeBounds.Concentration.GaussianNormSq

/-!
# A uniform centered Gram bound from a joint Gaussian law

In the proof of the sparse-blocks lemma in SDID, each
fixed quadratic form is a centered sum of weighted chi-squares. Use the
covariance of the entire vector of entries, so different rows may be dependent.
The same centered Gram operator works for all directions. A single sparse net
then controls a whole ball. For the simultaneous assertion we
spend the additional logarithm of the grid cardinality only once.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
namespace GenericChaining

variable {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}

def sparseGram (P : Measure Ω) (B : Ω → Fin m → V d) (ω : Ω) (x : V d) : ℝ :=
  (∑ i, ⟪B ω i, x⟫ ^ 2) - ∫ η, ∑ i, ⟪B η i, x⟫ ^ 2 ∂P

def sparseDim (d : ℕ) (t : ℝ) : ℕ := min d (2 * min d ⌈4 / t ^ 2⌉₊)

def sparseLog (d : ℕ) (t z : ℝ) : ℝ :=
  log (4 * ((9 ^ sparseDim d t * d.choose (sparseDim d t) : ℕ) : ℝ)) + z

def gramLevel (m d : ℕ) (C t z : ℝ) : ℝ :=
  8 * (C * (√(8 * m * sparseLog d t z) + 8 * sparseLog d t z)) * t ^ 2

variable {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin m × Fin d))} [IsGaussian μ]
    {C : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) (B : Ω → Fin m → V d)
    (hG : HasLaw (fun ω ↦ (WithLp.toLp 2 (fun ij : Fin m × Fin d ↦ B ω ij.1 ij.2) :
      EuclideanSpace ℝ (Fin m × Fin d))) μ P)
    (hmean : ∫ v, v ∂μ = 0) (hC : 0 < C) (hcov : ‖covarianceBilin μ‖ ≤ C)

include hd hm hG hmean hC hcov in
/-- Uniform over the localized ball, including for singular joint covariance. -/
theorem sparse_gram_tail {t z : ℝ} (ht : 0 < t) (hz : 0 ≤ z) :
    P.real {ω | ∃ x ∈ localL1Ball d t, gramLevel m d C t z < |sparseGram P B ω x|} ≤
      exp (-z) := by
  refine localized_quadratic_tail hd hm ht hC hz (sparseGram P B)
    (centeredGram P B) isSelfAdjoint_centeredGram ?_ ?_
    (q := sparseDim d t) (L := 9 ^ sparseDim d t * d.choose (sparseDim d t))
    (ℓ := sparseLog d t z) rfl rfl rfl rfl
  · intro ω x
    rw [inner_centeredGram_of_gaussian hG]
    simp_rw [norm_rows_sq]
    rfl
  · intro x hx u hu
    exact (normSq_tail_of_gaussian_matrix hm B hG hmean hC hcov x hx hu).2

include hd hm hG hmean hC hcov in
/-- Simultaneously for every radius on a finite positive grid. -/
theorem sparse_gram_grid (G : Finset ℝ) (hG₀ : G.Nonempty) (ht : ∀ t ∈ G, 0 < t)
    {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | ∃ t ∈ G, ∃ x ∈ localL1Ball d t,
      gramLevel m d C t (gridLevel a d G.card ^ 2) < |sparseGram P B ω x|} ≤
      exp (-(a * log (2 * d))) := by
  let E (t z : ℝ) := {ω | ∃ x ∈ localL1Ball d t,
      gramLevel m d C t (z ^ 2) < |sparseGram P B ω x|}
  have hE : ∀ t ∈ G, ∀ z : ℝ, 0 ≤ z → P.real (E t z) ≤ 2 * exp (-z ^ 2) := by
    intro t htG z _
    refine (sparse_gram_tail hd hm B hG hmean hC hcov (ht t htG) (sq_nonneg z)).trans ?_
    exact le_mul_of_one_le_left (exp_pos _).le one_le_two
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (grid_union_tail G hG₀ E hE hd ha)
  rintro ω ⟨t, htG, hω⟩
  exact Set.mem_biUnion htG hω

end GenericChaining
