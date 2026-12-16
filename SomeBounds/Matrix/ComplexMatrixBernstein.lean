import SomeBounds.Matrix.MatBernIntrinsic

/-!
# Rectangular intrinsic Bernstein bounds and saddle-point whitening

The Jordan–Wielandt dilation has symmetric spectrum. Its upper tail alone
controls the rectangular norm. Realification doubles the trace, so this
one-sided reduction gives a prefactor of eight times the complex intrinsic
dimension. All matrix norms below are Euclidean operator norms.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory RMT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ComplexMatrixBernstein

variable {m n p N : ℕ}

section Blocks

variable {a b c d e f : ℕ}

/-- Four real blocks in the order of the two finite sums. -/
def blocks (A : Matrix (Fin a) (Fin c) ℝ) (B : Matrix (Fin a) (Fin d) ℝ)
    (C : Matrix (Fin b) (Fin c) ℝ) (D : Matrix (Fin b) (Fin d) ℝ) :
    Matrix (Fin (a + b)) (Fin (c + d)) ℝ :=
  (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

variable (A : Matrix (Fin a) (Fin c) ℝ) (B : Matrix (Fin a) (Fin d) ℝ)
  (C : Matrix (Fin b) (Fin c) ℝ) (D : Matrix (Fin b) (Fin d) ℝ)

theorem blocks_mul (E : Matrix (Fin c) (Fin e) ℝ) (F : Matrix (Fin c) (Fin f) ℝ)
    (G : Matrix (Fin d) (Fin e) ℝ) (H : Matrix (Fin d) (Fin f) ℝ) :
    blocks A B C D * blocks E F G H =
      blocks (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  unfold blocks
  rw [submatrix_mul_equiv, fromBlocks_multiply]

theorem blocks_transpose : (blocks A B C D)ᵀ = blocks Aᵀ Cᵀ Bᵀ Dᵀ := by
  simp only [blocks, transpose_submatrix, fromBlocks_transpose]

theorem blocks_add (E : Matrix (Fin a) (Fin c) ℝ) (F : Matrix (Fin a) (Fin d) ℝ)
    (G : Matrix (Fin b) (Fin c) ℝ) (H : Matrix (Fin b) (Fin d) ℝ) :
    blocks A B C D + blocks E F G H = blocks (A + E) (B + F) (C + G) (D + H) := by
  unfold blocks
  rw [← fromBlocks_add]
  rfl

theorem blocks_smul (r : ℝ) :
    r • blocks A B C D = blocks (r • A) (r • B) (r • C) (r • D) := by
  unfold blocks
  rw [← fromBlocks_smul]
  rfl

theorem trace_blocks (U : Matrix (Fin a) (Fin a) ℝ) (V : Matrix (Fin b) (Fin b) ℝ)
    (T : Matrix (Fin a) (Fin b) ℝ) (S : Matrix (Fin b) (Fin a) ℝ) :
    trace (blocks U T S V) = trace U + trace V := by
  simp only [trace, diag_apply, blocks, submatrix_apply]
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)), Fintype.sum_sum_type]
  simp

private def joinVec (x : Fin a → ℝ) (y : Fin b → ℝ) : Fin (a+b) → ℝ :=
  Sum.elim x y ∘ finSumFinEquiv.symm

private theorem join_surj (z : Fin (a+b) → ℝ) :
    ∃ x y, z = joinVec (a := a) (b := b) x y := by
  refine ⟨fun i => z (finSumFinEquiv (.inl i)), fun i => z (finSumFinEquiv (.inr i)), ?_⟩
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [joinVec]

private theorem blocks_apply (x : Fin c → ℝ) (y : Fin d → ℝ) :
    blocks A B C D *ᵥ joinVec x y =
      joinVec (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  unfold blocks joinVec
  rw [submatrix_mulVec_equiv, fromBlocks_mulVec]
  simp [Function.comp_def]

private def size₂ {𝕜 : Type} [RCLike 𝕜] (x : Fin n → 𝕜) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 (Fin n))‖

private theorem size_sq {𝕜 : Type} [RCLike 𝕜] (x : Fin n → 𝕜) :
    size₂ x ^ 2 = ∑ i, ‖x i‖ ^ 2 := EuclideanSpace.norm_sq_eq _

private theorem size_nn {𝕜 : Type} [RCLike 𝕜] (x : Fin n → 𝕜) :
    0 ≤ size₂ x := norm_nonneg _

private theorem size_join (x : Fin a → ℝ) (y : Fin b → ℝ) :
    size₂ (joinVec x y) ^ 2 = size₂ x ^ 2 + size₂ y ^ 2 := by
  simp only [size_sq, joinVec, Function.comp_apply]
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)), Fintype.sum_sum_type]
  simp

private theorem size_mv {𝕜 : Type} [RCLike 𝕜] (M : Matrix (Fin m) (Fin n) 𝕜)
    (x : Fin n → 𝕜) : size₂ (M *ᵥ x) ≤ ‖M‖ * size₂ x :=
  M.l2_opNorm_mulVec (WithLp.toLp 2 x)

private theorem op_le {𝕜 : Type} [RCLike 𝕜] (M : Matrix (Fin m) (Fin n) 𝕜)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, size₂ (M *ᵥ x) ≤ r * size₂ x) : ‖M‖ ≤ r := by
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hr fun x => h x.ofLp

private theorem size_join_zero (x : Fin a → ℝ) :
    size₂ (joinVec x (0 : Fin b → ℝ)) = size₂ x := by
  apply (sq_eq_sq₀ (size_nn _) (size_nn _)).mp
  rw [size_join]
  simp [size₂]

private theorem size_zero_join (y : Fin b → ℝ) :
    size₂ (joinVec (0 : Fin a → ℝ) y) = size₂ y := by
  apply (sq_eq_sq₀ (size_nn _) (size_nn _)).mp
  rw [size_join]
  simp [size₂]

theorem norm_blocks_diag : ‖blocks A 0 0 D‖ = max ‖A‖ ‖D‖ := by
  apply le_antisymm
  · apply op_le _ (le_max_of_le_left (norm_nonneg _))
    intro z
    obtain ⟨x,y,rfl⟩ := join_surj (a := c) (b := d) z
    rw [blocks_apply, zero_mulVec, zero_mulVec, zero_add, add_zero]
    apply (sq_le_sq₀ (size_nn _) (mul_nonneg (le_max_of_le_left (norm_nonneg _)) (size_nn _))).mp
    rw [size_join, mul_pow, size_join, mul_add, ← mul_pow, ← mul_pow]
    exact add_le_add
      (pow_le_pow_left₀ (size_nn _) ((size_mv A x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (size_nn _))) _)
      (pow_le_pow_left₀ (size_nn _) ((size_mv D y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (size_nn _))) _)
  · apply max_le
    · apply op_le _ (norm_nonneg _)
      intro x
      simpa only [blocks_apply, zero_mulVec, mulVec_zero, zero_add, add_zero, size_join_zero]
        using size_mv (blocks A 0 0 D) (joinVec x 0)
    · apply op_le _ (norm_nonneg _)
      intro y
      simpa only [blocks_apply, zero_mulVec, mulVec_zero, zero_add, add_zero, size_zero_join]
        using size_mv (blocks A 0 0 D) (joinVec 0 y)

end Blocks

section Dilation

/-- The block diagonal matrix with blocks U and V. -/
def diagBlocks : (Matrix (Fin m) (Fin m) ℝ × Matrix (Fin n) (Fin n) ℝ) →L[ℝ]
    Matrix (Fin (m+n)) (Fin (m+n)) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P => blocks P.1 0 0 P.2
      map_add' := by intros; simp [blocks_add]
      map_smul' := by intros; simp [blocks_smul] }

theorem diagBlocks_apply (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    diagBlocks (U, V) = blocks U 0 0 V := rfl

theorem diagBlocks_psd {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.PosSemidef) (hV : V.PosSemidef) : (diagBlocks (U,V)).PosSemidef := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hU.nonneg
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hV.nonneg
  simpa [diagBlocks_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    blocks_transpose, blocks_mul] using posSemidef_conjTranspose_mul_self (blocks A 0 0 B)

theorem diagBlocks_mono {U U' : Matrix (Fin m) (Fin m) ℝ} {V V' : Matrix (Fin n) (Fin n) ℝ}
    (hu : U ≤ U') (hv : V ≤ V') : diagBlocks (U,V) ≤ diagBlocks (U',V') := by
  rw [Matrix.le_iff, ← map_sub]
  exact diagBlocks_psd (Matrix.le_iff.mp hu) (Matrix.le_iff.mp hv)

/-- The real-linear Jordan–Wielandt symmetric dilation. -/
def dilation : Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin (m+n)) (Fin (m+n)) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => blocks 0 A Aᵀ 0
      map_add' := by intros; simp [blocks_add]
      map_smul' := by intros; simp [blocks_smul] }

variable (A : Matrix (Fin m) (Fin n) ℝ)

theorem dilation_apply : dilation A = blocks 0 A Aᵀ 0 := rfl

theorem dilation_hermitian : (dilation A).IsHermitian := by
  simp [IsHermitian, dilation_apply, conjTranspose_eq_transpose_of_trivial, blocks_transpose]

theorem dilation_sq : dilation A * dilation A = diagBlocks (A * Aᵀ, Aᵀ * A) := by
  simp [dilation_apply, diagBlocks_apply, blocks_mul]

@[simp] theorem norm_dilation : ‖dilation A‖ = ‖A‖ := by
  have h := l2_opNorm_conjTranspose_mul_self (dilation A)
  rw [(dilation_hermitian A).eq, dilation_sq, diagBlocks_apply, norm_blocks_diag] at h
  have hA := l2_opNorm_conjTranspose_mul_self A
  have ht := l2_opNorm_conjTranspose_mul_self Aᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at ht
  rw [conjTranspose_eq_transpose_of_trivial] at ht hA
  rw [ht, hA, max_self] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [sq] using h.symm)

/-- Changing the sign on one summand conjugates the dilation to its negative. -/
private theorem charpoly_neg_dilation : (-dilation A).charpoly = (dilation A).charpoly := by
  let J := blocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℝ)
  have h₁ : J * (dilation A * J) = -dilation A := by
    rw [← map_neg]
    simp [J, dilation_apply, blocks_mul]
  have h₂ : dilation A * J * J = dilation A := by
    simp [J, dilation_apply, blocks_mul]
  simpa only [h₁, h₂] using charpoly_mul_comm J (dilation A * J)

theorem norm_le_top_dilation (h : 0 < m+n) :
    ‖A‖ ≤ matrixLargestEigenvalue h (dilation A) := by
  have hD := dilation_hermitian A
  have he := (hD.neg.eigenvalues_eq_eigenvalues_iff hD).mpr (charpoly_neg_dilation A)
  have htop : matrixLargestEigenvalue h (-dilation A) = matrixLargestEigenvalue h (dilation A) := by
    rw [matrixLargestEigenvalue_of_isHermitian h hD.neg, matrixLargestEigenvalue_of_isHermitian h hD]
    let i : Fin (Fintype.card (Fin (m+n))) := ⟨0, by simpa using h⟩
    have he' := congrFun he (Fintype.equivOfCardEq (Fintype.card_fin _) i)
    simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply] at he'
    exact he'
  simpa only [htop, max_self, norm_dilation] using matrix_norm_le_max_largestEigenvalue_neg h hD

end Dilation

section Realification

private def realPart (M : Matrix (Fin m) (Fin n) ℂ) :=
  Matrix.of fun i j => (M i j).re

private def imagPart (M : Matrix (Fin m) (Fin n) ℂ) :=
  Matrix.of fun i j => (M i j).im

/-- Complex matrices acting on real and imaginary parts, as a continuous real-linear map. -/
def realify : Matrix (Fin m) (Fin n) ℂ →L[ℝ] Matrix (Fin (m+m)) (Fin (n+n)) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => blocks (realPart M) (-imagPart M) (imagPart M) (realPart M)
      map_add' := by
        intro M N
        rw [blocks_add]
        congr 1; ext i j; simp [imagPart, add_comm]
      map_smul' := by
        intro r M
        change _ = r • blocks _ _ _ _
        rw [blocks_smul]
        congr 1 <;> ext i j <;> simp [realPart, imagPart] }

variable (M : Matrix (Fin m) (Fin n) ℂ)

theorem realify_apply :
    realify M = blocks (M.map Complex.re) (-(M.map Complex.im))
      (M.map Complex.im) (M.map Complex.re) := rfl

theorem realify_mul (N : Matrix (Fin n) (Fin p) ℂ) :
    realify (M * N) = realify M * realify N := by
  rw [realify_apply, realify_apply, realify_apply, blocks_mul]
  congr 1 <;> ext i j <;>
    simp [Matrix.mul_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Finset.sum_add_distrib, sub_eq_add_neg, add_comm]

theorem realify_adjoint : realify Mᴴ = (realify M)ᵀ := by
  rw [realify_apply, realify_apply, blocks_transpose]
  congr 1; ext i j; simp

theorem trace_realify (V : Matrix (Fin n) (Fin n) ℂ) :
    trace (realify V) = 2 * (trace V).re := by
  rw [realify_apply, trace_blocks, two_mul]
  simp [trace, Complex.re_sum]

theorem realify_psd {V : Matrix (Fin n) (Fin n) ℂ} (h : V.PosSemidef) :
    (realify V).PosSemidef := by
  obtain ⟨T,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [star_eq_conjTranspose, realify_mul, realify_adjoint, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self _

theorem realify_mono {U V : Matrix (Fin n) (Fin n) ℂ} (h : U ≤ V) :
    realify U ≤ realify V := by
  rw [Matrix.le_iff, ← map_sub]
  exact realify_psd (Matrix.le_iff.mp h)

private def coords (x : Fin n → ℂ) : Fin (n+n) → ℝ :=
  joinVec (fun i => (x i).re) (fun i => (x i).im)

private theorem coords_surj (y : Fin (n+n) → ℝ) : ∃ x : Fin n → ℂ, y = coords x := by
  obtain ⟨u,v,rfl⟩ := join_surj (a := n) (b := n) y
  exact ⟨fun i => ⟨u i,v i⟩, rfl⟩

private theorem size_coords (x : Fin n → ℂ) : size₂ (coords x) = size₂ x := by
  apply (sq_eq_sq₀ (size_nn _) (size_nn _)).mp
  rw [coords, size_join, size_sq, size_sq, size_sq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private theorem realify_mv (x : Fin n → ℂ) :
    realify M *ᵥ coords x = coords (M *ᵥ x) := by
  rw [realify_apply, coords, blocks_apply, coords]
  congr 1 <;> funext i <;>
    simp [mulVec, dotProduct, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Finset.sum_add_distrib, sub_eq_add_neg, add_comm]

@[simp] theorem norm_realify : ‖realify M‖ = ‖M‖ := by
  apply le_antisymm
  · apply op_le _ (norm_nonneg _)
    intro y
    obtain ⟨x,rfl⟩ := coords_surj (n := n) y
    rw [realify_mv, size_coords, size_coords]
    exact size_mv M x
  · apply op_le _ (norm_nonneg _)
    intro x
    simpa only [realify_mv, size_coords] using size_mv (realify M) (coords x)

end Realification

section Probability

variable {Ω : Type*} [MeasurableSpace Ω]

-- Use the same Borel measurable structure as RMT.MatrixBernsteinIndependent.
local instance {𝕜 : Type} [RCLike 𝕜] :
    MeasurableSpace (Matrix (Fin m) (Fin n) 𝕜) := borel _
local instance {𝕜 : Type} [RCLike 𝕜] :
    BorelSpace (Matrix (Fin m) (Fin n) 𝕜) := ⟨rfl⟩

private theorem gram_integrable {𝕜 : Type} [RCLike 𝕜] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Matrix (Fin m) (Fin n) 𝕜} {L : ℝ}
    (hx : AEStronglyMeasurable X μ) (hb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ L) :
    Integrable (fun ω => X ω * (X ω)ᴴ) μ ∧ Integrable (fun ω => (X ω)ᴴ * X ω) μ := by
  have hc : Continuous (fun A : Matrix (Fin m) (Fin n) 𝕜 => A) := continuous_id
  constructor
  · refine Integrable.of_bound ((hc.matrix_mul hc.matrix_conjTranspose).comp_aestronglyMeasurable
      hx) (L * L) ?_
    filter_upwards [hb] with ω hω
    exact (l2_opNorm_mul _ _).trans (by
      rw [l2_opNorm_conjTranspose]; exact mul_self_le_mul_self (norm_nonneg _) hω)
  · refine Integrable.of_bound ((hc.matrix_conjTranspose.matrix_mul hc).comp_aestronglyMeasurable
      hx) (L * L) ?_
    filter_upwards [hb] with ω hω
    rw [l2_opNorm_conjTranspose_mul_self]
    exact mul_self_le_mul_self (norm_nonneg _) hω

section Real

variable (X : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L t : ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hi : iIndepFun X μ) (hm : ∀ i, AEStronglyMeasurable (X i) μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hL : 0 ≤ L) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    (hu : (∑ i, ∫ ω, X i ω * (X i ω)ᵀ ∂μ) ≤ U)
    (hv : (∑ i, ∫ ω, (X i ω)ᵀ * X i ω ∂μ) ≤ V)
    (hp : 0 < max ‖U‖ ‖V‖) (ht : Real.sqrt (max ‖U‖ ‖V‖) + L / 3 ≤ t)

include hm hb in
private theorem dilation_moments :
    (∀ i, Integrable (fun ω => (dilation (X i ω)) ^ 2) μ) ∧
    matrixBernsteinVarianceMatrix μ (fun i ω => dilation (X i ω)) =
      diagBlocks (∑ i, ∫ ω, X i ω * (X i ω)ᵀ ∂μ, ∑ i, ∫ ω, (X i ω)ᵀ * X i ω ∂μ) := by
  have hg (i : Fin N) := gram_integrable (hm i) (hb i)
  simp only [conjTranspose_eq_transpose_of_trivial] at hg
  simp only [matrixBernsteinVarianceMatrix, pow_two, dilation_sq]
  constructor
  · exact fun i => diagBlocks.integrable_comp ((hg i).1.prodMk (hg i).2)
  · rw [prod_mk_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [diagBlocks.integral_comp_comm ((hg i).1.prodMk (hg i).2), integral_pair (hg i).1 (hg i).2]

include hi hm hz hL hb hu hv hp ht

private theorem real_tails :
    (μ {ω | t ≤ ‖∑ i, X i ω‖}).toReal ≤
      8 * ((trace U + trace V) / max ‖U‖ ‖V‖) *
        Real.exp (-(t ^ 2 / 2) / (max ‖U‖ ‖V‖ + L * t / 3)) ∧
    (μ {ω | t ≤ ‖∑ i, X i ω‖}).toReal ≤
      4 * ((trace U + trace V) / max ‖U‖ ‖V‖) *
        Real.exp (-(t ^ 2 / 2) / (max ‖U‖ ‖V‖ + L * t / 3)) := by
  have hn : 0 < m+n := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp [Subsingleton.elim U 0, Subsingleton.elim V 0] at hp
  let Y := fun i ω => dilation (X i ω)
  have hy : MatrixBernsteinIndependent Y μ :=
    hi.comp (fun _ => dilation) (fun _ => dilation.continuous.borel_measurable)
  have hiX (i : Fin N) : Integrable (X i) μ := Integrable.of_bound (hm i) L (hb i)
  have hiY (i : Fin N) : Integrable (Y i) μ := dilation.integrable_comp (hiX i)
  have hzY (i : Fin N) : ∫ ω, Y i ω ∂μ = 0 := by
    simpa only [hz, map_zero] using dilation.integral_comp_comm (hiX i)
  have hh (i : Fin N) : ∀ᵐ ω ∂μ, (Y i ω).IsHermitian := .of_forall fun ω => dilation_hermitian _
  have hby (i : Fin N) : ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ L := by simpa only [Y, norm_dilation] using hb i
  have hu0 : U.PosSemidef := by
    refine Matrix.nonneg_iff_posSemidef.mp (le_trans ?_ hu)
    apply Finset.sum_nonneg
    intro i _
    apply integral_nonneg
    intro ω
    apply Matrix.nonneg_iff_posSemidef.mpr
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_self_mul_conjTranspose (X i ω))
  have hv0 : V.PosSemidef := by
    refine Matrix.nonneg_iff_posSemidef.mp (le_trans ?_ hv)
    apply Finset.sum_nonneg
    intro i _
    apply integral_nonneg
    intro ω
    apply Matrix.nonneg_iff_posSemidef.mpr
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self (X i ω))
  have hnV : ‖diagBlocks (U,V)‖ = max ‖U‖ ‖V‖ := norm_blocks_diag _ _
  have htr : trace (diagBlocks (U,V)) = trace U + trace V := trace_blocks ..
  obtain ⟨hsq, hvar⟩ := dilation_moments X μ hm hb
  have hle : matrixBernsteinVarianceMatrix μ Y ≤ diagBlocks (U,V) :=
    hvar.le.trans (diagBlocks_mono hu hv)
  rw [← hnV] at hp ht
  have hsum (ω : Ω) : matrixBernsteinSum Y ω = dilation (∑ i, X i ω) := by
    rw [map_sum]; rfl
  constructor
  · have h := IntrinsicBernstein.norm_intrinsic hn Y μ hy (diagBlocks_psd hu0 hv0) hle hp
      hL ht hiY hsq hzY hh hby
    simpa only [hsum, norm_dilation, hnV, htr] using h
  · have h := IntrinsicBernstein.upperTail_intrinsic hn Y μ hy (diagBlocks_psd hu0 hv0) hle hp
      hL ht hiY hsq hzY hh hby
    rw [hnV, htr] at h
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) h
    intro ω hω
    change t ≤ matrixLargestEigenvalue hn (matrixBernsteinSum Y ω)
    rw [hsum]
    exact le_trans hω (norm_le_top_dilation _ hn)

/-- Real rectangular Bernstein by direct application of the two-sided norm theorem. -/
theorem real_rectangular :
    (μ {ω | t ≤ ‖∑ i, X i ω‖}).toReal ≤
      8 * ((trace U + trace V) / max ‖U‖ ‖V‖) *
        Real.exp (-(t ^ 2 / 2) / (max ‖U‖ ‖V‖ + L * t / 3)) :=
  (real_tails X μ hi hm hz hL hb hu hv hp ht).1

/-- On a dilation the positive tail suffices, halving the prefactor. -/
theorem real_rectangular_sharp :
    (μ {ω | t ≤ ‖∑ i, X i ω‖}).toReal ≤
      4 * ((trace U + trace V) / max ‖U‖ ‖V‖) *
        Real.exp (-(t ^ 2 / 2) / (max ‖U‖ ‖V‖ + L * t / 3)) :=
  (real_tails X μ hi hm hz hL hb hu hv hp ht).2

end Real

/-- The intrinsic dimension of the pair of complex variance proxies. -/
def intrinsicDim (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ((trace U).re + (trace V).re) / max ‖U‖ ‖V‖

/-- Intrinsic Bernstein for independent centered complex rectangular matrices.
Both variance inequalities use the Loewner order. No symmetry assumption is needed. -/
theorem complex_rectangular (X : Fin N → Ω → Matrix (Fin m) (Fin n) ℂ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L t : ℝ}
    {U : Matrix (Fin m) (Fin m) ℂ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hi : iIndepFun X μ) (hm : ∀ i, AEStronglyMeasurable (X i) μ)
    (hz : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hL : 0 ≤ L) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L)
    (hu : (∑ i, ∫ ω, X i ω * (X i ω)ᴴ ∂μ) ≤ U)
    (hv : (∑ i, ∫ ω, (X i ω)ᴴ * X i ω ∂μ) ≤ V)
    (hp : 0 < max ‖U‖ ‖V‖) (ht : Real.sqrt (max ‖U‖ ‖V‖) + L / 3 ≤ t) :
    (μ {ω | t ≤ ‖∑ i, X i ω‖}).toReal ≤
      8 * intrinsicDim U V * Real.exp (-(t ^ 2 / 2) / (max ‖U‖ ‖V‖ + L * t / 3)) := by
  let Y := fun i ω => realify (X i ω)
  have hiY : iIndepFun Y μ :=
    hi.comp (fun _ => realify) (fun _ => realify.continuous.borel_measurable)
  have hmY (i : Fin N) : AEStronglyMeasurable (Y i) μ :=
    realify.continuous.comp_aestronglyMeasurable (hm i)
  have hzY (i : Fin N) : ∫ ω, Y i ω ∂μ = 0 := by
    simpa only [hz, map_zero] using
      realify.integral_comp_comm (Integrable.of_bound (hm i) L (hb i))
  have hbY (i : Fin N) : ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ L := by simpa only [Y, norm_realify] using hb i
  have hg (i : Fin N) := gram_integrable (hm i) (hb i)
  have huY : (∑ i, ∫ ω, Y i ω * (Y i ω)ᵀ ∂μ) ≤ realify U := by
    refine le_trans (le_of_eq ?_) (realify_mono hu)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [realify_mul, realify_adjoint, Y] using realify.integral_comp_comm (hg i).1
  have hvY : (∑ i, ∫ ω, (Y i ω)ᵀ * Y i ω ∂μ) ≤ realify V := by
    refine le_trans (le_of_eq ?_) (realify_mono hv)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [realify_mul, realify_adjoint, Y] using realify.integral_comp_comm (hg i).2
  have h := real_rectangular_sharp Y μ hiY hmY hzY hL hbY huY hvY
    (by simpa only [norm_realify] using hp) (t := t) (by simpa only [norm_realify] using ht)
  have hsum (ω : Ω) : ∑ i, Y i ω = realify (∑ i, X i ω) := (map_sum realify _ _).symm
  simp only [hsum, norm_realify, trace_realify] at h
  refine h.trans_eq ?_
  unfold intrinsicDim
  ring

section Phases

private theorem weighted_grams (z : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    (z • A) * (z • A)ᴴ = (‖z‖ ^ 2) • (A * Aᴴ) ∧
    (z • A)ᴴ * (z • A) = (‖z‖ ^ 2) • (Aᴴ * A) := by
  have h {p : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) :
      (z * star z) • B = (‖z‖ ^ 2) • B := by
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star z) z, h]
  exact ⟨rfl,rfl⟩

variable (Z : Fin N → Ω → ℂ) (μ : Measure Ω) [IsProbabilityMeasure μ] {L t : ℝ}
    {U : Matrix (Fin m) (Fin m) ℂ} {V : Matrix (Fin n) (Fin n) ℂ}

/-- Random coefficients. Independence is across pairs. Within a pair, only
centering of the product is required. Real matrices can be mapped by Complex.ofReal. -/
theorem phase_weighted (A : Fin N → Ω → Matrix (Fin m) (Fin n) ℂ)
    (hi : iIndepFun (fun i ω => (Z i ω, A i ω)) μ)
    (hmZ : ∀ i, AEStronglyMeasurable (Z i) μ) (hmA : ∀ i, AEStronglyMeasurable (A i) μ)
    (hz : ∀ i, ∫ ω, (Z i ω - 1) • A i ω ∂μ = 0)
    (hL : 0 ≤ L) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω - 1‖ * ‖A i ω‖ ≤ L)
    (hu : (∑ i, ∫ ω, (‖Z i ω - 1‖ ^ 2) • (A i ω * (A i ω)ᴴ) ∂μ) ≤ U)
    (hv : (∑ i, ∫ ω, (‖Z i ω - 1‖ ^ 2) • ((A i ω)ᴴ * A i ω) ∂μ) ≤ V)
    (hp : 0 < max ‖U‖ ‖V‖) (ht : Real.sqrt (max ‖U‖ ‖V‖) + L / 3 ≤ t) :
    (μ {ω | t ≤ ‖∑ i, (Z i ω - 1) • A i ω‖}).toReal ≤
      8 * intrinsicDim U V * Real.exp (-(t ^ 2 / 2) / (max ‖U‖ ‖V‖ + L * t / 3)) := by
  let f := fun x : ℂ × Matrix (Fin m) (Fin n) ℂ => (x.1 - 1) • x.2
  have hf : Continuous f := (continuous_fst.sub continuous_const).smul continuous_snd
  refine complex_rectangular (fun i ω => (Z i ω - 1) • A i ω) μ
    (hi.comp (fun _ => f) (fun _ => hf.measurable)) (fun i =>
      hf.comp_aestronglyMeasurable ((hmZ i).prodMk (hmA i))) hz hL ?_ ?_ ?_ hp ht
  · simpa only [norm_smul] using hb
  · simpa only [(weighted_grams _ _).1] using hu
  · simpa only [(weighted_grams _ _).2] using hv

/-- Fixed coefficients. A phase of mean one centers the summand, and each
Gram matrix is weighted by the scalar second moment of the centered phase. -/
theorem phase_weighted_fixed (A : Fin N → Matrix (Fin m) (Fin n) ℂ)
    (hi : iIndepFun Z μ) (hm : ∀ i, Integrable (Z i) μ)
    (hz : ∀ i, ∫ ω, Z i ω ∂μ = 1)
    (hL : 0 ≤ L) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω - 1‖ * ‖A i‖ ≤ L)
    (hu : (∑ i, (∫ ω, ‖Z i ω - 1‖ ^ 2 ∂μ) • (A i * (A i)ᴴ)) ≤ U)
    (hv : (∑ i, (∫ ω, ‖Z i ω - 1‖ ^ 2 ∂μ) • ((A i)ᴴ * A i)) ≤ V)
    (hp : 0 < max ‖U‖ ‖V‖) (ht : Real.sqrt (max ‖U‖ ‖V‖) + L / 3 ≤ t) :
    (μ {ω | t ≤ ‖∑ i, (Z i ω - 1) • A i‖}).toReal ≤
      8 * intrinsicDim U V * Real.exp (-(t ^ 2 / 2) / (max ‖U‖ ‖V‖ + L * t / 3)) := by
  refine phase_weighted Z μ (fun i _ => A i) ?_ (fun i => (hm i).aestronglyMeasurable)
    (fun _ => aestronglyMeasurable_const) ?_ hL hb ?_ ?_ hp ht
  · exact hi.comp (fun i z => (z, A i)) (fun _ => measurable_id.prodMk measurable_const)
  · intro i
    rw [integral_smul_const, integral_sub (hm i) (integrable_const _), hz]
    simp
  · simpa only [integral_smul_const] using hu
  · simpa only [integral_smul_const] using hv

end Phases

section RealCoefficients

/-- Entrywise inclusion of real matrices into complex matrices is isometric. -/
def complexify : Matrix (Fin m) (Fin n) ℝ →ₗᵢ[ℝ] Matrix (Fin m) (Fin n) ℂ where
  toFun A := A.map Complex.ofReal
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp [Complex.real_smul]
  norm_map' A := by
    change ‖A.map Complex.ofReal‖ = ‖A‖
    rw [← norm_realify, realify_apply]
    have hr : (A.map Complex.ofReal).map Complex.re = A := by ext; simp
    have hi : (A.map Complex.ofReal).map Complex.im = 0 := by ext; simp
    rw [hr, hi, neg_zero, norm_blocks_diag, max_self]

theorem complexify_mul (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    complexify (A * B) = complexify A * complexify B := by
  change (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal
  ext i j
  simp [Matrix.mul_apply]

theorem complexify_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    complexify Aᵀ = (complexify A)ᴴ := by
  change Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᴴ
  ext i j
  simp

theorem complexify_mono {U V : Matrix (Fin n) (Fin n) ℝ} (h : U ≤ V) :
    complexify U ≤ complexify V := by
  rw [Matrix.le_iff, ← map_sub]
  obtain ⟨T,hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.le_iff.mp h).nonneg
  rw [hT, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, complexify_mul,
    complexify_transpose]
  exact posSemidef_conjTranspose_mul_self _

theorem trace_complexify (U : Matrix (Fin n) (Fin n) ℝ) :
    (trace (complexify U)).re = trace U := by
  change (trace (U.map Complex.ofReal)).re = trace U
  simp [trace, Complex.re_sum]

variable (Z : Fin N → Ω → ℂ) (μ : Measure Ω) [IsProbabilityMeasure μ] {L t : ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}

/-- Phase-weighted random real coefficients with real variance proxies. -/
theorem phase_weighted_real (A : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
    (hi : iIndepFun (fun i ω => (Z i ω, A i ω)) μ)
    (hmZ : ∀ i, AEStronglyMeasurable (Z i) μ) (hmA : ∀ i, AEStronglyMeasurable (A i) μ)
    (hz : ∀ i, ∫ ω, (Z i ω - 1) • complexify (A i ω) ∂μ = 0)
    (hL : 0 ≤ L) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω - 1‖ * ‖A i ω‖ ≤ L)
    (hu : (∑ i, ∫ ω, (‖Z i ω - 1‖ ^ 2) • (A i ω * (A i ω)ᵀ) ∂μ) ≤ U)
    (hv : (∑ i, ∫ ω, (‖Z i ω - 1‖ ^ 2) • ((A i ω)ᵀ * A i ω) ∂μ) ≤ V)
    (hp : 0 < max ‖U‖ ‖V‖) (ht : Real.sqrt (max ‖U‖ ‖V‖) + L / 3 ≤ t) :
    (μ {ω | t ≤ ‖∑ i, (Z i ω - 1) • complexify (A i ω)‖}).toReal ≤
      8 * ((trace U + trace V) / max ‖U‖ ‖V‖) *
        Real.exp (-(t ^ 2 / 2) / (max ‖U‖ ‖V‖ + L * t / 3)) := by
  have h := phase_weighted Z μ (fun i ω => complexify (A i ω)) (U := complexify U)
    (V := complexify V) (t := t)
    (hi.comp (fun _ x => (x.1, complexify x.2))
      (fun _ => measurable_fst.prodMk (complexify.continuous.measurable.comp measurable_snd)))
    hmZ (fun i => complexify.continuous.comp_aestronglyMeasurable (hmA i)) hz hL
    (by simpa only [LinearIsometry.norm_map] using hb)
    (by simpa only [map_sum, ← LinearIsometry.integral_comp_comm, map_smul, complexify_mul,
          complexify_transpose] using complexify_mono hu)
    (by simpa only [map_sum, ← LinearIsometry.integral_comp_comm, map_smul, complexify_mul,
          complexify_transpose] using complexify_mono hv)
    (by simpa only [LinearIsometry.norm_map] using hp)
    (by simpa only [LinearIsometry.norm_map] using ht)
  simpa only [intrinsicDim, trace_complexify, LinearIsometry.norm_map] using h

/-- Phase-weighted fixed real coefficients with real variance proxies. -/
theorem phase_weighted_fixed_real (A : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (hi : iIndepFun Z μ) (hm : ∀ i, Integrable (Z i) μ)
    (hz : ∀ i, ∫ ω, Z i ω ∂μ = 1)
    (hL : 0 ≤ L) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω - 1‖ * ‖A i‖ ≤ L)
    (hu : (∑ i, (∫ ω, ‖Z i ω - 1‖ ^ 2 ∂μ) • (A i * (A i)ᵀ)) ≤ U)
    (hv : (∑ i, (∫ ω, ‖Z i ω - 1‖ ^ 2 ∂μ) • ((A i)ᵀ * A i)) ≤ V)
    (hp : 0 < max ‖U‖ ‖V‖) (ht : Real.sqrt (max ‖U‖ ‖V‖) + L / 3 ≤ t) :
    (μ {ω | t ≤ ‖∑ i, (Z i ω - 1) • complexify (A i)‖}).toReal ≤
      8 * ((trace U + trace V) / max ‖U‖ ‖V‖) *
        Real.exp (-(t ^ 2 / 2) / (max ‖U‖ ‖V‖ + L * t / 3)) := by
  have h := phase_weighted_fixed Z μ (fun i => complexify (A i)) hi hm hz hL
    (U := complexify U) (V := complexify V) (t := t)
    (by simpa only [LinearIsometry.norm_map] using hb)
    (by simpa only [map_sum, map_smul, complexify_mul, complexify_transpose] using complexify_mono hu)
    (by simpa only [map_sum, map_smul, complexify_mul, complexify_transpose] using complexify_mono hv)
    (by simpa only [LinearIsometry.norm_map] using hp)
    (by simpa only [LinearIsometry.norm_map] using ht)
  simpa only [intrinsicDim, trace_complexify, LinearIsometry.norm_map] using h

end RealCoefficients

end Probability

section Whitening

open ContinuousLinearMap

variable {𝕜 G S : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [CompleteSpace G] [CompleteSpace S]

/-- The golden ratio. -/
def φ : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_sq : φ ^ 2 = (3 + Real.sqrt 5) / 2 := by
  unfold φ
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem phi_nonneg : 0 ≤ φ := by unfold φ; positivity

private theorem golden_bound (a b : ℝ) :
    2 * a ^ 2 + 2 * a * b + b ^ 2 ≤ φ ^ 2 * (a ^ 2 + b ^ 2) := by
  have hp : φ ^ 2 = φ + 1 := by rw [phi_sq]; unfold φ; ring
  have h := mul_nonneg phi_nonneg (sq_nonneg ((φ - 1) * a - b))
  have hc : φ * (φ - 1) = 1 := by nlinarith
  rw [hp]
  linear_combination h + ((φ - 1) * a ^ 2 - 2 * a * b) * hc

variable (K : S →L[𝕜] G)

/-- The whitened block operator with rows (I, −K) and (K*, I − K*K). -/
def M₀ : WithLp 2 (G × S) →L[𝕜] WithLp 2 (G × S) :=
  let g := WithLp.fstL 2 𝕜 G S
  let s := WithLp.sndL 2 𝕜 G S
  let u := g - K ∘L s
  (WithLp.prodContinuousLinearEquiv 2 𝕜 G S).symm.toContinuousLinearMap ∘L
    u.prod (s + adjoint K ∘L u)

/-- The inverse, with rows (I − KK*, K) and (−K*, I). -/
def Q : WithLp 2 (G × S) →L[𝕜] WithLp 2 (G × S) :=
  let g := WithLp.fstL 2 𝕜 G S
  let s := WithLp.sndL 2 𝕜 G S
  let v := s - adjoint K ∘L g
  (WithLp.prodContinuousLinearEquiv 2 𝕜 G S).symm.toContinuousLinearMap ∘L
    (g + K ∘L v).prod v

theorem M₀_apply (x : WithLp 2 (G × S)) :
    M₀ K x = WithLp.toLp 2 (x.fst - K x.snd, x.snd + adjoint K (x.fst - K x.snd)) := rfl

theorem Q_apply (x : WithLp 2 (G × S)) :
    Q K x = WithLp.toLp 2 (x.fst + K (x.snd - adjoint K x.fst), x.snd - adjoint K x.fst) := rfl

theorem M₀_comp_Q : M₀ K ∘L Q K = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  simp [M₀_apply, Q_apply]
  rfl

theorem Q_comp_M₀ : Q K ∘L M₀ K = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  simp [M₀_apply, Q_apply]
  rfl

/-- Set u = g − Ks. Expanding ‖s + K*u‖² and ‖Ks + u‖² gives the
same mixed term, so only the difference ‖K*u‖² − ‖Ks‖² remains. -/
private theorem saddle_sq (hK : ‖K‖ ≤ 1) (g : G) (s : S) :
    ‖g - K s‖ ^ 2 + ‖s + adjoint K (g - K s)‖ ^ 2 ≤ φ ^ 2 * (‖g‖ ^ 2 + ‖s‖ ^ 2) := by
  let u := g - K s
  have hs : ‖K s‖ ≤ ‖s‖ := by
    exact (K.le_opNorm s).trans (by simpa using mul_le_mul_of_nonneg_right hK (norm_nonneg s))
  have hu : ‖adjoint K u‖ ≤ ‖g‖ + ‖K s‖ := calc
    _ ≤ ‖adjoint K‖ * ‖u‖ := (adjoint K).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (by simpa using hK) (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact norm_sub_le _ _
  have hid := norm_add_sq (𝕜 := 𝕜) (K s) u
  rw [show K s + u = g by dsimp [u]; abel] at hid
  change ‖u‖ ^ 2 + ‖s + adjoint K u‖ ^ 2 ≤ _
  rw [norm_add_sq (𝕜 := 𝕜), adjoint_inner_right]
  apply le_trans _ (golden_bound ‖g‖ ‖s‖)
  nlinarith only [hid, pow_le_pow_left₀ (norm_nonneg _) hu 2,
    mul_le_mul_of_nonneg_left hs (norm_nonneg g)]

theorem norm_M₀_le (hK : ‖K‖ ≤ 1) : ‖M₀ K‖ ≤ φ := by
  apply opNorm_le_bound _ phi_nonneg
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg phi_nonneg (norm_nonneg _))).mp
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  exact saddle_sq K hK x.fst x.snd

theorem norm_Q_le (hK : ‖K‖ ≤ 1) : ‖Q K‖ ≤ φ := by
  apply opNorm_le_bound _ phi_nonneg
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg phi_nonneg (norm_nonneg _))).mp
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, add_comm,
    add_comm (‖x.fst‖ ^ 2)]
  have h := saddle_sq (adjoint K) (by simpa using hK) x.snd x.fst
  rw [adjoint_adjoint] at h
  exact h

/-- Lemma 4.1. The whitened saddle-point operator has condition number at most φ². -/
theorem whitening_condition (hK : ‖K‖ ≤ 1) :
    ‖M₀ K‖ * ‖Q K‖ ≤ (3 + Real.sqrt 5) / 2 := by
  rw [← phi_sq, sq]
  exact mul_le_mul (norm_M₀_le K hK) (norm_Q_le K hK) (norm_nonneg _) phi_nonneg

end Whitening

end ComplexMatrixBernstein

end
