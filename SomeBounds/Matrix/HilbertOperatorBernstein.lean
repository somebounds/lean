import SomeBounds.Matrix.MatBernIntrinsic
import SomeBounds.Analysis.MeasurableFeatureMap
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Bernstein inequalities on a real Hilbert space

We use the intrinsic trace argument of Tropp (2015) with a fixed variance
scale, so finite sections can be passed to the limit as in Minsker (2017).
The application to regularized covariance operators uses the embedding
hypothesis of Fischer and Steinwart (2020), Lemma 6.8.
-/

noncomputable section

open Matrix RMT MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace Topology

namespace HilbertOperatorBernstein

section Finite
open IntrinsicBernstein
variable {n : ℕ}

/-- The trace estimate with any positive upper bound on the spectral norm.
In particular the compressed matrix may vanish. -/
private theorem trace_bound {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosSemidef) (g : ℝ)
    {v : ℝ} (hv : 0 < v) (hm : ‖V‖ ≤ v) :
    trace (NormedSpace.exp (g • V)) - n ≤ trace V / v * (Real.exp (g * v) - 1) := by
  rw [trace_exp_smul_eq_spectral hV.isHermitian, trace_eq_spectral hV.isHermitian]
  unfold spectralTrace
  have hcard : (n : ℝ) = ∑ _i : Fin (Fintype.card (Fin n)), (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  set l := hV.isHermitian.eigenvaluesToEuclideanLin i
  have hl0 : 0 ≤ l := eig_nonneg hV i
  have hlv : l ≤ v := (eigenvaluesToEuclideanLin_le_norm hV.isHermitian i).trans hm
  set θ := l / v
  have hθ0 : 0 ≤ θ := div_nonneg hl0 hv.le
  have hθ1 : θ ≤ 1 := (div_le_one hv).mpr hlv
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (g * v))
    (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
  have e : (1 - θ) • (0 : ℝ) + θ • (g * v) = g * l := by
    simp only [smul_eq_mul, mul_zero, zero_add, θ]; field_simp
  rw [e] at hconv
  simp only [smul_eq_mul, Real.exp_zero, mul_one, id] at hconv ⊢
  linarith

/-- `ψ(a) ≥ e^a/2` for `a ≥ 2`. -/
theorem exp_le_two_psi {a : ℝ} (ha : 2 ≤ a) : Real.exp a ≤ 2 * (Real.exp a - a - 1) := by
  have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ a) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  nlinarith [sq_nonneg (a - 2), mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg a)]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Intrinsic upper tail at Chernoff parameter times threshold at least two. -/
theorem upperTail_intrinsic (hn : 0 < n) {N : ℕ} (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ} {Vb : Matrix (Fin n) (Fin n) ℝ}
    (h_independent : MatrixBernsteinIndependent X μ)
    (hVb : Vb.PosSemidef) (hVle : matrixBernsteinVarianceMatrix μ X ≤ Vb)
    {v : ℝ} (hσ : 0 < v) (hm : ‖Vb‖ ≤ v)
    (hK : 0 ≤ K) (ht0 : 0 ≤ t) (ht : 2 ≤ t ^ 2 / (v + K * t / 3))
    (h_integrable : ∀ i, Integrable (X i) μ)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
      2 * (trace Vb / v) * Real.exp (-(t ^ 2 / 2) / (v + K * t / 3)) := by
  set V := matrixBernsteinVarianceMatrix μ X
  set l := matrixBernsteinOptimizingLambda v K t
  have hl0 : 0 ≤ l := matrixBernsteinOptimizingLambda_nonneg hσ.le hK ht0
  have hden := matrixBernsteinMgfRate_den_optimizingLambda_pos (σ_sq := v) hσ hK ht0
  set g := matrixBernsteinMgfRate K l
  -- `E tr exp(lS) ≤ tr exp(gV)` (shared library)
  have htrace_int := matrixBernstein_trace_exp_integrable_of_summands_integrable_norm_bound_isHermitian_ae
    (l := l) h_integrable hX_symmetric h_norm_bound
  have h_exp_int : ∀ i, Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ := fun i =>
    matrixBernsteinIndividual_exp_integrable_of_integrable_norm_bound i (h_integrable i)
      (h_norm_bound i)
  have hg0 : 0 ≤ g := matrixBernsteinMgfRate_nonneg hden.le
  have hmgf0 : matrixBernsteinTraceMgf μ X l ≤ trace (NormedSpace.exp (g • V)) :=
    matrixBernsteinTraceMgf_le_of_lieb_recursion_and_individual_mgf_bounds μ X
      (fun i => matrixBernsteinIndividualMgf_posDef_of_ae_isHermitian i (hX_symmetric i)
        (h_exp_int i))
      h_square_integrable hX_symmetric
      (matrixBernstein_lieb_recursion_of_independent μ X h_independent h_integrable hX_symmetric
        h_norm_bound htrace_int)
      (matrixBernsteinIndividualMgf_bounds_of_mgfRate μ X hden hK h_exp_int h_integrable
        h_square_integrable h_mean_zero hX_symmetric h_norm_bound)
  -- `tr exp(gV) ≤ tr exp(g\bar V)`
  have hVh : V.IsHermitian := matrixBernsteinVarianceMatrix_isHermitian_ae h_square_integrable hX_symmetric
  have hg_self : IsSelfAdjoint g := by rw [isSelfAdjoint_iff]; simp
  have hmgf : matrixBernsteinTraceMgf μ X l ≤ trace (NormedSpace.exp (g • Vb)) := by
    refine hmgf0.trans (Matrix.trace_exp_monotone_of_le (hVh.smul hg_self)
      (hVb.isHermitian.smul hg_self) ?_)
    rw [Matrix.le_iff] at hVle ⊢
    rw [← smul_sub]
    exact hVle.smul hg0
  have hlt : 2 ≤ l * t := by
    rw [show l * t = t ^ 2 / (v + K * t / 3) by
      simp only [l, matrixBernsteinOptimizingLambda]; ring]
    exact ht
  -- the Markov step
  set f : Ω → ℝ := fun ω => trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) -
    l * trace (matrixBernsteinSum X ω) - n
  have hS := matrixBernsteinSum_isHermitian_ae (μ := μ) hX_symmetric
  have hl_self : IsSelfAdjoint l := by rw [isSelfAdjoint_iff]; simp
  have hf0 : 0 ≤ᵐ[μ] f := hS.mono fun ω h => by
    show (0 : ℝ) ≤ f ω
    have := trace_psi_nonneg (h.smul hl_self)
    simpa only [f, trace_smul, smul_eq_mul] using this
  have hSint : Integrable (fun ω => matrixBernsteinSum X ω) μ := by
    unfold matrixBernsteinSum; exact integrable_finsetSum Finset.univ fun i _ => h_integrable i
  have htrS_int : Integrable (fun ω => trace (matrixBernsteinSum X ω)) μ := by
    have := (Matrix.traceRightMulContinuousLinearMap (1 : Matrix (Fin n) (Fin n) ℝ)).integrable_comp hSint
    simpa [Matrix.traceRightMulContinuousLinearMap_apply] using this
  have hfint : Integrable f μ := (htrace_int.sub (htrS_int.const_mul l)).sub (integrable_const _)
  have htrS0 : ∫ ω, trace (matrixBernsteinSum X ω) ∂μ = 0 := by
    have h1 := (Matrix.traceRightMulContinuousLinearMap (1 : Matrix (Fin n) (Fin n) ℝ)).integral_comp_comm hSint
    simp only [Matrix.traceRightMulContinuousLinearMap_apply, Matrix.mul_one] at h1
    rw [h1]
    unfold matrixBernsteinSum
    rw [integral_finsetSum _ fun i _ => h_integrable i]
    simp [h_mean_zero]
  have hfI : ∫ ω, f ω ∂μ ≤ trace (NormedSpace.exp (g • Vb)) - n := by
    simp only [f]
    rw [integral_sub (f := fun ω => trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) -
        l * trace (matrixBernsteinSum X ω)) (g := fun _ => (n : ℝ))
        (htrace_int.sub (htrS_int.const_mul l)) (integrable_const _),
      integral_sub (f := fun ω => trace (NormedSpace.exp (l • matrixBernsteinSum X ω)))
        (g := fun ω => l * trace (matrixBernsteinSum X ω)) htrace_int (htrS_int.const_mul l),
      integral_const_mul, htrS0, integral_const]
    simp only [mul_zero, sub_zero, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact sub_le_sub_right hmgf _
  have hψ0 : 0 < Real.exp (l * t) - l * t - 1 := by
    have := exp_le_two_psi hlt; linarith [Real.exp_pos (l * t)]
  have hE : ∀ᵐ ω ∂μ, ω ∈ matrixBernsteinUpperTailEvent hn X t →
      Real.exp (l * t) - l * t - 1 ≤ f ω := hS.mono fun ω h hω => by
    have hB := h.smul hl_self
    have hle : l * t ≤ matrixLargestEigenvalue hn (l • matrixBernsteinSum X ω) :=
      (mul_le_mul_of_nonneg_left hω hl0).trans (mul_largestEigenvalue_le_largestEigenvalue_smul hn h l)
    have := psi_le_trace hn hB (mul_nonneg hl0 ht0) hle
    simpa only [f, trace_smul, smul_eq_mul] using this
  have hmk := mul_meas_ge_le_integral_of_nonneg hf0 hfint (Real.exp (l * t) - l * t - 1)
  have hsub : (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
      μ.real {ω | Real.exp (l * t) - l * t - 1 ≤ f ω} := by
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hE.mono fun ω h hω => h hω))
  have hint := trace_bound hVb g hσ hm
  -- assemble
  have hgv : g * v - l * t = -(t ^ 2 / 2) / (v + K * t / 3) := by
    have := matrixBernstein_chernoffExponent_optimizingLambda (σ_sq := v) hσ hK ht0
    linarith
  have htwo := exp_le_two_psi hlt
  have hdim0 : 0 ≤ trace Vb / v := div_nonneg (by
    rw [trace_eq_spectral hVb.isHermitian]; unfold spectralTrace
    exact Finset.sum_nonneg fun i _ => eig_nonneg hVb i) hσ.le
  calc (μ (matrixBernsteinUpperTailEvent hn X t)).toReal
      ≤ μ.real {ω | Real.exp (l * t) - l * t - 1 ≤ f ω} := hsub
    _ ≤ (trace Vb / v * (Real.exp (g * v) - 1)) / (Real.exp (l * t) - l * t - 1) := by
        rw [le_div_iff₀ hψ0, mul_comm]
        exact hmk.trans (hfI.trans hint)
    _ ≤ (trace Vb / v * Real.exp (g * v)) / (Real.exp (l * t) / 2) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hdim0)
          (by positivity) (by linarith)
    _ = 2 * (trace Vb / v) * Real.exp (g * v - l * t) := by
        rw [Real.exp_sub]; field_simp
    _ = _ := by rw [hgv]

/-- The two-sided bound uses the same variance scale for both signs. -/
theorem norm_intrinsic (hn : 0 < n) {N : ℕ} (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ} {Vb : Matrix (Fin n) (Fin n) ℝ}
    (h_independent : MatrixBernsteinIndependent X μ)
    (hVb : Vb.PosSemidef) (hVle : matrixBernsteinVarianceMatrix μ X ≤ Vb)
    {v : ℝ} (hσ : 0 < v) (hm : ‖Vb‖ ≤ v)
    (hK : 0 ≤ K) (ht0 : 0 ≤ t) (ht : 2 ≤ t ^ 2 / (v + K * t / 3))
    (h_integrable : ∀ i, Integrable (X i) μ)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    (μ {ω | t ≤ ‖matrixBernsteinSum X ω‖}).toReal ≤
      4 * (trace Vb / v) * Real.exp (-(t ^ 2 / 2) / (v + K * t / 3)) := by
  set Xn : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω => -X i ω
  have hup := upperTail_intrinsic hn X μ h_independent hVb hVle hσ hm hK ht0 ht h_integrable
    h_square_integrable h_mean_zero hX_symmetric h_norm_bound
  have hlo := upperTail_intrinsic hn Xn μ h_independent.neg hVb
    (by simpa [Xn] using hVle) hσ hm hK ht0 ht
    (fun i => (h_integrable i).neg) (fun i => by simpa [Xn] using h_square_integrable i)
    (fun i => by simp [Xn, integral_neg, h_mean_zero i])
    (fun i => (hX_symmetric i).mono fun _ h => h.neg)
    (fun i => (h_norm_bound i).mono fun _ h => by simpa [Xn] using h)
  have hsub := matrixBernsteinNormEventAESubsetUpperLower_of_sum_isHermitian_ae (μ := μ) hn
    (matrixBernsteinSum_isHermitian_ae hX_symmetric) t ht0
  have hle : μ {ω | t ≤ ‖matrixBernsteinSum X ω‖} ≤
      μ (matrixBernsteinUpperTailEvent hn X t) + μ (matrixBernsteinUpperTailEvent hn Xn t) := by
    refine (measure_mono_ae (hsub.mono fun ω h hω => h hω)).trans (measure_union_le _ _) |>.trans ?_
    rw [matrixBernsteinLowerTailEvent_eq_upperTailEvent_neg]
  calc (μ {ω | t ≤ ‖matrixBernsteinSum X ω‖}).toReal
      ≤ (μ (matrixBernsteinUpperTailEvent hn X t) + μ (matrixBernsteinUpperTailEvent hn Xn t)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
    _ = (μ (matrixBernsteinUpperTailEvent hn X t)).toReal +
          (μ (matrixBernsteinUpperTailEvent hn Xn t)).toReal :=
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    _ ≤ _ := by linarith
end Finite

section Compression

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (s : Finset ι)

private def idx : Fin s.card ↪ ι :=
  s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

private theorem sum_idx {E : Type*} [AddCommMonoid E] (f : ι → E) :
    ∑ i, f (idx s i) = ∑ j ∈ s, f j :=
  (Equiv.sum_comp s.equivFin.symm (fun j : s => f j)).trans (s.sum_attach f)

private def synth (x : Fin s.card → ℝ) : H :=
  ∑ i, x i • b (idx s i)

private theorem norm_synth (x : Fin s.card → ℝ) :
    ‖synth b s x‖ = ‖WithLp.toLp 2 x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  have ho := b.orthonormal.comp _ (idx s).injective
  simp only [Real.norm_eq_abs, sq_abs]
  simpa only [Function.comp_apply, synth, conj_trivial, WithLp.ofLp_toLp,
    sq] using ho.inner_sum x x Finset.univ

private theorem parseval (x : H) :
    HasSum (fun j => (b.repr x j)^2) (‖x‖^2) := by
  simpa only [b.repr_apply_apply, real_inner_self_eq_norm_sq, real_inner_comm x (b _),
    sq] using b.hasSum_inner_mul_inner x x

/-- Matrix of the compression onto the coordinates in a finite subset. -/
def compression : (H →L[ℝ] H) →L[ℝ] Matrix (Fin s.card) (Fin s.card) ℝ where
  toFun A := Matrix.of fun i j => ⟪b (idx s i), A (b (idx s j))⟫
  map_add' A B := by ext; simp [inner_add_right]
  map_smul' r A := by ext; simp [inner_smul_right]
  cont := continuous_matrix fun i j => by simp only [Matrix.of_apply]; fun_prop

private theorem compress_apply (A : H →L[ℝ] H) (x : Fin s.card → ℝ) (i : Fin s.card) :
    (compression b s A *ᵥ x) i = ⟪b (idx s i), A (synth b s x)⟫ := by
  change (∑ j, ⟪b (idx s i), A (b (idx s j))⟫ * x j) = _
  simp only [synth, map_sum, map_smul, inner_sum, inner_smul_right, mul_comm]

private theorem compress_contract (A : H →L[ℝ] H) (x : Fin s.card → ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (compression b s A) (WithLp.toLp 2 x)‖ ≤
      ‖A (synth b s x)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, toEuclideanCLM_toLp, WithLp.ofLp_toLp]
  simp_rw [compress_apply]
  exact (b.orthonormal.comp _ (idx s).injective).sum_inner_products_le _

theorem norm_compression_le (A : H →L[ℝ] H) : ‖compression b s A‖ ≤ ‖A‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    (compress_contract b s A x.ofLp).trans ?_
  simpa only [norm_synth, WithLp.toLp_ofLp] using A.le_opNorm (synth b s x.ofLp)

private theorem compress_symm (A : H →L[ℝ] H)
    (ha : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) : (compression b s A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  change ⟪b (idx s j), A (b (idx s i))⟫ = ⟪b (idx s i), A (b (idx s j))⟫
  rw [real_inner_comm, ha]

private def quad {m : ℕ} (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => x ⬝ᵥ A *ᵥ x
      map_add' := by intros; simp [add_mulVec, dotProduct_add]
      map_smul' := by intros; simp [smul_mulVec, dotProduct_smul] }

private theorem quad_sq (A : H →L[ℝ] H) (ha : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (x : Fin s.card → ℝ) :
    quad x (compression b s A ^ 2) ≤ ‖A (synth b s x)‖ ^ 2 := by
  let M := compression b s A
  have hM : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (compress_symm b s A ha).eq
  have he : x ᵥ* M = M *ᵥ x := by simpa only [hM] using vecMul_transpose M x
  change x ⬝ᵥ (M ^ 2) *ᵥ x ≤ _
  rw [sq, ← mulVec_mulVec, dotProduct_mulVec, he]
  have h := pow_le_pow_left₀ (norm_nonneg _) (compress_contract b s A x) 2
  rw [EuclideanSpace.norm_sq_eq, toEuclideanCLM_toLp, WithLp.ofLp_toLp] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simpa only [dotProduct, sq, M] using h

private theorem quad_diag (w : ι → ℝ) (x : Fin s.card → ℝ) :
    (∑' j, w j * (b.repr (synth b s x) j)^2) =
      quad x (diagonal (fun i => w (idx s i))) := by
  classical
  rw [tsum_eq_sum (s := s), ← sum_idx]
  · change _ = x ⬝ᵥ diagonal (fun i => w (idx s i)) *ᵥ x
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : b.repr (synth b s x) (idx s i) = x i := by
      rw [b.repr_apply_apply]
      exact (b.orthonormal.comp _ (idx s).injective).inner_right_fintype x i
    rw [hi, mulVec_diagonal]
    ring
  · intro j hj
    have hne (i : Fin s.card) : j ≠ idx s i := fun h =>
      hj (h.symm ▸ (s.equivFin.symm i).property)
    rw [b.repr_apply_apply]
    simp [synth, inner_sum, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal, hne]

end Compression

section Limit

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H)

/-- Strict norm exceedances persist on all sufficiently large finite sections.
This also proves the norm supremum formula without requiring compactness. -/
theorem eventually_compression (A : H →L[ℝ] H) {t : ℝ} (ht : 0 ≤ t) (ha : t < ‖A‖) :
    ∀ᶠ s in atTop, t < ‖compression b s A‖ := by
  obtain ⟨x, hx⟩ : ∃ x, t * ‖x‖ < ‖A x‖ := by
    by_contra! h
    exact ha.not_ge (A.opNorm_le_bound ht h)
  let p (s : Finset ι) (z : H) := ∑ j ∈ s, b.repr z j • b j
  have hp (z : H) : Tendsto (fun s => p s z) atTop (𝓝 z) := b.hasSum_repr z
  have hlim : ‖A x‖ * (t * ‖x‖) < ‖⟪A x, A x⟫‖ := by
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_lt_mul_of_pos_left hx (lt_of_le_of_lt (by positivity) hx)
  have hl := (hp (A x)).norm.mul (tendsto_const_nhds (x := t) |>.mul (hp x).norm)
  have hr := ((hp (A x)).inner (𝕜 := ℝ) ((A.continuous.tendsto x).comp (hp x))).norm
  filter_upwards [hl.eventually_lt hr hlim] with s hs
  change ‖p s (A x)‖ * (t * ‖p s x‖) < ‖⟪p s (A x), A (p s x)⟫‖ at hs
  let c (z : H) (i : Fin s.card) := b.repr z (idx s i)
  have hpc (z : H) : p s z = synth b s (c z) := (sum_idx s (fun j => b.repr z j • b j)).symm
  have he : ⟪p s (A x), A (p s x)⟫ =
      ⟪WithLp.toLp 2 (c (A x)), toEuclideanCLM (𝕜 := ℝ) (compression b s A)
        (WithLp.toLp 2 (c x))⟫ := by
    rw [hpc, hpc, inner_toEuclideanCLM, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    unfold dotProduct
    simp_rw [compress_apply]
    rw [synth, sum_inner]
    simp only [real_inner_smul_left]
  rw [he, hpc, hpc, norm_synth, norm_synth] at hs
  by_contra! h
  exact hs.not_ge ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((toEuclideanCLM (𝕜 := ℝ) (compression b s A)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)))

/-- The compression norms along any exhausting sequence recover the full
operator norm. No compactness or self-adjointness assumption is needed. -/
theorem norm_eq_iSup_compression (A : H →L[ℝ] H) {s : ℕ → Finset ι}
    (hs : Tendsto s atTop atTop) :
    ‖A‖ = ⨆ m, ‖compression b (s m) A‖ := by
  refine (ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun m => norm_compression_le b (s m) A) ?_).symm
  intro t ht
  rcases lt_or_ge t 0 with ht0 | ht0
  · exact ⟨0, ht0.trans_le (norm_nonneg _)⟩
  exact (hs.eventually (eventually_compression b A ht0 ht)).exists

/-- Continuity from below applied to the increasing events of eventual
exceedance. No measurability of the norm on a weak operator space is used. -/
private theorem pass_to_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Countable ι] (S : Ω → H →L[ℝ] H) {t r : ℝ}
    (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h : ∀ s, μ.real {ω | t < ‖compression b s (S ω)‖} ≤ r) :
    μ.real {ω | t < ‖S ω‖} ≤ r := by
  let E (s : Finset ι) := {ω | ∀ u ≥ s, t < ‖compression b u (S ω)‖}
  have hm : Monotone E := fun _ _ hst _ hw u hu => hw u (hst.trans hu)
  have hsub : {ω | t < ‖S ω‖} ⊆ ⋃ s, E s := fun ω hw =>
    Set.mem_iUnion.mpr (eventually_atTop.mp (eventually_compression b (S ω) ht hw))
  apply ENNReal.toReal_le_of_le_ofReal hr
  refine (measure_mono hsub).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun s => (measure_mono (show E s ⊆ {ω | t < ‖compression b s (S ω)‖}
    from fun _ hw => hw s le_rfl)).trans ?_
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hr).mpr (h s)

end Limit

section Operator

variable {Ω H ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ}

/-- A diagonal upper bound for the second moment of an independent
centered sum. Independence uses the norm Borel structure. -/
structure OperatorData (μ : Measure Ω) (Z : Fin n → Ω → H →L[ℝ] H)
    (b : HilbertBasis ι ℝ H) (w : ι → ℝ) (v L : ℝ) : Prop where
  indep : letI : MeasurableSpace (H →L[ℝ] H) := borel _
          iIndepFun Z μ
  meas : ∀ i, AEStronglyMeasurable (Z i) μ
  centered : ∀ i, ∫ ω, Z i ω ∂μ = 0
  symmetric : ∀ i, ∀ᵐ ω ∂μ, ∀ x y, ⟪Z i ω x, y⟫ = ⟪x, Z i ω y⟫
  bound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ L
  nonneg : 0 ≤ L
  pos : 0 < v
  weights : ∀ j, 0 ≤ w j ∧ w j ≤ v
  summable : Summable w
  variance : ∀ x : H, (∑ i, ∫ ω, ‖Z i ω x‖^2 ∂μ) ≤ ∑' j, w j * (b.repr x j)^2

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → H →L[ℝ] H}
  {b : HilbertBasis ι ℝ H} {w : ι → ℝ} {v L t : ℝ}

omit [CompleteSpace H] in
private theorem OperatorData.square_int (h : OperatorData μ Z b w v L) (i : Fin n) (x : H) :
    Integrable (fun ω => ‖Z i ω x‖ ^ 2) μ := by
  have hm := (ContinuousLinearMap.apply ℝ H x).continuous.comp_aestronglyMeasurable (h.meas i)
  refine Integrable.of_bound (hm.norm.pow 2) ((L * ‖x‖)^2) ?_
  filter_upwards [h.bound i] with ω hω
  change ‖‖Z i ω x‖ ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((Z i ω).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right hω (norm_nonneg _))) _

private theorem section_bound (h : OperatorData μ Z b w v L) (s : Finset ι)
    (ht0 : 0 ≤ t) (ht : 2 ≤ t ^ 2 / (v + L * t / 3)) :
    μ.real {ω | t < ‖compression b s (∑ i, Z i ω)‖} ≤
      4 * ((∑' j, w j) / v) * Real.exp (-(t ^ 2 / 2) / (v + L * t / 3)) := by
  have hv := h.pos
  have hw (j : ι) := (h.weights j).1
  have hd : 0 ≤ ∑' j, w j := tsum_nonneg hw
  by_cases hs : 0 < s.card
  · let X := fun i ω => compression b s (Z i ω)
    let V := Matrix.diagonal fun k => w (idx s k)
    have hi : MatrixBernsteinIndependent X μ := by
      let : MeasurableSpace (H →L[ℝ] H) := borel _
      exact h.indep.comp (fun _ => compression b s)
        (fun _ => (compression b s).continuous.borel_measurable)
    have hI (i) := Integrable.of_bound (h.meas i) L (h.bound i)
    have hx (i) : Integrable (X i) μ := (compression b s).integrable_comp (hI i)
    have hx0 (i) : ∫ ω, X i ω ∂μ = 0 := by
      simpa only [h.centered, map_zero] using (compression b s).integral_comp_comm (hI i)
    have hxs (i) : ∀ᵐ ω ∂μ, (X i ω).IsHermitian :=
      (h.symmetric i).mono fun _ ha => compress_symm b s _ ha
    have hxb (i) : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ L :=
      (h.bound i).mono fun _ ha => (norm_compression_le b s _).trans ha
    have hx2 (i) : Integrable (fun ω => (X i ω)^2) μ := by
      refine Integrable.of_bound ((hx i).aestronglyMeasurable.pow 2) (L^2) ?_
      filter_upwards [hxb i] with ω he
      rw [sq, sq]
      exact (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) he)
    have hV : V.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun _ => hw _
    have hVm : ‖V‖ ≤ v := by
      unfold V
      rw [l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg hv.le).mpr fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw _)]
        exact (h.weights _).2
    have hVle : matrixBernsteinVarianceMatrix μ X ≤ V := by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hV.isHermitian.sub (matrixBernsteinVarianceMatrix_isHermitian_ae hx2 hxs), fun x => ?_⟩
      rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
      change quad x (∑ i, ∫ ω, (X i ω)^2 ∂μ) ≤ quad x V
      rw [map_sum, ← quad_diag b s w]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h.variance (synth b s x))
      rw [← (quad x).integral_comp_comm (hx2 i)]
      exact integral_mono_ae ((quad x).integrable_comp (hx2 i))
        (h.square_int i _) ((h.symmetric i).mono fun ω ha => quad_sq b s (Z i ω) ha x)
    have htr : trace V ≤ ∑' j, w j := by
      simp only [V, trace_diagonal, sum_idx]
      exact h.summable.sum_le_tsum _ (fun i _ => hw i)
    have he := norm_intrinsic hs X μ hi hV hVle hv hVm h.nonneg ht0 ht hx hx2 hx0 hxs hxb
    refine le_trans ?_ (he.trans ?_)
    · apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      intro ω hω
      change t < ‖compression b s (∑ i, Z i ω)‖ at hω
      rw [map_sum] at hω
      exact hω.le
    · gcongr
  · have : IsEmpty (Fin s.card) := ⟨fun i => hs (Nat.zero_lt_of_lt i.isLt)⟩
    have hz (A : H →L[ℝ] H) : compression b s A = 0 := Subsingleton.elim _ _
    simp only [hz, norm_zero, not_lt.mpr ht0, Set.ofPred_false, measureReal_empty]
    positivity

/-- Separable-Hilbert operator Bernstein with a summable diagonal majorant.
The variance scale need only dominate each diagonal entry. -/
theorem operator_bernstein [Countable ι] (h : OperatorData μ Z b w v L)
    (ht0 : 0 ≤ t) (ht : 2 ≤ t ^ 2 / (v + L * t / 3)) :
    μ.real {ω | t < ‖∑ i, Z i ω‖} ≤
      4 * ((∑' j, w j) / v) * Real.exp (-(t ^ 2 / 2) / (v + L * t / 3)) := by
  have hv := h.pos
  have hw : 0 ≤ ∑' j, w j := tsum_nonneg fun j => (h.weights j).1
  exact pass_to_limit b μ _ ht0 (by positivity) fun s => section_bound h s ht0 ht

end Operator

/-- A convenient inverse upper bound for the Bernstein rate. -/
def radius (v L u : ℝ) := 2 * L / 3 * u + Real.sqrt (2 * v * u)

theorem radius_rate {v L u : ℝ} (hv : 0 < v) (hL : 0 ≤ L) (hu : 0 ≤ u) :
    2 * u ≤ radius v L u ^ 2 / (v + L * radius v L u / 3) := by
  unfold radius
  rw [le_div_iff₀ (by positivity)]
  have hs := Real.sq_sqrt (show 0 ≤ 2 * v * u by positivity)
  nlinarith only [hs, show 0 ≤ L * u * Real.sqrt (2 * v * u) by positivity]

private theorem log_dim {d : ℝ} (hd : 1 ≤ d) :
    Real.log (2 * Real.exp 1 * d) = 1 + Real.log (2 * d) := by
  rw [show 2 * Real.exp 1 * d = Real.exp 1 * (2 * d) by ring,
    Real.log_mul (by positivity) (by positivity), Real.log_exp]

theorem log_dim_ge_one {d : ℝ} (hd : 1 ≤ d) : 1 ≤ Real.log (2 * Real.exp 1 * d) := by
  rw [log_dim hd]
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))

private theorem tail_prefactor {d τ a : ℝ} (hd : 1 ≤ d) (hτ : 1 ≤ τ)
    (ha : 2 * (τ * Real.log (2 * Real.exp 1 * d)) ≤ a) :
    4 * d * Real.exp (-a / 2) ≤ 2 * Real.exp (-τ) := by
  rw [log_dim hd] at ha
  have hl : 0 ≤ Real.log (2 * d) := Real.log_nonneg (by linarith)
  calc
    _ = 2 * Real.exp (Real.log (2 * d) + -a / 2) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
      ring
    _ ≤ _ := by
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.mpr hτ) hl]

/-- Logarithmic quantile form with failure probability at most twice
the exponential of minus the confidence parameter. -/
theorem operator_quantile {Ω H ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Countable ι] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → H →L[ℝ] H}
    {b : HilbertBasis ι ℝ H} {w : ι → ℝ} {v L τ : ℝ}
    (h : OperatorData μ Z b w v L) (hd : 1 ≤ (∑' j, w j) / v) (hτ : 1 ≤ τ) :
    μ.real {ω | radius v L (τ * Real.log (2 * Real.exp 1 * ((∑' j, w j) / v))) <
      ‖∑ i, Z i ω‖} ≤ 2 * Real.exp (-τ) := by
  let u := τ * Real.log (2 * Real.exp 1 * ((∑' j, w j) / v))
  have hu : 1 ≤ u := one_le_mul_of_one_le_of_one_le hτ (log_dim_ge_one hd)
  have hv := h.pos
  have hL := h.nonneg
  have ht : 0 ≤ radius v L u := by unfold radius; positivity
  have he := radius_rate hv hL (show 0 ≤ u by linarith)
  refine (operator_bernstein h ht (le_trans (by linarith) he)).trans ?_
  convert tail_prefactor hd hτ he using 3
  ring

section Radial

/-- Convexity of cosh as a function of squared distance follows term by
term from its even power series. -/
private theorem cosh_chord {a b c p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p + q = 1) (hc : c^2 = p * a^2 + q * b^2) :
    Real.cosh c ≤ p * Real.cosh a + q * Real.cosh b := by
  refine hasSum_le (fun n => ?_) (Real.hasSum_cosh c)
    (((Real.hasSum_cosh a).mul_left p).add ((Real.hasSum_cosh b).mul_left q))
  have h := (convexOn_pow n (𝕜 := ℝ)).2 (Set.mem_Ici.mpr (sq_nonneg a))
    (Set.mem_Ici.mpr (sq_nonneg b)) hp hq hs
  simp only [smul_eq_mul] at h
  simp only [pow_mul, hc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

private theorem cosh_line {a r l g : ℝ}
    (hp : Real.exp (l * r) ≤ 1 + l * r + g * r^2)
    (hm : Real.exp (l * -r) ≤ 1 + l * -r + g * (-r)^2) :
    Real.cosh (a + l * r) ≤ Real.cosh a * (1 + g * r^2) + Real.sinh a * l * r := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, neg_add, Real.exp_add, Real.exp_add]
  rw [mul_neg, neg_sq] at hm
  linarith only [mul_le_mul_of_nonneg_left hp (Real.exp_pos a).le,
    mul_le_mul_of_nonneg_left hm (Real.exp_pos (-a)).le]

/-- A scalar quadratic majorant controls the radial increment. The
remaining linear functional integrates to zero for centered increments. -/
private theorem cosh_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) {L l g : ℝ} (hy : ‖y‖ ≤ L)
    (henv : ∀ r : ℝ, |r| ≤ L → Real.exp (l * r) ≤ 1 + l * r + g * r^2) :
    Real.cosh (l * ‖x + y‖) ≤ Real.cosh (l * ‖x‖) * (1 + g * ‖y‖^2) +
      (Real.sinh (l * ‖x‖) * l / ‖x‖) * ⟪x, y⟫ := by
  have hp := henv ‖y‖ (by simpa using hy)
  have hm := henv (-‖y‖) (by simpa using hy)
  by_cases hx : ‖x‖ = 0
  · have h0 := cosh_line (a := 0) hp hm
    rw [norm_eq_zero.mp hx]
    simpa using h0
  by_cases hzero : ‖y‖ = 0
  · simp [norm_eq_zero.mp hzero]
  let r := ⟪x, y⟫ / (‖x‖ * ‖y‖)
  have hxy : 0 < ‖x‖ * ‖y‖ := mul_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))
    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))
  have hr : |r| ≤ 1 := by
    unfold r
    rw [abs_div, abs_of_pos hxy, div_le_one hxy]
    exact (Real.norm_eq_abs _).symm.le.trans (norm_inner_le_norm x y)
  have he : r * (‖x‖ * ‖y‖) = ⟪x, y⟫ := div_mul_cancel₀ _ hxy.ne'
  let p := (1 + r) / 2
  let q := (1 - r) / 2
  have hp0 : 0 ≤ p := by unfold p; linarith [(abs_le.mp hr).1]
  have hq0 : 0 ≤ q := by unfold q; linarith [(abs_le.mp hr).2]
  have hc : (l * ‖x + y‖)^2 =
      p * (l * ‖x‖ + l * ‖y‖)^2 + q * (l * ‖x‖ + l * -‖y‖)^2 := by
    rw [mul_pow, norm_add_sq_real, ← he]
    unfold p q
    ring
  refine (cosh_chord hp0 hq0 (by unfold p q; ring) hc).trans ?_
  have hm' := cosh_line (a := l * ‖x‖) hm (by simpa using hp)
  refine (add_le_add (mul_le_mul_of_nonneg_left (cosh_line hp hm) hp0)
    (mul_le_mul_of_nonneg_left hm' hq0)).trans (le_of_eq ?_)
  rw [← he]
  unfold p q
  field_simp
  ring

private theorem exp_tail (a : ℝ) :
    HasSum (fun i : ℕ => a^(i+2) / (i+2).factorial) (Real.exp a - 1 - a) := by
  rw [hasSum_nat_add_iff (f := fun i => a^i / i.factorial) 2]
  have h := NormedSpace.expSeries_div_hasSum_exp a
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  norm_num [Finset.sum_range_succ]

/-- Bennett's quadratic majorant, obtained by bounding each power after
factoring out the first two copies of the increment. -/
theorem bennett_envelope {L l x : ℝ} (hL : 0 < L) (hl : 0 ≤ l) (hx : |x| ≤ L) :
    Real.exp (l * x) ≤ 1 + l * x + ((Real.exp (l * L) - 1 - l * L) / L^2) * x^2 := by
  have h : Real.exp (l * x) - 1 - l * x ≤
      x^2 / L^2 * (Real.exp (l * L) - 1 - l * L) := by
    refine hasSum_le (fun n => ?_) (exp_tail (l * x)) ((exp_tail (l * L)).mul_left _)
    rw [← mul_div_assoc, pow_add, pow_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hm : (l * x)^n ≤ (l * L)^n := by
      apply le_trans (le_abs_self _)
      rw [abs_pow, abs_mul, abs_of_nonneg hl]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx hl) _
    calc
      _ ≤ (l * L)^n * (l * x)^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ = _ := by field_simp
  simp only [div_eq_mul_inv] at h ⊢
  linarith

end Radial

section Vectors

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L l g : ℝ}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem cosh_int {Y : Ω → H} (hm : Measurable Y)
    (hb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ L) (hl : 0 ≤ l) :
    Integrable (fun ω => Real.cosh (l * ‖Y ω‖)) μ := by
  have hc : Continuous (fun y : H => Real.cosh (l * ‖y‖)) := by fun_prop
  refine Integrable.of_bound (hc.comp_aestronglyMeasurable hm.aestronglyMeasurable)
    (Real.exp (l * L)) ?_
  filter_upwards [hb] with ω hω
  change ‖Real.cosh (l * ‖Y ω‖)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
  have ha := mul_le_mul_of_nonneg_left hω hl
  linarith [Real.exp_le_exp.mpr ha, Real.exp_le_exp.mpr
    (show -(l * ‖Y ω‖) ≤ l * L by linarith [mul_nonneg hl (norm_nonneg (Y ω))])]

private theorem cosh_integral {Y : Ω → H} (hm : Measurable Y)
    (hb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ L) (hz : ∫ ω, Y ω ∂μ = 0)
    (henv : ∀ r : ℝ, |r| ≤ L → Real.exp (l * r) ≤ 1 + l * r + g * r^2) (x : H) :
    (∫ ω, Real.cosh (l * ‖x + Y ω‖) ∂μ) ≤
    Real.cosh (l * ‖x‖) * Real.exp (g * ∫ ω, ‖Y ω‖^2 ∂μ) := by
  have hi := Integrable.of_bound hm.aestronglyMeasurable L hb
  have hs : Integrable (fun ω => ‖Y ω‖^2) μ :=
    (MemLp.of_bound (p := (↑(2 : ℕ))) hm.aestronglyMeasurable L hb).integrable_norm_pow
      (by decide : 2 ≠ 0)
  let a := Real.cosh (l * ‖x‖)
  let k := Real.sinh (l * ‖x‖) * l / ‖x‖
  have h1 : Integrable (fun ω => 1 + g * ‖Y ω‖^2) μ := (integrable_const _).add (hs.const_mul g)
  have h2 := (hi.const_inner (𝕜 := ℝ) x).const_mul k
  calc
    _ ≤ ∫ ω, a * (1 + g * ‖Y ω‖^2) + k * ⟪x, Y ω⟫ ∂μ := by
      apply integral_mono_of_nonneg (.of_forall fun _ => (Real.cosh_pos _).le)
        ((h1.const_mul a).add h2)
      exact hb.mono fun ω hω => cosh_step x (Y ω) hω henv
    _ ≤ _ := by
      rw [integral_add (h1.const_mul a) h2, integral_const_mul, integral_const_mul,
        integral_add (integrable_const _) (hs.const_mul g), integral_const_mul,
        integral_inner hi, hz, inner_zero_right, mul_zero, add_zero, integral_const,
        probReal_univ, one_smul, add_comm]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.cosh_pos _).le

private theorem cosh_indep {W Y : Ω → H} {M : ℝ}
    (hw : Measurable W) (hy : Measurable Y) (hind : IndepFun W Y μ)
    (hwB : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ M) (hb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ L)
    (hz : ∫ ω, Y ω ∂μ = 0) (hl : 0 ≤ l)
    (henv : ∀ r : ℝ, |r| ≤ L → Real.exp (l * r) ≤ 1 + l * r + g * r^2) :
    (∫ ω, Real.cosh (l * ‖W ω + Y ω‖) ∂μ) ≤
      (∫ ω, Real.cosh (l * ‖W ω‖) ∂μ) * Real.exp (g * ∫ ω, ‖Y ω‖^2 ∂μ) := by
  let F (p : H × H) := Real.cosh (l * ‖p.1 + p.2‖)
  have hc : Continuous F := by unfold F; fun_prop
  have hpair := (hw.prodMk hy).aemeasurable (μ := μ)
  have he := hind.map_prod_eq_prod_map_map hw.aemeasurable hy.aemeasurable
  have hi : Integrable F ((μ.map W).prod (μ.map Y)) := by
    rw [← he, integrable_map_measure hc.aestronglyMeasurable hpair]
    apply cosh_int (hw.add hy) _ hl (L := M + L)
    filter_upwards [hwB, hb] with ω hx h
    exact (norm_add_le _ _).trans (add_le_add hx h)
  have hrew (x : H) : (∫ y, F (x, y) ∂μ.map Y) =
      ∫ ω, Real.cosh (l * ‖x + Y ω‖) ∂μ :=
    integral_map hy.aemeasurable (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hcw : Continuous (fun x : H => Real.cosh (l * ‖x‖)) := by fun_prop
  have hiw := (integrable_map_measure hcw.aestronglyMeasurable hw.aemeasurable).mpr
    (cosh_int hw hwB hl)
  change (∫ ω, F (W ω, Y ω) ∂μ) ≤ _
  rw [← integral_map hpair hc.aestronglyMeasurable, he, integral_prod F hi,
    ← integral_map hw.aemeasurable hcw.aestronglyMeasurable, ← integral_mul_const]
  apply integral_mono_of_nonneg (.of_forall fun _ =>
    integral_nonneg fun _ => (Real.cosh_pos _).le) (hiw.mul_const _)
  exact .of_forall fun x => (hrew x).le.trans (cosh_integral hy hb hz henv x)

variable {n : ℕ} {Y : Fin n → Ω → H}

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [IsProbabilityMeasure μ] in
private theorem sum_bound (s : Finset (Fin n)) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ L) :
    ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Y i ω‖ ≤ ∑ _i ∈ s, L := by
  filter_upwards [ae_all_iff.mpr hb] with ω hω
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hω i)

private theorem cosh_mgf (hi : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ L) (hz : ∀ i, ∫ ω, Y i ω ∂μ = 0) (hl : 0 ≤ l)
    (henv : ∀ r : ℝ, |r| ≤ L → Real.exp (l * r) ≤ 1 + l * r + g * r^2)
    (s : Finset (Fin n)) :
    (∫ ω, Real.cosh (l * ‖∑ i ∈ s, Y i ω‖) ∂μ) ≤
      Real.exp (g * ∑ i ∈ s, ∫ ω, ‖Y i ω‖^2 ∂μ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hW : Measurable (fun ω => ∑ j ∈ s, Y j ω) := by fun_prop
    have hind : IndepFun (fun ω => ∑ j ∈ s, Y j ω) (Y i) μ := by
      rw [show (fun ω => ∑ j ∈ s, Y j ω) = ∑ j ∈ s, Y j from
        funext fun ω => (Finset.sum_apply ω s Y).symm]
      exact hi.indepFun_finsetSum_of_notMem hm his
    simp only [Finset.sum_insert his, add_comm (Y i _) _, mul_add, Real.exp_add]
    rw [mul_comm (Real.exp _)]
    exact (cosh_indep hW (hm i) hind (sum_bound s hb) (hb i) (hz i) hl henv).trans
      (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)

private theorem hilbert_tail (hi : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ L) (hz : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    {v : ℝ} (hv : (∑ i, ∫ ω, ‖Y i ω‖^2 ∂μ) ≤ v)
    (hl : 0 ≤ l) (hg : 0 ≤ g)
    (henv : ∀ r : ℝ, |r| ≤ L → Real.exp (l * r) ≤ 1 + l * r + g * r^2) (t : ℝ) :
    μ.real {ω | t ≤ ‖∑ i, Y i ω‖} ≤ 2 * Real.exp (-(l * t) + g * v) := by
  let S := fun ω => ∑ i, Y i ω
  have hs : Measurable S := by unfold S; fun_prop
  have hI := cosh_int hs (sum_bound Finset.univ hb) hl
  have hM := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ => (Real.cosh_pos _).le) hI (Real.exp (l * t) / 2)
  have hmgf := cosh_mgf hi hm hb hz hl henv Finset.univ
  calc
    _ ≤ μ.real {ω | Real.exp (l * t) / 2 ≤ Real.cosh (l * ‖S ω‖)} := by
      refine measureReal_mono ?_
      intro ω hω
      change t ≤ ‖S ω‖ at hω
      change _ ≤ Real.cosh _
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hl),
        Real.exp_pos (-(l * ‖S ω‖))]
    _ ≤ Real.exp (g * v) / (Real.exp (l * t) / 2) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hM.trans (hmgf.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv hg)))
    _ = _ := by rw [Real.exp_add, Real.exp_neg]; field_simp

end Vectors

/-- Bennett's rate function. -/
def bennettRate (u : ℝ) : ℝ := (1 + u) * Real.log (1 + u) - u

section Tails

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L v t : ℝ} {n : ℕ} {Y : Fin n → Ω → H} {X : Fin n → Ω → ℝ}

/-- Dimension-free Bernstein inequality for the norm of a Hilbert sum. -/
theorem hilbert_bernstein (hi : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ L) (hz : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (hs : (∑ i, ∫ ω, ‖Y i ω‖^2 ∂μ) ≤ v) (hv : 0 < v) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i, Y i ω‖} ≤
      2 * Real.exp (-(t ^ 2 / 2) / (v + L * t / 3)) := by
  have hd := matrixBernsteinMgfRate_den_optimizingLambda_pos hv hL ht
  rw [← matrixBernstein_chernoffExponent_optimizingLambda hv hL ht]
  exact hilbert_tail hi hm hb hz hs (matrixBernsteinOptimizingLambda_nonneg hv.le hL ht)
    (matrixBernsteinMgfRate_nonneg hd.le) (fun _ => matrixBernstein_scalar_mgfRate_envelope hd) t

/-- Dimension-free Bennett inequality for the norm of a Hilbert sum. -/
theorem hilbert_bennett (hi : iIndepFun Y μ) (hm : ∀ i, Measurable (Y i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ L) (hz : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    (hs : (∑ i, ∫ ω, ‖Y i ω‖^2 ∂μ) ≤ v) (hv : 0 < v) (hL : 0 < L) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i, Y i ω‖} ≤
      2 * Real.exp (-(v / L^2) * bennettRate (L * t / v)) := by
  let l := Real.log (1 + L * t / v) / L
  have hl : 0 ≤ l := div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) hL.le
  have hg : 0 ≤ (Real.exp (l * L) - 1 - l * L) / L^2 :=
    div_nonneg (by linarith [Real.add_one_le_exp (l * L)]) (sq_nonneg _)
  have he : Real.exp (l * L) = 1 + L * t / v := by
    unfold l
    rw [div_mul_cancel₀ _ hL.ne', Real.exp_log (by positivity)]
  refine (hilbert_tail hi hm hb hz hs hl hg (fun _ => bennett_envelope hL hl) t).trans
    (le_of_eq ?_)
  rw [he]
  congr 2
  unfold l bennettRate
  field_simp
  ring

/-- Two-sided scalar Bernstein inequality. -/
theorem scalar_bernstein (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ L) (hz : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hs : (∑ i, ∫ ω, (X i ω)^2 ∂μ) ≤ v) (hv : 0 < v) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i, X i ω|} ≤
      2 * Real.exp (-(t ^ 2 / 2) / (v + L * t / 3)) := by
  simpa only [Real.norm_eq_abs] using hilbert_bernstein hi hm hb hz
    (by simpa only [Real.norm_eq_abs, sq_abs] using hs) hv hL ht

/-- Two-sided scalar Bennett inequality. -/
theorem scalar_bennett (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ L) (hz : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hs : (∑ i, ∫ ω, (X i ω)^2 ∂μ) ≤ v) (hv : 0 < v) (hL : 0 < L) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i, X i ω|} ≤
      2 * Real.exp (-(v / L^2) * bennettRate (L * t / v)) := by
  simpa only [Real.norm_eq_abs] using hilbert_bennett hi hm hb hz
    (by simpa only [Real.norm_eq_abs, sq_abs] using hs) hv hL ht

end Tails

section SecondMoment

variable {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure X} [IsProbabilityMeasure P]
  {z : X → H} {B : ℝ} {C : H →L[ℝ] H}

private def outer (z : H) := rankOne ℝ z z

omit [CompleteSpace H] in
private theorem outer_sm (hm : StronglyMeasurable z) :
    StronglyMeasurable (fun x => outer (z x)) := by
  have hc : Continuous (fun y : H => outer y) := by
    simp only [outer, rankOne_def']
    exact (ContinuousLinearMap.toSpanSingletonLIE ℝ H).continuous.clm_comp
      (innerSL ℝ (E := H)).continuous
  exact hc.comp_stronglyMeasurable hm

omit [CompleteSpace H] [IsProbabilityMeasure P] in
private theorem outer_bound (hb : ∀ᵐ x ∂P, ‖z x‖^2 ≤ B) :
    ∀ᵐ x ∂P, ‖outer (z x)‖ ≤ B := by
  simpa only [outer, norm_rankOne, sq] using hb

private theorem outer_variance (hm : StronglyMeasurable z)
    (hb : ∀ᵐ x ∂P, ‖z x‖^2 ≤ B) (hc : (∫ x, outer (z x) ∂P) = C) (y : H) :
    (∫ x, ‖(C - outer (z x)) y‖^2 ∂P) ≤ B * ⟪y, C y⟫ := by
  have hi := Integrable.of_bound (outer_sm hm).aestronglyMeasurable B (outer_bound hb)
  let F := fun x => outer (z x) y
  have hf : Integrable F P := (ContinuousLinearMap.apply ℝ H y).integrable_comp hi
  have he : ∫ x, F x ∂P = C y := (ContinuousLinearMap.integral_apply hi y).symm.trans
    (congrArg (fun M : H →L[ℝ] H => M y) hc)
  have h1 := (hf.const_inner (𝕜 := ℝ) y).const_mul B
  have h2 := (hf.const_inner (𝕜 := ℝ) (C y)).const_mul 2
  have h3 := integrable_const (μ := P) (‖C y‖^2)
  calc
    _ ≤ ∫ x, B * ⟪y, F x⟫ - 2 * ⟪C y, F x⟫ + ‖C y‖^2 ∂P := by
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((h1.sub h2).add h3)
      filter_upwards [hb] with x hx
      change ‖C y - F x‖^2 ≤ B * ⟪y, F x⟫ - 2 * ⟪C y, F x⟫ + ‖C y‖^2
      rw [norm_sub_sq_real]
      have hf' : ‖F x‖^2 ≤ B * ⟪y, F x⟫ := by
        simp only [F, outer, rankOne_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm y (z x)]
        nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg ⟪y, z x⟫)]
      linarith
    _ ≤ _ := by
      rw [integral_add (f := fun x => B * ⟪y, F x⟫ - 2 * ⟪C y, F x⟫) (h1.sub h2) h3, integral_sub h1 h2, integral_const_mul,
        integral_const_mul, integral_inner hf, integral_inner hf, he, integral_const,
        probReal_univ, one_smul, real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖C y‖]

omit [CompleteSpace H] in
private theorem diagonal_form (b : HilbertBasis ι ℝ H) (q : ι → ℝ)
    (hc : ∀ (y : H) j, b.repr (C y) j = q j * b.repr y j) (y : H) :
    ⟪y, C y⟫ = ∑' j, q j * (b.repr y j)^2 := by
  rw [← b.tsum_inner_mul_inner]
  refine tsum_congr fun j => ?_
  rw [real_inner_comm (b j) y, ← b.repr_apply_apply, ← b.repr_apply_apply, hc]
  ring

omit [CompleteSpace H] in
private theorem diagonal_symm (b : HilbertBasis ι ℝ H) (q : ι → ℝ)
    (hc : ∀ (y : H) j, b.repr (C y) j = q j * b.repr y j) (x y : H) :
    ⟪C x, y⟫ = ⟪x, C y⟫ := by
  rw [← b.tsum_inner_mul_inner, ← b.tsum_inner_mul_inner x (C y)]
  refine tsum_congr fun i => ?_
  rw [real_inner_comm (b i) (C x), real_inner_comm (b i) x]
  simp_rw [← b.repr_apply_apply, hc]
  ring

private theorem integral_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (i : Fin n) {F : X → E} (hm : StronglyMeasurable F) :
    (∫ x, F (x i) ∂Measure.pi (fun _ : Fin n => P)) = ∫ x, F x ∂P := by
  have hp := measurePreserving_eval (fun _ : Fin n => P) i
  exact (integral_map hp.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by rw [hp.map_eq])

/-- The variance of a centered rank-one operator is bounded by the
leverage bound times its uncentered mean. -/
private theorem iid_outer (b : HilbertBasis ι ℝ H) (q : ι → ℝ)
    {ρ : ℝ} {n : ℕ} (hn : 0 < n) (hp : 0 < B) (hr : 0 < ρ)
    (hm : StronglyMeasurable z) (hb : ∀ᵐ x ∂P, ‖z x‖^2 ≤ B)
    (hc : (∫ x, outer (z x) ∂P) = C)
    (hd : ∀ (y : H) j, b.repr (C y) j = q j * b.repr y j)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ ρ) (hs : Summable q) :
    OperatorData (Measure.pi (fun _ : Fin n => P)) (fun i x => C - outer (z (x i)))
      b (fun j => n * B * q j) (n * B * ρ) (2 * B) := by
  have hsm : StronglyMeasurable (fun x => C - outer (z x)) :=
    stronglyMeasurable_const.sub (outer_sm hm)
  have hC : ‖C‖ ≤ B := by
    rw [← hc]
    simpa using norm_integral_le_of_norm_le_const (outer_bound hb)
  constructor
  · let : MeasurableSpace (H →L[ℝ] H) := borel _
    have : BorelSpace (H →L[ℝ] H) := ⟨rfl⟩
    exact iIndepFun_pi (X := fun _ x => C - outer (z x)) fun _ => hsm.measurable.aemeasurable
  · exact fun i => (hsm.comp_measurable (measurable_pi_apply i)).aestronglyMeasurable
  · intro i
    rw [integral_eval i hsm, integral_sub (integrable_const _) (Integrable.of_bound
      (outer_sm hm).aestronglyMeasurable B (outer_bound hb)), hc, integral_const,
      probReal_univ, one_smul, sub_self]
  · intro i
    refine .of_forall fun x y u => ?_
    simp only [sub_apply, inner_sub_left, inner_sub_right,
      diagonal_symm b q hd, outer, rankOne_apply, real_inner_smul_left, inner_smul_right,
      real_inner_comm y (z (x i)), mul_comm]
  · intro i
    filter_upwards [(measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae
      (outer_bound hb)] with x hx
    exact (norm_sub_le _ _).trans (by change ‖outer (z (x i))‖ ≤ B at hx; linarith)
  · positivity
  · positivity
  · exact fun j => ⟨mul_nonneg (by positivity) (hq j).1,
      mul_le_mul_of_nonneg_left (hq j).2 (by positivity)⟩
  · exact hs.mul_left _
  · intro y
    have hf : StronglyMeasurable (fun x => ‖(C - outer (z x)) y‖^2) :=
      ((ContinuousLinearMap.apply ℝ H y).continuous.comp_stronglyMeasurable hsm).norm.pow 2
    calc
      _ ≤ ∑ _ : Fin n, B * ⟪y, C y⟫ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_eval i hf]
        exact outer_variance hm hb hc y
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          diagonal_form b q hd, ← mul_assoc, ← tsum_mul_left]
        exact tsum_congr fun j => by ring

end SecondMoment

section Spectrum

variable {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure X} [IsProbabilityMeasure P]
  {z : X → H} {B : ℝ} {C : H →L[ℝ] H}

omit [IsProbabilityMeasure P] in
private theorem coord_moment (b : HilbertBasis ι ℝ H) (q : ι → ℝ)
    (hi : Integrable (fun x => outer (z x)) P)
    (hc : (∫ x, outer (z x) ∂P) = C)
    (hd : ∀ (y : H) j, b.repr (C y) j = q j * b.repr y j) (j : ι) :
    Integrable (fun x => (b.repr (z x) j)^2) P ∧
    (∫ x, (b.repr (z x) j)^2 ∂P) = q j := by
  have hf := (ContinuousLinearMap.apply ℝ H (b j)).integrable_comp hi
  have he (x : X) : (b.repr (z x) j)^2 = ⟪b j, outer (z x) (b j)⟫ := by
    rw [b.repr_apply_apply, outer, rankOne_apply, inner_smul_right, real_inner_comm (b j) (z x), sq]
  simp_rw [he]
  refine ⟨hf.const_inner _, ?_⟩
  rw [integral_inner (show Integrable (fun x => outer (z x) (b j)) P from hf),
    ← ContinuousLinearMap.integral_apply hi, hc, ← b.repr_apply_apply, hd,
    b.repr_apply_apply, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow, mul_one]

private theorem trace_finite (b : HilbertBasis ι ℝ H) (q : ι → ℝ)
    (hm : StronglyMeasurable z) (hb : ∀ᵐ x ∂P, ‖z x‖^2 ≤ B)
    (hc : (∫ x, outer (z x) ∂P) = C)
    (hd : ∀ (y : H) j, b.repr (C y) j = q j * b.repr y j)
    (hq : ∀ j, 0 ≤ q j) : Summable q := by
  have hi := Integrable.of_bound (outer_sm hm).aestronglyMeasurable B (outer_bound hb)
  have hmom := coord_moment b q hi hc hd
  apply summable_of_sum_le (c := B) hq
  intro s
  calc
    _ = ∫ x, ∑ j ∈ s, (b.repr (z x) j)^2 ∂P := by
      rw [integral_finsetSum _ fun j _ => (hmom j).1]
      exact Finset.sum_congr rfl fun j _ => (hmom j).2.symm
    _ ≤ ∫ _ : X, B ∂P := by
      refine integral_mono_of_nonneg (.of_forall fun _ => Finset.sum_nonneg
        fun _ _ => sq_nonneg _) (integrable_const _) ?_
      filter_upwards [hb] with x hx
      have h := (parseval b (z x)).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
      rw [(parseval b (z x)).tsum_eq] at h
      exact h.trans hx
    _ = B := by simp

private theorem weight_bound {e η α : ℝ} (he : 0 < e) (hη : 0 < η)
    (ha : 0 < α) (ha' : α ≤ 1) :
    (Real.sqrt (e + η))⁻¹ ^ 2 ≤ e ^ (α - 1) / η ^ α := by
  have h := Real.rpow_pos_of_pos hη α
  have h' := Real.rpow_pos_of_pos he α
  rw [inv_pow, Real.sq_sqrt (by positivity), Real.rpow_sub_one he.ne']
  rcases le_total e η with hle | hle
  · have hm := Real.self_le_rpow_of_le_one (div_nonneg he.le hη.le)
      ((div_le_one hη).mpr hle) ha'
    rw [Real.div_rpow he.le hη.le] at hm
    apply le_trans (inv_anti₀ hη (le_add_of_nonneg_left he.le))
    field_simp at hm ⊢
    linarith
  · have hm := Real.rpow_le_rpow hη.le hle ha.le
    apply le_trans (inv_anti₀ he (le_add_of_nonneg_right hη.le))
    field_simp
    exact hm

omit [IsProbabilityMeasure P] in
private theorem leverage [Countable ι] (b : HilbertBasis ι ℝ H) (eig : ι → ℝ)
    (hi : Integrable (fun x => outer (z x)) P) (hc : (∫ x, outer (z x) ∂P) = C)
    (hd : ∀ (y : H) j, b.repr (C y) j = eig j * b.repr y j) (he : ∀ j, 0 ≤ eig j)
    {A α η : ℝ} (hη : 0 < η) (ha : 0 < α ∧ α ≤ 1)
    (T : H ≃L[ℝ] H) (ht : ∀ (y : H) j,
      b.repr (T y) j = (Real.sqrt (eig j + η))⁻¹ * b.repr y j)
    (hb : ∀ᵐ x ∂P, ∀ s : Finset ι, (∑ j : s, (eig j)^(α-1) * (b.repr (z x) j)^2) ≤ A^2) :
    ∀ᵐ x ∂P, ‖T (z x)‖^2 ≤ A^2 / η^α := by
  have hz (j : ι) : ∀ᵐ x ∂P, eig j = 0 → (b.repr (z x) j)^2 = 0 := by
    by_cases hj : eig j = 0
    · have hm := coord_moment b eig hi hc hd j
      have h0 := (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun _ => sq_nonneg _) hm.1).mp (hm.2.trans hj)
      exact h0.mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  filter_upwards [hb, ae_all_iff.mpr hz] with x hx h0
  apply le_of_tendsto (parseval b (T (z x)))
  refine .of_forall fun s => ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (hx s) (by positivity))
  rw [← s.sum_attach (fun j => (b.repr (T (z x)) j)^2), Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [ht, mul_pow, mul_div_right_comm]
  rcases (he j).eq_or_lt with hj | hj
  · simp only [h0 j hj.symm, mul_zero, le_refl]
  exact mul_le_mul_of_nonneg_right (weight_bound hj hη ha.1 ha.2) (sq_nonneg _)

omit [CompleteSpace H] in
private theorem norm_scale (b : HilbertBasis ι ℝ H) (eig : ι → ℝ)
    (hd : ∀ (y : H) j, b.repr (C y) j = eig j * b.repr y j) (he : ∀ j, 0 ≤ eig j)
    {η : ℝ} (hη : 0 < η) (hs : Summable (fun j => eig j / (eig j + η))) :
    (∀ j, eig j / (eig j + η) ≤ ‖C‖ / (‖C‖ + η)) ∧
    ‖C‖ / (‖C‖ + η) ≤ ∑' j, eig j / (eig j + η) := by
  let D := ∑' j, eig j / (eig j + η)
  have hq (j : ι) := div_nonneg (he j) (add_nonneg (he j) hη.le)
  have hD : 0 ≤ D := tsum_nonneg hq
  have hu (j : ι) : eig j ≤ ‖C‖ := by
    have h := lp.norm_apply_le_norm (by norm_num) (b.repr (C (b j))) j
    rw [hd, b.repr.norm_map, b.repr_apply_apply, real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one, one_pow, mul_one, Real.norm_eq_abs, abs_of_nonneg (he j)] at h
    exact h.trans (by simpa only [b.orthonormal.norm_eq_one, mul_one] using C.le_opNorm (b j))
  constructor
  · intro j
    rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (he j) hη) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hu j) hη.le]
  rw [div_le_iff₀ (by positivity)]
  let M := D * (‖C‖ + η)
  have hm : 0 ≤ M := by unfold M; positivity
  have hle (j : ι) : eig j ≤ M :=
    ((div_le_iff₀ (add_pos_of_nonneg_of_pos (he j) hη)).mp
      (hs.le_tsum j (fun k _ => hq k))).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (hu j) η) hD)
  apply C.opNorm_le_bound hm
  intro y
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).mp
  rw [mul_pow]
  refine hasSum_le (fun j => ?_) (parseval b (C y)) ((parseval b y).mul_left (M^2))
  rw [hd, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (he j) (hle j) _) (sq_nonneg _)

end Spectrum

section Whitening

variable {H ι : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- Conjugate an operator by a symmetric whitening map. -/
def sandwich (T : H ≃L[ℝ] H) (A : H →L[ℝ] H) : H →L[ℝ] H :=
  (T.toContinuousLinearMap.comp A).comp T.toContinuousLinearMap

private def sandMap (T : H ≃L[ℝ] H) : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) where
  toFun := sandwich T
  map_add' A D := by ext; simp [sandwich]
  map_smul' r A := by ext; simp [sandwich]
  cont := by unfold sandwich; fun_prop

private theorem sand_outer (T : H ≃L[ℝ] H) (ht : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (z : H) :
    sandMap T (outer z) = outer (T z) := by
  apply ContinuousLinearMap.ext
  intro y
  change T (outer z (T y)) = outer (T z) y
  rw [outer, outer, rankOne_apply, rankOne_apply, ht, map_smul]

private theorem sample_identity (T : H ≃L[ℝ] H) (ht : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (C : H →L[ℝ] H) {n : ℕ} (hn : 0 < n) (y : Fin n → H) :
    sandwich T (C - (n : ℝ)⁻¹ • ∑ i, outer (y i)) =
      (n : ℝ)⁻¹ • ∑ i, (sandwich T C - outer (T (y i))) := by
  change sandMap T _ = (n : ℝ)⁻¹ • ∑ i, (sandMap T C - outer (T (y i)))
  rw [map_sub, map_smul, map_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
    inv_smul_smul₀ (show (n : ℝ) ≠ 0 by positivity)]
  simp_rw [sand_outer T ht]

/-- Effective dimension at regularization level `η`. -/
def effective (eig : ι → ℝ) (η : ℝ) := ∑' j, eig j / (eig j + η)

/-- The threshold in Fischer and Steinwart (2020), Lemma 6.8. -/
def threshold (eig : ι → ℝ) (c A α τ η : ℝ) (n : ℕ) : ℝ :=
  let g := Real.log (2 * Real.exp 1 * effective eig η * (1 + η/c))
  4*A^2*τ*g / (3*(n : ℝ)*η^α) + Real.sqrt (2*A^2*τ*g / ((n : ℝ)*η^α))

private theorem threshold_leverage (eig : ι → ℝ) {c A α τ η : ℝ} {n : ℕ}
    (hn : 0 < n) (hc : 0 < c) (hη : 0 < η) (hτ : 1 ≤ τ)
    (hd : 1 ≤ effective eig η / (c / (c + η))) :
    (n : ℝ)⁻¹ * radius (n * (A^2 / η^α) * (c / (c + η))) (2 * (A^2 / η^α))
      (τ * Real.log (2 * Real.exp 1 * (effective eig η / (c / (c + η))))) ≤
        threshold eig c A α τ η n := by
  have hn' : 0 < (n : ℝ) := by positivity
  have he := Real.rpow_pos_of_pos hη α
  have hr : c / (c + η) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hg := log_dim_ge_one hd
  have eid : 2 * Real.exp 1 * effective eig η * (1 + η/c) =
      2 * Real.exp 1 * (effective eig η / (c / (c + η))) := by field_simp
  unfold threshold radius
  rw [eid, mul_add]
  generalize Real.log _ = g at hg ⊢
  refine add_le_add (le_of_eq (by field_simp; ring)) ?_
  rw [inv_mul_eq_div]
  have hs : 0 ≤ 2 * (n * (A ^ 2 / η ^ α) * (c / (c + η))) * (τ * g) := by positivity
  refine le_trans (le_of_eq (show _ = Real.sqrt
      (2 * (n * (A^2 / η^α) * (c / (c + η))) * (τ * g) / (n : ℝ)^2) by
        rw [Real.sqrt_div hs, Real.sqrt_sq hn'.le])) ?_
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ 2 * (n * (A^2 / η^α) * 1) * (τ * g) / (n : ℝ)^2 := by gcongr
    _ = _ := by field_simp

end Whitening

section RKHS

variable {H X ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [MeasurableSpace X] [RKHS ℝ H X ℝ] [Countable ι]

/-- The evaluation feature. -/
def feature (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (x : X) : H := RKHS.kerFun H x 1

/-- Uncentered covariance of the evaluation feature. -/
def covariance (P : Measure X) : H →L[ℝ] H := covarianceOperator (P.map (feature H))

/-- Empirical uncentered covariance. -/
def empirical {n : ℕ} (x : Fin n → X) : H →L[ℝ] H :=
  (n : ℝ)⁻¹ • ∑ i, rankOne ℝ (feature H (x i)) (feature H (x i))

private theorem feature_mean (P : Measure X) [IsProbabilityMeasure P]
    (hm : Measurable (feature H (X := X))) (κ : ℝ) (hb : ∀ x, ‖feature H (X := X) x‖ ≤ κ) :
    Integrable (fun x => outer (feature H x)) P ∧
      (∫ x, outer (feature H x) ∂P) = (covariance P : H →L[ℝ] H) := by
  have h2 : MemLp (feature H) 2 P := MemLp.of_bound hm.aestronglyMeasurable κ (.of_forall hb)
  have hlaw : MemLp id 2 (P.map (feature H)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id h2.aemeasurable).2 h2
  have hi := Integrable.of_bound (outer_sm hm.stronglyMeasurable).aestronglyMeasurable
    (κ^2) (outer_bound (P := P) (.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2))
  refine ⟨hi, ContinuousLinearMap.ext fun y => ?_⟩
  rw [ContinuousLinearMap.integral_apply hi, covariance, covarianceOperator_apply hlaw,
    integral_map hm.aemeasurable
      (show AEStronglyMeasurable (fun u : H => ⟪y, u⟫ • u) _ from by fun_prop)]
  simp only [outer, rankOne_apply, real_inner_comm y (feature H _)]

/-- Fischer–Steinwart (2020), Lemma 6.8. Only the covariate marginal
enters this statement. The null eigenspaces are handled by their zero
second moments, even when the embedding exponent is strictly below one. -/
theorem fischerSteinwart68 (P : Measure X) [IsProbabilityMeasure P]
    (b : HilbertBasis ι ℝ H) (eig : ι → ℝ) (A α : ℝ)
    (hkernel : Measurable (fun xy : X × X => ⟪feature H xy.1, feature H xy.2⟫))
    (hbound : ∃ κ : ℝ, ∀ x : X, ‖feature H x‖ ≤ κ)
    (hpos : 0 < ‖(covariance P : H →L[ℝ] H)‖) (he : ∀ j, 0 ≤ eig j)
    (hdiag : ∀ (f : H) (j : ι), b.repr (covariance P f) j = eig j * b.repr f j)
    (hA : 0 < A) (ha : 0 < α ∧ α ≤ 1)
    (hemb : ∀ᵐ x ∂P, ∀ s : Finset ι,
      (∑ j : s, (eig j)^(α-1) * ((b j) x)^2) ≤ A^2)
    (η τ : ℝ) (n : ℕ) (T : H ≃L[ℝ] H) (hη : 0 < η) (hτ : 1 ≤ τ) (hn : 0 < n)
    (hT : ∀ (h : H) j, b.repr (T h) j = (Real.sqrt (eig j+η))⁻¹*b.repr h j) :
    (Measure.pi (fun _ : Fin n => P)).real
      {x | threshold eig ‖(covariance P : H →L[ℝ] H)‖ A α τ η n <
        ‖sandwich T (covariance P - empirical x)‖} ≤ 2 * Real.exp (-τ) := by
  obtain ⟨κ, hk⟩ := hbound
  have hm := MeasurableFeatureMap.measurable_of_kernel (feature H) hkernel
  obtain ⟨hi, hc⟩ := feature_mean P hm κ hk
  let C : H →L[ℝ] H := covariance P
  let c := ‖C‖
  let B := A^2 / η^α
  let ρ := c / (c + η)
  let q := fun j => eig j / (eig j + η)
  let z := fun x : X => T (feature H x)
  have hB : 0 < B := by unfold B; positivity
  have hc0 : 0 < c := hpos
  have hr : 0 < ρ := by unfold ρ; positivity
  have ht : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫ :=
    diagonal_symm (C := T.toContinuousLinearMap) b (fun j => (Real.sqrt (eig j+η))⁻¹) hT
  have hsm : StronglyMeasurable z := T.continuous.comp_stronglyMeasurable hm.stronglyMeasurable
  have hb : ∀ᵐ x ∂P, ‖z x‖^2 ≤ B := by
    apply leverage b eig hi hc hdiag he hη ha T hT
    have hev (x : X) (j : ι) : b.repr (feature H x) j = b j x := by
      rw [b.repr_apply_apply]
      simp [feature]
    simpa only [hev] using hemb
  have hmean : (∫ x, outer (z x) ∂P) = sandwich T C := by
    change (∫ x, outer (z x) ∂P) = sandMap T (covariance P)
    simpa only [z, sand_outer T ht, hc] using (sandMap T).integral_comp_comm hi
  have hd (y : H) (j : ι) : b.repr (sandwich T C y) j = q j * b.repr y j := by
    change b.repr (T (covariance P (T y))) j = _
    rw [hT, hdiag, hT]
    have hp := add_pos_of_nonneg_of_pos (he j) hη
    unfold q
    field_simp [Real.sqrt_pos.mpr hp]
    rw [Real.sq_sqrt hp.le]
  have hq (j : ι) : 0 ≤ q j := div_nonneg (he j) (add_nonneg (he j) hη.le)
  have hs := trace_finite b q hsm hb hmean hd hq
  obtain ⟨hu, hl⟩ := norm_scale b eig hdiag he hη hs
  have hD : 1 ≤ effective eig η / ρ := (one_le_div hr).mpr hl
  have hdata := iid_outer b q hn hB hr hsm hb hmean hd (fun j => ⟨hq j, hu j⟩) hs
  have hdim : (∑' j, n * B * q j) / (n * B * ρ) = effective eig η / ρ := by
    rw [tsum_mul_left, mul_div_mul_left _ _ (show (n : ℝ) * B ≠ 0 by positivity)]
    rfl
  have htail := operator_quantile hdata (hdim.symm ▸ hD) hτ
  rw [hdim] at htail
  refine le_trans (measureReal_mono ?_) htail
  intro x hx
  change threshold eig c A α τ η n < ‖sandwich T (C - (n : ℝ)⁻¹ •
    ∑ i, outer (feature H (x i)))‖ at hx
  rw [sample_identity T ht C hn (fun i => feature H (x i)), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hx
  have hle := threshold_leverage eig (α := α) (A := A) hn hc0 hη hτ hD
  exact (mul_lt_mul_iff_right₀ (show 0 < (n : ℝ)⁻¹ by positivity)).mp (hle.trans_lt hx)

end RKHS

end HilbertOperatorBernstein
