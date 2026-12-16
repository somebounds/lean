import SomeBounds.Vendor.SLT.RMT.MatBern

/-!
# B1: the intrinsic-dimension matrix Bernstein inequality (Tropp 2015, Thm 7.3.1), derived

From the shared trace-MGF bound `E tr exp(λS) ≤ tr exp(g(λ)V)` (`SLT.RMT.MatBern`, proved there from
Lieb's theorem and independence), with the Markov step on `ψ(a) = e^a − a − 1` and the convexity
bound `tr(exp(gV) − I) ≤ intdim(V)(e^{g‖V‖} − 1)`, `intdim(V) = tr V/‖V‖`.

This file: the deterministic steps.
-/

open Matrix RMT MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace IntrinsicBernstein

variable {n : ℕ}

theorem trace_exp_eq_spectral {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    trace (NormedSpace.exp A) = spectralTrace hA Real.exp := by
  rw [← CFC.real_exp_eq_normedSpace_exp (a := A) (ha := (show IsSelfAdjoint A from hA))]
  exact Matrix.trace_cfc_eq_spectralTrace hA Real.exp

theorem trace_eq_spectral {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    trace A = spectralTrace hA id := by
  have h := Matrix.trace_cfc_eq_spectralTrace hA id
  rwa [cfc_id ℝ A (show IsSelfAdjoint A from hA)] at h

theorem trace_exp_smul_eq_spectral {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.IsHermitian) (g : ℝ) :
    trace (NormedSpace.exp (g • V)) = spectralTrace hV fun x => Real.exp (g * x) := by
  have hg_self : IsSelfAdjoint g := by rw [isSelfAdjoint_iff]; simp
  have hgV : IsSelfAdjoint (g • V) := show (g • V).IsHermitian from hV.smul hg_self
  rw [← CFC.real_exp_eq_normedSpace_exp (a := g • V) (ha := hgV),
    ← cfc_comp_smul g Real.exp V Real.continuous_exp.continuousOn (show IsSelfAdjoint V from hV)]
  exact Matrix.trace_cfc_eq_spectralTrace hV _

/-- `ψ(a) = e^a − a − 1` is monotone on `[0, ∞)`. -/
theorem psi_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp a - a - 1 ≤ Real.exp b - b - 1 := by
  have h1 : Real.exp (b - a) - 1 ≥ b - a := by linarith [Real.add_one_le_exp (b - a)]
  have h2 : 1 ≤ Real.exp a := Real.one_le_exp ha
  have h3 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
  nlinarith [sub_nonneg.mpr hab]

/-- **The Markov event.** If `λ_max(B) ≥ a ≥ 0`, then `ψ(a) ≤ tr exp(B) − tr B − n`. -/
theorem psi_le_trace (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) {a : ℝ}
    (ha : 0 ≤ a) (hBa : a ≤ matrixLargestEigenvalue hn B) :
    Real.exp a - a - 1 ≤ trace (NormedSpace.exp B) - trace B - n := by
  rw [trace_exp_eq_spectral hB, trace_eq_spectral hB]
  unfold spectralTrace
  have hcard : (n : ℝ) = ∑ _i : Fin (Fintype.card (Fin n)), (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hnn : ∀ x : ℝ, 0 ≤ Real.exp x - id x - 1 := fun x => by
    simp only [id]; linarith [Real.add_one_le_exp x]
  set i0 : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => Real.exp (hB.eigenvaluesToEuclideanLin i) -
    id (hB.eigenvaluesToEuclideanLin i) - 1) (fun i _ => hnn _) (Finset.mem_univ i0))
  rw [matrixLargestEigenvalue_of_isHermitian hn hB] at hBa
  exact psi_mono ha hBa

theorem eig_nonneg {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosSemidef)
    (i : Fin (Fintype.card (Fin n))) : 0 ≤ hV.isHermitian.eigenvaluesToEuclideanLin i := by
  have h := hV.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) i)
  simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h
  exact h

/-- **The intrinsic-dimension step.** For `V ⪰ 0`:
`tr exp(gV) − n ≤ (tr V/‖V‖)(e^{g‖V‖} − 1)` (any real `g`, by convexity). -/
theorem trace_exp_sub_le_intdim {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosSemidef) (g : ℝ)
    (hv : 0 < ‖V‖) :
    trace (NormedSpace.exp (g • V)) - n ≤ trace V / ‖V‖ * (Real.exp (g * ‖V‖) - 1) := by
  rw [trace_exp_smul_eq_spectral hV.isHermitian, trace_eq_spectral hV.isHermitian]
  unfold spectralTrace
  have hcard : (n : ℝ) = ∑ _i : Fin (Fintype.card (Fin n)), (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  set l := hV.isHermitian.eigenvaluesToEuclideanLin i
  have hl0 : 0 ≤ l := eig_nonneg hV i
  have hlv : l ≤ ‖V‖ := eigenvaluesToEuclideanLin_le_norm hV.isHermitian i
  set θ := l / ‖V‖
  have hθ0 : 0 ≤ θ := div_nonneg hl0 hv.le
  have hθ1 : θ ≤ 1 := (div_le_one hv).mpr hlv
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (g * ‖V‖))
    (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
  have e : (1 - θ) • (0 : ℝ) + θ • (g * ‖V‖) = g * l := by
    simp only [smul_eq_mul, mul_zero, zero_add, θ]; field_simp
  rw [e] at hconv
  simp only [smul_eq_mul, Real.exp_zero, mul_one, id] at hconv ⊢
  linarith

/-- `ψ(a) ≥ e^a/4` for `a ≥ 1`. -/
theorem exp_le_four_psi {a : ℝ} (ha : 1 ≤ a) : Real.exp a ≤ 4 * (Real.exp a - a - 1) := by
  have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ a) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  nlinarith [sq_nonneg (a - 1), mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg a)]

theorem trace_psi_nonneg {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    0 ≤ trace (NormedSpace.exp B) - trace B - n := by
  rw [trace_exp_eq_spectral hB, trace_eq_spectral hB]
  unfold spectralTrace
  have hcard : (n : ℝ) = ∑ _i : Fin (Fintype.card (Fin n)), (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  have h := Real.add_one_le_exp (hB.eigenvaluesToEuclideanLin i)
  simp only [id]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Tropp's intrinsic-dimension matrix Bernstein, upper tail** (Tropp 2015, Thm 7.3.1). For
independent, centred, a.s. symmetric summands with `‖X_i‖ ≤ K`, any semidefinite upper bound
`\bar V ⪰ ∑ E X_i²` with `v = ‖\bar V‖ > 0`, and `t ≥ √v + K/3`:
`P(λ_max(∑ X_i) ≥ t) ≤ 4 (tr \bar V/‖\bar V‖) exp(−(t²/2)/(v + Kt/3))`. -/
theorem upperTail_intrinsic (hn : 0 < n) {N : ℕ} (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ} {Vb : Matrix (Fin n) (Fin n) ℝ}
    (h_independent : MatrixBernsteinIndependent X μ)
    (hVb : Vb.PosSemidef) (hVle : matrixBernsteinVarianceMatrix μ X ≤ Vb) (hσ : 0 < ‖Vb‖)
    (hK : 0 ≤ K) (ht : Real.sqrt ‖Vb‖ + K / 3 ≤ t)
    (h_integrable : ∀ i, Integrable (X i) μ)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
      4 * (trace Vb / ‖Vb‖) * Real.exp (-(t ^ 2 / 2) / (‖Vb‖ + K * t / 3)) := by
  set v := ‖Vb‖
  set V := matrixBernsteinVarianceMatrix μ X
  set l := matrixBernsteinOptimizingLambda v K t
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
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
  -- `l t ≥ 1`
  have hd : 0 < v + K * t / 3 := by positivity
  have hlt : l * t = t ^ 2 / (v + K * t / 3) := by
    simp only [l, matrixBernsteinOptimizingLambda]; ring
  have hlt1 : 1 ≤ l * t := by
    rw [hlt, le_div_iff₀ hd, one_mul]
    have hsv := Real.sq_sqrt hσ.le
    have h1 : Real.sqrt v ≤ t := le_trans (by linarith [div_nonneg hK (by norm_num : (0:ℝ) ≤ 3)]) ht
    nlinarith [Real.sqrt_nonneg v]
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
    have := exp_le_four_psi hlt1; linarith [Real.exp_pos (l * t)]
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
  have hint := trace_exp_sub_le_intdim hVb g hσ
  -- assemble
  have hgv : g * v - l * t = -(t ^ 2 / 2) / (v + K * t / 3) := by
    have := matrixBernstein_chernoffExponent_optimizingLambda (σ_sq := v) hσ hK ht0
    linarith
  have hfour := exp_le_four_psi hlt1
  have hdim0 : 0 ≤ trace Vb / v := div_nonneg (by
    rw [trace_eq_spectral hVb.isHermitian]; unfold spectralTrace
    exact Finset.sum_nonneg fun i _ => eig_nonneg hVb i) hσ.le
  calc (μ (matrixBernsteinUpperTailEvent hn X t)).toReal
      ≤ μ.real {ω | Real.exp (l * t) - l * t - 1 ≤ f ω} := hsub
    _ ≤ (trace Vb / v * (Real.exp (g * v) - 1)) / (Real.exp (l * t) - l * t - 1) := by
        rw [le_div_iff₀ hψ0, mul_comm]
        exact hmk.trans (hfI.trans hint)
    _ ≤ (trace Vb / v * Real.exp (g * v)) / (Real.exp (l * t) / 4) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hdim0)
          (by positivity) (by linarith)
    _ = 4 * (trace Vb / v) * Real.exp (g * v - l * t) := by
        rw [Real.exp_sub]; field_simp
    _ = _ := by rw [hgv]

/-- **Tropp's intrinsic-dimension matrix Bernstein, two-sided** (operator norm):
`P(‖∑ X_i‖ ≥ t) ≤ 8 (tr \bar V/‖\bar V‖) exp(−(t²/2)/(v + Kt/3))` for `t ≥ √v + K/3`. -/
theorem norm_intrinsic (hn : 0 < n) {N : ℕ} (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K t : ℝ} {Vb : Matrix (Fin n) (Fin n) ℝ}
    (h_independent : MatrixBernsteinIndependent X μ)
    (hVb : Vb.PosSemidef) (hVle : matrixBernsteinVarianceMatrix μ X ≤ Vb) (hσ : 0 < ‖Vb‖)
    (hK : 0 ≤ K) (ht : Real.sqrt ‖Vb‖ + K / 3 ≤ t)
    (h_integrable : ∀ i, Integrable (X i) μ)
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    (μ {ω | t ≤ ‖matrixBernsteinSum X ω‖}).toReal ≤
      8 * (trace Vb / ‖Vb‖) * Real.exp (-(t ^ 2 / 2) / (‖Vb‖ + K * t / 3)) := by
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  set Xn : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ := fun i ω => -X i ω
  have hup := upperTail_intrinsic hn X μ h_independent hVb hVle hσ hK ht h_integrable
    h_square_integrable h_mean_zero hX_symmetric h_norm_bound
  have hlo := upperTail_intrinsic hn Xn μ h_independent.neg hVb
    (by simpa [Xn] using hVle) hσ hK ht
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

end IntrinsicBernstein
