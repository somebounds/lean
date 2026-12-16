import Mathlib

/-!
# The multivariate central limit theorem in `ℝ^K`

From Mathlib's one-dimensional CLT (`tendstoInDistribution_inv_sqrt_mul_sum`) and its
Cramér–Wold theorem (`TendstoInDistribution.of_inner`): if `e_0, e_1, …` are i.i.d. in
`ℝ^K`, square integrable, centered, with covariance `S`, then
`N^{-1/2} ∑_{i<N} e_i → N(0,S)` in distribution.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset RealInnerProductSpace Matrix

namespace MultivariateCLT

variable {K : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Changing the limit variable to one with the same law. -/
lemma TendstoInDistribution.of_map_eq {E Ω'' : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : ℕ → Ω → E} {Y : Ω' → E} {Y' : Ω'' → E}
    (h : TendstoInDistribution X atTop Y (fun _ => P) P') (hY' : AEMeasurable Y' P'')
    (heq : P'.map Y = P''.map Y') :
    TendstoInDistribution X atTop Y' (fun _ => P) P'' where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := hY'
  tendsto := by
    have := h.tendsto
    convert this using 2
    congr 1
    exact Subtype.ext heq.symm

theorem multivariate_clt (S : Matrix (Fin K) (Fin K) ℝ) (hS : S.PosSemidef)
    (e : ℕ → Ω → EuclideanSpace ℝ (Fin K))
    (hindep : iIndepFun e P) (hident : ∀ j, IdentDistrib (e j) (e 0) P P)
    (hL2 : MemLp (e 0) 2 P)
    (hmean : ∀ t : EuclideanSpace ℝ (Fin K), P[fun ω => ⟪e 0 ω, t⟫] = 0)
    (hcov : ∀ t : EuclideanSpace ℝ (Fin K), P[fun ω => ⟪e 0 ω, t⟫ ^ 2] = t ⬝ᵥ S *ᵥ t)
    (Z : Ω' → EuclideanSpace ℝ (Fin K)) (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ k ∈ range n, e k ω) atTop Z
      (fun _ => P) P' := by
  have hmeas : ∀ k, AEMeasurable (e k) P := fun k => (hident k).aemeasurable_fst
  have hZn : ∀ n : ℕ, AEMeasurable (fun ω => (√(n : ℝ))⁻¹ • ∑ k ∈ range n, e k ω) P := by
    intro n
    have := Finset.aemeasurable_fun_sum (range n) fun k _ => hmeas k
    exact this.const_smul ((√(n : ℝ))⁻¹)
  refine TendstoInDistribution.of_inner (X := fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ k ∈ range n, e k ω)
    hZ.aemeasurable hZn fun t => ?_
  -- scalar projections
  set X : ℕ → Ω → ℝ := fun k ω => ⟪e k ω, t⟫ with hX
  have hproj : (fun (n : ℕ) ω => ⟪(√(n : ℝ))⁻¹ • ∑ k ∈ range n, e k ω, t⟫)
      = fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k ∈ range n, X k ω := by
    funext n ω
    rw [real_inner_smul_left, sum_inner]
  have hXind : iIndepFun X P :=
    hindep.comp (fun _ x => ⟪x, t⟫) fun _ => (continuous_id.inner continuous_const).measurable
  have hXid : ∀ k, IdentDistrib (X k) (X 0) P P := fun k =>
    (hident k).comp (continuous_id.inner continuous_const).measurable
  set v : ℝ := t ⬝ᵥ S *ᵥ t with hv
  have hv0 : 0 ≤ v := hS.dotProduct_mulVec_nonneg t
  -- the law of the limit projection
  have hlaw : P'.map (fun ω => ⟪Z ω, t⟫) = gaussianReal 0 v.toNNReal := by
    have hmap : P'.map (fun ω => ⟪Z ω, t⟫)
        = (multivariateGaussian 0 S).map (innerSL ℝ t) := by
      rw [← hZ.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable]
      congr 1
      funext ω
      simp [real_inner_comm]
    rw [hmap, IsGaussian.map_eq_gaussianReal]
    congr 1
    · rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id]
      simp
    · have hfun : (⇑(innerSL ℝ t) : EuclideanSpace ℝ (Fin K) → ℝ) = fun u => ⟪t, u⟫ := by
        ext u; simp
      rw [hfun, ← covarianceBilin_self IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian hS]
  rw [hproj]
  rcases eq_or_lt_of_le hv0 with hv0' | hvpos
  · -- degenerate direction: every projection vanishes almost surely
    have hX0 : ∀ k, X k =ᵐ[P] 0 := by
      intro k
      have h2 : ∫ ω, X k ω ^ 2 ∂P = 0 := by
        have e1 : ∫ ω, X k ω ^ 2 ∂P = ∫ ω, X 0 ω ^ 2 ∂P :=
          ((hXid k).comp (continuous_pow 2).measurable).integral_eq
        rw [e1]
        have := hcov t
        simp only [hX]
        rw [this, ← hv]
        exact hv0'.symm
      have hint : Integrable (fun ω => X k ω ^ 2) P := by
        have : MemLp (X k) 2 P := by
          have h0 : MemLp (X 0) 2 P := by
            simpa [hX] using hL2.inner_const t
          exact (hXid k).memLp_iff.2 h0
        exact this.integrable_sq
      have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).1 h2
      filter_upwards [this] with ω hω
      simpa using hω
    have hall : ∀ᵐ ω ∂P, ∀ k, X k ω = 0 := ae_all_iff.2 fun k => hX0 k
    have hlaw0 : P'.map (fun ω => ⟪Z ω, t⟫) = Measure.dirac 0 := by
      rw [hlaw, ← hv0']; simp [gaussianReal_zero_var]
    have hmap0 : ∀ n : ℕ, P.map (fun ω => (√(n : ℝ))⁻¹ * ∑ k ∈ range n, X k ω)
        = Measure.dirac 0 := by
      intro n
      rw [Measure.map_congr (g := fun _ => (0 : ℝ)) ?_, Measure.map_const]
      · simp
      · filter_upwards [hall] with ω hω
        simp [hω]
    refine ⟨fun n => ?_, ?_, ?_⟩
    · exact (Finset.aemeasurable_fun_sum _ fun k _ => (hXid k).aemeasurable_fst).const_mul _
    · exact (hZ.aemeasurable.inner aemeasurable_const)
    · refine tendsto_const_nhds.congr fun n => ?_
      apply Subtype.ext
      simp only [hmap0 n, hlaw0]
  · -- nondegenerate direction: the standardized one-dimensional CLT
    have hsv : 0 < √v := Real.sqrt_pos.2 hvpos
    set X' : ℕ → Ω → ℝ := fun k ω => X k ω / √v with hX'
    have hX'ind : iIndepFun X' P :=
      hXind.comp (fun _ x => x / √v) fun _ => measurable_id.div_const _
    have hX'id : ∀ k, IdentDistrib (X' k) (X' 0) P P := fun k =>
      (hXid k).comp (measurable_id.div_const _)
    have h0 : P[X' 0] = 0 := by
      simp only [hX', hX]
      rw [integral_div, hmean t, zero_div]
    have h1 : P[X' 0 ^ 2] = 1 := by
      have : (X' 0 ^ 2) = fun ω => X 0 ω ^ 2 / v := by
        funext ω; simp only [hX', Pi.pow_apply, div_pow, Real.sq_sqrt hv0]
      rw [this, integral_div]
      simp only [hX]
      rw [hcov t, ← hv, div_self hvpos.ne']
    have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hclt := tendstoInDistribution_inv_sqrt_mul_sum hY h0 h1 hX'ind hX'id
    have hc := hclt.continuous_comp (g := fun x => √v * x) (continuous_const.mul continuous_id)
    have hseq : (fun (n : ℕ) => (fun x => √v * x) ∘
        (fun ω => (√(n : ℝ))⁻¹ * ∑ k ∈ range n, X' k ω))
        = fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k ∈ range n, X k ω := by
      funext n ω
      simp only [Function.comp, hX', ← Finset.sum_div]
      rw [mul_left_comm]
      congr 1
      field_simp
    rw [hseq] at hc
    refine TendstoInDistribution.of_map_eq hc (hZ.aemeasurable.inner aemeasurable_const) ?_
    rw [hlaw, Function.comp_id, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hv0, Real.coe_toNNReal _ hv0]

end MultivariateCLT
