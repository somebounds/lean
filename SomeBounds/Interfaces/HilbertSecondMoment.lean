import SomeBounds.Interfaces.CondSymmetrizable

/-!
# Second moments for Hilbert-valued marks

The argument works in the finite-dimensional span of the marks.
Conditioning freezes the marks without requiring any global bound on their norms.
-/

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

noncomputable section
namespace SomeBounds.Symmetrizable

private theorem lift_second_moment {Ω R H : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {U : Fin n → Ω → R} {cV : ℝ} (A : Fin n → H) {ζ : Fin n → R → ℝ}
    (ζi : ∀ i, MemLp (fun ω => ζ i (U i ω)) 2 μ)
    (h : ∀ a : Fin n → ℝ, variance (fun ω => ∑ i, (ζ i (U i ω) - ∫ z, ζ i (U i z) ∂μ) * a i) μ ≤
      cV * ∑ i, (a i)^2 * ∫ ω, ζ i (U i ω)^2 ∂μ) :
    ∫ ω, ‖∑ i, (ζ i (U i ω) - ∫ ω', ζ i (U i ω') ∂μ) • A i‖ ^ 2 ∂μ ≤
      cV * ∑ i, ‖A i‖ ^ 2 * ∫ ω, ζ i (U i ω) ^ 2 ∂μ := by
  let S := Submodule.span ℝ (Set.range A)
  let A' (i : Fin n) : S := ⟨A i, Submodule.subset_span ⟨i, rfl⟩⟩
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range A)
  let B := stdOrthonormalBasis ℝ S
  have par (x : S) : ‖x‖ ^ 2 = ∑ b, ⟪B b, x⟫ ^ 2 := by
    rw [← B.sum_sq_norm_inner_right x]; simp
  have nor (x : Fin n → ℝ) : ‖∑ i, x i • A i‖ ^ 2 = ∑ b, (∑ i, x i * ⟪B b, A' i⟫) ^ 2 := by
    have e : (∑ i, x i • A i) = ((∑ i, x i • A' i : S) : H) := by simp [A']
    rw [e, Submodule.norm_coe, par]
    simp [inner_sum, inner_smul_right]
  let m i := ∫ ω', ζ i (U i ω') ∂μ
  have I (b) (i) : MemLp (fun ω => (ζ i (U i ω) - m i) * ⟪B b, A' i⟫) 2 μ :=
    ((ζi i).sub (memLp_const _)).mul_const _
  have sq (b) : Integrable (fun ω => (∑ i, (ζ i (U i ω) - m i) * ⟪B b, A' i⟫) ^ 2) μ :=
    (memLp_finsetSum _ fun i _ => I b i).integrable_sq
  have one (b) : ∫ ω, (∑ i, (ζ i (U i ω) - m i) * ⟪B b, A' i⟫) ^ 2 ∂μ ≤
      cV * ∑ i, ⟪B b, A' i⟫ ^ 2 * ∫ ω, ζ i (U i ω) ^ 2 ∂μ := by
    have k := h (fun i => ⟪B b, A' i⟫)
    have mean : ∫ ω, ∑ i, (ζ i (U i ω) - m i) * ⟪B b, A' i⟫ ∂μ = 0 := by
      rw [integral_finsetSum _ fun i _ => (I b i).integrable (by norm_num)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_mul_const, integral_sub ((ζi i).integrable (by norm_num)) (integrable_const _)]
      simp [m]
    rw [variance_eq_integral (memLp_finsetSum _ fun i _ => I b i).aestronglyMeasurable.aemeasurable,
      mean] at k
    simp only [sub_zero] at k
    exact k
  simp only [nor]
  rw [integral_finsetSum _ fun b _ => sq b]
  refine (Finset.sum_le_sum fun b _ => one b).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← par]; rfl


/-- Singleton tests suffice to bound the second moment in every real inner product space. -/
theorem hilbert_second_moment {Ω R H : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {U V : Fin n → Ω → R} {Φ : (ℝ → ℝ) → Prop} {C : (Fin n → Ω → ℝ) → Prop} {cS cV : ℝ}
    (h : Symmetrizable μ U V Φ C cS cV) (A : Fin n → H) {ζ : Fin n → R → ℝ}
    (ζm : ∀ i, Measurable (ζ i)) (ζi : ∀ i, MemLp (fun ω => ζ i (U i ω)) 2 μ) :
    ∫ ω, ‖∑ i, (ζ i (U i ω) - ∫ ω', ζ i (U i ω') ∂μ) • A i‖ ^ 2 ∂μ ≤
      cV * ∑ i, ‖A i‖ ^ 2 * ∫ ω, ζ i (U i ω) ^ 2 ∂μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : C (fun _ _ => 0) := h.fixed_center (fun _ => 0)
  let m i := ∫ ω', ζ i (U i ω') ∂μ
  refine lift_second_moment A ζi ?_
  intro a
  let ψ : Fin 1 → Fin n → R → ℝ := fun _ i r => n * (ζ i r * a i)
  have ψL (j i) : MemLp (fun ω => ψ j i (U i ω)) 2 μ := ((ζi i).mul_const _).const_mul _
  have k := h.var_sup_le ψ (fun _ _ _ => 0) (fun j i => ((ζm i).mul_const _).const_mul _) ψL
    (fun _ => h0) (fun _ _ => measurable_const) (fun _ _ => MemLp.zero)
  have e (ω) : (⨆ j, (empAvg U (ψ j) ω - popAvg μ U (ψ j))) =
      ∑ i, (ζ i (U i ω) - m i) * a i := by
    rw [ciSup_unique]
    simp only [empAvg, popAvg, ψ, integral_const_mul, integral_mul_const, ← Finset.mul_sum]
    rw [mul_div_cancel_left₀ _ n0.ne', mul_div_cancel_left₀ _ n0.ne', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e, ciSup_unique, sub_zero] at k
  refine k.trans (le_of_eq ?_)
  rw [integral_div, integral_finsetSum _ fun i _ => (ψL default i).integrable_sq]
  simp only [ψ, mul_pow, integral_const_mul, integral_mul_const, ← Finset.mul_sum]
  field_simp
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Separate draws give the sharp constant one by orthogonality. -/
theorem independent_second_moment {Ω R H : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {U : Fin n → Ω → R}
    (hind : iIndepFun U μ) (A : Fin n → H) {ζ : Fin n → R → ℝ}
    (ζm : ∀ i, Measurable (ζ i)) (ζi : ∀ i, MemLp (fun ω => ζ i (U i ω)) 2 μ) :
    ∫ ω, ‖∑ i, (ζ i (U i ω) - ∫ ω', ζ i (U i ω') ∂μ) • A i‖ ^ 2 ∂μ ≤
      ∑ i, ‖A i‖ ^ 2 * ∫ ω, ζ i (U i ω) ^ 2 ∂μ := by
  suffices hs : (∫ ω, ‖∑ i, (ζ i (U i ω) - ∫ ω', ζ i (U i ω') ∂μ) • A i‖ ^ 2 ∂μ) ≤
      1 * ∑ i, ‖A i‖ ^ 2 * ∫ ω, ζ i (U i ω) ^ 2 ∂μ by simpa using hs
  refine lift_second_moment A ζi ?_
  intro a
  let m i := ∫ ω, ζ i (U i ω) ∂μ
  let X (i : Fin n) (ω : Ω) := (ζ i (U i ω) - m i) * a i
  have hX i : MemLp (X i) 2 μ := ((ζi i).sub (memLp_const _)).mul_const _
  have hi : iIndepFun X μ := hind.comp (fun i r => (ζ i r - m i) * a i)
    (fun i => ((ζm i).sub measurable_const).mul_const _)
  change variance (fun ω => ∑ i, X i ω) μ ≤ _
  rw [show (fun ω => ∑ i, X i ω) = ∑ i, X i by ext; simp, one_mul,
    IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hi.indepFun hij)]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold X
  rw [variance_mul_const, variance_sub_const (ζi i).aestronglyMeasurable, mul_comm]
  exact mul_le_mul_of_nonneg_left (variance_le_expectation_sq (ζi i).aestronglyMeasurable)
    (sq_nonneg _)

/-- Each past has its own joint kernel. The marks may depend on that past. -/
theorem CondSymmetrizable.hilbert_fiber
    {Ω H : Type*} {m₀ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Measure Ω} {𝒢 : MeasurableSpace Ω} {h𝒢 : 𝒢 ≤ m₀} {n : ℕ}
    {U : Ω → Fin n → ℝ} {κ : Ω → Measure (WavePair n ℝ)}
    {Φ : (ℝ → ℝ) → Prop} {C : Ω → (Fin n → WavePair n ℝ → ℝ) → Prop} {cS cV : ℝ}
    (h : CondSymmetrizable P 𝒢 h𝒢 U κ Φ C cS cV)
    (A : Fin n → Ω → H) (ω : Ω) (hi : ∀ i : Fin n, MemLp (fun x => x.1 i) 2 (κ ω)) :
    (∫ x, ‖∑ i, (x.1 i - ∫ y, y.1 i ∂κ ω) • A i ω‖ ^ 2 ∂κ ω) ≤
      cV * ∑ i, ‖A i ω‖ ^ 2 * ∫ x, (x.1 i)^2 ∂κ ω := by
  have : IsProbabilityMeasure (κ ω) := h.prob ω
  exact hilbert_second_moment (h.fiber ω) (fun i => A i ω) (ζ := fun _ => id)
    (fun _ => measurable_id) hi

end SomeBounds.Symmetrizable
