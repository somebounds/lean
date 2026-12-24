import SomeBounds.Interfaces.HilbertSecondMoment
import SomeBounds.Interfaces.SymmetrizableAssignment

/-!
# Conditional expectations of marked wave sums

The past can be any sub-σ-algebra. Only the wave takes values in a
standard Borel space. The test may depend measurably on the past.
-/

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
namespace SomeBounds.Symmetrizable
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : MeasurableSpace Ω} {h𝒢 : 𝒢 ≤ m₀}

/-- Evaluating a past-dependent function against a step kernel gives a
version of its conditional expectation. -/
theorem StepKernel.conditional_integral {R : Type*} [mR : MeasurableSpace R]
    [StandardBorelSpace R] [Nonempty R] {U : Ω → R} {κ : Ω → Measure R}
    (h : StepKernel P 𝒢 h𝒢 U κ) (hu : Measurable[m₀] U) {f : Ω × R → ℝ}
    (hf : Measurable[𝒢.prod mR] f) (hi : Integrable (fun ω => f (ω, U ω)) P) :
    (∀ᵐ ω ∂P, Integrable (fun x => f (ω, x)) (κ ω)) ∧
      P[fun ω => f (ω, U ω) | 𝒢] =ᵐ[P] fun ω => ∫ x, f (ω, x) ∂κ ω := by
  let K : @Kernel Ω R 𝒢 mR :=
    ⟨κ, Measure.measurable_of_measurable_coe κ (fun _ hs => h.meas_apply hs)⟩
  have : IsMarkovKernel K := ⟨h.prob⟩
  have hX : Measurable[m₀, 𝒢] (id : Ω → Ω) := fun t ht => h𝒢 t ht
  have hK := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := P) (κ := K) (Y := U) hX hu (by
      refine Measure.ext_prod fun {s t} hs ht => ?_
      rw [Measure.map_apply (hX.prodMk hu) (hs.prod ht),
        Measure.compProd_apply_prod hs ht, @setLIntegral_map Ω Ω m₀ 𝒢 P _ _ _ hs (K.measurable_coe ht) hX]
      exact (h.law ht hs).symm)
  have hi' := (integrable_map_measure hf.aestronglyMeasurable
    (hX.prodMk hu).aemeasurable).mpr hi
  have hh := (hi'.aestronglyMeasurable.ae_integrable_condDistrib_map_iff
    hX.aemeasurable hu.aemeasurable).mpr hi'
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := P) hX hu.aemeasurable hf.stronglyMeasurable hi
  rw [MeasurableSpace.comap_id] at hcond
  have both := ae_of_ae_map hX.aemeasurable (hK.and hh.1)
  constructor
  · filter_upwards [both] with ω hω
    change Integrable _ (K ω)
    simp only [id_eq] at hω
    rw [← hω.1]
    exact hω.2
  · filter_upwards [both, hcond] with ω hω hc
    change _ = ∫ x, f (ω, x) ∂K ω
    simp only [id_eq] at hω
    rw [← hω.1]
    exact hc

/-- Nonnegative tests may have infinite expectation. -/
theorem StepKernel.conditional_lintegral {R : Type*} [mR : MeasurableSpace R]
    {U : Ω → R} {κ : Ω → Measure R}
    (h : StepKernel P 𝒢 h𝒢 U κ) (hu : Measurable[m₀] U) {f : Ω × R → ℝ≥0∞}
    (hf : Measurable[𝒢.prod mR] f) :
    P⁻[fun ω => f (ω, U ω) | 𝒢] =ᵐ[P] fun ω => ∫⁻ x, f (ω, x) ∂κ ω := by
  let K : @Kernel Ω R 𝒢 mR :=
    ⟨κ, Measure.measurable_of_measurable_coe κ (fun _ hs => h.meas_apply hs)⟩
  have : IsMarkovKernel K := ⟨h.prob⟩
  have hX : Measurable[m₀, 𝒢] (id : Ω → Ω) := fun t ht => h𝒢 t ht
  let μ := @Measure.map Ω Ω m₀ 𝒢 id P
  have hK : @Measure.map Ω (Ω × R) m₀ (𝒢.prod mR) (fun ω => (id ω, U ω)) P = μ ⊗ₘ K := by
    unfold μ
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.map_apply (hX.prodMk hu) (hs.prod ht),
      Measure.compProd_apply_prod hs ht, @setLIntegral_map Ω Ω m₀ 𝒢 P _ _ _ hs (K.measurable_coe ht) hX]
    exact (h.law ht hs).symm
  have m := hf.lintegral_kernel_prod_right' (κ := K)
  symm
  refine ae_eq_condLExp h𝒢 P _ m fun s hs => ?_
  have eq := Measure.setLIntegral_compProd (μ := μ) (κ := K) hf hs MeasurableSet.univ
  simp only [Measure.restrict_univ] at eq
  rw [← hK, @setLIntegral_map Ω (Ω × R) m₀ (𝒢.prod mR) P _ _ _ (hs.prod MeasurableSet.univ) hf (hX.prodMk hu)] at eq
  unfold μ at eq
  rw [@setLIntegral_map Ω Ω m₀ 𝒢 P _ _ _ hs m hX] at eq
  have ep : (fun ω => (id ω, U ω)) ⁻¹' (s ×ˢ Set.univ) = s := by ext; simp
  rw [ep] at eq
  exact eq.symm

variable {n : ℕ} {U : Ω → Fin n → ℝ}

private theorem lift_step {V : Type*} [MeasurableSpace V] {κ : Ω → Measure V}
    {q : V → Fin n → ℝ} (mq : Measurable q)
    (h : StepKernel P 𝒢 h𝒢 U (fun ω => (κ ω).map q)) (hu : Measurable[m₀] U)
    {f : Ω × (Fin n → ℝ) → ℝ} (hf : Measurable[𝒢.prod (inferInstance : MeasurableSpace (Fin n → ℝ))] f)
    (hi : Integrable (fun ω => f (ω, U ω)) P) :
    (∀ᵐ ω ∂P, Integrable (fun x => f (ω, q x)) (κ ω)) ∧
      P[fun ω => f (ω, U ω) | 𝒢] =ᵐ[P] fun ω => ∫ x, f (ω, q x) ∂κ ω := by
  obtain ⟨a,b⟩ := h.conditional_integral hu hf hi
  have m ω : Measurable (fun x => f (ω, x)) := hf.comp measurable_prodMk_left
  refine ⟨a.mono fun ω hω => (integrable_map_measure
    (m ω).aestronglyMeasurable mq.aemeasurable).mp hω, b.trans ?_⟩
  exact Eventually.of_forall fun ω => integral_map mq.aemeasurable (m ω).aestronglyMeasurable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared norm of a marked sum with past-conditional centering. -/
def markedSquare (P : Measure Ω) (𝒢 : MeasurableSpace Ω) (U : Ω → Fin n → ℝ)
    (A : Fin n → Ω → H) (ω : Ω) : ℝ :=
  ‖∑ i, (U ω i - P[fun z => U z i | 𝒢] ω) • A i ω‖ ^ 2

private theorem conditional_bound {V : Type*} [MeasurableSpace V] {κ : Ω → Measure V}
    (hp : ∀ ω, IsProbabilityMeasure (κ ω))
    {q : V → Fin n → ℝ} (mq : Measurable q)
    (h : StepKernel P 𝒢 h𝒢 U (fun ω => (κ ω).map q)) (hu : Measurable[m₀] U)
    (hL : ∀ i, MemLp (fun ω => U ω i) 2 P)
    {A : Fin n → Ω → H} (hA : ∀ i, StronglyMeasurable[𝒢] (A i))
    (c : ℝ)
    (bound : ∀ ω, (∀ i, MemLp (fun x => q x i) 2 (κ ω)) →
      (∫ x, ‖∑ i, (q x i - ∫ y, q y i ∂κ ω) • A i ω‖ ^ 2 ∂κ ω) ≤
      c * ∑ i, ‖A i ω‖ ^ 2 * ∫ x, (q x i)^2 ∂κ ω) :
    ∀ᵐ ω ∂P, P⁻[fun z => ENNReal.ofReal (markedSquare P 𝒢 U A z) | 𝒢] ω ≤
      ENNReal.ofReal (c * ∑ i, ‖A i ω‖ ^ 2 * P[fun z => (U z i)^2 | 𝒢] ω) := by
  let M := 𝒢.prod (inferInstance : MeasurableSpace (Fin n → ℝ))
  let m (i : Fin n) := P[fun z => U z i | 𝒢]
  have fst : Measurable[M,𝒢] (Prod.fst : Ω × (Fin n → ℝ) → Ω) := measurable_fst
  have ev (i : Fin n) : Measurable[M] (fun p : Ω × (Fin n → ℝ) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  let f := fun p : Ω × (Fin n → ℝ) => ‖∑ i, (p.2 i - m i p.1) • A i p.1‖ ^ 2
  have mf : Measurable[M] f := by
    unfold f
    apply Measurable.pow_const
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.norm
    refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
    have mm : StronglyMeasurable[𝒢] (m i) := stronglyMeasurable_condExp
    exact ((ev i).stronglyMeasurable.sub (mm.comp_measurable fst)).smul
      ((hA i).comp_measurable fst)
  have left := h.conditional_lintegral hu (ENNReal.measurable_ofReal.comp mf)
  have one i := (lift_step mq h hu (ev i) ((hL i).integrable one_le_two)).2
  have two i := lift_step mq h hu ((ev i).pow_const 2) (hL i).integrable_sq
  filter_upwards [left, ae_all_iff.mpr one, ae_all_iff.mpr (fun i => (two i).1),
    ae_all_iff.mpr (fun i => (two i).2)] with ω hw h1 h2 h3
  have l i : MemLp (fun x => q x i) 2 (κ ω) :=
    (memLp_two_iff_integrable_sq ((measurable_pi_apply i).comp mq).aestronglyMeasurable).mpr (h2 i)
  have em (i) : m i ω = ∫ y, q y i ∂κ ω := h1 i
  have es (i) : P[fun z => (U z i)^2 | 𝒢] ω = ∫ y, (q y i)^2 ∂κ ω := h3 i
  change P⁻[fun z => ENNReal.ofReal (markedSquare P 𝒢 U A z) | 𝒢] ω =
    ∫⁻ x, ENNReal.ofReal (f (ω, x)) ∂(κ ω).map q at hw
  have e (i) : MemLp (fun x => (q x i - m i ω) • A i ω) 2 (κ ω) := by
    have hsub := (l i).sub (memLp_const (m i ω))
    refine (memLp_two_iff_integrable_sq_norm
      (hsub.aestronglyMeasurable.smul aestronglyMeasurable_const)).mpr ?_
    change Integrable (fun x => ‖(q x i - m i ω) • A i ω‖ ^ 2) (κ ω)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact hsub.integrable_sq.mul_const _
  have hint : Integrable (fun x => f (ω, q x)) (κ ω) :=
    (memLp_two_iff_integrable_sq_norm
      (memLp_finsetSum univ fun i _ => e i).aestronglyMeasurable).mp
        (memLp_finsetSum univ fun i _ => e i)
  have mfω : Measurable (fun x => f (ω, x)) := mf.comp measurable_prodMk_left
  rw [hw, lintegral_map (f := fun x => ENNReal.ofReal (f (ω, x))) (ENNReal.measurable_ofReal.comp mfω) mq,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  simp only [f, em, es]
  exact ENNReal.ofReal_le_ofReal (bound ω l)


/-- Conditional second moment at random past-measurable marks.
The left side is a nonnegative conditional expectation and the marks need
no global moment bound. -/
theorem CondSymmetrizable.hilbert_condLExp
    {κ : Ω → Measure (WavePair n ℝ)} {Φ : (ℝ → ℝ) → Prop}
    {C : Ω → (Fin n → WavePair n ℝ → ℝ) → Prop} {cS cV : ℝ}
    (h : CondSymmetrizable P 𝒢 h𝒢 U κ Φ C cS cV) (hu : Measurable[m₀] U)
    (hL : ∀ i, MemLp (fun ω => U ω i) 2 P)
    {A : Fin n → Ω → H} (hA : ∀ i, StronglyMeasurable[𝒢] (A i)) :
    ∀ᵐ ω ∂P, P⁻[fun z => ENNReal.ofReal (markedSquare P 𝒢 U A z) | 𝒢] ω ≤
      ENNReal.ofReal (cV * ∑ i, ‖A i ω‖ ^ 2 * P[fun z => (U z i)^2 | 𝒢] ω) :=
  conditional_bound h.prob measurable_fst h.step hu hL hA cV (h.hilbert_fiber A)

/-- Separate draws given the past have sharp constant one. Independence is
required at every history of the chosen step kernel. -/
theorem StepKernel.independent_hilbert_condLExp
    {κ : Ω → Measure (Fin n → ℝ)} (h : StepKernel P 𝒢 h𝒢 U κ)
    (ind : ∀ ω, iIndepFun (fun i (x : Fin n → ℝ) => x i) (κ ω))
    (hu : Measurable[m₀] U) (hL : ∀ i, MemLp (fun ω => U ω i) 2 P)
    {A : Fin n → Ω → H} (hA : ∀ i, StronglyMeasurable[𝒢] (A i)) :
    ∀ᵐ ω ∂P, P⁻[fun z => ENNReal.ofReal (markedSquare P 𝒢 U A z) | 𝒢] ω ≤
      ENNReal.ofReal (∑ i, ‖A i ω‖ ^ 2 * P[fun z => (U z i)^2 | 𝒢] ω) := by
  have step : StepKernel P 𝒢 h𝒢 U (fun ω => (κ ω).map id) := by simpa only [Measure.map_id] using h
  have b := conditional_bound h.prob measurable_id step hu hL hA 1 (fun ω hx => by
    have : IsProbabilityMeasure (κ ω) := h.prob ω
    rw [one_mul]
    exact independent_second_moment (ind ω) (fun i => A i ω) (ζ := fun _ => id)
      (fun _ => measurable_id) hx)
  simpa only [one_mul] using b

end SomeBounds.Symmetrizable
