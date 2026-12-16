import Mathlib
import SomeBounds.Inference.InferenceLindeberg
import SomeBounds.Inference.InferenceSlutsky

/-! # Central limits conditional on the design

At sample size `n` the design lives on `(Ωd n, Pd n)` and, given the design `ω`, the
noise vector has law `κ n ω` for a Markov kernel `κ n`. The sample law is the
composition `Pd n ⊗ₘ κ n`.

* `RowLawCLT.uniform`: the Lindeberg–Feller limit holds uniformly over row laws. For
  every bounded continuous test `φ` and `ε > 0` there is `δ > 0` such that any
  independent centred row with total variance within `δ` of one and Lindeberg sum at
  threshold `δ` at most `δ` has `|E φ(∑ⱼ Xⱼ) - E φ(N)| ≤ ε`.
* `CondConverges`: conditionally on the design, the statistic is asymptotically
  standard normal, tested against every bounded continuous function, in design
  probability.
* `tendstoInDistribution_of_condConverges`: a conditional limit gives the
  unconditional limit under `Pd n ⊗ₘ κ n`.
* `condConverges_of_rows`: conditionally independent centred rows whose conditional
  variance and Lindeberg sums are good with design probability tending to one have a
  conditional standard normal limit.
* `compProd_real_le`: an event whose conditional probability is at most `p` off a
  design event `B` has joint probability at most `Pd B + p`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction

universe u

namespace DesignCLT

/-- The Lindeberg sum decreases as the threshold increases. -/
theorem lindebergSum_anti {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) {m : ℕ}
    (X : Fin m → Ω → ℝ) (hL2 : ∀ j, MemLp (X j) 2 Q) {s δ ε : ℝ} (hs : 0 ≤ s)
    (hδε : δ ≤ ε) :
    IndependentArrayCLT.lindebergSum Q X s ε ≤ IndependentArrayCLT.lindebergSum Q X s δ := by
  unfold IndependentArrayCLT.lindebergSum
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  refine setIntegral_mono_set (hL2 j).integrable_sq.integrableOn
    (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq] at hω ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδε hs) hω

namespace RowLawCLT

/-- **Uniform Lindeberg–Feller limit over row laws.** -/
theorem uniform (φ : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (m : ℕ) {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω)
      [IsProbabilityMeasure Q] (X : Fin m → Ω → ℝ),
      iIndepFun X Q → (∀ j, MemLp (X j) 2 Q) → (∀ j, ∫ ω, X j ω ∂Q = 0) →
      |∑ j, ∫ ω, (X j ω) ^ 2 ∂Q - 1| ≤ δ →
      IndependentArrayCLT.lindebergSum Q X 1 δ ≤ δ →
      |∫ ω, φ (∑ j, X j ω) ∂Q - ∫ x, φ x ∂(gaussianReal 0 1)| ≤ ε := by
  by_contra hcon
  have hbad : ∀ n : ℕ, ∃ m : ℕ, ∃ Ω : Type u, ∃ _ : MeasurableSpace Ω, ∃ Q : Measure Ω,
      ∃ _ : IsProbabilityMeasure Q, ∃ X : Fin m → Ω → ℝ,
      iIndepFun X Q ∧ (∀ j, MemLp (X j) 2 Q) ∧ (∀ j, ∫ ω, X j ω ∂Q = 0) ∧
      |∑ j, ∫ ω, (X j ω) ^ 2 ∂Q - 1| ≤ 1 / (n + 1) ∧
      IndependentArrayCLT.lindebergSum Q X 1 (1 / (n + 1)) ≤ 1 / (n + 1) ∧
      ε < |∫ ω, φ (∑ j, X j ω) ∂Q - ∫ x, φ x ∂(gaussianReal 0 1)| := by
    intro n
    by_contra h
    refine hcon ⟨1 / (n + 1), by positivity, fun m Ω _ Q hQ X h1 h2 h3 h4 h5 ↦ ?_⟩
    by_contra h6
    exact h ⟨m, Ω, _, Q, hQ, X, h1, h2, h3, h4, h5, lt_of_not_ge h6⟩
  choose m Ω instΩ Q instQ X hind hL2 hmean hvar hlind hx using hbad
  have hpos : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun n ↦ (∑ j, variance (X n j) (Q n)) / (1 : ℝ) ^ 2) atTop (𝓝 1) := by
    have hsq : ∀ n j, variance (X n j) (Q n) = ∫ ω, (X n j ω) ^ 2 ∂Q n := fun n j ↦ by
      rw [variance_eq_integral (hL2 n j).aemeasurable, hmean n j]
      simp
    simp only [hsq, one_pow, div_one]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpos)
    rw [Real.norm_eq_abs]
    exact hvar n
  have hL : ∀ e > (0 : ℝ), Tendsto
      (fun n ↦ IndependentArrayCLT.lindebergSum (Q n) (X n) 1 e) atTop (𝓝 0) := by
    intro e he
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt he
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hpos
    · exact InferenceToolkit.lindebergSum_nonneg _ _ _ _
    · filter_upwards [eventually_ge_atTop N] with n hn
      have hle : 1 / ((n : ℝ) + 1) ≤ e := by
        have : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        linarith
      exact (lindebergSum_anti (Q n) (X n) (hL2 n) zero_le_one hle).trans (hlind n)
  have hclt := IndependentArrayCLT.tendstoInDistribution_sum_div (Ωr := Ω) (P := Q)
    (X := X) (s := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ one_pos) hind hL2 hmean hv hL
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hclt.tendsto) φ
  simp only [ProbabilityMeasure.coe_mk] at hint
  have hmeas : ∀ n, AEMeasurable (fun ω ↦ (∑ j, X n j ω) / 1) (Q n) := fun n ↦
    hclt.forall_aemeasurable n
  have hint' : Tendsto (fun n ↦ ∫ ω, φ (∑ j, X n j ω) ∂Q n) atTop
      (𝓝 (∫ x, φ x ∂(gaussianReal 0 1))) := by
    have e1 : ∀ n, ∫ x, φ x ∂(Measure.map (fun ω ↦ (∑ j, X n j ω) / 1) (Q n)) =
        ∫ ω, φ (∑ j, X n j ω) ∂Q n := fun n ↦ by
      rw [integral_map (hmeas n) φ.continuous.aestronglyMeasurable]
      simp
    have e2 : ∫ x, φ x ∂(Measure.map id (gaussianReal 0 1)) = ∫ x, φ x ∂(gaussianReal 0 1) := by
      rw [Measure.map_id]
    simpa only [e1, e2] using hint
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hint') ε hε).exists
  rw [Real.dist_eq] at hn
  exact lt_asymm hn (hx n)

end RowLawCLT

section Kernel

variable {Ωd : ℕ → Type*} {Ωm : ℕ → Type u} [∀ n, MeasurableSpace (Ωd n)]
  [∀ n, MeasurableSpace (Ωm n)]
  (Pd : (n : ℕ) → Measure (Ωd n)) [∀ n, IsProbabilityMeasure (Pd n)]
  (κ : (n : ℕ) → Kernel (Ωd n) (Ωm n)) [∀ n, IsMarkovKernel (κ n)]

/-- Conditional asymptotic normality given the design: for every bounded continuous
test, the conditional expectation given the design approaches its Gaussian value in
design probability. -/
def CondConverges (T : (n : ℕ) → Ωd n × Ωm n → ℝ) : Prop :=
  ∀ φ : ℝ →ᵇ ℝ, ∀ ε > (0 : ℝ), Tendsto (fun n ↦ (Pd n).real
    {ω | ε < |∫ v, φ (T n (ω, v)) ∂κ n ω - ∫ x, φ x ∂(gaussianReal 0 1)|}) atTop (𝓝 0)

omit [∀ n, IsProbabilityMeasure (Pd n)] in
/-- A bounded test composed with a measurable statistic is integrable. -/
theorem integrable_bcf_comp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (φ : ℝ →ᵇ ℝ) {T : α → ℝ} (hT : Measurable T) :
    Integrable (fun a ↦ φ (T a)) μ :=
  Integrable.of_bound (φ.continuous.measurable.comp hT).aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun a ↦ φ.norm_coe_le_norm (T a))

/-- **Unconditional limit from the conditional one.** -/
theorem tendstoInDistribution_of_condConverges {T : (n : ℕ) → Ωd n × Ωm n → ℝ}
    (hT : ∀ n, Measurable (T n)) (h : CondConverges Pd κ T) :
    TendstoInDistribution T atTop id (fun n ↦ Pd n ⊗ₘ κ n) (gaussianReal 0 1) := by
  refine ⟨fun n ↦ (hT n).aemeasurable, measurable_id.aemeasurable, ?_⟩
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ ↦ ?_
  simp only [ProbabilityMeasure.coe_mk]
  set g : ℝ := ∫ x, φ x ∂(gaussianReal 0 1) with hg
  have e2 : ∫ x, φ x ∂(Measure.map id (gaussianReal 0 1)) = g := by rw [Measure.map_id]
  rw [e2]
  set c : (n : ℕ) → Ωd n → ℝ := fun n ω ↦ ∫ v, φ (T n (ω, v)) ∂κ n ω with hc
  have e1 : ∀ n, ∫ x, φ x ∂(Measure.map (T n) (Pd n ⊗ₘ κ n)) = ∫ ω, c n ω ∂Pd n := fun n ↦ by
    rw [integral_map (hT n).aemeasurable φ.continuous.aestronglyMeasurable,
      Measure.integral_compProd (integrable_bcf_comp _ φ (hT n))]
  simp only [e1]
  have hcm : ∀ n, StronglyMeasurable (c n) := fun n ↦
    StronglyMeasurable.integral_kernel_prod_right'
      (f := fun p ↦ φ (T n p)) (φ.continuous.measurable.comp (hT n)).stronglyMeasurable
  have hcb : ∀ n ω, |c n ω| ≤ ‖φ‖ := fun n ω ↦ by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun v ↦ φ.norm_coe_le_norm _) |>.trans
      (by simp)
  have hgb : |g| ≤ ‖φ‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun v ↦ φ.norm_coe_le_norm _) |>.trans
      (by simp)
  rw [Metric.tendsto_nhds]
  intro η hη
  have hbad := (h φ (η / 2) (by positivity))
  have hlim : Tendsto (fun n ↦ 2 * ‖φ‖ * (Pd n).real
      {ω | η / 2 < |c n ω - g|}) atTop (𝓝 0) := by
    simpa using hbad.const_mul (2 * ‖φ‖)
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity))] with n hn
  set B : Set (Ωd n) := {ω | η / 2 < |c n ω - g|} with hB
  have hBm : MeasurableSet B :=
    measurableSet_lt measurable_const (((hcm n).measurable.sub measurable_const).abs)
  have hpt : ∀ ω, |c n ω - g| ≤ η / 2 + B.indicator (fun _ ↦ 2 * ‖φ‖) ω := by
    intro ω
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω]
      have := abs_sub (c n ω) g
      linarith [hcb n ω, hgb]
    · rw [indicator_of_notMem hω]
      simp only [hB, mem_ofPred_eq, not_lt] at hω
      linarith
  have hci : Integrable (c n) (Pd n) :=
    Integrable.of_bound (hcm n).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hcb n ω)
  have hint : |∫ ω, c n ω ∂Pd n - g| ≤ η / 2 + 2 * ‖φ‖ * (Pd n).real B := by
    have e : ∫ ω, c n ω ∂Pd n - g = ∫ ω, (c n ω - g) ∂Pd n := by
      rw [integral_sub hci (integrable_const g)]
      simp
    rw [e]
    calc |∫ ω, (c n ω - g) ∂Pd n| ≤ ∫ ω, |c n ω - g| ∂Pd n := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (η / 2 + B.indicator (fun _ ↦ 2 * ‖φ‖) ω) ∂Pd n := by
          refine integral_mono (hci.sub (integrable_const g)).abs
            ((integrable_const _).add ((integrable_const _).indicator hBm)) hpt
      _ = η / 2 + 2 * ‖φ‖ * (Pd n).real B := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hBm),
            integral_indicator hBm]
          simp [mul_comm]
  rw [Real.dist_eq]
  linarith

/-- **Conditional Lindeberg–Feller.** -/
theorem condConverges_of_rows {m : ℕ → ℕ} (X : (n : ℕ) → Ωd n → Fin (m n) → Ωm n → ℝ)
    (hind : ∀ n ω, iIndepFun (X n ω) (κ n ω))
    (hL2 : ∀ n ω j, MemLp (X n ω j) 2 (κ n ω))
    (hmean : ∀ n ω j, ∫ v, X n ω j v ∂κ n ω = 0)
    (hgood : ∀ δ > (0 : ℝ), Tendsto (fun n ↦ (Pd n).real {ω | ¬ (|∑ j, ∫ v, (X n ω j v) ^ 2 ∂κ n ω - 1| ≤ δ ∧
      IndependentArrayCLT.lindebergSum (κ n ω) (X n ω) 1 δ ≤ δ)}) atTop (𝓝 0)) :
    CondConverges Pd κ (fun n p ↦ ∑ j, X n p.1 j p.2) := by
  intro φ ε hε
  obtain ⟨δ, hδ, hunif⟩ := RowLawCLT.uniform.{u} φ hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hgood δ hδ)
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  simp only [mem_ofPred_eq] at hω ⊢
  intro hg
  exact absurd (hunif (m n) (κ n ω) (X n ω) (hind n ω) (hL2 n ω) (hmean n ω) hg.1 hg.2)
    (not_le.mpr hω)

omit [∀ n, IsProbabilityMeasure (Pd n)] in
/-- **Joint probability from conditional probability.** -/
theorem compProd_real_le (n : ℕ) {A : Set (Ωd n × Ωm n)} (hA : MeasurableSet A)
    (B : Set (Ωd n)) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ ω ∉ B, (κ n ω).real (Prod.mk ω ⁻¹' A) ≤ p) [IsFiniteMeasure (Pd n)] :
    (Pd n ⊗ₘ κ n).real A ≤ (Pd n).real B + p * (Pd n).real univ := by
  have hle : (Pd n ⊗ₘ κ n) A ≤ (Pd n) (toMeasurable (Pd n) B) +
      ENNReal.ofReal p * (Pd n) univ := by
    rw [Measure.compProd_apply hA]
    calc ∫⁻ ω, κ n ω (Prod.mk ω ⁻¹' A) ∂Pd n
        ≤ ∫⁻ ω, ((toMeasurable (Pd n) B).indicator 1 ω + ENNReal.ofReal p) ∂Pd n := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases hω : ω ∈ toMeasurable (Pd n) B
          · rw [indicator_of_mem hω]
            exact (prob_le_one).trans (by simp)
          · have hωB : ω ∉ B := fun hb ↦ hω (subset_toMeasurable _ _ hb)
            rw [indicator_of_notMem hω, zero_add, ← ofReal_measureReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal (h ω hωB)
      _ = (Pd n) (toMeasurable (Pd n) B) + ENNReal.ofReal p * (Pd n) univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one
            (measurableSet_toMeasurable _ _), lintegral_const]
  rw [measure_toMeasurable] at hle
  have hfin : (Pd n) B + ENNReal.ofReal p * (Pd n) univ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)⟩
  have := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_ofReal hp] at this
  simpa [measureReal_def] using this

end Kernel

end DesignCLT
