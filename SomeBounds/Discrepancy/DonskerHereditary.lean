import SomeBounds.Discrepancy.DonskerEnvelope

/-!
# Hereditary discrepancy on an i.i.d. sample

Choose the resolution for the last signs before choosing the remaining
fraction. Only then choose the resolution for the partial assignments.
The final exceptional set is measured by outer probability.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped Classical ENNReal
open DonskerEmpiricalProcess (IID Donsker)
open MendelsonPartialColoring.Links
namespace SomeBounds.Discrepancy.DonskerColoring

variable {Ω E A : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} {Q : Measure E} {Z : ℕ → Ω → E} {f : A → E → ℝ} {F : E → ℝ}

/-- The signs can depend on the subset. The majorant U is one random
variable for all subsets, and its mean is arbitrarily small. -/
theorem mean_hereditary [Nonempty A] (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (mult : GaussianMultiplierRule P Q Z f F)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ U : Ω → ℝ, Integrable U P ∧ (∫ ω, U ω ∂P) < ε ∧
      ∀ᵐ ω ∂P, 0 ≤ U ω ∧ ∀ I : Finset (Fin n), ∃ e, ∀ a,
        |signed I e (sample Z f n ω a)| ≤ U ω := by
  have ht := mean_tail iid d env mult
  obtain ⟨t,hcoin⟩ := (ht (ε/768) (by positivity)).exists
  obtain ⟨ρ,hρ,hρ',hs⟩ := subset_mean iid env (div_pos
    (by positivity : 0 < ε/768) (w_pos t))
  let D := 192 * (1 + log (1/ρ))
  have hlog := log_nonneg ((one_le_div hρ).mpr hρ'.le)
  have hD : 0 < D := by unfold D; positivity
  let η := ε/4/D
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨s,hround⟩ := (ht η hη).exists
  obtain ⟨K,hK,hF⟩ := envelope_mean iid env
  have ht₁ : Tendsto (fun n : ℕ => ρ * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  have ht₂ : Tendsto (fun n : ℕ => 1/1048576 * ρ * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hexp : Tendsto (fun n : ℕ => exp (-√(ρ*n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.comp ht₁)
  filter_upwards [hcoin,hround,eventually_gt_atTop 0,
    ht₂.eventually_ge_atTop (cap (s+2):ℝ),hexp.eventually_lt_const (div_pos hη hK)]
    with n hc hr hn htower hsmall
  have low := ((hF n hn).scale (exp_pos (-√(ρ*n)))).loosen
    ((lt_div_iff₀ hK).mp hsmall).le
  have last := ((hs n hn).scale (w_pos t)).loosen
    (show w t * (ε/768/w t) ≤ ε/768 by rw [mul_div_cancel₀ _ (w_pos t).ne'])
  have htotal := ((low.add hr).scale hD).add ((last.add hc).scale
    (by norm_num : (0:ℝ) < 192))
  have heq : D*(η+η) + 192*(ε/768 + ε/768) = ε := by
    unfold η
    field_simp
    ring
  rw [heq] at htotal
  obtain ⟨U,hU,hb,hEU⟩ := htotal
  refine ⟨U,hU,hEU,?_⟩
  filter_upwards [hb] with ω hω
  have h (I : Finset (Fin n)) : ∃ e, ∀ a, |signed I e (sample Z f n ω a)| ≤ U ω := by
    obtain ⟨e,hh⟩ := finite_sample (projected_bound env Z n ω) hρ hρ' htower t I
    exact ⟨e,fun a => (hh a).trans hω⟩
  obtain ⟨e,h₀⟩ := h ∅
  exact ⟨(abs_nonneg _).trans (h₀ (Classical.arbitrary A)),h⟩

/-- The probability is outer probability, so no measurability of the
supremum over all functions or the choice of signs is needed. Each
sample vector already includes division by the sample square root. -/
theorem hereditary (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (mult : GaussianMultiplierRule P Q Z f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ ∀ I : Finset (Fin n), ∃ e, ∀ a,
        |signed I e (sample Z f n ω a)| ≤ ε}) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P := iid.probability
  intro ε he
  refine tendsto_order.mpr ⟨fun _ ht => Eventually.of_forall fun _ =>
    ht.trans_le measureReal_nonneg,?_⟩
  intro η hη
  rcases isEmpty_or_nonempty A with ha | ha
  · refine Eventually.of_forall fun n => ?_
    have ht (ω : Ω) (I : Finset (Fin n)) : ∃ e, ∀ a, |signed I e (sample Z f n ω a)| ≤ ε :=
      ⟨fun _ => true,fun a => isEmptyElim a⟩
    simpa [ht] using hη
  filter_upwards [mean_hereditary iid d env mult (mul_pos he hη)] with n hn
  obtain ⟨U,hU,hEU,h⟩ := hn
  have markov := mul_meas_ge_le_integral_of_nonneg (h.mono fun _ hx => hx.1) hU ε
  have hlt := lt_of_mul_lt_mul_left (markov.trans_lt hEU) he.le
  refine lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)) hlt
  filter_upwards [h] with ω hω
  intro fail
  exact le_of_not_gt fun hlt => fail (fun I => by
    obtain ⟨e,he'⟩ := hω.2 I
    exact ⟨e,fun a => (he' a).trans hlt.le⟩)

/-- The chain definition allows maps to arbitrary representatives.
Replacing each by a nearest representative of the same net preserves
the cost bound. Thus requiring nearest representatives defines the
same set of attainable bounds. -/
theorem nearest_cost_iff {n s : ℕ} {v : A → Vec n} {b : ℝ} :
    b ∈ costs v s ↔ 0 ≤ b ∧ ∃ c : Chain v s b, ∀ k a, ∀ z ∈ c.nodes k,
      dist (v a) (c.p k a) ≤ dist (v a) z := by
  constructor
  · rintro ⟨hb,⟨p⟩⟩
    have closest (k : ℕ) (a : A) := (p.nodes k).exists_min_image (dist (v a))
      ⟨_,p.approx k a⟩
    choose q hq hmin using closest
    refine ⟨hb,⟨p.nodes,p.mem,p.size,p.root,q,hq,?_⟩,hmin⟩
    intro a N
    exact le_trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (hmin k a _ (p.approx k a)) (w_pos _).le) (p.cost a N)
  · rintro ⟨hb,c,_⟩
    exact ⟨hb,⟨c⟩⟩

/-- The same assertion written on unscaled function values. -/
theorem hereditary_raw (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (mult : GaussianMultiplierRule P Q Z f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ ∀ I : Finset (Fin n), ∃ e : Fin n → Bool, ∀ a,
        |∑ i ∈ I, (if e i then (1:ℝ) else -1) * f a (Z i ω)| ≤ ε * √n})
      atTop (𝓝 0) := by
  intro ε he
  refine (hereditary iid d env mult ε he).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < √(n:ℝ) := by positivity
  simp only [signed,sample,project,WithLp.ofLp_toLp,← mul_div_assoc,← sum_div,
    abs_div,abs_of_pos hp,div_le_iff₀ hp]

/-! ## Discharged multiplier versions (canonical product law and explicit `Pointwise`) -/

/-- Unconditional outer-mean hereditary discrepancy bound under canonical product-coordinate
`Donsker` on `Q^ℕ`, pulled back to any `IID P Q Z` sample (no `GaussianMultiplierRule`,
no `Pointwise` assumption). -/
theorem mean_hereditary_of_canonical [Nonempty A] (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ U : Ω → ℝ, Integrable U P ∧ (∫ ω, U ω ∂P) < ε ∧
      ∀ᵐ ω ∂P, 0 ≤ U ω ∧ ∀ I : Finset (Fin n), ∃ e, ∀ a,
        |signed I e (sample Z f n ω a)| ≤ U ω :=
  mean_hereditary iid (donsker_of_canonical iid d) env
    (fun _ _ _ => gaussianMultiplierRule_of_canonical_witness iid d env) he

/-- Unconditional hereditary discrepancy under canonical product-coordinate `Donsker`
on `Q^ℕ`, pulled back to any `IID P Q Z` sample. -/
theorem hereditary_of_canonical (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ ∀ I : Finset (Fin n), ∃ e, ∀ a,
        |signed I e (sample Z f n ω a)| ≤ ε}) atTop (𝓝 0) :=
  hereditary iid (donsker_of_canonical iid d) env
    (fun _ _ _ => gaussianMultiplierRule_of_canonical_witness iid d env)

/-- Unconditional unscaled hereditary discrepancy under canonical product-coordinate `Donsker`
on `Q^ℕ`, pulled back to any `IID P Q Z` sample. -/
theorem hereditary_raw_of_canonical (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ ∀ I : Finset (Fin n), ∃ e : Fin n → Bool, ∀ a,
        |∑ i ∈ I, (if e i then (1:ℝ) else -1) * f a (Z i ω)| ≤ ε * √n})
      atTop (𝓝 0) :=
  hereditary_raw iid (donsker_of_canonical iid d) env
    (fun _ _ _ => gaussianMultiplierRule_of_canonical_witness iid d env)

/-- Direct specialization of `hereditary_of_canonical` to the canonical product space
`(ℕ → E, Q^ℕ)`. -/
theorem hereditary_canonical [IsProbabilityMeasure Q]
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => Q).real
      {x | ¬ ∀ I : Finset (Fin n), ∃ e, ∀ a,
        |signed I e (sample (fun i x => x i) f n x a)| ≤ ε}) atTop (𝓝 0) :=
  hereditary_of_canonical canonicalIID d env

/-- Direct specialization of `hereditary_raw_of_canonical` to the canonical product space
`(ℕ → E, Q^ℕ)`. -/
theorem hereditary_raw_canonical [IsProbabilityMeasure Q]
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => Q).real
      {x | ¬ ∀ I : Finset (Fin n), ∃ e : Fin n → Bool, ∀ a,
        |∑ i ∈ I, (if e i then (1:ℝ) else -1) * f a (x i)| ≤ ε * √n})
      atTop (𝓝 0) := by
  intro ε hε
  simpa only [] using hereditary_raw_of_canonical canonicalIID d env ε hε

/-- Arbitrary-space outer-mean hereditary discrepancy corollary under explicit `Pointwise f`. -/
theorem mean_hereditary_of_pointwise [Nonempty A] (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (pw : DonskerEmpiricalProcess.Pointwise f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ U : Ω → ℝ, Integrable U P ∧ (∫ ω, U ω ∂P) < ε ∧
      ∀ᵐ ω ∂P, 0 ≤ U ω ∧ ∀ I : Finset (Fin n), ∃ e, ∀ a,
        |signed I e (sample Z f n ω a)| ≤ U ω :=
  mean_hereditary iid d env (gaussianMultiplierRule_of_pointwise pw) he

/-- Arbitrary-space hereditary discrepancy corollary under explicit `Pointwise f`. -/
theorem hereditary_of_pointwise (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (pw : DonskerEmpiricalProcess.Pointwise f) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ ∀ I : Finset (Fin n), ∃ e, ∀ a,
        |signed I e (sample Z f n ω a)| ≤ ε}) atTop (𝓝 0) :=
  hereditary iid d env (gaussianMultiplierRule_of_pointwise pw)

/-- Arbitrary-space unscaled hereditary discrepancy corollary under explicit `Pointwise f`. -/
theorem hereditary_raw_of_pointwise (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (pw : DonskerEmpiricalProcess.Pointwise f) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ ∀ I : Finset (Fin n), ∃ e : Fin n → Bool, ∀ a,
        |∑ i ∈ I, (if e i then (1:ℝ) else -1) * f a (Z i ω)| ≤ ε * √n})
      atTop (𝓝 0) :=
  hereditary_raw iid d env (gaussianMultiplierRule_of_pointwise pw)

end SomeBounds.Discrepancy.DonskerColoring
