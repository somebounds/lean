import SomeBounds.Discrepancy.DonskerWeighted

/-!
# Uniformity over the subset, the weights and two auxiliary rows

The same integrable majorant applies to every choice on a given sample.
Consequently choosing the weights or rows from the data costs nothing.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped Classical ENNReal
open DonskerEmpiricalProcess (IID Donsker)
open MendelsonPartialColoring.Links
namespace SomeBounds.Discrepancy.DonskerColoring

variable {Ω E A : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} {Q : Measure E} {Z : ℕ → Ω → E} {f : A → E → ℝ} {F : E → ℝ}

theorem weighted_mean_tail [Nonempty A] (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (mult : GaussianMultiplierRule P Q Z f F) :
    ∀ ε > (0:ℝ), ∀ᶠ s in atTop, ∀ᶠ n in atTop,
      ∃ U : Ω → ℝ, Integrable U P ∧ (∫ ω, U ω ∂P) < ε ∧
        ∀ᵐ ω ∂P, ∀ α, Weights α → gamma (scaleRows α (sample Z f n ω)) s ≤ U ω := by
  intro ε he
  filter_upwards [mean_tail iid d env mult ε he] with s hs
  filter_upwards [hs] with n hn
  obtain ⟨U,hU,hb,hEU⟩ := hn
  refine ⟨U,hU,hEU,?_⟩
  filter_upwards [hb] with ω hω
  exact fun _ ha => (gamma_scale_le (projected_bound env Z n ω) ha s).trans hω

def BalancedAt {n : ℕ} (x : A → Vec n) (H : ℝ) : Prop :=
  ∀ I : Finset (Fin n), ∀ α u, Allowed α u → ∃ e,
    (∀ a, |signed I e (scaleRows α x a)| ≤ H) ∧ ∀ k, |signed I e (u k)| ≤ 5

theorem weighted_mean_hereditary [Nonempty A] (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (mult : GaussianMultiplierRule P Q Z f F)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ U : Ω → ℝ, Integrable U P ∧ (∫ ω, U ω ∂P) < ε ∧
      ∀ᵐ ω ∂P, 0 ≤ U ω ∧ BalancedAt (sample Z f n ω) (U ω) := by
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
  have h : BalancedAt (sample Z f n ω) (U ω) := by
    intro I α u hu
    obtain ⟨e,hg,hk⟩ := weighted_finite (projected_bound env Z n ω) hρ hρ' htower t I α u hu
    exact ⟨e,fun a => (hg a).trans hω,hk⟩
  obtain ⟨e,h₀,_⟩ := h ∅ 0 0 (by simp [Allowed,Weights])
  exact ⟨(abs_nonneg _).trans (h₀ (Classical.arbitrary A)),h⟩

theorem weighted_hereditary (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (mult : GaussianMultiplierRule P Q Z f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ BalancedAt (sample Z f n ω) ε}) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P := iid.probability
  intro ε he
  refine tendsto_order.mpr ⟨fun _ ht => Eventually.of_forall fun _ =>
    ht.trans_le measureReal_nonneg,?_⟩
  intro η hη
  rcases isEmpty_or_nonempty A with ha | ha
  · refine Eventually.of_forall fun n => ?_
    have ht (ω : Ω) : BalancedAt (sample Z f n ω) ε := by
      intro I α u hu
      obtain ⟨e,hb,_⟩ := balanced_links I u hu.2 (fun _ => ∅) (by simp)
      exact ⟨e,fun a => isEmptyElim a,fun k => (hb k).trans (by norm_num)⟩
    simpa [ht] using hη
  filter_upwards [weighted_mean_hereditary iid d env mult (mul_pos he hη)] with n hn
  obtain ⟨U,hU,hEU,h⟩ := hn
  have markov := mul_meas_ge_le_integral_of_nonneg (h.mono fun _ hx => hx.1) hU ε
  have hlt := lt_of_mul_lt_mul_left (markov.trans_lt hEU) he.le
  refine lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)) hlt
  filter_upwards [h] with ω hω
  intro fail
  exact le_of_not_gt fun hlt => fail (fun I α u hu => by
    obtain ⟨e,he',hk⟩ := hω.2 I α u hu
    exact ⟨e,fun a => (he' a).trans hlt.le,hk⟩)

theorem weighted_raw (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (mult : GaussianMultiplierRule P Q Z f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ ∀ I : Finset (Fin n), ∀ α u, Allowed α u → ∃ e : Fin n → Bool,
        (∀ a, |∑ i ∈ I, (if e i then (1:ℝ) else -1) * (α i * f a (Z i ω))| ≤ ε * √n) ∧
        ∀ k, |signed I e (u k)| ≤ 5}) atTop (𝓝 0) := by
  intro ε he
  refine (weighted_hereditary iid d env mult ε he).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < √(n:ℝ) := by positivity
  simp only [BalancedAt,signed,scaleRows,scaleRow,sample,project,WithLp.ofLp_toLp,
    ← mul_div_assoc,← sum_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]

/-! ## Discharged multiplier versions (canonical product law and explicit `Pointwise`) -/

theorem weighted_mean_tail_of_canonical [Nonempty A] (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), ∀ᶠ s in atTop, ∀ᶠ n in atTop,
      ∃ U : Ω → ℝ, Integrable U P ∧ (∫ ω, U ω ∂P) < ε ∧
        ∀ᵐ ω ∂P, ∀ α, Weights α → gamma (scaleRows α (sample Z f n ω)) s ≤ U ω :=
  weighted_mean_tail iid (donsker_of_canonical iid d) env
    (fun _ _ _ => gaussianMultiplierRule_of_canonical_witness iid d env)

theorem weighted_mean_hereditary_of_canonical [Nonempty A] (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ U : Ω → ℝ, Integrable U P ∧ (∫ ω, U ω ∂P) < ε ∧
      ∀ᵐ ω ∂P, 0 ≤ U ω ∧ BalancedAt (sample Z f n ω) (U ω) :=
  weighted_mean_hereditary iid (donsker_of_canonical iid d) env
    (fun _ _ _ => gaussianMultiplierRule_of_canonical_witness iid d env) he

theorem weighted_hereditary_of_canonical (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ BalancedAt (sample Z f n ω) ε}) atTop (𝓝 0) :=
  weighted_hereditary iid (donsker_of_canonical iid d) env
    (fun _ _ _ => gaussianMultiplierRule_of_canonical_witness iid d env)

theorem weighted_raw_of_canonical (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ ∀ I : Finset (Fin n), ∀ α u, Allowed α u → ∃ e : Fin n → Bool,
        (∀ a, |∑ i ∈ I, (if e i then (1:ℝ) else -1) * (α i * f a (Z i ω))| ≤ ε * √n) ∧
        ∀ k, |signed I e (u k)| ≤ 5}) atTop (𝓝 0) :=
  weighted_raw iid (donsker_of_canonical iid d) env
    (fun _ _ _ => gaussianMultiplierRule_of_canonical_witness iid d env)

theorem weighted_hereditary_canonical [IsProbabilityMeasure Q]
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => Q).real
      {x | ¬ BalancedAt (sample (fun i x => x i) f n x) ε}) atTop (𝓝 0) :=
  weighted_hereditary_of_canonical canonicalIID d env

theorem weighted_raw_canonical [IsProbabilityMeasure Q]
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => Q).real
      {x | ¬ ∀ I : Finset (Fin n), ∀ α u, Allowed α u → ∃ e : Fin n → Bool,
        (∀ a, |∑ i ∈ I, (if e i then (1:ℝ) else -1) * (α i * f a (x i))| ≤ ε * √n) ∧
        ∀ k, |signed I e (u k)| ≤ 5}) atTop (𝓝 0) := by
  intro ε hε
  simpa only [] using weighted_raw_of_canonical canonicalIID d env ε hε

theorem weighted_mean_tail_of_pointwise [Nonempty A] (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (pw : DonskerEmpiricalProcess.Pointwise f) :
    ∀ ε > (0:ℝ), ∀ᶠ s in atTop, ∀ᶠ n in atTop,
      ∃ U : Ω → ℝ, Integrable U P ∧ (∫ ω, U ω ∂P) < ε ∧
        ∀ᵐ ω ∂P, ∀ α, Weights α → gamma (scaleRows α (sample Z f n ω)) s ≤ U ω :=
  weighted_mean_tail iid d env (gaussianMultiplierRule_of_pointwise pw)

theorem weighted_mean_hereditary_of_pointwise [Nonempty A] (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (pw : DonskerEmpiricalProcess.Pointwise f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ U : Ω → ℝ, Integrable U P ∧ (∫ ω, U ω ∂P) < ε ∧
      ∀ᵐ ω ∂P, 0 ≤ U ω ∧ BalancedAt (sample Z f n ω) (U ω) :=
  weighted_mean_hereditary iid d env (gaussianMultiplierRule_of_pointwise pw) he

theorem weighted_hereditary_of_pointwise (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (pw : DonskerEmpiricalProcess.Pointwise f) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ BalancedAt (sample Z f n ω) ε}) atTop (𝓝 0) :=
  weighted_hereditary iid d env (gaussianMultiplierRule_of_pointwise pw)

theorem weighted_raw_of_pointwise (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (pw : DonskerEmpiricalProcess.Pointwise f) :
    ∀ ε > (0:ℝ), Tendsto (fun n => P.real
      {ω | ¬ ∀ I : Finset (Fin n), ∀ α u, Allowed α u → ∃ e : Fin n → Bool,
        (∀ a, |∑ i ∈ I, (if e i then (1:ℝ) else -1) * (α i * f a (Z i ω))| ≤ ε * √n) ∧
        ∀ k, |signed I e (u k)| ≤ 5}) atTop (𝓝 0) :=
  weighted_raw iid d env (gaussianMultiplierRule_of_pointwise pw)

end SomeBounds.Discrepancy.DonskerColoring
