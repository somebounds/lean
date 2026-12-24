import SomeBounds.Discrepancy.MendelsonHereditary
import SomeBounds.Discrepancy.MendelsonGaussianWidth
import SomeBounds.Discrepancy.MendelsonLocalNets
import SomeBounds.Discrepancy.MendelsonLocalize

/-!
# From a continuous canonical Gaussian process to discrepancy

Mendelson, arXiv:1104.1508v1, Theorem A and Definitions 2.4–2.6,
Theorem 2.7 and Remark 2.8. Use the bounded uniformly continuous version
in Definition 2.6. Uniform continuity alone on a discrete unbounded-width
index set would not suffice. The forward localization is Talagrand,
Upper and Lower Bounds for Stochastic Processes, 2nd ed., §2.15,
Theorem 2.15.3, (2.181)–(2.183).

The net result permits an arbitrary nonempty index type. Its path
assumptions concern one version of the Gaussian process. Only finite
projections are integrated. The final discrepancy statement applies to
countably many actual measurable functions. It makes no inference from
Gaussian path continuity to pathwise regularity of their evaluations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open GenericChaining (majorizingConstant majorizingConstant_pos)
open scoped Classical ENNReal RealInnerProductSpace

namespace SomeBounds.Discrepancy.Mendelson

variable {A H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {μ : Measure Ω} {g : A → H} {Z : A → Ω → ℝ}

/-- A chosen version of the canonical process as in Definition 2.6.
The pullback distance need not separate points. The same null set
works for all indices and all positive tolerances. -/
structure Pregaussian (μ : Measure Ω) (g : A → H) (Z : A → Ω → ℝ) : Prop where
  gaussian : IsGaussianProcess Z μ
  centered : ∀ a, ∫ ω, Z a ω ∂μ = 0
  cov : ∀ a b, cov[Z a, Z b; μ] = ⟪g a, g b⟫
  bounded : ∀ᵐ ω ∂μ, ∃ b : ℝ, ∀ a, |Z a ω| ≤ b
  uniform : ∀ᵐ ω ∂μ, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ a b,
    dist (g a) (g b) < δ → |Z a ω - Z b ω| ≤ ε

/-- Restrict the Gaussian version along any indexing map. -/
theorem Pregaussian.comp {B : Type*} (h : Pregaussian μ g Z) (i : B → A) :
    Pregaussian μ (g ∘ i) (Z ∘ i) where
  gaussian := h.gaussian.comp_right i
  centered a := h.centered (i a)
  cov a b := h.cov (i a) (i b)
  bounded := by
    filter_upwards [h.bounded] with ω hω
    obtain ⟨b, hb⟩ := hω
    exact ⟨b, fun a => hb (i a)⟩
  uniform := by
    filter_upwards [h.uniform] with ω hω
    intro ε he
    obtain ⟨δ, hd, hδ⟩ := hω ε he
    exact ⟨δ, hd, fun a b => hδ (i a) (i b)⟩

namespace Gaussian
variable [IsProbabilityMeasure μ] {c : ℝ≥0∞}

private lemma large (hc : c < 1) (S : ℕ → Set Ω) (hs : Monotone S)
    (hf : ∀ᵐ ω ∂μ, ∃ n, ω ∈ S n) : ∃ n, c ≤ μ (S n) := by
  have hu : μ (⋃ n, S n) = 1 := by
    rw [← measure_univ (μ := μ)]
    apply measure_congr
    filter_upwards [hf] with ω hω
    exact ⟨fun _ => trivial, fun _ => Set.mem_iUnion.mpr hω⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hs
  rw [hu] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_const_lt hc).exists
  exact ⟨n, hn.le⟩

private lemma global_mass (h : Pregaussian μ g Z) (hc : c < 1) :
    ∃ b > (0 : ℝ), c ≤ μ {ω | ∀ a, |Z a ω| ≤ b} := by
  let S (n : ℕ) := {ω | ∀ a, |Z a ω| ≤ (n : ℝ) + 1}
  have hs : Monotone S := fun _ _ hmn _ hω a =>
    (hω a).trans (add_le_add_left (by exact_mod_cast hmn) _)
  have hf : ∀ᵐ ω ∂μ, ∃ n, ω ∈ S n := by
    filter_upwards [h.bounded] with ω hω
    obtain ⟨b, hb⟩ := hω
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact ⟨n, fun a => (hb a).trans (by linarith)⟩
  obtain ⟨n, hn⟩ := large hc S hs hf
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

private lemma local_mass (h : Pregaussian μ g Z) (hc : c < 1) {a : ℝ} (ha : 0 < a) :
    ∃ δ > (0 : ℝ), c ≤ μ {ω | ∀ x y, dist (g x) (g y) < δ → |Z x ω - Z y ω| ≤ a} := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  let S (n : ℕ) := {ω | ∀ x y, dist (g x) (g y) < r n → |Z x ω - Z y ω| ≤ a}
  have hs : Monotone S := by
    intro m n hmn ω hω x y hxy
    exact hω x y (hxy.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr)))
  have hf : ∀ᵐ ω ∂μ, ∃ n, ω ∈ S n := by
    filter_upwards [h.uniform] with ω hω
    obtain ⟨δ, hd, hδ⟩ := hω a ha
    obtain ⟨n, hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hd).exists
    exact ⟨n, fun x y hxy => hδ x y (hxy.trans hn)⟩
  obtain ⟨n, hn⟩ := large hc S hs hf
  exact ⟨r n, by unfold r; positivity, hn⟩

private def K (c : ℝ≥0∞) := 2 * (majorizingConstant * factor c) + 1

private lemma K_pos (c : ℝ≥0∞) : 0 < K c := by
  have := majorizingConstant_pos
  have := factor_pos c
  unfold K
  positivity


/-- Quantitative Fernique on each finite marginal, then a single
compactness argument for the entire class. -/
private lemma nets [Nonempty A] (hz : IsGaussianProcess Z μ)
    (hm : ∀ a, ∫ ω, Z a ω ∂μ = 0) (hv : ∀ i j, cov[Z i, Z j; μ] = ⟪g i, g j⟫)
    (hc : 2⁻¹ < c) (hc' : c < 1) {a : ℝ} (ha : 0 < a)
    (he : c ≤ μ {ω | ∀ i, |Z i ω| ≤ a}) :
    ∃ q : Nets A, Cost g q 0 (K c * a) := by
  have hf : Local.FiniteCost g (majorizingConstant * (factor c * a)) := by
    intro T ht
    have : Nonempty (↥T) := ht.to_subtype
    let U := Submodule.span ℝ (Set.range fun i : ↥T => g i.val)
    have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    let w (i : ↥T) : U := ⟨g i.val, Submodule.subset_span (Set.mem_range_self i)⟩
    let e := (stdOrthonormalBasis ℝ U).repr
    let v := fun i => e (w i)
    refine ⟨_, v, fun i j => (e.isometry.dist_eq (w i) (w j)).symm,
      mul_le_mul_of_nonneg_left ?_ majorizingConstant_pos.le⟩
    have hl : HasGaussianLaw (fun ω (i : ↥T) => Z i.val ω) μ := hz.hasGaussianLaw T
    refine finite_width v (Z := fun i => Z i.val) hl (fun i => hm _) ?_ hc hc' ha
      (he.trans (measure_mono fun ω hω i => hω i.val))
    intro i j
    rw [hv]
    exact (e.inner_map_map (w i) (w j)).symm
  have hp := majorizingConstant_pos
  have hp' := factor_pos c
  rw [show K c * a = 2 * (majorizingConstant * (factor c * a)) + a by unfold K; ring]
  exact hf.nets (by positivity) ha

omit [IsProbabilityMeasure μ] in
private lemma increments (hz : IsGaussianProcess Z μ) (z : A) :
    IsGaussianProcess (fun i ω => Z i ω - Z z ω) μ := by
  apply hz.of_isGaussianProcess
  intro i
  let T : Finset A := {i, z}
  let L : (↥T → ℝ) →L[ℝ] ℝ := {
    toFun := fun f => f ⟨i, by simp [T]⟩ - f ⟨z, by simp [T]⟩
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }
  exact ⟨T, L, fun _ => rfl⟩

private lemma local_nets (h : Pregaussian μ g Z) (hc : 2⁻¹ < c) (hc' : c < 1)
    (b : ℝ) (hb : 0 < b) : ∃ δ > (0 : ℝ), ∀ z,
      ∃ q : Nets (Local.Cell g z δ), Cost (fun x => g x.val) q 0 b := by
  have ha := div_pos hb (K_pos c)
  obtain ⟨δ, hd, hm⟩ := local_mass h hc' ha
  refine ⟨δ, hd, fun z => ?_⟩
  let T := Local.Cell g z δ
  have : Nonempty T := ⟨⟨z, by simpa using hd⟩⟩
  let Y (i : T) (ω : Ω) := Z i.val ω - Z z ω
  let v (i : T) := g i.val - g z
  have hy : IsGaussianProcess Y μ := (increments h.gaussian z).comp_right (fun i : T => i.val)
  have hz (i : A) := (h.gaussian.hasGaussianLaw_eval i).memLp_two
  have hmean (i : T) : ∫ ω, Y i ω ∂μ = 0 := by
    unfold Y
    rw [integral_sub (h.gaussian.hasGaussianLaw_eval _).integrable
      (h.gaussian.hasGaussianLaw_eval _).integrable, h.centered, h.centered, sub_zero]
  have hv (i j : T) : cov[Y i, Y j; μ] = ⟪v i, v j⟫ := by
    unfold Y v
    rw [covariance_fun_sub_fun_sub (hz _) (hz _) (hz _) (hz _),
      h.cov, h.cov, h.cov, h.cov, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have he : c ≤ μ {ω | ∀ i, |Y i ω| ≤ b / K c} :=
    hm.trans (measure_mono fun ω hω i => hω i.val z i.property)
  obtain ⟨q, hq⟩ := nets (g := v) hy hmean hv hc hc' ha he
  rw [mul_div_cancel₀ _ (K_pos c).ne'] at hq
  exact ⟨q, hq.1, fun x N => by simpa only [v, dist_sub_right] using hq.2 x N⟩

end Gaussian

/-- The forward implication needed for Theorem A. Neither finite
initial cost nor a modulus of continuity in expectation is assumed. -/
theorem Pregaussian.costs_gamma [Nonempty A] [IsProbabilityMeasure μ]
    (h : Pregaussian μ g Z) :
    (costs g 0).Nonempty ∧ Tendsto (gamma g) atTop (𝓝 0) := by
  obtain ⟨c, hc, hc'⟩ := exists_between (show (2 : ℝ≥0∞)⁻¹ < 1 by simp)
  obtain ⟨a, ha, hm⟩ := Gaussian.global_mass h hc'
  obtain ⟨q, hq⟩ := Gaussian.nets h.gaussian h.centered h.cov hc hc' ha hm
  have hfin : (costs g 0).Nonempty := ⟨_, q, hq⟩
  exact ⟨hfin, Local.tendsto_gamma hfin (Gaussian.local_nets h hc hc')⟩

/-- Mendelson's Theorem A for a countable class of measurable evaluations.
The proof also works without centering the evaluated functions because
the canonical covariance uses their uncentered L² inner products. -/
theorem pregaussian_hereditary {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    {P : Measure S} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] [Nonempty A] [Countable A]
    {f : A → E → ℝ} {L : ℝ} {hf : ∀ a, MemLp (f a) 2 Q} {X : ℕ → S → E}
    (h : SubgaussianClass Q f hf L) (hg : Pregaussian μ (population Q f hf) Z)
    (hind : iIndepFun X P) (hx : ∀ i, MeasurePreserving (X i) P Q) :
    ∀ ε > (0 : ℝ), Tendsto (fun k : ℕ => P.real
      {ω | ¬ ∀ I : Finset (Fin k), ∃ e : Fin k → Bool, ∀ a,
        |∑ i ∈ I, (if e i then (1 : ℝ) else -1) * f a (X i.val ω)| ≤ ε * √(k : ℝ)})
        atTop (𝓝 0) := by
  obtain ⟨hfin, ht⟩ := hg.costs_gamma
  exact population_hereditary h hind hx hfin ht

end SomeBounds.Discrepancy.Mendelson
