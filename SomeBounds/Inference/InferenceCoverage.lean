/- Earlier StatLean Contributors notice retained below.
See PROVENANCE.md for attribution.
SomeBounds updated the module layout for Lean 4.36. -/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.
-/
module

public import SomeBounds.Inference.InferenceSlutsky
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # From convergence in distribution to interval coverage

Rows live on varying probability spaces `(Ω i, μ i)`; the limit law is a
probability measure `ν` on `ℝ`.

* `tendsto_measureReal_preimage`: Portmanteau for a set whose frontier is
  `ν`-null.
* `polya`: pointwise convergence of monotone `[0,1]`-valued functions to a
  continuous distribution function is uniform (Pólya's theorem), and
  `uniform_cdf` applies it to the closed and open CDFs of a sequence converging
  in distribution to an atomless law.
* `coverage`: if `T i →d ν` (atomless) and the random critical value
  `q i → z ≥ 0` in probability, then `P(|T i| ≤ q i) → F(z) - F(-z)`.
  `coverage_gaussian` specializes to `N(0,1)` with `q i = z * R i`, `R i → r`,
  giving `2Φ(rz) - 1`; `r ≥ 1` is the conservative case and `r = 1` the exact one.
* `eventually_forall_of_seq`: a sequence-wise limit along every sequence of
  laws is uniform over laws (the subsequence argument).
* `gaussian_cdf_lipschitz`: `Φ` is `1`-Lipschitz.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace InferenceToolkit

/-! ## Distribution functions of atomless laws -/

section CDF

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- The distribution function of an atomless law is continuous. -/
theorem continuous_cdf [NullSingletonClass ν] : Continuous (cdf ν) := by
  rw [continuous_iff_continuousAt]
  intro a
  have hleft : Function.leftLim (cdf ν) a = cdf ν a := by
    have hs := (cdf ν).measure_singleton a
    rw [measure_cdf, measure_singleton] at hs
    have hle : Function.leftLim (cdf ν) a ≤ cdf ν a := (cdf ν).mono.leftLim_le le_rfl
    have hge : cdf ν a - Function.leftLim (cdf ν) a ≤ 0 := ENNReal.ofReal_eq_zero.mp hs.symm
    linarith
  have hl : ContinuousWithinAt (cdf ν) (Iio a) a :=
    (Monotone.continuousWithinAt_Iio_iff_leftLim_eq (cdf ν).mono).2 hleft
  exact continuousAt_iff_continuous_left_right.2
    ⟨continuousWithinAt_Iio_iff_Iic.mp hl, (cdf ν).right_continuous a⟩

/-- Every level in `(0,1)` is attained by the distribution function of an
atomless law. -/
theorem exists_cdf_eq [NullSingletonClass ν] {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ x, cdf ν x = t := by
  have lo : ∃ a, cdf ν a ≤ t :=
    ((tendsto_cdf_atBot ν).eventually (eventually_le_nhds h0)).exists
  have hi : ∃ b, t ≤ cdf ν b :=
    ((tendsto_cdf_atTop ν).eventually (eventually_ge_nhds h1)).exists
  exact mem_range_of_exists_le_of_exists_ge (continuous_cdf ν) lo hi

theorem measureReal_Iio_eq_cdf [NullSingletonClass ν] (x : ℝ) : ν.real (Iio x) = cdf ν x := by
  rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic (μ := ν) (a := x))]

/-- Mass of a closed interval under an atomless law. -/
theorem measureReal_Icc_eq [NullSingletonClass ν] {a b : ℝ} (hab : a ≤ b) :
    ν.real (Icc a b) = cdf ν b - cdf ν a := by
  rw [← measureReal_congr (Ioc_ae_eq_Icc (μ := ν) (a := a) (b := b))]
  have hu : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab
  have hd : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
  have hunion := measureReal_union (μ := ν) hd measurableSet_Ioc
  rw [hu] at hunion
  rw [cdf_eq_real, cdf_eq_real]
  linarith

end CDF

/-! ## Portmanteau and Pólya on varying row spaces -/

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- **Portmanteau, varying rows.** If `X i →d ν` and `s` is a measurable set with
`ν`-null frontier, then `μ i (X i ∈ s) → ν s`. -/
theorem tendsto_measureReal_preimage {X : (i : ι) → Ω i → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hX : TendstoInDistribution X l id μ ν) {s : Set ℝ}
    (hs : MeasurableSet s) (hfr : ν (frontier s) = 0) :
    Tendsto (fun i ↦ (μ i).real (X i ⁻¹' s)) l (𝓝 (ν.real s)) := by
  have null : ((⟨ν.map id, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ)
      (frontier s) = 0 := by
    change (ν.map id) _ = 0
    rw [Measure.map_id]
    exact hfr
  have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hX.tendsto null
  change Tendsto (fun i ↦ ((μ i).map (X i)) s) l (𝓝 ((ν.map id) s)) at key
  rw [Measure.map_id] at key
  have real := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp key
  refine real.congr fun i ↦ ?_
  change (((μ i).map (X i)) s).toReal = _
  rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable i) hs]
  rfl

/-- **Pólya's theorem** (deterministic form). Pointwise convergence of
monotone `[0,1]`-valued functions to a continuous distribution function is
uniform. -/
theorem polya {G : ι → ℝ → ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hFm : Monotone F)
    (hF0 : Tendsto F atBot (𝓝 0)) (hF1 : Tendsto F atTop (𝓝 1))
    (hG : ∀ i, Monotone (G i)) (hG0 : ∀ i x, 0 ≤ G i x) (hG1 : ∀ i x, G i x ≤ 1)
    (hpt : ∀ x, Tendsto (fun i ↦ G i x) l (𝓝 (F x))) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x, |G i x - F x| ≤ ε := by
  intro ε hε
  have hFle : ∀ x, F x ≤ 1 := fun x ↦
    hFm.ge_of_tendsto hF1 x
  have hFge : ∀ x, 0 ≤ F x := fun x ↦
    hFm.le_of_tendsto hF0 x
  -- grid of `K` levels with spacing `1/K ≤ ε/2`
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hKε : 1 / (K : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hKpos]
    have := (div_lt_iff₀ hε).mp hK
    nlinarith
  have hlev : ∀ j : ℕ, 0 < j → j < K → ∃ x, F x = j / K := by
    intro j hj0 hjK
    have h0 : (0 : ℝ) < j / K := by positivity
    have h1 : (j : ℝ) / K < 1 := by
      rw [div_lt_one hKpos]; exact_mod_cast hjK
    have lo : ∃ a, F a ≤ j / K := (hF0.eventually (eventually_le_nhds h0)).exists
    have hi : ∃ b, j / K ≤ F b := (hF1.eventually (eventually_ge_nhds h1)).exists
    exact mem_range_of_exists_le_of_exists_ge hF lo hi
  classical
  let q : ℕ → ℝ := fun j ↦ if h : 0 < j ∧ j < K then (hlev j h.1 h.2).choose else 0
  have hq : ∀ j : ℕ, 0 < j → j < K → F (q j) = j / K := by
    intro j h0 h1
    simp only [q, h0, h1, and_self, ↓reduceDIte]
    exact (hlev j h0 h1).choose_spec
  have hgrid : ∀ᶠ i in l, ∀ j ∈ Finset.range K, |G i (q j) - F (q j)| ≤ ε / 2 := by
    rw [eventually_all_finset]
    intro j _
    have := (Metric.tendsto_nhds.mp (hpt (q j))) (ε / 2) (by positivity)
    filter_upwards [this] with i hi
    rw [Real.dist_eq] at hi
    exact hi.le
  filter_upwards [hgrid] with i hi x
  set y := F x * K with hy
  have hy0 : 0 ≤ y := mul_nonneg (hFge x) hKpos.le
  have hyK : y ≤ K := by
    have := mul_le_mul_of_nonneg_right (hFle x) hKpos.le
    simpa [hy] using this
  rw [abs_le]
  constructor
  · -- lower bound
    by_cases hc : ⌈y⌉₊ ≤ 1
    · have : y ≤ 1 := by
        have := Nat.le_ceil y
        have h1 : (⌈y⌉₊ : ℝ) ≤ 1 := by exact_mod_cast hc
        linarith
      have hFx : F x ≤ 1 / K := by
        rw [le_div_iff₀ hKpos]; simpa [hy] using this
      linarith [hG0 i x]
    · push Not at hc
      set j := ⌈y⌉₊ - 1 with hj
      have hj0 : 0 < j := by omega
      have hjy : (j : ℝ) < y := by
        have h := Nat.ceil_lt_add_one hy0
        have : (j : ℝ) = (⌈y⌉₊ : ℝ) - 1 := by
          rw [hj, Nat.cast_sub (by omega)]; simp
        linarith
      have hjK : j < K := by
        have : (j : ℝ) < K := lt_of_lt_of_le hjy hyK
        exact_mod_cast this
      have hjy' : y - 1 ≤ (j : ℝ) := by
        have h := Nat.le_ceil y
        have : (j : ℝ) = (⌈y⌉₊ : ℝ) - 1 := by
          rw [hj, Nat.cast_sub (by omega)]; simp
        linarith
      have hFq := hq j hj0 hjK
      have hlt : F (q j) < F x := by
        rw [hFq, div_lt_iff₀ hKpos]; linarith
      have hqx : q j ≤ x := by
        by_contra hcon
        push Not at hcon
        exact absurd (hFm hcon.le) (not_le.mpr hlt)
      have hb := (abs_le.mp (hi j (Finset.mem_range.mpr hjK))).1
      have hmono := hG i hqx
      have : F x - 1 / K ≤ (j : ℝ) / K := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hKpos]
        linarith
      linarith
  · -- upper bound
    set j := ⌊y⌋₊ + 1 with hj
    have hyj : y < j := by
      have := Nat.lt_floor_add_one y
      simpa [hj] using this
    have hjy : (j : ℝ) ≤ y + 1 := by
      have := Nat.floor_le hy0
      simp only [hj, Nat.cast_add, Nat.cast_one]
      linarith
    by_cases hjK : j < K
    · have hj0 : 0 < j := by omega
      have hFq := hq j hj0 hjK
      have hlt : F x < F (q j) := by
        rw [hFq, lt_div_iff₀ hKpos]; linarith
      have hxq : x ≤ q j := by
        by_contra hcon
        push Not at hcon
        exact absurd (hFm hcon.le) (not_le.mpr hlt)
      have hb := (abs_le.mp (hi j (Finset.mem_range.mpr hjK))).2
      have hmono := hG i hxq
      have : (j : ℝ) / K ≤ F x + 1 / K := by
        rw [div_le_iff₀ hKpos, add_mul, div_mul_cancel₀ _ hKpos.ne']
        linarith
      linarith
    · push Not at hjK
      have hKj : (K : ℝ) ≤ j := by exact_mod_cast hjK
      have hy1 : (K : ℝ) - 1 ≤ F x * K := by linarith
      have : 1 - 1 / (K : ℝ) ≤ F x := by
        have h2 : 1 - 1 / (K : ℝ) = (K - 1) / K := by field_simp
        rw [h2, div_le_iff₀ hKpos]
        linarith
      linarith [hG1 i x]

/-- **Uniform CDF convergence.** If `X i →d ν` with `ν` atomless, then both the
closed and the open distribution functions of `X i` converge to `cdf ν`
uniformly on `ℝ`. -/
theorem uniform_cdf {X : (i : ι) → Ω i → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hX : TendstoInDistribution X l id μ ν) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x,
      |(μ i).real {ω | X i ω ≤ x} - cdf ν x| ≤ ε ∧
      |(μ i).real {ω | X i ω < x} - cdf ν x| ≤ ε := by
  have hfr : ∀ x : ℝ, ν (frontier (Iic x)) = 0 := fun x ↦ by
    rw [frontier_Iic]; exact measure_singleton x
  have hfr' : ∀ x : ℝ, ν (frontier (Iio x)) = 0 := fun x ↦ by
    rw [frontier_Iio]; exact measure_singleton x
  have closed := polya (G := fun i x ↦ (μ i).real {ω | X i ω ≤ x}) (continuous_cdf ν)
    (cdf ν).mono (tendsto_cdf_atBot ν) (tendsto_cdf_atTop ν)
    (fun i a b hab ↦ measureReal_mono (fun ω (h : X i ω ≤ a) ↦ h.trans hab) (measure_ne_top _ _))
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)
    (fun x ↦ by
      have h := tendsto_measureReal_preimage hX measurableSet_Iic (hfr x)
      rw [← cdf_eq_real] at h
      exact h)
  have opened := polya (G := fun i x ↦ (μ i).real {ω | X i ω < x}) (continuous_cdf ν)
    (cdf ν).mono (tendsto_cdf_atBot ν) (tendsto_cdf_atTop ν)
    (fun i a b hab ↦ measureReal_mono (fun ω (h : X i ω < a) ↦ h.trans_le hab) (measure_ne_top _ _))
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)
    (fun x ↦ by
      have h := tendsto_measureReal_preimage hX measurableSet_Iio (hfr' x)
      rw [measureReal_Iio_eq_cdf] at h
      exact h)
  intro ε hε
  filter_upwards [closed ε hε, opened ε hε] with i h1 h2 x using ⟨h1 x, h2 x⟩

/-! ## Coverage -/

/-- **Two-sided coverage with a random critical value.** If `T i →d ν` with `ν`
atomless and `q i → z` in probability with `z ≥ 0`, then
`μ i (|T i| ≤ q i) → F(z) - F(-z)` where `F = cdf ν`. -/
theorem coverage {T q : (i : ι) → Ω i → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hT : TendstoInDistribution T l id μ ν) {z : ℝ} (hz : 0 ≤ z)
    (hq : VanishesInProbability μ l (fun i ω ↦ q i ω - z)) :
    Tendsto (fun i ↦ (μ i).real {ω | |T i ω| ≤ q i ω}) l (𝓝 (cdf ν z - cdf ν (-z))) := by
  set g : ℝ → ℝ := fun c ↦ cdf ν c - cdf ν (-c) with hg
  have hgc : Continuous g := (continuous_cdf ν).sub ((continuous_cdf ν).comp continuous_neg)
  -- probability of a fixed symmetric window
  have window : ∀ c, 0 ≤ c →
      Tendsto (fun i ↦ (μ i).real {ω | |T i ω| ≤ c}) l (𝓝 (g c)) := by
    intro c hc
    have hfr : ν (frontier (Icc (-c) c)) = 0 := by
      rw [frontier_Icc (by linarith)]
      exact (Set.toFinite _).measure_zero _
    have h := tendsto_measureReal_preimage hT measurableSet_Icc hfr
    rw [measureReal_Icc_eq ν (by linarith)] at h
    refine h.congr fun i ↦ ?_
    congr 1
    ext ω
    simp [abs_le]
  have bad : ∀ e > (0 : ℝ),
      Tendsto (fun i ↦ (μ i).real {ω | e ≤ ‖q i ω - z‖}) l (𝓝 0) := hq
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- lower bound
    by_cases ha0 : a < 0
    · exact Eventually.of_forall fun _ ↦ lt_of_lt_of_le ha0 measureReal_nonneg
    push Not at ha0
    have hzpos : 0 < z := by
      by_contra h0
      have : z = 0 := le_antisymm (not_lt.mp h0) hz
      simp [this] at ha
      linarith
    -- choose `e ∈ (0, z)` with `a < g (z - e)`
    have hcont : Tendsto (fun e ↦ g (z - e)) (𝓝 0) (𝓝 (g z)) := by
      have h : Tendsto (fun e ↦ g (z - e)) (𝓝 0) (𝓝 (g (z - 0))) :=
        (hgc.comp (continuous_const.sub continuous_id)).tendsto 0
      rwa [sub_zero] at h
    obtain ⟨e, ⟨he0, hez⟩, hae⟩ : ∃ e, (0 < e ∧ e < z) ∧ a < g (z - e) := by
      have h1 := hcont.eventually (eventually_gt_nhds ha)
      have h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e < z :=
        (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
          (nhdsWithin_le_nhds (eventually_lt_nhds hzpos))
      obtain ⟨e, he, he'⟩ := (h2.and (nhdsWithin_le_nhds h1)).exists
      exact ⟨e, he, he'⟩
    have hlim := (window (z - e) (by linarith)).sub (bad e he0)
    rw [sub_zero] at hlim
    filter_upwards [hlim.eventually (eventually_gt_nhds hae)] with i hi
    refine lt_of_lt_of_le hi ?_
    have hsub : {ω | |T i ω| ≤ z - e} ⊆ {ω | |T i ω| ≤ q i ω} ∪ {ω | e ≤ ‖q i ω - z‖} := by
      intro ω hω
      by_cases hb : e ≤ ‖q i ω - z‖
      · exact Or.inr hb
      · left
        simp only [mem_ofPred_eq, Real.norm_eq_abs, not_le] at hω hb ⊢
        have := (abs_lt.mp hb).1
        linarith
    have := (measureReal_mono (μ := μ i) hsub (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    linarith
  · -- upper bound
    have hcont : Tendsto (fun e ↦ g (z + e)) (𝓝 0) (𝓝 (g z)) := by
      have h : Tendsto (fun e ↦ g (z + e)) (𝓝 0) (𝓝 (g (z + 0))) :=
        (hgc.comp (continuous_const.add continuous_id)).tendsto 0
      rwa [add_zero] at h
    obtain ⟨e, he0, heb⟩ : ∃ e, 0 < e ∧ g (z + e) < b := by
      have h1 := hcont.eventually (eventually_lt_nhds hb)
      obtain ⟨e, he, he'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
        (nhdsWithin_le_nhds h1)).exists
      exact ⟨e, he, he'⟩
    have hlim := (window (z + e) (by linarith)).add (bad e he0)
    rw [add_zero] at hlim
    filter_upwards [hlim.eventually (eventually_lt_nhds heb)] with i hi
    refine lt_of_le_of_lt ?_ hi
    have hsub : {ω | |T i ω| ≤ q i ω} ⊆ {ω | |T i ω| ≤ z + e} ∪ {ω | e ≤ ‖q i ω - z‖} := by
      intro ω hω
      by_cases hb : e ≤ ‖q i ω - z‖
      · exact Or.inr hb
      · left
        simp only [mem_ofPred_eq, Real.norm_eq_abs, not_le] at hω hb ⊢
        have := (abs_lt.mp hb).2
        linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-! ## Gaussian specializations -/

/-- The standard normal distribution function. -/
abbrev Φ : ℝ → ℝ := cdf (gaussianReal 0 1)

instance : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero

theorem gaussian_cdf_neg (z : ℝ) : Φ (-z) = 1 - Φ z := by
  simp only [Φ]
  have hsym : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  rw [cdf_eq_real, cdf_eq_real]
  have h1 : (gaussianReal 0 1).real (Iic (-z)) = (gaussianReal 0 1).real (Ici z) := by
    conv_lhs => rw [← hsym]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x
    simp
  rw [h1, ← measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 1) (a := z)), ← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic]

/-- **Studentized Gaussian coverage, exact or conservative.** If `S i →d N(0,1)`
and the variance-inflation ratio `R i → r` in probability (`r > 0`), then the
interval `|S i| ≤ z R i` has limiting coverage `2Φ(rz) - 1`. For `r ≥ 1` this is
at least `2Φ(z) - 1` (conservative coverage), with equality when `r = 1`. -/
theorem coverage_gaussian {S R : (i : ι) → Ω i → ℝ}
    (hS : TendstoInDistribution S l id μ (gaussianReal 0 1)) {z r : ℝ} (hz : 0 ≤ z)
    (hr : 0 ≤ r) (hR : VanishesInProbability μ l (fun i ω ↦ R i ω - r)) :
    Tendsto (fun i ↦ (μ i).real {ω | |S i ω| ≤ z * R i ω}) l (𝓝 (2 * Φ (r * z) - 1)) := by
  have hq : VanishesInProbability μ l (fun i ω ↦ z * R i ω - r * z) := by
    by_cases hz0 : z = 0
    · intro ε hε
      simp only [hz0, zero_mul, mul_zero, sub_zero, norm_zero]
      refine tendsto_const_nhds.congr fun i ↦ ?_
      have : {ω : Ω i | ε ≤ (0 : ℝ)} = ∅ := by
        ext ω; simp [not_le.mpr hε]
      rw [this]; simp
    · have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
      intro ε hε
      refine (hR (ε / z) (by positivity)).congr fun i ↦ ?_
      congr 1
      ext ω
      simp only [mem_ofPred_eq, Real.norm_eq_abs]
      rw [show z * R i ω - r * z = z * (R i ω - r) by ring, abs_mul, abs_of_pos hzpos,
        div_le_iff₀ hzpos, mul_comm]
  have h := coverage hS (mul_nonneg hr hz) hq
  rw [show cdf (gaussianReal 0 1) (-(r * z)) = 1 - Φ (r * z) from gaussian_cdf_neg _] at h
  convert h using 2
  simp only [Φ]
  ring

/-- Coverage is at least nominal under variance inflation `r ≥ 1`. -/
theorem gaussian_conservative {z r : ℝ} (hz : 0 ≤ z) (hr : 1 ≤ r) :
    2 * Φ z - 1 ≤ 2 * Φ (r * z) - 1 := by
  have := (cdf (gaussianReal 0 1)).mono (show z ≤ r * z by nlinarith)
  linarith

/-! ## Uniformity over laws -/

/-- **From every sequence of laws to uniformity over laws.** If `f n a → 0`
along every sequence `a n`, then `sup_a |f n a| → 0`. -/
theorem eventually_forall_of_seq {Λ : Type*} (f : ℕ → Λ → ℝ)
    (h : ∀ laws : ℕ → Λ, Tendsto (fun n ↦ f n (laws n)) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ a, |f n a| ≤ ε := by
  intro ε hε
  by_contra hcon
  rw [not_eventually] at hcon
  rcases isEmpty_or_nonempty Λ with hΛ | hne
  · obtain ⟨n, hn⟩ := hcon.exists
    exact hn fun a ↦ isEmptyElim a
  obtain ⟨a₀⟩ := hne
  classical
  let laws : ℕ → Λ := fun n ↦
    if hn : ∃ a, ¬ |f n a| ≤ ε then hn.choose else a₀
  have hfreq : ∃ᶠ n in atTop, ε < |f n (laws n)| := by
    refine hcon.mono fun n hn ↦ ?_
    push Not at hn
    have hex : ∃ a, ¬ |f n a| ≤ ε := by
      obtain ⟨a, ha⟩ := hn
      exact ⟨a, not_le.mpr ha⟩
    simp only [laws, hex, ↓reduceDIte]
    exact not_le.mp hex.choose_spec
  have hlim := (h laws).abs
  rw [abs_zero] at hlim
  obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually (hlim.eventually (eventually_le_nhds hε))).exists
  exact absurd h2 (not_le.mpr h1)

/-! ## Lipschitz continuity of `Φ` -/

theorem gaussianPDFReal_std_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]
    nlinarith [Real.two_le_pi]
  have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `Φ` is `1`-Lipschitz (its density is bounded by `(2π)^{-1/2} ≤ 1`). -/
theorem gaussian_cdf_lipschitz (x y : ℝ) : |Φ x - Φ y| ≤ |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this y x (le_of_not_ge hxy)
  have hΦ : Φ x - Φ y = (gaussianReal 0 1).real (Ioc y x) := by
    have hu : Iic y ∪ Ioc y x = Iic x := Iic_union_Ioc_eq_Iic hxy
    have hd : Disjoint (Iic y) (Ioc y x) := Iic_disjoint_Ioc le_rfl
    have := measureReal_union (μ := gaussianReal 0 1) hd measurableSet_Ioc
    rw [hu] at this
    simp only [Φ, cdf_eq_real]
    linarith
  have hint : (gaussianReal 0 1).real (Ioc y x) = ∫ t in Ioc y x, gaussianPDFReal 0 1 t := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        (fun t _ ↦ gaussianPDFReal_nonneg 0 1 t))]
  have hle : ∫ t in Ioc y x, gaussianPDFReal 0 1 t ≤ ∫ t in Ioc y x, (1 : ℝ) :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (by simp)) measurableSet_Ioc
      (fun t _ ↦ gaussianPDFReal_std_le_one t)
  have hnn : 0 ≤ ∫ t in Ioc y x, gaussianPDFReal 0 1 t :=
    setIntegral_nonneg measurableSet_Ioc (fun t _ ↦ gaussianPDFReal_nonneg 0 1 t)
  have hvol : ∫ t in Ioc y x, (1 : ℝ) = x - y := by
    simp [Real.volume_real_Ioc_of_le hxy]
  rw [hΦ, hint, abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hxy)]
  linarith

end InferenceToolkit
