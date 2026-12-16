import Mathlib

/-!
# Bounded-Lipschitz differences from the Lévy–Prokhorov distance

If `levyProkhorovEDist μ ν < ε` and `h` takes values in `[-1,1]` and is `L`-Lipschitz, then
`|∫ h dμ - ∫ h dν| ≤ (L + 2) ε`.  The proof uses Mathlib's layer-cake bound
`BoundedContinuousFunction.integral_le_of_levyProkhorovEDist_lt` and a shift of the level.
-/

open MeasureTheory Filter Topology Metric Set BoundedContinuousFunction
open scoped ENNReal

namespace LevyProkhorovBL

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω] [OpensMeasurableSpace Ω]

/-- Shifting an antitone `[0,1]`-valued level function costs at most the shift. -/
lemma shift_le {φ : ℝ → ℝ} (hφ : Antitone φ) (h0 : ∀ t, 0 ≤ φ t) (h1 : ∀ t, φ t ≤ 1)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∫ t in Ioc 0 c, φ (t - a) ≤ a + ∫ t in Ioc 0 c, φ t := by
  rw [← intervalIntegral.integral_of_le hc, ← intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_comp_sub_right (fun t => φ t) a]
  have hint : ∀ x y : ℝ, IntervalIntegrable φ volume x y := fun x y => hφ.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (0 - a) 0) (hint 0 (c - a))]
  have hA : ∫ t in (0 - a)..0, φ t ≤ a := by
    calc ∫ t in (0 - a)..0, φ t ≤ ∫ t in (0 - a)..0, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hint _ _) intervalIntegrable_const
            fun t _ => h1 t
      _ = a := by simp
  have hB : ∫ t in (0 : ℝ)..(c - a), φ t ≤ ∫ t in (0 : ℝ)..c, φ t := by
    rcases le_total 0 (c - a) with hca | hca
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (c - a)) (hint (c - a) c)]
      have : 0 ≤ ∫ t in (c - a)..c, φ t :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 t
      linarith
    · have h1' : ∫ t in (0 : ℝ)..(c - a), φ t ≤ 0 := by
        rw [intervalIntegral.integral_symm]
        have : 0 ≤ ∫ t in (c - a)..0, φ t :=
          intervalIntegral.integral_nonneg hca fun t _ => h0 t
        linarith
      have : 0 ≤ ∫ t in (0 : ℝ)..c, φ t := intervalIntegral.integral_nonneg hc fun t _ => h0 t
      linarith
  linarith

/-- One-sided bound for nonnegative Lipschitz `f`. -/
lemma integral_le_of_lp {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) (hμν : levyProkhorovEDist μ ν < ENNReal.ofReal ε)
    (f : Ω →ᵇ ℝ) (f_nn : ∀ x, 0 ≤ f x) {L : NNReal} (hL : LipschitzWith L f) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν + L * ε + ε * ‖f‖ := by
  have h1 := BoundedContinuousFunction.integral_le_of_levyProkhorovEDist_lt μ ν hε hμν f
    (Eventually.of_forall f_nn)
  have h2 := BoundedContinuousFunction.integral_eq_integral_meas_le f ν
    (Eventually.of_forall f_nn)
  set φ : ℝ → ℝ := fun t => ν.real {a | t ≤ f a} with hφ
  have hφa : Antitone φ := fun s t hst => measureReal_mono (fun a ha => le_trans hst ha)
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => measureReal_nonneg
  have hφ1 : ∀ t, φ t ≤ 1 := fun t => by
    simp only [hφ]; exact measureReal_le_one
  have hthick : ∀ t, ν.real (thickening ε {a | t ≤ f a}) ≤ φ (t - L * ε) := by
    intro t
    refine measureReal_mono ?_
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx
    simp only [mem_ofPred_eq] at hy ⊢
    have hfy : f y - f x ≤ L * ε := by
      have hdist : dist (f y) (f x) ≤ L * dist y x := hL.dist_le_mul y x
      have hyx : dist y x < ε := by rw [dist_comm]; exact hxy
      calc f y - f x ≤ |f y - f x| := le_abs_self _
        _ = dist (f y) (f x) := (Real.dist_eq _ _).symm
        _ ≤ L * dist y x := hdist
        _ ≤ L * ε := mul_le_mul_of_nonneg_left hyx.le (NNReal.coe_nonneg L)
    linarith
  have hmono : ∫ t in Ioc 0 ‖f‖, ν.real (thickening ε {a | t ≤ f a})
      ≤ ∫ t in Ioc 0 ‖f‖, φ (t - L * ε) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun t _ => hthick t
    · have hanti : Antitone fun t => ν.real (thickening ε {a | t ≤ f a}) := fun s t hst =>
        measureReal_mono (thickening_subset_of_subset ε fun a ha => le_trans hst ha)
      exact (hanti.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    · have hanti : Antitone fun t => φ (t - L * ε) := fun s t hst => hφa (by linarith)
      exact (hanti.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
  have hs := shift_le hφa hφ0 hφ1 (a := L * ε) (c := ‖f‖) (by positivity) (norm_nonneg _)
  rw [h2]
  linarith

/-- **Bounded-Lipschitz difference**: `|∫ h dμ - ∫ h dν| ≤ (L + 2) ε` for `h` with values in
`[-1,1]` and Lipschitz constant `L`, when `levyProkhorovEDist μ ν < ε`. -/
theorem bl_le_of_lp {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) (hμν : levyProkhorovEDist μ ν < ENNReal.ofReal ε)
    {h : Ω → ℝ} (hb : ∀ x, |h x| ≤ 1) {L : NNReal} (hL : LipschitzWith L h) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ (L + 2) * ε := by
  have hf1 : ∀ x y, dist (h x + 1) (h y + 1) ≤ 2 := fun x y => by
    rw [Real.dist_eq, add_sub_add_right_eq_sub]
    have := abs_sub_le (h x) 0 (h y)
    simp only [sub_zero, zero_sub, abs_neg] at this
    linarith [hb x, hb y]
  set f : Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => h x + 1, hL.continuous.add continuous_const⟩ 2 hf1 with hfdef
  have hfnn : ∀ x, 0 ≤ f x := fun x => by
    show 0 ≤ h x + 1; linarith [(abs_le.1 (hb x)).1]
  have hfL : LipschitzWith L f := fun x y => by
    show edist (h x + 1) (h y + 1) ≤ L * edist x y
    rw [edist_add_right]; exact hL x y
  have hfn : ‖f‖ ≤ 2 := by
    refine (BoundedContinuousFunction.norm_le (by norm_num)).2 fun x => ?_
    show ‖h x + 1‖ ≤ 2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [abs_le.1 (hb x)]
  have hint : ∀ ρ : Measure Ω, IsProbabilityMeasure ρ → ∫ x, f x ∂ρ = ∫ x, h x ∂ρ + 1 := by
    intro ρ _
    show ∫ x, (h x + 1) ∂ρ = _
    have hhi : Integrable h ρ := Integrable.of_bound hL.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)
    rw [integral_add hhi (integrable_const _), integral_const]
    simp
  have h1 := integral_le_of_lp hε hμν f hfnn hfL
  have h2 := integral_le_of_lp hε (by rwa [levyProkhorovEDist_comm]) f hfnn hfL
  rw [hint μ inferInstance, hint ν inferInstance] at h1 h2
  have hε2 : ε * ‖f‖ ≤ ε * 2 := mul_le_mul_of_nonneg_left hfn hε.le
  rw [abs_le]
  constructor <;> nlinarith

end LevyProkhorovBL
