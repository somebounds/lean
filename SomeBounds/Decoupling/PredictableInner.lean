import Mathlib

/-! Localize the two predictable multipliers together. Only the function values
before and after the step need integrability estimates. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SomeBounds.Decoupling.Burkholder

variable {Ω E F : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {M : ℕ → Ω → E} {N : ℕ → Ω → F} {i : ℕ} {G : Ω → E} {H : Ω → F}

omit [IsFiniteMeasure μ] in
lemma cond_diff (hM : Martingale M ℱ μ) (i : ℕ) :
    μ[M (i+1) - M i | ℱ i] =ᵐ[μ] (0 : Ω → E) := by
  refine (condExp_sub (hM.integrable _) (hM.integrable _) _).trans ?_
  filter_upwards [hM.condExp_ae_eq i.le_succ,hM.condExp_ae_eq (le_refl i)] with ω ha hb
  simp only [Pi.sub_apply,ha,hb,sub_self,Pi.zero_apply]

lemma bounded_inner (hM : Martingale M ℱ μ) (hG : StronglyMeasurable[ℱ i] G)
    {s : Set Ω} (hs : MeasurableSet[ℱ i] s) {n : ℕ} (hn : ∀ ω ∈ s, ‖G ω‖ ≤ n) :
    Integrable (fun ω ↦ ⟪s.indicator G ω, M (i+1) ω - M i ω⟫) μ ∧
    (∫ ω, ⟪s.indicator G ω, M (i+1) ω - M i ω⟫ ∂μ) = 0 := by
  have hD := (hM.integrable (i+1)).sub (hM.integrable i)
  have hsG := hG.indicator hs
  have hi : Integrable (fun ω ↦ ⟪s.indicator G ω, (M (i+1)-M i) ω⟫) μ := by
    refine (hD.norm.const_mul (n:ℝ)).mono' (AEStronglyMeasurable.inner
      (hsG.mono (ℱ.le i)).aestronglyMeasurable hD.aestronglyMeasurable) ?_
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    by_cases h : ω ∈ s
    · rw [indicator_of_mem h]; exact hn _ h
    · simp [indicator_of_notMem h]
  refine ⟨hi,?_⟩
  have he := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ (E := E)) hsG hi hD
  rw [← integral_condExp (ℱ.le i)]
  refine integral_eq_zero_of_ae (he.trans ?_)
  filter_upwards [cond_diff hM i] with ω hω
  simp [hω]

theorem integrate_step {u v : Ω → ℝ} (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hG : StronglyMeasurable[ℱ i] G) (hH : StronglyMeasurable[ℱ i] H)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hs : ∀ᵐ ω ∂μ, v ω ≤ u ω + ⟪G ω, M (i+1) ω - M i ω⟫ + ⟪H ω,N (i+1) ω - N i ω⟫) :
    ∫ ω, v ω ∂μ ≤ ∫ ω, u ω ∂μ := by
  let B (n : ℕ) := {ω | ‖G ω‖ ≤ n} ∩ {ω | ‖H ω‖ ≤ n}
  have hm (n : ℕ) : MeasurableSet[ℱ i] (B n) :=
    (measurableSet_le hG.norm.measurable measurable_const).inter
      (measurableSet_le hH.norm.measurable measurable_const)
  have bm (n : ℕ) : MeasurableSet (B n) := ℱ.le i _ (hm n)
  have hb : Monotone B := by
    intro n j hn ω hω
    have hk : (n:ℝ) ≤ j := by exact_mod_cast hn
    exact ⟨hω.1.trans hk,hω.2.trans hk⟩
  have he : (⋃ n, B n) = univ := by
    refine eq_univ_of_forall fun ω ↦ ?_
    obtain ⟨n,hn⟩ := exists_nat_gt (max ‖G ω‖ ‖H ω‖)
    exact mem_iUnion.mpr ⟨n,max_le_iff.mp hn.le⟩
  have conv {f : Ω → ℝ} (h : Integrable f μ) :
      Tendsto (fun n ↦ ∫ ω in B n, f ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) := by
    simpa only [he,setIntegral_univ] using
      tendsto_setIntegral_of_monotone bm hb (h.integrableOn (s := ⋃ n, B n))
  refine le_of_tendsto_of_tendsto (conv hv) (conv hu) (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨a,b⟩ := bounded_inner (n := n) hM hG (hm n) (fun _ h ↦ h.1)
  obtain ⟨c,d⟩ := bounded_inner (n := n) hN hH (hm n) (fun _ h ↦ h.2)
  have him := hu.indicator (bm n)
  dsimp only
  rw [← integral_indicator (bm n),← integral_indicator (bm n)]
  refine (integral_mono_ae (hv.indicator (bm n)) ((him.add a).add c) ?_).trans_eq ?_
  · filter_upwards [hs] with ω h
    by_cases ho : ω ∈ B n
    · simpa only [Pi.add_apply,indicator_of_mem ho] using h
    · simp [ho]
  · rw [integral_add' (him.add a) c,integral_add' him a,b,d,add_zero,add_zero]

end SomeBounds.Decoupling.Burkholder
end
