import SomeBounds.Gaussian.GaussianStein.Mollification

/-!
# Smooth approximation in Gaussian W¹,²

Cut off a locally Lipschitz map on growing balls. Each cutoff is globally
Lipschitz and has compact support, so it admits smooth approximants. Taking
the closure of the smooth pairs (g, Dg) in L² × L² combines the two limits.
-/

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped NNReal ENNReal ContDiff

noncomputable section

namespace GaussianStein

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {f : Space n → F}

/-- Rademacher's theorem for the standard Gaussian law. -/
theorem ae_differentiableAt (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂stdGaussian (Space n), DifferentiableAt ℝ f x := by
  apply Filter.Eventually.filter_mono (stdGaussian_ac_volume n).ae_le
  have h (k : ℕ) : ∀ᵐ x ∂volume, x ∈ closedBall (0 : Space n) k →
      DifferentiableWithinAt ℝ f (closedBall 0 k) x := by
    obtain ⟨K, hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall 0 k)
    exact hK.ae_differentiableWithinAt_of_mem
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨k, hk⟩ := exists_nat_gt (dist x 0)
  exact (hx k hk.le).differentiableAt (closedBall_mem_nhds_of_mem hk)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem lipschitz_of_compact (hf : LocallyLipschitz f) (hc : HasCompactSupport f) :
    ∃ K, LipschitzWith K f := by
  obtain ⟨K, hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hc.isCompact.cthickening (r := 1))
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
  have hC0 := (norm_nonneg _).trans (hC 0)
  let L := max K (⟨C + C, add_nonneg hC0 hC0⟩ : ℝ≥0)
  refine ⟨L, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  rcases le_total 1 (dist x y) with h | h
  · calc
      dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
      _ ≤ C + C := add_le_add (hC x) (hC y)
      _ ≤ L := le_max_right (K : ℝ) (C + C)
      _ ≤ L * dist x y := le_mul_of_one_le_right (by positivity) h
  by_cases hxy : f x = f y
  · rw [hxy, dist_self]
    positivity
  apply (hK.weaken (show K ≤ L from le_max_left _ _)).dist_le_mul
  · by_cases hx : f x = 0
    · exact mem_cthickening_of_dist_le x y _ _ (subset_tsupport f
        (show f y ≠ 0 from fun hy ↦ hxy (hx.trans hy.symm))) h
    exact self_subset_cthickening _ (subset_tsupport f hx)
  · by_cases hy : f y = 0
    · exact mem_cthickening_of_dist_le y x _ _ (subset_tsupport f
        (show f x ≠ 0 from fun hx ↦ hxy (hx.trans hy.symm))) (by rwa [dist_comm])
    exact self_subset_cthickening _ (subset_tsupport f hy)

private theorem exists_cutoffs (n : ℕ) :
    ∃ (χ : ℕ → Space n → ℝ) (K : ℝ≥0),
      (∀ k, ContDiff ℝ 1 (χ k)) ∧ (∀ k, HasCompactSupport (χ k)) ∧
      (∀ k x, ‖χ k x‖ ≤ 1) ∧ (∀ k x, ‖fderiv ℝ (χ k) x‖ ≤ K) ∧
      ∀ x, ∀ᶠ k in atTop, χ k =ᶠ[𝓝 x] fun _ ↦ 1 := by
  let φ : ContDiffBump (0 : Space n) := ⟨1, 2, one_pos, one_lt_two⟩
  let a (k : ℕ) := 1 / ((k : ℝ) + 1)
  have ha (k) : 0 < a k := by unfold a; positivity
  have hs : ContDiff ℝ 1 (⇑φ) := φ.contDiff (n := 1)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport hs one_ne_zero
  refine ⟨fun k x ↦ φ (a k • x), K, fun k ↦ hs.comp (f := fun x : Space n ↦ a k • x)
    (contDiff_id.const_smul (a k)),
    fun k ↦ φ.hasCompactSupport.comp_smul (ha k).ne', ?_, ?_, ?_⟩
  · intro k x
    rw [Real.norm_of_nonneg φ.nonneg]
    exact φ.le_one
  · intro k x
    apply norm_fderiv_le_of_lipschitz ℝ
    apply (hK.comp (lipschitzWith_smul (β := Space n) (a k))).weaken
    apply mul_le_of_le_one_right (by positivity)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (ha k).le, NNReal.coe_one]
    exact div_le_self (by norm_num) (by simp)
  · intro x
    have ht : Tendsto (fun k ↦ a k • x) atTop (𝓝 0) := by
      have h : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      rw [← zero_smul ℝ x]
      exact h.smul tendsto_const_nhds
    filter_upwards [ht (ball_mem_nhds (0 : Space n) φ.rIn_pos)] with k hk
    have hu : Continuous (fun y : Space n ↦ a k • y) := by fun_prop
    filter_upwards [hu.continuousAt (closedBall_mem_nhds_of_mem hk)] with y hy
    exact φ.one_of_mem_closedBall hy

private theorem cutoff_approx (hf : LocallyLipschitz f)
    (h₀ : MemLp f 2 (stdGaussian _)) (h₁ : MemLp (fderiv ℝ f) 2 (stdGaussian _)) :
    ∃ g : ℕ → Space n → F, (∀ k, ∃ L, LipschitzWith L (g k)) ∧
      (∀ k, HasCompactSupport (g k)) ∧
      Tendsto (fun k ↦ eLpNorm (g k - f) 2 (stdGaussian _)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fderiv ℝ (g k) - fderiv ℝ f) 2 (stdGaussian _)) atTop (𝓝 0) := by
  obtain ⟨χ, K, hs, hc, hb, hd, he⟩ := exists_cutoffs n
  let g (k : ℕ) := χ k • f
  have hgc (k) : HasCompactSupport (g k) := (hc k).smul_right
  have hl (k) : LocallyLipschitz (g k) := by
    have hm : ContDiff ℝ 1 (fun p : ℝ × F ↦ p.1 • p.2) := contDiff_fst.smul contDiff_snd
    exact hm.locallyLipschitz.comp ((hs k).locallyLipschitz.prodMk hf)
  have he' (x) : ∀ᶠ k in atTop, g k =ᶠ[𝓝 x] f := by
    filter_upwards [he x] with k hk
    filter_upwards [hk] with y hy
    simp [g, hy]
  refine ⟨g, fun k ↦ lipschitz_of_compact (hl k) (hgc k), hgc, ?_, ?_⟩
  · refine tendsto_L2_of_dominated h₀ h₀.norm
      (fun k ↦ (hl k).continuous.aestronglyMeasurable) ?_ ?_
    · intro k
      filter_upwards with x
      change ‖χ k x • f x‖ ≤ ‖f x‖
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg (f x)) (hb k x)
    · exact .of_forall fun x ↦ tendsto_const_nhds.congr'
        ((he' x).mono fun _ h ↦ h.eq_of_nhds.symm)
  · refine tendsto_L2_of_dominated h₁ (h₁.norm.add (h₀.norm.const_mul (K : ℝ)))
      (fun k ↦ (measurable_fderiv ℝ (g k)).aestronglyMeasurable) ?_ ?_
    · intro k
      filter_upwards [ae_differentiableAt hf] with x hx
      dsimp only [g, Pi.add_apply]
      rw [fderiv_smul (hs k |>.differentiable_one x) hx]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hb k x))
        (mul_le_mul_of_nonneg_right (hd k x) (norm_nonneg _))
    · exact .of_forall fun x ↦ tendsto_const_nhds.congr'
        ((he' x).mono fun _ h ↦ h.fderiv_eq.symm)

omit [FiniteDimensional ℝ F] in
/-- The derivative of a smooth compactly supported map is square integrable. -/
theorem smooth_fderiv_memLp (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (fderiv ℝ f) 2 (stdGaussian (Space n)) :=
  (hs.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)

/-- For any finite-dimensional real target, smooth compactly supported maps
approximate both the function and its Fréchet derivative in Gaussian L². -/
theorem exists_smooth_approx (hf : LocallyLipschitz f)
    (h₀ : MemLp f 2 (stdGaussian _)) (h₁ : MemLp (fderiv ℝ f) 2 (stdGaussian _)) :
    ∃ g : ℕ → Space n → F, (∀ k, ContDiff ℝ ∞ (g k)) ∧ (∀ k, HasCompactSupport (g k)) ∧
      Tendsto (fun k ↦ eLpNorm (g k - f) 2 (stdGaussian _)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fderiv ℝ (g k) - fderiv ℝ f) 2 (stdGaussian _)) atTop (𝓝 0) := by
  let γ := stdGaussian (Space n)
  let S : Set (Lp F 2 γ × Lp (Space n →L[ℝ] F) 2 γ) :=
    {p | ∃ (u : Space n → F) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u),
      p = ((hs.continuous.memLp_of_hasCompactSupport hc).toLp u,
        (smooth_fderiv_memLp hs hc).toLp _)}
  have hcl : (h₀.toLp f, h₁.toLp _) ∈ closure S := by
    obtain ⟨u, hu, hc, ht, hd⟩ := cutoff_approx hf h₀ h₁
    choose L hL using hu
    have hu₀ (k) : MemLp (u k) 2 γ :=
      (hL k).continuous.memLp_of_hasCompactSupport (hc k)
    have hu₁ (k) : MemLp (fderiv ℝ (u k)) 2 γ :=
      MemLp.of_bound (measurable_fderiv ℝ _).aestronglyMeasurable (L k)
        (.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ (hL k))
    have ht₀ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu₀ f h₀).mpr ht
    have ht₁ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hu₁ _ h₁).mpr hd
    apply isClosed_closure.mem_of_tendsto (ht₀.prodMk_nhds ht₁)
    refine .of_forall fun k ↦ ?_
    obtain ⟨g, hs, hgc, hg, hD⟩ := exists_smooth_of_lipschitz (hL k) (hc k)
    have hg₀ (j) : MemLp (g j) 2 γ :=
      (hs j).continuous.memLp_of_hasCompactSupport (hgc j)
    have hg₁ (j) := smooth_fderiv_memLp (hs j) (hgc j)
    have ht' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hg₀ _ (hu₀ k)).mpr hg
    have hd' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hg₁ _ (hu₁ k)).mpr hD
    exact mem_closure_of_tendsto (ht'.prodMk_nhds hd')
      (.of_forall fun j ↦ ⟨g j, hs j, hgc j, rfl⟩)
  obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp hcl
  change ∀ k, ∃ (u : Space n → F) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u),
    p k = ((hs.continuous.memLp_of_hasCompactSupport hc).toLp u,
      (smooth_fderiv_memLp hs hc).toLp _) at hp
  choose g hs hc he using hp
  have h := ht.congr (fun k ↦ he k)
  exact ⟨g, hs, hc, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g
    (fun k ↦ (hs k).continuous.memLp_of_hasCompactSupport (hc k)) f h₀).mp h.fst_nhds,
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k ↦ smooth_fderiv_memLp (hs k) (hc k))
      _ h₁).mp h.snd_nhds⟩

open GaussianSobolev in
/-- Scalar form using the Sobolev norm of the Gaussian density library. -/
theorem exists_smooth_compactSupport_seq_tendsto {u : Space n → ℝ}
    (hu : LocallyLipschitz u) (hm : MemW12Gaussian n u (stdGaussian _)) :
    ∃ g : ℕ → Space n → ℝ, (∀ k, ContDiff ℝ ∞ (g k)) ∧ (∀ k, HasCompactSupport (g k)) ∧
      Tendsto (fun k ↦ GaussianSobolevNormSq n (u - g k) (stdGaussian _)) atTop (𝓝 0) := by
  obtain ⟨g, hs, hc, ht, hd⟩ := exists_smooth_approx hu hm.1 hm.2
  refine ⟨g, hs, hc, ?_⟩
  have h := (ENNReal.Tendsto.pow (n := 2) ht).add (ENNReal.Tendsto.pow (n := 2) hd)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
  apply h.congr
  intro k
  have he : fderiv ℝ (u - g k) =ᵐ[stdGaussian _] -(fderiv ℝ (g k) - fderiv ℝ u) := by
    filter_upwards [ae_differentiableAt hu] with x hx
    rw [fderiv_sub hx ((hs k).differentiable (by simp) x), Pi.neg_apply, Pi.sub_apply, neg_sub]
  simp only [GaussianSobolevNormSq]
  rw [eLpNorm_norm _ (measurable_fderiv ℝ _).aestronglyMeasurable,
    eLpNorm_congr_ae he, eLpNorm_neg, ← neg_sub (g k) u, eLpNorm_neg]

end GaussianStein
