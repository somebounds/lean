import SomeBounds.Inference.InferenceMultiplier
import Mathlib

/-!
# A vector multiplier CLT, uniform over coefficient arrays

For multipliers `ξ_j = g(V_j)`, `V_j` i.i.d. `ρ`, `E ξ = 0`, `E ξ² = 1`, and coefficient
vectors `u_1, …, u_m ∈ ℝ^K`, let `W_u = ∑_j ξ_j u_j`.  If `∑_j u_j u_jᵀ` is entrywise close to
`S` and `max_j ‖u_j‖` is small, then the law of `W_u` is close to `N(0,S)` in the
Lévy–Prokhorov metric, uniformly in `m` and `u` (`mult_uniform_vec`).  For fixed data this is
the conditional law of the shared-multiplier bootstrap.

The scalar ingredients are the shared library's Lindeberg–Feller theorem
(`IndependentArrayCLT.tendstoInDistribution_sum_div`), its Lindeberg criterion for weighted
arrays (`InferenceToolkit.lindeberg_of_weighted`), and its row lemmas (`row_indep`, …),
imported from the shared Lean library.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset RealInnerProductSpace Matrix Complex
open scoped ENNReal

namespace VectorBootstrapCLT

open InferenceToolkit

abbrev Vec (K : ℕ) := EuclideanSpace ℝ (Fin K)

variable {β : Type*} [MeasurableSpace β] (ρ : Measure β) [IsProbabilityMeasure ρ] {g : β → ℝ}
  {K : ℕ}

/-- The law of `W_u = ∑_j g(v_j) u_j` under `ρ^{⊗m}`. -/
noncomputable def multLaw (g : β → ℝ) (m : ℕ) (u : Fin m → Vec K) : Measure (Vec K) :=
  (Measure.pi fun _ : Fin m => ρ).map (fun v => ∑ j, g (v j) • u j)

lemma multLaw_isProb (m : ℕ) (u : Fin m → Vec K) :
    IsProbabilityMeasure (multLaw ρ g m u) := by
  unfold multLaw; infer_instance

lemma row_tail' (hgm : Measurable g) {m : ℕ} (j : Fin m) (M : ℝ) :
    ∫ v in {v : Fin m → β | M < |g (v j)|}, (g (v j)) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ ρ) ≤
      sqTail ρ g M := by
  have hmeas : MeasurableSet {y | M < |g y|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hgm)
  have hpre : {v : Fin m → β | M < |g (v j)|} = (fun v : Fin m → β ↦ v j) ⁻¹' {y | M < |g y|} :=
    rfl
  rw [hpre, ← integral_indicator ((measurable_pi_apply j) hmeas)]
  have hfun : ((fun v : Fin m → β ↦ v j) ⁻¹' {y | M < |g y|}).indicator
      (fun v : Fin m → β ↦ (g (v j)) ^ 2) =
      fun v ↦ {y | M < |g y|}.indicator (fun y ↦ (g y) ^ 2) (v j) := by
    ext v
    by_cases hv : M < |g (v j)|
    · rw [Set.indicator_of_mem (show v ∈ _ from hv), Set.indicator_of_mem (show v j ∈ _ from hv)]
    · rw [Set.indicator_of_notMem (show v ∉ _ from hv),
        Set.indicator_of_notMem (show v j ∉ _ from hv)]
  rw [hfun, integral_comp_eval (μ := fun _ : Fin m ↦ ρ) (i := j)
    (((hgm.pow_const 2).indicator hmeas).aestronglyMeasurable), sqTail,
    integral_indicator hmeas]

/-- The quadratic form of `∑_j u_j u_jᵀ`. -/
lemma sum_inner_sq {m : ℕ} (u : Fin m → Vec K) (t : Vec K) :
    ∑ j, ⟪u j, t⟫ ^ 2 = ∑ k, ∑ l, t k * t l * ∑ j, u j k * u j l := by
  have h : ∀ j, ⟪u j, t⟫ = ∑ k, u j k * t k := fun j => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  have h2 : ∀ j, ⟪u j, t⟫ ^ 2 = ∑ k, ∑ l, t k * t l * (u j k * u j l) := fun j => by
    rw [h j, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]

variable (hg : MemLp g 2 ρ) (hgm : Measurable g) (hmean : ∫ y, g y ∂ρ = 0)
  (hvar : ∫ y, (g y) ^ 2 ∂ρ = 1)
include hg hgm hmean hvar

/-- Along any sequence of arrays with `∑ u uᵀ → S` and `max ‖u‖ → 0`, the multiplier laws
converge to `N(0,S)`. -/
theorem tendsto_multLaw (S : Matrix (Fin K) (Fin K) ℝ) (hS : S.PosSemidef)
    (m : ℕ → ℕ) (u : ∀ n, Fin (m n) → Vec K)
    (henergy : ∀ k l, Tendsto (fun n => ∑ j, u n j k * u n j l) atTop (𝓝 (S k l)))
    (hsmall : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, ‖u n j‖ ≤ δ) :
    Tendsto (β := ProbabilityMeasure (Vec K))
      (fun n => ⟨multLaw ρ g (m n) (u n), multLaw_isProb ρ _ _⟩) atTop
      (𝓝 ⟨multivariateGaussian 0 S, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  simp only [ProbabilityMeasure.coe_mk]
  rw [charFun_multivariateGaussian hS, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  set P : ∀ n, Measure (Fin (m n) → β) := fun n => Measure.pi fun _ : Fin (m n) => ρ
  set a : ∀ n, Fin (m n) → ℝ := fun n j => ⟪u n j, t⟫ with ha
  set Y : ∀ n, (Fin (m n) → β) → ℝ := fun n v => ∑ j, a n j * g (v j) with hY
  have hWm : ∀ n, Measurable (fun v : Fin (m n) → β => ∑ j, g (v j) • u n j) := fun n =>
    Finset.measurable_sum _ fun j _ => (hgm.comp (measurable_pi_apply j)).smul_const _
  have hYm' : ∀ n, Measurable (fun v : Fin (m n) → β => ∑ j, a n j * g (v j)) := fun n =>
    Finset.measurable_sum _ fun j _ => (hgm.comp (measurable_pi_apply j)).const_mul _
  have hWY : ∀ n, (fun v : Fin (m n) → β => ⟪∑ j, g (v j) • u n j, t⟫) = Y n := by
    intro n; funext v
    simp only [hY, ha, sum_inner, real_inner_smul_left, mul_comm]
  have hcf : ∀ n, charFun (multLaw ρ g (m n) (u n)) t = charFun ((P n).map (Y n)) 1 := by
    intro n
    rw [multLaw, charFun_map_eq_charFun_map_inner_one (hWm n).aemeasurable, hWY n]
  simp only [hcf]
  set v := t ⬝ᵥ S *ᵥ t with hv
  have hv0 : 0 ≤ v := hS.dotProduct_mulVec_nonneg t
  -- energy along the direction `t`
  have hen : Tendsto (fun n => ∑ j, a n j ^ 2) atTop (𝓝 v) := by
    have : Tendsto (fun n => ∑ k, ∑ l, t k * t l * ∑ j, u n j k * u n j l) atTop
        (𝓝 (∑ k, ∑ l, t k * t l * S k l)) :=
      tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
        (henergy k l).const_mul _
    have hvS : ∑ k, ∑ l, t k * t l * S k l = v := by
      rw [hv]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hvS] at this
    exact this.congr fun n => (sum_inner_sq (u n) t).symm
  have hYvar : ∀ n, ∫ x, Y n x ^ 2 ∂(P n) = ∑ j, a n j ^ 2 := by
    intro n
    have hind := row_indep ρ hgm (a n)
    have hL2 := row_memLp ρ hg (a n)
    have hvs := IndepFun.variance_sum (s := Finset.univ)
      (X := fun j (x : Fin (m n) → β) => a n j * g (x j)) (μ := P n)
      (fun j _ => hL2 j) (fun i _ j _ hij => hind.indepFun hij)
    have hmeanY : ∫ x, Y n x ∂(P n) = 0 := by
      simp only [hY]
      rw [integral_finsetSum _ fun j _ => (hL2 j).integrable one_le_two]
      exact Finset.sum_eq_zero fun j _ => row_mean ρ hgm hmean (a n) j
    have hsumL2 : MemLp (Y n) 2 (P n) := by
      simp only [hY]
      exact memLp_finsetSum _ fun j _ => hL2 j
    have hfun : (∑ j, fun x : Fin (m n) → β => a n j * g (x j)) = Y n := by
      funext x; simp [hY]
    rw [hfun, variance_eq_integral hsumL2.aemeasurable, hmeanY] at hvs
    simp only [sub_zero] at hvs
    rw [hvs]
    exact Finset.sum_congr rfl fun j _ => row_variance ρ hg hgm hmean hvar (a n) j
  rcases eq_or_lt_of_le hv0 with hv00 | hvpos
  · -- degenerate direction
    rw [← hv00, Complex.ofReal_zero, zero_div, neg_zero, Complex.exp_zero]
    have hen0 : Tendsto (fun n => ∑ j, a n j ^ 2) atTop (𝓝 0) := hv00 ▸ hen
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hen0.eventually (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 / 2 by positivity))]
      with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hYm : AEMeasurable (Y n) (P n) := (hYm' n).aemeasurable
    have hL2 : MemLp (Y n) 2 (P n) := by
      simp only [hY]; exact memLp_finsetSum _ fun j _ => row_memLp ρ hg (a n) j
    have hexpi : Integrable (fun x => exp (I * (Y n x : ℂ))) (P n) :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => by
        rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le)
    have hη : 0 < ε / 2 := by positivity
    calc ‖charFun ((P n).map (Y n)) 1 - 1‖
        = ‖∫ x, (exp (I * (Y n x : ℂ)) - 1) ∂(P n)‖ := by
          rw [charFun_apply_real, integral_map hYm (by fun_prop),
            integral_sub hexpi (integrable_const _), integral_const]
          simp [mul_comm]
      _ ≤ ∫ x, |Y n x| ∂(P n) := by
          refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
            (Eventually.of_forall fun _ => norm_nonneg _) (hL2.integrable one_le_two).abs
            (Eventually.of_forall fun x => ?_))
          simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := Y n x)
      _ ≤ ∫ x, (ε / 4 + Y n x ^ 2 / ε) ∂(P n) := by
          refine integral_mono (hL2.integrable one_le_two).abs
            ((integrable_const _).add (hL2.integrable_sq.div_const _)) fun x => ?_
          have key : ε * |Y n x| ≤ Y n x ^ 2 + ε ^ 2 / 4 := by
            nlinarith [sq_nonneg (|Y n x| - ε / 2), sq_abs (Y n x)]
          show |Y n x| ≤ ε / 4 + Y n x ^ 2 / ε
          rw [show ε / 4 + Y n x ^ 2 / ε = (Y n x ^ 2 + ε ^ 2 / 4) / ε by field_simp; ring,
            le_div_iff₀ hε]
          linarith [key]
      _ = ε / 4 + (∑ j, a n j ^ 2) / ε := by
          rw [integral_add (integrable_const _) (hL2.integrable_sq.div_const _), integral_const,
            integral_div, hYvar]
          simp
      _ < ε := by
          have : (∑ j, a n j ^ 2) / ε < ε / 2 := by
            rw [div_lt_iff₀ hε]; nlinarith
          linarith
  · -- nondegenerate direction: the shared Lindeberg–Feller theorem
    set s := Real.sqrt v with hs
    have hspos : 0 < s := Real.sqrt_pos.2 hvpos
    have hvarT : Tendsto (fun n => (∑ j, variance (fun x : Fin (m n) → β => a n j * g (x j))
        (P n)) / (fun _ : ℕ => s) n ^ 2) atTop (𝓝 1) := by
      have hrv : ∀ n, (∑ j, variance (fun x : Fin (m n) → β => a n j * g (x j)) (P n))
          = ∑ j, a n j ^ 2 := fun n =>
        Finset.sum_congr rfl fun j _ => row_variance ρ hg hgm hmean hvar (a n) j
      simp only [hrv, hs, Real.sq_sqrt hv0]
      simpa [div_self hvpos.ne'] using hen.div_const v
    have hLind := lindeberg_of_weighted (Ωr := fun n => Fin (m n) → β) (P := P) (k := m)
        (Y := fun n j x => g (x j)) (u := a) (s := fun _ => s)
        (Eventually.of_forall fun _ => hspos)
        (fun n j => hg.comp_measurePreserving (measurePreserving_eval _ j))
        (fun n j => hgm.comp (measurable_pi_apply j))
        (fun n j M => row_tail' ρ hgm j M) (tendsto_sqTail ρ hg hgm)
        (B := v / s ^ 2 + 1) (by
          have := (hen.div_const (s ^ 2)).eventually (gt_mem_nhds (lt_add_one (v / s ^ 2)))
          filter_upwards [this] with n hn
          rw [← Finset.sum_div]; exact hn.le)
        (fun δ hδ => by
          filter_upwards [hsmall (δ * s / (‖t‖ + 1)) (by positivity)] with n hn j
          calc |a n j| ≤ ‖u n j‖ * ‖t‖ := abs_real_inner_le_norm _ _
            _ ≤ δ * s / (‖t‖ + 1) * (‖t‖ + 1) := by
                gcongr
                · exact hn j
                · linarith
            _ = δ * s := by field_simp)
    have hLF := IndependentArrayCLT.tendstoInDistribution_sum_div (Ωr := fun n => Fin (m n) → β)
      (k := m) (X := fun n j x => a n j * g (x j)) (P := P) (s := fun _ => s)
      (Eventually.of_forall fun _ => hspos) (fun n => row_indep ρ hgm (a n))
      (fun n j => row_memLp ρ hg (a n) j) (fun n j => row_mean ρ hgm hmean (a n) j) hvarT hLind
    have hcfs := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hLF.tendsto) s
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hcfs
    have heq : ∀ n, charFun ((P n).map fun x => (∑ j, a n j * g (x j)) / s) s
        = charFun ((P n).map (Y n)) 1 := by
      intro n
      have hm1 : AEMeasurable (fun x : Fin (m n) → β => (∑ j, a n j * g (x j)) / s) (P n) :=
        ((hYm' n).div_const s).aemeasurable
      have hm2 : AEMeasurable (Y n) (P n) := (hYm' n).aemeasurable
      rw [charFun_apply_real, charFun_apply_real, integral_map hm1 (by fun_prop),
        integral_map hm2 (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hY]
      congr 1
      have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
      push_cast
      field_simp
    have hval : charFun (gaussianReal 0 1) s = cexp (-(↑v / 2)) := by
      rw [charFun_gaussianReal]
      congr 1
      have hs2 : (s : ℂ) ^ 2 = (v : ℂ) := by
        rw [← Complex.ofReal_pow, hs, Real.sq_sqrt hv0]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
        one_mul, hs2, zero_sub]
    rw [hval] at hcfs
    exact hcfs.congr heq

/-- **Vector multiplier CLT, uniform over arrays**, in the Lévy–Prokhorov metric. -/
theorem mult_uniform_vec (S : Matrix (Fin K) (Fin K) ℝ) (hS : S.PosSemidef) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (m : ℕ) (u : Fin m → Vec K),
      (∀ k l, |∑ j, u j k * u j l - S k l| ≤ δ) → (∀ j, ‖u j‖ ≤ δ) →
      levyProkhorovEDist (multLaw ρ g m u) (multivariateGaussian 0 S) < ENNReal.ofReal ε := by
  intro ε hε
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_lt, exists_prop] at hcon
  have hbad : ∀ n : ℕ, ∃ m, ∃ u : Fin m → Vec K, (∀ k l, |∑ j, u j k * u j l - S k l| ≤
      1 / (n + 1)) ∧ (∀ j, ‖u j‖ ≤ 1 / (n + 1)) ∧
      ENNReal.ofReal ε ≤ levyProkhorovEDist (multLaw ρ g m u) (multivariateGaussian 0 S) :=
    fun n => hcon (1 / (n + 1)) (by positivity)
  choose m u hu1 hu2 hu3 using hbad
  have h1n : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hconv := tendsto_multLaw ρ hg hgm hmean hvar S hS m u
    (fun k l => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact hu1 n k l) h1n))
    (fun δ hδ => by
      filter_upwards [h1n.eventually (gt_mem_nhds hδ)] with n hn j
      exact (hu2 n j).trans hn.le)
  -- convergence in distribution is convergence in the Lévy–Prokhorov metric
  have hLP := ((LevyProkhorov.probabilityMeasureHomeomorph (Ω := Vec K)).continuous.tendsto _).comp
    hconv
  rw [Metric.tendsto_nhds] at hLP
  obtain ⟨n, hn⟩ := (hLP ε hε).exists
  simp only [LevyProkhorov.dist_probabilityMeasure_def] at hn
  have hn' : levyProkhorovDist (multLaw ρ g (m n) (u n)) (multivariateGaussian 0 S) < ε := hn
  have := multLaw_isProb (g := g) ρ (m n) (u n)
  have hfin : levyProkhorovEDist (multLaw ρ g (m n) (u n)) (multivariateGaussian 0 S) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((levyProkhorovEDist_le_max_measure_univ _ _).trans (by simp [measure_univ]))
  have hlt : levyProkhorovEDist (multLaw ρ g (m n) (u n)) (multivariateGaussian 0 S)
      < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hn'
  exact absurd (hu3 n) (not_le.2 hlt)

end VectorBootstrapCLT
