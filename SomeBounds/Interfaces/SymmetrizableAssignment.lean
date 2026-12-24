import SomeBounds.Concentration.IndependentProcesses
import SomeBounds.Interfaces.CondSymmetrizable
import SomeBounds.Interfaces.Symmetrizable

/-!
# Symmetrizable assignment families

We use a finite family of binary assignments and enumerate the countable
test class by ℕ, allowing repetitions. The losses and the variance envelope use
increasing finite prefixes in the extended nonnegative reals. On the variance
side, finiteness of the envelope controls the supremum almost surely.

The proof for independent rows uses the signed estimate from
`SomeBounds.Concentration.IndependentProcesses` and then drops the positive-part signs
in the variance envelope. The comparison in the definition only tests the
positive part and the absolute value.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace SomeBounds.IndependentProcesses
variable {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Under any joint law, a finite square envelope gives a bounded family
almost surely and an L² supremum. Finite-prefix variances converge to its
variance. This rules out both conventions for an infinite real supremum
or variance in clause (iii) of the assignment comparison. -/
theorem variance_envelope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ψ : ι → ℕ → Fin n → Ω → ℝ)
    (hm : ∀ k j i, Measurable (ψ k j i)) (hi : ∀ k j i, Integrable (ψ k j i) μ)
    (c : ι → ℕ → Fin n → ℝ) {v : ℝ} (hv : 0 < v)
    (hQv : (∫⁻ x, ⨆ m : ℕ, ENNReal.ofReal (v * ⨆ q : ι × Fin (m + 1),
        Pn fun i => (ψ q.1 q.2 i x - c q.1 q.2 i)^2) ∂μ) ≠ ⊤) :
    let a : ι × ℕ → Ω → ℝ := fun p x =>
      Pn fun i => ψ p.1 p.2 i x - ∫ z, ψ p.1 p.2 i z ∂μ
    let Fm : ℕ → Ω → ℝ := fun m x => ⨆ q : ι × Fin (m + 1), a (q.1, q.2) x
    let Finf : Ω → ℝ := fun x => ⨆ p, a p x
    (∀ᵐ x ∂μ, BddAbove (Set.range fun p => a p x)) ∧ MemLp Finf 2 μ ∧
      Tendsto (fun m => variance (Fm m) μ) atTop (𝓝 (variance Finf μ)) := by
  classical
  intro a Fm Finf
  have ham (p : ι × ℕ) : Measurable (a p) :=
    (Finset.measurable_sum _ fun i _ => (hm p.1 p.2 i).sub measurable_const).div_const _
  have hFmm (m : ℕ) : Measurable (Fm m) := Measurable.iSup fun q => ham _
  have hFinfm : Measurable Finf := Measurable.iSup fun p => ham p
  let Sm : ℕ → Ω → ℝ := fun m x => ⨆ q : ι × Fin (m + 1),
    Pn fun i => (ψ q.1 q.2 i x - c q.1 q.2 i)^2
  let Sinf : Ω → ℝ≥0∞ := fun x => ⨆ m, ENNReal.ofReal (Sm m x)
  have hSmm (m : ℕ) : Measurable (Sm m) := measurable_supPn fun q i =>
    ((hm q.1 q.2 i).sub measurable_const).pow_const 2
  have hSinfm : Measurable Sinf := Measurable.iSup fun m => ENNReal.measurable_ofReal.comp (hSmm m)
  have hQ : ∫⁻ x, Sinf x ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := v⁻¹)) hQv) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => iSup_le fun m => ?_
    calc
      ENNReal.ofReal (Sm m x) = ENNReal.ofReal v⁻¹ * ENNReal.ofReal (v * Sm m x) := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hv.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_iSup (fun t => ENNReal.ofReal (v * Sm t x)) m) (by positivity)
  have hfin : ∀ᵐ x ∂μ, Sinf x < ⊤ := ae_lt_top' hSinfm.aemeasurable hQ
  let sx : Ω → ℝ := fun x => (Sinf x).toReal
  have hs_int : Integrable sx μ := integrable_toReal_of_lintegral_ne_top hSinfm.aemeasurable hQ
  set q : ℝ := ∫ x, sx x ∂μ with hq
  -- Pₙ Ψ_p² ≤ S on the good set
  let g : ι × ℕ → Ω → ℝ := fun p x => Pn fun i => ψ p.1 p.2 i x - c p.1 p.2 i
  have hsq_le (x : Ω) (hx : Sinf x < ⊤) (p : ι × ℕ) :
      (Pn fun i => (ψ p.1 p.2 i x - c p.1 p.2 i) ^ 2) ≤ sx x := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hx.ne]
    refine le_trans ?_ (le_iSup (fun m => ENNReal.ofReal (Sm m x)) p.2)
    exact ENNReal.ofReal_le_ofReal (le_ciSup (f := fun r : ι × Fin (p.2 + 1) =>
      Pn fun i => (ψ r.1 r.2 i x - c r.1 r.2 i) ^ 2) (Set.finite_range _).bddAbove
        (p.1, Fin.last p.2))
  have hg_sq (x : Ω) (hx : Sinf x < ⊤) (p : ι × ℕ) : (g p x) ^ 2 ≤ sx x :=
    (Pn_sq_le _).trans (hsq_le x hx p)
  -- |PΨ_p| ≤ Q^{1/2}
  have hgL (p : ι × ℕ) : MemLp (g p) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (show Measurable (g p) from
      (Finset.measurable_sum _ fun i _ =>
        (hm p.1 p.2 i).sub measurable_const).div_const _).aestronglyMeasurable).2
    simp only [Real.norm_eq_abs, sq_abs]
    exact hs_int.mono' (((Finset.measurable_sum _ fun i _ =>
      (hm p.1 p.2 i).sub measurable_const).div_const _).pow_const 2).aestronglyMeasurable
      (hfin.mono fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hg_sq x hx p)
  let PΨ : ι × ℕ → ℝ := fun p => Pn fun i => (∫ z, ψ p.1 p.2 i z ∂μ) - c p.1 p.2 i
  have hPΨ (p : ι × ℕ) : ∫ x, g p x ∂μ = PΨ p := by
    simp only [g, PΨ, Pn]
    rw [integral_div, integral_finsetSum (f := fun i (x : Ω) => ψ p.1 p.2 i x - c p.1 p.2 i)
      Finset.univ fun i _ => (hi p.1 p.2 i).sub (integrable_const _)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub (hi p.1 p.2 i) (integrable_const _)]
    simp
  have hPΨ_le (p : ι × ℕ) : |PΨ p| ≤ Real.sqrt q := by
    refine Real.abs_le_sqrt ?_
    rw [← hPΨ p]
    have hv := variance_nonneg (g p) μ
    rw [variance_eq_sub (hgL p)] at hv
    have hmono : ∫ x, (g p ^ 2) x ∂μ ≤ q :=
      integral_mono_ae ((hgL p).integrable_sq) hs_int (hfin.mono fun x hx => hg_sq x hx p)
    linarith
  -- the envelope (sup_h Pₙ Ψ_h²)^{1/2} + Q^{1/2}
  let env : Ω → ℝ := fun x => Real.sqrt (sx x) + Real.sqrt q
  have ha_eq (p : ι × ℕ) (x : Ω) : a p x = g p x - PΨ p := by
    simp only [a, g, PΨ, Pn]; rw [← sub_div, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have ha_le (x : Ω) (hx : Sinf x < ⊤) (p : ι × ℕ) : |a p x| ≤ env x := by
    rw [ha_eq]
    exact (abs_sub _ _).trans (add_le_add (Real.abs_le_sqrt (hg_sq x hx p)) (hPΨ_le p))
  have hbFm (m : ℕ) : ∀ᵐ x ∂μ, ‖Fm m x‖ ≤ env x := hfin.mono fun x hx => by
    obtain ⟨r, hr⟩ := exists_eq_ciSup_of_finite (f := fun r : ι × Fin (m + 1) => a (r.1, r.2) x)
    rw [Real.norm_eq_abs]
    show |⨆ r : ι × Fin (m + 1), a (r.1, r.2) x| ≤ env x
    rw [← hr]; exact ha_le x hx _
  have hgood : ∀ᵐ x ∂μ, ‖Finf x‖ ≤ env x ∧ Tendsto (fun m => Fm m x) atTop (𝓝 (Finf x)) :=
    hfin.mono fun x hx => by
      have hb : BddAbove (Set.range fun p => a p x) :=
        ⟨env x, Set.forall_mem_range.2 fun p => (le_abs_self _).trans (ha_le x hx p)⟩
      refine ⟨?_, prefix_tendsto_prod (fun p => a p x) hb⟩
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have := ha_le x hx (Classical.arbitrary _)
        have h2 := le_ciSup hb (Classical.arbitrary (ι × ℕ))
        linarith [neg_abs_le (a (Classical.arbitrary (ι × ℕ)) x)]
      · exact ciSup_le fun p => (le_abs_self _).trans (ha_le x hx p)
  have hsqrtL : MemLp (fun x => Real.sqrt (sx x)) 2 μ := by
    have hmeas : Measurable fun x => Real.sqrt (sx x) :=
      Real.continuous_sqrt.measurable.comp (ENNReal.measurable_toReal.comp hSinfm)
    refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 ?_
    refine hs_int.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  have hE : MemLp env 2 μ := hsqrtL.add (memLp_const _)
  have henv0 (x : Ω) : 0 ≤ env x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- dominated convergence for the first two moments
  have h1 : Tendsto (fun m => ∫ x, Fm m x ∂μ) atTop (𝓝 (∫ x, Finf x ∂μ)) :=
    tendsto_integral_of_dominated_convergence env (fun m => (hFmm m).aestronglyMeasurable)
      (hE.integrable one_le_two) hbFm (hgood.mono fun x hx => hx.2)
  have h2 : Tendsto (fun m => ∫ x, Fm m x ^ 2 ∂μ) atTop (𝓝 (∫ x, Finf x ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => env x ^ 2)
      (fun m => ((hFmm m).pow_const 2).aestronglyMeasurable) hE.integrable_sq
      (fun m => (hbFm m).mono fun x hx => ?_) (hgood.mono fun x hx => hx.2.pow 2)
    rw [Real.norm_eq_abs] at hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hFmL (m : ℕ) : MemLp (Fm m) 2 μ :=
    hE.of_le (hFmm m).aestronglyMeasurable ((hbFm m).mono fun x hx => by
      rwa [Real.norm_of_nonneg (henv0 x)])
  have hFinfL : MemLp Finf 2 μ :=
    hE.of_le hFinfm.aestronglyMeasurable (hgood.mono fun x hx => by
      rw [Real.norm_of_nonneg (henv0 x)]; exact hx.1)
  have hvar : Tendsto (fun m => variance (Fm m) μ) atTop (𝓝 (variance Finf μ)) := by
    have e1 (m : ℕ) : variance (Fm m) μ = (∫ x, Fm m x ^ 2 ∂μ) - (∫ x, Fm m x ∂μ) ^ 2 := by
      rw [variance_eq_sub (hFmL m)]; rfl
    have e2 : variance Finf μ = (∫ x, Finf x ^ 2 ∂μ) - (∫ x, Finf x ∂μ) ^ 2 := by
      rw [variance_eq_sub hFinfL]; rfl
    simp only [e1, e2]
    exact h2.sub (h1.pow 2)
  exact ⟨hfin.mono fun x hx => ⟨env x, Set.forall_mem_range.2 fun p =>
    (le_abs_self _).trans (ha_le x hx p)⟩, hFinfL, hvar⟩

end SomeBounds.IndependentProcesses

namespace SomeBounds.IndependentProcesses
variable {n : ℕ}

section Assembly

variable {Ω 𝒲 K : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [Fintype K] [Nonempty K]

/-- `ψ_{i,k,g}(W_i, D_i^(k))` as a function of the unit tuple `U_i = (W_i, {D_i^(k)}_k)`. -/
def unitFn (ψ : Fin n → K → ℕ → 𝒲 → Bool → ℝ) (k : K) (g : ℕ) (i : Fin n)
    (u : 𝒲 × (K → Bool)) : ℝ :=
  ψ i k g u.1 (u.2 k)

/-- Auxiliary stronger signed estimate used in the independent proof. -/
private def SignedFamily (Pr : Measure Ω) (W : Fin n → Ω → 𝒲) (D Dref : K → Fin n → Ω → Bool)
    (cS cV : ℝ) : Prop :=
  0 < cS ∧ 0 < cV ∧
  -- (i) independent reference
  (iIndepFun (fun i ω => (W i ω, fun k => Dref k i ω)) Pr ∧
    ∀ i k, Pr.map (fun ω => (W i ω, Dref k i ω)) = Pr.map (fun ω => (W i ω, D k i ω))) ∧
  ∀ (ψ : Fin n → K → ℕ → 𝒲 → Bool → ℝ) (c : Fin n → K → ℕ → ℝ),
    (∀ i k g, Measurable fun p : 𝒲 × Bool => ψ i k g p.1 p.2) →
    (∀ i k g, Integrable (fun ω => ψ i k g (W i ω) (D k i ω)) Pr) →
    -- (ii) symmetrization, one-sided
    (∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → Monotone φ → (∀ x, 0 ≤ φ x) →
      ∫⁻ ω, (⨆ m : ℕ, ENNReal.ofReal (φ (⨆ q : K × Fin (m + 1),
          Pn fun i => ψ i q.1 q.2 (W i ω) (D q.1 i ω) -
            ∫ ω', ψ i q.1 q.2 (W i ω') (D q.1 i ω') ∂Pr))) ∂Pr ≤
        (∑ b : Fin n → Bool, ∫⁻ ω, ⨆ m : ℕ, ENNReal.ofReal (φ (2 * cS * ⨆ q : K × Fin (m + 1),
          Pn fun i => sgn (b i) * (ψ i q.1 q.2 (W i ω) (Dref q.1 i ω) - c i q.1 q.2))) ∂Pr) /
            2 ^ n) ∧
    -- (ii) symmetrization, absolute values
    (∀ φ : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) φ → MonotoneOn φ (Set.Ici 0) → (∀ x, 0 ≤ x → 0 ≤ φ x) →
      ∫⁻ ω, (⨆ m : ℕ, ENNReal.ofReal (φ (⨆ q : K × Fin (m + 1),
          |Pn fun i => ψ i q.1 q.2 (W i ω) (D q.1 i ω) -
            ∫ ω', ψ i q.1 q.2 (W i ω') (D q.1 i ω') ∂Pr|))) ∂Pr ≤
        (∑ b : Fin n → Bool, ∫⁻ ω, ⨆ m : ℕ, ENNReal.ofReal (φ (2 * cS * ⨆ q : K × Fin (m + 1),
          |Pn fun i => sgn (b i) * (ψ i q.1 q.2 (W i ω) (Dref q.1 i ω) - c i q.1 q.2)|)) ∂Pr) /
            2 ^ n) ∧
    -- (iii) Efron–Stein-type bound
    ENNReal.ofReal (variance (fun ω => ⨆ p : K × ℕ,
        Pn fun i => ψ i p.1 p.2 (W i ω) (D p.1 i ω) -
          ∫ ω', ψ i p.1 p.2 (W i ω') (D p.1 i ω') ∂Pr) Pr) ≤
      (∑ b : Fin n → Bool, ∫⁻ ω, ⨆ m : ℕ, ENNReal.ofReal (cV / n * ⨆ q : K × Fin (m + 1),
        Pn fun i => (max (sgn (b i) * (ψ i q.1 q.2 (W i ω) (D q.1 i ω) - c i q.1 q.2)) 0) ^ 2)
          ∂Pr) / 2 ^ n


private theorem signed_independent (Pr : Measure Ω) [IsProbabilityMeasure Pr] (W : Fin n → Ω → 𝒲)
    (D : K → Fin n → Ω → Bool) (hW : ∀ i, Measurable (W i)) (hD : ∀ k i, Measurable (D k i))
    (hind : iIndepFun (fun i ω => (W i ω, fun k => D k i ω)) Pr) :
    SignedFamily Pr W D D 1 4 := by
  unfold SignedFamily
  refine ⟨by norm_num, by norm_num, ?_⟩
  refine ⟨⟨hind, fun i k => rfl⟩, fun ψ c hψ hint => ?_⟩
  let U : Fin n → Ω → 𝒲 × (K → Bool) := fun i ω => (W i ω, fun k => D k i ω)
  have hU (i : Fin n) : Measurable (U i) :=
    (hW i).prodMk (measurable_pi_iff.mpr fun k => hD k i)
  let Uv : Ω → Fin n → 𝒲 × (K → Bool) := fun ω i => U i ω
  have hUv : Measurable Uv := measurable_pi_iff.mpr hU
  let P : Fin n → Measure (𝒲 × (K → Bool)) := fun i => Pr.map (U i)
  have hPp : ∀ i, IsProbabilityMeasure (P i) := fun i => (Measure.isProbabilityMeasure_map_iff (hU i).aemeasurable).2 inferInstance
  have hmap : Pr.map Uv = Measure.pi P := hind.map_fun_eq_pi_map fun i => (hU i).aemeasurable
  have tr (f : (Fin n → 𝒲 × (K → Bool)) → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ ω, f (Uv ω) ∂Pr = ∫⁻ x, f x ∂Measure.pi P := by
    rw [← hmap, lintegral_map hf hUv]
  let Ψ : K → ℕ → Fin n → 𝒲 × (K → Bool) → ℝ := unitFn ψ
  have hΨm (k : K) (g : ℕ) (i : Fin n) : Measurable (Ψ k g i) :=
    (hψ i k g).comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hΨi (k : K) (g : ℕ) (i : Fin n) : Integrable (Ψ k g i) (P i) :=
    (integrable_map_measure (hΨm k g i).aestronglyMeasurable (hU i).aemeasurable).2 (hint i k g)
  have hI (i : Fin n) (k : K) (g : ℕ) :
      ∫ ω', ψ i k g (W i ω') (D k i ω') ∂Pr = ∫ z, Ψ k g i z ∂P i :=
    (integral_map (hU i).aemeasurable (hΨm k g i).aestronglyMeasurable).symm
  have hpt (ω : Ω) (i : Fin n) (k : K) (g : ℕ) : ψ i k g (W i ω) (D k i ω) = Ψ k g i (Uv ω i) :=
    rfl
  simp only [hI]
  simp only [mul_one, hpt]
  clear_value Ψ P Uv U
  have hxm (k : K) (g : ℕ) (i : Fin n) :
      Measurable fun x : Fin n → 𝒲 × (K → Bool) => Ψ k g i (x i) :=
    (hΨm k g i).comp (measurable_pi_apply i)
  refine ⟨fun φ hφc hφm hφ0 => ?_, fun φ hφc hφm hφ0 => ?_, ?_⟩
  · -- (ii) one-sided
    have hφmeas : Measurable φ := (continuousOn_univ.mp (hφc.continuousOn isOpen_univ)).measurable
    let G : (Fin n → 𝒲 × (K → Bool)) → ℝ≥0∞ := fun x => ⨆ m : ℕ, ENNReal.ofReal
      (φ (⨆ q : K × Fin (m + 1), Pn fun i => Ψ q.1 q.2 i (x i) - ∫ z, Ψ q.1 q.2 i z ∂P i))
    let H : (Fin n → Bool) → (Fin n → 𝒲 × (K → Bool)) → ℝ≥0∞ := fun b x => ⨆ m : ℕ,
      ENNReal.ofReal (φ (2 * ⨆ q : K × Fin (m + 1),
        Pn fun i => sgn (b i) * (Ψ q.1 q.2 i (x i) - c i q.1 q.2)))
    have hG : Measurable G := by
      refine Measurable.iSup fun m => ?_
      refine ENNReal.measurable_ofReal.comp (hφmeas.comp ?_)
      have h1 : ∀ (q : K × Fin (m + 1)) (i : Fin n), Measurable fun x : Fin n → 𝒲 × (K → Bool) =>
          Ψ q.1 q.2 i (x i) - ∫ z, Ψ q.1 q.2 i z ∂P i := fun q i => (hxm q.1 q.2 i).sub measurable_const
      exact measurable_supPn h1
    have hH (b : Fin n → Bool) : Measurable (H b) := by
      refine Measurable.iSup fun m => ?_
      refine ENNReal.measurable_ofReal.comp (hφmeas.comp ?_)
      have h1 : ∀ (q : K × Fin (m + 1)) (i : Fin n), Measurable fun x : Fin n → 𝒲 × (K → Bool) =>
          sgn (b i) * (Ψ q.1 q.2 i (x i) - c i q.1 q.2) :=
        fun q i => measurable_const.mul ((hxm q.1 q.2 i).sub measurable_const)
      exact (measurable_supPn h1).const_mul 2
    calc _ = ∫⁻ x, G x ∂Measure.pi P := tr G hG
      _ ≤ (∑ b : Fin n → Bool, ∫⁻ x, H b x ∂Measure.pi P) / 2 ^ n :=
          ghost_convex_countable_prod (ι := K) P Ψ hΨm hΨi (fun k g i => c i k g) φ hφc hφm hφ0
      _ = _ := by
          congr 1
          exact Finset.sum_congr rfl fun b _ => (tr (H b) (hH b)).symm
  · -- (ii) absolute values
    obtain ⟨hφt, -⟩ := extend_convex φ hφc hφm
    have hφmeas : Measurable fun t => φ (max t 0) :=
      (continuousOn_univ.mp (hφt.continuousOn isOpen_univ)).measurable
    let G : (Fin n → 𝒲 × (K → Bool)) → ℝ≥0∞ := fun x => ⨆ m : ℕ, ENNReal.ofReal
      (φ (⨆ q : K × Fin (m + 1), |Pn fun i => Ψ q.1 q.2 i (x i) - ∫ z, Ψ q.1 q.2 i z ∂P i|))
    let H : (Fin n → Bool) → (Fin n → 𝒲 × (K → Bool)) → ℝ≥0∞ := fun b x => ⨆ m : ℕ,
      ENNReal.ofReal (φ (2 * ⨆ q : K × Fin (m + 1),
        |Pn fun i => sgn (b i) * (Ψ q.1 q.2 i (x i) - c i q.1 q.2)|))
    have hG : Measurable G := by
      have e : G = fun x => ⨆ m : ℕ, ENNReal.ofReal ((fun t => φ (max t 0))
          (⨆ q : K × Fin (m + 1), |Pn fun i => Ψ q.1 q.2 i (x i) - ∫ z, Ψ q.1 q.2 i z ∂P i|)) := by
        funext x; simp only [G, max_iSup_abs]
      rw [e]
      refine Measurable.iSup fun m => ?_
      refine ENNReal.measurable_ofReal.comp (hφmeas.comp ?_)
      have h1 : ∀ (q : K × Fin (m + 1)), Measurable fun x : Fin n → 𝒲 × (K → Bool) =>
          |Pn fun i => Ψ q.1 q.2 i (x i) - ∫ z, Ψ q.1 q.2 i z ∂P i| := fun q =>
        ((Finset.measurable_sum _ fun i _ => (hxm q.1 q.2 i).sub measurable_const).div_const _).abs
      exact Measurable.iSup h1
    have hH (b : Fin n → Bool) : Measurable (H b) := by
      have e : H b = fun x => ⨆ m : ℕ, ENNReal.ofReal ((fun t => φ (max t 0))
          (2 * ⨆ q : K × Fin (m + 1),
            |Pn fun i => sgn (b i) * (Ψ q.1 q.2 i (x i) - c i q.1 q.2)|)) := by
        funext x; simp only [H, max_two_iSup_abs]
      rw [e]
      refine Measurable.iSup fun m => ?_
      refine ENNReal.measurable_ofReal.comp (hφmeas.comp ?_)
      have h1 : ∀ (q : K × Fin (m + 1)), Measurable fun x : Fin n → 𝒲 × (K → Bool) =>
          |Pn fun i => sgn (b i) * (Ψ q.1 q.2 i (x i) - c i q.1 q.2)| := fun q =>
        ((Finset.measurable_sum _ fun i _ =>
          measurable_const.mul ((hxm q.1 q.2 i).sub measurable_const)).div_const _).abs
      exact (Measurable.iSup h1).const_mul 2
    calc _ = ∫⁻ x, G x ∂Measure.pi P := tr G hG
      _ ≤ (∑ b : Fin n → Bool, ∫⁻ x, H b x ∂Measure.pi P) / 2 ^ n :=
          ghost_convex_abs_countable_prod (ι := K) P Ψ hΨm hΨi (fun k g i => c i k g)
            φ hφc hφm hφ0
      _ = _ := by
          congr 1
          exact Finset.sum_congr rfl fun b _ => (tr (H b) (hH b)).symm
  · -- (iii)
    let Finf : (Fin n → 𝒲 × (K → Bool)) → ℝ := fun x => ⨆ p : K × ℕ,
      Pn fun i => Ψ p.1 p.2 i (x i) - ∫ z, Ψ p.1 p.2 i z ∂P i
    have hFinf : Measurable Finf := by
      have h1 : ∀ (p : K × ℕ), Measurable fun x : Fin n → 𝒲 × (K → Bool) =>
          Pn fun i => Ψ p.1 p.2 i (x i) - ∫ z, Ψ p.1 p.2 i z ∂P i := fun p =>
        (Finset.measurable_sum _ fun i _ => (hxm p.1 p.2 i).sub measurable_const).div_const _
      exact Measurable.iSup h1
    let H : (Fin n → Bool) → (Fin n → 𝒲 × (K → Bool)) → ℝ≥0∞ := fun b x => ⨆ m : ℕ,
      ENNReal.ofReal (4 / n * ⨆ q : K × Fin (m + 1),
        Pn fun i => (max (sgn (b i) * (Ψ q.1 q.2 i (x i) - c i q.1 q.2)) 0) ^ 2)
    have hH (b : Fin n → Bool) : Measurable (H b) := by
      refine Measurable.iSup fun m => ?_
      refine ENNReal.measurable_ofReal.comp ?_
      have h1 : ∀ (q : K × Fin (m + 1)) (i : Fin n), Measurable fun x : Fin n → 𝒲 × (K → Bool) =>
          (max (sgn (b i) * (Ψ q.1 q.2 i (x i) - c i q.1 q.2)) 0) ^ 2 := fun q i =>
        ((measurable_const.mul ((hxm q.1 q.2 i).sub measurable_const)).max
          measurable_const).pow_const 2
      exact (measurable_supPn h1).const_mul _
    have hv : variance (Finf ∘ Uv) Pr = variance Finf (Measure.pi P) := by
      rw [← variance_map hFinf.aemeasurable hUv.aemeasurable, hmap]
    calc _ = ENNReal.ofReal (variance Finf (Measure.pi P)) := by rw [← hv]; rfl
      _ ≤ (∑ b : Fin n → Bool, ∫⁻ x, H b x ∂Measure.pi P) / 2 ^ n :=
          efron_stein_countable (ι := K) P Ψ hΨm (fun k g i => c i k g)
      _ = _ := by
          congr 1
          exact Finset.sum_congr rfl fun b _ => (tr (H b) (hH b)).symm



end Assembly
end SomeBounds.IndependentProcesses

namespace SomeBounds.Symmetrizable
open IndependentProcesses
variable {Ω 𝒲 K : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [Fintype K] [Nonempty K] {n : ℕ}

/-- Reference rows are independent jointly over assignments. Marginal laws are
matched for each assignment separately. Each centering is deterministic.
For positive sample size, apply `IndependentProcesses.variance_envelope`
to the observed tests with `v = cV / n`. Whenever the right side of (iii)
is finite, the centered averages are bounded above almost surely and their
supremum is square integrable, under any joint law. For n = 0 all averages
are zero. -/
def AssignmentFamily (Pr : Measure Ω) (W : Fin n → Ω → 𝒲) (D Dref : K → Fin n → Ω → Bool)
    (cS cV : ℝ) : Prop :=
  0 < cS ∧ 0 < cV ∧
  (∀ i, Measurable (W i)) ∧ (∀ k i, Measurable (D k i)) ∧
  (∀ k i, Measurable (Dref k i)) ∧
  -- (i) independent reference
  (iIndepFun (fun i ω => (W i ω, fun k => Dref k i ω)) Pr ∧
    ∀ i k, Pr.map (fun ω => (W i ω, Dref k i ω)) = Pr.map (fun ω => (W i ω, D k i ω))) ∧
  ∀ (ψ : Fin n → K → ℕ → 𝒲 → Bool → ℝ) (c : Fin n → K → ℕ → ℝ),
    (∀ i k g, Measurable fun p : 𝒲 × Bool => ψ i k g p.1 p.2) →
    (∀ i k g, Integrable (fun ω => ψ i k g (W i ω) (D k i ω)) Pr) →
    -- (ii) symmetrization, one-sided
    (∀ φ : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) φ → MonotoneOn φ (Set.Ici 0) → (∀ x, 0 ≤ x → 0 ≤ φ x) →
      ∫⁻ ω, (⨆ m : ℕ, ENNReal.ofReal (φ (max (⨆ q : K × Fin (m + 1),
          Pn fun i => ψ i q.1 q.2 (W i ω) (D q.1 i ω) -
            ∫ ω', ψ i q.1 q.2 (W i ω') (D q.1 i ω') ∂Pr) 0))) ∂Pr ≤
        (∑ b : Fin n → Bool, ∫⁻ ω, ⨆ m : ℕ, ENNReal.ofReal (φ (2 * cS * max (⨆ q : K × Fin (m + 1),
          Pn fun i => sgn (b i) * (ψ i q.1 q.2 (W i ω) (Dref q.1 i ω) - c i q.1 q.2)) 0)) ∂Pr) /
            2 ^ n) ∧
    -- (ii) symmetrization, absolute values
    (∀ φ : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) φ → MonotoneOn φ (Set.Ici 0) → (∀ x, 0 ≤ x → 0 ≤ φ x) →
      ∫⁻ ω, (⨆ m : ℕ, ENNReal.ofReal (φ (⨆ q : K × Fin (m + 1),
          |Pn fun i => ψ i q.1 q.2 (W i ω) (D q.1 i ω) -
            ∫ ω', ψ i q.1 q.2 (W i ω') (D q.1 i ω') ∂Pr|))) ∂Pr ≤
        (∑ b : Fin n → Bool, ∫⁻ ω, ⨆ m : ℕ, ENNReal.ofReal (φ (2 * cS * ⨆ q : K × Fin (m + 1),
          |Pn fun i => sgn (b i) * (ψ i q.1 q.2 (W i ω) (Dref q.1 i ω) - c i q.1 q.2)|)) ∂Pr) /
            2 ^ n) ∧
    -- (iii) Efron–Stein-type bound
    evariance (fun ω => ⨆ p : K × ℕ,
        Pn fun i => ψ i p.1 p.2 (W i ω) (D p.1 i ω) -
          ∫ ω', ψ i p.1 p.2 (W i ω') (D p.1 i ω') ∂Pr) Pr ≤
      ∫⁻ ω, ⨆ m : ℕ, ENNReal.ofReal (cV / n * ⨆ q : K × Fin (m + 1),
        Pn fun i => (ψ i q.1 q.2 (W i ω) (D q.1 i ω) - c i q.1 q.2) ^ 2) ∂Pr

private theorem signed_sq_le (b : Bool) (x : ℝ) : (max (sgn b * x) 0)^2 ≤ x^2 := by
  rcases le_total (sgn b * x) 0 with h|h
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
  rw [max_eq_left h]
  cases b <;> simp [sgn]

private theorem avg_sign_bound {V : Type*} [MeasurableSpace V] {μ : Measure V}
    {L : (Fin n → Bool) → V → ℝ≥0∞} {H : V → ℝ≥0∞} (h : ∀ b x, L b x ≤ H x) :
    (∑ b, ∫⁻ x, L b x ∂μ) / 2 ^ n ≤ ∫⁻ x, H x ∂μ := by
  calc
    _ ≤ (∑ _b : Fin n → Bool, ∫⁻ x, H x ∂μ) / 2 ^ n :=
      ENNReal.div_le_div_right (sum_le_sum fun b _ => lintegral_mono (h b)) _
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_comm, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel, mul_one] <;> simp

/-- Independent assignment with constants (1,4), including both countable loss bounds. -/
theorem independent_assignment (Pr : Measure Ω) [IsProbabilityMeasure Pr] (W : Fin n → Ω → 𝒲)
    (D : K → Fin n → Ω → Bool) (hW : ∀ i, Measurable (W i)) (hD : ∀ k i, Measurable (D k i))
    (hind : iIndepFun (fun i ω => (W i ω, fun k => D k i ω)) Pr) :
    AssignmentFamily Pr W D D 1 4 := by
  obtain ⟨h1,h4,href,h⟩ := signed_independent Pr W D hW hD hind
  refine ⟨h1,h4,hW,hD,hD,href,fun ψ c hm hi => ?_⟩
  obtain ⟨hs,ha,hv⟩ := h ψ c hm hi
  refine ⟨?_,ha,?_⟩
  · intro φ hc hmono hpos
    obtain ⟨hc',hm'⟩ := extend_convex φ hc hmono
    have key := hs (fun x => φ (max x 0)) hc' hm' (fun _ => hpos _ (le_max_right _ _))
    have e (x : ℝ) : max (2 * 1 * x) 0 = 2 * 1 * max x 0 := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2 * 1), mul_zero]
    simpa only [e] using key
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Pn, evariance]
    by_cases hf : (∫⁻ ω, ⨆ m : ℕ, ENNReal.ofReal (4 / n * ⨆ q : K × Fin (m + 1),
        Pn fun i => (ψ i q.1 q.2 (W i ω) (D q.1 i ω) - c i q.1 q.2) ^ 2) ∂Pr) = ⊤
    · rw [hf]; exact le_top
    have bound := variance_envelope (ι := K) Pr
      (fun k j i ω => ψ i k j (W i ω) (D k i ω))
      (fun k j i => (hm i k j).comp ((hW i).prodMk (hD k i)))
      (fun k j i => hi i k j) (fun k j i => c i k j)
      (show (0:ℝ) < 4 / n by positivity) hf
    rw [← ofReal_variance bound.2.1]
    refine hv.trans (avg_sign_bound fun b ω => ?_)
    refine iSup_mono fun m => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine ciSup_mono (Set.finite_range _).bddAbove fun q => ?_
    exact Pn_mono fun i => signed_sq_le (b i) _


/-- Centerings chosen before sampling. -/
def FixedCenters {V : Type*} (c : Fin n → V → ℝ) : Prop :=
  ∃ d : Fin n → ℝ, c = fun i _ => d i

/-- Independent rows with any independent reference of the same marginal laws.
The two arrays need not be independent of each other. -/
theorem symmetrizable_inid {V R : Type*} [MeasurableSpace V] [MeasurableSpace R]
    {μ : Measure V} [IsProbabilityMeasure μ] {U Y : Fin n → V → R}
    (hu : ∀ i, Measurable (U i)) (hy : ∀ i, Measurable (Y i))
    (iu : iIndepFun U μ) (iy : iIndepFun Y μ)
    (same : ∀ i, μ.map (Y i) = μ.map (U i)) :
    Symmetrizable μ U Y IsConvexMonotone FixedCenters 1 4 := by
  let P := fun i => μ.map (U i)
  have hp : ∀ i, IsProbabilityMeasure (P i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hu i).aemeasurable).2 inferInstance
  let u := fun ω i => U i ω
  let y := fun ω i => Y i ω
  have mu : Measurable u := measurable_pi_iff.mpr hu
  have my : Measurable y := measurable_pi_iff.mpr hy
  have uLaw : μ.map u = Measure.pi P := iu.map_fun_eq_pi_map fun i => (hu i).aemeasurable
  have yLaw : μ.map y = Measure.pi P := by
    have eq := iy.map_fun_eq_pi_map fun i => (hy i).aemeasurable
    simpa only [same, P] using eq
  have center {k : ℕ} (ψ : Fin k → Fin n → R → ℝ) (hm : ∀ j i, Measurable (ψ j i))
      (ω : V) (j : Fin k) :
      empAvg U (ψ j) ω - popAvg μ U (ψ j) =
        Pn fun i => ψ j i (u ω i) - ∫ z, ψ j i z ∂P i := by
    simp only [empAvg, popAvg, Pn, u, P, sum_sub_distrib, sub_div]
    congr 2
    exact sum_congr rfl fun i _ =>
      (integral_map (hu i).aemeasurable (hm j i).aestronglyMeasurable).symm
  refine ⟨by norm_num, by norm_num, fun d => ⟨d,rfl⟩, fun _ h => h, hu, hy, same, ?_, ?_⟩
  · intro k _ φ hφ ψ c hm hi hc _ _
    choose d hd using hc
    obtain ⟨hconv,hmono⟩ := extend_convex φ hφ.1 hφ.2.1
    let F := fun t => φ (max t 0)
    have mf : Measurable F := (continuousOn_univ.mp (hconv.continuousOn isOpen_univ)).measurable
    have key := ghost_convex_centered P ψ hm
      (fun j i => (integrable_map_measure (hm j i).aestronglyMeasurable
        (hu i).aemeasurable).2 (hi j i)) d F hconv hmono (fun _ => hφ.2.2 _ (le_max_right _ _))
    let G := fun x : Fin n → R => ENNReal.ofReal (F (⨆ j, Pn fun i =>
      ψ j i (x i) - ∫ z, ψ j i z ∂P i))
    have mg : Measurable G := ENNReal.measurable_ofReal.comp (mf.comp
      (measurable_supPn fun j i => ((hm j i).comp (measurable_pi_apply i)).sub measurable_const))
    simp only [center ψ hm]
    change (∫⁻ ω, G (u ω) ∂μ) ≤ _
    rw [← lintegral_map mg mu, uLaw]
    refine key.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    let H := fun x : Fin n → R =>
      ENNReal.ofReal (F (2 * ⨆ j, Pn fun i => sgn (b i) * (ψ j i (x i) - d j i)))
    have mh : Measurable H := ENNReal.measurable_ofReal.comp (mf.comp
      ((measurable_supPn fun j i => measurable_const.mul (((hm j i).comp
        (measurable_pi_apply i)).sub measurable_const)).const_mul _))
    have eq : (∫⁻ x, H x ∂Measure.pi P) = ∫⁻ ω, H (y ω) ∂μ := by
      rw [← yLaw, lintegral_map mh my]
    have fac (x : ℝ) : max (2 * x) 0 = 2 * max x 0 := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), mul_zero]
    refine eq.trans ?_
    simp only [H, y, F, fac, signedEmpAvg, Pn, hd, mul_one, sgn, UnequalRowSymmetrization.sgn]
  · intro k _ ψ c hm hL hc _ _
    choose d hd using hc
    have hψ j i : MemLp (ψ j i) 2 (P i) := (memLp_map_measure_iff
      (hm j i).aestronglyMeasurable (hu i).aemeasurable).mpr (hL j i)
    have key := efron_stein_family P ψ hm hψ d
    let G := fun x : Fin n → R => ⨆ j, Pn fun i => ψ j i (x i) - ∫ z, ψ j i z ∂P i
    let H := fun x : Fin n → R => ⨆ j, Pn fun i => (ψ j i (x i) - d j i)^2
    have mg : Measurable G := measurable_supPn fun j i =>
      ((hm j i).comp (measurable_pi_apply i)).sub measurable_const
    have h0 (x) : 0 ≤ H x := iSup_Pn_nonneg _ fun _ _ => sq_nonneg _
    have hint : Integrable H (Measure.pi P) := by
      refine IndependentProcesses.integrable_iSup fun j => ?_
      exact (integrable_finsetSum univ fun i _ =>
        (((hψ j i).sub (memLp_const (d j i))).comp_measurePreserving
          (measurePreserving_eval P i)).integrable_sq).div_const _
    have e : ENNReal.ofReal (variance G (Measure.pi P)) ≤
        ∫⁻ x, ENNReal.ofReal (4 / n * H x) ∂Measure.pi P := by
      refine key.trans (avg_sign_bound fun b x => ?_)
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine ciSup_mono (Set.finite_range _).bddAbove fun j => ?_
      exact Pn_mono fun i => signed_sq_le (b i) _
    have h4 : (0:ℝ) ≤ 4 / n := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (Eventually.of_forall
      fun x => mul_nonneg h4 (h0 x)), integral_const_mul] at e
    have e' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h4 (integral_nonneg h0))).mp e
    have tr : (∫ ω, H (u ω) ∂μ) = ∫ x, H x ∂Measure.pi P := by
      rw [← uLaw, integral_map mu.aemeasurable (by rw [uLaw]; exact hint.aestronglyMeasurable)]
    simp only [center ψ hm, hd]
    change variance (G ∘ u) μ ≤ 4 / (n:ℝ) * ∫ ω, H (u ω) ∂μ
    rwa [← variance_map mg.aemeasurable mu.aemeasurable, uLaw, tr]

/-! ### Independent and conditional instances

We factor the general and product-kernel proofs through the
same independent-row comparison.
-/

/-- Independent rows, against any reference with independent rows and the same laws. -/
theorem independent_rows {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {U V : Fin n → Ω → S} (hU : ∀ i, Measurable (U i))
    (hV : ∀ i, Measurable (V i)) (ind : iIndepFun U μ) (indV : iIndepFun V μ)
    (same : ∀ i, μ.map (V i) = μ.map (U i)) :
    Symmetrizable μ U V IsConvexMonotone FixedCenters 1 4 :=
  symmetrizable_inid hU hV ind indV same

/-- The identity reference works for independent uniform draws on (0, 1]. -/
theorem uniform_rows (n : ℕ) :
    Symmetrizable (Measure.pi fun _ : Fin n => (volume.restrict (Set.Ioc (0 : ℝ) 1)))
      (fun i x => x i) (fun i x => x i) IsConvexMonotone FixedCenters 1 4 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have ind := iIndepFun_pi (μ := fun _ : Fin n => (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (X := fun _ x => x) fun _ => aemeasurable_id
  exact independent_rows (fun i => measurable_pi_apply i) (fun i => measurable_pi_apply i) ind ind
    fun _ => rfl


section Conditional
variable {Ω R : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace R]
  {P : Measure Ω} {𝒢 : MeasurableSpace Ω} {h𝒢 : 𝒢 ≤ m₀} {n : ℕ}
  {U : Ω → Fin n → R} {κ : Ω → Measure (Fin n → R)}

private theorem independent_pullback {V : Type*} [MeasurableSpace V]
    {μ : Measure V} [IsProbabilityMeasure μ] {ν : Measure (Fin n → R)}
    (f : V → Fin n → R) (mf : Measurable f) (law : μ.map f = ν)
    (ind : iIndepFun (fun i (x : Fin n → R) => x i) ν) :
    iIndepFun (fun i v => f v i) μ := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((measurable_pi_apply i).comp mf).aemeasurable)).mpr
  have h := ind.map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)
  change ν.map id = _ at h
  rw [Measure.map_id] at h
  change μ.map f = Measure.pi (fun i => μ.map ((fun x : Fin n → R => x i) ∘ f))
  simp only [← Measure.map_map (measurable_pi_apply _) mf, law]
  exact h

/-- A fresh reference draw witnesses conditional symmetrization with constants
one and four for conditionally independent, possibly unequal, row laws.
Independence is assumed at every history. If it holds only for almost every
history, change the kernel on a null set first. -/
theorem StepKernel.condSymmetrizable_of_independent
    (h : StepKernel P 𝒢 h𝒢 U κ)
    (ind : ∀ ω, iIndepFun (fun i (x : Fin n → R) => x i) (κ ω)) :
    CondSymmetrizable P 𝒢 h𝒢 U (fun ω => (κ ω).prod (κ ω))
      IsConvexMonotone (fun _ => FixedCenters) 1 4 := by
  have prob : ∀ ω, IsProbabilityMeasure (κ ω) := h.prob
  have fst (ω) : ((κ ω).prod (κ ω)).map Prod.fst = κ ω := by simp
  have snd (ω) : ((κ ω).prod (κ ω)).map Prod.snd = κ ω := by simp
  refine ⟨fun _ => inferInstance, ?_, by simpa only [fst] using h, ?_⟩
  · intro B hB
    let K : @Kernel Ω (Fin n → R) 𝒢 _ :=
      ⟨κ, Measure.measurable_of_measurable_coe κ (fun _ hs => h.meas_apply hs)⟩
    have : IsMarkovKernel K := ⟨prob⟩
    have m := (K.prod K).measurable_coe hB
    simp only [Kernel.prod_apply] at m
    exact m
  · intro ω
    refine symmetrizable_inid
      (fun i => (measurable_pi_apply i).comp measurable_fst)
      (fun i => (measurable_pi_apply i).comp measurable_snd)
      (independent_pullback _ measurable_fst (fst ω) (ind ω))
      (independent_pullback _ measurable_snd (snd ω) (ind ω)) ?_
    intro i
    let f := fun x : Fin n → R => x i
    change ((κ ω).prod (κ ω)).map (f ∘ Prod.snd) = ((κ ω).prod (κ ω)).map (f ∘ Prod.fst)
    have mf : Measurable f := measurable_pi_apply i
    rw [← Measure.map_map mf measurable_snd, ← Measure.map_map mf measurable_fst, fst, snd]


/-- Separate draws given the past, with an independent copy of the wave as the reference. -/
theorem separate_draws {Ω S : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace S]
    {P : Measure Ω} {past : MeasurableSpace Ω} {le : past ≤ m₀} {n : ℕ} {U : Ω → Fin n → S}
    {p : Ω → Fin n → Measure S} [∀ ω i, IsProbabilityMeasure (p ω i)]
    (h : StepKernel P past le U fun ω => Measure.pi (p ω)) :
    CondSymmetrizable P past le U (fun ω => (Measure.pi (p ω)).prod (Measure.pi (p ω)))
      IsConvexMonotone (fun _ => FixedCenters) 1 4 := by
  apply h.condSymmetrizable_of_independent
  exact fun ω => iIndepFun_pi (μ := p ω) (X := fun _ x => x) fun _ => aemeasurable_id

end Conditional
end SomeBounds.Symmetrizable
