import SomeBounds.Inference.InferenceVariance
import SomeBounds.LimitTheorems.DesignCLT

/-! # Truncation laws of large numbers

Two weak laws for independent rows on product spaces, shaped for the shared
inference toolkit.

* `lln_avg_ui`: rows `Yₙⱼ(Zⱼ)` with `Zⱼ ~ Pₙⱼ` independent, uniformly integrable
  *on average over the rows* (the mixture condition), satisfy
  `n⁻¹ ∑ⱼ (Yₙⱼ(Zⱼ) − Pₙⱼ Yₙⱼ) → 0` in probability. The per-row uniform bound of
  `vanishes_of_truncation` is not needed.
* `lln_cond_ui` (below): the same conclusion conditionally on a design, for
  weighted noise rows.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Finset

namespace InferenceToolkit

variable {Z : Type*} [MeasurableSpace Z]

/-- Uniform integrability on average over the rows (under the mixture). -/
def AvgUI (P : (n : ℕ) → Fin n → Measure Z) (Y : (n : ℕ) → Fin n → Z → ℝ) : Prop :=
  ∀ ε > 0, ∃ M, ∀ n, (∑ j, ∫ x in {x | M < |Y n j x|}, |Y n j x| ∂P n j)/(n:ℝ) ≤ ε

theorem integral_pi_coord {n : ℕ} (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)]
    (j : Fin n) {f : Z → ℝ} (hf : AEStronglyMeasurable f (P j)) :
    ∫ ω, f (ω j) ∂Measure.pi P = ∫ x, f x ∂P j := by
  have h := (measurePreserving_eval P j).map_eq
  rw [← h, integral_map (measurable_pi_apply j).aemeasurable (by rwa [h])]

set_option maxHeartbeats 800000 in
/-- **Weak law under average uniform integrability.** -/
theorem lln_avg_ui (P : (n : ℕ) → Fin n → Measure Z) [∀ n j, IsProbabilityMeasure (P n j)]
    (Y : (n : ℕ) → Fin n → Z → ℝ) (hm : ∀ n j, Measurable (Y n j))
    (hi : ∀ n j, Integrable (Y n j) (P n j)) (ui : AvgUI P Y) :
    VanishesInProbability (fun n => Measure.pi (P n)) atTop
      (fun n ω => (∑ j, (Y n j (ω j) - ∫ x, Y n j x ∂P n j))/(n:ℝ)) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨M, hM⟩ := ui (η*ε/16) (by positivity)
  -- truncation
  let tr : (n : ℕ) → Fin n → Z → ℝ := fun n j x => if |Y n j x| ≤ M then Y n j x else 0
  let tl : (n : ℕ) → Fin n → Z → ℝ := fun n j x => if M < |Y n j x| then Y n j x else 0
  have hsplit : ∀ n j x, Y n j x = tr n j x + tl n j x := fun n j x => by
    by_cases h : |Y n j x| ≤ M
    · simp [tr, tl, h, not_lt.mpr h]
    · simp [tr, tl, h, lt_of_not_ge h]
  have trm : ∀ n j, Measurable (tr n j) := fun n j =>
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (hm n j)) measurable_const) (hm n j) measurable_const
  have tlm : ∀ n j, Measurable (tl n j) := fun n j =>
    Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm n j))) (hm n j) measurable_const
  have trb : ∀ n j x, |tr n j x| ≤ |M| := fun n j x => by
    simp only [tr]; split_ifs with h
    · exact h.trans (le_abs_self M)
    · simp
  have tri : ∀ n j, Integrable (tr n j) (P n j) := fun n j =>
    Integrable.of_bound (trm n j).aestronglyMeasurable |M| (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact trb n j x)
  have tli : ∀ n j, Integrable (tl n j) (P n j) := fun n j => by
    have : tl n j = fun x => Y n j x - tr n j x := funext fun x => by rw [hsplit n j x]; ring
    rw [this]; exact (hi n j).sub (tri n j)
  have tlabs : ∀ n j, ∫ x, |tl n j x| ∂P n j = ∫ x in {x | M < |Y n j x|}, |Y n j x| ∂P n j := by
    intro n j
    have hS : MeasurableSet {x | M < |Y n j x|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm n j))
    rw [← integral_indicator hS]
    congr 1; funext x
    simp only [tl, indicator, mem_ofPred_eq]; split_ifs <;> simp
  -- the truncated part is a Chebyshev weak law
  let Zt : (n : ℕ) → Fin n → (Fin n → Z) → ℝ := fun n j ω => tr n j (ω j)/(n:ℝ)
  have vt := vanishes_of_variance_sum (P := fun n => Measure.pi (P n)) (Z := Zt)
    (fun n => iIndepFun_pi (fun j => ((trm n j).div_const _).aemeasurable))
    (fun n j => by
      refine MemLp.of_bound (((trm n j).comp (measurable_pi_apply j)).div_const _).aestronglyMeasurable
        |M| (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp
      · exact (div_le_self (abs_nonneg _) (by exact_mod_cast hn)).trans (trb n j _))
    (by
      apply squeeze_zero (fun n : ℕ => Finset.sum_nonneg fun j _ => variance_nonneg _ _)
        (g := fun n : ℕ => M^2/(n:ℝ))
      · intro n
        rcases Nat.eq_zero_or_pos n with h0 | hn
        · subst h0; simp
        have np : (0:ℝ) < n := by exact_mod_cast hn
        calc (∑ j, variance (Zt n j) (Measure.pi (P n))) ≤ ∑ j : Fin n, M^2/(n:ℝ)^2 := by
              apply Finset.sum_le_sum; intro j _
              have hZm : Measurable (Zt n j) := ((trm n j).comp (measurable_pi_apply j)).div_const _
              refine (variance_le_expectation_sq hZm.aestronglyMeasurable).trans ?_
              have hb : ∀ ω, (Zt n j ω)^2 ≤ M^2/(n:ℝ)^2 := fun ω => by
                simp only [Zt, div_pow]
                apply div_le_div_of_nonneg_right _ (by positivity)
                rw [← sq_abs, ← sq_abs M]; exact pow_le_pow_left₀ (abs_nonneg _) (trb n j _) 2
              calc (∫ ω, (Zt n j ω)^2 ∂Measure.pi (P n)) ≤ ∫ _ : Fin n → Z, M^2/(n:ℝ)^2 ∂Measure.pi (P n) :=
                    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                      (integrable_const _) (Filter.Eventually.of_forall hb)
                _ = M^2/(n:ℝ)^2 := by simp
          _ = M^2/n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      · exact (tendsto_const_div_atTop_nhds_zero_nat (M^2)))
  have vt' := (vt (ε/2) (by positivity)).eventually (gt_mem_nhds (show (0:ℝ) < η/2 by positivity))
  filter_upwards [vt', eventually_gt_atTop 0] with n hn npos
  have np : (0:ℝ) < n := by exact_mod_cast npos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  set μ := Measure.pi (P n)
  let tail : (Fin n → Z) → ℝ := fun ω => (∑ j, (tl n j (ω j) - ∫ x, tl n j x ∂P n j))/(n:ℝ)
  have EZt : ∀ j, ∫ ω, Zt n j ω ∂μ = (∫ x, tr n j x ∂P n j)/(n:ℝ) := fun j => by
    simp only [Zt]; rw [integral_div, integral_pi_coord (P n) j (trm n j).aestronglyMeasurable]
  have decomp : ∀ ω, (∑ j, (Y n j (ω j) - ∫ x, Y n j x ∂P n j))/(n:ℝ) =
      (∑ j, (Zt n j ω - ∫ ω', Zt n j ω' ∂μ)) + tail ω := fun ω => by
    simp only [EZt, tail, Zt]
    have hY : ∀ j, ∫ x, Y n j x ∂P n j = (∫ x, tr n j x ∂P n j) + ∫ x, tl n j x ∂P n j := fun j => by
      rw [← integral_add (tri n j) (tli n j)]; congr 1; funext x; exact hsplit n j x
    simp only [hY]
    have e : ∀ j, tr n j (ω j)/(n:ℝ) - (∫ x, tr n j x ∂P n j)/(n:ℝ) =
        (tr n j (ω j) - ∫ x, tr n j x ∂P n j)/(n:ℝ) := fun j => by ring
    simp only [e, ← Finset.sum_div, ← add_div, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro j _
    rw [hsplit n j (ω j)]; ring
  -- Markov for the tail
  have tailInt : Integrable (fun ω => |tail ω|) μ := by
    apply Integrable.abs
    apply Integrable.div_const
    apply integrable_finsetSum _ fun j _ => ?_
    exact ((measurePreserving_eval (P n) j).integrable_comp_of_integrable (tli n j)).sub (integrable_const _)
  have tailE : ∫ ω, |tail ω| ∂μ ≤ η*ε/8 := by
    have b1 : ∀ ω, |tail ω| ≤ (∑ j, (|tl n j (ω j)| + |∫ x, tl n j x ∂P n j|))/(n:ℝ) := fun ω => by
      simp only [tail]
      rw [abs_div, Nat.abs_cast]
      apply div_le_div_of_nonneg_right _ np.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => abs_sub _ _)
    have i2 : Integrable (fun ω => (∑ j, (|tl n j (ω j)| + |∫ x, tl n j x ∂P n j|))/(n:ℝ)) μ :=
      (integrable_finsetSum _ fun j _ =>
        (((measurePreserving_eval (P n) j).integrable_comp_of_integrable (tli n j)).abs.add
          (integrable_const _))).div_const _
    calc ∫ ω, |tail ω| ∂μ ≤ ∫ ω, (∑ j, (|tl n j (ω j)| + |∫ x, tl n j x ∂P n j|))/(n:ℝ) ∂μ :=
          integral_mono tailInt i2 b1
      _ = (∑ j, ((∫ x, |tl n j x| ∂P n j) + |∫ x, tl n j x ∂P n j|))/(n:ℝ) := by
          rw [integral_div, integral_finsetSum]
          · congr 1; apply Finset.sum_congr rfl; intro j _
            rw [integral_add, integral_const, probReal_univ, one_smul,
              integral_pi_coord (P n) j (f := fun x => |tl n j x|)
                (continuous_abs.measurable.comp (tlm n j)).aestronglyMeasurable]
            · exact ((measurePreserving_eval (P n) j).integrable_comp_of_integrable (tli n j)).abs
            · exact integrable_const _
          · intro j _
            exact ((measurePreserving_eval (P n) j).integrable_comp_of_integrable (tli n j)).abs.add
              (integrable_const _)
      _ ≤ (∑ j, 2*∫ x, |tl n j x| ∂P n j)/(n:ℝ) := by
          apply div_le_div_of_nonneg_right _ np.le
          apply Finset.sum_le_sum; intro j _
          have : |∫ x, tl n j x ∂P n j| ≤ ∫ x, |tl n j x| ∂P n j := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P n j) (tl n j)
          linarith
      _ = 2*((∑ j, ∫ x in {x | M < |Y n j x|}, |Y n j x| ∂P n j)/(n:ℝ)) := by
          simp only [tlabs, ← Finset.mul_sum]; ring
      _ ≤ η*ε/8 := by linarith [hM n]
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall fun ω => abs_nonneg (tail ω))
    tailInt (ε/2)
  have pB : μ.real {ω | ε/2 ≤ |tail ω|} ≤ η/4 := by
    have := mk.trans tailE
    rw [show η*ε/8 = ε/2*(η/4) by ring] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have sub : {ω | ε ≤ ‖(∑ j, (Y n j (ω j) - ∫ x, Y n j x ∂P n j))/(n:ℝ)‖} ⊆
      {ω | ε/2 ≤ ‖∑ j, (Zt n j ω - ∫ ω', Zt n j ω' ∂μ)‖} ∪ {ω | ε/2 ≤ |tail ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hω ⊢
    rw [decomp ω] at hω
    by_contra hc; rw [not_or, not_le, not_le] at hc
    have := abs_add_le (∑ j, (Zt n j ω - ∫ ω', Zt n j ω' ∂μ)) (tail ω)
    linarith [hc.1, hc.2]
  have u := measureReal_union_le (μ := μ) {ω | ε/2 ≤ ‖∑ j, (Zt n j ω - ∫ ω', Zt n j ω' ∂μ)‖}
    {ω | ε/2 ≤ |tail ω|}
  have m0 := measureReal_mono (μ := μ) sub
  have hn' : μ.real {ω | ε/2 ≤ ‖∑ j, (Zt n j ω - ∫ ω', Zt n j ω' ∂μ)‖} < η/2 := hn
  linarith

/-- Union and Markov bounds: under average uniform integrability of `Yₙⱼ ≥ 0`, the
largest row value is `o_p(n)`. -/
theorem max_avg_ui (P : (n : ℕ) → Fin n → Measure Z) [∀ n j, IsProbabilityMeasure (P n j)]
    (Y : (n : ℕ) → Fin n → Z → ℝ) (hm : ∀ n j, Measurable (Y n j)) (hY0 : ∀ n j x, 0 ≤ Y n j x)
    (hi : ∀ n j, Integrable (Y n j) (P n j)) (ui : AvgUI P Y) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (Measure.pi (P n)).real {ω | ∃ j, δ*n < Y n j (ω j)}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨M, hM⟩ := ui (η*δ/2) (by positivity)
  filter_upwards [eventually_gt_atTop (⌈|M|/δ⌉₊)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have np : (0:ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hn)
  have hMn : M < δ*n := by
    have := Nat.lt_of_ceil_lt hn
    rw [div_lt_iff₀ hδ] at this; linarith [le_abs_self M]
  -- each row
  have row : ∀ j, (Measure.pi (P n)).real {ω | δ*n < Y n j (ω j)} ≤
      (∫ x in {x | M < |Y n j x|}, |Y n j x| ∂P n j)/(δ*n) := fun j => by
    have e : (Measure.pi (P n)).real {ω | δ*n < Y n j (ω j)} = (P n j).real {x | δ*n < Y n j x} := by
      have hSm : MeasurableSet {x | δ*(n:ℝ) < Y n j x} := measurableSet_lt measurable_const (hm n j)
      have h := (measurePreserving_eval (P n) j).measure_preimage hSm.nullMeasurableSet
      simp only [Measure.real]; rw [← h]; rfl
    rw [e, le_div_iff₀ (by positivity)]
    have hS2 : MeasurableSet {x | M < |Y n j x|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm n j))
    have mk := mul_meas_ge_le_integral_of_nonneg (μ := P n j)
      (f := (({x | M < |Y n j x|}).indicator fun x => |Y n j x|))
      (Filter.Eventually.of_forall fun x => indicator_nonneg (fun _ _ => abs_nonneg _) x)
      ((hi n j).abs.indicator hS2) (δ*n)
    rw [integral_indicator hS2] at mk
    refine le_trans ?_ mk
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply measureReal_mono
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hpos : M < |Y n j x| := by rw [abs_of_nonneg (hY0 n j x)]; linarith
    rw [Set.indicator_of_mem (show x ∈ {x | M < |Y n j x|} from hpos), abs_of_nonneg (hY0 n j x)]
    exact hx.le
    exact measure_ne_top _ _
  have sub : {ω : Fin n → Z | ∃ j, δ*n < Y n j (ω j)} = ⋃ j, {ω | δ*n < Y n j (ω j)} := by
    ext ω; simp
  rw [sub]
  calc (Measure.pi (P n)).real (⋃ j, {ω | δ*n < Y n j (ω j)})
      ≤ ∑ j, (Measure.pi (P n)).real {ω | δ*n < Y n j (ω j)} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ j, (∫ x in {x | M < |Y n j x|}, |Y n j x| ∂P n j)/(δ*n) := Finset.sum_le_sum fun j _ => row j
    _ = ((∑ j, ∫ x in {x | M < |Y n j x|}, |Y n j x| ∂P n j)/(n:ℝ))/δ := by
        rw [← Finset.sum_div]; field_simp
    _ ≤ (η*δ/2)/δ := div_le_div_of_nonneg_right (hM n) hδ.le
    _ < η := by
        have e : (η*δ/2)/δ = η/2 := by field_simp
        rw [e]; linarith

section Conditional
variable {Ωd : ℕ → Type*} [∀ n, MeasurableSpace (Ωd n)] {Pd : (n : ℕ) → Measure (Ωd n)}
  [∀ n, IsProbabilityMeasure (Pd n)] {κ : (n : ℕ) → Kernel (Ωd n) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)]

/-- One design point: the weighted, centred squared noise is small in conditional
probability once the weights are small and the conditional tails above `M` are small. -/
theorem cond_slice {m : ℕ} (k : Measure (Fin m → ℝ)) [IsProbabilityMeasure k]
    (hind : iIndepFun (fun j (v : Fin m → ℝ) => v j) k) (h2 : ∀ j, MemLp (fun v : Fin m → ℝ => v j) 2 k)
    (w : Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) {M ε B δw δt : ℝ} (hε : 0 < ε) (hδw : 0 ≤ δw) (hδt : 0 ≤ δt)
    (hsum : ∑ j, w j ≤ B) (hmax : ∀ j, w j ≤ δw) (htail : ∀ j, ∫ v in {v | M ≤ (v j)^2}, (v j)^2 ∂k ≤ δt) :
    k.real {v | ε ≤ |∑ j, w j*((v j)^2 - ∫ u, (u j)^2 ∂k)|} ≤
      4*(M^2*δw*B)/ε^2 + 4*B*δt/ε := by
  have B0 : 0 ≤ B := (Finset.sum_nonneg fun j _ => hw0 j).trans hsum
  have δt0 : ∀ j, 0 ≤ ∫ v in {v | M ≤ (v j)^2}, (v j)^2 ∂k := fun j => integral_nonneg fun _ => sq_nonneg _
  -- truncation of the squared coordinates
  let b : Fin m → (Fin m → ℝ) → ℝ := fun j v => if (v j)^2 < M then (v j)^2 else 0
  let t : Fin m → (Fin m → ℝ) → ℝ := fun j v => if M ≤ (v j)^2 then (v j)^2 else 0
  have bt : ∀ j v, (v j)^2 = b j v + t j v := fun j v => by
    by_cases h : (v j)^2 < M
    · simp [b, t, h, not_le.mpr h]
    · simp [b, t, h, le_of_not_gt h]
  have cm : ∀ j, Measurable (fun v : Fin m → ℝ => (v j)^2) := fun j => (measurable_pi_apply j).pow_const 2
  have bm : ∀ j, Measurable (b j) := fun j =>
    Measurable.ite (measurableSet_lt (cm j) measurable_const) (cm j) measurable_const
  have tm : ∀ j, Measurable (t j) := fun j =>
    Measurable.ite (measurableSet_le measurable_const (cm j)) (cm j) measurable_const
  have bb : ∀ j v, |b j v| ≤ |M| := fun j v => by
    simp only [b]; split_ifs with h
    · rw [abs_of_nonneg (sq_nonneg _)]; exact h.le.trans (le_abs_self M)
    · simp
  have bsq : ∀ j v, (b j v)^2 ≤ M^2 := fun j v => by
    rw [← sq_abs, ← sq_abs M]; exact pow_le_pow_left₀ (abs_nonneg _) (bb j v) 2
  have i2 : ∀ j, Integrable (fun v : Fin m → ℝ => (v j)^2) k := fun j => (h2 j).integrable_sq
  have bi : ∀ j, MemLp (b j) 2 k := fun j =>
    MemLp.of_bound (bm j).aestronglyMeasurable |M| (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs]; exact bb j v)
  have ti : ∀ j, Integrable (t j) k := fun j => by
    have : t j = fun v => (v j)^2 - b j v := funext fun v => by rw [bt j v]; ring
    rw [this]; exact (i2 j).sub ((bi j).integrable one_le_two)
  have tE : ∀ j, ∫ v, t j v ∂k = ∫ v in {v | M ≤ (v j)^2}, (v j)^2 ∂k := fun j => by
    rw [← integral_indicator (measurableSet_le measurable_const (cm j))]
    rfl
  -- the two parts
  let Sb : (Fin m → ℝ) → ℝ := fun v => ∑ j, w j*b j v
  let St : (Fin m → ℝ) → ℝ := fun v => ∑ j, w j*(t j v - ∫ u, t j u ∂k)
  have Sbm : MemLp Sb 2 k := by
    have h := memLp_finsetSum' (μ := k) (p := 2) Finset.univ fun j _ => (bi j).const_mul (w j)
    have e : Sb = ∑ j, fun v => w j*b j v := by funext v; simp [Sb, Finset.sum_apply]
    rw [e]; exact h
  have ESb : ∫ v, Sb v ∂k = ∑ j, w j*∫ v, b j v ∂k := by
    simp only [Sb]; rw [integral_finsetSum _ fun j _ => ((bi j).integrable one_le_two).const_mul (w j)]
    simp only [integral_const_mul]
  have decomp : ∀ v, ∑ j, w j*((v j)^2 - ∫ u, (u j)^2 ∂k) = (Sb v - ∫ u, Sb u ∂k) + St v := fun v => by
    rw [ESb]; simp only [Sb, St]
    have hsq : ∀ j, ∫ u, (u j)^2 ∂k = (∫ u, b j u ∂k) + ∫ u, t j u ∂k := fun j => by
      rw [← integral_add ((bi j).integrable one_le_two) (ti j)]; congr 1; funext u; exact bt j u
    simp only [hsq]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; rw [bt j v]; ring
  -- Chebyshev for the bounded part
  have varSb : variance Sb k ≤ M^2*δw*B := by
    have indep : Set.Pairwise ↑(Finset.univ : Finset (Fin m)) fun i j =>
        (fun v => w i*b i v) ⟂ᵢ[k] (fun v => w j*b j v) := by
      intro i _ j _ hij
      have h := hind.indepFun hij
      have φm : ∀ c : ℝ, Measurable (fun x : ℝ => c*(if x^2 < M then x^2 else 0)) := fun c =>
        measurable_const.mul (Measurable.ite (measurableSet_lt (measurable_id.pow_const 2) measurable_const)
          (measurable_id.pow_const 2) measurable_const)
      exact h.comp (φm (w i)) (φm (w j))
    have hv := IndepFun.variance_sum (μ := k) (s := Finset.univ)
      (X := fun j v => w j*b j v) (fun j _ => (bi j).const_mul (w j)) indep
    have e : Sb = ∑ j, fun v => w j*b j v := by funext v; simp [Sb, Finset.sum_apply]
    rw [e, hv]
    calc (∑ j, variance (fun v => w j*b j v) k) = ∑ j, w j^2*variance (b j) k := by
          simp only [variance_const_mul]
      _ ≤ ∑ j, w j^2*M^2 := by
          apply Finset.sum_le_sum; intro j _
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          refine (variance_le_expectation_sq (bm j).aestronglyMeasurable).trans ?_
          calc (∫ v, (b j ^ 2) v ∂k) ≤ ∫ _ : Fin m → ℝ, M^2 ∂k :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                  (integrable_const _) (Filter.Eventually.of_forall fun v => bsq j v)
            _ = M^2 := by simp
      _ ≤ ∑ j, δw*w j*M^2 := by
          apply Finset.sum_le_sum; intro j _
          have := mul_le_mul_of_nonneg_left (hmax j) (hw0 j)
          nlinarith [sq_nonneg M]
      _ = M^2*δw*∑ j, w j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ M^2*δw*B := by
          exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (sq_nonneg M) hδw)
  have cheb : k.real {v | ε/2 ≤ |Sb v - ∫ u, Sb u ∂k|} ≤ 4*(M^2*δw*B)/ε^2 := by
    have h := meas_ge_le_variance_div_sq Sbm (c := ε/2) (by positivity)
    have : k.real {v | ε/2 ≤ |Sb v - k[Sb]|} ≤ variance Sb k/(ε/2)^2 :=
      ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)) h
    refine this.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [varSb, sq_nonneg ε]
  -- Markov for the tail part
  have Sti : Integrable (fun v => |St v|) k :=
    (integrable_finsetSum _ fun j _ => ((ti j).sub (integrable_const _)).const_mul (w j)).abs
  have ESt : ∫ v, |St v| ∂k ≤ 2*B*δt := by
    have pt : ∀ v, |St v| ≤ ∑ j, w j*(t j v + ∫ u, t j u ∂k) := fun v => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (hw0 j)]
      apply mul_le_mul_of_nonneg_left _ (hw0 j)
      have t0 : 0 ≤ t j v := by simp only [t]; split_ifs <;> simp [sq_nonneg]
      have T0 : 0 ≤ ∫ u, t j u ∂k := by rw [tE]; exact δt0 j
      rw [abs_le]; constructor <;> linarith
    calc ∫ v, |St v| ∂k ≤ ∫ v, ∑ j, w j*(t j v + ∫ u, t j u ∂k) ∂k :=
          integral_mono Sti (integrable_finsetSum _ fun j _ => ((ti j).add (integrable_const (∫ u, t j u ∂k))).const_mul (w j)) pt
      _ = ∑ j, w j*(2*∫ u, t j u ∂k) := by
          rw [integral_finsetSum]
          · apply Finset.sum_congr rfl; intro j _
            rw [integral_const_mul, integral_add (ti j) (integrable_const _), integral_const, probReal_univ,
              one_smul]; ring
          · intro j _; exact ((ti j).add (integrable_const _)).const_mul (w j)
      _ ≤ ∑ j, w j*(2*δt) := by
          apply Finset.sum_le_sum; intro j _
          rw [tE]; exact mul_le_mul_of_nonneg_left (by linarith [htail j]) (hw0 j)
      _ ≤ 2*B*δt := by
          rw [← Finset.sum_mul]
          nlinarith [mul_le_mul_of_nonneg_right hsum (by linarith : (0:ℝ) ≤ 2*δt)]
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := k) (Filter.Eventually.of_forall fun v => abs_nonneg (St v))
    Sti (ε/2)
  have markov : k.real {v | ε/2 ≤ |St v|} ≤ 4*B*δt/ε := by
    have := mk.trans ESt
    rw [le_div_iff₀ hε]; nlinarith
  -- combine
  have sub : {v | ε ≤ |∑ j, w j*((v j)^2 - ∫ u, (u j)^2 ∂k)|} ⊆
      {v | ε/2 ≤ |Sb v - ∫ u, Sb u ∂k|} ∪ {v | ε/2 ≤ |St v|} := by
    intro v hv
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hv ⊢
    rw [decomp v] at hv
    by_contra hc; rw [not_or, not_le, not_le] at hc
    have := abs_add_le (Sb v - ∫ u, Sb u ∂k) (St v)
    linarith [hc.1, hc.2]
  calc k.real {v | ε ≤ |∑ j, w j*((v j)^2 - ∫ u, (u j)^2 ∂k)|}
      ≤ k.real ({v | ε/2 ≤ |Sb v - ∫ u, Sb u ∂k|} ∪ {v | ε/2 ≤ |St v|}) := measureReal_mono sub
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add cheb markov)

/-- **Conditional truncation law.** Weights `wₙⱼ(ω)` that are bounded in sum and
uniformly small in design probability, with conditionally uniformly integrable
squared noise, give `∑ⱼ wₙⱼ (εⱼ² − E[εⱼ² | ω]) → 0` in probability under
`Pd ⊗ₘ κ`. -/
theorem lln_cond_ui (κind : ∀ n ω, iIndepFun (fun j (v : Fin n → ℝ) => v j) (κ n ω))
    (κ2 : ∀ n ω j, MemLp (fun v : Fin n → ℝ => v j) 2 (κ n ω))
    (w : (n : ℕ) → Ωd n → Fin n → ℝ) (hw0 : ∀ n ω j, 0 ≤ w n ω j) (hwm : ∀ n j, Measurable (fun ω => w n ω j))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hsum : Tendsto (fun n => (Pd n).real {ω | B < ∑ j, w n ω j}) atTop (𝓝 0))
    (hmax : ∀ δ > 0, Tendsto (fun n => (Pd n).real {ω | ∃ j, δ < w n ω j}) atTop (𝓝 0))
    (ui : ∀ δ > 0, ∃ M, ∀ᶠ n in atTop, (Pd n).real
      {ω | ∃ j, δ < ∫ v in {v | M ≤ (v j)^2}, (v j)^2 ∂κ n ω} < δ) :
    VanishesInProbability (fun n => Pd n ⊗ₘ κ n) atTop
      (fun n p => ∑ j, w n p.1 j*((p.2 j)^2 - ∫ u, (u j)^2 ∂κ n p.1)) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  set B1 := B + 1
  have B1p : 0 < B1 := by linarith
  set δt := min (η/4) (η*ε/(16*B1))
  have hδt : 0 < δt := lt_min (by positivity) (by positivity)
  obtain ⟨M, hM⟩ := ui δt hδt
  set δw := η*ε^2/(32*(M^2 + 1)*B1)
  have hδw : 0 < δw := by positivity
  have p1 := hsum.eventually (gt_mem_nhds (show (0:ℝ) < η/8 by positivity))
  have p2 := (hmax δw hδw).eventually (gt_mem_nhds (show (0:ℝ) < η/8 by positivity))
  filter_upwards [p1, p2, hM] with n h1 h2 h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  -- measurability of the statistic
  have cmeas : ∀ j, Measurable (fun ω => ∫ u, (u j)^2 ∂κ n ω) := fun j =>
    ((((measurable_pi_apply j).comp measurable_snd).pow_const 2).stronglyMeasurable.integral_kernel_prod_right'
      (κ := κ n)).measurable
  have Sm : Measurable (fun p : Ωd n × (Fin n → ℝ) => ∑ j, w n p.1 j*((p.2 j)^2 - ∫ u, (u j)^2 ∂κ n p.1)) :=
    Finset.measurable_sum _ fun j _ => ((hwm n j).comp measurable_fst).mul
      ((((measurable_pi_apply j).comp measurable_snd).pow_const 2).sub ((cmeas j).comp measurable_fst))
  have hA : MeasurableSet {p : Ωd n × (Fin n → ℝ) |
      ε ≤ ‖∑ j, w n p.1 j*((p.2 j)^2 - ∫ u, (u j)^2 ∂κ n p.1)‖} :=
    measurableSet_le measurable_const Sm.norm
  set Bad := {ω | B < ∑ j, w n ω j} ∪ {ω | ∃ j, δw < w n ω j} ∪
    {ω | ∃ j, δt < ∫ v in {v | M ≤ (v j)^2}, (v j)^2 ∂κ n ω}
  have pslice : 0 ≤ 4*(M^2*δw*B)/ε^2 + 4*B*δt/ε := by positivity
  have joint := DesignCLT.compProd_real_le Pd κ n hA Bad pslice (fun ω hω => by
    simp only [Bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists] at hω
    obtain ⟨⟨c1, c2⟩, c3⟩ := hω
    have := cond_slice (κ n ω) (κind n ω) (κ2 n ω) (w n ω) (hw0 n ω) hε hδw.le hδt.le c1 c2 c3
    simpa [Real.norm_eq_abs] using this)
  rw [probReal_univ, mul_one] at joint
  have bad : (Pd n).real Bad < η/8 + η/8 + δt := by
    have u1 := measureReal_union_le (μ := Pd n) ({ω | B < ∑ j, w n ω j} ∪ {ω | ∃ j, δw < w n ω j})
      {ω | ∃ j, δt < ∫ v in {v | M ≤ (v j)^2}, (v j)^2 ∂κ n ω}
    have u2 := measureReal_union_le (μ := Pd n) {ω | B < ∑ j, w n ω j} {ω | ∃ j, δw < w n ω j}
    linarith
  have s1 : 4*(M^2*δw*B)/ε^2 ≤ η/8 := by
    rw [div_le_iff₀ (by positivity)]
    have : M^2*δw*B ≤ η*ε^2/32 := by
      have e : M^2*δw = M^2/(M^2 + 1)*(η*ε^2/(32*B1)) := by simp only [δw]; field_simp
      have f1 : M^2/(M^2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      rw [e]
      have f2 : B/B1 ≤ 1 := (div_le_one B1p).mpr (by simp [B1])
      calc M^2/(M^2 + 1)*(η*ε^2/(32*B1))*B ≤ 1*(η*ε^2/(32*B1))*B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f1 (by positivity)) hB0
        _ = η*ε^2/32*(B/B1) := by field_simp
        _ ≤ η*ε^2/32*1 := mul_le_mul_of_nonneg_left f2 (by positivity)
        _ = η*ε^2/32 := by ring
    nlinarith
  have s2 : 4*B*δt/ε ≤ η/4 := by
    rw [div_le_iff₀ hε]
    have : δt ≤ η*ε/(16*B1) := min_le_right _ _
    have : B*δt ≤ η*ε/16 := by
      calc B*δt ≤ B1*(η*ε/(16*B1)) := mul_le_mul (by simp [B1]) this hδt.le B1p.le
        _ = η*ε/16 := by field_simp
    nlinarith
  have : δt ≤ η/4 := min_le_left _ _
  linarith

/-- **Conditional Chebyshev law for linear noise sums.** If the conditional
variance `∑ⱼ uⱼ² E[εⱼ² | ω]` vanishes in design probability, so does `∑ⱼ uⱼ εⱼ`. -/
theorem lln_cond_linear (κind : ∀ n ω, iIndepFun (fun j (v : Fin n → ℝ) => v j) (κ n ω))
    (κ2 : ∀ n ω j, MemLp (fun v : Fin n → ℝ => v j) 2 (κ n ω))
    (κ0 : ∀ n ω j, ∫ v, v j ∂κ n ω = 0)
    (u : (n : ℕ) → Ωd n → Fin n → ℝ) (hum : ∀ n j, Measurable (fun ω => u n ω j))
    (hvar : ∀ δ > 0, Tendsto (fun n => (Pd n).real
      {ω | δ < ∑ j, (u n ω j)^2*∫ v, (v j)^2 ∂κ n ω}) atTop (𝓝 0)) :
    VanishesInProbability (fun n => Pd n ⊗ₘ κ n) atTop (fun n p => ∑ j, u n p.1 j*p.2 j) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ0 := η*ε^2/2
  have hδ0 : 0 < δ0 := by positivity
  filter_upwards [(hvar δ0 hδ0).eventually (gt_mem_nhds (show (0:ℝ) < η/2 by positivity))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have Sm : Measurable (fun p : Ωd n × (Fin n → ℝ) => ∑ j, u n p.1 j*p.2 j) :=
    Finset.measurable_sum _ fun j _ => ((hum n j).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)
  have hA : MeasurableSet {p : Ωd n × (Fin n → ℝ) | ε ≤ ‖∑ j, u n p.1 j*p.2 j‖} :=
    measurableSet_le measurable_const Sm.norm
  have joint := DesignCLT.compProd_real_le Pd κ n hA
    {ω | δ0 < ∑ j, (u n ω j)^2*∫ v, (v j)^2 ∂κ n ω} (p := η/2) (by positivity) (fun ω hω => by
      simp only [Set.mem_ofPred_eq, not_lt] at hω
      let X : (Fin n → ℝ) → ℝ := fun v => ∑ j, u n ω j*v j
      have X2 : MemLp X 2 (κ n ω) := by
        have h := memLp_finsetSum' (μ := κ n ω) (p := 2) Finset.univ fun j _ => (κ2 n ω j).const_mul (u n ω j)
        have e : X = ∑ j, fun v : Fin n → ℝ => u n ω j*v j := by funext v; simp [X, Finset.sum_apply]
        rw [e]; exact h
      have EX : ∫ v, X v ∂κ n ω = 0 := by
        simp only [X]
        rw [integral_finsetSum _ fun j _ => ((κ2 n ω j).integrable one_le_two).const_mul _]
        simp [integral_const_mul, κ0]
      have indep : Set.Pairwise ↑(Finset.univ : Finset (Fin n)) fun i j =>
          (fun v : Fin n → ℝ => u n ω i*v i) ⟂ᵢ[κ n ω] (fun v => u n ω j*v j) := by
        intro i _ j _ hij
        exact ((κind n ω).indepFun hij).comp (measurable_const.mul measurable_id)
          (measurable_const.mul measurable_id)
      have varX : variance X (κ n ω) ≤ δ0 := by
        have e : X = ∑ j, fun v : Fin n → ℝ => u n ω j*v j := by funext v; simp [X, Finset.sum_apply]
        rw [e, IndepFun.variance_sum (fun j _ => (κ2 n ω j).const_mul _) indep]
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) hω
        rw [variance_const_mul]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact (variance_le_expectation_sq (measurable_pi_apply j).aestronglyMeasurable).trans (le_of_eq rfl)
      have h := meas_ge_le_variance_div_sq X2 (c := ε) hε
      have h' : (κ n ω).real {v | ε ≤ |X v - (κ n ω)[X]|} ≤ variance X (κ n ω)/ε^2 :=
        ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)) h
      have e2 : Prod.mk ω ⁻¹' {p : Ωd n × (Fin n → ℝ) | ε ≤ ‖∑ j, u n p.1 j*p.2 j‖} =
          {v | ε ≤ |X v - (κ n ω)[X]|} := by
        have EX' : (∫ v, (∑ j, u n ω j*v j) ∂κ n ω) = 0 := EX
        ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Real.norm_eq_abs, X]
        rw [EX', sub_zero]
      rw [e2]
      refine h'.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : δ0 = η/2*ε^2 := by simp only [δ0]; ring
      nlinarith)
  rw [probReal_univ, mul_one] at joint
  linarith

end Conditional

/-- **Weak law for squares under the Lindeberg condition.** Independent rows with
bounded average second moment and vanishing Lindeberg sums at level `a√n`
satisfy `n⁻¹ ∑ⱼ (Xⱼ² − E Xⱼ²) → 0` in probability. -/
theorem lln_lindeberg (P : (n : ℕ) → Fin n → Measure Z) [∀ n j, IsProbabilityMeasure (P n j)]
    (X : (n : ℕ) → Fin n → Z → ℝ) (hm : ∀ n j, Measurable (X n j)) (h2 : ∀ n j, MemLp (X n j) 2 (P n j))
    {C : ℝ} (hC : ∀ n, (∑ j, ∫ x, (X n j x)^2 ∂P n j)/(n:ℝ) ≤ C)
    (lind : ∀ a > 0, Tendsto (fun n => (∑ j, ∫ x in {x | a*Real.sqrt n < |X n j x|}, (X n j x)^2 ∂P n j)/(n:ℝ))
      atTop (𝓝 0)) :
    VanishesInProbability (fun n => Measure.pi (P n)) atTop
      (fun n ω => (∑ j, ((X n j (ω j))^2 - ∫ x, (X n j x)^2 ∂P n j))/(n:ℝ)) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  set C0 := max C 0 + 1
  have C0p : 0 < C0 := by positivity
  set a := Real.sqrt (η*ε^2/(32*C0))
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a^2 = η*ε^2/(32*C0) := Real.sq_sqrt (by positivity)
  have pl := (lind a ha).eventually (gt_mem_nhds (show (0:ℝ) < η*ε/16 by positivity))
  filter_upwards [pl, eventually_gt_atTop 0] with n hl hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  set μ := Measure.pi (P n)
  set L := a*Real.sqrt n
  have L0 : 0 < L := mul_pos ha (Real.sqrt_pos.mpr np)
  have sqm : ∀ j, Measurable (fun x => (X n j x)^2) := fun j => (hm n j).pow_const 2
  have absm : ∀ j, Measurable (fun x => |X n j x|) := fun j => continuous_abs.measurable.comp (hm n j)
  let T : Fin n → Z → ℝ := fun j x => if |X n j x| ≤ L then (X n j x)^2 else 0
  let Tl : Fin n → Z → ℝ := fun j x => if L < |X n j x| then (X n j x)^2 else 0
  have split : ∀ j x, (X n j x)^2 = T j x + Tl j x := fun j x => by
    by_cases h : |X n j x| ≤ L
    · simp [T, Tl, h, not_lt.mpr h]
    · simp [T, Tl, h, lt_of_not_ge h]
  have Tm : ∀ j, Measurable (T j) := fun j =>
    Measurable.ite (measurableSet_le (absm j) measurable_const) (sqm j) measurable_const
  have Tb : ∀ j x, |T j x| ≤ L^2 := fun j x => by
    simp only [T]; split_ifs with h
    · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    · simp [sq_nonneg]
  have Tsq : ∀ j x, (T j x)^2 ≤ L^2*(X n j x)^2 := fun j x => by
    simp only [T]; split_ifs with h
    · have : (X n j x)^2 ≤ L^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      nlinarith [sq_nonneg (X n j x)]
    · simp; positivity
  have Ti : ∀ j, MemLp (T j) 2 (P n j) := fun j =>
    MemLp.of_bound (Tm j).aestronglyMeasurable (L^2) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact Tb j x)
  have Xi : ∀ j, Integrable (fun x => (X n j x)^2) (P n j) := fun j => (h2 n j).integrable_sq
  have Tli : ∀ j, Integrable (Tl j) (P n j) := fun j => by
    have : Tl j = fun x => (X n j x)^2 - T j x := funext fun x => by rw [split j x]; ring
    rw [this]; exact (Xi j).sub ((Ti j).integrable one_le_two)
  have TlE : ∀ j, ∫ x, Tl j x ∂P n j = ∫ x in {x | L < |X n j x|}, (X n j x)^2 ∂P n j := fun j => by
    rw [← integral_indicator (measurableSet_lt measurable_const (absm j))]; rfl
  have Tl0 : ∀ j x, 0 ≤ Tl j x := fun j x => by simp only [Tl]; split_ifs <;> simp [sq_nonneg]
  -- the truncated part: Chebyshev
  let f : Fin n → (Fin n → Z) → ℝ := fun j ω => T j (ω j)/(n:ℝ)
  have fm : ∀ j, Measurable (f j) := fun j => ((Tm j).comp (measurable_pi_apply j)).div_const _
  have f2 : ∀ j, MemLp (f j) 2 μ := fun j =>
    MemLp.of_bound (fm j).aestronglyMeasurable (L^2/n) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (Tb j _) np.le)
  have Fm : MemLp (∑ j, f j) 2 μ := memLp_finsetSum' _ fun j _ => f2 j
  have indep : Set.Pairwise ↑(Finset.univ : Finset (Fin n)) fun i j => f i ⟂ᵢ[μ] f j := by
    intro i _ j _ hij
    exact (iIndepFun_pi (fun j => ((Tm j).div_const (n:ℝ)).aemeasurable)).indepFun hij
  have varF : variance (∑ j, f j) μ ≤ a^2*C0 := by
    rw [IndepFun.variance_sum (fun j _ => f2 j) indep]
    calc (∑ j, variance (f j) μ) ≤ ∑ j, L^2*(∫ x, (X n j x)^2 ∂P n j)/(n:ℝ)^2 := by
          apply Finset.sum_le_sum; intro j _
          refine (variance_le_expectation_sq (fm j).aestronglyMeasurable).trans ?_
          have e : (∫ ω, (f j ^ 2) ω ∂μ) = (∫ x, (T j x)^2 ∂P n j)/(n:ℝ)^2 := by
            simp only [Pi.pow_apply, f, div_pow]
            rw [integral_div, integral_pi_coord (P n) j ((Tm j).pow_const 2).aestronglyMeasurable]
          rw [e]
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [← integral_const_mul]
          exact integral_mono ((Ti j).integrable_sq) ((Xi j).const_mul _) (fun x => Tsq j x)
      _ = a^2*((∑ j, ∫ x, (X n j x)^2 ∂P n j)/(n:ℝ)) := by
          rw [← Finset.sum_div, ← Finset.mul_sum, show L^2 = a^2*n by
            rw [mul_pow, Real.sq_sqrt np.le]]
          field_simp
      _ ≤ a^2*C0 := mul_le_mul_of_nonneg_left ((hC n).trans (by
            have := le_max_left C 0; simp only [C0]; linarith)) (sq_nonneg a)
  have EF : ∫ ω, (∑ j, f j) ω ∂μ = ∑ j, (∫ x, T j x ∂P n j)/(n:ℝ) := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ => (f2 j).integrable one_le_two]
    apply Finset.sum_congr rfl; intro j _
    simp only [f]; rw [integral_div, integral_pi_coord (P n) j (Tm j).aestronglyMeasurable]
  have cheb : μ.real {ω | ε/2 ≤ |(∑ j, f j) ω - μ[∑ j, f j]|} ≤ η/8 := by
    have h := meas_ge_le_variance_div_sq Fm (c := ε/2) (by positivity)
    have h' : μ.real {ω | ε/2 ≤ |(∑ j, f j) ω - μ[∑ j, f j]|} ≤ variance (∑ j, f j) μ/(ε/2)^2 :=
      ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)) h
    refine h'.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : a^2*C0 = η*ε^2/32 := by rw [ha2]; field_simp
    nlinarith
  -- the tail part: Markov
  let B : (Fin n → Z) → ℝ := fun ω => (∑ j, (Tl j (ω j) - ∫ x, Tl j x ∂P n j))/(n:ℝ)
  have Bi : Integrable (fun ω => |B ω|) μ :=
    ((integrable_finsetSum _ fun j _ =>
      ((measurePreserving_eval (P n) j).integrable_comp_of_integrable (Tli j)).sub
        (integrable_const _)).div_const _).abs
  have EB : ∫ ω, |B ω| ∂μ ≤ η*ε/8 := by
    have pt : ∀ ω, |B ω| ≤ (∑ j, (Tl j (ω j) + ∫ x, Tl j x ∂P n j))/(n:ℝ) := fun ω => by
      simp only [B]
      rw [abs_div, Nat.abs_cast]
      apply div_le_div_of_nonneg_right _ np.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have := Tl0 j (ω j)
      have : 0 ≤ ∫ x, Tl j x ∂P n j := integral_nonneg (Tl0 j)
      rw [abs_le]; constructor <;> linarith
    have i2 : Integrable (fun ω => (∑ j, (Tl j (ω j) + ∫ x, Tl j x ∂P n j))/(n:ℝ)) μ :=
      (integrable_finsetSum _ fun j _ =>
        ((measurePreserving_eval (P n) j).integrable_comp_of_integrable (Tli j)).add
          (integrable_const _)).div_const _
    calc ∫ ω, |B ω| ∂μ ≤ ∫ ω, (∑ j, (Tl j (ω j) + ∫ x, Tl j x ∂P n j))/(n:ℝ) ∂μ := integral_mono Bi i2 pt
      _ = (∑ j, 2*∫ x, Tl j x ∂P n j)/(n:ℝ) := by
          rw [integral_div, integral_finsetSum]
          · congr 1; apply Finset.sum_congr rfl; intro j _
            rw [integral_add, integral_const, probReal_univ, one_smul,
              integral_pi_coord (P n) j (f := Tl j) (Tli j).aestronglyMeasurable]
            · ring
            · exact (measurePreserving_eval (P n) j).integrable_comp_of_integrable (Tli j)
            · exact integrable_const _
          · intro j _
            exact ((measurePreserving_eval (P n) j).integrable_comp_of_integrable (Tli j)).add
              (integrable_const _)
      _ = 2*((∑ j, ∫ x in {x | L < |X n j x|}, (X n j x)^2 ∂P n j)/(n:ℝ)) := by
          simp only [TlE, ← Finset.mul_sum]; ring
      _ ≤ η*ε/8 := by linarith
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall fun ω => abs_nonneg (B ω))
    Bi (ε/2)
  have markov : μ.real {ω | ε/2 ≤ |B ω|} ≤ η/4 := by
    have := mk.trans EB
    rw [show η*ε/8 = ε/2*(η/4) by ring] at this
    exact le_of_mul_le_mul_left this (by positivity)
  -- combine
  have decomp : ∀ ω, (∑ j, ((X n j (ω j))^2 - ∫ x, (X n j x)^2 ∂P n j))/(n:ℝ) =
      ((∑ j, f j) ω - μ[∑ j, f j]) + B ω := fun ω => by
    rw [EF]; simp only [B, f, Finset.sum_apply]
    have hX : ∀ j, ∫ x, (X n j x)^2 ∂P n j = (∫ x, T j x ∂P n j) + ∫ x, Tl j x ∂P n j := fun j => by
      rw [← integral_add ((Ti j).integrable one_le_two) (Tli j)]; congr 1; funext x; exact split j x
    simp only [hX, Finset.sum_div]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [split j (ω j)]; ring
  have sub : {ω | ε ≤ ‖(∑ j, ((X n j (ω j))^2 - ∫ x, (X n j x)^2 ∂P n j))/(n:ℝ)‖} ⊆
      {ω | ε/2 ≤ |(∑ j, f j) ω - μ[∑ j, f j]|} ∪ {ω | ε/2 ≤ |B ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hω ⊢
    rw [decomp ω] at hω
    by_contra hc; rw [not_or, not_le, not_le] at hc
    have := abs_add_le ((∑ j, f j) ω - μ[∑ j, f j]) (B ω)
    linarith [hc.1, hc.2]
  have u := measureReal_union_le (μ := μ) {ω | ε/2 ≤ |(∑ j, f j) ω - μ[∑ j, f j]|} {ω | ε/2 ≤ |B ω|}
  have m0 := measureReal_mono (μ := μ) sub
  linarith

/-- The second moment is at most `L²` plus the tail above `L`. -/
theorem integral_sq_le_tail {μ : Measure Z} [IsProbabilityMeasure μ] {g : Z → ℝ} (hg : Measurable g)
    (h2 : Integrable (fun x => (g x)^2) μ) (L : ℝ) :
    ∫ x, (g x)^2 ∂μ ≤ L^2 + ∫ x in {x | L < |g x|}, (g x)^2 ∂μ := by
  have hS : MeasurableSet {x | L < |g x|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hg)
  rw [← integral_add_compl hS h2]
  have h : ∫ x in {x | L < |g x|}ᶜ, (g x)^2 ∂μ ≤ ∫ x in {x | L < |g x|}ᶜ, L^2 ∂μ :=
    setIntegral_mono_on h2.integrableOn (integrable_const _).integrableOn hS.compl fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [setIntegral_const, smul_eq_mul] at h
  have := mul_le_of_le_one_left (sq_nonneg L) (measureReal_le_one (μ := μ) (s := {x | L < |g x|}ᶜ))
  linarith

/-- **Weighted Lindeberg law of large numbers.** For independent centered rows
`X n j` under `Measure.pi (P n)` satisfying the Lindeberg condition at scale
`√n`, and deterministic weights with bounded mean square, the weighted average
`n⁻¹ ∑ b_j X_j` vanishes in probability. -/
theorem lln_weighted_lindeberg (P : (n : ℕ) → Fin n → Measure Z) [∀ n j, IsProbabilityMeasure (P n j)]
    (X : (n : ℕ) → Fin n → Z → ℝ) (hm : ∀ n j, Measurable (X n j)) (h2 : ∀ n j, MemLp (X n j) 2 (P n j))
    (h0 : ∀ n j, ∫ x, X n j x ∂P n j = 0)
    (b : (n : ℕ) → Fin n → ℝ) {B : ℝ} (hB : ∀ n, (∑ j, (b n j)^2)/(n:ℝ) ≤ B)
    (lind : ∀ a > 0, Tendsto (fun n => (∑ j, ∫ x in {x | a*Real.sqrt n < |X n j x|}, (X n j x)^2 ∂P n j)/(n:ℝ))
      atTop (𝓝 0)) :
    VanishesInProbability (fun n => Measure.pi (P n)) atTop
      (fun n ω => (∑ j, b n j*X n j (ω j))/(n:ℝ)) := by
  obtain ⟨f, hf⟩ : ∃ f : (n : ℕ) → Fin n → Z → ℝ, ∀ n j x, f n j x = b n j*X n j x/(n:ℝ) :=
    ⟨_, fun _ _ _ => rfl⟩
  have fe : ∀ n j, f n j = fun x => b n j/(n:ℝ)*X n j x := fun n j => by ext x; rw [hf]; ring
  have fm : ∀ n j, Measurable (f n j) := fun n j => by rw [fe]; exact (hm n j).const_mul _
  have f2 : ∀ n j, MemLp (f n j) 2 (P n j) := fun n j => by rw [fe]; exact (h2 n j).const_mul _
  have B0 : 0 ≤ B := (div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (b 0 j)) (Nat.cast_nonneg 0)).trans (hB 0)
  have Ef2 : ∀ n j, ∫ ω, (f n j (ω j))^2 ∂Measure.pi (P n) = (b n j)^2/(n:ℝ)^2*∫ x, (X n j x)^2 ∂P n j := by
    intro n j
    rw [integral_pi_coord (P n) j (f := fun x => (f n j x)^2) (((fm n j).pow_const 2).aestronglyMeasurable)]
    rw [fe]; simp only [mul_pow, div_pow]; rw [integral_const_mul]
  have hvar : Tendsto (fun n => ∑ j, variance (fun ω => f n j (ω j)) (Measure.pi (P n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    have hK : 0 < B + 1 := by linarith
    obtain ⟨ε, hε, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε^2 = η/(4*(B+1)) :=
      ⟨Real.sqrt (η/(4*(B+1))), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (lind ε hε) (η/(4*(B+1))) (by positivity)
    refine ⟨max N 1, fun n hn => ?_⟩
    have np : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_pos (le_of_max_le_right hn))
    have hL := hN n (le_of_max_le_left hn)
    rw [Real.dist_eq, sub_zero] at hL ⊢
    obtain ⟨t, ht⟩ : ∃ t : Fin n → ℝ, ∀ k, t k = ∫ x in {x | ε*Real.sqrt n < |X n k x|}, (X n k x)^2 ∂P n k :=
      ⟨_, fun _ => rfl⟩
    have T0 : ∀ k, 0 ≤ t k := fun k => by rw [ht]; exact integral_nonneg fun x => sq_nonneg _
    have tj : ∀ j, t j ≤ ∑ k, t k := fun j => Finset.single_le_sum (fun k _ => T0 k) (Finset.mem_univ j)
    have vb : ∀ j, variance (fun ω => f n j (ω j)) (Measure.pi (P n)) ≤ (b n j)^2/(n:ℝ)^2*(ε^2*n + ∑ k, t k) := by
      intro j
      refine (variance_le_expectation_sq ((fm n j).comp (measurable_pi_apply j)).aestronglyMeasurable).trans ?_
      simp only [Pi.pow_apply, Function.comp_apply]
      rw [Ef2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := integral_sq_le_tail (hm n j) (h2 n j).integrable_sq (ε*Real.sqrt n) (μ := P n j)
      rw [mul_pow, Real.sq_sqrt np.le, ← ht] at this
      linarith [tj j]
    have V0 : 0 ≤ ∑ j, variance (fun ω => f n j (ω j)) (Measure.pi (P n)) :=
      Finset.sum_nonneg fun j _ => variance_nonneg _ _
    rw [abs_of_nonneg V0]
    have st : (∑ k, ∫ x in {x | ε*Real.sqrt n < |X n k x|}, (X n k x)^2 ∂P n k) = ∑ k, t k :=
      Finset.sum_congr rfl fun k _ => (ht k).symm
    rw [st, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun k _ => T0 k) np.le)] at hL
    have Sb := hB n
    calc _ ≤ ∑ j, (b n j)^2/(n:ℝ)^2*(ε^2*n + ∑ k, t k) := Finset.sum_le_sum fun j _ => vb j
      _ = (∑ j, (b n j)^2)/(n:ℝ)*(ε^2 + (∑ k, t k)/(n:ℝ)) := by
          rw [← Finset.sum_mul, ← Finset.sum_div]; field_simp
      _ ≤ (B+1)*(ε^2 + (∑ k, t k)/(n:ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (add_nonneg (sq_nonneg _) (div_nonneg (Finset.sum_nonneg fun k _ => T0 k) np.le))
      _ < (B+1)*(η/(4*(B+1)) + η/(4*(B+1))) := mul_lt_mul_of_pos_left (by rw [hε2]; linarith) hK
      _ = η/2 := by field_simp; ring
      _ < η := by linarith
  have v := vanishes_of_variance_sum (P := fun n => Measure.pi (P n)) (Z := fun n j ω => f n j (ω j))
    (fun n => iIndepFun_pi (fun j => (fm n j).aemeasurable))
    (fun n j => (f2 n j).comp_measurePreserving (measurePreserving_eval (P n) j)) hvar
  intro ε hε
  refine (v ε hε).congr fun n => ?_
  have hz : ∀ j, ∫ ω, f n j (ω j) ∂Measure.pi (P n) = 0 := fun j => by
    rw [integral_pi_coord (P n) j (fm n j).aestronglyMeasurable, fe]
    rw [integral_const_mul, h0, mul_zero]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, hz, sub_zero]
  simp only [hf, Finset.sum_div]

end InferenceToolkit
