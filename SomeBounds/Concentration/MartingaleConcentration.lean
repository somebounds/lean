import Mathlib

/-!
# Discrete-time martingale inequalities

Doob's maximal inequality uses a sum over successive records of the norm.
Ville's inequality uses bounded stopping followed by continuity from below.
The exponential bounds and the two mixture constructions use the same
crossing inequality, with time starting at zero.

## References

* J. Ville (1939), *Étude critique de la notion de collectif*.
* J. L. Doob (1953), *Stochastic Processes*.
* K. Azuma (1967), *Weighted sums of certain dependent random variables*.
* H. Robbins (1970), *Statistical methods related to the law of the iterated logarithm*.
* D. A. Freedman (1975), *On tail probabilities for martingales*.
* S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon (2020),
  *Time-uniform Chernoff bounds via nonnegative supermartingales*.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace MartingaleConcentration

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m0}

section Ville

variable [IsFiniteMeasure μ] {E : ℕ → Ω → ℝ}

private theorem prob_mono_ae {s t : Set Ω} (h : s ≤ᵐ[μ] t) :
    μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- Ville's inequality up to time `n`, by stopping at the first crossing. -/
theorem ville_finite (hE : Supermartingale E ℱ μ) (hn : 0 ≤ E)
    {c : ℝ} (hc : 0 < c) (n : ℕ) :
    μ.real {ω | ∃ k ≤ n, c ≤ E k ω} ≤ (∫ ω, E 0 ω ∂μ) / c := by
  let τ : Ω → WithTop ℕ := fun ω ↦ (hittingBtwn E (Set.Ici c) 0 n ω : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hE.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hb : ∀ ω, τ ω ≤ n := fun ω ↦ WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hi := integrable_stoppedValue ℕ hτ hE.integrable hb
  have he := hE.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
    (fun ω ↦ WithTop.coe_le_coe.mpr (Nat.zero_le _)) hb
  change (∫ ω, -(E 0 ω) ∂μ) ≤ ∫ ω, -(stoppedValue E τ ω) ∂μ at he
  rw [integral_neg, integral_neg, neg_le_neg_iff] at he
  rw [le_div_iff₀ hc, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hc.le)
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun ω ↦ hn _ ω)) hi c).trans he)
  rintro ω ⟨k, hk, h⟩
  exact stoppedValue_hittingBtwn_mem (u := E) (s := Set.Ici c)
    (n := 0) (m := n) ⟨k, ⟨Nat.zero_le _, hk⟩, h⟩

/-- Ville (1939). The same threshold controls a crossing at any finite time. -/
theorem ville (hE : Supermartingale E ℱ μ) (hn : 0 ≤ E) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | ∃ k, c ≤ E k ω} ≤ (∫ ω, E 0 ω ∂μ) / c := by
  let A (n : ℕ) := {ω | ∃ k ≤ n, c ≤ E k ω}
  have ha : Monotone A := by
    rintro i j hij ω ⟨k, hk, h⟩
    exact ⟨k, hk.trans hij, h⟩
  have hu : {ω | ∃ k, c ≤ E k ω} = ⋃ n, A n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    exact ⟨fun ⟨k, h⟩ ↦ ⟨k, k, le_rfl, h⟩, fun ⟨_, k, _, h⟩ ↦ ⟨k, h⟩⟩
  rw [hu]
  exact le_of_tendsto (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, A n)) |>.comp
    (tendsto_measure_iUnion_atTop ha)) (Eventually.of_forall (ville_finite hE hn hc))

theorem ville_strict (hE : Supermartingale E ℱ μ) (hn : 0 ≤ E) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | ∃ k, c < E k ω} ≤ (∫ ω, E 0 ω ∂μ) / c := by
  refine le_trans (measureReal_mono ?_) (ville hE hn hc)
  rintro ω ⟨k, h⟩
  exact ⟨k, h.le⟩

end Ville

section Doob

variable {H : Type*} [NormedAddCommGroup H]
  {M : ℕ → Ω → H} {n : ℕ}

/-- Running maximum of the norm, including time zero. -/
def maxNorm (M : ℕ → Ω → H) (n : ℕ) (ω : Ω) : ℝ :=
  (range (n + 1)).sup' nonempty_range_add_one fun k ↦ ‖M k ω‖

private lemma norm_le_maxNorm (M : ℕ → Ω → H) {k n : ℕ} (hk : k ≤ n) (ω : Ω) :
    ‖M k ω‖ ≤ maxNorm M n ω :=
  le_sup' (f := fun i ↦ ‖M i ω‖) (mem_range.mpr (Nat.lt_succ_of_le hk))

private lemma maxNorm_nonneg (M : ℕ → Ω → H) (n : ℕ) (ω : Ω) : 0 ≤ maxNorm M n ω :=
  (norm_nonneg _).trans (norm_le_maxNorm M le_rfl ω)

private lemma maxNorm_succ (M : ℕ → Ω → H) (n : ℕ) (ω : Ω) :
    maxNorm M (n + 1) ω = max (maxNorm M n ω) ‖M (n+1) ω‖ := by
  unfold maxNorm
  simp only [range_add_one (n := n+1), sup'_insert nonempty_range_add_one]
  exact max_comm _ _

private lemma maxNorm_zero (M : ℕ → Ω → H) (ω : Ω) :
    maxNorm M 0 ω = ‖M 0 ω‖ := by simp [maxNorm]

variable [NormedSpace ℝ H] [CompleteSpace H]

theorem norm_submartingale (hM : Martingale M ℱ μ) :
    Submartingale (fun k ω ↦ ‖M k ω‖) ℱ μ := by
  refine ⟨fun k ↦ (hM.stronglyMeasurable k).norm, ?_, fun k ↦ (hM.integrable k).norm⟩
  intro i j hij
  filter_upwards [hM.condExp_ae_eq hij, norm_condExp_le (μ := μ) (m := ℱ i) (M j)]
    with ω he hl
  exact (congrArg norm he.symm).le.trans hl

variable [IsFiniteMeasure μ]

/-- The weak maximal bound for martingale norms. -/
theorem doob_tail (hM : Martingale M ℱ μ) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    c * μ.real {ω | c ≤ maxNorm M n ω} ≤
      ∫ ω in {ω | c ≤ maxNorm M n ω}, ‖M n ω‖ ∂μ := by
  let a : ℝ≥0 := ⟨c, hc⟩
  have h := maximal_ineq (ε := a) (norm_submartingale hM)
    (fun _ _ ↦ norm_nonneg _) n
  have hi : 0 ≤ ∫ ω in {ω | c ≤ maxNorm M n ω}, ‖M n ω‖ ∂μ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have ht := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at ht
  exact ht.trans (ENNReal.toReal_ofReal hi).le

omit [IsFiniteMeasure μ] in
private lemma memLp_at (hM : Martingale M ℱ μ) (h₂ : MemLp (M n) 2 μ)
    {k : ℕ} (hk : k ≤ n) : MemLp (M k) 2 μ :=
  (h₂.condExp (m := ℱ k) (by norm_num)).ae_eq (hM.condExp_ae_eq hk)

omit [CompleteSpace H] [IsFiniteMeasure μ] in
private lemma maxNorm_meas (hM : Martingale M ℱ μ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (maxNorm M k) := by
  induction k with
  | zero =>
    rw [show maxNorm M 0 = fun ω ↦ ‖M 0 ω‖ from funext (maxNorm_zero M)]
    exact (hM.stronglyMeasurable 0).norm
  | succ k ih =>
    rw [show maxNorm M (k + 1) = fun ω ↦ max (maxNorm M k ω) ‖M (k + 1) ω‖ from
      funext (maxNorm_succ M k)]
    exact ((ih.mono (ℱ.mono (Nat.le_succ k))).measurable.max
      (hM.stronglyMeasurable _).norm.measurable).stronglyMeasurable

omit [IsFiniteMeasure μ] in
private lemma maxNorm_memLp (hM : Martingale M ℱ μ) (h₂ : MemLp (M n) 2 μ)
    {k : ℕ} (hk : k ≤ n) : MemLp (maxNorm M k) 2 μ := by
  induction k with
  | zero =>
    rw [show maxNorm M 0 = fun ω ↦ ‖M 0 ω‖ from funext (maxNorm_zero M)]
    exact (memLp_at hM h₂ hk).norm
  | succ k ih =>
    rw [show maxNorm M (k + 1) = fun ω ↦ max (maxNorm M k ω) ‖M (k + 1) ω‖ from
      funext (maxNorm_succ M k)]
    exact (ih (Nat.le_of_succ_le hk)).sup (memLp_at hM h₂ hk).norm

/-- A nonnegative weight known at time `k` can only increase its expected product
with a submartingale when the latter is advanced from `k` to `n`. -/
private lemma weighted_le {X : ℕ → Ω → ℝ} (hX : Submartingale X ℱ μ)
    {k : ℕ} (hk : k ≤ n) {w : Ω → ℝ} (hw : StronglyMeasurable[ℱ k] w)
    (hw₀ : ∀ ω, 0 ≤ w ω) (hi : Integrable (w * X k) μ) (hj : Integrable (w * X n) μ) :
    (∫ ω, w ω * X k ω ∂μ) ≤ ∫ ω, w ω * X n ω ∂μ := by
  change (∫ ω, (w * X k) ω ∂μ) ≤ ∫ ω, (w * X n) ω ∂μ
  rw [← integral_condExp (ℱ.le k) (f := w * X n)]
  apply integral_mono_ae hi integrable_condExp
  filter_upwards [hX.ae_le_condExp hk,
    condExp_mul_of_stronglyMeasurable_left hw hj (hX.integrable n)] with ω hl he
  rw [he, Pi.mul_apply, Pi.mul_apply]
  exact mul_le_mul_of_nonneg_left hl (hw₀ ω)

/-- Charge an increase of the squared maximum to twice the new record times
the increase of the maximum. Then advance the record's norm to time `n`. -/
private lemma record_bound (hM : Martingale M ℱ μ) (h₂ : MemLp (M n) 2 μ)
    {k : ℕ} (hk : k ≤ n) :
    (∫ ω, maxNorm M k ω ^ 2 ∂μ) ≤ 2 * ∫ ω, maxNorm M k ω * ‖M n ω‖ ∂μ := by
  induction k with
  | zero =>
    have hi := (memLp_at hM h₂ hk).norm
    have hl := weighted_le (norm_submartingale hM) hk (hM.stronglyMeasurable 0).norm
      (fun _ ↦ norm_nonneg _) (hi.integrable_mul hi) (hi.integrable_mul h₂.norm)
    simp only [maxNorm_zero, sq]
    exact hl.trans (le_mul_of_one_le_left (integral_nonneg fun _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num))
  | succ k ih =>
    let w := maxNorm M (k+1) - maxNorm M k
    have hk' := Nat.le_of_succ_le hk
    have hp := maxNorm_memLp hM h₂ hk'
    have hq := maxNorm_memLp hM h₂ hk
    have hw : MemLp w 2 μ := hq.sub hp
    have hw₀ : ∀ ω, 0 ≤ w ω := fun ω ↦ sub_nonneg.mpr (by
      rw [maxNorm_succ]; exact le_max_left _ _)
    have hm : StronglyMeasurable[ℱ (k+1)] w :=
      (maxNorm_meas hM _).sub ((maxNorm_meas hM _).mono (ℱ.mono (Nat.le_succ _)))
    have hi : Integrable (fun ω ↦ w ω * ‖M (k+1) ω‖) μ := hw.integrable_mul (memLp_at hM h₂ hk).norm
    have hl := weighted_le (norm_submartingale hM) hk hm hw₀ hi (hw.integrable_mul h₂.norm)
    have step : (∫ ω, maxNorm M (k+1) ω ^ 2 ∂μ) ≤
        ∫ ω, maxNorm M k ω ^ 2 + 2 * (w ω * ‖M (k+1) ω‖) ∂μ := by
      refine integral_mono hq.integrable_sq (hp.integrable_sq.add (hi.const_mul 2)) fun ω ↦ ?_
      simp only [w, Pi.sub_apply, maxNorm_succ]
      rcases le_total ‖M (k+1) ω‖ (maxNorm M k ω) with h|h
      · rw [max_eq_left h]; simp
      · rw [max_eq_right h]; nlinarith [sq_nonneg (maxNorm M k ω - ‖M (k+1) ω‖)]
    rw [integral_add hp.integrable_sq (hi.const_mul 2), integral_const_mul] at step
    have hdiff : (∫ ω, w ω * ‖M n ω‖ ∂μ) = (∫ ω, maxNorm M (k+1) ω * ‖M n ω‖ ∂μ) -
        ∫ ω, maxNorm M k ω * ‖M n ω‖ ∂μ := by
      simp only [w, Pi.sub_apply, sub_mul]
      exact integral_sub (hq.integrable_mul h₂.norm) (hp.integrable_mul h₂.norm)
    rw [hdiff] at hl
    linarith [ih hk']

/-- Doob (1953), squared maximal inequality. Only the terminal value needs
a second moment. The argument works in any real Banach space. -/
theorem doob_L2 (hM : Martingale M ℱ μ) (h₂ : MemLp (M n) 2 μ) :
    (∫ ω, maxNorm M n ω ^ 2 ∂μ) ≤ 4 * ∫ ω, ‖M n ω‖ ^ 2 ∂μ := by
  have hp := maxNorm_memLp hM h₂ le_rfl
  have hi := hp.integrable_mul h₂.norm
  have hj := h₂.norm.integrable_sq
  have hl : (∫ ω, 4 * (maxNorm M n ω * ‖M n ω‖) ∂μ) ≤
      ∫ ω, maxNorm M n ω ^ 2 + 4 * ‖M n ω‖ ^ 2 ∂μ :=
    integral_mono (hi.const_mul 4) (hp.integrable_sq.add (hj.const_mul 4))
      (fun ω ↦ by nlinarith [sq_nonneg (maxNorm M n ω - 2 * ‖M n ω‖)])
  rw [integral_const_mul, integral_add hp.integrable_sq (hj.const_mul 4),
    integral_const_mul] at hl
  linarith [record_bound hM h₂ le_rfl]

theorem doob_L2_real {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) (h₂ : MemLp (X n) 2 μ) :
    (∫ ω, ((range (n+1)).sup' nonempty_range_add_one fun k ↦ |X k ω|) ^ 2 ∂μ) ≤
      4 * ∫ ω, X n ω ^ 2 ∂μ := by
  simpa only [maxNorm, Real.norm_eq_abs, sq_abs] using doob_L2 hX h₂

/-- Optional sampling followed by conditional Jensen. -/
theorem stopped_second_moment (hM : Martingale M ℱ μ) (h₂ : MemLp (M n) 2 μ)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ n) :
    (∫ ω, ‖stoppedValue M τ ω‖ ^ 2 ∂μ) ≤ ∫ ω, ‖M n ω‖ ^ 2 ∂μ := by
  have he := hM.stoppedValue_ae_eq_condExp_of_le_const hτ hb
  have hi : Integrable (fun ω ↦ ‖M n ω‖ ^ (2 : ℝ)) μ := by
    simpa using h₂.norm.integrable_sq
  refine (integral_congr_ae (he.fun_comp (fun x ↦ ‖x‖ ^ 2))).le.trans ?_
  simpa using integral_norm_condExp_rpow_le (m := hτ.measurableSpace) (by norm_num) hi

omit [NormedSpace ℝ H] [CompleteSpace H] [IsFiniteMeasure μ] in
private lemma stopped_max_le (M : ℕ → Ω → H) {τ : Ω → WithTop ℕ}
    (hb : ∀ ω, τ ω ≤ n) (ω : Ω) : stoppedValue (maxNorm M) τ ω ≤ maxNorm M n ω :=
  sup'_le nonempty_range_add_one _ (fun _ hk ↦ norm_le_maxNorm M
    ((Nat.le_of_lt_succ (mem_range.mp hk)).trans (WithTop.untopA_le (hb ω))) ω)

omit [IsFiniteMeasure μ] in
theorem stopped_max_memLp (hM : Martingale M ℱ μ) (h₂ : MemLp (M n) 2 μ)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ n) :
    MemLp (stoppedValue (maxNorm M) τ) 2 μ := by
  have ha : StronglyAdapted ℱ (maxNorm M) := maxNorm_meas hM
  have hm := stronglyMeasurable_stoppedValue_of_le ha.isStronglyProgressive_of_discrete hτ hb
  refine (maxNorm_memLp hM h₂ le_rfl).mono' (hm.mono (ℱ.le n)).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ stoppedValue (maxNorm M) τ ω
    from maxNorm_nonneg _ _ _)]
  exact stopped_max_le M hb ω

/-- The maximum through a bounded stopping time is dominated pathwise by
the maximum through its deterministic upper bound. -/
theorem doob_L2_stopped (hM : Martingale M ℱ μ) (h₂ : MemLp (M n) 2 μ)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ n) :
    (∫ ω, stoppedValue (maxNorm M) τ ω ^ 2 ∂μ) ≤ 4 * ∫ ω, ‖M n ω‖ ^ 2 ∂μ :=
  (integral_mono (stopped_max_memLp hM h₂ hτ hb).integrable_sq
    (maxNorm_memLp hM h₂ le_rfl).integrable_sq (fun ω ↦
      pow_le_pow_left₀ (maxNorm_nonneg _ _ _) (stopped_max_le M hb ω) 2)).trans (doob_L2 hM h₂)

end Doob

section Orthogonality

variable [IsFiniteMeasure μ] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {M : ℕ → Ω → H} {n : ℕ}

/-- The cross term between a martingale and its next increment vanishes. -/
theorem orthogonal_increment (hM : Martingale M ℱ μ) (h₂ : MemLp (M (n+1)) 2 μ) :
    (∫ ω, ⟪M n ω, M (n+1) ω - M n ω⟫ ∂μ) = 0 := by
  let D := M (n+1) - M n
  have hp := memLp_at hM h₂ (Nat.le_succ n)
  have hd : MemLp D 2 μ := h₂.sub hp
  have hi : Integrable (fun ω ↦ ⟪M n ω, D ω⟫) μ :=
    (hp.norm.integrable_mul hd.norm).mono'
      (hp.aestronglyMeasurable.inner hd.aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ norm_inner_le_norm _ _)
  have he : μ[D | ℱ n] =ᵐ[μ] 0 := by
    refine (condExp_sub (hM.integrable _) (hM.integrable _) _).trans ?_
    filter_upwards [hM.condExp_ae_eq (Nat.le_succ n), hM.condExp_ae_eq (le_refl n)]
      with ω ha hb
    simp only [Pi.sub_apply, ha, hb, sub_self, Pi.zero_apply]
  have hu := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
    (hM.stronglyMeasurable n) (g := D) hi (hd.integrable (by norm_num))
  rw [← integral_condExp (ℱ.le n)]
  refine (integral_congr_ae hu).trans ?_
  have hz : (fun ω ↦ innerSL ℝ (M n ω) (μ[D | ℱ n] ω)) =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [he] with ω h using by simp [h]
  rw [integral_congr_ae hz]
  simp

theorem second_moment_eq_sum (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (h₂ : MemLp (M n) 2 μ) :
    (∫ ω, ‖M n ω‖ ^ 2 ∂μ) = ∑ k ∈ range n, ∫ ω, ‖M (k+1) ω - M k ω‖ ^ 2 ∂μ := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have hp := memLp_at hM h₂ (Nat.le_succ n)
    have hd := h₂.sub hp
    have hi : Integrable (fun ω ↦ ⟪M n ω, M (n+1) ω - M n ω⟫) μ :=
      (hp.norm.integrable_mul hd.norm).mono'
        (hp.aestronglyMeasurable.inner hd.aestronglyMeasurable)
        (ae_of_all _ fun _ ↦ norm_inner_le_norm _ _)
    rw [sum_range_succ, ← ih hp]
    have he (ω : Ω) : ‖M (n+1) ω‖ ^ 2 = ‖M n ω‖ ^ 2 +
        2 * ⟪M n ω, M (n+1) ω - M n ω⟫ + ‖M (n+1) ω - M n ω‖ ^ 2 := by
      rw [← norm_add_sq_real, add_sub_cancel]
    simp_rw [he]
    have hi' : Integrable (fun ω ↦ ‖M n ω‖ ^ 2 + 2 * ⟪M n ω, M (n+1) ω - M n ω⟫) μ :=
      hp.norm.integrable_sq.add (hi.const_mul 2)
    have hd' : Integrable (fun ω ↦ ‖M (n+1) ω - M n ω‖ ^ 2) μ := hd.norm.integrable_sq
    rw [integral_add hi' hd',
      integral_add hp.norm.integrable_sq (hi.const_mul 2), integral_const_mul,
      orthogonal_increment hM h₂, mul_zero, add_zero]

theorem doob_L2_increments (hM : Martingale M ℱ μ) (h₀ : M 0 = 0) (h₂ : MemLp (M n) 2 μ) :
    (∫ ω, maxNorm M n ω ^ 2 ∂μ) ≤
      4 * ∑ k ∈ range n, ∫ ω, ‖M (k+1) ω - M k ω‖ ^ 2 ∂μ := by
  rw [← second_moment_eq_sum hM h₀ h₂]
  exact doob_L2 hM h₂

end Orthogonality

section Exponentials

variable {M V : ℕ → Ω → ℝ} {l a : ℝ}

/-- Difference over the step from `k` to `k+1`. -/
def diff (M : ℕ → Ω → ℝ) (k : ℕ) := M (k+1) - M k

/-- The exponential test process with compensator `a V`. -/
def test (M V : ℕ → Ω → ℝ) (l a : ℝ) (k : ℕ) (ω : Ω) :=
  exp (l * M k ω - a * V k ω)

private lemma diff_int (hM : Martingale M ℱ μ) (k : ℕ) : Integrable (diff M k) μ :=
  (hM.integrable _).sub (hM.integrable _)

private lemma diff_centered (hM : Martingale M ℱ μ) (k : ℕ) :
    μ[diff M k | ℱ k] =ᵐ[μ] 0 := by
  refine (condExp_sub (hM.integrable _) (hM.integrable _) _).trans ?_
  filter_upwards [hM.condExp_ae_eq (Nat.le_succ k), hM.condExp_ae_eq (le_refl k)]
    with ω ha hb
  simp only [Pi.sub_apply, ha, hb, sub_self, Pi.zero_apply]

variable [IsProbabilityMeasure μ]

private lemma exp_int_of_le {D : Ω → ℝ} (hd : Integrable D μ) {u : ℝ}
    (hb : ∀ᵐ ω ∂μ, l * D ω ≤ u) : Integrable (fun ω ↦ exp (l * D ω)) μ := by
  refine (integrable_const (exp u)).mono'
    (hd.aemeasurable.const_mul l).exp.aestronglyMeasurable ?_
  filter_upwards [hb] with ω h
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr h

/-- Taking conditional expectations removes the linear term of a majorant. -/
private lemma cond_majorant (hM : Martingale M ℱ μ) (k : ℕ) {Y Z : Ω → ℝ}
    (hi : Integrable Y μ) (hz : Integrable Z μ) (r d q : ℝ)
    (h : ∀ᵐ ω ∂μ, Y ω ≤ r + d * diff M k ω + q * Z ω) :
    ∀ᵐ ω ∂μ, μ[Y | ℱ k] ω ≤ r + q * μ[Z | ℱ k] ω := by
  let R : Ω → ℝ := fun _ ↦ r
  have hr : Integrable R μ := integrable_const _
  have hd : Integrable (d • diff M k) μ := (diff_int hM k).const_mul d
  have hq : Integrable (q • Z) μ := hz.const_mul q
  have hm := condExp_mono (m := ℱ k) hi ((hr.add hd).add hq) h
  filter_upwards [hm, condExp_add (hr.add hd) hq (ℱ k), condExp_add hr hd (ℱ k),
    condExp_smul (μ := μ) d (diff M k) (ℱ k), condExp_smul (μ := μ) q Z (ℱ k),
    diff_centered hM k] with ω h₁ h₂ h₃ h₄ h₅ h₆
  refine h₁.trans_eq ?_
  rw [h₂, Pi.add_apply, h₃, Pi.add_apply, h₄, h₅, Pi.smul_apply, Pi.smul_apply, h₆]
  simp [R, condExp_const (ℱ.le k)]

private lemma exp_int (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hi : ∀ k (r : ℝ), 0 ≤ r → Integrable (fun ω ↦ exp (r * l * diff M k ω)) μ)
    (k : ℕ) (r : ℝ) (hr : 0 ≤ r) : Integrable (fun ω ↦ exp (r * l * M k ω)) μ := by
  induction k generalizing r with
  | zero => simp [h₀]
  | succ k ih =>
    have mul₂ {X : Ω → ℝ} (hm : Integrable X μ)
        (h : Integrable (fun ω ↦ exp (2 * r * l * X ω)) μ) :
        MemLp (fun ω ↦ exp (r * l * X ω)) 2 μ := by
      apply (memLp_two_iff_integrable_sq
        (hm.aemeasurable.const_mul (r*l)).exp.aestronglyMeasurable).mpr
      exact h.congr (ae_of_all _ fun ω ↦ by simp only [sq, ← exp_add]; ring_nf)
    have hh := (mul₂ (hM.integrable k) (ih (2*r) (by positivity))).integrable_mul
      (mul₂ (diff_int hM k) (hi k (2*r) (by positivity)))
    exact hh.congr (ae_of_all _ fun ω ↦ by
      simp only [Pi.mul_apply, diff, Pi.sub_apply, ← exp_add]; ring_nf)

/-- Conditional MGF bounds with a predictable increasing clock give a
supermartingale. Integrability follows from the increment MGFs along the ray. -/
theorem test_supermartingale (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hv : V 0 = 0) (hp : ∀ k, StronglyMeasurable[ℱ k] (V (k+1)))
    (hn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ V k ω) (ha : 0 ≤ a)
    (hi : ∀ k (r : ℝ), 0 ≤ r → Integrable (fun ω ↦ exp (r * l * diff M k ω)) μ)
    (hg : ∀ k, ∀ᵐ ω ∂μ, μ[fun x ↦ exp (l * diff M k x) | ℱ k] ω ≤
      exp (a * (V (k+1) ω - V k ω))) :
    Supermartingale (test M V l a) ℱ μ := by
  have hm : StronglyAdapted ℱ (test M V l a) := by
    intro k
    have hV : StronglyMeasurable[ℱ k] (V k) := by
      cases k with
      | zero => rw [hv]; exact stronglyMeasurable_const
      | succ k => exact (hp k).mono (ℱ.mono (Nat.le_succ k))
    exact (((hM.stronglyMeasurable k).measurable.const_mul l).sub
      (hV.measurable.const_mul a)).exp.stronglyMeasurable
  have hint (k : ℕ) : Integrable (test M V l a k) μ := by
    refine (exp_int hM h₀ hi k 1 zero_le_one).mono'
      ((hm k).mono (ℱ.le k)).aestronglyMeasurable ?_
    filter_upwards [hn k] with ω h
    rw [test, Real.norm_eq_abs, abs_of_pos (exp_pos _), one_mul]
    exact exp_le_exp.mpr (sub_le_self _ (mul_nonneg ha h))
  refine supermartingale_nat hm hint fun k ↦ ?_
  let X := fun ω ↦ exp (l * M k ω - a * V (k+1) ω)
  let Y := fun ω ↦ exp (l * diff M k ω)
  have hx : StronglyMeasurable[ℱ k] X :=
    (((hM.stronglyMeasurable k).measurable.const_mul l).sub
      ((hp k).measurable.const_mul a)).exp.stronglyMeasurable
  have hy : Integrable Y μ := by simpa only [one_mul] using hi k 1 zero_le_one
  have he : test M V l a (k+1) = X * Y := by
    funext ω
    simp only [test, X, Y, Pi.mul_apply, diff, Pi.sub_apply, ← exp_add]
    ring_nf
  rw [he]
  have hxy : Integrable (X * Y) μ := he ▸ hint (k+1)
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hx hxy hy, hg k] with ω h₁ h₂
  rw [h₁, Pi.mul_apply]
  refine (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans_eq ?_
  unfold test
  rw [← exp_add]
  ring_nf

private lemma crossing (hE : Supermartingale (test M V l a) ℱ μ)
    (h₀ : M 0 = 0) (hv : V 0 = 0) (hl : 0 ≤ l) (ha : 0 ≤ a) (t v : ℝ) :
    μ.real {ω | ∃ k, t ≤ M k ω ∧ V k ω ≤ v} ≤ exp (a * v - l * t) := by
  have hu := ville hE (fun _ _ ↦ (exp_pos _).le) (exp_pos (l*t-a*v))
  have he : test M V l a 0 = fun _ ↦ 1 := by ext; simp [test, h₀, hv]
  rw [he, integral_const, probReal_univ, one_smul, one_div, ← exp_neg, neg_sub] at hu
  refine le_trans (measureReal_mono ?_) hu
  rintro ω ⟨k, ht, hb⟩
  exact ⟨k, exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left ht hl)
    (mul_le_mul_of_nonneg_left hb ha))⟩

private lemma two_sided {t p : ℝ} {A : ℕ → Ω → Prop}
    (h₁ : μ.real {ω | ∃ k, t ≤ M k ω ∧ A k ω} ≤ p)
    (h₂ : μ.real {ω | ∃ k, t ≤ -M k ω ∧ A k ω} ≤ p) :
    μ.real {ω | ∃ k, t ≤ |M k ω| ∧ A k ω} ≤ 2 * p := by
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  rintro ω ⟨k, hk, ha⟩
  rcases le_total 0 (M k ω) with h|h
  · exact Or.inl ⟨k, by rwa [abs_of_nonneg h] at hk, ha⟩
  · exact Or.inr ⟨k, by rwa [abs_of_nonpos h] at hk, ha⟩

end Exponentials

section Azuma

variable [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} {c : ℕ → ℝ} {t : ℝ}

/-- Deterministic variance proxy for bounded differences. -/
def varianceProxy (c : ℕ → ℝ) (n : ℕ) := ∑ k ∈ range n, c k ^ 2

private lemma proxy_mono (c : ℕ → ℝ) : Monotone (varianceProxy c) :=
  monotone_nat_of_le_succ fun n ↦ by
    unfold varianceProxy
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)

private lemma exp_secant {x b : ℝ} (h : |x| ≤ b) (l : ℝ) :
    exp (l*x) ≤ cosh (l*b) + sinh (l*b) / b * x := by
  by_cases hz : b = 0
  · have he := abs_nonpos_iff.mp (h.trans_eq hz)
    simp [hz, he]
  have hp : 0 < b := lt_of_le_of_ne ((abs_nonneg _).trans h) (Ne.symm hz)
  have hd : |x / b| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    exact h
  have hu := Real.exp_mul_le_cosh_add_mul_sinh hd (l*b)
  rw [show x / b * (l*b) = l * x by field_simp] at hu
  exact hu.trans_eq (by ring)

/-- Conditional Hoeffding lemma for an increment in the symmetric interval. -/
theorem conditional_hoeffding (hM : Martingale M ℱ μ) (k : ℕ) {b : ℝ}
    (hb : ∀ᵐ ω ∂μ, |diff M k ω| ≤ b) (l : ℝ) :
    ∀ᵐ ω ∂μ, μ[fun x ↦ exp (l * diff M k x) | ℱ k] ω ≤ exp (l^2 / 2 * b^2) := by
  have hi := exp_int_of_le (l := l) (u := |l| * b) (diff_int hM k) (by
    filter_upwards [hb] with ω h
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr))
  have hm := cond_majorant hM k hi (integrable_const (0 : ℝ)) (cosh (l*b))
    (sinh (l*b) / b) 0 (by
      filter_upwards [hb] with ω h
      simpa only [zero_mul, add_zero] using exp_secant h l)
  filter_upwards [hm] with ω h
  rw [zero_mul, add_zero] at h
  exact h.trans ((Real.cosh_le_exp_half_sq _).trans_eq (by ring_nf))

/-- Conditional sub-Gaussian MGFs with deterministic variance proxies. -/
theorem subgaussian_test (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hi : ∀ k (l : ℝ), Integrable (fun ω ↦ exp (l * diff M k ω)) μ)
    (hg : ∀ k (l : ℝ), ∀ᵐ ω ∂μ, μ[fun x ↦ exp (l * diff M k x) | ℱ k] ω ≤
      exp (l^2 / 2 * c k^2)) (l : ℝ) :
    Supermartingale (test M (fun k _ ↦ varianceProxy c k) l (l^2/2)) ℱ μ := by
  refine test_supermartingale hM h₀ (by ext; simp [varianceProxy])
    (fun _ ↦ stronglyMeasurable_const) (fun k ↦ ae_of_all _ (fun _ ↦
      sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity) (fun k r _ ↦ hi k (r*l)) ?_
  intro k
  simpa only [varianceProxy, sum_range_succ, add_sub_cancel_left] using hg k l

theorem azuma_test (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, |diff M k ω| ≤ c k) (l : ℝ) :
    Supermartingale (test M (fun k _ ↦ varianceProxy c k) l (l^2/2)) ℱ μ := by
  refine subgaussian_test hM h₀ ?_ (fun k ↦ conditional_hoeffding hM k (hb k)) l
  intro k u
  refine exp_int_of_le (u := |u| * c k) (diff_int hM k) ?_
  filter_upwards [hb k] with ω h
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

/-- Azuma (1967), with a maximum over the entire time interval. -/
theorem azuma_max (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, |diff M k ω| ≤ c k) (ht : 0 ≤ t) (n : ℕ) :
    μ.real {ω | ∃ k ≤ n, t ≤ M k ω} ≤ exp (-t^2 / (2 * varianceProxy c n)) := by
  have hv : 0 ≤ varianceProxy c n := sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hv.eq_or_lt with he|hp
  · rw [← he, mul_zero, div_zero, exp_zero]
    exact measureReal_le_one
  have h := crossing (azuma_test hM h₀ hb (t / varianceProxy c n)) h₀
    (by ext; simp [varianceProxy]) (by positivity) (by positivity) t (varianceProxy c n)
  refine le_trans (measureReal_mono ?_) (h.trans_eq ?_)
  · rintro ω ⟨k, hk, hx⟩
    exact ⟨k, hx, proxy_mono c hk⟩
  · congr 1
    field_simp
    ring

private lemma diff_neg (M : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    diff (-M) k ω = -diff M k ω := by
  simp only [diff, Pi.sub_apply, Pi.neg_apply]
  ring

theorem azuma_max_two_sided (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, |diff M k ω| ≤ c k) (ht : 0 ≤ t) (n : ℕ) :
    μ.real {ω | ∃ k ≤ n, t ≤ |M k ω|} ≤ 2 * exp (-t^2 / (2 * varianceProxy c n)) := by
  have hn := azuma_max hM.neg (by simp [h₀]) (c := c)
    (by simpa only [diff_neg, abs_neg] using hb) ht n
  have hp := azuma_max hM h₀ hb ht n
  simp only [Pi.neg_apply] at hn
  simpa only [and_comm] using two_sided (M := M) (A := fun k _ ↦ k ≤ n)
    (t := t) (p := exp (-t^2 / (2 * varianceProxy c n)))
    (by simpa only [and_comm] using hp) (by simpa only [and_comm] using hn)

theorem azuma (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, |diff M k ω| ≤ c k) (ht : 0 ≤ t) (n : ℕ) :
    μ.real {ω | t ≤ M n ω} ≤ exp (-t^2 / (2 * varianceProxy c n)) := by
  refine le_trans (measureReal_mono ?_) (azuma_max hM h₀ hb ht n)
  exact fun _ h ↦ ⟨n, le_rfl, h⟩

theorem azuma_two_sided (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, |diff M k ω| ≤ c k) (ht : 0 ≤ t) (n : ℕ) :
    μ.real {ω | t ≤ |M n ω|} ≤ 2 * exp (-t^2 / (2 * varianceProxy c n)) := by
  refine le_trans (measureReal_mono ?_) (azuma_max_two_sided hM h₀ hb ht n)
  exact fun _ h ↦ ⟨n, le_rfl, h⟩

end Azuma

section Bennett

/-- Exponential remainder. -/
def phi (u : ℝ) := exp u - u - 1

/-- Bennett's rate function. -/
def bennett (u : ℝ) := (1+u) * log (1+u) - u

private lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  unfold phi
  linarith [add_one_le_exp x]

private def remainder (x : ℝ) := ∫ s in (0:ℝ)..1, (1-s) * exp (s*x)

private lemma phi_eq (x : ℝ) : phi x = x^2 * remainder x := by
  have hd (s : ℝ) : HasDerivAt (fun u ↦ ((1-u)*x+1) * exp (u*x))
      (x^2 * ((1-s) * exp (s*x))) s := by
    convert! ((((hasDerivAt_id' s).const_sub 1).mul_const x).add_const 1).mul
      ((hasDerivAt_id' s).mul_const x).exp using 1
    ring
  unfold remainder
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [phi]
  ring

/-- The integral remainder is increasing, including on the negative half-line. -/
private lemma exp_majorant {x b l : ℝ} (hx : x ≤ b) (hb : 0 < b) (hl : 0 ≤ l) :
    exp (l*x) ≤ 1 + l*x + phi (l*b) / b^2 * x^2 := by
  have h : remainder (l*x) ≤ remainder (l*b) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro s hs
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx hl) hs.1)) (sub_nonneg.mpr hs.2)
  have hr : phi (l*x) ≤ phi (l*b) / b^2 * x^2 := by
    rw [phi_eq, phi_eq]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg (l*x))).trans_eq ?_
    field_simp
  unfold phi at *
  linarith

private lemma nonneg_by_deriv {f g : ℝ → ℝ} (h₀ : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → HasDerivAt f (g x) x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hg x (interior_subset hx))
  exact fun x hx ↦ h₀.symm.le.trans (hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

/-- The rational lower bound converting Bennett's exponent to Bernstein's. -/
theorem bernstein_le_bennett {x : ℝ} (hx : 0 ≤ x) :
    x^2 / (2 * (1 + x/3)) ≤ bennett x := by
  let g := fun y : ℝ ↦ log (1+y) - 3/2 + 27/(2*(3+y)^2)
  have hg : ∀ y, 0 ≤ y → 0 ≤ g y := by
    apply nonneg_by_deriv (g := fun y ↦ 1/(1+y) - 27/(3+y)^3)
    · norm_num [g]
    · intro y hy
      have h1 := (hasDerivAt_id' y).const_add 1
      have h3 := (hasDerivAt_id' y).const_add 3
      unfold g
      convert! ((h1.log (by positivity)).sub_const (3/2)).add
        ((hasDerivAt_const y (27 : ℝ)).div ((h3.pow 2).const_mul 2) (by simp only [Pi.pow_apply]; positivity)) using 1
      simp only [Pi.pow_apply]
      field_simp
      ring
    · intro y hy
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_nonneg hy 3]
  refine sub_nonneg.mp (nonneg_by_deriv (f := fun y ↦ bennett y - y^2 / (2 * (1 + y/3)))
    (by norm_num [bennett]) ?_ hg x hx)
  intro y hy
  have hi := hasDerivAt_id' y
  have h1 := hi.const_add 1
  unfold bennett g
  convert! ((h1.mul (h1.log (by positivity))).sub hi).sub
    ((hi.pow 2).div (((hi.div_const 3).const_add 1).const_mul 2) (by positivity)) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

end Bennett

section Freedman

variable {M : ℕ → Ω → ℝ} {l b t v : ℝ}

/-- Predictable quadratic variation, indexed by the number of completed steps. -/
def variation (μ : Measure Ω) (ℱ : Filtration ℕ m0) (M : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :=
  ∑ j ∈ range k, μ[fun x ↦ diff M j x ^ 2 | ℱ j] ω

private lemma variation_zero : variation μ ℱ M 0 = 0 := by ext; simp [variation]

private lemma variation_pred (k : ℕ) :
    StronglyMeasurable[ℱ k] (variation μ ℱ M (k+1)) := by
  unfold variation
  exact Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
    stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_of_lt_succ (mem_range.mp hj)))

theorem variation_mono :
    ∀ᵐ ω ∂μ, Monotone (fun k ↦ variation μ ℱ M k ω) := by
  have h (k : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ μ[fun x ↦ diff M k x ^ 2 | ℱ k] ω :=
    condExp_nonneg (ae_of_all μ fun _ ↦ sq_nonneg _)
  filter_upwards [ae_all_iff.mpr h] with ω hw
  apply monotone_nat_of_le_succ
  intro k
  simp only [variation, sum_range_succ]
  exact le_add_of_nonneg_right (hw k)

private lemma variation_neg (μ : Measure Ω) (ℱ : Filtration ℕ m0) (M : ℕ → Ω → ℝ) :
    variation μ ℱ (-M) = variation μ ℱ M := by
  ext k ω
  simp only [variation, diff_neg, neg_sq]

variable [IsProbabilityMeasure μ]

/-- Conditional Bennett MGF bound. Only the upper tail of the difference
needs to be bounded. Its second moment must be finite. -/
theorem conditional_bernstein (hM : Martingale M ℱ μ) (hb : 0 < b) (hl : 0 ≤ l)
    (k : ℕ) (hd : ∀ᵐ ω ∂μ, diff M k ω ≤ b) (h₂ : MemLp (diff M k) 2 μ) :
    ∀ᵐ ω ∂μ, μ[fun x ↦ exp (l * diff M k x) | ℱ k] ω ≤
      exp (phi (l*b) / b^2 * μ[fun x ↦ diff M k x ^ 2 | ℱ k] ω) := by
  have hi := exp_int_of_le (l := l) (u := l*b) (diff_int hM k)
    (hd.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hl)
  have hg := cond_majorant hM k hi h₂.integrable_sq 1 l (phi (l*b) / b^2)
    (hd.mono fun _ h ↦ exp_majorant h hb hl)
  filter_upwards [hg] with ω h
  exact h.trans (by rw [add_comm]; exact add_one_le_exp _)

theorem freedman_test (hM : Martingale M ℱ μ) (h₀ : M 0 = 0) (hb : 0 < b)
    (hd : ∀ k, ∀ᵐ ω ∂μ, diff M k ω ≤ b) (h₂ : ∀ k, MemLp (diff M k) 2 μ)
    (hl : 0 ≤ l) :
    Supermartingale (test M (variation μ ℱ M) l (phi (l*b) / b^2)) ℱ μ := by
  refine test_supermartingale hM h₀ variation_zero variation_pred ?_
    (div_nonneg (phi_nonneg _) (sq_nonneg _)) ?_ ?_
  · intro k
    filter_upwards [variation_mono (μ := μ) (ℱ := ℱ) (M := M)] with ω h
    simpa only [variation_zero, Pi.zero_apply] using h (Nat.zero_le k)
  · intro k r hr
    exact exp_int_of_le (u := r*l*b) (diff_int hM k)
      ((hd k).mono fun _ h ↦ mul_le_mul_of_nonneg_left h (mul_nonneg hr hl))
  · intro k
    simpa only [variation, sum_range_succ, add_sub_cancel_left] using
      conditional_bernstein hM hb hl k (hd k) (h₂ k)

private lemma bennett_optimum (hb : 0 < b) (ht : 0 ≤ t) (hv : 0 < v) :
    let l := log (1+b*t/v) / b
    phi (l*b) / b^2 * v - l*t = -(v / b^2) * bennett (b*t/v) := by
  dsimp only
  unfold phi bennett
  rw [div_mul_cancel₀ _ hb.ne', exp_log (by positivity)]
  field_simp
  ring

/-- Freedman (1975) with Bennett's exponent, simultaneously over all times. -/
theorem freedman_bennett_anytime (hM : Martingale M ℱ μ) (h₀ : M 0 = 0) (hb : 0 < b)
    (hd : ∀ k, ∀ᵐ ω ∂μ, diff M k ω ≤ b) (h₂ : ∀ k, MemLp (diff M k) 2 μ)
    (ht : 0 ≤ t) (hv : 0 < v) :
    μ.real {ω | ∃ k, t ≤ M k ω ∧ variation μ ℱ M k ω ≤ v} ≤
      exp (-(v / b^2) * bennett (b*t/v)) := by
  have hl : 0 ≤ log (1+b*t/v) / b :=
    div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) hb.le
  exact (crossing (freedman_test hM h₀ hb hd h₂ hl) h₀ variation_zero hl
    (div_nonneg (phi_nonneg _) (sq_nonneg _)) t v).trans_eq (congrArg exp (bennett_optimum hb ht hv))

theorem freedman_bennett (hM : Martingale M ℱ μ) (h₀ : M 0 = 0) (hb : 0 < b)
    (hd : ∀ k, ∀ᵐ ω ∂μ, diff M k ω ≤ b) (h₂ : ∀ k, MemLp (diff M k) 2 μ)
    (ht : 0 ≤ t) (hv : 0 < v) (n : ℕ) :
    μ.real {ω | ∃ k ≤ n, t ≤ M k ω ∧ variation μ ℱ M k ω ≤ v} ≤
      exp (-(v / b^2) * bennett (b*t/v)) := by
  refine le_trans (measureReal_mono ?_) (freedman_bennett_anytime hM h₀ hb hd h₂ ht hv)
  exact fun _ ⟨k, _, h⟩ ↦ ⟨k, h⟩

theorem freedman_anytime (hM : Martingale M ℱ μ) (h₀ : M 0 = 0) (hb : 0 < b)
    (hd : ∀ k, ∀ᵐ ω ∂μ, diff M k ω ≤ b) (h₂ : ∀ k, MemLp (diff M k) 2 μ)
    (ht : 0 ≤ t) (hv : 0 < v) :
    μ.real {ω | ∃ k, t ≤ M k ω ∧ variation μ ℱ M k ω ≤ v} ≤
      exp (-t^2 / (2 * (v + b*t/3))) := by
  refine (freedman_bennett_anytime hM h₀ hb hd h₂ ht hv).trans (exp_le_exp.mpr ?_)
  refine (mul_le_mul_of_nonpos_left (bernstein_le_bennett (x := b*t/v) (by positivity))
    (neg_nonpos.mpr (by positivity : 0 ≤ v / b^2))).trans_eq ?_
  field_simp

/-- Simultaneous crossing of the level and variance constraints at the same time. -/
theorem freedman (hM : Martingale M ℱ μ) (h₀ : M 0 = 0) (hb : 0 < b)
    (hd : ∀ k, ∀ᵐ ω ∂μ, diff M k ω ≤ b) (h₂ : ∀ k, MemLp (diff M k) 2 μ)
    (ht : 0 ≤ t) (hv : 0 < v) (n : ℕ) :
    μ.real {ω | ∃ k ≤ n, t ≤ M k ω ∧ variation μ ℱ M k ω ≤ v} ≤
      exp (-t^2 / (2 * (v + b*t/3))) := by
  refine le_trans (measureReal_mono ?_) (freedman_anytime hM h₀ hb hd h₂ ht hv)
  exact fun _ ⟨k, _, h⟩ ↦ ⟨k, h⟩

theorem freedman_two_sided_anytime (hM : Martingale M ℱ μ) (h₀ : M 0 = 0) (hb : 0 < b)
    (hd : ∀ k, ∀ᵐ ω ∂μ, |diff M k ω| ≤ b) (ht : 0 ≤ t) (hv : 0 < v) :
    μ.real {ω | ∃ k, t ≤ |M k ω| ∧ variation μ ℱ M k ω ≤ v} ≤
      2 * exp (-t^2 / (2 * (v + b*t/3))) := by
  have one {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ) (hx : X 0 = 0)
      (h : ∀ k, ∀ᵐ ω ∂μ, |diff X k ω| ≤ b) :=
    freedman_anytime hX hx hb (fun k ↦ (h k).mono fun _ e ↦ (le_abs_self _).trans e)
      (fun k ↦ (memLp_const b).mono' (diff_int hX k).aestronglyMeasurable
        (by simpa only [Real.norm_eq_abs] using h k)) ht hv
  have hn := one hM.neg (by simp [h₀]) (by simpa only [diff_neg, abs_neg] using hd)
  rw [variation_neg] at hn
  exact two_sided (A := fun k ω ↦ variation μ ℱ M k ω ≤ v) (one hM h₀ hd) hn

theorem freedman_two_sided (hM : Martingale M ℱ μ) (h₀ : M 0 = 0) (hb : 0 < b)
    (hd : ∀ k, ∀ᵐ ω ∂μ, |diff M k ω| ≤ b) (ht : 0 ≤ t) (hv : 0 < v) (n : ℕ) :
    μ.real {ω | ∃ k ≤ n, t ≤ |M k ω| ∧ variation μ ℱ M k ω ≤ v} ≤
      2 * exp (-t^2 / (2 * (v + b*t/3))) := by
  refine le_trans (measureReal_mono ?_) (freedman_two_sided_anytime hM h₀ hb hd ht hv)
  exact fun _ ⟨k, _, h⟩ ↦ ⟨k, h⟩

private lemma variation_budget {n : ℕ} (hw : ∀ᵐ ω ∂μ, variation μ ℱ M n ω ≤ v)
    (X : ℕ → Ω → ℝ) (t : ℝ) :
    μ.real {ω | ∃ k ≤ n, t ≤ X k ω} ≤
      μ.real {ω | ∃ k, t ≤ X k ω ∧ variation μ ℱ M k ω ≤ v} := by
  apply prob_mono_ae
  filter_upwards [hw, variation_mono (μ := μ) (ℱ := ℱ) (M := M)] with ω hw' hm
  rintro ⟨k, hk, hx⟩
  exact ⟨k, hx, (hm hk).trans hw'⟩

theorem freedman_of_variation_le (hM : Martingale M ℱ μ) (h₀ : M 0 = 0) (hb : 0 < b)
    (hd : ∀ k, ∀ᵐ ω ∂μ, diff M k ω ≤ b) (h₂ : ∀ k, MemLp (diff M k) 2 μ)
    (ht : 0 ≤ t) (hv : 0 < v) {n : ℕ} (hw : ∀ᵐ ω ∂μ, variation μ ℱ M n ω ≤ v) :
    μ.real {ω | ∃ k ≤ n, t ≤ M k ω} ≤ exp (-t^2 / (2 * (v + b*t/3))) := by
  exact (variation_budget hw M t).trans (freedman_anytime hM h₀ hb hd h₂ ht hv)

theorem freedman_two_sided_of_variation_le (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hb : 0 < b) (hd : ∀ k, ∀ᵐ ω ∂μ, |diff M k ω| ≤ b)
    (ht : 0 ≤ t) (hv : 0 < v) {n : ℕ} (hw : ∀ᵐ ω ∂μ, variation μ ℱ M n ω ≤ v) :
    μ.real {ω | ∃ k ≤ n, t ≤ |M k ω|} ≤ 2 * exp (-t^2 / (2 * (v + b*t/3))) :=
  (variation_budget hw (fun k ω ↦ |M k ω|) t).trans (freedman_two_sided_anytime hM h₀ hb hd ht hv)

end Freedman

section Mixtures

variable [IsProbabilityMeasure μ] {I : Type*} {mI : MeasurableSpace I}
  {ν : Measure I} [SFinite ν] {F : I → ℕ → Ω → ℝ} {w : I → ℝ}

/-- A mixture of nonnegative supermartingales is a supermartingale.
The initial integrable masses control the product integral at every time. -/
theorem mixture (hF : ∀ i, Supermartingale (F i) ℱ μ) (hn : ∀ i, 0 ≤ F i)
    (h₀ : ∀ i ω, F i 0 ω = w i) (hi : Integrable w ν)
    (hm : ∀ k, StronglyMeasurable[(ℱ k).prod mI] (fun p : Ω × I ↦ F p.2 k p.1)) :
    Supermartingale (fun k ω ↦ ∫ i, F i k ω ∂ν) ℱ μ ∧
      ∀ k, ∀ᵐ ω ∂μ, Integrable (fun i ↦ F i k ω) ν := by
  have hj (k : ℕ) : Integrable (fun p : Ω × I ↦ F p.2 k p.1) (μ.prod ν) := by
    have hmeas : StronglyMeasurable (fun p : Ω × I ↦ F p.2 k p.1) :=
      (hm k).mono (MeasurableSpace.prod_mono (ℱ.le k) le_rfl)
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun i ↦ (hF i).integrable _, hi.mono'
        hmeas.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
    refine ae_of_all _ fun i ↦ ?_
    have hle := (hF i).setIntegral_le (Nat.zero_le k) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, show F i 0 = fun _ ↦ w i from funext (h₀ i),
      integral_const, probReal_univ, one_smul] at hle
    have he (ω : Ω) : ‖F i k ω‖ = F i k ω := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn i k ω)]
    simp only [he, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun ω ↦ hn i k ω))]
    exact hle
  have had : StronglyAdapted ℱ (fun k ω ↦ ∫ i, F i k ω ∂ν) := by
    intro k
    let : MeasurableSpace Ω := ℱ k
    exact (hm k).integral_prod_right'
  refine ⟨supermartingale_of_setIntegral_succ_le had
    (fun k ↦ (hj k).integral_prod_left) ?_, fun k ↦ (hj k).prod_right_ae⟩
  intro k s hs
  have hr (j : ℕ) : Integrable (Function.uncurry (fun ω i ↦ F i j ω)) ((μ.restrict s).prod ν) :=
    (hj j).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_integral_swap (hr (k+1)), integral_integral_swap (hr k)]
  exact integral_mono (hr _).integral_prod_right (hr _).integral_prod_right
    (fun i ↦ (hF i).setIntegral_le (Nat.le_succ k) hs)

variable {E : ℕ → ℕ → Ω → ℝ} {p : ℕ → ℝ} {α : ℝ}

/-- A weighted countable family of tests. -/
def discreteMix (p : ℕ → ℝ) (E : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :=
  ∑' i, p i * E i k ω

private lemma count_integral (f : ℕ → ℝ) : (∫ i, f i ∂Measure.count) = ∑' i, f i := by
  by_cases h : Integrable f Measure.count
  · rw [integral_countable h]
    simp [measureReal_def]
  · rw [integral_undef h, tsum_eq_zero_of_not_summable]
    exact fun hs ↦ h (integrable_count_iff.mpr hs.norm)

/-- The exceptional set where the series fails to converge is null. -/
theorem discrete_mixture (hE : ∀ i, Supermartingale (E i) ℱ μ)
    (hn : ∀ i, 0 ≤ E i) (h₀ : ∀ i ω, E i 0 ω = 1)
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) :
    Supermartingale (discreteMix p E) ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ k, Summable (fun i ↦ p i * E i k ω) := by
  let G : ℕ → ℕ → Ω → ℝ := fun i ↦ p i • E i
  have hg (i : ℕ) : Supermartingale (G i) ℱ μ := (hE i).smul_nonneg (hp i)
  have hm (k : ℕ) : StronglyMeasurable[(ℱ k).prod (inferInstance : MeasurableSpace ℕ)]
      (fun x : Ω × ℕ ↦ G x.2 k x.1) :=
    (measurable_from_prod_countable_left fun i ↦ ((hg i).stronglyMeasurable k).measurable
      ).stronglyMeasurable
  obtain ⟨ha, hb⟩ := mixture hg (fun i k ω ↦ mul_nonneg (hp i) (hn i k ω))
    (w := p) (by intros; simp [G, h₀]) (integrable_count_iff.mpr hs.norm) hm
  constructor
  · unfold discreteMix
    simpa only [count_integral, G, Pi.smul_apply, smul_eq_mul] using ha
  · refine ae_all_iff.mpr fun k ↦ ?_
    filter_upwards [hb k] with ω h
    exact (integrable_count_iff.mp h).of_norm

private lemma ville_level {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ)
    (hn : 0 ≤ X) (hi : (∫ ω, X 0 ω ∂μ) ≤ 1) (ha : 0 < α) :
    μ.real {ω | ∃ k, 1 / α ≤ X k ω} ≤ α := by
  refine (ville hX hn (one_div_pos.mpr ha)).trans ?_
  rw [one_div, div_inv_eq_mul]
  exact mul_le_of_le_one_left ha.le hi

theorem discrete_boundary (hE : ∀ i, Supermartingale (E i) ℱ μ)
    (hn : ∀ i, 0 ≤ E i) (h₀ : ∀ i ω, E i 0 ω = 1)
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (hw : ∑' i, p i ≤ 1) (ha : 0 < α) :
    μ.real {ω | ∃ k, 1 / α ≤ ∑' i, p i * E i k ω} ≤ α := by
  refine ville_level (discrete_mixture hE hn h₀ hp hs).1
    (fun k ω ↦ tsum_nonneg fun i ↦ mul_nonneg (hp i) (hn i k ω)) ?_ ha
  simpa [discreteMix, h₀] using hw

/-- Crossing any weighted component forces the mixture to cross.
Choosing `E i` at a sequence of exponential tilts gives a stitched boundary. -/
theorem stitched_boundary (hE : ∀ i, Supermartingale (E i) ℱ μ)
    (hn : ∀ i, 0 ≤ E i) (h₀ : ∀ i ω, E i 0 ω = 1)
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (hw : ∑' i, p i ≤ 1) (ha : 0 < α) :
    μ.real {ω | ∃ k i, 1 / α ≤ p i * E i k ω} ≤ α := by
  refine le_trans (prob_mono_ae ?_) (discrete_boundary hE hn h₀ hp hs hw ha)
  filter_upwards [(discrete_mixture hE hn h₀ hp hs).2] with ω h
  rintro ⟨k, i, hi⟩
  exact ⟨k, hi.trans ((h k).le_tsum i (fun j _ ↦ mul_nonneg (hp j) (hn j k ω)))⟩

end Mixtures

section Normal

/-- Density of the centered normal mixing law with precision `ρ`. -/
def normalWeight (ρ l : ℝ) := (√(π / (ρ/2)))⁻¹ * exp (-(ρ/2) * l^2)

/-- The Gaussian integral after completing the square. -/
theorem normal_integral {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 ≤ v) (x : ℝ) :
    (∫ l : ℝ, normalWeight ρ l * exp (l*x - l^2/2*v)) =
      √(ρ/(v+ρ)) * exp (x^2/(2*(v+ρ))) := by
  have ht : 0 < v + ρ := by positivity
  have he (l : ℝ) : normalWeight ρ l * exp (l*x - l^2/2*v) =
      (√(π / (ρ/2)))⁻¹ * (exp (-((v+ρ)/2) * (l + -(x/(v+ρ)))^2) *
        exp (x^2/(2*(v+ρ)))) := by
    rw [normalWeight, mul_assoc, ← exp_add, ← exp_add]
    congr 2
    field_simp
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_mul_const,
    integral_add_right_eq_self (fun u : ℝ ↦ exp (-((v+ρ)/2) * u^2)) (-(x/(v+ρ))),
    integral_gaussian, ← mul_assoc, inv_mul_eq_div, ← Real.sqrt_div (by positivity)]
  congr 2
  field_simp

variable [IsProbabilityMeasure μ] {M V : ℕ → Ω → ℝ} {ρ α : ℝ}

/-- The exponential tests at opposite tilts force the clock to be nonnegative
almost surely. Indeed, their sum dominates `l²` times the negative part of `V`. -/
theorem clock_nonneg_ae (hV : StronglyAdapted ℱ V)
    (hE : ∀ l, Supermartingale (test M V l (l^2/2)) ℱ μ)
    (h₀ : ∀ l ω, test M V l (l^2/2) 0 ω = 1) (k : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ V k ω := by
  let F := fun l ↦ test M V l (l^2/2) k
  let N := fun ω ↦ max (-(V k ω)) 0
  have hn : 0 ≤ N := fun _ ↦ le_max_right _ _
  have hu (l : ℝ) : (∫ ω, F l ω ∂μ) ≤ 1 := by
    have h := (hE l).setIntegral_le (Nat.zero_le k) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ,
      show test M V l (l^2/2) 0 = fun _ ↦ 1 from funext (h₀ l),
      integral_const, probReal_univ, one_smul] at h
    exact h
  have bound (l : ℝ) (ω : Ω) : l^2 * N ω ≤ F l ω + F (-l) ω := by
    unfold N F test
    rcases le_total 0 (V k ω) with h|h
    · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]; positivity
    · rw [max_eq_left (neg_nonneg.mpr h)]
      linarith [add_one_le_exp (l * M k ω - l^2/2 * V k ω),
        add_one_le_exp (-l * M k ω - (-l)^2/2 * V k ω)]
  have hi (l : ℝ) : Integrable (F l) μ := (hE l).integrable k
  have hN : Integrable N μ := by
    refine ((hi 1).add (hi (-1))).mono'
      ((((hV k).mono (ℱ.le k)).measurable.neg.max measurable_const).aestronglyMeasurable) ?_
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hn ω)]
    simpa only [Pi.add_apply, one_pow, one_mul] using bound 1 ω
  have hz : (∫ ω, N ω ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hn)
    by_contra! h
    let l := √(3 / (∫ ω, N ω ∂μ))
    have hle : (∫ ω, l^2 * N ω ∂μ) ≤ ∫ ω, F l ω + F (-l) ω ∂μ :=
      integral_mono (hN.const_mul _) ((hi l).add (hi (-l))) (bound l)
    rw [integral_const_mul, integral_add (hi l) (hi (-l))] at hle
    have he : l^2 * (∫ ω, N ω ∂μ) = 3 := by
      rw [show l^2 = 3 / (∫ ω, N ω ∂μ) from sq_sqrt (by positivity), div_mul_cancel₀ _ h.ne']
    linarith [hu l, hu (-l)]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hN).mp hz] with ω h
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq h)

/-- Robbins' normal mixture in closed form. -/
def normalMix (M V : ℕ → Ω → ℝ) (ρ : ℝ) (k : ℕ) (ω : Ω) :=
  √(ρ/(V k ω+ρ)) * exp (M k ω^2/(2*(V k ω+ρ)))

theorem normal_mixture (hM : StronglyAdapted ℱ M) (hV : StronglyAdapted ℱ V)
    (hE : ∀ l, Supermartingale (test M V l (l^2/2)) ℱ μ)
    (h₀ : ∀ l ω, test M V l (l^2/2) 0 ω = 1) (hρ : 0 < ρ) :
    Supermartingale (normalMix M V ρ) ℱ μ ∧ 0 ≤ normalMix M V ρ ∧
      (∫ ω, normalMix M V ρ 0 ω ∂μ) = 1 := by
  let G := fun l ↦ normalWeight ρ l • test M V l (l^2/2)
  have hw (l : ℝ) : 0 ≤ normalWeight ρ l := by unfold normalWeight; positivity
  have hg (l : ℝ) : Supermartingale (G l) ℱ μ := (hE l).smul_nonneg (hw l)
  have hi : Integrable (normalWeight ρ) volume :=
    (integrable_exp_neg_mul_sq (half_pos hρ)).const_mul _
  have hm (k : ℕ) : StronglyMeasurable[(ℱ k).prod (inferInstance : MeasurableSpace ℝ)]
      (fun p : Ω × ℝ ↦ G p.2 k p.1) := by
    let : MeasurableSpace Ω := ℱ k
    have hmk := (hM k).measurable
    have hvk := (hV k).measurable
    apply Measurable.stronglyMeasurable
    simp only [G, Pi.smul_apply, smul_eq_mul, normalWeight, test]
    fun_prop
  have he (k : ℕ) : (fun ω ↦ ∫ l, G l k ω) =ᵐ[μ] normalMix M V ρ k := by
    filter_upwards [clock_nonneg_ae hV hE h₀ k] with ω hv
    exact normal_integral hρ hv (M k ω)
  have had : StronglyAdapted ℱ (normalMix M V ρ) := by
    intro k
    let : MeasurableSpace Ω := ℱ k
    have hmk := (hM k).measurable
    have hvk := (hV k).measurable
    apply Measurable.stronglyMeasurable
    unfold normalMix
    fun_prop
  have hu := (mixture hg (fun l _ _ ↦ mul_nonneg (hw l) (exp_pos _).le)
    (by intros; simp [G, h₀]) hi hm).1
  refine ⟨hu.congr had he, fun _ _ ↦ mul_nonneg (sqrt_nonneg _) (exp_pos _).le, ?_⟩
  have hz : (fun ω ↦ ∫ l, G l 0 ω) = fun _ ↦ 1 := by
    funext ω
    simp only [G, Pi.smul_apply, smul_eq_mul, h₀, mul_one, normalWeight]
    rw [integral_const_mul, integral_gaussian, inv_mul_cancel₀ (by positivity)]
  rw [← integral_congr_ae (he 0), hz, integral_const, probReal_univ, one_smul]

/-- The two-sided normal-mixture boundary, valid simultaneously at all times. -/
theorem robbins (hM : StronglyAdapted ℱ M) (hV : StronglyAdapted ℱ V)
    (hE : ∀ l, Supermartingale (test M V l (l^2/2)) ℱ μ)
    (h₀ : ∀ l ω, test M V l (l^2/2) 0 ω = 1) (hρ : 0 < ρ) (ha : 0 < α) :
    μ.real {ω | ∃ k, √((V k ω + ρ) * (2 * log (√((V k ω + ρ)/ρ) / α))) ≤ |M k ω|} ≤ α := by
  obtain ⟨hs, hn, hi⟩ := normal_mixture hM hV hE h₀ hρ
  refine le_trans (prob_mono_ae ?_) (ville_level hs hn hi.le ha)
  filter_upwards [ae_all_iff.mpr (clock_nonneg_ae hV hE h₀)] with ω hv
  rintro ⟨k, hk⟩
  have ht : 0 < V k ω + ρ := add_pos_of_nonneg_of_pos (hv k) hρ
  have hx := (Real.sqrt_le_iff.mp hk).2
  rw [sq_abs] at hx
  have he : √((V k ω + ρ)/ρ) / α ≤ exp (M k ω^2/(2*(V k ω+ρ))) := by
    rw [← log_le_iff_le_exp (by positivity), le_div_iff₀ (by positivity)]
    linarith
  refine ⟨k, ?_⟩
  unfold normalMix
  rw [show ρ/(V k ω+ρ) = ((V k ω+ρ)/ρ)⁻¹ by rw [inv_div], sqrt_inv,
    le_inv_mul_iff₀ (by positivity), mul_one_div]
  exact he

variable {c : ℕ → ℝ}

theorem subgaussian_robbins (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hi : ∀ k (l : ℝ), Integrable (fun ω ↦ exp (l * diff M k ω)) μ)
    (hg : ∀ k (l : ℝ), ∀ᵐ ω ∂μ, μ[fun x ↦ exp (l * diff M k x) | ℱ k] ω ≤
      exp (l^2 / 2 * c k^2)) (hρ : 0 < ρ) (ha : 0 < α) :
    μ.real {ω | ∃ k, √((varianceProxy c k + ρ) *
      (2 * log (√((varianceProxy c k + ρ)/ρ) / α))) ≤ |M k ω|} ≤ α := by
  exact robbins hM.stronglyAdapted (fun _ ↦ stronglyMeasurable_const)
    (subgaussian_test hM h₀ hi hg)
    (by intros; simp [test, h₀, varianceProxy]) hρ ha

theorem azuma_robbins (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hb : ∀ k, ∀ᵐ ω ∂μ, |diff M k ω| ≤ c k) (hρ : 0 < ρ) (ha : 0 < α) :
    μ.real {ω | ∃ k, √((varianceProxy c k + ρ) *
      (2 * log (√((varianceProxy c k + ρ)/ρ) / α))) ≤ |M k ω|} ≤ α := by
  exact robbins hM.stronglyAdapted (fun _ ↦ stronglyMeasurable_const)
    (azuma_test hM h₀ hb)
    (by intros; simp [test, h₀, varianceProxy]) hρ ha

theorem stitched_exponential (hE : ∀ l, Supermartingale (test M V l (l^2/2)) ℱ μ)
    (h₀ : ∀ l ω, test M V l (l^2/2) 0 ω = 1)
    (u : ℕ → ℝ) {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hw : ∑' i, p i ≤ 1) (ha : 0 < α) :
    μ.real {ω | ∃ k i, 1 / α ≤ p i * exp (u i * M k ω - (u i)^2/2 * V k ω)} ≤ α :=
  stitched_boundary (E := fun i ↦ test M V (u i) ((u i)^2/2))
    (fun _ ↦ hE _) (fun _ _ _ ↦ (exp_pos _).le) (fun _ ↦ h₀ _) hp hs hw ha

end Normal

section Predictable

variable {M c : ℕ → Ω → ℝ} {t v : ℝ}

/-- The clock for bounds chosen just before each increment. -/
def clock (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := ∑ j ∈ range n, c j ω ^ 2

private lemma clock_adapted (hc : StronglyAdapted ℱ c) : StronglyAdapted ℱ (clock c) := by
  intro k
  exact Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
    ((hc j).mono (ℱ.mono (mem_range.mp hj).le)).pow _

private def slope (l b : ℝ) := sinh (l*b) / b / exp (l^2/2*b^2)

private lemma normalized_secant {x b : ℝ} (h : |x| ≤ b) (l : ℝ) :
    exp (l*x - l^2/2*b^2) ≤ 1 + slope l b * x := by
  have hu : cosh (l*b) ≤ exp (l^2/2*b^2) :=
    (cosh_le_exp_half_sq _).trans_eq (by ring_nf)
  rw [exp_sub, div_le_iff₀ (exp_pos _)]
  refine (exp_secant h l).trans ((add_le_add_left hu _).trans_eq ?_)
  unfold slope
  field_simp

variable [IsProbabilityMeasure μ]

/-- Predictable Azuma test. The normalized one-step factor is at most two,
so the random bounds need no integrability assumption. -/
theorem predictable_azuma_test (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hc : StronglyAdapted ℱ c) (hb : ∀ k, ∀ᵐ ω ∂μ, |diff M k ω| ≤ c k ω) (l : ℝ) :
    Supermartingale (test M (clock c) l (l^2/2)) ℱ μ := by
  let E := test M (clock c) l (l^2/2)
  let B := fun k ω ↦ E k ω * slope l (c k ω)
  have hm : StronglyAdapted ℱ E := fun k ↦
    (((hM.stronglyMeasurable k).measurable.const_mul l).sub
      (((clock_adapted hc) k).measurable.const_mul (l^2/2))).exp.stronglyMeasurable
  have hB : StronglyAdapted ℱ B := by
    intro k
    let : MeasurableSpace Ω := ℱ k
    have he := (hm k).measurable
    have hb' := (hc k).measurable
    apply Measurable.stronglyMeasurable
    simp only [B, slope, Real.sinh_eq]
    fun_prop
  have step (k : ℕ) : ∀ᵐ ω ∂μ, E (k+1) ω ≤ E k ω + B k ω * diff M k ω ∧
      |B k ω * diff M k ω| ≤ E k ω := by
    filter_upwards [hb k] with ω h
    have hp : 0 < E k ω := exp_pos _
    have h₁ := mul_le_mul_of_nonneg_left (normalized_secant h l) hp.le
    have h₂ := mul_le_mul_of_nonneg_left
      (normalized_secant (x := -diff M k ω) (b := c k ω) (by rwa [abs_neg]) l) hp.le
    have he : E (k+1) ω = E k ω * exp (l * diff M k ω - l^2/2 * c k ω^2) := by
      simp only [E, test, clock, sum_range_succ, diff, Pi.sub_apply, ← exp_add]
      ring_nf
    rw [← he, mul_add, mul_one, ← mul_assoc] at h₁
    have hn := (mul_pos hp (exp_pos _)).trans_le h₂
    rw [mul_add, mul_one, ← mul_assoc, mul_neg] at hn
    refine ⟨h₁, abs_le.mpr ?_⟩
    change -E k ω ≤ E k ω * slope l (c k ω) * diff M k ω ∧
      E k ω * slope l (c k ω) * diff M k ω ≤ E k ω
    constructor <;> linarith [show 0 < E (k+1) ω from exp_pos _]
  have hi (k : ℕ) : Integrable (E k) μ := by
    induction k with
    | zero =>
      rw [show E 0 = fun _ ↦ 1 by ext; simp [E, test, h₀, clock]]
      exact integrable_const _
    | succ k ih =>
      refine (ih.add ih).mono' ((hm _).mono (ℱ.le _)).aestronglyMeasurable ?_
      filter_upwards [step k] with ω h
      rw [Real.norm_eq_abs, abs_of_pos (show 0 < E (k+1) ω from exp_pos _)]
      exact h.1.trans (add_le_add_right ((le_abs_self _).trans h.2) _)
  refine supermartingale_nat hm hi fun k ↦ ?_
  have hd := diff_int hM k
  have hbd : Integrable (B k * diff M k) μ := (hi k).mono'
    (((hB k).mono (ℱ.le _)).aestronglyMeasurable.mul hd.aestronglyMeasurable)
    (by filter_upwards [step k] with ω h using by simpa only [Pi.mul_apply, Real.norm_eq_abs] using h.2)
  have hu := condExp_mono (m := ℱ k) (hi (k+1)) ((hi k).add hbd) ((step k).mono fun _ h ↦ h.1)
  filter_upwards [hu, condExp_add (hi k) hbd (ℱ k),
    condExp_mul_of_stronglyMeasurable_left (hB k) hbd hd, diff_centered hM k]
    with ω h₁ h₂ h₃ h₄
  refine h₁.trans_eq ?_
  rw [h₂, Pi.add_apply, h₃, Pi.mul_apply, h₄, Pi.zero_apply, mul_zero, add_zero,
    condExp_of_stronglyMeasurable (ℱ.le k) (hm k) (hi k)]

/-- A level crossing with a budget on the accumulated predictable squared bounds. -/
theorem predictable_azuma (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hc : StronglyAdapted ℱ c) (hb : ∀ k, ∀ᵐ ω ∂μ, |diff M k ω| ≤ c k ω)
    (ht : 0 ≤ t) (hv : 0 < v) :
    μ.real {ω | ∃ k, t ≤ M k ω ∧ clock c k ω ≤ v} ≤ exp (-t^2 / (2*v)) := by
  refine (crossing (predictable_azuma_test hM h₀ hc hb (t/v)) h₀
    (by ext; simp [clock]) (by positivity) (by positivity) t v).trans_eq ?_
  congr 1
  field_simp
  ring

theorem predictable_robbins (hM : Martingale M ℱ μ) (h₀ : M 0 = 0)
    (hc : StronglyAdapted ℱ c) (hb : ∀ k, ∀ᵐ ω ∂μ, |diff M k ω| ≤ c k ω)
    {ρ α : ℝ} (hρ : 0 < ρ) (ha : 0 < α) :
    μ.real {ω | ∃ k, √((clock c k ω + ρ) *
      (2 * log (√((clock c k ω + ρ)/ρ) / α))) ≤ |M k ω|} ≤ α :=
  robbins hM.stronglyAdapted (clock_adapted hc)
    (predictable_azuma_test hM h₀ hc hb) (by intros; simp [test, h₀, clock]) hρ ha

end Predictable

end MartingaleConcentration
