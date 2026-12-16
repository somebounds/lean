import SomeBounds.Concentration.BoundedVPlus
import SomeBounds.Vendor.SLT.GaussianLSI.SubAddEnt.Subadditivity
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.DSlope

/-!
# Positive replacement, Boucheron–Lugosi–Massart Theorem 6.16

The real integral defining each term of `vPlus` returns zero if the squared
replacement is not integrable. We require finiteness on almost every slice.
Square integrability of the statistic suffices by Fubini.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology LogSobolev
open scoped ENNReal

noncomputable section
namespace PositiveReplacement

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

private lemma bounded_memLp {μ : Measure X} [IsFiniteMeasure μ] {Z : X → ℝ}
    (mZ : Measurable Z) {M : ℝ} (hZ : ∀ x, |Z x| ≤ M) : MemLp Z 2 μ :=
  (memLp_top_of_bound mZ.aestronglyMeasurable M
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hZ x)).mono_exponent le_top

omit [MeasurableSpace X] in
private lemma exp_bound {Z : X → ℝ} {M : ℝ} (hZ : ∀ x, |Z x| ≤ M) (s : ℝ) (x : X) :
    ‖exp (s * Z x)‖ ≤ exp (|s| * M) := by
  rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hZ x)

private lemma exp_integrable {μ : Measure X} [IsFiniteMeasure μ] {Z : X → ℝ}
    (mZ : Measurable Z) {M : ℝ} (hZ : ∀ x, |Z x| ≤ M) (s : ℝ) :
    Integrable (fun x => exp (s * Z x)) μ :=
  (integrable_const _).mono' (by fun_prop) (ae_of_all _ (exp_bound hZ s))

/-- On the side where a ≥ b, the tangent inequality for exp bounds the
symmetrized difference by the cost of replacing a by b. -/
private lemma pair_bound {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    (exp (s*a) * (s*a) - exp (s*a) * (s*b)) +
      (exp (s*b) * (s*b) - exp (s*b) * (s*a)) ≤
    s^2 * (exp (s*a) * (max (a-b) 0)^2 + exp (s*b) * (max (b-a) 0)^2) := by
  have ordered (x y : ℝ) (hy : y ≤ x) :
      (exp (s*x) - exp (s*y)) * (s*x - s*y) ≤ s^2 * (exp (s*x) * (x-y)^2) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (s*y - s*x)) (exp_pos (s*x)).le
    rw [← exp_add, show s*x + (s*y - s*x) = s*y by ring] at h
    have hd := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hy hs.le)
    linarith only [mul_le_mul_of_nonneg_right h hd]
  rcases le_total a b with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    linarith only [ordered b a h]
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    linarith only [ordered a b h]

/-- Jensen bounds the entropy by a covariance. Integrating the two orders
of the pair gives the same covariance and the same replacement cost. -/
private lemma one_coordinate (μ : Measure X) [IsProbabilityMeasure μ] {Z : X → ℝ}
    (mZ : Measurable Z) {M : ℝ} (hZ : ∀ x, |Z x| ≤ M) {s : ℝ} (hs : 0 < s) :
    entropy μ (fun x => exp (s * Z x)) ≤ s^2 *
      ∫ x, exp (s * Z x) * (∫ y, (max (Z x - Z y) 0)^2 ∂μ) ∂μ := by
  let Y := fun x => s * Z x
  let F := fun x => exp (Y x)
  have h2 : MemLp Z 2 μ := bounded_memLp mZ hZ
  have iY : Integrable Y μ := (h2.integrable one_le_two).const_mul s
  have iF : Integrable F μ := exp_integrable mZ hZ s
  have bF : ∀ x, ‖F x‖ ≤ exp (|s| * M) := exp_bound hZ s
  have iFY : Integrable (fun x => F x * Y x) μ :=
    iY.bdd_mul iF.aestronglyMeasurable (ae_of_all _ bF)
  have jensen : (∫ x, Y x ∂μ) ≤ log (∫ x, F x ∂μ) := by
    have h : exp (∫ x, Y x ∂μ) ≤ ∫ x, F x ∂μ :=
      convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ => Set.mem_univ _) iY iF
    exact (le_log_iff_exp_le ((exp_pos _).trans_le h)).mpr h
  let D := fun q : X × X => F q.1 * Y q.1 - F q.1 * Y q.2
  let K := fun q : X × X => F q.1 * (max (Z q.1 - Z q.2) 0)^2
  have iCross : Integrable (fun q : X × X => F q.1 * Y q.2) (μ.prod μ) :=
    (iY.comp_snd μ).bdd_mul (iF.comp_fst μ).aestronglyMeasurable (ae_of_all _ fun q => bF q.1)
  have iD : Integrable D (μ.prod μ) := (iFY.comp_fst μ).sub iCross
  have iK : Integrable K (μ.prod μ) :=
    (((h2.comp_fst μ).sub (h2.comp_snd μ)).sup (memLp_const (0 : ℝ))).integrable_sq.bdd_mul
      (iF.comp_fst μ).aestronglyMeasurable (ae_of_all _ fun q => bF q.1)
  calc
    _ ≤ ∫ q, D q ∂μ.prod μ := by
      change entropy μ F ≤ _
      unfold entropy D
      rw [integral_sub (iFY.comp_fst μ) iCross, integral_fun_fst (fun x => F x * Y x),
        probReal_univ, one_smul, integral_prod_mul F Y]
      have eq : ∀ x, log (F x) = Y x := fun x => log_exp _
      simp_rw [eq]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left jensen
        (integral_nonneg fun _ => (exp_pos _).le)) _
    _ ≤ s^2 * ∫ q, K q ∂μ.prod μ := by
      have iDs : Integrable (fun q : X × X => D q.swap) (μ.prod μ) := iD.swap
      have iKs : Integrable (fun q : X × X => K q.swap) (μ.prod μ) := iK.swap
      have h : (∫ q, D q + D q.swap ∂μ.prod μ) ≤
          ∫ q, s^2 * (K q + K q.swap) ∂μ.prod μ :=
        integral_mono (iD.add iDs) ((iK.add iKs).const_mul _) fun q =>
          pair_bound hs (Z q.1) (Z q.2)
      rw [integral_add iD iDs, integral_prod_swap D, integral_const_mul,
        integral_add iK iKs, integral_prod_swap K] at h
      linarith
    _ = _ := by
      rw [integral_prod K iK]
      simp only [K, F, Y, integral_const_mul]

private lemma exp_log_integrable {μ : Measure X} [IsFiniteMeasure μ] {Z : X → ℝ}
    (mZ : Measurable Z) {M : ℝ} (hZ : ∀ x, |Z x| ≤ M) (s : ℝ) :
    Integrable (fun x => exp (s * Z x) * log (exp (s * Z x))) μ := by
  simp only [log_exp]
  exact (((bounded_memLp (μ := μ) mZ hZ).integrable one_le_two).const_mul s).bdd_mul
    (by fun_prop) (ae_of_all _ (exp_bound hZ s))

variable (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]

private lemma replacement_integrable {U : (Fin n → X) → ℝ}
    (hU : MemLp U 2 (Measure.pi P)) (i : Fin n) :
    Integrable (fun q : (Fin n → X) × X =>
      (max (U q.1 - U (Function.update q.1 i q.2)) 0)^2) ((Measure.pi P).prod (P i)) :=
  (((hU.comp_fst (P i)).sub (hU.comp_measurePreserving
    (replacement_preserves_rows P i))).sup (memLp_const (0 : ℝ))).integrable_sq

/-- Apply the one-coordinate bound with all other coordinates fixed, then
average over the original value of the coordinate as well. -/
private lemma tensorized {Z : (Fin n → X) → ℝ} (mZ : Measurable Z)
    {M : ℝ} (hZ : ∀ x, |Z x| ≤ M) {s : ℝ} (hs : 0 < s) :
    entropy (Measure.pi P) (fun z => exp (s * Z z)) ≤
      s^2 * ∫ z, exp (s * Z z) * vPlus P Z z ∂Measure.pi P := by
  let μ := Measure.pi P
  let F := fun z => exp (s * Z z)
  let G := fun i z => F z * ∫ y, (max (Z z - Z (Function.update z i y)) 0)^2 ∂P i
  have mF : Measurable F := (measurable_const.mul mZ).exp
  have nnF : 0 ≤ᵐ[μ] F := ae_of_all _ fun _ => (exp_pos _).le
  have iF : Integrable F μ := exp_integrable mZ hZ s
  have ilog : Integrable (fun z => F z * log (F z)) μ := exp_log_integrable mZ hZ s
  have iG (i : Fin n) : Integrable (G i) μ :=
    (replacement_integrable P (bounded_memLp mZ hZ) i).integral_prod_left.bdd_mul
      iF.aestronglyMeasurable (ae_of_all _ (exp_bound hZ s))
  apply (SubAddEnt.entropy_subadditive (μs := P) F mF nnF iF ilog).trans
  have split (z) : F z * vPlus P Z z = ∑ i, G i z := by simp only [G, vPlus, Finset.mul_sum]
  change _ ≤ s^2 * ∫ z, F z * vPlus P Z z ∂μ
  simp_rw [split]
  rw [integral_finsetSum Finset.univ (fun i _ => iG i), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← condExpExceptCoord_expectation (μs := P) i (G i) (iG i), ← integral_const_mul]
  have iEnt := SubAddEnt.condEntExceptCoord_integrable' (μs := P) i F ilog
    (SubAddEnt.condExpExceptCoord_mul_log_integrable i F mF nnF iF ilog)
  apply integral_mono iEnt
    ((SubAddEnt.condExpExceptCoord_integrable (μs := P) i (G i) (iG i)).const_mul _)
  intro z
  have h := one_coordinate (P i) (mZ.comp (measurable_update z (a := i)))
    (fun y => hZ (Function.update z i y)) hs
  simpa only [SubAddEnt.condEntExceptCoord, condExpExceptCoord, entropy, F, G,
    Function.comp_apply, Function.update_idem] using h

/-- Use the same exponential moment of V for every s up to l. With
H = Ent(exp(s Z)) and W = E[exp(s Z) V], duality gives
L W − E[exp(s Z)] log E[exp(L V)] ≤ H. The replacement bound gives H ≤ s² W. -/
private lemma entropy_bound {Z V : (Fin n → X) → ℝ}
    (mZ : Measurable Z) {M : ℝ} (hZ : ∀ x, |Z x| ≤ M)
    (mV : Measurable V) (nnV : ∀ x, 0 ≤ V x)
    {l L s : ℝ} (hs : 0 < s) (hsl : s ≤ l) (hL : l^2 < L)
    (hV : vPlus P Z ≤ᵐ[Measure.pi P] V)
    (hi : Integrable (fun x => exp (L * V x)) (Measure.pi P)) :
    entropy (Measure.pi P) (fun x => exp (s * Z x)) ≤
      s^2 * (mgf Z (Measure.pi P) s * (cgf V (Measure.pi P) L / (L - l^2))) := by
  let μ := Measure.pi P
  let F := fun x => exp (s * Z x)
  let W := ∫ x, F x * V x ∂μ
  have hp := (sq_nonneg l).trans_lt hL
  have iV : Integrable V μ := by
    refine (hi.div_const L).mono' mV.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (nnV x), le_div_iff₀' hp]
    exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have iF : Integrable F μ := exp_integrable mZ hZ s
  have iW : Integrable (fun x => F x * V x) μ :=
    iV.bdd_mul iF.aestronglyMeasurable (ae_of_all _ (exp_bound hZ s))
  have hEnt : entropy μ F ≤ s^2 * W := by
    refine (tensorized P mZ hZ hs).trans (mul_le_mul_of_nonneg_left
      (integral_mono_of_nonneg ?_ iW ?_) (sq_nonneg _))
    · exact ae_of_all _ fun _ => mul_nonneg (exp_pos _).le
        (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    · exact hV.mono fun _ hx => mul_le_mul_of_nonneg_left hx (exp_pos _).le
  have hdual : L * W - mgf Z μ s * cgf V μ L ≤ entropy μ F := by
    have h := entropy_ge_integral_log_real F (measurable_const.mul mZ).exp
      (ae_of_all _ fun _ => (exp_pos _).le) iF (exp_log_integrable mZ hZ s)
      (fun x => exp (L * V x)) (measurable_const.mul mV).exp
      (ae_of_all _ fun _ => (exp_pos _).le) hi (mgf_pos hi)
      (ae_of_all _ fun _ _ => exp_pos _)
    have eq (x) : F x * (log (exp (L * V x)) - log (∫ y, exp (L * V y) ∂μ)) =
        L * (F x * V x) - F x * cgf V μ L := by
      rw [log_exp]
      unfold cgf mgf
      ring
    simp_rw [eq] at h
    rw [integral_sub (iW.const_mul _) (iF.mul_const _), integral_const_mul,
      integral_mul_const] at h
    exact h
  have hw : 0 ≤ W := integral_nonneg fun x => mul_nonneg (exp_pos _).le (nnV x)
  have hb : W ≤ mgf Z μ s * (cgf V μ L / (L - l^2)) := by
    rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hL)]
    linarith only [hdual, hEnt, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsl 2) hw]
  exact hEnt.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))

/-- The continuous extension of cgf(s)/s at zero is the mean. Away from
zero its derivative is Ent(exp(s Z)) / (s² E[exp(s Z)]). -/
private lemma herbst {μ : Measure X} [IsProbabilityMeasure μ] {Z : X → ℝ}
    (mZ : Measurable Z) {M : ℝ} (hZ : ∀ x, |Z x| ≤ M) {l C : ℝ} (hl : 0 < l)
    (hb : ∀ s, 0 < s → s ≤ l →
      entropy μ (fun x => exp (s * Z x)) ≤ s^2 * (mgf Z μ s * C)) :
    (∫ x, exp (l * (Z x - ∫ y, Z y ∂μ)) ∂μ) ≤ exp (l^2 * C) := by
  let D := fun s => ∫ x, Z x * exp (s * Z x) ∂μ
  have pos (s : ℝ) : 0 < mgf Z μ s := mgf_pos (exp_integrable mZ hZ s)
  have der (s : ℝ) : HasDerivAt (cgf Z μ) (D s / mgf Z μ s) s := by
    have hi : s ∈ interior (integrableExpSet Z μ) :=
      mem_interior_iff_mem_nhds.mpr (Filter.Eventually.of_forall fun t => exp_integrable mZ hZ t)
    exact (hasDerivAt_mgf hi).log (pos s).ne'
  have hc : Continuous (dslope (cgf Z μ) 0) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    by_cases hs : s = 0
    · subst s
      exact continuousAt_dslope_same.mpr (der 0).differentiableAt
    · exact (continuousAt_dslope_of_ne hs).mpr (der s).continuousAt
  have hd (s : ℝ) (hs : s ∈ Set.Ioo 0 l) :
      HasDerivAt (dslope (cgf Z μ) 0)
        (entropy μ (fun x => exp (s * Z x)) / (s^2 * mgf Z μ s)) s := by
    have heq : entropy μ (fun x => exp (s * Z x)) = s * D s - mgf Z μ s * cgf Z μ s := by
      unfold entropy D cgf mgf
      simp only [log_exp]
      rw [← integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      ring
    have hn := hs.1.ne'
    refine (((der s).div (hasDerivAt_id' s) hn).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [dslope_eventuallyEq_slope_of_ne (cgf Z μ) hn] with t ht
      rw [ht, slope_def_field, cgf_zero, sub_zero, sub_zero]
      rfl
    · rw [heq]
      have hm := (pos s).ne'
      field_simp
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (dslope (cgf Z μ) 0)
    (fun t => entropy μ (fun x => exp (t * Z x)) / (t^2 * mgf Z μ t))
    hl hc.continuousOn hd
  have hder := (div_le_iff₀ (mul_pos (pow_pos hs.1 2) (pos s))).mpr
    (show entropy μ (fun x => exp (s * Z x)) ≤ C * (s^2 * mgf Z μ s) by
      linarith only [hb s hs.1 hs.2.le])
  have atZero : dslope (cgf Z μ) 0 0 = ∫ y, Z y ∂μ := by
    rw [dslope_same, (der 0).deriv, mgf_zero]
    simp [D]
  rw [he, atZero, dslope_of_ne _ hl.ne', slope_def_field, cgf_zero, sub_zero, sub_zero,
    div_le_iff₀ hl, sub_le_iff_le_add, div_le_iff₀ hl] at hder
  simp_rw [mul_sub, Real.exp_sub, integral_div]
  change mgf Z μ l / exp (l * ∫ y, Z y ∂μ) ≤ _
  rw [div_le_iff₀ (exp_pos _), ← exp_add, ← log_le_iff_le_exp (pos l)]
  change cgf Z μ l ≤ _
  linarith only [hder]

private def clip (k : ℕ) (x : ℝ) := max (- (k : ℝ)) (min k x)

private lemma clip_bound (k : ℕ) (x : ℝ) : |clip k x| ≤ k := by
  unfold clip
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    (min_le_left _ _)⟩

private lemma clip_abs (k : ℕ) (x : ℝ) : ‖clip k x‖ ≤ |x| := by
  rw [Real.norm_eq_abs, clip, abs_le]
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hx := abs_le.mp (le_refl |x|)
  grind

private lemma clip_tendsto (x : ℝ) : Tendsto (fun k => clip k x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with k hk
  obtain ⟨h₁, h₂⟩ := abs_le.mp hk
  rw [clip, min_eq_right h₂, max_eq_right h₁]

/-- Clipping is increasing and contracts every positive difference. -/
private lemma clip_cost (k : ℕ) (a b : ℝ) :
    (max (clip k a - clip k b) 0)^2 ≤ (max (a - b) 0)^2 := by
  apply pow_le_pow_left₀ (le_max_right _ _)
  unfold clip
  grind

omit [∀ i, IsProbabilityMeasure (P i)] in
private lemma clip_vPlus {U : (Fin n → X) → ℝ}
    (hfin : ∀ i, ∀ᵐ z ∂Measure.pi P,
      Integrable (fun x => (max (U z - U (Function.update z i x)) 0)^2) (P i))
    (k : ℕ) : vPlus P (fun z => clip k (U z)) ≤ᵐ[Measure.pi P] vPlus P U := by
  filter_upwards [ae_all_iff.mpr hfin] with z hz
  exact Finset.sum_le_sum fun i _ => integral_mono_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) (hz i) (ae_of_all _ fun _ => clip_cost k _ _)

/-- Fatou gives finiteness and the bound simultaneously, before taking
the logarithm of the real integral. -/
private lemma fatou_exp {μ : Measure X} {f : X → ℝ} {F : ℕ → X → ℝ} {B : ℝ}
    (mf : Measurable f) (mF : ∀ k, Measurable (F k))
    (hlim : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (f x)))
    (hi : ∀ k, Integrable (fun x => exp (F k x)) μ)
    (hb : ∀ k, (∫ x, exp (F k x) ∂μ) ≤ exp B) :
    Integrable (fun x => exp (f x)) μ ∧ (∫ x, exp (f x) ∂μ) ≤ exp B := by
  let g := fun k x => ENNReal.ofReal (exp (F k x))
  have hle : (∫⁻ x, ENNReal.ofReal (exp (f x)) ∂μ) ≤ ENNReal.ofReal (exp B) := by
    calc
      _ = ∫⁻ x, liminf (fun k => g k x) atTop ∂μ :=
        lintegral_congr fun x => (ENNReal.tendsto_ofReal (hlim x).rexp).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x, g k x ∂μ) atTop :=
        lintegral_liminf_le (fun k => (mF k).exp.ennreal_ofReal)
      _ ≤ _ := by
        refine liminf_le_of_frequently_le ?_
        apply Filter.Eventually.frequently
        refine Filter.Eventually.of_forall fun k => ?_
        unfold g
        rw [← ofReal_integral_eq_lintegral_ofReal (hi k) (ae_of_all _ fun _ => (exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (hb k)
  have hn : 0 ≤ᵐ[μ] fun x => exp (f x) := ae_of_all _ fun _ => (exp_pos _).le
  have hf : Integrable (fun x => exp (f x)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable mf.exp.aestronglyMeasurable hn).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  rw [← ofReal_integral_eq_lintegral_ofReal hf hn,
    ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at hle
  exact ⟨hf, hle⟩

/-- BLM Theorem 6.16, positive replacement. Each real integral in `vPlus`
must be finite almost surely. No exponential moment of U is assumed. -/
theorem blm616 (U : (Fin n → X) → ℝ) (mU : Measurable U) (hU : Integrable U (Measure.pi P))
    (hfin : ∀ i, ∀ᵐ z ∂Measure.pi P,
      Integrable (fun x => (max (U z - U (Function.update z i x)) 0)^2) (P i)) :
    BLM616 P U := by
  unfold BLM616
  intro μ centered l θ hl hθ hlt hi
  let Z := fun (k : ℕ) z => clip k (U z)
  have mZ (k) : Measurable (Z k) :=
    measurable_const.max (measurable_const.min mU)
  have bZ (k) (z) : |Z k z| ≤ k := clip_bound k _
  have means : Tendsto (fun k => ∫ z, Z k z ∂μ) atTop (𝓝 (∫ z, U z ∂μ)) := by
    exact tendsto_integral_of_dominated_convergence (fun z => |U z|)
      (fun k => (mZ k).aestronglyMeasurable) hU.abs
      (fun k => ae_of_all _ fun z => clip_abs k (U z))
      (ae_of_all _ fun z => clip_tendsto (U z))
  have hL : l^2 < l / θ := by
    rw [lt_div_iff₀ hθ]
    linarith only [mul_lt_mul_of_pos_left hlt hl]
  let C := cgf (vPlus P U) μ (l / θ) / (l / θ - l^2)
  let F := fun k z => l * (Z k z - ∫ y, Z k y ∂μ)
  have bounded (k) : (∫ z, exp (F k z) ∂μ) ≤ exp (l^2 * C) := by
    refine herbst (mZ k) (bZ k) hl fun s hs hsl => ?_
    exact entropy_bound P (mZ k) (bZ k) (measurable_vPlus P mU)
      (fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      hs hsl hL (clip_vPlus P hfin k) hi
  have iF (k) : Integrable (fun z => exp (F k z)) μ := by
    simp only [F, mul_sub, exp_sub]
    exact (exp_integrable (mZ k) (bZ k) l).div_const _
  have lim (z) : Tendsto (fun k => F k z) atTop (𝓝 (l * centered z)) :=
    tendsto_const_nhds.mul ((clip_tendsto (U z)).sub means)
  obtain ⟨hint, hbound⟩ := fatou_exp (f := fun z => l * centered z)
    (measurable_const.mul (mU.sub measurable_const))
    (fun k => measurable_const.mul ((mZ k).sub measurable_const)) lim iF bounded
  refine ⟨hint, ((log_le_iff_le_exp (mgf_pos hint)).mpr hbound).trans_eq ?_⟩
  unfold C
  have h₁ := sub_pos.mpr hL
  have h₂ := sub_pos.mpr hlt
  field_simp

/-- Square integrability implies the slice finiteness needed in BLM 6.16. -/
theorem blm616_of_memLp (U : (Fin n → X) → ℝ) (mU : Measurable U)
    (hU : MemLp U 2 (Measure.pi P)) : BLM616 P U :=
  blm616 P U mU (hU.integrable one_le_two)
    (fun i => (replacement_integrable P hU i).prod_right_ae)

/-- The bounded positive replacement tail with the slice condition. -/
theorem bounded_vPlus_tail_unconditional (U : (Fin n → X) → ℝ) (mU : Measurable U)
    (hU : Integrable U (Measure.pi P))
    (hfin : ∀ i, ∀ᵐ z ∂Measure.pi P,
      Integrable (fun x => (max (U z - U (Function.update z i x)) 0)^2) (P i))
    {v : ℝ} (hv : 0 < v) (bound : ∀ᵐ z ∂Measure.pi P, vPlus P U z ≤ v) :
    let μ := Measure.pi P
    let centered := fun z => U z - ∫ y, U y ∂μ
    (∀ l > 0, cgf centered μ l ≤ l^2*v) ∧
    ∀ t > 0, μ.real {z | (∫ y, U y ∂μ) + t ≤ U z} ≤ exp (-(t^2)/(4*v)) :=
  bounded_vPlus_tail P U mU hU (blm616 P U mU hU hfin) hv bound

/-- The bounded positive replacement tail for square-integrable statistics. -/
theorem bounded_vPlus_tail_of_memLp (U : (Fin n → X) → ℝ) (mU : Measurable U)
    (hU : MemLp U 2 (Measure.pi P)) {v : ℝ} (hv : 0 < v)
    (bound : ∀ᵐ z ∂Measure.pi P, vPlus P U z ≤ v) :
    let μ := Measure.pi P
    let centered := fun z => U z - ∫ y, U y ∂μ
    (∀ l > 0, cgf centered μ l ≤ l^2*v) ∧
    ∀ t > 0, μ.real {z | (∫ y, U y ∂μ) + t ≤ U z} ≤ exp (-(t^2)/(4*v)) :=
  bounded_vPlus_tail P U mU (hU.integrable one_le_two) (blm616_of_memLp P U mU hU) hv bound

end PositiveReplacement
