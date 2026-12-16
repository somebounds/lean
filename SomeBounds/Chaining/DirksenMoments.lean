import SomeBounds.Chaining.GenericChaining.Main
import SomeBounds.EmpiricalProcess.MultiplierProcess
import SomeBounds.Vendor.SLT.HansonWright

/-!
# Moments of a decoupled quadratic process

The starting level of the chain depends on the tail parameter. The coarse
points therefore cost a quadratic tail, and the finer increments cost the
Gaussian width times the two random radii. Integrating the excess over this
random bound gives the moment inequality of Dirksen (2015), Appendix A,
in the form used for weighted sums of independent rows.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset GenericChaining Filter
open scoped RealInnerProductSpace NNReal ENNReal Classical

namespace DirksenMoments

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m n : ℕ} {p : ℝ}

/-- The real integral convention used in the moment statement. -/
def moment (P : Measure Ω) (p : ℝ) (Z : Ω → ℝ) :=
  (∫ ω, |Z ω| ^ p ∂P) ^ p⁻¹

/-! ### Quadratic tails give moments of every order -/

private lemma integral_le_five {f : Ω → ℝ} (hi : Integrable f P) (hf : ∀ ω, 0 ≤ f ω)
    (ht : ∀ t : ℝ, 1 < t → P.real {ω | t < f ω} ≤ 4 * t ^ (-2 : ℝ)) :
    ∫ ω, f ω ∂P ≤ 5 := by
  have hn : 0 ≤ᵐ[P] f := .of_forall hf
  have hb : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ 1 + ENNReal.ofReal 4 := by
    have dis : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
      Set.disjoint_left.mpr fun _ h g ↦ (not_lt_of_ge h.2) g
    rw [lintegral_eq_lintegral_meas_lt P hn hi.aemeasurable,
      ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      lintegral_union measurableSet_Ioi dis]
    refine add_le_add ?_ ?_
    · refine (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun _ ↦ prob_le_one).trans ?_
      simp [volume_Ioc]
    · have hv : IntegrableOn (fun t : ℝ ↦ 4 * t ^ (-2 : ℝ)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
      have he : ∫ t : ℝ in Set.Ioi 1, 4 * t ^ (-2 : ℝ) = 4 := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
        norm_num
      rw [← he, ofReal_integral_eq_lintegral_ofReal hv]
      · refine setLIntegral_mono' measurableSet_Ioi fun t h ↦ ?_
        exact (ofReal_measureReal (measure_ne_top P _)).symm.le.trans
          (ENNReal.ofReal_le_ofReal (ht t h))
      · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with t ht'
        have : 0 < t := zero_lt_one.trans ht'
        change 0 ≤ 4 * t ^ (-2 : ℝ)
        positivity
  rw [integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable]
  exact (ENNReal.toReal_mono (by finiteness) hb).trans (by
    rw [ENNReal.toReal_add (by simp) (by finiteness)]
    norm_num)

/-- Apply layer cake to the normalized p-th power. For t > 1 take
u² = p t^(1/p). Since 2 log y ≤ y, the resulting tail is at most 4/t². -/
theorem moment_from_tail (Z : Ω → ℝ) {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht : ∀ u : ℝ, 1 ≤ u → P.real {ω | A + B * u + C * u ^ 2 < |Z ω|} ≤
      4 * exp (-u ^ 2)) (hp : 1 ≤ p) :
    moment P p Z ≤ 5 * (A + B * √p + C * p) := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  unfold moment
  by_cases hi : Integrable (fun ω ↦ |Z ω| ^ p) P
  · apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    let D := b / 5
    have hD : A + B * √p + C * p ≤ D := (le_div_iff₀' (by norm_num : (0 : ℝ) < 5)).mpr hb.le
    have hd : 0 < D := lt_of_le_of_lt (by positivity : 0 ≤ A + B * √p + C * p)
      ((lt_div_iff₀' (by norm_num : (0 : ℝ) < 5)).mpr hb)
    have h : ∫ ω, |Z ω| ^ p / D ^ p ∂P ≤ 5 := by
      refine integral_le_five (hi.div_const _) (fun ω ↦ by positivity) ?_
      intro t ht'
      have ht0 : 0 < t := zero_lt_one.trans ht'
      let y := t ^ p⁻¹
      have hy : 1 ≤ y := one_le_rpow ht'.le (by positivity)
      have hy0 := zero_lt_one.trans_le hy
      have hy' : y ^ p = t := rpow_inv_rpow ht0.le hp'.ne'
      have hs : √(p * y) ≤ √p * y := by
        rw [sqrt_mul hp'.le]
        exact mul_le_mul_of_nonneg_left (sqrt_le_left hy0.le |>.mpr (by nlinarith)) (by positivity)
      have hu : 1 ≤ √(p * y) := one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hp hy)
      refine (measureReal_mono ?_).trans ((ht _ hu).trans ?_)
      · intro ω hω
        have hω' : t * D ^ p < |Z ω| ^ p := (lt_div_iff₀ (by positivity : 0 < D ^ p)).mp hω
        rw [← hy', ← Real.mul_rpow hy0.le hd.le] at hω'
        have hl := (rpow_lt_rpow_iff (mul_nonneg hy0.le hd.le) (abs_nonneg _) hp').mp hω'
        change A + B * √(p * y) + C * √(p * y) ^ 2 < |Z ω|
        rw [sq_sqrt (by positivity)]
        exact lt_of_le_of_lt (by
          linarith [mul_le_mul_of_nonneg_left hD hy0.le, mul_le_mul_of_nonneg_left hs hB,
            le_mul_of_one_le_right hA hy]) hl
      · have hlog := log_le_sub_one_of_pos (by positivity : 0 < y / 2)
        rw [log_div hy0.ne' (by norm_num)] at hlog
        have he : 2 * log y ≤ y := by linarith [log_two_lt_d9]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4)
        rw [sq_sqrt (by positivity), ← hy', Real.rpow_def_of_pos (by positivity : 0 < y ^ p),
          log_rpow hy0, exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left he hp'.le]
    rw [integral_div] at h
    have h' := (div_le_iff₀ (by positivity : 0 < D ^ p)).mp h
    calc
      _ ≤ ((5 * D) ^ p) ^ p⁻¹ := by
        refine rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (h'.trans ?_) (by positivity)
        rw [Real.mul_rpow (by norm_num) hd.le]
        exact mul_le_mul_of_nonneg_right (self_le_rpow_of_one_le (by norm_num) hp) (by positivity)
      _ = b := by rw [rpow_rpow_inv (by positivity) hp'.ne']; unfold D; ring
  · rw [integral_undef hi, zero_rpow (by positivity : p⁻¹ ≠ 0)]
    positivity

/-! ### Sub-Gaussian projections of weighted sums -/

/-- Young's inequality splits the exponential in the Taylor remainder
between the two squared factors. -/
private lemma exp_product (a z : ℝ) :
    exp (a * z) ≤ 1 + a * z + 2 * a^2 * exp (a^2 / 2) * exp (z^2) := by
  have ht (x : ℝ) : |exp x - (1 + x)| ≤ x ^ 2 * exp |x| := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
    rw [sum_range_succ, sum_range_one] at h
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hz : z^2 ≤ 2 * exp (z^2 / 2) := by linarith [add_one_le_exp (z^2/2)]
  have ha : |a * z| ≤ a^2 / 2 + z^2 / 2 := abs_le.mpr (by
    constructor <;> nlinarith [sq_nonneg (a + z), sq_nonneg (a - z)])
  rw [← sub_le_iff_le_add']
  refine (le_abs_self _).trans ((ht _).trans ?_)
  rw [mul_pow]
  calc
    _ ≤ a^2 * (2 * exp (z^2/2)) * exp (a^2/2 + z^2/2) := by gcongr
    _ = _ := by
      rw [exp_add, show exp (z^2) = exp (z^2/2) * exp (z^2/2) by rw [← exp_add, add_halves]]
      ring

private lemma mgf_of_psi {X : Ω → ℝ} {L : ℝ} (hm : Measurable X)
    (hz : ∫ ω, X ω ∂P = 0) (h : HasPsi2Bound P X L) :
    HasSubgaussianMGF X ⟨9 * L ^ 2, by positivity⟩ P := by
  rcases h.1.eq_or_lt with hL | hL
  · subst L
    have he (t : ℝ) : (fun ω ↦ exp (t * X ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [h.2.1 rfl] with ω hω
      simp [hω]
    refine ⟨fun t ↦ (integrable_const _).congr (he t).symm, fun t ↦ ?_⟩
    change ∫ ω, exp (t * X ω) ∂P ≤ exp (9 * (0 : ℝ)^2 * t^2 / 2)
    rw [integral_congr_ae (he t)]
    simp
  obtain ⟨hi, hb⟩ := h.2.2 hL
  have hx : Integrable X P := by
    refine (hi.const_mul L).mono' hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, show |X ω| = L * |X ω / L| by
      rw [abs_div, abs_of_pos hL, mul_div_cancel₀ _ hL.ne']]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    nlinarith [add_one_le_exp ((X ω / L)^2), sq_abs (X ω / L), sq_nonneg (|X ω / L| - 1)]
  suffices ∀ t : ℝ, Integrable (fun ω ↦ exp (t * X ω)) P ∧
      mgf X P t ≤ exp (9 * L ^ 2 * t ^ 2 / 2) from ⟨fun t ↦ (this t).1, fun t ↦ (this t).2⟩
  intro t
  let r := (t * L)^2
  have hr : 0 ≤ r := sq_nonneg _
  let b := 2 * r * exp (r / 2)
  have hlin : Integrable (fun ω ↦ 1 + t * X ω) P := (integrable_const _).add (hx.const_mul t)
  have hg : Integrable (fun ω ↦ 1 + t * X ω + b * exp ((X ω / L)^2)) P :=
    hlin.add (hi.const_mul b)
  have hu (ω : Ω) : exp (t * X ω) ≤ 1 + t * X ω + b * exp ((X ω / L)^2) := by
    simpa only [mul_assoc t L, mul_div_cancel₀ _ hL.ne'] using exp_product (t * L) (X ω / L)
  have he : Integrable (fun ω ↦ exp (t * X ω)) P :=
    hg.mono' (by fun_prop) (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_exp]; exact hu ω)
  refine ⟨he, (integral_mono he hg hu).trans ?_⟩
  rw [integral_add hlin (hi.const_mul b), integral_add (integrable_const _) (hx.const_mul t),
    integral_const_mul, integral_const_mul, hz, integral_const, probReal_univ, one_smul,
    mul_zero, add_zero]
  have hr' : 9 * L ^ 2 * t ^ 2 / 2 = 4 * r + r / 2 := by unfold r; ring
  rw [hr', exp_add]
  calc
    _ ≤ 1 + b * 2 := by have : 0 ≤ b := by unfold b; positivity
                        gcongr
    _ ≤ (4 * r + 1) * exp (r / 2) := by unfold b; linarith [Real.one_le_exp (by positivity : 0 ≤ r/2)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le

private lemma psi_of_mgf_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF S c P)
    {M : ℝ} (hM : 0 < M) (hc : (c : ℝ) ≤ 9 * M ^ 2) :
    HasPsi2Bound P S (12 * M) := by
  refine ⟨by positivity, fun h0 ↦ by linarith, fun _ ↦ ?_⟩
  let θ : ℝ := (12 * M)⁻¹ ^ 2
  let C0 : ℝ := 9 * M ^ 2
  have hθ : 0 ≤ θ := sq_nonneg _
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hθC0 : θ * C0 = (1 / 16 : ℝ) := by
    dsimp [θ, C0]
    field_simp [ne_of_gt hM]
    ring
  have hexp1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hθ_small : θ * C0 * Real.exp 1 < 1 := by
    rw [hθC0]
    linarith
  have hfun_eq :
      (fun ω ↦ Real.exp ((S ω / (12 * M)) ^ 2)) =
        (fun ω ↦ Real.exp (θ * S ω ^ 2)) := by
    funext ω
    congr 1
    dsimp [θ]
    rw [div_eq_mul_inv, mul_pow]
    ring
  rw [hfun_eq]
  refine ⟨HansonWright.integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le h hθ hC0 hc hθ_small, ?_⟩
  have htail :=
    HansonWright.integral_exp_mul_sq_le_one_add_tail_of_hasSubgaussianMGF_of_le
      h hθ hC0 hc hθ_small
  rw [hθC0] at htail
  have hden_pos : 0 < 1 - (1 / 16 : ℝ) * Real.exp 1 := by linarith
  have htail_le_one :
      Real.exp 1 * ((1 / 16 : ℝ) * Real.exp 1 * (1 - (1 / 16 : ℝ) * Real.exp 1)⁻¹) ≤ 1 := by
    have heq :
        Real.exp 1 * ((1 / 16 : ℝ) * Real.exp 1 * (1 - (1 / 16 : ℝ) * Real.exp 1)⁻¹) =
          ((Real.exp 1) ^ 2 / 16) / (1 - (1 / 16 : ℝ) * Real.exp 1) := by
      rw [div_eq_mul_inv]
      ring
    rw [heq, div_le_one hden_pos]
    nlinarith [hexp1_pos, hexp1_lt3]
  linarith [htail, htail_le_one]

private lemma psi_of_mgf {X : Ω → ℝ} {L : ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c P) (hL : 0 ≤ L) (hc : (c : ℝ) ≤ 9 * L ^ 2) :
    HasPsi2Bound P X (12 * L) := by
  rcases hL.eq_or_lt with he | hp
  · subst L
    have hz : c = 0 := NNReal.coe_eq_zero.mp (le_antisymm (by simpa using hc) c.2)
    subst c
    rw [mul_zero]
    exact ⟨le_rfl, fun _ ↦ h.ae_eq_zero_of_hasSubgaussianMGF_zero, fun e ↦ (lt_irrefl _ e).elim⟩
  exact psi_of_mgf_pos h hp hc

abbrev ArrayRows (m n : ℕ) := Fin m → V n

def rowLinComb (x : ArrayRows m n) (a : V m) : V n := ∑ i, a i • x i

def opTrace (S : V n →L[ℝ] V n) : ℝ :=
  ∑ k : Fin n, ⟪EuclideanSpace.single k (1 : ℝ), S (EuclideanSpace.single k (1 : ℝ))⟫

/-- Only the scalar projections enter the row estimates. -/
private structure Rows (P : Measure Ω) (X : Ω → ArrayRows m n)
    (S : V n →L[ℝ] V n) (K : ℝ) : Prop where
  pos : 1 ≤ K
  meas : ∀ i, Measurable (fun ω ↦ X ω i)
  indep : iIndepFun (fun i ω ↦ X ω i) P
  mean : ∀ i (v : V n), ∫ ω, ⟪v, X ω i⟫ ∂P = 0
  second : ∀ i (v : V n), ∫ ω, ⟪v, X ω i⟫ ^ 2 ∂P = ⟪v, S v⟫
  mgf : ∀ i (v : V n), HasSubgaussianMGF (fun ω ↦ ⟪v, X ω i⟫)
    ⟨9 * (K * √‖S‖ * ‖v‖)^2, by positivity⟩ P

variable {X Y : Ω → ArrayRows m n} {S H : V n →L[ℝ] V n} {K : ℝ}

private lemma quad_le (S : V n →L[ℝ] V n) (v : V n) :
    ⟪v, S v⟫ ≤ (√‖S‖ * ‖v‖)^2 := by
  rw [mul_pow, sq_sqrt (norm_nonneg _)]
  exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (S.le_opNorm v) (norm_nonneg v)).trans_eq (by ring))

private lemma rows_of_psi (h : MultiplierProcess.SubGaussianRows P X S K) : Rows P X S K := by
  refine ⟨h.K_ge, h.meas, h.indep, h.mean_zero, fun i v ↦ by
    simpa only [sq] using h.cov_eq i v v, ?_⟩
  intro i v
  have hK := zero_le_one.trans h.K_ge
  apply hasSubgaussianMGF_mono_param (mgf_of_psi (measurable_const.inner (h.meas i))
    (h.mean_zero i v) (h.psi2_le i v))
  change 9 * (K * √(max 0 ⟪v, S v⟫)) ^ 2 ≤ 9 * (K * √‖S‖ * ‖v‖)^2
  rw [mul_assoc K]
  have hh : √(max 0 ⟪v, S v⟫) ≤ √‖S‖ * ‖v‖ :=
    (sqrt_le_left (by positivity)).mpr (max_le (sq_nonneg _) (quad_le S v))
  gcongr

/-- Independent rows with the law of a standard Gaussian mapped by a
self-adjoint square root of the covariance. -/
structure GaussianRows (P : Measure Ω) (X : Ω → ArrayRows m n) (H : V n →L[ℝ] V n) : Prop where
  symm : H.adjoint = H
  meas : ∀ i, Measurable (fun ω ↦ X ω i)
  indep : iIndepFun (fun i ω ↦ X ω i) P
  law : ∀ i, P.map (fun ω ↦ X ω i) = (stdGaussian (V n)).map H

private lemma normal_second (v : V n) :
    ∫ x, ⟪v, x⟫ ^ 2 ∂stdGaussian (V n) = ‖v‖ ^ 2 := by
  let L := innerSL ℝ v
  have h := variance_of_integral_eq_zero L.measurable.aemeasurable (integral_strongDual_stdGaussian L)
  rw [← show Var[L; stdGaussian (V n)] = ‖v‖ ^ 2 by
    rw [variance_dual_stdGaussian L]; simp [L, innerSL_apply_norm]]
  exact h.symm

private lemma GaussianRows.rows (h : GaussianRows P X H) : Rows P X (H ∘L H) 1 := by
  have he (v x : V n) : ⟪v, H x⟫ = ⟪H v, x⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, h.symm]
  have hv (v : V n) : ⟪v, (H ∘L H) v⟫ = ‖H v‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, he, real_inner_self_eq_norm_sq]
  have transfer (i : Fin m) (f : V n → ℝ) (hf : Measurable f) :
      ∫ ω, f (X ω i) ∂P = ∫ x, f (H x) ∂stdGaussian (V n) := by
    rw [← integral_map (h.meas i).aemeasurable hf.aestronglyMeasurable, h.law i,
      integral_map H.measurable.aemeasurable hf.aestronglyMeasurable]
  refine ⟨le_rfl, h.meas, h.indep, ?_, ?_, ?_⟩
  · intro i v
    rw [transfer i (fun x ↦ ⟪v, x⟫) (by fun_prop)]
    simp_rw [he]
    exact integral_strongDual_stdGaussian (innerSL ℝ (H v))
  · intro i v
    rw [transfer i (fun x ↦ ⟪v, x⟫ ^ 2) (by fun_prop)]
    simp_rw [he, normal_second, hv]
  · intro i v
    have hm (t : ℝ) : mgf (fun ω ↦ ⟪v, X ω i⟫) P t = exp (‖H v‖^2 * t^2 / 2) := by
      unfold mgf
      rw [transfer i (fun x ↦ exp (t * ⟪v, x⟫)) (by fun_prop)]
      simp_rw [he]
      exact HansonWright.integral_exp_innerSL_stdGaussian (H v) t
    refine ⟨fun t ↦ mgf_pos_iff.mp (by rw [hm]; positivity), fun t ↦ ?_⟩
    change _ ≤ exp (9 * (1 * √‖H ∘L H‖ * ‖v‖)^2 * t^2 / 2)
    rw [hm, one_mul]
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
    rw [← hv]
    exact (quad_le _ _).trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1 : ℝ) ≤ 9))

omit [IsProbabilityMeasure P] in
private lemma Rows.measurable (h : Rows P X S K) : Measurable X := Measurable.of_eval h.meas

omit [IsProbabilityMeasure P] in
private lemma Rows.mem (h : Rows P X S K) (q : ℝ≥0∞) (hq : q ≠ ∞) : MemLp X q P := by
  refine memLp_pi_iff.mpr fun i ↦ memLp_piLp_iff.mpr fun j ↦ ?_
  simpa [EuclideanSpace.inner_single_left, ENNReal.coe_toNNReal hq] using
    (h.mgf i (EuclideanSpace.single j 1)).memLp q.toNNReal

private lemma Rows.project (h : Rows P X S K) (a : V m) (v : V n) :
    HasPsi2Bound P (fun ω ↦ ⟪v, rowLinComb (X ω) a⟫) (12 * (K * √‖S‖ * ‖a‖) * ‖v‖) := by
  have hi : iIndepFun (fun i ω ↦ ⟪v, X ω i⟫) P :=
    h.indep.comp (fun _ x ↦ ⟪v, x⟫) (by intro i; fun_prop)
  have hg := HansonWright.hasSubgaussianMGF_finset_sum_const_mul_of_iIndepFun hi
    (s := univ) (c := fun _ ↦ ⟨9 * (K * √‖S‖ * ‖v‖)^2, by positivity⟩)
    (fun i _ ↦ h.mgf i v) (fun i ↦ a i)
  have hK := zero_le_one.trans h.pos
  simp only [rowLinComb, inner_sum, real_inner_smul_right, mul_assoc (12 : ℝ)]
  refine psi_of_mgf hg (by positivity) ?_
  rw [NNReal.coe_sum]
  refine le_of_eq (Eq.trans (b := ∑ i, a i ^ 2 * (9 * (K * √‖S‖ * ‖v‖)^2)) ?_ ?_)
  · refine sum_congr rfl fun i _ ↦ ?_
    change (Real.toNNReal (a i ^ 2) : ℝ) * _ = _
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
  · rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]
    ring

/-! ### Second moments and the norm of a weighted sum -/

private def basisVec (j : Fin n) := EuclideanSpace.single j (1 : ℝ)

private lemma norm_sq (x : V n) : ‖x‖ ^ 2 = ∑ j, ⟪basisVec j, x⟫ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, basisVec, EuclideanSpace.inner_single_left]

private lemma Rows.energy (h : Rows P X S K) (a : V m) :
    ∫ ω, ‖rowLinComb (X ω) a‖ ^ 2 ∂P = ‖a‖ ^ 2 * opTrace S := by
  have hs (v : V n) : Integrable (fun ω ↦ ⟪v, rowLinComb (X ω) a⟫ ^ 2) P ∧
      ∫ ω, ⟪v, rowLinComb (X ω) a⟫ ^ 2 ∂P = ‖a‖ ^ 2 * ⟪v, S v⟫ := by
    let f (i : Fin m) (ω : Ω) := a i * ⟪v, X ω i⟫
    have hi : iIndepFun f P := h.indep.comp (fun i x ↦ a i * ⟪v, x⟫) (by intro i; fun_prop)
    have hm (i : Fin m) : MemLp (f i) 2 P := by
      simpa using ((h.mgf i v).const_mul (a i)).memLp 2
    have ht : MemLp (∑ i, f i) 2 P := memLp_finsetSum' _ fun i _ ↦ hm i
    have hz : ∫ ω, (∑ i, f i) ω ∂P = 0 := by
      rw [show (∑ i, f i) = fun ω ↦ ∑ i, f i ω by ext; simp,
        integral_finsetSum _ fun i _ ↦ (hm i).integrable (by norm_num)]
      simp [f, integral_const_mul, h.mean]
    have he : (fun ω ↦ ⟪v, rowLinComb (X ω) a⟫) = ∑ i, f i := by
      ext ω
      simp [rowLinComb, inner_sum, real_inner_smul_right, f]
    simp_rw [show ∀ ω, ⟪v, rowLinComb (X ω) a⟫ = (∑ i, f i) ω from congrFun he]
    refine ⟨ht.integrable_sq, ?_⟩
    rw [← variance_of_integral_eq_zero ht.aemeasurable hz,
      IndepFun.variance_sum (fun i _ ↦ hm i) (fun _ _ _ _ hij ↦ hi.indepFun hij),
      EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold f
    rw [variance_const_mul, variance_of_integral_eq_zero (h.mgf i v).integrable.aemeasurable
      (h.mean i v), h.second]
  simp_rw [norm_sq (rowLinComb _ _)]
  rw [integral_finsetSum _ fun j _ ↦ (hs (basisVec j)).1]
  simp_rw [fun j ↦ (hs (basisVec j)).2, ← Finset.mul_sum]
  rfl

private lemma Rows.row_energy (h : Rows P X S K) (i : Fin m) :
    ∫ ω, ‖X ω i‖ ^ 2 ∂P = opTrace S := by
  simpa [rowLinComb, basisVec, PiLp.single_apply] using h.energy (basisVec i)

private lemma width_ball (n : ℕ) :
    gaussWidth (Metric.closedBall (0 : V n) 1) ≤ √n := by
  let μ := stdGaussian (V n)
  have hm : MemLp (fun g : V n ↦ ‖g‖) 2 μ := IsGaussian.memLp_two_id.norm
  have hs : ∫ g : V n, ‖g‖ ^ 2 ∂μ = n := by
    simp_rw [norm_sq]
    have hi (j : Fin n) : Integrable (fun g ↦ ⟪basisVec j, g⟫ ^ 2) μ :=
      (IsGaussian.memLp_dual μ (innerSL ℝ (basisVec j)) 2 (by simp)).integrable_sq
    rw [integral_finsetSum _ fun j _ ↦ hi j]
    simp [μ, normal_second, basisVec]
  have ht : (∫ g : V n, ‖g‖ ∂μ) ^ 2 ≤ n := by
    have h := variance_nonneg (X := fun g : V n ↦ ‖g‖) (μ := μ)
    rw [variance_eq_sub hm] at h
    simp only [Pi.pow_apply, hs] at h
    exact sub_nonneg.mp h
  have h0 : (0 : V n) ∈ Metric.closedBall (0 : V n) 1 := Metric.mem_closedBall_self (by norm_num)
  apply le_trans _ (Real.le_sqrt_of_sq_le ht)
  exact integral_mono (integrable_support ⟨0, h0⟩ Metric.isBounded_closedBall)
    (hm.integrable (by norm_num)) fun g ↦ support_le ⟨0, h0⟩ fun x hx ↦
      (real_inner_le_norm g x).trans (mul_le_of_le_one_right (norm_nonneg _)
        (mem_closedBall_zero_iff.mp hx))

private lemma Rows.norm_tail (h : Rows P X S K) (a : V m) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | C_gc * (12 * (K * √‖S‖ * ‖a‖)) * (√n + u) < ‖rowLinComb (X ω) a‖} ≤
      2 * exp (-u ^ 2) := by
  have hK := zero_le_one.trans h.pos
  have hc := zero_le_one.trans one_le_C_gc
  let T := Metric.closedBall (0 : V n) 1
  have h0 : (0 : V n) ∈ T := Metric.mem_closedBall_self (by norm_num)
  have hr : setRad T ≤ 1 := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.mp hx
  refine (measureReal_mono ?_).trans (genericChaining_linear P (fun ω ↦ rowLinComb (X ω) a)
    T (12 * (K * √‖S‖ * ‖a‖)) (by positivity) h0 Metric.isBounded_closedBall (h.project a) u hu)
  intro ω hω
  let z := rowLinComb (X ω) a
  change C_gc * (12 * (K * √‖S‖ * ‖a‖)) * (√n + u) < ‖z‖ at hω
  have hz : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hω
  refine ⟨‖z‖⁻¹ • z, mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hz.ne']
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (add_le_add (width_ball n) (mul_le_of_le_one_right hu hr)) (by positivity)) ?_
    change _ < |⟪z, ‖z‖⁻¹ • z⟫|
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hz.ne',
      abs_of_pos hz]
    exact hω

private def bil (x y : ArrayRows m n) (a : V m) := ⟪rowLinComb x a, rowLinComb y a⟫

/-- The length of the projection direction stays inside the event when
we average over the independent rows. -/
private lemma conditional_tail (hx : Rows P X S K) (hy : Rows P Y S K)
    (hi : IndepFun X Y P) (a b : V m) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u * (12 * (K * √‖S‖ * ‖a‖) * ‖rowLinComb (Y ω) b‖) <
      |⟪rowLinComb (Y ω) b, rowLinComb (X ω) a⟫|} ≤ 2 * exp (-u ^ 2) := by
  let E : Set (ArrayRows m n × ArrayRows m n) := {z |
    u * (12 * (K * √‖S‖ * ‖a‖) * ‖rowLinComb z.2 b‖) <
      |⟪rowLinComb z.2 b, rowLinComb z.1 a⟫|}
  have he : MeasurableSet E := by
    unfold E rowLinComb
    apply measurableSet_lt <;> fun_prop
  have hm := hx.measurable
  have hn := hy.measurable
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  change (P ((fun ω ↦ (X ω, Y ω)) ⁻¹' E)).toReal ≤ _
  rw [← Measure.map_apply (hm.prodMk hn) he, hi.map_prod_eq_prod_map_map
    hm.aemeasurable hn.aemeasurable, Measure.prod_apply_symm he]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (2 * exp (-u ^ 2))) ?_).trans (by simp)
  intro y
  have hyE : MeasurableSet ((fun x ↦ (x, y)) ⁻¹' E) :=
    he.preimage (measurable_id.prodMk measurable_const)
  change P.map X ((fun x ↦ (x, y)) ⁻¹' E) ≤ ENNReal.ofReal (2 * exp (-u ^ 2))
  rw [Measure.map_apply hm hyE]
  exact (ofReal_measureReal (measure_ne_top P _)).symm.le.trans
    (ENNReal.ofReal_le_ofReal ((hx.project a (rowLinComb y b)).scaled hu))

private def coarse (n : ℕ) (L r u : ℝ) := C_gc * (12 * (L * r))^2 * u * (√n + u)

private lemma point_tail (hx : Rows P X S K) (hy : Rows P Y S K)
    (hi : IndepFun X Y P) {a : V m} {r u : ℝ} (ha : ‖a‖ ≤ r) (hu : 0 ≤ u) :
    P.real {ω | coarse n (K * √‖S‖) r u < |bil (X ω) (Y ω) a|} ≤ 4 * exp (-u ^ 2) := by
  have hK := zero_le_one.trans hx.pos
  have hc := zero_le_one.trans one_le_C_gc
  have hr := (norm_nonneg _).trans ha
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (conditional_tail hx hy hi a a hu) (hy.norm_tail a hu)).trans (by linarith)))
  intro ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_cases he : u * (12 * (K * √‖S‖ * ‖a‖) * ‖rowLinComb (Y ω) a‖) <
      |⟪rowLinComb (Y ω) a, rowLinComb (X ω) a⟫|
  · exact Or.inl he
  have hs := le_of_not_gt he
  right
  by_contra he'
  have ht := le_of_not_gt he'
  change coarse n (K * √‖S‖) r u < |⟪rowLinComb (X ω) a, rowLinComb (Y ω) a⟫| at hω
  rw [real_inner_comm] at hω
  apply hω.not_ge
  refine hs.trans ?_
  calc
    _ ≤ u * (12 * (K * √‖S‖ * ‖a‖) * (C_gc * (12 * (K * √‖S‖ * ‖a‖)) * (√n + u))) := by
      gcongr
    _ = coarse n (K * √‖S‖) ‖a‖ u := by unfold coarse; ring
    _ ≤ _ := by unfold coarse; gcongr

/-! ### A chain with a random increment scale

As in GenericChaining.Tail, a summable budget covers all edges. Here the
first point has its own tail, so the random scale only multiplies the width.
-/

section Chain
variable {u L B : ℝ}

private theorem level_budget (n : ℕ) (hu : 0 ≤ u) :
    (capacity n : ℝ)^4 * (4 * exp (-(u + 3 * weight n)^2)) ≤
      4 * exp (-u^2) * (1/2 : ℝ)^(n+1) := by
  have hcap : 0 < (capacity n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_capacity n)
  have hle : (2 : ℝ)^(n+1) ≤ capacity n := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  have he : 5 * log (capacity n) ≤ 9 * weight n ^ 2 := by
    rw [weight_sq, log_capacity]
    have hh : 0 ≤ (2 : ℝ)^n := by positivity
    linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le hh]
  have he' : (capacity n : ℝ)^5 * exp (-(u + 3 * weight n)^2) ≤ exp (-u^2) := by
    rw [← exp_log (pow_pos hcap 5), ← exp_add, log_pow, exp_le_exp]
    norm_num
    nlinarith [mul_nonneg hu (weight_pos n).le]
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (n+1))]
  refine le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) ?_
  linarith

private theorem geometric_budget (N : ℕ) : ∑ n ∈ range N, (1/2 : ℝ)^(n+1) ≤ 1 := by
  have h (k : ℕ) : ∑ n ∈ range k, (1/2 : ℝ)^(n+1) = 1 - (1/2 : ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  exact sub_le_self _ (by positivity)

private theorem start_level (hu : 1/2 ≤ u) : ∃ k, u ≤ weight k ∧ weight k ≤ 2*u := by
  have hex : ∃ n, u ≤ weight n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (u ^ 2)
    have hpow : (n : ℝ) < 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
    exact ⟨n, by nlinarith [weight_sq n, weight_pos n]⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases he : Nat.find hex with
  | zero => rw [show weight 0 = 1 by simp [weight]]; linarith
  | succ k =>
    have h := lt_of_not_ge (Nat.find_min hex (show k < Nat.find hex by omega))
    linarith [(weight_step k).2]

variable {E : Type} [PseudoMetricSpace E] {F : Finset E} {q : ℕ → E → E}

private def edges {E : Type} (F : Finset E) (q : ℕ → E → E) (i : ℕ) :=
  F.image (q i) ×ˢ F.image (q (i+1))

private lemma edges_size {E : Type} [PseudoMetricSpace E] {F : Finset E} {q : ℕ → E → E}
    (hq : Admissible F q) (i : ℕ) : (edges F q i).card * 2 ≤ capacity i ^ 4 := by
  rw [edges, card_product]
  have h := Nat.mul_le_mul (Nat.mul_le_mul (hq.size i) (hq.size (i+1))) (two_le_capacity i)
  rw [capacity_succ] at h
  exact h.trans_eq (by ring)

private lemma follow (hc : costLE F q B)
    (hL : 0 ≤ L) {R : ℝ} (Z : E → ℝ) {x : E} (hx : x ∈ F)
    {k N : ℕ} (hk : u ≤ weight k) (hkN : k ≤ N)
    (hend : q N x = x) (hstart : |Z (q k x)| ≤ R)
    (good : ∀ i ≤ N, ∀ e ∈ edges F q i, |Z e.1 - Z e.2| ≤
      (u + 3 * weight i) * (L * dist e.1 e.2)) :
    |Z x| ≤ R + 8*L*B := by
  let C (n : ℕ) := ∑ i ∈ range n, weight i * dist x (q i x)
  have cp (n : ℕ) : 0 ≤ C n :=
    sum_nonneg fun i _ => mul_nonneg (weight_pos i).le dist_nonneg
  have cs (n : ℕ) : C (n+1) = C n + weight n * dist x (q n x) := sum_range_succ _ _
  have h (n : ℕ) (hkn : k ≤ n) (hnN : n ≤ N) :
      u ≤ weight n ∧ |Z (q n x)| ≤ R + 4*L*(C n + C (n+1)) := by
    induction n, hkn using Nat.le_induction with
    | base =>
      exact ⟨hk, hstart.trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity : 0 ≤ 4*L) (add_nonneg (cp k) (cp (k+1)))))⟩
    | succ n _ ih =>
      obtain ⟨hun, ih'⟩ := ih (by omega)
      have hw : weight n ≤ weight (n+1) := by linarith [(weight_step n).1, weight_pos n]
      refine ⟨hun.trans hw, ?_⟩
      have he : |Z (q n x) - Z (q (n+1) x)| ≤
          (u + 3 * weight n) * (L * dist (q n x) (q (n+1) x)) :=
        good n (by omega) (q n x, q (n+1) x)
          (mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩)
      have hd' : weight n * dist (q n x) (q (n+1) x) ≤ C (n+2) - C n := by
        have ht := dist_triangle (q n x) x (q (n+1) x)
        rw [dist_comm (q n x) x] at ht
        rw [cs (n+1), cs n]
        linarith [mul_le_mul_of_nonneg_left ht (weight_pos n).le,
          mul_le_mul_of_nonneg_right hw (dist_nonneg (x := x) (y := q (n+1) x))]
      have hinc : |Z (q n x) - Z (q (n+1) x)| ≤ 4*L*(C (n+2) - C n) := by
        refine he.trans ?_
        calc
          _ ≤ 4 * weight n * (L * dist (q n x) (q (n+1) x)) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hL dist_nonneg)
          _ = 4 * L * (weight n * dist (q n x) (q (n+1) x)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hd' (by positivity)
      have ht := abs_sub_le (Z (q (n+1) x)) (Z (q n x)) 0
      rw [abs_sub_comm (Z (q (n+1) x)) (Z (q n x))] at ht
      simp only [sub_zero] at ht
      linarith
  have hh := (h N hkN le_rfl).2
  rw [hend] at hh
  have hb : C N + C (N+1) ≤ B+B := add_le_add (hc x hx N) (hc x hx (N+1))
  linarith [mul_le_mul_of_nonneg_left hb hL]

set_option maxHeartbeats 600000 in
/-- Uniform comparison when the increment scale is itself random.
Each projection pair pays for both its first endpoint and its edge. -/
private lemma finite_tail {T : Set E} (hsub : (F : Set E) ⊆ T)
    (hq : Admissible F q) (hc : costLE F q B)
    (Z : E → Ω → ℝ) (R : ℝ → ℝ) (M : Ω → ℝ)
    (hr : MonotoneOn R (Set.Ici 0)) (hm : ∀ ω, 0 ≤ M ω)
    (hpt : ∀ a ∈ T, ∀ v : ℝ, 0 ≤ v → P.real {ω | R v < |Z a ω|} ≤ 4 * exp (-v^2))
    (hinc : ∀ a ∈ T, ∀ b ∈ T, ∀ v : ℝ, 0 ≤ v →
      P.real {ω | v * (M ω * dist a b) < |Z a ω - Z b ω|} ≤ 4 * exp (-v^2))
    (hu : 1 ≤ u) :
    P.real {ω | ∃ x ∈ F, R (7*u) + 8*M ω*B < |Z x ω|} ≤
      4 * exp (-u^2) := by
  have hu' := zero_le_one.trans hu
  obtain ⟨k, hk, hk'⟩ := start_level (u := u) (by linarith)
  obtain ⟨l, hl⟩ := hq.exact_from
  let N := max k l
  let v i := u + 3 * weight i
  have hv (i : ℕ) : 0 ≤ v i := add_nonneg hu' (mul_nonneg (by norm_num) (weight_pos i).le)
  let bad (i : ℕ) (e : E × E) := {ω | R (v i) < |Z e.1 ω|} ∪
    {ω | v i * (M ω * dist e.1 e.2) < |Z e.1 ω - Z e.2 ω|}
  let A (i : ℕ) := ⋃ e ∈ edges F q i, bad i e
  have hA (i : ℕ) : P.real (A i) ≤ 4 * exp (-u^2) * (1/2 : ℝ)^(i+1) := by
    have hc' := edges_size hq i
    have hmem {x j} (hx : x ∈ F.image (q j)) : x ∈ T := by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact hsub (hq.mem j y hy)
    refine (measureReal_biUnion_finset_le (edges F q i) (bad i)).trans ?_
    refine (sum_le_card_nsmul _ _ (2 * (4 * exp (-(v i)^2))) ?_).trans ?_
    · intro e he
      obtain ⟨ha, hb⟩ := mem_product.mp he
      rw [two_mul]
      exact (measureReal_union_le _ _).trans (add_le_add (hpt _ (hmem ha) _ (hv i))
        (hinc _ (hmem ha) _ (hmem hb) _ (hv i)))
    · rw [nsmul_eq_mul, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)).trans
        (level_budget i hu')
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le (range (N+1)) A).trans ?_)
  · rintro ω ⟨x, hx, he⟩
    by_contra hn
    have hg (i : ℕ) (hi : i ≤ N) (e) (hem : e ∈ edges F q i) : ω ∉ bad i e :=
      fun h ↦ hn (Set.mem_iUnion₂.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi),
        Set.mem_iUnion₂.mpr ⟨e, hem, h⟩⟩)
    have hkN : k ≤ N := le_max_left _ _
    have h0 : |Z (q k x) ω| ≤ R (7*u) := by
      have h : |Z (q k x) ω| ≤ R (v k) := le_of_not_gt fun hh ↦
        hg k hkN (q k x, q (k+1) x) (mem_product.mpr
          ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩) (Or.inl hh)
      exact h.trans (hr (hv k) (by show 0 ≤ 7*u; positivity) (by unfold v; linarith))
    exact he.not_ge (follow hc
      (hm ω) (fun a ↦ Z a ω) hx hk hkN (hl N (le_max_right _ _) x hx) h0
      (fun i hi e hem ↦ le_of_not_gt fun hh ↦ hg i hi e hem (Or.inr hh)))
  · refine (sum_le_sum (fun i _ ↦ hA i)).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) (geometric_budget _)

end Chain

/-! ### Suprema over bounded sets

Strict exceedances are open in the data. This allows arbitrary bounded
index sets, even when the index set is not measurable.
-/

variable {T : Set (V m)}

private def supAbs (T : Set (V m)) (f : V m → ℝ) := sSup ((fun a ↦ |f a|) '' T)

private lemma sup_le (hne : T.Nonempty) {f : V m → ℝ} {b : ℝ}
    (h : ∀ a ∈ T, |f a| ≤ b) : supAbs T f ≤ b := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

private lemma le_sup_abs (hT : Bornology.IsBounded T) {f : V m → ℝ}
    (hf : Continuous f) {a : V m} (ha : a ∈ T) : |f a| ≤ supAbs T f := by
  have hb := (hT.isCompact_closure.image hf.abs).bddAbove
  exact le_csSup (hb.mono (Set.image_mono subset_closure)) ⟨a, ha, rfl⟩

private lemma sup_nn {f : V m → ℝ} : 0 ≤ supAbs T f := by
  rcases T.eq_empty_or_nonempty with h | h
  · simp [supAbs, h]
  exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)

private lemma sup_meas {E : Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (hne : T.Nonempty) (hT : Bornology.IsBounded T) {f : E → V m → ℝ}
    (hf : ∀ x, Continuous (f x)) (hg : ∀ a, Continuous fun x ↦ f x a) :
    Measurable fun x ↦ supAbs T (f x) := by
  apply measurable_of_Ioi
  intro b
  have he : (fun x ↦ supAbs T (f x)) ⁻¹' Set.Ioi b = ⋃ a ∈ T, {x | b < |f x a|} := by
    ext x
    constructor
    · intro hx
      by_contra hn
      exact (not_le_of_gt hx) (sup_le hne fun a ha ↦ le_of_not_gt fun hh ↦
        hn (Set.mem_iUnion₂.mpr ⟨a, ha, hh⟩))
    · intro hx
      obtain ⟨a, ha, hh⟩ := Set.mem_iUnion₂.mp hx
      exact lt_of_lt_of_le hh (le_sup_abs hT (hf x) ha)
  rw [he]
  exact (isOpen_biUnion fun a _ ↦ isOpen_lt continuous_const (hg a).abs).measurableSet

private def centered (S : V n →L[ℝ] V n) (x : ArrayRows m n) (a : V m) :=
  ‖rowLinComb x a‖ ^ 2 - ‖a‖ ^ 2 * opTrace S

private def fluct (T : Set (V m)) (S : V n →L[ℝ] V n) (x : ArrayRows m n) :=
  supAbs T (centered S x)

private def cross (T : Set (V m)) (x y : ArrayRows m n) := supAbs T (bil x y)

private def diagonal (S : V n →L[ℝ] V n) (x : ArrayRows m n) (a : V m) :=
  ∑ i, a i * a i * (‖x i‖ ^ 2 - opTrace S)

private def off (x : ArrayRows m n) (a : V m) :=
  ∑ i, ∑ j ∈ univ.erase i, a i * a j * ⟪x i, x j⟫

private lemma bil_eq (x y : ArrayRows m n) (a : V m) :
    bil x y a = ∑ i, ∑ j, a i * a j * ⟪x i, y j⟫ := by
  unfold bil rowLinComb
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]

private lemma center_eq (S : V n →L[ℝ] V n) (x : ArrayRows m n) (a : V m) :
    centered S x a = off x a + diagonal S x a := by
  have hb : ‖rowLinComb x a‖ ^ 2 = ∑ i, ∑ j, a i * a j * ⟪x i, x j⟫ := by
    rw [← bil_eq, bil, real_inner_self_eq_norm_sq]
  unfold centered off diagonal
  rw [hb, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← add_sum_erase _ _ (mem_univ i), real_inner_self_eq_norm_sq]
  ring

private lemma fluct_meas (hne : T.Nonempty) (hT : Bornology.IsBounded T) (S : V n →L[ℝ] V n) :
    Measurable (fluct T S) :=
  sup_meas hne hT (f := centered S) (by intro x; unfold centered rowLinComb; fun_prop)
    (by intro a; unfold centered rowLinComb; fun_prop)

set_option maxHeartbeats 500000 in
private lemma cross_meas (hne : T.Nonempty) (hT : Bornology.IsBounded T) :
    Measurable (fun z : ArrayRows m n × ArrayRows m n ↦ cross T z.1 z.2) :=
  sup_meas hne hT (f := fun z : ArrayRows m n × ArrayRows m n ↦ bil z.1 z.2)
    (by intro x; unfold bil rowLinComb; fun_prop)
    (by intro a; unfold bil rowLinComb; fun_prop)

private lemma component_le (hT : Bornology.IsBounded T) {a : V m} (ha : a ∈ T) (i : Fin m) :
    |a i| ≤ setRad T := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le a i).trans (norm_le_setRad hT ha)

private lemma lin_bound (hT : Bornology.IsBounded T) {a : V m} (ha : a ∈ T)
    (x : ArrayRows m n) : ‖rowLinComb x a‖ ≤ (m * setRad T) * ‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  have hr := (norm_nonneg _).trans (norm_le_setRad hT ha)
  calc
    _ ≤ ∑ _i : Fin m, setRad T * ‖x‖ := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (component_le hT ha i) (norm_le_pi_norm x i) (norm_nonneg _) hr
    _ = _ := by simp [mul_assoc]

omit [IsProbabilityMeasure P] in
private lemma Rows.sq_mem (h : Rows P X S K) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp (fun ω ↦ ‖X ω‖ ^ 2) q P := by
  have h' := (h.mem (q * 2) (by finiteness)).norm_rpow_div 2
  rw [ENNReal.mul_div_cancel_right (by simp) (by simp)] at h'
  simpa [Real.rpow_two] using h'

omit [IsProbabilityMeasure P] in
private lemma mem_sup {q : ℝ≥0∞} {f : Ω → V m → ℝ} {g : Ω → ℝ}
    (hne : T.Nonempty) (hm : Measurable (fun ω ↦ supAbs T (f ω)))
    (hg : MemLp g q P) (hb : ∀ ω, ∀ a ∈ T, |f ω a| ≤ g ω) :
    MemLp (fun ω ↦ supAbs T (f ω)) q P := by
  refine hg.mono' hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg sup_nn]
  exact sup_le hne (hb ω)

private lemma Rows.fluct_mem (h : Rows P X S K) (hne : T.Nonempty) (hT : Bornology.IsBounded T)
    {q : ℝ≥0∞} (hq : q ≠ ∞) : MemLp (fun ω ↦ fluct T S (X ω)) q P := by
  have hr := (norm_nonneg _).trans (norm_le_setRad hT hne.choose_spec)
  refine mem_sup (f := fun ω ↦ centered S (X ω)) hne
    ((fluct_meas hne hT S).comp h.measurable)
    (((h.sq_mem hq).const_mul ((m * setRad T)^2)).add (memLp_const (setRad T ^ 2 * |opTrace S|))) ?_
  intro ω a ha
  change |‖rowLinComb (X ω) a‖^2 - ‖a‖^2 * opTrace S| ≤
    (m * setRad T)^2 * ‖X ω‖^2 + setRad T^2 * |opTrace S|
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (lin_bound hT ha _) 2
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    gcongr
    exact norm_le_setRad hT ha

private lemma cross_bound (hT : Bornology.IsBounded T) {a : V m} (ha : a ∈ T)
    (x y : ArrayRows m n) :
    |bil x y a| ≤ (m * setRad T)^2 * (‖x‖^2 + ‖y‖^2) := by
  have hr := (norm_nonneg _).trans (norm_le_setRad hT ha)
  unfold bil
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (lin_bound hT ha x)
    (lin_bound hT ha y) (norm_nonneg _) (by positivity)).trans ?_)
  have ht : ‖x‖ * ‖y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  convert mul_le_mul_of_nonneg_left ht (sq_nonneg (m * setRad T)) using 1
  ring

set_option maxHeartbeats 400000 in
omit [IsProbabilityMeasure P] in
private lemma cross_mem (hx : Rows P X S K) (hy : Rows P Y S K)
    (hne : T.Nonempty) (hT : Bornology.IsBounded T)
    {q : ℝ≥0∞} (hq : q ≠ ∞) : MemLp (fun ω ↦ cross T (X ω) (Y ω)) q P := by
  have hm : Measurable (fun ω ↦ cross T (X ω) (Y ω)) := by
    have hpair : Measurable (fun ω ↦ (X ω, Y ω)) := hx.measurable.prodMk hy.measurable
    have ht := Measurable.comp (cross_meas (n := n) hne hT) hpair
    simp only [Function.comp_def] at ht
    exact ht
  exact mem_sup (f := fun ω ↦ bil (X ω) (Y ω)) hne hm
    (((hx.sq_mem hq).add (hy.sq_mem hq)).const_mul ((m * setRad T)^2))
    (fun ω _ ha ↦ cross_bound hT ha (X ω) (Y ω))

private lemma Rows.parts_mem (h : Rows P X S K) (hne : T.Nonempty) (hT : Bornology.IsBounded T)
    {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp (fun ω ↦ supAbs T (off (X ω))) q P ∧ MemLp (fun ω ↦ supAbs T (diagonal S (X ω))) q P := by
  have hr := (norm_nonneg _).trans (norm_le_setRad hT hne.choose_spec)
  have hd : MemLp (fun ω ↦ supAbs T (diagonal S (X ω))) q P := by
    refine mem_sup hne ((sup_meas hne hT (f := diagonal S)
      (by intro x; unfold diagonal; fun_prop)
      (by intro a; unfold diagonal; fun_prop)).comp h.measurable)
      (((h.sq_mem hq).add (memLp_const |opTrace S|)).const_mul (m * setRad T ^ 2)) ?_
    intro ω a ha
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (setRad T ^ 2 * (‖X ω‖ ^ 2 + |opTrace S|)) ?_).trans ?_
    · intro i _
      rw [abs_mul, abs_mul, ← sq]
      refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (component_le hT ha i) 2)
        ((abs_sub _ _).trans ?_) (abs_nonneg _) (sq_nonneg _)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) 2) _
    · simp [mul_assoc]
  refine ⟨mem_sup hne ((sup_meas hne hT (f := off (m := m) (n := n))
    (by intro x; unfold off; fun_prop) (by intro a; unfold off; fun_prop)).comp h.measurable)
    ((h.fluct_mem hne hT hq).add hd) ?_, hd⟩
  intro ω a ha
  rw [show off (X ω) a = centered S (X ω) a - diagonal S (X ω) a by
    rw [center_eq, add_sub_cancel_right]]
  exact (abs_sub _ _).trans (add_le_add
    (le_sup_abs hT (f := centered S (X ω)) (by unfold centered rowLinComb; fun_prop) ha)
    (le_sup_abs hT (f := diagonal S (X ω)) (by unfold diagonal; fun_prop) ha))

/-! ### The random scale is controlled by the centered process -/

private def meanRadius (T : Set (V m)) (S : V n →L[ℝ] V n) :=
  √(max 0 (opTrace S)) * setRad T

private def radius (T : Set (V m)) (S : V n →L[ℝ] V n) (x : ArrayRows m n) :=
  √(fluct T S x) + meanRadius T S

private lemma meanRadius_nn (hne : T.Nonempty) (hT : Bornology.IsBounded T)
    (S : V n →L[ℝ] V n) : 0 ≤ meanRadius T S :=
  mul_nonneg (sqrt_nonneg _) ((norm_nonneg _).trans (norm_le_setRad hT hne.choose_spec))

private lemma radius_nn (hne : T.Nonempty) (hT : Bornology.IsBounded T)
    (S : V n →L[ℝ] V n) (x : ArrayRows m n) : 0 ≤ radius T S x :=
  add_nonneg (sqrt_nonneg _) (meanRadius_nn hne hT _)

private lemma lin_radius (hT : Bornology.IsBounded T) {a : V m} (ha : a ∈ T)
    (S : V n →L[ℝ] V n) (x : ArrayRows m n) : ‖rowLinComb x a‖ ≤ radius T S x := by
  have hb : centered S x a ≤ fluct T S x := (le_abs_self _).trans
    (le_sup_abs hT (by unfold centered rowLinComb; fun_prop) ha)
  have ht : ‖a‖ ^ 2 * opTrace S ≤ meanRadius T S ^ 2 := by
    rw [meanRadius, mul_pow, sq_sqrt (le_max_left _ _), mul_comm (max _ _)]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_le_setRad hT ha) 2)
        (le_max_left _ _))
  have hn : 0 ≤ fluct T S x := sup_nn
  have hr := meanRadius_nn ⟨a, ha⟩ hT S
  unfold centered at hb
  unfold radius
  nlinarith [sq_sqrt hn, sqrt_nonneg (fluct T S x), mul_nonneg (sqrt_nonneg (fluct T S x)) hr]

private def factor (T : Set (V m)) (S : V n →L[ℝ] V n) (K : ℝ) (x y : ArrayRows m n) :=
  12 * (K * √‖S‖) * (radius T S x + radius T S y)

private lemma lin_sub (x : ArrayRows m n) (a b : V m) :
    rowLinComb x (a-b) = rowLinComb x a - rowLinComb x b := by
  simp [rowLinComb, sub_smul, Finset.sum_sub_distrib]

private lemma increment_tail (hx : Rows P X S K) (hy : Rows P Y S K) (hi : IndepFun X Y P)
    (hT : Bornology.IsBounded T) {a b : V m} (ha : a ∈ T) (hb : b ∈ T)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u * (factor T S K (X ω) (Y ω) * dist a b) <
      |bil (X ω) (Y ω) a - bil (X ω) (Y ω) b|} ≤ 4 * exp (-u ^ 2) := by
  have hK := zero_le_one.trans hx.pos
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (conditional_tail hx hy hi (a-b) a hu)
      (conditional_tail hy hx hi.symm (a-b) b hu)).trans (by linarith)))
  intro ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_contra! hn
  obtain ⟨h1,h2⟩ := hn
  have he : bil (X ω) (Y ω) a - bil (X ω) (Y ω) b =
      ⟪rowLinComb (Y ω) a, rowLinComb (X ω) (a-b)⟫ +
      ⟪rowLinComb (X ω) b, rowLinComb (Y ω) (a-b)⟫ := by
    rw [lin_sub, lin_sub, real_inner_comm _ (rowLinComb (Y ω) a), inner_sub_left, inner_sub_right]
    unfold bil
    ring
  simp only [Set.mem_ofPred_eq] at hω
  apply (not_le_of_gt hω)
  rw [he, dist_eq_norm, factor]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have hh := add_le_add (lin_radius hT ha S (Y ω)) (lin_radius hT hb S (X ω))
  convert mul_le_mul_of_nonneg_left hh
    (show 0 ≤ u * (12 * (K * √‖S‖ * ‖a-b‖)) by positivity) using 1 <;> ring

/-- Exhaust a countable dense subset. A strict exceedance on the whole
set occurs on one of its finite subsets. -/
private lemma cross_tail (hx : Rows P X S K) (hy : Rows P Y S K) (hi : IndepFun X Y P)
    (h0 : (0 : V m) ∈ T) (hT : Bornology.IsBounded T) {u : ℝ} (hu : 1 ≤ u) :
    P.real {ω | coarse n (K * √‖S‖) (setRad T) (7*u) +
      8 * factor T S K (X ω) (Y ω) * (majorizingConstant * gaussWidth T) <
      cross T (X ω) (Y ω)} ≤ 4 * exp (-u^2) := by
  have : Nonempty T := ⟨⟨0, h0⟩⟩
  have hne : T.Nonempty := ⟨0, h0⟩
  let d (j : ℕ) := (TopologicalSpace.denseSeq T j).val
  let F (i : ℕ) := insert (0 : V m) ((range i).image d)
  let R := coarse n (K * √‖S‖) (setRad T)
  let M (ω : Ω) := factor T S K (X ω) (Y ω)
  let b (ω : Ω) := R (7*u) + 8 * M ω * (majorizingConstant * gaussWidth T)
  let A (i : ℕ) := {ω | ∃ a ∈ F i, b ω < |bil (X ω) (Y ω) a|}
  have hA : Monotone A := by
    rintro i j hij ω ⟨a, ha, he⟩
    exact ⟨a, insert_subset_insert _ (image_mono d (range_mono hij)) ha, he⟩
  have hsub : {ω | b ω < cross T (X ω) (Y ω)} ⊆ ⋃ i, A i := by
    intro ω he
    have hn : ∃ a : T, b ω < |bil (X ω) (Y ω) a.val| := by
      by_contra! hh
      exact (not_le_of_gt he) (sup_le hne fun a ha ↦ hh ⟨a, ha⟩)
    have ho : IsOpen {a : T | b ω < |bil (X ω) (Y ω) a.val|} := by
      apply isOpen_lt continuous_const
      unfold bil rowLinComb
      fun_prop
    obtain ⟨i, hi'⟩ := (TopologicalSpace.denseRange_denseSeq T).exists_mem_open ho hn
    exact Set.mem_iUnion.mpr ⟨i+1, d i, mem_insert_of_mem
      (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self i))), hi'⟩
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans ?_)
  rw [hA.measure_iUnion]
  refine iSup_le fun i ↦ (ofReal_measureReal (measure_ne_top P (A i))).symm.le.trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hK := zero_le_one.trans hx.pos
  have hc := zero_le_one.trans one_le_C_gc
  have hFi : (F i).Nonempty := ⟨0, mem_insert_self _ _⟩
  obtain ⟨q, hq, hcost⟩ := majorizingChain hFi
  have hsub' : (F i : Set (V m)) ⊆ T := by
    intro a ha
    rcases mem_insert.mp ha with ha | ha
    · rwa [ha]
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    exact (TopologicalSpace.denseSeq T j).property
  have hw := gaussWidth_mono hFi.to_set hsub' hT
  refine finite_tail (P := P) hsub' hq (B := majorizingConstant * gaussWidth T)
    (fun a ha j ↦ (hcost a ha j).trans (mul_le_mul_of_nonneg_left hw majorizingConstant_pos.le))
    (fun a ω ↦ bil (X ω) (Y ω) a) R M ?_ ?_
    (fun a ha _ hv ↦ point_tail hx hy hi (norm_le_setRad hT ha) hv)
    (fun _ ha _ hb _ hv ↦ increment_tail hx hy hi hT ha hb hv) hu
  · intro x hx' y hy' hxy
    change 0 ≤ x at hx'
    change 0 ≤ y at hy'
    unfold R coarse
    gcongr
  · intro ω
    exact mul_nonneg (by positivity : 0 ≤ 12 * (K * √‖S‖))
      (add_nonneg (radius_nn hne hT _ _) (radius_nn hne hT _ _))

/-! ### Integration of the excess over the random bound -/

omit [IsProbabilityMeasure P] in
private lemma moment_eq {f : Ω → ℝ} (hp : 1 ≤ p) (hf : MemLp f (ENNReal.ofReal p) P) :
    moment P p f = lpNorm f (ENNReal.ofReal p) P := by
  have hp' := zero_lt_one.trans_le hp
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp'.le]
  simp only [moment, Real.norm_eq_abs]

omit [IsProbabilityMeasure P] in
private lemma moment_sum {f g h : Ω → ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) P)
    (hg : MemLp g (ENNReal.ofReal p) P) (hh : MemLp h (ENNReal.ofReal p) P)
    (hb : ∀ ω, 0 ≤ f ω) (hs : ∀ ω, f ω ≤ g ω + h ω) :
    moment P p f ≤ moment P p g + moment P p h := by
  rw [moment_eq hp hf, moment_eq hp hg, moment_eq hp hh]
  exact (lpNorm_mono_real (hg.add hh) (fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb ω)]; exact hs ω)).trans
    (lpNorm_add_le hg (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp))

omit [IsProbabilityMeasure P] in
private lemma moment_scale {f : Ω → ℝ} (hp : 1 ≤ p) (hf : MemLp f (ENNReal.ofReal p) P)
    {a : ℝ} (ha : 0 ≤ a) :
    moment P p (fun ω ↦ a * f ω) = a * moment P p f := by
  rw [moment_eq hp (hf.const_mul a), moment_eq hp hf]
  change lpNorm (a • f) _ _ = _
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg ha]

private lemma sqrt_moment {f : Ω → ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) P) (hn : ∀ ω, 0 ≤ f ω) :
    MemLp (fun ω ↦ √(f ω)) (ENNReal.ofReal p) P ∧
    moment P p (fun ω ↦ √(f ω)) ≤ √(moment P p f) := by
  have hm : MemLp (fun ω ↦ √(f ω)) (ENNReal.ofReal p) P := by
    refine (hf.add (memLp_const 1)).mono' hf.aemeasurable.sqrt.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    change ‖√(f ω)‖ ≤ f ω + 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    exact (sqrt_le_left (by linarith [hn ω])).mpr (by nlinarith [hn ω])
  refine ⟨hm, ?_⟩
  have he : (fun ω ↦ √(f ω)) = fun ω ↦ ‖f ω‖ ^ (1/2 : ℝ) := by
    ext ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hn ω), Real.sqrt_eq_rpow]
  rw [moment_eq hp hm, moment_eq hp hf, he, ← toReal_eLpNorm, ← toReal_eLpNorm,
    eLpNorm_norm_rpow f hf.aestronglyMeasurable (by norm_num), ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  refine rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le ?_)) (by norm_num)
  exact mul_le_of_le_one_right (by simp) (by norm_num)

private lemma radius_moment (hx : Rows P X S K) (hne : T.Nonempty)
    (hT : Bornology.IsBounded T) (hp : 1 ≤ p) :
    MemLp (fun ω ↦ radius T S (X ω)) (ENNReal.ofReal p) P ∧
    moment P p (fun ω ↦ radius T S (X ω)) ≤
      √(moment P p (fun ω ↦ fluct T S (X ω))) + meanRadius T S := by
  obtain ⟨hs, hb⟩ := sqrt_moment hp (hx.fluct_mem hne hT ENNReal.ofReal_ne_top) (fun _ ↦ sup_nn)
  have hm : MemLp (fun _ : Ω ↦ meanRadius T S) (ENNReal.ofReal p) P := memLp_const _
  refine ⟨hs.add hm, (moment_sum hp (hs.add hm) hs hm (fun _ ↦ radius_nn hne hT _ _)
    (fun _ ↦ le_rfl)).trans (add_le_add hb ?_)⟩
  have hp' := zero_lt_one.trans_le hp
  rw [moment_eq hp hm, lpNorm_const' (by positivity) ENNReal.ofReal_ne_top, probReal_univ,
    one_rpow, mul_one, Real.norm_eq_abs, abs_of_nonneg (meanRadius_nn hne hT _)]

private lemma excess_moment {Z W : Ω → ℝ} (hp : 1 ≤ p)
    (hZ : MemLp Z (ENNReal.ofReal p) P) (hW : MemLp W (ENNReal.ofReal p) P)
    (hn : ∀ ω, 0 ≤ Z ω) {L r : ℝ}
    (ht : ∀ u : ℝ, 1 ≤ u →
      P.real {ω | coarse n L r (7*u) + W ω < Z ω} ≤ 4 * exp (-u^2)) :
    moment P p Z ≤ 35280 * C_gc * L^2 * (p + √(p*n)) * r^2 + moment P p W := by
  let b := C_gc * (12 * (L * r))^2
  let f (ω : Ω) := max (Z ω - W ω) 0
  have hc := zero_le_one.trans one_le_C_gc
  have hb : 0 ≤ b := by unfold b; positivity
  have hm : MemLp f (ENNReal.ofReal p) P := (hZ.sub hW).pos_part
  refine (moment_sum hp hZ hm hW hn (fun ω ↦ by unfold f; linarith [le_max_left (Z ω - W ω) 0])).trans
    (add_le_add_left ?_ _)
  have ht' (u : ℝ) (hu : 1 ≤ u) :
      P.real {ω | 0 + (49 * b * √n) * u + (49 * b) * u^2 < |f ω|} ≤ 4 * exp (-u^2) := by
    have hu' := zero_le_one.trans hu
    refine (measureReal_mono ?_).trans (ht u hu)
    intro ω hω
    simp only [Set.mem_ofPred_eq, f, abs_of_nonneg (le_max_right _ (0 : ℝ)), lt_max_iff] at hω
    change b * (7 * u) * (√n + 7 * u) + W ω < Z ω
    rcases hω with he | he
    · linarith [show 0 ≤ b * √n * u by positivity]
    · exact (not_lt_of_ge (by positivity) he).elim
  refine (moment_from_tail f le_rfl (by positivity) (by positivity) ht' hp).trans ?_
  rw [Real.sqrt_mul (zero_le_one.trans hp)]
  exact le_of_eq (by unfold b; ring)

private def beta (T : Set (V m)) (S : V n →L[ℝ] V n) (p : ℝ) :=
  ‖S‖ * (p + √(p*n)) * setRad T ^ 2

private def alpha (T : Set (V m)) (S : V n →L[ℝ] V n) := √‖S‖ * gaussWidth T

private def C := 35280 * C_gc + 192 * majorizingConstant

private lemma one_le_C : 1 ≤ C := by
  unfold C
  linarith [one_le_C_gc, majorizingConstant_pos]

private lemma alpha_nn (hne : T.Nonempty) (hT : Bornology.IsBounded T) (S : V n →L[ℝ] V n) :
    0 ≤ alpha T S := mul_nonneg (sqrt_nonneg _) (gaussWidth_nonneg hne hT)

private lemma beta_nn (T : Set (V m)) (S : V n →L[ℝ] V n) (hp : 1 ≤ p) :
    0 ≤ beta T S p := by
  have hp' := zero_le_one.trans hp
  unfold beta
  positivity

/-- Moment bound before decoupling. The radius term uses the p-th
moment of the centered process because the radius enters to the first power. -/
private lemma cross_moment (hx : Rows P X S K) (hy : Rows P Y S K) (hi : IndepFun X Y P)
    (hid : IdentDistrib X Y P P) (h0 : (0 : V m) ∈ T) (hT : Bornology.IsBounded T)
    (hp : 1 ≤ p) :
    moment P p (fun ω ↦ cross T (X ω) (Y ω)) ≤
      C * (K ^ 2 * beta T S p + alpha T S * (K *
        (√(moment P p (fun ω ↦ fluct T S (X ω))) + meanRadius T S))) := by
  have hne : T.Nonempty := ⟨0, h0⟩
  have hK := zero_le_one.trans hx.pos
  have ha := alpha_nn hne hT S
  have hm := meanRadius_nn hne hT S
  have hw := gaussWidth_nonneg hne hT
  have hc := majorizingConstant_pos
  let s (ω : Ω) := fluct T S (X ω)
  let r (ω : Ω) := radius T S (X ω) + radius T S (Y ω)
  obtain ⟨hmx, hbx⟩ := radius_moment hx hne hT hp
  obtain ⟨hmy, hby⟩ := radius_moment hy hne hT hp
  have he : moment P p s = moment P p (fun ω ↦ fluct T S (Y ω)) := by
    have hh := hid.comp (u := fun x ↦ |fluct T S x| ^ p) (by
      have := fluct_meas hne hT S
      fun_prop)
    exact congrArg (fun t : ℝ ↦ t ^ p⁻¹) hh.integral_eq
  rw [← he] at hby
  have hr : MemLp r (ENNReal.ofReal p) P := hmx.add hmy
  have hbr : moment P p r ≤ 2 * (√(moment P p s) + meanRadius T S) := by
    rw [two_mul]
    exact (moment_sum hp hr hmx hmy (fun ω ↦ add_nonneg (radius_nn hne hT _ _)
      (radius_nn hne hT _ _)) (fun _ ↦ le_rfl)).trans (add_le_add hbx hby)
  let d := 96 * majorizingConstant * alpha T S * K
  have hd : 0 ≤ d := by unfold d; positivity
  have ht (u : ℝ) (hu : 1 ≤ u) :
      P.real {ω | coarse n (K * √‖S‖) (setRad T) (7*u) + d * r ω < cross T (X ω) (Y ω)} ≤
      4 * exp (-u^2) := by
    have h := cross_tail hx hy hi h0 hT hu
    have h' (ω : Ω) : 8 * factor T S K (X ω) (Y ω) * (majorizingConstant * gaussWidth T) =
        d * r ω := by unfold factor d r alpha; ring
    simp_rw [h'] at h
    exact h
  refine (excess_moment hp (cross_mem hx hy hne hT ENNReal.ofReal_ne_top) (hr.const_mul d)
    (fun _ ↦ sup_nn) ht).trans ?_
  rw [moment_scale hp hr hd, mul_pow K, sq_sqrt (norm_nonneg _), mul_add C]
  apply add_le_add
  · have hb := beta_nn T S hp
    have hle : 35280 * C_gc ≤ C := by unfold C; linarith
    convert mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg K) hb) using 1
    unfold beta
    ring
  · refine (mul_le_mul_of_nonneg_left hbr hd).trans ?_
    have hle : 192 * majorizingConstant ≤ C := by unfold C; linarith [one_le_C_gc]
    convert mul_le_mul_of_nonneg_right hle
      (show 0 ≤ alpha T S * (K * (√(moment P p s) + meanRadius T S)) by positivity) using 1
    unfold d
    ring

/-! ### Gaussian symmetrization

Subtracting an independent copy centers the squared norm after averaging.
Rotation through π/4 writes the difference as twice a decoupled product.
-/

private lemma product_moment {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} {g : E × E → ℝ} (hp : 1 ≤ p)
    (hg : MemLp g (ENNReal.ofReal p) (μ.prod μ))
    (hn : ∀ z, 0 ≤ g z)
    (h : ∀ x, Integrable (fun y ↦ g (x,y)) μ → |f x| ≤ ∫ y, g (x,y) ∂μ) :
    moment μ p f ≤ moment (μ.prod μ) p g := by
  have hp' := zero_lt_one.trans_le hp
  have h1 : Integrable g (μ.prod μ) :=
    hg.integrable (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have h2 : Integrable (fun z ↦ g z ^ p) (μ.prod μ) := by
    have ht := hg.integrable_norm_rpow'
    simp only [ENNReal.toReal_ofReal hp'.le, Real.norm_eq_abs, abs_of_nonneg (hn _)] at ht
    exact ht
  unfold moment
  simp only [abs_of_nonneg (hn _)]
  refine rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) ?_ (by positivity)
  rw [integral_prod _ h2]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) p)
    h2.integral_prod_left ?_
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with x hi hj
  refine (Real.rpow_le_rpow (abs_nonneg _) (h x hi) hp'.le).trans ?_
  exact (convexOn_rpow hp).map_integral_le (continuousOn_id.rpow_const
    (fun _ _ ↦ Or.inr hp'.le)) isClosed_Ici (.of_forall fun _ ↦ hn _) hi hj

private lemma GaussianRows.same (hx : GaussianRows P X H) (hy : GaussianRows P Y H) :
    IdentDistrib X Y P P := by
  have hx' := (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hx.meas i).aemeasurable)).mp hx.indep
  have hy' := (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hy.meas i).aemeasurable)).mp hy.indep
  refine ⟨hx.rows.measurable.aemeasurable, hy.rows.measurable.aemeasurable, ?_⟩
  simp_rw [hx.law] at hx'
  simp_rw [hy.law] at hy'
  exact hx'.trans hy'.symm

omit [IsProbabilityMeasure P] in
private lemma GaussianRows.gaussian (hx : GaussianRows P X H) : IsGaussian (P.map X) := by
  have hg (i : Fin m) : HasGaussianLaw (fun ω ↦ X ω i) P := by
    have : IsGaussian (P.map (fun ω ↦ X ω i)) := by rw [hx.law]; infer_instance
    exact IsGaussian.hasGaussianLaw (hx.meas i).aemeasurable
  exact (hx.indep.hasGaussianLaw hg).isGaussian_map

private lemma GaussianRows.zero (hx : GaussianRows P X H) : ∫ x, id x ∂P.map X = 0 := by
  rw [integral_map hx.rows.measurable.aemeasurable aestronglyMeasurable_id]
  change ∫ ω, X ω ∂P = 0
  have h := (hx.rows.mem 1 (by simp)).integrable le_rfl
  apply funext
  intro i
  rw [eval_integral h.eval i]
  apply ext_inner_left ℝ
  intro v
  change (innerSL ℝ v) (∫ ω, X ω i ∂P) = ⟪v, (0 : V n)⟫
  rw [← ContinuousLinearMap.integral_comp_comm _ (h.eval i), inner_zero_right]
  exact hx.rows.mean i v

private def rotate (m n : ℕ) : ArrayRows m n × ArrayRows m n →L[ℝ] ArrayRows m n × ArrayRows m n :=
  ContinuousLinearMap.rotation (π / 4)

private lemma rotated_diff (x y : ArrayRows m n) (a : V m) :
    |‖rowLinComb x a‖^2 - ‖rowLinComb y a‖^2| =
      2 * |bil (rotate m n (x,y)).1 (rotate m n (x,y)).2 a| := by
  have hl (s t : ℝ) : rowLinComb (s • x + t • y) a = s • rowLinComb x a + t • rowLinComb y a := by
    simp only [rowLinComb, Pi.add_apply, Pi.smul_apply, smul_add, sum_add_distrib, Finset.smul_sum]
    simp only [smul_comm (a _) s, smul_comm (a _) t]
  have he : ‖rowLinComb x a‖^2 - ‖rowLinComb y a‖^2 =
      -(2 * bil (rotate m n (x,y)).1 (rotate m n (x,y)).2 a) := by
    simp only [bil, rotate, ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four,
      Real.sin_pi_div_four, hl, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq]
    rw [real_inner_comm (rowLinComb x a) (rowLinComb y a)]
    ring_nf
    norm_num
    ring
  rw [he, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

set_option maxHeartbeats 700000 in
private lemma gaussian_moment (hx : GaussianRows P X H) (hy : GaussianRows P Y H)
    (hi : IndepFun X Y P) (hne : T.Nonempty) (hT : Bornology.IsBounded T) (hp : 1 ≤ p) :
    moment P p (fun ω ↦ fluct T (H ∘L H) (X ω)) ≤
      2 * moment P p (fun ω ↦ cross T (X ω) (Y ω)) := by
  let μ := P.map X
  let S := H ∘L H
  let f := fluct T S
  let g (z : ArrayRows m n × ArrayRows m n) := 2 * cross T (rotate m n z).1 (rotate m n z).2
  have : IsGaussian μ := hx.gaussian
  have hm := hx.rows.measurable
  have hn := hy.rows.measurable
  have hpair : IdentDistrib (rotate m n) (fun ω ↦ (X ω, Y ω)) (μ.prod μ) P := by
    refine ⟨(rotate m n).measurable.aemeasurable, (hm.prodMk hn).aemeasurable, ?_⟩
    rw [hi.map_prod_eq_prod_map_map hm.aemeasurable hn.aemeasurable, ← (hx.same hy).map_eq]
    exact IsGaussian.map_rotation_eq_self hx.zero (π / 4)
  have hd : IdentDistrib g (fun ω ↦ 2 * cross T (X ω) (Y ω)) (μ.prod μ) P :=
    hpair.comp ((cross_meas (n := n) hne hT).const_mul 2)
  have hb := cross_mem hx.rows hy.rows hne hT (q := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hg := hd.symm.memLp_snd (hb.const_mul 2)
  have hF : moment P p (fun ω ↦ f (X ω)) = moment μ p f := by
    have hf : Measurable f := fluct_meas hne hT S
    unfold moment μ
    rw [integral_map hm.aemeasurable (by fun_prop)]
  have hG : moment (μ.prod μ) p g = 2 * moment P p (fun ω ↦ cross T (X ω) (Y ω)) := by
    rw [← moment_scale hp hb (by norm_num : (0 : ℝ) ≤ 2)]
    exact congrArg (fun t : ℝ ↦ t ^ p⁻¹) (hd.comp (u := fun x : ℝ ↦ |x| ^ p) (by fun_prop)).integral_eq
  refine hF.le.trans (le_trans ?_ hG.le)
  have hg0 (z) : 0 ≤ g z := mul_nonneg (by norm_num) sup_nn
  refine product_moment hp hg hg0 ?_
  intro x hx'
  change |supAbs T (centered S x)| ≤ _
  rw [abs_of_nonneg sup_nn]
  apply sup_le hne
  intro a ha
  have hmeas : Continuous (fun y : ArrayRows m n ↦ ‖rowLinComb y a‖ ^ 2) := by
    unfold rowLinComb
    fun_prop
  have ha' : ∫ y, ‖rowLinComb y a‖ ^ 2 ∂μ = ‖a‖ ^ 2 * opTrace S := by
    unfold μ
    rw [integral_map hm.aemeasurable hmeas.aestronglyMeasurable]
    exact hx.rows.energy a
  have hc (y : ArrayRows m n) : |‖rowLinComb x a‖^2 - ‖rowLinComb y a‖^2| ≤ g (x,y) := by
    rw [rotated_diff]
    exact mul_le_mul_of_nonneg_left
      (le_sup_abs hT (by unfold bil rowLinComb; fun_prop) ha) (by norm_num)
  have hu : Integrable (fun y ↦ ‖rowLinComb x a‖^2 - ‖rowLinComb y a‖^2) μ := by
    refine hx'.mono' (continuous_const.sub hmeas).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hc y
  have hv : Integrable (fun y ↦ ‖rowLinComb y a‖^2) μ := by
    refine ((integrable_const (‖rowLinComb x a‖^2)).sub hu).congr (.of_forall fun y ↦ ?_)
    exact sub_sub_cancel _ _
  have he : centered S x a = ∫ y, ‖rowLinComb x a‖^2 - ‖rowLinComb y a‖^2 ∂μ := by
    rw [integral_sub (integrable_const _) hv, ha', integral_const, probReal_univ, one_smul]
    rfl
  rw [he, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hu.norm hx' ?_)
  intro y
  exact (Real.norm_eq_abs _).le.trans (hc y)

/-! ### From the two moment bounds to the requested split -/

/-- Two nonnegative terms that dominate the given process pointwise and
satisfy the respective moment bounds. -/
def Split (P : Measure Ω) (p : ℝ) (f : Ω → ℝ) (b c : ℝ) : Prop :=
  ∃ B C : Ω → ℝ, MemLp B (ENNReal.ofReal p) P ∧ MemLp C (ENNReal.ofReal p) P ∧
    (∀ ω, 0 ≤ B ω ∧ 0 ≤ C ω ∧ f ω ≤ B ω + C ω) ∧
    moment P p B ≤ b ∧ moment P p C ≤ c

/-- Split in proportion to the two bounds. If both vanish, the whole
process can be assigned to either term, even at exceptional outcomes. -/
private lemma split_of_sum {Z : Ω → ℝ} {b c : ℝ} (hp : 1 ≤ p)
    (hz : MemLp Z (ENNReal.ofReal p) P) (hn : ∀ ω, 0 ≤ Z ω)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : moment P p Z ≤ b + c) : Split P p Z b c := by
  rcases (add_nonneg hb hc).eq_or_lt with he | ht
  · have hp' := zero_lt_one.trans_le hp
    refine ⟨Z, fun _ ↦ 0, hz, memLp_const _, fun ω ↦ ⟨hn ω, le_rfl, by simp⟩, by linarith, ?_⟩
    simpa [moment, zero_rpow hp'.ne', zero_rpow (inv_ne_zero hp'.ne')] using hc
  have aux {d : ℝ} (hd : 0 ≤ d) : moment P p (fun ω ↦ d / (b+c) * Z ω) ≤ d := by
    rw [moment_scale hp hz (div_nonneg hd ht.le)]
    exact (mul_le_mul_of_nonneg_left hs (div_nonneg hd ht.le)).trans_eq (div_mul_cancel₀ _ ht.ne')
  refine ⟨_, _, hz.const_mul (b/(b+c)), hz.const_mul (c/(b+c)), ?_, aux hb, aux hc⟩
  intro ω
  have h := hn ω
  refine ⟨by positivity, by positivity, ?_⟩
  rw [← add_mul, ← add_div, div_self ht.ne', one_mul]

/-- The same constant works in the original and Gaussian bounds. -/
private lemma combine {D k s g a b r : ℝ} (hd : 1 ≤ D) (hk : 1 ≤ k)
    (hs : 0 ≤ s) (hg : 0 ≤ g) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    4 * (C * (k^2 * b + a * (k * (s + r)))) +
      D * k^2 * (C * ((1:ℝ)^2 * b + a * (1 * (g + r)))) ≤
      ((4+D)*C) * k^2 * b + ((4+D)*C) * a * (k*s + k^2*g + k^2*r) := by
  have hC := zero_le_one.trans one_le_C
  have hk0 := zero_le_one.trans hk
  have hd0 := zero_le_one.trans hd
  have h : 0 ≤ k^2 - k := by nlinarith
  have h' : 0 ≤ C*a*(4 * (k^2-k)*r + D*k*s + 4*k^2*g) := by positivity
  linarith only [h']

private lemma combine_normal {D g a b r : ℝ} (hd : 1 ≤ D) (hg : 0 ≤ g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    2 * (C * ((1:ℝ)^2 * b + a * (1 * (g + r)))) ≤
      ((4+D)*C) * (2:ℝ)^2 * b + ((4+D)*C) * a * (2*g + (2:ℝ)^2*g + (2:ℝ)^2*r) := by
  have hC := zero_le_one.trans one_le_C
  have hd0 := zero_le_one.trans hd
  have h : 0 ≤ C * ((14 + 4*D)*b + a*((22 + 6*D)*g + (14 + 4*D)*r)) := by positivity
  linarith only [h]

/-! ### Decoupling input and the rank-one family -/

abbrev RowPredicate := ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω →
  ∀ {m n : ℕ}, (Ω → ArrayRows m n) → (V n →L[ℝ] V n) → ℝ → Prop

abbrev GaussianPredicate := ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω →
  ∀ {m n : ℕ}, (Ω → ArrayRows m n) → (V n →L[ℝ] V n) → Prop

def RowNormBernstein {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {m n : ℕ} (ξ : Ω → Fin m → V n) (Sig : V n →L[ℝ] V n) (K cB : ℝ) : Prop :=
  0 < cB ∧ ∀ i : Fin m, ∀ u : ℝ, 0 ≤ u →
    P.real {ω | u ≤ |‖ξ ω i‖ ^ 2 - ∫ ω', ‖ξ ω' i‖ ^ 2 ∂P|} ≤
      2 * Real.exp (-cB * min (u ^ 2 / (K ^ 4 * opTrace (ContinuousLinearMap.adjoint Sig ∘L Sig)))
        (u / (K ^ 2 * ‖Sig‖)))

/-- Off-diagonal decoupling and diagonal comparison with a Gaussian product,
with the two row predicates supplied by the caller. -/
def Decoupling (R : RowPredicate) (G : GaussianPredicate) : Prop :=
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m n : ℕ} (ξ ξ' : Ω → Fin m → V n) (Sig : V n →L[ℝ] V n) (K : ℝ)
    (𝓑 : Set (Matrix (Fin m) (Fin m) ℝ)),
    R P ξ Sig K →
    R P ξ' Sig K →
    IndepFun ξ ξ' P →
    IdentDistrib ξ ξ' P P →
    (∃ M : ℝ, ∀ B ∈ 𝓑, ∀ i j : Fin m, |B i j| ≤ M) →
    ∀ p : ℝ, 1 ≤ p →
      moment P p (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
        |∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, B i j * ⟪ξ ω i, ξ ω j⟫|) '' 𝓑)) ≤
      4 * moment P p (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
        |∑ i : Fin m, ∑ j : Fin m, B i j * ⟪ξ ω i, ξ' ω j⟫|) '' 𝓑))) ∧
  (∀ cB : ℝ, 0 < cB → ∃ C_dec : ℝ, 1 ≤ C_dec ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m n : ℕ} (ξ g g' : Ω → Fin m → V n) (SigHalf : V n →L[ℝ] V n) (K : ℝ)
      (𝓑 : Set (Matrix (Fin m) (Fin m) ℝ)),
      let Sig := SigHalf ∘L SigHalf
      R P ξ Sig K →
      RowNormBernstein P ξ Sig K cB →
      G P g SigHalf →
      G P g' SigHalf →
      IndepFun g g' P →
      (∃ M : ℝ, ∀ B ∈ 𝓑, ∀ i j : Fin m, |B i j| ≤ M) →
      ∀ p : ℝ, 1 ≤ p →
        moment P p (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
          |∑ i : Fin m, B i i * (‖ξ ω i‖ ^ 2 - ∫ ω', ‖ξ ω' i‖ ^ 2 ∂P)|) '' 𝓑)) ≤
        C_dec * K ^ 2 * moment P p (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
          |∑ i : Fin m, ∑ j : Fin m, B i j * ⟪g ω i, g' ω j⟫|) '' 𝓑)))

/-- Supremum of absolute deviations of squared norms from their means. -/
def deviation (P : Measure Ω) (X : Ω → ArrayRows m n) (T : Set (V m)) (ω : Ω) :=
  supAbs T fun a ↦ ‖rowLinComb (X ω) a‖ ^ 2 - ∫ z, ‖rowLinComb (X z) a‖ ^ 2 ∂P

private lemma Rows.deviation_eq (h : Rows P X S K) (T : Set (V m)) :
    deviation P X T = fun ω ↦ fluct T S (X ω) := by
  unfold deviation
  simp_rw [h.energy]
  rfl

private def rankOne (a : V m) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ a i * a j

private lemma matrix_bound (hT : Bornology.IsBounded T) :
    ∃ M : ℝ, ∀ B ∈ rankOne '' T, ∀ i j : Fin m, |B i j| ≤ M := by
  refine ⟨setRad T ^ 2, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ i j
  change |a i * a j| ≤ _
  rw [abs_mul, sq]
  exact mul_le_mul (component_le hT ha i) (component_le hT ha j)
    (abs_nonneg _) ((abs_nonneg _).trans (component_le hT ha i))

private lemma cross_eq (x y : ArrayRows m n) (T : Set (V m)) :
    sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
      |∑ i, ∑ j, B i j * ⟪x i, y j⟫|) '' (rankOne '' T)) = cross T x y := by
  rw [Set.image_image]
  unfold cross supAbs
  simp_rw [bil_eq]
  rfl

private lemma off_eq (x : ArrayRows m n) (T : Set (V m)) :
    sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
      |∑ i, ∑ j ∈ univ.erase i, B i j * ⟪x i, x j⟫|) '' (rankOne '' T)) =
      supAbs T (off x) := by
  rw [Set.image_image]
  rfl

private lemma Rows.diag_eq (h : Rows P X S K) (ω : Ω) (T : Set (V m)) :
    sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
      |∑ i, B i i * (‖X ω i‖ ^ 2 - ∫ z, ‖X z i‖ ^ 2 ∂P)|) '' (rankOne '' T)) =
      supAbs T (diagonal S (X ω)) := by
  rw [Set.image_image]
  simp_rw [h.row_energy]
  rfl

private lemma Rows.moment_le_parts (h : Rows P X S K) (hne : T.Nonempty)
    (hT : Bornology.IsBounded T) (hp : 1 ≤ p) :
    moment P p (fun ω ↦ fluct T S (X ω)) ≤
      moment P p (fun ω ↦ supAbs T (off (X ω))) +
      moment P p (fun ω ↦ supAbs T (diagonal S (X ω))) := by
  obtain ⟨ho, hd⟩ := h.parts_mem hne hT (q := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  refine moment_sum hp (h.fluct_mem hne hT ENNReal.ofReal_ne_top) ho hd (fun _ ↦ sup_nn) ?_
  intro ω
  apply sup_le hne
  intro a ha
  rw [center_eq]
  exact (abs_add_le _ _).trans (add_le_add
    (le_sup_abs hT (f := off (X ω)) (by unfold off; fun_prop) ha)
    (le_sup_abs hT (f := diagonal S (X ω)) (by unfold diagonal; fun_prop) ha))

/-! ### Assembly -/

/-- The two moment bounds for the coarse and chaining terms. `Zg` is the
centered Gaussian supremum associated with the same covariance. -/
def MomentSplit (P : Measure Ω) (T : Set (V m)) (S : V n →L[ℝ] V n)
    (p K D : ℝ) (Z Zg : Ω → ℝ) : Prop :=
  Split P p Z (D * K ^ 2 * ‖S‖ * (p + √(p * n)) * setRad T ^ 2)
    (D * √‖S‖ * gaussWidth T *
      (K * √(moment P p Z) + K ^ 2 * √(moment P p Zg) +
        K ^ 2 * √(max 0 (opTrace S)) * setRad T))

private lemma make_split {D : ℝ} {Z Zg : Ω → ℝ} (hne : T.Nonempty)
    (hT : Bornology.IsBounded T) (hp : 1 ≤ p) (hK : 1 ≤ K) (hD : 1 ≤ D)
    (hz : MemLp Z (ENNReal.ofReal p) P) (hn : ∀ ω, 0 ≤ Z ω)
    (hs : moment P p Z ≤ D * K ^ 2 * beta T S p +
      D * alpha T S * (K * √(moment P p Z) + K ^ 2 * √(moment P p Zg) +
        K ^ 2 * meanRadius T S)) : MomentSplit P T S p K D Z Zg := by
  have hw := gaussWidth_nonneg hne hT
  have hr := (norm_nonneg _).trans (norm_le_setRad hT hne.choose_spec)
  have hp' := zero_le_one.trans hp
  have hK' := zero_le_one.trans hK
  have hD' := zero_le_one.trans hD
  unfold MomentSplit
  refine split_of_sum hp hz hn (by positivity) (by positivity) (hs.trans_eq ?_)
  unfold beta alpha meanRadius
  ring

/-- Dirksen's moment-from-tail inequality and the two moment splits obtained
from quadratic decoupling. The constant in the splits depends only on the
constant in the Bernstein bound for squared row norms. -/
def ChainingBound (R : RowPredicate) (G : GaussianPredicate) : Prop :=
  ∃ C_D : ℝ, 1 ≤ C_D ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → ℝ) (A B C c1 : ℝ),
      0 ≤ A → 0 ≤ B → 0 ≤ C → 1 ≤ c1 → c1 ≤ 4 →
      (∀ u : ℝ, 1 ≤ u → P.real {ω | A + B * u + C * u ^ 2 < |Z ω|} ≤ c1 * Real.exp (-u ^ 2)) →
      ∀ p : ℝ, 1 ≤ p →
        moment P p Z ≤ C_D * (A + B * Real.sqrt p + C * p)) ∧
    (Decoupling R G →
      ∀ cB : ℝ, 0 < cB → ∃ C_D2 : ℝ, 1 ≤ C_D2 ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          {m n : ℕ} (ξ ξ' g g' : Ω → Fin m → V n) (SigHalf : V n →L[ℝ] V n) (K : ℝ)
          (𝒜 : Set (V m)),
          let Sig := SigHalf ∘L SigHalf
          R P ξ Sig K →
          R P ξ' Sig K →
          IndepFun ξ ξ' P →
          IdentDistrib ξ ξ' P P →
          RowNormBernstein P ξ Sig K cB →
          G P g SigHalf →
          G P g' SigHalf →
          IndepFun g g' P →
          (0 : V m) ∈ 𝒜 → Bornology.IsBounded 𝒜 →
          ∀ p : ℝ, 1 ≤ p →
            MomentSplit P 𝒜 Sig p K C_D2 (deviation P ξ 𝒜) (deviation P g 𝒜) ∧
            MomentSplit P 𝒜 Sig p 2 C_D2 (deviation P g 𝒜) (deviation P g 𝒜))

/-- Dirksen (2015), Lemmas A.1, A.4 and A.5, for weighted sums of rows.
The expected type supplies the sub-Gaussian and Gaussian row predicates. -/
theorem dirksenChainingMoment {R : RowPredicate} {G : GaussianPredicate}
    (toRows : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {m n : ℕ} {ξ : Ω → ArrayRows m n} {S : V n →L[ℝ] V n} {K : ℝ},
      R P ξ S K → MultiplierProcess.SubGaussianRows P ξ S K := by
        intro Ω _ P m n ξ S K h
        exact ⟨h.K_ge, h.meas, h.indep, h.mean_zero, h.cov_eq, h.psi2_le⟩)
    (toGaussian : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {m n : ℕ} {g : Ω → ArrayRows m n} {H : V n →L[ℝ] V n},
      G P g H → GaussianRows P g H := by
        intro Ω _ P m n g H h
        exact ⟨h.symm, h.meas, h.indep, h.law⟩) : ChainingBound R G := by
  refine ⟨5, by norm_num, ?_, ?_⟩
  · intro Ω _ P _ Z A B C c hA hB hC _ hc ht p hp
    exact moment_from_tail Z hA hB hC (fun u hu ↦
      (ht u hu).trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)) hp
  intro hDec cB hcB
  obtain ⟨D, hD, hdiag⟩ := hDec.2 cB hcB
  have hd : 1 ≤ (4 + D) * C := one_le_mul_of_one_le_of_one_le (by linarith) one_le_C
  refine ⟨(4 + D) * C, hd, ?_⟩
  intro Ω _ P _ m n x y g g' H K T S hX hY hi hid hB hG hG' hiG h0 hT p hp
  have hx := rows_of_psi (toRows hX)
  have hy := rows_of_psi (toRows hY)
  have hg := toGaussian hG
  have hg' := toGaussian hG'
  have ho := hDec.1 P x y S K (rankOne '' T) hX hY hi hid (matrix_bound hT) p hp
  have hq := hdiag P x g g' H K (rankOne '' T) hX hB hG hG' hiG (matrix_bound hT) p hp
  simp_rw [off_eq, cross_eq] at ho
  simp_rw [hx.diag_eq, cross_eq] at hq
  rw [hx.deviation_eq, hg.rows.deviation_eq]
  have hne : T.Nonempty := ⟨0, h0⟩
  have ha := alpha_nn hne hT S
  have hr := meanRadius_nn hne hT S
  have hxy := cross_moment hx hy hi hid h0 hT hp
  have hgg := cross_moment hg.rows hg'.rows hiG (hg.same hg') h0 hT hp
  have hd' := zero_le_one.trans hD
  constructor
  · refine make_split hne hT hp hx.pos hd (hx.fluct_mem hne hT ENNReal.ofReal_ne_top)
      (fun _ ↦ sup_nn) ?_
    refine (hx.moment_le_parts hne hT hp).trans ((add_le_add ho hq).trans ?_)
    refine (add_le_add (mul_le_mul_of_nonneg_left hxy (by norm_num : (0 : ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left hgg (by positivity : 0 ≤ D * K ^ 2))).trans ?_
    exact combine hD hx.pos (sqrt_nonneg _) (sqrt_nonneg _) ha hr
  · refine make_split hne hT hp (by norm_num) hd (hg.rows.fluct_mem hne hT ENNReal.ofReal_ne_top)
      (fun _ ↦ sup_nn) ?_
    refine (gaussian_moment hg hg' hiG hne hT hp).trans
      ((mul_le_mul_of_nonneg_left hgg (by norm_num)).trans ?_)
    exact combine_normal hD (sqrt_nonneg _) ha (beta_nn T S hp) hr

end DirksenMoments
