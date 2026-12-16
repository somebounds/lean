import SomeBounds.Chaining.GenericChaining.Main
import SomeBounds.Vendor.SLT.SubGaussian

/-!
# The matrix deviation inequality

For a matrix with independent isotropic sub-Gaussian rows, the process
`‖A x‖ - √n ‖x‖` has sub-Gaussian increments at scale `K² ‖x - y‖`.
Bernstein's inequality controls the error of the bilinear form on
`(x - y, x + y)` and the squared norms at `x`, `y` and `x - y`.
A deterministic comparison then gives the increments without normalizing
the index set. Generic chaining gives the uniform bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real GenericChaining
open scoped RealInnerProductSpace

namespace MatrixDeviation

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n p : ℕ} {ξ : Ω → Fin n → V p} {K : ℝ}

/-- Matrix application with the rows stored as Euclidean vectors. -/
def rowMatApply (A : Fin n → V p) (x : V p) : V n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => ⟪A i, x⟫)

/-- Isotropy here specifies the second moments. The rows may have different laws. -/
structure IsotropicRows (P : Measure Ω) {n p : ℕ} (ξ : Ω → Fin n → V p) (K : ℝ) : Prop where
  K_ge : 1 ≤ K
  meas : ∀ i, Measurable (fun ω => ξ ω i)
  indep : iIndepFun (fun i ω => ξ ω i) P
  cov_eq : ∀ i (u v : V p), ∫ ω, ⟪u, ξ ω i⟫ * ⟪v, ξ ω i⟫ ∂P = ⟪u, v⟫
  psi2_le : ∀ i (u : V p), HasPsi2Bound P (fun ω => ⟪u, ξ ω i⟫) (K * ‖u‖)

/-! ### Bernstein's inequality for the normalized summands -/

/-- The quadratic Taylor remainder is integrable under one exponential moment. -/
private lemma exp_remainder (w l : ℝ) (hl : |l| ≤ 1 / 2) :
    exp (l * w) ≤ 1 + l * w + 8 * l ^ 2 * exp |w| := by
  have ht (x : ℝ) : |exp x - (1 + x)| ≤ x ^ 2 * exp |x| := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one] at h
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hw : w ^ 2 ≤ 8 * exp (|w| / 2) := by
    have h := pow_div_factorial_le_exp (|w| / 2) (by positivity) 2
    norm_num [Nat.factorial, div_pow, sq_abs] at h
    linarith
  have hlw : |l * w| ≤ |w| / 2 := by
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right hl (abs_nonneg w)]
  rw [← sub_le_iff_le_add']
  refine (le_abs_self _).trans ((ht _).trans ?_)
  calc
    _ = l ^ 2 * w ^ 2 * exp |l * w| := by rw [mul_pow]
    _ ≤ l ^ 2 * (8 * exp (|w| / 2)) * exp (|w| / 2) := by gcongr
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← exp_add, add_halves]
      ring

private lemma cgf_bound {W : Ω → ℝ} (hm : Measurable W) (h0 : ∫ ω, W ω ∂P = 0)
    (hi : Integrable (fun ω => exp |W ω|) P) (he : ∫ ω, exp |W ω| ∂P ≤ 12)
    {l : ℝ} (hl : |l| ≤ 1 / 2) :
    Integrable (fun ω => exp (l * W ω)) P ∧ cgf W P l ≤ 256 * l ^ 2 := by
  have hW : Integrable W P := by
    refine hi.mono' hm.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    linarith [add_one_le_exp |W ω|]
  have hil : Integrable (fun ω => exp (l * W ω)) P := by
    refine hi.mono' (by fun_prop) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_exp, exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  refine ⟨hil, (log_le_sub_one_of_pos (mgf_pos hil)).trans ?_⟩
  have hb : mgf W P l ≤ ∫ ω, 1 + l * W ω + 8 * l ^ 2 * exp |W ω| ∂P :=
    integral_mono hil (((integrable_const _).add (hW.const_mul l)).add (hi.const_mul _))
      (fun ω => exp_remainder (W ω) l hl)
  have hlin : Integrable (fun ω => 1 + l * W ω) P := (integrable_const _).add (hW.const_mul l)
  rw [integral_add hlin (hi.const_mul (8 * l ^ 2)),
    integral_add (integrable_const _) (hW.const_mul l), integral_const_mul, integral_const_mul,
    h0, integral_const, probReal_univ, one_smul] at hb
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg l), sq_nonneg l]

private lemma sum_tail (W : Fin n → Ω → ℝ) (hind : iIndepFun W P)
    (hm : ∀ i, Measurable (W i)) (h0 : ∀ i, ∫ ω, W i ω ∂P = 0)
    (hW : ∀ i, Integrable (fun ω => exp |W i ω|) P ∧ ∫ ω, exp |W i ω| ∂P ≤ 12)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 96 * t * (√n + 96 * t) < |∑ i, W i ω|} ≤ 2 * exp (-9 * t ^ 2) := by
  by_cases hn : n = 0
  · subst n
    have hb : 0 ≤ 96 * t * (√(↑(0 : ℕ) : ℝ) + 96 * t) := by positivity
    simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero, not_lt.mpr hb,
      Set.ofPred_false, measureReal_empty]
    positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h (l : ℝ) (hl : |l| ≤ (2 * 256 * (1 : ℝ))⁻¹) (i : Fin n) :=
    cgf_bound (hm i) (h0 i) (hW i).1 (hW i).2 (hl.trans (by norm_num : _ ≤ 1 / (2 : ℝ)))
  have hc (l : ℝ) (hl : |l| ≤ (2 * 256 * (1 : ℝ))⁻¹) :
      cgf (∑ i, W i) P l ≤ 256 * l ^ 2 * n := by
    rw [hind.cgf_sum hm (fun i _ => (h l hl i).1)]
    simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ (fun i => cgf (W i) P l)
      (256 * l ^ 2) (fun i _ => (h l hl i).2)
  let s := 96 * t * (√n + 96 * t)
  have hs : 0 ≤ s := by unfold s; positivity
  have htail := bernstein_two_sided_of_cgf_bound (by norm_num : (0 : ℝ) < 256) hn'
    zero_lt_one hc (fun l hl => hind.integrable_exp_mul_sum hm (fun i _ => (h l hl i).1)) hs
  have hmin : 9216 * t ^ 2 ≤ min (s ^ 2 / n) (s / 1) := by
    refine le_min ((le_div_iff₀ hn').mpr ?_) ?_
    · have hle : 96 * t * √n ≤ s :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      have hsq := pow_le_pow_left₀ (by positivity) hle 2
      rw [mul_pow, sq_sqrt hn'.le] at hsq
      linarith
    · unfold s
      nlinarith [mul_nonneg ht (sqrt_nonneg (n : ℝ))]
  refine le_trans (measureReal_mono ?_) (htail.trans ?_)
  · intro ω hω
    change s ≤ |(∑ i, W i) ω|
    rw [Finset.sum_apply]
    exact le_of_lt hω
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact exp_le_exp.mpr (by linarith)

/-- Integrating the tail of `(X/L)²` against `exp` costs at most
`∫₀^∞ 8 exp(-8t) dt = 1` in addition to the constant term. -/
private lemma psi2_of_tail {X : Ω → ℝ} {L : ℝ} (hL : 0 < L) (hm : Measurable X)
    (h : ∀ t : ℝ, 0 ≤ t → P.real {ω | L * t < |X ω|} ≤ 8 * exp (-9 * t ^ 2)) :
    HasPsi2Bound P X L := by
  let f (ω : Ω) := (X ω / L) ^ 2
  have hf : Measurable f := by unfold f; fun_prop
  have hn : 0 ≤ᵐ[P] f := .of_forall fun ω => sq_nonneg _
  have hl := lintegral_comp_eq_lintegral_meas_lt_mul (g := exp) P hn hf.aemeasurable
    (fun t _ => continuous_exp.intervalIntegrable _ _) (.of_forall fun t => (exp_pos _).le)
  simp only [integral_exp, exp_zero] at hl
  have hb : (∫⁻ ω, ENNReal.ofReal (exp (f ω) - 1) ∂P) ≤ ENNReal.ofReal 1 := by
    rw [hl]
    calc
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (8 * exp (-8 * t)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht' : 0 ≤ t := le_of_lt ht
        have hp : P.real {ω | t < f ω} ≤ 8 * exp (-9 * t) := by
          have hs := h (√t) (sqrt_nonneg _)
          rw [sq_sqrt ht'] at hs
          refine (measureReal_mono ?_).trans hs
          intro ω hω
          change L * √t < |X ω|
          rw [← lt_div_iff₀' hL, ← abs_of_pos hL, ← abs_div, sqrt_lt ht' (abs_nonneg _),
            sq_abs]
          exact hω
        rw [← ofReal_measureReal (μ := P), ← ENNReal.ofReal_mul measureReal_nonneg]
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right hp (exp_pos t).le).trans ?_
        rw [mul_assoc, ← exp_add]
        exact le_of_eq (by ring_nf)
      _ = _ := by
        have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-8 : ℝ) < 0) 0).const_mul (8 : ℝ)
        rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity),
          integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-8 : ℝ) < 0)]
        norm_num
  have hp : ∀ᵐ ω ∂P, 0 ≤ exp (f ω) - 1 :=
    hn.mono fun ω hω => sub_nonneg.mpr (one_le_exp_iff.mpr hω)
  have hi : Integrable (fun ω => exp (f ω) - 1) P :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hp).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  have he : Integrable (fun ω => exp (f ω)) P := by
    have hsum : Integrable (fun ω => exp (f ω) - 1 + 1) P :=
      hi.add (integrable_const (1 : ℝ))
    simpa only [sub_add_cancel] using hsum
  refine ⟨hL.le, fun h0 => (hL.ne' h0).elim, fun _ => ⟨he, ?_⟩⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, ENNReal.ofReal_le_ofReal_iff zero_le_one,
    integral_sub he (integrable_const _), integral_const, probReal_univ, one_smul] at hb
  change ∫ ω, exp (f ω) ∂P ≤ 2
  linarith

/-! ### The empirical bilinear form -/

private lemma exp_abs_mul (x y : ℝ) : exp |x * y| ≤ exp (x ^ 2) + exp (y ^ 2) := by
  rw [abs_mul]
  rcases le_total |x| |y| with h | h
  · refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right h (abs_nonneg y)
  · refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_left h (abs_nonneg x)

/-- The two projections in a row need not be independent. -/
private lemma centered_product {X Y : Ω → ℝ} {a b c : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (ha : 0 < a) (hb : 0 < b)
    (hx : HasPsi2Bound P X a) (hy : HasPsi2Bound P Y b)
    (hc : ∫ ω, X ω * Y ω ∂P = c) (hc' : |c| ≤ a * b) :
    let W := fun ω => (X ω * Y ω - c) / (a * b)
    (∫ ω, W ω ∂P = 0) ∧
    Integrable (fun ω => exp |W ω|) P ∧ ∫ ω, exp |W ω| ∂P ≤ 12 := by
  intro W
  obtain ⟨hi, hi'⟩ := hx.2.2 ha
  obtain ⟨hj, hj'⟩ := hy.2.2 hb
  let F (ω : Ω) := exp ((X ω / a) ^ 2) + exp ((Y ω / b) ^ 2)
  have hF : Integrable F P := hi.add hj
  have hbound (ω : Ω) : exp |W ω| ≤ 3 * F ω := by
    have hcw : |c / (a * b)| ≤ 1 := by
      rw [abs_div, abs_of_pos (mul_pos ha hb), div_le_iff₀ (mul_pos ha hb), one_mul]
      exact hc'
    have hw : |W ω| ≤ 1 + |X ω / a * (Y ω / b)| := by
      unfold W
      rw [sub_div, div_mul_div_comm]
      exact (abs_sub _ _).trans (by linarith)
    refine (exp_le_exp.mpr hw).trans ?_
    rw [exp_add]
    exact mul_le_mul exp_one_lt_three.le (exp_abs_mul _ _) (exp_pos _).le (by norm_num)
  have he : Integrable (fun ω => exp |W ω|) P := by
    refine (hF.const_mul 3).mono' (by unfold W; fun_prop) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_exp]
    exact hbound ω
  refine ⟨?_, he, ?_⟩
  · have hiW : Integrable W P := by
      refine he.mono' (by unfold W; fun_prop) (.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      linarith [add_one_le_exp |W ω|]
    have hab := mul_pos ha hb
    have hXY : Integrable (fun ω => X ω * Y ω) P := by
      refine ((hiW.mul_const (a * b)).add (integrable_const c)).congr (.of_forall fun ω => ?_)
      change W ω * (a * b) + c = _
      unfold W
      rw [div_mul_cancel₀ _ hab.ne', sub_add_cancel]
    unfold W
    rw [integral_div, integral_sub hXY (integrable_const _), hc, integral_const,
      probReal_univ, one_smul, sub_self, zero_div]
  · have hF' : ∫ ω, F ω ∂P ≤ 4 := by
      unfold F
      rw [integral_add hi hj]
      linarith
    refine (integral_mono he (hF.const_mul 3) hbound).trans ?_
    rw [integral_const_mul]
    linarith

private def error (A : Fin n → V p) (u v : V p) : ℝ :=
  ∑ i, (⟪u, A i⟫ * ⟪v, A i⟫ - ⟪u, v⟫)

private lemma error_tail (hξ : IsotropicRows P ξ K) (u v : V p) {t : ℝ} (ht : 0 ≤ t) :
    let B := 96 * K ^ 2 * t
    P.real {ω | B * (√n + B) * ‖u‖ * ‖v‖ < |error (ξ ω) u v|} ≤
      2 * exp (-9 * t ^ 2) := by
  intro B
  by_cases hu : u = 0
  · simp [hu, error, (exp_pos _).le]
  by_cases hv : v = 0
  · simp [hv, error, (exp_pos _).le]
  have hK : 0 < K := zero_lt_one.trans_le hξ.K_ge
  have ha := mul_pos hK (norm_pos_iff.mpr hu)
  have hb := mul_pos hK (norm_pos_iff.mpr hv)
  let D := (K * ‖u‖) * (K * ‖v‖)
  have hD : 0 < D := mul_pos ha hb
  let W (i : Fin n) (ω : Ω) := (⟪u, ξ ω i⟫ * ⟪v, ξ ω i⟫ - ⟪u, v⟫) / D
  have hm (i : Fin n) : Measurable (W i) := by
    have := hξ.meas i
    unfold W
    fun_prop
  have hind : iIndepFun W P := hξ.indep.comp
    (fun _ x => (⟪u, x⟫ * ⟪v, x⟫ - ⟪u, v⟫) / D) (by intro i; fun_prop)
  have hc : |⟪u, v⟫| ≤ D := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (le_mul_of_one_le_left (norm_nonneg u) hξ.K_ge)
      (le_mul_of_one_le_left (norm_nonneg v) hξ.K_ge) (norm_nonneg _) ha.le)
  have hp (i : Fin n) := centered_product ((hξ.meas i).const_inner (c := u))
    ((hξ.meas i).const_inner (c := v)) ha hb (hξ.psi2_le i u) (hξ.psi2_le i v)
    (hξ.cov_eq i u v) hc
  refine (measureReal_mono ?_).trans
    (sum_tail W hind hm (fun i => (hp i).1) (fun i => (hp i).2) ht)
  intro ω hω
  change 96 * t * (√n + 96 * t) < |∑ i, W i ω|
  simp only [W, ← Finset.sum_div, abs_div, abs_of_pos hD, lt_div_iff₀ hD]
  have hB : 96 * t ≤ B := by
    unfold B
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hξ.K_ge (n := 2)) ht]
  calc
    _ = B * (√n + 96 * t) * ‖u‖ * ‖v‖ := by unfold B D; ring
    _ ≤ B * (√n + B) * ‖u‖ * ‖v‖ := by
      have : 0 ≤ B := (by positivity : 0 ≤ 96 * t).trans hB
      gcongr
    _ < _ := hω

/-! ### From squared norms to increments -/

private lemma of_sq_error {a r m B : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hm : 0 ≤ m) (hB : 0 ≤ B)
    (h : |a ^ 2 - (m * r) ^ 2| ≤ B * (m + B) * r * r) :
    |a - m * r| ≤ 2 * B * r := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a + m * r)] at h
  by_contra! he
  have hsum : (m + B) * r < 2 * (a + m * r) := by
    have hab := abs_sub a (m * r)
    rw [abs_of_nonneg ha, abs_of_nonneg (mul_nonneg hm hr)] at hab
    linarith [mul_nonneg hm hr]
  have hp : 0 < |a - m * r| := lt_of_le_of_lt (by positivity) he
  linarith only [h, mul_lt_mul_of_pos_left hsum hp,
    mul_le_mul_of_nonneg_right he.le (by positivity : 0 ≤ (m + B) * r)]

/-- Write `a, b` for the image norms, `r, s` for the original norms and `d` for
the original distance. When the error scale is small, multiply the increment
by `a + b` and use the difference of squares. For larger errors the reverse
triangle inequality on the images suffices. -/
private lemma compare_norms {a b r s m d B : ℝ}
    (hm : 0 ≤ m) (hB : 0 ≤ B) (hd : 0 < d) (hrs : |r - s| ≤ d) (hds : d ≤ r + s)
    (ha : |a - m * r| ≤ 2 * B * r) (hb : |b - m * s| ≤ 2 * B * s)
    (hab : |a - b| ≤ (m + 2 * B) * d)
    (hq : |a ^ 2 - b ^ 2 - m ^ 2 * (r ^ 2 - s ^ 2)| ≤ B * (m + B) * d * (r + s)) :
    |(a - m * r) - (b - m * s)| ≤ 10 * B * d := by
  have hdist : |m * (r - s)| ≤ m * d := by
    rw [abs_mul, abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left hrs hm
  by_cases hlarge : m ≤ 4 * B
  · rw [show a - m * r - (b - m * s) = a - b - m * (r - s) by ring]
    exact (abs_sub _ _).trans (by linarith [mul_le_mul_of_nonneg_right hlarge hd.le])
  have hsum : |a - m * r + (b - m * s)| ≤ 2 * B * (r + s) :=
    (abs_add_le _ _).trans (by linarith)
  have hlow : (m - 2 * B) * (r + s) ≤ a + b := by
    linarith [(abs_le.mp hsum).1]
  have hpos := hd.trans_le hds
  have hp : 0 < a + b := (mul_pos (by linarith : 0 < m - 2 * B) hpos).trans_le hlow
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ = |a ^ 2 - b ^ 2 - m ^ 2 * (r ^ 2 - s ^ 2) -
          m * (r - s) * (a - m * r + (b - m * s))| := by
      rw [← abs_of_pos hp, ← abs_mul]
      congr 1
      ring
    _ ≤ B * (m + B) * d * (r + s) + m * d * (2 * B * (r + s)) := by
      refine (abs_sub _ _).trans (add_le_add hq ?_)
      rw [abs_mul]
      exact mul_le_mul hdist hsum (abs_nonneg _) (by positivity)
    _ ≤ 10 * B * d * ((m - 2 * B) * (r + s)) := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 7 * m - 21 * B)
        (by positivity : 0 ≤ B * d * (r + s))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

private lemma norm_sq (A : Fin n → V p) (x : V p) :
    ‖rowMatApply A x‖ ^ 2 = ∑ i, ⟪x, A i⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change ‖⟪A i, x⟫‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm]

private lemma diagonal (A : Fin n → V p) (x : V p) :
    error A x x = ‖rowMatApply A x‖ ^ 2 - (√n * ‖x‖) ^ 2 := by
  rw [error, Finset.sum_sub_distrib, norm_sq, mul_pow, sq_sqrt (Nat.cast_nonneg n),
    real_inner_self_eq_norm_sq]
  simp only [sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma polarization (A : Fin n → V p) (x y : V p) :
    error A (x - y) (x + y) =
      ‖rowMatApply A x‖ ^ 2 - ‖rowMatApply A y‖ ^ 2 - (√n) ^ 2 * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  have hid : error A (x - y) (x + y) = error A x x - error A y y := by
    unfold error
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_comm y x]
    ring
  rw [hid, diagonal, diagonal]
  ring

private lemma deviation_increment (A : Fin n → V p) {x y : V p} (hxy : x ≠ y)
    {B : ℝ} (hB : 0 ≤ B)
    (hx : |error A x x| ≤ B * (√n + B) * ‖x‖ * ‖x‖)
    (hy : |error A y y| ≤ B * (√n + B) * ‖y‖ * ‖y‖)
    (hd : |error A (x - y) (x - y)| ≤ B * (√n + B) * ‖x - y‖ * ‖x - y‖)
    (hq : |error A (x - y) (x + y)| ≤ B * (√n + B) * ‖x - y‖ * ‖x + y‖) :
    |(‖rowMatApply A x‖ - √n * ‖x‖) - (‖rowMatApply A y‖ - √n * ‖y‖)| ≤
      10 * B * ‖x - y‖ := by
  have he (z : V p) (hz : |error A z z| ≤ B * (√n + B) * ‖z‖ * ‖z‖) :
      |‖rowMatApply A z‖ - √n * ‖z‖| ≤ 2 * B * ‖z‖ := by
    rw [diagonal] at hz
    exact of_sq_error (norm_nonneg _) (norm_nonneg _) (sqrt_nonneg _) hB hz
  refine compare_norms (sqrt_nonneg _) hB (norm_sub_pos_iff.mpr hxy)
    (abs_norm_sub_norm_le _ _) (norm_sub_le _ _) (he x hx) (he y hy) ?_ ?_
  · have hsub : rowMatApply A x - rowMatApply A y = rowMatApply A (x - y) := by
      ext i
      exact (inner_sub_right (A i) x y).symm
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [hsub]
    linarith [(abs_le.mp (he _ hd)).2]
  · rw [polarization] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))

/-- The norm of the matrix image minus the isotropic benchmark. -/
def deviation (ξ : Ω → Fin n → V p) (x : V p) (ω : Ω) : ℝ :=
  ‖rowMatApply (ξ ω) x‖ - √n * ‖x‖

omit [IsProbabilityMeasure P] in
private lemma measurable_deviation (hξ : IsotropicRows P ξ K) (x : V p) :
    Measurable (deviation ξ x) := by
  have hm : Measurable (fun ω i => ⟪ξ ω i, x⟫) :=
    measurable_pi_iff.mpr fun i => (hξ.meas i).inner measurable_const
  exact ((WithLp.measurable_toLp 2 _).comp hm).norm.sub measurable_const

private lemma continuous_deviation (A : Fin n → V p) :
    Continuous (fun x => ‖rowMatApply A x‖ - √n * ‖x‖) := by
  have hc : Continuous (fun x : V p => fun i => ⟪A i, x⟫) :=
    continuous_pi fun i => continuous_const.inner continuous_id
  exact ((PiLp.continuous_toLp 2 _).comp hc).norm.sub (continuous_const.mul continuous_norm)

/-- The sub-Gaussian increment bound for all vectors, including the origin. -/
theorem IsotropicRows.increments (hξ : IsotropicRows P ξ K) (x y : V p) :
    HasPsi2Bound P (fun ω => deviation ξ x ω - deviation ξ y ω) (960 * K ^ 2 * ‖x - y‖) := by
  by_cases hxy : x = y
  · subst y
    simp [HasPsi2Bound]
  have hK := zero_lt_one.trans_le hξ.K_ge
  have hd := norm_sub_pos_iff.mpr hxy
  apply psi2_of_tail (by positivity) ((measurable_deviation hξ x).sub (measurable_deviation hξ y))
  intro t ht
  let B := 96 * K ^ 2 * t
  let E (u v : V p) := {ω | B * (√n + B) * ‖u‖ * ‖v‖ < |error (ξ ω) u v|}
  have hE (u v : V p) : P.real (E u v) ≤ 2 * exp (-9 * t ^ 2) := error_tail hξ u v ht
  have hp : P.real ((E x x ∪ E y y) ∪ (E (x - y) (x - y) ∪ E (x - y) (x + y))) ≤
      8 * exp (-9 * t ^ 2) := by
    refine (measureReal_union_le _ _).trans ?_
    have hpair (a b c d : V p) : P.real (E a b ∪ E c d) ≤ 4 * exp (-9 * t ^ 2) :=
      (measureReal_union_le _ _).trans (by linarith [hE a b, hE c d])
    linarith [hpair x x y y, hpair (x - y) (x - y) (x - y) (x + y)]
  refine (measureReal_mono ?_).trans hp
  intro ω hω
  by_contra hn
  simp only [Set.mem_union, E, Set.mem_ofPred_eq, not_or, not_lt] at hn
  have h := deviation_increment (ξ ω) hxy (B := B) (by unfold B; positivity)
    hn.1.1 hn.1.2 hn.2.1 hn.2.2
  rw [show 10 * B * ‖x - y‖ = 960 * K ^ 2 * ‖x - y‖ * t by unfold B; ring] at h
  exact h.not_gt hω

/-! ### Uniform deviation by generic chaining -/

/-- Shifting the tail parameter by one absorbs the prefactor two. The extra
radius term is bounded by the width because the set contains zero. -/
private lemma shift {T : Set (V p)} (h0 : (0 : V p) ∈ T) (hT : Bornology.IsBounded T)
    {u : ℝ} (hu : 0 ≤ u) :
    gaussWidth T + (u + 1) * (2 * setRad T) ≤ 7 * (gaussWidth T + u * setRad T) ∧
    2 * exp (-(u + 1) ^ 2) ≤ exp (-u ^ 2) := by
  constructor
  · have hne : T.Nonempty := ⟨0, h0⟩
    have hr := (norm_nonneg _).trans (norm_le_setRad hT h0)
    have hdiam : setRad T ≤ Metric.diam T := by
      apply csSup_le (hne.image _)
      rintro _ ⟨x, hx, rfl⟩
      simpa only [dist_zero_right] using Metric.dist_le_diam_of_mem hT hx h0
    have hpi : √(2 * π) ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_le_four]⟩
    have hrad := (hdiam.trans (diam_le_width hne hT)).trans
      (mul_le_mul_of_nonneg_right hpi (gaussWidth_nonneg hne hT))
    linarith [mul_nonneg hu hr]
  · have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith

/-- Uniform control with a single numerical constant for all dimensions
and all probability spaces. -/
def MatrixDevBound (Rows : ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω →
    ∀ {n p : ℕ}, (Ω → Fin n → V p) → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {n p : ℕ} (ξ : Ω → Fin n → V p) (K : ℝ) (T : Set (V p)),
      Rows P ξ K → (0 : V p) ∈ T → Bornology.IsBounded T →
      ∀ u : ℝ, 0 ≤ u →
        P.real {ω | ∃ x ∈ T, C * K ^ 2 * (gaussWidth T + u * setRad T) <
          |‖rowMatApply (ξ ω) x‖ - √n * ‖x‖|} ≤ exp (-u ^ 2)

/-- The matrix deviation inequality for independent isotropic rows
(Liaw, Mehrabian, Plan and Vershynin, Theorem 1.4). -/
theorem matrixDeviation : MatrixDevBound @IsotropicRows := by
  refine ⟨7 * 960 * C_gc, by linarith [one_le_C_gc], ?_⟩
  intro Ω _ P _ n p ξ K T hξ h0 hT u hu
  let a : T := ⟨0, h0⟩
  have : Nonempty T := ⟨a⟩
  have hr := (norm_nonneg _).trans (norm_le_setRad hT h0)
  have hd (s t : T) : ‖t.val - s.val‖ ≤ 2 * setRad T := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_le_setRad hT t.property) (norm_le_setRad hT s.property))
  have hz (ω : Ω) : deviation ξ a.val ω = 0 := by
    have hz' : rowMatApply (ξ ω) 0 = 0 := by
      ext i
      exact inner_zero_right _
    simp [deviation, a, hz']
  have h := genericChaining_process P (fun t : T => deviation ξ t.val) Subtype.val a
    (960 * K ^ 2) (2 * setRad T) (by positivity) (by positivity)
    (fun t => measurable_deviation hξ t.val)
    (fun ω => (continuous_deviation (ξ ω)).comp continuous_subtype_val)
    hz (fun s t => hξ.increments t.val s.val) hd (u + 1) (by positivity)
  rw [Subtype.range_val] at h
  obtain ⟨hb, ht⟩ := shift h0 hT hu
  refine (measureReal_mono ?_).trans (h.trans ht)
  rintro ω ⟨x, hx, hω⟩
  refine ⟨⟨x, hx⟩, lt_of_le_of_lt ?_ hω⟩
  have hc : 0 ≤ C_gc := zero_le_one.trans one_le_C_gc
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C_gc * (960 * K ^ 2))).trans
    (le_of_eq (by ring))

/-- A consumer may bundle the hypotheses in its own row predicate. Lean
infers that predicate from the expected type and checks the field projections.
The default conversion accepts a covariance operator specialized to the identity. -/
theorem liawMatrixDev
    {Rows : ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω →
      ∀ {n p : ℕ}, (Ω → Fin n → V p) → ℝ → Prop}
    (toRows : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {n p : ℕ} {ξ : Ω → Fin n → V p} {K : ℝ}, Rows P ξ K → IsotropicRows P ξ K := by
        intro Ω _ P n p ξ K h
        refine ⟨h.K_ge, h.meas, h.indep, h.cov_eq, ?_⟩
        intro i u
        simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
          max_eq_right (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] using! h.psi2_le i u) :
    MatrixDevBound Rows := by
  obtain ⟨C, hC, h⟩ := matrixDeviation
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ n p ξ K T hξ
  exact h P ξ K T (toRows hξ)

end MatrixDeviation
