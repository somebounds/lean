module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Four coupled cardioid phases

A uniform direction in four dimensions produces four radius-two complex multipliers.
Their real parts average to one on every unit vector. Each marginal has first moment
one, and all its higher holomorphic moments vanish. The pair average has variance
4/3. No law with these holomorphic moments admits a smaller a.e. modulus bound.

To identify the marginal, differentiate rotation invariance of the normalized Gaussian
and compare the resulting coordinate moments with those of the sine of a half-angle.
Both variables lie in [-1, 1], so their complex moment generating functions agree.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real WithLp
open scoped ENNReal Topology ProbabilityTheory

namespace ComplexPhase

/-! ## The angular law and its Fourier coefficients -/

/-- The cardioid angular density, restricted to one full turn. -/
def cardioidMeasure : Measure ℝ :=
  (volume.restrict (Icc (-π) π)).withDensity
    (fun t => ENNReal.ofReal ((1 + cos t) / (2 * π)))

def cardioidZ (t : ℝ) : ℂ := 2 * Complex.exp (t * Complex.I)

private lemma density_nonneg (t : ℝ) : 0 ≤ (1 + cos t) / (2 * π) :=
  div_nonneg (by linarith [neg_one_le_cos t]) (by positivity)

private lemma turn : -π ≤ π := by linarith [pi_pos]

private lemma cardioid_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ t, f t ∂cardioidMeasure = ∫ t in -π..π, ((1 + cos t) / (2 * π)) • f t := by
  rw [cardioidMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le turn]
  simp only [ENNReal.toReal_ofReal (density_nonneg _)]

instance cardioid_probability : IsProbabilityMeasure cardioidMeasure := by
  have hi : Integrable (fun t => (1 + cos t) / (2 * π))
      (volume.restrict (Icc (-π) π)) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  rw [isProbabilityMeasure_iff, cardioidMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ density_nonneg),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le turn,
    intervalIntegral.integral_div, intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _) (continuous_cos.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_cos, sin_neg, sin_pi, smul_eq_mul]
  rw [show (π - -π) * 1 + (0 - -0) = 2 * π by ring, div_self (by positivity),
    ENNReal.ofReal_one]

@[simp] theorem norm_cardioidZ (t : ℝ) : ‖cardioidZ t‖ = 2 := by
  simp [cardioidZ]

@[fun_prop] theorem continuous_cardioidZ : Continuous cardioidZ := by
  unfold cardioidZ
  fun_prop

private def mode (n : ℕ) (t : ℝ) := Complex.exp (t * Complex.I) ^ n

@[fun_prop] private lemma continuous_mode (n : ℕ) : Continuous (mode n) := by
  unfold mode
  fun_prop

private lemma integral_mode (n : ℕ) (hn : n ≠ 0) :
    ∫ t in -π..π, mode n t = 0 := by
  have hd (t : ℝ) : HasDerivAt (mode n) (mode n t * (n * Complex.I)) t := by
    have h := (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).const_mul (n : ℂ)).cexp
    unfold mode
    simpa [Complex.exp_nat_mul] using! h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
    (fun t _ => hd t) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_mul_const] at h
  have he : mode n π = mode n (-π) := by
    simp only [mode, Complex.ofReal_neg, neg_mul, Complex.exp_pi_mul_I, Complex.exp_neg_pi_mul_I]
  rw [he, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero)

-- The density moves the frequency by at most one.
private lemma moment_succ (n : ℕ) :
    ∫ t, cardioidZ t ^ (n + 1) ∂cardioidMeasure =
      (2 : ℂ) ^ (n + 1) / (4 * π) * ∫ t in -π..π, mode n t := by
  have hex (t : ℝ) : ((1 + cos t) / (2 * π)) • cardioidZ t ^ (n + 1) =
      (2 : ℂ) ^ (n + 1) / (4 * π) *
        (mode n t + 2 * mode (n + 1) t + mode (n + 2) t) := by
    rw [Complex.real_smul, cardioidZ, mul_pow]
    push_cast
    rw [Complex.cos, neg_mul, Complex.exp_neg]
    unfold mode
    have h := Complex.exp_ne_zero (t * Complex.I)
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    rw [pow_succ _ n, pow_succ _ (n + 1), pow_succ _ n]
    field_simp
    ring
  rw [cardioid_integral]
  simp_rw [hex]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_mode (n + 1) (by omega),
    integral_mode (n + 2) (by omega)]
  ring

theorem integral_cardioidZ : ∫ t, cardioidZ t ∂cardioidMeasure = 1 := by
  have h := moment_succ 0
  simp only [zero_add, pow_one, mode, pow_zero, intervalIntegral.integral_const,
    Complex.real_smul] at h
  rw [h]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp
  ring

theorem integral_cardioidZ_pow (k : ℕ) (hk : 2 ≤ k) :
    ∫ t, cardioidZ t ^ k ∂cardioidMeasure = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [moment_succ, integral_mode n (by omega), mul_zero]

/-! ## Real and imaginary component moments -/

private lemma angle_mem : ∀ᵐ t ∂cardioidMeasure, t ∈ Icc (-π) π := by
  rw [ae_iff]
  apply withDensity_absolutelyContinuous
  exact ae_iff.mp (ae_restrict_mem measurableSet_Icc)

private lemma intA {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} (hf : Continuous f) :
    Integrable f cardioidMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (angle_mem.mono hC)

theorem integral_cardioidZ_re : ∫ t, (cardioidZ t).re ∂cardioidMeasure = 1 := by
  have h := integral_re (intA continuous_cardioidZ)
  rw [integral_cardioidZ] at h
  exact h.trans (by simp)

theorem integral_cardioidZ_im : ∫ t, (cardioidZ t).im ∂cardioidMeasure = 0 := by
  have h := integral_im (intA continuous_cardioidZ)
  rw [integral_cardioidZ] at h
  exact h.trans (by simp)

private lemma component_squares :
    (∫ t, (cardioidZ t).re ^ 2 ∂cardioidMeasure) = 2 ∧
    (∫ t, (cardioidZ t).im ^ 2 ∂cardioidMeasure) = 2 := by
  have hr := intA (f := fun t => (cardioidZ t).re ^ 2) (by fun_prop)
  have hi := intA (f := fun t => (cardioidZ t).im ^ 2) (by fun_prop)
  have hp : (∫ t, (cardioidZ t).re ^ 2 + (cardioidZ t).im ^ 2 ∂cardioidMeasure) = 4 := by
    apply integral_eq_const
    refine ae_of_all _ fun t => ?_
    have h := Complex.sq_norm (cardioidZ t)
    rw [norm_cardioidZ, Complex.normSq_apply] at h
    nlinarith
  have hm : (∫ t, (cardioidZ t).re ^ 2 - (cardioidZ t).im ^ 2 ∂cardioidMeasure) = 0 := by
    have h := integral_re (intA (f := fun t => cardioidZ t ^ 2) (by fun_prop))
    rw [integral_cardioidZ_pow 2 le_rfl] at h
    change (∫ t, (cardioidZ t ^ 2).re ∂cardioidMeasure) = (0 : ℂ).re at h
    simpa only [sq, Complex.mul_re, Complex.zero_re] using h
  rw [integral_add hr hi] at hp
  rw [integral_sub hr hi] at hm
  constructor <;> linarith

private lemma center_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hi : Integrable f μ)
    (hs : Integrable (fun x => f x ^ 2) μ) (hm : ∫ x, f x ∂μ = 1) :
    (∫ x, (f x - 1) ^ 2 ∂μ) = (∫ x, f x ^ 2 ∂μ) - 1 := by
  have he (x : Ω) : (f x - 1) ^ 2 = f x ^ 2 - 2 * f x + 1 := by ring
  simp_rw [he]
  have hsub : Integrable (fun x => f x ^ 2 - 2 * f x) μ := hs.sub (hi.const_mul 2)
  rw [integral_add hsub (integrable_const _),
    integral_sub hs (hi.const_mul 2), integral_const_mul, hm, integral_const, probReal_univ,
    one_smul]
  ring

theorem cardioid_re_variance : ∫ t, ((cardioidZ t).re - 1) ^ 2 ∂cardioidMeasure = 1 := by
  rw [center_sq (intA (by fun_prop)) (intA (by fun_prop)) integral_cardioidZ_re,
    component_squares.1]
  norm_num

theorem cardioid_im_variance : ∫ t, (cardioidZ t).im ^ 2 ∂cardioidMeasure = 2 :=
  component_squares.2

theorem cardioid_covariance :
    ∫ t, ((cardioidZ t).re - 1) * (cardioidZ t).im ∂cardioidMeasure = 0 := by
  have h := integral_im (intA (f := fun t => cardioidZ t ^ 2) (by fun_prop))
  rw [integral_cardioidZ_pow 2 le_rfl] at h
  change (∫ t, (cardioidZ t ^ 2).im ∂cardioidMeasure) = (0 : ℂ).im at h
  have he (z : ℂ) : (z ^ 2).im = 2 * (z.re * z.im) := by rw [sq, Complex.mul_im]; ring
  simp_rw [he, integral_const_mul, Complex.zero_im] at h
  simp_rw [sub_mul, one_mul]
  rw [integral_sub (intA (by fun_prop)) (intA (by fun_prop)), integral_cardioidZ_im]
  linarith

/-! ## Gaussian directions on the three-sphere -/

private abbrev V := Fin 4 → ℝ
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)
private abbrev gauss₄ := Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)

private def direction (g : V) : V := fun a => g a / √(∑ b, g b ^ 2)

@[fun_prop] private lemma measurable_direction : Measurable direction := by
  unfold direction
  fun_prop

/-- The law of a vector of four independent standard normals divided by its length. -/
def unifS3 : Measure (Fin 4 → ℝ) :=
  (Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)).map
    (fun g a => g a / √(∑ b, g b ^ 2))

private lemma unifS3_eq : unifS3 = gauss₄.map direction := rfl

instance unifS3_probability : IsProbabilityMeasure unifS3 := by
  unfold unifS3
  infer_instance

theorem gaussian_length_pos :
    ∀ᵐ g ∂(Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)), 0 < ∑ b, g b ^ 2 := by
  have hx : ∀ᵐ t ∂gaussianReal 0 1, t ≠ 0 := by
    rw [ae_iff]
    apply gaussianReal_absolutelyContinuous 0 one_ne_zero
    simp
  filter_upwards [(measurePreserving_eval (fun _ : Fin 4 => gaussianReal 0 1) 0
    ).quasiMeasurePreserving.ae hx] with g hg
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hg)
    (Finset.single_le_sum (f := fun b => g b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0))

theorem unifS3_sphere : ∀ᵐ u ∂unifS3, ∑ a, u a ^ 2 = 1 := by
  rw [unifS3_eq, ae_map_iff measurable_direction.aemeasurable (by measurability)]
  filter_upwards [gaussian_length_pos] with g hg
  simp only [direction, div_pow, Real.sq_sqrt hg.le, ← Finset.sum_div, div_self hg.ne']

private lemma coord_bound {u : V} (hu : ∑ a, u a ^ 2 = 1) (a : Fin 4) : |u a| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun b => u b ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ a)
  rw [hu] at h
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private def box : Set V := Icc (fun _ => -1) (fun _ => 1)

private lemma mem_box : ∀ᵐ u ∂unifS3, u ∈ box := by
  filter_upwards [unifS3_sphere] with u hu
  exact ⟨fun i => (abs_le.mp (coord_bound hu i)).1, fun i => (abs_le.mp (coord_bound hu i)).2⟩

private lemma intS {F : Type*} [NormedAddCommGroup F] {f : V → F}
    (hf : Continuous f) : Integrable f unifS3 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (α := V) (a := fun _ => -1) (b := fun _ => 1)
    ).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (mem_box.mono hC)

-- Orthogonal maps commute with radial normalization and preserve the Gaussian law.
private lemma invariant (T : V →ₗ[ℝ] V) (hT : ∀ u, ∑ i, T u i ^ 2 = ∑ i, u i ^ 2) :
    unifS3.map T = unifS3 := by
  let L : E₄ →ₗᵢ[ℝ] E₄ :=
    { toFun := fun x => toLp 2 (T x.ofLp)
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro r x; ext i; simp
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        exact hT x.ofLp }
  have hm := T.continuous_of_finiteDimensional.measurable
  have hg : gauss₄.map T = gauss₄ := by
    have h := stdGaussian_map (L.toLinearIsometryEquiv rfl)
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)] at h
    have h' := congrArg (Measure.map (ofLp : E₄ → V)) h
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
      at h'
    exact h'.trans (Measure.map_id (μ := gauss₄))
  have hc : ⇑T ∘ direction = direction ∘ ⇑T := by
    funext g
    have he (v : V) : direction v = (√(∑ i, v i ^ 2))⁻¹ • v := by
      ext i
      simp [direction, div_eq_inv_mul]
    simp only [Function.comp_apply, he, map_smul, hT]
  rw [unifS3_eq, Measure.map_map hm measurable_direction, hc,
    ← Measure.map_map measurable_direction hm, hg]

private def rotate (a b : Fin 4) (t : ℝ) : V →ₗ[ℝ] V where
  toFun u i := if i = a then cos t * u a + sin t * u b
    else if i = b then cos t * u b - sin t * u a else u i
  map_add' u v := by ext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r u := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

private lemma rotate_invariant {a b : Fin 4} (hab : a ≠ b) (t : ℝ) :
    unifS3.map (rotate a b t) = unifS3 := by
  apply invariant
  intro u
  let v := rotate a b t u
  have h (i : Fin 4) : v i ^ 2 = u i ^ 2 +
      (if i = a then v a ^ 2 - u a ^ 2 else 0) +
      (if i = b then v b ^ 2 - u b ^ 2 else 0) := by
    by_cases ha : i = a
    · subst i; simp [hab]
    by_cases hb : i = b
    · subst i; simp [hab.symm]
    simp [v, rotate, ha, hb]
  change (∑ i, v i ^ 2) = _
  conv_lhs => enter [2, i]; rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp [v, rotate, hab.symm]
  linear_combination (u a ^ 2 + u b ^ 2) * Real.sin_sq_add_cos_sq t

private def flipCoord (b : Fin 4) : V →ₗ[ℝ] V where
  toFun u i := if i = b then -u i else u i
  map_add' u v := by ext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r u := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

private lemma flip_invariant (b : Fin 4) : unifS3.map (flipCoord b) = unifS3 := by
  apply invariant
  intro u
  apply Finset.sum_congr rfl
  intro i _
  simp only [flipCoord, LinearMap.coe_mk, AddHom.coe_mk]
  split <;> simp

-- Differentiate the rotation identity for uₐⁿ uᵦ at zero.
private lemma mixed_moment {a b : Fin 4} (hab : a ≠ b) (n : ℕ) :
    (n : ℝ) * (∫ u, u a ^ (n - 1) * u b ^ 2 ∂unifS3) =
      ∫ u, u a ^ (n + 1) ∂unifS3 := by
  let X (t : ℝ) (u : V) := cos t * u a + sin t * u b
  let Y (t : ℝ) (u : V) := cos t * u b - sin t * u a
  let F (t : ℝ) (u : V) := X t u ^ n * Y t u
  let D (t : ℝ) (u : V) :=
    (n : ℝ) * (X t u ^ (n - 1) * Y t u ^ 2) - X t u ^ (n + 1)
  have hd (t : ℝ) (u : V) : HasDerivAt (fun s => F s u) (D t u) t := by
    have hx : HasDerivAt (fun s => X s u) (Y t u) t := by
      convert ((Real.hasDerivAt_cos t).mul_const (u a)).add
        ((Real.hasDerivAt_sin t).mul_const (u b)) using 1
      unfold Y
      ring
    have hy : HasDerivAt (fun s => Y s u) (-X t u) t := by
      convert ((Real.hasDerivAt_cos t).mul_const (u b)).sub
        ((Real.hasDerivAt_sin t).mul_const (u a)) using 1
      unfold X
      ring
    convert (hx.pow n).mul hy using 1
    unfold D
    simp only [Pi.pow_apply]
    ring
  have hc : Continuous (fun p : ℝ × V => D p.1 p.2) := by unfold D X Y; fun_prop
  have hk := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (show IsCompact box from isCompact_Icc)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  have hdiff : HasDerivAt (fun t => ∫ u, F t u ∂unifS3) (∫ u, D 0 u ∂unifS3) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := fun _ => C)
      (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one) ?_ ?_ ?_ ?_
      (integrable_const _) ?_).2
    · exact Eventually.of_forall fun t => by unfold F X Y; fun_prop
    · apply intS; unfold F X Y; fun_prop
    · unfold D X Y; fun_prop
    · filter_upwards [mem_box] with u hu
      exact fun t ht => hC (t, u) ⟨ht, hu⟩
    · exact ae_of_all _ fun u t _ => hd t u
  have heq : (fun t => ∫ u, F t u ∂unifS3) =
      (fun _ : ℝ => ∫ u, u a ^ n * u b ∂unifS3) := by
    funext t
    have h := integral_map (μ := unifS3)
      (rotate a b t).continuous_of_finiteDimensional.measurable.aemeasurable
      (f := fun u => u a ^ n * u b) (by fun_prop)
    rw [rotate_invariant hab] at h
    simpa [F, X, Y, rotate, hab.symm] using h.symm
  rw [heq] at hdiff
  have h := hdiff.unique (hasDerivAt_const _ _)
  simp only [D, X, Y, cos_zero, sin_zero, one_mul, zero_mul, add_zero, sub_zero] at h
  rw [integral_sub (intS (by fun_prop)) (intS (by fun_prop)), integral_const_mul] at h
  exact sub_eq_zero.mp h

private lemma pow_pred (n : ℕ) (x : ℝ) :
    (n : ℝ) * x ^ (n - 1) * x ^ 2 = n * x ^ (n + 1) := by
  cases n with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one, mul_assoc, ← pow_add]

private lemma coord_rec (a : Fin 4) (n : ℕ) :
    ((n : ℝ) + 3) * (∫ u, u a ^ (n + 1) ∂unifS3) =
      n * ∫ u, u a ^ (n - 1) ∂unifS3 := by
  have he (b : Fin 4) : (∫ u, (n : ℝ) * u a ^ (n - 1) * u b ^ 2 ∂unifS3) =
      if b = a then n * ∫ u, u a ^ (n + 1) ∂unifS3
      else ∫ u, u a ^ (n + 1) ∂unifS3 := by
    split
    next h => subst b; simp_rw [pow_pred, integral_const_mul]
    next h => simp_rw [mul_assoc, integral_const_mul]; exact mixed_moment (Ne.symm h) n
  conv_rhs => rw [← integral_const_mul]
  have ha : (fun u : V => (n : ℝ) * u a ^ (n - 1)) =ᵐ[unifS3]
      (fun u => ∑ b, (n : ℝ) * u a ^ (n - 1) * u b ^ 2) := by
    filter_upwards [unifS3_sphere] with u hu
    rw [← Finset.mul_sum, hu, mul_one]
  have h := integral_congr_ae ha
  rw [integral_finsetSum _ (fun _ _ => intS (by fun_prop))] at h
  simp_rw [he] at h
  rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [ite_eq_left rfl, Finset.sum_congr rfl (fun b (hb : b ∈ Finset.univ.erase a) =>
      ite_eq_right (Finset.mem_erase.mp hb).1)]
  simp [Finset.card_erase_of_mem]
  ring

-- The derivative of sin(t/2)ⁿ cos(t/2)³ gives the same moment recurrence.
private lemma angle_algebra (n : ℕ) (s c : ℝ) (hc : s ^ 2 + c ^ 2 = 1) :
    (1 + (2 * c ^ 2 - 1)) / (2 * π) * (n * s ^ (n - 1) - (n + 3 : ℝ) * s ^ (n + 1)) =
    2 / π * ((n * s ^ (n - 1) * (c * (1 / 2))) * c ^ 3 +
      s ^ n * (3 * c ^ 2 * (-s * (1 / 2)))) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  linear_combination (c ^ 2 * π⁻¹) * pow_pred n s -
    (c ^ 2 * π⁻¹ * n * s ^ (n - 1)) * hc

private lemma angle_rec (n : ℕ) :
    ((n : ℝ) + 3) * (∫ t, sin (t / 2) ^ (n + 1) ∂cardioidMeasure) =
      n * ∫ t, sin (t / 2) ^ (n - 1) ∂cardioidMeasure := by
  let F (t : ℝ) := (2 / π) * (sin (t / 2) ^ n * cos (t / 2) ^ 3)
  let D (t : ℝ) := (n : ℝ) * sin (t / 2) ^ (n - 1) -
    (n + 3 : ℝ) * sin (t / 2) ^ (n + 1)
  have hd (t : ℝ) : HasDerivAt F (((1 + cos t) / (2 * π)) • D t) t := by
    have h := (hasDerivAt_id' t).div_const 2
    have ht := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at ht
    rw [smul_eq_mul, ht]
    unfold D
    rw [angle_algebra _ _ _ (Real.sin_sq_add_cos_sq _)]
    have h' := ((h.sin.pow n).mul (h.cos.pow 3)).const_mul (2 / π)
    norm_num only [Nat.cast_ofNat, Nat.reduceSub] at h'
    exact h'
  have hi : ∫ t, D t ∂cardioidMeasure = 0 := by
    rw [cardioid_integral, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (by apply Continuous.intervalIntegrable; unfold D; fun_prop)]
    simp [F, neg_div]
  unfold D at hi
  rw [integral_sub (intA (by fun_prop)) (intA (by fun_prop)), integral_const_mul, integral_const_mul] at hi
  exact (sub_eq_zero.mp hi).symm

private lemma mgf_series {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hx : Measurable X) (hb : ∀ᵐ u ∂μ, |X u| ≤ 1) (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ) * ↑(∫ u, X u ^ n ∂μ)) (complexMGF X μ z) := by
  let F (n : ℕ) (u : Ω) := (z * (X u : ℂ)) ^ n / (n.factorial : ℂ)
  have hs : HasSum (fun n => ∫ u, F n u ∂μ) (complexMGF X μ z) := by
    apply hasSum_integral_of_dominated_convergence
      (fun (n : ℕ) _ => ‖z‖ ^ n / (n.factorial : ℝ))
    · intro n; unfold F; fun_prop
    · intro n
      filter_upwards [hb] with u hu
      unfold F
      rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) hu) n)
        (by positivity)
    · exact ae_of_all _ fun _ => (NormedSpace.expSeries_div_hasSum_exp ‖z‖).summable
    · exact integrable_const _
    · refine ae_of_all _ fun u => ?_
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
  convert hs using 1
  funext n
  rw [← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  unfold F
  simp only [mul_pow, Complex.ofReal_pow]
  ring

/-! ## The four columns have the cardioid law -/

theorem coord_marginal (a : Fin 4) :
    unifS3.map (fun u => u a) = cardioidMeasure.map (fun t => sin (t / 2)) := by
  have hm (n : ℕ) : (∫ u, u a ^ n ∂unifS3) = ∫ t, sin (t / 2) ^ n ∂cardioidMeasure := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp
      | succ n =>
        apply mul_left_cancel₀ (show (n : ℝ) + 3 ≠ 0 by positivity)
        rw [coord_rec, angle_rec, ih (n - 1) (by omega)]
  apply Measure.ext_of_complexMGF_eq (measurable_pi_apply a).aemeasurable
    (show Continuous (fun t : ℝ => sin (t / 2)) by fun_prop).measurable.aemeasurable
  funext z
  have h := mgf_series (μ := unifS3) (X := fun u => u a) (measurable_pi_apply a)
    (unifS3_sphere.mono fun _ hu => coord_bound hu a) z
  simp_rw [hm] at h
  exact h.unique (mgf_series (by fun_prop) (ae_of_all _ fun _ => abs_sin_le_one _) _)

/-- One of the four columns constructed from a common direction. -/
def phaseCol (a : Fin 4) (u : Fin 4 → ℝ) : ℂ := cardioidZ (2 * arcsin (u a))

@[fun_prop] theorem continuous_phaseCol (a : Fin 4) : Continuous (phaseCol a) := by
  unfold phaseCol
  fun_prop

@[simp] theorem norm_phaseCol (a : Fin 4) (u : Fin 4 → ℝ) : ‖phaseCol a u‖ = 2 :=
  norm_cardioidZ _

theorem phaseCol_re (a : Fin 4) (u : Fin 4 → ℝ) (hu : |u a| ≤ 1) :
    (phaseCol a u).re = 2 - 4 * u a ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (arcsin (u a))
  rw [Real.sin_arcsin (abs_le.mp hu).1 (abs_le.mp hu).2] at h
  simp only [phaseCol, cardioidZ, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
  linarith

theorem phaseCol_real_coupling (u : Fin 4 → ℝ) (hu : ∑ a, u a ^ 2 = 1) :
    (1 / 4 : ℝ) * ∑ a, (phaseCol a u).re = 1 := by
  have he (a : Fin 4) := phaseCol_re a u (coord_bound hu a)
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
  norm_num

theorem phaseCol_marginal (a : Fin 4) :
    unifS3.map (phaseCol a) = cardioidMeasure.map cardioidZ := by
  let f (x : ℝ) := cardioidZ (2 * arcsin x)
  change unifS3.map (f ∘ (fun u => u a)) = _
  have hf : Measurable f := by unfold f; fun_prop
  rw [← Measure.map_map hf (by fun_prop), coord_marginal, Measure.map_map hf (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [angle_mem] with t ht
  obtain ⟨hl, hu⟩ := ht
  simp only [Function.comp_apply, f, Real.arcsin_sin
    (show -(π / 2) ≤ t / 2 by linarith) (show t / 2 ≤ π / 2 by linarith),
    show 2 * (t / 2) = t by ring]

private lemma transfer (a : Fin 4) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℂ → F) (hf : Continuous f) :
    (∫ u, f (phaseCol a u) ∂unifS3) = ∫ t, f (cardioidZ t) ∂cardioidMeasure := by
  rw [← integral_map (continuous_phaseCol a).measurable.aemeasurable hf.aestronglyMeasurable,
    phaseCol_marginal, integral_map continuous_cardioidZ.measurable.aemeasurable
      hf.aestronglyMeasurable]

theorem integral_phaseCol (a : Fin 4) : ∫ u, phaseCol a u ∂unifS3 = 1 :=
  (transfer a id continuous_id).trans integral_cardioidZ

theorem integral_phaseCol_pow (a : Fin 4) (k : ℕ) (hk : 2 ≤ k) :
    ∫ u, phaseCol a u ^ k ∂unifS3 = 0 :=
  (transfer a (· ^ k) (by fun_prop)).trans (integral_cardioidZ_pow k hk)

theorem integral_phaseCol_re (a : Fin 4) : ∫ u, (phaseCol a u).re ∂unifS3 = 1 :=
  (transfer a Complex.re Complex.continuous_re).trans integral_cardioidZ_re

theorem integral_phaseCol_im (a : Fin 4) : ∫ u, (phaseCol a u).im ∂unifS3 = 0 :=
  (transfer a Complex.im Complex.continuous_im).trans integral_cardioidZ_im

theorem phaseCol_re_variance (a : Fin 4) : ∫ u, ((phaseCol a u).re - 1) ^ 2 ∂unifS3 = 1 :=
  (transfer a (fun z => (z.re - 1) ^ 2) (by fun_prop)).trans cardioid_re_variance

theorem phaseCol_im_variance (a : Fin 4) : ∫ u, (phaseCol a u).im ^ 2 ∂unifS3 = 2 :=
  (transfer a (fun z => z.im ^ 2) (by fun_prop)).trans cardioid_im_variance

theorem phaseCol_covariance (a : Fin 4) :
    ∫ u, ((phaseCol a u).re - 1) * (phaseCol a u).im ∂unifS3 = 0 :=
  (transfer a (fun z => (z.re - 1) * z.im) (by fun_prop)).trans cardioid_covariance

/-! ## Cross-column moments -/

private lemma coord_sq (a : Fin 4) : ∫ u, u a ^ 2 ∂unifS3 = 1 / 4 := by
  have h := coord_rec a 1
  norm_num at h
  linarith

private lemma coord_mixed_sq {a b : Fin 4} (hab : a ≠ b) :
    ∫ u, u a ^ 2 * u b ^ 2 ∂unifS3 = 1 / 24 := by
  have h := mixed_moment hab 3
  have h' := coord_rec a 3
  norm_num [coord_sq] at h h'
  linarith

private lemma re_re (a b : Fin 4) :
    (∫ u, (phaseCol a u).re * (phaseCol b u).re ∂unifS3) =
      if a = b then 2 else 2 / 3 := by
  split
  next h =>
    subst b
    simp_rw [← sq]
    exact (transfer a (fun z => z.re ^ 2) (by fun_prop)).trans component_squares.1
  next hab =>
    have he : (fun u => (phaseCol a u).re * (phaseCol b u).re) =ᵐ[unifS3]
        (fun u => 4 - 8 * u a ^ 2 - 8 * u b ^ 2 + 16 * (u a ^ 2 * u b ^ 2)) := by
      filter_upwards [unifS3_sphere] with u hu
      rw [phaseCol_re a u (coord_bound hu a), phaseCol_re b u (coord_bound hu b)]
      ring
    rw [integral_congr_ae he, integral_add (intS (by fun_prop)) (intS (by fun_prop)),
      integral_sub (intS (by fun_prop)) (intS (by fun_prop)),
      integral_sub (intS (by fun_prop)) (intS (by fun_prop)),
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, integral_const_mul, coord_sq, coord_sq,
      coord_mixed_sq hab]
    norm_num

-- Flipping coordinate b negates only the imaginary component of column b.
private lemma flip_odd (b : Fin 4) (f : V → ℝ) (hf : Continuous f)
    (he : ∀ u, f (flipCoord b u) = -f u) : ∫ u, f u ∂unifS3 = 0 := by
  have h := integral_map (μ := unifS3)
    (flipCoord b).continuous_of_finiteDimensional.measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [flip_invariant] at h
  simp_rw [he, integral_neg] at h
  linarith

private lemma im_flip (b : Fin 4) (u : V) :
    (phaseCol b (flipCoord b u)).im = -(phaseCol b u).im := by
  have him (v : V) : (phaseCol b v).im = 2 * sin (2 * arcsin (v b)) := by
    simp only [phaseCol, cardioidZ, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
  rw [him, him]
  simp [flipCoord, mul_neg]

private lemma re_flip (a b : Fin 4) (u : V) :
    (phaseCol a (flipCoord b u)).re = (phaseCol a u).re := by
  by_cases hab : a = b
  · subst a
    have hre (v : V) : (phaseCol b v).re = 2 * cos (2 * arcsin (v b)) := by
      simp only [phaseCol, cardioidZ, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    rw [hre, hre]
    simp [flipCoord, mul_neg]
  · simp [phaseCol, flipCoord, hab]

private lemma im_im (a b : Fin 4) :
    (∫ u, (phaseCol a u).im * (phaseCol b u).im ∂unifS3) =
      if a = b then 2 else 0 := by
  split
  next h => subst b; simp_rw [← sq]; exact phaseCol_im_variance a
  next hab =>
    apply flip_odd b _ (by fun_prop)
    intro u
    rw [im_flip, mul_neg]
    simp [phaseCol, flipCoord, hab]

private lemma re_im (a b : Fin 4) : ∫ u, (phaseCol a u).re * (phaseCol b u).im ∂unifS3 = 0 := by
  apply flip_odd b _ (by fun_prop)
  intro u
  rw [re_flip, im_flip, mul_neg]

/-! ## Two independent directions -/

/-- The real product for one column and two independent rows. -/
def pairCol (a : Fin 4) (p : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  (phaseCol a p.1 * phaseCol a p.2).re

/-- The average over the four coupled columns. -/
def W (p : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ := (1 / 4) * ∑ a, pairCol a p

@[fun_prop] theorem continuous_pairCol (a : Fin 4) : Continuous (pairCol a) := by
  unfold pairCol
  fun_prop

@[fun_prop] theorem continuous_W : Continuous W := by
  unfold W
  fun_prop

private lemma intP {f : V × V → ℝ} (hf : Continuous f) :
    Integrable f (unifS3.prod unifS3) := by
  have hc : IsCompact box := isCompact_Icc
  obtain ⟨C, hC⟩ := (hc.prod hc).exists_bound_of_continuousOn hf.continuousOn
  apply Integrable.of_bound hf.aestronglyMeasurable C
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae mem_box, Measure.quasiMeasurePreserving_snd.ae mem_box]
    with p hp hq
  exact hC p ⟨hp, hq⟩

theorem integral_pairCol (a : Fin 4) : ∫ p, pairCol a p ∂unifS3.prod unifS3 = 1 := by
  simp only [pairCol, Complex.mul_re]
  rw [integral_sub (intP (by fun_prop)) (intP (by fun_prop)),
    integral_prod_mul (fun u => (phaseCol a u).re) (fun u => (phaseCol a u).re),
    integral_prod_mul (fun u => (phaseCol a u).im) (fun u => (phaseCol a u).im),
    integral_phaseCol_re, integral_phaseCol_im]
  norm_num

theorem integral_W : ∫ p, W p ∂unifS3.prod unifS3 = 1 := by
  unfold W
  rw [integral_const_mul, integral_finsetSum _ (fun a _ => intP (continuous_pairCol a))]
  norm_num [integral_pairCol]

private lemma pair_product (a b : Fin 4) :
    (∫ p, pairCol a p * pairCol b p ∂unifS3.prod unifS3) =
      if a = b then 8 else 4 / 9 := by
  let X (i : Fin 4) (u : V) := (phaseCol i u).re
  let Y (i : Fin 4) (u : V) := (phaseCol i u).im
  let term (f : V → ℝ) (p : V × V) := f p.1 * f p.2
  have he (p : V × V) : pairCol a p * pairCol b p =
      term (fun u => X a u * X b u) p + term (fun u => Y a u * Y b u) p -
      term (fun u => X a u * Y b u) p - term (fun u => X b u * Y a u) p := by
    simp only [pairCol, Complex.mul_re, term, X, Y]
    ring
  have ht (f : V → ℝ) : (∫ p, term f p ∂unifS3.prod unifS3) = (∫ u, f u ∂unifS3) ^ 2 := by
    rw [sq]
    exact integral_prod_mul f f
  have hi (f g : V → ℝ) (hf : Continuous f) (hg : Continuous g) :
      Integrable (term (fun u => f u * g u)) (unifS3.prod unifS3) :=
    intP (by unfold term; fun_prop)
  have hx (i : Fin 4) : Continuous (X i) := by unfold X; fun_prop
  have hy (i : Fin 4) : Continuous (Y i) := by unfold Y; fun_prop
  simp_rw [he]
  rw [integral_sub (intP (by unfold term X Y; fun_prop)) (hi _ _ (hx b) (hy a)),
    integral_sub (intP (by unfold term X Y; fun_prop)) (hi _ _ (hx a) (hy b)),
    integral_add (hi _ _ (hx a) (hx b)) (hi _ _ (hy a) (hy b))]
  simp only [ht, X, Y, re_re, re_im, im_im]
  split <;> norm_num

theorem integral_pairCol_sq (a : Fin 4) :
    ∫ p, pairCol a p ^ 2 ∂unifS3.prod unifS3 = 8 := by
  simpa [sq] using pair_product a a

private lemma integral_W_pair (b : Fin 4) :
    ∫ p, W p * pairCol b p ∂unifS3.prod unifS3 = 7 / 3 := by
  simp only [W, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ => intP (by fun_prop))]
  simp_rw [pair_product]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ite_eq_left rfl,
    Finset.sum_congr rfl (fun a (ha : a ∈ Finset.univ.erase b) =>
      ite_eq_right (Finset.mem_erase.mp ha).1)]
  norm_num [Finset.card_erase_of_mem]

theorem integral_W_sq : ∫ p, W p ^ 2 ∂unifS3.prod unifS3 = 7 / 3 := by
  have he (p : V × V) : W p ^ 2 = 1 / 4 * ∑ b, W p * pairCol b p := by
    rw [← Finset.mul_sum, W]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ => intP (by fun_prop))]
  norm_num [integral_W_pair]

theorem variance_W : Var[W; unifS3.prod unifS3] = 4 / 3 := by
  rw [variance_eq_integral continuous_W.measurable.aemeasurable, integral_W,
    center_sq (intP continuous_W) (intP (by fun_prop)) integral_W, integral_W_sq]
  norm_num

/-! ## Sharpness of the modulus -/

private lemma resolvent_integral {μ : Measure ℂ} [IsProbabilityMeasure μ] {R : ℝ}
    (hR : 0 < R) (hlt : R < 2) (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (h₁ : ∫ z, z ∂μ = 1) (h₂ : ∀ k : ℕ, 2 ≤ k → ∫ z, z ^ k ∂μ = 0) :
    ∫ z, z * (1 - (-1 / 2 : ℂ) * z)⁻¹ ∂μ = 1 := by
  let c : ℂ := -1 / 2
  have hc : ‖c‖ = 1 / 2 := by simp [c]
  have hr : ‖R / 2‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have hz (z : ℂ) (hz : ‖z‖ ≤ R) : ‖c * z‖ ≤ R / 2 := by
    rw [norm_mul, hc]
    linarith
  let F (k : ℕ) (z : ℂ) := z * (c * z) ^ k
  have hs : HasSum (fun k => ∫ z, F k z ∂μ) (∫ z, z * (1 - c * z)⁻¹ ∂μ) := by
    apply hasSum_integral_of_dominated_convergence (fun k _ => R * (R / 2) ^ k)
    · intro k; unfold F; fun_prop
    · intro k
      filter_upwards [hb] with z h
      unfold F
      rw [norm_mul, norm_pow]
      exact mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) (hz z h) _) (by positivity) hR.le
    · exact ae_of_all _ fun _ => ((hasSum_geometric_of_norm_lt_one hr).mul_left R).summable
    · exact integrable_const _
    · filter_upwards [hb] with z h
      exact (hasSum_geometric_of_norm_lt_one ((hz z h).trans_lt (by linarith))).mul_left z
  have hz' (k : ℕ) (hk : k ≠ 0) : ∫ z, F k z ∂μ = 0 := by
    have he (z : ℂ) : F k z = c ^ k * z ^ (k + 1) := by
      unfold F
      rw [mul_pow, pow_succ]
      ring
    simp_rw [he]
    rw [integral_const_mul, h₂ (k + 1) (by omega), mul_zero]
  exact (hs.unique (hasSum_single 0 hz')).trans (by simp [F, h₁])

/-- Every a.e. bound on the modulus is at least two. The cardioid law attains two. -/
theorem modulus_optimal {μ : Measure ℂ} [IsProbabilityMeasure μ] {R : ℝ}
    (hR : 0 < R) (hb : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (h₁ : ∫ z, z ∂μ = 1) (h₂ : ∀ k : ℕ, 2 ≤ k → ∫ z, z ^ k ∂μ = 0) :
    2 ≤ R := by
  -- If R < 2, the single disk automorphism with parameter -R/2 already contradicts the bound.
  by_contra! hlt
  let r := R / 2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by unfold r; linarith
  let d (z : ℂ) := 1 - (-1 / 2 : ℂ) * z
  let φ (z : ℂ) := (z / R + r) / d z
  have hd (z : ℂ) (hz : ‖z‖ ≤ R) : d z ≠ 0 := by
    intro h
    have h' := congrArg norm (sub_eq_zero.mp h)
    norm_num [norm_mul, norm_div] at h'
    linarith
  have hφ : ∀ᵐ z ∂μ, ‖φ z‖ ≤ 1 := by
    filter_upwards [hb] with z hz
    unfold φ
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hd z hz)), one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hsq : ‖d z‖ ^ 2 - ‖z / R + r‖ ^ 2 =
        (1 - r ^ 2) * (R ^ 2 - ‖z‖ ^ 2) / R ^ 2 := by
      simp only [d, r, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
      norm_num
      field_simp
      ring
    have hn : 0 ≤ (1 - r ^ 2) * (R ^ 2 - ‖z‖ ^ 2) / R ^ 2 :=
      div_nonneg (mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg z])) (sq_nonneg _)
    exact sub_nonneg.mp (hsq.symm ▸ hn)
  have hi : Integrable φ μ := Integrable.of_bound
    (by apply Measurable.aestronglyMeasurable; unfold φ d; fun_prop) 1 hφ
  have he : (∫ z, φ z ∂μ) - r = ((1 - (r : ℂ) ^ 2) / R) := by
    have hsub := integral_sub hi (integrable_const (μ := μ) (r : ℂ))
    simp only [integral_const, probReal_univ, one_smul] at hsub
    rw [← hsub]
    generalize hc : (1 - (r : ℂ) ^ 2) / R = c
    conv_rhs => rw [← mul_one c, ← resolvent_integral hR hlt hb h₁ h₂]
    rw [← integral_const_mul, ← hc]
    apply integral_congr_ae
    filter_upwards [hb] with z hz
    have hn := hd z hz
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    change (z / R + r) / d z - r = _ * (z * (d z)⁻¹)
    field_simp
    unfold d r
    push_cast
    ring
  have hle := norm_integral_le_of_norm_le_const hφ
  rw [probReal_univ, mul_one, sub_eq_iff_eq_add.mp he] at hle
  have hreal : (1 - r ^ 2) / R + r ≤ 1 := by
    have h := (Complex.re_le_norm _).trans hle
    simpa [pow_two] using h
  have h := (div_le_iff₀ hR).mp (le_sub_iff_add_le.mpr hreal)
  unfold r at h
  nlinarith

/-- The extended norm also covers laws with unbounded support. -/
theorem essSup_modulus_ge_two {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (h₁ : ∫ z, z ∂μ = 1) (h₂ : ∀ k : ℕ, 2 ≤ k → ∫ z, z ^ k ∂μ = 0) :
    2 ≤ essSup (fun z : ℂ => ‖z‖ₑ) μ := by
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_between h
  have hfin : r ≠ ⊤ := (hr'.trans (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
  have hpos : 0 < r.toReal := ENNReal.toReal_pos (bot_le.trans_lt hr).ne' hfin
  have hb : ∀ᵐ z ∂μ, ‖z‖ ≤ r.toReal := by
    filter_upwards [ENNReal.ae_le_essSup (μ := μ) (fun z : ℂ => ‖z‖ₑ)] with z hz
    simpa using ENNReal.toReal_mono hfin (hz.trans hr.le)
  have hl := ENNReal.ofReal_le_ofReal (modulus_optimal hpos hb h₁ h₂)
  rw [ENNReal.ofReal_toReal hfin] at hl
  exact hr'.not_ge (by simpa using hl)

/-- The pushed-forward cardioid law attains the lower bound. -/
theorem cardioid_attains :
    let μ := cardioidMeasure.map cardioidZ
    (∫ z, z ∂μ) = 1 ∧ (∀ k : ℕ, 2 ≤ k → ∫ z, z ^ k ∂μ = 0) ∧
    essSup (fun z : ℂ => ‖z‖ₑ) μ = 2 := by
  let μ := cardioidMeasure.map cardioidZ
  have hm := continuous_cardioidZ.measurable.aemeasurable (μ := cardioidMeasure)
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_map hm (by fun_prop)]
    exact integral_cardioidZ
  · intro k hk
    rw [integral_map hm (by fun_prop)]
    exact integral_cardioidZ_pow k hk
  · have he : (fun z : ℂ => ‖z‖ₑ) =ᵐ[μ] fun _ => 2 := by
      apply (ae_map_iff hm (by measurability)).mpr
      refine ae_of_all _ fun t => ?_
      change ‖cardioidZ t‖ₑ = 2
      rw [← ofReal_norm, norm_cardioidZ]
      norm_num
    rw [essSup_congr_ae he, essSup_const' _]

end ComplexPhase

