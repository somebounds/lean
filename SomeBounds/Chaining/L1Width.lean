import SomeBounds.Chaining.ProductWidth
import SomeBounds.Vendor.SLT.MeasureInfrastructure

/-!
# Gaussian width of the localized ℓ₁ ball

For `t ≥ 0` let `S_t = {x ∈ ℝ^d : ‖x‖₁ ≤ 2, ‖x‖₂ ≤ t}`, the set in the
sparse-blocks lemma of the SDID appendix. Hölder's inequality gives
`⟪g, x⟫ ≤ ‖x‖₁ max_i |g_i| ≤ 2 max_i |g_i|`. The coordinate maximum is
the maximum of the `2d` signed coordinates `±g_i`. Each is a standard
normal variable, with cumulant generating function `t²/2`. The
moment-generating-function bound for a finite maximum
(`expected_max_subGaussian`) needs no independence, so
`w(S_t) ≤ 2 √(2 log (2d))`.

This is the bound `w(B₁ⁿ) = E max_i |g_i| ≲ √(log n)` of Vershynin,
*High-Dimensional Probability* (2018), Example 7.5.9, with the explicit
constant from the moment-generating-function maximal inequality, scaled
by two and restricted to the subset `S_t ⊆ 2B₁ⁿ`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace GenericChaining

variable {d : ℕ} {t : ℝ}

/-- The localized ℓ₁ ball `S_t = {x : ‖x‖₁ ≤ 2, ‖x‖₂ ≤ t}`. -/
def localL1Ball (d : ℕ) (t : ℝ) : Set (V d) :=
  {x | ∑ i, |x i| ≤ 2 ∧ ‖x‖ ≤ t}

theorem zero_mem_localL1Ball (ht : 0 ≤ t) : (0 : V d) ∈ localL1Ball d t :=
  ⟨by simp, by simpa using ht⟩

theorem norm_le_of_mem_localL1Ball {x : V d} (hx : x ∈ localL1Ball d t) : ‖x‖ ≤ t := hx.2

theorem isBounded_localL1Ball : Bornology.IsBounded (localL1Ball d t) :=
  isBounded_iff_forall_norm_le.mpr ⟨t, fun _ hx ↦ hx.2⟩

theorem setRad_localL1Ball_le (ht : 0 ≤ t) : setRad (localL1Ball d t) ≤ t :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) ht

/-- A linear functional of a standard Gaussian vector is centered normal
with variance `‖u‖²`. -/
theorem map_innerSL_stdGaussian (u : V d) :
    (stdGaussian (V d)).map (innerSL ℝ u) = gaussianReal 0 (‖u‖ ^ 2).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (V d)) (innerSL ℝ u)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  exact h

theorem integrable_exp_innerSL_stdGaussian (u : V d) (s : ℝ) :
    Integrable (fun g ↦ exp (s * innerSL ℝ u g)) (stdGaussian (V d)) := by
  have hg : AEStronglyMeasurable (fun x : ℝ ↦ exp (s * x))
      ((stdGaussian (V d)).map (innerSL ℝ u)) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  exact (integrable_map_measure hg (innerSL ℝ u).measurable.aemeasurable).mp
    (by rw [map_innerSL_stdGaussian]; exact integrable_exp_mul_gaussianReal s)

theorem cgf_innerSL_stdGaussian (u : V d) (s : ℝ) :
    cgf (innerSL ℝ u) (stdGaussian (V d)) s = ‖u‖ ^ 2 * s ^ 2 / 2 := by
  have hm : mgf (innerSL ℝ u) (stdGaussian (V d)) s = exp (‖u‖ ^ 2 * s ^ 2 / 2) := by
    rw [← mgf_id_map (innerSL ℝ u).measurable.aemeasurable, map_innerSL_stdGaussian,
      mgf_id_gaussianReal]
    simp [Real.coe_toNNReal _ (sq_nonneg ‖u‖)]
  rw [cgf, hm, log_exp]

/-- The signed coordinate vectors `±eᵢ`. -/
def signVec (d : ℕ) (k : Fin d × Bool) : V d :=
  EuclideanSpace.single k.1 (if k.2 then 1 else -1)

theorem norm_signVec (k : Fin d × Bool) : ‖signVec d k‖ = 1 := by
  rcases k with ⟨i, _ | _⟩ <;> simp [signVec]

theorem innerSL_signVec_true (i : Fin d) (g : V d) : innerSL ℝ (signVec d (i, true)) g = g i := by
  simp [signVec, EuclideanSpace.inner_single_left]

theorem innerSL_signVec_false (i : Fin d) (g : V d) :
    innerSL ℝ (signVec d (i, false)) g = -g i := by
  simp [signVec, EuclideanSpace.inner_single_left]

/-- Hölder's inequality against the maximum of the signed coordinates. -/
theorem support_localL1Ball_le (hd : 1 ≤ d) (ht : 0 ≤ t) (g : V d)
    (hs : (Finset.univ : Finset (Fin d × Bool)).Nonempty) :
    support (localL1Ball d t) g ≤
      2 * Finset.univ.sup' hs (fun k ↦ innerSL ℝ (signVec d k) g) := by
  set M := Finset.univ.sup' hs (fun k ↦ innerSL ℝ (signVec d k) g)
  have hpos (i : Fin d) : g i ≤ M := by
    have h := Finset.le_sup' (fun k ↦ innerSL ℝ (signVec d k) g) (Finset.mem_univ (i, true))
    rwa [innerSL_signVec_true] at h
  have hneg (i : Fin d) : -g i ≤ M := by
    have h := Finset.le_sup' (fun k ↦ innerSL ℝ (signVec d k) g) (Finset.mem_univ (i, false))
    rwa [innerSL_signVec_false] at h
  have habs (i : Fin d) : |g i| ≤ M := abs_le.mpr ⟨by linarith [hneg i], hpos i⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (habs ⟨0, hd⟩)
  refine support_le ⟨0, zero_mem_localL1Ball ht⟩ fun x hx ↦ ?_
  have h1 : ⟪g, x⟫ ≤ ∑ i, |g i| * |x i| := by
    rw [PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := abs_real_inner_le_norm (g i) (x i)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have h2 : ∑ i, |g i| * |x i| ≤ M * ∑ i, |x i| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (habs i) (abs_nonneg _)
  have h3 : M * ∑ i, |x i| ≤ M * 2 := mul_le_mul_of_nonneg_left hx.1 hM
  linarith

/-- **Width of the localized ℓ₁ ball.** For `d ≥ 1` and `t ≥ 0`,
`w(S_t) ≤ 2 √(2 log (2d))`. -/
theorem gaussWidth_localL1Ball_le (hd : 1 ≤ d) (ht : 0 ≤ t) :
    gaussWidth (localL1Ball d t) ≤ 2 * √(2 * log (2 * d)) := by
  let s : Finset (Fin d × Bool) := Finset.univ
  have hs : s.Nonempty := ⟨(⟨0, hd⟩, true), Finset.mem_univ _⟩
  have hcard : s.card = 2 * d := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have h2 : 2 ≤ s.card := by rw [hcard]; omega
  let X : Fin d × Bool → V d → ℝ := fun k ↦ innerSL ℝ (signVec d k)
  have hmeas (k : Fin d × Bool) : Measurable (X k) := (innerSL ℝ (signVec d k)).measurable
  have hint (k : Fin d × Bool) : Integrable (X k) (stdGaussian (V d)) :=
    (innerSL ℝ (signVec d k)).integrable_comp IsGaussian.integrable_id
  have hmax := expected_max_subGaussian (μ := stdGaussian (V d)) (X := X) (σ := 1) one_pos hs h2
    (fun k _ ↦ hmeas k) (fun k _ ↦ hint k)
    (fun k _ r ↦ by simp only [X]; rw [cgf_innerSL_stdGaussian, norm_signVec]; nlinarith)
    (fun k _ r ↦ integrable_exp_innerSL_stdGaussian (signVec d k) r)
  rw [hcard] at hmax
  push_cast at hmax
  have hmax' : ∫ g, s.sup' hs (fun k ↦ X k g) ∂stdGaussian (V d) ≤ √(2 * log (2 * d)) := by
    linarith [hmax]
  have hsupint : Integrable (fun g ↦ s.sup' hs (fun k ↦ X k g)) (stdGaussian (V d)) := by
    refine Integrable.mono (integrable_finsetSum s (fun k _ ↦ (hint k).abs)) ?_ ?_
    · convert (Finset.measurable_sup' hs (fun k _ ↦ hmeas k)).aestronglyMeasurable using 1
      funext g
      simp only [Finset.sup'_apply]
    · refine ae_of_all _ (fun g ↦ ?_)
      simp only [Real.norm_eq_abs]
      have h_sum_nonneg : 0 ≤ ∑ k ∈ s, |X k g| := Finset.sum_nonneg (fun k _ ↦ abs_nonneg _)
      rw [abs_of_nonneg h_sum_nonneg]
      convert abs_sup'_le_sum hs (fun k ↦ X k g) using 2
  have hne : (localL1Ball d t).Nonempty := ⟨0, zero_mem_localL1Ball ht⟩
  calc gaussWidth (localL1Ball d t)
      ≤ ∫ g, 2 * s.sup' hs (fun k ↦ X k g) ∂stdGaussian (V d) :=
        integral_mono (integrable_support hne isBounded_localL1Ball) (hsupint.const_mul 2)
          (fun g ↦ support_localL1Ball_le hd ht g hs)
    _ = 2 * ∫ g, s.sup' hs (fun k ↦ X k g) ∂stdGaussian (V d) := integral_const_mul _ _
    _ ≤ 2 * √(2 * log (2 * d)) := mul_le_mul_of_nonneg_left hmax' (by norm_num)

end GenericChaining
