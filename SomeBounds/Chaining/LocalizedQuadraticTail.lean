import SomeBounds.Chaining.LocalizedQuadratic

/-!
# From a fixed-direction tail to the localized quadratic process

Suppose `F ω x = ⟪x, M_ω x⟫` for a self-adjoint `M_ω`, and every fixed direction
`‖v‖ ≤ 1` has the tail `P{u ≤ |F v|} ≤ 2 (e^{-u²/(8mC²)} + e^{-u/(8C)})`. Take the
single net `N` of `localized_quadratic`, with `|N| ≤ L = 9^q (d choose q)`. Outside
the finite union `⋃_{v ∈ N} {a ≤ |F v|}`, the net bound holds at level `a`, so
`|F x| ≤ 8 a t²` on all of `S_t`. The union has probability at most
`2L (e^{-a²/(8mC²)} + e^{-a/(8C)})`. With `ℓ = log(4L) + z` and
`a = C (√(8mℓ) + 8ℓ)`, both exponents are at least `ℓ`, so the bound is at most
`4L e^{-ℓ} = e^{-z}`.

`P.real` evaluates the outer measure, so the supremum event needs no
measurability. There is no independence across directions and no measurability
of the net.
-/

noncomputable section
open MeasureTheory Finset Real
open scoped RealInnerProductSpace

namespace GenericChaining

/-- **Tail of the localized quadratic process.** For `d, m ≥ 1`, `t, C > 0` and
`z ≥ 0`, with `q = min(d, 2 min(d, ⌈4/t²⌉))`, `L = 9^q (d choose q)`,
`ℓ = log(4L) + z` and `a = C (√(8mℓ) + 8ℓ)`,
`P{∃ x ∈ S_t, 8 a t² < |F x|} ≤ e^{-z}`. -/
theorem localized_quadratic_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {t C z : ℝ}
    (ht : 0 < t) (hC : 0 < C) (hz : 0 ≤ z)
    (F : Ω → V d → ℝ) (M : Ω → V d →L[ℝ] V d) (hM : ∀ ω, IsSelfAdjoint (M ω))
    (hF : ∀ ω x, F ω x = ⟪x, M ω x⟫)
    (htail : ∀ v : V d, ‖v‖ ≤ 1 → ∀ u : ℝ, 0 ≤ u →
      P.real {ω | u ≤ |F ω v|} ≤
        2 * (exp (-(u ^ 2 / (8 * m * C ^ 2))) + exp (-(u / (8 * C)))))
    {q L : ℕ} {ℓ a : ℝ} (hq : q = min d (2 * min d ⌈4 / t ^ 2⌉₊))
    (hL : L = 9 ^ q * d.choose q) (hℓ : ℓ = log (4 * L) + z)
    (ha : a = C * (√(8 * m * ℓ) + 8 * ℓ)) :
    P.real {ω | ∃ x ∈ localL1Ball d t, 8 * a * t ^ 2 < |F ω x|} ≤ exp (-z) := by
  obtain ⟨N, hN1, hNcard, hnet⟩ := localized_quadratic hd ht
  have hNL : N.card ≤ L := by
    rw [hL, hq]
    exact hNcard
  -- Scales.
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact Nat.mul_pos (pow_pos (by norm_num) q) (Nat.choose_pos (by rw [hq]; exact min_le_left _ _))
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]
    exact add_nonneg (log_nonneg (by linarith)) hz
  have hs0 : 0 ≤ √(8 * m * ℓ) := sqrt_nonneg _
  have hs2 : √(8 * m * ℓ) ^ 2 = 8 * m * ℓ := sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  -- Outside a finite union of fixed-direction events, the net bound holds.
  have hsub : {ω | ∃ x ∈ localL1Ball d t, 8 * a * t ^ 2 < |F ω x|} ⊆
      ⋃ v ∈ N, {ω | a ≤ |F ω v|} := by
    rintro ω ⟨x, hx, hlt⟩
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hno
    have h := hnet (M ω) (hM ω) a ha0 (fun v hv => by
      rw [← hF ω v]
      exact (hno v hv).le) x hx x hx
    rw [← hF ω x] at h
    linarith
  -- Both exponents are at least `ℓ`.
  have hexp1 : exp (-(a ^ 2 / (8 * m * C ^ 2))) ≤ exp (-ℓ) := by
    rw [exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have hexpand : a ^ 2 = C ^ 2 * √(8 * m * ℓ) ^ 2 + C ^ 2 * (16 * √(8 * m * ℓ) * ℓ + 64 * ℓ ^ 2) := by
      rw [ha]
      ring
    rw [hexpand, hs2]
    nlinarith [mul_nonneg (sq_nonneg C) (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hs0) hℓ0)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (sq_nonneg ℓ)))]
  have hexp2 : exp (-(a / (8 * C))) ≤ exp (-ℓ) := by
    rw [exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity), ha]
    nlinarith [mul_nonneg hC.le hs0]
  -- The union bound.
  have hfinal : (L : ℝ) * (2 * (exp (-ℓ) + exp (-ℓ))) = exp (-z) := by
    have h4 : (4 * (L : ℝ)) ≠ 0 := by positivity
    rw [hℓ, neg_add, exp_add, exp_neg (log _), exp_log (by positivity)]
    rw [show (L : ℝ) * (2 * ((4 * (L : ℝ))⁻¹ * exp (-z) + (4 * (L : ℝ))⁻¹ * exp (-z))) =
        (4 * (L : ℝ)) * (4 * (L : ℝ))⁻¹ * exp (-z) by ring, mul_inv_cancel₀ h4, one_mul]
  calc P.real {ω | ∃ x ∈ localL1Ball d t, 8 * a * t ^ 2 < |F ω x|}
      ≤ P.real (⋃ v ∈ N, {ω | a ≤ |F ω v|}) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ v ∈ N, P.real {ω | a ≤ |F ω v|} := measureReal_biUnion_finset_le N _
    _ ≤ N.card • (2 * (exp (-ℓ) + exp (-ℓ))) :=
        sum_le_card_nsmul _ _ _ fun v hv => (htail v (hN1 v hv) a ha0).trans
          (mul_le_mul_of_nonneg_left (add_le_add hexp1 hexp2) zero_le_two)
    _ ≤ (L : ℝ) * (2 * (exp (-ℓ) + exp (-ℓ))) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hNL) (by positivity)
    _ = exp (-z) := hfinal

/-- **The case `C = 1/m`**, for vectorized covariance at most `1/m`. The tail
`P{u ≤ |F v|} ≤ 2 (e^{-m u²/8} + e^{-m u/8})` gives
`P{∃ x ∈ S_t, 8 a t² < |F x|} ≤ e^{-z}` with `a = (√(8mℓ) + 8ℓ)/m`. -/
theorem localized_quadratic_tail_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {t z : ℝ}
    (ht : 0 < t) (hz : 0 ≤ z)
    (F : Ω → V d → ℝ) (M : Ω → V d →L[ℝ] V d) (hM : ∀ ω, IsSelfAdjoint (M ω))
    (hF : ∀ ω x, F ω x = ⟪x, M ω x⟫)
    (htail : ∀ v : V d, ‖v‖ ≤ 1 → ∀ u : ℝ, 0 ≤ u →
      P.real {ω | u ≤ |F ω v|} ≤ 2 * (exp (-(m * u ^ 2 / 8)) + exp (-(m * u / 8))))
    {q L : ℕ} {ℓ a : ℝ} (hq : q = min d (2 * min d ⌈4 / t ^ 2⌉₊))
    (hL : L = 9 ^ q * d.choose q) (hℓ : ℓ = log (4 * L) + z)
    (ha : a = (√(8 * m * ℓ) + 8 * ℓ) / m) :
    P.real {ω | ∃ x ∈ localL1Ball d t, 8 * a * t ^ 2 < |F ω x|} ≤ exp (-z) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine localized_quadratic_tail hd hm ht (one_div_pos.mpr hm0) hz F M hM hF
    (fun v hv u hu => ?_) hq hL hℓ (by rw [ha]; ring)
  have e1 : u ^ 2 / (8 * m * (1 / m) ^ 2) = m * u ^ 2 / 8 := by
    field_simp
  have e2 : u / (8 * (1 / (m : ℝ))) = m * u / 8 := by
    field_simp
  rw [e1, e2]
  exact htail v hv u hu

end GenericChaining
