import SomeBounds.Gaussian.GaussianChevet
import SomeBounds.Vendor.SLT.CoveringNumber

/-!
# Gaussian Gram matrix concentration

Proves the expected operator-norm concentration bound for the sample Gram matrix of a
Gaussian matrix with general column covariance (Vershynin 2018, *High-Dimensional Probability*,
Thm. 4.7.1 / Rem. 4.7.3):

Let `g : Fin p → EuclideanSpace ℝ (Fin n)` have i.i.d. `stdGaussian` columns (`stdGaussMat n p`),
and let `L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)` satisfy
`‖L x‖² ≤ C ‖x‖²` (`0 ≤ C`). Writing `ε(g) = L ∘L colOp g`, there is an explicit universal
constant `C_Gr = 80` such that

`Integrable (fun g ↦ ‖(ε g).adjoint ∘L (ε g) - tr(L^* L) • I_p‖) (stdGaussMat n p)` and
`∫ g, ‖(ε g).adjoint ∘L (ε g) - tr(L^* L) • I_p‖ ∂(stdGaussMat n p) ≤ 80 * C * (√(n * p) + p)`.

The proof uses:
1. Exact 1D `χ²` MGF bound `∫ exp(t(x² - 1)) dN(0,1) ≤ exp(2t²)` for `|t| ≤ 1/4`,
2. Spectral diagonalization of `L^* L` and rotation invariance of `stdGaussMat n p`
   (via `charFun_stdGaussian`), giving the two-sided sub-exponential tail for each fixed `v`,
3. A `1/4`-net of the unit ball `euclideanBall 1 ⊆ ℝ^p` of cardinality `≤ 9^p`
   (`SLT.CoveringNumber`), plus self-adjoint polarization `‖M‖ ≤ 2 sup_{v ∈ 𝒩} |⟪v, M v⟫|`,
4. Layer-cake tail integration (`lintegral_eq_lintegral_meas_le`).
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace GaussianGramConc

open GaussianChevet

/-! ### 1. Exact 1D centered `χ²` MGF and weighted sum tail -/

/-- Exact MGF of `x² - 1` under `N(0, 1)` for `|t| ≤ 1/4`:
`∫ exp(t (x² - 1)) dN(0, 1) ≤ exp(2 t²)`. -/
theorem chi2_mgf_le {t : ℝ} (ht : |t| ≤ 1 / 4) :
    Integrable (fun x : ℝ ↦ Real.exp (t * (x ^ 2 - 1))) (gaussianReal 0 1) ∧
    ∫ x : ℝ, Real.exp (t * (x ^ 2 - 1)) ∂(gaussianReal 0 1) ≤ Real.exp (2 * t ^ 2) := by
  have ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
  have ha_pos : 0 < (1 - 2 * t) / 2 := by linarith
  have h12t_pos : 0 < 1 - 2 * t := by linarith
  have hlaw : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)
  have hprod_eq : ∀ x : ℝ, gaussianPDFReal 0 1 x * Real.exp (t * (x ^ 2 - 1)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t) *
        Real.exp (-((1 - 2 * t) / 2) * x ^ 2) := by
    intro x
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 1; ring_nf
  have hint_vol : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * Real.exp (t * (x ^ 2 - 1))) volume := by
    simp_rw [hprod_eq]
    exact (integrable_exp_neg_mul_sq ha_pos).const_mul _
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * (x ^ 2 - 1))) (gaussianReal 0 1) := by
    rw [hlaw]
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
    have heq : (fun a : ℝ ↦ (gaussianPDF 0 1 * fun a ↦ ‖Real.exp (t * (a ^ 2 - 1))‖ₑ) a) =
        fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x * Real.exp (t * (x ^ 2 - 1))) := by
      funext x
      dsimp only [Pi.mul_apply]
      rw [gaussianPDF, Real.eNorm_eq_ofReal (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    rw [heq]
    exact lt_of_le_of_lt (le_of_eq (ofReal_integral_eq_lintegral_ofReal hint_vol
      (ae_of_all _ fun _ ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (Real.exp_pos _).le)).symm)
      ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hval : ∫ x : ℝ, Real.exp (t * (x ^ 2 - 1)) ∂(gaussianReal 0 1) =
      Real.exp (-t) / Real.sqrt (1 - 2 * t) := by
    rw [hlaw, integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have hsmul : (fun x : ℝ ↦ (gaussianPDF 0 1 x).toReal • Real.exp (t * (x ^ 2 - 1))) =
        fun x ↦ gaussianPDFReal 0 1 x * Real.exp (t * (x ^ 2 - 1)) := by
      funext x; simp [gaussianPDFReal, smul_eq_mul]
    rw [hsmul]
    simp_rw [hprod_eq]
    rw [integral_const_mul, integral_gaussian]
    have hpi : Real.pi / ((1 - 2 * t) / 2) = 2 * Real.pi / (1 - 2 * t) := by
      field_simp [h12t_pos.ne']
    rw [hpi, Real.sqrt_div (by positivity)]
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsqrt_ne]
  rw [hval, div_le_iff₀ (Real.sqrt_pos.mpr h12t_pos)]
  -- Show `exp(-t) ≤ exp(2 t²) * √(1 - 2 t)` by squaring: `1 ≤ (1 - 2 t) * exp(2 t + 4 t²)`.
  set u : ℝ := 2 * t
  have hu_lo : -(1 / 2 : ℝ) ≤ u := by linarith
  have hu_hi : u ≤ 1 / 2 := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hkey : 1 ≤ (1 - u) * Real.exp (u + u ^ 2) := by
    rcases le_total u 0 with hu0 | hu0
    · have hexp : 1 + (u + u ^ 2) ≤ Real.exp (u + u ^ 2) := by
        linarith [Real.add_one_le_exp (u + u ^ 2)]
      have hpoly : 1 ≤ (1 - u) * (1 + (u + u ^ 2)) := by nlinarith [sq_nonneg u]
      nlinarith
    · have hy0 : 0 ≤ u + u ^ 2 := by positivity
      have hexp : 1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2 ≤ Real.exp (u + u ^ 2) := by
        have hsum := Real.sum_le_exp_of_nonneg hy0 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hpoly : 1 ≤ (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) := by
        have hfac : (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) - 1 =
            (1 / 2) * u ^ 2 * (1 - u - u ^ 2 - u ^ 3) := by ring
        have hrem : 0 ≤ 1 - u - u ^ 2 - u ^ 3 := by nlinarith [sq_nonneg u]
        nlinarith [sq_nonneg u]
      nlinarith
  have hsq : Real.exp (-t) ^ 2 ≤ (Real.exp (2 * t ^ 2) * Real.sqrt (1 - 2 * t)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h12t_pos.le, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hexp_eq : Real.exp (2 * (2 * t ^ 2)) * (1 - 2 * t) =
        Real.exp (-2 * t) * ((1 - u) * Real.exp (u + u ^ 2)) := by
      have hmul : Real.exp (-2 * t) * Real.exp (u + u ^ 2) = Real.exp (2 * (2 * t ^ 2)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
      rw [← hmul]; dsimp only [u]; ring
    have hneg_eq : (2 : ℕ) * (-t) = -2 * t := by ring
    rw [show ((2 : ℕ) : ℝ) * (-t) = -2 * t by push_cast; ring,
      show ((2 : ℕ) : ℝ) * (2 * t ^ 2) = 2 * (2 * t ^ 2) by push_cast; ring, hexp_eq]
    nlinarith [Real.exp_pos (-2 * t)]
  have hnn_l : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hnn_r : 0 ≤ Real.exp (2 * t ^ 2) * Real.sqrt (1 - 2 * t) := by positivity
  nlinarith [sq_nonneg (Real.exp (-t) - Real.exp (2 * t ^ 2) * Real.sqrt (1 - 2 * t))]

/-- Two-sided sub-exponential tail bound for a weighted centered `χ²` sum
`S(x) = ∑_i lam_i (x_i² - 1)` with `0 ≤ lam_i ≤ C` under `gaussPi n`. -/
theorem weighted_chi2_tail {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 0 < C)
    (lam : Fin n → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) (hlamC : ∀ i, lam i ≤ C)
    {u : ℝ} (hu : 0 ≤ u) :
    (gaussPi n).real {x : Fin n → ℝ | u ≤ |∑ i : Fin n, lam i * (x i ^ 2 - 1)|} ≤
      2 * (Real.exp (-(u ^ 2 / (8 * (n : ℝ) * C ^ 2))) + Real.exp (-(u / (8 * C)))) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmgf : ∀ t : ℝ, |t| ≤ 1 / (4 * C) →
      Integrable (fun x : Fin n → ℝ ↦ Real.exp (t * ∑ i : Fin n, lam i * (x i ^ 2 - 1))) (gaussPi n) ∧
      ∫ x : Fin n → ℝ, Real.exp (t * ∑ i : Fin n, lam i * (x i ^ 2 - 1)) ∂(gaussPi n) ≤
        Real.exp (2 * (n : ℝ) * C ^ 2 * t ^ 2) := by
    intro t ht
    have htl : ∀ i : Fin n, |t * lam i| ≤ 1 / 4 := fun i ↦ by
      rw [abs_mul, abs_of_nonneg (hlam0 i)]
      calc |t| * lam i ≤ (1 / (4 * C)) * C := mul_le_mul ht (hlamC i) (hlam0 i) (by positivity)
        _ = 1 / 4 := by field_simp [hC.ne']
    have hprod_eq : (fun x : Fin n → ℝ ↦ Real.exp (t * ∑ i : Fin n, lam i * (x i ^ 2 - 1))) =
        fun x ↦ ∏ i : Fin n, Real.exp ((t * lam i) * (x i ^ 2 - 1)) := by
      funext x
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ by ring_nf
    rw [hprod_eq]
    have hint : Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp ((t * lam i) * (x i ^ 2 - 1)))
        (gaussPi n) :=
      Integrable.fintype_prod (f := fun i y ↦ Real.exp ((t * lam i) * (y ^ 2 - 1)))
        fun i ↦ (chi2_mgf_le (htl i)).1
    refine ⟨hint, ?_⟩
    unfold gaussPi
    rw [integral_fintype_prod_eq_prod
      (f := fun (i : Fin n) (y : ℝ) ↦ Real.exp ((t * lam i) * (y ^ 2 - 1)))]
    have hle_prod : ∏ i : Fin n, ∫ y : ℝ, Real.exp ((t * lam i) * (y ^ 2 - 1)) ∂(gaussianReal 0 1) ≤
        ∏ i : Fin n, Real.exp (2 * (t * lam i) ^ 2) := by
      have hgen : ∀ s : Finset (Fin n),
          ∏ i ∈ s, ∫ y : ℝ, Real.exp ((t * lam i) * (y ^ 2 - 1)) ∂(gaussianReal 0 1) ≤
          ∏ i ∈ s, Real.exp (2 * (t * lam i) ^ 2) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (chi2_mgf_le (htl a)).2 ih
            (Finset.prod_nonneg fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            (Real.exp_pos _).le
      exact hgen Finset.univ
    rw [← Real.exp_sum] at hle_prod
    refine hle_prod.trans (Real.exp_le_exp.mpr ?_)
    have hsum_le : ∑ i : Fin n, 2 * (t * lam i) ^ 2 ≤ ∑ _i : Fin n, 2 * C ^ 2 * t ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : lam i ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (hlam0 i) (hlamC i) 2
      nlinarith [sq_nonneg t]
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
      mul_left_comm, mul_comm] using hsum_le
  -- One-sided Chernoff bound for both `+S` and `-S`.
  have honeside : ∀ sgn : ℝ, |sgn| = 1 →
      (gaussPi n).real {x : Fin n → ℝ | u ≤ sgn * ∑ i : Fin n, lam i * (x i ^ 2 - 1)} ≤
        Real.exp (-(u ^ 2 / (8 * (n : ℝ) * C ^ 2))) + Real.exp (-(u / (8 * C))) := by
    intro sgn hsgn
    set t0 : ℝ := min (u / (4 * (n : ℝ) * C ^ 2)) (1 / (4 * C))
    have ht0_nn : 0 ≤ t0 := le_min (by positivity) (by positivity)
    have ht0_le : |sgn * t0| ≤ 1 / (4 * C) := by
      rw [abs_mul, hsgn, one_mul, abs_of_nonneg ht0_nn]
      exact min_le_right _ _
    have ⟨hint, hbound⟩ := hmgf (sgn * t0) ht0_le
    have hmarkov : Real.exp (t0 * u) *
        (gaussPi n).real {x : Fin n → ℝ | u ≤ sgn * ∑ i : Fin n, lam i * (x i ^ 2 - 1)} ≤
        ∫ x : Fin n → ℝ, Real.exp ((sgn * t0) * ∑ i : Fin n, lam i * (x i ^ 2 - 1)) ∂(gaussPi n) := by
      have hsub : {x : Fin n → ℝ | u ≤ sgn * ∑ i : Fin n, lam i * (x i ^ 2 - 1)} ⊆
          {x : Fin n → ℝ | Real.exp (t0 * u) ≤
            Real.exp ((sgn * t0) * ∑ i : Fin n, lam i * (x i ^ 2 - 1))} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        apply Real.exp_le_exp.mpr
        rw [mul_comm sgn t0, mul_assoc]
        exact mul_le_mul_of_nonneg_left hx ht0_nn
      have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        hint (Real.exp (t0 * u))
      have h2 := measureReal_mono (μ := gaussPi n) hsub (measure_ne_top _ _)
      have h3 : Real.exp (t0 * u) *
          (gaussPi n).real {x : Fin n → ℝ | u ≤ sgn * ∑ i : Fin n, lam i * (x i ^ 2 - 1)} ≤
          Real.exp (t0 * u) *
            (gaussPi n).real {x : Fin n → ℝ | Real.exp (t0 * u) ≤
              Real.exp ((sgn * t0) * ∑ i : Fin n, lam i * (x i ^ 2 - 1))} :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      exact h3.trans h1
    have hprob_le : (gaussPi n).real {x : Fin n → ℝ | u ≤ sgn * ∑ i : Fin n, lam i * (x i ^ 2 - 1)} ≤
        Real.exp (-(t0 * u - 2 * (n : ℝ) * C ^ 2 * t0 ^ 2)) := by
      have htsq : (sgn * t0) ^ 2 = t0 ^ 2 := by
        rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
      rw [htsq] at hbound
      have hdiv := (le_div_iff₀' (Real.exp_pos (t0 * u))).mpr (hmarkov.trans hbound)
      rw [← Real.exp_sub] at hdiv
      simpa [sub_eq_add_neg, neg_sub] using hdiv
    -- Evaluate `t0 * u - 2 n C² t0²` in the two regimes of `min`.
    rcases le_total (u / (4 * (n : ℝ) * C ^ 2)) (1 / (4 * C)) with hcase | hcase
    · have ht0_eq : t0 = u / (4 * (n : ℝ) * C ^ 2) := min_eq_left hcase
      have halg : t0 * u - 2 * (n : ℝ) * C ^ 2 * t0 ^ 2 = u ^ 2 / (8 * (n : ℝ) * C ^ 2) := by
        rw [ht0_eq]; field_simp [hnR.ne', hC.ne']; ring
      rw [halg] at hprob_le
      linarith [Real.exp_pos (-(u / (8 * C)))]
    · have ht0_eq : t0 = 1 / (4 * C) := min_eq_right hcase
      have hu_ge : (n : ℝ) * C ≤ u := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcase
        nlinarith
      have halg : u / (8 * C) ≤ t0 * u - 2 * (n : ℝ) * C ^ 2 * t0 ^ 2 := by
        rw [ht0_eq]
        have h1 : 1 / (4 * C) * u - 2 * (n : ℝ) * C ^ 2 * (1 / (4 * C)) ^ 2 =
            (2 * u - (n : ℝ) * C) / (8 * C) := by field_simp [hC.ne']; ring
        rw [h1, div_le_div_iff_of_pos_right (by positivity)]
        linarith
      have h2 := hprob_le.trans (Real.exp_le_exp.mpr (neg_le_neg halg))
      linarith [Real.exp_pos (-(u ^ 2 / (8 * (n : ℝ) * C ^ 2)))]
  have hsub : {x : Fin n → ℝ | u ≤ |∑ i : Fin n, lam i * (x i ^ 2 - 1)|} ⊆
      {x : Fin n → ℝ | u ≤ (1 : ℝ) * ∑ i : Fin n, lam i * (x i ^ 2 - 1)} ∪
      {x : Fin n → ℝ | u ≤ (-1 : ℝ) * ∑ i : Fin n, lam i * (x i ^ 2 - 1)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union, one_mul, neg_one_mul] at hx ⊢
    rcases le_abs.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hU := (measureReal_mono (μ := gaussPi n) hsub (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have hpos := honeside 1 (by norm_num)
  have hneg := honeside (-1) (by norm_num)
  linarith

/-! ### 2. Rotation invariance of `stdGaussMat n p` and per-direction tail -/

/-- For any fixed `v : V p`, the column linear combination `g ↦ ∑_j v_j g_j` pushes
`stdGaussMat n p` forward to `(stdGaussian (V n)).map (‖v‖ • ·)`. -/
theorem map_sum_smul_stdGaussMat {n p : ℕ} (v : V p) :
    (stdGaussMat n p).map (fun g : Fin p → V n ↦ ∑ j : Fin p, v j • g j) =
      (stdGaussian (V n)).map (fun z : V n ↦ ‖v‖ • z) := by
  have hm1 : Measurable (fun g : Fin p → V n ↦ ∑ j : Fin p, v j • g j) :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).const_smul (v j)
  have hm2 : Measurable (fun z : V n ↦ ‖v‖ • z) := measurable_id.const_smul ‖v‖
  refine Measure.ext_of_charFun ?_
  ext t
  -- Evaluate LHS by factoring the exponential over `Fin p`.
  have hLHS : charFun ((stdGaussMat n p).map (fun g ↦ ∑ j : Fin p, v j • g j)) t =
      Complex.exp (-((‖v‖ ^ 2 * ‖t‖ ^ 2 : ℝ) / 2)) := by
    rw [charFun_apply, integral_map hm1.aemeasurable (by fun_prop)]
    have hprod : (fun g : Fin p → V n ↦
        Complex.exp ((⟪∑ j : Fin p, v j • g j, t⟫ : ℝ) * Complex.I)) =
        fun g ↦ ∏ j : Fin p, Complex.exp ((⟪g j, v j • t⟫ : ℝ) * Complex.I) := by
      funext g
      rw [sum_inner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
    rw [hprod]
    unfold stdGaussMat
    rw [integral_fintype_prod_eq_prod
      (f := fun (j : Fin p) (x : V n) ↦ Complex.exp ((⟪x, v j • t⟫ : ℝ) * Complex.I))]
    have hterm : ∀ j : Fin p,
        (∫ x : V n, Complex.exp ((⟪x, v j • t⟫ : ℝ) * Complex.I) ∂(stdGaussian (V n))) =
        Complex.exp (-((v j ^ 2 * ‖t‖ ^ 2 : ℝ) / 2)) := fun j ↦ by
      have hc := charFun_stdGaussian (E := V n) (v j • t)
      rw [charFun_apply] at hc
      rw [hc, norm_smul, Real.norm_eq_abs]
      push_cast; rw [mul_pow, ← Complex.ofReal_pow, sq_abs]; simp [neg_div]
    simp_rw [hterm, ← Complex.exp_sum]
    congr 1
    have hsum : ∑ j : Fin p, -((v j ^ 2 * ‖t‖ ^ 2 : ℝ) / 2 : ℂ) =
        -((‖v‖ ^ 2 * ‖t‖ ^ 2 : ℝ) / 2 : ℂ) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_sum, ← Finset.sum_mul]
      have hv_sq : ∑ j : Fin p, v j ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [hv_sq]
    exact hsum
  have hRHS : charFun ((stdGaussian (V n)).map (fun z : V n ↦ ‖v‖ • z)) t =
      Complex.exp (-((‖v‖ ^ 2 * ‖t‖ ^ 2 : ℝ) / 2)) := by
    rw [charFun_apply, integral_map hm2.aemeasurable (by fun_prop)]
    have heq : (fun z : V n ↦ Complex.exp ((⟪‖v‖ • z, t⟫ : ℝ) * Complex.I)) =
        fun z ↦ Complex.exp ((⟪z, ‖v‖ • t⟫ : ℝ) * Complex.I) := by
      funext z; rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
    rw [heq]
    have hc := charFun_stdGaussian (E := V n) (‖v‖ • t)
    rw [charFun_apply] at hc
    rw [hc, norm_smul, Real.norm_eq_abs]
    push_cast; rw [mul_pow, ← Complex.ofReal_pow, sq_abs]; simp [neg_div]
  rw [hLHS, hRHS]

/-- Per-direction sub-exponential tail of `|‖L (colOp g v)‖² - ‖v‖² tr(L^* L)|` for any
fixed `v : V p` with `‖v‖ ≤ 1`. -/
theorem quad_dir_tail {n p : ℕ} (hn : 0 < n) (L : V n →L[ℝ] V n) {C : ℝ} (hC : 0 < C)
    (hL : ∀ x : V n, ‖L x‖ ^ 2 ≤ C * ‖x‖ ^ 2)
    (v : V p) (hv : ‖v‖ ≤ 1) {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussMat n p).real {g : Fin p → V n |
        u ≤ |‖L (colOp g v)‖ ^ 2 - ‖v‖ ^ 2 * LinearMap.trace ℝ (V n) (L.adjoint ∘L L).toLinearMap|} ≤
      2 * (Real.exp (-(u ^ 2 / (8 * (n : ℝ) * C ^ 2))) + Real.exp (-(u / (8 * C)))) := by
  -- Spectral diagonalization of `T = L^* L`.
  set T : V n →ₗ[ℝ] V n := (L.adjoint ∘L L).toLinearMap
  have hT_symm : T.IsSymmetric := fun x y ↦ by
    simp only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hdim : Module.finrank ℝ (V n) = n := finrank_euclideanSpace_fin
  let b : OrthonormalBasis (Fin n) ℝ (V n) := hT_symm.eigenvectorBasis hdim
  let lam : Fin n → ℝ := hT_symm.eigenvalues hdim
  have hlam_eq : ∀ i : Fin n, lam i = ‖L (b i)‖ ^ 2 := fun i ↦ by
    have h1 : ⟪b i, T (b i)⟫ = lam i := by
      rw [hT_symm.apply_eigenvectorBasis hdim i, inner_smul_right,
        real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      rfl
    have h2 : ⟪b i, T (b i)⟫ = ‖L (b i)‖ ^ 2 := by
      simp only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    linarith
  have hlam0 : ∀ i : Fin n, 0 ≤ lam i := fun i ↦ by rw [hlam_eq i]; exact sq_nonneg _
  have hlamC : ∀ i : Fin n, lam i ≤ C := fun i ↦ by
    rw [hlam_eq i]
    have h1 := hL (b i)
    rw [b.orthonormal.1 i, one_pow, mul_one] at h1
    exact h1
  have htr : LinearMap.trace ℝ (V n) T = ∑ i : Fin n, lam i := by
    rw [LinearMap.trace_eq_sum_inner T b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hT_symm.apply_eigenvectorBasis hdim i, inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    rfl
  -- Push forward `stdGaussMat n p` to `gaussPi n` via `v` and eigenbasis `b`.
  let φ : V n → ℝ := fun z ↦ |‖L z‖ ^ 2 - ‖v‖ ^ 2 * LinearMap.trace ℝ (V n) T|
  have hφ_meas : Measurable φ := by
    refine Continuous.measurable ?_
    exact continuous_abs.comp (((L.continuous.norm.pow 2)).sub continuous_const)
  have hcol_eq : (fun g : Fin p → V n ↦
      |‖L (colOp g v)‖ ^ 2 - ‖v‖ ^ 2 * LinearMap.trace ℝ (V n) T|) =
      φ ∘ (fun g ↦ ∑ j : Fin p, v j • g j) := by
    funext g; simp [φ, colOp_apply]
  have hS_eq : {g : Fin p → V n | u ≤ |‖L (colOp g v)‖ ^ 2 - ‖v‖ ^ 2 * LinearMap.trace ℝ (V n) T|} =
      (fun g ↦ ∑ j : Fin p, v j • g j) ⁻¹' {z : V n | u ≤ φ z} := by
    ext g; simp [φ, colOp_apply]
  have hm_sum : Measurable (fun g : Fin p → V n ↦ ∑ j : Fin p, v j • g j) :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).const_smul (v j)
  have hm_set : MeasurableSet {z : V n | u ≤ φ z} := measurableSet_le measurable_const hφ_meas
  have hprob1 : (stdGaussMat n p).real
        {g : Fin p → V n | u ≤ |‖L (colOp g v)‖ ^ 2 - ‖v‖ ^ 2 * LinearMap.trace ℝ (V n) T|} =
      (stdGaussian (V n)).real {z : V n | u ≤ φ (‖v‖ • z)} := by
    have hm_smul : Measurable (fun z : V n ↦ ‖v‖ • z) := measurable_id.const_smul ‖v‖
    simp only [Measure.real]
    rw [hS_eq, ← Measure.map_apply hm_sum hm_set, map_sum_smul_stdGaussMat v,
      Measure.map_apply hm_smul hm_set]
    rfl
  rw [hprob1]
  have hprob2 : (stdGaussian (V n)).real {z : V n | u ≤ φ (‖v‖ • z)} =
      (gaussPi n).real {x : Fin n → ℝ |
        u ≤ ‖v‖ ^ 2 * |∑ i : Fin n, lam i * (x i ^ 2 - 1)|} := by
    have hdiag : ∀ x : Fin n → ℝ,
        φ (‖v‖ • ∑ i : Fin n, x i • b i) = ‖v‖ ^ 2 * |∑ i : Fin n, lam i * (x i ^ 2 - 1)| := by
      intro x
      set w : V n := ∑ i : Fin n, x i • b i
      have hLw : ‖L w‖ ^ 2 = ∑ i : Fin n, lam i * x i ^ 2 := by
        have h1 : ‖L w‖ ^ 2 = ⟪w, T w⟫ := by
          simp only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
        rw [h1]
        have hTw : T w = ∑ i : Fin n, (x i * lam i) • b i := by
          simp only [w, map_sum, map_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show T (b i) = lam i • b i from hT_symm.apply_eigenvectorBasis hdim i, smul_smul]
        rw [hTw]
        simp only [w, b.orthonormal.inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by simp only [conj_trivial]; ring
      have hnorm : ‖L (‖v‖ • w)‖ ^ 2 = ‖v‖ ^ 2 * ‖L w‖ ^ 2 := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [φ, hnorm, hLw, htr]
      have hfac : ‖v‖ ^ 2 * (∑ i : Fin n, lam i * x i ^ 2) - ‖v‖ ^ 2 * (∑ i : Fin n, lam i) =
          ‖v‖ ^ 2 * ∑ i : Fin n, lam i * (x i ^ 2 - 1) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hm_b : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i • b i) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul measurable_const
    have hm_s2 : MeasurableSet {z : V n | u ≤ φ (‖v‖ • z)} :=
      measurableSet_le measurable_const (hφ_meas.comp (measurable_id.const_smul ‖v‖))
    simp only [Measure.real]
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_apply hm_b hm_s2]
    congr 2; ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hdiag x]
  rw [hprob2]
  have hv_sq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hsub : {x : Fin n → ℝ | u ≤ ‖v‖ ^ 2 * |∑ i : Fin n, lam i * (x i ^ 2 - 1)|} ⊆
      {x : Fin n → ℝ | u ≤ |∑ i : Fin n, lam i * (x i ^ 2 - 1)|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    nlinarith [abs_nonneg (∑ i : Fin n, lam i * (x i ^ 2 - 1))]
  exact (measureReal_mono (μ := gaussPi n) hsub (measure_ne_top _ _)).trans
    (weighted_chi2_tail hn hC lam hlam0 hlamC hu)

/-! ### 3. Self-adjoint `1/4`-net operator norm bound -/

/-- For a self-adjoint operator `M` on `V p` and any `1/4`-net `N_net ⊆ euclideanBall 1`,
`‖M‖ ≤ 2 * sup_{v ∈ N_net} |⟪v, M v⟫|`. -/
theorem opNorm_le_two_mul_net_sup {p : ℕ} (M : V p →L[ℝ] V p)
    (hMsymm : ∀ x y : V p, ⟪x, M y⟫ = ⟪M x, y⟫)
    (N_net : Finset (V p)) (hN_ball : ∀ v ∈ N_net, ‖v‖ ≤ 1)
    (hN_cover : ∀ x : V p, ‖x‖ ≤ 1 → ∃ v ∈ N_net, ‖x - v‖ ≤ 1 / 4)
    {t : ℝ} (ht : 0 ≤ t) (hbound : ∀ v ∈ N_net, |⟪v, M v⟫| ≤ t) :
    ‖M‖ ≤ 2 * t := by
  -- Step 1: Bound `|⟪x, M x⟫| ≤ t + (1 / 2) * ‖M‖` for every `‖x‖ ≤ 1`.
  have hdiag : ∀ x : V p, ‖x‖ ≤ 1 → |⟪x, M x⟫| ≤ t + (1 / 2) * ‖M‖ := by
    intro x hx
    obtain ⟨v, hvN, hxv⟩ := hN_cover x hx
    have hsplit : ⟪x, M x⟫ - ⟪v, M v⟫ = ⟪x - v, M x⟫ + ⟪v, M (x - v)⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right, hMsymm v x]; ring
    have h1 : |⟪x - v, M x⟫| ≤ (1 / 4) * ‖M‖ := by
      calc |⟪x - v, M x⟫| ≤ ‖x - v‖ * ‖M x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x - v‖ * (‖M‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm M _) (norm_nonneg _)
        _ ≤ (1 / 4) * (‖M‖ * 1) :=
            mul_le_mul hxv (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) (by positivity) (by norm_num)
        _ = (1 / 4) * ‖M‖ := by ring
    have h2 : |⟪v, M (x - v)⟫| ≤ (1 / 4) * ‖M‖ := by
      calc |⟪v, M (x - v)⟫| ≤ ‖v‖ * ‖M (x - v)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖M‖ * ‖x - v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm M _) (norm_nonneg _)
        _ ≤ 1 * (‖M‖ * (1 / 4)) :=
            mul_le_mul (hN_ball v hvN) (mul_le_mul_of_nonneg_left hxv (norm_nonneg _))
              (by positivity) zero_le_one
        _ = (1 / 4) * ‖M‖ := by ring
    have hv_bd := hbound v hvN
    have hdiff : |⟪x, M x⟫ - ⟪v, M v⟫| ≤ (1 / 2) * ‖M‖ := by
      rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)
    have htri := abs_sub_abs_le_abs_sub ⟪x, M x⟫ ⟪v, M v⟫
    linarith
  -- Step 2: By polarization, `‖M‖ ≤ S := t + (1 / 2) * ‖M‖`, hence `‖M‖ ≤ 2 * t`.
  set S : ℝ := t + (1 / 2) * ‖M‖
  have hS_nn : 0 ≤ S := by positivity
  have hquad : ∀ z : V p, |⟪z, M z⟫| ≤ S * ‖z‖ ^ 2 := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set u : V p := ‖z‖⁻¹ • z
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos), inv_mul_cancel₀ hz_pos.ne']
    have h1 := hdiag u hu
    have hscale : ⟪u, M u⟫ = (‖z‖ ^ 2)⁻¹ * ⟪z, M z⟫ := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      field_simp [hz_pos.ne']
    rw [hscale, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hz_pos 2)), inv_mul_eq_div,
      div_le_iff₀ (pow_pos hz_pos 2)] at h1
    linarith
  have hM_le_S : ‖M‖ ≤ S := by
    refine ContinuousLinearMap.opNorm_le_bound M hS_nn fun y ↦ ?_
    by_cases hy : y = 0
    · subst hy; simp
    by_cases hMy : M y = 0
    · rw [hMy, norm_zero]; positivity
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hMy_pos : 0 < ‖M y‖ := norm_pos_iff.mpr hMy
    set x : V p := (‖y‖ / ‖M y‖) • M y
    have hx_norm : ‖x‖ = ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hy_pos hMy_pos),
        div_mul_cancel₀ _ hMy_pos.ne']
    have hpol : 4 * ⟪x, M y⟫ = ⟪x + y, M (x + y)⟫ - ⟪x - y, M (x - y)⟫ := by
      rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right, hMsymm y x, real_inner_comm (M y) x]
      ring
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hxy_le : 4 * ⟪x, M y⟫ ≤ 4 * S * ‖y‖ ^ 2 := by
      have ha := (abs_le.mp (hquad (x + y))).2
      have hb := (abs_le.mp (hquad (x - y))).1
      have h4 : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 * ‖y‖ ^ 2 := by rw [hpar, hx_norm]; ring
      rw [hpol]
      nlinarith [hS_nn]
    have hxy_eq : ⟪x, M y⟫ = ‖y‖ * ‖M y‖ := by
      simp only [x, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [hMy_pos.ne']
    rw [hxy_eq] at hxy_le
    nlinarith
  dsimp only [S] at hM_le_S
  linarith

/-! ### 4. Tail integration helper -/

/-- Exact exponential tail integral `∫⁻ s in Ioi 0, ENNReal.ofReal (exp (-a * s)) = ENNReal.ofReal (1 / a)`
for `a > 0`. -/
theorem lintegral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * s)) = ENNReal.ofReal (1 / a) := by
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-a * s)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  congr 1
  rw [integral_exp_mul_Ioi (by linarith : -a < 0) 0]
  simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg]

/-- Sub-exponential tail integration helper: splits `Ioi 0` at `2 * u0` and integrates the
Gaussian + exponential tails cleanly with zero `let`-unfolding overhead. -/
private theorem lintegral_subexp_tail_le {n p : ℕ} {C u0 : ℝ}
    (hn : 0 < (n : ℝ)) (hC : 0 < C) (hu0_pos : 0 < u0)
    (hu0_sq : (p : ℝ) * Real.log 9 * (8 * (n : ℝ) * C ^ 2) ≤ u0 ^ 2)
    (hu0_lin : 8 * C * (p : ℝ) * Real.log 9 ≤ u0)
    {f : ℝ → ENNReal}
    (hf1 : ∀ t ∈ Set.Ioc (0 : ℝ) (2 * u0), f t ≤ 1)
    (hf2 : ∀ t : ℝ, 0 < t → f t ≤ ENNReal.ofReal (2 * (9 : ℝ) ^ p *
      (Real.exp (-((t / 2) ^ 2 / (8 * (n : ℝ) * C ^ 2))) +
       Real.exp (-((t / 2) / (8 * C)))))) :
    ∫⁻ t in Set.Ioi (0 : ℝ), f t ≤
      ENNReal.ofReal (2 * u0 + 2 * (8 * (n : ℝ) * C ^ 2 / u0 + 16 * C)) := by
  have hIoi_split : Set.Ioi (0 : ℝ) = Set.Ioc 0 (2 * u0) ∪ Set.Ioi (2 * u0) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 2 * u0)).symm
  rw [hIoi_split, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  have hPartA : ∫⁻ t in Set.Ioc (0 : ℝ) (2 * u0), f t ≤ ENNReal.ofReal (2 * u0) := by
    calc ∫⁻ t in Set.Ioc (0 : ℝ) (2 * u0), f t
        ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) (2 * u0), (1 : ENNReal) :=
          setLIntegral_mono' measurableSet_Ioc hf1
      _ = volume (Set.Ioc (0 : ℝ) (2 * u0)) := by simp
      _ = ENNReal.ofReal (2 * u0) := by rw [Real.volume_Ioc, sub_zero]
  have hPartB : ∫⁻ t in Set.Ioi (2 * u0), f t ≤
      ENNReal.ofReal (2 * (8 * (n : ℝ) * C ^ 2 / u0 + 16 * C)) := by
    have hshift : ∫⁻ t in Set.Ioi (2 * u0), f t = ∫⁻ s in Set.Ioi (0 : ℝ), f (2 * u0 + s) := by
      have := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
        (fun t : ℝ ↦ (Set.Ioi (2 * u0)).indicator f t) (2 * u0)
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi, ← this]
      congr 1; funext s
      by_cases hs : 0 < s
      · have h2 : 2 * u0 < 2 * u0 + s := by linarith
        simp [Set.indicator_of_mem, Set.mem_Ioi, hs, h2]
      · have h2 : ¬ (2 * u0 < 2 * u0 + s) := by linarith
        simp [Set.indicator_of_notMem, Set.mem_Ioi, hs, h2]
    rw [hshift]
    set a1 : ℝ := u0 / (8 * (n : ℝ) * C ^ 2)
    set a2 : ℝ := 1 / (16 * C)
    have ha1 : 0 < a1 := by positivity
    have ha2 : 0 < a2 := by positivity
    have h9p : (9 : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log 9) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (9 : ℝ) ^ p), Real.log_pow]
    have hpw : ∀ s ∈ Set.Ioi (0 : ℝ),
        f (2 * u0 + s) ≤
        ENNReal.ofReal (2 * Real.exp (-a1 * s)) + ENNReal.ofReal (2 * Real.exp (-a2 * s)) := by
      intro s hs
      simp only [Set.mem_Ioi] at hs
      have h1 := hf2 (2 * u0 + s) (by linarith)
      have hsub_eq : (2 * u0 + s) / 2 = u0 + s / 2 := by ring
      have hquad_exp : (9 : ℝ) ^ p * Real.exp (-(((2 * u0 + s) / 2) ^ 2 / (8 * (n : ℝ) * C ^ 2))) ≤
          Real.exp (-a1 * s) := by
        rw [h9p, ← Real.exp_add, hsub_eq]
        apply Real.exp_le_exp.mpr
        have hden : 0 < 8 * (n : ℝ) * C ^ 2 := by positivity
        have hnum : (p : ℝ) * Real.log 9 * (8 * (n : ℝ) * C ^ 2) + u0 * s ≤ (u0 + s / 2) ^ 2 := by
          nlinarith [sq_nonneg s]
        have hdiv := (div_le_div_iff_of_pos_right hden).mpr hnum
        have hlhs : ((p : ℝ) * Real.log 9 * (8 * (n : ℝ) * C ^ 2) + u0 * s) / (8 * (n : ℝ) * C ^ 2) =
            (p : ℝ) * Real.log 9 + a1 * s := by dsimp only [a1]; field_simp [hden.ne']
        rw [hlhs] at hdiv
        linarith
      have hlin_exp : (9 : ℝ) ^ p * Real.exp (-(((2 * u0 + s) / 2) / (8 * C))) ≤
          Real.exp (-a2 * s) := by
        rw [h9p, ← Real.exp_add, hsub_eq]
        apply Real.exp_le_exp.mpr
        have hden : 0 < 8 * C := by positivity
        have hu0_l : (p : ℝ) * Real.log 9 ≤ u0 / (8 * C) := by
          rw [le_div_iff₀ hden]; linarith
        have halg : (u0 + s / 2) / (8 * C) = u0 / (8 * C) + a2 * s := by
          dsimp only [a2]; field_simp [hC.ne']; ring
        linarith
      refine h1.trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hm1 : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-a1 * s))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    have hm2 : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-a2 * s))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    calc ∫⁻ s in Set.Ioi (0 : ℝ), f (2 * u0 + s)
        ≤ ∫⁻ s in Set.Ioi (0 : ℝ),
            (ENNReal.ofReal (2 * Real.exp (-a1 * s)) + ENNReal.ofReal (2 * Real.exp (-a2 * s))) :=
          setLIntegral_mono' measurableSet_Ioi hpw
      _ = (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-a1 * s))) +
          (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-a2 * s))) :=
          lintegral_add_left (ENNReal.measurable_ofReal.comp (measurable_const.mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))) _
      _ = ENNReal.ofReal 2 * (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a1 * s))) +
          ENNReal.ofReal 2 * (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a2 * s))) := by
          congr 1
          · rw [← lintegral_const_mul _ hm1]; congr 1; funext s; rw [ENNReal.ofReal_mul (by norm_num)]
          · rw [← lintegral_const_mul _ hm2]; congr 1; funext s; rw [ENNReal.ofReal_mul (by norm_num)]
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (1 / a1) +
          ENNReal.ofReal 2 * ENNReal.ofReal (1 / a2) := by
          rw [lintegral_exp_neg_mul_Ioi ha1, lintegral_exp_neg_mul_Ioi ha2]
      _ = ENNReal.ofReal (2 * (8 * (n : ℝ) * C ^ 2 / u0 + 16 * C)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [a1, a2]; field_simp [hu0_pos.ne', hC.ne']
  calc (∫⁻ t in Set.Ioc (0 : ℝ) (2 * u0), f t) + (∫⁻ t in Set.Ioi (2 * u0), f t)
      ≤ ENNReal.ofReal (2 * u0) + ENNReal.ofReal (2 * (8 * (n : ℝ) * C ^ 2 / u0 + 16 * C)) :=
        add_le_add hPartA hPartB
    _ = ENNReal.ofReal (2 * u0 + 2 * (8 * (n : ℝ) * C ^ 2 / u0 + 16 * C)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-! ### 5. Main Gaussian Gram concentration theorem -/

/-- **Gaussian Gram matrix concentration**
(Vershynin 2018, *High-Dimensional Probability*, Thm. 4.7.1 / Rem. 4.7.3), with explicit
universal constant `80`.

Let `g : Fin p → ℝ^n` have i.i.d. `stdGaussian (ℝ^n)` columns (`stdGaussMat n p`),
and let `L : ℝ^n →L[ℝ] ℝ^n` satisfy `‖L x‖² ≤ C ‖x‖²` (`0 ≤ C`). Writing
`ε(g) = L ∘L colOp g`, we have:
`Integrable (fun g ↦ ‖(ε g).adjoint ∘L (ε g) - tr(L^* L) • I_p‖) (stdGaussMat n p)` and
`∫ g, ‖(ε g).adjoint ∘L (ε g) - tr(L^* L) • I_p‖ ∂(stdGaussMat n p) ≤ 80 * C * (√(n * p) + p)`. -/
theorem expected_opNorm_gram_sub_trace_le {n p : ℕ} (L : V n →L[ℝ] V n) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ x : V n, ‖L x‖ ^ 2 ≤ C * ‖x‖ ^ 2) :
    let trLL : ℝ := LinearMap.trace ℝ (V n) (L.adjoint ∘L L).toLinearMap
    Integrable (fun g : Fin p → V n ↦
        ‖(L ∘L colOp g).adjoint ∘L (L ∘L colOp g) - trLL • ContinuousLinearMap.id ℝ (V p)‖)
      (stdGaussMat n p) ∧
    ∫ g : Fin p → V n,
        ‖(L ∘L colOp g).adjoint ∘L (L ∘L colOp g) - trLL • ContinuousLinearMap.id ℝ (V p)‖
        ∂(stdGaussMat n p) ≤
      80 * C * (Real.sqrt ((n : ℝ) * p) + p) := by
  intro trLL
  let M : (Fin p → V n) → (V p →L[ℝ] V p) := fun g ↦
    (L ∘L colOp g).adjoint ∘L (L ∘L colOp g) - trLL • ContinuousLinearMap.id ℝ (V p)
  -- Degenerate cases: `p = 0`, `n = 0`, or `C = 0`.
  by_cases hp : p = 0
  · subst hp
    have h0 : ∀ g : Fin 0 → V n, ‖M g‖ = 0 := fun g ↦ by
      rw [norm_eq_zero]; ext v; simp [Subsingleton.elim v 0]
    simp_rw [show (fun g : Fin 0 → V n ↦
        ‖(L ∘L colOp g).adjoint ∘L (L ∘L colOp g) - trLL • ContinuousLinearMap.id ℝ (V 0)‖) =
        fun _ ↦ (0 : ℝ) from funext h0]
    exact ⟨integrable_const 0, by rw [integral_zero]; positivity⟩
  by_cases hn : n = 0
  · subst hn
    have hL0 : L = 0 := by apply ContinuousLinearMap.ext; intro x; exact Subsingleton.elim _ _
    have htr0 : trLL = 0 := by
      simp [trLL, hL0]
    have h0 : ∀ g : Fin p → V 0, ‖M g‖ = 0 := fun g ↦ by
      rw [norm_eq_zero]; apply ContinuousLinearMap.ext; intro x; simp [M, hL0, htr0]
    simp_rw [show (fun g : Fin p → V 0 ↦
        ‖(L ∘L colOp g).adjoint ∘L (L ∘L colOp g) - trLL • ContinuousLinearMap.id ℝ (V p)‖) =
        fun _ ↦ (0 : ℝ) from funext h0]
    exact ⟨integrable_const 0, by rw [integral_zero]; positivity⟩
  rcases hC.eq_or_lt with hC0 | hCpos
  · subst hC0
    have hL0 : L = 0 := by
      apply ContinuousLinearMap.ext; intro x
      have hx := hL x
      simp only [zero_mul] at hx
      have hnx : ‖L x‖ = 0 := by nlinarith [norm_nonneg (L x)]
      exact norm_eq_zero.mp hnx
    have htr0 : trLL = 0 := by simp [trLL, hL0]
    have h0 : ∀ g : Fin p → V n, ‖M g‖ = 0 := fun g ↦ by
      rw [norm_eq_zero]; apply ContinuousLinearMap.ext; intro x; simp [M, hL0, htr0]
    simp_rw [show (fun g : Fin p → V n ↦
        ‖(L ∘L colOp g).adjoint ∘L (L ∘L colOp g) - trLL • ContinuousLinearMap.id ℝ (V p)‖) =
        fun _ ↦ (0 : ℝ) from funext h0]
    exact ⟨integrable_const 0, by rw [integral_zero]; positivity⟩
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp_pos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  -- Step 1: Build a `1/4`-net `N_net` of `euclideanBall 1 ⊆ V p` with `|N_net| ≤ 9^p`.
  have htb : TotallyBounded (euclideanBall (1 : ℝ) : Set (V p)) :=
    euclideanBall_totallyBounded 1
  obtain ⟨N_net, hN_pack, hN_max⟩ := exists_maximal_packing (1 / 4 : ℝ) (by norm_num) htb
  have hN_ball : ∀ v ∈ N_net, ‖v‖ ≤ 1 := fun v hv ↦ by
    have hmem : v ∈ euclideanBall (1 : ℝ) := hN_pack.1 hv
    simpa [euclideanBall, Metric.mem_closedBall, dist_zero_right] using hmem
  have hN_cover : ∀ x : V p, ‖x‖ ≤ 1 → ∃ v ∈ N_net, ‖x - v‖ ≤ 1 / 4 := by
    intro x hx
    by_cases hxN : x ∈ N_net
    · exact ⟨x, hxN, by simp⟩
    · have hmem : x ∈ euclideanBall (1 : ℝ) := by
        simpa [euclideanBall, Metric.mem_closedBall, dist_zero_right] using hx
      obtain ⟨v, hvN, hdist⟩ := hN_max x hmem hxN
      exact ⟨v, hvN, by simpa [dist_eq_norm] using hdist⟩
  have hN_card : (N_net.card : ℝ) ≤ (9 : ℝ) ^ p := by
    have : Nonempty (Fin p) := ⟨⟨0, hp_pos⟩⟩
    have h1 := packing_card_bound (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 4) hN_pack
    have h9 : (1 : ℝ) + 2 * 1 / (1 / 4) = 9 := by norm_num
    rw [h9, Fintype.card_fin] at h1
    exact h1
  -- Step 2: Measurability of `g ↦ ‖M g‖`.
  have hM_cont : Continuous M := by
    unfold M
    have hcol : Continuous (fun g : Fin p → V n ↦ L ∘L colOp g) :=
      (ContinuousLinearMap.compL ℝ (V p) (V n) (V n) L).continuous.comp (continuous_colOp n p)
    have hadj : Continuous (fun g : Fin p → V n ↦ (L ∘L colOp g).adjoint) :=
      ContinuousLinearMap.adjoint.continuous.comp hcol
    exact ((ContinuousLinearMap.compL ℝ (V p) (V n) (V p)).continuous₂.comp₂ hadj hcol).sub
      continuous_const
  have hM_norm_meas : Measurable (fun g : Fin p → V n ↦ ‖M g‖) :=
    continuous_norm.measurable.comp hM_cont.measurable
  -- Step 3: Tail bound for `‖M g‖` via the `1/4`-net and union bound!
  have hM_symm : ∀ g x y, ⟪x, M g y⟫ = ⟪M g x, y⟫ := fun g x y ↦ by
    simp only [M, sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, conj_trivial,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  have hM_diag : ∀ g v, ⟪v, M g v⟫ = ‖L (colOp g v)‖ ^ 2 - ‖v‖ ^ 2 * trLL := fun g v ↦ by
    simp only [M, sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
      mul_comm]
  have htail : ∀ t : ℝ, 0 < t →
      (stdGaussMat n p) {g : Fin p → V n | t ≤ ‖M g‖} ≤
        ENNReal.ofReal (2 * (9 : ℝ) ^ p *
          (Real.exp (-((t / 2) ^ 2 / (8 * (n : ℝ) * C ^ 2))) +
           Real.exp (-((t / 2) / (8 * C))))) := by
    intro t ht
    have hsub : {g : Fin p → V n | t ≤ ‖M g‖} ⊆
        ⋃ v ∈ N_net, {g : Fin p → V n | t / 2 ≤ |⟪v, M g v⟫|} := by
      intro g hg
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hg ⊢
      by_contra hall; push Not at hall
      -- Wait: if `∀ v ∈ N_net, |⟪v, M g v⟫| < t / 2`, then by `opNorm_le_two_mul_net_sup`,
      -- `‖M g‖ ≤ 2 * (max_{v ∈ N_net} |⟪v, M g v⟫|) < t`!
      have hmax_lt : ∃ s : ℝ, 0 ≤ s ∧ s < t / 2 ∧ ∀ v ∈ N_net, |⟪v, M g v⟫| ≤ s := by
        by_cases hne : N_net.Nonempty
        · refine ⟨N_net.sup' hne (fun v ↦ |⟪v, M g v⟫|), ?_, ?_,
            fun v hv ↦ Finset.le_sup' (f := fun v ↦ |⟪v, M g v⟫|) hv⟩
          · obtain ⟨v0, hv0⟩ := hne
            exact le_trans (abs_nonneg _) (Finset.le_sup' (fun v ↦ |⟪v, M g v⟫|) hv0)
          · exact (Finset.sup'_lt_iff hne).mpr fun v hv ↦ hall v hv
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨0, le_rfl, by linarith, fun v hv ↦ by simp [hne] at hv⟩
      obtain ⟨s, hs0, hslt, hsbd⟩ := hmax_lt
      have hMle := opNorm_le_two_mul_net_sup (M g) (hM_symm g) N_net hN_ball hN_cover hs0 hsbd
      linarith
    have hreal : (stdGaussMat n p).real {g : Fin p → V n | t ≤ ‖M g‖} ≤
        2 * (9 : ℝ) ^ p *
          (Real.exp (-((t / 2) ^ 2 / (8 * (n : ℝ) * C ^ 2))) +
           Real.exp (-((t / 2) / (8 * C)))) := by
      have hU := (measureReal_mono (μ := stdGaussMat n p) hsub (measure_ne_top _ _)).trans
        (measureReal_biUnion_finset_le N_net _)
      have hsum_le : ∑ v ∈ N_net, (stdGaussMat n p).real {g : Fin p → V n | t / 2 ≤ |⟪v, M g v⟫|} ≤
          ∑ _v ∈ N_net, 2 *
            (Real.exp (-((t / 2) ^ 2 / (8 * (n : ℝ) * C ^ 2))) +
             Real.exp (-((t / 2) / (8 * C)))) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        simp_rw [hM_diag]
        exact quad_dir_tail hn_pos L hCpos hL v (hN_ball v hv) (by linarith)
      have hconst : ∑ _v ∈ N_net, 2 *
            (Real.exp (-((t / 2) ^ 2 / (8 * (n : ℝ) * C ^ 2))) +
             Real.exp (-((t / 2) / (8 * C)))) =
          (N_net.card : ℝ) * (2 *
            (Real.exp (-((t / 2) ^ 2 / (8 * (n : ℝ) * C ^ 2))) +
             Real.exp (-((t / 2) / (8 * C))))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hpos_fac : 0 ≤ 2 *
          (Real.exp (-((t / 2) ^ 2 / (8 * (n : ℝ) * C ^ 2))) +
           Real.exp (-((t / 2) / (8 * C)))) := by positivity
      calc (stdGaussMat n p).real {g : Fin p → V n | t ≤ ‖M g‖}
          ≤ (N_net.card : ℝ) * (2 *
              (Real.exp (-((t / 2) ^ 2 / (8 * (n : ℝ) * C ^ 2))) +
               Real.exp (-((t / 2) / (8 * C))))) := hU.trans (hconst ▸ hsum_le)
        _ ≤ (9 : ℝ) ^ p * (2 *
              (Real.exp (-((t / 2) ^ 2 / (8 * (n : ℝ) * C ^ 2))) +
               Real.exp (-((t / 2) / (8 * C))))) := mul_le_mul_of_nonneg_right hN_card hpos_fac
        _ = _ := by ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top (stdGaussMat n p) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  -- Step 4: Layer-cake tail integration via `lintegral_subexp_tail_le`!
  set L9 : ℝ := Real.log 9
  have hL9_pos : 0 < L9 := Real.log_pos (by norm_num : (1 : ℝ) < 9)
  have hL9_le : L9 ≤ 3 := by
    have h9 : (9 : ℝ) ≤ Real.exp 3 := by
      have h1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]; nlinarith [sq_nonneg (Real.exp 1)]
    exact (Real.log_le_log (by norm_num) h9).trans (by rw [Real.log_exp])
  set t1 : ℝ := C * Real.sqrt (8 * (n : ℝ) * ((p : ℝ) * L9 + 1))
  set t2 : ℝ := 8 * C * (p : ℝ) * L9
  set u0 : ℝ := max t1 t2
  have hu0_pos : 0 < u0 := lt_of_lt_of_le (by positivity : 0 < t1) (le_max_left _ _)
  have ht1_le : t1 ≤ u0 := le_max_left _ _
  have ht2_le : t2 ≤ u0 := le_max_right _ _
  have hu0_sq : (p : ℝ) * Real.log 9 * (8 * (n : ℝ) * C ^ 2) ≤ u0 ^ 2 := by
    have ht1_sq : t1 ^ 2 = C ^ 2 * (8 * (n : ℝ) * ((p : ℝ) * L9 + 1)) := by
      dsimp only [t1]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hle_sq : t1 ^ 2 ≤ u0 ^ 2 := pow_le_pow_left₀ (by positivity) ht1_le 2
    dsimp only [L9] at ht1_sq; nlinarith [sq_nonneg C]
  have hlint_raw : ∫⁻ g : Fin p → V n, ENNReal.ofReal ‖M g‖ ∂(stdGaussMat n p) ≤
      ENNReal.ofReal (2 * u0 + 2 * (8 * (n : ℝ) * C ^ 2 / u0 + 16 * C)) := by
    rw [lintegral_eq_lintegral_meas_le (stdGaussMat n p)
      (ae_of_all _ fun _ ↦ norm_nonneg _) hM_norm_meas.aemeasurable]
    exact lintegral_subexp_tail_le (by positivity) hCpos hu0_pos hu0_sq ht2_le
      (fun _ _ ↦ prob_le_one) htail
  have hnum : 2 * u0 + 2 * (8 * (n : ℝ) * C ^ 2 / u0 + 16 * C) ≤
      80 * C * (Real.sqrt ((n : ℝ) * p) + p) := by
    have ht1_bd : t1 ≤ 6 * C * Real.sqrt ((n : ℝ) * p) := by
      dsimp only [t1]
      have h1 : 8 * (n : ℝ) * ((p : ℝ) * L9 + 1) ≤ 36 * ((n : ℝ) * p) := by
        have : (p : ℝ) * L9 + 1 ≤ 4 * (p : ℝ) := by nlinarith
        nlinarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36),
        show Real.sqrt 36 = 6 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      nlinarith
    have ht2_bd : t2 ≤ 24 * C * p := by
      dsimp only [t2]
      have hCp : 0 ≤ C * (p : ℝ) := by positivity
      nlinarith
    have hu0_bd : u0 ≤ 6 * C * Real.sqrt ((n : ℝ) * p) + 24 * C * p :=
      max_le (by linarith [show 0 ≤ 24 * C * p by positivity])
        (by linarith [show 0 ≤ 6 * C * Real.sqrt ((n : ℝ) * p) by positivity])
    have htail1 : 8 * (n : ℝ) * C ^ 2 / u0 ≤ 3 * C * Real.sqrt ((n : ℝ) * p) := by
      have hu0_ge : C * Real.sqrt (8 * (n : ℝ)) ≤ u0 := by
        refine le_trans ?_ ht1_le
        dsimp only [t1]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hCpos.le
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ p) hL9_pos.le]
      rw [div_le_iff₀ hu0_pos]
      have hsq8 : 8 * (n : ℝ) ≤ 3 * Real.sqrt ((n : ℝ) * p) * Real.sqrt (8 * (n : ℝ)) := by
        have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * p) :=
          Real.sqrt_le_sqrt (by nlinarith)
        have h2 : Real.sqrt 8 * Real.sqrt (n : ℝ) = Real.sqrt (8 * (n : ℝ)) :=
          (Real.sqrt_mul (by norm_num) _).symm
        have h3 : (2.8 : ℝ) ≤ Real.sqrt 8 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt (by positivity)
        calc 8 * (n : ℝ) ≤ 8.4 * (n : ℝ) := by linarith
          _ = 3 * 2.8 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsqn]; ring
          _ ≤ 3 * Real.sqrt 8 * (Real.sqrt ((n : ℝ) * p) * Real.sqrt (n : ℝ)) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
                (by positivity) (by positivity)
          _ = 3 * Real.sqrt ((n : ℝ) * p) * Real.sqrt (8 * (n : ℝ)) := by rw [← h2]; ring
      calc 8 * (n : ℝ) * C ^ 2
          = C * (C * (8 * (n : ℝ))) := by ring
        _ ≤ C * (C * (3 * Real.sqrt ((n : ℝ) * p) * Real.sqrt (8 * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq8 hCpos.le) hCpos.le
        _ = 3 * C * Real.sqrt ((n : ℝ) * p) * (C * Real.sqrt (8 * (n : ℝ))) := by ring
        _ ≤ 3 * C * Real.sqrt ((n : ℝ) * p) * u0 :=
            mul_le_mul_of_nonneg_left hu0_ge (by positivity)
    have h16 : 16 * C ≤ 16 * C * p := by nlinarith
    have hsqrt_nn : 0 ≤ C * Real.sqrt ((n : ℝ) * p) := by positivity
    linarith
  have hlint_le : ∫⁻ g : Fin p → V n, ENNReal.ofReal ‖M g‖ ∂(stdGaussMat n p) ≤
      ENNReal.ofReal (80 * C * (Real.sqrt ((n : ℝ) * p) + p)) :=
    hlint_raw.trans (ENNReal.ofReal_le_ofReal hnum)
  have hint_M : Integrable (fun g : Fin p → V n ↦ ‖M g‖) (stdGaussMat n p) := by
    refine ⟨hM_norm_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint_M, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rwa [ofReal_integral_eq_lintegral_ofReal hint_M (ae_of_all _ fun _ ↦ norm_nonneg _)]

end GaussianGramConc
