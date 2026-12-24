import SomeBounds.Decoupling.ExpectedCharge

/-!
# Expected maxima for bounded canonical scalar kernels

Starting from the summed powers of TableTransfer.moment, keep one common
finite grid and take the maximum over labels inside each moment. All the
laws on the left are the original laws. The constant depends only on the
order. The bound includes p = 2.
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.SectionMaximum
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails LargeTerms
open ScalarSections RowWidth FixedRow

variable {D C S : Type*} [Fintype D] [Fintype C] {n : ℕ} [NeZero n]
    [MeasurableSpace S] {p R : ℝ}
    {ν : D → Fin n → Measure S} [∀ j i, IsProbabilityMeasure (ν j i)]
    {u : D → Fin n → S → C} {g : (D → Fin n) → (D → S) → ℝ}

section Grid
variable (H : Input ν u g)

def radius (p : ℝ) := √(max
  (univ.sup' univ_nonempty fun B : Finset D => (p/2) ^ B.card *
    Rows.moment (rows ν) (p/2) (Rows.biggest ν coord univ_nonempty B (squares ν u g)))
  ((terms (univ : Finset D)).sup' (terms_nonempty _) fun i =>
    Rows.moment (rows ν) (p/2) (largest H p i)))

lemma controls_radius (p : ℝ) : Controls H p (radius H p) := by
  constructor
  · intro B
    rw [radius, Real.sq_sqrt']
    exact le_max_of_le_left (le_max_of_le_left (le_sup' (fun A : Finset D =>
      (p/2) ^ A.card * Rows.moment (rows ν) (p/2)
        (Rows.biggest ν coord univ_nonempty A (squares ν u g))) (mem_univ B)))
  · intro i
    have hi : i ∈ terms (univ : Finset D) :=
      mem_sigma.mpr ⟨mem_powerset.mpr (subset_univ _),mem_univ _⟩
    rw [radius, Real.sq_sqrt']
    exact le_max_of_le_left (le_max_of_le_right (le_sup' (fun j =>
      Rows.moment (rows ν) (p/2) (largest H p j)) hi))

lemma radius_le (hR : 0 ≤ R) (hc : Controls H p R) : radius H p ≤ R := by
  apply (Real.sqrt_le_iff.mpr ⟨hR, ?_⟩)
  exact max_le (sup'_le _ _ fun B _ => hc.energy B)
    (sup'_le _ _ fun i _ => hc.sections i)

variable [Nonempty D]

lemma term_le_peak (hp : 2 ≤ p) (hR : 0 ≤ R) (hc : Controls H p R) (i : Index D) :
    summedTerm (weights H) (table ν u g) p i ≤
      (exp (2 * (Fintype.card D : ℝ)) * (Rows.orderConstant (Fintype.card D) * R)) ^ p := by
  have hq : 0 ≤ exponent univ i := by linarith [exponent_lower univ_nonempty i]
  have hC := Rows.orderConstant_one (Fintype.card D)
  have hC0 := zero_le_one.trans hC
  have he : (R^2) ^ (p/2 : ℝ) = R^p := by
    rw [← Real.rpow_natCast_mul hR]
    simp only [Nat.cast_ofNat, show (2 : ℝ) * (p/2) = p by ring]
  refine (pay_two H hp i).trans
    ((mul_le_mul_of_nonneg_left (two_moments H hp hc i) (sq_nonneg _)).trans ?_)
  rw [he, Real.mul_rpow (exp_pos _).le (mul_nonneg hC0 hR), Real.mul_rpow hC0 hR]
  exact mul_le_mul (BlockTests.price hp hq (exponent_upper i))
    (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hC (by linarith : (1:ℝ) ≤ p))
      (Real.rpow_nonneg hR _)) (mul_nonneg hC0 (Real.rpow_nonneg hR _)) (by positivity)

end Grid

lemma multiplier_ge_one (D : Type*) [Fintype D] : 1 ≤ TableTransfer.multiplierOf D := by
  unfold TableTransfer.multiplierOf
  apply RowWidth.factor_ge
  have hg := FixedRow.gain_ge (one_le_mul_of_one_le_of_one_le (RowWidth.count_ge D)
    (FixedRow.transfer_ge (TableTensor.constant_ge (Fintype.card D))))
  linarith

variable [Nonempty D] (H : Kernels ν g 2) {M : ℝ}

theorem expected_maximum (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) :
    ∃ Q : Questions S, (∫ X, ‖original g X‖ ^ p ∂rows ν) ^ p⁻¹ ≤
      (2 * TableTransfer.multiplierOf D) * ((terms (univ : Finset D)).card : ℝ) *
        exp (2 * (Fintype.card D : ℝ)) *
          (Rows.orderConstant (Fintype.card D) * radius (H.input le_rfl Q) p) := by
  have ha : ∀ Q, 0 ≤ amounts H p Q := fun Q => budget_nn _ _ hp
  have hQ : ∃ Q : Questions S, summedPowers H p ≤ 2 * amounts H p Q := by
    by_contra! hn
    have hx : summedPowers H p ≤ summedPowers H p / 2 := by
      refine ciSup_le fun Q => ?_
      change amounts H p Q ≤ summedPowers H p / 2
      linarith [hn Q]
    linarith [hn ∅, ha ∅]
  obtain ⟨Q,hQ⟩ := hQ
  refine ⟨Q, ?_⟩
  have hk := zero_le_one.trans (multiplier_ge_one D)
  have hi := TableTransfer.moment H hm hv hp
  have hbud : (∫ X, ‖original g X‖ ^ p ∂rows ν) ≤
      (2 * TableTransfer.multiplierOf D)^p * amounts H p Q := by
    rw [Real.mul_rpow (by norm_num) hk]
    refine hi.trans ((mul_le_mul_of_nonneg_left hQ (Real.rpow_nonneg hk _)).trans ?_)
    rw [← mul_assoc, mul_comm (TableTransfer.multiplierOf D ^ p)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.self_le_rpow_of_one_le (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ p by linarith))
      (Real.rpow_nonneg hk _)) (ha Q)
  exact BlockTests.sum_bound
    (B := summedTerm (weights (H.input le_rfl Q)) (table ν (questions D Q) g) p)
    (terms_nonempty (univ : Finset D)) hp (mul_nonneg (by norm_num) hk)
    (mul_nonneg (zero_le_one.trans (Rows.orderConstant_one _)) (sqrt_nonneg _))
    (integral_nonneg fun X => Real.rpow_nonneg (norm_nonneg _) _) hbud
    (fun i _ => term_le_peak (H.input le_rfl Q) hp (sqrt_nonneg _) (controls_radius _ _) i)

theorem moment_of_controls (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) (hR : 0 ≤ R)
    (hc : ∀ Q : Questions S, Controls (H.input le_rfl Q) p R) :
    (∫ X, ‖original g X‖ ^ p ∂rows ν) ^ p⁻¹ ≤
      (2 * TableTransfer.multiplierOf D) * ((terms (univ : Finset D)).card : ℝ) *
        exp (2 * (Fintype.card D : ℝ)) * (Rows.orderConstant (Fintype.card D) * R) := by
  obtain ⟨Q,hQ⟩ := expected_maximum H hm hv hp
  have hk := zero_le_one.trans (multiplier_ge_one D)
  exact hQ.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (radius_le _ hR (hc Q)) (zero_le_one.trans (Rows.orderConstant_one _))) (by positivity))

end SomeBounds.Decoupling.SectionMaximum
