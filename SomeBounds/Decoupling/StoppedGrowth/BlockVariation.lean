import SomeBounds.Decoupling.StoppedGrowth.BlockFirst
import SomeBounds.Decoupling.MaxSquare

/-!
# Maxima over block endpoints

Apply the maximal square function estimate at finitely many endpoints.
For p at most two, the p-th power of the square function is bounded by
the sum of the p-th powers of the increments.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

open Burkholder MartingaleConcentration ProbabilityTheory
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℕ m} {M : ℕ → Ω → ℝ} {p : ℝ}

def factor (p : ℝ) := ENNReal.ofReal ((p/(p-1))^p * (ratio p)^p)

lemma variation_sum (hp : 1 < p) (hu : p ≤ 2) (M : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    Burkholder.variation M n ω ^ (p/2) ≤ ∑ j ∈ range n, |M (j+1) ω - M j ω|^p := by
  induction n with
  | zero => simp [Burkholder.variation, Real.zero_rpow (show p/2 ≠ 0 by linarith)]
  | succ n ih =>
    unfold Burkholder.variation at *
    rw [sum_range_succ,sum_range_succ]
    refine (Real.rpow_add_le_add_rpow (by positivity) (sq_nonneg _) (by linarith)
      (by linarith)).trans (add_le_add ih ?_)
    rw [← sq_abs,← Real.rpow_two,← Real.rpow_mul (abs_nonneg _),
      show (2:ℝ)*(p/2) = p by ring]

def endpointMax (p : ℝ) (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ENNReal.ofReal (maxNorm M n ω ^ p)

lemma finite_endpoints (hp : 1 < p) (hu : p ≤ 2) (hM : Martingale M ℱ P)
    (hz : M 0 =ᵐ[P] 0) {n : ℕ} (hl : MemLp (M n) (ENNReal.ofReal p) P)
    {V : Ω → ℝ≥0∞} (hv : ∀ ω, (∑ j ∈ range n,
      ENNReal.ofReal (|M (j+1) ω - M j ω|^p)) ≤ V ω) :
    (∫⁻ ω, endpointMax p M n ω ∂P) ≤ factor p * ∫⁻ ω, V ω ∂P := by
  have hd := doob_moment hp hM hl
  have hc := Real.rpow_nonneg (div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)).le p
  have he := hd.trans (mul_le_mul_of_nonneg_left (square_moment hp hM hz hl) hc)
  rw [← mul_assoc] at he
  have hr := Real.rpow_nonneg (zero_le_one.trans (ratio_ge hp)) p
  unfold endpointMax factor
  rw [← ofReal_integral_eq_lintegral_ofReal (record_power hp hM hl le_rfl)
    (ae_of_all _ fun ω => Real.rpow_nonneg (max_pos M n ω) p)]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hc hr)]
  refine mul_le_mul_right ?_ _
  by_cases hi : Integrable (fun ω => Burkholder.variation M n ω ^ (p/2)) P
  · have hn (ω : Ω) : 0 ≤ Burkholder.variation M n ω := by unfold Burkholder.variation; positivity
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun ω => Real.rpow_nonneg (hn ω) _)]
    refine lintegral_mono fun ω => ?_
    refine (ENNReal.ofReal_le_ofReal (variation_sum hp hu M ω n)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    exact hv ω
  rw [integral_undef hi,ENNReal.ofReal_zero]
  exact bot_le

def allEndpoints (p : ℝ) (M : ℕ → Ω → ℝ) (ω : Ω) := ⨆ n, endpointMax p M n ω

omit [IsFiniteMeasure P] in
lemma endpoint_meas (p : ℝ) (hM : Martingale M ℱ P) (n : ℕ) :
    Measurable (endpointMax p M n) :=
  (((records_meas hM n).mono (ℱ.le n) le_rfl).pow_const p).ennreal_ofReal

theorem endpoints_bound (hp : 1 < p) (hu : p ≤ 2) (hM : Martingale M ℱ P)
    (hz : M 0 =ᵐ[P] 0) (hl : ∀ n, MemLp (M n) (ENNReal.ofReal p) P)
    {V : Ω → ℝ≥0∞} (hv : ∀ n ω, (∑ j ∈ range n,
      ENNReal.ofReal (|M (j+1) ω - M j ω|^p)) ≤ V ω) :
    (∫⁻ ω, allEndpoints p M ω ∂P) ≤ factor p * ∫⁻ ω, V ω ∂P := by
  have ha : Monotone (endpointMax p M) := by
    refine monotone_nat_of_le_succ fun n ω => ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (max_pos M n ω) ?_ (zero_lt_one.trans hp).le)
    rw [max_step]
    exact le_max_left _ _
  unfold allEndpoints
  rw [lintegral_iSup (endpoint_meas p hM) ha]
  exact iSup_le fun n => finite_endpoints hp hu hM hz (hl n) (hv n)

end SomeBounds.Decoupling.StoppedBlocks
end
