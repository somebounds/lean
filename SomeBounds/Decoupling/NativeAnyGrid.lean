import SomeBounds.Decoupling.NativeSection

/-!
# The moment estimate before taking the limit
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.NativeSections
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails

variable {D S : Type*} [MeasurableSpace S] {I : Finset D} {n : ℕ}

variable {ν : D → Fin n → Measure S} [∀ j k, IsProbabilityMeasure (ν j k)]
    {g : (D → Fin n) → (D → S) → ℝ}
open SectionMaximum ScalarSections
open Filter
open scoped Topology

open FixedRow LargeTerms

variable [Fintype D] [NeZero n] {p : ℝ}

lemma coded_bound (H : Kernels ν g 2) (Q : Questions S) (hp : 2 ≤ p) :
    (∫ X, ‖observed ν (questions D Q) g X‖ ^ p ∂rows ν) ≤
      TableTransfer.multiplierOf D ^ p * amounts H p Q := by
  let T := H.input le_rfl Q
  let z : D → Fin n × Answers Q := fun _ => (0,fun _ => false)
  have ht := TableTensor.constant_ge (Fintype.card D)
  have hk := transfer_ge ht
  have hc := one_le_mul_of_one_le_of_one_le (RowWidth.count_ge D) hk
  have hw := RowWidth.width_of_signs _ hp (gain_ge hc)
    (bounded_of_fixed _ hp hc (fixed_of_cut _ hp hk
      (cut_of_gaussian _ hp ht (TableTransfer.gaussian (weights T) p hp))))
  exact RowWidth.coded_sum T z hp (by have := gain_ge hc; linarith) hw

variable [Nonempty D]

lemma grid_term (H : Kernels ν g 2) (Q : Questions S) (hp : 2 ≤ p) :
    ∃ i ∈ terms (univ : Finset D),
      (∫ X, ‖observed ν (questions D Q) g X‖ ^ p ∂rows ν) ^ p⁻¹ ≤
        SectionMaximum.constant D * SectionMaximum.cost (H.input le_rfl Q) p i := by
  let T := H.input le_rfl Q
  obtain ⟨i,hi,he⟩ := radius_max T hp
  refine ⟨i,hi,?_⟩
  have hk := zero_le_one.trans (multiplier_ge_one D)
  have hb : (∫ X, ‖observed ν (questions D Q) g X‖ ^ p ∂rows ν) ≤
      (2 * TableTransfer.multiplierOf D)^p * amounts H p Q :=
    (coded_bound H Q hp).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hk (by linarith) (by linarith)) (budget_nn _ _ hp))
  have hr := BlockTests.sum_bound
    (B := summedTerm (weights T) (table ν (questions D Q) g) p)
    (terms_nonempty (univ : Finset D)) hp (mul_nonneg (by norm_num) hk)
    (mul_nonneg (zero_le_one.trans (Rows.orderConstant_one _)) (sqrt_nonneg _))
    (integral_nonneg fun X => Real.rpow_nonneg (norm_nonneg _) _) hb
    (fun j _ => term_le_peak T hp (sqrt_nonneg _) (controls_radius _ _) j)
  refine hr.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left he (SectionMaximum.constant_nn D)

theorem any_grid (H : Kernels ν g 2) (Q : Questions S) (hp : 2 ≤ p) :
    (∫ X, ‖observed ν (questions D Q) g X‖ ^ p ∂rows ν) ≤ SectionMaximum.constant D ^ p *
      ∑ i ∈ terms (univ : Finset D), (p ^ exponent univ i) ^ p *
        ∫ X, maximum (H.input le_rfl Q) i X ^ p ∂rows ν := by
  obtain ⟨i,hi,he⟩ := grid_term H Q hp
  let T := H.input le_rfl Q
  have hn := integral_nonneg (μ := rows ν)
    (fun X => Real.rpow_nonneg (norm_nonneg (observed ν (questions D Q) g X)) p)
  have hp0 : 0 < p := by linarith
  have hk := SectionMaximum.constant_nn D
  have h := (Real.rpow_inv_le_iff_of_pos hn (mul_nonneg hk (cost_nn T hp i)) hp0).mp he
  rw [Real.mul_rpow hk (cost_nn T hp i), SectionMaximum.cost, Real.mul_rpow (Real.rpow_nonneg hp0.le _)
    (Rows.moment_nn (maximum_nn T i) _ _), Rows.moment_pow (maximum_nn T i) hp0] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hk _))
  exact single_le_sum (f := fun j => (p ^ exponent univ j)^p *
    ∫ X, maximum T j X ^ p ∂rows ν) (fun j _ => mul_nonneg
      (Real.rpow_nonneg (Real.rpow_nonneg hp0.le _) _)
      (integral_nonneg fun X => Real.rpow_nonneg (maximum_nn T j X) _)) hi

end SomeBounds.Decoupling.NativeSections
