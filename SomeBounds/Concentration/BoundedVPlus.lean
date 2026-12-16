import SomeBounds.Concentration.PositiveReplacement
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Real Filter Topology
namespace PositiveReplacement

variable {X : Type*} [MeasurableSpace X] {n : ℕ}
noncomputable def vPlus (P : Fin n → Measure X) (U : (Fin n → X) → ℝ) (z : Fin n → X) :=
  ∑ i, ∫ x, (max (U z - U (Function.update z i x)) 0)^2 ∂P i

theorem measurable_vPlus (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    {U : (Fin n → X) → ℝ} (mU : Measurable U) : Measurable (vPlus P U) := by
  unfold vPlus
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have hm : Measurable (fun p : (Fin n → X) × X => (max (U p.1 - U (Function.update p.1 i p.2)) 0)^2) :=
    (((mU.comp measurable_fst).sub (mU.comp measurable_update')).max measurable_const).pow_const 2
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Boucheron, Lugosi and Massart, Concentration Inequalities, Theorem 6.16
(positive replacement, first inequality). Finiteness on the left is explicit
because Lean's real integral is total. -/
def BLM616 (P : Fin n → Measure X) (U : (Fin n → X) → ℝ) : Prop :=
  let μ := Measure.pi P
  let centered := fun z => U z - ∫ y, U y ∂μ
  ∀ l θ : ℝ, 0 < l → 0 < θ → l*θ < 1 →
    Integrable (fun z => exp ((l/θ) * vPlus P U z)) μ →
    Integrable (fun z => exp (l * centered z)) μ ∧
    cgf centered μ l ≤ (l*θ)/(1-l*θ) * cgf (vPlus P U) μ (l/θ)

/-- From BLM 6.16, a bounded V⁺ gives a quadratic log mgf for every positive
parameter and the optimized upper tail. No independence within a row is required. -/
theorem bounded_vPlus_tail (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (U : (Fin n → X) → ℝ) (mU : Measurable U) (_hU : Integrable U (Measure.pi P))
    (blm : BLM616 P U) {v : ℝ} (hv : 0 < v) (bound : ∀ᵐ z ∂Measure.pi P, vPlus P U z ≤ v) :
    let μ := Measure.pi P
    let centered := fun z => U z - ∫ y, U y ∂μ
    (∀ l > 0, cgf centered μ l ≤ l^2*v) ∧
    ∀ t > 0, μ.real {z | (∫ y, U y ∂μ) + t ≤ U z} ≤ exp (-(t^2)/(4*v)) := by
  intro μ centered
  have estimate (l θ : ℝ) (hl : 0 < l) (ht : 0 < θ) (hlt : l*θ < 1) := by
    have hpos := div_pos hl ht
    have maj : ∀ᵐ z ∂μ, exp ((l/θ)*vPlus P U z) ≤ exp ((l/θ)*v) :=
      bound.mono fun _ h => exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hpos.le)
    have hi : Integrable (fun z => exp ((l/θ)*vPlus P U z)) μ :=
      (integrable_const _).mono' (by have := measurable_vPlus P mU; fun_prop)
        (maj.mono fun _ h => by simpa only [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using h)
    have cg : cgf (vPlus P U) μ (l/θ) ≤ (l/θ)*v := by
      have h := integral_mono_ae hi (integrable_const _) maj
      rw [integral_const, probReal_univ, one_smul] at h
      exact (log_le_log (mgf_pos hi) h).trans_eq (log_exp _)
    obtain ⟨hi',hb⟩ := blm l θ hl ht hlt hi
    have h := hb.trans (mul_le_mul_of_nonneg_left cg (div_nonneg (mul_pos hl ht).le (by linarith)))
    have eq : l * θ / (1 - l * θ) * (l / θ * v) = l^2*v/(1-l*θ) := by
      field_simp
    exact And.intro hi' (h.trans_eq eq)
  have quad (l : ℝ) (hl : 0 < l) : cgf centered μ l ≤ l^2*v := by
    have lim : Tendsto (fun θ : ℝ => l^2*v/(1-l*θ)) (𝓝[>] 0) (𝓝 (l^2*v)) := by
      have hc : ContinuousAt (fun θ : ℝ => l^2*v/(1-l*θ)) 0 := by fun_prop (disch := norm_num)
      simpa using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1/l by positivity))] with θ hθ hsmall
    exact (estimate l θ hl hθ (by simpa [mul_comm] using (lt_div_iff₀ hl).mp (show θ < 1/l from hsmall))).2
  refine ⟨quad, fun t ht => ?_⟩
  let l := t/(2*v)
  have hl : 0 < l := by dsimp [l]; positivity
  have small : l*(1/(2*l)) < 1 := by field_simp; linarith
  have markov := measure_ge_le_exp_cgf (X := centered) t hl.le
    (estimate l _ hl (by positivity) small).1
  have sets : {z | (∫ y, U y ∂μ) + t ≤ U z} = {z | t ≤ centered z} := by
    ext z; change (∫ y, U y ∂μ) + t ≤ U z ↔ t ≤ U z - (∫ y, U y ∂μ); constructor <;> intro h <;> linarith
  rw [sets]
  apply markov.trans (exp_le_exp.mpr _)
  calc -l*t + cgf centered μ l ≤ -l*t + l^2*v := by linarith [quad l hl]
       _ = _ := by dsimp [l]; field_simp; ring

end PositiveReplacement
