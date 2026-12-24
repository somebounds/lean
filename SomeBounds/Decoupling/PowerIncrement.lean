import SomeBounds.Decoupling.PowerGap

/-! The deterministic increment bound for nonnegative adapted sums. -/
noncomputable section
open Real MeasureTheory Finset
open scoped ENNReal
namespace SomeBounds.Decoupling.Burkholder

variable {q x y : ℝ}

lemma power_one (hq : 1 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    q*x^(q-1)*y ≤ (q-1)*x^q + y^q := by
  rcases hq.eq_or_lt with h|h
  · simp [← h]
  · exact power_step h hx hy

lemma rpow_succ (hq : 1 ≤ q) (hx : 0 ≤ x) : x^(q-1)*x = x^q := by
  simpa only [sub_add_cancel] using (Real.rpow_add_one' (y := q-1) hx (by linarith)).symm

lemma advance (hq : 1 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^q ≤ x^q + q * ((x+y)^(q-1)*y) := by
  have h := power_one hq (add_nonneg hx hy) hx
  have a := rpow_succ hq (add_nonneg hx hy)
  linear_combination h - q * a

def charge (q : ℝ) := q * (2:ℝ)^(q-1)

lemma charge_pos (hq : 1 ≤ q) : 0 < charge q := by
  have := zero_lt_one.trans_le hq
  unfold charge
  positivity

lemma added (hq : 1 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^q ≤ x^q + charge q * (x^(q-1)*y + y^q) := by
  refine (advance hq hx hy).trans (add_le_add le_rfl ?_)
  have he : (x+y)^(q-1) ≤ (2:ℝ)^(q-1) * (x^(q-1)+y^(q-1)) := by
    rcases le_total y x with h|h
    · have a := Real.rpow_le_rpow (add_nonneg hx hy) (show x+y ≤ 2*x by linarith)
        (sub_nonneg.mpr hq)
      rw [Real.mul_rpow (by norm_num) hx] at a
      exact a.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg hy _)) (by positivity))
    · have a := Real.rpow_le_rpow (add_nonneg hx hy) (show x+y ≤ 2*y by linarith)
        (sub_nonneg.mpr hq)
      rw [Real.mul_rpow (by norm_num) hy] at a
      exact a.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg hx _)) (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hy)
    (zero_le_one.trans hq)).trans_eq ?_
  rw [mul_assoc ((2:ℝ)^(q-1)),add_mul,rpow_succ hq hy]
  unfold charge
  ring

lemma absorb_power (hq : 1 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    q * (charge q * (x^(q-1) * y)) ≤ (q-1)*x^q + (charge q)^q * y^q := by
  have hc := (charge_pos hq).le
  have ht := power_one hq hx (mul_nonneg hc hy)
  rw [Real.mul_rpow hc hy] at ht
  exact le_trans (le_of_eq (by ring)) ht

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}

lemma lp_power (hq : 1 ≤ q) (hx : ∀ ω, 0 ≤ X ω) (ix : MemLp X (ENNReal.ofReal q) μ) :
    Integrable (fun ω ↦ X ω ^ q) μ := by
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hx _),ENNReal.toReal_ofReal (zero_le_one.trans hq)]
    using ix.integrable_norm_rpow'

lemma lp_product (hq : 1 ≤ q) (hx : ∀ ω, 0 ≤ X ω) (hy : ∀ ω, 0 ≤ Y ω)
    (mx : Measurable X) (my : Measurable Y)
    (ix : MemLp X (ENNReal.ofReal q) μ) (iy : MemLp Y (ENNReal.ofReal q) μ) :
    Integrable (fun ω ↦ X ω^(q-1) * Y ω) μ := by
  rcases hq.eq_or_lt with h|h
  · subst q
    simpa using lp_power le_rfl hy iy
  · exact product_integrable h hx hy mx my (lp_power hq hx ix) (lp_power hq hy iy)

end SomeBounds.Decoupling.Burkholder
end
