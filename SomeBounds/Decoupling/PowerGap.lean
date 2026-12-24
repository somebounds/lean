import Mathlib

/-! A supporting line to the power function does both the record step and
the terminal estimate in Doob's inequality. -/
noncomputable section
open Real MeasureTheory

namespace SomeBounds.Decoupling.Burkholder

variable {p x y : ℝ}

def gap (p x y : ℝ) := (p-1)*x^p - p*x^(p-1)*y

lemma power_step (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p*x^(p-1)*y ≤ (p-1)*x^p + y^p := by
  have hq := sub_pos.mpr hp
  have pp := zero_lt_one.trans hp
  rcases hx.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow pp.ne',Real.zero_rpow hq.ne',mul_zero,zero_mul,mul_zero,zero_add]
    positivity
  have hb := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y/x - 1 by linarith [div_nonneg hy h.le]) hp.le
  rw [show 1 + (y/x-1) = y/x by ring,Real.div_rpow hy h.le] at hb
  have hd' := (le_div_iff₀ (Real.rpow_pos_of_pos h p)).mp hb
  rw [Real.rpow_sub_one h.ne']
  field_simp at hd' ⊢
  linarith

lemma gap_self (hp : 1 < p) (hx : 0 ≤ x) : gap p x x = -(x^p) := by
  have h := Real.rpow_add_one' hx (show p-1+1 ≠ 0 by linarith)
  rw [sub_add_cancel] at h
  unfold gap
  rw [mul_assoc,← h]
  ring

lemma gap_update (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gap p (max x y) y ≤ gap p x y := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,gap_self hp hy]
    unfold gap
    linarith [power_step hp hx hy]
  · exact le_of_eq (by rw [max_eq_left h])

lemma gap_end (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^p ≤ (p/(p-1))^p * y^p + p/(p-1) * gap p x y := by
  have hq := sub_pos.mpr hp
  have pp := zero_lt_one.trans hp
  have h := power_step hp hx (mul_nonneg (div_nonneg pp.le hq.le) hy)
  rw [Real.mul_rpow (by positivity) hy] at h
  unfold gap
  have he : p/(p-1)*(p-1) = p := div_mul_cancel₀ _ hq.ne'
  linear_combination h - x^p * he

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ}

lemma product_integrable (hp : 1 < p) (hx : ∀ ω, 0 ≤ X ω) (hy : ∀ ω, 0 ≤ Y ω)
    (mx : Measurable X) (my : Measurable Y)
    (ix : Integrable (fun ω ↦ X ω^p) μ) (iy : Integrable (fun ω ↦ Y ω^p) μ) :
    Integrable (fun ω ↦ X ω^(p-1)*Y ω) μ := by
  refine (ix.add iy).mono' (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
  have a := hx ω
  have b := hy ω
  have hh := power_step hp a b
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Pi.add_apply]
  have ha := Real.rpow_nonneg a p
  have hb := Real.rpow_nonneg b p
  nlinarith [mul_nonneg (sub_pos.mpr hp).le hb]

end SomeBounds.Decoupling.Burkholder
end
