import Mathlib

/-! Regularize both radii to avoid differentiating the norm at zero. -/
noncomputable section
open Real
open scoped RealInnerProductSpace

namespace SomeBounds.Decoupling.Burkholder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radius (ε : ℝ) (x : E) := √(‖x‖ ^ 2 + ε^2)
def velocity (ε : ℝ) (x h : E) := ⟪x,h⟫ / radius ε x

variable {ε : ℝ} (x h : E)

omit [InnerProductSpace ℝ E] in
lemma radius_pos (he : 0 < ε) : 0 < radius ε x := by unfold radius; positivity

omit [InnerProductSpace ℝ E] in
lemma radius_ge (ε : ℝ) : ‖x‖ ≤ radius ε x := by
  unfold radius
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))

lemma velocity_le (ε : ℝ) : |velocity ε x h| ≤ ‖h‖ := by
  have hn := radius_ge x ε
  have hp : 0 ≤ radius ε x := (norm_nonneg _).trans hn
  unfold velocity
  rw [abs_div, abs_of_nonneg hp]
  rcases hp.eq_or_lt with he | he
  · rw [← he, div_zero]; exact norm_nonneg _
  rw [div_le_iff₀ he, mul_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

lemma line_deriv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ x + u • h) h t := by
  simpa only [one_smul, id_eq] using ((hasDerivAt_id' t).smul_const h).const_add x

lemma radial_deriv (he : 0 < ε) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ radius ε (x + u • h)) (velocity ε (x + t • h) h) t := by
  have h₀ : 0 < ‖x + t • h‖ ^ 2 + ε ^ 2 := by positivity
  have hm := (((line_deriv x h t).norm_sq).add_const (ε^2)).sqrt h₀.ne'
  simpa only [radius,velocity,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] using hm

lemma projection_deriv (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ⟪x + u • h,h⟫) (‖h‖^2) t := by
  simpa only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq] using
    (line_deriv x h t).inner ℝ (hasDerivAt_const t h)

lemma velocity_deriv (he : 0 < ε) (t : ℝ) :
    ∃ r, HasDerivAt (fun u : ℝ ↦ velocity ε (x + u • h) h) r t ∧ 0 ≤ r := by
  let y := x + t • h
  have pr := radius_pos y he
  have dd := (projection_deriv x h t).fun_div (radial_deriv x h he t) pr.ne'
  refine ⟨_, dd, ?_⟩
  change 0 ≤ (‖h‖ ^ 2 * radius ε y - ⟪y,h⟫ * velocity ε y h) / radius ε y ^ 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) (velocity_le y h ε) 2
  rw [sq_abs] at hb
  have hid : ⟪y,h⟫ = velocity ε y h * radius ε y :=
    (div_mul_cancel₀ _ pr.ne').symm
  rw [hid]
  exact div_nonneg (by nlinarith [mul_le_mul_of_nonneg_right hb pr.le]) (sq_nonneg _)

lemma radius_velocity (he : 0 < ε) : radius ε x * velocity ε x h = ⟪x,h⟫ := by
  exact mul_div_cancel₀ _ (radius_pos x he).ne'

end SomeBounds.Decoupling.Burkholder
end
