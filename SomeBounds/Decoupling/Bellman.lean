import Mathlib

/-! A single identity for the two ranges of Burkholder's inequality. -/
noncomputable section
open Real Set

namespace SomeBounds.Decoupling.Burkholder

/-- Put s = a+b. For p ≥ 2 choose (σ,w) = (1,b), otherwise (-1,a). -/
def value (p σ s w : ℝ) := σ * (w * s ^ (p-1) / (p-1) - s ^ p / p)

/-- The variable z is half the derivative of the difference of squared radii. -/
def slope (p σ s z v : ℝ) :=
  -(s ^ (p-2)) * z - σ * (p-2) / (p-1) * s ^ (p-1) * v

variable {p σ : ℝ} {s w z : ℝ → ℝ} {t d v c r : ℝ}

lemma first (hp : 1 < p) (hs : 0 < s t) (hd : HasDerivAt s d t)
    (hv : HasDerivAt w v t) (hz : z t = σ * ((s t - w t) * d - s t * v)) :
    HasDerivAt (fun a ↦ value p σ (s a) (w a)) (slope p σ (s t) (z t) v) t := by
  have h := (((hv.mul (hd.rpow_const (p := p-1) (.inl hs.ne'))).div_const (p-1)).sub
    ((hd.rpow_const (p := p) (.inl hs.ne')).div_const p)).const_mul σ
  convert h using 1
  · rfl
  unfold slope
  rw [hz, show p-1-1 = p-2 by ring, show s t ^ (p-2) = s t ^ (p-1) / s t by
    simpa only [show p-1-1 = p-2 by ring] using Real.rpow_sub_one hs.ne' (p-1)]
  have h₁ : 0 < p-1 := by linarith
  have h₂ : 0 < p := by linarith
  field_simp
  ring

/-- The mixed terms cancel. Each remaining term has a sign. -/
lemma second {v : ℝ → ℝ} (hp : 1 < p) (hs : 0 < s t) (hd : HasDerivAt s d t)
    (hz : z t = σ * ((s t - w t) * d - s t * v t))
    (hc : HasDerivAt z c t) (hr : HasDerivAt v r t) :
    HasDerivAt (fun a ↦ slope p σ (s a) (z a) (v a))
      (-(s t ^ (p-2)) * c - σ * (p-2) / (p-1) * s t ^ (p-1) * r -
        σ * (p-2) * (s t - w t) * s t ^ (p-3) * d^2) t := by
  have h := ((hd.rpow_const (p := p-2) (.inl hs.ne')).neg.mul hc).sub
    (((hd.rpow_const (p := p-1) (.inl hs.ne')).const_mul (σ*(p-2)/(p-1))).mul hr)
  convert h using 1
  · rfl
  simp only [Pi.neg_apply]
  rw [hz, show p-2-1 = p-3 by ring, show p-1-1 = p-2 by ring,
    show s t ^ (p-3) = s t ^ (p-2) / s t by
      simpa only [show p-2-1 = p-3 by ring] using Real.rpow_sub_one hs.ne' (p-2)]
  have h₁ : 0 < p-1 := by linarith
  field_simp
  ring

theorem support {v u : ℝ → ℝ} (hp : 1 < p) (hσ : 0 ≤ σ * (p-2))
    (hs : ∀ t, 0 < s t) (hw : ∀ t, w t ≤ s t)
    (hd : ∀ t, HasDerivAt s (u t) t) (hv : ∀ t, HasDerivAt w (v t) t)
    (hz : ∀ t, z t = σ * ((s t - w t) * u t - s t * v t))
    (hc : ∀ t, ∃ c, HasDerivAt z c t ∧ 0 ≤ c)
    (hr : ∀ t, ∃ r, HasDerivAt v r t ∧ 0 ≤ r) :
    value p σ (s 1) (w 1) ≤ value p σ (s 0) (w 0) + slope p σ (s 0) (z 0) (v 0) := by
  let F (t : ℝ) := value p σ (s t) (w t)
  let G (t : ℝ) := slope p σ (s t) (z t) (v t)
  have hF : ∀ t, HasDerivAt F (G t) t := fun t ↦ first hp (hs t) (hd t) (hv t) (hz t)
  have hG : ∀ t, DifferentiableAt ℝ G t ∧ deriv G t ≤ 0 := by
    intro t
    obtain ⟨c,dc,pc⟩ := hc t
    obtain ⟨r,dr,pr⟩ := hr t
    have D := second hp (hs t) (hd t) (hz t) dc dr
    refine ⟨D.differentiableAt, ?_⟩
    dsimp [G]
    rw [D.deriv,neg_mul]
    have ps := hs t
    have pw := sub_nonneg.mpr (hw t)
    have pp : 0 < p-1 := by linarith
    exact sub_nonpos.mpr (le_trans (sub_nonpos.mpr (le_trans
      (neg_nonpos.mpr (by positivity)) (by positivity))) (by positivity))
  have anti : Antitone G := antitone_of_deriv_nonpos (fun t ↦ (hG t).1) (fun t ↦ (hG t).2)
  obtain ⟨a,ha,eq⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun t _ ↦ (hF t).continuousAt.continuousWithinAt) (fun t _ ↦ hF t)
  have h := anti ha.1.le
  rw [eq, sub_zero, div_one] at h
  exact (sub_le_iff_le_add'.mp h)

end SomeBounds.Decoupling.Burkholder
end
