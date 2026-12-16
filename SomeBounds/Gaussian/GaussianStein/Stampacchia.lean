import Mathlib

/-! # Derivatives on level sets -/

open MeasureTheory Metric

namespace GaussianStein

variable {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}

private theorem ae_diff_volume (hg : LocallyLipschitz g) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ g x := by
  have h (k : ℕ) : ∀ᵐ x ∂volume, x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) k →
      DifferentiableWithinAt ℝ g (closedBall 0 k) x := by
    obtain ⟨K, hK⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall 0 k)
    exact hK.ae_differentiableWithinAt_of_mem
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨k, hk⟩ := exists_nat_gt (dist x 0)
  exact (hx k hk.le).differentiableAt (closedBall_mem_nhds_of_mem hk)

/-- On the level set, the two truncations attain opposite extrema. Their sum is
`g + c`, so wherever both are differentiable the derivative of `g` vanishes. -/
theorem ae_fderiv_eq_zero_of_eq (hg : LocallyLipschitz g) (c : ℝ) :
    ∀ᵐ x ∂volume, g x = c → fderiv ℝ g x = 0 := by
  filter_upwards [ae_diff_volume (hg.max_const c), ae_diff_volume (hg.min_const c)]
    with x hmax hmin he
  have h₁ : IsLocalMin (fun y ↦ max (g y) c) x :=
    .of_forall fun y ↦ by simpa only [he, max_self] using le_max_right (g y) c
  have h₂ : IsLocalMax (fun y ↦ min (g y) c) x :=
    .of_forall fun y ↦ by simpa only [he, min_self] using min_le_right (g y) c
  have hd := (hmax.hasFDerivAt.add hmin.hasFDerivAt).sub_const c
  rw [h₁.fderiv_eq_zero, h₂.fderiv_eq_zero, add_zero] at hd
  convert hd.fderiv using 2
  funext y
  simp [max_add_min]

/-- Stampacchia's lemma for a locally Lipschitz function constant on a measurable set. -/
theorem stampacchia (N : ℕ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin N))) (c : ℝ) (hg : LocallyLipschitz g)
    (_hE : MeasurableSet E) (hc : ∀ x ∈ E, g x = c) :
    ∀ᵐ x ∂volume, x ∈ E → fderiv ℝ g x = 0 := by
  filter_upwards [ae_fderiv_eq_zero_of_eq hg c] with x hx hxE
  exact hx (hc x hxE)

end GaussianStein
