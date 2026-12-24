import SomeBounds.Concentration.PermutationRows

/-!
# Variance for a uniform mixture

For an independent, uniform choice of one of finitely many square-integrable
functions, the joint variance is bounded by the sum of the two mean conditional
variances. In the permutation application the index is the permutation.
-/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace SomeBounds.PermutationSymmetrization
variable {X S : Type*} [MeasurableSpace X] [Fintype S] [Nonempty S]
  {μ : Measure X} [IsProbabilityMeasure μ]

lemma finiteMean_mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) : finiteMean f ≤ finiteMean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun s _ => h s) (by positivity)

omit [Nonempty S] [IsProbabilityMeasure μ] in
lemma integral_average (F : S → X → ℝ) (hi : ∀ s, Integrable (F s) μ) :
    (∫ x, finiteMean fun s => F s x ∂μ) = finiteMean fun s => ∫ x, F s x ∂μ := by
  unfold finiteMean
  rw [integral_div, integral_finsetSum (f := F) _ fun s _ => hi s]

omit [Nonempty S] [IsProbabilityMeasure μ] in
lemma integrable_average (F : S → X → ℝ) (hi : ∀ s, Integrable (F s) μ) :
    Integrable (fun x => finiteMean fun s => F s x) μ :=
  (integrable_finsetSum (f := F) univ fun s _ => hi s).div_const _

private lemma average_variance (u : S → ℝ) :
    finiteMean (fun s => (u s - finiteMean u)^2) =
      finiteMean (fun s => u s ^ 2) - finiteMean u ^ 2 := by
  have cp : (Fintype.card S : ℝ) ≠ 0 := by positivity
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, finiteMean, ← sum_mul,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- The left side is the joint second moment minus the squared joint mean.
The right side uses a variance bound in each variable with the other fixed. -/
theorem variance_mixture (F Q : S → X → ℝ) (a b : ℝ)
    (hF : ∀ s, MemLp (F s) 2 μ) (hQ : ∀ s, Integrable (Q s) μ)
    (hX : ∀ s, variance (F s) μ ≤ a * ∫ x, Q s x ∂μ)
    (hS : ∀ x, finiteMean (fun s => (F s x - finiteMean (fun t => F t x))^2)
      ≤ b * finiteMean (fun s => Q s x)) :
    finiteMean (fun s => ∫ x, F s x ^ 2 ∂μ) - (finiteMean fun s => ∫ x, F s x ∂μ)^2 ≤
      (a + b) * finiteMean (fun s => ∫ x, Q s x ∂μ) := by
  let G (x : X) := finiteMean fun s => F s x
  let u (s : S) := ∫ x, F s x ∂μ
  have hi s := (hF s).integrable (by norm_num)
  have hG : MemLp G 2 μ := by
    simpa only [G, finiteMean, div_eq_inv_mul] using
      (memLp_finsetSum (f := F) univ fun s _ => hF s).const_mul (Fintype.card S : ℝ)⁻¹
  have hGe : (∫ x, G x ∂μ) = finiteMean u := integral_average F hi
  let D (s : S) (x : X) := (F s x - G x)^2
  have hD (s : S) : Integrable (D s) μ := ((hF s).sub hG).integrable_sq
  have hJ (s : S) : (u s - finiteMean u)^2 ≤ ∫ x, D s x ∂μ := by
    have h := variance_nonneg (fun x => F s x - G x) μ
    rw [variance_eq_sub (X := fun x => F s x - G x) ((hF s).sub hG), integral_sub (hi s) (hG.integrable (by norm_num)),
      hGe] at h
    exact sub_nonneg.mp h
  have h1 : finiteMean (fun s => u s ^ 2) - finiteMean u ^ 2 ≤
      b * finiteMean (fun s => ∫ x, Q s x ∂μ) := by
    rw [← average_variance]
    refine (finiteMean_mono hJ).trans ?_
    rw [← integral_average D hD, ← integral_average Q hQ, ← integral_const_mul]
    exact integral_mono (integrable_average D hD) ((integrable_average Q hQ).const_mul _) hS
  have h2 : finiteMean (fun s => ∫ x, F s x ^ 2 ∂μ) - finiteMean (fun s => u s ^ 2) ≤
      a * finiteMean (fun s => ∫ x, Q s x ∂μ) := by
    have hv := finiteMean_mono hX
    simp only [variance_eq_sub (hF _), Pi.pow_apply, finiteMean, sum_sub_distrib,
      ← mul_sum, sub_div, mul_div_assoc] at hv
    exact hv
  rw [add_mul, ← sub_add_sub_cancel _ (finiteMean fun s => u s ^ 2)]
  exact add_le_add h2 h1
end SomeBounds.PermutationSymmetrization
