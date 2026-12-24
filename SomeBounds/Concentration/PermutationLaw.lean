import SomeBounds.Concentration.PermutationEnvelope

/-!
# Evaluation under the product law of the data and uniform ranks
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
noncomputable section
namespace SomeBounds.PermutationSymmetrization
open IndependentProcesses

section
variable {S X : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {ν : Measure S} [IsProbabilityMeasure ν] [MeasurableSpace X] {μ : Measure X}

/-- Equal mass on every element of a finite space. -/
def FlatLaw (ν : Measure S) : Prop := ∀ s, ν {s} = (Fintype.card S : ℝ≥0∞)⁻¹

omit [MeasurableSingletonClass S] [IsProbabilityMeasure ν] in
lemma FlatLaw.pos (h : FlatLaw ν) (s : S) : ν {s} ≠ 0 := by
  rw [h s]
  exact ENNReal.inv_ne_zero.mpr (by finiteness)

lemma FlatLaw.integral (h : FlatLaw ν) (f : S → ℝ) :
    (∫ s, f s ∂ν) = finiteMean f := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, h _, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← mul_sum, finiteMean, div_eq_inv_mul]

lemma FlatLaw.prod_integral [SFinite μ] (h : FlatLaw ν) {f : X × S → ℝ}
    (hf : Integrable f (μ.prod ν)) :
    (∫ z, f z ∂μ.prod ν) = finiteMean (fun s => ∫ x, f (x,s) ∂μ) := by
  rw [integral_prod_symm _ hf, h.integral]

end
variable {R T Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
  [MeasurableSpace R] [Fintype T] [Nonempty T] {n : ℕ}

/-- The finite-class bound under an arbitrary realization of the product law.
The array may already include subtracted expectations. -/
theorem variance_permuted_finite [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hn : 0 < n) (P : Fin n → Measure R)
    [∀ i, IsProbabilityMeasure (P i)] (ν : Measure (Equiv.Perm (Fin n))) [IsProbabilityMeasure ν]
    (hν : FlatLaw ν) (W : Ω → Fin n → R) (π : Ω → (Equiv.Perm (Fin n)))
    (hlaw : MeasurePreserving (fun ω => (W ω, π ω)) Pr ((Measure.pi P).prod ν))
    (A : T → Fin n → Fin n → R → ℝ) (c : T → Fin n → ℝ)
    (hm : ∀ t i j, Measurable (A t i j))
    (hQ : Integrable (fun ω => ⨆ t, Pn fun i => (A t i (π ω i) (W ω i) - c t i)^2) Pr) :
    variance (fun ω => ⨆ t, Pn fun i => A t i (π ω i) (W ω i)) Pr ≤
      12 / n * ∫ ω, ⨆ t, Pn fun i => (A t i (π ω i) (W ω i) - c t i)^2 ∂Pr := by
  let μ := Measure.pi P
  let F (z : (Fin n → R) × (Equiv.Perm (Fin n))) := processMax (fun t i => A t i (z.2 i)) z.1
  let Q (z : (Fin n → R) × (Equiv.Perm (Fin n))) := squareMax (fun t i => A t i (z.2 i)) c z.1
  have mf : Measurable F := measurable_from_prod_countable_left fun σ =>
    measurable_supPn fun t i => (hm t i (σ i)).comp (measurable_pi_apply i)
  have mq : Measurable Q := measurable_from_prod_countable_left fun σ =>
    measurable_supPn fun t i =>
      (((hm t i (σ i)).comp (measurable_pi_apply i)).sub measurable_const).pow_const 2
  have iq : Integrable Q (μ.prod ν) := by
    rw [← hlaw.map_eq]
    exact (integrable_map_measure mq.aestronglyMeasurable hlaw.aemeasurable).mpr hQ
  have iq' (σ : (Equiv.Perm (Fin n))) : Integrable (squareMax (fun t i => A t i (σ i)) c) μ :=
    ae_iff_of_countable.mp iq.prod_left_ae σ (hν.pos σ)
  have lf : MemLp F 2 (μ.prod ν) := by
    apply (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr
    refine (integrable_prod_iff' ((mf.pow_const 2).aestronglyMeasurable)).mpr
      ⟨Eventually.of_forall fun σ => ?_, Integrable.of_finite⟩
    exact (processMax_memLp _ c (fun t i => hm t i (σ i)) (iq' σ)).integrable_sq
  change variance (fun ω => F (W ω, π ω)) Pr ≤
    12 / n * ∫ ω, Q (W ω, π ω) ∂Pr
  have qe : (∫ ω, Q (W ω, π ω) ∂Pr) = ∫ z, Q z ∂μ.prod ν := by
    rw [← integral_map hlaw.aemeasurable mq.aestronglyMeasurable, hlaw.map_eq]
  rw [hlaw.variance_fun_comp mf.aemeasurable, qe, variance_eq_sub lf,
    hν.prod_integral (lf.integrable (by norm_num)), hν.prod_integral iq]
  change (∫ z, F z ^ 2 ∂μ.prod ν) - _ ≤ _
  rw [hν.prod_integral lf.integrable_sq]
  exact variance_random_rows hn P A c hm iq'

end SomeBounds.PermutationSymmetrization
