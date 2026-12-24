import SomeBounds.Concentration.PermutationLaw

/-!
# Marginals of uniform ranks and independence of paired draws
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace SomeBounds.PermutationSymmetrization
variable {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R] {Pr : Measure Ω}
  [IsProbabilityMeasure Pr] {n : ℕ}

lemma permutation_marginal [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hn : 0 < n)
    {ν : Measure (Equiv.Perm (Fin n))} [IsProbabilityMeasure ν]
    {ξ : Measure (Fin n)} [IsProbabilityMeasure ξ] (hν : FlatLaw ν) (hξ : FlatLaw ξ) (i : Fin n) :
    ν.map (fun σ => σ i) = ξ := by
  let f (σ : Equiv.Perm (Fin n)) := σ i
  have mf : Measurable f := measurable_of_countable _
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
  change ν.map f = ξ
  apply Measure.ext
  intro s hs
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  rw [← integral_indicator_one hs, ← integral_indicator_one hs,
    integral_map mf.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    hν.integral, hξ.integral]
  unfold finiteMean f
  rw [Coupling.perm_apply_sum hn i (s.indicator (1 : Fin n → ℝ)), Fintype.card_fin]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
  field_simp

lemma flat_draws {ξ : Measure (Fin n)} [IsProbabilityMeasure ξ] (hξ : FlatLaw ξ) :
    FlatLaw (Measure.pi fun _ : Fin n => ξ) := by
  intro f
  simp only [Measure.pi_singleton, hξ _, Finset.prod_const, card_univ, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow]
  rw [← ENNReal.rpow_natCast, ENNReal.inv_rpow, ENNReal.rpow_natCast]

lemma independent_pairs (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ξ : Measure (Fin n)) [IsProbabilityMeasure ξ] (W : Ω → Fin n → R) (r : Ω → Fin n → Fin n)
    (hr : MeasurePreserving (fun ω => (W ω, r ω)) Pr
      ((Measure.pi P).prod (Measure.pi fun _ => ξ))) :
    iIndepFun (fun i ω => (W ω i, r ω i)) Pr := by
  let Y (ω : Ω) (i : Fin n) := (W ω i, r ω i)
  let Q (i : Fin n) := (P i).prod ξ
  have hy : MeasurePreserving Y Pr (Measure.pi Q) :=
    (measurePreserving_arrowProdEquivProdArrow R (Fin n) (Fin n) P (fun _ => ξ)).symm.comp hr
  have ev (i : Fin n) : Pr.map (fun ω => Y ω i) = Q i :=
    ((measurePreserving_eval Q i).comp hy).map_eq
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
    ((measurable_pi_apply i).comp hy.measurable).aemeasurable)).mpr
  change Pr.map Y = Measure.pi (fun i => Pr.map fun ω => Y ω i)
  simp only [ev, hy.map_eq]

end SomeBounds.PermutationSymmetrization
