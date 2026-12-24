import SomeBounds.Concentration.PermutationAssignment
import SomeBounds.Concentration.PermutationMarginals

/-!
# Symmetrization for permuted assignments

Ranks use `Fin n`, so the indicator `j ≤ k` selects the first `k.val + 1`
positions. All cutoffs use a single permutation and the same reference vector.
Only the two joint laws with the data are used. No assumption on the coupling
between the reference and the permutation is needed.

Applying the permutation comparison directly to the population-centered
array gives the symmetrization constant 2cD.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace SomeBounds.Symmetrizable
open PermutationSymmetrization
variable {Ω R K : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
  [Fintype K] [Nonempty K] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {n : ℕ}

/-- Uniform permutation sampling, with independent uniform reference ranks.
The cutoffs may be repeated, and the last cutoff treats all units. -/
theorem permuted_assignment [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hn : 2 ≤ n)
    (W : Fin n → Ω → R) (π : Ω → Equiv.Perm (Fin n)) (r : Fin n → Ω → Fin n)
    (hW : ∀ i, Measurable (W i)) (hπ : Measurable π) (hr : ∀ i, Measurable (r i))
    (indW : iIndepFun W Pr) (indr : iIndepFun r Pr)
    (iwπ : IndepFun (fun ω i => W i ω) π Pr)
    (iwr : IndepFun (fun ω i => W i ω) (fun ω i => r i ω) Pr)
    (uniformπ : FlatLaw (Pr.map π)) (ξ : Measure (Fin n)) [IsProbabilityMeasure ξ]
    (uniformξ : FlatLaw ξ) (uniformr : ∀ i, Pr.map (r i) = ξ) (cut : K → Fin n) :
    AssignmentFamily Pr W (fun k i ω => decide (π ω i ≤ cut k))
      (fun k i ω => decide (r i ω ≤ cut k)) (2 * cD) 12 := by
  let P (i : Fin n) := Pr.map (W i)
  let ν := Pr.map π
  let ρ := Measure.pi fun _ : Fin n => ξ
  have hP (i : Fin n) : IsProbabilityMeasure (P i) :=
    (Measure.isProbabilityMeasure_map_iff (hW i).aemeasurable).2 inferInstance
  have hnν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  let w (ω : Ω) (i : Fin n) := W i ω
  let v (ω : Ω) (i : Fin n) := r i ω
  have mw : Measurable w := measurable_pi_iff.mpr hW
  have mv : Measurable v := measurable_pi_iff.mpr hr
  have lw : Pr.map w = Measure.pi P := indW.map_fun_eq_pi_map fun i => (hW i).aemeasurable
  have lv : Pr.map v = ρ := by
    have eq := indr.map_fun_eq_pi_map fun i => (hr i).aemeasurable
    simpa only [uniformr] using eq
  have hl : MeasurePreserving (fun ω => (w ω, π ω)) Pr ((Measure.pi P).prod ν) := by
    refine ⟨mw.prodMk hπ, ?_⟩
    rw [← lw]
    exact iwπ.map_prod_eq_prod_map_map mw.aemeasurable hπ.aemeasurable
  have href : MeasurePreserving (fun ω => (w ω, v ω)) Pr ((Measure.pi P).prod ρ) := by
    refine ⟨mw.prodMk mv, ?_⟩
    rw [← lw, ← lv]
    exact iwr.map_prod_eq_prod_map_map mw.aemeasurable mv.aemeasurable
  let d (k : K) (j : Fin n) := decide (j ≤ cut k)
  have hd k : Measurable (d k) := measurable_of_countable _
  refine assignment_of_laws hn P ν ρ uniformπ (flat_draws uniformξ) w π v hl href d ?_ ?_
  · exact (independent_pairs P ξ w v href).comp (fun _ p => (p.1,fun k => d k p.2))
      fun _ => measurable_fst.prodMk (measurable_pi_iff.mpr fun k => (hd k).comp measurable_snd)
  intro i k
  let e (σ : Equiv.Perm (Fin n)) := σ i
  have me : Measurable e := measurable_of_countable _
  have lπ : Pr.map (e ∘ π) = ξ := by
    rw [← Measure.map_map me hπ]
    exact permutation_marginal (by omega) uniformπ uniformξ i
  have h1 : IndepFun (W i) (d k ∘ r i) Pr :=
    iwr.comp (measurable_pi_apply i) ((hd k).comp (measurable_pi_apply i))
  have h2 : IndepFun (W i) (d k ∘ (e ∘ π)) Pr :=
    iwπ.comp (measurable_pi_apply i) ((hd k).comp me)
  have eq : Pr.map (d k ∘ r i) = Pr.map (d k ∘ (e ∘ π)) := by
    rw [← Measure.map_map (hd k) (hr i), ← Measure.map_map (hd k) (me.comp hπ),
      lπ, uniformr i]
  exact (h1.map_prod_eq_prod_map_map (hW i).aemeasurable
    ((hd k).comp (hr i)).aemeasurable).trans ((congrArg (Measure.prod (Pr.map (W i))) eq).trans
      (h2.map_prod_eq_prod_map_map (hW i).aemeasurable
        ((hd k).comp (me.comp hπ)).aemeasurable).symm)

end SomeBounds.Symmetrizable
