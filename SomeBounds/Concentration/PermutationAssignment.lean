import SomeBounds.Concentration.PermutationUpper
import SomeBounds.Concentration.PermutationCountable

/-!
# Assignment comparison from the two joint laws
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace SomeBounds.PermutationSymmetrization
open IndependentProcesses
variable {K R Ω : Type*} [Fintype K] [Nonempty K] [MeasurableSpace R]
  [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {n : ℕ}

private lemma abs_max {m : ℕ} (a : K → Fin (m + 1) → ℝ) :
    max (⨆ q : (K × Bool) × Fin (m + 1), sgn q.1.2 * a q.1.1 q.2) 0 =
      ⨆ q : K × Fin (m + 1), |a q.1 q.2| := by
  have e : (⨆ q : (K × Bool) × Fin (m + 1), sgn q.1.2 * a q.1.1 q.2) =
      ⨆ q : (K × Fin (m + 1)) × Bool, sgn q.2 * a q.1.1 q.1.2 := by
    apply le_antisymm
    · exact ciSup_le fun p => le_ciSup
        (f := fun q : (K × Fin (m + 1)) × Bool => sgn q.2 * a q.1.1 q.1.2)
        (Set.finite_range _).bddAbove ((p.1.1,p.2),p.1.2)
    · exact ciSup_le fun p => le_ciSup
        (f := fun q : (K × Bool) × Fin (m + 1) => sgn q.1.2 * a q.1.1 q.2)
        (Set.finite_range _).bddAbove ((p.1.1,p.2),p.1.2)
  rw [e, iSup_sgn_abs (fun q : K × Fin (m + 1) => a q.1 q.2)]
  exact max_iSup_abs _

/-- The assignments can use any binary function of a rank. -/
theorem assignment_of_laws [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hn : 2 ≤ n)
    (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (ν : Measure (Equiv.Perm (Fin n))) [IsProbabilityMeasure ν]
    (ρ : Measure (Fin n → Fin n)) [IsProbabilityMeasure ρ] (hν : FlatLaw ν) (hρ : FlatLaw ρ)
    (W : Ω → Fin n → R) (π : Ω → Equiv.Perm (Fin n)) (r : Ω → Fin n → Fin n)
    (hl : MeasurePreserving (fun ω => (W ω, π ω)) Pr ((Measure.pi P).prod ν))
    (hr : MeasurePreserving (fun ω => (W ω, r ω)) Pr ((Measure.pi P).prod ρ))
    (d : K → Fin n → Bool)
    (hind : iIndepFun (fun i ω => (W ω i, fun k => d k (r ω i))) Pr)
    (same : ∀ i k, Pr.map (fun ω => (W ω i, d k (r ω i))) =
      Pr.map (fun ω => (W ω i, d k (π ω i)))) :
    Symmetrizable.AssignmentFamily Pr (fun i ω => W ω i)
      (fun k i ω => d k (π ω i)) (fun k i ω => d k (r ω i)) (2 * cD) 12 := by
  have hw (i : Fin n) : Measurable (fun ω => W ω i) :=
    (measurable_pi_apply i).comp hl.measurable.fst
  have hy k i : Measurable (fun ω => d k (π ω i)) :=
    (measurable_of_countable (fun σ : Equiv.Perm (Fin n) => d k (σ i))).comp hl.measurable.snd
  have hz k i : Measurable (fun ω => d k (r ω i)) :=
    (measurable_of_countable (d k)).comp ((measurable_pi_apply i).comp hr.measurable.snd)
  refine ⟨by linarith [cD_ge], by norm_num, hw, hy, hz, ⟨hind,same⟩, fun ψ c hm hi => ?_⟩
  refine ⟨upper_permutation hn _ ν ρ hν hρ W π r hl hr d hind same ψ c hm hi, ?_, ?_⟩
  · intro φ hc hmono hp
    let D (k : K × Bool) := d k.1
    let Z (i : Fin n) (k : K × Bool) (j : ℕ) (x : R) (b : Bool) :=
      sgn k.2 * ψ i k.1 j x b
    let z (i : Fin n) (k : K × Bool) (j : ℕ) := sgn k.2 * c i k.1 j
    have hiD : iIndepFun (fun i ω => (W ω i, fun k => D k (r ω i))) Pr :=
      hind.comp (fun _ p => (p.1, fun k : K × Bool => p.2 k.1))
        fun _ => measurable_fst.prodMk
          (measurable_pi_iff.mpr fun k => (measurable_pi_apply k.1).comp measurable_snd)
    have cmp := upper_permutation hn _ ν ρ hν hρ W π r hl hr D hiD
      (fun i k => same i k.1) Z z
      (fun i k j => measurable_const.mul (hm i k.1 j))
      (fun i k j => (hi i k.1 j).const_mul _) φ hc hmono hp
    unfold upperLoss centered signCost at cmp
    simp only [D, Z, z, integral_const_mul, ← mul_sub, Pn_smul] at cmp
    refine le_trans (le_of_eq ?_) (cmp.trans_eq ?_)
    · refine lintegral_congr fun ω => iSup_congr fun m => ?_
      exact congrArg (fun v => ENNReal.ofReal (φ v)) (abs_max
        (fun k (j : Fin (m + 1)) => Pn fun i => ψ i k j (W ω i) (d k (π ω i)) -
          ∫ a, ψ i k j (W a i) (d k (π a i)) ∂Pr)).symm
    congr 1
    refine sum_congr rfl fun b _ => lintegral_congr fun ω => iSup_congr fun m => ?_
    have e (k : K × Bool) (j : Fin (m + 1)) : (Pn fun i => sgn (b i) *
        (sgn k.2 * (ψ i k.1 j (W ω i) (d k.1 (r ω i)) - c i k.1 j))) =
        sgn k.2 * Pn fun i => sgn (b i) * (ψ i k.1 j (W ω i) (d k.1 (r ω i)) - c i k.1 j) := by
      rw [← Pn_smul]
      congr 1
      funext i
      ring
    simp only [e]
    exact congrArg (fun v => ENNReal.ofReal (φ (2 * (2 * cD) * v))) (abs_max
      (fun k (j : Fin (m + 1)) => Pn fun i =>
        sgn (b i) * (ψ i k j (W ω i) (d k (r ω i)) - c i k j)))
  · exact variance_permuted_empirical (by omega) P ν hν W π hl
      (fun k j i u x => ψ i k j x (d k u)) (fun k j i => c i k j)
      (fun k j i u => (hm i k j).comp (measurable_id.prodMk measurable_const))
      (fun k j i => hi i k j)

end SomeBounds.PermutationSymmetrization
