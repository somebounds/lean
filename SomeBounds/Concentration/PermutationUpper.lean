import SomeBounds.Concentration.PermutationReference

/-!
# One-sided symmetrization for binary functions of the ranks
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace SomeBounds.PermutationSymmetrization
open IndependentProcesses
variable {K R Ω : Type*} [Fintype K] [Nonempty K] [MeasurableSpace R]
  [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {n : ℕ}

def centered (Pr : Measure Ω) (X : K → ℕ → Fin n → Ω → ℝ) (k : K) (j : ℕ) (i : Fin n)
    (ω : Ω) := X k j i ω - ∫ z, X k j i z ∂Pr

theorem upper_permutation [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hn : 2 ≤ n)
    (μ : Measure (Fin n → R)) (ν : Measure (Equiv.Perm (Fin n))) [IsProbabilityMeasure ν]
    (ρ : Measure (Fin n → Fin n)) [IsProbabilityMeasure ρ] (hν : FlatLaw ν) (hρ : FlatLaw ρ)
    (W : Ω → Fin n → R) (π : Ω → Equiv.Perm (Fin n)) (r : Ω → Fin n → Fin n)
    (hl : MeasurePreserving (fun ω => (W ω, π ω)) Pr (μ.prod ν))
    (hr : MeasurePreserving (fun ω => (W ω, r ω)) Pr (μ.prod ρ))
    (d : K → Fin n → Bool)
    (hind : iIndepFun (fun i ω => (W ω i, fun k => d k (r ω i))) Pr)
    (same : ∀ i k, Pr.map (fun ω => (W ω i, d k (r ω i))) =
      Pr.map (fun ω => (W ω i, d k (π ω i))))
    (ψ : Fin n → K → ℕ → R → Bool → ℝ) (c : Fin n → K → ℕ → ℝ)
    (hm : ∀ i k j, Measurable fun p : R × Bool => ψ i k j p.1 p.2)
    (hi : ∀ i k j, Integrable (fun ω => ψ i k j (W ω i) (d k (π ω i))) Pr)
    (φ : ℝ → ℝ) (hc : ConvexOn ℝ (Set.Ici 0) φ) (hmono : MonotoneOn φ (Set.Ici 0))
    (hp : ∀ y, 0 ≤ y → 0 ≤ φ y) :
    upperLoss Pr φ (centered Pr fun k j i ω => ψ i k j (W ω i) (d k (π ω i))) ≤
    signCost Pr φ (fun k j i ω => ψ i k j (W ω i) (d k (r ω i)) - c i k j) := by
  let w (i : Fin n) (ω : Ω) := W ω i
  let Y (k : K) (i : Fin n) (ω : Ω) := d k (π ω i)
  let Z (k : K) (i : Fin n) (ω : Ω) := d k (r ω i)
  have hw i : Measurable (w i) := (measurable_pi_apply i).comp hl.measurable.fst
  have hy k i : Measurable (Y k i) :=
    (measurable_of_countable (fun σ : Equiv.Perm (Fin n) => d k (σ i))).comp hl.measurable.snd
  have hz k i : Measurable (Z k i) :=
    (measurable_of_countable (d k)).comp ((measurable_pi_apply i).comp hr.measurable.snd)
  have hi' (i k j) : Integrable (fun ω => ψ i k j (w i ω) (Z k i ω)) Pr := by
    have hx := (integrable_map_measure (hm i k j).aestronglyMeasurable
      ((hw i).prodMk (hy k i)).aemeasurable).mpr (hi i k j)
    apply (integrable_map_measure (hm i k j).aestronglyMeasurable
      ((hw i).prodMk (hz k i)).aemeasurable).mp
    exact (same i k).symm ▸ hx
  let e (i : Fin n) (k : K) (j : ℕ) := ∫ z, ψ i k j (W z i) (d k (π z i)) ∂Pr
  have he (i k j) : (∫ z, ψ i k j (w i z) (Z k i z) ∂Pr) = e i k j := by
    have h := congrArg (fun law => ∫ x : R × Bool, ψ i k j x.1 x.2 ∂law) (same i k)
    rw [integral_map ((hw i).prodMk (hz k i)).aemeasurable (hm i k j).aestronglyMeasurable,
      integral_map ((hw i).prodMk (hy k i)).aemeasurable (hm i k j).aestronglyMeasurable] at h
    exact h
  let A (k : K) (j : ℕ) (i v : Fin n) (x : R) := ψ i k j x (d k v) - e i k j
  refine compare_rank_countable hn μ ν ρ hν hρ W π r hl hr A
    (fun k j i v => ((hm i k j).comp (measurable_id.prodMk measurable_const)).sub measurable_const)
    φ hc hmono hp fun b => ?_
  have hs := reference_sign w Z hw hz hind ψ c hm hi' φ hc hmono hp b
  simp only [he] at hs
  exact hs

end SomeBounds.PermutationSymmetrization
