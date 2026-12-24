import SomeBounds.Concentration.PermutationLoss

/-!
# Countable convex comparison under a uniform permutation
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace SomeBounds.PermutationSymmetrization
open IndependentProcesses
variable {K R Ω : Type*} [Fintype K] [Nonempty K] [MeasurableSpace R]
  [MeasurableSpace Ω] {Pr : Measure Ω} {n : ℕ}

def upperLoss (Pr : Measure Ω) (φ : ℝ → ℝ) (A : K → ℕ → Fin n → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ⨆ m : ℕ, ENNReal.ofReal (φ (max (⨆ q : K × Fin (m + 1),
    Pn fun i => A q.1 q.2 i ω) 0)) ∂Pr

theorem compare_rank_countable [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hn : 2 ≤ n)
    (μ : Measure (Fin n → R)) (ν : Measure (Equiv.Perm (Fin n))) [IsProbabilityMeasure ν]
    (ρ : Measure (Fin n → Fin n)) [IsProbabilityMeasure ρ] (hν : FlatLaw ν) (hρ : FlatLaw ρ)
    (W : Ω → Fin n → R) (π : Ω → Equiv.Perm (Fin n)) (r : Ω → Fin n → Fin n)
    (hl : MeasurePreserving (fun ω => (W ω, π ω)) Pr (μ.prod ν))
    (hr : MeasurePreserving (fun ω => (W ω, r ω)) Pr (μ.prod ρ))
    (A : K → ℕ → Fin n → Fin n → R → ℝ) (hm : ∀ k j i u, Measurable (A k j i u))
    (φ : ℝ → ℝ) (hc : ConvexOn ℝ (Set.Ici 0) φ) (hmono : MonotoneOn φ (Set.Ici 0))
    (hp : ∀ y, 0 ≤ y → 0 ≤ φ y)
    {L : ℝ≥0∞}
    (h : ∀ b : Bool, upperLoss Pr φ (fun k j i ω =>
      (sgn b * (2 * cD)) * A k j i (r ω i) (W ω i)) ≤ L) :
    upperLoss Pr φ (fun k j i ω => A k j i (π ω i) (W ω i)) ≤ L := by
  let X (k : K) (j : ℕ) (i : Fin n) (ω : Ω) := A k j i (π ω i) (W ω i)
  have hX (k : K) (j : ℕ) (i : Fin n) : Measurable (X k j i) := by
    have hh : Measurable (fun x : (Fin n → R) × Equiv.Perm (Fin n) => A k j i (x.2 i) (x.1 i)) :=
      measurable_from_prod_countable_left fun σ => (hm k j i (σ i)).comp (measurable_pi_apply i)
    exact hh.comp hl.measurable
  obtain ⟨hcv, hmo⟩ := extend_convex φ hc hmono
  have hφ := (continuousOn_univ.mp (hcv.continuousOn isOpen_univ)).measurable
  let B (m : ℕ) (ω : Ω) := ENNReal.ofReal (φ (max (⨆ q : K × Fin (m + 1),
    Pn fun i => X q.1 q.2 i ω) 0))
  have hmB (m : ℕ) : Measurable (B m) :=
    ENNReal.measurable_ofReal.comp (hφ.comp (measurable_supPn fun q i => hX q.1 q.2 i))
  have hmon : Monotone B := by
    intro m l hml ω
    refine ENNReal.ofReal_le_ofReal (hmo (ciSup_le fun q => ?_))
    exact le_ciSup (f := fun r : K × Fin (l + 1) => Pn fun i => X r.1 r.2 i ω)
      (Set.finite_range _).bddAbove (q.1, ⟨q.2, by have := q.2.isLt; omega⟩)
  change (∫⁻ ω, ⨆ m, B m ω ∂Pr) ≤ L
  rw [lintegral_iSup hmB hmon]
  refine iSup_le fun m => ?_
  refine compare_rank_loss hn μ ν ρ hν hρ W π r hl hr
    (fun q : K × Fin (m + 1) => A q.1 q.2) (fun q => hm q.1 q.2)
    (fun y => φ (max y 0)) hcv hmo (fun y => ?_) (fun y => hp _ (le_max_right _ _))
    (fun b => ?_)
  · simp only [max_self]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_max_right y 0)) (le_max_right y 0)
  refine le_trans (lintegral_mono fun ω => ?_) (h b)
  exact le_iSup (fun l : ℕ => ENNReal.ofReal (φ (max (⨆ q : K × Fin (l + 1),
    Pn fun i => (sgn b * (2 * cD)) * A q.1 q.2 i (r ω i) (W ω i)) 0))) m

end SomeBounds.PermutationSymmetrization
