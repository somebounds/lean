import SomeBounds.Decoupling.StoppedGrowth.BlockSelection
import SomeBounds.Decoupling.StoppedGrowth.BlockFinish

/-!
# Sampling a stopped martingale at deterministic block times
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {E H : Type*} [MeasurableSpace E] [Fintype H] {h b n : ℕ}
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (Fin h ⊕ H → E) → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → E} {T : Ω → ℕ} {k : ℕ} {f : (Fin k → E) → ℝ}

open ProbabilityTheory

omit [IsProbabilityMeasure μ] in
lemma Source.reached (hx : Source P μ X)
    (ht : IsStoppingTime (StoppedU.past hx.obs) (fun ω => (T ω : WithTop ℕ))) :
    ReachedBy X T := by
  intro b
  obtain ⟨A,ha,he⟩ := hx.event (ht.measurableSet_ge b)
  refine ⟨A,ha,fun ω => ?_⟩
  change b ≤ T ω ↔ ω ∈ sample X b ⁻¹' A
  rw [he]
  exact WithTop.coe_le_coe.symm

lemma measurable_stop {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (ht : IsStoppingTime ℱ (fun ω => (T ω : WithTop ℕ))) : Measurable T := by
  apply measurable_to_countable'
  intro i
  have he := ℱ.le i _ (ht.measurableSet_eq i)
  have hh : T ⁻¹' {i} = {ω | (T ω : WithTop ℕ) = ↑i} := by
    ext ω
    exact WithTop.coe_eq_coe.symm
  rw [hh]
  exact he

def endpointFiltration (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq j := ℱ (grid j)
  mono' := fun _ _ hij => ℱ.mono (grid_mono.monotone hij)
  le' j := ℱ.le (grid j)

omit [MeasurableSpace Ω] in
lemma stopped_eq {M : ℕ → Ω → ℝ} {j : ℕ} :
    stoppedProcess M (fun ω => (T ω : WithTop ℕ)) j =
      (fun ω => M (min (T ω) j) ω) := by
  funext ω
  change M (min (j : WithTop ℕ) ↑(T ω)).untopA ω = _
  rcases le_total (T ω) j with h|h
  · rw [min_eq_left h,min_eq_right (show (T ω : WithTop ℕ) ≤ ↑j from WithTop.coe_le_coe.mpr h)]
    rfl
  rw [min_eq_right h,min_eq_left (show (j : WithTop ℕ) ≤ ↑(T ω) from WithTop.coe_le_coe.mpr h)]
  rfl

variable [IsProbabilityMeasure P]

lemma stopped_martingale {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (ht : IsStoppingTime ℱ (fun ω => (T ω : WithTop ℕ)))
    {M : ℕ → Ω → ℝ} (hm : Martingale M ℱ P) :
    Martingale (fun j ω => M (min (T ω) j) ω) ℱ P := by
  let τ := fun ω => (T ω : WithTop ℕ)
  have ha := (hm.neg.submartingale.stoppedProcess ht).neg
  change Supermartingale (- - (stoppedProcess M τ)) ℱ P at ha
  rw [neg_neg] at ha
  have he : stoppedProcess M τ = fun j ω => M (min (T ω) j) ω :=
    funext fun _ => stopped_eq
  rw [← he]
  exact martingale_iff.mpr ⟨ha,hm.submartingale.stoppedProcess ht⟩

omit [MeasurableSpace E] in
lemma at_endpoints {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (ht : IsStoppingTime ℱ (fun ω => (T ω : WithTop ℕ)))
    (hm : Martingale (stat X f) ℱ P) :
    Martingale (ends T X f) (endpointFiltration ℱ) P := by
  have hh := stopped_martingale ht hm
  exact ⟨fun j => hh.1 (grid j),fun _ _ h => hh.2 _ _ (grid_mono.monotone h)⟩

omit [MeasurableSpace E] [IsProbabilityMeasure P] in
lemma endpoints_lp {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (ht : IsStoppingTime ℱ (fun ω => (T ω : WithTop ℕ)))
    (hl : ∀ n, MemLp (stat X f n) (ENNReal.ofReal p) P) (j : ℕ) :
    MemLp (ends T X f j) (ENNReal.ofReal p) P := by
  have he := memLp_stoppedValue ((isStoppingTime_const ℱ (grid j)).min ht)
    hl (N := grid j) (fun ω => min_le_left _ _)
  change MemLp (stoppedProcess (stat X f) (fun ω => (T ω : WithTop ℕ)) (grid j)) _ _ at he
  rw [stopped_eq] at he
  exact he

end SomeBounds.Decoupling.StoppedBlocks
end
