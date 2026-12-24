import SomeBounds.Decoupling.StoppedGrowth.BlockIntegrated
import SomeBounds.Decoupling.StoppedGrowth.BlockOscillation

/-!
# Read consecutive blocks from the original sequence

Independence identifies the law of an old sample followed by a fresh
block. The event of reaching the block depends on the old sample, so
its indicator restricts only the first factor.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {E H : Type*} [MeasurableSpace E] [Fintype H] {h b n : ℕ}
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (Fin h ⊕ H → E) → ℝ}

open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → E} {T : Ω → ℕ}

def sample (X : ℕ → Ω → E) (b : ℕ) (ω : Ω) (j : Fin b) := X j.val ω
def nextSample (X : ℕ → Ω → E) (b n : ℕ) (ω : Ω) (j : Fin n) := X (b+j.val) ω

structure Source (P : Measure Ω) (μ : Measure E) (X : ℕ → Ω → E) : Prop where
  draws : ∀ j, MeasurePreserving (X j) P μ
  indep : iIndepFun X P

def ReachedBy (X : ℕ → Ω → E) (T : Ω → ℕ) :=
  ∀ b, ∃ A : Set (Fin b → E), MeasurableSet A ∧ ∀ ω, b ≤ T ω ↔ sample X b ω ∈ A

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma Source.pick {I : Type*} [Fintype I] (hx : Source P μ X) (u : I → ℕ)
    (hu : Function.Injective u) :
    MeasurePreserving (fun ω i => X (u i) ω) P (iid I μ) := by
  refine ⟨Measurable.of_eval (fun i => (hx.draws (u i)).measurable),?_⟩
  have he := (hx.indep.precomp hu).map_fun_eq_pi_map
    (fun i => (hx.draws (u i)).measurable.aemeasurable)
  refine he.trans (congrArg (fun Q : I → Measure E => Measure.pi Q) ?_)
  exact funext (fun i => (hx.draws (u i)).map_eq)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma Source.sample_law (hx : Source P μ X) (b : ℕ) :
    MeasurePreserving (sample X b) P (iid (Fin b) μ) :=
  hx.pick Fin.val Fin.val_injective

omit [IsProbabilityMeasure P] in
lemma Source.both (hx : Source P μ X) (b n : ℕ) :
    MeasurePreserving (fun ω => (sample X b ω,nextSample X b n ω)) P
      ((iid (Fin b) μ).prod (iid (Fin n) μ)) := by
  let u : Fin b ⊕ Fin n → ℕ := Sum.elim Fin.val (fun j => b+j.val)
  have hi : Function.Injective u := by
    intro i j he
    cases i <;> cases j <;> simp only [u,Sum.elim_inl,Sum.elim_inr] at he
    · exact congrArg _ (Fin.ext he)
    · omega
    · omega
    exact congrArg _ (Fin.ext (by omega))
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin b ⊕ Fin n => μ)).comp (hx.pick u hi)

omit [IsProbabilityMeasure P] in
lemma Source.restricted (hx : Source P μ X) {A : Set (Fin b → E)} (ha : MeasurableSet A)
    (he : ∀ ω, b ≤ T ω ↔ sample X b ω ∈ A)
    {v : (Fin b → E) × (Fin n → E) → ℝ≥0∞} (hv : Measurable v) :
    (∫⁻ ω, if b ≤ T ω then v (sample X b ω,nextSample X b n ω) else 0 ∂P) =
    ∫⁻ z, v z ∂(((iid (Fin b) μ).restrict A).prod (iid (Fin n) μ)) := by
  let f := fun z : (Fin b → E) × (Fin n → E) => (Prod.fst ⁻¹' A).indicator v z
  have hm : Measurable f := hv.indicator (measurable_fst ha)
  have hh := (hx.both b n).lintegral_comp hm
  refine Eq.trans ?_ (hh.trans ?_)
  · refine lintegral_congr fun ω => ?_
    simp [f,Set.indicator,he]
  rw [lintegral_prod _ hm.aemeasurable,lintegral_prod _ hv.aemeasurable]
  rw [← lintegral_indicator ha]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ A <;> simp [f,Set.indicator,h]

end SomeBounds.Decoupling.StoppedBlocks
end
