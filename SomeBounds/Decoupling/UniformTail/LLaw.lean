import SomeBounds.Decoupling.UniformTail.LCount

/-!
# The probability of a large sum on one subset
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {m b k N j : ℕ} {S H : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] {g : (Fin m → S) → ℝ}
    {h : H → (Fin m → S) → ℝ} {t q : ℝ}

def event (g : (Fin m → S) → ℝ) (t : ℝ) (j : ℕ) :=
  {x : Fin j → S | t ≤ |sumOn j g x|}

lemma measurable_event (hg : Measurable g) : MeasurableSet (event g t j) := by
  have hs : Measurable (sumOn j g) :=
    Finset.measurable_fun_sum _ fun i _ =>
      hg.comp (Measurable.of_eval fun l => measurable_pi_apply (i l))
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp hs)

def flag (A : Finset (Fin N)) (g : (Fin m → S) → ℝ) (t : ℝ) (x : Fin N → S) :=
  if t ≤ |ordinary A (entries g x)| then (1:ℝ) else 0

lemma flag_law (hg : Measurable g) {A : Finset (Fin N)} (ha : A ∈ level (Fin N) j) :
    Integrable (flag A g t) (law (Fin N) ν) ∧
    (∫ x, flag A g t x ∂law (Fin N) ν) = (law (Fin j) ν).real (event g t j) := by
  let u := A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have hp := select_law ν u
  have he := measurable_event (t := t) (j := A.card) hg
  have eq : flag A g t = ((fun x : Fin N → S => x ∘ u) ⁻¹' event g t A.card).indicator
      (fun _ => (1:ℝ)) := by
    ext x
    simp only [flag,ordinary_extract,Set.indicator,Set.mem_preimage,event,Set.mem_ofPred_eq]
    rfl
  rw [eq]
  refine ⟨(integrable_const _).indicator (hp.measurable he),?_⟩
  rw [integral_indicator_const _ (hp.measurable he),smul_eq_mul,mul_one,
    hp.measureReal_preimage he.nullMeasurableSet,on_level.mp ha]

end SomeBounds.Decoupling.OutsideWindow
end
