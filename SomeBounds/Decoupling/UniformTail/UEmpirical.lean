import SomeBounds.Decoupling.UniformTail.UAlgebra

/-!
# Empirical frequencies with a measurable test on a single kernel
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {m b k N j : ℕ} {S H : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] {g : (Fin m → S) → ℝ}
    {h : H → (Fin m → S) → ℝ} {t q : ℝ}

def one (g : (Fin m → S) → ℝ) (T : Set ℝ) (A : Finset (Fin N)) (x : Fin N → S) :=
  if ordinary A (entries g x) ∈ T then (1:ℝ) else 0

lemma one_law (hg : Measurable g) {T : Set ℝ} (hT : MeasurableSet T)
    {A : Finset (Fin N)} (ha : A ∈ level (Fin N) j) :
    Integrable (one g T A) (law (Fin N) ν) ∧
    (∫ x, one g T A x ∂law (Fin N) ν) = (law (Fin j) ν).real (sumOn j g ⁻¹' T) := by
  let u := A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have hp := select_law ν u
  have hs : Measurable (sumOn A.card g) :=
    Finset.measurable_fun_sum _ fun i _ =>
      hg.comp (Measurable.of_eval fun l => measurable_pi_apply (i l))
  have he := hs hT
  have eq : one g T A = ((fun x : Fin N → S => x ∘ u) ⁻¹' (sumOn A.card g ⁻¹' T)).indicator
      (fun _ => (1:ℝ)) := by
    ext x
    simp only [one,ordinary_extract,Set.indicator,Set.mem_preimage]
    rfl
  rw [eq]
  refine ⟨(integrable_const _).indicator (hp.measurable he),?_⟩
  rw [integral_indicator_const _ (hp.measurable he),smul_eq_mul,mul_one,
    hp.measureReal_preimage he.nullMeasurableSet,on_level.mp ha]

def empirical (N j : ℕ) (g : (Fin m → S) → ℝ) (T : Set ℝ) (x : Fin N → S) :=
  freq j (fun A => ordinary A (entries g x) ∈ T)

theorem mean_law (hg : Measurable g) {T : Set ℝ} (hT : MeasurableSet T) (hj : j ≤ N) :
    Integrable (empirical N j g T) (law (Fin N) ν) ∧
    (∫ x, empirical N j g T x ∂law (Fin N) ν) = (law (Fin j) ν).real (sumOn j g ⁻¹' T) := by
  have hi : ∀ A ∈ level (Fin N) j, Integrable (one g T A) (law (Fin N) ν) :=
    fun _ ha => (one_law ν hg hT ha).1
  have hh := integrable_finsetSum _ hi
  have he : empirical N j g T = fun x =>
      (∑ A ∈ level (Fin N) j, one g T A x) / C N j := by
    ext x
    rw [empirical,freq,avg,Fintype.card_fin]
    congr 1
  rw [he]
  refine ⟨hh.div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ hi,sum_congr rfl (fun _ ha => (one_law ν hg hT ha).2),
    sum_const,nsmul_eq_mul,level_size,Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (Cpos hj).ne'

end SomeBounds.Decoupling.UniformTail
end
