import SomeBounds.Decoupling.ScalarTangent.ConditionalDifference
import SomeBounds.Decoupling.ScalarTangent.PeakTerminal
import SomeBounds.Decoupling.TangentProducts

/-!
# Splitting a fresh seed

The two sequences of split seeds each have the original product law.
Knowing their marginal laws suffices when bounding the terminal loss
of the difference by the two individual losses.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval
open scoped ENNReal
namespace SomeBounds.Decoupling.Travel
open Tangent Tangent.Pair TangentGrowth Products SmallTail

universe u
variable {Ω : Type u} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
  {P : Measure Ω} {D Y : ℕ → Ω → ℝ} {F : ℕ → Ω → I → ℝ} {ψ : I → I × I} {Φ : ℝ → ℝ}

lemma symmetric_draw (h : ∀ i, Draw P (ℱ i) (D i) (F i))
    (hψ : MeasurePreserving ψ volume seeds₂) (i : ℕ) (z : Ω × Seeds) :
    IdentDistrib (newDifference ψ F i z) (-newDifference ψ F i z) volume volume := by
  have hs := (h i).meas_section z.1
  let f := fun p : I × I => F i z.1 p.1 - F i z.1 p.2
  have hm : Measurable f := (hs.comp measurable_fst).sub (hs.comp measurable_snd)
  have hw : MeasurePreserving (Prod.swap ∘ ψ) volume seeds₂ :=
    Measure.measurePreserving_swap.comp hψ
  have he : -newDifference ψ F i z = f ∘ (Prod.swap ∘ ψ) := by
    funext u
    exact neg_sub _ _
  rw [he]
  change IdentDistrib (f ∘ ψ) _ _ _
  refine ⟨(hm.comp hψ.measurable).aemeasurable,(hm.comp hw.measurable).aemeasurable,?_⟩
  rw [← Measure.map_map hm hψ.measurable,← Measure.map_map hm hw.measurable,hψ.map_eq,hw.map_eq]

def stream (f : I → I) (u : Seeds) : Seeds := fun i => f (u i)

lemma stream_law {f : I → I} (hf : MeasurePreserving f volume volume) :
    MeasurePreserving (stream f) uniforms uniforms := by
  have hi : iIndepFun (fun i (u : Seeds) => f (u i)) uniforms :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I))
      (X := fun _ => f) fun _ => hf.measurable
  have hm (i : ℕ) : Measurable (fun u : Seeds => f (u i)) :=
    hf.measurable.comp (measurable_pi_apply i)
  have he (i : ℕ) : uniforms.map (fun u : Seeds => f (u i)) = volume :=
    (hf.comp (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) i)).map_eq
  refine ⟨measurable_pi_iff.mpr hm,?_⟩
  exact (hi.map_fun_eq_infinitePi_map hm).trans (congrArg Measure.infinitePi (funext he))

def projectSeed (f : I → I) : (Ω × Seeds) × Seeds → Ω × Seeds :=
  Prod.map Prod.fst (stream f)

lemma project_law (P : Measure Ω) {f : I → I} (hf : MeasurePreserving f volume volume) :
    MeasurePreserving (projectSeed f) ((P.prod uniforms).prod uniforms) (P.prod uniforms) := by
  have hu := stream_law hf
  refine ⟨measurable_fst.prodMap hu.measurable,?_⟩
  rw [projectSeed,← Measure.map_prod_map _ _ measurable_fst hu.measurable,marginal,hu.map_eq]

lemma pull_cost {S : Type*} [MeasurableSpace S] {Q : Measure S} {f : S → Ω} {M : Ω → ℝ}
    (hf : MeasurePreserving f Q P) (hm : Measurable M) (hc : Measurable Φ) :
    cost Q Φ (M ∘ f) = cost P Φ M := by
  have he := lintegral_map (μ := Q) (hc.comp hm).ennreal_ofReal hf.measurable
  rw [hf.map_eq] at he
  exact he.symm

lemma tangent_cost [IsProbabilityMeasure P] {q : ℕ → Set ℝ → Ω → ℝ≥0∞}
    (r : Rectangles P ℱ D Y q) (h : ∀ i, Draw P (ℱ i) (D i) (F i))
    (hc : Measurable Φ) (n : ℕ) :
    cost P Φ (last Y n) = cost (P.prod uniforms) Φ (last (copy F) n) := by
  let f := fun v : Fin n → ℝ => ENNReal.ofReal (Φ |∑ i, v i|)
  have hm : Measurable f :=
    (hc.comp (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i).abs).ennreal_ofReal
  have eq := ((same_vector r h n).comp hm).lintegral_eq
  have he {X : Type u} (V : ℕ → X → ℝ) :
      f ∘ vector V n = fun x => ENNReal.ofReal (Φ (last V n x)) := by
    funext x
    change ENNReal.ofReal (Φ |∑ i : Fin n, V i.val x|) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => V j x)]
    rfl
  rw [he Y,he (copy F)] at eq
  exact eq

end SomeBounds.Decoupling.Travel
end
