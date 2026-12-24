import SomeBounds.Decoupling.ProductExp

/-! Sampling without replacement. The original draw alone deletes a population label. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval
open scoped ENNReal

namespace SomeBounds.Decoupling.Products
open Tangent

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

def remaining (d : ℕ → Ω → ι) (i : ℕ) (ω : Ω) : Finset ι :=
  Finset.univ \ Finset.univ.image (fun j : Fin i => d j.val ω)

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {P : Measure Ω} {ℱ : Filtration ℕ m} {d : ℕ → Ω → ι} {n : ℕ}

def chance (d : ℕ → Ω → ι) (i : ℕ) (a : ι) (ω : Ω) :=
  Measure.uniformOfFinset (remaining d i ω) {a}

lemma chance_meas (hd : ∀ i, Measurable[ℱ (i+1)] (d i)) (i : ℕ) (a : ι) :
    Measurable[ℱ i] (chance d i a) := by
  let _ : MeasurableSpace Ω := ℱ i
  have hm : Measurable[ℱ i] (fun ω (j : Fin i) => d j.val ω) :=
    Measurable.of_eval fun j : Fin i => (hd j.val).mono (ℱ.mono j.isLt) le_rfl
  exact (measurable_of_finite (fun v : Fin i → ι =>
    Measure.uniformOfFinset (Finset.univ \ Finset.univ.image v) {a})).comp hm

/-- The next label is uniform on those not yet observed. Only the first n draws matter. -/
structure Sample (P : Measure Ω) (ℱ : Filtration ℕ m) (d : ℕ → Ω → ι) (n : ℕ) : Prop where
  adapted : ∀ i, Measurable[ℱ (i+1)] (d i)
  law : ∀ i < n, ∀ a : ι, ∀ t : Set Ω, MeasurableSet[ℱ i] t →
    (∫⁻ ω in t, chance d i a ω ∂P) = P (t ∩ d i ⁻¹' {a})

variable [IsProbabilityMeasure P]
  (hd : Sample P ℱ d n)
include hd

theorem fresh_uniform {F : ℕ → Ω → I → ι} (h : ∀ i, Draw P (ℱ i) (d i) (F i))
    (i : ℕ) (hi : i < n) :
    ∀ᵐ ω ∂P, volume.map (F i ω) = Measure.uniformOfFinset (remaining d i ω) := by
  have same (a : ι) :
      (fun ω => volume (F i ω ⁻¹' {a})) =ᵐ[P] chance d i a := by
    have hm := (h i).meas_prob (measurableSet_singleton a)
    have hq := chance_meas hd.adapted i a
    refine ae_eq_of_ae_eq_trim (hm := ℱ.le i)
      (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm hq ?_)
    intro t ht _
    rw [setLIntegral_trim (ℱ.le i) hm ht,setLIntegral_trim (ℱ.le i) hq ht]
    exact ((h i).law (measurableSet_singleton a) ht).trans (hd.law i hi a t ht).symm
  filter_upwards [ae_all_iff.mpr same] with ω hw
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply ((h i).meas_section ω) (measurableSet_singleton a)]
  exact hw a

theorem without_replacement [StandardBorelSpace ι] [Nonempty ι] :
    ∃ F : ℕ → Ω → I → ι, (∀ i, Draw P (ℱ i) (d i) (F i)) ∧
      (∀ i < n, ∀ᵐ ω ∂P, volume.map (F i ω) = Measure.uniformOfFinset (remaining d i ω)) ∧
      ∀ f : ℕ → ι → ℝ, ∀ t : ℝ,
        (∫⁻ ω, laplace t (fun i => f i ∘ d i) n ω ∂P) ≤
          (∫⁻ z, laplace (2*t) (fun i => f i ∘ copy F i) n z ∂P.prod uniforms) ^ (1/2 : ℝ) := by
  obtain ⟨F,h,hf⟩ := exists_exponential (P := P) hd.adapted
  exact ⟨F,h,fresh_uniform hd h,fun f t => hf f (fun i => measurable_of_finite _) t n⟩

end SomeBounds.Decoupling.Products
end
