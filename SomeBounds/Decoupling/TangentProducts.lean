import SomeBounds.Decoupling.ProductExp

/-! The product inequality for any tangent companion with the conditional
independence property. Only probabilities of measurable rectangles are used. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval
open scoped ENNReal

namespace SomeBounds.Decoupling.Products
open Tangent
variable {Ω E : Type*} {m : MeasurableSpace Ω} [mE : MeasurableSpace E]
  {P : Measure Ω} {ℱ : Filtration ℕ m} {d Y : ℕ → Ω → E}
  {F : ℕ → Ω → I → E} {q : ℕ → Set E → Ω → ℝ≥0∞}

/-- The conditional law of d given the past and the rectangle formula for Y.
The latter is the integral of its conditional product probabilities. -/
structure Rectangles (P : Measure Ω) (ℱ : Filtration ℕ m) (d Y : ℕ → Ω → E)
    (q : ℕ → Set E → Ω → ℝ≥0∞) : Prop where
  md : ∀ i, Measurable[ℱ (i+1)] (d i)
  my : ∀ i, Measurable (Y i)
  known : ∀ i s, MeasurableSet s → Measurable[ℱ i] (q i s)
  law : ∀ i s, MeasurableSet s → ∀ t, MeasurableSet[ℱ i] t →
    (∫⁻ ω in t, q i s ω ∂P) = P (t ∩ d i ⁻¹' s)
  joint : ∀ n (s : Fin n → Set E), (∀ i, MeasurableSet (s i)) →
    P (⋂ i : Fin n, Y i.val ⁻¹' s i) = ∫⁻ ω, ∏ i : Fin n, q i.val (s i) ω ∂P

def vector (d : ℕ → Ω → E) (n : ℕ) (ω : Ω) (i : Fin n) := d i.val ω

variable [IsProbabilityMeasure P] (r : Rectangles P ℱ d Y q)
include r

lemma same_chance (h : ∀ i, Draw P (ℱ i) (d i) (F i))
    (i : ℕ) {s : Set E} (hs : MeasurableSet s) :
    q i s =ᵐ[P] fun ω => uniforms ((fun u : Seeds => F i ω (u i)) ⁻¹' s) := by
  have hm := (h i).meas_prob hs
  have hq := r.known i s hs
  have he : q i s =ᵐ[P] fun ω => volume (F i ω ⁻¹' s) := by
    refine ae_eq_of_ae_eq_trim (hm := ℱ.le i)
      (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hq hm ?_)
    intro t ht _
    rw [setLIntegral_trim (ℱ.le i) hq ht,setLIntegral_trim (ℱ.le i) hm ht]
    exact (r.law i s hs t ht).trans ((h i).law hs ht).symm
  filter_upwards [he] with ω hw
  have hu : uniforms.map (fun u : Seeds => u i) = volume :=
    Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure I)) i
  change q i s ω = uniforms ((fun u : Seeds => u i) ⁻¹' (F i ω ⁻¹' s))
  rw [← Measure.map_apply (measurable_pi_apply i) ((h i).meas_section ω hs),hu,hw]

theorem same_vector (h : ∀ i, Draw P (ℱ i) (d i) (F i)) (n : ℕ) :
    IdentDistrib (vector Y n) (vector (copy F) n) P (P.prod uniforms) := by
  have my : Measurable (vector Y n) := Measurable.of_eval fun i : Fin n => r.my i.val
  have mc : Measurable (vector (copy F) n) := Measurable.of_eval fun i : Fin n =>
    (draw_meas (h i.val)).mono ((enlarged ℱ).le _) le_rfl
  refine ⟨my.aemeasurable,mc.aemeasurable,?_⟩
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s,hs,rfl⟩
    have hm (i : Fin n) : MeasurableSet (s i) := hs i (mem_univ i)
    have hs' := MeasurableSet.univ_pi hm
    have hpre : vector Y n ⁻¹' univ.pi s = ⋂ i : Fin n, Y i.val ⁻¹' s i := by
      ext ω; simp [vector,Set.mem_pi]
    rw [Measure.map_apply my hs',Measure.map_apply mc hs',hpre,r.joint n s hm,
      Measure.prod_apply (mc hs')]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr (fun i : Fin n => same_chance r h i.val (hm i))] with ω hw
    have hu : iIndepFun (fun i (u : Seeds) => F i ω (u i)) uniforms :=
      iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I))
        (X := fun i => F i ω) fun i => (h i).meas_section ω
    have hi := hu.precomp (show Injective (Fin.val : Fin n → ℕ) from Fin.val_injective)
    have eq := hi.measure_inter_preimage_eq_mul Finset.univ (sets := s) (fun i _ => hm i)
    have hsec : Prod.mk ω ⁻¹' (vector (copy F) n ⁻¹' univ.pi s) =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)), (fun u : Seeds => F i.val ω (u i.val)) ⁻¹' s i := by
      ext u; simp [vector,copy,Set.mem_pi]
    rw [hsec,eq]
    exact Finset.prod_congr rfl fun i _ => hw i
  · rw [Measure.map_apply my MeasurableSet.univ,Measure.map_apply mc MeasurableSet.univ]
    simp

variable [StandardBorelSpace E] [Nonempty E]

theorem any_product {g : ℕ → E → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) (n : ℕ) :
    (∫⁻ ω, prefixProduct (fun i => g i ∘ d i) n ω ^ (1/2 : ℝ) ∂P) ≤
      (∫⁻ ω, prefixProduct (fun i => g i ∘ Y i) n ω ∂P) ^ (1/2 : ℝ) := by
  obtain ⟨F,h,_⟩ := construct (P := P) r.md
  have hm : Measurable (fun v : Fin n → E => ∏ i, g i.val (v i)) :=
    Finset.measurable_fun_prod Finset.univ fun (i : Fin n) _ => (hg i.val).comp (measurable_pi_apply i)
  have eq := ((same_vector r h n).comp hm).lintegral_eq
  have he : (∫⁻ ω, prefixProduct (fun i => g i ∘ Y i) n ω ∂P) =
      ∫⁻ z, prefixProduct (fun i => g i ∘ copy F i) n z ∂P.prod uniforms := by
    simp only [prefixProduct,Finset.prod_range]
    exact eq
  rw [he]
  exact split_product h r.md hg n

theorem any_exponential {f : ℕ → E → ℝ} (hf : ∀ i, Measurable (f i)) (t : ℝ) (n : ℕ) :
    (∫⁻ ω, laplace t (fun i => f i ∘ d i) n ω ∂P) ≤
      (∫⁻ ω, laplace (2*t) (fun i => f i ∘ Y i) n ω ∂P) ^ (1/2 : ℝ) := by
  let g := fun i x => ENNReal.ofReal (Real.exp (2*t*f i x))
  have hg (i) : Measurable (g i) := ((hf i).const_mul (2*t)).exp.ennreal_ofReal
  have hx (ω) : prefixProduct (fun i => g i ∘ d i) n ω ^ (1/2 : ℝ) =
      laplace t (fun i => f i ∘ d i) n ω := by
    rw [← laplace_half t (fun i => f i ∘ d i) n ω,
      ← laplace_eq (2*t) (fun i => f i ∘ d i) n ω]
    rfl
  have hy (z) : prefixProduct (fun i => g i ∘ Y i) n z =
      laplace (2*t) (fun i => f i ∘ Y i) n z :=
    laplace_eq (2*t) (fun i => f i ∘ Y i) n z
  simpa only [hx,hy] using any_product r hg n

end SomeBounds.Decoupling.Products
end
