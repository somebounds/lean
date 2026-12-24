import SomeBounds.Decoupling.ScalarTangent.ActiveProduct
import SomeBounds.Decoupling.ProductDraws

/-!
# An exponential factor and its conditional mean

The conditional law comes from a draw on the unit interval.
Fixing the original outcome leaves a product of uniforms, to
which the independent small-tail estimate applies.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Function unitInterval
open scoped ENNReal Classical
namespace SomeBounds.Decoupling.Travel
open SmallTail Products Tangent

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
  {P : Measure Ω} {D : ℕ → Ω → ℝ} {F : ℕ → Ω → I → ℝ} {L t s : ℝ}

def sample (F : ℕ → Ω → I → ℝ) (ω : Ω) (i : ℕ) (u : Seeds) := F i ω (u i)

def tail (F : ℕ → Ω → I → ℝ) (L : ℝ) (n : ℕ) (ω : Ω) :=
  uniforms.real (event (sample F ω) L n)

def loss (L t : ℝ) (_ : ℕ) (x : ℝ) := ENNReal.ofReal (exp (t * clip L x))

lemma loss_meas (L t : ℝ) (i : ℕ) : Measurable (loss L t i) :=
  ((clip_meas L).const_mul t).exp.ennreal_ofReal

variable (h : ∀ i, Draw P (ℱ i) (D i) (F i))
include h

lemma sample_meas (ω : Ω) (i : ℕ) : Measurable (sample F ω i) :=
  ((h i).meas_section ω).comp (measurable_pi_apply i)

lemma independence (ω : Ω) : iIndepFun (sample F ω) uniforms :=
  iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I))
    (X := fun i => F i ω) fun i => (h i).meas_section ω

lemma sample_symm (hy : ∀ i ω, IdentDistrib (F i ω) (-F i ω) volume volume)
    (ω : Ω) (i : ℕ) :
    IdentDistrib (sample F ω i) (-sample F ω i) uniforms uniforms := by
  have he : uniforms.map (fun u : Seeds => u i) = volume :=
    Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure I)) i
  have hm := sample_meas h ω i
  refine ⟨hm.aemeasurable,hm.neg.aemeasurable,?_⟩
  change uniforms.map (F i ω ∘ fun u : Seeds => u i) =
    uniforms.map ((-F i ω) ∘ fun u : Seeds => u i)
  rw [← Measure.map_map ((h i).meas_section ω) (measurable_pi_apply i),
    ← Measure.map_map ((h i).meas_section ω).neg (measurable_pi_apply i),he]
  exact (hy i ω).map_eq

lemma loss_mean (hL : 0 ≤ L) (t : ℝ) (ω : Ω) (i : ℕ) :
    mean F (loss L t) i ω = ENNReal.ofReal (moment uniforms (sample F ω) L t i) := by
  have he : uniforms.map (fun u : Seeds => u i) = volume :=
    Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure I)) i
  have hm := (loss_meas L t i).comp ((h i).meas_section ω)
  have hl := lintegral_map (μ := uniforms) hm (measurable_pi_apply i)
  rw [he] at hl
  have hi : Integrable (fun u => exp (t * clip L (sample F ω i u))) uniforms := by
    refine (integrable_const (exp (|t| * (2*L)))).mono'
      (((clip_meas L).comp (sample_meas h ω i)).const_mul t).exp.aestronglyMeasurable ?_
    exact ae_of_all _ (exp_bound (Z := fun j => clip L ∘ sample F ω j)
      (fun j u => clip_bound hL (sample F ω j u)) t i)
  exact hl.trans (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)).symm

lemma meet (hy : ∀ i ω, IdentDistrib (F i ω) (-F i ω) volume volume)
    (hL : 0 ≤ L) (hs : |t| * L ≤ s) (n : ℕ) (ω : Ω)
    (hb : ω ∈ event D L n) (hu : tail F L n ω * exp (3*s) ≤ 1/2)
    (hx : 7*s ≤ t * path (selected D L) n ω) :
    ω ∈ good D L s n (factor D L t) (mean F (loss L t)) := by
  refine ⟨⟨hb,?_⟩,small_product (sample_meas h ω) (independence h ω)
    (sample_symm h hy ω) hL hs n hu D ω (loss_mean h hL t ω)⟩
  rw [Set.mem_ofPred_eq,actual]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hx)

lemma tail_meas (L : ℝ) (n : ℕ) : Measurable (tail F L n) := by
  have he : MeasurableSet (event (copy F) L n) :=
    (enlarged ℱ).le n _ (event_known (fun i => draw_meas (h i)) L n)
  exact (measurable_measure_prodMk_left he).ennreal_toReal

lemma tail_int [IsProbabilityMeasure P] (L : ℝ) (n : ℕ) :
    Integrable (tail F L n) P :=
  (integrable_const (1:ℝ)).mono' (tail_meas h L n).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (show 0 ≤ tail F L n ω from
      measureReal_nonneg)).le.trans measureReal_le_one)

lemma integral_tail [IsProbabilityMeasure P] (L : ℝ) (n : ℕ) :
    (∫ ω, tail F L n ω ∂P) = (P.prod uniforms).real (event (copy F) L n) := by
  have he : MeasurableSet (event (copy F) L n) :=
    (enlarged ℱ).le n _ (event_known (fun i => draw_meas (h i)) L n)
  rw [Measure.real,Measure.prod_apply he,integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω => show 0 ≤ tail F L n ω from measureReal_nonneg)
    (tail_meas h L n).aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr fun ω =>
    ENNReal.ofReal_toReal (measure_ne_top uniforms (event (sample F ω) L n)))

end SomeBounds.Decoupling.Travel
end
