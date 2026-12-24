import SomeBounds.Decoupling.ScalarTangent.Travel
import SomeBounds.Decoupling.ProductDraws
import SomeBounds.Decoupling.ScalarTangent.Survival

/-!
# Large jumps and the copied path

The product of the survival probabilities predicts the event
that the copied sample has no large jump. A jump of size greater
than twice the level forces a crossing at an adjacent endpoint.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Function unitInterval
open scoped ENNReal ProbabilityTheory Classical
namespace SomeBounds.Decoupling.Travel
open SmallTail Tangent Products Survival

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
  {P : Measure Ω} {D : ℕ → Ω → ℝ} {F : ℕ → Ω → I → ℝ}

def safe (L : ℝ) := {x : ℝ | |x| ≤ 2*L}

lemma safe_meas (L : ℝ) : MeasurableSet (safe L) :=
  measurableSet_le measurable_id.abs measurable_const

def staying (D : ℕ → Ω → ℝ) (L : ℝ) (i : ℕ) :=
  (D i ⁻¹' safe L).indicator (1 : Ω → ℝ)

def chance (F : ℕ → Ω → I → ℝ) (L : ℝ) (i : ℕ) (ω : Ω) :=
  (volume : Measure I).real (F i ω ⁻¹' safe L)

lemma staying_unit (D : ℕ → Ω → ℝ) (L : ℝ) (i : ℕ) (ω : Ω) :
    staying D L i ω ∈ Icc (0:ℝ) 1 := by
  by_cases h : ω ∈ D i ⁻¹' safe L <;> simp [staying,h]

lemma chance_unit (F : ℕ → Ω → I → ℝ) (L : ℝ) (i : ℕ) (ω : Ω) :
    chance F L i ω ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩

lemma all_safe (D : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) :
    (jump D L n)ᶜ = ⋂ i ∈ Finset.range n, D i ⁻¹' safe L := by
  ext ω
  simp [jump,safe]

lemma no_jump (D : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) :
    alive (staying D L) n = (jump D L n)ᶜ.indicator 1 := by
  funext ω
  by_cases hj : ω ∈ jump D L n
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hj)]
    obtain ⟨i,hi,hu⟩ := hj
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hi)
      (indicator_of_notMem (show ω ∉ D i ⁻¹' safe L from hu.not_ge) _)
  rw [indicator_of_mem (show ω ∈ (jump D L n)ᶜ from hj),Pi.one_apply]
  refine Finset.prod_eq_one fun i hi => ?_
  have hs : ω ∈ D i ⁻¹' safe L := le_of_not_gt fun h => hj ⟨i,Finset.mem_range.mp hi,h⟩
  exact indicator_of_mem hs _

lemma adjacent (D : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) : jump D L n ⊆ event D L n := by
  rintro ω ⟨i,hi,hu⟩
  by_contra he
  have hb (k) (hk : k ≤ n) : |path D k ω| ≤ L :=
    le_of_not_gt fun h => he ⟨k,hk,h⟩
  have hx : D i ω = path D (i+1) ω - path D i ω := by simp [path,Finset.sum_range_succ]
  rw [hx] at hu
  exact hu.not_ge ((abs_sub _ _).trans (by linarith [hb i hi.le,hb (i+1) hi]))

lemma real_average {f : Ω → ℝ≥0∞} (hm : Measurable f) (hf : ∀ ω, f ω ≠ ∞) (P : Measure Ω) :
    (∫ ω, (f ω).toReal ∂P) = (∫⁻ ω, f ω ∂P).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    hm.ennreal_toReal.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr fun ω => ENNReal.ofReal_toReal (hf ω))

lemma entire (L : ℝ) (n : ℕ) (md : ∀ i, Measurable (D i)) :
    MeasurableSet (jump D L n)ᶜ := by
  rw [all_safe]
  exact Finset.measurableSet_biInter _ fun i _ => md i (safe_meas L)

variable (h : ∀ i, Draw P (ℱ i) (D i) (F i))
include h

lemma chance_meas (L : ℝ) (i : ℕ) : Measurable[ℱ i] (chance F L i) :=
  ((h i).meas_prob (safe_meas L)).ennreal_toReal

lemma copied (L : ℝ) (n : ℕ) :
    (∫ ω, alive (chance F L) n ω ∂P) =
    (P.prod uniforms).real (jump (copy F) L n)ᶜ := by
  let g := fun _ : ℕ => (safe L).indicator (1 : ℝ → ℝ≥0∞)
  have hg (i) : Measurable (g i) := measurable_const.indicator (safe_meas L)
  have hm (i) : Measurable (mean F g i) := (mean_meas h hg i).mono (ℱ.le i) le_rfl
  have hi (i ω) : mean F g i ω = volume (F i ω ⁻¹' safe L) := by
    have he : (fun u => g i (F i ω u)) = (F i ω ⁻¹' safe L).indicator 1 := by
      funext u
      simp [g,Set.indicator]
    rw [mean,he,lintegral_indicator_one ((h i).meas_section ω (safe_meas L))]
  have h1 : (fun ω => (prefixProduct (mean F g) n ω).toReal) = alive (chance F L) n := by
    funext ω
    simp only [alive,chance,Measure.real,prefixProduct,ENNReal.toReal_prod,hi]
  have h2 : prefixProduct (fun i => g i ∘ copy F i) n = (jump (copy F) L n)ᶜ.indicator 1 := by
    funext z
    by_cases hj : z ∈ jump (copy F) L n
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hj)]
      obtain ⟨i,hi',hu⟩ := hj
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hi') ?_
      exact indicator_of_notMem (show copy F i z ∉ safe L from hu.not_ge) _
    rw [indicator_of_mem (show z ∈ (jump (copy F) L n)ᶜ from hj),Pi.one_apply]
    refine Finset.prod_eq_one fun i hi' => ?_
    have hs : copy F i z ∈ safe L := le_of_not_gt fun hh => hj ⟨i,Finset.mem_range.mp hi',hh⟩
    exact indicator_of_mem hs _
  have h3 : Measurable (prefixProduct (mean F g) n) :=
    Finset.measurable_fun_prod _ fun i _ => hm i
  have h4 (ω) : prefixProduct (mean F g) n ω ≠ ∞ := by
    simp only [prefixProduct,hi]
    exact ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _
  have hc (i) : Measurable (copy F i) := (draw_meas (h i)).mono ((enlarged ℱ).le _) le_rfl
  rw [← h1,real_average h3 h4,← draw_product h hg,h2,lintegral_indicator_one (entire L n hc)]
  rfl

variable [IsProbabilityMeasure P] (hd : ∀ i, Measurable[ℱ (i+1)] (D i))
include hd

lemma forecast (L : ℝ) (i : ℕ) : P[staying D L i | ℱ i] =ᵐ[P] chance F L i := by
  have hm := chance_meas h L i
  have hi := unit_int (P := P) (hm.mono (ℱ.le _) le_rfl) (chance_unit F L i)
  have hd' := (hd i).mono (ℱ.le _) le_rfl
  have hs : Measurable (staying D L i) := measurable_const.indicator (hd' (safe_meas L))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i)
    (unit_int hs (staying_unit D L i)) (fun _ _ _ => hi.integrableOn) ?_
    hm.aestronglyMeasurable).symm
  intro t ht _
  have ha := ((h i).meas_prob (safe_meas L)).mono (ℱ.le _) le_rfl
  rw [staying,integral_indicator_one (hd' (safe_meas L)),Measure.real,
    Measure.restrict_apply (hd' (safe_meas L)),inter_comm _ t,← (h i).law (safe_meas L) ht]
  exact real_average ha (fun _ => measure_ne_top _ _) _

theorem large_jump (L : ℝ) (n : ℕ) :
    P.real (jump D L n) ≤ 2 * (P.prod uniforms).real (event (copy F) L n) := by
  have md (i) := (hd i).mono (ℱ.le _) le_rfl
  have mx (i) : Measurable (staying D L i) :=
    measurable_const.indicator (md i (safe_meas L))
  have mc (i) : Measurable (copy F i) := (draw_meas (h i)).mono ((enlarged ℱ).le _) le_rfl
  have hh := first_jump (staying_unit D L) (chance_unit F L) mx
    (chance_meas h L) (forecast h hd L) n
  rw [no_jump,integral_indicator_one (entire L n md),copied h,
    measureReal_compl (MeasurableSet.compl_iff.mp (entire L n md)),
    measureReal_compl (MeasurableSet.compl_iff.mp (entire L n mc)),
    probReal_univ,probReal_univ,sub_sub_cancel,sub_sub_cancel] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (adjacent _ _ _) (measure_ne_top _ _)) (by norm_num))

end SomeBounds.Decoupling.Travel
end
