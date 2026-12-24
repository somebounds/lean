import SomeBounds.Decoupling.One
import SomeBounds.Decoupling.UniformTail.WordScore
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Analysis.SpecialFunctions.Choose

/-!
# Sampling a random list

The finite-list inequality requires no measurable rule for making pairs.
Integrate it over the list. Distinct sampled labels give the exact product
law. The proportion with a repeated label tends to zero.
-/
noncomputable section
open Function Finset MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Classical ENNReal Topology
namespace SomeBounds.Decoupling.PairLabels
open SomeBounds.Decoupling.One

variable {I L S : Type*} [Fintype I] [Fintype L] [MeasurableSpace S]
  (ν : Measure S) [IsProbabilityMeasure ν] {A B : Set (I → S)}

lemma sample_law (u : I ↪ L) :
    MeasurePreserving (fun z : L → S => z ∘ u) (law L ν) (law I ν) := by
  have hi : iIndepFun (fun a : L => fun x : L → S => x a) (law L ν) :=
    iIndepFun_pi (μ := fun _ => ν) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (u i)), ?_⟩
  have h := (hi.precomp u.injective).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (u i)).aemeasurable)
  refine h.trans (congrArg (fun Q : I → Measure S => Measure.pi Q) ?_)
  exact funext (fun i => (measurePreserving_eval (fun _ : L => ν) (u i)).map_eq)

omit [Fintype I] in
lemma sampled_gain (ha : MeasurableSet A) (hb : MeasurableSet B) (u : I → L) :
    Integrable (fun z : L → S => gain A B (z ∘ u)) (law L ν) := by
  have hm : Measurable (fun z : L → S => z ∘ u) :=
    Measurable.of_eval (fun i => measurable_pi_apply (u i))
  have h (U : Set (I → S)) (hu : MeasurableSet U) :
      Integrable (fun z : L → S => U.indicator (fun _ => (1:ℝ)) (z ∘ u)) (law L ν) := by
    apply Integrable.mono' (integrable_const (1:ℝ))
    · exact ((measurable_const.indicator hu).comp hm).aestronglyMeasurable
    apply ae_of_all
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (gain_bounds U _).1]
    exact (gain_bounds U _).2
  exact (h A ha).sub ((h B hb).const_mul 2)

lemma injective_gain (ha : MeasurableSet A) (hb : MeasurableSet B) (u : I ↪ L) :
    (∫ z, gain A B (z ∘ u) ∂law L ν) = (law I ν).real A - 2 * (law I ν).real B := by
  have hg : Measurable (gain A B) :=
    (measurable_const.indicator ha).sub ((measurable_const.indicator hb).const_mul 2)
  have hp := sample_law ν u
  rw [← integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable,hp.map_eq]
  have ia := (integrable_const (μ := law I ν) (1:ℝ)).indicator ha
  have ib := (integrable_const (μ := law I ν) (1:ℝ)).indicator hb
  unfold gain
  rw [integral_sub ia (ib.const_mul 2),integral_const_mul,
    integral_indicator ha,integral_indicator hb]
  simp

lemma distinct_bound (ha : MeasurableSet A) (hb : MeasurableSet B) (n : ℕ)
    (hd : ∀ z : Fin n → S, ∑ u : I → Fin n, gain A B (z ∘ u) ≤ 0) :
    (n.descFactorial (Fintype.card I) : ℝ) *
      ((law I ν).real A - 2 * (law I ν).real B + 2) ≤ (n:ℝ) ^ Fintype.card I * 2 := by
  let f (u : I → Fin n) := ∫ z, gain A B (z ∘ u) ∂law (Fin n) ν
  have upper : ∑ u, f u ≤ 0 := by
    unfold f
    rw [← integral_finsetSum _ (fun u _ => sampled_gain ν ha hb u)]
    exact integral_nonpos hd
  have lower (u) : 0 ≤ f u + 2 := by
    have h := integral_mono (μ := law (Fin n) ν) (integrable_const (-2:ℝ))
      (sampled_gain ν ha hb u) (fun z => gain_lower _ _ (z ∘ u))
    simpa [f,neg_le_iff_add_nonneg] using h
  have cnt : (∑ _ : I ↪ Fin n, ((law I ν).real A - 2 * (law I ν).real B + 2)) ≤
      ∑ u, (f u + 2) := by
    refine sum_le_sum_of_injOn (fun e : I ↪ Fin n => (e : I → Fin n))
      (fun x _ y _ h => Function.Embedding.ext fun i => congrFun h i)
      (subset_univ _) ?_ (fun u _ _ => lower u)
    intro e _
    exact le_of_eq (by rw [show f e = _ from injective_gain ν ha hb e])
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,nsmul_eq_mul,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow] at cnt
  exact cnt.trans (add_le_of_nonpos_left upper)

lemma remove_collisions (k : ℕ) {a : ℝ}
    (h : ∀ n : ℕ, (n.descFactorial k : ℝ) * (a+2) ≤ (n:ℝ)^k * 2) : a ≤ 0 := by
  have hz : ∀ᶠ n : ℕ in atTop, (n:ℝ)^k ≠ 0 :=
    (eventually_gt_atTop 0).mono fun n hn => by positivity
  have hr := (isEquivalent_iff_tendsto_one hz).mp (isEquivalent_descFactorial k)
  have he : 1 * (a+2) ≤ (2:ℝ) := by
    apply le_of_tendsto (hr.mul_const (a+2))
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (n.descFactorial k : ℝ) / (n:ℝ)^k * (a+2) ≤ 2
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (2:ℝ)]
    exact h n
  linarith

theorem from_lists (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hd : ∀ (n : ℕ) (z : Fin n → S), ∑ u : I → Fin n, gain A B (z ∘ u) ≤ 0) :
    law I ν A ≤ 2 * law I ν B := by
  have he := remove_collisions (Fintype.card I)
    (a := (law I ν).real A - 2*(law I ν).real B)
    (fun n => distinct_bound ν ha hb n (hd n))
  have hf : 2 * law I ν B ≠ ∞ := ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hf).mp
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,Measure.real] using sub_nonpos.mp he

end SomeBounds.Decoupling.PairLabels
end
