import SomeBounds.Concentration.IndependentProcesses
import SomeBounds.Concentration.PermutationVariance

/-!
# Variance with random rows and random ranks

After fixing the ranks, the offsets in the row functions are the original
population means. They need not center the functions under the conditional law.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
noncomputable section
namespace SomeBounds.PermutationSymmetrization
open IndependentProcesses
variable {R T : Type*} [MeasurableSpace R] [Fintype T] [Nonempty T] {n : ℕ}

def processMax (G : T → Fin n → R → ℝ) (x : Fin n → R) : ℝ :=
  ⨆ t, Pn fun i => G t i (x i)

def squareMax (G : T → Fin n → R → ℝ) (c : T → Fin n → ℝ) (x : Fin n → R) : ℝ :=
  ⨆ t, Pn fun i => (G t i (x i) - c t i)^2

lemma processMax_memLp {μ : Measure (Fin n → R)} [IsProbabilityMeasure μ]
    (G : T → Fin n → R → ℝ) (c : T → Fin n → ℝ) (hm : ∀ t i, Measurable (G t i))
    (hQ : Integrable (squareMax G c) μ) : MemLp (processMax G) 2 μ := by
  have hFm : Measurable (processMax G) :=
    measurable_supPn fun t i => (hm t i).comp (measurable_pi_apply i)
  refine (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).mpr ?_
  let B := ∑ t, (Pn (c t))^2
  refine ((hQ.add (integrable_const B)).const_mul 2).mono'
    (hFm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  obtain ⟨t,ht⟩ := exists_eq_ciSup_of_finite (f := fun t => Pn fun i => G t i (x i))
  change ‖(processMax G x)^2‖ ≤ 2 * (squareMax G c x + B)
  rw [Real.norm_of_nonneg (sq_nonneg _), processMax, ← ht]
  have hb : (Pn (c t))^2 ≤ B :=
    single_le_sum (f := fun t => (Pn (c t))^2) (fun _ _ => sq_nonneg _) (mem_univ t)
  have hq : (Pn (fun i => G t i (x i)) - Pn (c t))^2 ≤ squareMax G c x := by
    rw [show Pn (fun i => G t i (x i)) - Pn (c t) = Pn fun i => G t i (x i) - c t i by
      simp only [Pn, sum_sub_distrib, sub_div]]
    exact (Pn_sq_le _).trans (le_ciSup (f := fun t => Pn fun i => (G t i (x i) - c t i)^2)
      (Set.finite_range _).bddAbove t)
  nlinarith [sq_nonneg (Pn (fun i => G t i (x i)) - 2 * Pn (c t))]

/-- A square envelope around any fixed center controls the conditional row variance. -/
theorem independent_max_variance (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (G : T → Fin n → R → ℝ) (c : T → Fin n → ℝ) (hm : ∀ t i, Measurable (G t i))
    (hQ : Integrable (squareMax G c) (Measure.pi P)) :
    variance (processMax G) (Measure.pi P) ≤ 4 / n * ∫ x, squareMax G c x ∂Measure.pi P := by
  classical
  let μ := Measure.pi P
  let ν := Measure.pi fun i => (P i).prod (P i)
  let F := processMax G
  have hFm : Measurable F := measurable_supPn fun t i => (hm t i).comp (measurable_pi_apply i)
  have hFL := processMax_memLp G c hm hQ
  -- (a) one-sided Efron–Stein on paired coordinates
  have es := PositiveReplacement.variance_le_paired P F hFL
  let f : Fin n → (Fin n → R × R) → ℝ := fun i q =>
    (max (F (fun j => (q j).1) - F (Function.update (fun j => (q j).1) i (q i).2)) 0) ^ 2
  have hfst : Measurable fun q : Fin n → R × R => fun j => (q j).1 :=
    measurable_pi_iff.mpr fun j => measurable_fst.comp (measurable_pi_apply j)
  have hfm (i : Fin n) : Measurable (f i) := by
    have hu : Measurable fun q : Fin n → R × R => Function.update (fun j => (q j).1) i (q i).2 :=
      measurable_update'.comp (hfst.prodMk (measurable_snd.comp (measurable_pi_apply i)))
    exact (((hFm.comp hfst).sub (hFm.comp hu)).max measurable_const).pow_const 2
  have hf0 (i : Fin n) (q : Fin n → R × R) : 0 ≤ f i q := sq_nonneg _
  have stepA : ENNReal.ofReal (variance F μ) ≤ ∫⁻ q, ∑ i, ENNReal.ofReal (f i q) ∂ν := by
    rw [lintegral_finsetSum (f := fun i q => ENNReal.ofReal (f i q)) _
      fun i _ => ENNReal.measurable_ofReal.comp (hfm i)]
    calc ENNReal.ofReal (variance F μ) ≤ ENNReal.ofReal (∑ i, ∫ q, f i q ∂ν) :=
          ENNReal.ofReal_le_ofReal es
      _ = ∑ i, ENNReal.ofReal (∫ q, f i q ∂ν) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg (hf0 i)
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hf0 i))
            (hfm i).aestronglyMeasurable]
          exact ENNReal.ofReal_toReal_le

  have hpf : MeasurePreserving (fun (q : Fin n → R × R) i => (q i).1) ν μ :=
    measurePreserving_pi _ _ fun i => measurePreserving_fst
  have hps : MeasurePreserving (fun (q : Fin n → R × R) i => (q i).2) ν μ :=
    measurePreserving_pi _ _ fun i => measurePreserving_snd

  let B (q : Fin n → R × R) := 2 / (n:ℝ) *
    (squareMax G c (fun i => (q i).1) + squareMax G c (fun i => (q i).2))
  have hq (x) (t) : (Pn fun i => (G t i (x i) - c t i)^2) ≤ squareMax G c x :=
    le_ciSup (f := fun t => Pn fun i => (G t i (x i) - c t i)^2) (Set.finite_range _).bddAbove t
  have pq x : 0 ≤ squareMax G c x := iSup_Pn_nonneg _ fun _ _ => sq_nonneg _
  have point (q : Fin n → R × R) : (∑ i, f i q) ≤ B q := by
    let x i := (q i).1
    let y i := (q i).2
    refine (replacement_sum G x y).trans ?_
    change _ ≤ 2 / (n:ℝ) * (squareMax G c x + squareMax G c y)
    rw [show (2:ℝ) / n = 1 / (n:ℝ) * 2 by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left (ciSup_le fun t => ?_) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hq x t) (hq y t)) (by norm_num))
    unfold Pn
    rw [← add_div, ← sum_add_distrib, ← mul_div_assoc, mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
    rcases le_total (G t i (x i) - G t i (y i)) 0 with l|l
    · rw [max_eq_right l]; norm_num; positivity
    rw [max_eq_left l]
    nlinarith [sq_nonneg (G t i (x i) + G t i (y i) - 2 * c t i)]
  have b0 q : 0 ≤ B q := mul_nonneg (by positivity) (add_nonneg (pq _) (pq _))
  have bi : Integrable B ν := ((hpf.integrable_comp_of_integrable hQ).add
    (hps.integrable_comp_of_integrable hQ)).const_mul _
  have mQ : Measurable (squareMax G c) := measurable_supPn fun t i =>
    (((hm t i).comp (measurable_pi_apply i)).sub measurable_const).pow_const _
  have be : (∫ q, B q ∂ν) = 4 / n * ∫ x, squareMax G c x ∂μ := by
    unfold B
    have i1 : Integrable (fun q => squareMax G c fun i => (q i).1) ν :=
      hpf.integrable_comp_of_integrable hQ
    have i2 : Integrable (fun q => squareMax G c fun i => (q i).2) ν :=
      hps.integrable_comp_of_integrable hQ
    rw [integral_const_mul, integral_add i1 i2]
    rw [← integral_map hpf.measurable.aemeasurable mQ.aestronglyMeasurable,
      ← integral_map hps.measurable.aemeasurable mQ.aestronglyMeasurable,
      hpf.map_eq, hps.map_eq]
    ring
  rw [← be]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg b0)).mp
  rw [ofReal_integral_eq_lintegral_ofReal bi (Eventually.of_forall b0)]
  refine stepA.trans (lintegral_mono fun q => ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hf0 i q]
  exact ENNReal.ofReal_le_ofReal (point q)

end SomeBounds.PermutationSymmetrization
