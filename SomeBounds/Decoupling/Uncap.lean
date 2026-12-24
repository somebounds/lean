module

public import SomeBounds.Decoupling.IterateSlices
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the bound on the positive function

Cap the value of the whole function at n. This caps every slice
simultaneously, so all conditional integrals are finite even off
the support of the remaining rows. The estimates are uniform in n.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.Low
open Rows

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {F : Finset K → (J → I → E) → ℝ} {a : Finset K} {L q : ℝ}

open Filter
open scoped Topology

structure FiniteMoment (ν : J → I → Measure E) (q : ℝ) (F : Finset K → (J → I → E) → ℝ) :
    Prop where
  nn : ∀ t x, 0 ≤ F t x
  meas : ∀ t, Measurable (F t)
  lp : ∀ t, MemLp (F t) (ENNReal.ofReal q) (law ν)

lemma FiniteMoment.peak (h : FiniteMoment ν q F) (hq : 1 ≤ q) (d : J → K → I)
    (ha : a.Nonempty) (A R : Finset J) :
    MemLp (peakAvg ν d ha A R F a) (ENNReal.ofReal q) (law ν) :=
  peak_lp (Y := fun i => marginal (rows ν) R (F (cell a d A i))) ha
    (fun _ => marginal_nn _ (h.nn _)) (fun _ => marginal_meas _ (h.meas _))
    (fun _ => marginal_lp _ hq (h.nn _) (h.meas _) (h.lp _))

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma FiniteMoment.peak_nn (h : FiniteMoment ν q F) (d : J → K → I)
    (ha : a.Nonempty) (A R : Finset J) (x : J → I → E) :
    0 ≤ peakAvg ν d ha A R F a x :=
  (marginal_nn (P := rows ν) R (h.nn (cell a d A ha.choose)) x).trans
    (one_slice (d := d) (F := fun t => marginal (rows ν) R (F t)) ha A a _ ha.choose_spec x)

lemma FiniteMoment.cost (h : FiniteMoment ν q F) (hq : 1 ≤ q) (d : J → K → I)
    (ha : a.Nonempty) (A R : Finset J) :
    Integrable (fun x => peakAvg ν d ha A R F a x ^ q) (law ν) :=
  int_power (h.peak_nn d ha A R) (zero_le_one.trans hq) (h.peak hq d ha A R)

lemma FiniteMoment.lower (h : FiniteMoment ν q F) (hq : 1 ≤ q)
    (mono : ∀ ⦃s t⦄, s ⊆ t → ∀ x, F s x ≤ F t x) (d : J → K → I)
    (ha : a.Nonempty) (A R : Finset J) :
    value ν d q ha A R F ≤ Rows.cost (rows ν) q (F a) := by
  have hi (t) := (h.lp t).integrable (ENNReal.one_le_ofReal.mpr hq)
  have hq0 := zero_le_one.trans hq
  have hb := int_power (h.nn a) hq0 (h.lp a)
  refine le_trans ?_ (integral_marginal (P := rows ν) R hb).le
  refine integral_mono_ae (h.cost hq d ha A R) (integrated R hb) ?_
  filter_upwards [marginal_power (P := rows ν) R hq (h.nn a) (h.lp a),
    draw_int (P := rows ν) R (hi a),ae_all_iff.mpr (fun i : a =>
      draw_int (P := rows ν) R (hi (cell a d A i)))] with x hx ha' hc
  refine le_trans (Real.rpow_le_rpow (h.peak_nn d ha A R x) ?_ hq0) hx
  exact sup'_le ha _ fun i hi => integral_mono (hc ⟨i,hi⟩) ha'
    (fun _ => mono (cell_subset _ _ _ _) _)

lemma Bounded.compare (h : Bounded d L F) {G : Finset K → (J → I → E) → ℝ}
    (hg : FiniteMoment ν q G) (hq : 1 ≤ q) (hle : ∀ s x, F s x ≤ G s x)
    (ha : a.Nonempty) (A R : Finset J) : value ν d q ha A R F ≤ value ν d q ha A R G := by
  have hq0 := zero_le_one.trans hq
  have hf := h.peakAvg (ν := ν) ha A R
  refine integral_mono_ae (hf.pow a hq0) (hg.cost hq d ha A R) ?_
  filter_upwards [ae_all_iff.mpr (fun i : a => draw_int (P := rows ν) R
    ((hg.lp (cell a d A i)).integrable (ENNReal.one_le_ofReal.mpr hq)))] with x hx
  refine Real.rpow_le_rpow (hf.nn a x) ?_ hq0
  refine sup'_le ha _ fun i hi => le_trans ?_ (one_slice ha A a i hi x)
  exact integral_mono (h.section_int _ R x) (hx ⟨i,hi⟩) fun _ => hle _ _

def cap (n : ℕ) (F : Finset K → (J → I → E) → ℝ) (s : Finset K) (x : J → I → E) :=
  min (F s x) (n : ℝ)

lemma FiniteMoment.limit (h : FiniteMoment ν q F) (hq : 1 ≤ q) (a : Finset K) :
    Tendsto (fun n => Rows.cost (rows ν) q (cap n F a)) atTop
      (𝓝 (Rows.cost (rows ν) q (F a))) := by
  have hq0 := zero_le_one.trans hq
  refine tendsto_integral_of_dominated_convergence (fun x => F a x ^ q)
    (fun n => (((h.meas a).min measurable_const).pow_const q).aestronglyMeasurable)
    (int_power (h.nn a) hq0 (h.lp a)) ?_ ?_
  · intro n
    refine Eventually.of_forall fun x => ?_
    have hn : 0 ≤ cap n F a x := le_min (h.nn a x) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
    exact Real.rpow_le_rpow hn (min_le_left _ _) hq0
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    obtain ⟨N,hN⟩ := exists_nat_gt (F a x)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact congrArg (fun u : ℝ => u^q) (min_eq_left
      (hN.le.trans (Nat.cast_le.mpr hn : (N:ℝ) ≤ n))).symm

theorem FiniteMoment.upper (h : FiniteMoment ν q F) (hq : 1 ≤ q)
    (hb : ∀ n : ℕ, Bounded d n (cap n F))
    (ha : a.Nonempty) {M : ℝ} (hm : 0 ≤ M)
    (hM : ∀ A, value ν d q ha A Aᶜ F ≤ M) :
    Rows.cost (rows ν) q (F a) ≤ factor (Fintype.card J) q * M := by
  refine le_of_tendsto (h.limit hq a) (Eventually.of_forall fun n => ?_)
  exact (hb n).iterate (ν := ν) ha (zero_lt_one.trans_le hq) hm fun A =>
    ((hb n).compare h hq (fun _ _ => min_le_left _ _) ha _ _).trans (hM A)

end SomeBounds.Decoupling.LargeTerms.Low
end
