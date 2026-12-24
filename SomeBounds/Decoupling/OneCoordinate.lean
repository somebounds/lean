module

public import SomeBounds.Decoupling.PositiveCrossing
public import SomeBounds.Decoupling.SliceMax

/-!
# Averaging one row

The large singleton at a crossing fixes one more label. For the mean,
drop all restrictions on labels before integrating the next row.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.Low
open Rows

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {F : Finset K → (J → I → E) → ℝ} {a : Finset K} {L q : ℝ}

def replaceRow (j : J) (x : J → I → E) (y : I → E) : J → I → E :=
  draw {j} x (fun _ => y)

omit [Fintype J] [Fintype I] in
lemma replace_meas (j : J) (x : J → I → E) : Measurable (replaceRow j x) := by
  refine Measurable.of_eval fun k => ?_
  by_cases hk : k = j
  · simp only [replaceRow,draw,hk,mem_singleton,ite_true]
    exact measurable_id
  · simp only [replaceRow,draw,mem_singleton,hk,ite_false]
    exact measurable_const

lemma one_integral {f : (J → I → E) → ℝ} (hm : Measurable f) (j : J) (x : J → I → E) :
    (∫ z, f (replaceRow j x z) ∂Measure.pi (ν j)) = marginal (rows ν) {j} f x := by
  have he := measurePreserving_eval (rows ν) j
  have hh := integral_map (μ := law ν) he.measurable.aemeasurable
    (hm.comp (replace_meas j x)).aestronglyMeasurable
  rw [he.map_eq] at hh
  refine hh.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => congrArg f ?_))
  funext k
  by_cases hk : k = j <;> simp [replaceRow,draw,hk]

def restrictRow (a : Finset K) (d : J → K → I) (j : J) (s : Finset I) :=
  a.filter (fun k => d j k ∈ s)

omit [Fintype J] [Fintype I] in
lemma Bounded.positive (h : Bounded d L F) (a : Finset K) (j : J) (x : J → I → E) :
    Crossing.Positive (fun s y => F (restrictRow a d j s) (replaceRow j x y)) := by
  constructor
  · intro y
    simp [restrictRow,h.empty]
  · intro s t hst y
    exact h.mono (fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,
      hst (mem_filter.mp hk).2⟩) _
  · intro s t y
    have he : restrictRow a d j (s ∪ t) = restrictRow a d j s ∪ restrictRow a d j t := by
      ext k
      simp [restrictRow,and_or_left]
    rw [he]
    exact h.sub _ _ _
  · intro s y z hyz
    apply h.uses
    intro k hk l
    by_cases hl : l = j
    · subst l
      simpa [replaceRow,draw] using hyz (d j k) (mem_filter.mp hk).2
    simp [replaceRow,draw,hl]
  · exact fun s => (h.meas _).comp (replace_meas j x)

lemma Bounded.conditional (h : Bounded d L F) (j : J) (a : Finset K) (hq : 0 < q)
    {D : (J → I → E) → ℝ} (hm : Measurable D) (hn : ∀ x, 0 ≤ D x)
    (hu : ∀ x, D x ≤ L) (hs : ∀ i x, F (fiber a (d j) i) x ≤ D x) (x : J → I → E) :
    marginal (rows ν) {j} (fun z => F a z ^ q) x ≤ Crossing.constant q *
      (marginal (rows ν) {j} (F a) x ^ q + marginal (rows ν) {j} (fun z => D z ^ q) x) := by
  have h1 : restrictRow a d j univ = a := by simp [restrictRow]
  have h2 (i) : restrictRow a d j {i} = fiber a (d j) i := by simp [restrictRow,fiber]
  rw [← one_integral ((h.meas a).pow_const q),← one_integral (h.meas a),
    ← one_integral (hm.pow_const q)]
  simpa only [h1, Function.comp_apply] using Crossing.moment (P := ν j) (h.positive a j x)
    (D := D ∘ replaceRow j x) (fun y => hn _)
    (fun i y => by simpa only [h2, Function.comp_apply] using hs i (replaceRow j x y)) hq
    (bounded_int ((h.meas _).comp (replace_meas j x)) (fun y => h.nn _ _) (fun y => h.bound _ _))
    (bounded_int (((h.meas _).comp (replace_meas j x)).pow_const q)
      (fun y => Real.rpow_nonneg (h.nn _ _) _)
      (fun y => Real.rpow_le_rpow (h.nn _ _) (h.bound _ _) hq.le))
    (bounded_int ((hm.comp (replace_meas j x)).pow_const q)
      (fun y => Real.rpow_nonneg (hn _) _)
      (fun y => Real.rpow_le_rpow (hn _) (hu _) hq.le))

lemma Bounded.one (h : Bounded d L F) (j : J) (a : Finset K) (hq : 0 < q)
    {D : Finset K → (J → I → E) → ℝ} (hD : Bounded d L D)
    (hs : ∀ i x, F (fiber a (d j) i) x ≤ D a x) :
    cost (rows ν) q (F a) ≤ Crossing.constant q *
      (cost (rows ν) q (marginal (rows ν) {j} (F a)) + cost (rows ν) q (D a)) := by
  have hF := h.pow (ν := ν) a hq.le
  have h1 := (h.average (ν := ν) {j}).pow (ν := ν) a hq.le
  have h2 := hD.pow (ν := ν) a hq.le
  have h3 := integrated {j} (P := rows ν) h2
  have hb := integral_mono (integrated {j} (P := rows ν) hF)
    ((h1.add h3).const_mul (Crossing.constant q))
    (h.conditional j a hq (hD.meas a) (hD.nn a) (hD.bound a) hs)
  rw [integral_marginal _ hF,integral_const_mul] at hb
  simp only [Pi.add_apply] at hb
  rw [integral_add h1 h3,integral_marginal _ h2] at hb
  exact hb

def value (ν : J → I → Measure E) (d : J → K → I) (q : ℝ) (ha : a.Nonempty)
    (A R : Finset J) (F : Finset K → (J → I → E) → ℝ) :=
  cost (rows ν) q (peakAvg ν d ha A R F a)

lemma Bounded.recur (h : Bounded d L F) (ha : a.Nonempty) (j : J) (A R : Finset J)
    (hq : 0 < q) :
    value ν d q ha A R F ≤ Crossing.constant q *
      (value ν d q ha ∅ (insert j R) F + value ν d q ha (insert j A) R F) := by
  have h1 := h.peakAvg (ν := ν) ha A R
  have h2 := h.peakAvg (ν := ν) ha (insert j A) R
  have hu := h1.one (ν := ν) j a hq h2 ((h.average R).single ha A j)
  refine hu.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _)
    (zero_le_one.trans (Crossing.constant_one hq.le)))
  unfold value
  rw [peak_empty]
  have h3 := h.average (ν := ν) (insert j R)
  refine integral_mono_ae ((h1.average {j}).pow a hq.le) (h3.pow a hq.le) ?_
  filter_upwards [marginal_twice (P := rows ν) {j} R (h.int a)] with x hx
  rw [singleton_union] at hx
  refine Real.rpow_le_rpow ((h1.average {j}).nn _ _) (le_trans ?_ hx.le) hq.le
  apply integral_mono (h1.section_int a {j} x) ((h.average R).section_int a {j} x)
  intro y
  exact sup'_le ha _ fun i _ => (h.average R).mono (cell_subset _ _ _ i) _

end SomeBounds.Decoupling.LargeTerms.Low
end
