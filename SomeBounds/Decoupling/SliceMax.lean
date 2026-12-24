module

public import SomeBounds.Decoupling.Rows

/-!
# Conditional maxima of subadditive sums

A slice keeps the tuples with specified labels in the rows A.
The maximum is taken after averaging the rows R. The result is
again a monotone subadditive function of the set of tuples.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.Low
open Rows

variable {J I K E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {F : Finset K → (J → I → E) → ℝ} {a : Finset K} {L q : ℝ}

/-- A bound is convenient to integrate at every fixed choice of the other rows.
It will be removed by truncating the value of the whole function. -/
structure Bounded (d : J → K → I) (L : ℝ) (F : Finset K → (J → I → E) → ℝ) : Prop where
  empty : ∀ x, F ∅ x = 0
  mono : ∀ ⦃s t⦄, s ⊆ t → ∀ x, F s x ≤ F t x
  sub : ∀ s t x, F (s ∪ t) x ≤ F s x + F t x
  uses : ∀ s x y, (∀ k ∈ s, ∀ j, x j (d j k) = y j (d j k)) → F s x = F s y
  meas : ∀ s, Measurable (F s)
  bound : ∀ s x, F s x ≤ L

omit [Fintype J] [Fintype I] in
lemma Bounded.nn (h : Bounded d L F) (s x) : 0 ≤ F s x :=
  (h.empty x).symm.le.trans (h.mono (empty_subset s) x)

lemma bounded_int {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ L) :
    Integrable f μ :=
  Integrable.mono' (integrable_const L) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (hn x)).le.trans (hu x))

lemma Bounded.int (h : Bounded d L F) (s) : Integrable (F s) (law ν) :=
  bounded_int (h.meas s) (h.nn s) (h.bound s)

lemma Bounded.pow (h : Bounded d L F) (s) (hq : 0 ≤ q) :
    Integrable (fun x => F s x ^ q) (law ν) :=
  bounded_int ((h.meas s).pow_const q) (fun x => Real.rpow_nonneg (h.nn s x) _)
    (fun x => Real.rpow_le_rpow (h.nn s x) (h.bound s x) hq)

abbrev rows (ν : J → I → Measure E) (j : J) := Measure.pi (ν j)

lemma Bounded.section_int (h : Bounded d L F) (s) (R : Finset J) (x : J → I → E) :
    Integrable (fun y => F s (draw R x y)) (law ν) :=
  bounded_int ((h.meas s).comp ((draw_law (P := rows ν) R).measurable.comp
    measurable_prodMk_left)) (fun _ => h.nn _ _) (fun _ => h.bound _ _)

lemma Bounded.average (h : Bounded d L F) (R : Finset J) :
    Bounded d L (fun t => marginal (rows ν) R (F t)) := by
  constructor
  · intro x
    simp [marginal,h.empty]
  · intro s t hst x
    exact integral_mono (h.section_int s R x) (h.section_int t R x)
      (fun _ => h.mono hst _)
  · intro s t x
    unfold marginal
    rw [← integral_add (h.section_int s R x) (h.section_int t R x)]
    exact integral_mono (h.section_int _ R x)
      ((h.section_int s R x).add (h.section_int t R x)) (fun _ => h.sub _ _ _)
  · intro t x y hxy
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun z => h.uses _ _ _ ?_
    intro k hk j
    by_cases hj : j ∈ R <;> simp [draw,hj,hxy k hk j]
  · exact fun t => marginal_meas R (h.meas t)
  · intro t x
    have hu := integral_mono (h.section_int (ν := ν) t R x) (integrable_const L)
      (fun _ => h.bound _ _)
    rw [integral_const,probReal_univ,one_smul] at hu
    exact hu

def slices (d : J → K → I) (ha : a.Nonempty) (A : Finset J)
    (F : Finset K → (J → I → E) → ℝ) (t : Finset K) (x : J → I → E) :=
  a.sup' ha (fun i => F (cell t d A i) x)

omit [Fintype J] [Fintype I] [MeasurableSpace E] in
lemma one_slice (ha : a.Nonempty) (A : Finset J) (t : Finset K) (i : K)
    (hi : i ∈ a) (x : J → I → E) : F (cell t d A i) x ≤ slices d ha A F t x :=
  le_sup' (fun i => F (cell t d A i) x) hi

omit [Fintype J] [Fintype I] in
lemma Bounded.slices (h : Bounded d L F) (ha : a.Nonempty) (A : Finset J) :
    Bounded d L (Low.slices d ha A F) := by
  constructor
  · intro x
    simp [Low.slices,cell,h.empty]
  · intro s t hst x
    refine sup'_le _ _ fun i hi => le_trans (h.mono ?_ _) (one_slice ha A t i hi x)
    exact fun k hk => mem_cell.mpr ⟨hst (mem_cell.mp hk).1,(mem_cell.mp hk).2⟩
  · intro s t x
    apply sup'_le
    intro i hi
    have eq : cell (s ∪ t) d A i = cell s d A i ∪ cell t d A i := by
      ext k
      simp only [mem_cell,mem_union,or_and_right]
    rw [eq]
    exact (h.sub _ _ _).trans (add_le_add (one_slice ha A s i hi x) (one_slice ha A t i hi x))
  · intro t x y hxy
    exact Finset.sup'_congr ha rfl fun i _ => h.uses _ _ _ fun k hk => hxy k (cell_subset _ _ _ _ hk)
  · intro t
    have he : Low.slices d ha A F t = a.sup' ha (fun i => F (cell t d A i)) := by
      funext x
      exact (Finset.sup'_apply ha _ x).symm
    rw [he]
    exact Finset.measurable_sup' ha fun i _ => h.meas _
  · exact fun t x => sup'_le _ _ fun _ _ => h.bound _ _

def peakAvg (ν : J → I → Measure E) (d : J → K → I) (ha : a.Nonempty) (A R : Finset J)
    (F : Finset K → (J → I → E) → ℝ) :=
  slices d ha A (fun t => marginal (rows ν) R (F t))

lemma Bounded.peakAvg (h : Bounded d L F) (ha : a.Nonempty) (A R : Finset J) :
    Bounded d L (Low.peakAvg ν d ha A R F) :=
  (h.average R).slices ha A

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma peak_empty (ν : J → I → Measure E) (d : J → K → I) (ha : a.Nonempty)
    (R : Finset J) (F : Finset K → (J → I → E) → ℝ) (t : Finset K) :
    peakAvg ν d ha ∅ R F t = marginal (rows ν) R (F t) := by
  funext x
  simp [peakAvg,slices,cell]

omit [Fintype J] [Fintype I] in
lemma Bounded.single (h : Bounded d L F) (ha : a.Nonempty) (A : Finset J)
    (j : J) (i : I) (x : J → I → E) :
    Low.slices d ha A F (fiber a (d j) i) x ≤ Low.slices d ha (insert j A) F a x := by
  apply sup'_le
  intro k _
  let t := cell (fiber a (d j) i) d A k
  rcases t.eq_empty_or_nonempty with he|⟨l,hl⟩
  · change F t x ≤ _
    rw [he,h.empty]
    exact (h.slices ha _).nn _ _
  refine (h.mono ?_ x).trans (one_slice ha (insert j A) a l
    (mem_filter.mp (mem_cell.mp hl).1).1 x)
  intro b hb
  obtain ⟨hb',hbA⟩ := mem_cell.mp hb
  obtain ⟨hl',hlA⟩ := mem_cell.mp hl
  refine mem_cell.mpr ⟨(mem_filter.mp hb').1,?_⟩
  intro j' hj'
  rcases mem_insert.mp hj' with rfl|hj'
  · exact (mem_filter.mp hb').2.trans (mem_filter.mp hl').2.symm
  exact (hbA _ hj').trans (hlA _ hj').symm

end SomeBounds.Decoupling.LargeTerms.Low
end
