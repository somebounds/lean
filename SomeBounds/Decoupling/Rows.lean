module

public import SomeBounds.Decoupling.Nonnegative
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Moment bounds for nonnegative kernels on independent rows

A tuple uses one entry from each row. To take a moment in one row,
group the tuples by the entry used there. One part averages the row.
The other keeps its entry fixed and sums over its possible labels.
-/
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.LargeTerms.Rows

variable {J I E X : Type*} {p : ℝ}

def draw (R : Finset J) (x y : J → X) (j : J) := if j ∈ R then y j else x j

section
variable [Fintype J] [MeasurableSpace X] {P : J → Measure X} [∀ j, IsProbabilityMeasure (P j)]
variable {f : (J → X) → ℝ}

lemma draw_law (R : Finset J) :
    MeasurePreserving (fun z : (J → X) × (J → X) => draw R z.1 z.2)
      ((Measure.pi P).prod (Measure.pi P)) (Measure.pi P) := by
  have h (j : J) : MeasurePreserving (fun z : X × X => if j ∈ R then z.2 else z.1)
      ((P j).prod (P j)) (P j) := by
    by_cases hj : j ∈ R
    · simp only [ite_eq_left hj]
      exact measurePreserving_snd
    · simp only [ite_eq_right hj]
      exact measurePreserving_fst
  exact (measurePreserving_pi _ _ h).comp
    (measurePreserving_arrowProdEquivProdArrow X X J P P).symm

def marginal (P : J → Measure X) (R : Finset J) (f : (J → X) → ℝ) (x : J → X) :=
  ∫ y, f (draw R x y) ∂Measure.pi P

lemma marginal_meas (R : Finset J) (hm : Measurable f) :
    Measurable (marginal P R f) :=
  ((hm.comp (draw_law (P := P) R).measurable).stronglyMeasurable.integral_prod_right').measurable

omit [∀ j, IsProbabilityMeasure (P j)] in
lemma marginal_nn (R : Finset J) (hf : ∀ x, 0 ≤ f x) (x) : 0 ≤ marginal P R f x :=
  integral_nonneg fun _ => hf _

lemma draw_int (R : Finset J) (hi : Integrable f (Measure.pi P)) :
    ∀ᵐ x ∂Measure.pi P, Integrable (fun y => f (draw R x y)) (Measure.pi P) :=
  ((draw_law R).integrable_comp_of_integrable hi).prod_right_ae

lemma integrated (R : Finset J) (hi : Integrable f (Measure.pi P)) :
    Integrable (marginal P R f) (Measure.pi P) :=
  ((draw_law R).integrable_comp_of_integrable hi).integral_prod_left

lemma integral_marginal (R : Finset J) (hi : Integrable f (Measure.pi P)) :
    (∫ x, marginal P R f x ∂Measure.pi P) = ∫ x, f x ∂Measure.pi P := by
  have h := draw_law (P := P) R
  have he := integral_prod _ (h.integrable_comp_of_integrable hi)
  refine he.symm.trans ?_
  simp only [Function.comp_def]
  rw [← integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hi.aestronglyMeasurable), h.map_eq]

lemma marginal_twice (R T : Finset J) (hi : Integrable f (Measure.pi P)) :
    marginal P R (marginal P T f) =ᵐ[Measure.pi P] marginal P (R ∪ T) f := by
  filter_upwards [draw_int (R ∪ T) hi] with x hx
  have he (y z : J → X) : draw T (draw R x y) z = draw (R ∪ T) x (draw T y z) := by
    funext j
    by_cases ht : j ∈ T <;> by_cases hr : j ∈ R <;> simp [draw,ht,hr]
  unfold marginal
  simp only [he]
  exact integral_marginal T hx

lemma draw_lp (R : Finset J) (hp : 1 ≤ p) (hi : MemLp f (ENNReal.ofReal p) (Measure.pi P)) :
    ∀ᵐ x ∂Measure.pi P, MemLp (fun y => f (draw R x y)) (ENNReal.ofReal p) (Measure.pi P) := by
  have hp0 := zero_lt_one.trans_le hp
  have hn := (ENNReal.ofReal_pos.mpr hp0).ne'
  have ha := hi.integrable (ENNReal.one_le_ofReal.mpr hp)
  filter_upwards [draw_int R ha, draw_int R hi.integrable_norm_rpow'] with x hx hn'
  exact (integrable_norm_rpow_iff hx.aestronglyMeasurable hn ENNReal.ofReal_ne_top).mp hn'

lemma marginal_power (R : Finset J) (hp : 1 ≤ p) (hf : ∀ x, 0 ≤ f x)
    (hi : MemLp f (ENNReal.ofReal p) (Measure.pi P)) :
    (fun x => marginal P R f x ^ p) ≤ᵐ[Measure.pi P] marginal P R (fun x => f x ^ p) := by
  have hp0 := zero_lt_one.trans_le hp
  filter_upwards [draw_lp R hp hi] with x hx
  exact (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const hp0.le).continuousOn
    isClosed_Ici (Filter.Eventually.of_forall fun y => hf (draw R x y))
    (hx.integrable (ENNReal.one_le_ofReal.mpr hp)) (int_power (fun y => hf _) hp0.le hx)

lemma marginal_lp (R : Finset J) (hp : 1 ≤ p) (hf : ∀ x, 0 ≤ f x) (hm : Measurable f)
    (hi : MemLp f (ENNReal.ofReal p) (Measure.pi P)) :
    MemLp (marginal P R f) (ENNReal.ofReal p) (Measure.pi P) := by
  have hp0 := zero_lt_one.trans_le hp
  have hn := (ENNReal.ofReal_pos.mpr hp0).ne'
  have ha := (marginal_meas (P := P) R hm)
  refine (integrable_norm_rpow_iff ha.aestronglyMeasurable hn ENNReal.ofReal_ne_top).mp ?_
  simp only [Real.norm_of_nonneg (marginal_nn R hf _), ENNReal.toReal_ofReal hp0.le]
  refine Integrable.mono' (integrated R (int_power hf hp0.le hi))
    (ha.pow_const p).aestronglyMeasurable ?_
  filter_upwards [marginal_power R hp hf hi] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (marginal_nn R hf _) _)]
  exact hx

lemma marginal_row {K : Type*} (s : Finset K) (R : Finset J) {H : K → (J → X) → ℝ}
    (hi : ∀ k, Integrable (H k) (Measure.pi P)) :
    marginal P R (row s H) =ᵐ[Measure.pi P] row s (fun k => marginal P R (H k)) := by
  filter_upwards [ae_all_iff.mpr (fun k : s => draw_int R (hi k))] with x hx
  exact integral_finsetSum s (f := fun k y => H k (draw R x y)) (fun k hk => hx ⟨k,hk⟩)

def cost (P : J → Measure X) (p : ℝ) (f : (J → X) → ℝ) : ℝ :=
  ∫ x, f x ^ p ∂Measure.pi P

lemma one_row [Fintype I] [Nonempty I] (j : J) (hp : 1 < p) {Y : I → (J → X) → ℝ}
    (hn : ∀ i x, 0 ≤ Y i x) (hm : ∀ i, Measurable (Y i))
    (hi : ∀ i, MemLp (Y i) (ENNReal.ofReal p) (Measure.pi P))
    (hind : ∀ x, iIndepFun (fun i y => Y i (draw {j} x y)) (Measure.pi P)) :
    cost P p (row univ Y) ≤ (2 * Real.exp 1)^p *
      (cost P p (marginal P {j} (row univ Y)) + p^p * ∑ i, cost P p (Y i)) := by
  have hp0 := zero_lt_one.trans hp
  have hs : MemLp (row univ Y) (ENNReal.ofReal p) (Measure.pi P) :=
    memLp_finsetSum univ (fun i _ => hi i)
  have hsm : Measurable (row univ Y) := Finset.measurable_fun_sum univ fun i _ => hm i
  have hSN := row_nn hn (univ : Finset I)
  have h1 := int_power hSN hp0.le hs
  have h2 := int_power (marginal_nn {j} hSN) hp0.le (marginal_lp {j} hp.le hSN hsm hs)
  have h3 (i) := int_power (hn i) hp0.le (hi i)
  let C := fun i => marginal P {j} (fun x => Y i x ^ p)
  have hc (i) : Integrable (C i) (Measure.pi P) := integrated {j} (h3 i)
  have h4 := integrable_finsetSum univ (fun i _ => hc i)
  have hle : (∫ x, marginal P {j} (fun y => row univ Y y ^ p) x ∂Measure.pi P) ≤
      ∫ x, (2 * Real.exp 1)^p * ((marginal P {j} (row univ Y) x)^p +
        p^p * ∑ i, C i x) ∂Measure.pi P := by
    refine integral_mono_ae (integrated {j} h1) ((h2.add (h4.const_mul _)).const_mul _) ?_
    filter_upwards [ae_all_iff.mpr (fun i => draw_lp {j} hp.le (hi i))] with x hx
    exact row_powers univ_nonempty hp (fun i y => hn i _)
      (fun i => (hm i).comp ((draw_law (P := P) {j}).measurable.comp measurable_prodMk_left))
      hx (hind x)
  rw [integral_marginal _ h1,integral_const_mul,integral_add h2 (h4.const_mul _),
    integral_const_mul,integral_finsetSum _ (fun i _ => hc i)] at hle
  have he (i) : (∫ x, C i x ∂Measure.pi P) = cost P p (Y i) := integral_marginal _ (h3 i)
  simp only [he] at hle
  exact hle

end

variable {K : Type*}

def fiber (a : Finset K) (d : K → I) (i : I) := a.filter (fun k => d k = i)

def cell (a : Finset K) (d : J → K → I) (B : Finset J) (i : K) :=
  a.filter (fun k => ∀ j ∈ B, d j k = d j i)

lemma mem_cell {a : Finset K} {d : J → K → I} {B : Finset J} {i k : K} :
    k ∈ cell a d B i ↔ k ∈ a ∧ ∀ j ∈ B, d j k = d j i := mem_filter

lemma cell_subset (a : Finset K) (d : J → K → I) (B : Finset J) (i : K) :
    cell a d B i ⊆ a := filter_subset _ _

lemma split_cells (a : Finset K) (d : J → K → I) (B : Finset J) (j : J) (i : K) :
    cell a d (insert j B) i = cell (fiber a (d j) (d j i)) d B i := by
  ext k
  simp [cell,fiber,and_assoc]

lemma sum_fibers [Fintype I] (a : Finset K) (d : K → I) (F : K → ℝ) :
    (∑ i, ∑ k ∈ fiber a d i, F k) = ∑ k ∈ a, F k := sum_fiberwise _ _ _

lemma sum_groups [Fintype I] (a : Finset K) (d : K → I) (F : K → X → ℝ) :
    row univ (fun i => row (fiber a d i) F) = row a F := by
  funext x
  exact sum_fibers a d (fun k => F k x)

variable [Fintype J] [Fintype I] [MeasurableSpace E]

abbrev law (ν : J → I → Measure E) := Measure.pi fun j => Measure.pi (ν j)

variable {ν : J → I → Measure E} [∀ j i, IsProbabilityMeasure (ν j i)]
  {d : J → K → I} {H : K → (J → I → E) → ℝ}

/-- Term k can see only entry d j k of row j. Different terms can share entries. -/
structure Array (ν : J → I → Measure E) (d : J → K → I)
    (p : ℝ) (H : K → (J → I → E) → ℝ) : Prop where
  nn : ∀ k x, 0 ≤ H k x
  meas : ∀ k, Measurable (H k)
  lp : ∀ k, MemLp (H k) (ENNReal.ofReal p) (law ν)
  uses : ∀ k x y, (∀ j, x j (d j k) = y j (d j k)) → H k x = H k y

def avg (ν : J → I → Measure E) (R : Finset J) (H : K → (J → I → E) → ℝ) (k : K) :=
  marginal (fun j => Measure.pi (ν j)) R (H k)

lemma Array.avg (h : Array ν d p H) (hp : 1 ≤ p) (R : Finset J) :
    Array ν d p (Rows.avg ν R H) := by
  refine ⟨fun k => marginal_nn R (h.nn k), fun k => marginal_meas R (h.meas k),
    fun k => marginal_lp R hp (h.nn k) (h.meas k) (h.lp k), ?_⟩
  intro k x y eq
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => h.uses k _ _ ?_
  intro j
  by_cases hj : j ∈ R <;> simp [draw,hj,eq]

lemma entry_independent (ν : J → I → Measure E) [∀ j i, IsProbabilityMeasure (ν j i)] (j : J) :
    iIndepFun (fun i (x : J → I → E) => x j i) (law ν) := by
  let P := fun j => Measure.pi (ν j)
  have he := measurePreserving_eval P j
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((measurable_pi_apply i).comp he.measurable).aemeasurable)).mpr
  refine he.map_eq.trans ?_
  have ha (i) : (law ν).map (fun x => x j i) = ν j i :=
    ((measurePreserving_eval (ν j) i).comp he).map_eq
  exact congrArg (fun Q : I → Measure E => Measure.pi Q) (funext fun i => (ha i).symm)

lemma Array.groups (h : Array ν d p H) (a : Finset K) (j : J) (x : J → I → E) :
    iIndepFun (fun i y => row (fiber a (d j) i) H (draw {j} x y)) (law ν) := by
  let put := fun z : E => draw {j} x (fun _ _ => z)
  have hm : Measurable put := by
    refine Measurable.of_eval fun l => Measurable.of_eval fun i => ?_
    by_cases hl : l = j
    · simp only [put,draw,hl,mem_singleton,ite_true]
      exact measurable_id
    · simp [put,draw,hl]
  let F := fun i z => row (fiber a (d j) i) H (put z)
  have hF (i) : Measurable (F i) :=
    Finset.measurable_fun_sum _ fun k _ => (h.meas k).comp hm
  have e : (fun i y => row (fiber a (d j) i) H (draw {j} x y)) =
      (fun i => F i ∘ (fun y : J → I → E => y j i)) := by
    funext i y
    apply sum_congr rfl
    intro k hk
    apply h.uses
    intro l
    have he := (mem_filter.mp hk).2
    by_cases hl : l = j <;> simp [put,draw,hl,he]
  rw [e]
  exact (entry_independent ν j).comp F hF

def total (ν : J → I → Measure E) (p : ℝ) (a : Finset K) (R : Finset J)
    (H : K → (J → I → E) → ℝ) : ℝ :=
  cost (fun j => Measure.pi (ν j)) p (row a (Rows.avg ν R H))

lemma Array.collapse (h : Array ν d p H) (hp : 1 < p) (a : Finset K) (j : J) (R : Finset J) :
    marginal (fun j => Measure.pi (ν j)) {j} (row a (Rows.avg ν R H)) =ᵐ[law ν]
      row a (Rows.avg ν (insert j R) H) := by
  have h1 := ENNReal.one_le_ofReal.mpr hp.le
  have hm := marginal_row a {j} (fun k => ((h.avg hp.le R).lp k).integrable h1)
  refine hm.trans ?_
  have hi (k) := marginal_twice {j} R ((h.lp k).integrable h1)
  filter_upwards [ae_all_iff.mpr fun k : a => hi k] with x hx
  exact sum_congr rfl fun k hk => by simpa only [Rows.avg,singleton_union] using hx ⟨k,hk⟩

lemma Array.split [Nonempty I] (h : Array ν d p H) (hp : 1 < p) (a : Finset K)
    (j : J) (R : Finset J) :
    total ν p a R H ≤ (2 * Real.exp 1)^p *
      (total ν p a (insert j R) H + p^p * ∑ i, total ν p (fiber a (d j) i) R H) := by
  have ha := h.avg hp.le R
  let Y := fun i => row (fiber a (d j) i) (Rows.avg ν R H)
  have hn (i) : ∀ x, 0 ≤ Y i x := row_nn ha.nn _
  have hm (i) : Measurable (Y i) := Finset.measurable_fun_sum _ fun k _ => ha.meas k
  have hi (i) : MemLp (Y i) (ENNReal.ofReal p) (law ν) :=
    memLp_finsetSum _ (fun k _ => ha.lp k)
  have hu := one_row j hp hn hm hi (ha.groups a j)
  have he : row univ Y = row a (Rows.avg ν R H) := sum_groups _ _ _
  have heq : cost (fun j => Measure.pi (ν j)) p
      (marginal (fun j => Measure.pi (ν j)) {j} (row a (Rows.avg ν R H))) =
      total ν p a (insert j R) H := by
    apply integral_congr_ae
    filter_upwards [h.collapse hp a j R] with x hx
    rw [hx]
  rw [he, heq] at hu
  exact hu

/-- Each cell of tuples agreeing on B contributes one power of its total.
Write it as a sum over the tuples so that splitting a cell needs no representatives. -/
def term (d : J → K → I) (p : ℝ) (a : Finset K) (B : Finset J)
    (F : K → X → ℝ) (i : K) (x : X) :=
  F i x * row (cell a d B i) F x ^ (p-1)

def score (ν : J → I → Measure E) (d : J → K → I) (p : ℝ)
    (a : Finset K) (B R : Finset J) (H : K → (J → I → E) → ℝ) :=
  ∑ i ∈ a, ∫ x, term d p a B (avg ν R H) i x ∂law ν

omit [Fintype I] [Fintype J] in
lemma term_sum {F : K → X → ℝ} (d : J → K → I) (hp : 1 < p)
    (hn : ∀ i x, 0 ≤ F i x) (a : Finset K) (x : X) :
    (∑ i ∈ a, term d p a ∅ F i x) = (row a F x)^p := by
  have hc (i) : cell a d ∅ i = a := by simp [cell]
  simp only [term,hc,← sum_mul]
  change row a F x * (row a F x)^(p-1) = _
  rw [← Real.rpow_one_add' (row_nn hn _ _) (by linarith), show 1+(p-1)=p by ring]

omit [Fintype I] [Fintype J] in
lemma term_bound {F : K → X → ℝ} (hp : 1 < p) (d : J → K → I)
    (hn : ∀ i x, 0 ≤ F i x) (a : Finset K) (B : Finset J) (i : K) (hi : i ∈ a) (x : X) :
    ‖term d p a B F i x‖ ≤ row a F x ^ p := by
  have h1 : F i x ≤ row a F x := single_le_sum (f := fun k => F k x) (fun j _ => hn j _) hi
  have h2 : row (cell a d B i) F x ≤ row a F x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hn j _)
  have h3 := Real.rpow_nonneg (row_nn hn (cell a d B i) x) (p-1)
  rw [term,Real.norm_of_nonneg (mul_nonneg (hn i x) h3)]
  refine (mul_le_mul h1 (Real.rpow_le_rpow (row_nn hn _ _) h2 (by linarith))
    h3 (row_nn hn _ _)).trans_eq ?_
  rw [← Real.rpow_one_add' (row_nn hn _ _) (by linarith), show 1+(p-1)=p by ring]

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma score_insert (ν : J → I → Measure E) (d : J → K → I) (p : ℝ) (a : Finset K)
    (B R : Finset J) (H : K → (J → I → E) → ℝ) (j : J) :
    score ν d p a (insert j B) R H =
      ∑ k, score ν d p (fiber a (d j) k) B R H := by
  unfold score
  rw [← sum_fibers a (d j)]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i hi
  have he := (mem_filter.mp hi).2
  simp only [term,split_cells,he]

lemma Array.term_int (h : Array ν d p H) (hp : 1 < p) (a : Finset K) (B : Finset J)
    (i : K) (hi : i ∈ a) : Integrable (term d p a B H i) (law ν) := by
  have hm : Measurable (row (cell a d B i) H) := Finset.measurable_fun_sum _ fun k _ => h.meas k
  have hs : MemLp (row a H) (ENNReal.ofReal p) (law ν) := memLp_finsetSum _ fun k _ => h.lp k
  exact Integrable.mono' (int_power (row_nn h.nn a) (zero_le_one.trans hp.le) hs)
    ((h.meas i).mul (hm.pow_const (p-1))).aestronglyMeasurable
    (Filter.Eventually.of_forall (term_bound hp d h.nn a B i hi))

lemma Array.score_empty (h : Array ν d p H) (hp : 1 < p) (a : Finset K) (R : Finset J) :
    score ν d p a ∅ R H = total ν p a R H := by
  have ha := h.avg hp.le R
  unfold score total cost
  rw [← integral_finsetSum a (fun i => ha.term_int hp a ∅ i)]
  exact integral_congr_ae (Filter.Eventually.of_forall (term_sum d hp ha.nn a))

def estimate (ν : J → I → Measure E) (d : J → K → I) (p : ℝ)
    (a : Finset K) (T R : Finset J) (H : K → (J → I → E) → ℝ) :=
  ∑ B ∈ T.powerset, (p^p)^B.card * score ν d p a B (R ∪ (T \ B)) H

lemma estimate_insert (ν : J → I → Measure E) (d : J → K → I) (p : ℝ) (a : Finset K)
    (T R : Finset J) (H : K → (J → I → E) → ℝ) (j : J) (hj : j ∉ T) :
    estimate ν d p a (insert j T) R H =
      estimate ν d p a T (insert j R) H +
      p^p * ∑ k, estimate ν d p (fiber a (d j) k) T R H := by
  unfold estimate
  rw [sum_powerset_insert hj, sum_comm (s := univ) (t := T.powerset), mul_sum]
  congr 1
  · apply sum_congr rfl
    intro B hb
    have h := notMem_mono (mem_powerset.mp hb) hj
    have he : R ∪ (insert j T \ B) = insert j R ∪ (T \ B) := by
      ext l
      by_cases hl : l = j <;> simp [hl,h]
    rw [he]
  · apply sum_congr rfl
    intro B hb
    have h := notMem_mono (mem_powerset.mp hb) hj
    have he : insert j T \ insert j B = T \ B := by
      ext l
      by_cases hl : l = j <;> simp [hl,hj]
    rw [card_insert_of_notMem h, he, score_insert, ← mul_sum, pow_succ]
    ring

lemma Array.iterate [Nonempty I] (h : Array ν d p H) (hp : 1 < p)
    (a : Finset K) (T R : Finset J) :
    total ν p a R H ≤ ((2*Real.exp 1)^p)^T.card * estimate ν d p a T R H := by
  induction T using Finset.induction_on generalizing a R with
  | empty =>
    simp only [estimate,powerset_empty,sum_singleton,sdiff_empty,union_empty,card_empty,
      pow_zero,one_mul]
    exact (h.score_empty hp a R).symm.le
  | @insert j T hj ih =>
    have hp0 := zero_lt_one.trans hp
    refine (h.split hp a j R).trans ?_
    have ha := ih a (insert j R)
    have hb := sum_le_sum (s := (univ : Finset I)) fun k _ => ih (fiber a (d j) k) R
    rw [← mul_sum] at hb
    have hc := mul_le_mul_of_nonneg_left
      (add_le_add ha (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp0.le p)))
      (show 0 ≤ (2*Real.exp 1)^p by positivity)
    refine hc.trans_eq ?_
    rw [estimate_insert _ _ _ _ _ _ _ _ hj,card_insert_of_notMem hj,pow_succ]
    ring

/-- The power sum moment estimate for a finite collection of terms on
independent rows. Labels, laws and kernels can vary with the tuple. -/
theorem Array.powers [Nonempty I] (h : Array ν d p H) (hp : 1 < p) (a : Finset K) :
    (∫ x, row a H x ^ p ∂law ν) ≤ ((2*Real.exp 1)^p)^(Fintype.card J) *
      ∑ B : Finset J, (p^p)^B.card * score ν d p a B (univ \ B) H := by
  have he : Rows.avg ν ∅ H = H := by
    funext k x
    have e (y : J → I → E) : draw (∅ : Finset J) x y = x := by funext j; simp [draw]
    simp only [Rows.avg,marginal,e,integral_const,probReal_univ,one_smul]
  have ht := h.iterate hp a univ ∅
  simpa only [total,cost,he,estimate,powerset_univ,empty_union,card_univ] using ht

section Norms
variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}

def moment (μ : Measure X) (p : ℝ) (f : X → ℝ) := (∫ x, f x ^ p ∂μ) ^ p⁻¹

omit [IsProbabilityMeasure μ] in
lemma moment_nn (hf : ∀ x, 0 ≤ f x) (μ : Measure X) (p : ℝ) : 0 ≤ moment μ p f :=
  Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hf x) _) _

omit [IsProbabilityMeasure μ] in
lemma moment_pow (hf : ∀ x, 0 ≤ f x) (hp : 0 < p) (μ : Measure X) :
    (moment μ p f)^p = ∫ x, f x ^ p ∂μ :=
  Real.rpow_inv_rpow (integral_nonneg fun x => Real.rpow_nonneg (hf x) _) hp.ne'

lemma holder (hp : 1 < p) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hm : Measurable g) (hi : MemLp f (ENNReal.ofReal p) μ) (hj : MemLp g (ENNReal.ofReal p) μ) :
    (∫ x, f x * g x^(p-1) ∂μ) ≤ moment μ p f * (moment μ p g)^(p-1) := by
  have hp0 := zero_lt_one.trans hp
  have hr := sub_pos.mpr hp
  let q := p/(p-1)
  have hq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hn (x) := Real.rpow_nonneg (hg x) (p-1)
  have he (x) : (g x ^ (p-1))^q = g x ^ p := by
    rw [← Real.rpow_mul (hg x), show (p-1)*q=p from mul_div_cancel₀ _ hr.ne']
  have hql : MemLp (fun x => g x ^ (p-1)) (ENNReal.ofReal q) μ := by
    refine (integrable_norm_rpow_iff (hm.pow_const (p-1)).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq.symm.pos).ne' ENNReal.ofReal_ne_top).mp ?_
    simpa only [Real.norm_of_nonneg (hn _), ENNReal.toReal_ofReal hq.symm.nonneg, he] using
      int_power hg hp0.le hj
  have hu := integral_mul_le_Lp_mul_Lq_of_nonneg hq
    (Filter.Eventually.of_forall hf) (Filter.Eventually.of_forall hn) hi hql
  have heq : q⁻¹ = p⁻¹*(p-1) := by unfold q; rw [inv_div,div_eq_inv_mul]
  simp only [one_div,he,heq] at hu
  have hnn : 0 ≤ ∫ x, g x ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hg x) _
  unfold moment
  rwa [← Real.rpow_mul hnn]

end Norms

variable {a : Finset K}

def block (ν : J → I → Measure E) (d : J → K → I) (a : Finset K)
    (B : Finset J) (H : K → (J → I → E) → ℝ) (i : K) :=
  row (cell a d B i) (avg ν (univ \ B) H)

def biggest (ν : J → I → Measure E) (d : J → K → I) (ha : a.Nonempty)
    (B : Finset J) (H : K → (J → I → E) → ℝ) := peak ha (block ν d a B H)

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma Array.block_nn (h : Array ν d p H) (B : Finset J) (i : K) (x : J → I → E) :
    0 ≤ block ν d a B H i x :=
  row_nn (fun k => marginal_nn _ (h.nn k)) _ _

lemma Array.block_meas (h : Array ν d p H) (B : Finset J) (i : K) :
    Measurable (block ν d a B H i) :=
  Finset.measurable_fun_sum _ fun k _ => marginal_meas _ (h.meas k)

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma Array.biggest_nn (h : Array ν d p H) (ha : a.Nonempty) (B : Finset J) (x : J → I → E) :
    0 ≤ biggest ν d ha B H x :=
  (peak_le ha (h.block_nn B) x).1

lemma Array.biggest_meas (h : Array ν d p H) (ha : a.Nonempty) (B : Finset J) :
    Measurable (biggest ν d ha B H) := by
  have he : biggest ν d ha B H = a.sup' ha (block ν d a B H) := by
    funext x
    exact (Finset.sup'_apply ha (block ν d a B H) x).symm
  rw [he]
  exact Finset.measurable_sup' ha fun i _ => h.block_meas B i

lemma Array.biggest_lp (h : Array ν d p H) (hp : 1 ≤ p) (ha : a.Nonempty) (B : Finset J) :
    MemLp (biggest ν d ha B H) (ENNReal.ofReal p) (law ν) := by
  have ha' := h.avg hp (univ \ B)
  exact peak_lp ha (h.block_nn B) (h.block_meas B)
    (fun _ => memLp_finsetSum _ fun k _ => ha'.lp k)

omit [∀ j i, IsProbabilityMeasure (ν j i)] in
lemma Array.row_lp (h : Array ν d p H) (a : Finset K) :
    MemLp (row a H) (ENNReal.ofReal p) (law ν) :=
  memLp_finsetSum a fun k _ => h.lp k

lemma Array.avg_le (h : Array ν d p H) (hp : 1 ≤ p) (a : Finset K) (R : Finset J) :
    moment (law ν) p (row a (Rows.avg ν R H)) ≤ moment (law ν) p (row a H) := by
  have hp0 := zero_lt_one.trans_le hp
  have ha := h.avg hp R
  have hs := h.row_lp a
  have hg := int_power (row_nn ha.nn a) hp0.le (ha.row_lp a)
  have hf := int_power (row_nn h.nn a) hp0.le hs
  have he := marginal_row a R (fun k => (h.lp k).integrable (ENNReal.one_le_ofReal.mpr hp))
  have hh := marginal_power R hp (row_nn h.nn a) hs
  unfold moment
  refine Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (row_nn ha.nn a x) _)
    (le_trans ?_ (integral_marginal R hf).le) (by positivity)
  refine integral_mono_ae hg (integrated R hf) ?_
  filter_upwards [he,hh] with x hx hxx
  rw [hx] at hxx
  exact hxx

lemma Array.biggest_le (h : Array ν d p H) (hp : 1 ≤ p) (ha : a.Nonempty) (B : Finset J) :
    moment (law ν) p (biggest ν d ha B H) ≤ moment (law ν) p (row a H) := by
  have hp0 := zero_lt_one.trans_le hp
  have ha' := h.avg hp (univ \ B)
  refine le_trans ?_ (h.avg_le hp a (univ \ B))
  unfold moment
  refine Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (h.biggest_nn ha B x) _)
    ?_ (by positivity)
  refine integral_mono (int_power (h.biggest_nn ha B) hp0.le (h.biggest_lp hp ha B))
    (int_power (row_nn ha'.nn a) hp0.le (ha'.row_lp a)) fun x => ?_
  refine Real.rpow_le_rpow (h.biggest_nn ha B x) ?_ hp0.le
  exact sup'_le ha _ fun _ _ => sum_le_sum_of_subset_of_nonneg
    (cell_subset a d B _) (fun i _ _ => ha'.nn i x)

lemma Array.score_holder (h : Array ν d p H) (hp : 1 < p) (ha : a.Nonempty) (B : Finset J) :
    score ν d p a B (univ \ B) H ≤
      moment (law ν) p (row a H) * (moment (law ν) p (biggest ν d ha B H))^(p-1) := by
  let Y := Rows.avg ν (univ \ B) H
  let M := biggest ν d ha B H
  have ha' := h.avg hp.le (univ \ B)
  have hm := h.biggest_nn ha B
  have hs := ha'.row_lp a
  have hml := h.biggest_lp hp.le ha B
  have hmh := h.biggest_meas ha B
  have hNN := row_nn ha'.nn a
  have hp0 := zero_lt_one.trans hp
  have hbd (x) : M x ≤ row a Y x := sup'_le ha _ fun _ _ =>
    sum_le_sum_of_subset_of_nonneg (cell_subset a d B _) (fun i _ _ => ha'.nn i x)
  have hsmeas : Measurable (row a Y) := Finset.measurable_fun_sum a fun i _ => ha'.meas i
  have hint : Integrable (fun x => row a Y x * M x^(p-1)) (law ν) := by
    refine Integrable.mono' (int_power hNN hp0.le hs)
      (hsmeas.mul (hmh.pow_const _)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hNN x) (Real.rpow_nonneg (hm x) _))]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hm x) (hbd x) (by linarith))
      (hNN x)).trans_eq ?_
    rw [← Real.rpow_one_add' (hNN x) (by linarith), show 1+(p-1)=p by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.avg_le hp.le a (univ \ B))
    (Real.rpow_nonneg (moment_nn hm _ _) _))
  refine le_trans ?_ (holder hp hNN hm hmh hs hml)
  unfold score
  rw [← integral_finsetSum a (fun i => ha'.term_int hp a B i)]
  refine integral_mono (integrable_finsetSum a (fun i => ha'.term_int hp a B i)) hint fun x => ?_
  rw [row,sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (h.block_nn B i x)
      (le_sup' (fun k => block ν d a B H k x) hi) (by linarith)) (ha'.nn i x)

lemma weighted_power {L A : ℝ} {k m : ℕ} (hp : 2 ≤ p) (hk : k ≤ m)
    (ha : 0 ≤ A) (hl : p^k * A ≤ L) :
    (p^p)^k * A^(p-1) ≤ (Real.exp 1 ^ m)^(p-1) * L^(p-1) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ p-1 := by linarith
  have he : p ≤ Real.exp 1 ^ (p-1) := by
    rw [Real.exp_one_rpow]
    linarith [Real.add_one_le_exp (p-1)]
  have h1 : p^k ≤ (Real.exp 1 ^ m)^(p-1) := by
    rw [← Real.rpow_natCast_mul (Real.exp_pos _).le, mul_comm, Real.rpow_mul_natCast
      (Real.exp_pos _).le]
    exact (pow_le_pow_left₀ hp0.le he k).trans (pow_le_pow_right₀ (by linarith) hk)
  have h2 := Real.rpow_le_rpow (by positivity) hl hq
  have h3 : (p^p)^k = p^k * (p^k)^(p-1) := by
    rw [← Real.rpow_one_add' (by positivity) (by linarith), show 1+(p-1)=p by ring,
      ← Real.rpow_natCast_mul hp0.le, ← Real.rpow_mul_natCast hp0.le, mul_comm (k:ℝ)]
  rw [h3, mul_assoc, ← Real.mul_rpow (by positivity) ha]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

lemma constant_power (hp : 2 ≤ p) (m : ℕ) :
    ((2*Real.exp 1)^p)^m * (2:ℝ)^m * ((Real.exp 1)^m)^(p-1) ≤
      ((2*Real.exp 1)^(3*m))^(p-1) := by
  have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have ht : 1 ≤ 2*Real.exp 1 := by linarith
  have he : (2:ℝ)^m ≤ ((2:ℝ)^m)^(p-1) :=
    Real.self_le_rpow_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (show 0 ≤ ((2*Real.exp 1)^p)^m by positivity))
    (show 0 ≤ ((Real.exp 1)^m)^(p-1) by positivity)).trans ?_
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), ← mul_pow,
    ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by positivity) m (p-1),
    ← Real.rpow_add (by positivity), ← Real.rpow_natCast_mul (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le ht
  push_cast
  nlinarith [(Nat.cast_nonneg (α := ℝ) m)]

/-- For p at least two the powers can be replaced by conditional maxima.
A common bound L for the weighted maxima suffices. -/
theorem Array.rosenthal_high [Nonempty I] (h : Array ν d p H) (hp : 2 ≤ p) (ha : a.Nonempty)
    {L : ℝ} (hl : ∀ B : Finset J, p^B.card * moment (law ν) p (biggest ν d ha B H) ≤ L) :
    moment (law ν) p (row a H) ≤ (2*Real.exp 1)^(3 * Fintype.card J) * L := by
  let m := Fintype.card J
  let U := moment (law ν) p (row a H)
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hu : 0 ≤ U := moment_nn (row_nn h.nn a) _ _
  have hL : 0 ≤ L := le_trans
    (mul_nonneg (by positivity) (moment_nn (h.biggest_nn ha ∅) _ _)) (hl ∅)
  have hC (B : Finset J) : (p^p)^B.card * score ν d p a B (univ \ B) H ≤
      U * ((Real.exp 1 ^ m)^(p-1) * L^(p-1)) := by
    refine (mul_le_mul_of_nonneg_left (h.score_holder hp1 ha B) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (weighted_power hp (card_le_univ B) (moment_nn (h.biggest_nn ha B) _ _) (hl B)) hu
  have hs := sum_le_sum (s := univ) (fun B _ => hC B)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat] at hs
  have hf := (h.powers hp1 a).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [← moment_pow (row_nn h.nn a) hp0] at hf
  by_cases hz : U = 0
  · change U ≤ _
    rw [hz]
    positivity
  have hu' := lt_of_le_of_ne hu (Ne.symm hz)
  have he : U^p = U * U^(p-1) := by
    rw [← Real.rpow_one_add' hu (by linarith), show 1+(p-1)=p by ring]
  have hq : 0 < p-1 := by linarith
  refine (Real.rpow_le_rpow_iff hu (show 0 ≤ (2*Real.exp 1)^(3*m) * L by positivity) hq).mp ?_
  rw [Real.mul_rpow (by positivity) hL]
  apply le_of_mul_le_mul_left _ hu'
  rw [← he]
  refine hf.trans ?_
  calc
    _ = U * ((((2 * Real.exp 1)^p)^m * (2:ℝ)^m * ((Real.exp 1)^m)^(p-1)) * L^(p-1)) := by
      unfold m
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (constant_power hp m) (by positivity)) hu

/-!
When p is close to one, dividing the preceding power bound by the norm of
the sum loses uniformity. Instead, separate a cell attaining the maximum.
For every other tuple i, classify that cell by the rows on which it agrees
with i. Independent entries in the remaining rows permit Jensen's inequality.
-/

def rivals (a : Finset K) (d : J → K → I) (B F : Finset J) (i : K) :=
  (cell a d F i).filter fun k => ∀ j ∈ B \ F, d j k ≠ d j i

def smaller (B : Finset J) := B.powerset.erase B

omit [Fintype I] in
lemma different_cell (a : Finset K) (d : J → K → I) (B : Finset J) (i t : K) (hi : i ∈ a)
    (hne : i ∉ cell a d B t) :
    ∃ F ∈ smaller B, cell a d B t ⊆ rivals a d B F i := by
  let F := B.filter (fun j => d j t = d j i)
  have hne' : F ≠ B := by
    intro he
    refine hne (mem_cell.mpr ⟨hi,fun j hj => ?_⟩)
    have hf : j ∈ F := he.symm ▸ hj
    exact (mem_filter.mp hf).2.symm
  refine ⟨F,mem_erase.mpr ⟨hne',mem_powerset.mpr (filter_subset _ _)⟩,?_⟩
  intro k hk
  obtain ⟨hk,he⟩ := mem_cell.mp hk
  refine mem_filter.mpr ⟨mem_cell.mpr ⟨hk,?_⟩,?_⟩
  · intro j hj
    obtain ⟨hj,hji⟩ := mem_filter.mp hj
    exact (he j hj).trans hji
  · intro j hj heq
    obtain ⟨hj,hf⟩ := mem_sdiff.mp hj
    exact hf (mem_filter.mpr ⟨hj,(he j hj).symm.trans heq⟩)

def other (d : J → K → I) (p : ℝ) (a : Finset K) (B F : Finset J)
    (Y : K → X → ℝ) (i : K) (x : X) :=
  Y i x * (row (rivals a d B F i) Y x)^(p-1)

omit [Fintype I] in
lemma separate_maximum (hp : 1 < p) (d : J → K → I) (ha : a.Nonempty) (B : Finset J)
    {Y : K → X → ℝ} (hn : ∀ i x, 0 ≤ Y i x) (x : X) :
    (∑ i ∈ a, term d p a B Y i x) ≤
      (a.sup' ha (fun i => row (cell a d B i) Y x))^p +
      ∑ F ∈ smaller B, ∑ i ∈ a, other d p a B F Y i x := by
  let A := fun i => row (cell a d B i) Y x
  obtain ⟨t,_,ht⟩ := exists_mem_eq_sup' ha A
  have hnA := row_nn hn (cell a d B t) x
  have he : (A t)^p =
      ∑ i ∈ a, if i ∈ cell a d B t then Y i x * (A t)^(p-1) else 0 := by
    rw [← sum_filter, show a.filter (fun i => i ∈ cell a d B t) = cell a d B t from by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp (fun hi => cell_subset a d B t hi)),
      ← sum_mul]
    change (A t)^p = A t * (A t)^(p-1)
    rw [← Real.rpow_one_add' hnA (by linarith), show 1+(p-1)=p by ring]
  have hnn (i F) : 0 ≤ other d p a B F Y i x :=
    mul_nonneg (hn i x) (Real.rpow_nonneg (row_nn hn _ _) _)
  change _ ≤ (a.sup' ha A)^p + _
  rw [ht,he,sum_comm (s := smaller B),← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hle : term d p a B Y i x ≤ Y i x * (A t)^(p-1) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (row_nn hn _ _) ((le_sup' A hi).trans_eq ht) (by linarith)) (hn i x)
  by_cases h : i ∈ cell a d B t
  · rw [ite_eq_left h]
    exact hle.trans (le_add_of_nonneg_right (sum_nonneg fun F _ => hnn i F))
  rw [ite_eq_right h,zero_add]
  obtain ⟨F,hF,hsub⟩ := different_cell a d B i t hi h
  refine hle.trans (le_trans ?_ (single_le_sum (f := fun F => other d p a B F Y i x)
    (fun b _ => hnn i b) hF))
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hnA (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hn k x)
      (by linarith)) (hn i x)

/-- In each row take the entry used by i from the first array and all the others
from the second array. The resulting array has the original product law. -/
def choose_entries (d : J → K → I) (i : K) (y z : J → I → E) (j : J) :=
  draw {d j i} (z j) (y j)

lemma choices_law (d : J → K → I) (i : K) :
    MeasurePreserving (fun z : (J → I → E) × (J → I → E) => choose_entries d i z.1 z.2)
      ((law ν).prod (law ν)) (law ν) := by
  let P := fun j => Measure.pi (ν j)
  have he (j : J) : MeasurePreserving
      (fun z : (I → E) × (I → E) => draw {d j i} z.2 z.1) ((P j).prod (P j)) (P j) :=
    (draw_law {d j i}).comp Measure.measurePreserving_swap
  exact (measurePreserving_pi _ _ he).comp
    (measurePreserving_arrowProdEquivProdArrow (I → E) (I → E) J P P).symm

lemma Array.factor (h : Array ν d p H) (a : Finset K) (B F : Finset J) (i : K) :
    let P := fun j => Measure.pi (ν j)
    let G := row (rivals a d B F i) H
    marginal P (B \ F) (other d p a B F H i) =ᵐ[law ν]
      fun x => marginal P (B \ F) (H i) x * marginal P (B \ F) (fun y => G y ^ (p-1)) x := by
  intro P G
  let T := B \ F
  have hm : Measurable G := Finset.measurable_fun_sum _ fun k _ => h.meas k
  have he (x y z : J → I → E) :
      other d p a B F H i (draw T x (choose_entries d i y z)) =
        H i (draw T x y) * G (draw T x z)^(p-1) := by
    have h1 : H i (draw T x (choose_entries d i y z)) = H i (draw T x y) := by
      apply h.uses
      intro j
      by_cases hj : j ∈ T <;> simp [draw,choose_entries,hj]
    have h2 : G (draw T x (choose_entries d i y z)) = G (draw T x z) := by
      apply sum_congr rfl
      intro k hk
      apply h.uses
      intro j
      by_cases hj : j ∈ T
      · have hne := (mem_filter.mp hk).2 j hj
        simp [draw,choose_entries,hj,hne]
      · simp [draw,hj]
    exact congrArg₂ (· * ·) h1 (congrArg (fun u : ℝ => u^(p-1)) h2)
  refine Filter.Eventually.of_forall fun x => ?_
  have hc := choices_law (ν := ν) d i
  have hg : Measurable (fun u => other d p a B F H i (draw T x u)) :=
    ((h.meas i).mul (hm.pow_const (p-1))).comp
      ((draw_law (P := P) T).measurable.comp measurable_prodMk_left)
  change (∫ u, other d p a B F H i (draw T x u) ∂law ν) = _
  have hh := integral_map (μ := (law ν).prod (law ν)) hc.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hc.map_eq] at hh
  rw [hh]
  simp only [he]
  exact integral_prod_mul (μ := law ν) (ν := law ν)
    (fun y => H i (draw T x y)) (fun z => G (draw T x z)^(p-1))

lemma Array.other_int (h : Array ν d p H) (hp : 1 < p) (a : Finset K) (B F : Finset J)
    (i : K) (hi : i ∈ a) : Integrable (other d p a B F H i) (law ν) := by
  have hm : Measurable (row (rivals a d B F i) H) :=
    Finset.measurable_fun_sum _ fun k _ => h.meas k
  refine Integrable.mono' (h.term_int hp a F i hi)
    ((h.meas i).mul (hm.pow_const (p-1))).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have hnn := row_nn h.nn (rivals a d B F i) x
  have hsub : rivals a d B F i ⊆ cell a d F i := filter_subset _ _
  rw [other,Real.norm_of_nonneg (mul_nonneg (h.nn i x) (Real.rpow_nonneg hnn _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn
    (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => h.nn k x) (by linarith)) (h.nn i x)

lemma Array.concave (h : Array ν d p H) (hp : 1 < p) (hp' : p ≤ 2) (a : Finset K) (T : Finset J) :
    let P := fun j => Measure.pi (ν j)
    marginal P T (fun z => row a H z ^ (p-1)) ≤ᵐ[law ν]
      fun z => (marginal P T (row a H) z)^(p-1) := by
  have hi := (h.row_lp a).integrable (ENNReal.one_le_ofReal.mpr hp.le)
  have hq : 0 ≤ p-1 := by linarith
  have hq1 : p-1 ≤ 1 := by linarith
  filter_upwards [draw_int T hi,draw_int T (int_rest hp h.nn h.lp a)] with x hx hy
  exact (Real.concaveOn_rpow hq hq1).le_map_integral
    (Real.continuous_rpow_const hq).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun y => row_nn h.nn a (draw T x y)) hx hy

lemma Array.restore (h : Array ν d p H) (hp : 1 < p) (a : Finset K)
    {B F : Finset J} (hf : F ⊆ B) :
    marginal (fun j => Measure.pi (ν j)) (B \ F) (row a (Rows.avg ν (univ \ B) H)) =ᵐ[law ν]
      row a (Rows.avg ν (univ \ F) H) := by
  have h1 := ENNReal.one_le_ofReal.mpr hp.le
  have hm := marginal_row a (B \ F)
    (fun k => ((h.avg hp.le (univ \ B)).lp k).integrable h1)
  refine hm.trans ?_
  have he : B \ F ∪ (univ \ B) = univ \ F := by
    ext j
    by_cases hj : j ∈ F
    · simp [hj,hf hj]
    by_cases hk : j ∈ B <;> simp [hj,hk]
  have hi (k) := marginal_twice (B \ F) (univ \ B) ((h.lp k).integrable h1)
  filter_upwards [ae_all_iff.mpr fun k : a => hi k] with x hx
  exact sum_congr rfl fun k hk => by simpa only [Rows.avg,he] using hx ⟨k,hk⟩

lemma Array.other_le (h : Array ν d p H) (hp : 1 < p) (hp' : p ≤ 2)
    (a : Finset K) {B F : Finset J} (hf : F ⊆ B) (i : K) (hi : i ∈ a) :
    (∫ x, other d p a B F (Rows.avg ν (univ \ B) H) i x ∂law ν) ≤
    ∫ x, term d p a F (Rows.avg ν (univ \ F) H) i x ∂law ν := by
  let P := fun j => Measure.pi (ν j)
  let Y := Rows.avg ν (univ \ B) H
  let Z := Rows.avg ν (univ \ F) H
  let T := B \ F
  let S := rivals a d B F i
  have hY := h.avg hp.le (univ \ B)
  have hZ := h.avg hp.le (univ \ F)
  have hint := hY.other_int hp a B F i hi
  have hx : marginal P T (Y i) =ᵐ[law ν] Z i := by
    have he (U : K → (J → I → E) → ℝ) : row {i} U = U i := by
      funext y
      simp [row]
    simpa only [he] using h.restore hp {i} hf
  rw [← integral_marginal T hint]
  refine integral_mono_ae (integrated T hint) (hZ.term_int hp a F i hi) ?_
  filter_upwards [hY.factor a B F i, hx, hY.concave hp hp' S T, h.restore hp S hf]
    with x h1 h2 h3 h4
  rw [h1, h2]
  rw [h4] at h3
  have hsub : S ⊆ cell a d F i := filter_subset _ _
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.rpow_le_rpow (row_nn hZ.nn S x)
    (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hZ.nn k x) (by linarith))) (hZ.nn i x)

lemma Array.recur (h : Array ν d p H) (hp : 1 < p) (hp' : p ≤ 2)
    (ha : a.Nonempty) (B : Finset J) :
    score ν d p a B (univ \ B) H ≤ (moment (law ν) p (biggest ν d ha B H))^p +
      ∑ F ∈ smaller B, score ν d p a F (univ \ F) H := by
  let Y := Rows.avg ν (univ \ B) H
  let G := fun F x => ∑ i ∈ a, other d p a B F Y i x
  let M := biggest ν d ha B H
  have hY := h.avg hp.le (univ \ B)
  have hg (F) : Integrable (G F) (law ν) :=
    integrable_finsetSum a (fun i => hY.other_int hp a B F i)
  have hp0 := zero_lt_one.trans hp
  have hm := int_power (h.biggest_nn ha B) hp0.le (h.biggest_lp hp.le ha B)
  have hh (F) (hf : F ∈ smaller B) : (∫ x, G F x ∂law ν) ≤ score ν d p a F (univ \ F) H := by
    have hs := mem_powerset.mp (mem_erase.mp hf).2
    unfold G
    rw [integral_finsetSum a (fun i => hY.other_int hp a B F i)]
    exact sum_le_sum fun i hi => h.other_le hp hp' a hs i hi
  rw [moment_pow (h.biggest_nn ha B) hp0]
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum hh))
  rw [← integral_finsetSum _ (fun F _ => hg F),
    ← integral_add hm (integrable_finsetSum _ (fun F _ => hg F))]
  unfold score
  rw [← integral_finsetSum _ (fun i => hY.term_int hp a B i)]
  exact integral_mono (integrable_finsetSum _ (fun i => hY.term_int hp a B i))
    (hm.add (integrable_finsetSum _ (fun F _ => hg F))) (separate_maximum hp d ha B hY.nn)

def countFactor (m : ℕ) : ℝ := 1 + 2^m

lemma count_one (m : ℕ) : 1 ≤ countFactor m := by unfold countFactor; simp

lemma sum_smaller {W : Finset J → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ B, W B ≤ b + ∑ F ∈ smaller B, W F) (n : ℕ) (B : Finset J) (hn : B.card ≤ n) :
    W B ≤ (countFactor (Fintype.card J))^n * b := by
  induction n generalizing B with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    subst B
    simpa [smaller] using h ∅
  | succ n ih =>
    let D := countFactor (Fintype.card J)
    have hD : 1 ≤ D := count_one _
    have hbd := one_le_pow₀ (n := n) hD
    have hs (F : Finset J) (hf : F ∈ smaller B) : W F ≤ D^n * b := by
      have hlt := card_lt_card (show F ⊂ B from
        Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp hf).2,(mem_erase.mp hf).1⟩)
      exact ih F (by omega)
    have hc : ((smaller B).card : ℝ) ≤ 2^(Fintype.card J) := by
      have ht := card_le_univ (smaller B)
      rw [Fintype.card_finset] at ht
      exact_mod_cast ht
    refine (h B).trans ?_
    have he := sum_le_sum hs
    rw [sum_const,nsmul_eq_mul] at he
    have hj := he.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg (by linarith) hb))
    have hk : b ≤ D^n * b := le_mul_of_one_le_left hb hbd
    refine (add_le_add hk hj).trans_eq ?_
    change D^n * b + 2^(Fintype.card J)*(D^n*b) = D^(n+1)*b
    rw [pow_succ]
    unfold D countFactor
    ring

lemma low_constant {k m : ℕ} (hk : k ≤ m) (hp : 1 < p) (hp' : p ≤ 2) :
    (p^p)^k ≤ ((2:ℝ)^m)^p := by
  have hp0 := zero_lt_one.trans hp
  rw [← Real.rpow_mul_natCast hp0.le, mul_comm, Real.rpow_natCast_mul hp0.le]
  exact Real.rpow_le_rpow (by positivity)
    ((pow_le_pow_left₀ hp0.le hp' k).trans (pow_le_pow_right₀ (by norm_num) hk)) hp0.le

lemma low_bound (m : ℕ) (hp : 1 < p) {L : ℝ} (hl : 0 ≤ L) :
    ((2*Real.exp 1)^p)^m * ((2:ℝ)^m *
      (((2:ℝ)^m)^p * ((countFactor m)^m * L^p))) ≤
    ((8*Real.exp 1*countFactor m)^m * L)^p := by
  let D := countFactor m
  have hd : 1 ≤ D := count_one m
  have h0 : 0 ≤ D := zero_le_one.trans hd
  have ha := Real.self_le_rpow_of_one_le (one_le_pow₀ (n := m) hd) hp.le
  have hb := Real.self_le_rpow_of_one_le
    (one_le_pow₀ (n := m) (by norm_num : (1:ℝ) ≤ 2)) hp.le
  change _ * ((2:ℝ)^m * (_ * (D^m * L^p))) ≤ ((8*Real.exp 1*D)^m * L)^p
  have hle := mul_le_mul hb (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hl p))
    (show 0 ≤ ((2:ℝ)^m)^p by positivity))
    (show 0 ≤ ((2:ℝ)^m)^p * (D^m * L^p) by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left hle (show 0 ≤ ((2*Real.exp 1)^p)^m by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by positivity),mul_comm p (m:ℝ),
    Real.rpow_natCast_mul (by positivity)]
  simp only [← Real.mul_rpow (by positivity : 0 ≤ D^m) hl]
  rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← mul_pow]
  ring

theorem Array.rosenthal_low [Nonempty I] (h : Array ν d p H) (hp : 1 < p) (hp' : p ≤ 2)
    (ha : a.Nonempty) {L : ℝ} (hl : ∀ B : Finset J, moment (law ν) p (biggest ν d ha B H) ≤ L) :
    moment (law ν) p (row a H) ≤
      (8*Real.exp 1*countFactor (Fintype.card J))^(Fintype.card J) * L := by
  let m := Fintype.card J
  have hp0 := zero_lt_one.trans hp
  have hL := (moment_nn (h.biggest_nn ha ∅) (law ν) p).trans (hl ∅)
  let W := fun B => score ν d p a B (univ \ B) H
  have hr (B) : W B ≤ L^p + ∑ F ∈ smaller B, W F :=
    (h.recur hp hp' ha B).trans (add_le_add
      (Real.rpow_le_rpow (moment_nn (h.biggest_nn ha B) _ _) (hl B) hp0.le) le_rfl)
  have hc : 0 ≤ countFactor m := zero_le_one.trans (count_one m)
  have hterm (B : Finset J) : (p^p)^B.card * W B ≤ ((2:ℝ)^m)^p * ((countFactor m)^m * L^p) := by
    have hh := sum_smaller (Real.rpow_nonneg hL p) hr m B (card_le_univ B)
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
      (mul_le_mul_of_nonneg_right (low_constant (card_le_univ B) hp hp') (by positivity))
  have hs := sum_le_sum (s := univ) fun B _ => hterm B
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat] at hs
  have hu := (h.powers hp a).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hz : 0 ≤ (8*Real.exp 1*countFactor m)^m * L := by positivity
  have ht := hu.trans (low_bound m hp hL)
  exact (Real.rpow_inv_le_iff_of_pos (integral_nonneg fun x =>
    Real.rpow_nonneg (row_nn h.nn a x) p) hz hp0).mpr ht

def orderConstant (m : ℕ) := max ((2*Real.exp 1)^(3*m)) ((8*Real.exp 1*countFactor m)^m)

lemma orderConstant_one (m : ℕ) : 1 ≤ orderConstant m := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  exact le_max_of_le_left (one_le_pow₀ (by linarith))

lemma Array.empty_block (h : Array ν d p H) (hp : 1 ≤ p) (ha : a.Nonempty) (x : J → I → E) :
    biggest ν d ha ∅ H x = ∫ y, row a H y ∂law ν := by
  have he (i : K) : block ν d a ∅ H i x = ∫ y, row a H y ∂law ν := by
    have hc : cell a d ∅ i = a := by simp [cell]
    have hd (y : J → I → E) : draw univ x y = y := by funext j; simp [draw]
    have hi (k) := (h.lp k).integrable (ENNReal.one_le_ofReal.mpr hp)
    unfold block
    rw [hc]
    simp only [row,Rows.avg,sdiff_empty,marginal,hd]
    exact (integral_finsetSum _ fun k _ => hi k).symm
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' ha (fun i => block ν d a ∅ H i x)
  exact hi.trans (he i)

lemma Array.zero_moment (h : Array ν d p H) (hp : 1 ≤ p) (ha : a.Nonempty) :
    moment (law ν) p (biggest ν d ha ∅ H) = ∫ x, row a H x ∂law ν := by
  have hh : 0 ≤ ∫ x, row a H x ∂law ν := integral_nonneg (row_nn h.nn a)
  simp only [moment,h.empty_block hp ha,integral_const,probReal_univ,one_smul]
  exact Real.rpow_rpow_inv hh (zero_lt_one.trans_le hp).ne'

theorem Array.rosenthal [Nonempty I] (h : Array ν d p H) (hp : 1 ≤ p) (ha : a.Nonempty)
    {L : ℝ} (hl : ∀ B : Finset J, p^B.card * moment (law ν) p (biggest ν d ha B H) ≤ L) :
    moment (law ν) p (row a H) ≤ orderConstant (Fintype.card J) * L := by
  have hp0 := zero_lt_one.trans_le hp
  have hL : 0 ≤ L := le_trans
    (mul_nonneg (by positivity) (moment_nn (h.biggest_nn ha ∅) _ _)) (hl ∅)
  rcases hp.eq_or_lt with h1|h1
  · subst p
    have hh := hl ∅
    rw [h.zero_moment le_rfl ha, one_pow, one_mul] at hh
    simp only [moment, Real.rpow_one,inv_one]
    exact hh.trans (le_mul_of_one_le_left hL (orderConstant_one _))
  rcases le_total 2 p with h2|h2
  · exact (h.rosenthal_high h2 ha hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)
  · have hs (B : Finset J) : moment (law ν) p (biggest ν d ha B H) ≤ L :=
      (le_mul_of_one_le_left (moment_nn (h.biggest_nn ha B) _ _) (one_le_pow₀ hp)).trans (hl B)
    exact (h.rosenthal_low h1 h2 ha hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)

def weighted (ν : J → I → Measure E) (d : J → K → I) (p : ℝ) (ha : a.Nonempty)
    (H : K → (J → I → E) → ℝ) (B : Finset J) :=
  p^B.card * moment (law ν) p (biggest ν d ha B H)

/-- The prices for a subset B are p to the number of rows in B.
Only the upper estimate needs them. -/
theorem Array.bounds [Nonempty I] (h : Array ν d p H) (hp : 1 ≤ p) (ha : a.Nonempty) :
    (univ.sup' univ_nonempty fun B : Finset J =>
      moment (law ν) p (biggest ν d ha B H)) ≤ moment (law ν) p (row a H) ∧
    moment (law ν) p (row a H) ≤
      orderConstant (Fintype.card J) * univ.sup' univ_nonempty (weighted ν d p ha H) :=
  ⟨sup'_le _ _ fun B _ => h.biggest_le hp ha B,
    h.rosenthal hp ha (fun B => le_sup' (weighted ν d p ha H) (mem_univ B))⟩

/-- Keep all nonempty subsets in L. Replace only the empty subset's mean
by an upper quantile, including distributions with atoms. -/
theorem Array.hoffmann_jorgensen [Nonempty I] (h : Array ν d p H) (hp : 1 < p)
    (ha : a.Nonempty) {L α : ℝ} (hα : 0 < α)
    (hsmall : orderConstant (Fintype.card J)*α^(1-p⁻¹) ≤ 1/2)
    (hl : ∀ B : Finset J, B.Nonempty → weighted ν d p ha H B ≤ L) :
    let q := quantile (law ν) (row a H) α
    α^p⁻¹*q ≤ moment (law ν) p (row a H) ∧
    moment (law ν) p (row a H) ≤
      orderConstant (Fintype.card J) * max (2*q) L := by
  let C := orderConstant (Fintype.card J)
  have hc : 0 ≤ C := zero_le_one.trans (orderConstant_one _)
  have hm : Measurable (row a H) := Finset.measurable_fun_sum a fun i _ => h.meas i
  have hu : moment (law ν) p (row a H) ≤ C * max (moment (law ν) 1 (row a H)) L := by
    apply h.rosenthal hp.le ha
    intro B
    rcases eq_empty_or_nonempty B with he|hne
    · subst B
      rw [h.zero_moment hp.le ha,card_empty,pow_zero,one_mul]
      simpa only [moment,Real.rpow_one,inv_one] using
        (le_max_left (∫ x, row a H x ∂law ν) L)
    · exact le_max_of_le_right (hl B hne)
  rw [mul_max_of_nonneg _ _ hc] at hu
  have ht := replace_lowest hp le_rfl (row_nn h.nn a) hm (h.row_lp a) hc hα
    (by simpa only [inv_one] using hsmall) hu
  intro q
  refine ⟨ht.1,ht.2.trans_eq ?_⟩
  rw [mul_max_of_nonneg _ _ hc, ← mul_assoc C 2, mul_comm C 2]

/-- Build each summand by evaluating its kernel at the indicated entries. -/
def evaluate (d : J → K → I) (g : K → (J → E) → ℝ) (k : K) (x : J → I → E) :=
  g k (fun j => x j (d j k))

lemma selected_law (d : J → K → I) (k : K) :
    MeasurePreserving (fun x : J → I → E => fun j => x j (d j k))
      (law ν) (Measure.pi (fun j => ν j (d j k))) :=
  measurePreserving_pi _ _ (fun j => measurePreserving_eval (ν j) (d j k))

theorem of_kernels {g : K → (J → E) → ℝ} (hn : ∀ k y, 0 ≤ g k y)
    (hm : ∀ k, Measurable (g k))
    (hi : ∀ k, MemLp (g k) (ENNReal.ofReal p) (Measure.pi fun j => ν j (d j k))) :
    Array ν d p (evaluate d g) := by
  refine ⟨fun k _ => hn k _,fun k => (hm k).comp (selected_law (ν := ν) d k).measurable,
    fun k => (hi k).comp_measurePreserving (selected_law d k), ?_⟩
  intro k x y he
  exact congrArg (g k) (funext he)

end SomeBounds.Decoupling.LargeTerms.Rows
