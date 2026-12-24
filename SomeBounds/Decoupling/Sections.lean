module

public import SomeBounds.Decoupling.Conditioning
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Four scales for two independent rows

The kernel at (i,j) uses only observation i of the first row and
observation j of the second. The direct sum over j of the L² spaces of
the column laws represents the conditional standard deviation. Centering
and the conditional bounds may hold almost everywhere.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal RealInnerProductSpace
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Kernels
variable {Ω Ψ S T I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
variable [MeasurableSpace S] [MeasurableSpace T] [Fintype I] [Fintype J]
variable {μ : Measure Ω} {ν : Measure Ψ} {Q : J → Measure T}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [∀ j, IsProbabilityMeasure (Q j)]
variable {p A B C D : ℝ}

abbrev Space (Q : J → Measure T) := PiLp 2 (fun j => Lp ℝ 2 (Q j))

def asL2 (P : Measure T) (g : T → ℝ) : Lp ℝ 2 P :=
  if h : MemLp g 2 P then h.toLp g else 0

def vector (Q : J → Measure T) (f : J → T → ℝ) : Space Q :=
  WithLp.toLp 2 (fun j => asL2 (Q j) (f j))

omit [∀ j, IsProbabilityMeasure (Q j)] [Fintype J] in
lemma asL2_ae {P : Measure T} {g : T → ℝ} (h : MemLp g 2 P) :
    ⇑(asL2 P g) =ᵐ[P] g := by
  rw [asL2, dite_eq_left h]
  exact h.coeFn_toLp

omit [∀ j, IsProbabilityMeasure (Q j)] in
lemma vector_inner {f : J → T → ℝ} (hf : ∀ j, MemLp (f j) 2 (Q j)) (v : Space Q) :
    ⟪vector Q f,v⟫ = ∑ j, ∫ y, f j y * v j y ∂Q j := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [asL2_ae (hf j)] with y hy
  change ⟪asL2 (Q j) (f j) y,v j y⟫ = _
  rw [Real.inner_apply, hy]

omit [∀ j, IsProbabilityMeasure (Q j)] in
lemma vector_sq {f : J → T → ℝ} (hf : ∀ j, MemLp (f j) 2 (Q j)) :
    ‖vector Q f‖^2 = ∑ j, ∫ y, (f j y)^2 ∂Q j := by
  rw [← real_inner_self_eq_norm_sq, vector_inner hf]
  refine sum_congr rfl fun j _ => integral_congr_ae ?_
  filter_upwards [asL2_ae (hf j)] with y hy
  change f j y * asL2 (Q j) (f j) y = _
  rw [hy, sq]

/-- In a second-countable space it suffices to check the preimages of
balls. Squared distances are determined by norms and inner products. -/
lemma measurable_by_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {u : S → E}
    (hn : Measurable (fun x => ‖u x‖^2)) (hi : ∀ v : E, Measurable (fun x => ⟪u x,v⟫)) :
    Measurable u := by
  have hd (v : E) : Measurable (fun x => dist (u x) v) := by
    have he (x : S) : dist (u x) v =
        Real.sqrt (‖u x‖^2 - 2 * ⟪u x,v⟫ + ‖v‖^2) := by
      rw [← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
    simp_rw [he]
    exact ((hn.sub (measurable_const.mul (hi v))).add measurable_const).sqrt
  apply measurable_of_isOpen
  intro a ha
  choose r hr hs using fun x : a => Metric.isOpen_iff.mp ha x x.2
  let balls := fun x : a => Metric.ball (x : E) (r x)
  obtain ⟨t,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable balls fun _ => Metric.isOpen_ball
  have hall : (⋃ x : a, balls x) = a := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun x => hs x) ?_
    exact fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr _)⟩
  have hpre : u ⁻¹' a = ⋃ x ∈ t, u ⁻¹' balls x := by
    refine (congrArg (fun b : Set E => u ⁻¹' b) (he.trans hall).symm).trans ?_
    simp only [Set.preimage_iUnion]
  rw [hpre]
  exact MeasurableSet.biUnion ht fun x _ => measurableSet_lt (hd x) measurable_const

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
local instance spaceMeas : MeasurableSpace (Space Q) := borel (Space Q)
local instance spaceBorel : BorelSpace (Space Q) := ⟨rfl⟩

lemma measurable_vector [∀ j, IsSeparable (Q j)] {f : S → J → T → ℝ}
    (hm : ∀ j, Measurable (fun z : S × T => f z.1 j z.2))
    (hi : ∀ x j, MemLp (f x j) 2 (Q j)) :
    Measurable (fun x => vector Q (f x)) := by
  apply measurable_by_inner
  · simp_rw [vector_sq (hi _)]
    apply Finset.measurable_sum
    intro j _
    exact ((hm j).pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable
  · intro v
    simp_rw [vector_inner (hi _) v]
    apply Finset.measurable_sum
    intro j _
    have h : Measurable (fun z : S × T => v j z.2) :=
      (Lp.stronglyMeasurable (v j)).measurable.comp measurable_snd
    exact ((hm j).mul h).stronglyMeasurable.integral_prod_right'.measurable

omit [∀ j, IsProbabilityMeasure (Q j)] in
lemma vector_sum {f : I → J → T → ℝ} (hf : ∀ i j, MemLp (f i j) 2 (Q j)) :
    ‖∑ i, vector Q (f i)‖^2 = ∑ j, ∫ y, (∑ i, f i j y)^2 ∂Q j := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun j _ => ?_
  have hx : (∑ i, vector Q (f i)) j = ∑ i, asL2 (Q j) (f i j) :=
    map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun j => Lp ℝ 2 (Q j)) j) (fun i => vector Q (f i)) univ
  rw [hx, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  have ha : ∀ᵐ y ∂Q j, ∀ i, asL2 (Q j) (f i j) y = f i j y :=
    ae_all_iff.mpr fun i => asL2_ae (hf i j)
  filter_upwards [Lp.coeFn_finsetSum univ (fun i => asL2 (Q j) (f i j)), ha] with y hy he
  rw [Real.inner_apply, hy, Finset.sum_apply]
  simp only [he, sq]

lemma vector_center {f : Ω → J → T → ℝ}
    (hm : ∀ j, Measurable (fun z : Ω × T => f z.1 j z.2))
    (hi : ∀ x j, MemLp (f x j) 2 (Q j))
    (hb : ∀ x j y, |f x j y| ≤ A)
    (hc : ∀ j, ∀ᵐ y ∂Q j, ∫ x, f x j y ∂μ = 0) (w : Space Q) :
    (∫ x, ⟪vector Q (f x),w⟫ ∂μ) = 0 := by
  have hprod (j : J) : Integrable (fun z : Ω × T => f z.1 j z.2 * w j z.2) (μ.prod (Q j)) := by
    have hw := (Lp.memLp (w j)).integrable (by norm_num)
    refine (hw.comp_snd μ).bdd_mul (c := A) (hm j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hb _ _ _
  simp_rw [vector_inner (hi _) w]
  rw [integral_finsetSum _ (fun j _ => (hprod j).integral_prod_left)]
  refine sum_eq_zero fun j _ => ?_
  rw [integral_integral_swap (hprod j)]
  apply integral_eq_zero_of_ae
  filter_upwards [hc j] with y hy
  rw [integral_mul_const, hy, zero_mul]
  rfl

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Cutting off exceptional sections lets the row bound hold almost surely. -/
lemma spread_bound {U : I → Ω → E} {g : Ω → ℝ}
    (hp : 2 ≤ p) (hB : 0 ≤ B) (hm : ∀ i, Measurable (U i))
    (hu : ∀ i, ∀ᵐ x ∂μ, ‖U i x‖ ≤ B)
    (hc : ∀ i z, ∫ x, ⟪U i x,z⟫ ∂μ = 0) (hind : iIndepFun U μ)
    (hv : ∑ i, ∫ x, ‖U i x‖^2 ∂μ ≤ C^2)
    (hd : ∀ w : E, ∑ i, ∫ x, ⟪U i x,w⟫^2 ∂μ ≤ D^2*‖w‖^2)
    (he : ∀ x, g x = ‖∑ i, U i x‖) :
    (∫ x, g x ^ p ∂μ) ^ p⁻¹ ≤ Real.sqrt ((p*B)^2 + Real.exp 2 * (5*C^2 + 2*p*D^2)) := by
  let V := fun i x => if ‖U i x‖ ≤ B then U i x else 0
  have hm' (i) : Measurable (V i) :=
    (hm i).ite (measurableSet_le (hm i).norm measurable_const) measurable_const
  have hu' (i x) : ‖V i x‖ ≤ B := by
    unfold V
    split
    · assumption
    · rwa [norm_zero]
  have heq (i) : U i =ᵐ[μ] V i := by
    filter_upwards [hu i] with x hx
    exact (ite_eq_left hx).symm
  have intEq (i) (f : E → ℝ) : (∫ x, f (V i x) ∂μ) = ∫ x, f (U i x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [heq i] with x hx
    rw [hx]
  have hc' (i) (z : E) : ∫ x, ⟪V i x,z⟫ ∂μ = 0 := (intEq i (fun v => ⟪v,z⟫)).trans (hc i z)
  have hv' : ∑ i, ∫ x, ‖V i x‖^2 ∂μ ≤ C^2 := by
    simp_rw [intEq _ (fun v => ‖v‖^2)]
    exact hv
  have hd' (w : E) : ∑ i, ∫ x, ⟪V i x,w⟫^2 ∂μ ≤ D^2 * ‖w‖^2 := by
    simp_rw [intEq _ (fun v => ⟪v,w⟫^2)]
    exact hd w
  have hsum : (∫ x, g x ^ p ∂μ) = ∫ x, ‖∑ i, V i x‖^p ∂μ := by
    apply integral_congr_ae
    have hall : ∀ᵐ x ∂μ, ∀ i, U i x = V i x := ae_all_iff.mpr heq
    filter_upwards [hall] with x hx
    simp only [he, hx]
  rw [hsum]
  exact HilbertStep.moment hp hB hm' hu' hc' (hind.congr heq) hv' hd'

end

open SomeBounds.Decoupling.Conditioning

variable {k : I → J → S → T → ℝ} {X : I → Ω → S} {Y : J → Ψ → T}

def table (k : I → J → S → T → ℝ) (X : I → Ω → S) (Y : J → Ψ → T)
    (i : I) (j : J) (x : Ω) (y : Ψ) := k i j (X i x) (Y j y)

def slice (k : I → J → S → T → ℝ) (i : I) (u : S) (j : J) (v : T) := k i j u v

omit [IsProbabilityMeasure ν] in
lemma law {P : Measure T} {Z : Ψ → T} (hm : MeasurePreserving Z ν P)
    {f : T → ℝ} (hf : Measurable f) :
    (∫ y, f (Z y) ∂ν) = ∫ v, f v ∂P := by
  rw [← integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable, hm.map_eq]

omit [IsProbabilityMeasure ν] in
lemma law_ae {P : Measure T} {Z : Ψ → T} (hm : MeasurePreserving Z ν P)
    {p : T → Prop} (h : ∀ᵐ v ∂P, p v) : ∀ᵐ y ∂ν, p (Z y) := by
  apply ae_of_ae_map hm.measurable.aemeasurable
  rwa [hm.map_eq]

omit [Fintype I] [Fintype J] in
lemma table_bounded (h : ∀ i j, Bounded A (k i j)) (hx : ∀ i, Measurable (X i))
    (hy : ∀ j, Measurable (Y j)) (i : I) (j : J) : Bounded A (table k X Y i j) :=
  ⟨(h i j).measurable.comp ((hx i).prodMap (hy j)), fun x y => (h i j).le (X i x) (Y j y)⟩

omit [Fintype I] [Fintype J] in
lemma slice_lp (h : ∀ i j, Bounded A (k i j)) (i : I) (u : S) (j : J) :
    MemLp (slice k i u j) 2 (Q j) :=
  MemLp.of_bound ((h i j).section_measurable u).aestronglyMeasurable A
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact (h i j).le u y)

omit [Fintype I] [Fintype J] [IsProbabilityMeasure μ] [MeasurableSpace Ψ] in
lemma independent_entries (h : ∀ i j, Bounded A (k i j)) (hi : iIndepFun X μ)
    (Y : J → Ψ → T) (j : J) (y : Ψ) :
    iIndepFun (fun i => entries (table k X Y) j i y) μ :=
  hi.comp (fun i u => k i j u (Y j y))
    (fun i => (h i j).swap.section_measurable (Y j y))

omit [Fintype J] [IsProbabilityMeasure ν] [MeasurableSpace Ω] in
lemma independent_columns (h : ∀ i j, Bounded A (k i j)) (hj : iIndepFun Y ν)
    (X : I → Ω → S) (x : Ω) :
    iIndepFun (fun j => column univ (table k X Y) j x) ν :=
  hj.comp (fun j v => ∑ i, k i j (X i x) v)
    (fun j => Finset.measurable_sum _ (fun i _ => (h i j).section_measurable _))

omit [IsProbabilityMeasure μ] [∀ j, IsProbabilityMeasure (Q j)] in
lemma centered_columns (h : ∀ i j, Bounded A (k i j)) (hx : ∀ i, Measurable (X i))
    (hy : ∀ j, MeasurePreserving (Y j) ν (Q j))
    (hc : ∀ i j, ∀ᵐ x ∂μ, ∫ v, k i j (X i x) v ∂Q j = 0) :
    ∀ᵐ x ∂μ, ∀ j, ∫ y, column univ (table k X Y) j x y ∂ν = 0 := by
  have hall : ∀ᵐ x ∂μ, ∀ j i, ∫ v, k i j (X i x) v ∂Q j = 0 :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => hc i j
  filter_upwards [hall] with x hcx j
  have hi (i : I) : Integrable (table k X Y i j x) ν :=
    ((table_bounded h hx (fun j => (hy j).measurable) i j).section_lp x 2).integrable
      (ENNReal.one_le_ofReal.mpr (by norm_num))
  unfold column
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact sum_eq_zero fun i _ => (law (hy j) ((h i j).section_measurable (X i x))).trans (hcx j i)

/-- Conditional row and column sums of second moments. -/
def rowVar (k : I → J → S → T → ℝ) (Q : J → Measure T) (i : I) (u : S) :=
  ∑ j, ∫ v, (k i j u v)^2 ∂Q j

def colVar (k : I → J → S → T → ℝ) (X : I → Ω → S) (μ : Measure Ω) (j : J) (v : T) :=
  ∑ i, ∫ x, (k i j (X i x) v)^2 ∂μ

def pairing (k : I → J → S → T → ℝ) (Q : J → Measure T) (i : I) (u : S) (w : Space Q) :=
  ∑ j, ∫ v, k i j u v * w j v ∂Q j

omit [MeasurableSpace S] [Fintype J] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [∀ j, IsProbabilityMeasure (Q j)] in
lemma col_spread (hy : ∀ j, MeasurePreserving (Y j) ν (Q j))
    (hb : ∀ j, ∀ᵐ v ∂Q j, colVar k X μ j v ≤ B^2) (hB : 0 ≤ B) (j : J) :
    ∀ᵐ y ∂ν, spread μ univ (entries (table k X Y) j) y ≤ B := by
  filter_upwards [law_ae (hy j) (hb j)] with y hy'
  apply Real.sqrt_le_iff.mpr
  refine ⟨hB, ?_⟩
  simpa only [termSum, power, entries, table, colVar, Real.rpow_two, sq_abs] using hy'

omit [Fintype I] [Fintype J] [MeasurableSpace Ω] [IsProbabilityMeasure ν]
  [∀ j, IsProbabilityMeasure (Q j)] in
lemma table_square (h : ∀ i j, Bounded A (k i j))
    (hy : ∀ j, MeasurePreserving (Y j) ν (Q j)) (X : I → Ω → S) (i : I) (j : J) (x : Ω) :
    power ν 2 (table k X Y i j) x = ∫ v, (k i j (X i x) v)^2 ∂Q j := by
  simp only [power, table, Real.rpow_two, sq_abs]
  exact law (hy j) (((h i j).section_measurable (X i x)).pow_const (2:ℕ))

omit [∀ j, IsProbabilityMeasure (Q j)] in
lemma mass_eq (h : ∀ i j, Bounded A (k i j)) (hx : ∀ i, Measurable (X i))
    (hy : ∀ j, MeasurePreserving (Y j) ν (Q j)) :
    entryMass μ ν 2 univ univ (table k X Y) =
      ∑ i, ∫ x, rowVar k Q i (X i x) ∂μ := by
  have ht := table_bounded h hx (fun j => (hy j).measurable)
  have he (i j) : (∫ y, power μ 2 (entries (table k X Y) j i) y ∂ν) =
      ∫ x, power ν 2 (table k X Y i j) x ∂μ :=
    ((ht i j).swap_integral (by norm_num)).symm
  have hi (i j) : Integrable (power ν 2 (table k X Y i j)) μ :=
    (ht i j).power_int (by norm_num)
  have hj (i j) : Integrable (power μ 2 (entries (table k X Y) j i)) ν :=
    (ht i j).swap.power_int (by norm_num)
  calc
    _ = ∑ j, ∑ i, ∫ x, power ν 2 (table k X Y i j) x ∂μ := by
      unfold entryMass termSum
      refine sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ (fun i _ => hj i j)]
      exact sum_congr rfl fun i _ => he i j
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← integral_finsetSum _ (fun j _ => hi i j)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
        sum_congr rfl fun j _ => table_square h hy X i j x)

omit [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
lemma row_spread (h : ∀ i j, Bounded A (k i j))
    (hy : ∀ j, MeasurePreserving (Y j) ν (Q j)) (X : I → Ω → S) (x : Ω) :
    spread ν univ (column univ (table k X Y)) x =
      ‖∑ i, vector Q (slice k i (X i x))‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), vector_sum (fun i => slice_lp h i (X i x))]
  unfold spread termSum
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [power, column, table, slice, Real.rpow_two, sq_abs]
  exact law (hy j)
    ((Finset.measurable_sum univ (fun i _ => (h i j).section_measurable (X i x))).pow_const (2:ℕ))

/-- Bounds for the observable kernels and their row and column second moments.
The last condition is the operator inequality on the direct sum of L² spaces
of the column laws. The observations in each row may have different laws. -/
structure Assumptions (μ : Measure Ω) (ν : Measure Ψ) (Q : J → Measure T)
    (X : I → Ω → S) (Y : J → Ψ → T) (k : I → J → S → T → ℝ) (A B C D : ℝ) : Prop where
  hA : 0 ≤ A
  hB : 0 ≤ B
  hC : 0 ≤ C
  hD : 0 ≤ D
  kernels : ∀ i j, Bounded A (k i j)
  measurable : ∀ i, Measurable (X i)
  laws : ∀ j, MeasurePreserving (Y j) ν (Q j)
  indepX : iIndepFun X μ
  indepY : iIndepFun Y ν
  centerX : ∀ i j, ∀ᵐ v ∂Q j, ∫ x, k i j (X i x) v ∂μ = 0
  centerY : ∀ i j, ∀ᵐ x ∂μ, ∫ v, k i j (X i x) v ∂Q j = 0
  row : ∀ i, ∀ᵐ x ∂μ, rowVar k Q i (X i x) ≤ B^2
  col : ∀ j, ∀ᵐ v ∂Q j, colVar k X μ j v ≤ B^2
  total : ∑ i, ∫ x, rowVar k Q i (X i x) ∂μ ≤ C^2
  operator : ∀ w : Space Q, ∑ i, ∫ x, pairing k Q i (X i x) w ^ 2 ∂μ ≤ D^2 * ‖w‖^2

def Z (k : I → J → S → T → ℝ) (X : I → Ω → S) (Y : J → Ψ → T) :=
  statistic univ univ (table k X Y)

section
variable [∀ j, IsSeparable (Q j)]

omit [IsProbabilityMeasure ν] in
lemma conditional_spread_separable (h : Assumptions μ ν Q X Y k A B C D) (hp : 2 ≤ p) :
    (∫ x, spread ν univ (column univ (table k X Y)) x ^ p ∂μ) ^ p⁻¹ ≤
      Real.sqrt ((p*B)^2 + Real.exp 2 * (5*C^2 + 2*p*D^2)) := by
  let U := fun i x => vector Q (slice k i (X i x))
  have hl (i : I) (u : S) := slice_lp (Q := Q) h.kernels i u
  have hm (i : I) : Measurable (fun u => vector Q (slice k i u)) :=
    measurable_vector (fun j => (h.kernels i j).measurable) (hl i)
  have hh (i : I) : Measurable (U i) := (hm i).comp (h.measurable i)
  have hind : iIndepFun U μ :=
    h.indepX.comp (fun i u => vector Q (slice k i u)) hm
  have hsq (i : I) (x : Ω) : ‖U i x‖^2 = rowVar k Q i (X i x) := vector_sq (hl i (X i x))
  have hu (i : I) : ∀ᵐ x ∂μ, ‖U i x‖ ≤ B := by
    filter_upwards [h.row i] with x hx
    exact (sq_le_sq₀ (norm_nonneg _) h.hB).mp ((hsq i x).le.trans hx)
  have hc (i : I) (w : Space Q) : ∫ x, ⟪U i x,w⟫ ∂μ = 0 := by
    apply vector_center (f := fun x => slice k i (X i x)) (A := A) _ _ _ _ w
    · exact fun j => (h.kernels i j).measurable.comp
        (((h.measurable i).comp measurable_fst).prodMk measurable_snd)
    · exact fun x => hl i (X i x)
    · exact fun x j v => (h.kernels i j).le (X i x) v
    · exact fun j => h.centerX i j
  have hv : ∑ i, ∫ x, ‖U i x‖^2 ∂μ ≤ C^2 := by
    simp_rw [hsq]
    exact h.total
  have hd (w : Space Q) : ∑ i, ∫ x, ⟪U i x,w⟫^2 ∂μ ≤ D^2 * ‖w‖^2 := by
    have he (i x) : ⟪U i x,w⟫ = pairing k Q i (X i x) w := vector_inner (hl i (X i x)) w
    simp_rw [he]
    exact h.operator w
  exact spread_bound hp h.hB hh hu hc hind hv hd (row_spread h.kernels h.laws X)

end

section Reduction
open MeasurableSpace
variable {L W F : Type*} [mL : MeasurableSpace L] [mW : MeasurableSpace W]

/-- A measurable set on a product uses only countably many measurable
sets of the second variable. -/
lemma countable_right {s : Set (L × W)} (hs : MeasurableSet s) :
    ∃ G : Set (Set W), G.Countable ∧ generateFrom G ≤ mW ∧
      MeasurableSet[mL.prod (generateFrom G)] s := by
  rw [← generateFrom_prod] at hs
  induction s, hs using generateFrom_induction with
  | hC t ht _ =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ht
    refine ⟨{b}, Set.countable_singleton b, generateFrom_le ?_, ?_⟩
    · intro t ht
      rw [Set.mem_singleton_iff.mp ht]
      exact hb
    · exact MeasurableSet.prod (show MeasurableSet[mL] a from ha)
        (show MeasurableSet[generateFrom {b}] b from measurableSet_generateFrom (by simp))
  | empty =>
    exact ⟨∅, Set.countable_empty, generateFrom_le (by simp), measurableSet_empty (mL.prod (generateFrom ∅))⟩
  | compl t _ ht =>
    obtain ⟨G,hg,hl,ht⟩ := ht
    exact ⟨G,hg,hl,ht.compl⟩
  | iUnion t _ ht =>
    choose g hg hl hm using ht
    refine ⟨⋃ n, g n, Set.countable_iUnion hg, generateFrom_le ?_, ?_⟩
    · intro a ha
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ha
      exact hl n _ (measurableSet_generateFrom hn)
    · refine MeasurableSet.iUnion fun n => ?_
      exact prod_mono le_rfl (generateFrom_mono (Set.subset_iUnion g n)) _ (hm n)

/-- Use the same countably generated σ-algebra for all kernels. -/
lemma countable_family [Countable F] {f : F → L × W → ℝ}
    (hf : ∀ i, Measurable (f i)) :
    ∃ m : MeasurableSpace W, m ≤ mW ∧ @CountablyGenerated W m ∧
      ∀ i, @Measurable (L × W) ℝ (mL.prod m) _ (f i) := by
  have hall (i : F) (n : ℕ) := countable_right (hf i (measurableSet_natGeneratingSequence (α := ℝ) n))
  choose g hg hl hm using hall
  let G := ⋃ i, ⋃ n, g i n
  refine ⟨generateFrom G, generateFrom_le ?_, @CountablyGenerated.mk W (generateFrom G) ⟨G,
    Set.countable_iUnion (fun i => Set.countable_iUnion (hg i)), rfl⟩, ?_⟩
  · intro a ha
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hi
    exact hl i n _ (measurableSet_generateFrom hn)
  · intro i
    let _ : MeasurableSpace (L × W) := mL.prod (generateFrom G)
    rw [← generateFrom_natGeneratingSequence ℝ]
    apply measurable_generateFrom
    rintro _ ⟨n,rfl⟩
    have hsub : g i n ⊆ G := Set.subset_iUnion_of_subset i (Set.subset_iUnion (g i) n)
    exact prod_mono le_rfl (generateFrom_mono hsub) _ (hm i n)

end Reduction

section Factor
variable {R : Type*} [mR : MeasurableSpace R] {e : T → R} {P : J → Measure R}
variable {l : I → J → S → R → ℝ}

/-- A test vector on the reduced column space gives a test vector of the
same norm on the original space, with the same kernel pairings. -/
def pull (he : ∀ j, MeasurePreserving e (Q j) (P j)) (v : Space P) : Space Q :=
  WithLp.toLp 2 fun j => Lp.compMeasurePreserving e (he j) (v j)

omit [∀ j, IsProbabilityMeasure (Q j)] in
lemma norm_pull (he : ∀ j, MeasurePreserving e (Q j) (P j)) (v : Space P) :
    ‖pull he v‖^2 = ‖v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 (fun j => Lp ℝ 2 (P j))]
  exact sum_congr rfl fun j _ => congrArg (fun a : ℝ => a^2) (Lp.norm_compMeasurePreserving (v j) (he j))

omit [Fintype I] [∀ j, IsProbabilityMeasure (Q j)] in
lemma pairing_pull (he : ∀ j, MeasurePreserving e (Q j) (P j))
    (hl : ∀ i j, Bounded A (l i j)) (hk : ∀ i j u y, k i j u y = l i j u (e y))
    (v : Space P) (i : I) (u : S) :
    pairing k Q i u (pull he v) = pairing l P i u v := by
  unfold pairing
  refine sum_congr rfl fun j _ => ?_
  have hm : Measurable (fun y => l i j u y * v j y) :=
    ((hl i j).section_measurable u).mul (Lp.stronglyMeasurable (v j)).measurable
  rw [← law (he j) hm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving (v j) (he j)] with y hy
  change k i j u y * Lp.compMeasurePreserving e (he j) (v j) y = _
  rw [hy, hk]
  rfl

omit [Fintype I] [∀ j, IsProbabilityMeasure (Q j)] in
lemma rowVar_pull (he : ∀ j, MeasurePreserving e (Q j) (P j))
    (hl : ∀ i j, Bounded A (l i j)) (hk : ∀ i j u y, k i j u y = l i j u (e y))
    (i : I) (u : S) : rowVar k Q i u = rowVar l P i u := by
  unfold rowVar
  refine sum_congr rfl fun j _ => ?_
  rw [← law (he j) (((hl i j).section_measurable u).pow_const (2:ℕ))]
  simp only [hk]

omit [Fintype I] [Fintype J] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [∀ j, IsProbabilityMeasure (Q j)] in
lemma mean_pull {P : Measure R} {Q : Measure T} {f : Ω → R → ℝ}
    (he : MeasurePreserving e Q P) (hf : Measurable (Function.uncurry f))
    [IsFiniteMeasure μ] (hc : ∀ᵐ y ∂Q, ∫ x, f x (e y) ∂μ = 0) :
    ∀ᵐ y ∂P, ∫ x, f x y ∂μ = 0 := by
  have hm : Measurable (fun y => ∫ x, f x y ∂μ) :=
    hf.stronglyMeasurable.integral_prod_left'.measurable
  rw [← he.map_eq]
  exact (ae_map_iff he.measurable.aemeasurable (measurableSet_eq_fun hm measurable_const)).mpr hc

omit [IsProbabilityMeasure ν] [∀ j, IsProbabilityMeasure (Q j)] in
lemma factor_assumptions (h : Assumptions μ ν Q X Y k A B C D)
    (he : ∀ j, MeasurePreserving e (Q j) (P j))
    (hme : Measurable e) (hl : ∀ i j, Bounded A (l i j))
    (hk : ∀ i j u y, k i j u y = l i j u (e y)) :
    Assumptions μ ν P X (fun j => e ∘ Y j) l A B C D := by
  have hr := rowVar_pull he hl hk
  have hm (i : I) (j : J) :
      Measurable (fun z : Ω × R => l i j (X i z.1) z.2) :=
    (hl i j).measurable.comp (((h.measurable i).comp measurable_fst).prodMk measurable_snd)
  refine ⟨h.hA, h.hB, h.hC, h.hD, hl, h.measurable,
    fun j => (he j).comp (h.laws j), h.indepX,
    h.indepY.comp (fun _ => e) (fun _ => hme), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    apply mean_pull (f := fun x y => l i j (X i x) y) (he j) (hm i j)
    simpa only [hk] using h.centerX i j
  · intro i j
    filter_upwards [h.centerY i j] with x hx
    rw [← law (he j) ((hl i j).section_measurable (X i x))]
    simpa only [hk] using hx
  · intro i
    simp_rw [← hr]
    exact h.row i
  · intro j
    have hm' : Measurable (colVar l X μ j) := by
      unfold colVar
      refine Finset.measurable_sum _ fun i _ => ?_
      exact ((hm i j).pow_const (2:ℕ)).stronglyMeasurable.integral_prod_left'.measurable
    rw [← (he j).map_eq]
    apply (ae_map_iff (he j).measurable.aemeasurable
      (measurableSet_le hm' measurable_const)).mpr
    simpa only [colVar, hk] using h.col j
  · simp_rw [← hr]
    exact h.total
  · intro w
    have hop := h.operator (pull he w)
    simp_rw [pairing_pull he hl hk, norm_pull] at hop
    exact hop

omit [IsProbabilityMeasure ν] in
lemma factor_spread [MeasurableSpace.CountablyGenerated R]
    (h : Assumptions μ ν Q X Y k A B C D) (hp : 2 ≤ p)
    (hme : Measurable e) (hl : ∀ i j, Bounded A (l i j))
    (hk : ∀ i j u y, k i j u y = l i j u (e y)) :
    (∫ x, spread ν univ (column univ (table k X Y)) x ^ p ∂μ) ^ p⁻¹ ≤
      Real.sqrt ((p*B)^2 + Real.exp 2 * (5*C^2 + 2*p*D^2)) := by
  let P := fun j => (Q j).map e
  have he (j) : MeasurePreserving e (Q j) (P j) := ⟨hme,rfl⟩
  let _ : ∀ j, IsProbabilityMeasure (P j) :=
    fun j => (Measure.isProbabilityMeasure_map_iff hme.aemeasurable).mpr inferInstance
  have ha := conditional_spread_separable (factor_assumptions h he hme hl hk) hp
  have ht : table k X Y = table l X (fun j => e ∘ Y j) := by
    funext i j x y
    exact hk i j (X i x) (Y j y)
  rw [ht]
  exact ha

end Factor

omit [IsProbabilityMeasure ν] in
/-- Reduce the second observation space to the σ-algebra used by the finite
family of kernels. Its L² spaces are separable for every column law. -/
lemma conditional_spread (h : Assumptions μ ν Q X Y k A B C D) (hp : 2 ≤ p) :
    (∫ x, spread ν univ (column univ (table k X Y)) x ^ p ∂μ) ^ p⁻¹ ≤
      Real.sqrt ((p*B)^2 + Real.exp 2 * (5*C^2 + 2*p*D^2)) := by
  let orig := ‹MeasurableSpace T›
  obtain ⟨m,hm,hcount,hk⟩ := countable_family
    (f := fun a : I × J => Function.uncurry (k a.1 a.2))
    (fun a => (h.kernels a.1 a.2).measurable)
  let _ : MeasurableSpace T := orig
  have hid : @Measurable T T orig m id := fun _ ht => hm _ ht
  have hl : ∀ i j, @Bounded S T ‹MeasurableSpace S› m A (k i j) := by
    intro i j
    exact @Bounded.mk S T ‹MeasurableSpace S› m A (k i j) (hk (i,j)) (h.kernels i j).le
  exact @factor_spread Ω Ψ S T I J _ _ _ orig _ _ μ ν Q _ _ p A B C D k X Y T m id k
    hcount h hp hid hl (fun _ _ _ _ => rfl)

/-- The four-term moment inequality for independent rows of bounded
real canonical kernels. Both the moment and its integrability are included. -/
theorem four_terms (h : Assumptions μ ν Q X Y k A B C D) :
    FourTerms.MomentBound (μ.prod ν) (Z k X Y) 90 C D B A := by
  unfold Z
  refine moment_of_spread (μ := μ) (ν := ν) (H := table k X Y) (s := univ) (t := univ)
    h.hA h.hB h.hC h.hD
    (table_bounded h.kernels h.measurable (fun j => (h.laws j).measurable))
    (fun j => Filter.Eventually.of_forall (independent_entries h.kernels h.indepX Y j))
    ?_ (Filter.Eventually.of_forall (independent_columns h.kernels h.indepY X))
    (centered_columns h.kernels h.measurable h.laws h.centerY)
    (col_spread h.laws h.col h.hB)
    ((mass_eq (μ := μ) h.kernels h.measurable h.laws).le.trans h.total)
    (fun _ hp => conditional_spread h hp)
  intro j
  exact ae_all_iff.mpr fun i => law_ae (h.laws j)
    (p := fun v => ∫ x, k i j (X i x) v ∂μ = 0) (h.centerX i j)

/-- A common lower bound r for the rates from all nonzero coefficients
gives the exponential tail, including degenerate scales. -/
theorem exponential_tail (h : Assumptions μ ν Q X Y k A B C D) {t r : ℝ}
    (ht : 0 < t) (hr : 0 ≤ r)
    (rC : C = 0 ∨ r ≤ (t/C)^2) (rD : D = 0 ∨ r ≤ t/D)
    (rB : B = 0 ∨ r ≤ (t/B)^(2/3 : ℝ)) (rA : A = 0 ∨ r ≤ Real.sqrt (t/A)) :
    (μ.prod ν).real {z | t ≤ |Z k X Y z|} ≤
      Real.exp (2 - r / (4 * Real.exp 1 * 90)^2) :=
  FourTerms.tail (four_terms h) (by norm_num) ht h.hC h.hD h.hB h.hA hr rC rD rB rA

theorem tail_min (h : Assumptions μ ν Q X Y k A B C D) {t : ℝ} (ht : 0 < t)
    (hC : 0 < C) (hD : 0 < D) (hB : 0 < B) (hA : 0 < A) :
    (μ.prod ν).real {z | t ≤ |Z k X Y z|} ≤ Real.exp (2 -
      min (min ((t/C)^2) (t/D)) (min ((t/B)^(2/3 : ℝ)) (Real.sqrt (t/A))) /
        (4 * Real.exp 1 * 90)^2) :=
  FourTerms.tail_min (four_terms h) (by norm_num) ht hC hD hB hA

/-- Total standard deviation, operator norm, maximal row or column
standard deviation, and uniform bound, respectively. -/
theorem moment (h : Assumptions μ ν Q X Y k A B C D) (hp : 2 ≤ p) :
    (∫ z, |∑ j, ∑ i, k i j (X i z.1) (Y j z.2)| ^ p ∂μ.prod ν) ^ p⁻¹ ≤
      90 * (Real.sqrt p * C + p*D + p^(3/2 : ℝ)*B + p^2*A) := by
  exact (four_terms h p hp).2

end SomeBounds.Decoupling.Kernels
