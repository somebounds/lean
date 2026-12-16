import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.HittingTime
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic

/-!
# Itô integration on a finite horizon

A simple integrand carries a finite grid and the refinement rule for its Riemann sums.
Use `Partition.simple` and `Partition.elem` for explicit left-endpoint sums.
The predictable domain is the closure in L²(P; L²((0,T], dt)). This order of
integration makes the squared path norm exactly the random clock.

`itoInt h T H` is an L² class. Here `h` supplies the Brownian motion, filtration
and probability law. All equalities of representatives are almost sure. The
vector hypothesis requires joint independence of future increments from the past.
`pred_atRisk_borel` covers bounded measurable tests along a continuous adapted process.
`stopped` integrates on the stochastic interval (0,τ]. `hit` is capped at T.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace ItoIntegral
variable {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
  {T s t : ℝ≥0} {B : ℝ≥0 → Ω → ℝ}

/-! ## Brownian increments and natural filtrations -/

/-- Lebesgue measure on nonnegative time. The restriction discards the collapsed negative half-line. -/
def time : Measure ℝ≥0 := ((volume : Measure ℝ).map Real.toNNReal).restrict (Ioi 0)

theorem time_Ioc (s t : ℝ≥0) : time (Ioc s t) = ENNReal.ofReal (t - (s : ℝ)) := by
  have hp : Real.toNNReal ⁻¹' Ioc s t = Ioc (s : ℝ) t := by
    ext x
    simp [Real.toNNReal_le_iff_le_coe, Real.lt_toNNReal_iff_coe_lt]
  rw [time, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc s t ⊆ Ioi (0 : ℝ≥0) from fun _ h => zero_le.trans_lt h.1),
    Measure.map_apply (by fun_prop) measurableSet_Ioc, hp, Real.volume_Ioc]

abbrev dt (T : ℝ≥0) := time.restrict (Ioc 0 T)

instance finiteTime (T : ℝ≥0) : IsFiniteMeasure (dt T) :=
  ⟨by rw [dt, Measure.restrict_apply_univ, time_Ioc]; exact ENNReal.ofReal_lt_top⟩

/-- The increment is independent of the entire past σ-field. -/
structure IsAdaptedBrownian (B : ℝ≥0 → Ω → ℝ) (F : Filtration ℝ≥0 m) (P : Measure Ω)
    : Prop extends IsBrownianReal B P where
  adapted : Adapted F B
  future : ∀ s t : ℝ≥0, s ≤ t →
    Indep (F s) (MeasurableSpace.comap (B t - B s) inferInstance) P

theorem natural (h : IsBrownianReal B P) (hm : ∀ t, StronglyMeasurable (B t)) :
    IsAdaptedBrownian B (Filtration.natural B hm) P := by
  refine ⟨h, (Filtration.stronglyAdapted_natural hm).adapted, fun s t hst => ?_⟩
  rw [Filtration.natural_eq_comap]
  have hi := (h.indepFun_shift s).symm.comp (measurable_id) (measurable_pi_apply (t - s))
  simp only [Function.comp_def, id_eq, add_tsub_cancel_of_le hst] at hi
  exact hi

theorem exists_natural (h : IsBrownianReal B P) :
    ∃ (C : ℝ≥0 → Ω → ℝ) (hm : ∀ t, StronglyMeasurable (C t)),
      (∀ t, C t =ᵐ[P] B t) ∧ IsAdaptedBrownian C (Filtration.natural C hm) P := by
  let u := TopologicalSpace.denseSeq ℝ≥0
  let X := fun n => (h.aemeasurable (u n)).mk (B (u n))
  have ha : ∀ᵐ ω ∂P, Continuous (B · ω) ∧ ∀ n, B (u n) ω = X n ω :=
    h.cont.and (ae_all_iff.mpr fun n => (h.aemeasurable (u n)).ae_eq_mk)
  obtain ⟨N, hsub, hN, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  have good (ω) (hω : ω ∉ N) : Continuous (B · ω) ∧ ∀ n, B (u n) ω = X n ω :=
    Classical.byContradiction fun hn => hω (hsub hn)
  let C := fun t => Nᶜ.indicator (B t)
  have hm (t) : StronglyMeasurable (C t) := by
    obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp
      (TopologicalSpace.denseRange_denseSeq ℝ≥0 t)
    choose k hk using hv
    have meas (n) : Measurable (C (v n)) := by
      rw [← hk n]
      have eq : C (u (k n)) = Nᶜ.indicator (X (k n)) :=
        Set.indicator_congr fun ω hω => (good ω hω).2 _
      rw [show TopologicalSpace.denseSeq ℝ≥0 = u from rfl, eq]
      exact (h.aemeasurable _).measurable_mk.indicator hN.compl
    apply (measurable_of_tendsto_metrizable meas _).stronglyMeasurable
    apply tendsto_pi_nhds.mpr
    intro ω
    by_cases hω : ω ∈ N
    · simp [C, hω]
    · simpa [C, hω, Function.comp_def] using ((good ω hω).1.tendsto t).comp ht
  have he : ∀ᵐ ω ∂P, ∀ t, C t ω = B t ω := by
    filter_upwards [show ∀ᵐ ω ∂P, ω ∉ N from ae_iff.mpr (by simpa using hzero)] with ω hω
    simp [C, hω]
  have eq (t) : C t =ᵐ[P] B t := he.mono fun _ hw => hw t
  exact ⟨C, hm, eq, natural ⟨h.toIsPreBrownianReal.congr (fun t => (eq t).symm),
    (h.cont.and he).mono fun ω hw => by simpa only [hw.2] using hw.1⟩ hm⟩

variable {d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}

def inc (W : Fin d → ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) (i : Fin d) :=
  W i t ω - W i s ω

/-- The standard vector Brownian hypothesis, including joint independence of the
future increment vector from the common filtration. -/
structure IsBrownianVec (W : Fin d → ℝ≥0 → Ω → ℝ) (F : Filtration ℝ≥0 m) (P : Measure Ω) :
    Prop where
  coord : ∀ i, IsAdaptedBrownian (W i) F P
  indep : ∀ s t, s ≤ t → iIndepFun (fun i ω => inc W s t ω i) P
  future : ∀ s t, s ≤ t → Indep (F s) (MeasurableSpace.comap (inc W s t) inferInstance) P

theorem IsAdaptedBrownian.vec (h : IsAdaptedBrownian B F P) :
    IsBrownianVec (fun _ : Fin 1 => B) F P := by
  refine ⟨fun _ => h, fun s t hst => ?_, fun s t hst => ?_⟩
  · have := (h.hasLaw_eval 0).isProbabilityMeasure
    exact iIndepFun.of_subsingleton
  · apply indep_of_indep_of_le_right (h.future s t hst)
    have hv : Measurable[MeasurableSpace.comap (B t - B s) inferInstance]
        (inc (fun _ : Fin 1 => B) s t) := by
      let : MeasurableSpace Ω := MeasurableSpace.comap (B t - B s) inferInstance
      apply Measurable.of_eval
      intro i
      exact Measurable.of_comap_le (f := B t - B s) le_rfl
    exact hv.comap_le

theorem IsBrownianVec.law (h : IsBrownianVec W F P) (i : Fin d) (hst : s ≤ t) :
    HasLaw (fun ω => inc W s t ω i) (gaussianReal 0 (t - s)) P := by
  have e : nndist (t : ℝ) (s : ℝ) = t - s := by
    ext
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)), NNReal.coe_sub hst]
  rw [← e]
  exact (h.coord i).hasLaw_sub t s

theorem natural_complete [P.IsComplete] (h : IsBrownianReal B P) :
    ∃ hm : ∀ t, StronglyMeasurable (B t), IsAdaptedBrownian B (Filtration.natural B hm) P := by
  have hm (t) : StronglyMeasurable (B t) :=
    (h.aemeasurable t).nullMeasurable.measurable_of_complete.stronglyMeasurable
  exact ⟨hm,natural h hm⟩

theorem IsBrownianVec.of_independent
    (hc : ∀ i, IsAdaptedBrownian (W i) F P)
    (hi : iIndepFun (fun i ω t => W i t ω) P)
    (hf : ∀ s t, s ≤ t → Indep (F s) (MeasurableSpace.comap (inc W s t) inferInstance) P) :
    IsBrownianVec W F P := by
  refine ⟨hc,fun s t _ => ?_,hf⟩
  exact hi.comp (fun _ (b : ℝ≥0 → ℝ) => b t - b s)
    (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))


/-! ## One-step conditional integration -/

section
section Step

variable [IsProbabilityMeasure P]

/-- Fubini for a nonnegative one-step payoff, conditioning on the past statistic X. -/
theorem step_integral {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    {X : Ω → A} {Y : Ω → D} (hx : Measurable X) (hy : Measurable Y) (hi : IndepFun X Y P)
    (f : A → D → ℝ) (g : A → ℝ) (hf : Measurable (Function.uncurry f))
    (hg : Measurable g) (hn : ∀ a b, 0 ≤ f a b)
    (hfin : ∀ a, Integrable (fun ω => f a (Y ω)) P)
    (he : ∀ a, (∫ ω, f a (Y ω) ∂P) = g a)
    (hint : Integrable (fun ω => g (X ω)) P) :
    Integrable (fun ω => f (X ω) (Y ω)) P ∧
    (∫ ω, f (X ω) (Y ω) ∂P) = ∫ ω, g (X ω) ∂P := by
  have hfa (a) : Measurable (f a) := hf.comp (measurable_const.prodMk measurable_id)
  have H a : (∫ y, f a y ∂P.map Y) = g a := by
    rw [integral_map hy.aemeasurable (hfa a).aestronglyMeasurable, he]
  have hp : Integrable (Function.uncurry f) ((P.map X).prod (P.map Y)) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨ae_of_all _ fun a => ?_, ?_⟩
    · exact (integrable_map_measure (hfa a).aestronglyMeasurable hy.aemeasurable).mpr (hfin a)
    · simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hn _ _), H]
      exact (integrable_map_measure hg.aestronglyMeasurable hx.aemeasurable).mpr hint
  have hxy := (hx.prodMk hy).aemeasurable (μ := P)
  have eq := hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  constructor
  · rw [← eq] at hp
    exact (integrable_map_measure hf.aestronglyMeasurable hxy).mp hp
  · change (∫ ω, Function.uncurry f (X ω, Y ω) ∂P) = _
    rw [← integral_map hxy hf.aestronglyMeasurable, eq, integral_prod _ hp]
    simp only [Function.uncurry_apply_pair, H]
    exact integral_map hx.aemeasurable hg.aestronglyMeasurable

def lin (c y : Fin d → ℝ) := ∑ i, c i * y i
def energy (c : Fin d → ℝ) := ∑ i, c i ^ 2

theorem IsBrownianVec.lin_moments (h : IsBrownianVec W F P) (hst : s ≤ t) (c : Fin d → ℝ)
    (x : ℝ) :
    Integrable (fun ω => (x + lin c (inc W s t ω)) ^ 2) P ∧
    (∫ ω, (x + lin c (inc W s t ω)) ^ 2 ∂P) = x ^ 2 + (t - (s : ℝ)) * energy c := by
  let Z := fun i ω => c i * inc W s t ω i
  let U := ∑ i, Z i
  have hZ (i) : MemLp (Z i) 2 P := (h.law i hst).hasGaussianLaw.memLp_two.const_mul _
  have hU : MemLp U 2 P := by
    change MemLp (fun ω => (∑ i, Z i) ω) 2 P
    simp only [Finset.sum_apply]
    exact memLp_finsetSum _ (fun i _ => hZ i)
  have eU (ω) : lin c (inc W s t ω) = U ω := by simp [lin, U, Z, Finset.sum_apply]
  simp_rw [eU]
  have mU : (∫ ω, U ω ∂P) = 0 := by
    simp only [U, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hZ i).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    rw [show Z i = (fun ω => c i * inc W s t ω i) from rfl, integral_const_mul,
      (h.law i hst).integral_eq, integral_id_gaussianReal, mul_zero]
  have vU : Var[U; P] = (t - (s : ℝ)) * energy c := by
    rw [show U = ∑ i, Z i from rfl, IndepFun.variance_sum (fun i _ => hZ i), energy, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro i _
      unfold Z
      rw [variance_const_mul, (h.law i hst).variance_eq, variance_id_gaussianReal,
        NNReal.coe_sub hst, mul_comm]
    · intro i _ j _ hij
      exact ((h.indep s t hst).indepFun hij).comp
        (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  rw [variance_eq_sub hU, mU] at vU
  have hu := hU.integrable (by norm_num)
  refine ⟨((memLp_const x).add hU).integrable_sq, ?_⟩
  simp_rw [show ∀ a : ℝ, (x + a)^2 = x^2 + (2*x)*a + a^2 by intro a; ring]
  rw [integral_add (f := fun ω => x^2 + (2*x)*U ω) ((integrable_const (x^2)).add (hu.const_mul (2*x))) hU.integrable_sq,
    integral_add (integrable_const _) (hu.const_mul _), integral_const_mul, mU]
  simpa [Pi.pow_apply] using vU

omit [IsProbabilityMeasure P] in
theorem IsBrownianVec.lin_mgf (h : IsBrownianVec W F P) (hst : s ≤ t)
    (c : Fin d → ℝ) (r : ℝ) :
    (∫ ω, Real.exp (r * lin c (inc W s t ω)) ∂P) =
      Real.exp (r ^ 2 / 2 * ((t - (s : ℝ)) * energy c)) := by
  let f := fun (i : Fin d) (x : ℝ) => Real.exp (r * c i * x)
  have H i : (∫ ω, f i (inc W s t ω i) ∂P) =
      Real.exp ((t - (s : ℝ)) * (r * c i) ^ 2 / 2) := by
    simpa [mgf, f, NNReal.coe_sub hst] using mgf_gaussianReal (h.law i hst) (r*c i)
  simp only [lin, Finset.mul_sum, ← mul_assoc, Real.exp_sum]
  rw [(h.indep s t hst).integral_fun_prod_comp (f := f)
    (fun i => (h.law i hst).aemeasurable) (fun i => by unfold f; fun_prop)]
  simp only [H, ← Real.exp_sum, energy, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end Step

end

/-! ## Predictable partitions and Riemann sums -/

section
def Gap (S : Finset ℝ≥0) (s t : ℝ≥0) := ∀ x ∈ S, s < x → t ≤ x

/-- Induction along the increasing enumeration of a finite grid between a and b. -/
theorem walk (S : Finset ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) {Q : ℝ≥0 → Prop}
    (ha : Q a) (step : ∀ s t, a ≤ s → s < t → t ≤ b → Gap S s t → Q s → Q t) : Q b := by
  induction S using Finset.induction_on_max generalizing b with
  | empty =>
    rcases hab.eq_or_lt with rfl | h
    · exact ha
    exact step a b le_rfl h le_rfl (by simp [Gap]) ha
  | insert x S hx ih =>
    by_cases h : a < x ∧ x < b
    · apply step x b h.1.le h.2 le_rfl
      · intro y hy hl
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (lt_irrefl _ hl).elim
        · exact (not_lt.mpr (hx y hy).le hl).elim
      apply ih h.1.le
      intro u v hu huv hv hg
      apply step u v hu huv (hv.trans h.2.le)
      intro y hy hy'
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hv
      · exact hg y hy hy'
    · apply ih hab
      intro u v hu huv hv hg
      apply step u v hu huv hv
      intro y hy hy'
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hv.trans (le_of_not_gt fun hh => h ⟨hu.trans_lt hy', hh⟩)
      · exact hg y hy hy'

/-- A simple process with a finite grid. The recursion for acc specifies its
Riemann sum on *every* refinement, including partial terminal intervals. -/
structure SimplePred (F : Filtration ℝ≥0 m) (T : ℝ≥0) where
  grid : Finset ℝ≥0
  val : ℝ≥0 → Ω → ℝ
  acc : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ
  zero : ∀ B ω, acc B 0 ω = 0
  bound : ∃ C : ℝ, ∀ t ω, ‖val t ω‖ ≤ C
  meas : ∀ ω, Measurable (fun t => val t ω)
  step : ∀ s t, s < t → t ≤ T → Gap grid s t →
    Measurable[F s] (val t) ∧ (∀ u ∈ Ioc s t, val u = val t) ∧
    ∀ B ω, acc B t ω = acc B s ω + val t ω * (B t ω - B s ω)

namespace SimplePred

def block (F : Filtration ℝ≥0 m) (T a b : ℝ≥0) (x : Ω → ℝ)
    (hx : Measurable[F a] x) (hb : ∃ C : ℝ, ∀ ω, ‖x ω‖ ≤ C) (hab : a ≤ b) :
    SimplePred F T where
  grid := {a,b}
  val t ω := (Ioc a b).indicator (fun _ => x ω) t
  acc B t ω := x ω * (B (min t b) ω - B (min t a) ω)
  zero := by simp
  bound := by
    obtain ⟨C, h⟩ := hb
    exact ⟨max C 0, fun t ω => by
      simp only [indicator]; split
      · exact (h ω).trans (le_max_left _ _)
      · simp⟩
  meas _ := measurable_const.indicator measurableSet_Ioc
  step s t hst _ hg := by
    have ha := hg a (by simp)
    have hb' := hg b (by simp)
    rcases le_or_gt t a with h | h
    · have hn : ∀ u ≤ t, u ∉ Ioc a b := fun _ hu hh => (hu.trans h).not_gt hh.1
      simp [hn t le_rfl, show s ≤ a from hst.le.trans h, min_eq_left h,
        min_eq_left (h.trans hab),
        min_eq_left (hst.le.trans (h.trans hab))]
      exact fun u _ hu => by funext ω; simp [hn u hu]
    have has : a ≤ s := le_of_not_gt fun h' => h.not_ge (ha h')
    rcases le_or_gt t b with ht | ht
    · have hm : Measurable[F s] x := hx.mono (F.mono has) le_rfl
      simp only [indicator_of_mem (show t ∈ Ioc a b from ⟨h, ht⟩),
        min_eq_left ht, min_eq_left (hst.le.trans ht), min_eq_right has, min_eq_right h.le]
      refine ⟨hm, fun u hu => ?_, fun B ω => ?_⟩
      · funext ω
        exact indicator_of_mem (show u ∈ Ioc a b from ⟨has.trans_lt hu.1, hu.2.trans ht⟩) _
      · ring
    · have hbs : b ≤ s := le_of_not_gt fun h' => ht.not_ge (hb' h')
      simp [ht.not_ge, min_eq_right ht.le, min_eq_right hbs, min_eq_right has, min_eq_right h.le]
      exact fun u hu _ => by funext ω; simp [(hbs.trans_lt hu).not_ge]

def combine (H : SimplePred F T) (r : ℝ) (G : SimplePred F T) : SimplePred F T where
  grid := H.grid ∪ G.grid
  val t ω := r * H.val t ω + G.val t ω
  acc B t ω := r * H.acc B t ω + G.acc B t ω
  zero := by simp [H.zero, G.zero]
  bound := by
    obtain ⟨a, ha⟩ := H.bound
    obtain ⟨b, hb⟩ := G.bound
    refine ⟨‖r‖ * a + b, fun t ω => (norm_add_le _ _).trans ?_⟩
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha t ω) (norm_nonneg r)) (hb t ω)
  meas ω := (measurable_const.mul (H.meas ω)).add (G.meas ω)
  step s t hst ht hg := by
    obtain ⟨hm, hv, he⟩ := H.step s t hst ht fun x hx => hg x (Finset.mem_union_left _ hx)
    obtain ⟨gm, gv, ge⟩ := G.step s t hst ht fun x hx => hg x (Finset.mem_union_right _ hx)
    refine ⟨(measurable_const.mul hm).add gm, fun u hu => ?_, fun B ω => ?_⟩
    · rw [hv u hu, gv u hu]
    · rw [he, ge]; ring

def restrict (H : SimplePred F T) (t : ℝ≥0) : SimplePred F (min t T) :=
  ⟨H.grid, H.val, H.acc, H.zero, H.bound, H.meas,
    fun _ _ h h' => H.step _ _ h (h'.trans (min_le_right _ _))⟩

theorem mem (H : SimplePred F T) (ω : Ω) (t : ℝ≥0) :
    MemLp (fun u => H.val u ω) 2 (dt t) := by
  obtain ⟨C,h⟩ := H.bound
  exact MemLp.of_bound (H.meas ω).aestronglyMeasurable C (ae_of_all _ fun u => h u ω)

end SimplePred

def elemItoInt (B : ℝ≥0 → Ω → ℝ) (H : SimplePred F T) := H.acc B T

theorem elemItoInt_combine (r : ℝ) (H G : SimplePred F T) :
    elemItoInt B (H.combine r G) = r • elemItoInt B H + elemItoInt B G := rfl

def clock (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (ω : Ω) := ∫ u, H u ω ^ 2 ∂dt T

theorem clock_step (H : SimplePred F T) (hst : s < t) (ht : t ≤ T) (hg : Gap H.grid s t)
    (ω : Ω) : clock t H.val ω = clock s H.val ω + (t - (s : ℝ)) * H.val t ω ^ 2 := by
  have hu := Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ s from zero_le) hst.le
  have hsub : Ioc s t ⊆ Ioc (0 : ℝ≥0) t := Ioc_subset_Ioc_left zero_le
  have hd : Disjoint (Ioc (0 : ℝ≥0) s) (Ioc s t) := disjoint_left.mpr fun _ hx hy =>
    hy.1.not_ge hx.2
  have hi := (H.mem ω t).integrable_sq
  unfold clock dt
  rw [← hu, setIntegral_union hd measurableSet_Ioc (H.mem ω s).integrable_sq
    (hi.mono_measure (Measure.restrict_mono_set time hsub))]
  congr 1
  calc
    _ = ∫ _ in Ioc s t, H.val t ω ^ 2 ∂time := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu'
      dsimp only
      rw [(H.step s t hst ht hg).2.1 u hu']
    _ = _ := by
      rw [setIntegral_const, Measure.real, time_Ioc, ENNReal.toReal_ofReal
        (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst.le)), smul_eq_mul]

end

/-! ## Elementary martingales -/

section
theorem SimplePred.coeff (H : SimplePred F T) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : ℝ≥0) (hm : Measurable (H.val t)) (p : ℝ≥0∞) : MemLp (H.val t) p P := by
  obtain ⟨C,h⟩ := H.bound
  exact MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ (h t))

theorem elem_state (h : IsAdaptedBrownian B F P) (H : SimplePred F T) (ht : t ≤ T) :
    Measurable[F t] (H.acc B t) ∧ MemLp (H.acc B t) 2 P ∧
    Measurable[F t] (clock t H.val) ∧ Integrable (clock t H.val) P := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure

  refine walk H.grid (a := 0) (b := t) zero_le (Q := fun u =>
    Measurable[F u] (H.acc B u) ∧ MemLp (H.acc B u) 2 P ∧
    Measurable[F u] (clock u H.val) ∧ Integrable (clock u H.val) P) ?_ ?_
  · rw [show H.acc B 0 = fun _ => 0 from funext (H.zero B),
      show clock 0 H.val = fun _ => 0 by ext; simp [clock, dt]]
    exact ⟨measurable_const, memLp_const _, measurable_const, integrable_const _⟩
  intro u v _ huv hv hg ih
  obtain ⟨hm, -, he⟩ := H.step u v huv (hv.trans ht) hg
  have hc := H.coeff P v (hm.mono (F.le _) le_rfl)
  have hd := (h.hasLaw_sub v u).hasGaussianLaw.memLp_two
  rw [show H.acc B v = _ from funext (he B),
    show clock v H.val = _ from funext (clock_step H huv (hv.trans ht) hg)]
  have mv := hm.mono (F.mono huv.le) le_rfl
  exact ⟨(ih.1.mono (F.mono huv.le) le_rfl).add (mv.mul ((h.adapted v).sub
    ((h.adapted u).mono (F.mono huv.le) le_rfl))), ih.2.1.add ((hc ∞).fun_mul hd),
    (ih.2.2.1.mono (F.mono huv.le) le_rfl).add (measurable_const.mul (mv.pow_const 2)),
    ih.2.2.2.add ((hc 2).integrable_sq.const_mul _)⟩

theorem elem_set (h : IsAdaptedBrownian B F P) (H : SimplePred F T)
    (hst : s ≤ t) (ht : t ≤ T) (A : Set Ω) (hA : MeasurableSet[F s] A) :
    (∫ ω in A, H.acc B s ω ∂P) = ∫ ω in A, H.acc B t ω ∂P := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  refine walk H.grid hst (Q := fun v => (∫ ω in A, H.acc B s ω ∂P) =
    ∫ ω in A, H.acc B v ω ∂P) rfl ?_
  intro u v hu huv hv hg ih
  obtain ⟨hm, -, he⟩ := H.step u v huv (hv.trans ht) hg
  have hd := (h.hasLaw_sub v u).hasGaussianLaw.memLp_two
  have hc := H.coeff P v (hm.mono (F.le _) le_rfl) ∞
  have hz : (∫ ω in A, H.val v ω * (B v ω - B u ω) ∂P) = 0 := by
    have hm' := hm.indicator (F.mono hu A hA)
    have hi : IndepFun (A.indicator (H.val v)) (B v - B u) P :=
      indep_of_indep_of_le_left (h.future u v huv.le) hm'.comap_le
    rw [← integral_indicator (F.le s A hA)]
    simp_rw [← Pi.sub_apply, Set.indicator_mul_left]
    rw [hi.integral_fun_mul_eq_mul_integral
      (hm'.mono (F.le _) le_rfl).aestronglyMeasurable hd.aestronglyMeasurable,
      (h.hasLaw_sub v u).integral_eq, integral_id_gaussianReal, mul_zero]
  rw [ih, show H.acc B v = _ from funext (he B)]
  dsimp only
  rw [integral_add (g := fun ω => H.val v ω * (B v ω - B u ω)) ((elem_state h H (huv.le.trans (hv.trans ht))).2.1.integrable
      (by norm_num)).integrableOn ((hc.fun_mul hd : MemLp _ 2 P).integrable
      (by norm_num)).integrableOn, hz, add_zero]

theorem elem_martingale (h : IsAdaptedBrownian B F P) (H : SimplePred F T) :
    Martingale (fun t => elemItoInt B (H.restrict t)) F P := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hm (u) : StronglyMeasurable[F u] (H.acc B (min u T)) :=
    ((elem_state h H (min_le_right u T)).1.mono (F.mono (min_le_left _ _)) le_rfl).stronglyMeasurable
  have hi (u) := (elem_state h H (min_le_right u T)).2.1.integrable (by norm_num)
  refine ⟨hm, fun i j hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le i) (hi j)
    (fun _ _ _ => (hi i).integrableOn) (fun A hA _ => ?_) (hm i).aestronglyMeasurable).symm
  rcases le_total i T with h' | h'
  · rw [min_eq_left h']
    exact elem_set h H (le_min hij h') (min_le_right _ _) A hA
  · rw [min_eq_right h', min_eq_right (h'.trans hij)]

theorem elem_mean (h : IsAdaptedBrownian B F P) (H : SimplePred F T) :
    (∫ ω, elemItoInt B H ω ∂P) = 0 := by
  simpa [elemItoInt, H.zero] using
    (elem_set h H (s := 0) zero_le le_rfl univ MeasurableSet.univ).symm

end

/-! ## Finite-dimensional quadratic and exponential identities -/

section
def clockVec (T : ℝ≥0) (H : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) := ∑ i, clock T (H i) ω

def elemVec (W : Fin d → ℝ≥0 → Ω → ℝ) (H : Fin d → SimplePred F T) (t : ℝ≥0) (ω : Ω) :=
  ∑ i, (H i).acc (W i) t ω

def dol (r x v : ℝ) := Real.exp (r*x - r^2 / 2 * v)

theorem elemVec_exact [IsProbabilityMeasure P] (h : IsBrownianVec W F P)
    (H : Fin d → SimplePred F T) (r : ℝ) :
    (∫ ω, elemVec W H T ω ^ 2 ∂P) = (∫ ω, clockVec T (fun i => (H i).val) ω ∂P) ∧
    (∫ ω, dol r (elemVec W H T ω) (clockVec T (fun i => (H i).val) ω) ∂P) = 1 := by
  let X := elemVec W H
  let V t := clockVec t (fun i => (H i).val)
  refine walk (Finset.univ.biUnion fun i => (H i).grid) (a := 0) (b := T) zero_le
    (Q := fun t => (∫ ω, X t ω ^ 2 ∂P) = (∫ ω, V t ω ∂P) ∧
      (∫ ω, dol r (X t ω) (V t ω) ∂P) = 1) ?_ ?_
  · simp [X, V, elemVec, SimplePred.zero, clockVec, clock, dt, dol]
  intro s t _ hst ht hg ih
  let c (ω : Ω) (i : Fin d) := (H i).val t ω
  have gap (i) : Gap (H i).grid s t := fun x hx =>
    hg x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  have st (i) := (H i).step s t hst ht (gap i)
  have past (i) := elem_state (h.coord i) (H i) (hst.le.trans ht)
  have mx : Measurable[F s] (X s) := Finset.measurable_sum _ fun i _ => (past i).1
  have mv : Measurable[F s] (V s) := Finset.measurable_sum _ fun i _ => (past i).2.2.1
  have mc : Measurable[F s] c := by
    let : MeasurableSpace Ω := F s
    exact Measurable.of_eval fun i => (st i).1
  have my : Measurable (inc W s t) := Measurable.of_eval fun i =>
    (((h.coord i).adapted t).mono (F.le _) le_rfl).sub
      (((h.coord i).adapted s).mono (F.le _) le_rfl)
  let Z (ω : Ω) := (X s ω, V s ω, c ω)
  have mz : Measurable[F s] Z := mx.prodMk (mv.prodMk mc)
  have hi : IndepFun Z (inc W s t) P :=
    indep_of_indep_of_le_left (h.future s t hst.le) mz.comap_le
  have xeq (ω) : X t ω = X s ω + lin (c ω) (inc W s t ω) := by
    simp only [X, elemVec, lin, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (st i).2.2 _ _
  have veq (ω) : V t ω = V s ω + (t - (s : ℝ)) * energy (c ω) := by
    simp only [V, clockVec, energy, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => clock_step (H i) hst ht (gap i) ω

  constructor
  · have ix : Integrable (fun ω => X s ω ^ 2) P :=
      (memLp_finsetSum _ (fun i _ => (past i).2.1)).integrable_sq
    have iv : Integrable (V s) P :=
      integrable_finsetSum _ fun i _ => (past i).2.2.2
    have ic : Integrable (fun ω => (t - (s : ℝ)) * energy (c ω)) P :=
      (integrable_finsetSum _ fun i _ => ((H i).coeff P t
        ((st i).1.mono (F.le _) le_rfl) 2).integrable_sq).const_mul _
    let f := fun (a : ℝ × ℝ × (Fin d → ℝ)) (b : Fin d → ℝ) => (a.1 + lin a.2.2 b)^2
    let g := fun (a : ℝ × ℝ × (Fin d → ℝ)) => a.1^2 + (t - (s : ℝ)) * energy a.2.2
    have eq := (step_integral (mz.mono (F.le _) le_rfl) my hi f g
      (by unfold f Function.uncurry lin; fun_prop) (by unfold g energy; fun_prop)
      (fun _ _ => sq_nonneg _) (fun a => (h.lin_moments hst.le a.2.2 a.1).1)
      (fun a => (h.lin_moments hst.le a.2.2 a.1).2) (ix.add ic)).2
    simp_rw [xeq, veq]
    rw [integral_add iv ic, ← ih.1, ← integral_add ix ic]
    exact eq
  · let f := fun (a : ℝ × ℝ × (Fin d → ℝ)) (b : Fin d → ℝ) =>
      dol r (a.1 + lin a.2.2 b) (a.2.1 + (t - (s : ℝ)) * energy a.2.2)
    let g := fun (a : ℝ × ℝ × (Fin d → ℝ)) => dol r a.1 a.2.1
    have e a : (∫ ω, f a (inc W s t ω) ∂P) = g a := by
      have fac (ω) : f a (inc W s t ω) =
          Real.exp (r*a.1 - r^2 / 2 * (a.2.1 + (t - (s : ℝ))*energy a.2.2)) *
          Real.exp (r * lin a.2.2 (inc W s t ω)) := by
        rw [← Real.exp_add]; unfold f dol; congr 1; ring
      simp_rw [fac]
      rw [integral_const_mul, h.lin_mgf hst.le, ← Real.exp_add]
      unfold g dol
      congr 1
      ring
    have eq := (step_integral (mz.mono (F.le _) le_rfl) my hi f g
      (by unfold f Function.uncurry lin dol energy; fun_prop) (by unfold g dol; fun_prop)
      (fun _ _ => (Real.exp_pos _).le) (fun a => Integrable.of_integral_ne_zero
        (by rw [e]; exact (Real.exp_pos _).ne')) e
      (Integrable.of_integral_ne_zero (ih.2.trans_ne one_ne_zero))).2
    simp_rw [xeq, veq]
    exact eq.trans ih.2

theorem elem_exact (h : IsAdaptedBrownian B F P) (H : SimplePred F T) (r : ℝ) :
    (∫ ω, elemItoInt B H ω ^ 2 ∂P) = (∫ ω, clock T H.val ω ∂P) ∧
    (∫ ω, dol r (elemItoInt B H ω) (clock T H.val ω) ∂P) = 1 := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  simpa [elemVec, clockVec, elemItoInt] using elemVec_exact h.vec (fun _ => H) r

end

/-! ## Random L² paths -/

section
/-- The path norm is the square root of the sample clock. -/
abbrev Paths (T : ℝ≥0) := Lp ℝ 2 (dt T)
abbrev Space (T : ℝ≥0) (P : Measure Ω) := Lp (Paths T) 2 P

theorem norm2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : Lp E 2 P) :
    ‖x‖ ^ 2 = ∫ ω, ‖x ω‖ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem norm2_real (x : Lp ℝ 2 P) : ‖x‖ ^ 2 = ∫ ω, (x ω)^2 ∂P := by
  simp only [norm2 x, Real.norm_eq_abs, sq_abs]

theorem SimplePred.path_mem [IsProbabilityMeasure P] (H : SimplePred F T) :
    MemLp (fun ω => (H.mem ω T).toLp (fun u => H.val u ω)) 2 P := by
  let Q (t : ℝ≥0) := ∃ f : Ω → Paths T, MemLp f 2 P ∧
    ∀ ω, ⇑(f ω) =ᵐ[dt T] (Ioc 0 t).indicator (fun u => H.val u ω)
  have all : Q T := by
    refine walk H.grid (a := 0) (b := T) zero_le (Q := Q) ?_ ?_
    · refine ⟨fun _ => 0, memLp_const _, fun ω => ?_⟩
      filter_upwards [Lp.coeFn_zero ℝ 2 (dt T)] with u hu
      exact hu.trans (by simp)
    intro s t _ hst ht hg hq
    obtain ⟨f,hf,he⟩ := hq
    obtain ⟨hm,hv,-⟩ := H.step s t hst ht hg
    let e := indicatorConstLp (μ := dt T) 2 (measurableSet_Ioc (a := s) (b := t))
      (measure_ne_top _ _) (1 : ℝ)
    have hc := H.coeff P t (hm.mono (F.le _) le_rfl) 2
    refine ⟨fun ω => f ω + H.val t ω • e, hf.add (hc.smul (memLp_const (p := ∞) e)), fun ω => ?_⟩
    have he' : ⇑e =ᵐ[dt T] (Ioc s t).indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    filter_upwards [he ω, he', Lp.coeFn_add (f ω) (H.val t ω • e),
      Lp.coeFn_smul (H.val t ω) e] with u h1 h2 h3 h4
    rw [h3, Pi.add_apply, h1, h4, Pi.smul_apply, h2, smul_eq_mul]
    by_cases hu : u ∈ Ioc s t
    · have h0 : u ∈ Ioc (0 : ℝ≥0) t := ⟨zero_le.trans_lt hu.1, hu.2⟩
      have hs : u ∉ Ioc (0 : ℝ≥0) s := fun hj => hu.1.not_ge hj.2
      simp [hs, hu, h0, hv u hu]
    · have hu' : u ∈ Ioc (0 : ℝ≥0) t ↔ u ∈ Ioc (0 : ℝ≥0) s := by
        rw [← Ioc_union_Ioc_eq_Ioc zero_le hst.le, mem_union]; simp [hu]
      simp only [ite_eq_right hu, mul_zero, add_zero, indicator, hu']
  obtain ⟨f,hf,he⟩ := all
  convert hf using 1
  funext ω
  apply Lp.ext
  refine (H.mem ω T).coeFn_toLp.trans ?_
  refine EventuallyEq.trans ?_ (he ω).symm
  filter_upwards [ae_restrict_mem (μ := time) (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := T))]
    with u hu using (indicator_of_mem hu (fun u => H.val u ω)).symm

variable {H G : ℝ≥0 → Ω → ℝ}

/-- Equality of physical integrands as paths for almost every sample. -/
def Represents (x : Space T P) (H : ℝ≥0 → Ω → ℝ) :=
  ∀ᵐ ω ∂P, ⇑(x ω) =ᵐ[dt T] (fun u => H u ω)

theorem Represents.unique {x y : Space T P} (hx : Represents x H) (hy : Represents y H) :
    x = y := Lp.ext ((hx.and hy).mono fun _ h => Lp.ext (h.1.trans h.2.symm))

theorem Represents.combine {x y : Space T P} (hx : Represents x H) (hy : Represents y G)
    (r : ℝ) : Represents (r • x + y) (r • H + G) := by
  filter_upwards [hx, hy, Lp.coeFn_add (r • x) y, Lp.coeFn_smul r x] with ω hh hg ha hb
  rw [ha, Pi.add_apply, hb, Pi.smul_apply]
  filter_upwards [hh, hg, Lp.coeFn_add (r • x ω) (y ω), Lp.coeFn_smul r (x ω)] with u h1 h2 h3 h4
  rw [h3, Pi.add_apply, h4, Pi.smul_apply, h1, h2]
  rfl

theorem Represents.clock {x : Space T P} (hx : Represents x H) :
    (fun ω => ‖x ω‖^2) =ᵐ[P] ItoIntegral.clock T H := by
  filter_upwards [hx] with ω hω
  rw [norm2_real]
  exact integral_congr_ae (hω.mono fun _ h => congrArg (· ^ 2) h)

section

def inp (P : Measure Ω) [IsProbabilityMeasure P] (S : SimplePred F T) : Space T P :=
  S.path_mem.toLp _

theorem inp_rep (P : Measure Ω) [IsProbabilityMeasure P] (S : SimplePred F T) :
    Represents (inp P S) S.val := by
  filter_upwards [(S.path_mem (P := P)).coeFn_toLp] with ω hω
  rw [inp, hω]
  exact (S.mem ω T).coeFn_toLp

theorem inp_combine (P : Measure Ω) [IsProbabilityMeasure P] (S R : SimplePred F T) (r : ℝ) :
    inp P (S.combine r R) = r • inp P S + inp P R :=
  (inp_rep P _).unique ((inp_rep P S).combine (inp_rep P R) r)

def out (h : IsAdaptedBrownian B F P) (S : SimplePred F T) : Lp ℝ 2 P :=
  (elem_state h S le_rfl).2.1.toLp (elemItoInt B S)

theorem out_ae (h : IsAdaptedBrownian B F P) (S : SimplePred F T) :
    ⇑(out h S) =ᵐ[P] elemItoInt B S := (elem_state h S le_rfl).2.1.coeFn_toLp

theorem out_combine (h : IsAdaptedBrownian B F P) (S R : SimplePred F T) (r : ℝ) :
    out h (S.combine r R) = r • out h S + out h R := by
  apply Lp.ext
  filter_upwards [out_ae h (S.combine r R), out_ae h S, out_ae h R,
    Lp.coeFn_add (r • out h S) (out h R), Lp.coeFn_smul r (out h S)] with ω ha hb hc hd he
  rw [ha, hd, Pi.add_apply, he, Pi.smul_apply, hb, hc]
  rfl

variable [IsProbabilityMeasure P]

theorem elem_norm (h : IsAdaptedBrownian B F P) (S : SimplePred F T) :
    ‖out h S‖ = ‖inp P S‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm2_real, norm2 (inp P S), integral_congr_ae (inp_rep P S).clock,
    ← (elem_exact h S 0).1]
  exact integral_congr_ae ((out_ae h S).mono fun _ hw => congrArg (· ^ 2) hw)

theorem elem_dist (h : IsAdaptedBrownian B F P) (S R : SimplePred F T) :
    dist (out h S) (out h R) = dist (inp P S) (inp P R) := by
  simpa [dist_eq_norm, out_combine, inp_combine, sub_eq_neg_add] using
    elem_norm h (R.combine (-1) S)

end

end

/-! ## Extension by isometry -/

section
variable [IsProbabilityMeasure P] {H G : ℝ≥0 → Ω → ℝ}

/-- Closure in L²(P; L²((0,T],dt)), with no choice of pointwise values on null sets. -/
def L2Pred (F : Filtration ℝ≥0 m) (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ≥0)
    (H : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ x : Space T P, Represents x H ∧ ∃ S : ℕ → SimplePred F T,
    Tendsto (fun n => inp P (S n)) atTop (𝓝 x)

def IntegralLimit (h : IsAdaptedBrownian B F P) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ)
    (y : Lp ℝ 2 P) : Prop :=
  ∃ x : Space T P, Represents x H ∧ ∃ S : ℕ → SimplePred F T,
    Tendsto (fun n => inp P (S n)) atTop (𝓝 x) ∧ Tendsto (fun n => out h (S n)) atTop (𝓝 y)

theorem L2Pred.exists_limit (h : IsAdaptedBrownian B F P) (hH : L2Pred F P T H) :
    ∃ y, IntegralLimit h T H y := by
  obtain ⟨x,hx,S,hs⟩ := hH
  have hc : CauchySeq (fun n => out h (S n)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp only [elem_dist]
    exact cauchySeq_iff_tendsto_dist_atTop_0.mp hs.cauchySeq
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y,x,hx,S,hs,hy⟩

theorem IntegralLimit.unique {h : IsAdaptedBrownian B F P} {y z : Lp ℝ 2 P}
    (hy : IntegralLimit h T H y) (hz : IntegralLimit h T H z) : y = z := by
  obtain ⟨x,hx,S,hs,hy'⟩ := hy
  obtain ⟨u,hu,R,hr,hz'⟩ := hz
  obtain rfl := hx.unique hu
  have e := tendsto_nhds_unique_of_eventuallyEq (hy'.dist hz') (hs.dist hr)
    (Eventually.of_forall fun n => elem_dist h (S n) (R n))
  exact dist_eq_zero.mp (e.trans (dist_self _))

open Classical in
/-- The L²-class of the Itô integral. Its values off the predictable subspace are set to zero. -/
def itoInt (h : IsAdaptedBrownian B F P) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) : Lp ℝ 2 P :=
  if hy : ∃ y, IntegralLimit h T H y then hy.choose else 0

theorem ito_limit (h : IsAdaptedBrownian B F P) (hH : L2Pred F P T H) :
    IntegralLimit h T H (itoInt h T H) := by
  rw [itoInt, dite_eq_left (hH.exists_limit h)]
  exact (hH.exists_limit h).choose_spec

theorem SimplePred.pred (P : Measure Ω) [IsProbabilityMeasure P] (S : SimplePred F T) :
    L2Pred F P T S.val := ⟨_, inp_rep P S, fun _ => S, tendsto_const_nhds⟩

theorem ito_simple (h : IsAdaptedBrownian B F P) (S : SimplePred F T) :
    ⇑(itoInt h T S.val) =ᵐ[P] elemItoInt B S := by
  have e : itoInt h T S.val = out h S := (ito_limit h (S.pred P)).unique
    ⟨_, inp_rep P S, fun _ => S, tendsto_const_nhds, tendsto_const_nhds⟩
  rw [e]
  exact out_ae h S

theorem L2Pred.combine (hH : L2Pred F P T H) (hG : L2Pred F P T G) (r : ℝ) :
    L2Pred F P T (r • H + G) := by
  obtain ⟨x,hx,S,hs⟩ := hH
  obtain ⟨u,hu,R,hr⟩ := hG
  refine ⟨_, hx.combine hu r, fun n => (S n).combine r (R n), ?_⟩
  simp only [inp_combine]
  exact (hs.const_smul r).add hr

theorem ito_linear (h : IsAdaptedBrownian B F P) (hH : L2Pred F P T H)
    (hG : L2Pred F P T G) (r : ℝ) :
    itoInt h T (r • H + G) = r • itoInt h T H + itoInt h T G := by
  obtain ⟨x,hx,S,hs,hy⟩ := ito_limit h hH
  obtain ⟨u,hu,R,hr,hz⟩ := ito_limit h hG
  refine (ito_limit h (hH.combine hG r)).unique
    ⟨_, hx.combine hu r, fun n => (S n).combine r (R n), ?_, ?_⟩
  · simp only [inp_combine]
    exact (hs.const_smul r).add hr
  · simp only [out_combine]
    exact (hy.const_smul r).add hz

theorem ito_isometry (h : IsAdaptedBrownian B F P) (hH : L2Pred F P T H) :
    (∫ ω, (itoInt h T H ω)^2 ∂P) = ∫ ω, clock T H ω ∂P := by
  obtain ⟨x,hx,S,hs,hy⟩ := ito_limit h hH
  have hn := tendsto_nhds_unique_of_eventuallyEq hy.norm hs.norm
    (Eventually.of_forall fun n => elem_norm h (S n))
  rw [← norm2_real, hn, norm2]
  exact integral_congr_ae hx.clock

omit [IsProbabilityMeasure P] in
theorem inner_integral (x y : Lp ℝ 2 P) :
    inner ℝ x y = ∫ ω, x ω * y ω ∂P := by
  simp [L2.inner_def, mul_comm]

theorem ito_mean (h : IsAdaptedBrownian B F P) (hH : L2Pred F P T H) :
    (∫ ω, itoInt h T H ω ∂P) = 0 := by
  obtain ⟨x,hx,S,hs,hy⟩ := ito_limit h hH
  let u := (memLp_const (p := 2) (μ := P) (1 : ℝ)).toLp _
  have hu (y : Lp ℝ 2 P) : inner ℝ y u = ∫ ω, y ω ∂P := by
    rw [inner_integral]
    apply integral_congr_ae
    simp [u]
  rw [← hu]
  apply tendsto_nhds_unique_of_eventuallyEq (hy.inner tendsto_const_nhds) tendsto_const_nhds
  exact Eventually.of_forall fun n => (hu _).trans
    ((integral_congr_ae (out_ae h (S n))).trans (elem_mean h _))

end

/-! ## Vector integrals and polarization -/

section
variable [IsProbabilityMeasure P] {H G : Fin d → ℝ≥0 → Ω → ℝ}

def itoIntVec (h : IsBrownianVec W F P) (T : ℝ≥0) (H : Fin d → ℝ≥0 → Ω → ℝ) :
    Lp ℝ 2 P := ∑ i, itoInt (h.coord i) T (H i)

theorem vec_linear (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i))
    (hG : ∀ i, L2Pred F P T (G i)) (r : ℝ) :
    itoIntVec h T (r • H + G) = r • itoIntVec h T H + itoIntVec h T G := by
  simp only [itoIntVec, Pi.add_apply, Pi.smul_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => ito_linear _ (hH i) (hG i) r

theorem vec_mean (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i)) :
    (∫ ω, itoIntVec h T H ω ∂P) = 0 := by
  unfold itoIntVec
  rw [integral_congr_ae (Lp.coeFn_fun_finsetSum _ _),
    integral_finsetSum _ fun _ _ => (Lp.memLp _).integrable (by norm_num)]
  exact Finset.sum_eq_zero fun i _ => ito_mean _ (hH i)

theorem vec_limit (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i)) :
    ∃ (x : Fin d → Space T P) (S : ℕ → Fin d → SimplePred F T),
      (∀ i, Represents (x i) (H i)) ∧
      (∀ i, Tendsto (fun n => inp P (S n i)) atTop (𝓝 (x i))) ∧
      Tendsto (fun n => ∑ i, out (h.coord i) (S n i)) atTop (𝓝 (itoIntVec h T H)) := by
  have hl (i) := ito_limit (h.coord i) (hH i)
  unfold IntegralLimit at hl
  choose x hx using hl
  choose S hS using fun i => (hx i).2
  exact ⟨x, fun n i => S i n, fun i => (hx i).1, fun i => (hS i).1,
    tendsto_finsetSum _ (fun i _ => (hS i).2)⟩

omit [IsProbabilityMeasure P] in
theorem out_sum_ae (h : IsBrownianVec W F P) (S : Fin d → SimplePred F T) :
    ⇑(∑ i, out (h.coord i) (S i)) =ᵐ[P] elemVec W S T := by
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => out_ae (h.coord i) (S i))] with ω hω
  exact Finset.sum_congr rfl fun i _ => hω i

omit [IsProbabilityMeasure P] in
theorem rep_clockVec {x : Fin d → Space T P} (hx : ∀ i, Represents (x i) (H i)) :
    (∫ ω, clockVec T H ω ∂P) = ∑ i, ‖x i‖^2 := by
  have hi (i) : Integrable (fun ω => ‖x i ω‖^2) P :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  unfold clockVec
  rw [integral_finsetSum _ fun i _ => (hi i).congr (hx i).clock]
  exact Finset.sum_congr rfl fun i _ =>
    (integral_congr_ae (hx i).clock.symm).trans (norm2 _).symm

theorem vec_norm (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i))
    {x : Fin d → Space T P} (hx : ∀ i, Represents (x i) (H i)) :
    ‖itoIntVec h T H‖^2 = ∑ i, ‖x i‖^2 := by
  obtain ⟨u,S,hu,hs,hy⟩ := vec_limit h hH
  obtain rfl := show u = x from funext fun i => (hu i).unique (hx i)
  refine tendsto_nhds_unique_of_eventuallyEq (hy.norm.pow 2)
    (tendsto_finsetSum _ fun i _ => (hs i).norm.pow 2) (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [norm2_real, ← rep_clockVec (fun i => inp_rep P (S n i)), ← (elemVec_exact h (S n) 0).1]
  exact integral_congr_ae ((out_sum_ae h (S n)).mono fun _ hw => congrArg (· ^ 2) hw)

theorem vec_isometry (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i)) :
    (∫ ω, (itoIntVec h T H ω)^2 ∂P) = ∫ ω, clockVec T H ω ∂P := by
  obtain ⟨x,_,hx,-⟩ := vec_limit h hH
  rw [← norm2_real, vec_norm h hH hx, rep_clockVec hx]

theorem vec_cross (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i))
    (hG : ∀ i, L2Pred F P T (G i)) :
    (∫ ω, itoIntVec h T H ω * itoIntVec h T G ω ∂P) =
      ∑ i, ∫ ω, ∫ u, H i u ω * G i u ω ∂dt T ∂P := by
  obtain ⟨x,_,hx,-⟩ := vec_limit h hH
  obtain ⟨y,_,hy,-⟩ := vec_limit h hG
  have hd := vec_norm h (H := (-1 : ℝ) • G + H)
    (fun i => (hG i).combine (hH i) (-1)) (x := fun i => (-1 : ℝ) • y i + x i)
    (fun i => (hy i).combine (hx i) (-1))
  rw [vec_linear h hG hH] at hd
  simp only [neg_one_smul, ← sub_eq_neg_add, norm_sub_sq_real, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, vec_norm h hH hx, vec_norm h hG hy] at hd
  have e : inner ℝ (itoIntVec h T H) (itoIntVec h T G) = ∑ i, inner ℝ (x i) (y i) := by
    linarith
  rw [← inner_integral, e]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx i,hy i] with ω hh hg
  rw [inner_integral]
  exact integral_congr_ae ((hh.and hg).mono fun _ he => congrArg₂ (· * ·) he.1 he.2)

theorem ito_cross (h : IsAdaptedBrownian B F P) {U V : ℝ≥0 → Ω → ℝ}
    (hU : L2Pred F P T U) (hV : L2Pred F P T V) :
    (∫ ω, itoInt h T U ω * itoInt h T V ω ∂P) =
      ∫ ω, ∫ u, U u ω * V u ω ∂dt T ∂P := by
  simpa [itoIntVec] using vec_cross h.vec (H := fun _ => U) (G := fun _ => V)
    (fun _ => hU) (fun _ => hV)

end

/-! ## Exponential integrability by Fatou -/

section
theorem extract_paths (x : Fin d → Space T P) (u : ℕ → Fin d → Space T P)
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (x i))) (s : Finset (Fin d)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ ω ∂P, ∀ i ∈ s, Tendsto (fun n => u (k n) i ω) atTop (𝓝 (x i ω)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨k,hk,ha⟩ := ih
    obtain ⟨l,hl,hb⟩ :=
      (tendstoInMeasure_of_tendsto_Lp ((hu j).comp hk.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨k ∘ l, hk.comp hl, ?_⟩
    filter_upwards [ha,hb] with ω hw hw' i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hw'
    · exact (hw i hi).comp hl.tendsto_atTop

theorem exp_fatou {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hn : ∀ n ω, 0 ≤ f n ω) (hg : ∀ ω, 0 ≤ g ω)
    (he : ∀ n, (∫ ω, f n ω ∂P) = 1)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Integrable g P ∧ (∫ ω, g ω ∂P) ≤ 1 := by
  have hi (n) := Integrable.of_integral_ne_zero ((he n).trans_ne one_ne_zero)
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) hl
  have h0 : 0 ≤ᵐ[P] g := ae_of_all _ hg
  have hle : (∫⁻ ω, ENNReal.ofReal (g ω) ∂P) ≤ 1 := by
    calc
      _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f n ω)) atTop ∂P :=
        lintegral_congr_ae (hl.mono fun _ h => (ENNReal.tendsto_ofReal h).liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P) atTop :=
        lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)
      _ = 1 := by
        have e (n) := ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hn n))
        simp_rw [← e, he]
        simp
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal h0).mpr (hle.trans_lt ENNReal.one_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

variable [IsProbabilityMeasure P] {H : Fin d → ℝ≥0 → Ω → ℝ}

theorem vec_doleans (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i)) (r : ℝ) :
    Integrable (fun ω => dol r (itoIntVec h T H ω) (clockVec T H ω)) P ∧
    (∫ ω, dol r (itoIntVec h T H ω) (clockVec T H ω) ∂P) ≤ 1 := by
  obtain ⟨x,S,hx,hs,hy⟩ := vec_limit h hH
  obtain ⟨k,hk,hk'⟩ := extract_paths x (fun n i => inp P (S n i)) hs Finset.univ
  have ho : TendstoInMeasure P (fun n => elemVec W (S (k n)) T) atTop (itoIntVec h T H) :=
    TendstoInMeasure.congr (fun n => out_sum_ae h (S (k n))) EventuallyEq.rfl
      (tendstoInMeasure_of_tendsto_Lp (hy.comp hk.tendsto_atTop))
  obtain ⟨l,hl,hl'⟩ := ho.exists_seq_tendsto_ae
  let R n := S (k (l n))
  refine exp_fatou (f := fun n ω =>
    dol r (elemVec W (R n) T ω) (clockVec T (fun i => (R n i).val) ω))
    (fun _ _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (fun n => (elemVec_exact h (R n) r).2) ?_
  have hu : ∀ᵐ ω ∂P, ∀ n i, ‖inp P (R n i) ω‖ ^ 2 = clock T (R n i).val ω :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => (inp_rep P (R n i)).clock
  have hv : ∀ᵐ ω ∂P, ∀ i, ‖x i ω‖^2 = clock T (H i) ω :=
    ae_all_iff.mpr fun i => (hx i).clock
  filter_upwards [hk',hl',hu,hv] with ω ha hb hc hd
  have hv' : Tendsto (fun n => clockVec T (fun i => (R n i).val) ω) atTop
      (𝓝 (clockVec T H ω)) := by
    simp only [clockVec, ← hc, ← hd]
    exact tendsto_finsetSum _ fun i hi => ((ha i hi).comp hl.tendsto_atTop).norm.pow 2
  exact ((tendsto_const_nhds.mul hb).sub (tendsto_const_nhds.mul hv')).rexp

theorem vec_mgf (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i))
    {K : ℝ} (hb : ∀ᵐ ω ∂P, clockVec T H ω ≤ K) (r : ℝ) :
    Integrable (fun ω => Real.exp (r * itoIntVec h T H ω)) P ∧
    (∫ ω, Real.exp (r * itoIntVec h T H ω) ∂P) ≤ Real.exp (r^2 * K / 2) := by
  obtain ⟨hi,hle⟩ := vec_doleans h hH r
  let C := Real.exp (r^2 * K / 2)
  have hn : ∀ᵐ ω ∂P, Real.exp (r * itoIntVec h T H ω) ≤
      C * dol r (itoIntVec h T H ω) (clockVec T H ω) := by
    filter_upwards [hb] with ω hω
    unfold C dol
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hω (sq_nonneg r)]
  have hf := (hi.const_mul C).mono_nonneg
    (f := fun ω => Real.exp (r * itoIntVec h T H ω))
    (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le) hn
  refine ⟨hf,(integral_mono_ae hf (hi.const_mul C) hn).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hle

theorem ito_doleans (h : IsAdaptedBrownian B F P) {U : ℝ≥0 → Ω → ℝ}
    (hu : L2Pred F P T U) (r : ℝ) :
    Integrable (fun ω => dol r (itoInt h T U ω) (clock T U ω)) P ∧
    (∫ ω, dol r (itoInt h T U ω) (clock T U ω) ∂P) ≤ 1 := by
  simpa [clockVec, itoIntVec] using vec_doleans h.vec (H := fun _ => U) (fun _ => hu) r

theorem ito_mgf (h : IsAdaptedBrownian B F P) {U : ℝ≥0 → Ω → ℝ} (hu : L2Pred F P T U)
    {K : ℝ} (hb : ∀ᵐ ω ∂P, clock T U ω ≤ K) (r : ℝ) :
    Integrable (fun ω => Real.exp (r * itoInt h T U ω)) P ∧
    (∫ ω, Real.exp (r * itoInt h T U ω) ∂P) ≤ Real.exp (r^2 * K / 2) := by
  simpa [itoIntVec] using vec_mgf h.vec (H := fun _ => U) (fun _ => hu)
    (K := K) (by simpa [clockVec] using hb) r

end

/-! ## Bounded convergence in the two L² spaces -/

section
/-- Dominated convergence in Hilbert-valued L², used once in time and once in probability. -/
theorem bounded_L2_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [IsFiniteMeasure P] {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ n, MemLp (f n) 2 P) (C : ℝ) (hc : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ C)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    ∃ hg : MemLp g 2 P, Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have hg0 : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C := by
    filter_upwards [hl,ae_all_iff.mpr hc] with ω hw hb
    exact le_of_tendsto hw.norm (Eventually.of_forall hb)
  have hg := MemLp.of_bound (p := 2)
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) hl) C hg0
  refine ⟨hg,?_⟩
  · let D := fun n ω => ‖f n ω - g ω‖ ^ 2
    have hm (n) : AEStronglyMeasurable (D n) P :=
      ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm.pow 2
    have hb (n) : ∀ᵐ ω ∂P, ‖D n ω‖ ≤ (C+C)^2 := by
      filter_upwards [hg0,hc n] with ω hw h'
      simp only [D, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖f n ω - g ω‖))]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h' hw)) 2
    have hd : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [hl] with ω hw
      simpa [D] using ((hw.sub (tendsto_const_nhds (x := g ω))).norm.pow 2)
    have lim := tendsto_integral_of_dominated_convergence (fun _ => (C+C)^2) hm
      (integrable_const _) hb hd
    have eq (n) : (∫ ω, D n ω ∂P) = ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2 := by
      rw [← MemLp.toLp_sub, norm2]
      exact integral_congr_ae (((hf n).sub hg).coeFn_toLp.symm.mono fun _ he =>
        congrArg (fun v => ‖v‖ ^ 2) he)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [eq, Real.sqrt_sq (norm_nonneg _)] using lim.sqrt

/-- Dominated approximation need only hold for dt-a.e. time on P-a.e. path. -/
theorem bounded_path_limit [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    {U : ℕ → ℝ≥0 → Ω → ℝ} {x : ℕ → Space T P} (hx : ∀ n, Represents (x n) (U n))
    (C : ℝ) (hc : ∀ n, ∀ᵐ ω ∂P, ∀ᵐ t ∂dt T, ‖U n t ω‖ ≤ C)
    (hl : ∀ᵐ ω ∂P, ∀ᵐ t ∂dt T, Tendsto (fun n => U n t ω) atTop (𝓝 (H t ω))) :
    ∃ z : Space T P, Represents z H ∧ Tendsto x atTop (𝓝 z) := by
  let g (ω : Ω) := limUnder atTop (fun n => x n ω)
  have hw : ∀ᵐ ω ∂P, ⇑(g ω) =ᵐ[dt T] (fun t => H t ω) ∧
      Tendsto (fun n => x n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [ae_all_iff.mpr hx, ae_all_iff.mpr hc, hl] with ω ha hb he
    have hlim : ∀ᵐ t ∂dt T, Tendsto (fun n => x n ω t) atTop (𝓝 (H t ω)) := by
      filter_upwards [ae_all_iff.mpr ha, he] with t ht ht'
      exact ht'.congr fun n => (ht n).symm
    have bd (n) : ∀ᵐ t ∂dt T, ‖x n ω t‖ ≤ C := by
      filter_upwards [ha n,hb n] with t ht hu
      rwa [ht]
    obtain ⟨h,ht⟩ := bounded_L2_limit (fun n => Lp.memLp (x n ω)) C bd hlim
    simp only [Lp.toLp_coeFn] at ht
    rw [show g ω = _ from ht.limUnder_eq]
    exact ⟨h.coeFn_toLp,ht⟩
  let D := Real.sqrt (∫ _ : ℝ≥0, C^2 ∂dt T)
  have bd (n) : ∀ᵐ ω ∂P, ‖x n ω‖ ≤ D := by
    filter_upwards [hx n,hc n] with ω ha hb
    apply Real.le_sqrt_of_sq_le
    rw [norm2]
    apply integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _))
      (integrable_const _)
    filter_upwards [ha,hb] with t ht hu
    rw [ht]
    exact pow_le_pow_left₀ (norm_nonneg _) hu 2
  obtain ⟨hg,hg'⟩ := bounded_L2_limit (fun n => Lp.memLp (x n)) D bd (hw.mono fun _ h => h.2)
  simp only [Lp.toLp_coeFn] at hg'
  refine ⟨hg.toLp g,?_,hg'⟩
  filter_upwards [hg.coeFn_toLp,hw] with ω ha hb
  rw [ha]
  exact hb.1

theorem L2Pred.bounded_limit [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    {U : ℕ → ℝ≥0 → Ω → ℝ} (hu : ∀ n, L2Pred F P T (U n))
    (C : ℝ) (hc : ∀ n, ∀ᵐ ω ∂P, ∀ᵐ t ∂dt T, ‖U n t ω‖ ≤ C)
    (hl : ∀ᵐ ω ∂P, ∀ᵐ t ∂dt T, Tendsto (fun n => U n t ω) atTop (𝓝 (H t ω))) :
    L2Pred F P T H := by
  unfold L2Pred at hu
  choose x hx using hu
  obtain ⟨z,hz,ht⟩ := bounded_path_limit (fun n => (hx n).1) C hc hl
  have hm : z ∈ closure (range (inp P (F := F) (T := T))) := by
    apply isClosed_closure.mem_of_tendsto ht
    refine Eventually.of_forall fun n => ?_
    obtain ⟨S,hs⟩ := (hx n).2
    exact mem_closure_of_tendsto hs (Eventually.of_forall fun k => ⟨S k,rfl⟩)
  obtain ⟨u,hu',hlim⟩ := mem_closure_iff_seq_limit.mp hm
  choose R hR using hu'
  exact ⟨z,hz,R,by simp only [hR]; exact hlim⟩

theorem bounded_approx_limit [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (S : ℕ → SimplePred F T) (C : ℝ)
    (hc : ∀ n, ∀ t ∈ Ioc 0 T, ∀ ω, ‖(S n).val t ω‖ ≤ C)
    (hl : ∀ ω, ∀ t ∈ Ioc 0 T, Tendsto (fun n => (S n).val t ω) atTop (𝓝 (H t ω))) :
    ∃ x : Space T P, Represents x H ∧ Tendsto (fun n => inp P (S n)) atTop (𝓝 x) := by
  exact bounded_path_limit (fun n => inp_rep P (S n)) C
    (fun n => ae_of_all _ fun ω => (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hc n t ht ω)
    (ae_of_all _ fun ω => (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hl ω t ht)

end

/-! ## Left-endpoint dyadic approximation -/

section
/-- Finite sums include the empty partition. -/
def SimplePred.sum (S : ℕ → SimplePred F T) : ℕ → SimplePred F T
  | 0 => SimplePred.block F T 0 0 (fun _ => 0) measurable_const ⟨0, by simp⟩ le_rfl
  | n+1 => (SimplePred.sum S n).combine 1 (S n)

theorem SimplePred.sum_val (S : ℕ → SimplePred F T) (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    (SimplePred.sum S N).val t ω = ∑ j ∈ Finset.range N, (S j).val t ω := by
  induction N with
  | zero => simp [SimplePred.sum, SimplePred.block]
  | succ n ih => simp [SimplePred.sum, SimplePred.combine, ih, Finset.sum_range_succ]

theorem SimplePred.sum_int (S : ℕ → SimplePred F T) (N : ℕ) (ω : Ω) :
    elemItoInt B (SimplePred.sum S N) ω = ∑ j ∈ Finset.range N, elemItoInt B (S j) ω := by
  induction N with
  | zero => simp [SimplePred.sum, SimplePred.block, elemItoInt]
  | succ n ih =>
    rw [SimplePred.sum, elemItoInt_combine, Pi.add_apply, Pi.smul_apply, one_smul, ih,
      Finset.sum_range_succ]

/-- The usual finite partition description. Only indices below n are constrained. -/
structure Partition (F : Filtration ℝ≥0 m) (T : ℝ≥0) where
  n : ℕ
  u : ℕ → ℝ≥0
  x : ℕ → Ω → ℝ
  start : u 0 = 0
  ordered : ∀ i < n, u i < u (i+1)
  last : u n ≤ T
  past : ∀ i < n, Measurable[F (u i)] (x i)
  bounded : ∀ i < n, ∃ C : ℝ, ∀ ω, ‖x i ω‖ ≤ C

def Partition.cell (D : Partition F T) (i : ℕ) : SimplePred F T :=
  if hi : i < D.n then
    SimplePred.block F T (D.u i) (D.u (i+1)) (D.x i) (D.past i hi) (D.bounded i hi)
      (D.ordered i hi).le
  else SimplePred.block F T 0 0 (fun _ => 0) measurable_const ⟨0,by simp⟩ le_rfl

def Partition.simple (D : Partition F T) := SimplePred.sum D.cell D.n

theorem Partition.val (D : Partition F T) (t : ℝ≥0) (ω : Ω) :
    D.simple.val t ω =
      ∑ i ∈ Finset.range D.n, (Ioc (D.u i) (D.u (i+1))).indicator (fun _ => D.x i ω) t := by
  rw [simple,SimplePred.sum_val]
  exact Finset.sum_congr rfl fun i hi => by
    simp only [cell,dite_eq_left (Finset.mem_range.mp hi),SimplePred.block]

theorem Partition.elem (D : Partition F T) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    elemItoInt B D.simple ω =
      ∑ i ∈ Finset.range D.n, D.x i ω * (B (D.u (i+1)) ω - B (D.u i) ω) := by
  have hle : ∀ i ≤ D.n, D.u i ≤ T := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact D.last
    | of_succ k hk ih => exact (D.ordered k hk).le.trans ih
  rw [simple, SimplePred.sum_int]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [cell,dite_eq_left hi',elemItoInt,SimplePred.block,
    min_eq_right (hle (i+1) hi'), min_eq_right (hle i hi'.le)]

/-- Strict left endpoint, including when t is itself a positive grid point. -/
def left (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌈t * 2^n⌉₊ - 1 : ℕ) : ℝ≥0) / 2^n

theorem left_cell (n : ℕ) {t : ℝ≥0} (ht : 0 < t) (j : ℕ) :
    t ∈ Ioc ((j : ℝ≥0) / 2^n) ((j.succ : ℝ≥0) / 2^n) ↔ j = ⌈t * 2^n⌉₊ - 1 := by
  have hp : (0 : ℝ≥0) < 2^n := by positivity
  have h : 0 < ⌈t * 2^n⌉₊ := Nat.ceil_pos.mpr (mul_pos ht hp)
  rw [mem_Ioc, div_lt_iff₀ hp, le_div_iff₀ hp, ← Nat.lt_ceil, ← Nat.ceil_le]
  omega

theorem left_limit {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n => left n t) atTop (𝓝[≤] t) := by
  have cell n := (left_cell n ht _).mpr rfl
  have le (n) : left n t ≤ t := (cell n).1.le
  refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_, Eventually.of_forall le⟩
  have hlim : Tendsto (fun n : ℕ => (t : ℝ) - (1/2 : ℝ)^n) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun n => ?_) (fun n => le n)
  have hb := NNReal.coe_le_coe.mpr (cell n).2
  simp only [NNReal.coe_div, Nat.cast_succ, NNReal.coe_add, NNReal.coe_one, NNReal.coe_pow,
    NNReal.coe_ofNat, add_div] at hb
  simp only [left, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, div_pow, one_pow]
  exact sub_le_iff_le_add.mpr hb

/-- One may specify paths and bounds only up to the horizon. -/
structure BoundedLeft (F : Filtration ℝ≥0 m) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : ∀ t ≤ T, Measurable[F t] (H t)
  leftCont : ∀ ω, ∀ t ∈ Ioc 0 T, ContinuousWithinAt (fun u => H u ω) (Iic t) t
  bound : ∃ C : ℝ, ∀ t ≤ T, ∀ ω, ‖H t ω‖ ≤ C

variable {H : ℝ≥0 → Ω → ℝ}

def dyadic (h : BoundedLeft F T H) (n : ℕ) : SimplePred F T :=
  SimplePred.sum (fun j =>
    let a : ℝ≥0 := j / 2^n
    SimplePred.block F T a (↑j.succ / 2^n) (H (min a T))
      ((h.adapted _ (min_le_right _ _)).mono (F.mono (min_le_left _ _)) le_rfl)
      (by obtain ⟨C,hC⟩ := h.bound; exact ⟨C,hC _ (min_le_right _ _)⟩)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) zero_le)) ⌈T * 2^n⌉₊

theorem dyadic_eval (h : BoundedLeft F T H) (n : ℕ) (ht : t ∈ Ioc 0 T) (ω : Ω) :
    (dyadic h n).val t ω = H (left n t) ω := by
  let k := ⌈t * 2^n⌉₊ - 1
  have hk : k ∈ Finset.range ⌈T * 2^n⌉₊ := by
    have hp : 0 < ⌈t * 2^n⌉₊ := Nat.ceil_pos.mpr (mul_pos ht.1 (by positivity))
    have hb := Nat.ceil_mono (mul_le_mul_of_nonneg_right ht.2 (show (0 : ℝ≥0) ≤ 2^n from zero_le))
    rw [Finset.mem_range]
    unfold k
    omega
  rw [dyadic, SimplePred.sum_val, Finset.sum_eq_single_of_mem k hk]
  · have hkt := (left_cell n ht.1 k).mpr rfl
    simp only [SimplePred.block, indicator_of_mem hkt, min_eq_left (hkt.1.le.trans ht.2)]
    rfl
  · intro j _ hj
    simp only [SimplePred.block, indicator_of_notMem (mt (left_cell n ht.1 j).mp hj)]

theorem BoundedLeft.approx [IsProbabilityMeasure P] (h : BoundedLeft F T H) :
    ∃ x : Space T P, Represents x H ∧
      Tendsto (fun n => inp P (dyadic h n)) atTop (𝓝 x) := by
  obtain ⟨C,hC⟩ := h.bound
  refine bounded_approx_limit (dyadic h) C ?_ ?_
  · intro n t ht ω
    rw [dyadic_eval h n ht ω]
    exact hC _ (((left_cell n ht.1 _).mpr rfl).1.le.trans ht.2) ω
  · intro ω t ht
    simp_rw [fun n => dyadic_eval h n ht ω]
    exact (h.leftCont ω t ht).tendsto.comp (left_limit ht.1)

theorem BoundedLeft.pred [IsProbabilityMeasure P] (h : BoundedLeft F T H) :
    L2Pred F P T H := by
  obtain ⟨x,hx,he⟩ := h.approx (P := P)
  exact ⟨x,hx,dyadic h,he⟩

theorem pred_of_bounded_left [IsProbabilityMeasure P] (ha : Adapted F H)
    (hl : ∀ ω t, ContinuousWithinAt (fun u => H u ω) (Iic t) t)
    (hb : ∃ C : ℝ, ∀ t ≤ T, ∀ ω, ‖H t ω‖ ≤ C) : L2Pred F P T H :=
  BoundedLeft.pred ⟨fun t _ => ha t, fun ω t _ => hl ω t, hb⟩

end

/-! ## Predictable stopping and the at-risk integrand -/

section
variable {τ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → ℝ}

theorem pred_atRisk [IsProbabilityMeasure P] {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {R : ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → E} {ψ : ℝ≥0 × E → ℝ}
    (hr : Adapted F R) (hrc : ∀ ω t, ContinuousWithinAt (fun u => R u ω) (Iic t) t)
    (hrv : ∀ t ω, R t ω = 0 ∨ R t ω = 1)
    (hx : Adapted F X) (hxc : ∀ ω, Continuous fun u => X u ω) (hp : Continuous ψ)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ t ≤ T, ∀ x, ‖ψ (t,x)‖ ≤ M) :
    L2Pred F P T (fun t ω => R t ω * ψ (t, X t ω)) := by
  refine pred_of_bounded_left (fun t => (hr t).mul (hp.measurable.comp
    (measurable_const.prodMk (hx t)))) (fun ω t => (hrc ω t).mul ?_) ⟨M,?_⟩
  · exact (hp.comp (continuous_id.prodMk (hxc ω))).continuousWithinAt
  · intro t ht ω
    rcases hrv t ω with he | he
    · simpa [he] using hm
    · simpa [he] using hb t ht (X t ω)

/-- Approximate the Borel test under the occupation law of (t,X_t).
Clipping keeps all approximants inside the same uniform bound. -/
theorem pred_atRisk_borel [IsProbabilityMeasure P] {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.MetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {R : ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → E} {ψ : ℝ≥0 × E → ℝ}
    (hr : Adapted F R) (hrc : ∀ ω t, ContinuousWithinAt (fun u => R u ω) (Iic t) t)
    (hrv : ∀ t ω, R t ω = 0 ∨ R t ω = 1)
    (hx : Adapted F X) (hxc : ∀ ω, Continuous fun u => X u ω) (hp : Measurable ψ)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ t ≤ T, ∀ x, ‖ψ (t,x)‖ ≤ M) :
    L2Pred F P T (fun t ω => R t ω * ψ (t, X t ω)) := by
  let G (p : Ω × ℝ≥0) := (p.2, X p.2 p.1)
  have hG : Measurable G := measurable_snd.prodMk
    ((measurable_uncurry_of_continuous_of_measurable hxc
      (fun t => (hx t).mono (F.le _) le_rfl)).comp measurable_swap)
  let μ := (P.prod (dt T)).map G
  let clip (y : ℝ) := max (-M) (min M y)
  have cclip : Continuous clip := by unfold clip; fun_prop
  have bound (y) : ‖clip y‖ ≤ M := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hψ := MemLp.of_bound (p := 2) (μ := μ) (cclip.measurable.comp hp).aestronglyMeasurable
    M (ae_of_all _ fun p => bound (ψ p))
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (p := 2) (by norm_num)
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp (hd (hψ.toLp _))
  choose f hf using hv
  have he (n) : ⇑(v n) =ᵐ[μ] ⇑(f n) := by
    rw [← hf]
    exact BoundedContinuousFunction.coeFn_toLp _ _ _ _
  obtain ⟨k,_,hk⟩ := (TendstoInMeasure.congr he hψ.coeFn_toLp
    (tendstoInMeasure_of_tendsto_Lp hlim)).exists_seq_tendsto_ae
  let φ := fun n p => clip (f (k n) p)
  have hφ (n) : Continuous (φ n) := cclip.comp (f (k n)).continuous
  let U := fun n t ω => R t ω * φ n (t,X t ω)
  have hu (n) : L2Pred F P T (U n) :=
    pred_atRisk hr hrc hrv hx hxc (hφ n) hm (fun _ _ _ => bound _)
  refine L2Pred.bounded_limit hu M ?_ ?_
  · intro n
    refine ae_of_all _ fun ω => ae_of_all _ fun t => ?_
    rcases hrv t ω with he' | he'
    · simpa [U,he'] using hm
    · simpa [U,φ,he'] using bound (f (k n) (t,X t ω))
  · filter_upwards [Measure.ae_ae_of_ae_prod (ae_of_ae_map hG.aemeasurable hk)] with ω hw
    filter_upwards [hw,ae_restrict_mem (μ := time) measurableSet_Ioc] with t ht hT
    have he' : clip (ψ (t,X t ω)) = ψ (t,X t ω) := by
      have hh := abs_le.mp (show |ψ (t,X t ω)| ≤ M by simpa using hb t hT.2 (X t ω))
      exact (congrArg (max (-M)) (min_eq_right hh.2)).trans (max_eq_right hh.1)
    have hz : Tendsto (fun n => f (k n) (t,X t ω)) atTop (𝓝 (clip (ψ (t,X t ω)))) := ht
    rw [he'] at hz
    have hφ' := (cclip.tendsto _).comp hz
    rw [he'] at hφ'
    exact tendsto_const_nhds.mul hφ'

/-- The predictable indicator of the stochastic interval (0,τ]. -/
def alive (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Ioc 0 (τ ω)).indicator (fun _ => 1) t

def Stopping (F : Filtration ℝ≥0 m) (τ : Ω → ℝ≥0) :=
  IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))

theorem alive_adapted (ht : Stopping F τ) : Adapted F (alive τ) := by
  intro t
  by_cases h : 0 < t
  · have hm : MeasurableSet[F t] {ω | t ≤ τ ω} := by
      simpa only [WithTop.coe_le_coe] using IsStoppingTime.measurableSet_ge ht t
    have eq : alive τ t = {ω | t ≤ τ ω}.indicator (fun _ => (1 : ℝ)) := by
      ext ω
      simp [alive, indicator, h]
    rw [eq]
    exact measurable_const.indicator hm
  · have e : alive τ t = fun _ => 0 := by ext; simp [alive, indicator, h]
    rw [e]
    exact measurable_const

theorem alive_left (τ : Ω → ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    ContinuousWithinAt (fun u => alive τ u ω) (Iic t) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · refine (continuousWithinAt_const (b := alive τ 0 ω)).congr ?_ rfl
    intro u hu
    rw [show u = 0 from le_antisymm hu zero_le]
  rcases le_or_gt t (τ ω) with h | h
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (pos_of_ne_zero ht)),
        self_mem_nhdsWithin] with u hu hu'
      exact indicator_of_mem (show u ∈ Ioc 0 (τ ω) from ⟨hu, le_trans hu' h⟩) (fun _ => (1 : ℝ))
    · exact indicator_of_mem (show t ∈ Ioc 0 (τ ω) from ⟨pos_of_ne_zero ht, h⟩) (fun _ => (1 : ℝ))
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with u hu
      simp [alive, indicator, (show τ ω < u from hu).not_ge]
    · simp [alive, indicator, h.not_ge]

def stop (τ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) := alive τ t ω * H t ω

theorem BoundedLeft.stop (h : BoundedLeft F T H) (ht : Stopping F τ) :
    BoundedLeft F T (ItoIntegral.stop τ H) := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨fun t h' => (alive_adapted ht t).mul (h.adapted t h'),
    fun ω t h' => (alive_left τ ω t).mul (h.leftCont ω t h'), max C 0, fun t h' ω => ?_⟩
  unfold ItoIntegral.stop alive indicator
  split
  · simpa using (hC t h' ω).trans (le_max_left C 0)
  · simp

theorem clock_stop (H : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) :
    clock T (stop τ H) ω = clock (min T (τ ω)) H ω := by
  have eq : (fun t => (stop τ H t ω)^2) =
      (Ioc 0 (τ ω)).indicator (fun t => (H t ω)^2) := by
    ext t
    simp only [stop,alive,indicator]
    split <;> simp
  rw [clock, eq, integral_indicator measurableSet_Ioc, dt, Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioc, max_self, min_comm, clock]

end

/-! ## Continuous sample clocks -/

section
variable {V : ℝ≥0 → Ω → ℝ} {K : ℝ}

def hitSet (V : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K : ℝ) (ω : Ω) :=
  {T} ∪ (Icc 0 T ∩ {u | K ≤ V u ω})

/-- First hit of [K,∞), capped at T, so a path that never hits gives T. -/
def hit (V : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K : ℝ) (ω : Ω) : ℝ≥0 :=
  sInf (hitSet V T K ω)

theorem hit_le (V : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K : ℝ) (ω : Ω) :
    hit V T K ω ≤ T :=
  csInf_le ⟨0, fun _ _ => zero_le⟩ (show T ∈ hitSet V T K ω from Or.inl rfl)

theorem hit_iff (hc : ∀ ω, Continuous (fun u => V u ω))
    (hm : ∀ ω, Monotone (fun u => V u ω)) (ht : t < T) (ω : Ω) :
    hit V T K ω ≤ t ↔ K ≤ V t ω := by
  have hn : (hitSet V T K ω).Nonempty := ⟨T, Or.inl rfl⟩
  have hs : IsClosed (hitSet V T K ω) :=
    isClosed_singleton.union (isClosed_Icc.inter (isClosed_le continuous_const (hc ω)))
  constructor
  · intro h
    have hmem : hit V T K ω ∈ hitSet V T K ω :=
      hs.csInf_mem hn ⟨0, fun _ _ => zero_le⟩
    rcases hmem with he | he
    · exact (ht.not_ge ((mem_singleton_iff.mp he) ▸ h)).elim
    exact he.2.trans (hm ω h)
  · intro h
    exact csInf_le ⟨0, fun _ _ => zero_le⟩ (show t ∈ hitSet V T K ω from
      Or.inr ⟨⟨zero_le, ht.le⟩,h⟩)

theorem hit_stopping (ha : Adapted F V) (hc : ∀ ω, Continuous (fun u => V u ω))
    (hm : ∀ ω, Monotone (fun u => V u ω)) (T : ℝ≥0) (K : ℝ) :
    Stopping F (hit V T K) := by
  intro t
  simp only [WithTop.coe_le_coe]
  rcases lt_or_ge t T with ht | ht
  · simp_rw [hit_iff hc hm ht]
    exact measurableSet_le measurable_const (ha t)
  · have he (ω) := (hit_le V T K ω).trans ht
    simp [he]

theorem hit_bound (hc : ∀ ω, Continuous (fun u => V u ω))
    (h0 : ∀ ω, V 0 ω ≤ K) (T : ℝ≥0) (ω : Ω) :
    V (hit V T K ω) ω ≤ K := by
  by_contra! h
  obtain ⟨u,hu,he⟩ := intermediate_value_Ico (show (0 : ℝ≥0) ≤ hit V T K ω from zero_le)
    (hc ω).continuousOn (show K ∈ Ico (V 0 ω) (V (hit V T K ω) ω) from ⟨h0 ω,h⟩)
  have hu' : u ∈ hitSet V T K ω :=
    Or.inr ⟨⟨hu.1, hu.2.le.trans (hit_le _ _ _ _)⟩, he.ge⟩
  exact hu.2.not_ge (csInf_le ⟨0,fun _ _ => zero_le⟩ hu')

end

/-! ## Stopping as a contraction -/

section
variable {τ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → ℝ}

theorem SimplePred.local_const (S : SimplePred F T) (ht : t ∈ Ioc 0 T) :
    Measurable[F t] (S.val t) ∧
      ∀ ω, ContinuousWithinAt (fun u => S.val u ω) (Iic t) t := by
  refine walk S.grid (a := 0) (b := t) zero_le (Q := fun v => 0 < v →
    Measurable[F v] (S.val v) ∧ ∀ ω, ContinuousWithinAt (fun u => S.val u ω) (Iic v) v)
    (fun h => (lt_irrefl _ h).elim) ?_ ht.1
  intro u v _ huv hv hg _ _
  obtain ⟨hm,he,-⟩ := S.step u v huv (hv.trans ht.2) hg
  refine ⟨hm.mono (F.mono huv.le) le_rfl, fun ω =>
    (continuousWithinAt_const (b := S.val v ω)).congr_of_eventuallyEq ?_ rfl⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds huv), self_mem_nhdsWithin] with w hw hw'
  exact congrFun (he w ⟨hw,hw'⟩) ω

theorem SimplePred.stop_left (S : SimplePred F T) (ht : Stopping F τ) :
    BoundedLeft F T (stop τ S.val) := by
  obtain ⟨C,hC⟩ := S.bound
  refine ⟨?_, fun ω t h => (alive_left τ ω t).mul ((S.local_const h).2 ω),
    max C 0, fun t _ ω => ?_⟩
  · intro t h
    rcases eq_or_ne t 0 with rfl | h'
    · rw [show stop τ S.val 0 = fun _ => 0 by ext; simp [stop, alive,indicator]]
      exact measurable_const
    exact (alive_adapted ht t).mul (S.local_const ⟨pos_of_ne_zero h', h⟩).1
  · unfold stop alive indicator
    split
    · simpa using (hC t ω).trans (le_max_left C 0)
    · simp

def cut (a : ℝ≥0) (x : Paths T) : Paths T :=
  ((Lp.memLp x).indicator (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := a)).nullMeasurableSet).toLp _

theorem cut_ae (a : ℝ≥0) (x : Paths T) :
    ⇑(cut a x) =ᵐ[dt T] (Ioc 0 a).indicator ⇑x :=
  ((Lp.memLp x).indicator measurableSet_Ioc.nullMeasurableSet).coeFn_toLp

theorem cut_norm (a : ℝ≥0) (x : Paths T) : ‖cut a x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae a x] with u hu
  rw [hu]
  exact norm_indicator_le_norm_self _ _

theorem cut_dist (a : ℝ≥0) (x y : Paths T) : dist (cut a x) (cut a y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (cut a x) (cut a y), Lp.coeFn_sub x y, cut_ae a x, cut_ae a y]
    with u hu hv hx hy
  simp only [hu,hv, Pi.sub_apply, hx,hy,indicator]
  split <;> simp

theorem Represents.cut_ae_eq {x : Space T P} (hx : Represents x H) (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, ⇑(cut (τ ω) (x ω)) =ᵐ[dt T] (fun t => stop τ H t ω) := by
  filter_upwards [hx] with ω hw
  filter_upwards [cut_ae (τ ω) (x ω),hw] with t ht he
  simp only [ht,stop,alive,indicator,he]
  split <;> simp

variable [IsProbabilityMeasure P]

/-- Stopping is a contraction on the predictable L²-closure. -/
theorem L2Pred.stop (h : L2Pred F P T H) (ht : Stopping F τ) :
    L2Pred F P T (ItoIntegral.stop τ H) := by
  obtain ⟨x,hx,S,hs⟩ := h
  let A := range (inp P (F := F) (T := T))
  have hclosed (n) : ∃ y ∈ closure A,
      ⇑y =ᵐ[P] fun ω => cut (τ ω) (inp P (S n) ω) := by
    obtain ⟨y,hy,R,hr⟩ := ((S n).stop_left ht).pred (P := P)
    refine ⟨y, mem_closure_of_tendsto hr (Eventually.of_forall fun k => ⟨R k,rfl⟩), ?_⟩
    filter_upwards [hy,(inp_rep P (S n)).cut_ae_eq τ] with ω ha hb
    exact Lp.ext (ha.trans hb.symm)
  choose y hy using hclosed
  let g := fun ω => cut (τ ω) (x ω)
  have hgm : AEStronglyMeasurable g P := by
    obtain ⟨k,hk,hl⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (Lp.memLp (y (k n))).aestronglyMeasurable) ?_
    filter_upwards [hl,ae_all_iff.mpr (fun n => (hy n).2)] with ω hw he
    simp only [he]
    rw [tendsto_iff_dist_tendsto_zero] at hw ⊢
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => cut_dist _ _ _) hw
  have hgm' : MemLp g 2 P :=
    (Lp.memLp x).mono hgm (ae_of_all _ fun ω => cut_norm _ _)
  have hy' : Tendsto y atTop (𝓝 (hgm'.toLp g)) := by
    rw [tendsto_iff_dist_tendsto_zero] at hs ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hs
    rw [dist_eq_norm,dist_eq_norm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (y n) (hgm'.toLp g), Lp.coeFn_sub (inp P (S n)) x,
      (hy n).2,hgm'.coeFn_toLp] with ω ha hb hc hd
    rw [ha,hb,Pi.sub_apply,Pi.sub_apply,hc,hd,← dist_eq_norm,← dist_eq_norm]
    exact cut_dist _ _ _
  have hcl := isClosed_closure.mem_of_tendsto hy' (Eventually.of_forall fun n => (hy n).1)
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose R hR using hu
  refine ⟨hgm'.toLp g,?_,R,by simp only [hR]; exact hlim⟩
  filter_upwards [hx.cut_ae_eq τ,hgm'.coeFn_toLp] with ω ha hb
  rw [hb]
  exact ha

end

/-! ## Localized exponential bounds -/

section
variable {τ : Ω → ℝ≥0} {H : Fin d → ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → ℝ} {K : ℝ}

theorem clockVec_stop (H : Fin d → ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) :
    clockVec T (fun i => stop τ (H i)) ω = clockVec (min T (τ ω)) H ω := by
  simp only [clockVec, clock_stop]

variable [IsProbabilityMeasure P]

/-- Terminal stochastic integral with predictable stochastic-interval cutoff. -/
def stopped (h : IsBrownianVec W F P) (T : ℝ≥0) (τ : Ω → ℝ≥0)
    (H : Fin d → ℝ≥0 → Ω → ℝ) : Lp ℝ 2 P :=
  itoIntVec h T (fun i => stop τ (H i))

theorem stopped_linear (h : IsBrownianVec W F P) (ht : Stopping F τ)
    {G : Fin d → ℝ≥0 → Ω → ℝ} (hH : ∀ i, L2Pred F P T (H i))
    (hG : ∀ i, L2Pred F P T (G i)) (r : ℝ) :
    stopped h T τ (r • H + G) = r • stopped h T τ H + stopped h T τ G := by
  have he : (fun i => stop τ ((r • H + G) i)) =
      r • (fun i => stop τ (H i)) + (fun i => stop τ (G i)) := by
    funext i t ω
    simp only [stop,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [stopped, he]
  exact vec_linear h (fun i => (hH i).stop ht) (fun i => (hG i).stop ht) r

theorem stopped_isometry (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i))
    (ht : Stopping F τ) :
    (∫ ω, (stopped h T τ H ω)^2 ∂P) = ∫ ω, clockVec (min T (τ ω)) H ω ∂P := by
  simpa only [clockVec_stop,stopped] using
    vec_isometry h (H := fun i => stop τ (H i)) (fun i => (hH i).stop ht)

theorem stopped_mgf (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i))
    (ht : Stopping F τ) (hb : ∀ᵐ ω ∂P, clockVec (min T (τ ω)) H ω ≤ K) (r : ℝ) :
    Integrable (fun ω => Real.exp (r * stopped h T τ H ω)) P ∧
    (∫ ω, Real.exp (r * stopped h T τ H ω) ∂P) ≤ Real.exp (r^2 * K / 2) :=
  vec_mgf h (H := fun i => stop τ (H i)) (fun i => (hH i).stop ht)
    (by simpa only [clockVec_stop] using hb) r

/-- The clock may majorize the bracket, allowing a common stopping rule for a class. -/
theorem hit_mgf (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i))
    (ha : Adapted F V) (hc : ∀ ω, Continuous (fun u => V u ω))
    (hm : ∀ ω, Monotone (fun u => V u ω)) (h0 : ∀ ω, V 0 ω ≤ K)
    (hV : ∀ᵐ ω ∂P, ∀ u ≤ T, clockVec u H ω ≤ V u ω) (r : ℝ) :
    Integrable (fun ω => Real.exp (r * stopped h T (hit V T K) H ω)) P ∧
    (∫ ω, Real.exp (r * stopped h T (hit V T K) H ω) ∂P) ≤ Real.exp (r^2 * K / 2) := by
  apply stopped_mgf h hH (hit_stopping ha hc hm T K)
  filter_upwards [hV] with ω hw
  rw [min_eq_right (hit_le _ _ _ _)]
  exact (hw _ (hit_le _ _ _ _)).trans (hit_bound hc h0 T ω)

theorem stopped_mgf_real (h : IsAdaptedBrownian B F P) {U : ℝ≥0 → Ω → ℝ}
    (hu : L2Pred F P T U) (ht : Stopping F τ)
    (hb : ∀ᵐ ω ∂P, clock (min T (τ ω)) U ω ≤ K) (r : ℝ) :
    Integrable (fun ω => Real.exp (r * itoInt h T (stop τ U) ω)) P ∧
    (∫ ω, Real.exp (r * itoInt h T (stop τ U) ω) ∂P) ≤ Real.exp (r^2 * K / 2) :=
  ito_mgf h (hu.stop ht) (by simpa only [clock_stop] using hb) r

end

/-! ## Locality on paths where the stopping times agree -/

section
variable {τ : Ω → ℝ≥0} {H G : ℝ≥0 → Ω → ℝ}

theorem cut_rep {x y : Space T P} (hx : Represents x H) (hy : Represents y (stop τ H)) :
    ⇑y =ᵐ[P] (fun ω => cut (τ ω) (x ω)) := by
  filter_upwards [hy,hx.cut_ae_eq τ] with ω ha hb
  exact Lp.ext (ha.trans hb.symm)

theorem cut_contraction {x y z w : Space T P} (hx : Represents x H) (hy : Represents y G)
    (hz : Represents z (stop τ H)) (hw : Represents w (stop τ G)) :
    dist z w ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub z w, Lp.coeFn_sub x y, cut_rep hx hz, cut_rep hy hw]
    with ω ha hb hc hd
  rw [ha,hb,Pi.sub_apply,Pi.sub_apply,hc,hd,← dist_eq_norm,← dist_eq_norm]
  exact cut_dist _ _ _

theorem ae_limit_local {x y : Lp ℝ 2 P} {u v : ℕ → Lp ℝ 2 P}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    {A : Ω → Prop} (he : ∀ n, ∀ᵐ ω ∂P, A ω → u n ω = v n ω) :
    ∀ᵐ ω ∂P, A ω → x ω = y ω := by
  obtain ⟨k,hk,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨l,hl,hb⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hv.comp hk.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [ha,hb,ae_all_iff.mpr he] with ω h1 h2 h3 hω
  exact tendsto_nhds_unique_of_eventuallyEq (h1.comp hl.tendsto_atTop) h2
    (Eventually.of_forall fun n => h3 (k (l n)) hω)

variable [IsProbabilityMeasure P]

theorem ito_dist (h : IsAdaptedBrownian B F P) (hH : L2Pred F P T H) (hG : L2Pred F P T G)
    {x y : Space T P} (hx : Represents x H) (hy : Represents y G) :
    dist (itoInt h T H) (itoInt h T G) = dist x y := by
  obtain ⟨u,hu,S,hs,ha⟩ := ito_limit h hH
  obtain ⟨v,hv,R,hr,hb⟩ := ito_limit h hG
  obtain rfl := hu.unique hx
  obtain rfl := hv.unique hy
  exact tendsto_nhds_unique_of_eventuallyEq (ha.dist hb) (hs.dist hr)
    (Eventually.of_forall fun n => elem_dist h (S n) (R n))

theorem ito_stop_contraction (h : IsAdaptedBrownian B F P) (ht : Stopping F τ)
    (hH : L2Pred F P T H) (hG : L2Pred F P T G) :
    dist (itoInt h T (stop τ H)) (itoInt h T (stop τ G)) ≤ dist (itoInt h T H) (itoInt h T G) := by
  obtain ⟨x,hx,-⟩ := ito_limit h hH
  obtain ⟨y,hy,-⟩ := ito_limit h hG
  obtain ⟨z,hz,-⟩ := ito_limit h (hH.stop ht)
  obtain ⟨w,hw,-⟩ := ito_limit h (hG.stop ht)
  rw [ito_dist h (hH.stop ht) (hG.stop ht) hz hw, ito_dist h hH hG hx hy]
  exact cut_contraction hx hy hz hw

theorem ito_dyadic (h : IsAdaptedBrownian B F P) (hH : BoundedLeft F T H) :
    Tendsto (fun n => out h (dyadic hH n)) atTop (𝓝 (itoInt h T H)) := by
  obtain ⟨x,hx,hs⟩ := hH.approx (P := P)
  rw [tendsto_iff_dist_tendsto_zero] at hs ⊢
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have eq : itoInt h T (dyadic hH n).val = out h (dyadic hH n) :=
    Lp.ext ((ito_simple h _).trans (out_ae h _).symm)
  rw [← eq]
  exact (ito_dist h ((dyadic hH n).pred P) hH.pred (inp_rep P _) hx).symm

theorem ito_local_left (h : IsAdaptedBrownian B F P) (hH : BoundedLeft F T H)
    (hG : BoundedLeft F T G) :
    ∀ᵐ ω ∂P, (∀ t ≤ T, H t ω = G t ω) → itoInt h T H ω = itoInt h T G ω := by
  refine ae_limit_local (ito_dyadic h hH) (ito_dyadic h hG) (fun n => ?_)
  filter_upwards [out_ae h (dyadic hH n),out_ae h (dyadic hG n)] with ω ha hb he
  rw [ha,hb,dyadic,dyadic,SimplePred.sum_int,SimplePred.sum_int]
  apply Finset.sum_congr rfl
  intro i _
  simp only [elemItoInt,SimplePred.block,he _ (min_le_right _ _)]

omit [IsProbabilityMeasure P] in
theorem const_stopping (F : Filtration ℝ≥0 m) (a : ℝ≥0) :
    Stopping F (fun _ => a) := by
  intro t
  simp


theorem ito_stop_tendsto (h : IsAdaptedBrownian B F P) (hH : L2Pred F P T H)
    (ht : Stopping F τ) {S : ℕ → SimplePred F T}
    (hy : Tendsto (fun n => out h (S n)) atTop (𝓝 (itoInt h T H))) :
    Tendsto (fun n => itoInt h T (stop τ (S n).val)) atTop
      (𝓝 (itoInt h T (stop τ H))) := by
  rw [tendsto_iff_dist_tendsto_zero] at hy ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hy
  have e : itoInt h T (S n).val = out h (S n) :=
    Lp.ext ((ito_simple h _).trans (out_ae h _).symm)
  rw [← e]
  exact ito_stop_contraction h ht ((S n).pred P) hH

theorem ito_stop_local (h : IsAdaptedBrownian B F P) (hH : L2Pred F P T H)
    {σ : Ω → ℝ≥0} (ht : Stopping F τ) (hu : Stopping F σ) :
    ∀ᵐ ω ∂P, min T (τ ω) = min T (σ ω) →
      itoInt h T (stop τ H) ω = itoInt h T (stop σ H) ω := by
  obtain ⟨_,_,S,_,hy⟩ := ito_limit h hH
  refine ae_limit_local (ito_stop_tendsto h hH ht hy) (ito_stop_tendsto h hH hu hy) (fun n => ?_)
  filter_upwards [ito_local_left h ((S n).stop_left ht) ((S n).stop_left hu)] with ω hw hω
  apply hw
  intro t ht'
  have he : t ≤ τ ω ↔ t ≤ σ ω := by
    simpa only [le_min_iff, ht', true_and] using
      (show t ≤ min T (τ ω) ↔ t ≤ min T (σ ω) by rw [hω])
  simp only [stop,alive,indicator,mem_Ioc,he]

theorem ito_full (h : IsAdaptedBrownian B F P) (hH : L2Pred F P T H) :
    itoInt h T (stop (fun _ => T) H) = itoInt h T H := by
  obtain ⟨x,hx,S,hs,hy⟩ := ito_limit h hH
  have hr : Represents x (stop (fun _ => T) H) := by
    filter_upwards [hx] with ω hw
    filter_upwards [hw, ae_restrict_mem (μ := time)
      (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := T))] with t ha hb
    simp only [ha, stop, alive, indicator_of_mem hb, one_mul]
  exact (ito_limit h (hH.stop (const_stopping F T))).unique ⟨x,hr,S,hs,hy⟩

theorem ito_no_stop (h : IsAdaptedBrownian B F P) (hH : L2Pred F P T H) (ht : Stopping F τ) :
    ∀ᵐ ω ∂P, T ≤ τ ω → itoInt h T (stop τ H) ω = itoInt h T H ω := by
  filter_upwards [ito_stop_local h hH ht (const_stopping F T)] with ω hw hω
  rw [hw (by simp [hω]), ito_full h hH]

theorem stopped_eq (h : IsBrownianVec W F P) {U : Fin d → ℝ≥0 → Ω → ℝ}
    (hU : ∀ i, L2Pred F P T (U i)) (ht : Stopping F τ) :
    ∀ᵐ ω ∂P, T ≤ τ ω → stopped h T τ U ω = itoIntVec h T U ω := by
  unfold stopped itoIntVec
  filter_upwards [ae_all_iff.mpr (fun i => ito_no_stop (h.coord i) (hU i) ht),
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => itoInt (h.coord i) T (stop τ (U i))),
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => itoInt (h.coord i) T (U i))]
    with ω he ha hb hw
  rw [ha,hb]
  exact Finset.sum_congr rfl fun i _ => he i hw

end

/-! ## The integral process as a martingale -/

section
def SimplePred.cap (S : SimplePred F T) (a : ℝ≥0) : SimplePred F T where
  grid := insert a S.grid
  val := (Iic a).indicator S.val
  acc B t := S.acc B (min t a)
  zero := by simp [S.zero]
  bound := by
    obtain ⟨C,hC⟩ := S.bound
    refine ⟨max C 0, fun t ω => ?_⟩
    simp only [indicator]
    split
    · exact (hC t ω).trans (le_max_left _ _)
    · simp
  meas ω := by
    convert (S.meas ω).indicator (measurableSet_Iic (a := a)) using 1
    funext t
    by_cases ht : t ∈ Iic a <;> simp [ht]
  step s t hst ht hg := by
    rcases le_or_gt t a with ha | ha
    · obtain ⟨hm,he,hb⟩ := S.step s t hst ht fun x hx => hg x (Finset.mem_insert_of_mem hx)
      simp only [indicator_of_mem (show t ∈ Iic a from ha), min_eq_left ha,
        min_eq_left (hst.le.trans ha)]
      refine ⟨hm,fun u hu => ?_,hb⟩
      rw [indicator_of_mem (show u ∈ Iic a from hu.2.trans ha), he u hu]
    · have hs : a ≤ s := le_of_not_gt fun h => ha.not_ge (hg a (Finset.mem_insert_self _ _) h)
      simp only [indicator_of_notMem (show t ∉ Iic a from ha.not_ge), min_eq_right hs,
        min_eq_right ha.le]
      refine ⟨measurable_const,fun u hu => ?_,by simp⟩
      exact indicator_of_notMem (show u ∉ Iic a from (hs.trans_lt hu.1).not_ge) _

theorem cap_rep [IsProbabilityMeasure P] (S : SimplePred F T) (a : ℝ≥0) :
    Represents (inp P (S.cap a)) (stop (fun _ => a) S.val) := by
  filter_upwards [inp_rep P (S.cap a)] with ω hw
  filter_upwards [hw,ae_restrict_mem (μ := time)
    (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := T))] with t ha ht
  rw [ha]
  simp only [SimplePred.cap,stop,alive,indicator,mem_Iic,mem_Ioc,ht.1,true_and]
  split <;> simp

variable [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}

theorem ito_cap (h : IsAdaptedBrownian B F P) (S : SimplePred F T) (a : ℝ≥0) :
    itoInt h T (stop (fun _ => a) S.val) = out h (S.cap a) := by
  exact (ito_limit h ((S.pred P).stop (const_stopping F a))).unique
    ⟨_,cap_rep S a,fun _ => S.cap a,tendsto_const_nhds,tendsto_const_nhds⟩

/-- An adapted version of the L² integral process. -/
def process (h : IsAdaptedBrownian B F P) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) :=
  P[⇑(itoInt h T H) | F a]

theorem process_eq (h : IsAdaptedBrownian B F P) (hH : L2Pred F P T H) (a : ℝ≥0) :
    process h T H a =ᵐ[P] ⇑(itoInt h T (stop (fun _ => a) H)) := by
  let L := condExpL2 ℝ ℝ (μ := P) (F.le a)
  have e (x : Lp ℝ 2 P) : ⇑(L x).val =ᵐ[P] P[⇑x | F a] := by
    simpa only [Lp.toLp_coeFn] using
      (Lp.memLp x).condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.le a)
  obtain ⟨_,_,S,_,hy⟩ := ito_limit h hH
  have lim : Tendsto (fun n => (L (out h (S n))).val) atTop (𝓝 (L (itoInt h T H)).val) :=
    (continuous_subtype_val.comp L.continuous).continuousAt.tendsto.comp hy
  have eq : (L (itoInt h T H)).val = itoInt h T (stop (fun _ => a) H) := by
    refine tendsto_nhds_unique_of_eventuallyEq lim
      (ito_stop_tendsto h hH (const_stopping F a) hy) (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [ito_cap]
    apply Lp.ext
    refine (e _).trans ((condExp_congr_ae (out_ae h (S n))).trans ?_)
    refine EventuallyEq.trans ?_ (out_ae h ((S n).cap a)).symm
    have hc := (elem_martingale h (S n)).condExp_ae_eq (le_max_left a T)
    simpa only [SimplePred.cap, SimplePred.restrict, elemItoInt, min_eq_right (le_max_right a T),
      min_comm a T] using hc
  exact (e _).symm.trans (by rw [eq])

theorem ito_martingale (h : IsAdaptedBrownian B F P) (hH : L2Pred F P T H) :
    Martingale (process h T H) F P ∧
      ∀ a, process h T H a =ᵐ[P] ⇑(itoInt h T (stop (fun _ => a) H)) :=
  ⟨martingale_condExp _ _ _, process_eq h hH⟩

end

/-! ## Adapted clocks and vector martingales -/

section
variable [IsProbabilityMeasure P] {H : Fin d → ℝ≥0 → Ω → ℝ}

theorem adapted_clock (h : IsAdaptedBrownian B F P) {U : ℝ≥0 → Ω → ℝ}
    (hU : L2Pred F P T U) (a : ℝ≥0) :
    ∃ c : Ω → ℝ, Measurable[F a] c ∧ c =ᵐ[P] clock (min T a) U := by
  obtain ⟨x,hx,S,hs,_⟩ := ito_limit h hU
  obtain ⟨k,hk,hl⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  let c n := clock (min T a) (S (k n)).val
  have hm (n) : Measurable[F a] (c n) :=
    (elem_state h (S (k n)) (min_le_left T a)).2.2.1.mono (F.mono (min_le_right T a)) le_rfl
  refine ⟨_, Measurable.limsup hm, ?_⟩
  have eq {V : ℝ≥0 → Ω → ℝ} {z : Space T P} (hz : Represents z V) :
      (fun ω => ‖cut a (z ω)‖ ^ 2) =ᵐ[P] clock (min T a) V := by
    filter_upwards [hz.cut_ae_eq (fun _ => a)] with ω hw
    rw [norm2_real, ← clock_stop V (fun _ => a) ω]
    exact integral_congr_ae (hw.mono fun _ hu => congrArg (·^2) hu)
  filter_upwards [hl,eq hx,ae_all_iff.mpr fun n => eq (inp_rep P (S (k n)))] with ω hw he hn
  have ha : Tendsto (fun n => cut a (inp P (S (k n)) ω)) atTop (𝓝 (cut a (x ω))) := by
    rw [tendsto_iff_dist_tendsto_zero] at hw ⊢
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => cut_dist _ _ _) hw
  exact ((ha.norm.pow 2).congr hn).limsup_eq.trans he

def processVec (h : IsBrownianVec W F P) (T : ℝ≥0) (H : Fin d → ℝ≥0 → Ω → ℝ)
    (a : ℝ≥0) (ω : Ω) := ∑ i, process (h.coord i) T (H i) a ω

theorem processVec_eq (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i)) (a : ℝ≥0) :
    processVec h T H a =ᵐ[P] ⇑(stopped h T (fun _ => a) H) := by
  unfold stopped itoIntVec
  refine EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum _ _).symm
  filter_upwards [ae_all_iff.mpr fun i => process_eq (h.coord i) (hH i) a] with ω hw
  exact Finset.sum_congr rfl fun i _ => hw i

theorem vec_martingale (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i)) :
    Martingale (processVec h T H) F P := by
  have hm (s : Finset (Fin d)) : Martingale (∑ i ∈ s, process (h.coord i) T (H i)) F P := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact martingale_zero _ _ _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ((ito_martingale (h.coord i) (hH i)).1).add ih
  rw [show processVec h T H = ∑ i, process (h.coord i) T (H i) by
    funext a ω; simp [processVec,Finset.sum_apply]]
  exact hm Finset.univ

end

/-! ## The exponential between two stopping times -/

section
variable [IsProbabilityMeasure P] {H : Fin d → ℝ≥0 → Ω → ℝ} {τ σ : Ω → ℝ≥0}

theorem clock_diff {U : ℝ≥0 → Ω → ℝ} (hu : L2Pred F P T U) (ht : Stopping F τ)
    (hs : Stopping F σ) (hle : ∀ ω, σ ω ≤ τ ω) :
    ∀ᵐ ω ∂P, clock T ((-1 : ℝ) • stop σ U + stop τ U) ω =
      clock T (stop τ U) ω - clock T (stop σ U) ω := by
  have hi (ρ) (hρ : Stopping F ρ) :
      ∀ᵐ ω ∂P, Integrable (fun t => (stop ρ U t ω)^2) (dt T) := by
    obtain ⟨x,hx,_⟩ := hu.stop hρ
    filter_upwards [hx] with ω hw
    exact (Lp.memLp (x ω)).integrable_sq.congr (hw.mono fun _ he => congrArg (· ^ 2) he)
  filter_upwards [hi τ ht,hi σ hs] with ω h1 h2
  unfold clock
  rw [← integral_sub h1 h2]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [Pi.add_apply,Pi.smul_apply,stop,alive,indicator,smul_eq_mul]
  by_cases h : u ∈ Ioc 0 (σ ω)
  · have h' : u ∈ Ioc 0 (τ ω) := ⟨h.1,h.2.trans (hle ω)⟩
    simp [h,h']
  · simp [h]

def Z (h : IsBrownianVec W F P) (T : ℝ≥0) (H : Fin d → ℝ≥0 → Ω → ℝ)
    (r : ℝ) (τ : Ω → ℝ≥0) (ω : Ω) :=
  dol r (stopped h T τ H ω) (clockVec (min T (τ ω)) H ω)

theorem Z_pos (h : IsBrownianVec W F P) (T : ℝ≥0) (H : Fin d → ℝ≥0 → Ω → ℝ)
    (r : ℝ) (τ : Ω → ℝ≥0) (ω : Ω) : 0 < Z h T H r τ ω := Real.exp_pos _

theorem Z_int (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i)) (r : ℝ)
    (ht : Stopping F τ) : Integrable (Z h T H r τ) P := by
  unfold Z stopped
  simpa only [clockVec_stop] using
    (vec_doleans h (H := fun i => stop τ (H i)) (fun i => (hH i).stop ht) r).1

theorem Z_local (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i)) (r : ℝ)
    (ht : Stopping F τ) (hs : Stopping F σ) :
    ∀ᵐ ω ∂P, τ ω = σ ω → Z h T H r τ ω = Z h T H r σ ω := by
  filter_upwards [ae_all_iff.mpr fun i => ito_stop_local (h.coord i) (hH i) ht hs,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => itoInt (h.coord i) T (stop τ (H i))),
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => itoInt (h.coord i) T (stop σ (H i)))]
    with ω he ha hb hw
  unfold Z stopped itoIntVec
  rw [hw,ha,hb]
  exact congrArg (fun z => dol r z _) (Finset.sum_congr rfl fun i _ => he i (by rw [hw]))

/-- Relative exponential between two ordered stopping times. -/
theorem Z_ratio (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i)) (r : ℝ)
    (ht : Stopping F τ) (hs : Stopping F σ) (hle : ∀ ω, σ ω ≤ τ ω) :
    Integrable (Z h T H r τ / Z h T H r σ) P ∧
      (∫ ω, (Z h T H r τ / Z h T H r σ) ω ∂P) ≤ 1 := by
  let U := fun i => stop σ (H i)
  let V := fun i => stop τ (H i)
  let D := (-1 : ℝ) • U + V
  have hu i : L2Pred F P T (U i) := (hH i).stop hs
  have hv i : L2Pred F P T (V i) := (hH i).stop ht
  have hd i : L2Pred F P T (D i) := (hu i).combine (hv i) (-1)
  have ex : itoIntVec h T D = itoIntVec h T V - itoIntVec h T U := by
    unfold D
    rw [vec_linear h hu hv, neg_one_smul, sub_eq_neg_add]
  have eq : (fun ω => dol r (itoIntVec h T D ω) (clockVec T D ω)) =ᵐ[P]
      Z h T H r τ / Z h T H r σ := by
    filter_upwards [Lp.coeFn_sub (itoIntVec h T V) (itoIntVec h T U),
      ae_all_iff.mpr fun i => clock_diff (hH i) ht hs hle] with ω he hc
    have cv : clockVec T D ω = clockVec T V ω - clockVec T U ω := by
      unfold clockVec
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hc i
    rw [ex,he,Pi.sub_apply,cv,Pi.div_apply]
    unfold Z stopped
    simp only [V,U,clockVec_stop,dol, ← Real.exp_sub]
    congr 1
    ring
  obtain ⟨hi,hb⟩ := vec_doleans h hd r
  exact ⟨hi.congr eq,(integral_congr_ae eq).symm.le.trans hb⟩

end

/-! ## Conditional exponential bound -/

section
variable [IsProbabilityMeasure P] {H : Fin d → ℝ≥0 → Ω → ℝ}

theorem ratio_cond (h : IsBrownianVec W F P) (hH : ∀ i, L2Pred F P T (H i))
    (r : ℝ) (hst : s ≤ t) :
    P[Z h T H r (fun _ => t) / Z h T H r (fun _ => s) | F s] ≤ᵐ[P] (fun _ => 1) := by
  classical
  let X := Z h T H r (fun _ => s)
  let Y := Z h T H r (fun _ => t)
  have hs := const_stopping F s
  have ht := const_stopping F t
  have hi : Integrable (Y / X) P := (Z_ratio h hH r ht hs (fun _ => hst)).1
  apply ae_le_of_ae_le_trim (hm := F.le s)
  refine ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim (F.le s) stronglyMeasurable_condExp) (integrable_const 1) ?_
  intro A hA _
  rw [← setIntegral_trim (F.le s) stronglyMeasurable_condExp hA,
    ← setIntegral_trim (F.le s) stronglyMeasurable_const hA, setIntegral_condExp (F.le s) hi hA]
  let ρ := fun ω => if ω ∈ A then t else s
  have hρ : Stopping F ρ := by
    intro a
    simp only [WithTop.coe_le_coe]
    rcases le_or_gt s a with hsa | hsa
    · rcases le_or_gt t a with hta | hta
      · have he (ω) : ρ ω ≤ a := by unfold ρ; split <;> assumption
        simp [he]
      · have he : {ω | ρ ω ≤ a} = Aᶜ := by
          ext ω
          by_cases hw : ω ∈ A
          · simp [ρ,hw,hta.not_ge]
          · simp [ρ,hw,hsa]
        rw [he]
        exact (F.mono hsa A hA).compl
    · have he (ω) : ¬ρ ω ≤ a := by
        unfold ρ; split
        · exact (hsa.trans_le hst).not_ge
        · exact hsa.not_ge
      simp [he]
  obtain ⟨hiρ,hb⟩ := Z_ratio h hH r hρ hs (by intro ω; unfold ρ; split <;> simp [hst])
  have hm := F.le s A hA
  let R := Z h T H r ρ / X
  have he : (∫ ω in A, (Y / X) ω ∂P) = ∫ ω in A, R ω ∂P := by
    refine setIntegral_congr_ae hm ?_
    filter_upwards [Z_local h hH r ht hρ] with ω hw hω
    exact congrArg (· / X ω) (hw (by simp [ρ,hω]))
  have he' : (∫ ω in Aᶜ, R ω ∂P) = ∫ _ in Aᶜ, (1 : ℝ) ∂P := by
    refine setIntegral_congr_ae hm.compl ?_
    filter_upwards [Z_local h hH r hρ hs] with ω hw hω
    change Z h T H r ρ ω / X ω = 1
    rw [hw (by simp [ρ, show ω ∉ A from hω])]
    exact div_self (Z_pos _ _ _ _ _ _).ne'
  rw [he]
  apply le_of_add_le_add_right (a := ∫ _ in Aᶜ, (1 : ℝ) ∂P)
  have h1 := integral_add_compl hm (integrable_const (μ := P) (1 : ℝ))
  have h2 := integral_add_compl hm (show Integrable R P from hiρ)
  rw [he'] at h2
  rw [h2,h1]
  simpa [R,X] using hb

end

/-! ## The Doléans–Dade supermartingale -/

section
variable [IsProbabilityMeasure P] {H : Fin d → ℝ≥0 → Ω → ℝ}

/-- There exists an adapted version of the stochastic exponential which is a
supermartingale on the entire time axis, frozen after the fixed horizon T. -/
theorem doleans_supermartingale (h : IsBrownianVec W F P)
    (hH : ∀ i, L2Pred F P T (H i)) (r : ℝ) :
    ∃ D : ℝ≥0 → Ω → ℝ, Supermartingale D F P ∧
      ∀ a, D a =ᵐ[P] fun ω => dol r (stopped h T (fun _ => a) H ω)
        (clockVec (min T a) H ω) := by
  choose c hc using fun a i => adapted_clock (h.coord i) (hH i) a
  let D (a : ℝ≥0) (ω : Ω) := dol r (processVec h T H a ω) (∑ i, c a i ω)
  have had : StronglyAdapted F D := by
    intro a
    have hm : Measurable[F a] (fun ω => ∑ i, c a i ω) :=
      Finset.measurable_sum _ fun i _ => (hc a i).1
    have hx := (vec_martingale h hH).stronglyMeasurable a
    exact (Real.measurable_exp.comp ((measurable_const.mul hx.measurable).sub
      (measurable_const.mul hm))).stronglyMeasurable
  have he (a) : D a =ᵐ[P] Z h T H r (fun _ => a) := by
    filter_upwards [processVec_eq h hH a, ae_all_iff.mpr (fun i => (hc a i).2)] with ω hw hw'
    unfold D Z clockVec
    simp only [hw,hw']
  have hi (a) := (Z_int h hH r (const_stopping F a)).congr (he a).symm
  refine ⟨D,⟨had,fun i j hij => ?_,hi⟩,he⟩
  let R := Z h T H r (fun _ => j) / Z h T H r (fun _ => i)
  have hir : Integrable R P := (Z_ratio h hH r (const_stopping F j) (const_stopping F i)
    (fun _ => hij)).1
  have eq : D j =ᵐ[P] D i * R := by
    filter_upwards [he i,he j] with ω ha hb
    rw [Pi.mul_apply,ha,hb]
    exact (mul_div_cancel₀ _ (Z_pos _ _ _ _ _ _).ne').symm
  have pull := condExp_mul_of_stronglyMeasurable_left (had i) ((hi j).congr eq) hir
  filter_upwards [(condExp_congr_ae eq).trans pull,ratio_cond h hH r hij,he i] with ω ha hb hc'
  rw [ha,Pi.mul_apply,hc']
  exact mul_le_of_le_one_right (Z_pos _ _ _ _ _ _).le hb

end

end ItoIntegral
