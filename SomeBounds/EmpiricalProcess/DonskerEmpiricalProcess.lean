import Mathlib
import SomeBounds.Chaining.FiniteDudley
import SomeBounds.EmpiricalProcess.RademacherContraction

/-!
# Empirical processes indexed by real functions

We use outer probabilities throughout. The metric for tightness is the
standard deviation of a difference, so constants disappear on centering.
-/

noncomputable section
open Set Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace DonskerEmpiricalProcess

variable {Ω E I J : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} {Q : Measure E} {Z : ℕ → Ω → E} {f : I → E → ℝ}

structure IID (P : Measure Ω) (Q : Measure E) (Z : ℕ → Ω → E) : Prop where
  probability : IsProbabilityMeasure P
  obsProbability : IsProbabilityMeasure Q
  indep : iIndepFun Z P
  law : ∀ i, MeasurePreserving (Z i) P Q

def Pointwise (f : I → E → ℝ) : Prop :=
  (∀ i, Measurable (f i)) ∧ ∃ d : ℕ → I, ∀ i, ∃ s : ℕ → ℕ,
    ∀ z, Tendsto (fun k => f (d (s k)) z) atTop (𝓝 (f i z))

def process (Q : Measure E) (Z : ℕ → Ω → E) (f : I → E → ℝ) (n : ℕ) (i : I) (ω : Ω) :=
  (∑ j : Fin n, (f i (Z j ω) - ∫ z, f i z ∂Q)) / Real.sqrt n

def rhoSq (Q : Measure E) (f : I → E → ℝ) (i j : I) :=
  variance (fun z => f i z - f j z) Q

structure Donsker (P : Measure Ω) (Q : Measure E) (Z : ℕ → Ω → E) (f : I → E → ℝ) : Prop where
  memLp : ∀ i, MemLp (f i) 2 Q
  net : ∀ δ > (0:ℝ), ∃ s : Finset (E → ℝ), ∀ i, ∃ g ∈ s, MemLp g 2 Q ∧
    variance (fun z => f i z - g z) Q < δ
  tight : ∀ η > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n in atTop,
    P.real {ω | ∃ i, C ≤ |process Q Z f n i ω|} < η
  equicont : ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ n in atTop,
    P.real {ω | ∃ i j, rhoSq Q f i j < δ ∧
      ε ≤ |process Q Z f n i ω - process Q Z f n j ω|} < η

/-! ## The population metric and the variance of a single coordinate -/

section Metric
variable [IsProbabilityMeasure Q]

private def center {u : E → ℝ} (hu : MemLp u 2 Q) : Lp ℝ 2 Q :=
  (hu.sub (memLp_const (∫ z, u z ∂Q))).toLp _

omit [IsProbabilityMeasure Q] in
private lemma norm_sq {u : E → ℝ} (hu : MemLp u 2 Q) :
    ‖hu.toLp u‖ ^ 2 = ∫ z, (u z)^2 ∂Q := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with z hz
  simp [hz, pow_two]

private lemma distance {u v : E → ℝ} (hu : MemLp u 2 Q) (hv : MemLp v 2 Q) :
    dist (center hu) (center hv) ^ 2 = variance (fun z => u z - v z) Q := by
  have eq : center hu - center hv = center (hu.sub hv) := by
    unfold center
    rw [← MemLp.toLp_sub, MemLp.toLp_eq_toLp_iff]
    filter_upwards with z
    simp only [Pi.sub_apply, integral_sub (hu.integrable (by norm_num))
      (hv.integrable (by norm_num))]
    ring
  rw [dist_eq_norm, eq]
  change _ = variance (u - v) Q
  rw [variance_eq_integral (hu.sub hv).aemeasurable]
  exact norm_sq _

private lemma centers_bounded (d : Donsker P Q Z f) :
    TotallyBounded (Set.range fun i => center (d.memLp i)) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  obtain ⟨S, h⟩ := d.net (ε^2) (by positivity)
  let A := {u : ↥S // MemLp u.val 2 Q}
  let g (u : A) := center u.property
  refine ⟨Set.range g, Set.finite_range _, ?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨u,hu,h2,hv⟩ := h i
  refine Set.mem_iUnion₂.mpr ⟨_, Set.mem_range_self (f := g) ⟨⟨u,hu⟩,h2⟩, ?_⟩
  change dist (center (d.memLp i)) (center h2) < ε
  rw [← distance (d.memLp i) h2] at hv
  nlinarith

private lemma internal_net {α : Type*} [PseudoMetricSpace α] (v : I → α)
    (h : TotallyBounded (Set.range v)) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset I, ∀ i, ∃ j ∈ S, dist (v i) (v j) < ε := by
  classical
  obtain ⟨t,ht,fin,cov⟩ := Metric.finite_approx_of_totallyBounded h ε he
  let : Fintype t := fin.fintype
  choose a ha using fun y : t => show ∃ i, v i = y.val from ht y.property
  refine ⟨Finset.univ.image a, fun i => ?_⟩
  obtain ⟨y,hy,near⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_range_self i))
  exact ⟨a ⟨y,hy⟩, mem_image_of_mem _ (mem_univ _), by rw [ha]; exact near⟩

private lemma functions_net (m : ∀ i, MemLp (f i) 2 Q)
    (b : TotallyBounded (Set.range fun i => center (m i))) {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset (E → ℝ), ∀ i, ∃ g ∈ s, MemLp g 2 Q ∧
      variance (fun z => f i z - g z) Q < δ := by
  classical
  obtain ⟨s,h⟩ := internal_net _ b (Real.sqrt_pos.mpr hd)
  refine ⟨s.image f, fun i => ?_⟩
  obtain ⟨j,hj,hij⟩ := h i
  refine ⟨f j,mem_image_of_mem _ hj,m j,?_⟩
  rw [← distance (m i) (m j)]
  exact (Real.lt_sqrt dist_nonneg).mp hij

end Metric

private lemma sample_integral (iid : IID P Q Z) (k : ℕ) {u : E → ℝ}
    (hu : AEStronglyMeasurable u Q) :
    (∫ ω, u (Z k ω) ∂P) = ∫ z, u z ∂Q := by
  rw [← (iid.law k).map_eq, integral_map (iid.law k).aemeasurable
    (by rw [(iid.law k).map_eq]; exact hu)]

private lemma single_tail (iid : IID P Q Z) {u : E → ℝ} (hu : MemLp u 2 Q)
    {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ |(∑ j : Fin n, (u (Z j ω) - ∫ z, u z ∂Q)) / Real.sqrt n|} ≤
      variance u Q / a^2 := by
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  let X (j : Fin n) := u ∘ Z j
  have lp j : MemLp (X j) 2 P := hu.comp_measurePreserving (iid.law j)
  have hX : MemLp (∑ j, X j) 2 P := memLp_finsetSum' _ (fun j _ => lp j)
  have var : variance (∑ j, X j) P = n * variance u Q := by
    rw [IndepFun.variance_sum (fun j _ => lp j) (fun i _ j _ hij =>
      (iid.indep.indepFun (fun e => hij (Fin.ext e))).comp₀
        (iid.law i).aemeasurable (iid.law j).aemeasurable
        (by rw [(iid.law i).map_eq]; exact hu.aemeasurable)
        (by rw [(iid.law j).map_eq]; exact hu.aemeasurable))]
    have v (j : Fin n) : variance (X j) P = variance u Q :=
      (iid.law j).variance_fun_comp hu.aemeasurable
    simp [v]
  have nr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have r := Real.sqrt_pos.mpr nr
  have b := meas_ge_le_variance_div_sq hX (mul_pos ha r)
  rw [var, mul_pow, Real.sq_sqrt nr.le, show n * variance u Q / (a^2 * (n:ℝ)) =
    variance u Q / a^2 by field_simp] at b
  apply le_trans _ (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg u Q)
    (sq_nonneg a))).le
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  refine le_trans (measure_mono ?_) b
  intro ω h
  change a ≤ |_ / _| at h
  rw [abs_div, abs_of_pos r, le_div_iff₀ r, Finset.sum_sub_distrib] at h
  change _ ≤ |(∑ j, X j) ω - ∫ w, (∑ j, X j) w ∂P|
  simp only [Finset.sum_apply, integral_finsetSum _ (fun i _ =>
    (lp i).integrable (by norm_num))]
  have mean (i : Fin n) : (∫ w, X i w ∂P) = ∫ z, u z ∂Q :=
    sample_integral iid i hu.aestronglyMeasurable
  simp only [mean]
  exact h

def diff (f : I → E → ℝ) (p : I × I) z := f p.1 z - f p.2 z

private def centered (Q : Measure E) (f : I → E → ℝ) (i : I) (z : E) :=
  f i z - ∫ t, f i t ∂Q

omit [MeasurableSpace Ω] in
private lemma increment {n : ℕ} (m : ∀ i, MemLp (f i) 2 Q) [IsProbabilityMeasure Q]
    (i j : I) (ω : Ω) :
    process Q Z f n i ω - process Q Z f n j ω =
      (∑ k : Fin n, centered Q (diff f) (i,j) (Z k ω)) / Real.sqrt n := by
  rw [process,process,← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  simp only [centered,diff,integral_sub ((m i).integrable (by norm_num))
    ((m j).integrable (by norm_num))]
  ring

private lemma pair_tail (iid : IID P Q Z) (m : ∀ i, MemLp (f i) 2 Q)
    {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) (i j : I) :
    P.real {ω | a ≤ |process Q Z f n i ω - process Q Z f n j ω|} ≤
      rhoSq Q f i j / a^2 := by
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  refine le_trans (measureReal_mono ?_) (single_tail iid ((m i).sub (m j)) hn ha)
  intro ω h
  change a ≤ |process Q Z f n i ω - process Q Z f n j ω| at h
  rw [increment m] at h
  exact h

/-! ## Absolutely convex combinations

We allow arbitrary finite partial sums, with both limits taken along
the same sequence. This includes finite combinations and countable series.
-/

def InHull (Q : Measure E) (f : I → E → ℝ) (g : E → ℝ) : Prop :=
  ∃ (A : Type) (S : ℕ → Finset A) (c : A → ℝ) (i : A → I),
    (∀ n, ∑ k ∈ S n, |c k| ≤ 1) ∧
    (∀ z, Tendsto (fun n => ∑ k ∈ S n, c k * f (i k) z) atTop (𝓝 (g z))) ∧
    Tendsto (fun n => eLpNorm (fun z => (∑ k ∈ S n, c k * f (i k) z) - g z) 2 Q)
      atTop (𝓝 0)

theorem inHull_of_series {g : E → ℝ} {A : Type} (S : ℕ → Finset A) (c : A → ℝ)
    (i : A → I) {b : ℝ} (hc : HasSum (fun k => |c k|) b) (hb : b ≤ 1)
    (pt : ∀ z, Tendsto (fun n => ∑ k ∈ S n, c k * f (i k) z) atTop (𝓝 (g z)))
    (lp : Tendsto (fun n => eLpNorm (fun z => (∑ k ∈ S n, c k * f (i k) z) - g z) 2 Q)
      atTop (𝓝 0)) : InHull Q f g := by
  refine ⟨A,S,c,i,fun n => ?_,pt,lp⟩
  exact (hc.summable.sum_le_tsum (S n) (fun k _ => abs_nonneg _)).trans
    (hc.tsum_eq.le.trans hb)

private lemma abs_sum_mem {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (S : Finset A) (c : A → ℝ) (v : A → V) (hv : ∀ i, v i ∈ s)
    (h : ∑ i ∈ S, |c i| ≤ 1) :
    (∑ i ∈ S, c i • v i) ∈ absConvexHull ℝ (insert 0 s) := by
  let t := absConvexHull ℝ (insert 0 s)
  have hb : Balanced ℝ t := balanced_absConvexHull
  have hv' (i) : v i ∈ t := subset_absConvexHull (Set.mem_insert_of_mem _ (hv i))
  let w i := if 0 ≤ c i then v i else -v i
  have hw (i) : w i ∈ t := by
    unfold w
    split
    · exact hv' i
    · simpa using hb.smul_mem (by norm_num : ‖(-1:ℝ)‖ ≤ 1) (hv' i)
  have h0 i : 0 ≤ |c i| := abs_nonneg _
  have nn := sum_nonneg (s := S) fun i _ => h0 i
  rcases nn.eq_or_lt with hz|hp
  · have he := (sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp hz.symm
    rw [sum_eq_zero (fun i hi => by rw [abs_eq_zero.mp (he i hi),zero_smul])]
    exact subset_absConvexHull (Set.mem_insert _ _)
  have hc : Convex ℝ t := convex_absConvexHull
  have hx := hc.centerMass_mem (fun i _ => h0 i) hp (fun i _ => hw i)
  have hs := hb.smul_mem (show ‖∑ i ∈ S, |c i|‖ ≤ 1 by
    rwa [Real.norm_eq_abs, abs_of_pos hp]) hx
  rw [Finset.centerMass, smul_inv_smul₀ hp.ne'] at hs
  have eq i : |c i| • w i = c i • v i := by
    unfold w
    split
    next hi => rw [abs_of_nonneg hi]
    next hi => rw [abs_of_neg (lt_of_not_ge hi),neg_smul,smul_neg,neg_neg]
  simpa only [eq] using hs

private lemma abs_sum_bound {A : Type*} (S : Finset A) (c v : A → ℝ)
    (h : ∑ k ∈ S, |c k| ≤ 1) {C : ℝ} (hp : 0 ≤ C) (hv : ∀ k, |v k| ≤ C) :
    |∑ k ∈ S, c k * v k| ≤ C := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun k => |c k| * C)
    (fun k _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv k) (abs_nonneg _))).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hp h

section Hull
variable [IsProbabilityMeasure Q]

private lemma center_sum {A : Type*} (s : Finset A) (c : A → ℝ) (i : A → I)
    (m : ∀ a, MemLp (f a) 2 Q)
    (p : MemLp (fun z => ∑ k ∈ s, c k * f (i k) z) 2 Q) :
    center p = ∑ k ∈ s, c k • center (m (i k)) := by
  apply Lp.ext
  have sm (k) : ⇑(c k • center (m (i k))) =ᵐ[Q]
      fun z => c k * (f (i k) z - ∫ y, f (i k) y ∂Q) := by
    apply (Lp.coeFn_smul _ _).trans
    filter_upwards [((m (i k)).sub (memLp_const (∫ y, f (i k) y ∂Q))).coeFn_toLp] with z hz
    exact congrArg (fun t : ℝ => c k * t) hz
  have h := (Lp.coeFn_finsetSum s (fun k => c k • center (m (i k)))).trans
    (eventuallyEq_sum fun k _ => sm k)
  refine ((p.sub (memLp_const (∫ y, ∑ k ∈ s, c k * f (i k) y ∂Q))).coeFn_toLp).trans
    (EventuallyEq.trans ?_ h.symm)
  filter_upwards with z
  simp only [Pi.sub_apply, Finset.sum_apply,
    integral_finsetSum s (fun k _ => ((m (i k)).integrable (by norm_num)).const_mul (c k)),
    integral_const_mul, mul_sub, Finset.sum_sub_distrib]

private lemma center_limit (u : ℕ → E → ℝ) {g : E → ℝ} (p : ∀ n, MemLp (u n) 2 Q)
    (m : MemLp g 2 Q) (h : Tendsto (fun n => eLpNorm (u n - g) 2 Q) atTop (𝓝 0)) :
    Tendsto (fun n => center (p n)) atTop (𝓝 (center m)) := by
  have lim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ p g m).mpr h
  rw [tendsto_iff_dist_tendsto_zero] at lim ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim
  apply le_of_sq_le_sq _ dist_nonneg
  rw [distance, dist_eq_norm, ← MemLp.toLp_sub, norm_sq]
  exact variance_le_expectation_sq ((p n).sub m).aestronglyMeasurable

omit [MeasurableSpace Ω] in
private lemma hull_facts {g : E → ℝ} (m : ∀ a, MemLp (f a) 2 Q) (hg : InHull Q f g) :
    ∃ mg : MemLp g 2 Q, center mg ∈
      closure (absConvexHull ℝ (insert 0 (Set.range fun a => center (m a)))) ∧
    ∀ n : ℕ, ∃ (A : Type) (s : ℕ → Finset A) (c : A → ℝ) (i : A → I),
      (∀ r, ∑ k ∈ s r, |c k| ≤ 1) ∧
      ∀ w : Ω, Tendsto (fun r => ∑ k ∈ s r, c k * process Q Z f n (i k) w)
        atTop (𝓝 ((∑ j : Fin n, (g (Z j w) - ∫ z, g z ∂Q)) / Real.sqrt n)) := by
  obtain ⟨A,s,c,i,mass,pt,h⟩ := hg
  let u (r : ℕ) z := ∑ k ∈ s r, c k * f (i k) z
  have p (r) : MemLp (u r) 2 Q :=
    memLp_finsetSum _ fun k _ => (m (i k)).const_mul (c k)
  have mg := Lp.memLp_of_cauchy_tendsto (by norm_num : (1:ℝ≥0∞) ≤ 2) p g h
  refine ⟨mg,mem_closure_of_tendsto (center_limit u p mg h)
    (Eventually.of_forall fun r => ?_),fun n => ⟨A,s,c,i,mass,fun w => ?_⟩⟩
  · rw [center_sum (s r) c i m (p r)]
    exact abs_sum_mem _ _ _ (fun k => Set.mem_range_self (i k)) (mass r)
  · have lim := tendsto_integral_of_L1' (μ := Q) (F := u) g
      (Eventually.of_forall fun r => (p r).integrable (by norm_num))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ => bot_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)))
    have L := (tendsto_finsetSum (univ : Finset (Fin n)) fun j _ =>
      (pt (Z j w)).sub lim).div_const (Real.sqrt n)
    refine L.congr' (Eventually.of_forall fun r => ?_)
    simp only [process, u, integral_finsetSum (s r) (fun k _ =>
      ((m (i k)).integrable (by norm_num)).const_mul (c k)), integral_const_mul,
      ← Finset.sum_sub_distrib, mul_div_assoc', Finset.mul_sum, mul_sub, ← Finset.sum_div]
    rw [Finset.sum_comm]

end Hull

/-! On a set of large outer probability the paths on the original class
can be covered by a fixed number of small balls for the supremum norm.
Absolute convex combinations preserve this cover. In each ball containing
a large increment it suffices to test one deterministic pair of functions. -/

private def Paths (P : Measure Ω) (Q : Measure E) (Z : ℕ → Ω → E) (f : I → E → ℝ) : Prop :=
  ∀ a > (0:ℝ), ∀ η > (0:ℝ),
    ∃ (T : Type) (_ : Fintype T), ∀ᶠ n in atTop,
      ∃ (B : Set Ω) (U : T → Set Ω), P.real B < η ∧
        (∀ ω ∉ B, ∃ t, ω ∈ U t) ∧
        ∀ t, ∀ ω ∈ U t, ∀ w ∈ U t, ∀ i,
          |process Q Z f n i ω - process Q Z f n i w| ≤ a

private def Tight (P : Measure Ω) (Q : Measure E) (Z : ℕ → Ω → E) (f : I → E → ℝ) : Prop :=
  ∀ η > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n in atTop,
    P.real {ω | ∃ i, C ≤ |process Q Z f n i ω|} < η

private def Equicont (P : Measure Ω) (Q : Measure E) (Z : ℕ → Ω → E)
    (f : I → E → ℝ) (r : I → I → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ n in atTop,
    P.real {ω | ∃ i j, r i j < δ ∧ ε ≤
      |process Q Z f n i ω - process Q Z f n j ω|} < η

private lemma path_cover (iid : IID P Q Z) {r : I → I → ℝ}
    (net : ∀ δ > (0:ℝ), ∃ S : Finset I, ∀ i, ∃ j ∈ S, r i j < δ)
    (bound : Tight P Q Z f) (eqc : Equicont P Q Z f r) : Paths P Q Z f := by
  intro a ha η hη
  classical
  let : IsProbabilityMeasure P := iid.probability
  obtain ⟨C,hC,tight⟩ := bound (η/2) (by positivity)
  obtain ⟨δ,hd,equi⟩ := eqc (a/4) (by positivity) (η/2) (by positivity)
  obtain ⟨S,cov⟩ := net δ hd
  obtain ⟨D,_,fin,near⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a := -C) (b := C)).totallyBounded (a/4) (by positivity)
  let : Fintype D := fin.fintype
  let T := ↥S → ↥D
  refine ⟨Fin (Fintype.card T), inferInstance, ?_⟩
  let e := Fintype.equivFin T
  filter_upwards [tight,equi] with n ht he
  let X := process Q Z f n
  let B := {ω | ∃ i, C ≤ |X i ω|} ∪
    {ω | ∃ i j, r i j < δ ∧ a/4 ≤ |X i ω - X j ω|}
  let U (t : T) := {ω | ω ∉ B ∧ ∀ j : ↥S, |X j.val ω - (t j).val| < a/4}
  refine ⟨B,U ∘ e.symm, (measureReal_union_le _ _).trans_lt (by
    exact (add_lt_add ht he).trans_eq (add_halves η)), ?_, ?_⟩
  · intro ω hω
    have h (j : ↥S) : ∃ y : ↥D, |X j.val ω - y.val| < a/4 := by
      have hj : |X j.val ω| < C := lt_of_not_ge fun l => hω (Or.inl ⟨_,l⟩)
      obtain ⟨y,hy,le⟩ := Set.mem_iUnion₂.mp (near (abs_le.mp hj.le))
      exact ⟨⟨y,hy⟩, by simpa only [Metric.mem_ball, Real.dist_eq] using le⟩
    choose t ht' using h
    exact ⟨e t,by simp only [Function.comp_apply,Equiv.symm_apply_apply]; exact ⟨hω,ht'⟩⟩
  · intro t ω hω w hw i
    obtain ⟨j,hj,hij⟩ := cov i
    have short (y) (hy : y ∈ U (e.symm t)) :
        |X i y - (e.symm t ⟨j,hj⟩).val| < a/2 := by
      have b : |X i y - X j y| < a/4 :=
        lt_of_not_ge fun l => hy.1 (Or.inr ⟨i,j,hij,l⟩)
      exact (abs_sub_le _ (X j y) _).trans_lt (by linarith [hy.2 ⟨j,hj⟩])
    have r := short w hw
    rw [abs_sub_comm] at r
    exact (abs_sub_le _ (e.symm t ⟨j,hj⟩).val _).trans (by linarith [short ω hω])

private lemma cell_tail (iid : IID P Q Z) (m : ∀ i, MemLp (f i) 2 Q)
    {n : ℕ} (hn : 0 < n) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (U : Set Ω) (hu : ∀ ω ∈ U, ∀ w ∈ U, ∀ i,
      |process Q Z f n i ω - process Q Z f n i w| ≤ ε/4) :
    P.real (U ∩ {ω | ∃ i j, rhoSq Q f i j < δ ∧
      ε ≤ |process Q Z f n i ω - process Q Z f n j ω|}) ≤ δ / (ε/2)^2 := by
  let : IsProbabilityMeasure P := iid.probability
  let X := process Q Z f n
  by_cases ex : ∃ ω ∈ U, ∃ i j, rhoSq Q f i j < δ ∧ ε ≤ |X i ω - X j ω|
  · obtain ⟨ω,hω,i,j,v,b⟩ := ex
    refine (measureReal_mono ?_).trans ((pair_tail iid m hn (half_pos he) i j).trans
      (div_le_div_of_nonneg_right v.le (sq_nonneg _)))
    rintro w ⟨hw,_⟩
    change ε/2 ≤ |X i w - X j w|
    have p := hu ω hω w hw i
    have q := hu w hw ω hω j
    change |X i ω - X i w| ≤ ε/4 at p
    change |X j w - X j ω| ≤ ε/4 at q
    linarith [abs_sub_le (X i ω) (X i w) (X j ω), abs_sub_le (X i w) (X j w) (X j ω)]
  · refine (measureReal_mono (s₂ := ∅) ?_).trans (by rw [measureReal_empty]; positivity)
    exact fun w hw => ex ⟨w, hw.1, hw.2⟩

private lemma equicont_of_paths (iid : IID P Q Z) {g : J → E → ℝ}
    (m : ∀ i, MemLp (g i) 2 Q) (path : Paths P Q Z g) :
    Equicont P Q Z g (rhoSq Q g) := by
  let : IsProbabilityMeasure P := iid.probability
  intro ε he η hη
  obtain ⟨T,ft,paths⟩ := path _ (show 0 < ε/4 by positivity) _ (half_pos hη)
  let K : ℝ := Fintype.card T
  have k0 : 0 ≤ K := Nat.cast_nonneg _
  let δ := (η/2/(K+1)) * (ε/2)^2
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [paths,eventually_gt_atTop 0] with n path hn
  obtain ⟨B,U,b,cov,near⟩ := path
  let V := {ω | ∃ i j, rhoSq Q g i j < δ ∧
    ε ≤ |process Q Z g n i ω - process Q Z g n j ω|}
  have sub : V ⊆ B ∪ ⋃ t, U t ∩ V := by
    intro ω hω
    by_cases h : ω ∈ B
    · exact Or.inl h
    obtain ⟨t,ht⟩ := cov ω h
    exact Or.inr (Set.mem_iUnion.mpr ⟨t,ht,hω⟩)
  have small (t) : P.real (U t ∩ V) ≤ δ/(ε/2)^2 := by
    apply cell_tail iid m hn he hd
    intro ω hω w hw j
    exact near t ω hω w hw j
  refine ((measureReal_mono sub).trans (measureReal_union_le _ _)).trans_lt ?_
  have sum := (measureReal_iUnion_fintype_le (μ := P) fun t => U t ∩ V).trans
    (sum_le_sum fun t _ => small t)
  rw [Finset.sum_const,card_univ,nsmul_eq_mul,show δ/(ε/2)^2 = η/2/(K+1) from
    mul_div_cancel_right₀ _ (by positivity)] at sum
  have coeff : K * (η/2/(K+1)) ≤ η/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  exact (add_lt_add_of_lt_of_le b (sum.trans coeff)).trans_eq (add_halves η)


/-- The Donsker property passes to pointwise and L² limits of absolutely
convex combinations, including the symmetric series hull. -/
theorem symmetricHullRule (iid : IID P Q Z) (d : Donsker P Q Z f)
    {g : J → E → ℝ} (hg : ∀ j, InHull Q f (g j)) : Donsker P Q Z g := by
  classical
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  choose m in_closure lim using fun j => hull_facts (Z := Z) d.memLp (hg j)
  refine ⟨m,fun _ hd => functions_net m ?_ hd, ?_, ?_⟩
  · exact ((centers_bounded d).insert 0).absConvexHull.closure.subset
      (Set.range_subset_iff.mpr in_closure)
  · intro η hη
    obtain ⟨C,hC,h⟩ := d.tight η hη
    refine ⟨C+1,by positivity,?_⟩
    filter_upwards [h] with n hn
    refine (measureReal_mono ?_).trans_lt hn
    rintro ω ⟨j,hj⟩
    by_contra small
    obtain ⟨A,s,c,i,mass,L⟩ := lim j n
    have hle : |process Q Z g n j ω| ≤ C :=
      le_of_tendsto' (L ω).abs fun r => abs_sum_bound _ _ _ (mass r) hC.le
        (fun k => (lt_of_not_ge fun h' => small ⟨i k,h'⟩).le)
    linarith
  · apply equicont_of_paths iid m
    have net (δ : ℝ) (hd : 0 < δ) : ∃ S : Finset I, ∀ i, ∃ j ∈ S, rhoSq Q f i j < δ := by
      obtain ⟨S,cov⟩ := internal_net _ (centers_bounded d) (Real.sqrt_pos.mpr hd)
      refine ⟨S,fun i => ?_⟩
      obtain ⟨j,hj,hij⟩ := cov i
      refine ⟨j,hj,?_⟩
      rw [rhoSq, ← distance (d.memLp i) (d.memLp j)]
      exact (Real.lt_sqrt dist_nonneg).mp hij
    intro a ha η hη
    obtain ⟨T,ft,paths⟩ := path_cover iid net d.tight d.equicont a ha η hη
    refine ⟨T,ft,?_⟩
    filter_upwards [paths] with n hn
    obtain ⟨B,U,b,cov,near⟩ := hn
    refine ⟨B,U,b,cov,fun t ω hω w hw j => ?_⟩
    obtain ⟨A,s,c,i,mass,L⟩ := lim j n
    apply le_of_tendsto' ((L ω).sub (L w)).abs
    intro r
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    exact abs_sum_bound _ _ _ (mass r) ha.le (fun k => near t ω hω w hw (i k))

/-! ## Suprema on a finite sample

A single countable subclass determines each weighted supremum. We work
on the product law so that interchanging any subset of two rows preserves
their joint distribution.
-/

private abbrev law (Q : Measure E) (n : ℕ) := Measure.pi fun _ : Fin n => Q
private abbrev row (Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) (j : Fin n) := Z j ω

private lemma iid_row (iid : IID P Q Z) (n : ℕ) :
    MeasurePreserving (row Z n) P (law Q n) := by
  refine ⟨Measurable.of_eval (fun i : Fin n => (iid.law i).measurable), ?_⟩
  have h : iIndepFun (fun j : Fin n => Z j) P :=
    iid.indep.precomp (g := Fin.val) Fin.val_injective
  simpa only [fun j => (iid.law j).map_eq] using
    h.map_fun_eq_pi_map (fun j : Fin n => (iid.law j).aemeasurable)

private lemma expectation {u : Ω → E} (mp : MeasurePreserving u P Q) {v : E → ℝ}
    (mv : Measurable v) : (∫ ω, v (u ω) ∂P) = ∫ z, v z ∂Q := by
  rw [← mp.map_eq, integral_map mp.aemeasurable mv.aestronglyMeasurable]

private lemma prob_preimage {u : Ω → E} (mp : MeasurePreserving u P Q) {A : Set E}
    (m : MeasurableSet A) : P.real (u ⁻¹' A) = Q.real A :=
  congrArg ENNReal.toReal (mp.measure_preimage m.nullMeasurableSet)

variable {n : ℕ} {F : E → ℝ}

private def block (f : I → E → ℝ) (a : Fin n → ℝ) (x : Fin n → E) :=
  ⨆ i, |∑ j, a j * f i (x j)|

private def maximum (F : E → ℝ) (x : Fin n → E) := ⨆ j, |F (x j)|

omit [MeasurableSpace E] in
private lemma le_block (b : ∀ i z, |f i z| ≤ F z) (a : Fin n → ℝ) (x : Fin n → E) (i : I) :
    |∑ j, a j * f i (x j)| ≤ block f a x := by
  apply le_ciSup _ i
  refine ⟨∑ j, |a j| * F (x j),Set.forall_mem_range.mpr fun l => ?_⟩
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b l _) (abs_nonneg _))

omit [MeasurableSpace E] in
private lemma block_nn [Nonempty I] (b : ∀ i z, |f i z| ≤ F z)
    (a : Fin n → ℝ) (x : Fin n → E) : 0 ≤ block f a x :=
  (abs_nonneg _).trans (le_block b a x (Classical.arbitrary I))

private lemma block_meas (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z) (a : Fin n → ℝ) :
    Measurable (block f a) := by
  obtain ⟨mf,d,hd⟩ := pm
  let : Nonempty I := ⟨d 0⟩
  let v i (x : Fin n → E) := |∑ j, a j * f i (x j)|
  have eq : block f a = fun x => ⨆ k, v (d k) x := by
    funext x
    have ub : BddAbove (Set.range fun k => v (d k) x) :=
      ⟨block f a x,Set.forall_mem_range.mpr fun k => le_block b a x (d k)⟩
    refine le_antisymm (ciSup_le fun i => ?_) (ciSup_le fun k => le_block b a x (d k))
    obtain ⟨s,hs⟩ := hd i
    exact le_of_tendsto' (tendsto_finsetSum univ fun j _ =>
      (hs (x j)).const_mul (a j)).abs fun k => le_ciSup ub (s k)
  rw [eq]
  exact Measurable.iSup fun k => (Finset.measurable_fun_sum _ fun j _ =>
    ((mf (d k)).comp (measurable_pi_apply j)).const_mul (a j)).abs

private lemma block_lp [IsProbabilityMeasure Q] {p : ℝ≥0∞}
    (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z) (iF : MemLp F p Q) (a : Fin n → ℝ) :
    MemLp (block f a) p (law Q n) := by
  let : Nonempty I := ⟨pm.2.choose 0⟩
  have h (j : Fin n) : MemLp (fun x : Fin n → E => |a j| * F (x j)) p (law Q n) :=
    (iF.comp_measurePreserving (measurePreserving_eval (fun _ => Q) j)).const_mul _
  refine (memLp_finsetSum univ fun j _ => h j).mono'
    (block_meas pm b a).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (block_nn b a x)]
  exact ciSup_le fun i => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b i _) (abs_nonneg _))

private lemma block_int [IsProbabilityMeasure Q] (pm : Pointwise f)
    (b : ∀ i z, |f i z| ≤ F z) (iF : Integrable F Q) (a : Fin n → ℝ) :
    Integrable (block f a) (law Q n) :=
  memLp_one_iff_integrable.mp (block_lp pm b (memLp_one_iff_integrable.mpr iF) a)

private lemma cube_int {u : E → ℝ} [IsFiniteMeasure Q] (m : MemLp u 3 Q) (h : ∀ x, 0 ≤ u x) :
    Integrable (fun x => u x ^ 3) Q := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (h _)] using
    (m.integrable_norm_pow' (p := 3))

private lemma maximum_lp [IsProbabilityMeasure Q] [NeZero n]
    (mF : Measurable F) (iF : MemLp F 3 Q) :
    MemLp (maximum (n := n) F) 3 (law Q n) := by
  have h (j : Fin n) : MemLp (fun x : Fin n → E => |F (x j)|) 3 (law Q n) :=
    iF.norm.comp_measurePreserving (measurePreserving_eval (fun _ => Q) j)
  have m : Measurable (maximum (n := n) F) :=
    Measurable.iSup fun j => (mF.comp (measurable_pi_apply j)).abs
  refine (memLp_finsetSum univ fun j _ => h j).mono' m.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin n => |F (x j)|)
  rw [Real.norm_eq_abs,maximum,← hj, abs_abs]
  exact Finset.single_le_sum (fun i _ => abs_nonneg (F (x i))) (mem_univ j)

omit [MeasurableSpace E] in
private lemma maximum_nn [NeZero n] (F : E → ℝ) (x : Fin n → E) : 0 ≤ maximum F x :=
  (abs_nonneg _).trans (le_ciSup (f := fun j => |F (x j)|) (Set.finite_range _).bddAbove 0)

private def gap (f : I → E → ℝ) (i : I) (z : E × E) := f i z.1 - f i z.2
private def both (F : E → ℝ) (z : E × E) := F z.1 + F z.2

private lemma gap_pm (pm : Pointwise f) : Pointwise (gap f) := by
  obtain ⟨m,d,h⟩ := pm
  refine ⟨fun i => ((m i).comp measurable_fst).sub ((m i).comp measurable_snd),d,fun i => ?_⟩
  obtain ⟨s,l⟩ := h i
  exact ⟨s,fun z => (l _).sub (l _)⟩

omit [MeasurableSpace E] in
private lemma gap_bound (b : ∀ i z, |f i z| ≤ F z) : ∀ i z, |gap f i z| ≤ both F z :=
  fun i z => (abs_sub _ _).trans (add_le_add (b i z.1) (b i z.2))

private lemma both_lp [IsProbabilityMeasure Q] {p : ℝ≥0∞} (iF : MemLp F p Q) :
    MemLp (both F) p (Q.prod Q) :=
  (iF.comp_measurePreserving measurePreserving_fst).add
    (iF.comp_measurePreserving measurePreserving_snd)

private lemma center_pm (pm : Pointwise f) (iF : Integrable F Q)
    (b : ∀ i z, |f i z| ≤ F z) : Pointwise (centered Q f) := by
  obtain ⟨mf,d,hd⟩ := pm
  refine ⟨fun i => (mf i).sub_const _,d,fun i => ?_⟩
  obtain ⟨s,hs⟩ := hd i
  have lim := tendsto_integral_of_dominated_convergence F
    (F := fun k => f (d (s k))) (f := f i) (fun k => (mf _).aestronglyMeasurable) iF
    (fun k => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact b _ _) (ae_of_all _ hs)
  exact ⟨s, fun z => (hs z).sub lim⟩

private lemma center_bound (iF : Integrable F Q) (b : ∀ i z, |f i z| ≤ F z) :
    ∀ i z, |centered Q f i z| ≤ F z + ∫ t, F t ∂Q := by
  intro i z
  refine (abs_sub _ _).trans (add_le_add (b i z) ?_)
  exact (abs_integral_le_integral_abs).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) iF (ae_of_all _ (b i)))

private lemma ghost [IsProbabilityMeasure Q] (pm : Pointwise f)
    (b : ∀ i z, |f i z| ≤ F z) {p : ℕ} (hp : 1 ≤ p) (iF : MemLp F p Q) (a : Fin n → ℝ) :
    (∫ x, block (centered Q f) a x ^ p ∂law Q n) ≤
      ∫ x, block (gap f) a x ^ p ∂law (Q.prod Q) n := by
  let : Nonempty I := ⟨pm.2.choose 0⟩
  let μ := law Q n
  let e := MeasurableEquiv.arrowProdEquivProdArrow E E (Fin n)
  have he := measurePreserving_arrowProdEquivProdArrow E E (Fin n)
    (fun _ => Q) (fun _ => Q)
  let D := block (gap f) a
  have nn := block_nn (gap_bound b) a
  have lp : MemLp D p (law (Q.prod Q) n) := block_lp (gap_pm pm) (gap_bound b) (both_lp iF) a
  have ip : Integrable (fun z => D z ^ p) (law (Q.prod Q) n) := by
    simpa only [D, Real.norm_eq_abs, abs_of_nonneg (nn _)] using lp.integrable_norm_pow'
  have hp' : (1:ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have id₁ : Integrable (fun q => D (e.symm q)) (μ.prod μ) :=
    he.symm.integrable_comp_of_integrable (lp.integrable hp')
  have idp : Integrable (fun q => D (e.symm q)^p) (μ.prod μ) :=
    he.symm.integrable_comp_of_integrable ip
  have int := iF.integrable hp'
  rw [← he.symm.integral_comp' (fun z => D z ^ p), integral_prod _ idp]
  refine integral_mono_of_nonneg (ae_of_all _ fun x =>
    pow_nonneg (block_nn (center_bound int b) a x) _) idp.integral_prod_left ?_
  filter_upwards [id₁.prod_right_ae,idp.prod_right_ae] with x hx hxp
  refine le_trans (pow_le_pow_left₀ (block_nn (center_bound int b) a x) ?_ p)
    ((convexOn_pow p).map_integral_le (by fun_prop) isClosed_Ici
      (ae_of_all _ fun y => nn (e.symm (x,y))) hx hxp)
  refine ciSup_le fun i => ?_
  have fi := int.mono' (pm.1 i).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact b i z)
  have it (j : Fin n) : Integrable (fun y : Fin n → E => f i (y j)) μ :=
    (measurePreserving_eval (fun _ => Q) j).integrable_comp_of_integrable fi
  have eq : (∑ j, a j * centered Q f i (x j)) =
      ∫ y, ∑ j, a j * (f i (x j) - f i (y j)) ∂μ := by
    have it' (j : Fin n) : Integrable (fun y : Fin n → E => a j * (f i (x j) - f i (y j))) μ :=
      ((integrable_const _).sub (it j)).const_mul _
    rw [integral_finsetSum _ (fun j _ => it' j)]
    apply sum_congr rfl
    intro j _
    rw [integral_const_mul,integral_sub (integrable_const _) (it j),integral_const,
      probReal_univ,one_smul, integral_comp_eval (μ := fun _ => Q) (i := j)
        fi.aestronglyMeasurable,centered]
  rw [eq]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hx (ae_of_all _ fun y =>
      le_block (gap_bound b) a (e.symm (x,y)) i))

/-! ## A fixed quantile and the largest summand control the third moment

Stop the symmetrized sums at the first crossing of a fixed threshold.
Reflection bounds the chance of stopping by twice the terminal tail.
Independence then bounds the contribution of the remaining summands by
this probability times the terminal third moment.
-/

private def mask (s : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ s then 1 else 0

private def flip (s : Finset (Fin n)) (x : Fin n → E × E) (i : Fin n) :=
  if i ∈ s then x i else (x i).swap

private lemma flip_law [IsProbabilityMeasure Q] (s : Finset (Fin n)) :
    MeasurePreserving (flip s) (law (Q.prod Q) n) (law (Q.prod Q) n) := by
  refine measurePreserving_pi (fun _ : Fin n => Q.prod Q) (fun _ : Fin n => Q.prod Q)
    (f := fun i (z : E × E) => if i ∈ s then z else z.swap) ?_
  intro i
  by_cases hi : i ∈ s
  · simp only [hi,ite_true]; exact MeasurePreserving.id _
  · simp only [hi,ite_false]; exact Measure.measurePreserving_swap

omit [MeasurableSpace E] in
private lemma reflect [Nonempty I] (b : ∀ i z, |f i z| ≤ F z) (s : Finset (Fin n))
    (x : Fin n → E × E) :
    2 * block (gap f) (mask s) x ≤ block (gap f) 1 x + block (gap f) 1 (flip s x) := by
  unfold block
  rw [Real.mul_iSup_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine ciSup_le fun i => ?_
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num), ← abs_mul, mul_sum]
  have eq j : 2 * (mask s j * gap f i (x j)) =
      (1 : Fin n → ℝ) j * gap f i (x j) + (1 : Fin n → ℝ) j * gap f i (flip s x j) := by
    by_cases hj : j ∈ s <;> simp [flip,mask,gap,hj]
    ring
  simp_rw [eq, Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (le_block (gap_bound b) _ _ _)
    (le_block (gap_bound b) _ _ _))

private lemma cubed_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y)^3 ≤ 4 * (x^3 + y^3) := by
  nlinarith only [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y))]

set_option maxHeartbeats 1200000 in
private lemma reflected_moment [IsProbabilityMeasure Q] (pm : Pointwise f)
    (b : ∀ i z, |f i z| ≤ F z) (iF : MemLp F 3 Q) (s : Finset (Fin n)) :
    (∫ x, block (gap f) (mask s) x ^ 3 ∂law (Q.prod Q) n) ≤
      ∫ x, block (gap f) 1 x ^ 3 ∂law (Q.prod Q) n := by
  let : Nonempty I := ⟨pm.2.choose 0⟩
  let T := block (n := n) (gap f) 1
  let μ := law (Q.prod Q) n
  have p := block_nn (n := n) (gap_bound b)
  have it : Integrable (fun x => T x ^ 3) μ :=
    cube_int (block_lp (gap_pm pm) (gap_bound b) (both_lp iF) 1) (p 1)
  have r := flip_law (Q := Q) s
  have ir : Integrable (fun x => T (flip s x) ^ 3) μ := r.integrable_comp_of_integrable it
  calc
    _ ≤ ∫ x, (T x^3 + T (flip s x)^3) / 2 ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => pow_nonneg (p _ _) _)
        ((it.add ir).div_const _) (ae_of_all _ fun x => ?_)
      have h := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (p (mask s) x))
        (reflect b s x) 3
      linarith only [h,cubed_sum (p 1 x) (p 1 (flip s x))]
    _ = _ := by
      rw [integral_div,integral_add it ir,
        expectation r (v := fun x => T x^3) ((block_meas (gap_pm pm) (gap_bound b) 1).pow_const 3)]
      change (_ + _) / 2 = ∫ x, T x^3 ∂μ
      ring

private def before (n k : ℕ) := (univ : Finset (Fin n)).filter (fun j => j.val < k)

private def hit (f : I → E → ℝ) (t : ℝ) (k : Fin n) : Set (Fin n → E) :=
  {x | t < block f (mask (before n (k.val+1))) x} ∩
    ⋂ l ∈ Finset.range (k.val+1), {x | block f (mask (before n l)) x ≤ t}

private lemma hit_meas (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z) (t : ℝ) (k : Fin n) :
    MeasurableSet (hit f t k) :=
  (measurableSet_lt measurable_const (block_meas pm b _)).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (block_meas pm b _) measurable_const)

omit [MeasurableSpace E] in
private lemma hit_disjoint (f : I → E → ℝ) (t : ℝ) :
    Pairwise (Function.onFun Disjoint (hit (n := n) f t)) := by
  have aux (i j : Fin n) (lt : i < j) : Disjoint (hit f t i) (hit f t j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hh : block f (mask (before n (i.val+1))) x ≤ t :=
      Set.mem_iInter₂.mp hy.2 (i.val+1) (Finset.mem_range.mpr (by omega))
    exact hh.not_gt hx.1
  intro i j ne
  exact (lt_or_gt_of_ne ne).elim (aux i j) (fun l => (aux j i l).symm)

omit [MeasurableSpace E] in
private lemma mask_eq {S : Finset (Fin n)} {x y : Fin n → E}
    (eq : ∀ i ∈ S, x i = y i) (f : I → E → ℝ) :
    block f (mask S) x = block f (mask S) y := by
  unfold block
  congr 1
  funext l
  congr 1
  exact sum_congr rfl fun i _ => by
    by_cases hi : i ∈ S
    · rw [eq i hi]
    · simp [mask,hi]

omit [MeasurableSpace E] in
private lemma hit_eq (f : I → E → ℝ) (t : ℝ) (k : Fin n) {x y : Fin n → E}
    (h : ∀ i ∈ before n (k.val+1), x i = y i) : x ∈ hit f t k ↔ y ∈ hit f t k := by
  have aux (l : ℕ) (hl : l < k.val+1) :
      block f (mask (before n l)) x = block f (mask (before n l)) y :=
    mask_eq (fun i hi => h i (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans hl⟩)) f
  simp only [hit,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iInter,Finset.mem_range,mask_eq h f]
  exact and_congr_right fun _ => forall_congr' fun l => forall_congr' fun hl => by rw [aux l hl]

private lemma hit_probability [IsProbabilityMeasure Q] (pm : Pointwise f)
    (b : ∀ i z, |f i z| ≤ F z) (t : ℝ) :
    (∑ k : Fin n, (law (Q.prod Q) n).real (hit (gap f) t k)) ≤
      2 * (law (Q.prod Q) n).real {x | t < block (gap f) 1 x} := by
  let : Nonempty I := ⟨pm.2.choose 0⟩
  let μ := law (Q.prod Q) n
  let A := {x | t < block (n := n) (gap f) 1 x}
  let H := hit (n := n) (gap f) t
  have mA : MeasurableSet A := measurableSet_lt measurable_const
    (block_meas (gap_pm pm) (gap_bound b) _)
  have mH := hit_meas (n := n) (gap_pm pm) (gap_bound b) t
  have h (k : Fin n) : μ.real (H k) ≤ 2 * μ.real (H k ∩ A) := by
    let S := before n (k.val+1)
    have sub : H k ⊆ (H k ∩ A) ∪ (flip S ⁻¹' (H k ∩ A)) := by
      intro x hx
      by_cases hA : x ∈ A
      · exact Or.inl ⟨hx,hA⟩
      have hh : flip S x ∈ H k := (hit_eq _ _ k (x := x) (y := flip S x)
        (fun i hi => by simp [flip,S,hi])).mp hx
      refine Or.inr ⟨hh,?_⟩
      have ht : t < block (gap f) (mask S) x := hx.1
      change t < block (gap f) 1 (flip S x)
      change ¬ t < block (gap f) 1 x at hA
      linarith only [reflect b S x, ht, hA]
    refine ((measureReal_mono sub).trans (measureReal_union_le _ _)).trans ?_
    rw [prob_preimage (flip_law S) ((mH k).inter mA),two_mul]
  have dis : Pairwise (Function.onFun Disjoint fun k => H k ∩ A) :=
    fun i j ne => (hit_disjoint _ _ ne).mono Set.inter_subset_left Set.inter_subset_left
  refine (sum_le_sum (fun k _ => h k)).trans ?_
  rw [← Finset.mul_sum, ← measureReal_iUnion_fintype dis (fun k => (mH k).inter mA)]
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)) (by norm_num)

private lemma factor_tail [IsProbabilityMeasure Q] (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z)
    (t : ℝ) (k : Fin n) :
    let S := before n (k.val+1)
    let R := fun x => block f (mask Sᶜ) x ^ 3
    (∫ x, (hit f t k).indicator R x ∂law Q n) =
      (law Q n).real (hit f t k) * ∫ x, R x ∂law Q n := by
  classical
  intro S R
  let z := (nonempty_of_isProbabilityMeasure Q).some
  let ext (s : Finset (Fin n)) (u : ↥s → E) (i : Fin n) :=
    if hi : i ∈ s then u ⟨i,hi⟩ else z
  have me (s : Finset (Fin n)) : Measurable (ext s) := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ s
    · simpa only [ext,dite_eq_left hi] using (measurable_pi_apply (⟨i,hi⟩ : ↥s) (X := fun _ => E))
    · simp only [ext,dite_eq_right hi]; exact measurable_const
  let H := (hit f t k).indicator (1 : (Fin n → E) → ℝ)
  have mh : Measurable H := measurable_const.indicator (hit_meas pm b _ _)
  have mr : Measurable R := (block_meas pm b _).pow_const _
  have ind : iIndepFun (fun j (x : Fin n → E) => x j) (law Q n) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have aux := (ind.indepFun_finset S Sᶜ disjoint_compl_right
    (fun j => measurable_pi_apply j)).comp (mh.comp (me S)) (mr.comp (me Sᶜ))
  have h₁ : (H ∘ ext S) ∘ (fun x : Fin n → E => fun j : ↥S => x j) = H := by
    funext x
    have hc := hit_eq f t k (x := ext S (fun j => x j)) (y := x)
      (fun i hi => by simp [ext,show i ∈ S from hi])
    by_cases hx : x ∈ hit f t k
    · simp [H,hx,hc.mpr hx]
    · simp [H,hx,mt hc.mp hx]
  have h₂ : (R ∘ ext Sᶜ) ∘ (fun x : Fin n → E => fun j : ↥(Sᶜ) => x j) = R := by
    funext x
    simp only [Function.comp_apply,R]
    rw [mask_eq (S := Sᶜ) (y := x) (fun i hi => by simp [ext,hi]) f]
  rw [h₁,h₂] at aux
  have h := aux.integral_fun_mul_eq_mul_integral mh.aestronglyMeasurable mr.aestronglyMeasurable
  have eq (x) : H x * R x = (hit f t k).indicator R x := by
    by_cases hx : x ∈ hit f t k <;> simp [H,hx]
  simp_rw [eq] at h
  simpa only [H,integral_indicator_one (hit_meas pm b t k)] using h

omit [MeasurableSpace E] in
private lemma stop_bound [Nonempty I] [NeZero n] (b : ∀ i z, |f i z| ≤ F z)
    (t : ℝ) (ht : 0 ≤ t) (x : Fin n → E) :
    block f 1 x ^ 3 ≤ 16 * (t^3 + maximum F x ^ 3) +
      4 * ∑ k : Fin n, (hit f t k).indicator
        (fun y => block f (mask (before n (k.val+1))ᶜ) y ^ 3) x := by
  classical
  let A (k : Fin n) := before n (k.val+1)
  let B (l : ℕ) := block f (mask (before n l)) x
  let G (k : Fin n) := (hit f t k).indicator (fun y => block f (mask (A k)ᶜ) y ^ 3) x
  have pos (k) : 0 ≤ G k := Set.indicator_nonneg (fun y _ => pow_nonneg (block_nn b _ y) _) _
  have M := maximum_nn F x
  by_cases low : block f 1 x ≤ t
  · have b₃ := pow_le_pow_left₀ (block_nn b 1 x) low 3
    have g₀ := sum_nonneg (s := univ) fun j _ => pos j
    change _ ≤ _ + 4 * ∑ j, G j
    linarith only [b₃,g₀,pow_nonneg ht 3,pow_nonneg M 3]
  have all : mask (before n n) = 1 := by
    funext j; simp [mask,before]
  have ex : ∃ l : ℕ, t < B l := ⟨n,by simpa [B,all] using lt_of_not_ge low⟩
  have hn := Nat.find_min' ex (show t < B n by simpa [B,all] using lt_of_not_ge low)
  have h0 : Nat.find ex ≠ 0 := by
    intro h
    have bad := Nat.find_spec ex
    have zz : B 0 = 0 := by simp [B,block,mask,before]
    rw [h,zz] at bad
    exact not_lt_of_ge ht bad
  let k : Fin n := ⟨Nat.find ex - 1, by omega⟩
  have ek : k.val+1 = Nat.find ex := by simp only [k]; omega
  have hhit : x ∈ hit f t k := by
    refine ⟨show t < B (k.val+1) from ek.symm ▸ Nat.find_spec ex,
      Set.mem_iInter₂.mpr fun l hl => not_lt.mp (Nat.find_min ex ?_)⟩
    exact (Finset.mem_range.mp hl).trans_eq ek
  have prev : B k.val ≤ t := not_lt.mp (Nat.find_min ex (by omega))
  let R := block f (mask (A k)ᶜ) x
  have R₀ : 0 ≤ R := block_nn b _ _
  have tail : R^3 ≤ ∑ j, G j := by
    have one := Finset.single_le_sum (f := G) (fun j _ => pos j) (mem_univ k)
    simpa only [G,Set.indicator_of_mem hhit,R] using one
  have large : block f 1 x ≤ (t + maximum F x) + R := by
    refine ciSup_le fun i => ?_
    have split : (∑ j, (1 : Fin n → ℝ) j * f i (x j)) =
        (∑ j, mask (before n k.val) j * f i (x j)) + f i (x k) +
          ∑ j, mask (A k)ᶜ j * f i (x j) := by
      have single : f i (x k) = ∑ j : Fin n, if j = k then f i (x j) else 0 := by simp
      conv_rhs => lhs; rhs; rw [single]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy j k with l|rfl|l
      · simp [A,mask,before,l,l.not_gt,l.ne]
      · simp [A,mask,before]
      · simp [A,mask,before,l,l.not_gt,l.ne']
    rw [split]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((le_block b _ _ _).trans prev)
        ((b i _).trans ((le_abs_self _).trans
          (le_ciSup (f := fun j => |F (x j)|) (Set.finite_range _).bddAbove k)))))
        (le_block b _ _ _))
  change _ ≤ _ + 4 * ∑ j, G j
  linarith only [pow_le_pow_left₀ (block_nn b 1 x) large 3,
    cubed_sum (add_nonneg ht M) R₀, cubed_sum ht M, tail]

private lemma absorb_remainder [IsProbabilityMeasure Q] {u v : E → ℝ} {g : Fin n → E → ℝ}
    {p : Fin n → ℝ} {c : ℝ} (nu : ∀ x, 0 ≤ u x) (iv : Integrable v Q)
    (ig : ∀ k, Integrable (g k) Q)
    (point : ∀ x, u x ≤ 16 * (c + v x) + 4 * ∑ k, g k x)
    (each : ∀ k, (∫ x, g k x ∂Q) ≤ p k * ∫ x, u x ∂Q) (hp : ∑ k, p k ≤ 1/8) :
    (∫ x, u x ∂Q) ≤ 32 * (c + ∫ x, v x ∂Q) := by
  have ib : Integrable (fun x => c + v x) Q := (integrable_const _).add iv
  have ir := integrable_finsetSum univ fun k _ => ig k
  have aux : (∫ x, u x ∂Q) ≤ ∫ x, 16 * (c + v x) + 4 * ∑ k, g k x ∂Q :=
    integral_mono_of_nonneg (ae_of_all _ nu) ((ib.const_mul 16).add (ir.const_mul 4))
      (ae_of_all _ point)
  rw [integral_add (ib.const_mul _) (ir.const_mul _), integral_const_mul,
    integral_const_mul, integral_add (integrable_const _) iv, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun k _ => ig k] at aux
  have hs := sum_le_sum (s := univ) fun k _ => each k
  rw [← sum_mul] at hs
  linarith only [aux,hs,mul_le_mul_of_nonneg_right hp (integral_nonneg (μ := Q) nu)]

private lemma stopped_moment [IsProbabilityMeasure Q] [NeZero n]
    (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z) (mF : Measurable F) (iF : MemLp F 3 Q)
    (t : ℝ) (ht : 0 ≤ t)
    (rare : (law (Q.prod Q) n).real {x | t < block (gap f) 1 x} ≤ 1/16) :
    (∫ x, block (gap f) 1 x ^ 3 ∂law (Q.prod Q) n) ≤
      32 * (t^3 + ∫ x, maximum (both F) x ^ 3 ∂law (Q.prod Q) n) := by
  let : Nonempty I := ⟨pm.2.choose 0⟩
  let μ := law (Q.prod Q) n
  let H := hit (n := n) (gap f) t
  let U (k : Fin n) := (before n (k.val+1))ᶜ
  let R (k : Fin n) := fun x => block (gap f) (mask (U k)) x ^ 3
  let M := fun x : Fin n → E × E => maximum (both F) x ^ 3
  let L := ∫ x, block (gap f) 1 x ^ 3 ∂μ
  have p := block_nn (n := n) (gap_bound b)
  have mH := hit_meas (n := n) (gap_pm pm) (gap_bound b) t
  have mb : Measurable (both F) :=
    (mF.comp measurable_fst).add (mF.comp measurable_snd)
  have iM : Integrable M μ :=
    cube_int (maximum_lp (n := n) mb (both_lp iF)) (maximum_nn _)
  have iR (k) : Integrable ((H k).indicator (R k)) μ :=
    (cube_int (block_lp (gap_pm pm) (gap_bound b) (both_lp iF) (mask (U k)))
      (p (mask (U k)))).indicator (mH k)
  have h k : (∫ x, (H k).indicator (R k) x ∂μ) ≤ μ.real (H k) * L := by
    exact (factor_tail (Q := Q.prod Q) (gap_pm pm) (gap_bound b) t k).le.trans
      (mul_le_mul_of_nonneg_left (reflected_moment pm b iF (U k)) measureReal_nonneg)
  have hu : (∑ k, μ.real (H k)) ≤ 1/8 :=
    (hit_probability (Q := Q) (n := n) pm b t).trans
      ((mul_le_mul_of_nonneg_left rare (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))
  exact absorb_remainder (Q := μ) (u := fun x => block (gap f) 1 x ^ 3)
    (c := t^3) (g := fun k => (H k).indicator (R k)) (p := fun k => μ.real (H k))
    (fun x => pow_nonneg (p 1 x) 3) iM iR (stop_bound (gap_bound b) t ht) h hu

private lemma project_left [IsProbabilityMeasure Q] (n : ℕ) :
    MeasurePreserving (fun x : Fin n → E × E => fun i => (x i).1)
      (law (Q.prod Q) n) (law Q n) :=
  measurePreserving_pi _ _ (f := fun _ => Prod.fst) (fun _ => measurePreserving_fst)

private lemma project_right [IsProbabilityMeasure Q] (n : ℕ) :
    MeasurePreserving (fun x : Fin n → E × E => fun i => (x i).2)
      (law (Q.prod Q) n) (law Q n) :=
  measurePreserving_pi _ _ (f := fun _ => Prod.snd) (fun _ => measurePreserving_snd)

omit [MeasurableSpace E] in
private lemma gap_le [Nonempty I] (b : ∀ i z, |f i z| ≤ F z) (a : Fin n → ℝ)
    (x : Fin n → E × E) :
    block (gap f) a x ≤ block f a (fun j => (x j).1) + block f a (fun j => (x j).2) := by
  refine ciSup_le fun i => ?_
  simp only [gap,mul_sub,Finset.sum_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add (le_block b a _ i) (le_block b a _ i))

private lemma project_sum [IsProbabilityMeasure Q] {v : (Fin n → E) → ℝ}
    (mv : Measurable v) (iv : Integrable v (law Q n))
    {u : (Fin n → E × E) → ℝ} (nu : ∀ x, 0 ≤ u x) {c : ℝ}
    (h : ∀ x, u x ≤ c * (v (fun j => (x j).1) + v (fun j => (x j).2))) :
    (∫ x, u x ∂law (Q.prod Q) n) ≤ c * (2 * ∫ x, v x ∂law Q n) := by
  have l := (project_left n).integrable_comp_of_integrable iv
  have r := (project_right n).integrable_comp_of_integrable iv
  change Integrable (fun x : Fin n → E × E => v (fun j => (x j).1)) _ at l
  change Integrable (fun x : Fin n → E × E => v (fun j => (x j).2)) _ at r
  refine (integral_mono_of_nonneg (ae_of_all _ nu) ((l.add r).const_mul c) (ae_of_all _ h)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add l r,expectation (project_left n) mv,
    expectation (project_right n) mv,two_mul]

private lemma quantile_bound [IsProbabilityMeasure Q] [NeZero n]
    (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z) (mF : Measurable F) (iF : MemLp F 3 Q)
    (mean : ∀ i, (∫ z, f i z ∂Q) = 0) {t : ℝ} (ht : 0 ≤ t)
    (rare : (law Q n).real {x | t ≤ block f 1 x} < 1/32) :
    (∫ x, block f 1 x ^ 3 ∂law Q n) ≤ 256 * ((∫ x, maximum F x ^ 3 ∂law Q n) + t^3) := by
  let : Nonempty I := ⟨pm.2.choose 0⟩
  let A := {x | t ≤ block (n := n) f 1 x}
  have ma : MeasurableSet A := measurableSet_le measurable_const (block_meas pm b _)
  have rare' : (law (Q.prod Q) n).real {x | 2*t < block (gap f) 1 x} ≤ 1/16 := by
    have sub : {x | 2*t < block (n := n) (gap f) 1 x} ⊆
        (fun x : Fin n → E × E => fun j => (x j).1) ⁻¹' A ∪
        (fun x : Fin n → E × E => fun j => (x j).2) ⁻¹' A := by
      intro x h
      change 2*t < block (gap f) 1 x at h
      change t ≤ block f 1 (fun j => (x j).1) ∨ t ≤ block f 1 (fun j => (x j).2)
      by_contra! bad
      linarith [gap_le b 1 x]
    refine ((measureReal_mono sub).trans (measureReal_union_le _ _)).trans ?_
    rw [prob_preimage (project_left n) ma,prob_preimage (project_right n) ma]
    change (law Q n).real A < _ at rare
    linarith
  have mm : Measurable (maximum (n := n) F) :=
    Measurable.iSup fun j => (mF.comp (measurable_pi_apply j)).abs
  have mb : (∫ x, maximum (both F) x ^ 3 ∂law (Q.prod Q) n) ≤
      4 * (2 * ∫ x, maximum F x ^ 3 ∂law Q n) := by
    refine project_sum (mm.pow_const 3) (cube_int (maximum_lp mF iF) (maximum_nn F))
      (fun x => pow_nonneg (maximum_nn _ _) _) fun x => ?_
    refine (pow_le_pow_left₀ (maximum_nn _ _) ?_ 3).trans
      (cubed_sum (maximum_nn _ _) (maximum_nn _ _))
    refine ciSup_le fun j => (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact le_ciSup (f := fun i => |F (x i).1|) (Set.finite_range _).bddAbove j
    · exact le_ciSup (f := fun i => |F (x i).2|) (Set.finite_range _).bddAbove j
  have eq : centered Q f = f := by ext i x; simp [centered,mean]
  have h := ghost (n := n) pm b (p := 3) (by decide) iF 1
  rw [eq] at h
  linarith only [h,stopped_moment pm b mF iF (2*t) (by positivity) rare',mb]

def procSup (Z : ℕ → Ω → E) (f : I → E → ℝ) (n : ℕ) (ω : Ω) :=
  (⨆ i, |∑ j : Fin n, f i (Z j ω)|) / Real.sqrt n

def sampleMax (Z : ℕ → Ω → E) (F : E → ℝ) (n : ℕ) (ω : Ω) :=
  ⨆ j : Fin n, |F (Z j ω)|

/-- Hoffmann–Jørgensen's fixed-quantile bound for normalized sums.
The input proposition can be any presentation of the i.i.d. sample law. -/
theorem thirdMoment (I : Type*) {S : Prop} (sample : S → IID P Q Z) :
    ∃ C > (0:ℝ), ∃ τ ∈ Ioo (0:ℝ) 1, ∀ (f : I → E → ℝ) (F : E → ℝ),
      S → Pointwise f → Measurable F → MemLp F 3 Q →
      (∀ i z, |f i z| ≤ F z) → (∀ i, (∫ z, f i z ∂Q) = 0) →
      ∀ n : ℕ, 0 < n → ∀ K : ℝ, 0 ≤ K → P.real {ω | K ≤ procSup Z f n ω} < τ →
        (∫ ω, (procSup Z f n ω)^3 ∂P) ≤ C *
          ((∫ ω, (sampleMax Z F n ω)^3 ∂P)/(Real.sqrt n)^3 + K^3) := by
  refine ⟨256,by norm_num,1/32,by constructor <;> norm_num,?_⟩
  intro f F hs pm mF iF b mean n hn K hk rare
  have iid := sample hs
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  let : NeZero n := ⟨hn.ne'⟩
  have r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have mp := iid_row iid n
  have mb := block_meas pm b (1 : Fin n → ℝ)
  have mm : Measurable (maximum (n := n) F) :=
    Measurable.iSup fun j => (mF.comp (measurable_pi_apply j)).abs
  have eq ω : procSup Z f n ω = block f 1 (row Z n ω) / Real.sqrt n := by
    simp only [procSup,block,row,Pi.one_apply,one_mul]
  have low : (law Q n).real {x | K * Real.sqrt n ≤ block f 1 x} < 1/32 := by
    rw [← prob_preimage mp (measurableSet_le measurable_const mb)]
    simpa only [Set.preimage_ofPred_eq,eq,le_div_iff₀ r] using rare
  have h := quantile_bound pm b mF iF mean (mul_nonneg hk r.le) low
  simp only [eq,div_pow]
  change (∫ ω, block f 1 (row Z n ω)^3 / _ ∂P) ≤
    256 * ((∫ ω, maximum F (row Z n ω)^3 ∂P) / _ + _)
  rw [integral_div,expectation mp (mb.pow_const 3),expectation mp (mm.pow_const 3)]
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (Real.sqrt n)^3)).trans ?_
  field_simp
  exact le_of_eq (by ring)

/-! ## Symmetrization in both directions -/

private def sg (e : Fin n → Bool) (i : Fin n) : ℝ := if e i then 1 else -1

private lemma sg_abs (e : Fin n → Bool) (i) : |sg e i| = 1 := by
  unfold sg; split <;> simp

private def avg (u : (Fin n → Bool) → ℝ) := (∑ e, u e) / Fintype.card (Fin n → Bool)

private lemma avg_mono {u v : (Fin n → Bool) → ℝ} (h : ∀ e, u e ≤ v e) :
    avg u ≤ avg v := div_le_div_of_nonneg_right (sum_le_sum fun e _ => h e) (by positivity)

private lemma avg_const (t : ℝ) : avg (n := n) (fun _ => t) = t := by
  simp [avg]

private lemma avg_add (u v : (Fin n → Bool) → ℝ) :
    avg (fun e => u e + v e) = avg u + avg v := by rw [avg,sum_add_distrib,add_div]; rfl

private lemma avg_mul (c : ℝ) (u : (Fin n → Bool) → ℝ) :
    avg (fun e => c * u e) = c * avg u := by rw [avg,← mul_sum,mul_div_assoc]; rfl

private def rad (f : I → E → ℝ) (x : Fin n → E) := avg fun e => block f (sg e) x

private def complexity (Q : Measure E) (f : I → E → ℝ) (n : ℕ) :=
  ∫ x, rad f x ∂law Q n

private def deviation (Q : Measure E) (f : I → E → ℝ) (n : ℕ) :=
  ∫ x, block (centered Q f) 1 x ∂law Q n

section Signs
variable [IsProbabilityMeasure Q]

private lemma rad_int (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z) (iF : Integrable F Q) :
    Integrable (rad f) (law Q n) :=
  (integrable_finsetSum univ fun e _ => block_int pm b iF (sg e)).div_const _

omit [MeasurableSpace E] in
private lemma rad_nn [Nonempty I] (b : ∀ i z, |f i z| ≤ F z) (x : Fin n → E) :
    0 ≤ rad f x := div_nonneg (sum_nonneg fun _ _ => block_nn b _ _) (by positivity)

private lemma complexity_eq (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z) (iF : Integrable F Q) :
    complexity Q f n = avg fun e => ∫ x, block f (sg e) x ∂law Q n := by
  rw [complexity]
  simp only [rad,avg,integral_div,integral_finsetSum _ fun e _ => block_int pm b iF (sg e)]

private lemma signed_gap (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z) (e : Fin n → Bool) :
    (∫ x, block (gap f) (sg e) x ∂law (Q.prod Q) n) =
      ∫ x, block (gap f) 1 x ∂law (Q.prod Q) n := by
  classical
  let S := univ.filter (fun j => e j = true)
  rw [← expectation (flip_law S) (block_meas (gap_pm pm) (gap_bound b) 1)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold block
  congr 1
  funext i
  congr 1
  apply sum_congr rfl
  intro j _
  cases he : e j <;> simp [sg,gap,flip,S,he]

private lemma gap_int_le (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z) (iF : Integrable F Q)
    (a : Fin n → ℝ) :
    (∫ x, block (gap f) a x ∂law (Q.prod Q) n) ≤ 2 * ∫ x, block f a x ∂law Q n := by
  let : Nonempty I := ⟨pm.2.choose 0⟩
  simpa only [one_mul] using project_sum (block_meas pm b a) (block_int pm b iF a)
    (block_nn (gap_bound b) a) (c := 1) (fun x => by rw [one_mul]; exact gap_le b a x)

private lemma ghost_one (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z) (iF : Integrable F Q)
    (a : Fin n → ℝ) :
    (∫ x, block (centered Q f) a x ∂law Q n) ≤ ∫ x, block (gap f) a x ∂law (Q.prod Q) n := by
  simpa only [pow_one] using ghost pm b (p := 1) le_rfl
    (by simpa using memLp_one_iff_integrable.mpr iF) a

private lemma symmetrize (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z) (iF : Integrable F Q) :
    deviation Q f n ≤ 2 * complexity Q f n := by
  rw [complexity_eq pm b iF,← avg_mul,← avg_const (n := n) (deviation Q f n)]
  refine avg_mono fun e => (ghost_one pm b iF 1).trans ?_
  rw [← signed_gap pm b e]
  exact gap_int_le pm b iF _

private lemma sign_average (n : ℕ) :
    avg (n := n) (fun e => |∑ i, sg e i|) ≤ Real.sqrt n := by
  classical
  let D := (Fin n → Bool)
  have cross (i j : Fin n) (ne : i ≠ j) : ∑ e : D, sg e i * sg e j = 0 := by
    let g := fun e : D => Function.update e i (!e i)
    have inv : Function.Involutive g := fun e => by simp [g,Function.update_idem]
    let a : D ≃ D := ⟨g,g,inv,inv⟩
    have eq (e : D) : sg (a e) i * sg (a e) j = -(sg e i * sg e j) := by
      change sg (g e) i * sg (g e) j = _
      unfold sg g
      rw [Function.update_self,Function.update_of_ne ne.symm]
      cases e i <;> cases e j <;> simp
    have h := a.sum_comp (fun e => sg e i * sg e j)
    simp only [eq,Finset.sum_neg_distrib] at h
    linarith
  have diag (i : Fin n) : ∑ e : D, sg e i * sg e i = (Fintype.card D : ℝ) := by
    have sq (e : D) : sg e i * sg e i = 1 := by rw [← sq, ← sq_abs, sg_abs, one_pow]
    simp [sq]
  have second : (∑ e : D, |∑ i, sg e i|^2) = n * (Fintype.card D : ℝ) := by
    simp only [sq_abs]
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ : Fin n, (Fintype.card D : ℝ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.sum_eq_single i (fun j _ ne => cross j i ne)
          (fun h => (h (mem_univ i)).elim), diag]
      _ = _ := by simp
  apply Real.le_sqrt_of_sq_le
  rw [avg,div_pow,div_le_iff₀ (by positivity)]
  refine (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun e : D => |∑ i, sg e i|)).trans ?_
  rw [card_univ,second]
  exact le_of_eq (by ring)

private lemma desymmetrize (pm : Pointwise f) (b : ∀ i z, |f i z| ≤ F z)
    (iF : Integrable F Q) :
    complexity Q f n ≤ 2 * deviation Q f n + (∫ z, F z ∂Q) * Real.sqrt n := by
  let : Nonempty I := ⟨pm.2.choose 0⟩
  let M := ∫ z, F z ∂Q
  have hM : 0 ≤ M := integral_nonneg fun z => (abs_nonneg _).trans (b (pm.2.choose 0) z)
  have ic := block_int (n := n) (center_pm pm iF b) (center_bound iF b)
    (iF.add (integrable_const M))
  have sub (e : Fin n → Bool) : (∫ x, block f (sg e) x ∂law Q n) ≤
      2 * deviation Q f n + M * |∑ j, sg e j| := by
    have rev := ghost_one pm b iF (sg e)
    rw [signed_gap pm b e] at rev
    have split := gap_int_le (center_pm pm iF b) (center_bound iF b)
      (iF.add (integrable_const M)) (1 : Fin n → ℝ)
    have eq : gap (centered Q f) = gap f := by ext i z; simp [gap,centered]
    rw [eq] at split
    refine (integral_mono (block_int pm b iF _) ((ic (sg e)).add
      (integrable_const (M * |∑ j, sg e j|))) (fun x => ?_)).trans ?_
    · refine ciSup_le fun i => ?_
      have dec : (∑ j, sg e j * f i (x j)) =
          (∑ j, sg e j * centered Q f i (x j)) + (∫ z, f i z ∂Q) * ∑ j, sg e j := by
        simp only [centered,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]; ring
      rw [dec]
      refine (abs_add_le _ _).trans (add_le_add (le_block (center_bound iF b) _ _ i) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_integral_le_integral_abs.trans
        (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) iF (ae_of_all _ (b i))))
        (abs_nonneg _)
    · simp only [Pi.add_apply]
      rw [integral_add (ic _) (integrable_const _),integral_const,probReal_univ,one_smul]
      exact add_le_add_left (rev.trans split) _
  rw [complexity_eq pm b iF]
  refine (avg_mono sub).trans ?_
  rw [avg_add,avg_const,avg_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sign_average n) hM) _

end Signs

/-! ## Uniform convergence of empirical second moments -/

section Contraction
open RademacherContraction

private def signsEquiv (n : ℕ) : (Fin n → Bool) ≃ Signs n :=
  Equiv.arrowCongr (Equiv.refl (Fin n))
    (show Bool ≃ ({-1,1} : Finset ℤ) from
      ⟨fun b => if b then ⟨1,by simp⟩ else ⟨-1,by simp⟩,
        fun z => decide (z.val = 1),by intro b; cases b <;> decide,
        by rintro ⟨z,hz⟩; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz with rfl|rfl <;> decide +revert⟩)

private def side (f : I → E → ℝ) (x : Fin n → E) (e : Fin n → Bool) :=
  ⨆ i, ∑ j, sg e j * f i (x j)

omit [MeasurableSpace E] in
private lemma side_eq (f : I → E → ℝ) (x : Fin n → E) :
    empiricalRademacherComplexity_without_abs n f x = (n:ℝ)⁻¹ * avg (side f x) := by
  have cast (e : Fin n → Bool) (j) : ((signsEquiv n e j).val : ℝ) = sg e j := by
    change ((if e j then (⟨1,_⟩ : ({-1,1} : Finset ℤ)) else ⟨-1,_⟩).val : ℝ) = _
    cases h : e j <;> simp [sg,h]
  rw [empiricalRademacherComplexity_without_abs, ← (signsEquiv n).sum_comp,
    ← Fintype.card_congr (signsEquiv n)]
  simp only [cast, ← Real.mul_iSup_of_nonneg (show 0 ≤ (n:ℝ)⁻¹ by positivity),
    ← Finset.mul_sum,avg,side]
  ring

omit [MeasurableSpace E] in
private lemma contract_side [Nonempty I] (hn : 0 < n) (b : ∀ i z, |f i z| ≤ F z)
    {L : ℝ} (hL : 0 ≤ L) (φ : ℝ → ℝ)
    (lip : ∀ u v, |φ u - φ v| ≤ L * |u-v|) (x : Fin n → E) :
    avg (side (fun i z => φ (f i z)) x) ≤ L * rad f x := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let g : Option I → E → ℝ := fun i => i.elim (fun _ => 0) f
  have mx j : F (x j) ≤ maximum F x :=
    (le_abs_self _).trans (le_ciSup (f := fun j => |F (x j)|) (Set.finite_range _).bddAbove j)
  have bound : ∀ i j, |g i (x j)| ≤ maximum F x := by
    rintro (_|i) j
    · simpa [g] using maximum_nn F x
    · exact (b i _).trans (mx j)
  have h := empiricalRademacherComplexity_without_abs_contraction n g (fun _ => φ) x
    hL (maximum_nn F x) bound (fun _ => lip)
  rw [side_eq,side_eq,mul_left_comm] at h
  have hn' : 0 < (n:ℝ)⁻¹ := by positivity
  have hs := (mul_le_mul_iff_right₀ hn').mp h
  have bounded (e : Fin n → Bool) : BddAbove
      (Set.range fun i => ∑ j, sg e j * φ (g i (x j))) := by
    refine ⟨∑ _ : Fin n, (L * maximum F x + |φ 0|),Set.forall_mem_range.mpr fun i =>
      (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))⟩
    rw [abs_mul,sg_abs,one_mul]
    have h₁ := lip (g i (x j)) 0
    rw [sub_zero] at h₁
    linarith [abs_sub_abs_le_abs_sub (φ (g i (x j))) (φ 0),
      mul_le_mul_of_nonneg_left (bound i j) hL]
  · refine le_trans (avg_mono (v := side (fun i z => φ (g i z)) x) fun e =>
      ciSup_le fun i => le_ciSup (bounded e) (some i)) (hs.trans
        (mul_le_mul_of_nonneg_left (avg_mono fun e => ?_) hL))
    refine ciSup_le fun i => ?_
    cases i with
    | none => simpa [g] using block_nn b (sg e) x
    | some i => exact (le_abs_self _).trans (le_block b (sg e) x i)

private def clipSq (M v : ℝ) := (min |v| M)^2

private lemma clip_lip {M : ℝ} (h : 0 ≤ M) (u v : ℝ) :
    |clipSq M u - clipSq M v| ≤ 2*M*|u-v| := by
  rw [clipSq,clipSq,sq_sub_sq,abs_mul]
  apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
  · rw [abs_of_nonneg (add_nonneg (le_min (abs_nonneg _) h) (le_min (abs_nonneg _) h))]
    linarith [min_le_right |u| M,min_le_right |v| M]
  · exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (abs_abs_sub_abs_le_abs_sub _ _) (by simp))

omit [MeasurableSpace E] in
private lemma contraction [Nonempty I] (hn : 0 < n) (b : ∀ i z, |f i z| ≤ F z)
    {M : ℝ} (hm : 0 ≤ M) (x : Fin n → E) :
    rad (fun i z => clipSq M (f i z)) x ≤ 4*M*rad f x := by
  let u : Option I → E → ℝ := fun i => i.elim (fun _ => 0) f
  have bu (i : Option I) z : |u i z| ≤ F z := by
    cases i with
    | none => simpa [u] using (abs_nonneg _).trans (b (Classical.arbitrary I) z)
    | some i => exact b i z
  let v i z := clipSq M (u i z)
  have bv (i) z : |v i z| ≤ M^2 := by
    unfold v
    rw [clipSq,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_min (abs_nonneg _) hm) (min_le_right _ _) _
  have cmp (e : Fin n → Bool) :
      block (fun i z => clipSq M (f i z)) (sg e) x ≤
        side v x e + side (fun i z => -v i z) x e := by
    have positive (g : Option I → E → ℝ) (hg : ∀ i z, |g i z| ≤ M^2)
        (h0 : ∀ z, g none z = 0) : 0 ≤ side g x e ∧
        ∀ i, (∑ j, sg e j * g i (x j)) ≤ side g x e := by
      have le (i) : (∑ j, sg e j * g i (x j)) ≤ side g x e :=
        le_ciSup (f := fun i => ∑ j, sg e j * g i (x j))
          ⟨_,Set.forall_mem_range.mpr fun i => (le_abs_self _).trans (le_block hg (sg e) x i)⟩ i
      exact ⟨by simpa [h0] using le none,le⟩
    have h0 (z) : v none z = 0 := by simp [v,u,clipSq,hm]
    obtain ⟨p,hp⟩ := positive v bv h0
    obtain ⟨q,hq⟩ := positive (fun i z => -v i z) (fun i z => by rw [abs_neg]; exact bv i z)
      (fun z => by simp [h0])
    refine ciSup_le fun i => ?_
    change |∑ j, sg e j * v (some i) (x j)| ≤ _
    specialize hq (some i)
    simp only [mul_neg,sum_neg_distrib] at hq
    exact abs_le.mpr ⟨by linarith,by linarith [hp (some i)]⟩
  have sub : rad u x ≤ rad f x := by
    refine avg_mono fun e => ciSup_le fun i => ?_
    cases i with
    | none => simpa [u] using block_nn b (sg e) x
    | some i => exact le_block b _ _ i
  have l := contract_side hn bu (by positivity : 0 ≤ 2*M) (clipSq M) (clip_lip hm) x
  have r := contract_side hn bu (by positivity : 0 ≤ 2*M) (fun v => -clipSq M v)
    (fun a b => by rw [neg_sub_neg,abs_sub_comm]; exact clip_lip hm _ _) x
  refine (avg_mono cmp).trans ?_
  rw [avg_add]
  exact (add_le_add l r).trans (by linarith [mul_le_mul_of_nonneg_left sub hm])

end Contraction

private def square (f : I → E → ℝ) (i : I) z := (f i z)^2

private lemma square_pm (pm : Pointwise f) : Pointwise (square f) := by
  obtain ⟨m,d,hd⟩ := pm
  refine ⟨fun i => (m i).pow_const 2,d,fun i => ?_⟩
  obtain ⟨s,h⟩ := hd i
  exact ⟨s,fun z => (h z).pow 2⟩

omit [MeasurableSpace E] in
private lemma square_bound (b : ∀ i z, |f i z| ≤ F z) :
    ∀ i z, |square f i z| ≤ F z ^ 2 := by
  intro i z
  rw [square,abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr ((b _ _).trans (le_abs_self _))

private def tail (F G : E → ℝ) (M : ℝ) z := if M < F z then G z else 0

private lemma small_tail {G : E → ℝ} (mF : Measurable F) (iG : Integrable G Q)
    {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ Integrable (tail F G M) Q ∧ (∫ z, tail F G M z ∂Q) < ε := by
  have aux (m : ℕ) : Integrable (tail F G m) Q := by
    have eq : tail F G m = {z | (m:ℝ) < F z}.indicator G := by
      funext z
      by_cases hz : (m:ℝ) < F z <;> simp [tail,hz]
    rw [eq]
    exact iG.indicator (measurableSet_lt measurable_const mF)
  have h : Tendsto (fun m : ℕ => ∫ z, tail F G m z ∂Q) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := Q)]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖G z‖)
      (fun m => (aux m).aestronglyMeasurable) iG.norm
      (fun m => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · unfold tail; split <;> simp
    · apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (F z)] with m hm
      simp [tail,not_lt.mpr hm]
  obtain ⟨m,hm,hε⟩ := ((eventually_gt_atTop 0).and (h.eventually_lt_const he)).exists
  exact ⟨m,Nat.cast_pos.mpr hm,aux m,hε⟩

private lemma tends_zero {u : ℕ → ℝ} (nn : ∀ n, 0 ≤ u n)
    (h : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, u n < ε) : Tendsto u atTop (𝓝 0) :=
  tendsto_order.mpr ⟨fun _ hl => Eventually.of_forall fun n => hl.trans_le (nn n),h⟩

private lemma root_limit (c : ℝ) :
    Tendsto (fun n : ℕ => c * Real.sqrt n / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => c / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have r := Real.sqrt_pos.mpr p
  field_simp
  rw [Real.sq_sqrt p.le]

section Squares
variable [IsProbabilityMeasure Q]

private lemma sum_int (iF : Integrable F Q) (n : ℕ) :
    Integrable (fun x : Fin n → E => ∑ j, F (x j)) (law Q n) ∧
    (∫ x, ∑ j, F (x j) ∂law Q n) = n * ∫ z, F z ∂Q := by
  have each (j : Fin n) : Integrable (fun x : Fin n → E => F (x j)) (law Q n) :=
    (measurePreserving_eval (fun _ => Q) j).integrable_comp_of_integrable iF
  refine ⟨integrable_finsetSum _ fun j _ => each j,?_⟩
  rw [integral_finsetSum _ fun j _ => each j]
  simp only [integral_comp_eval (μ := fun _ => Q) iF.aestronglyMeasurable,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

private lemma square_deviation (pm : Pointwise f) (mF : Measurable F)
    (iF : MemLp F 2 Q) (b : ∀ i z, |f i z| ≤ F z)
    (h : Tendsto (fun n : ℕ => complexity Q f n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => deviation Q (square f) n / n) atTop (𝓝 0) := by
  let : Nonempty I := ⟨pm.2.choose 0⟩
  have sq := square_bound b
  have int := iF.integrable_sq
  refine tends_zero (fun n => div_nonneg
    (integral_nonneg (block_nn (center_bound int sq) 1)) (by positivity)) fun ε he => ?_
  obtain ⟨M,hM,iT,small⟩ := small_tail mF int (show 0 < ε/4 by positivity)
  let T := tail F (fun z => F z^2) M
  have L := h.const_mul (4*M)
  rw [mul_zero] at L
  filter_upwards [eventually_gt_atTop 0,L.eventually_lt_const (show 0 < ε/4 by positivity)]
    with n hn low
  have pt (x : Fin n → E) : rad (square f) x ≤ 4*M * rad f x + ∑ j, T (x j) := by
    refine le_trans ?_ (add_le_add_left (contraction hn b hM.le x) _)
    unfold rad
    rw [← avg_const (n := n) (∑ j, T (x j)), ← avg_add]
    have bound (i) z : |clipSq M (f i z)| ≤ M^2 := by
      rw [clipSq,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_min (abs_nonneg _) hM.le) (min_le_right _ _) 2
    refine avg_mono fun e => ciSup_le fun i => ?_
    let v := fun j => sg e j * clipSq M (f i (x j))
    have tri (a d : ℝ) : |a| ≤ |d| + |a-d| := by
      linarith [abs_sub_abs_le_abs_sub a d,le_abs_self (|a|-|d|)]
    refine le_trans (tri _ (∑ j,v j)) (add_le_add (le_block bound _ _ _) ?_)
    rw [← Finset.sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    dsimp only [v,T,tail]
    rw [← mul_sub,abs_mul,sg_abs,one_mul,square,clipSq]
    split
    next hj =>
      have a := pow_le_pow_left₀ (le_min (abs_nonneg (f i (x j))) hM.le)
        (min_le_left |f i (x j)| M) 2
      rw [sq_abs] at a
      rw [abs_of_nonneg (sub_nonneg.mpr a)]
      exact (sub_le_self _ (sq_nonneg _)).trans
        (sq_le_sq.mpr ((b _ _).trans (le_abs_self _)))
    next hj => rw [min_eq_left ((b i _).trans (not_lt.mp hj)),sq_abs,sub_self,abs_zero]
  have hC := integral_mono (rad_int (square_pm pm) sq int)
    (((rad_int pm b (iF.integrable (by norm_num))).const_mul (4*M)).add (sum_int iT n).1) pt
  change complexity Q (square f) n ≤ ∫ x, 4*M*rad f x + ∑ j, T (x j) ∂law Q n at hC
  rw [integral_add ((rad_int pm b (iF.integrable (by norm_num))).const_mul _)
    (sum_int iT n).1,integral_const_mul,(sum_int iT n).2] at hC
  have hn' : 0 < (n:ℝ) := by positivity
  have hh := (div_lt_iff₀ hn').mp (show 4*M * complexity Q f n / n < ε/4 by
    rw [mul_div_assoc]; exact low)
  apply (div_lt_iff₀ hn').mpr
  unfold complexity at hh
  linarith only [symmetrize (n := n) (square_pm pm) sq int,hC,hh,
    mul_lt_mul_of_pos_left small hn']

private lemma deviation_tail (iid : IID P Q Z) (pm : Pointwise f)
    (b : ∀ i z, |f i z| ≤ F z) (iF : Integrable F Q) (A : Set Ω)
    (t : ℝ) (h : ∀ ω ∈ A, ∃ i, t ≤ |∑ j : Fin n, centered Q f i (Z j ω)|) :
    t * P.real A ≤ deviation Q f n := by
  let : IsProbabilityMeasure P := iid.probability
  let : Nonempty I := ⟨pm.2.choose 0⟩
  have cb := center_bound iF b
  have cp := center_pm pm iF b
  have ic := block_int cp cb (iF.add (integrable_const _)) (1 : Fin n → ℝ)
  have mp := iid_row iid n
  let X := fun ω => block (centered Q f) (1 : Fin n → ℝ) (row Z n ω)
  by_cases ht : 0 ≤ t
  · have sub : A ⊆ {ω | t ≤ X ω} := by
      intro ω hω
      obtain ⟨i,hi⟩ := h ω hω
      exact hi.trans (by simpa only [Pi.one_apply,one_mul] using le_block cb 1 (row Z n ω) i)
    refine (mul_le_mul_of_nonneg_left (measureReal_mono sub) ht).trans ?_
    rw [deviation,← expectation mp (block_meas cp cb 1)]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => block_nn cb 1 (row Z n ω))
      (mp.integrable_comp_of_integrable ic) _
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp ht).le measureReal_nonneg).trans
      (integral_nonneg (block_nn cb 1))

end Squares

private lemma tight_deviation (iid : IID P Q Z) (d : Donsker P Q Z f)
    (pm : Pointwise f) (mF : Measurable F) (iF : Integrable F Q) (b : ∀ i z, |f i z| ≤ F z) :
    Tendsto (fun n : ℕ => deviation Q f n / n) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  let : Nonempty I := ⟨pm.2.choose 0⟩
  let G z := F z + ∫ y, F y ∂Q
  have ig : Integrable G Q := iF.add (integrable_const _)
  have mg : Measurable G := mF.add_const _
  have bg := center_bound iF b
  have pg := center_pm pm iF b
  have g0 (z) : 0 ≤ G z := (abs_nonneg _).trans (bg (pm.2.choose 0) z)
  refine tends_zero (fun n => div_nonneg (integral_nonneg (block_nn bg 1)) (by positivity))
    fun ε he => ?_
  obtain ⟨M,hM,it,small⟩ := small_tail mg ig (show 0 < ε/3 by positivity)
  obtain ⟨C,hC,bad⟩ := d.tight (ε/3/M) (by positivity)
  filter_upwards [bad,(root_limit C).eventually_lt_const (show 0 < ε/3 by positivity),
    eventually_gt_atTop 0] with n hb h hn
  let X := block (n := n) (centered Q f) 1
  let μ := law Q n
  let A := {x | C * Real.sqrt n < X x}
  have mA : MeasurableSet A := measurableSet_lt measurable_const (block_meas pg bg _)
  have r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ)<n)
  have rare : μ.real A < ε/3/M := by
    rw [← prob_preimage (iid_row iid n) mA]
    refine (measureReal_mono ?_).trans_lt hb
    intro ω hω
    by_contra no
    apply not_le_of_gt (show C * Real.sqrt n < X (row Z n ω) from hω)
    refine ciSup_le fun i => ?_
    have hi : |process Q Z f n i ω| < C := lt_of_not_ge fun hi => no ⟨i,hi⟩
    simpa only [process,centered,row,Pi.one_apply,one_mul,abs_div,abs_of_pos r,
      div_le_iff₀ r] using hi.le
  let T := tail G G M
  have ht (z) : 0 ≤ T z := by unfold T tail; split; exact g0 _; exact le_rfl
  have point (x : Fin n → E) : X x ≤ C * Real.sqrt n +
      A.indicator (fun _ => (n:ℝ)*M) x + ∑ j, T (x j) := by
    by_cases ha : x ∈ A
    · rw [Set.indicator_of_mem ha]
      refine le_trans ?_ (add_le_add_left (le_add_of_nonneg_left (by positivity :
        0 ≤ C * Real.sqrt n)) _)
      have e : (n:ℝ)*M + ∑ j, T (x j) = ∑ j, (M + T (x j)) := by
        rw [sum_add_distrib]; simp
      rw [e]
      refine ciSup_le fun i => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [Pi.one_apply,one_mul]
      refine (bg i _).trans (show G _ ≤ _ from ?_)
      unfold T tail
      split
      · exact le_add_of_nonneg_left hM.le
      next h => simpa using not_lt.mp h
    · rw [Set.indicator_of_notMem ha,add_zero]
      exact (not_lt.mp ha).trans (le_add_of_nonneg_right (sum_nonneg fun j _ => ht _))
  have main := integral_mono (block_int pg bg ig _)
    (((integrable_const _).add ((integrable_const _).indicator mA)).add (sum_int it n).1) point
  change deviation Q f n ≤ ∫ x, C * Real.sqrt n +
    A.indicator (fun _ => (n:ℝ)*M) x + ∑ j, T (x j) ∂μ at main
  have ismall : Integrable (fun x => C * Real.sqrt n + A.indicator (fun _ => (n:ℝ)*M) x) μ :=
    (integrable_const _).add ((integrable_const _).indicator mA)
  rw [integral_add ismall (sum_int it n).1,
    integral_add (integrable_const _) ((integrable_const _).indicator mA),
    integral_const,probReal_univ,one_smul,integral_indicator_const _ mA,
    smul_eq_mul,(sum_int it n).2] at main
  have p : (0:ℝ) < n := Nat.cast_pos.mpr hn
  apply (div_lt_iff₀ p).mpr
  linarith only [main,(div_lt_iff₀ p).mp h,mul_lt_mul_of_pos_left small p,
    mul_lt_mul_of_pos_left ((lt_div_iff₀ hM).mp rare) p]

private lemma tight_complexity (iid : IID P Q Z) (d : Donsker P Q Z f)
    (pm : Pointwise f) (mF : Measurable F) (iF : Integrable F Q) (b : ∀ i z, |f i z| ≤ F z) :
    Tendsto (fun n : ℕ => complexity Q f n / n) atTop (𝓝 0) := by
  let : IsProbabilityMeasure Q := iid.obsProbability
  let : Nonempty I := ⟨pm.2.choose 0⟩
  have h := ((tight_deviation iid d pm mF iF b).const_mul 2).add
    (root_limit (∫ z, F z ∂Q))
  rw [mul_zero,zero_add] at h
  refine squeeze_zero (fun _ => div_nonneg (integral_nonneg (rad_nn b)) (by positivity))
    (fun n => ?_) h
  simpa only [add_div,mul_div_assoc] using
    div_le_div_of_nonneg_right (desymmetrize (n := n) pm b iF) (Nat.cast_nonneg n : (0:ℝ) ≤ n)

def empSquare (Z : ℕ → Ω → E) (f : I → E → ℝ) (n : ℕ) (i : I) (ω : Ω) :=
  (∑ j : Fin n, (f i (Z j ω))^2)/(n:ℝ)

/-- Uniform convergence for the squares of a square-integrably enveloped
Donsker class. Only tightness of the centered suprema is needed. -/
theorem squaresGC (f : I → E → ℝ) (F : E → ℝ) (iid : IID P Q Z) (d : Donsker P Q Z f)
    (pm : Pointwise f) (mF : Measurable F) (iF : MemLp F 2 Q) (b : ∀ i z, |f i z| ≤ F z)
    (δ : ℝ) (hd : 0 < δ) :
    Tendsto (fun n => P.real {ω | ∃ i, δ ≤ |empSquare Z f n i ω - ∫ z, (f i z)^2 ∂Q|})
      atTop (𝓝 0) := by
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  have h := square_deviation pm mF iF b (tight_complexity iid d pm mF
    (iF.integrable (by norm_num)) b)
  refine tends_zero (fun _ => measureReal_nonneg) fun ε he => ?_
  filter_upwards [h.eventually_lt_const (mul_pos hd he),eventually_gt_atTop 0] with n hn hp
  have p : (0:ℝ) < n := Nat.cast_pos.mpr hp
  have bd := (div_lt_iff₀ p).mp hn
  refine (mul_lt_mul_iff_right₀ (mul_pos hd p)).mp (lt_of_le_of_lt
    (deviation_tail (n := n) iid (square_pm pm) (square_bound b) iF.integrable_sq _ _ ?_)
    (by linarith only [bd]))
  rintro ω ⟨i,hi⟩
  refine ⟨i,?_⟩
  simp only [centered,square,Finset.sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  rw [empSquare,div_sub' p.ne',abs_div,abs_of_pos p,le_div_iff₀ p] at hi
  exact hi

/-! ## Uniform entropy

For differences, assign each endpoint to one center of the original
class. A separated set then injects into the pairs of centers. -/

def FiniteCovers (f : I → E → ℝ) (F : E → ℝ) (N : ℝ → ℕ) : Prop :=
  ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ (m : ℕ) (y : Fin m → E) (q : Fin m → ℝ≥0),
    ∃ s : Finset I, s.card ≤ N u ∧ ∀ i, ∃ j ∈ s,
      (∑ k, (q k:ℝ)*(f i (y k) - f j (y k))^2) ≤ u^2 * ∑ k, (q k:ℝ) * F (y k)^2

def distSq (Q : Measure E) (f : I → E → ℝ) (p : I × I) := ∫ z, (diff f p z)^2 ∂Q
def localPair (Q : Measure E) (f : I → E → ℝ) (δ : ℝ) :=
  {p : I × I // distSq Q f p < δ^2}

def entropyDensity (N : ℝ → ℕ) (u : ℝ) := Real.sqrt (1 + Real.log (N u))

private def cost (N : ℝ → ℕ) (r : ℝ) := 64 * ∫ t in Ioc 0 r, 2 * entropyDensity N t

variable {N : ℝ → ℕ}

private lemma cost_nn (N : ℝ → ℕ) (r : ℝ) : 0 ≤ cost N r :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

private lemma small_cost (hN : IntegrableOn (entropyDensity N) (Ioc 0 1))
    {ε : ℝ} (he : 0 < ε) : ∃ r ∈ Ioc (0:ℝ) 1, cost N r < ε := by
  let G := (Ioc (0:ℝ) 1).indicator (fun t => 2 * entropyDensity N t)
  have ig' : IntegrableOn (fun t => 2 * entropyDensity N t) (Ioc 0 1) := hN.const_mul 2
  have ig : Integrable G := ig'.integrable_indicator measurableSet_Ioc
  let r (k : ℕ) := 1/((k:ℝ)+1)
  have hr k : r k ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold r; positivity, (div_le_iff₀ (by positivity)).mpr (by simp)⟩
  have lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have eq (k) : cost N (r k) = 64 * ∫ t, (Ioc 0 (r k)).indicator G t := by
    rw [cost,integral_indicator measurableSet_Ioc]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      (Set.indicator_of_mem (Ioc_subset_Ioc_right (hr k).2 ht)
        (fun t => 2 * entropyDensity N t)).symm
  have h := tendsto_integral_of_dominated_convergence (fun t => ‖G t‖)
    (F := fun k => (Ioc 0 (r k)).indicator G) (f := fun _ => (0:ℝ))
    (fun _ => ig.aestronglyMeasurable.indicator measurableSet_Ioc) ig.norm
    (fun _ => ae_of_all _ fun _ => norm_indicator_le_norm_self _ _)
    (ae_of_all _ fun t => by
      apply tendsto_const_nhds.congr'
      by_cases ht : 0 < t
      · filter_upwards [lim.eventually_lt_const ht] with k hk
        simp [not_le.mpr hk]
      · exact Eventually.of_forall fun k => by simp [ht])
  have h' := h.const_mul 64
  rw [integral_zero,mul_zero] at h'
  obtain ⟨k,hk⟩ := (h'.eventually_lt_const he).exists
  exact ⟨r k,hr k,by rw [eq]; exact hk⟩

private lemma four_sq (a b c d : ℝ) :
    (a-b-(c-d))^2 ≤ 4*(a^2 + b^2 + c^2 + d^2) := by
  nlinarith only [sq_nonneg (a+b),sq_nonneg (c+d),sq_nonneg (a-b+(c-d))]

private lemma four_sum (a b c d : Fin n → ℝ) {B : ℝ}
    (ha : ∑ j, a j ^ 2 ≤ B) (hb : ∑ j, b j ^ 2 ≤ B)
    (hc : ∑ j, c j ^ 2 ≤ B) (hd : ∑ j, d j ^ 2 ≤ B) :
    ∑ j, (a j - b j - (c j - d j))^2 ≤ 16*B := by
  refine (sum_le_sum (fun j _ => four_sq (a j) (b j) (c j) (d j))).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  linarith

omit [MeasurableSpace E] in
private lemma cover_row (cov : FiniteCovers f F N) (x : Fin n → E)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ∃ s : Finset I, s.card ≤ N t ∧ ∀ i, ∃ j ∈ s,
      (∑ k, (f i (x k) - f j (x k))^2) ≤ t^2 * ∑ k, F (x k)^2 := by
  simpa only [NNReal.coe_one,one_mul] using cov t ht.1 ht.2 n x (fun _ => 1)

private def scaled (f : I → E → ℝ) (p : J → I × I) (x : Fin n → E) (L : ℝ)
    (a : J) (i : Fin n) := diff f (p a) (x i) / L

omit [MeasurableSpace E] in
private lemma pack_bound (cov : FiniteCovers f F N) (p : J → I × I) (x : Fin n → E)
    {L : ℝ} (hp : 0 < L) (hL : 16 * (∑ k, F (x k)^2) ≤ L^2)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    FiniteDudley.packing univ (scaled f p x L) t ≤ N t ^ 2 := by
  classical
  obtain ⟨S,card,h⟩ := cover_row cov x ht
  choose u hu near using h
  let c (a : J) := (u (p a).1,u (p a).2)
  apply csSup_le'
  rintro _ ⟨T,rfl,sep⟩
  refine le_trans (card_le_card_of_injOn (t := S ×ˢ S) c
    (fun a _ => mem_product.mpr ⟨hu _,hu _⟩) ?_) (by
      rw [card_product, sq]; exact Nat.mul_le_mul card card)
  intro a ha b hb eq
  by_contra ne
  apply (sep a ha b hb ne).not_ge
  have e1 : u (p a).1 = u (p b).1 := congrArg Prod.fst eq
  have e2 : u (p a).2 = u (p b).2 := congrArg Prod.snd eq
  have h₁ := near (p a).1
  have h₂ := near (p a).2
  rw [e1] at h₁
  rw [e2] at h₂
  simp only [FiniteDudley.distSq,scaled,diff,← sub_div,div_pow,← sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hL (sq_nonneg t))
  rw [mul_left_comm]
  refine le_trans (le_of_eq (sum_congr rfl ?_))
    (four_sum _ _ _ _ h₁ h₂ (near (p b).1) (near (p b).2))
  intro j _
  ring

private lemma height (m k : ℕ) (hk : k ≤ m^2) (hm : 0 < m) :
    Real.sqrt (Real.log k) ≤ 2 * Real.sqrt (1 + Real.log m) := by
  have one : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rcases eq_or_ne k 0 with rfl|he
  · simp
  have h := Real.log_le_log (show 0 < (k:ℝ) by positivity)
    (show (k:ℝ) ≤ (m:ℝ)^2 by exact_mod_cast hk)
  rw [Real.log_pow] at h
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have nn := Real.log_nonneg one
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.log m)]
  norm_num at h
  linarith

omit [MeasurableSpace E] in
private lemma conditional_bound [Nonempty I] (cov : FiniteCovers f F N)
    (hN : IntegrableOn (entropyDensity N) (Ioc 0 1))
    (p : J → I × I) (zero : ∃ j, (p j).1 = (p j).2)
    (x : Fin n → E) {L : ℝ} (hp : 0 < L) (hL : 16 * (∑ k, F (x k)^2) ≤ L^2)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1)
    (diam : ∀ a b, ∑ k, (diff f (p a) (x k) - diff f (p b) (x k))^2 ≤ (r*L)^2) :
    rad (fun a => diff f (p a)) x ≤ cost N r * L := by
  obtain ⟨a₀,h0⟩ := zero
  let : Nonempty J := ⟨a₀⟩
  let v := scaled f p x L
  let Y := Set.range fun ab : J × J => Real.sqrt (FiniteDudley.distSq univ v ab.1 ab.2)
  have ub : r ∈ upperBounds Y := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    refine Real.sqrt_le_iff.mpr ⟨hr.1.le,?_⟩
    simp only [v,FiniteDudley.distSq,scaled,← sub_div,div_pow,← sum_div]
    rw [div_le_iff₀ (by positivity),← mul_pow]
    exact diam _ _
  have lub := isLUB_csSup (show Y.Nonempty from Set.range_nonempty _) (show BddAbove Y from ⟨r,ub⟩)
  have h := FiniteDudley.dudleyUniform univ v ⟨a₀,fun i _ => by simp [v,scaled,diff,h0]⟩ _ lub
  have area : (∫⁻ t in Ioc 0 (sSup Y), ENNReal.ofReal
      (Real.sqrt (Real.log (FiniteDudley.packing univ v t)))) ≤
      ENNReal.ofReal (∫ t in Ioc 0 r, 2 * entropyDensity N t) := by
    have int : IntegrableOn (fun t => 2 * entropyDensity N t) (Ioc 0 r) :=
      (hN.mono_set (Ioc_subset_Ioc_right hr.2)).const_mul _
    rw [ofReal_integral_eq_lintegral_ofReal int
      (ae_of_all _ fun _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    refine (lintegral_mono_set (Ioc_subset_Ioc_right (lub.2 ub))).trans ?_
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
    have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hr.2⟩
    obtain ⟨s,c,hc⟩ := cover_row cov x ht'
    obtain ⟨i,hi,_⟩ := hc (Classical.arbitrary I)
    exact height _ _ (pack_bound cov p x hp hL ht') ((card_pos.mpr ⟨i,hi⟩).trans_le c)
  have le : Real.sqrt (1/2) ≤ 1 := Real.sqrt_le_iff.mpr (by norm_num)
  have bd := h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left le (show (0:ℝ) ≤ 64 by norm_num))) area)
  rw [mul_one,← ENNReal.ofReal_mul (by norm_num)] at bd
  have hh := (ENNReal.ofReal_le_ofReal_iff (cost_nn N r)).mp bd
  have eq (e : Fin n → Bool) (j : J) :
      |∑ k, (if e k then (1:ℝ) else -1) * v j k| =
      L⁻¹ * |∑ k, sg e k * diff f (p j) (x k)| := by
    simp only [v,scaled,sg,← mul_div_assoc,← sum_div,abs_div,abs_of_pos hp]
    rw [div_eq_inv_mul]
  simp only [eq, ← Real.mul_iSup_of_nonneg (inv_nonneg.mpr hp.le), ← Finset.mul_sum,
    mul_div_assoc] at hh
  rw [mul_comm]
  exact (inv_mul_le_iff₀ hp).mp hh

private def scale (F : E → ℝ) (x : Fin n → E) :=
  4 * (Real.sqrt n + (∑ j, F (x j)^2) / Real.sqrt n)

private def scaleMean (Q : Measure E) (F : E → ℝ) := 4 * (1 + ∫ z, F z^2 ∂Q)

omit [MeasurableSpace E] in
private lemma scale_bounds (hn : 0 < n) (F : E → ℝ) (x : Fin n → E) :
    0 < scale F x ∧ 16 * (∑ j, F (x j)^2) ≤ (scale F x)^2 := by
  have p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ)<n)
  have nn : 0 ≤ ∑ j, F (x j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold scale
  refine ⟨by positivity,?_⟩
  nlinarith only [nn, mul_div_cancel₀ (∑ j, F (x j)^2) p.ne',
    sq_nonneg (Real.sqrt n), sq_nonneg ((∑ j, F (x j)^2) / Real.sqrt n)]

private lemma scale_int [IsProbabilityMeasure Q] (iF : MemLp F 2 Q) (hn : 0 < n) :
    Integrable (scale F) (law Q n) ∧
    (∫ x, scale F x ∂law Q n) = scaleMean Q F * Real.sqrt n := by
  obtain ⟨i,h⟩ := sum_int iF.integrable_sq n
  refine ⟨((integrable_const _).add (i.div_const _)).const_mul _,?_⟩
  unfold scale scaleMean
  rw [integral_const_mul,integral_add (integrable_const _) (i.div_const _),integral_const,
    probReal_univ,one_smul,integral_div,h]
  have r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ)<n)
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

omit [MeasurableSpace E] in
private lemma diff_bound (b : ∀ i z, |f i z| ≤ F z) :
    ∀ p z, |diff f p z| ≤ 2 * F z := by
  intro p z
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (b _ _) (b _ _))

omit [MeasurableSpace E] in
private lemma diam_global (hn : 0 < n) (b : ∀ i z, |f i z| ≤ F z) (x : Fin n → E)
    (i j : I × I) :
    (∑ k, (diff f i (x k) - diff f j (x k))^2) ≤ (1 * scale F x)^2 := by
  have h (a) : (∑ k, (f a (x k))^2) ≤ ∑ k, F (x k)^2 :=
    sum_le_sum fun k _ => sq_le_sq.mpr ((b _ _).trans (le_abs_self _))
  rw [one_mul]
  exact (four_sum _ _ _ _ (h i.1) (h i.2) (h j.1) (h j.2)).trans (scale_bounds hn F x).2

private lemma global_complexity [Nonempty I] [IsProbabilityMeasure Q]
    (b : ∀ i z, |f i z| ≤ F z) (iF : MemLp F 2 Q)
    (cov : FiniteCovers f F N) (hN : IntegrableOn (entropyDensity N) (Ioc 0 1))
    (hn : 0 < n) :
    complexity Q (diff f) n ≤ cost N 1 * scaleMean Q F * Real.sqrt n := by
  have sc := scale_int iF hn
  rw [mul_assoc,← sc.2,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ (rad_nn (diff_bound b))) (sc.1.const_mul _)
    (ae_of_all _ fun x => ?_)
  let i := Classical.arbitrary I
  exact conditional_bound cov hN id ⟨(i,i),rfl⟩ _ (scale_bounds hn _ x).1
    (scale_bounds hn _ x).2 ⟨zero_lt_one,le_rfl⟩ (diam_global hn b x)

private lemma global_diff_pm [IsProbabilityMeasure Q] (b : ∀ i z, |f i z| ≤ F z)
    (m : ∀ i, Measurable (f i)) (iF : MemLp F 2 Q)
    (loc : ∀ δ > (0:ℝ), Pointwise (fun p : localPair Q f δ => diff f p.1)) :
    Pointwise (diff f) := by
  let V := ∫ z, (2*F z)^2 ∂Q
  have nn : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  let δ := Real.sqrt V + 1
  have all (p : I × I) : distSq Q f p < δ^2 := by
    have le : distSq Q f p ≤ V := integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((iF.const_mul 2).integrable_sq)
      (ae_of_all _ fun z => sq_le_sq.mpr ((diff_bound b p z).trans (le_abs_self _)))
    unfold δ
    nlinarith [Real.sq_sqrt nn,Real.sqrt_nonneg V]
  obtain ⟨_,d,h⟩ := loc δ (by unfold δ; positivity)
  exact ⟨fun p => (m _).sub (m _),fun k => (d k).val,fun p => h ⟨p,all p⟩⟩

private def errorSq (Q : Measure E) (f : I → E → ℝ) (x : Fin n → E) :=
  block (centered Q (square (diff f))) 1 x

private lemma diff_sq_int [IsProbabilityMeasure Q] (b : ∀ i z, |f i z| ≤ F z)
    (iF : MemLp F 2 Q) (pm : Pointwise (square (diff f))) :
    Integrable (errorSq Q f) (law Q n) := by
  have h := (iF.const_mul 2).integrable_sq
  have e := square_bound (diff_bound b)
  exact block_int (center_pm pm h e) (center_bound h e) (h.add (integrable_const _)) 1

private lemma uniform_error [IsProbabilityMeasure Q] (b : ∀ i z, |f i z| ≤ F z)
    (iF : MemLp F 2 Q) (p : I × I) (x : Fin n → E) :
    |(∑ j, diff f p (x j)^2) - n * distSq Q f p| ≤ errorSq Q f x := by
  have h := le_block (center_bound (Q := Q) (iF.const_mul 2).integrable_sq
    (square_bound (diff_bound b))) 1 x p
  simpa only [errorSq,centered,Pi.one_apply,one_mul,square,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,distSq] using h

private lemma diff_sq_limit [Nonempty I] [IsProbabilityMeasure Q] (b : ∀ i z, |f i z| ≤ F z)
    (mF : Measurable F) (iF : MemLp F 2 Q) (pm : Pointwise (diff f))
    (cov : FiniteCovers f F N) (hN : IntegrableOn (entropyDensity N) (Ioc 0 1)) :
    Tendsto (fun n : ℕ => (∫ x, errorSq Q f x ∂law Q n) / n) atTop (𝓝 0) := by
  apply square_deviation pm (mF.const_mul 2) (iF.const_mul 2) (diff_bound b)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (root_limit (cost N 1 * scaleMean Q F))
    (Eventually.of_forall fun n => div_nonneg (integral_nonneg (rad_nn (diff_bound b)))
      (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_le_div_of_nonneg_right (global_complexity b iF cov hN hn) (Nat.cast_nonneg _)

private lemma small_sample [IsProbabilityMeasure Q] {U V : E → ℝ} (iU : Integrable U Q)
    (iV : Integrable V Q) {a d : ℝ} (hU : (∫ x, U x ∂Q) < d/2)
    (hV : a * (∫ x, V x ∂Q) ≤ d/2) : ∃ x, U x + a * V x < d := by
  have i : Integrable (fun x => U x + a * V x) Q := iU.add (iV.const_mul _)
  obtain ⟨x,hx⟩ := exists_le_integral i
  rw [integral_add iU (iV.const_mul _),integral_const_mul] at hx
  exact ⟨x,hx.trans_lt ((add_lt_add_of_lt_of_le hU hV).trans_eq (add_halves d))⟩

/-- A sample whose total squared-distance error plus the squared cover
radius is small supplies a population net with the same centers. -/
private lemma population_net [IsProbabilityMeasure Q] (b : ∀ i z, |f i z| ≤ F z)
    (iF : MemLp F 2 Q) (pm : Pointwise (square (diff f))) (cov : FiniteCovers f F N)
    (lim : Tendsto (fun n : ℕ => (∫ x, errorSq Q f x ∂law Q n) / n) atTop (𝓝 0))
    (δ : ℝ) (hd : 0 < δ) : ∃ s : Finset I, ∀ i, ∃ j ∈ s, distSq Q f (i,j) < δ := by
  let V := ∫ z, F z^2 ∂Q
  have nn : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  let t := min 1 (δ/2/(V+1))
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨by unfold t; positivity, min_le_left _ _⟩
  have small : t^2 * V ≤ δ/2 := by
    have p := (le_div_iff₀ (show 0 < V+1 by positivity)).mp (min_le_right 1 (δ/2/(V+1)))
    change t * (V+1) ≤ δ/2 at p
    exact (mul_le_mul_of_nonneg_right (sq_le ht.1.le ht.2) nn).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.1.le).trans p)
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and (lim.eventually_lt_const (half_pos hd))).exists
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨int,eq⟩ := sum_int iF.integrable_sq n
  have ie := diff_sq_int (n := n) b iF pm
  have hU : (∫ x, errorSq Q f x ∂law Q n) < δ*n/2 := by
    rw [mul_div_right_comm]
    exact (div_lt_iff₀ hn').mp h
  have hV : t^2 * (∫ x, ∑ j, F (x j)^2 ∂law Q n) ≤ δ*n/2 := by
    rw [eq,mul_left_comm,mul_comm δ,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left small hn'.le
  obtain ⟨x,hx⟩ := small_sample ie int hU hV
  obtain ⟨s,_,near⟩ := cover_row cov x ht
  refine ⟨s, fun i => ?_⟩
  obtain ⟨j,hj,le⟩ := near i
  refine ⟨j,hj,(mul_lt_mul_iff_right₀ hn').mp ?_⟩
  have e := (abs_le.mp (uniform_error b iF (i,j) x)).1
  change (∑ k, diff f (i,j) (x k)^2) ≤ _ at le
  rw [mul_comm (n:ℝ) δ]
  have aux {u v w : ℝ} (h : -w ≤ u - v) : v ≤ w + u := by linarith
  exact ((aux e).trans (add_le_add_right le _)).trans_lt hx

private abbrev locals (Q : Measure E) (f : I → E → ℝ) (δ : ℝ) :=
  fun p : localPair Q f δ => diff f p.val

private lemma local_bound (Q : Measure E) (δ : ℝ) (b : ∀ i z, |f i z| ≤ F z) :
    ∀ p z, |locals Q f δ p z| ≤ 2*F z := fun p => diff_bound b p.val

private lemma local_radius [IsProbabilityMeasure Q] (b : ∀ i z, |f i z| ≤ F z)
    (iF : MemLp F 2 Q) (hn : 0 < n) {δ : ℝ} (hd : 0 < δ)
    (x : Fin n → E) (a c : localPair Q f δ) :
    ∑ j, (locals Q f δ a (x j) - locals Q f δ c (x j))^2 ≤
      (2 * (δ*Real.sqrt n + errorSq Q f x / (δ*Real.sqrt n)))^2 := by
  let R := δ * Real.sqrt n
  let D := errorSq Q f x
  have r : 0 < R := by unfold R; positivity
  have bd (p : localPair Q f δ) : (∑ k, locals Q f δ p (x k)^2) ≤ (R+D/R)^2 := by
    have hi := (abs_le.mp (uniform_error b iF p.val x)).2
    have hδ := mul_le_mul_of_nonneg_left p.property.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have nn : 0 ≤ D := (abs_nonneg _).trans (uniform_error b iF p.val x)
    have eq : R^2 = (n:ℝ)*δ^2 := by
      unfold R
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n),mul_comm]
    change (∑ k, diff f p.val (x k)^2) ≤ _
    change _ ≤ D at hi
    nlinarith only [hi,hδ,eq,nn,mul_div_cancel₀ D r.ne',sq_nonneg (D/R)]
  refine (sum_le_sum fun j _ => show (locals Q f δ a (x j) - locals Q f δ c (x j))^2 ≤
    2 * (locals Q f δ a (x j)^2 + locals Q f δ c (x j)^2) by
      nlinarith [sq_nonneg (locals Q f δ a (x j) + locals Q f δ c (x j))]).trans ?_
  rw [← mul_sum,sum_add_distrib]
  change _ ≤ (2*(R + D/R))^2
  linarith only [bd a,bd c]

private lemma local_complexity [Nonempty I] [IsProbabilityMeasure Q] (b : ∀ i z, |f i z| ≤ F z)
    (iF : MemLp F 2 Q) (pm : Pointwise (square (diff f)))
    (cov : FiniteCovers f F N) (hN : IntegrableOn (entropyDensity N) (Ioc 0 1))
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) {δ : ℝ} (hd : 0 < δ) (hn : 0 < n)
    (small : (∫ x, errorSq Q f x ∂law Q n) / n < δ^2) :
    complexity Q (locals Q f δ) n ≤
      (cost N r * scaleMean Q F + cost N 1 / r * (4*δ)) * Real.sqrt n := by
  let i := Classical.arbitrary I
  have ex : ∃ j : localPair Q f δ, j.val.1 = j.val.2 :=
    ⟨⟨(i,i),by simp [distSq,diff,sq_pos_of_pos hd]⟩,rfl⟩
  let : Nonempty (localPair Q f δ) := ⟨ex.choose⟩
  let A := cost N 1 / r
  let R := δ * Real.sqrt n
  have ap : 0 ≤ A := div_nonneg (cost_nn _ _) hr.1.le
  have rp : 0 < R := by unfold R; positivity
  have pt (x : Fin n → E) : rad (locals Q f δ) x ≤
      cost N r * scale F x + A * (2 * (R + errorSq Q f x / R)) := by
    obtain ⟨p,q⟩ := scale_bounds hn F x
    have nn := block_nn (center_bound (iF.const_mul 2).integrable_sq (square_bound (diff_bound b)))
      (1 : Fin n → ℝ) x
    change 0 ≤ errorSq Q f x at nn
    by_cases low : 2*(R + errorSq Q f x/R) ≤ r * scale F x
    · refine le_trans (conditional_bound cov hN Subtype.val ex x p q hr ?_)
        (le_add_of_nonneg_right (by positivity))
      intro a c
      exact (local_radius b iF hn hd x a c).trans (pow_le_pow_left₀ (by positivity) low 2)
    · refine le_trans (conditional_bound cov hN Subtype.val ex x p q
        ⟨zero_lt_one,le_rfl⟩ (fun a c => diam_global hn b x a.val c.val))
        (le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (cost_nn N r) p.le)))
      calc
        _ = A * (r * scale F x) := by rw [← mul_assoc,div_mul_cancel₀ _ hr.1.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (not_le.mp low).le ap
  have ie := diff_sq_int (n := n) b iF pm
  obtain ⟨isc,esc⟩ := scale_int iF hn
  have ir : Integrable (fun x => 2 * (R + errorSq Q f x / R)) (law Q n) :=
    ((integrable_const R).add (ie.div_const R)).const_mul 2
  have h := integral_mono_of_nonneg (ae_of_all _ (rad_nn (local_bound Q δ b)))
    ((isc.const_mul (cost N r)).add (ir.const_mul A)) (ae_of_all _ pt)
  change complexity Q (locals Q f δ) n ≤
      ∫ x, cost N r * scale F x + A * (2 * (R + errorSq Q f x / R)) ∂law Q n at h
  rw [integral_add (isc.const_mul _) (ir.const_mul _),integral_const_mul,esc,integral_const_mul,
    integral_const_mul,integral_add (integrable_const _) (ie.div_const R),integral_const,
    probReal_univ,one_smul,integral_div] at h
  have le : (∫ x, errorSq Q f x ∂law Q n)/R ≤ R := by
    rw [div_le_iff₀ rp,← sq]
    unfold R
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    exact ((div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp small).le
  apply h.trans
  rw [add_mul,mul_assoc, mul_assoc A, mul_assoc 4]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by change 2 * (R + _) ≤ 4*R; linarith) ap) _

private lemma entropy_equicont [Nonempty I] (iid : IID P Q Z) (m : ∀ i, MemLp (f i) 2 Q)
    (b : ∀ i z, |f i z| ≤ F z) (iF : MemLp F 2 Q) (pm : Pointwise (square (diff f)))
    (cov : FiniteCovers f F N) (hN : IntegrableOn (entropyDensity N) (Ioc 0 1))
    (loc : ∀ δ > (0:ℝ), Pointwise (locals Q f δ))
    (lim : Tendsto (fun n : ℕ => (∫ x, errorSq Q f x ∂law Q n) / n) atTop (𝓝 0)) :
    Equicont P Q Z f (fun i j => distSq Q f (i,j)) := by
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  intro ε he η hη
  let B := scaleMean Q F
  have bp : 0 < B := by
    unfold B scaleMean
    have nn : 0 ≤ ∫ z, F z ^ 2 ∂Q := integral_nonneg fun _ => sq_nonneg _
    positivity
  obtain ⟨r,hr,small⟩ := small_cost hN (show 0 < ε*η/4/B by positivity)
  let A := cost N 1 / r
  have ap : 0 ≤ A := div_nonneg (cost_nn _ _) hr.1.le
  let δ := ε*η/16/(A+1)
  have hd : 0 < δ := by unfold δ; positivity
  have aux : (A+1)*δ = ε*η/16 := mul_div_cancel₀ _ (by positivity)
  have low : 2*(cost N r*B + A*(4*δ)) < ε*η := by
    linarith only [hd,aux,(lt_div_iff₀ bp).mp small]
  refine ⟨δ^2,by positivity,?_⟩
  filter_upwards [lim.eventually_lt_const (sq_pos_of_pos hd),eventually_gt_atTop 0] with n h hn
  have pos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ)<n)
  have hF := (iF.const_mul 2).integrable (by norm_num)
  have bd := (symmetrize (n := n) (loc δ hd) (local_bound Q δ b) hF).trans
    (mul_le_mul_of_nonneg_left (local_complexity b iF pm cov hN hr hd hn h) (by norm_num))
  refine (mul_lt_mul_iff_right₀ (mul_pos he pos)).mp (lt_of_le_of_lt
    (deviation_tail (n := n) iid (loc δ hd) (local_bound Q δ b) hF _ _ ?_) ?_)
  · rintro ω ⟨i,j,hij,l⟩
    refine ⟨⟨(i,j),hij⟩,?_⟩
    rw [increment m,abs_div,abs_of_pos pos,le_div_iff₀ pos] at l
    exact l
  · unfold A B at low
    linarith only [bd,mul_lt_mul_of_pos_right low pos]

private lemma entropy_tight [Nonempty I] (iid : IID P Q Z) (m : ∀ i, MemLp (f i) 2 Q)
    (b : ∀ i z, |f i z| ≤ F z) (iF : MemLp F 2 Q) (pm : Pointwise (diff f))
    (cov : FiniteCovers f F N) (hN : IntegrableOn (entropyDensity N) (Ioc 0 1)) :
    Tight P Q Z f := by
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  intro η hη
  let i := Classical.arbitrary I
  let V := variance (f i) Q
  let B := 2 * (cost N 1 * scaleMean Q F)
  let C := 1 + Real.sqrt (V/(η/2)) + |B|/(η/2)
  have vn := variance_nonneg (f i) Q
  have pos := half_pos hη
  have cp : 0 < C := by unfold C; positivity
  have small : V/C^2 < η/2 := by
    have hs : Real.sqrt (V/(η/2)) < C := by
      unfold C
      linarith [div_nonneg (abs_nonneg B) pos.le]
    have hv : 0 ≤ V := vn
    rw [Real.sqrt_lt (div_nonneg hv pos.le) cp.le,div_lt_iff₀ pos] at hs
    rw [div_lt_iff₀ (sq_pos_of_pos cp)]
    rwa [mul_comm (η/2)]
  have low : B < C * (η/2) := by
    have h : |B|/(η/2) < C := by unfold C; linarith [Real.sqrt_nonneg (V/(η/2))]
    exact (le_abs_self _).trans_lt ((div_lt_iff₀ pos).mp h)
  refine ⟨C+C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  let X := process Q Z f n
  let A := {ω | C ≤ |X i ω|}
  let D := {ω | ∃ j, C ≤ |X j ω - X i ω|}
  have pa : P.real A < η/2 := (single_tail iid (m i) hn cp).trans_lt small
  have pd : P.real D < η/2 := by
    have rp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ)<n)
    have int := (iF.const_mul 2).integrable (by norm_num)
    have bound : deviation Q (diff f) n ≤ B * Real.sqrt n := by
      refine (symmetrize pm (diff_bound b) int).trans ?_
      rw [show B = 2 * (cost N 1 * scaleMean Q F) from rfl,mul_assoc]
      exact mul_le_mul_of_nonneg_left (global_complexity b iF cov hN hn) (by norm_num)
    refine (mul_lt_mul_iff_right₀ (mul_pos cp rp)).mp
      ((deviation_tail (n := n) iid pm (diff_bound b) int D _ ?_).trans_lt
        (bound.trans_lt (by linarith only [mul_lt_mul_of_pos_right low rp])))
    rintro ω ⟨j,hj⟩
    change C ≤ |process Q Z f n j ω - process Q Z f n i ω| at hj
    rw [increment m,abs_div,abs_of_pos rp,le_div_iff₀ rp] at hj
    exact ⟨(j,i),hj⟩
  refine ((measureReal_mono ?_).trans (measureReal_union_le A D)).trans_lt
    ((add_lt_add pa pd).trans_eq (add_halves η))
  rintro ω ⟨j,hj⟩
  change C + C ≤ |X j ω| at hj
  by_cases hh : C ≤ |X i ω|
  · exact Or.inl hh
  · refine Or.inr ⟨j,?_⟩
    linarith only [hj,hh,abs_sub_abs_le_abs_sub (X j ω) (X i ω),
      le_abs_self (|X j ω| - |X i ω|)]

/-- The uniform entropy theorem for finite weighted covers. The local
difference classes have a countable pointwise determining subclass. -/
theorem uniformEntropyRule (f : I → E → ℝ) (F : E → ℝ) (N : ℝ → ℕ) (iid : IID P Q Z)
    (mf : ∀ i, Measurable (f i)) (mF : Measurable F) (iF : MemLp F 2 Q)
    (b : ∀ i z, |f i z| ≤ F z) (cov : FiniteCovers f F N)
    (hN : IntegrableOn (entropyDensity N) (Ioc 0 1))
    (loc : ∀ δ > (0:ℝ), Pointwise (fun p : localPair Q f δ => diff f p.val))
    (pm : Pointwise (fun p z => (diff f p z)^2)) : Donsker P Q Z f := by
  classical
  let : IsProbabilityMeasure P := iid.probability
  let : IsProbabilityMeasure Q := iid.obsProbability
  let : Nonempty I := ⟨(pm.2.choose 0).1⟩
  have m (i : I) : MemLp (f i) 2 Q := iF.mono' (mf i).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact b i z)
  have pg := global_diff_pm b mf iF loc
  have lim := diff_sq_limit b mF iF pg cov hN
  have net := population_net b iF pm cov lim
  have tight := entropy_tight iid m b iF pg cov hN
  have equi := entropy_equicont iid m b iF pm cov hN loc lim
  refine ⟨m,?_,tight,equicont_of_paths iid m (path_cover iid net tight equi)⟩
  intro δ hd
  obtain ⟨s,h⟩ := net δ hd
  refine ⟨s.image f,fun i => ?_⟩
  obtain ⟨j,hj,hij⟩ := h i
  exact ⟨f j,mem_image_of_mem _ hj,m j,
    (variance_le_expectation_sq ((m i).sub (m j)).aestronglyMeasurable).trans_lt hij⟩

end DonskerEmpiricalProcess
