module

public import Mathlib

/-! # Representation on subspaces of real L∞

On a probability space, a linear functional preserving bounded almost sure
limits on a subspace closed under those limits is integration against an L¹ function.
The Krein–Šmulian argument checks closedness on balls in the graph in L² × ℝ.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RieszBounded

section Range

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A bound on a ball gives a bound on the support function of that ball. -/
private theorem ball_bound (l : X →L[ℝ] ℝ) {r a : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ‖x‖ ≤ r → l x ≤ a) : r * ‖l‖ ≤ a := by
  have ha : 0 ≤ a := by simpa using h 0 (by simpa)
  rw [← Real.norm_of_nonneg hr, ← norm_smul]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm ha
  intro x hx
  have hx' : ‖r • x‖ ≤ r := by rw [norm_smul, Real.norm_of_nonneg hr, hx, mul_one]
  have hp := h _ hx'
  have hn := h (-(r • x)) (by simpa using hx')
  simp only [map_neg, map_smul, smul_eq_mul] at hp hn
  change |r * l x| ≤ a
  exact abs_le.mpr ⟨by linarith only [hn], hp⟩

/-- Separation tests membership in the closure of the image of a ball. -/
private theorem approx (A : X →L[ℝ] Y) (y : Y)
    (bound : ∀ l : Y →L[ℝ] ℝ, l y ≤ ‖y‖ * ‖l.comp A‖) :
    ∃ x, ‖x‖ ≤ ‖y‖ ∧ ‖y - A x‖ ≤ 1 / 2 * ‖y‖ := by
  have hmem : y ∈ closure (A '' Metric.closedBall 0 ‖y‖) := by
    by_contra hy
    have hc := (convex_closedBall (0 : X) ‖y‖).linear_image A.toLinearMap
    obtain ⟨l, a, h, ha⟩ := geometric_hahn_banach_closed_point hc.closure isClosed_closure hy
    exact ha.not_ge ((bound l).trans (ball_bound _ (norm_nonneg y) fun x hx =>
      (h (A x) (subset_closure ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩)).le))
  by_cases h : y = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := Metric.mem_closure_iff.mp hmem (1/2 * ‖y‖) (by positivity)
  rw [dist_eq_norm] at hxy
  exact ⟨x, mem_closedBall_zero_iff.mp hx, hxy.le⟩

/-- Approximate the residuals with a summable sequence of corrections. -/
theorem exists_preimage_of_dual_bound [CompleteSpace X] (A : X →L[ℝ] Y) (y : Y)
    (bound : ∀ (x : X) (l : Y →L[ℝ] ℝ), l (y - A x) ≤ ‖y - A x‖ * ‖l.comp A‖) :
    ∃ x, A x = y := by
  choose u hu hv using fun x => approx A (y - A x) (bound x)
  let v : ℕ → X := Nat.rec 0 (fun _ x => x + u x)
  have step (n : ℕ) : v (n+1) = v n + u (v n) := rfl
  have err (n : ℕ) : ‖y - A (v n)‖ ≤ (1/2)^n * ‖y‖ := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      rw [step, map_add, ← sub_sub, pow_succ', mul_assoc]
      exact (hv _).trans (by gcongr)
  have summ : Summable (fun n => ‖u (v n)‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hu _).trans (err n))
      (summable_geometric_two.mul_right ‖y‖)
  obtain ⟨x, hx⟩ := summ.of_norm
  have sums (n : ℕ) : ∑ i ∈ Finset.range n, u (v i) = v n := by
    induction n with
    | zero => simp [v]
    | succ n ih => rw [Finset.sum_range_succ, ih, step]
  have lim : Tendsto v atTop (𝓝 x) := by simpa only [sums] using hx.tendsto_sum_nat
  have goal' : Tendsto (fun n => ‖y - A (v n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) err ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
      (by norm_num) (by norm_num)).mul_const ‖y‖
  have heq := tendsto_nhds_unique (tendsto_const_nhds.sub ((A.continuous.tendsto x).comp lim) :
    Tendsto (fun n => y - A (v n)) atTop (𝓝 (y - A x))).norm goal'
  exact ⟨x, (sub_eq_zero.mp (norm_eq_zero.mp heq)).symm⟩

/-- A closed image of each ball contains every point whose evaluations agree
with an element of the bidual of no larger norm. -/
theorem mem_image_ball (J : X →L[ℝ] Y) (closed : ∀ r : ℝ, 0 ≤ r →
    IsClosed (J '' Metric.closedBall 0 r)) (S : (X →L[ℝ] ℝ) →L[ℝ] ℝ)
    (y : Y) (eval : ∀ l : Y →L[ℝ] ℝ, S (l.comp J) = l y) : ∃ f, J f = y := by
  suffices y ∈ J '' Metric.closedBall 0 ‖S‖ from
    this.imp fun _ h => h.2
  by_contra hy
  have cv := (convex_closedBall (0:X) ‖S‖).linear_image J.toLinearMap
  obtain ⟨l,a,hl,hy'⟩ := geometric_hahn_banach_closed_point cv (closed _ (norm_nonneg S)) hy
  have bd : ‖S‖ * ‖l.comp J‖ ≤ a :=
    ball_bound _ (norm_nonneg S) fun u hu =>
      (hl (J u) ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩).le
  rw [← eval] at hy'
  exact hy'.not_ge ((le_abs_self _).trans ((S.le_opNorm _).trans bd))

theorem preimage_of_evaluation [CompleteSpace X] (A : X →L[ℝ] Y →L[ℝ] ℝ) (T : Y →L[ℝ] ℝ)
    (eval : ∀ S : (Y →L[ℝ] ℝ) →L[ℝ] ℝ, ∃ y, ‖y‖ ≤ ‖S.comp A‖ ∧ S T = T y ∧
      ∀ x, S (A x) = A x y) : ∃ x, A x = T := by
  apply exists_preimage_of_dual_bound
  intro x S
  obtain ⟨y, hy, ht, hp⟩ := eval S
  rw [map_sub, ht, hp]
  exact (le_abs_self _).trans (((T - A x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))

end Range

section Pairing

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a probability space the inclusion from a larger exponent to a smaller one
is a contraction. It keeps the same almost-everywhere equivalence class. -/
def inclusion (μ : Measure Ω) [IsProbabilityMeasure μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h : p ≤ q) : Lp ℝ q μ →L[ℝ] Lp ℝ p μ :=
  let I : Lp ℝ q μ →ₗ[ℝ] Lp ℝ p μ :=
    { toFun := fun f => ⟨f.val, Lp.antitone h f.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  I.mkContinuous 1 fun f => by
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_le_eLpNorm_of_exponent_le (f := ⇑f) h)

theorem inclusion_apply {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h : p ≤ q) (f : Lp ℝ q μ) (z : Ω) :
    inclusion μ h f z = f z := rfl

theorem inclusion_indicatorConstLp {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h : p ≤ q) {s : Set Ω}
    (hs : MeasurableSet s) (ht : μ s ≠ ∞) (c : ℝ) :
    inclusion μ h (indicatorConstLp q hs ht c) = indicatorConstLp p hs ht c := by
  apply Lp.ext
  exact (indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := ht) (c := c)).trans
    indicatorConstLp_coeFn.symm

def pairing (μ : Measure Ω) : Lp ℝ ∞ μ →L[ℝ] Lp ℝ 1 μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1

theorem pairing_apply {μ : Measure Ω} (f : Lp ℝ ∞ μ) (x : Lp ℝ 1 μ) :
    pairing μ f x = ∫ z, f z * x z ∂μ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral f x

/-- Restrict an L¹ functional to L². Testing its Riesz representative on
indicators bounds its essential supremum by the operator norm. -/
theorem l1Representation (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Lp ℝ 1 μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ ∞ μ, ‖g‖ ≤ ‖T‖ ∧ ∀ x : Lp ℝ 1 μ, T x = ∫ z, g z * x z ∂μ := by
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let i := inclusion μ h12
  let g := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (T.comp i)
  have hrep (x : Lp ℝ 2 μ) : T (i x) = ∫ z, g z * x z ∂μ := by
    have h : ⟪g,x⟫ = T (i x) := InnerProductSpace.toDual_symm_apply
    simpa only [L2.inner_def,Real.inner_apply] using h.symm
  have bound (s : Set Ω) (hs : MeasurableSet s) (ht : μ s < ∞) :
      |∫ z in s, g z ∂μ| ≤ μ.real s * ‖T‖ := by
    have hr : T (indicatorConstLp 1 hs ht.ne (1 : ℝ)) = ∫ z in s, g z ∂μ := by
      rw [← inclusion_indicatorConstLp h12 hs ht.ne, hrep, ← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := ht.ne)
        (c := (1 : ℝ))] with z hz
      by_cases t : z ∈ s <;> simp [hz,t]
    rw [← hr, ← Real.norm_eq_abs]
    apply (T.le_opNorm _).trans
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [mul_comm]
  have gi := (Lp.memLp g).integrable h12
  have hi : ⇑g ≤ᵐ[μ] fun _ => ‖T‖ := by
    refine ae_le_of_forall_setIntegral_le gi (integrable_const _) ?_
    intro s hs ht
    rw [setIntegral_const, smul_eq_mul]
    exact (abs_le.mp (bound s hs ht)).2
  have lo : (fun _ => -‖T‖) ≤ᵐ[μ] ⇑g := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) gi ?_
    intro s hs ht
    rw [setIntegral_const, smul_eq_mul, mul_neg]
    exact (abs_le.mp (bound s hs ht)).1
  have hb : ∀ᵐ z ∂μ, ‖g z‖ ≤ ‖T‖ := by
    filter_upwards [lo,hi] with z hz h'z
    exact (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨hz,h'z⟩)
  have hm : MemLp (⇑g) ∞ μ := MemLp.of_bound (Lp.aestronglyMeasurable g) _ hb
  let φ := hm.toLp (⇑g)
  have hp : ⇑φ =ᵐ[μ] ⇑g := hm.coeFn_toLp
  refine ⟨φ, ?_, ?_⟩
  · rw [Lp.norm_def, eLpNorm_congr_ae hp, eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound hb)).trans_eq (ENNReal.toReal_ofReal (norm_nonneg T))
  · have agree : ∀ x : Lp ℝ 1 μ, T x = pairing μ φ x := by
      refine Lp.induction (p := 1) (μ := μ) (by norm_num)
        (fun x => T x = pairing μ φ x) ?_ ?_ ?_
      · intro c s hs ht
        rw [Lp.simpleFunc.coe_indicatorConst, ← inclusion_indicatorConstLp h12 hs ht.ne, hrep, pairing_apply]
        apply integral_congr_ae
        filter_upwards [hp] with z hz
        rw [hz]
        rfl
      · intro f h hf hh _ hf' hh'
        rw [map_add,map_add,hf',hh']
      · exact isClosed_eq T.continuous (pairing μ φ).continuous
    intro x
    rw [agree, pairing_apply]

end Pairing

section Bounded
set_option maxHeartbeats 800000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (M : Submodule ℝ (Lp ℝ ∞ μ))

/-- The space contains bounded almost sure limits and the functional
preserves them. -/
def BoundedLimits (T : M →ₗ[ℝ] ℝ) : Prop :=
  ∀ (u : ℕ → M) (f : Lp ℝ ∞ μ) (r : ℝ), (∀ j, ‖u j‖ ≤ r) →
    (∀ᵐ z ∂μ, Tendsto (fun j => (u j).val z) atTop (𝓝 (f z))) →
    ∃ h : f ∈ M, Tendsto (fun j => T (u j)) atTop (𝓝 (T ⟨f,h⟩))

omit [IsProbabilityMeasure μ] in
theorem BoundedLimits.continuous {T : M →ₗ[ℝ] ℝ} (h : BoundedLimits M T) :
    Continuous T := by
  rw [continuous_iff_seqContinuous]
  intro u f hu
  obtain ⟨r,hr⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u hu)
  have ae : ∀ᵐ z ∂μ, ∀ n, ‖(u n).val z - f.val z‖ ≤ ‖u n - f‖ := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp ((u n).val - f.val)), Lp.coeFn_sub (u n).val f.val] with z hz he
    rw [he] at hz
    exact hz
  have lim : ∀ᵐ z ∂μ, Tendsto (fun n => (u n).val z) atTop (𝓝 (f.val z)) := by
    filter_upwards [ae] with z hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hz (tendsto_iff_norm_sub_tendsto_zero.mp hu)
  exact (h u f.val r (fun n => hr _ ⟨n,rfl⟩) lim).choose_spec

/-- Inclusion in L² lets us check closedness using sequences. -/
def intoTwo (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Lp ℝ ∞ μ →L[ℝ] Lp ℝ 2 μ :=
  inclusion μ le_top

theorem two_ae (f : Lp ℝ ∞ μ) : ⇑(intoTwo μ f) =ᵐ[μ] ⇑f :=
  EventuallyEq.rfl

/-- Bounded parts of the graph are closed in L² × ℝ. -/
theorem graph_closed (T : M →L[ℝ] ℝ) (h : BoundedLimits M T.toLinearMap)
    (r : ℝ) (hr : 0 ≤ r) :
    IsClosed ((((intoTwo μ).comp M.subtypeL).prod T) '' Metric.closedBall 0 r) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u y hu hy
  choose f hf he using hu
  have hnorm (j : ℕ) : ‖f j‖ ≤ r := mem_closedBall_zero_iff.mp (hf j)
  have conv : Tendsto (fun j => intoTwo μ (f j).val) atTop (𝓝 y.1) := by
    rw [← funext he] at hy
    exact (continuous_fst.tendsto y).comp hy
  obtain ⟨k, hk, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp conv).exists_seq_tendsto_ae
  have point : ∀ᵐ z ∂μ, Tendsto (fun j => (f (k j)).val z) atTop (𝓝 (y.1 z)) := by
    filter_upwards [hlim, ae_all_iff.mpr (fun n => two_ae (f n).val)] with z hz heq
    exact hz.congr (fun j => heq (k j))
  have bound : ∀ᵐ z ∂μ, ‖y.1 z‖ ≤ r := by
    filter_upwards [point, ae_all_iff.mpr (fun n => ae_le_lpNorm_exponent_top (Lp.memLp (f n).val))] with z hz hb
    exact le_of_tendsto hz.norm (Eventually.of_forall fun n => (hb (k n)).trans (hnorm _))
  have mem := MemLp.of_bound (p := ∞) (Lp.aestronglyMeasurable y.1) r bound
  let g := mem.toLp (⇑y.1)
  have hg : ⇑g =ᵐ[μ] ⇑y.1 := mem.coeFn_toLp
  obtain ⟨hgm, htg⟩ := h (f ∘ k) g r (fun i => hnorm _) (by
    filter_upwards [hg,point] with z heq hz
    rw [heq]
    exact hz)
  refine ⟨⟨g,hgm⟩, mem_closedBall_zero_iff.mpr ?_, Prod.ext ?_ ?_⟩
  · change ‖g‖ ≤ r
    rw [Lp.norm_def, eLpNorm_congr_ae hg, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound bound)).trans_eq (ENNReal.toReal_ofReal hr)
  · exact Lp.ext ((two_ae g).trans hg)
  · rw [← funext he] at hy
    exact tendsto_nhds_unique htg (((continuous_snd.tendsto y).comp hy).comp hk.tendsto_atTop)

/-- Every linear test on L² × ℝ acts on the graph by an L¹ pairing
and a multiple of the value of the functional. -/
private theorem graph_test (l : Lp ℝ 2 μ × ℝ →L[ℝ] ℝ) :
    ∃ (x : Lp ℝ 1 μ) (c : ℝ), ∀ (f : Lp ℝ ∞ μ) (t : ℝ),
      l (intoTwo μ f, t) = pairing μ f x + c * t := by
  let b := l.comp (ContinuousLinearMap.inl ℝ (Lp ℝ 2 μ) ℝ)
  let u := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm b
  let x := inclusion μ (show (1:ℝ≥0∞) ≤ 2 by norm_num) u
  refine ⟨x, l (0, 1), fun f t => ?_⟩
  have hu : pairing μ f x = b (intoTwo μ f) := by
    have h : ⟪u, intoTwo μ f⟫ = b (intoTwo μ f) := InnerProductSpace.toDual_symm_apply
    rw [pairing_apply, ← h, L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => (mul_comm (f z) (u z)).trans (Real.inner_apply _ _).symm
  rw [hu, show (intoTwo μ f,t) = (intoTwo μ f,0) + t • ((0,1) : Lp ℝ 2 μ × ℝ) by
    ext <;> simp, map_add, map_smul, smul_eq_mul, mul_comm t]
  rfl

/-- Restrict the integral pairing to the given test space. -/
def restrictPairing : Lp ℝ 1 μ →L[ℝ] M →L[ℝ] ℝ :=
  ((pairing μ).comp M.subtypeL).flip

/-- On both the pairings and T, a bidual point acts by evaluation at
a single member of M. Separation from the closed graph would contradict
the norm bound for the bidual point. -/
theorem bidual_evaluation (T : M →L[ℝ] ℝ) (h : BoundedLimits M T.toLinearMap)
    (S : (M →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ f : M, ‖f‖ ≤ ‖S.comp (restrictPairing M)‖ ∧ S T = T f ∧
      ∀ x, S (restrictPairing M x) = restrictPairing M x f := by
  let A := restrictPairing M
  obtain ⟨g, hg, hs⟩ := l1Representation μ (S.comp A)
  have pair (x : Lp ℝ 1 μ) : S (A x) = pairing μ g x := by
    rw [pairing_apply]
    exact hs x
  let J := ((intoTwo μ).comp M.subtypeL).prod T
  let y := (intoTwo μ g, S T)
  have eval (l : Lp ℝ 2 μ × ℝ →L[ℝ] ℝ) : S (l.comp J) = l y := by
    obtain ⟨x,c,he⟩ := graph_test l
    have eq : l.comp J = A x + c • T := by
      ext u
      exact he u.val (T u)
    rw [eq, map_add, map_smul, smul_eq_mul, pair]
    exact (he g (S T)).symm
  obtain ⟨f,hf⟩ := mem_image_ball J (graph_closed M T h) S y eval
  have heq : f.val = g :=
    Subtype.ext (congrArg (fun p => p.1.val) hf)
  refine ⟨f, ?_, (congrArg Prod.snd hf).symm, fun x => ?_⟩
  · change ‖f.val‖ ≤ _
    rwa [heq]
  · change S (A x) = pairing μ f.val x
    rw [heq, pair]

/-- On a subspace closed under bounded almost sure limits, every linear
functional preserving these limits is integration against an L¹ function. -/
theorem bounded_representation (T : M →ₗ[ℝ] ℝ) (h : BoundedLimits M T) :
    ∃ g : Lp ℝ 1 μ, ∀ f : M, T f = ∫ z, g z * f.val z ∂μ := by
  let L : M →L[ℝ] ℝ := ⟨T, h.continuous M⟩
  let A := restrictPairing M
  obtain ⟨g,hg⟩ := preimage_of_evaluation A L (bidual_evaluation M L h)
  refine ⟨g, fun f => ?_⟩
  change L f = _
  rw [← hg]
  change pairing μ f.val g = _
  rw [pairing_apply]
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

end Bounded
end RieszBounded
