import SomeBounds.Discrepancy.DonskerGlue
import SomeBounds.EmpiricalProcess.DonskerEmpiricalProcess

/-!
# From the centered Donsker metric to the population L² metric

An L² envelope bounds the means. Keep the mean as one additional
coordinate when taking the finite cover of the centered functions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped Classical ENNReal RealInnerProductSpace
open DonskerEmpiricalProcess (IID Donsker)
open MendelsonPartialColoring.Links
namespace SomeBounds.Discrepancy.DonskerColoring

variable {Ω E A : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} {Q : Measure E} {Z : ℕ → Ω → E} {f : A → E → ℝ} {F : E → ℝ}

/-- A measurable class with a pointwise, square-integrable envelope. -/
structure Envelope (Q : Measure E) (f : A → E → ℝ) (F : E → ℝ) : Prop where
  measurable : ∀ a, Measurable (f a)
  measurableF : Measurable F
  dominates : ∀ a z, |f a z| ≤ F z
  square : MemLp F 2 Q

def near (Q : Measure E) (f : A → E → ℝ) (δ : ℝ) (i j : A) :=
  (∫ z, (f i z - f j z)^2 ∂Q) ≤ δ^2

lemma near_self (Q : Measure E) (f : A → E → ℝ) (δ : ℝ) (i : A) : near Q f δ i i := by
  simp [near,sq_nonneg]

section
variable [IsProbabilityMeasure Q]

/- The centered-coordinate identities follow the construction in
DonskerEmpiricalProcess. The metric and the empirical process there are
defined on the original functions, before passing to equivalence classes. -/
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
  let G := {u : ↥S // MemLp u.val 2 Q}
  let g (u : G) := center u.property
  refine ⟨Set.range g, Set.finite_range _, ?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨u,hu,h2,hv⟩ := h i
  refine Set.mem_iUnion₂.mpr ⟨_, Set.mem_range_self (f := g) ⟨⟨u,hu⟩,h2⟩, ?_⟩
  change dist (center (d.memLp i)) (center h2) < ε
  rw [← distance (d.memLp i) h2] at hv
  nlinarith

private lemma internal_net {α : Type*} [PseudoMetricSpace α] (v : A → α)
    (h : TotallyBounded (Set.range v)) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset A, ∀ i, ∃ j ∈ S, dist (v i) (v j) < ε := by
  classical
  obtain ⟨t,ht,fin,cov⟩ := Metric.finite_approx_of_totallyBounded h ε he
  let : Fintype t := fin.fintype
  choose a ha using fun y : t => show ∃ i, v i = y.val from ht y.property
  refine ⟨Finset.univ.image a, fun i => ?_⟩
  obtain ⟨y,hy,near⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_range_self i))
  exact ⟨a ⟨y,hy⟩, mem_image_of_mem _ (mem_univ _), by rw [ha]; exact near⟩

theorem population_cover (d : Donsker P Q Z f) (env : Envelope Q f F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : Finset A, ∀ i, ∃ j ∈ J, near Q f δ i j := by
  let m (i : A) := ∫ z, f i z ∂Q
  let B := ∫ z, F z ∂Q
  have bm (i) : |m i| ≤ B := by
    have h := norm_integral_le_integral_norm (μ := Q) (f i)
    simp only [Real.norm_eq_abs] at h
    exact h.trans (integral_mono (d.memLp i |>.integrable one_le_two).abs
      (env.square.integrable one_le_two) (env.dominates i))
  let t (i : A) := (center (d.memLp i),m i)
  have tb : TotallyBounded (Set.range t) := by
    have hc := (centers_bounded d).closure.isCompact_of_isClosed isClosed_closure
    apply (hc.prod (isCompact_Icc (a := -B) (b := B))).totallyBounded.subset
    rintro _ ⟨i,rfl⟩
    exact ⟨subset_closure (Set.mem_range_self i),abs_le.mp (bm i)⟩
  obtain ⟨J,hJ⟩ := internal_net t tb (half_pos hδ)
  refine ⟨J,fun i => ?_⟩
  obtain ⟨j,hj,h⟩ := hJ i
  refine ⟨j,hj,?_⟩
  rw [Prod.dist_eq] at h
  have hx : dist (center (d.memLp i)) (center (d.memLp j)) < δ/2 := (max_lt_iff.mp h).1
  have hy : dist (m i) (m j) < δ/2 := (max_lt_iff.mp h).2
  have hs := distance (d.memLp i) (d.memLp j)
  have hsub : MemLp (fun z => f i z - f j z) 2 Q := (d.memLp i).sub (d.memLp j)
  rw [variance_eq_sub hsub] at hs
  simp only [Pi.pow_apply,integral_sub ((d.memLp i).integrable one_le_two)
    ((d.memLp j).integrable one_le_two)] at hs
  rw [Real.dist_eq] at hy
  unfold near
  have h1 := pow_le_pow_left₀ dist_nonneg hx.le 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hy.le 2
  rw [sq_abs] at h2
  unfold m at h2
  nlinarith

end

end SomeBounds.Discrepancy.DonskerColoring
