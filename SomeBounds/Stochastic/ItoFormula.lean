import SomeBounds.Stochastic.ItoIntegral
import SomeBounds.Stochastic.JumpProcess

/-!
# Itô calculus and finite-activity jumps

Uniform left sums give a common proof for diffusion and jump-diffusion tests.
Conditional second moments follow from the vector isometry on predictable
rectangles. The exponential bound controls the fourth moment on each cell.
For the OU process, deterministic integration by parts supplies a continuous
version and characteristic functions give its exact law.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology ItoIntegral
open scoped NNReal ENNReal
noncomputable section
namespace ItoFormula
variable {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
  {T s t : ℝ≥0} {B : ℝ≥0 → Ω → ℝ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}

/-! ## Uniform grids and time integration -/

def mesh (T : ℝ≥0) (n : ℕ) := T / 2 ^ n
def node (T : ℝ≥0) (n i : ℕ) := (i : ℝ≥0) * mesh T n

@[simp] theorem node_zero (T : ℝ≥0) (n : ℕ) : node T n 0 = 0 := by simp [node]
@[simp] theorem node_end (T : ℝ≥0) (n : ℕ) : node T n (2^n) = T := by
  simp [node, mesh, mul_div_cancel₀]

theorem node_mono (T : ℝ≥0) (n : ℕ) : Monotone (node T n) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le

theorem node_step (T : ℝ≥0) (n i : ℕ) :
    (node T n (i+1) : ℝ) - node T n i = mesh T n := by
  simp [node, add_mul]

theorem mesh_limit (T : ℝ≥0) : Tendsto (fun n : ℕ => (mesh T n : ℝ)) atTop (𝓝 0) := by
  simpa [mesh] using tendsto_const_nhds (x := (T : ℝ)) |>.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))

theorem node_le (n : ℕ) {i : ℕ} (hi : i ≤ 2^n) : node T n i ≤ T :=
  (node_mono T n hi).trans_eq (node_end T n)

theorem time_mass (T : ℝ≥0) : (dt T).real univ = T := by
  simp [dt, Measure.real, time_Ioc]

theorem time_real (T : ℝ≥0) (g : ℝ≥0 → ℝ) (hm : Measurable g) :
    (∫ u, g u ∂dt T) = ∫ x in (0 : ℝ)..T, g x.toNNReal := by
  have hp : Real.toNNReal ⁻¹' Ioc 0 T = Ioc (0 : ℝ) T := by
    ext x
    simp [Real.toNNReal_le_iff_le_coe, Real.lt_toNNReal_iff_coe_lt]
  rw [intervalIntegral.integral_of_le T.coe_nonneg, dt, time,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr
      (show Ioc 0 T ⊆ Ioi (0 : ℝ≥0) from fun _ h => h.1),
    Measure.restrict_map (by fun_prop) measurableSet_Ioc, hp]
  exact integral_map (by fun_prop) hm.aestronglyMeasurable

theorem split_time {g : ℝ≥0 → ℝ} (hg : Integrable g (dt T)) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ u, g u ∂dt t) - (∫ u, g u ∂dt s) = ∫ u in Ioc s t, g u ∂time := by
  have hi {a b : ℝ≥0} (hb : b ≤ T) : IntegrableOn g (Ioc a b) time :=
    hg.mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc zero_le hb))
  have hd : Disjoint (Ioc (0 : ℝ≥0) s) (Ioc s t) :=
    disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
  unfold dt
  rw [← Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ s from zero_le) hst, setIntegral_union hd measurableSet_Ioc
    (hi (hst.trans ht)) (hi ht), add_sub_cancel_left]

theorem grid_sum (n : ℕ) {g : ℝ≥0 → ℝ} (hg : Integrable g (dt T)) :
    (∑ i ∈ Finset.range (2^n), ∫ u in Ioc (node T n i) (node T n (i+1)), g u ∂time) =
    ∫ u, g u ∂dt T := by
  let G := fun t => ∫ u, g u ∂dt t
  calc
    _ = ∑ i ∈ Finset.range (2^n), (G (node T n (i+1)) - G (node T n i)) :=
      Finset.sum_congr rfl fun i hi => (split_time hg (node_mono T n (Nat.le_succ i))
        (node_le n (Finset.mem_range.mp hi))).symm
    _ = _ := by rw [Finset.sum_range_sub (f := fun i => G (node T n i))]; simp [G, dt]

theorem grid_cell (n : ℕ) (ht : t ∈ Ioc 0 T) :
    ∃ i < 2^n, t ∈ Ioc (node T n i) (node T n (i+1)) := by
  have aux (k : ℕ) (hk : t ≤ node T n k) :
      ∃ i < k, t ∈ Ioc (node T n i) (node T n (i+1)) := by
    induction k with
    | zero => exact (ht.1.not_ge (by simpa using hk)).elim
    | succ k ih =>
      rcases le_or_gt t (node T n k) with h|h
      · obtain ⟨i,hi,hm⟩ := ih h
        exact ⟨i, Nat.lt_succ_of_lt hi,hm⟩
      exact ⟨k,Nat.lt_succ_self k,h,hk⟩
  exact aux _ (by simpa using ht.2)

def index (T : ℝ≥0) (n : ℕ) (t : ℝ≥0) :=
  if h : t ∈ Ioc 0 T then (grid_cell n h).choose else 0

theorem index_cell (n : ℕ) (ht : t ∈ Ioc 0 T) :
    index T n t < 2^n ∧ t ∈ Ioc (node T n (index T n t)) (node T n (index T n t + 1)) := by
  rw [index, dite_eq_left ht]
  exact (grid_cell n ht).choose_spec

theorem index_eq (n : ℕ) {i : ℕ} (hi : i < 2^n)
    (ht : t ∈ Ioc (node T n i) (node T n (i+1))) : index T n t = i := by
  have H := (index_cell n (T := T) (t := t) ⟨zero_le.trans_lt ht.1,
    ht.2.trans (node_le n hi)⟩).2
  exact le_antisymm (le_of_not_gt fun h => H.1.not_ge (ht.2.trans (node_mono T n h)))
    (le_of_not_gt fun h => ht.1.not_ge (H.2.trans (node_mono T n h)))

theorem ends_limit (ht : t ∈ Ioc 0 T) :
    Tendsto (fun n => node T n (index T n t)) atTop (𝓝[≤] t) ∧
    Tendsto (fun n => node T n (index T n t + 1)) atTop (𝓝 t) := by
  have h (n) := (index_cell n ht).2
  have h' (n) : (node T n (index T n t) : ℝ) < (t : ℝ) := (h n).1
  have h'' (n) : (t : ℝ) ≤ node T n (index T n t + 1) := (h n).2
  constructor
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => (h n).1.le⟩
    apply NNReal.tendsto_coe.mp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := (t : ℝ))).sub (mesh_limit T))
      tendsto_const_nhds (fun n => ?_) (fun n => (h' n).le)
    linarith [h'' n, node_step T n (index T n t)]
  · apply NNReal.tendsto_coe.mp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (t : ℝ))).add (mesh_limit T)) h'' (fun n => ?_)
    linarith [h' n, node_step T n (index T n t)]

def sample (T : ℝ≥0) (n : ℕ) (a : ℕ → ℝ) (u : ℝ≥0) :=
  ∑ i ∈ Finset.range (2^n),
    (Ioc (node T n i) (node T n (i+1))).indicator (fun _ => a i) u

theorem sample_eq (n : ℕ) (a : ℕ → ℝ) (ht : t ∈ Ioc 0 T) :
    sample T n a t = a (index T n t) := by
  obtain ⟨hi,hc⟩ := index_cell n ht
  rw [sample, Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hi), indicator_of_mem hc]
  exact fun j hj h => indicator_of_notMem (fun hm => h (index_eq n (Finset.mem_range.mp hj) hm).symm) _

theorem sample_meas (T : ℝ≥0) (n : ℕ) (a : ℕ → ℝ) : Measurable (sample T n a) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioc

theorem sample_limit (a : ℕ → ℕ → ℝ) {A g : ℝ≥0 → ℝ}
    (hg : Integrable g (dt T)) {C : ℝ} (_hC : 0 ≤ C)
    (hb : ∀ n i, i < 2^n → ‖a n i‖ ≤ C)
    (hl : ∀ u ∈ Ioc 0 T, Tendsto (fun n => a n (index T n u)) atTop (𝓝 (A u))) :
    Tendsto (fun n => ∑ i ∈ Finset.range (2^n), a n i *
      ∫ u in Ioc (node T n i) (node T n (i+1)), g u ∂time)
      atTop (𝓝 (∫ u, A u * g u ∂dt T)) := by
  let f n u := sample T n (a n) u * g u
  have hm (n) : AEStronglyMeasurable (f n) (dt T) :=
    (sample_meas T n _).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hdom (n) : ∀ᵐ u ∂dt T, ‖f n u‖ ≤ C * ‖g u‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    unfold f; rw [norm_mul, sample_eq _ _ hu]
    exact mul_le_mul_of_nonneg_right (hb _ _ (index_cell n hu).1) (norm_nonneg _)
  have hi := hg.norm.const_mul C
  have hlim : ∀ᵐ u ∂dt T, Tendsto (fun n => f n u) atTop (𝓝 (A u * g u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact ((hl u hu).mul tendsto_const_nhds).congr' (Eventually.of_forall fun n => by
      simp only [f, sample_eq _ _ hu])
  refine (tendsto_integral_of_dominated_convergence _ hm hi hdom hlim).congr'
    (Eventually.of_forall fun n => ?_)
  have hfi : Integrable (f n) (dt T) := hi.mono' (hm n) (hdom n)
  rw [← grid_sum n hfi]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  have hit := Finset.mem_range.mp hi'
  have ht : u ∈ Ioc 0 T := ⟨zero_le.trans_lt hu.1, hu.2.trans (node_le n hit)⟩
  simp only [f, sample_eq n _ ht, index_eq n hit hu]

def sumLeft (T : ℝ≥0) (n : ℕ) (A Y : ℝ≥0 → ℝ) :=
  ∑ i ∈ Finset.range (2^n), A (node T n i) * (Y (node T n (i+1)) - Y (node T n i))

theorem sumLeft_limit {A g : ℝ≥0 → ℝ} (hg : Integrable g (dt T))
    (hc : ∀ t ∈ Ioc 0 T, ContinuousWithinAt A (Iic t) t)
    {C : ℝ} (hb : ∀ u ≤ T, ‖A u‖ ≤ C) :
    Tendsto (fun n => sumLeft T n A (fun t => ∫ u, g u ∂dt t))
      atTop (𝓝 (∫ u, A u * g u ∂dt T)) := by
  refine (sample_limit (fun n i => A (node T n i)) hg
    ((norm_nonneg _).trans (hb 0 zero_le)) (fun n i hi => hb _ (node_le n hi.le))
    (fun u hu => (hc u hu).tendsto.comp (ends_limit hu).1)).congr'
    (Eventually.of_forall fun n => Finset.sum_congr rfl fun i hi => ?_)
  rw [split_time hg (node_mono T n (Nat.le_succ i)) (node_le n (Finset.mem_range.mp hi))]

section
variable {H : ℝ≥0 → Ω → ℝ}

def steps (h : BoundedLeft F T H) (n : ℕ) : SimplePred F T :=
  SimplePred.sum (fun i => SimplePred.block F T (node T n i) (node T n (i+1))
    (H (min (node T n i) T))
    ((h.adapted _ (min_le_right _ _)).mono (F.mono (min_le_left _ _)) le_rfl)
    (by obtain ⟨C,hC⟩ := h.bound; exact ⟨C,hC _ (min_le_right _ _)⟩)
    (node_mono T n (Nat.le_succ i))) (2^n)

theorem steps_eval (h : BoundedLeft F T H) (n : ℕ) (ht : t ∈ Ioc 0 T) (ω : Ω) :
    (steps h n).val t ω = H (node T n (index T n t)) ω := by
  rw [steps, SimplePred.sum_val, ← sample_eq n (fun i => H (node T n i) ω) ht]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [SimplePred.block, min_eq_left (node_le n (Finset.mem_range.mp hi).le)]

theorem steps_int (h : BoundedLeft F T H) (n : ℕ) (ω : Ω) :
    elemItoInt B (steps h n) ω = sumLeft T n (fun u => H u ω) (fun u => B u ω) := by
  rw [steps, SimplePred.sum_int]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [elemItoInt, SimplePred.block, min_eq_left (node_le n hi'.le),
    min_eq_right (node_le n hi'), min_eq_right (node_le n hi'.le)]

variable [IsProbabilityMeasure P]

theorem steps_limit (h : IsAdaptedBrownian B F P) (hH : BoundedLeft F T H) :
    Tendsto (fun n => out h (steps hH n)) atTop (𝓝 (itoInt h T H)) := by
  obtain ⟨C,hC⟩ := hH.bound
  obtain ⟨x,hx,hs⟩ := bounded_approx_limit (P := P) (H := H) (steps hH) C
    (fun n t ht ω => by rw [steps_eval _ _ ht]; exact hC _ (node_le n (index_cell n ht).1.le) ω)
    (fun ω t ht => by
      simp_rw [fun n => steps_eval hH n ht ω]
      exact (hH.leftCont ω t ht).tendsto.comp (ends_limit ht).1)
  rw [tendsto_iff_dist_tendsto_zero] at hs ⊢
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have e : itoInt h T (steps hH n).val = out h (steps hH n) :=
    Lp.ext ((ito_simple h _).trans (out_ae h _).symm)
  rw [← e]
  exact (ito_dist h ((steps hH n).pred P) hH.pred (inp_rep P _) hx).symm

theorem riemann_ito (h : IsAdaptedBrownian B F P) (hH : BoundedLeft F T H) :
    TendstoInMeasure P (fun n ω => sumLeft T n (fun u => H u ω) (fun u => B u ω))
      atTop (itoInt h T H) :=
  TendstoInMeasure.congr_left (fun n => (out_ae h (steps hH n)).mono fun ω hw =>
    hw.trans (steps_int hH n ω)) (tendstoInMeasure_of_tendsto_Lp (steps_limit h hH))

end

/-! ## Exact law of deterministic Brownian sums -/

section
variable [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}

theorem gaussian_limit {U : ℕ → Ω → ℝ} {V : ℕ → ℝ≥0}
    (hu : ∀ n, HasLaw (U n) (gaussianReal μ (V n)) P)
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 (Y ω)))
    (hv : Tendsto (fun n => (V n : ℝ)) atTop (𝓝 (v : ℝ))) :
    HasLaw Y (gaussianReal μ v) P := by
  have hm := (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hu n).aemeasurable.aestronglyMeasurable) hy).aemeasurable
  refine ⟨hm, Measure.ext_of_charFun (funext fun r => ?_)⟩
  let f := fun x : ℝ => Complex.exp (r * (x : ℂ) * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have he {Z : Ω → ℝ} (hz : AEMeasurable Z P) :
      charFun (P.map Z) r = ∫ ω, f (Z ω) ∂P := by
    rw [charFun_apply_real]
    exact integral_map hz hf.aestronglyMeasurable
  have hlim : Tendsto (fun n => charFun (P.map (U n)) r) atTop (𝓝 (charFun (P.map Y) r)) := by
    simp_rw [he hm, fun n => he (hu n).aemeasurable]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hf.measurable.comp_aemeasurable (hu n).aemeasurable).aestronglyMeasurable)
      (integrable_const _)
    · exact fun n => ae_of_all _ fun ω => by simp [f, Complex.norm_exp]
    · exact hy.mono fun _ hw => hf.continuousAt.tendsto.comp hw
  simp_rw [fun n => (hu n).map_eq, charFun_gaussianReal] at hlim
  rw [charFun_gaussianReal]
  exact tendsto_nhds_unique hlim
    (Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.sub
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hv).mul
        tendsto_const_nhds).div_const _)))

omit [IsProbabilityMeasure P] in
theorem gaussian_grid (h : IsAdaptedBrownian B F P) (hx : Measurable[F 0] X)
    (hl : HasLaw X (gaussianReal μ v) P) (a : ℝ≥0 → ℝ) (n : ℕ) :
    HasLaw (fun ω => X ω + sumLeft T n a (fun t => B t ω))
      (gaussianReal μ (v + ∑ i ∈ Finset.range (2^n),
        NNReal.mk (a (node T n i) ^ 2) (sq_nonneg _) * mesh T n)) P := by
  let Z (k : ℕ) (ω : Ω) := X ω + ∑ i ∈ Finset.range k, a (node T n i) *
    (B (node T n (i+1)) ω - B (node T n i) ω)
  let V (k : ℕ) := v + ∑ i ∈ Finset.range k,
    NNReal.mk (a (node T n i) ^ 2) (sq_nonneg _) * mesh T n
  suffices ∀ k, Measurable[F (node T n k)] (Z k) ∧ HasLaw (Z k) (gaussianReal μ (V k)) P from
    (this (2^n)).2
  intro k
  induction k with
  | zero => rw [node_zero]; simpa [Z,V] using And.intro hx hl
  | succ k ih =>
    let s := node T n k
    let t := node T n (k+1)
    have hst : s ≤ t := node_mono T _ (Nat.le_succ _)
    have ht : Measurable[F t] (B t - B s) := (h.adapted t).sub
      ((h.adapted s).mono (F.mono hst) le_rfl)
    have hz : Z (k+1) = Z k + (fun ω => a s * (B t - B s) ω) := by
      funext ω; simp only [Z,Finset.sum_range_succ, Pi.add_apply, Pi.sub_apply, add_assoc,s,t]
    rw [hz]
    have hi : IndepFun (Z k) (B t - B s) P :=
      indep_of_indep_of_le_left (h.future s t hst) ih.1.comap_le
    have hi' : IndepFun (Z k) (fun ω => a s * (B t - B s) ω) P :=
      hi.comp measurable_id (measurable_const.mul measurable_id)
    have hd : HasLaw (B t - B s) (gaussianReal 0 (mesh T n)) P := by
      have e : t - s = mesh T n := NNReal.eq (by rw [NNReal.coe_sub hst]; exact node_step T n k)
      rw [← e]
      exact h.vec.law 0 hst
    have hm : Measurable[F t] (Z k + fun ω => a s * (B t - B s) ω) :=
      (ih.1.mono (F.mono hst) le_rfl).add (measurable_const.mul ht)
    refine ⟨hm, (hm.mono (F.le _) le_rfl).aemeasurable, ?_⟩
    rw [gaussianReal_add_gaussianReal_of_indepFun hi' ih.2 (gaussianReal_const_mul hd (a s))]
    simp [V, Finset.sum_range_succ, s, add_assoc]

set_option maxHeartbeats 600000 in
theorem gaussian_path (h : IsAdaptedBrownian B F P) (hx : Measurable[F 0] X)
    (hl : HasLaw X (gaussianReal μ v) P) {a : ℝ≥0 → ℝ} (ha : Continuous a)
    {w : ℝ≥0} (hw : (∫ u, a u ^ 2 ∂dt T) = (w : ℝ))
    {k : ℕ → ℕ} (hk : StrictMono k)
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => X ω + sumLeft T (k n) a (fun t => B t ω)) atTop (𝓝 (Y ω))) :
    HasLaw Y (gaussianReal μ (v + w)) P := by
  apply gaussian_limit (fun n => gaussian_grid (T := T) h hx hl a (k n)) hy
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun u => ‖a u ^ 2‖) (Icc 0 T) from (ha.pow 2).norm.continuousOn)
  have hb (u : ℝ≥0) (hu : u ≤ T) : ‖a u ^ 2‖ ≤ C := hC ⟨u, ⟨zero_le,hu⟩, rfl⟩
  have lim := sample_limit (A := fun u => a u ^ 2) (fun n i => a (node T n i) ^ 2)
    (integrable_const (μ := dt T) (1 : ℝ)) ((norm_nonneg _).trans (hb 0 zero_le))
    (fun n i hi => hb _ (node_le n hi.le))
    (fun u hu => (ha.continuousAt.tendsto.comp ((ends_limit hu).1.mono_right nhdsWithin_le_nhds)).pow 2)
  simp only [mul_one, hw] at lim
  rw [NNReal.coe_add]
  refine ((tendsto_const_nhds.add lim).comp hk.tendsto_atTop).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [setIntegral_const, Measure.real, time_Ioc, node_step, ENNReal.toReal_ofReal
    (mesh T (k n)).coe_nonneg, smul_eq_mul, mul_one]
  rfl

/-- An integral of a deterministic continuous coefficient is exactly Gaussian. -/
theorem ito_gaussian (h : IsAdaptedBrownian B F P) {a : ℝ≥0 → ℝ} (ha : Continuous a)
    (T : ℝ≥0) :
    HasLaw (⇑(itoInt h T (fun u _ => a u)))
      (gaussianReal 0 (∫ u, a u ^ 2 ∂dt T).toNNReal) P := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun u => ‖a u‖) (Icc 0 T) from ha.norm.continuousOn)
  have hh : BoundedLeft F T (fun u _ => a u) :=
    ⟨fun _ _ => measurable_const,fun _ _ _ => ha.continuousWithinAt,
      C,fun u hu _ => hC ⟨u,⟨zero_le,hu⟩,rfl⟩⟩
  obtain ⟨k,hk,hl⟩ := (riemann_ito h hh).exists_seq_tendsto_ae
  have h0 : HasLaw (fun _ : Ω => (0 : ℝ)) (gaussianReal 0 0) P :=
    ⟨aemeasurable_const, by simp [gaussianReal_zero_var, Measure.map_const]⟩
  have hw := Real.coe_toNNReal (∫ u, a u ^ 2 ∂dt T) (integral_nonneg (fun _ => sq_nonneg _))
  have he := gaussian_path h measurable_const h0 ha hw.symm hk
    (Y := ⇑(itoInt h T (fun u _ => a u))) (by simpa only [zero_add] using hl)
  simpa only [zero_add] using he

end
section

/-! ## Ornstein–Uhlenbeck process

Use the integration by parts version to have one continuous representative at all times.
A separate fixed-time equality identifies this with the Itô integral in L².
-/

def primitive (κ : ℝ) (b : ℝ≥0 → ℝ) (t : ℝ) :=
  ∫ u in (0 : ℝ)..t, κ * Real.exp (κ * u) * b u.toNNReal

def ouPath (κ σ x : ℝ) (b : ℝ≥0 → ℝ) (t : ℝ) :=
  σ * b t.toNNReal + Real.exp (-κ * t) * (x - σ * (b 0 + primitive κ b t))

def ouProcess (B : ℝ≥0 → Ω → ℝ) (κ σ : ℝ) (X : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ouPath κ σ (X ω) (fun u => B u ω) t

theorem prim_deriv (κ : ℝ) {b : ℝ≥0 → ℝ} (hb : Continuous b) (t : ℝ) :
    HasDerivAt (primitive κ b) (κ * Real.exp (κ * t) * b t.toNNReal) t := by
  have hc : Continuous (fun u : ℝ => κ * Real.exp (κ * u) * b u.toNNReal) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem ou_cont (κ σ x : ℝ) {b : ℝ≥0 → ℝ} (hb : Continuous b) :
    Continuous (ouPath κ σ x b) := by
  have hp : Continuous (primitive κ b) := continuous_iff_continuousAt.mpr fun u =>
    (prim_deriv κ hb u).continuousAt
  unfold ouPath
  fun_prop

theorem ou_sde (h : IsAdaptedBrownian B F P) (κ σ : ℝ) (X : Ω → ℝ) (t : ℝ≥0) :
    (fun ω => ouProcess B κ σ X t ω - X ω) =ᵐ[P]
      fun ω => -κ * (∫ u, ouProcess B κ σ X u ω ∂dt t) + σ * (B t ω - B 0 ω) := by
  filter_upwards [h.cont] with ω hb
  let b := fun u => B u ω
  let y := ouPath κ σ (X ω) b
  let z := fun u => Real.exp (-κ * u) * (X ω - σ * (b 0 + primitive κ b u))
  have hd (u : ℝ) : HasDerivAt z (-κ * y u) u := by
    have he : Real.exp (-κ * u) * Real.exp (κ * u) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hp := ((prim_deriv κ hb u).const_add (b 0)).const_mul σ
    have hx := (((hasDerivAt_id' u).const_mul (-κ)).exp).mul (hp.const_sub (X ω))
    convert hx using 1
    simp only [y, ouPath, b, mul_one]
    linear_combination σ * κ * B u.toNNReal ω * he
  have hc : Continuous y := ou_cont κ σ (X ω) hb
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := (t : ℝ)) (f' := fun u => -κ * y u)
    (fun u _ => hd u) (continuous_const.mul hc |>.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  have hi' : (∫ u, ouProcess B κ σ X u ω ∂dt t) = ∫ u in (0 : ℝ)..t, y u := by
    rw [time_real t (fun u => ouProcess B κ σ X u ω) (hc.comp NNReal.continuous_coe).measurable]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    change y (u.toNNReal : ℝ) = y u
    rw [Real.coe_toNNReal _ hu.1]
  rw [hi', hi]
  simp only [ouProcess, ouPath, z, b, primitive, Real.toNNReal_coe, mul_zero,
    Real.exp_zero, intervalIntegral.integral_same]
  ring

theorem cont_int {g : ℝ≥0 → ℝ} (hg : Continuous g) (T : ℝ≥0) : Integrable g (dt T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun u => ‖g u‖) (Icc 0 T) from hg.norm.continuousOn)
  apply (integrable_const C).mono' hg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hC ⟨u,⟨hu.1.le,hu.2⟩,rfl⟩

theorem time_ftc {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (T : ℝ≥0) :
    (∫ u, g u ∂dt T) = f T - f 0 := by
  rw [time_real T (fun u => g u) (hg.comp NNReal.continuous_coe).measurable,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (hg.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le T.coe_nonneg] at hu
  simp only [Real.coe_toNNReal _ hu.1]

theorem exp_grid_limit (κ : ℝ) {b : ℝ≥0 → ℝ} (hb : Continuous b) (T : ℝ≥0) :
    Tendsto (fun n => sumLeft T n (fun t => Real.exp (κ * t)) b)
      atTop (𝓝 (Real.exp (κ * T) * b T - b 0 - primitive κ b T)) := by
  let g := fun t : ℝ≥0 => κ * Real.exp (κ * t)
  have hg : Continuous g := by unfold g; fun_prop
  have hG (t : ℝ≥0) : (∫ u, g u ∂dt t) = Real.exp (κ * t) - 1 := by
    have he (x : ℝ) : HasDerivAt (fun z => Real.exp (κ*z)) (κ * Real.exp (κ*x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul κ).exp
    simpa [g] using time_ftc he (by fun_prop) t
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun u => ‖b u‖) (Icc 0 T) from hb.norm.continuousOn)
  have hb' (u) (hu : u ≤ T) : ‖b u‖ ≤ C := hC ⟨u,⟨zero_le,hu⟩,rfl⟩
  have lim := sample_limit (A := b) (fun n i => b (node T n (i+1))) (cont_int hg T)
    ((norm_nonneg _).trans (hb' 0 zero_le)) (fun n i hi => hb' _ (node_le n hi))
    (fun _ hu => hb.continuousAt.tendsto.comp (ends_limit hu).2)
  have he : (∫ u, b u * g u ∂dt T) = primitive κ b T := by
    rw [time_real T (fun u => b u * g u) (hb.mul hg).measurable]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le T.coe_nonneg] at hu
    simp only [g,Real.coe_toNNReal _ hu.1,mul_comm (b _)]
  rw [he] at lim
  refine (tendsto_const_nhds.sub lim).congr' (Eventually.of_forall fun n => ?_)
  let G := fun i => Real.exp (κ * node T n i) * b (node T n i)
  have tel : Real.exp (κ * T) * b T - b 0 =
      ∑ i ∈ Finset.range (2^n), (G (i+1) - G i) := by
    rw [Finset.sum_range_sub]
    simp [G]
  rw [tel, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← split_time (cont_int hg T) (node_mono T n (Nat.le_succ i))
    (node_le n (Finset.mem_range.mp hi)), hG, hG]
  unfold G
  ring

theorem ou_grid_limit (h : IsAdaptedBrownian B F P) (κ σ : ℝ) (X : Ω → ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Real.exp (-κ * t) * X ω +
      sumLeft t n (fun u => σ * Real.exp (-κ * t) * Real.exp (κ * u)) (fun u => B u ω))
      atTop (𝓝 (ouProcess B κ σ X t ω)) := by
  filter_upwards [h.cont] with ω hw
  have he : Real.exp (-κ * t) * Real.exp (κ * t) = 1 := by
    rw [← Real.exp_add,neg_mul, neg_add_cancel, Real.exp_zero]
  have lim := tendsto_const_nhds (x := Real.exp (-κ * t) * X ω) |>.add
    ((exp_grid_limit κ hw t).const_mul (σ * Real.exp (-κ * t)))
  convert lim using 1
  · funext n
    simp only [sumLeft, Finset.mul_sum,mul_assoc]
  · congr 1
    simp only [ouProcess, ouPath, Real.toNNReal_coe]
    linear_combination -σ * B t ω * he

variable [IsProbabilityMeasure P]

theorem ou_ito (h : IsAdaptedBrownian B F P) (κ σ : ℝ) (X : Ω → ℝ) (t : ℝ≥0) :
    ouProcess B κ σ X t =ᵐ[P] fun ω => Real.exp (-κ * t) *
      (X ω + σ * itoInt h t (fun u _ => Real.exp (κ * u)) ω) := by
  have hc : Continuous (fun u : ℝ≥0 => Real.exp (κ * u)) := by fun_prop
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun u : ℝ≥0 => ‖Real.exp (κ * u)‖) (Icc 0 t) from hc.norm.continuousOn)
  have hh : BoundedLeft F t (fun u _ => Real.exp (κ * u)) :=
    ⟨fun _ _ => measurable_const, fun _ _ _ => hc.continuousWithinAt,
      C, fun u hu _ => hC ⟨u,⟨zero_le,hu⟩,rfl⟩⟩
  obtain ⟨k,hk,ha⟩ := (riemann_ito h hh).exists_seq_tendsto_ae
  filter_upwards [ha, ou_grid_limit h κ σ X t] with ω hω hlim
  refine tendsto_nhds_unique_of_eventuallyEq (hlim.comp hk.tendsto_atTop)
    (((hω.const_mul σ).const_add (X ω)).const_mul _) (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, sumLeft, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def ouVar (κ σ : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  (σ^2 / (2*κ) * (1 - Real.exp (-2*κ*t))).toNNReal

theorem ou_variance {κ : ℝ} (hk : 0 < κ) (σ : ℝ) (t : ℝ≥0) :
    (∫ u, (σ * Real.exp (-κ*t) * Real.exp (κ*u))^2 ∂dt t) = (ouVar κ σ t : ℝ) := by
  let g := fun x : ℝ => (σ * Real.exp (-κ*t) * Real.exp (κ*x))^2
  let f := fun x : ℝ => g x / (2*κ)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have he := ((((hasDerivAt_id' x).const_mul κ).exp.const_mul
      (σ * Real.exp (-κ*t))).pow 2).div_const (2*κ)
    convert he using 1
    unfold g
    field_simp
    ring
  have hi := time_ftc hd (by unfold g; fun_prop) t
  have he : Real.exp (-κ*t) * Real.exp (κ*t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have he' : Real.exp (-2*κ*t) = Real.exp (-κ*t)^2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hv : f t - f 0 = σ^2 / (2*κ) * (1 - Real.exp (-2*κ*t)) := by
    rw [he']
    simp only [f, g, mul_zero, Real.exp_zero, mul_one, mul_assoc, he]
    ring
  rw [hv] at hi
  have hn : 0 ≤ σ^2 / (2*κ) * (1 - Real.exp (-2*κ*t)) :=
    hi ▸ integral_nonneg (f := fun u : ℝ≥0 => g u) (fun _ => sq_nonneg _)
  rw [ouVar, Real.coe_toNNReal _ hn]
  exact hi

/-- The initial law may be any Gaussian carried by the past. Future increments
are independent of the past by the adapted Brownian hypothesis. -/
theorem ou_gaussian (h : IsAdaptedBrownian B F P) {κ : ℝ} (hk : 0 < κ) (σ : ℝ)
    {X : Ω → ℝ} (hx : Measurable[F 0] X) {μ : ℝ} {v : ℝ≥0}
    (hl : HasLaw X (gaussianReal μ v) P) (t : ℝ≥0) :
    HasLaw (ouProcess B κ σ X t)
      (gaussianReal (Real.exp (-κ*t) * μ)
        (NNReal.mk (Real.exp (-κ*t)^2) (sq_nonneg _) * v + ouVar κ σ t)) P :=
  gaussian_path h (measurable_const.mul hx) (gaussianReal_const_mul hl _)
    (a := fun u => σ * Real.exp (-κ*t) * Real.exp (κ*u)) (by fun_prop)
    (ou_variance hk σ t) strictMono_id (ou_grid_limit h κ σ X t)

theorem ou_transition (h : IsAdaptedBrownian B F P) {κ : ℝ} (hk : 0 < κ)
    (σ x : ℝ) (t : ℝ≥0) :
    HasLaw (ouProcess B κ σ (fun _ => x) t)
      (gaussianReal (Real.exp (-κ*t) * x) (ouVar κ σ t)) P := by
  have hl : HasLaw (fun _ : Ω => x) (gaussianReal x 0) P :=
    ⟨aemeasurable_const, by simp [gaussianReal_zero_var, Measure.map_const]⟩
  simpa using ou_gaussian h hk σ measurable_const hl t

theorem ou_stationary (h : IsAdaptedBrownian B F P) {κ : ℝ} (hk : 0 < κ)
    (σ : ℝ) {X : Ω → ℝ} (hx : Measurable[F 0] X)
    (hl : HasLaw X (gaussianReal 0 (σ^2 / (2*κ)).toNNReal) P) (t : ℝ≥0) :
    HasLaw (ouProcess B κ σ X t) (gaussianReal 0 (σ^2 / (2*κ)).toNNReal) P := by
  have hn : 0 ≤ σ^2 / (2*κ) := by positivity
  have he : Real.exp (-2*κ*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hk.le) t.coe_nonneg)
  have he' : Real.exp (-2*κ*t) = Real.exp (-κ*t)^2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hv : NNReal.mk (Real.exp (-κ*t)^2) (sq_nonneg _) * (σ^2 / (2*κ)).toNNReal +
      ouVar κ σ t = (σ^2 / (2*κ)).toNNReal := by
    ext
    simp only [ouVar, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hn,
      Real.coe_toNNReal _ (mul_nonneg hn (sub_nonneg.mpr he))]
    rw [he']
    ring
  simpa only [mul_zero, hv] using ou_gaussian h hk σ hx hl t

end

/-! ## Changing horizons and integrating against an integral -/

section
variable {H G : ℝ≥0 → Ω → ℝ}

theorem bl_mul (hH : BoundedLeft F T H) (hG : BoundedLeft F T G) :
    BoundedLeft F T (fun u ω => H u ω * G u ω) := by
  obtain ⟨C,hC⟩ := hH.bound
  obtain ⟨D,hD⟩ := hG.bound
  refine ⟨fun u hu => (hH.adapted u hu).mul (hG.adapted u hu),
    fun ω u hu => (hH.leftCont ω u hu).mul (hG.leftCont ω u hu), C*D, fun u hu ω => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC u hu ω) (hD u hu ω) (norm_nonneg _) ((norm_nonneg _).trans (hC u hu ω))

theorem bl_sum {ι : Type*} (I : Finset ι) {U : ι → ℝ≥0 → Ω → ℝ}
    (hU : ∀ i ∈ I, BoundedLeft F T (U i)) :
    BoundedLeft F T (fun u ω => ∑ i ∈ I, U i u ω) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨fun _ _ => measurable_const,
      fun _ _ _ => continuousWithinAt_const, 0, by simp⟩
  | @insert i I hi ih =>
    have h := hU i (by simp)
    have h' := ih (fun j hj => hU j (by simp [hj]))
    obtain ⟨C,hC⟩ := h.bound
    obtain ⟨D,hD⟩ := h'.bound
    simp only [Finset.sum_insert hi]
    exact ⟨fun u hu => (h.adapted u hu).add (h'.adapted u hu),
      fun ω u hu => (h.leftCont ω u hu).add (h'.leftCont ω u hu), C+D,
      fun u hu ω => (norm_add_le _ _).trans (add_le_add (hC u hu ω) (hD u hu ω))⟩

theorem bl_short (hH : BoundedLeft F T H) (ht : t ≤ T) : BoundedLeft F t H :=
  ⟨fun u hu => hH.adapted u (hu.trans ht), fun ω u hu => hH.leftCont ω u ⟨hu.1,hu.2.trans ht⟩,
    by obtain ⟨C,hC⟩ := hH.bound; exact ⟨C,fun u hu => hC u (hu.trans ht)⟩⟩

def window (s t : ℝ≥0) (Z : Ω → ℝ) (H : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :=
  (Ioc s t).indicator (fun _ => Z ω * H u ω) u

theorem bl_window (hH : BoundedLeft F T H) (hst : s ≤ t) {Z : Ω → ℝ}
    (hz : Measurable[F s] Z) (hb : ∃ C, ∀ ω, ‖Z ω‖ ≤ C) : BoundedLeft F T (window s t Z H) := by
  let S := SimplePred.block F T s t Z hz hb hst
  have hs : BoundedLeft F T S.val := by
    refine ⟨?_,fun ω u hu => (S.local_const hu).2 ω,?_⟩
    · intro u hu
      rcases eq_or_ne u 0 with rfl|h
      · rw [show S.val 0 = fun _ => 0 by ext; simp [S,SimplePred.block]]
        exact measurable_const
      exact (S.local_const ⟨pos_of_ne_zero h,hu⟩).1
    · obtain ⟨C,hC⟩ := S.bound
      exact ⟨C,fun u _ => hC u⟩
  rw [show window s t Z H = (fun u ω => S.val u ω * H u ω) by
    ext u ω; by_cases hu : u ∈ Ioc s t <;> simp [window,S,SimplePred.block,hu]]
  exact bl_mul hs hH

variable [IsProbabilityMeasure P]

theorem ito_bounded_limit (h : IsAdaptedBrownian B F P) (hH : BoundedLeft F T H)
    {U : ℕ → ℝ≥0 → Ω → ℝ} (hu : ∀ n, BoundedLeft F T (U n))
    (C : ℝ) (hc : ∀ n, ∀ t ∈ Ioc 0 T, ∀ ω, ‖U n t ω‖ ≤ C)
    (hl : ∀ ω, ∀ t ∈ Ioc 0 T, Tendsto (fun n => U n t ω) atTop (𝓝 (H t ω))) :
    Tendsto (fun n => itoInt h T (U n)) atTop (𝓝 (itoInt h T H)) := by
  choose x hx using fun n => (hu n).pred (P := P)
  obtain ⟨z,hz,hs⟩ := bounded_path_limit (H := H) (fun n => (hx n).1) C
    (fun n => ae_of_all _ fun ω => (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hc n t ht ω)
    (ae_of_all _ fun ω => (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hl ω t ht)
  rw [tendsto_iff_dist_tendsto_zero] at hs ⊢
  exact hs.congr fun n => (ito_dist h (hu n).pred hH.pred (hx n).1 hz).symm

theorem ito_sum {ι : Type*} (I : Finset ι) (h : IsAdaptedBrownian B F P)
    {U : ι → ℝ≥0 → Ω → ℝ} (hU : ∀ i ∈ I, BoundedLeft F T (U i)) :
    itoInt h T (fun u ω => ∑ i ∈ I, U i u ω) = ∑ i ∈ I, itoInt h T (U i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have he := ito_linear h (bl_sum ∅ hU).pred (bl_sum ∅ hU).pred 1
    simp only [Finset.sum_empty, show (fun _ : ℝ≥0 => fun _ : Ω => (0 : ℝ)) = 0 from rfl,
      one_smul, add_zero] at he ⊢
    exact (add_left_cancel (show itoInt h T 0 + itoInt h T 0 = itoInt h T 0 + 0 by
      rw [add_zero]; exact he.symm))
  | @insert i I hi ih =>
    have hj := fun j (hj : j ∈ I) => hU j (by simp [hj])
    have he := ito_linear h (hU i (by simp)).pred (bl_sum I hj).pred 1
    simp only [one_smul, ih hj] at he
    simp only [Finset.sum_insert hi]
    exact he

theorem ito_horizon (h : IsAdaptedBrownian B F P) (hH : BoundedLeft F T H) (ht : t ≤ T) :
    itoInt h T (stop (fun _ => t) H) = itoInt h t H := by
  let S := steps hH
  have ha := ito_stop_tendsto h hH.pred (const_stopping F t) (steps_limit h hH)
  obtain ⟨C,hC⟩ := hH.bound
  let R : ℕ → SimplePred F t := fun n => { S n with
    step := fun s u hsu hu => (S n).step s u hsu (hu.trans ht) }
  obtain ⟨x,hx,hx'⟩ := bounded_approx_limit (P := P) (H := H) R C
    (fun n u hu ω => by
      change ‖(steps hH n).val u ω‖ ≤ C
      have hu' : u ∈ Ioc 0 T := ⟨hu.1,hu.2.trans ht⟩
      rw [steps_eval _ _ hu']
      exact hC _ (node_le n (index_cell n hu').1.le) ω)
    (fun ω u hu => by
      have hu' : u ∈ Ioc 0 T := ⟨hu.1,hu.2.trans ht⟩
      change Tendsto (fun n => (steps hH n).val u ω) _ _
      simp_rw [fun n => steps_eval hH n hu' ω]
      exact (hH.leftCont ω u hu').tendsto.comp (ends_limit hu').1)
  refine IntegralLimit.unique ⟨x,hx,R,hx',ha.congr fun n => ?_⟩ (ito_limit h (bl_short hH ht).pred)
  rw [ito_cap]
  apply Lp.ext
  refine (out_ae h _).trans (EventuallyEq.trans ?_ (out_ae h _).symm)
  exact ae_of_all _ fun ω => by simp [elemItoInt,SimplePred.cap,R,S,min_eq_right ht]

theorem ito_factor (h : IsAdaptedBrownian B F P) (hH : BoundedLeft F T H)
    (hG : BoundedLeft F T G) (Z : Ω → ℝ) (he : ∀ u ω, G u ω = Z ω * H u ω) :
    ⇑(itoInt h T G) =ᵐ[P] fun ω => Z ω * itoInt h T H ω := by
  obtain ⟨k,hk,ha⟩ := (riemann_ito h hH).exists_seq_tendsto_ae
  obtain ⟨l,hl,hb⟩ := ((tendstoInMeasure_of_tendsto_Lp
    ((steps_limit h hG).comp hk.tendsto_atTop))).exists_seq_tendsto_ae
  have hall := ae_all_iff.mpr fun n => out_ae h (steps hG n)
  filter_upwards [ha,hb,hall] with ω hw hv hw'
  exact tendsto_nhds_unique_of_eventuallyEq hv
    ((hw.comp hl.tendsto_atTop).const_mul (Z ω))
    (Eventually.of_forall fun n => by
      dsimp only [Function.comp_apply]
      rw [hw',steps_int]
      simp only [sumLeft, he, Finset.mul_sum, mul_assoc])

theorem ito_window (h : IsAdaptedBrownian B F P) (hH : BoundedLeft F T H)
    (hst : s ≤ t) (ht : t ≤ T) {Z : Ω → ℝ} (hz : Measurable[F s] Z)
    (hb : ∃ C, ∀ ω, ‖Z ω‖ ≤ C) :
    ⇑(itoInt h T (window s t Z H)) =ᵐ[P] fun ω => Z ω * (itoInt h t H ω - itoInt h s H ω) := by
  let G := window s t (fun _ => 1) H
  have hG : BoundedLeft F T G := bl_window hH hst measurable_const ⟨1,by simp⟩
  have e : G = (-1 : ℝ) • stop (fun _ => s) H + stop (fun _ => t) H := by
    ext u ω
    by_cases hu : 0 < u
    · rcases le_or_gt u s with hu'|hu'
      · simp [G,window,stop,alive,indicator,hu,hu',hu'.trans hst,hu'.not_gt]
      · simp [G,window,stop,alive,indicator,hu,hu',hu'.not_ge]
    · simp [G,window,stop,alive,indicator,hu,not_lt.mpr ((le_of_not_gt hu).trans (show (0 : ℝ≥0) ≤ s from zero_le))]
  have he : itoInt h T G = itoInt h t H - itoInt h s H := by
    rw [e,ito_linear h (hH.stop (const_stopping F s)).pred (hH.stop (const_stopping F t)).pred,
      ito_horizon h hH ht,ito_horizon h hH (hst.trans ht),neg_one_smul,sub_eq_neg_add]
  have hf := ito_factor h hG (bl_window hH hst hz hb) Z (by
    intro u ω; by_cases hu : u ∈ Ioc s t <;> simp [G,window,hu])
  rw [he] at hf
  exact hf.trans ((Lp.coeFn_sub _ _).mono fun _ hw => congrArg (Z _ * ·) hw)

end

section
variable {H G : ℝ≥0 → Ω → ℝ}

theorem bl_meas (hH : BoundedLeft F T H) (ω : Ω) :
    AEStronglyMeasurable (fun u => H u ω) (dt T) := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => ((steps hH n).meas ω).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  simp_rw [fun n => steps_eval hH n hu ω]
  exact (hH.leftCont ω u hu).tendsto.comp (ends_limit hu).1

theorem bl_integrable (hH : BoundedLeft F T H) (ω : Ω) :
    Integrable (fun u => H u ω) (dt T) := by
  obtain ⟨C,hC⟩ := hH.bound
  apply (integrable_const C).mono' (bl_meas hH ω)
  exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu => hC _ hu.2 ω

theorem bl_time (hH : BoundedLeft F T H) :
    Measurable[F T] (fun ω => ∫ u, H u ω ∂dt T) := by
  obtain ⟨C,hC⟩ := hH.bound
  let U := fun n ω => ∑ i ∈ Finset.range (2^n), H (node T n i) ω *
    ∫ _ in Ioc (node T n i) (node T n (i+1)), (1 : ℝ) ∂time
  let : MeasurableSpace Ω := F T
  apply measurable_of_tendsto_metrizable (f := U)
  · exact fun n => Finset.measurable_sum _ fun i hi =>
      ((hH.adapted _ (node_le n (Finset.mem_range.mp hi).le)).mono
        (F.mono (node_le n (Finset.mem_range.mp hi).le)) le_rfl).mul measurable_const
  · refine tendsto_pi_nhds.mpr fun ω => ?_
    simpa only [U,mul_one] using sample_limit (A := fun u => H u ω)
      (fun n i => H (node T n i) ω) (integrable_const (μ := dt T) (1 : ℝ))
      ((norm_nonneg _).trans (hC 0 zero_le ω)) (fun n i hi => hC _ (node_le n hi.le) ω)
      (fun u hu => (hH.leftCont ω u hu).tendsto.comp (ends_limit hu).1)

theorem time_bound (hH : BoundedLeft F T H) {C : ℝ} (hC : ∀ u ≤ T, ∀ ω, ‖H u ω‖ ≤ C)
    (hst : s ≤ t) (ht : t ≤ T) (ω : Ω) :
    ‖∫ u in Ioc s t, H u ω ∂time‖ ≤ C * (t - (s : ℝ)) := by
  have hi := (bl_integrable hH ω).mono_measure
    (Measure.restrict_mono_set time (Ioc_subset_Ioc zero_le ht : Ioc s t ⊆ Ioc 0 T))
  have hf : IsFiniteMeasure (time.restrict (Ioc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ,time_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.norm
    (integrable_const C) ((ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
      hC u (hu.2.trans ht) ω)).trans_eq ?_)
  rw [setIntegral_const, Measure.real, time_Ioc, ENNReal.toReal_ofReal
    (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)),smul_eq_mul,mul_comm]

theorem window_integral (_hst : s ≤ t) (ht : t ≤ T)
    (Z : Ω → ℝ) (H G : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (∫ u, window s t Z H u ω * window s t (fun _ => 1) G u ω ∂dt T) =
      Z ω * ∫ u in Ioc s t, H u ω * G u ω ∂time := by
  have he : (fun u => window s t Z H u ω * window s t (fun _ => 1) G u ω) =
      (Ioc s t).indicator (fun u => Z ω * (H u ω * G u ω)) := by
    ext u; by_cases hu : u ∈ Ioc s t <;> simp [window,hu,mul_assoc]
  rw [he,integral_indicator measurableSet_Ioc,dt,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr
      (Ioc_subset_Ioc zero_le ht),integral_const_mul]

end

section
variable [IsProbabilityMeasure P] {U V : Fin q → ℝ≥0 → Ω → ℝ}

def cov (U V : Fin q → ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :=
  ∑ r, U r u ω * V r u ω

theorem bl_cov (hu : ∀ r, BoundedLeft F T (U r)) (hv : ∀ r, BoundedLeft F T (V r)) :
    BoundedLeft F T (cov U V) := bl_sum _ (fun r _ => bl_mul (hu r) (hv r))

def gain (h : IsBrownianVec W F P) (U : Fin q → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  processVec h t U t ω

theorem gain_ae (h : IsBrownianVec W F P) (hu : ∀ r, BoundedLeft F T (U r)) (ht : t ≤ T) :
    gain h U t =ᵐ[P] ⇑(itoIntVec h t U) := by
  have hp := fun r => (bl_short (hu r) ht).pred (P := P)
  exact (processVec_eq h hp t).trans
    ((stopped_eq h hp (const_stopping F t)).mono fun _ hw => hw le_rfl)

theorem gain_meas (h : IsBrownianVec W F P) (hu : ∀ r, BoundedLeft F T (U r)) (ht : t ≤ T) :
    Measurable[F t] (gain h U t) :=
  ((vec_martingale h (fun r => (bl_short (hu r) ht).pred)).1 t).measurable

theorem vec_window (h : IsBrownianVec W F P) (hu : ∀ r, BoundedLeft F T (U r))
    (hst : s ≤ t) (ht : t ≤ T) {Z : Ω → ℝ} (hz : Measurable[F s] Z)
    (hb : ∃ C, ∀ ω, ‖Z ω‖ ≤ C) :
    ⇑(itoIntVec h T (fun r => window s t Z (U r))) =ᵐ[P]
      fun ω => Z ω * (gain h U t ω - gain h U s ω) := by
  filter_upwards [gain_ae h hu ht,gain_ae h hu (hst.trans ht),
    ae_all_iff.mpr fun r => ito_window (h.coord r) (hu r) hst ht hz hb,
    Lp.coeFn_fun_finsetSum Finset.univ (fun r => itoInt (h.coord r) T (window s t Z (U r))),
    Lp.coeFn_fun_finsetSum Finset.univ (fun r => itoInt (h.coord r) t (U r)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun r => itoInt (h.coord r) s (U r))]
      with ω he hf hi ha hc hd
  rw [he,hf,itoIntVec,itoIntVec,itoIntVec,ha,hc,hd,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hi i

theorem gain_stop (h : IsBrownianVec W F P) (hu : ∀ r, BoundedLeft F T (U r)) (t : ℝ≥0) :
    processVec h T U t =ᵐ[P] gain h U (min t T) := by
  refine (processVec_eq h (fun r => (hu r).pred) t).trans (EventuallyEq.trans ?_
    (gain_ae h hu (min_le_right t T)).symm)
  rcases le_total t T with ht|ht
  · rw [min_eq_left ht]
    unfold stopped itoIntVec
    rw [show (fun i => itoInt (h.coord i) T (stop (fun _ => t) (U i))) =
      (fun i => itoInt (h.coord i) t (U i)) from funext fun i => ito_horizon _ (hu i) ht]
  · rw [min_eq_right ht]
    exact (stopped_eq h (fun r => (hu r).pred) (const_stopping F t)).mono fun _ hw => hw ht

theorem gain_increment (h : IsBrownianVec W F P) (hu : ∀ r, BoundedLeft F T (U r))
    (hst : s ≤ t) (ht : t ≤ T) :
    ⇑(itoIntVec h T (fun r => window s t (fun _ => 1) (U r))) =ᵐ[P]
      fun ω => gain h U t ω - gain h U s ω := by
  simpa only [one_mul] using vec_window h hu hst ht (Z := fun _ => 1)
    measurable_const ⟨1,by simp⟩

theorem window_clock (hu : ∀ r, BoundedLeft F T (U r)) (hst : s ≤ t) (ht : t ≤ T) (ω : Ω) :
    clockVec T (fun r => window s t (fun _ => 1) (U r)) ω =
      ∫ u in Ioc s t, cov U U u ω ∂time := by
  unfold cov clockVec clock
  rw [integral_finsetSum _ (fun r _ => (bl_integrable (bl_mul (hu r) (hu r)) ω).mono_measure
    (Measure.restrict_mono_set time (Ioc_subset_Ioc zero_le ht)))]
  apply Finset.sum_congr rfl
  intro r _
  simpa only [one_mul, sq] using window_integral (T := T) hst ht (fun _ => 1) (U r) (U r) ω

end

/-! ## Fourth moments and conditional second moments -/

section
variable [IsProbabilityMeasure P] {U V : Fin q → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem fourth_bound {X : Ω → ℝ} (hx : Measurable X) {l : ℝ} (hl : 0 < l)
    (C : ℝ) (he : ∀ r : ℝ, Integrable (fun ω => Real.exp (r * X ω)) P ∧
      (∫ ω, Real.exp (r * X ω) ∂P) ≤ Real.exp (r^2 * (C*l) / 2)) :
    Integrable (fun ω => X ω ^ 4) P ∧
      (∫ ω, X ω^4 ∂P) ≤ (48 * Real.exp (C/2)) * l^2 := by
  let r := (Real.sqrt l)⁻¹
  have hr : r^2 * l = 1 := by
    unfold r; rw [inv_pow,Real.sq_sqrt hl.le,inv_mul_cancel₀ hl.ne']
  have hrr : r^4 * l^2 = 1 := by rw [show (4 : ℕ) = 2*2 by decide,pow_mul,← mul_pow,hr,one_pow]
  let D := fun ω => 24 * l^2 * (Real.exp (r * X ω) + Real.exp (-r * X ω))
  have hd : Integrable D P := ((he r).1.add (he (-r)).1).const_mul _
  have hle : ∀ᵐ ω ∂P, X ω^4 ≤ D ω := by
    refine ae_of_all _ fun ω => ?_
    have h := Real.pow_div_factorial_le_exp _ (abs_nonneg (r * X ω)) 4
    rw [Even.pow_abs (by use 2 : Even 4),mul_pow] at h
    rw [show (↑(Nat.factorial 4) : ℝ) = 24 by norm_num [Nat.factorial]] at h
    have h' : Real.exp |r * X ω| ≤ Real.exp (r * X ω) + Real.exp (-r * X ω) := by
      rw [neg_mul]
      rcases le_total 0 (r * X ω) with h0|h0
      · rw [abs_of_nonneg h0]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos h0]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    unfold D
    calc
      _ = 24 * l^2 * (r^4 * X ω^4 / 24) := by linear_combination -X ω^4 * hrr
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans h') (show 0 ≤ 24 * l^2 by positivity)
  have hi := hd.mono_nonneg (f := fun ω => X ω^4) (by fun_prop)
    (ae_of_all _ fun _ => by positivity) hle
  refine ⟨hi,(integral_mono_ae hi hd hle).trans ?_⟩
  unfold D
  rw [integral_const_mul,integral_add (he r).1 (he (-r)).1]
  refine (mul_le_mul_of_nonneg_left (add_le_add (he r).2 (he (-r)).2)
    (show 0 ≤ 24 * l^2 by positivity)).trans_eq ?_
  rw [neg_sq, show r^2 * (C*l) / 2 = C/2 by linear_combination C/2 * hr]
  ring

def diff (M : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) := M t ω - M s ω

theorem gain_fourth (h : IsBrownianVec W F P) (hu : ∀ r, BoundedLeft F T (U r)) :
    ∃ K : ℝ, ∀ s t, s < t → t ≤ T →
      Integrable (fun ω => (diff (gain h U) s t ω)^4) P ∧
      (∫ ω, (diff (gain h U) s t ω)^4 ∂P) ≤ K * (t - (s : ℝ))^2 := by
  have hc := bl_cov hu hu
  obtain ⟨C,hC⟩ := hc.bound
  refine ⟨48 * Real.exp (C/2), fun s t hst ht => fourth_bound
    (((gain_meas h hu ht).mono (F.le _) le_rfl).sub
      ((gain_meas h hu (hst.le.trans ht)).mono (F.le _) le_rfl))
    (sub_pos.mpr (show (s : ℝ) < t from hst)) C (fun r => ?_)⟩
  let Z := fun _ : Ω => (1 : ℝ)
  let V := fun i => window s t Z (U i)
  have hv : ∀ i, L2Pred F P T (V i) := fun i =>
    (bl_window (hu i) hst.le (Z := Z) measurable_const ⟨1, by simp [Z]⟩).pred
  have hb : ∀ᵐ ω ∂P, clockVec T V ω ≤ C * (t - (s : ℝ)) := by
    refine ae_of_all _ fun ω => ?_
    rw [show clockVec T V ω = _ from window_clock hu hst.le ht ω]
    exact (le_abs_self _).trans (time_bound hc hC hst.le ht ω)
  obtain ⟨hi,he⟩ := vec_mgf h hv hb r
  have eq : (fun ω => Real.exp (r * itoIntVec h T V ω)) =ᵐ[P]
      (fun ω => Real.exp (r * diff (gain h U) s t ω)) :=
    (gain_increment h hu hst.le ht).mono fun _ hw => congrArg (fun z => Real.exp (r*z)) hw
  exact ⟨hi.congr eq,(integral_congr_ae eq.symm).trans_le he⟩

def area (A : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) := ∫ u in Ioc s t, A u ω ∂time

theorem area_meas {A : ℝ≥0 → Ω → ℝ} (ha : BoundedLeft F T A) (hst : s ≤ t) (ht : t ≤ T) :
    Measurable[F t] (area A s t) := by
  rw [show area A s t = fun ω => (∫ u, A u ω ∂dt t) - ∫ u, A u ω ∂dt s from
    funext fun ω => (split_time (bl_integrable ha ω) hst ht).symm]
  exact (bl_time (bl_short ha ht)).sub
    ((bl_time (bl_short ha (hst.trans ht))).mono (F.mono hst) le_rfl)

theorem area_mem {A : ℝ≥0 → Ω → ℝ} (ha : BoundedLeft F T A) (hst : s ≤ t) (ht : t ≤ T) :
    MemLp (area A s t) 2 P := by
  obtain ⟨C,hC⟩ := ha.bound
  exact MemLp.of_bound ((area_meas ha hst ht).mono (F.le _) le_rfl).aestronglyMeasurable _
    (ae_of_all _ (time_bound ha hC hst ht))

def noise (M N A : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) :=
  diff M s t ω * diff N s t ω - area A s t ω

theorem gain_centered (h : IsBrownianVec W F P) (hu : ∀ r, BoundedLeft F T (U r))
    (hv : ∀ r, BoundedLeft F T (V r)) (hst : s ≤ t) (ht : t ≤ T) :
    P[noise (gain h U) (gain h V) (cov U V) s t | F s] =ᵐ[P] 0 := by
  have hm (U : Fin q → ℝ≥0 → Ω → ℝ) (hu : ∀ r, BoundedLeft F T (U r)) :
      MemLp (diff (gain h U) s t) 2 P :=
    (Lp.memLp _).ae_eq (gain_increment h hu hst ht)
  have hp := (hm U hu).integrable_mul (hm V hv)
  have hq := (area_mem (P := P) (bl_cov hu hv) hst ht).integrable (by norm_num)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s)
    (show Integrable (noise (gain h U) (gain h V) (cov U V) s t) P from hp.sub hq)
    (fun _ _ _ => (integrable_zero _ _ P).integrableOn) ?_
    aestronglyMeasurable_zero).symm
  intro E hE _
  let Z := E.indicator (fun _ => (1 : ℝ))
  have hz : Measurable[F s] Z := measurable_const.indicator hE
  have hb : ∃ C, ∀ ω, ‖Z ω‖ ≤ C := ⟨1,fun ω => by by_cases he : ω ∈ E <;> simp [Z,he]⟩
  have hi := vec_cross h
    (fun r => (bl_window (hu r) hst hz hb).pred)
    (fun r => (bl_window (hv r) hst (Z := fun _ => 1) measurable_const ⟨1,by simp⟩).pred)
  have hE' := F.le s E hE
  change (∫ _ in E, (0 : ℝ) ∂P) = ∫ ω in E,
    (diff (gain h U) s t ω * diff (gain h V) s t ω - area (cov U V) s t ω) ∂P
  rw [integral_zero,integral_sub (f := fun ω => diff (gain h U) s t ω * diff (gain h V) s t ω) hp.integrableOn hq.integrableOn,eq_comm,sub_eq_zero,
    ← integral_indicator hE',← integral_indicator hE']
  refine Eq.trans ?_ (hi.trans ?_)
  · apply integral_congr_ae
    filter_upwards [vec_window h hu hst ht hz hb,gain_increment h hv hst ht] with ω he hf
    rw [he,hf]
    by_cases hw : ω ∈ E <;> simp [Z,hw,diff]
  · let D := fun r => fun u ω => U r u ω * V r u ω
    have ha (r) := bl_mul (hu r) (hv r)
    have hd (r) : Integrable (E.indicator (area (D r) s t)) P :=
      ((area_mem (P := P) (ha r) hst ht).integrable (by norm_num)).indicator hE'
    simp_rw [fun r ω => window_integral (T := T) hst ht Z (U r) (V r) ω]
    have eq (r) (ω) : Z ω * (∫ u in Ioc s t, U r u ω * V r u ω ∂time) =
        E.indicator (area (D r) s t) ω := by
      by_cases he : ω ∈ E <;> simp [Z,D,area,he]
    simp_rw [eq]
    rw [← integral_finsetSum _ (fun r _ => hd r)]
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    by_cases he : ω ∈ E
    · simp only [indicator_of_mem he,area,cov,D]
      exact (integral_finsetSum _ fun r _ => (bl_integrable (ha r) ω).mono_measure
        (Measure.restrict_mono_set time (Ioc_subset_Ioc zero_le ht))).symm
    · simp [he]

end

/-! ## Weighted quadratic and cross variation -/

/-- Convergence in the norm of L², with the given representatives. -/
def Converges₂ (P : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) :=
  ∃ u : ℕ → Lp ℝ 2 P, ∃ x : Lp ℝ 2 P, (∀ n, ⇑(u n) =ᵐ[P] f n) ∧
    (⇑x =ᵐ[P] g) ∧ Tendsto u atTop (𝓝 x)

theorem Converges₂.add {f g : ℕ → Ω → ℝ} {x y : Ω → ℝ}
    (hf : Converges₂ P f x) (hg : Converges₂ P g y) :
    Converges₂ P (fun n ω => f n ω + g n ω) (fun ω => x ω + y ω) := by
  obtain ⟨u,a,hu,ha,hf⟩ := hf
  obtain ⟨v,b,hv,hb,hg⟩ := hg
  refine ⟨_,_,fun n => ?_,?_,hf.add hg⟩
  · exact (Lp.coeFn_add _ _).trans ((hu n).add (hv n))
  · exact (Lp.coeFn_add _ _).trans (ha.add hb)

theorem Converges₂.congr {f g : ℕ → Ω → ℝ} {x y : Ω → ℝ}
    (hf : Converges₂ P f x) (h : ∀ n, f n =ᵐ[P] g n) (he : x =ᵐ[P] y) :
    Converges₂ P g y := by
  obtain ⟨u,a,hu,ha,hf⟩ := hf
  exact ⟨u,a,fun n => (hu n).trans (h n),ha.trans he,hf⟩

section
variable [IsProbabilityMeasure P]

theorem orthogonal_bound (u : ℕ → ℝ≥0) (hu : Monotone u) (N : ℕ) (Y : ℕ → Ω → ℝ)
    (hm : ∀ i < N, Measurable[F (u (i+1))] (Y i))
    (hc : ∀ i < N, P[Y i | F (u i)] =ᵐ[P] 0)
    (hi : ∀ i < N, MemLp (Y i) 2 P) {D : ℝ}
    (hb : ∀ i < N, (∫ ω, Y i ω ^2 ∂P) ≤ D) :
    (∫ ω, (∑ i ∈ Finset.range N, Y i ω)^2 ∂P) ≤ N * D := by
  induction N with
  | zero => simp
  | succ n ih =>
    let S := fun ω => ∑ i ∈ Finset.range n, Y i ω
    have hm' : Measurable[F (u n)] S := Finset.measurable_sum _ fun i h =>
      (hm i (Nat.lt_succ_of_lt (Finset.mem_range.mp h))).mono
        (F.mono (hu (Finset.mem_range.mp h))) le_rfl
    have hi' : MemLp S 2 P := memLp_finsetSum _ fun i h =>
      hi i (Nat.lt_succ_of_lt (Finset.mem_range.mp h))
    have hyn := hi n (Nat.lt_succ_self _)
    have hip := hi'.integrable_mul hyn
    have h0 : (∫ ω, S ω * Y n ω ∂P) = 0 := by
      change (∫ ω, (S * Y n) ω ∂P) = 0
      rw [← integral_condExp (F.le (u n))]
      have he := condExp_mul_of_stronglyMeasurable_left hm'.stronglyMeasurable
        hip (hyn.integrable (by norm_num))
      rw [integral_congr_ae (he.trans ((EventuallyEq.rfl (f := S)).mul (hc n (Nat.lt_succ_self _))))]
      simp
    have ih' := ih (fun i h => hm i (Nat.lt_succ_of_lt h)) (fun i h => hc i (Nat.lt_succ_of_lt h))
      (fun i h => hi i (Nat.lt_succ_of_lt h)) (fun i h => hb i (Nat.lt_succ_of_lt h))
    change (∫ ω, S ω^2 ∂P) ≤ n * D at ih'
    simp only [Finset.sum_range_succ]
    change (∫ ω, (S ω + Y n ω)^2 ∂P) ≤ _
    simp_rw [show ∀ a b : ℝ, (a+b)^2 = a^2 + b^2 + 2*(a*b) by intros; ring]
    rw [integral_add (f := fun ω => S ω ^ 2 + Y n ω ^ 2) (g := fun ω => 2 * (S ω * Y n ω)) (hi'.integrable_sq.add hyn.integrable_sq) (hip.const_mul _),
      integral_add hi'.integrable_sq hyn.integrable_sq, integral_const_mul,h0,Nat.cast_succ]
    linarith [hb n (Nat.lt_succ_self _)]

variable {U V : Fin q → ℝ≥0 → Ω → ℝ} {A : ℝ≥0 → Ω → ℝ}

def discrepancy (M N C A : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) := A s ω * noise M N C s t ω

theorem discrepancy_bounds (h : IsBrownianVec W F P) (hu : ∀ r, BoundedLeft F T (U r))
    (hv : ∀ r, BoundedLeft F T (V r)) (ha : BoundedLeft F T A) :
    ∃ K : ℝ, ∀ s t, s < t → t ≤ T →
      let Y := discrepancy (gain h U) (gain h V) (cov U V) A s t
      Measurable[F t] Y ∧ P[Y | F s] =ᵐ[P] 0 ∧ MemLp Y 2 P ∧
        (∫ ω, Y ω^2 ∂P) ≤ K * (t - (s : ℝ))^2 := by
  obtain ⟨a,ha'⟩ := ha.bound
  obtain ⟨b,hb⟩ := (bl_cov hu hv).bound
  obtain ⟨L,hL⟩ := gain_fourth h hu
  obtain ⟨R,hR⟩ := gain_fourth h hv
  refine ⟨a^2 * (L+R+2*b^2),fun s t hst ht => ?_⟩
  let X := diff (gain h U) s t
  let Y := diff (gain h V) s t
  let Z := area (cov U V) s t
  let N := noise (gain h U) (gain h V) (cov U V) s t
  let D := discrepancy (gain h U) (gain h V) (cov U V) A s t
  have hs := hst.le.trans ht
  have mX : Measurable[F t] X := (gain_meas h hu ht).sub
    ((gain_meas h hu hs).mono (F.mono hst.le) le_rfl)
  have mY : Measurable[F t] Y := (gain_meas h hv ht).sub
    ((gain_meas h hv hs).mono (F.mono hst.le) le_rfl)
  have mZ : Measurable[F t] Z := area_meas (bl_cov hu hv) hst.le ht
  have mN : Measurable[F t] N := (mX.mul mY).sub mZ
  have mD : Measurable[F t] D := ((ha.adapted s hs).mono (F.mono hst.le) le_rfl).mul mN
  obtain ⟨iX,bX⟩ := hL s t hst ht
  obtain ⟨iY,bY⟩ := hR s t hst ht
  let W' := fun ω => X ω^4 + Y ω^4 + 2*(b * (t - (s : ℝ)))^2
  have iW : Integrable W' P := (iX.add iY).add (integrable_const _)
  have bn (ω) : N ω^2 ≤ W' ω := by
    have bz : |Z ω| ≤ b * (t - (s : ℝ)) := time_bound (bl_cov hu hv) hb hst.le ht ω
    have bz' := pow_le_pow_left₀ (abs_nonneg _) bz 2
    rw [sq_abs] at bz'
    change (X ω * Y ω - Z ω)^2 ≤ X ω^4 + Y ω^4 + _
    nlinarith [sq_nonneg (X ω * Y ω + Z ω),sq_nonneg (X ω^2 - Y ω^2)]
  have iN : MemLp N 2 P := (memLp_two_iff_integrable_sq
    ((mN.mono (F.le _) le_rfl).aestronglyMeasurable)).mpr
    (iW.mono_nonneg (by exact ((mN.mono (F.le _) le_rfl).aestronglyMeasurable.pow 2))
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ bn))
  have iA : MemLp (A s) ∞ P := MemLp.of_bound
    ((ha.adapted s hs).mono (F.le _) le_rfl).aestronglyMeasurable a (ae_of_all _ (ha' s hs))
  have iD : MemLp D 2 P := iA.fun_mul iN
  refine ⟨mD,?_,iD,?_⟩
  · have he := condExp_mul_of_stronglyMeasurable_left (ha.adapted s hs).stronglyMeasurable
      (show Integrable (A s * N) P from iD.integrable (by norm_num)) (iN.integrable (by norm_num))
    filter_upwards [he,gain_centered h hu hv hst.le ht] with ω e e'
    rw [Pi.mul_apply] at e; change P[N | F s] ω = 0 at e'; rw [e',mul_zero] at e; exact e
  · have bd : ∀ᵐ ω ∂P, D ω^2 ≤ a^2 * W' ω := by
      refine ae_of_all _ fun ω => ?_
      change (A s ω * N ω)^2 ≤ _
      rw [mul_pow]
      have ba := pow_le_pow_left₀ (norm_nonneg _) (ha' s hs ω) 2
      rw [Real.norm_eq_abs,sq_abs] at ba
      exact mul_le_mul ba (bn ω) (sq_nonneg _) (sq_nonneg _)
    refine (integral_mono_ae iD.integrable_sq (iW.const_mul _) bd).trans ?_
    rw [integral_const_mul]
    unfold W' X Y
    rw [integral_add (f := fun ω => diff (gain h U) s t ω ^ 4 + diff (gain h V) s t ω ^ 4) (iX.add iY) (integrable_const _),integral_add iX iY, integral_const,
      probReal_univ,one_smul,mul_assoc (a^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith

theorem discrepancy_limit (h : IsBrownianVec W F P) (hu : ∀ r, BoundedLeft F T (U r))
    (hv : ∀ r, BoundedLeft F T (V r)) (ha : BoundedLeft F T A) :
    Converges₂ P (fun n ω => ∑ i ∈ Finset.range (2^n),
      discrepancy (gain h U) (gain h V) (cov U V) A (node T n i) (node T n (i+1)) ω)
      (fun _ => 0) := by
  obtain ⟨K,hK⟩ := discrepancy_bounds h hu hv ha
  let Y := fun n i => discrepancy (gain h U) (gain h V) (cov U V) A (node T n i) (node T n (i+1))
  let R := fun n ω => ∑ i ∈ Finset.range (2^n), Y n i ω
  by_cases ht : T = 0
  · subst T
    refine ⟨fun _ => 0,0,fun n => ?_,Lp.coeFn_zero _ _ _,tendsto_const_nhds⟩
    simpa [discrepancy,noise,diff,area,node,mesh] using!
      (Lp.coeFn_zero ℝ 2 P)
  have hlt (n i : ℕ) : node T n i < node T n (i+1) := by
    unfold node mesh
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self _))
      (div_pos (pos_of_ne_zero ht) (by positivity))
  have hh (n i : ℕ) (hi : i < 2^n) := hK _ _ (hlt n i) (node_le n hi)
  have hr (n) : MemLp (R n) 2 P :=
    memLp_finsetSum _ fun i hi => (hh n i (Finset.mem_range.mp hi)).2.2.1
  refine ⟨fun n => (hr n).toLp _,0,fun n => (hr n).coeFn_toLp,Lp.coeFn_zero _ _ _,?_⟩
  have bd (n) : ‖(hr n).toLp _‖^2 ≤ K * T * mesh T n := by
    rw [norm2_real]
    refine (integral_congr_ae ((hr n).coeFn_toLp.mono fun _ hw => congrArg (· ^2) hw)).trans_le ?_
    refine (orthogonal_bound (node T n) (node_mono T n) _ (Y n)
      (fun i hi => (hh n i hi).1) (fun i hi => (hh n i hi).2.1)
      (fun i hi => (hh n i hi).2.2.1) (D := K*(mesh T n : ℝ)^2)
      (fun i hi => by simpa only [node_step] using (hh n i hi).2.2.2)).trans_eq ?_
    simp only [mesh,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have lim := squeeze_zero (fun n => sq_nonneg _) bd
    (by simpa using (mesh_limit T).const_mul (K*(T : ℝ)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using lim.sqrt

theorem area_limit {C : ℝ≥0 → Ω → ℝ} (ha : BoundedLeft F T A) (hc : BoundedLeft F T C) :
    Converges₂ P (fun n ω => ∑ i ∈ Finset.range (2^n),
      A (node T n i) ω * area C (node T n i) (node T n (i+1)) ω)
      (fun ω => ∫ u, A u ω * C u ω ∂dt T) := by
  let R := fun n ω => ∑ i ∈ Finset.range (2^n),
    A (node T n i) ω * area C (node T n i) (node T n (i+1)) ω
  obtain ⟨a,ha'⟩ := ha.bound
  obtain ⟨b,hb⟩ := hc.bound
  have hm (n) : Measurable (R n) := Finset.measurable_sum _ fun i hi =>
    ((ha.adapted _ (node_le n (Finset.mem_range.mp hi).le)).mono (F.le _) le_rfl).mul
      ((area_meas hc (node_mono T n (Nat.le_succ i)) (node_le n (Finset.mem_range.mp hi))).mono
        (F.le _) le_rfl)
  have hb' (n) : ∀ᵐ ω ∂P, ‖R n ω‖ ≤ a*b*T := by
    refine ae_of_all _ fun ω => (norm_sum_le _ _).trans ?_
    have hn : 0 ≤ a := (norm_nonneg _).trans (ha' 0 zero_le ω)
    refine (Finset.sum_le_sum (g := fun i => a * (b * (mesh T n : ℝ))) fun i hi => ?_).trans_eq ?_
    · have hii := Finset.mem_range.mp hi
      rw [norm_mul]
      refine mul_le_mul (ha' _ (node_le n hii.le) ω) ?_ (norm_nonneg _) hn
      simpa only [node_step] using! time_bound hc hb (node_mono T n (Nat.le_succ i)) (node_le n hii) ω
    · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mesh,NNReal.coe_div,
        NNReal.coe_pow,NNReal.coe_ofNat,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
  have hi (n) : MemLp (R n) 2 P := MemLp.of_bound (hm n).aestronglyMeasurable _ (hb' n)
  obtain ⟨hx,hlim⟩ := bounded_L2_limit (g := fun ω => ∫ u, A u ω * C u ω ∂dt T) hi _ hb'
    (ae_of_all _ fun ω => sample_limit (fun n i => A (node T n i) ω) (bl_integrable hc ω)
      ((norm_nonneg _).trans (ha' 0 zero_le ω)) (fun n i hi => ha' _ (node_le n hi.le) ω)
      (fun u hu => (ha.leftCont ω u hu).tendsto.comp (ends_limit hu).1))
  exact ⟨_,_,fun n => (hi n).coeFn_toLp,hx.coeFn_toLp,hlim⟩

def variation (T : ℝ≥0) (M N A : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range (2^n), A (node T n i) ω *
    diff M (node T n i) (node T n (i+1)) ω * diff N (node T n i) (node T n (i+1)) ω

theorem integral_variation (h : IsBrownianVec W F P) (hu : ∀ r, BoundedLeft F T (U r))
    (hv : ∀ r, BoundedLeft F T (V r)) (ha : BoundedLeft F T A) :
    Converges₂ P (variation T (gain h U) (gain h V) A)
      (fun ω => ∫ u, A u ω * cov U V u ω ∂dt T) := by
  refine ((discrepancy_limit h hu hv ha).add (area_limit ha (bl_cov hu hv))).congr
    (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => zero_add _)
  dsimp only
  rw [variation,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold discrepancy noise; ring

def coord (a r : Fin q) (_ : ℝ≥0) (_ : Ω) : ℝ := if r = a then 1 else 0

theorem bl_coord (a r : Fin q) : BoundedLeft F T (coord a r) :=
  ⟨fun _ _ => measurable_const,fun _ _ _ => continuousWithinAt_const,1,
    fun _ _ _ => by unfold coord; split <;> simp⟩

theorem gain_coord (h : IsBrownianVec W F P) (a : Fin q) (t : ℝ≥0) :
    gain h (coord a) t =ᵐ[P] fun ω => W a t ω - W a 0 ω := by
  have he (r : Fin q) : ⇑(itoInt (h.coord r) t (coord a r)) =ᵐ[P]
      (fun ω => if r = a then W r t ω - W r 0 ω else 0) := by
    obtain ⟨k,_,hk⟩ := (riemann_ito (T := t) (h.coord r) (bl_coord a r)).exists_seq_tendsto_ae
    filter_upwards [hk] with ω hw
    refine tendsto_nhds_unique_of_eventuallyEq hw tendsto_const_nhds
      (Eventually.of_forall fun n => ?_)
    by_cases h' : r = a
    · simp only [sumLeft, coord,ite_eq_left h',one_mul]
      rw [Finset.sum_range_sub (f := fun i => W r (node t (k n) i) ω)]
      simp
    · simp [sumLeft,coord,h']
  filter_upwards [gain_ae h (T := t) (bl_coord a) le_rfl,ae_all_iff.mpr he,
    Lp.coeFn_fun_finsetSum Finset.univ (fun r => itoInt (h.coord r) t (coord a r))]
    with ω hw hi hs
  rw [hw,itoIntVec,hs]
  simp [hi]

/-- Weighted Brownian quadratic variation, including the diagonal case. The mesh
is exactly T/2ⁿ. Left continuity suffices for the predictable weight. -/
theorem brownian_variation (h : IsBrownianVec W F P) (a b : Fin q)
    (ha : BoundedLeft F T A) :
    Converges₂ P (variation T (W a) (W b) A)
      (fun ω => if a = b then ∫ u, A u ω ∂dt T else 0) := by
  refine (integral_variation h (bl_coord a) (bl_coord b) ha).congr (fun n => ?_) ?_
  · filter_upwards [ae_all_iff.mpr (fun i => gain_coord h a (node T n i)),
      ae_all_iff.mpr (fun i => gain_coord h b (node T n i))] with ω hx hy
    exact Finset.sum_congr rfl fun i _ => by simp only [diff,hx,hy]; ring
  · refine ae_of_all _ fun ω => ?_
    by_cases h' : a = b
    · simp [cov,coord,h']
    · simp [cov,coord,h',Ne.symm h']

end

/-! ## Subsequence calculus

The almost sure subsequence characterization lets us combine stochastic limits
with pathwise estimates without choosing jointly measurable L² representatives.
-/

def Lim (P : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) :=
  ∀ k : ℕ → ℕ, StrictMono k → ∃ l : ℕ → ℕ, StrictMono l ∧
    ∀ᵐ ω ∂P, Tendsto (fun n => f (k (l n)) ω) atTop (𝓝 (g ω))

namespace Lim

variable {f g : ℕ → Ω → ℝ} {x y : Ω → ℝ}

theorem of_ae (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (x ω))) :
    Lim P f x := fun _ hk => ⟨id,strictMono_id,h.mono fun _ hw => hw.comp hk.tendsto_atTop⟩

theorem const (x : Ω → ℝ) (P : Measure Ω) : Lim P (fun _ => x) x :=
  of_ae (ae_of_all _ fun _ => tendsto_const_nhds)

theorem of_L2 (h : Converges₂ P f x) : Lim P f x := by
  obtain ⟨u,a,hu,ha,hl⟩ := h
  intro k hk
  obtain ⟨l,hl',hb⟩ := (tendstoInMeasure_of_tendsto_Lp (hl.comp hk.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨l,hl',?_⟩
  filter_upwards [ae_all_iff.mpr hu,ha,hb] with ω he hw hv
  rw [← hw]
  exact hv.congr fun n => he _

theorem congr (h : Lim P f x) (he : ∀ n, f n =ᵐ[P] g n) (hx : x =ᵐ[P] y) : Lim P g y := by
  intro k hk
  obtain ⟨l,hl,hf⟩ := h k hk
  refine ⟨l,hl,?_⟩
  filter_upwards [hf,ae_all_iff.mpr he,hx] with ω hw he' e
  rw [← e]
  exact hw.congr fun n => he' _

theorem unique (hf : Lim P f x) (hg : Lim P f y) : x =ᵐ[P] y := by
  obtain ⟨k,hk,h₁⟩ := hf id strictMono_id
  obtain ⟨l,hl,h₂⟩ := hg k hk
  filter_upwards [h₁,h₂] with ω ha hb
  exact tendsto_nhds_unique (ha.comp hl.tendsto_atTop) hb

theorem op (hf : Lim P f x) (hg : Lim P g y) (φ : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry φ)) :
    Lim P (fun n ω => φ (f n ω) (g n ω)) (fun ω => φ (x ω) (y ω)) := by
  intro k hk
  obtain ⟨l,hl,h₁⟩ := hf k hk
  obtain ⟨j,hj,h₂⟩ := hg _ (hk.comp hl)
  refine ⟨l ∘ j,hl.comp hj,?_⟩
  filter_upwards [h₁,h₂] with ω ha hb
  exact hc.continuousAt.tendsto.comp ((ha.comp hj.tendsto_atTop).prodMk_nhds hb)

theorem add (hf : Lim P f x) (hg : Lim P g y) :
    Lim P (fun n ω => f n ω + g n ω) (fun ω => x ω + y ω) :=
  hf.op hg (· + ·) (by unfold Function.uncurry; fun_prop)

theorem sub (hf : Lim P f x) (hg : Lim P g y) :
    Lim P (fun n ω => f n ω - g n ω) (fun ω => x ω - y ω) :=
  hf.op hg (· - ·) (by unfold Function.uncurry; fun_prop)

theorem scale (hf : Lim P f x) (c : ℝ) :
    Lim P (fun n ω => c * f n ω) (fun ω => c * x ω) :=
  (const (fun _ => c) P).op hf (· * ·) (by unfold Function.uncurry; fun_prop)

theorem sum {ι : Type*} {U : ι → ℕ → Ω → ℝ} {V : ι → Ω → ℝ}
    (s : Finset ι) (h : ∀ i, Lim P (U i) (V i)) :
    Lim P (fun n ω => ∑ i ∈ s, U i n ω) (fun ω => ∑ i ∈ s, V i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _ _
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end Lim

section
variable [IsProbabilityMeasure P] {U : Fin q → ℝ≥0 → Ω → ℝ} {A H : ℝ≥0 → Ω → ℝ}

def leftGain (T : ℝ≥0) (A M : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  sumLeft T n (fun u => A u ω) (fun u => M u ω)

def freeze (T : ℝ≥0) (A H : ℝ≥0 → Ω → ℝ) (n : ℕ) (u : ℝ≥0) (ω : Ω) :=
  ∑ i ∈ Finset.range (2^n),
    window (node T n i) (node T n (i+1)) (A (node T n i)) H u ω

theorem freeze_eval (A H : ℝ≥0 → Ω → ℝ) (n : ℕ) (ht : t ∈ Ioc 0 T) (ω : Ω) :
    freeze T A H n t ω = A (node T n (index T n t)) ω * H t ω :=
  sample_eq n (fun i => A (node T n i) ω * H t ω) ht

theorem window_step (ha : BoundedLeft F T A) (hh : BoundedLeft F T H)
    (n i : ℕ) (hi : i ∈ Finset.range (2^n)) :
    BoundedLeft F T (window (node T n i) (node T n (i+1)) (A (node T n i)) H) := by
  have hle := node_le (T := T) n (Finset.mem_range.mp hi).le
  obtain ⟨C,hC⟩ := ha.bound
  exact bl_window hh (node_mono T n (Nat.le_succ i)) (ha.adapted _ hle) ⟨C,hC _ hle⟩

theorem freeze_limit (h : IsAdaptedBrownian B F P) (ha : BoundedLeft F T A)
    (hh : BoundedLeft F T H) :
    Tendsto (fun n => itoInt h T (freeze T A H n)) atTop
      (𝓝 (itoInt h T (fun u ω => A u ω * H u ω))) := by
  obtain ⟨a,ha'⟩ := ha.bound
  obtain ⟨b,hb⟩ := hh.bound
  apply ito_bounded_limit (U := freeze T A H) h (bl_mul ha hh) (fun n => bl_sum _ (window_step ha hh n)) (a*b)
  · intro n u hu ω
    rw [freeze_eval _ _ _ hu,norm_mul]
    exact mul_le_mul (ha' _ (node_le n (index_cell n hu).1.le) ω) (hb _ hu.2 ω)
      (norm_nonneg _) ((norm_nonneg _).trans (ha' 0 zero_le ω))
  · intro ω u hu
    simp_rw [fun n => freeze_eval A H n hu ω]
    exact ((ha.leftCont ω u hu).tendsto.comp (ends_limit hu).1).mul tendsto_const_nhds

theorem transform_limit (h : IsBrownianVec W F P) (hu : ∀ r, BoundedLeft F T (U r))
    (ha : BoundedLeft F T A) :
    Converges₂ P (leftGain T A (gain h U))
      (itoIntVec h T (fun r u ω => A u ω * U r u ω)) := by
  let D := fun n r => freeze T A (U r) n
  have hl : Tendsto (fun n => itoIntVec h T (D n)) atTop
      (𝓝 (itoIntVec h T (fun r u ω => A u ω * U r u ω))) :=
    tendsto_finsetSum _ fun r _ => freeze_limit (h.coord r) ha (hu r)
  refine ⟨_,_,fun n => ?_,EventuallyEq.rfl,hl⟩
  let Y := fun i r => window (node T n i) (node T n (i+1)) (A (node T n i)) (U r)
  let Z := fun i => itoIntVec h T (Y i)
  have he : itoIntVec h T (D n) = ∑ i ∈ Finset.range (2^n), Z i := by
    unfold Z itoIntVec
    rw [Finset.sum_comm (s := Finset.range (2^n))]
    exact Finset.sum_congr rfl fun r _ => ito_sum _ _ (window_step ha (hu r) n)
  have hw (i) (hi : i ∈ Finset.range (2^n)) :
      ⇑(Z i) =ᵐ[P] (fun ω => A (node T n i) ω *
        diff (gain h U) (node T n i) (node T n (i+1)) ω) := by
    have hle := node_le (T := T) n (Finset.mem_range.mp hi).le
    obtain ⟨C,hC⟩ := ha.bound
    exact vec_window h hu (node_mono T n (Nat.le_succ i)) (node_le n (Finset.mem_range.mp hi))
      (ha.adapted _ hle) ⟨C,hC _ hle⟩
  rw [he]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (2^n)) Z,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hw i)] with ω he' hw'
  rw [he']
  exact Finset.sum_congr rfl fun i hi => hw' i hi

end

/-! ## Deterministic control of the triangular arrays -/

abbrev Vec (d : ℕ) := Fin d → ℝ

def Tiny (u : ℕ → ℕ → ℝ) := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n in atTop, ∀ i < 2^n, |u n i| ≤ ε

theorem tiny_sum {u v : ℕ → ℕ → ℝ} {k : ℕ → ℕ} (hk : StrictMono k)
    (hu : Tiny u) {C : ℝ} (hc : 0 ≤ C)
    (hv : ∀ᶠ n in atTop, ∑ i ∈ Finset.range (2^(k n)), |v (k n) i| ≤ C) :
    Tendsto (fun n => ∑ i ∈ Finset.range (2^(k n)), u (k n) i * v (k n) i) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < C+1 := by positivity
  filter_upwards [hv,hk.tendsto_atTop.eventually (hu (ε/(C+1)) (by positivity))] with n hn he
  rw [Real.dist_eq,sub_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (2^(k n)), ε/(C+1) * |v (k n) i| :=
      Finset.sum_le_sum fun i hi => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (he i (Finset.mem_range.mp hi)) (abs_nonneg _)
    _ < ε := by
      rw [← Finset.mul_sum]
      exact (mul_lt_mul_of_pos_left (hn.trans_lt (lt_add_one C))
        (div_pos hε hp)).trans_eq (div_mul_cancel₀ _ hp.ne')

theorem mesh_total (T : ℝ≥0) (n : ℕ) :
    (∑ _i ∈ Finset.range (2^n), (mesh T n : ℝ)) = T := by
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mesh,NNReal.coe_div,
    NNReal.coe_pow,NNReal.coe_ofNat,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem tiny_dt {u v : ℕ → ℕ → ℝ} (hu : Tiny u)
    {C : ℝ} (hc : 0 ≤ C) (hv : ∀ n i, i < 2^n → |v n i| ≤ C * mesh T n) :
    Tendsto (fun n => ∑ i ∈ Finset.range (2^n), u n i * v n i) atTop (𝓝 0) := by
  refine tiny_sum (k := id) strictMono_id hu (C := C * T) (by positivity)
    (Eventually.of_forall fun n => ?_)
  simp only [id_eq]
  exact (Finset.sum_le_sum (fun i hi => hv n i (Finset.mem_range.mp hi))).trans_eq
    (by rw [← Finset.mul_sum,mesh_total])

theorem node_dist (T : ℝ≥0) (n i : ℕ) :
    dist (node T n i) (node T n (i+1)) = mesh T n := by
  rw [dist_comm,NNReal.dist_eq,node_step,abs_of_nonneg (mesh T n).coe_nonneg]

theorem tiny_diff {x : ℝ≥0 → ℝ} (hx : Continuous x) (T : ℝ≥0) :
    Tiny (fun n i => x (node T n (i+1)) - x (node T n i)) := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := 0) (b := T)).uniformContinuousOn_of_continuous hx.continuousOn) ε hε
  filter_upwards [(mesh_limit T).eventually (gt_mem_nhds hδ)] with n hn i hi
  rw [← Real.dist_eq,dist_comm]
  exact (hd _ ⟨zero_le,node_le n hi.le⟩ _ ⟨zero_le,node_le n hi⟩
    ((node_dist T n i).trans_lt hn)).le

theorem tiny_sample {K : Set (Vec d)} (hK : IsCompact K)
    {z : ℝ≥0 → Vec d} (hz : ∀ t ≤ T, z t ∈ K)
    (φ : ℝ≥0 × ℝ≥0 × ℝ × Vec d → ℝ) (hφ : Continuous φ)
    (r : ℕ → ℕ → ℝ) (hr : ∀ n i, r n i ∈ Icc (0 : ℝ) 1) :
    Tiny (fun n i =>
      φ (node T n i, node T n (i+1),r n i,z (node T n i)) -
      φ (node T n i, node T n i,r n i,z (node T n i))) := by
  let I := Icc (0 : ℝ≥0) T
  have hI : IsCompact I := isCompact_Icc
  have hs := hI.prod (hI.prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK))
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hφ.continuousOn) ε hε
  filter_upwards [(mesh_limit T).eventually (gt_mem_nhds hδ)] with n hn i hi
  have ha : node T n i ∈ I := ⟨zero_le,node_le n hi.le⟩
  have hb : node T n (i+1) ∈ I := ⟨zero_le,node_le n hi⟩
  rw [← Real.dist_eq,dist_comm]
  refine (hd _ ⟨ha,ha,hr n i,hz _ ha.2⟩ _ ⟨ha,hb,hr n i,hz _ ha.2⟩ ?_).le
  simpa [Prod.dist_eq,node_dist,max_eq_right (mesh T n).coe_nonneg,
    max_eq_left (mesh T n).coe_nonneg] using hn

theorem tiny_weight {u : ℕ → ℕ → ℝ} (hu : Tiny u) {A : ℝ≥0 → Ω → ℝ}
    (ha : BoundedLeft F T A) (ω : Ω) :
    Tiny (fun n i => A (node T n i) ω * u n i) := by
  obtain ⟨C,hC⟩ := ha.bound
  have hn := (norm_nonneg _).trans (hC 0 zero_le ω)
  intro ε hε
  filter_upwards [hu (ε/(C+1)) (by positivity)] with n he i hi
  rw [abs_mul]
  refine (mul_le_mul ((hC _ (node_le n hi.le) ω).trans (le_add_of_nonneg_right zero_le_one))
    (he i hi) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_div_cancel₀ _ (by positivity : C + 1 ≠ 0)]

theorem variation_abs_bound (M N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.range (2^n), |diff M (node T n i) (node T n (i+1)) ω *
      diff N (node T n i) (node T n (i+1)) ω|) ≤
      variation T M M (fun _ _ => 1) n ω + variation T N N (fun _ _ => 1) n ω := by
  have aux (a b : ℝ) : |a*b| ≤ a*a+b*b := abs_le.mpr (by
    constructor <;> nlinarith only [sq_nonneg (a+b),sq_nonneg (a-b)])
  unfold variation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [one_mul]
  exact aux _ _

theorem tiny_qv {M N : ℝ≥0 → Ω → ℝ} {x y : Ω → ℝ}
    (hm : Lim P (variation T M M (fun _ _ => 1)) x)
    (hn : Lim P (variation T N N (fun _ _ => 1)) y)
    {D : ℕ → ℕ → Ω → ℝ} (hd : ∀ᵐ ω ∂P, Tiny (fun n i => D n i ω)) :
    Lim P (fun n ω => ∑ i ∈ Finset.range (2^n),
      D n i ω * (diff M (node T n i) (node T n (i+1)) ω *
        diff N (node T n i) (node T n (i+1)) ω)) (fun _ => 0) := by
  intro k hk
  obtain ⟨l,hl,he⟩ := (hm.add hn) k hk
  refine ⟨l,hl,?_⟩
  filter_upwards [he,hd] with ω hw hω
  have ha : x ω + y ω < |x ω + y ω| + 1 := (le_abs_self _).trans_lt (lt_add_one _)
  let v := fun n i => diff M (node T n i) (node T n (i+1)) ω *
    diff N (node T n i) (node T n (i+1)) ω
  have hv : ∀ᶠ n in atTop, ∑ i ∈ Finset.range (2^(k (l n))), |v (k (l n)) i| ≤ |x ω + y ω|+1 :=
    (hw.eventually (gt_mem_nhds ha)).mono fun n h =>
      (variation_abs_bound M N T (k (l n)) ω).trans (le_of_lt h)
  exact tiny_sum (v := v) (k := k ∘ l) (hk.comp hl) hω
    (C := |x ω + y ω|+1) (by positivity) hv

/-! ## Continuous Itô processes -/

section
variable [IsProbabilityMeasure P]

structure Component (h : IsBrownianVec W F P) (T : ℝ≥0)
    (X b : ℝ≥0 → Ω → ℝ) (σ : Fin q → ℝ≥0 → Ω → ℝ) : Prop where
  adapted : ∀ t ≤ T, Measurable[F t] (X t)
  cont : ∀ ω, Continuous (fun u => X u ω)
  drift : BoundedLeft F T b
  vol : ∀ r, BoundedLeft F T (σ r)
  equation : ∀ t ≤ T, X t =ᵐ[P] fun ω =>
    X 0 ω + (∫ u, b u ω ∂dt t) + itoIntVec h t σ ω

variable {h : IsBrownianVec W F P} {X Y b c A : ℝ≥0 → Ω → ℝ}
  {U V : Fin q → ℝ≥0 → Ω → ℝ}

theorem Component.inc (p : Component h T X b U) (hst : s ≤ t) (ht : t ≤ T) :
    diff X s t =ᵐ[P] fun ω => area b s t ω + diff (gain h U) s t ω := by
  have hs := hst.trans ht
  filter_upwards [p.equation s hs,p.equation t ht,gain_ae h p.vol hs,
    gain_ae h p.vol ht] with ω es et hs' ht'
  unfold diff area
  rw [es,et,hs',ht',← split_time (bl_integrable p.drift ω) hst ht]
  ring

theorem Component.linear (p : Component h T X b U) (ha : BoundedLeft F T A) :
    Lim P (leftGain T A X) (fun ω => (∫ u, A u ω * b u ω ∂dt T) +
      itoIntVec h T (fun r u ω => A u ω * U r u ω) ω) := by
  refine ((Lim.of_L2 (area_limit ha p.drift)).add
    (Lim.of_L2 (transform_limit h p.vol ha))).congr (fun n => ?_) EventuallyEq.rfl
  have he (i : ℕ) (hi : i ∈ Finset.range (2^n)) :=
    p.inc (node_mono T n (Nat.le_succ i)) (node_le n (Finset.mem_range.mp hi))
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with ω hw
  unfold leftGain sumLeft
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_add]
  exact congrArg (_ * ·) (hw i hi).symm

theorem drift_product (p : Component h T X b U) (hc : BoundedLeft F T c)
    (ha : BoundedLeft F T A) (ω : Ω) :
    Tendsto (fun n => ∑ i ∈ Finset.range (2^n),
      A (node T n i) ω * diff X (node T n i) (node T n (i+1)) ω *
        area c (node T n i) (node T n (i+1)) ω) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hc.bound
  refine tiny_dt (T := T) (tiny_weight (tiny_diff (p.cont ω) T) ha ω)
    ((norm_nonneg _).trans (hC 0 zero_le ω)) ?_
  intro n i hi
  simpa only [node_step] using! time_bound hc hC (node_mono T n (Nat.le_succ i)) (node_le n hi) ω

theorem drift_square (hb : BoundedLeft F T b) (hc : BoundedLeft F T c)
    (ha : BoundedLeft F T A) (ω : Ω) :
    Tendsto (fun n => ∑ i ∈ Finset.range (2^n),
      A (node T n i) ω * area b (node T n i) (node T n (i+1)) ω *
        area c (node T n i) (node T n (i+1)) ω) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hb.bound
  obtain ⟨C,hC⟩ := hc.bound
  have hu : Tiny (fun n i => area b (node T n i) (node T n (i+1)) ω) := by
    intro ε hε
    have lim : Tendsto (fun n => B * (mesh T n : ℝ)) atTop (𝓝 0) := by
      simpa using (mesh_limit T).const_mul B
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with n hn i hi
    refine le_trans ?_ (le_of_lt hn)
    simpa only [node_step] using! time_bound hb hB (node_mono T n (Nat.le_succ i)) (node_le n hi) ω
  refine tiny_dt (T := T) (tiny_weight hu ha ω) ((norm_nonneg _).trans (hC 0 zero_le ω)) ?_
  intro n i hi
  simpa only [node_step] using! time_bound hc hC (node_mono T n (Nat.le_succ i)) (node_le n hi) ω

theorem Component.quadratic (p : Component h T X b U) (p' : Component h T Y c V)
    (ha : BoundedLeft F T A) :
    Lim P (variation T X Y A) (fun ω => ∫ u, A u ω * cov U V u ω ∂dt T) := by
  have h₁ := Lim.of_ae (P := P) (ae_of_all _ (drift_product p p'.drift ha))
  have h₂ := Lim.of_ae (P := P) (ae_of_all _ (drift_product p' p.drift ha))
  have h₃ := Lim.of_ae (P := P) (ae_of_all _ (drift_square p.drift p'.drift ha))
  refine ((((Lim.of_L2 (integral_variation h p.vol p'.vol ha)).add h₁).add h₂).sub h₃).congr
    (fun n => ?_) (ae_of_all _ fun _ => by simp)
  have he (i : ℕ) (hi : i ∈ Finset.range (2^n)) :=
    (p.inc (node_mono T n (Nat.le_succ i)) (node_le n (Finset.mem_range.mp hi))).and
      (p'.inc (node_mono T n (Nat.le_succ i)) (node_le n (Finset.mem_range.mp hi)))
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with ω hw
  unfold variation
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [(hw i hi).1,(hw i hi).2]; ring

theorem bl_one (F : Filtration ℝ≥0 m) (T : ℝ≥0) :
    BoundedLeft F T (fun _ _ => 1) :=
  ⟨fun _ _ => measurable_const,fun _ _ _ => continuousWithinAt_const,1,by simp⟩

theorem Component.perturbed (p : Component h T X b U) (p' : Component h T Y c V)
    (ha : BoundedLeft F T A) {D : ℕ → ℕ → Ω → ℝ}
    (hd : ∀ ω, Tiny (fun n i => D n i ω - A (node T n i) ω)) :
    Lim P (fun n ω => ∑ i ∈ Finset.range (2^n), D n i ω *
        (diff X (node T n i) (node T n (i+1)) ω * diff Y (node T n i) (node T n (i+1)) ω))
      (fun ω => ∫ u, A u ω * cov U V u ω ∂dt T) := by
  have he := tiny_qv (p.quadratic p (bl_one F T)) (p'.quadratic p' (bl_one F T))
    (D := fun n i ω => D n i ω - A (node T n i) ω) (ae_of_all _ hd)
  refine ((p.quadratic p' ha).add he).congr (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun _ => add_zero _)
  dsimp only
  rw [variation,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

def axis (X : ℝ≥0 → Ω → Vec d) (i : Fin d) (u : ℝ≥0) (ω : Ω) := X u ω i

def row (σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ) (i : Fin d) (r : Fin q) (u : ℝ≥0) (ω : Ω) :=
  σ u ω i r

def ItoProcess [IsProbabilityMeasure P] (h : IsBrownianVec W F P) (T : ℝ≥0)
    (X b : ℝ≥0 → Ω → Vec d) (σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ) :=
  ∀ i, Component h T (axis X i) (axis b i) (row σ i)

/-! ## C¹ in time, C² in space

The derivatives are specified on affine lines. This uses the actual first and
second derivative identities and requires no mixed time/space derivative.
-/

structure Field (d : ℕ) where
  val : ℝ → Vec d → ℝ
  cont : Continuous (Function.uncurry val)
  bound : ∃ C, ∀ t x, ‖val t x‖ ≤ C

instance : CoeFun (Field d) (fun _ => ℝ → Vec d → ℝ) := ⟨Field.val⟩

def quad (H : Fin d → Fin d → ℝ) (v : Vec d) :=
  ∑ i, ∑ j, H i j * (v i * v j)

structure C12 (f : ℝ → Vec d → ℝ) where
  timeD : Field d
  grad : Fin d → Field d
  hess : Fin d → Fin d → Field d
  cont : Continuous (Function.uncurry f)
  time_deriv : ∀ t x, HasDerivAt (fun u => f u x) (timeD t x) t
  space_deriv : ∀ (t : ℝ) (x v : Vec d) (r : ℝ), HasDerivAt (fun a : ℝ => f t (x + a • v))
    (lin (fun i => grad i t (x + r • v)) v) r
  space_second : ∀ (t : ℝ) (x v : Vec d) (r : ℝ), HasDerivAt
    (fun a : ℝ => lin (fun i => grad i t (x + a • v)) v)
    (quad (fun i j => hess i j t (x + r • v)) v) r

section
variable {f : ℝ → Vec d → ℝ}

theorem taylor_line {g g' g'' : ℝ → ℝ}
    (hg : ∀ r, HasDerivAt g (g' r) r) (hg' : ∀ r, HasDerivAt g' (g'' r) r) :
    ∃ r ∈ Icc (0 : ℝ) 1, g 1 - g 0 = g' 0 + (1/2) * g'' r := by
  let F := fun r => g r + (1-r) * g' r
  let G := fun r : ℝ => r - r^2/2
  have hF (r) : HasDerivAt F ((1-r)*g'' r) r := by
    convert (hg r).add (((hasDerivAt_id' r).const_sub 1).mul (hg' r)) using 1
    ring
  have hG (r) : HasDerivAt G (1-r) r := by
    convert (hasDerivAt_id' r).sub (((hasDerivAt_id' r).pow 2).div_const 2) using 1
    ring
  obtain ⟨r,hr,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (fun r => (1-r)*g'' r)
    zero_lt_one (HasDerivAt.continuousOn fun x _ => hF x) (fun x _ => hF x)
    G (fun r => 1-r) (HasDerivAt.continuousOn fun x _ => hG x) (fun x _ => hG x)
  refine ⟨r,Ioo_subset_Icc_self hr,mul_left_cancel₀ (sub_ne_zero.mpr hr.2.ne') ?_⟩
  unfold F G at he
  linear_combination -he

theorem C12.taylor (j : C12 f) (s t : ℝ) (x v : Vec d) :
    ∃ a ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1,
      f t (x+v) - f s x =
        j.timeD (s+(t-s)*a) (x+v) * (t-s) +
        lin (fun i => j.grad i s x) v +
        (1/2) * quad (fun i l => j.hess i l s (x+r • v)) v := by
  let G := fun a => f (s+(t-s)*a) (x+v)
  let D := fun a => j.timeD (s+(t-s)*a) (x+v) * (t-s)
  have hd (a) : HasDerivAt G (D a) a := by
    have h := (((hasDerivAt_id' a).const_mul (t-s)).const_add s)
    simpa only [mul_one,Function.comp_def] using
      (j.time_deriv (s+(t-s)*a) (x+v)).comp a h
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope G D zero_lt_one
    (HasDerivAt.continuousOn fun u _ => hd u) (fun u _ => hd u)
  obtain ⟨r,hr,hf⟩ := taylor_line (j.space_deriv s x v) (j.space_second s x v)
  refine ⟨a,Ioo_subset_Icc_self ha,r,hr,?_⟩
  simp only [G,D,mul_one,add_sub_cancel,mul_zero,add_zero,sub_zero,div_one] at he
  simp only [one_smul,zero_smul,add_zero] at hf
  linarith

def C12.pickT (j : C12 f) (s t : ℝ) (x v : Vec d) := (j.taylor s t x v).choose
def C12.pickX (j : C12 f) (s t : ℝ) (x v : Vec d) := (j.taylor s t x v).choose_spec.2.choose

theorem C12.picked (j : C12 f) (s t : ℝ) (x v : Vec d) :
    f t (x+v) - f s x =
      j.timeD (s+(t-s)*j.pickT s t x v) (x+v) * (t-s) +
      lin (fun i => j.grad i s x) v +
      (1/2) * quad (fun i l => j.hess i l s (x+j.pickX s t x v • v)) v :=
  (j.taylor s t x v).choose_spec.2.choose_spec.2

def incX (X : ℝ≥0 → Ω → Vec d) (s t : ℝ≥0) (ω : Ω) := X t ω - X s ω

def θ (j : C12 f) (X Z : ℝ≥0 → Ω → Vec d) (s t : ℝ≥0) (ω : Ω) :=
  j.timeD (s + ((t : ℝ) - s) * j.pickT s t (X s ω + Z s ω) (incX X s t ω))
    (X t ω + Z s ω)

def η (j : C12 f) (X Z : ℝ≥0 → Ω → Vec d) (i l : Fin d) (s t : ℝ≥0) (ω : Ω) :=
  j.hess i l s (X s ω + Z s ω + j.pickX s t (X s ω + Z s ω) (incX X s t ω) • incX X s t ω)

def eval (D : Field d) (X Z : ℝ≥0 → Ω → Vec d) (s : ℝ≥0) (ω : Ω) :=
  D s (X s ω + Z s ω)

theorem expansion (j : C12 f) (X Z : ℝ≥0 → Ω → Vec d) (s t : ℝ≥0) (ω : Ω) :
    f t (X t ω + Z s ω) - f s (X s ω + Z s ω) =
    θ j X Z s t ω * (t - (s : ℝ)) +
    (∑ i, eval (j.grad i) X Z s ω * diff (axis X i) s t ω) +
    (1/2) * ∑ i, ∑ l, η j X Z i l s t ω *
      (diff (axis X i) s t ω * diff (axis X l) s t ω) := by
  have he := j.picked s t (X s ω + Z s ω) (incX X s t ω)
  rw [show X s ω + Z s ω + incX X s t ω = X t ω + Z s ω by unfold incX; abel] at he
  exact he

structure Shift (F : Filtration ℝ≥0 m) (T : ℝ≥0) (Z : ℝ≥0 → Ω → Vec d) : Prop where
  adapted : ∀ u ≤ T, Measurable[F u] (Z u)
  left : ∀ ω, ∀ u ∈ Ioc 0 T, ContinuousWithinAt (fun v => Z v ω) (Iic u) u
  compact : ∀ ω, ∃ K, IsCompact K ∧ ∀ u ≤ T, Z u ω ∈ K

theorem shift_zero (F : Filtration ℝ≥0 m) (T : ℝ≥0) :
    Shift F T (fun _ _ => (0 : Vec d)) :=
  ⟨fun _ _ => measurable_const,fun _ _ _ => continuousWithinAt_const,
   fun _ => ⟨{0},isCompact_singleton,fun _ _ => rfl⟩⟩

variable [IsProbabilityMeasure P] {X Z b : ℝ≥0 → Ω → Vec d}
    {σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ} {h : IsBrownianVec W F P}

theorem ItoProcess.cont (p : ItoProcess h T X b σ) (ω : Ω) :
    Continuous (fun t => X t ω) := continuous_pi fun i => (p i).cont ω

theorem ItoProcess.adapted (p : ItoProcess h T X b σ) {s : ℝ≥0} (hs : s ≤ T) :
    Measurable[F s] (X s) := by
  let : MeasurableSpace Ω := F s
  exact Measurable.of_eval fun i => (p i).adapted s hs

theorem eval_bl (p : ItoProcess h T X b σ) (z : Shift F T Z) (D : Field d) :
    BoundedLeft F T (eval D X Z) := by
  obtain ⟨C,hC⟩ := D.bound
  refine ⟨fun u hu => D.cont.measurable.comp
    (measurable_const.prodMk ((p.adapted hu).add (z.adapted u hu))),
    fun ω u hu => ?_,C,fun _ _ _ => hC _ _⟩
  exact D.cont.continuousAt.comp_continuousWithinAt
    (NNReal.continuous_coe.continuousWithinAt.prodMk
      ((p.cont ω).continuousWithinAt.add (z.left ω u hu)))

theorem theta_tiny (j : C12 f) (p : ItoProcess h T X b σ) (z : Shift F T Z) (ω : Ω) :
    Tiny (fun n i => θ j X Z (node T n i) (node T n (i+1)) ω -
      eval j.timeD X Z (node T n i) ω) := by
  obtain ⟨K,hK,hz⟩ := z.compact ω
  let φ := fun a : ℝ≥0 × ℝ≥0 × ℝ × Vec d =>
    j.timeD ((a.1 : ℝ) + ((a.2.1 : ℝ)-a.1)*a.2.2.1) (X a.2.1 ω + a.2.2.2)
  have hφ : Continuous φ := by
    have hx := p.cont ω
    exact j.timeD.cont.comp (Continuous.prodMk (by fun_prop)
      ((hx.comp continuous_snd.fst).add continuous_snd.snd.snd))
  let r := fun n i => j.pickT (node T n i) (node T n (i+1))
    (X (node T n i) ω + Z (node T n i) ω) (incX X (node T n i) (node T n (i+1)) ω)
  have hr : ∀ n i, r n i ∈ Icc (0 : ℝ) 1 := fun n i => (j.taylor _ _ _ _).choose_spec.1
  simpa only [φ,r,θ,eval,sub_self,zero_mul,add_zero] using
    tiny_sample (z := fun u => Z u ω) hK hz φ hφ r hr

theorem eta_tiny (j : C12 f) (p : ItoProcess h T X b σ) (z : Shift F T Z) (ω : Ω)
    (i l : Fin d) :
    Tiny (fun n k => η j X Z i l (node T n k) (node T n (k+1)) ω -
      eval (j.hess i l) X Z (node T n k) ω) := by
  obtain ⟨K,hK,hz⟩ := z.compact ω
  let φ := fun a : ℝ≥0 × ℝ≥0 × ℝ × Vec d =>
    j.hess i l a.1 (X a.1 ω + a.2.2.2 + a.2.2.1 • (X a.2.1 ω - X a.1 ω))
  have hφ : Continuous φ := by
    have hx := p.cont ω
    exact (j.hess i l).cont.comp (Continuous.prodMk (by fun_prop)
      (((hx.comp continuous_fst).add continuous_snd.snd.snd).add
        (continuous_snd.snd.fst.smul ((hx.comp continuous_snd.fst).sub (hx.comp continuous_fst)))))
  let r := fun n k => j.pickX (node T n k) (node T n (k+1))
    (X (node T n k) ω + Z (node T n k) ω) (incX X (node T n k) (node T n (k+1)) ω)
  have hr : ∀ n k, r n k ∈ Icc (0 : ℝ) 1 :=
    fun n k => (j.taylor _ _ _ _).choose_spec.2.choose_spec.1
  simpa only [φ,r,η,incX,eval,sub_self,smul_zero,add_zero] using
    tiny_sample (z := fun u => Z u ω) hK hz φ hφ r hr

end

/-! ## The weighted Itô formula -/

section
variable {f : ℝ → Vec d → ℝ} {X Z b : ℝ≥0 → Ω → Vec d}
    {σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ} {A : ℝ≥0 → Ω → ℝ}

def generator (j : C12 f) (X Z b : ℝ≥0 → Ω → Vec d)
    (σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ) (u : ℝ≥0) (ω : Ω) :=
  eval j.timeD X Z u ω +
    (∑ i, b u ω i * eval (j.grad i) X Z u ω) +
    (1/2) * ∑ i, ∑ l, cov (row σ i) (row σ l) u ω * eval (j.hess i l) X Z u ω

def driver (j : C12 f) (X Z : ℝ≥0 → Ω → Vec d)
    (σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ) (r : Fin q) (u : ℝ≥0) (ω : Ω) :=
  ∑ i, σ u ω i r * eval (j.grad i) X Z u ω

def weight (A : ℝ≥0 → Ω → ℝ) (D : Field d) (X Z : ℝ≥0 → Ω → Vec d) (u : ℝ≥0) (ω : Ω) :=
  A u ω * eval D X Z u ω

def frozen (f : ℝ → Vec d → ℝ) (X Z : ℝ≥0 → Ω → Vec d) (A : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range (2^n), A (node T n k) ω *
    (f (node T n (k+1)) (X (node T n (k+1)) ω + Z (node T n k) ω) -
     f (node T n k) (X (node T n k) ω + Z (node T n k) ω))

def tSum (j : C12 f) (X Z : ℝ≥0 → Ω → Vec d) (A : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (n : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range (2^n), A (node T n k) ω *
    θ j X Z (node T n k) (node T n (k+1)) ω * (mesh T n : ℝ)

def hSum (j : C12 f) (X Z : ℝ≥0 → Ω → Vec d) (A : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (i l : Fin d) (n : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range (2^n), (A (node T n k) ω * η j X Z i l (node T n k) (node T n (k+1)) ω) *
    (diff (axis X i) (node T n k) (node T n (k+1)) ω *
     diff (axis X l) (node T n k) (node T n (k+1)) ω)

theorem frozen_split (j : C12 f) (X Z : ℝ≥0 → Ω → Vec d) (A : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    frozen f X Z A T n ω = tSum j X Z A T n ω +
      (∑ i, leftGain T (weight A (j.grad i) X Z) (axis X i) n ω) +
      (1/2) * ∑ i, ∑ l, hSum j X Z A T i l n ω := by
  unfold frozen tSum leftGain sumLeft hSum
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d))) (t := Finset.range (2^n))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d))) (t := Finset.range (2^n))]
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [expansion j, node_step, mul_add, mul_add, mul_left_comm _ (1/2 : ℝ)]
  simp only [Finset.mul_sum,weight,diff,mul_assoc]

variable [IsProbabilityMeasure P] {h : IsBrownianVec W F P}

theorem driver_bl (j : C12 f) (p : ItoProcess h T X b σ) (z : Shift F T Z)
    (r : Fin q) : BoundedLeft F T (driver j X Z σ r) :=
  bl_sum _ (fun i _ => bl_mul ((p i).vol r) (eval_bl p z (j.grad i)))

theorem time_limit (j : C12 f) (p : ItoProcess h T X b σ) (z : Shift F T Z)
    (ha : BoundedLeft F T A) :
    Lim P (tSum j X Z A T) (fun ω => ∫ u, weight A j.timeD X Z u ω ∂dt T) := by
  refine Lim.of_ae (ae_of_all _ fun ω => ?_)
  have hb := bl_mul ha (eval_bl p z j.timeD)
  obtain ⟨C,hC⟩ := hb.bound
  have h₁ := sample_limit (A := fun u => weight A j.timeD X Z u ω)
    (fun n k => weight A j.timeD X Z (node T n k) ω)
    (integrable_const (μ := dt T) (1 : ℝ)) ((norm_nonneg _).trans (hC 0 zero_le ω))
    (fun n k hk => hC _ (node_le n hk.le) ω)
    (fun u hu => (hb.leftCont ω u hu).tendsto.comp (ends_limit hu).1)
  simp only [setIntegral_const, Measure.real,time_Ioc,node_step,ENNReal.toReal_ofReal
    (mesh _ _).coe_nonneg,smul_eq_mul,mul_one] at h₁
  have h₂ := tiny_dt (T := T) (v := fun n _ => (mesh T n : ℝ))
    (tiny_weight (theta_tiny j p z ω) ha ω) (C := 1) zero_le_one
    (fun n _ _ => by simp)
  rw [← add_zero (∫ u, weight A j.timeD X Z u ω ∂dt T)]
  refine (h₁.add h₂).congr fun n => ?_
  rw [tSum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by unfold weight; ring

theorem hess_limit (j : C12 f) (p : ItoProcess h T X b σ) (z : Shift F T Z)
    (ha : BoundedLeft F T A) (i l : Fin d) :
    Lim P (hSum j X Z A T i l) (fun ω => ∫ u, weight A (j.hess i l) X Z u ω *
      cov (row σ i) (row σ l) u ω ∂dt T) := by
  refine (p i).perturbed (p l) (bl_mul ha (eval_bl p z (j.hess i l)))
    (D := fun n k ω => A (node T n k) ω * η j X Z i l (node T n k) (node T n (k+1)) ω) ?_
  intro ω
  simpa only [mul_sub] using tiny_weight (eta_tiny j p z ω i l) ha ω

theorem vec_sum (h : IsBrownianVec W F P)
    {H : Fin d → Fin q → ℝ≥0 → Ω → ℝ} (hh : ∀ i r, BoundedLeft F T (H i r)) :
    itoIntVec h T (fun r u ω => ∑ i, H i r u ω) = ∑ i, itoIntVec h T (H i) := by
  unfold itoIntVec
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => ito_sum _ _ fun i _ => hh i r

theorem driver_sum (j : C12 f) (p : ItoProcess h T X b σ) (z : Shift F T Z)
    (ha : BoundedLeft F T A) :
    ⇑(itoIntVec h T (fun r u ω => A u ω * driver j X Z σ r u ω)) =ᵐ[P]
      fun ω => ∑ i, itoIntVec h T
        (fun r u ω => weight A (j.grad i) X Z u ω * row σ i r u ω) ω := by
  let H := fun i r u ω => weight A (j.grad i) X Z u ω * row σ i r u ω
  have hh (i r) : BoundedLeft F T (H i r) :=
    bl_mul (bl_mul ha (eval_bl p z (j.grad i))) ((p i).vol r)
  have he : (fun r u ω => A u ω * driver j X Z σ r u ω) = fun r u ω => ∑ i, H i r u ω := by
    funext r u ω
    rw [driver,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold H weight row; ring
  rw [he,vec_sum h hh]
  exact Lp.coeFn_fun_finsetSum _ _

theorem generator_sum (j : C12 f) (p : ItoProcess h T X b σ) (z : Shift F T Z)
    (ha : BoundedLeft F T A) (ω : Ω) :
    (∫ u, A u ω * generator j X Z b σ u ω ∂dt T) =
      (∫ u, weight A j.timeD X Z u ω ∂dt T) +
      (∑ i, ∫ u, weight A (j.grad i) X Z u ω * axis b i u ω ∂dt T) +
      (1/2) * ∑ i, ∑ l, ∫ u, weight A (j.hess i l) X Z u ω * cov (row σ i) (row σ l) u ω ∂dt T := by
  let D := fun i u => weight A (j.grad i) X Z u ω * axis b i u ω
  let H := fun i l u => weight A (j.hess i l) X Z u ω * cov (row σ i) (row σ l) u ω
  have ht : Integrable (fun u => weight A j.timeD X Z u ω) (dt T) :=
    bl_integrable (bl_mul ha (eval_bl p z j.timeD)) ω
  have hd (i) : Integrable (D i) (dt T) :=
    bl_integrable (bl_mul (bl_mul ha (eval_bl p z (j.grad i))) (p i).drift) ω
  have hh (i l) : Integrable (H i l) (dt T) := bl_integrable
    (bl_mul (bl_mul ha (eval_bl p z (j.hess i l))) (bl_cov (p i).vol (p l).vol)) ω
  have hhi (i) : Integrable (fun u => ∑ l, H i l u) (dt T) := integrable_finsetSum _ fun l _ => hh i l
  have he : (fun u => A u ω * generator j X Z b σ u ω) =
      fun u => weight A j.timeD X Z u ω + (∑ i, D i u) + (1/2) * ∑ i, ∑ l, H i l u := by
    funext u
    simp only [generator,mul_add,mul_left_comm (A u ω) (1/2 : ℝ), Finset.mul_sum,D,H,axis,weight]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  rw [he,integral_add (f := fun u => weight A j.timeD X Z u ω + ∑ i, D i u) (ht.add (integrable_finsetSum _ fun i _ => hd i))
    ((integrable_finsetSum _ fun i _ => hhi i).const_mul _),
    integral_add ht (integrable_finsetSum _ fun i _ => hd i),
    integral_const_mul,integral_finsetSum _ (fun i _ => hd i),
    integral_finsetSum _ (fun i _ => hhi i)]
  congr 2
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun l _ => hh i l)

theorem weighted_ito (j : C12 f) (p : ItoProcess h T X b σ) (z : Shift F T Z)
    (ha : BoundedLeft F T A) :
    Lim P (frozen f X Z A T)
      (fun ω => (∫ u, A u ω * generator j X Z b σ u ω ∂dt T) +
        itoIntVec h T (fun r u ω => A u ω * driver j X Z σ r u ω) ω) := by
  have gl := Lim.sum Finset.univ (fun i => (p i).linear (bl_mul ha (eval_bl p z (j.grad i))))
  have hl := Lim.sum Finset.univ fun i => Lim.sum Finset.univ fun l => hess_limit j p z ha i l
  refine (((time_limit j p z ha).add gl).add (hl.scale (1/2))).congr
    (fun n => ae_of_all _ fun ω => (frozen_split j X Z A T n ω).symm) ?_
  filter_upwards [driver_sum j p z ha] with ω he
  rw [he,generator_sum j p z ha,Finset.sum_add_distrib]
  unfold weight
  ring

end

section
variable [IsProbabilityMeasure P] {h : IsBrownianVec W F P} {f : ℝ → Vec d → ℝ}
  {X Z b : ℝ≥0 → Ω → Vec d} {σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ}

theorem ItoProcess.short (p : ItoProcess h T X b σ) (ht : t ≤ T) : ItoProcess h t X b σ :=
  fun i => ⟨fun _ hu => (p i).adapted _ (hu.trans ht),(p i).cont,
    bl_short (p i).drift ht,fun r => bl_short ((p i).vol r) ht,
    fun _ hu => (p i).equation _ (hu.trans ht)⟩

theorem Shift.short (z : Shift F T Z) (ht : t ≤ T) : Shift F t Z :=
  ⟨fun _ hu => z.adapted _ (hu.trans ht),fun ω u hu => z.left ω u ⟨hu.1,hu.2.trans ht⟩,
    fun ω => by obtain ⟨K,hK,hz⟩ := z.compact ω; exact ⟨K,hK,fun u hu => hz u (hu.trans ht)⟩⟩

theorem unweighted (j : C12 f) (p : ItoProcess h T X b σ) (z : Shift F T Z) :
    Lim P (frozen f X Z (fun _ _ => 1) T)
      (fun ω => (∫ u, generator j X Z b σ u ω ∂dt T) + itoIntVec h T (driver j X Z σ) ω) := by
  simpa only [one_mul] using weighted_ito j p z (bl_one F T)

/-- The multivariate Itô identity. The zero shift evaluates all fields at X. -/
theorem ito_formula (j : C12 f) (p : ItoProcess h T X b σ) :
    (fun ω => f T (X T ω) - f 0 (X 0 ω)) =ᵐ[P] fun ω =>
      (∫ u, generator j X 0 b σ u ω ∂dt T) + itoIntVec h T (driver j X 0 σ) ω := by
  refine Lim.unique (Lim.of_ae (ae_of_all _ fun ω => ?_)) (unweighted j p (shift_zero F T))
  refine tendsto_const_nhds.congr fun n => ?_
  simp only [frozen,Pi.zero_apply,add_zero,one_mul]
  rw [Finset.sum_range_sub (f := fun i => f (node T n i) (X (node T n i) ω))]
  simp

theorem bl_add {U V : ℝ≥0 → Ω → ℝ} (hu : BoundedLeft F T U) (hv : BoundedLeft F T V) :
    BoundedLeft F T (fun s ω => U s ω + V s ω) := by
  obtain ⟨C,hC⟩ := hu.bound
  obtain ⟨D,hD⟩ := hv.bound
  exact ⟨fun s hs => (hu.adapted s hs).add (hv.adapted s hs),
    fun ω s hs => (hu.leftCont ω s hs).add (hv.leftCont ω s hs), C+D,
    fun s hs ω => (norm_add_le _ _).trans (add_le_add (hC s hs ω) (hD s hs ω))⟩

theorem generator_bl (j : C12 f) (p : ItoProcess h T X b σ) (z : Shift F T Z) :
    BoundedLeft F T (generator j X Z b σ) :=
  bl_add (bl_add (eval_bl p z j.timeD)
    (bl_sum _ fun i _ => bl_mul (p i).drift (eval_bl p z (j.grad i))))
    (bl_mul (H := fun _ _ => 1/2)
      ⟨fun _ _ => measurable_const,fun _ _ _ => continuousWithinAt_const,1,by norm_num⟩
      (bl_sum _ fun i _ => bl_sum _ fun l _ => bl_mul (bl_cov (p i).vol (p l).vol)
        (eval_bl p z (j.hess i l))))

def dynkin (j : C12 f) (T : ℝ≥0) (X b : ℝ≥0 → Ω → Vec d)
    (σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ) (t : ℝ≥0) (ω : Ω) :=
  f (↑(min t T) : ℝ) (X (min t T) ω) - f 0 (X 0 ω) -
    ∫ u, generator j X 0 b σ u ω ∂dt (min t T)

theorem gain_mean (h : IsBrownianVec W F P) {U : Fin q → ℝ≥0 → Ω → ℝ}
    (hu : ∀ r, BoundedLeft F T (U r)) (t : ℝ≥0) :
    (∫ ω, processVec h T U t ω ∂P) = 0 := by
  rw [integral_congr_ae (gain_stop h hu t),
    integral_congr_ae (gain_ae h hu (min_le_right t T))]
  exact vec_mean h fun r => (bl_short (hu r) (min_le_right t T)).pred

theorem dynkin_martingale (j : C12 f) (p : ItoProcess h T X b σ) :
    Martingale (dynkin j T X b σ) F P ∧ ∀ t, (∫ ω, dynkin j T X b σ t ω ∂P) = 0 := by
  have hv := driver_bl j p (shift_zero F T)
  have he (t : ℝ≥0) : processVec h T (driver j X 0 σ) t =ᵐ[P] dynkin j T X b σ t := by
    have ht := min_le_right t T
    refine (gain_stop h hv t).trans ((gain_ae h hv ht).trans ?_)
    filter_upwards [ito_formula j (p.short ht)] with ω hw
    unfold dynkin
    rw [hw,add_sub_cancel_left]
    rfl
  refine ⟨(vec_martingale h (fun r => (hv r).pred)).congr ?_ he,
    fun t => (integral_congr_ae (he t).symm).trans (gain_mean h hv t)⟩
  intro t
  have hs := min_le_right t T
  have hm := j.cont.measurable
  have hi := bl_time (bl_short (generator_bl j p (shift_zero F T)) hs)
  exact (((hm.comp (measurable_const.prodMk (p.adapted hs))).sub
      (hm.comp (measurable_const.prodMk ((p.adapted zero_le).mono (F.mono zero_le) le_rfl)))).sub
    hi).stronglyMeasurable.mono (F.mono (min_le_left t T))

/-- With the terminal atom included, the pairing is the terminal test minus
the weighted forward increments. Its Brownian term has zero mean. -/
theorem bellman_diffusion (j : C12 f) (p : ItoProcess h T X b σ)
    {δ : ℝ≥0 → Ω → ℝ} (ha : BoundedLeft F T δ) {τ : Ω → ℝ≥0} (ht : Stopping F τ) :
    let A := stop τ δ
    let E := fun ω => A T ω * f T (X T ω)
    let M := itoIntVec h T (fun r u ω => A u ω * driver j X 0 σ r u ω)
    Lim P (fun n ω => E ω - leftGain T A (fun u ω => f u (X u ω)) n ω)
      (fun ω => E ω - (∫ u, A u ω * generator j X 0 b σ u ω ∂dt T) - M ω) ∧
      (∫ ω, M ω ∂P) = 0 := by
  have hw := ha.stop ht
  have hi := weighted_ito j p (shift_zero F T) hw
  dsimp only
  refine ⟨((Lim.const (fun ω => stop τ δ T ω * f T (X T ω)) P).sub hi).congr
    (fun n => ae_of_all _ fun ω => by simp [frozen,leftGain,sumLeft])
    (ae_of_all _ fun ω => by dsimp only; rw [← sub_sub]; rfl),?_⟩
  exact vec_mean h fun r => (bl_mul hw (driver_bl j p (shift_zero F T) r)).pred

end

/-! ## Scalar specialization -/

section

structure ScalarC12 (f : ℝ → ℝ → ℝ) where
  dtf : ℝ → ℝ → ℝ
  dx : ℝ → ℝ → ℝ
  dxx : ℝ → ℝ → ℝ
  cont : Continuous (Function.uncurry f)
  regular : ∀ g ∈ ({dtf, dx, dxx} : Set (ℝ → ℝ → ℝ)),
    Continuous (Function.uncurry g) ∧ ∃ C, ∀ t x, ‖g t x‖ ≤ C
  time_deriv : ∀ t x, HasDerivAt (fun s => f s x) (dtf t x) t
  deriv : ∀ t x, HasDerivAt (f t) (dx t x) x
  second : ∀ t x, HasDerivAt (dx t) (dxx t x) x

variable {f : ℝ → ℝ → ℝ}

def liftField (g : ℝ → ℝ → ℝ)
    (hg : Continuous (Function.uncurry g) ∧ ∃ C, ∀ t x, ‖g t x‖ ≤ C) : Field 1 where
  val t x := g t (x 0)
  cont := hg.1.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
  bound := by obtain ⟨C,hC⟩ := hg.2; exact ⟨C, fun t x => hC t (x 0)⟩

def ScalarC12.lift (j : ScalarC12 f) : C12 (d := 1) (fun t x => f t (x 0)) where
  timeD := liftField j.dtf (j.regular _ (by simp))
  grad _ := liftField j.dx (j.regular _ (by simp))
  hess _ _ := liftField j.dxx (j.regular _ (by simp))
  cont := j.cont.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
  time_deriv t x := j.time_deriv t (x 0)
  space_deriv t x v r := by
    have ha := ((hasDerivAt_id' r).mul_const (v 0)).const_add (x 0)
    simpa only [lin,Fin.sum_univ_one,liftField,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Function.comp_def,one_mul] using! (j.deriv t (x 0 + r * v 0)).comp r ha
  space_second t x v r := by
    have ha := ((hasDerivAt_id' r).mul_const (v 0)).const_add (x 0)
    simpa only [lin,quad,Fin.sum_univ_one,liftField,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Function.comp_def,one_mul,mul_assoc] using!
      ((j.second t (x 0 + r * v 0)).comp r ha).mul_const (v 0)

theorem ito_formula_one [IsProbabilityMeasure P] {h : IsBrownianVec W F P}
    {X b : ℝ≥0 → Ω → ℝ} {σ : Fin q → ℝ≥0 → Ω → ℝ}
    (j : ScalarC12 f) (p : Component h T X b σ) :
    (fun ω => f T (X T ω) - f 0 (X 0 ω)) =ᵐ[P] fun ω =>
      (∫ u, j.dtf u (X u ω) + b u ω * j.dx u (X u ω) +
        (1/2) * ((∑ r, σ r u ω ^2) * j.dxx u (X u ω)) ∂dt T) +
      itoIntVec h T (fun r u ω => σ r u ω * j.dx u (X u ω)) ω := by
  have hp : ItoProcess h T (d := 1) (fun t ω _ => X t ω) (fun t ω _ => b t ω)
      (fun t ω _ r => σ r t ω) := fun _ => p
  have he := ito_formula j.lift hp
  unfold driver at he
  simpa only [generator,eval,row,cov,Fin.sum_univ_one,Pi.zero_apply,add_zero,sq,
    ScalarC12.lift,liftField] using! he

end

/-- Expected Bellman pairing. The terminal weight times the payoff must be
integrable, which holds in particular for bounded tests. -/
theorem bellman_mean [IsProbabilityMeasure P] {h : IsBrownianVec W F P}
    {f : ℝ → Vec d → ℝ} {X b : ℝ≥0 → Ω → Vec d} {σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ}
    (j : C12 f) (p : ItoProcess h T X b σ) {δ : ℝ≥0 → Ω → ℝ}
    (ha : BoundedLeft F T δ) {τ : Ω → ℝ≥0} (ht : Stopping F τ)
    (hi : Integrable (fun ω => stop τ δ T ω * f T (X T ω)) P)
    {L : Ω → ℝ} (hl : Lim P (fun n ω => stop τ δ T ω * f T (X T ω) -
      leftGain T (stop τ δ) (fun u ω => f u (X u ω)) n ω) L) :
    (∫ ω, L ω ∂P) = ∫ ω, stop τ δ T ω * f T (X T ω) -
      (∫ u, stop τ δ u ω * generator j X 0 b σ u ω ∂dt T) ∂P := by
  obtain ⟨he,hm⟩ := bellman_diffusion j p ha ht
  have hd := bl_mul (ha.stop ht) (generator_bl j p (shift_zero F T))
  have hh : Integrable (fun ω => ∫ u, stop τ δ u ω * generator j X 0 b σ u ω ∂dt T) P :=
    (area_mem (P := P) hd zero_le le_rfl).integrable (by norm_num)
  rw [integral_congr_ae (hl.unique he)]
  exact (integral_sub (hi.sub hh) ((Lp.memLp _).integrable (by norm_num))).trans
    (by rw [hm,sub_zero]; rfl)

/-! ## Finite-activity jumps

Freeze the pre-jump displacement at the left endpoint. A jump at a grid
point is therefore charged to the next cell, except for the terminal jump,
which is accounted for separately. No stopping-time substitution in an
almost sure fixed-time formula is needed.
-/

section

open JumpProcess

def before (D : Dynamics Ω (Vec d) T) (s : ℝ≥0) (ω : Ω) := (D.path ω).pre s
def after (D : Dynamics Ω (Vec d) T) (s : ℝ≥0) (ω : Ω) := (D.path ω).post s

theorem before_shift {D : Dynamics Ω (Vec d) T} (J : JumpLaw P F D) :
    Shift F T (before D) := by
  have hp : IsStronglyPredictable F (before D) := J.pre.stronglyMeasurable
  refine ⟨fun u _ => (hp.stronglyAdapted u).measurable,?_,?_⟩
  · intro ω u _
    let L := D.path ω
    have he : ∀ᶠ v : ℝ≥0 in 𝓝 u, ∀ r ∈ L.times, r < u → r < (v : ℝ) := by
      rw [eventually_all_finset]
      intro r _
      by_cases hr : r < u
      · exact (NNReal.continuous_coe.continuousAt.eventually (eventually_gt_nhds hr)).mono
          fun _ h _ => h
      exact Eventually.of_forall fun _ h => (hr h).elim
    refine (continuousWithinAt_const (b := L.pre u)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v hv h
    rcases (show v ≤ u from h).eq_or_lt with rfl|h'
    · rfl
    have h' : (v : ℝ) < u := h'
    exact (L.off v (fun m => (hv v m h').false)).symm.trans
      (L.gap v u h' (fun r hr hru => (hv r hr hru.2).asymm hru.1)).symm
  · intro ω
    let L := D.path ω
    refine ⟨insert (L.post 0) (L.post '' (L.times : Set ℝ)),
      ((L.times.finite_toSet.image L.post).insert _).isCompact,?_⟩
    intro u _
    change L.pre u ∈ _
    rcases eq_or_ne u 0 with rfl|hu
    · have he := L.off 0 (fun m => (L.window _ m).1.false)
      simp [he]
    let S := L.times.filter (· < (u : ℝ))
    by_cases hs : S.Nonempty
    · let r := S.max' hs
      obtain ⟨hr,hr'⟩ := Finset.mem_filter.mp (S.max'_mem hs)
      right
      refine ⟨r,hr,(L.gap r u hr' ?_).symm⟩
      exact fun v hv hv' => hv'.1.not_ge (Finset.le_max' S _ (Finset.mem_filter.mpr ⟨hv,hv'.2⟩))
    · left
      exact L.gap 0 u (NNReal.coe_pos.mpr (pos_of_ne_zero hu))
        fun v hv hv' => hs ⟨v,Finset.mem_filter.mpr ⟨hv,hv'.2⟩⟩

variable {S : Type*} {R : ℝ}

theorem path_pre_sum (L : Path S R) (g : S → ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ R) :
    g (L.pre x) - g (L.post 0) =
      ∑ r ∈ L.times, if r < x then g (L.post r) - g (L.pre r) else 0 := by
  have he := (L.chain (φ := fun _ => g) (d := fun _ _ => 0)
    (fun _ _ _ _ _ _ => by simp) hx hx').2
  simp only [integral_zero,zero_add,Path.upto,Finset.sum_filter,Path.inc] at he
  by_cases h : x ∈ L.times
  · have aux : (∑ r ∈ L.times, if r ≤ x then g (L.post r) - g (L.pre r) else 0) =
        (∑ r ∈ L.times, if r < x then g (L.post r) - g (L.pre r) else 0) +
        (g (L.post x) - g (L.pre x)) := by
      rw [← Finset.sum_ite_eq' L.times x (fun r => g (L.post r) - g (L.pre r)) |>.trans
        (ite_eq_left h), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rcases lt_trichotomy r x with hr|rfl|hr
      · simp [hr,hr.le,hr.ne]
      · simp
      · simp [hr.not_ge,hr.not_gt,hr.ne']
    linarith
  · rw [← L.off x h,he]
    exact Finset.sum_congr rfl fun r hr => by
      have hn : r ≠ x := fun e => h (e ▸ hr)
      simp [le_iff_lt_or_eq,hn]

def jumpCell (r : ℝ) (g : ℝ≥0 → ℝ) (s t : ℝ≥0) :=
  (if r < (t : ℝ) then g t else 0) - (if r < (s : ℝ) then g t else 0)

theorem jump_cell_limit {r : ℝ} (hr : 0 < r) (hr' : r ≤ T)
    (g : ℝ≥0 → ℝ) (hg : Continuous g) :
    Tendsto (fun n => ∑ i ∈ Finset.range (2^n),
      jumpCell r g (node T n i) (node T n (i+1))) atTop
        (𝓝 (if r < (T : ℝ) then g r.toNNReal else 0)) := by
  rcases hr'.eq_or_lt with rfl|hs
  · simp only [lt_self_iff_false,ite_false]
    refine tendsto_const_nhds.congr fun n => Eq.symm (Finset.sum_eq_zero fun i hi => ?_)
    have h := Finset.mem_range.mp hi
    simp [jumpCell,(NNReal.coe_le_coe.mpr (node_le (T := T) n h)).not_gt,
      (NNReal.coe_le_coe.mpr (node_le (T := T) n h.le)).not_gt]
  rw [ite_eq_left hs]
  have hc (n : ℕ) : ∃ i < 2^n, (node T n i : ℝ) ≤ r ∧ r < node T n (i+1) := by
    have aux (k : ℕ) (hk : r < node T n k) :
        ∃ i < k, (node T n i : ℝ) ≤ r ∧ r < node T n (i+1) := by
      induction k with
      | zero => simp [hr.not_gt] at hk
      | succ k ih =>
        rcases lt_or_ge r (node T n k) with h|h
        · obtain ⟨i,hi,he⟩ := ih h
          exact ⟨i,Nat.lt_succ_of_lt hi,he⟩
        exact ⟨k,Nat.lt_succ_self k,h,hk⟩
    exact aux _ (by simpa using hs)
  choose k hk ha hb using hc
  have hl : Tendsto (fun n => node T n (k n+1)) atTop (𝓝 r.toNNReal) := by
    apply NNReal.tendsto_coe.mp
    rw [Real.coe_toNNReal _ hr.le]
    have hu : Tendsto (fun n => r + mesh T n) atTop (𝓝 r) := by
      simpa using (mesh_limit T).const_add r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => (hb n).le) fun n => by linarith [ha n,node_step T n (k n)]
  refine (hg.continuousAt.tendsto.comp hl).congr fun n => ?_
  rw [Finset.sum_eq_single_of_mem (k n) (Finset.mem_range.mpr (hk n))]
  · simp [jumpCell,(ha n).not_gt,hb n]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h|h
    · have hu := (NNReal.coe_le_coe.mpr (node_mono T n h)).trans (ha n)
      have hv := (NNReal.coe_le_coe.mpr (node_mono T n h.le)).trans (ha n)
      simp [jumpCell,hu.not_gt,hv.not_gt]
    · have hu := (hb n).trans_le (NNReal.coe_le_coe.mpr (node_mono T n h))
      have hv := hu.trans_le (NNReal.coe_le_coe.mpr (node_mono T n (Nat.le_succ _)))
      simp [jumpCell,hu,hv]

theorem jump_frozen_limit (L : Path S R) (hT : (T : ℝ) ≤ R)
    (g : ℝ≥0 → S → ℝ) (hg : ∀ x, Continuous (fun u => g u x)) :
    Tendsto (fun n => ∑ i ∈ Finset.range (2^n),
      (g (node T n (i+1)) (L.pre (node T n i)) - g (node T n i) (L.pre (node T n i))))
      atTop (𝓝 (g T (L.post T) - g 0 (L.post 0) -
        ∑ r ∈ L.upto T, (g r.toNNReal (L.post r) - g r.toNNReal (L.pre r)))) := by
  let D := fun r u => g u (L.post r) - g u (L.pre r)
  let Y := fun u : ℝ≥0 => g u (L.pre u)
  have hi (r) (hr : r ∈ L.times) :
      Tendsto (fun n => ∑ i ∈ Finset.range (2^n), jumpCell r (D r) (node T n i) (node T n (i+1)))
        atTop (𝓝 (if r < (T : ℝ) then D r r.toNNReal else 0)) := by
    by_cases h : r ≤ (T : ℝ)
    · exact jump_cell_limit (L.window r hr).1 h _ ((hg _).sub (hg _))
    rw [ite_eq_right (not_lt.mpr (not_le.mp h).le)]
    refine tendsto_const_nhds.congr fun n => Eq.symm (Finset.sum_eq_zero fun i hi => ?_)
    have hn := Finset.mem_range.mp hi
    have h₁ := (NNReal.coe_le_coe.mpr (node_le (T := T) n hn)).trans (not_le.mp h).le
    have h₂ := (NNReal.coe_le_coe.mpr (node_le (T := T) n hn.le)).trans (not_le.mp h).le
    simp [jumpCell,h₁.not_gt,h₂.not_gt]
  have lim := (tendsto_const_nhds (x := Y T - Y 0)).sub (tendsto_finsetSum L.times hi)
  have he : (g T (L.post T) - g 0 (L.post 0) - ∑ r ∈ L.upto T, D r r.toNNReal) =
      Y T - Y 0 - ∑ r ∈ L.times, if r < (T : ℝ) then D r r.toNNReal else 0 := by
    have e := path_pre_sum L (g T) T.coe_nonneg hT
    have e' := (L.chain (φ := fun _ => g T) (d := fun _ _ => 0)
      (fun _ _ _ _ _ _ => by simp) T.coe_nonneg hT).2
    simp only [integral_zero,zero_add,Path.upto,Finset.sum_filter,Path.inc] at e'
    have e0 := L.off 0 (fun m => (L.window _ m).1.false)
    simp only [Path.upto,Finset.sum_filter,Y,NNReal.coe_zero,← e0]
    have aux : (∑ r ∈ L.times, if r ≤ (T : ℝ) then D r r.toNNReal else 0) -
        (∑ r ∈ L.times, if r < (T : ℝ) then D r r.toNNReal else 0) =
        (∑ r ∈ L.times, if r ≤ (T : ℝ) then g T (L.post r) - g T (L.pre r) else 0) -
        (∑ r ∈ L.times, if r < (T : ℝ) then g T (L.post r) - g T (L.pre r) else 0) := by
      rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rcases lt_trichotomy r (T : ℝ) with h|rfl|h
      · simp [h,h.le]
      · simp [D]
      · simp [h.not_ge,h.not_gt]
    linarith
  rw [he]
  refine lim.congr fun n => ?_
  have tel : Y T - Y 0 =
      ∑ i ∈ Finset.range (2^n), (Y (node T n (i+1)) - Y (node T n i)) := by
    rw [Finset.sum_range_sub (f := fun i => Y (node T n i))]; simp
  rw [tel,Finset.sum_comm (s := L.times),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi'
  have hle := Finset.mem_range.mp hi'
  let a := node T n i
  let b := node T n (i+1)
  have ha := path_pre_sum L (g b) a.coe_nonneg
    ((NNReal.coe_le_coe.mpr (node_le n hle.le)).trans hT)
  have hb := path_pre_sum L (g b) b.coe_nonneg
    ((NNReal.coe_le_coe.mpr (node_le n hle)).trans hT)
  unfold jumpCell D
  rw [Finset.sum_sub_distrib,← hb,← ha]
  unfold Y
  ring

variable [IsProbabilityMeasure P] {h : IsBrownianVec W F P} {f : ℝ → Vec d → ℝ}
  {X b : ℝ≥0 → Ω → Vec d} {σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ}
  {D : Dynamics Ω (Vec d) (T : ℝ)}

def mark (f : ℝ → Vec d → ℝ) (X : ℝ≥0 → Ω → Vec d)
    (D : Dynamics Ω (Vec d) (T : ℝ)) : Mark Ω (Vec d) :=
  fun ω r y => f r (X r.toNNReal ω + y) - f r (X r.toNNReal ω + (D.path ω).pre r)

def jumpDynkin (j : C12 f) (X b : ℝ≥0 → Ω → Vec d)
    (σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ) (D : Dynamics Ω (Vec d) (T : ℝ))
    (t : ℝ≥0) (ω : Ω) :=
  f (↑(min t T) : ℝ) (X (min t T) ω + after D (min t T) ω) - f 0 (X 0 ω + after D 0 ω) -
    (∫ u, generator j X (before D) b σ u ω ∂dt (min t T)) - D.compensator (mark f X D) t ω

theorem jump_ito (j : C12 f) (p : ItoProcess h T X b σ) (J : JumpLaw P F D) (t : ℝ≥0) :
    jumpDynkin j X b σ D t =ᵐ[P] fun ω =>
      processVec h T (driver j X (before D) σ) t ω + D.compensated (mark f X D) t ω := by
  have z := before_shift J
  have hs := min_le_right t T
  have hw := unweighted j (p.short hs) (z.short hs)
  let G := fun (u : ℝ≥0) ω => f u (X u ω + after D u ω)
  have hl : Lim P (frozen f X (before D) (fun _ _ => 1) (min t T))
      (fun ω => G (min t T) ω - G 0 ω - D.jumps (mark f X D) t ω) := by
    refine Lim.of_ae (ae_of_all _ fun ω => ?_)
    let g := fun (u : ℝ≥0) (x : Vec d) => f u (X u ω + x)
    have hg (x) : Continuous (fun u => g u x) := j.cont.comp (NNReal.continuous_coe.prodMk
      ((p.cont ω).add continuous_const))
    have e := jump_frozen_limit (D.path ω) (NNReal.coe_le_coe.mpr hs) g hg
    have ee : (∑ r ∈ (D.path ω).upto (↑(min t T) : ℝ),
        (g r.toNNReal ((D.path ω).post r) - g r.toNNReal ((D.path ω).pre r))) =
        D.jumps (mark f X D) t ω := by
      unfold Dynamics.jumps JumpProcess.clock
      rw [← NNReal.coe_min]
      apply Finset.sum_congr rfl
      intro r hr
      have hpos := ((D.path ω).window r (Finset.mem_filter.mp hr).1).1
      simp only [g,mark,Real.coe_toNNReal _ hpos.le]
    rw [ee] at e
    simpa only [frozen,one_mul,NNReal.coe_zero,G,g,after,before] using e
  have hv := driver_bl j p z
  filter_upwards [hl.unique hw,gain_stop h hv t,gain_ae h hv hs] with ω he ha hb
  unfold jumpDynkin
  rw [ha,hb]
  simp only [G,Dynamics.compensated,Pi.sub_apply,NNReal.coe_zero] at he ⊢
  linarith

/-- A continuous Itô part plus a finite-activity marked displacement. The
compensator integrates the jump of the full test at the current diffusion
state. The two martingales need only share a filtration. -/
theorem jump_diffusion_dynkin (j : C12 f) (p : ItoProcess h T X b σ)
    (J : JumpLaw P F D) (had : Adapted F (after D)) (htest : Test F T (mark f X D)) :
    Martingale (jumpDynkin j X b σ D) F P ∧
      ∀ t, (∫ ω, jumpDynkin j X b σ D t ω ∂P) = 0 := by
  have z := before_shift J
  have hv := driver_bl j p z
  have hm := vec_martingale h (fun r => (hv r).pred)
  have hj := J.martingale htest
  refine ⟨(hm.add hj).congr ?_ (fun t => (jump_ito j p J t).symm),?_⟩
  · intro t
    have hg (u : ℝ≥0) (hu : u ≤ T) : Measurable[F u]
        (fun ω => f u (X u ω + after D u ω)) :=
      j.cont.measurable.comp (measurable_const.prodMk ((p.adapted hu).add (had u)))
    have hi := bl_time (bl_short (generator_bl j p z) (min_le_right t T))
    have hm' := ((hg _ (min_le_right t T)).sub
      ((hg 0 zero_le).mono (F.mono zero_le) le_rfl)).sub hi
    exact (hm'.stronglyMeasurable.mono (F.mono (min_le_left t T))).sub
      ((J.first _ htest).drift t)
  · intro t
    rw [integral_congr_ae (jump_ito j p J t),integral_add (hm.integrable t) (hj.integrable t),
      gain_mean h hv,zero_add]
    simp only [Dynamics.compensated,Pi.sub_apply]
    rw [integral_sub ((J.first _ htest).jump_int t) ((J.first _ htest).drift_int t),
      J.compensation htest,sub_self]

end

/-! ## Compensated drift convention

Writing dX = b dt + σ dW + d(J − ∫ c dt) amounts to using b − c for
the drift of the continuous part. Distributing the compensating drift
gives the usual first-order subtraction in the jump generator.
-/

section
open JumpProcess

def corrected (b c : ℝ≥0 → Ω → Vec d) (s : ℝ≥0) (ω : Ω) := b s ω - c s ω

variable {f : ℝ → Vec d → ℝ} {X b c Z : ℝ≥0 → Ω → Vec d}
    {σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ} {D : Dynamics Ω (Vec d) (T : ℝ)}

theorem corrected_generator (j : C12 f) (s : ℝ≥0) (ω : Ω) :
    generator j X Z (corrected b c) σ s ω =
      generator j X Z b σ s ω - ∑ i, c s ω i * eval (j.grad i) X Z s ω := by
  simp only [generator, corrected, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

def jumpRate (D : Dynamics Ω (Vec d) (T : ℝ)) (s : ℝ≥0) (ω : Ω) (i : Fin d) :=
  D.density (fun w r y => y i - (D.path w).pre r i) ω s

def compensatedDynkin (j : C12 f) (X b : ℝ≥0 → Ω → Vec d)
    (σ : ℝ≥0 → Ω → Fin d → Fin q → ℝ) (D : Dynamics Ω (Vec d) (T : ℝ))
    (t : ℝ≥0) (ω : Ω) :=
  f (↑(min t T) : ℝ) (X (min t T) ω + after D (min t T) ω) - f 0 (X 0 ω + after D 0 ω) -
    (∫ u, generator j X (before D) b σ u ω -
      (∑ i, jumpRate D u ω i * eval (j.grad i) X (before D) u ω) ∂dt (min t T)) -
    D.compensator (mark f X D) t ω

theorem compensated_dynkin [IsProbabilityMeasure P] {h : IsBrownianVec W F P}
    (j : C12 f) (p : ItoProcess h T X (corrected b (jumpRate D)) σ)
    (J : JumpLaw P F D) (had : Adapted F (after D)) (htest : Test F T (mark f X D)) :
    Martingale (compensatedDynkin j X b σ D) F P ∧
      ∀ t, (∫ ω, compensatedDynkin j X b σ D t ω ∂P) = 0 := by
  have he : compensatedDynkin j X b σ D =
      jumpDynkin j X (corrected b (jumpRate D)) σ D := by
    ext t ω
    simp only [compensatedDynkin,jumpDynkin,corrected_generator]
  rw [he]
  exact jump_diffusion_dynkin j p J had htest

end

end ItoFormula
end

#print axioms ItoFormula.brownian_variation
#print axioms ItoFormula.integral_variation
#print axioms ItoFormula.ito_formula
#print axioms ItoFormula.ito_formula_one
#print axioms ItoFormula.dynkin_martingale
#print axioms ItoFormula.weighted_ito
#print axioms ItoFormula.bellman_diffusion
#print axioms ItoFormula.ou_ito
#print axioms ItoFormula.ou_sde
#print axioms ItoFormula.ou_transition
#print axioms ItoFormula.ou_stationary
#print axioms ItoFormula.jump_ito
#print axioms ItoFormula.jump_diffusion_dynkin
#print axioms ItoFormula.bellman_mean
#print axioms ItoFormula.compensated_dynkin
#print axioms ItoFormula.ito_gaussian
#print axioms ItoFormula.ou_gaussian
#print axioms ItoFormula.ou_variance
