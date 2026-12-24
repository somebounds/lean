import Mathlib
import SomeBounds.Concentration.MartingaleConcentration

/-! Wald's identities. The information at time n contains observations with
indices strictly less than n. In particular, whether to take observation i
is known before seeing its value. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology ProbabilityTheory
namespace SomeBounds.Decoupling.Wald
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {X : ℕ → Ω → ℝ} {T : Ω → ℕ}

structure Draws (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  indep : iIndepFun X P
  law : ∀ i, IdentDistrib (X i) (X 0) P P

def past (h : Draws P X) : Filtration ℕ m where
  seq i := ⨆ j ∈ Set.Iio i, (inferInstance : MeasurableSpace ℝ).comap (X j)
  mono' := fun _ _ hij => iSup_mono fun _ => iSup_mono' fun hi => ⟨lt_of_lt_of_le hi hij,le_rfl⟩
  le' := fun _ => iSup_le fun j => iSup_le fun _ => (h.meas j).comap_le

def alive (T : Ω → ℕ) (i : ℕ) := {ω | i < T ω}

def stopped (T : Ω → ℕ) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ range n, (alive T i).indicator (Y i) ω

def total (T : Ω → ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω) :=
  ∑ i ∈ range (T ω), Y i ω

def truncated (T : Ω → ℕ) (n : ℕ) (ω : Ω) := ((min n (T ω) : ℕ) : ℝ)

lemma stopped_eq (T : Ω → ℕ) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    stopped T Y n ω = ∑ i ∈ range (min n (T ω)), Y i ω := by
  have e : (range n).filter (fun i => i < T ω) = range (min n (T ω)) := by
    ext i
    simp [lt_min_iff]
  rw [← e, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i < T ω <;> simp [alive, Set.indicator, h]

lemma stabilized (T : Ω → ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    ∀ᶠ n in atTop, stopped T Y n ω = total T Y ω := by
  filter_upwards [eventually_ge_atTop (T ω)] with n hn
  rw [stopped_eq,min_eq_right hn,total]

lemma tendsto_stopped (T : Ω → ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    Tendsto (fun n => stopped T Y n ω) atTop (𝓝 (total T Y ω)) :=
  tendsto_const_nhds.congr' ((stabilized T Y ω).mono fun _ e => e.symm)

variable (h : Draws P X) (stop : IsStoppingTime (past h) (fun ω => (T ω : WithTop ℕ)))
include stop

lemma alive_past (i : ℕ) : MeasurableSet[past h i] (alive T i) := by
  simpa only [alive,Nat.cast_withTop,WithTop.coe_lt_coe] using stop.measurableSet_gt i

lemma alive_meas (i : ℕ) : MeasurableSet (alive T i) :=
  (past h).le i _ (alive_past h stop i)

omit stop in
lemma fresh {i : ℕ} {U : Ω → ℝ} (mu : Measurable[past h i] U) {f : ℝ → ℝ}
    (mf : Measurable f) : IndepFun U (f ∘ X i) P := by
  have hd : Disjoint (Set.Iio i) ({i} : Set ℕ) := by simp
  have hi := indep_iSup_of_disjoint (fun j => (h.meas j).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).mp h.indep) hd
  have hu : IndepFun U (X i) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le hi mu.comap_le
      (le_iSup_of_le i (le_iSup_of_le (Set.mem_singleton i) le_rfl))
  exact hu.comp measurable_id mf

omit stop in
lemma masked (i : ℕ) {s : Set Ω} (hs : MeasurableSet[past h i] s)
    {f : ℝ → ℝ} (mf : Measurable f) :
    (∫ ω, s.indicator (f ∘ X i) ω ∂P) = P.real s * ∫ ω, f (X 0 ω) ∂P := by
  let v := s.indicator (fun _ => (1:ℝ))
  have mv : Measurable[past h i] v := measurable_const.indicator hs
  have id : ∀ ω, s.indicator (f ∘ X i) ω = v ω * (f ∘ X i) ω := by
    intro ω
    by_cases hw : ω ∈ s <;> simp [v,hw]
  simp_rw [id]
  erw [(fresh h mv mf).integral_fun_mul_eq_mul_integral
    (mv.mono ((past h).le i) le_rfl).aestronglyMeasurable
    (mf.comp (h.meas i)).aestronglyMeasurable, ((h.law i).comp mf).integral_eq]
  unfold v
  exact congrArg (fun a => a * ∫ ω, f (X 0 ω) ∂P) (integral_indicator_one ((past h).le i _ hs))

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma stopped_int {f : ℝ → ℝ} (mf : Measurable f)
    (hf : Integrable (f ∘ X 0) P) (n : ℕ) :
    Integrable (stopped T (fun i => f ∘ X i) n) P :=
  integrable_finsetSum _ fun i _ =>
    (((h.law i).comp mf).symm.integrable_snd hf).indicator (alive_meas h stop i)

lemma trunc_int (n : ℕ) : Integrable (truncated T n) P := by
  have e : truncated T n = stopped T (fun _ _ => 1) n := by
    funext ω
    simp [stopped_eq,truncated]
  rw [e]
  exact stopped_int h stop (f := fun _ => 1) measurable_const (integrable_const _) n

lemma count (n : ℕ) :
    (∫ ω, truncated T n ω ∂P) = ∑ i ∈ range n, P.real (alive T i) := by
  have e : truncated T n = fun ω => ∑ i ∈ range n, (alive T i).indicator (fun _ => (1:ℝ)) ω := by
    funext ω
    change truncated T n ω = stopped T (fun _ _ => 1) n ω
    simp [stopped_eq,truncated]
  rw [e,integral_finsetSum _ (fun i _ => (integrable_const _).indicator (alive_meas h stop i))]
  exact sum_congr rfl fun i _ => integral_indicator_one (alive_meas h stop i)

lemma mean {f : ℝ → ℝ} (mf : Measurable f) (hf : Integrable (f ∘ X 0) P) (n : ℕ) :
    (∫ ω, stopped T (fun i => f ∘ X i) n ω ∂P) =
      (∫ ω, truncated T n ω ∂P) * ∫ ω, f (X 0 ω) ∂P := by
  unfold stopped
  rw [integral_finsetSum _ (fun i _ =>
    (((h.law i).comp mf).symm.integrable_snd hf).indicator (alive_meas h stop i)),
    count h stop,sum_mul]
  exact sum_congr rfl fun i _ => masked h i (alive_past h stop i) mf

lemma trunc_limit (ht : Integrable (fun ω => (T ω:ℝ)) P) :
    Tendsto (fun n => ∫ ω, truncated T n ω ∂P) atTop (𝓝 (∫ ω, (T ω:ℝ) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n => (trunc_int h stop n).1) ht ?_ ?_
  · intro n
    refine ae_of_all P fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ truncated T n ω from Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (min_le_right _ _)
  · refine ae_of_all P fun ω => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (T ω)] with n hn
    simp [truncated,min_eq_right hn]

omit stop [IsProbabilityMeasure P] in
lemma integrable_limit {F : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ} (hi : ∀ n, Integrable (F n) P)
    (nn : ∀ n ω, 0 ≤ F n ω) (ub : ∀ n, (∫ ω, F n ω ∂P) ≤ C)
    (lim : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (g ω))) : Integrable g P := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).1) (ae_of_all P lim),?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all P fun ω =>
    ge_of_tendsto (lim ω) (Eventually.of_forall fun n => nn n ω))]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
  calc
    _ = ∫⁻ ω, liminf (fun i => ENNReal.ofReal (F i ω)) atTop ∂P :=
      lintegral_congr_ae (ae_of_all P fun ω => ((ENNReal.tendsto_ofReal (lim ω)).liminf_eq).symm)
    _ ≤ _ := lintegral_liminf_le' (fun n => (hi n).1.aemeasurable.ennreal_ofReal)
    _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le' <| .of_forall fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all P (nn n))]
      exact ENNReal.ofReal_le_ofReal (ub n)

/-- First identity, also proving integrability of the stopped sum. -/
theorem first (ht : Integrable (fun ω => (T ω:ℝ)) P) (hx : Integrable (X 0) P) :
    Integrable (total T X) P ∧
    (∫ ω, total T X ω ∂P) = (∫ ω, X 0 ω ∂P) * ∫ ω, (T ω:ℝ) ∂P := by
  let Y := fun i ω => |X i ω|
  have pos (n ω) : 0 ≤ stopped T Y n ω := by
    rw [stopped_eq]; exact sum_nonneg fun _ _ => abs_nonneg _
  have bound (n) : (∫ ω, stopped T Y n ω ∂P) ≤
      (∫ ω, (T ω:ℝ) ∂P) * ∫ ω, |X 0 ω| ∂P := by
    rw [show (∫ ω, stopped T Y n ω ∂P) = _ from
      mean h stop (f := abs) measurable_id.abs hx.abs n]
    exact mul_le_mul_of_nonneg_right (integral_mono (trunc_int h stop n) ht
      (fun ω => Nat.cast_le.mpr (min_le_right _ _))) (integral_nonneg fun _ => abs_nonneg _)
  have hi := integrable_limit (stopped_int h stop (f := abs) measurable_id.abs hx.abs)
    pos bound (tendsto_stopped T Y)
  have hn : ∀ n, Integrable (stopped T X n) P := stopped_int h stop (f := id) measurable_id hx
  have dom (n : ℕ) : ∀ᵐ ω ∂P, ‖stopped T X n ω‖ ≤ total T Y ω := by
    refine ae_of_all P fun ω => ?_
    rw [Real.norm_eq_abs,stopped_eq]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (min_le_right _ _)) (fun _ _ _ => abs_nonneg _))
  have lim : Tendsto (fun n => ∫ ω, stopped T X n ω ∂P) atTop (𝓝 (∫ ω, total T X ω ∂P)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (hn n).1) hi dom
      (ae_of_all P (tendsto_stopped T X))
  have it : Integrable (total T X) P :=
    hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hn n).1)
      (ae_of_all P (tendsto_stopped T X))) (ae_of_all P fun ω => by
        rw [Real.norm_eq_abs]; exact abs_sum_le_sum_abs _ _)
  refine ⟨it,tendsto_nhds_unique lim ?_⟩
  rw [mul_comm]
  exact ((trunc_limit h stop ht).mul_const _).congr'
    (Eventually.of_forall (fun n => (mean h stop (f := id) measurable_id hx n).symm))

end SomeBounds.Decoupling.Wald
end

/-! Apply the martingale isometry before taking the limit. Doob's inequality
supplies an integrable bound on every stopped square at once. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset MartingaleConcentration
open scoped ENNReal Topology ProbabilityTheory
namespace SomeBounds.Decoupling.Wald
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {X : ℕ → Ω → ℝ} {T : Ω → ℕ}

def center (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := X n ω - P[X 0]

lemma successor (T : Ω → ℕ) (Y : ℕ → Ω → ℝ) (n : ℕ) :
    stopped T Y (n+1) = stopped T Y n + (alive T n).indicator (Y n) := by
  ext ω
  exact sum_range_succ _ n

lemma maximum_end (T : Ω → ℕ) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    maxNorm (stopped T Y) n ω = maxNorm (stopped T Y) (min n (T ω)) ω := by
  unfold maxNorm
  apply le_antisymm
  · refine sup'_le _ _ fun k hk => ?_
    have h : min k (T ω) ≤ min n (T ω) :=
      min_le_min_right _ (Nat.le_of_lt_succ (mem_range.mp hk))
    have eq : stopped T Y k ω = stopped T Y (min k (T ω)) ω := by simp [stopped_eq]
    rw [eq]
    exact le_sup' (f := fun i => ‖stopped T Y i ω‖) (mem_range.mpr (Nat.lt_succ_of_le h))
  · refine sup'_le _ _ fun k hk => ?_
    exact le_sup' (f := fun i => ‖stopped T Y i ω‖) (range_mono
      (Nat.succ_le_succ (min_le_left n (T ω))) hk)

variable (h : Draws P X) (stop : IsStoppingTime (past h) (fun ω => (T ω : WithTop ℕ)))
include stop

lemma adapted (n : ℕ) : StronglyMeasurable[past h n] (stopped T (center P X) n) := by
  apply Measurable.stronglyMeasurable
  refine Finset.measurable_sum _ fun i hi => ?_
  have lt := mem_range.mp hi
  have mX : Measurable[past h n] (X i) :=
    Measurable.of_comap_le (le_iSup_of_le i (le_iSup_of_le (Set.mem_Iio.mpr lt) le_rfl))
  have ms : MeasurableSet[past h n] (alive T i) :=
    (past h).mono lt.le _ (alive_past h stop i)
  exact (mX.sub measurable_const).indicator ms

variable [IsProbabilityMeasure P]

lemma martingale (hx : Integrable (X 0) P) :
    Martingale (stopped T (center P X)) (past h) P := by
  let f := fun x : ℝ => x-P[X 0]
  have mf : Measurable f := measurable_id.sub measurable_const
  have hi : Integrable (f ∘ X 0) P := hx.sub (integrable_const _)
  have zero : (∫ ω, f (X 0 ω) ∂P) = 0 := by
    unfold f
    rw [integral_sub hx (integrable_const _)]
    simp
  have it : ∀ n, Integrable (stopped T (center P X) n) P := stopped_int h stop mf hi
  refine martingale_of_setIntegral_eq_succ (adapted h stop) it ?_
  intro i s hs
  have hsi := hs.inter (alive_past h stop i)
  have inc : Integrable ((alive T i).indicator (center P X i)) P :=
    (((h.law i).comp mf).symm.integrable_snd hi).indicator (alive_meas h stop i)
  have hz := masked h i hsi mf
  rw [zero,mul_zero,integral_indicator ((past h).le i _ hsi)] at hz
  rw [successor,integral_add' (it i).integrableOn inc.integrableOn,
    setIntegral_indicator (alive_meas h stop i)]
  exact (add_eq_left.mpr hz).symm

lemma square (hx : MemLp (X 0) 2 P) (n : ℕ) :
    MemLp (stopped T (center P X) n) 2 P := by
  unfold stopped
  refine memLp_finsetSum _ fun i _ => ?_
  have hi : MemLp (center P X i) 2 P :=
    ((h.law i).symm.memLp_snd hx).sub (memLp_const _)
  exact hi.indicator (alive_meas h stop i).nullMeasurableSet

lemma bounded_second (hx : MemLp (X 0) 2 P) (n : ℕ) :
    (∫ ω, (stopped T (center P X) n ω)^2 ∂P) =
      variance (X 0) P * ∫ ω, truncated T n ω ∂P := by
  have hm := martingale h stop (hx.integrable (by norm_num))
  have h₀ : stopped T (center P X) 0 = 0 := by ext; simp [stopped]
  have iso := second_moment_eq_sum hm h₀ (square h stop hx n)
  simp only [Real.norm_eq_abs,sq_abs] at iso
  rw [iso, count h stop, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  let f := fun x : ℝ => (x-P[X 0])^2
  have hh := masked h i (alive_past h stop i) (f := f) (by unfold f; fun_prop)
  rw [variance_eq_integral (h.meas 0).aemeasurable,mul_comm]
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  refine ae_of_all P fun ω => ?_
  simp only [successor,Pi.add_apply,add_sub_cancel_left]
  by_cases hw : ω ∈ alive T i <;> simp [hw,center,f]

/-- The integrable maximum is also useful for taking further stopping times. -/
lemma maximal_square (ht : Integrable (fun ω => (T ω:ℝ)) P) (hx : MemLp (X 0) 2 P) :
    Integrable (fun ω => maxNorm (stopped T (center P X)) (T ω) ω ^ 2) P := by
  let M := stopped T (center P X)
  have hm := martingale h stop (hx.integrable (by norm_num))
  have hi (n : ℕ) : Integrable (fun ω => maxNorm M n ω ^ 2) P :=
    (stopped_max_memLp hm (square h stop hx n) (isStoppingTime_const (past h) n)
      (fun _ => le_rfl)).integrable_sq
  refine integrable_limit (C := 4 * (variance (X 0) P * ∫ ω, (T ω:ℝ) ∂P)) hi
    (fun _ _ => sq_nonneg _) ?_ ?_
  · intro n
    have hd := doob_L2 hm (square h stop hx n)
    simp only [Real.norm_eq_abs,sq_abs] at hd
    rw [bounded_second h stop hx n] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (integral_mono (trunc_int h stop n) ht fun ω => Nat.cast_le.mpr (min_le_right _ _))
        (variance_nonneg _ _)) (by norm_num))
  · intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (T ω)] with n hn
    unfold M
    rw [maximum_end T (center P X) n ω,min_eq_right hn]

theorem second (ht : Integrable (fun ω => (T ω:ℝ)) P) (hx : MemLp (X 0) 2 P) :
    let S := fun ω => total T X ω - P[X 0] * (T ω:ℝ)
    Integrable (fun ω => S ω ^ 2) P ∧
      (∫ ω, S ω ^ 2 ∂P) = variance (X 0) P * ∫ ω, (T ω:ℝ) ∂P := by
  have eq (ω : Ω) : total T X ω - P[X 0] * (T ω:ℝ) = total T (center P X) ω := by
    simp [total,center,sum_sub_distrib,mul_comm]
  dsimp only
  simp_rw [eq]
  let Y := center P X
  let F := fun n ω => stopped T Y n ω ^ 2
  have lim (ω : Ω) : Tendsto (fun n => F n ω) atTop (𝓝 (total T Y ω ^ 2)) :=
    (tendsto_stopped T Y ω).pow 2
  have hi := maximal_square h stop ht hx
  have meas (n) : AEStronglyMeasurable (F n) P := (square h stop hx n).integrable_sq.1
  have dom (n : ℕ) (ω : Ω) : ‖F n ω‖ ≤ maxNorm (stopped T Y) (T ω) ω ^ 2 := by
    have hle : ‖stopped T Y n ω‖ ≤ maxNorm (stopped T Y) (T ω) ω := by
      have e : stopped T Y n ω = stopped T Y (min n (T ω)) ω := by simp [stopped_eq]
      rw [e]
      exact le_sup' (f := fun i => ‖stopped T Y i ω‖)
        (mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))
    simpa [F,Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop meas (ae_of_all P lim)) ?_,?_⟩
  · refine ae_of_all P fun ω => ?_
    simpa [F,stopped_eq,total] using dom (T ω) ω
  · refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _ meas hi
      (fun n => ae_of_all P (dom n)) (ae_of_all P lim)) ?_
    exact ((trunc_limit h stop ht).const_mul _).congr' (Eventually.of_forall
      fun n => (bounded_second h stop hx n).symm)

end SomeBounds.Decoupling.Wald
end
