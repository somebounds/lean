import SomeBounds.Decoupling.StoppingIdentities

/-! The new observation completes exactly those tuples whose last
index has just been reached. Only centering in this last slot is needed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ProbabilityTheory

namespace SomeBounds.Decoupling.StoppedU
variable {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace E]
  {P : Measure Ω} {X : ℕ → Ω → E} {r : ℕ}

structure Observations (P : Measure Ω) (X : ℕ → Ω → E) : Prop where
  meas : ∀ i, Measurable (X i)
  indep : iIndepFun X P

def past (h : Observations P X) : Filtration ℕ m where
  seq i := ⨆ j ∈ Set.Iio i, (inferInstance : MeasurableSpace E).comap (X j)
  mono' := fun _ _ hij => iSup_mono fun _ => iSup_mono' fun hi => ⟨lt_of_lt_of_le hi hij,le_rfl⟩
  le' := fun _ => iSup_le fun j => iSup_le fun _ => (h.meas j).comap_le

abbrev Kernels (E : Type*) := ℕ → (A : Finset ℕ) → (A → E) × E → ℝ

def tuple (X : ℕ → Ω → E) (A : Finset ℕ) (ω : Ω) (i : A) := X i.val ω

def term (X : ℕ → Ω → E) (g : Kernels E) (k : ℕ) (A : Finset ℕ) (ω : Ω) :=
  g k A (tuple X A ω, X k ω)

def increment (X : ℕ → Ω → E) (g : Kernels E) (r k : ℕ) (ω : Ω) :=
  ∑ A ∈ powersetCard r (range k), term X g k A ω

/-- Sum over all increasing (r+1)-tuples of indices strictly below n.
The largest index is k, and A contains the other r indices. -/
def statistic (X : ℕ → Ω → E) (g : Kernels E) (r n : ℕ) (ω : Ω) :=
  ∑ k ∈ range n, increment X g r k ω

structure Centered (P : Measure Ω) (X : ℕ → Ω → E) (g : Kernels E) (r : ℕ) : Prop where
  meas : ∀ k A, A ∈ powersetCard r (range k) → Measurable (g k A)
  integ : ∀ k A, A ∈ powersetCard r (range k) → Integrable (term X g k A) P
  last : ∀ k A, A ∈ powersetCard r (range k) →
    ∀ᵐ ω ∂P, (∫ y, g k A (tuple X A ω,y) ∂P.map (X k)) = 0

variable {g : Kernels E} (h : Observations P X)
include h

lemma before {i k : ℕ} (hi : i < k) : Measurable[past h k] (X i) :=
  Measurable.of_comap_le (le_iSup_of_le i (le_iSup_of_le (Set.mem_Iio.mpr hi) le_rfl))

lemma old {k : ℕ} {A : Finset ℕ} (ha : A ∈ powersetCard r (range k)) :
    Measurable[past h k] (tuple X A) := by
  let : MeasurableSpace Ω := past h k
  apply measurable_pi_iff.mpr
  intro i
  exact before h (mem_range.mp ((mem_powersetCard.mp ha).1 i.property))

lemma fresh {Y : Type*} [MeasurableSpace Y] {k : ℕ} {U : Ω → Y}
    (mu : Measurable[past h k] U) : IndepFun U (X k) P := by
  have hd : Disjoint (Set.Iio k) ({k} : Set ℕ) := by simp
  have hi := indep_iSup_of_disjoint (fun j => (h.meas j).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).mp h.indep) hd
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le hi mu.comap_le
    (le_iSup_of_le k (le_iSup_of_le (Set.mem_singleton k) le_rfl))

variable [IsProbabilityMeasure P] (hg : Centered P X g r)
include hg

/-- Integrate out X k after retaining the previous observations and
the indicator of the past event. -/
lemma mean_term (k : ℕ) (A : Finset ℕ) (ha : A ∈ powersetCard r (range k))
    (s : Set Ω) (hs : MeasurableSet[past h k] s) :
    (∫ ω in s, term X g k A ω ∂P) = 0 := by
  let V (ω : Ω) := (s.indicator (fun _ => (1:ℝ)) ω,tuple X A ω)
  let U (ω : Ω) := (V ω,X k ω)
  let F := fun z : (ℝ × (A → E)) × E => z.1.1 * g k A (z.1.2,z.2)
  have mv : Measurable[past h k] V := (measurable_const.indicator hs).prodMk (old h ha)
  have mV : Measurable V := mv.mono ((past h).le k) le_rfl
  have mF : Measurable F := measurable_fst.fst.mul ((hg.meas k A ha).comp
    (measurable_fst.snd.prodMk measurable_snd))
  have mp : MeasurePreserving U P ((P.map V).prod (P.map (X k))) :=
    ⟨mV.prodMk (h.meas k),(fresh h mv).map_prod_eq_prod_map_map mV.aemeasurable
      (h.meas k).aemeasurable⟩
  have eq : s.indicator (term X g k A) = F ∘ U := by
    ext ω
    by_cases hw : ω ∈ s <;> simp [hw,F,U,V,term]
  have hi : Integrable F ((P.map V).prod (P.map (X k))) :=
    (mp.integrable_comp mF.aestronglyMeasurable).mp
      (eq ▸ (hg.integ k A ha).indicator ((past h).le k _ hs))
  rw [← integral_indicator ((past h).le k _ hs),eq]
  change (∫ ω, F (U ω) ∂P) = 0
  rw [← integral_map mp.measurable.aemeasurable mF.aestronglyMeasurable,mp.map_eq,
    integral_prod _ hi,integral_map mV.aemeasurable
      mF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hg.last k A ha] with ω he
  change (∫ y, (V ω).1 * g k A (tuple X A ω,y) ∂P.map (X k)) = 0
  rw [integral_const_mul,he,mul_zero]

omit [IsProbabilityMeasure P] in
lemma adapted (n : ℕ) : StronglyMeasurable[past h n] (statistic X g r n) := by
  apply Measurable.stronglyMeasurable
  refine Finset.measurable_sum _ fun k hk => Finset.measurable_sum _ fun A ha => ?_
  have lt := mem_range.mp hk
  exact (hg.meas k A ha).comp (((old h ha).mono ((past h).mono lt.le) le_rfl).prodMk
    (before h lt))

omit h [IsProbabilityMeasure P] in
lemma inc_int (k : ℕ) : Integrable (increment X g r k) P :=
  integrable_finsetSum _ (hg.integ k)

omit h [IsProbabilityMeasure P] in
lemma int_stat (n : ℕ) : Integrable (statistic X g r n) P :=
  integrable_finsetSum _ fun k _ => inc_int hg k

theorem martingale : Martingale (statistic X g r) (past h) P := by
  refine martingale_of_setIntegral_eq_succ (adapted h hg) (int_stat hg) ?_
  intro k s hs
  have eq : statistic X g r (k+1) = statistic X g r k + increment X g r k := by
    ext ω
    exact sum_range_succ _ k
  rw [eq,integral_add' (int_stat hg k).integrableOn (inc_int hg k).integrableOn]
  apply Eq.symm
  apply add_eq_left.mpr
  unfold increment
  rw [integral_finsetSum _ (fun A ha => (hg.integ k A ha).integrableOn)]
  exact sum_eq_zero fun A ha => mean_term h hg k A ha s hs

theorem bounded {T : Ω → WithTop ℕ} (stop : IsStoppingTime (past h) T) (n : ℕ) :
    (∫ ω, stoppedValue (statistic X g r) (fun x => min (T x) n) ω ∂P) = 0 := by
  refine Eq.trans (Stopping.bounded (martingale h hg) (stop.min_const n) (n := n)
    (fun ω => min_le_right _ _)) ?_
  simp [statistic]

/-- Integrability of a dominating maximum suffices for the unbounded stop. -/
theorem unbounded {T : Ω → ℕ} (stop : IsStoppingTime (past h) (fun ω => (T ω : WithTop ℕ)))
    {W : Ω → ℝ} (hi : Integrable W P)
    (bound : ∀ᵐ ω ∂P, ∀ i ≤ T ω, |statistic X g r i ω| ≤ W ω) :
    Integrable (fun ω => statistic X g r (T ω) ω) P ∧
    (∫ ω, statistic X g r (T ω) ω ∂P) = 0 := by
  let U (n : ℕ) (ω : Ω) := min (T ω : WithTop ℕ) n
  let Y := fun n => stoppedValue (statistic X g r) (U n)
  have he (n : ℕ) (ω : Ω) : Y n ω = statistic X g r (min (T ω) n) ω := by
    change statistic X g r (min (T ω : WithTop ℕ) ↑n).untopA ω = _
    rcases le_total (T ω) n with he|he
    · rw [min_eq_left he,min_eq_left (show (T ω : WithTop ℕ) ≤ ↑n from WithTop.coe_le_coe.mpr he)]
      rfl
    · rw [min_eq_right he,min_eq_right (show (n : WithTop ℕ) ≤ ↑(T ω) from WithTop.coe_le_coe.mpr he)]
      rfl
  have hiY (n : ℕ) : Integrable (Y n) P :=
    integrable_stoppedValue ℕ (stop.min_const n) (int_stat hg) (N := n)
      (fun ω => min_le_right _ _)
  have lim : ∀ᵐ ω ∂P, Filter.Tendsto (fun n => Y n ω) Filter.atTop
      (nhds (statistic X g r (T ω) ω)) := by
    refine ae_of_all P fun ω => tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (T ω)] with n hn
    rw [he,min_eq_left hn]
  have dom (n : ℕ) : ∀ᵐ ω ∂P, ‖Y n ω‖ ≤ W ω := by
    filter_upwards [bound] with ω hw
    rw [Real.norm_eq_abs,he]
    exact hw _ (min_le_left _ _)
  have meas (n) := (hiY n).aestronglyMeasurable
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae Filter.atTop meas lim) ?_,?_⟩
  · filter_upwards [bound] with ω hw
    rw [Real.norm_eq_abs]
    exact hw _ le_rfl
  · refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _ meas hi dom lim) ?_
    exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n =>
      (bounded h hg stop n).symm)

end SomeBounds.Decoupling.StoppedU
end
