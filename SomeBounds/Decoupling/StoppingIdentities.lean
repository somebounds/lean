import Mathlib

/-! Split the bounded stopping identity into paths that have stopped
and paths still running. The time may be infinite. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ProbabilityTheory

namespace SomeBounds.Decoupling.Stopping
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℕ m} {M : ℕ → Ω → ℝ} {T : Ω → WithTop ℕ}

/-- A bounded stop preserves the initial mean. -/
lemma bounded (h : Martingale M ℱ P) (stop : IsStoppingTime ℱ T)
    {n : ℕ} (hb : ∀ ω, T ω ≤ n) :
    (∫ ω, stoppedValue M T ω ∂P) = ∫ ω, M 0 ω ∂P := by
  rw [integral_congr_ae (h.stoppedValue_ae_eq_condExp_of_le_const stop hb),
    integral_condExp (stop.measurableSpace_le_of_le hb)]
  simpa using (h.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ).symm

/-- On infinite paths assign zero instead of evaluating the process. -/
def finalValue (M : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) :=
  {ω | T ω ≠ ⊤}.indicator (stoppedValue M T)

/-- The two terms are integrable at each finite horizon, without any
integrability assumption at the unbounded stop. -/
theorem split (h : Martingale M ℱ P) (stop : IsStoppingTime ℱ T) (n : ℕ) :
    (∫ ω in {ω | T ω ≤ n}, stoppedValue M T ω ∂P) +
    (∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂P) = ∫ ω, M 0 ω ∂P := by
  let U := fun ω => min (T ω) (n : WithTop ℕ)
  have hs : IsStoppingTime ℱ U := stop.min_const n
  have hb : ∀ ω, U ω ≤ n := fun _ => min_le_right _ _
  have hi := integrable_stoppedValue ℕ hs h.integrable hb
  have hm := ℱ.le n _ (stop.measurableSet_le n)
  have eq : {ω | (n : WithTop ℕ) < T ω} = {ω | T ω ≤ n}ᶜ := by ext; simp
  rw [← bounded h hs hb, ← integral_add_compl hm hi, eq]
  congr 1
  · apply setIntegral_congr_fun hm
    intro ω hω
    change T ω ≤ n at hω
    simp [stoppedValue, U, min_eq_left hω]
  · apply setIntegral_congr_fun hm.compl
    intro ω hω
    have hn : (n : WithTop ℕ) < T ω := lt_of_not_ge hω
    simp only [stoppedValue, U, min_eq_right hn.le]
    rfl

theorem running (h : Martingale M ℱ P) (stop : IsStoppingTime ℱ T)
    (zero : (∫ ω, M 0 ω ∂P) = 0) (n : ℕ) :
    (∫ ω in {ω | T ω ≤ n}, stoppedValue M T ω ∂P) =
      -(∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂P) :=
  eq_neg_of_add_eq_zero_left ((split h stop n).trans zero)

omit [IsFiniteMeasure P] in
/-- At the limit, only the value on finite paths must be integrable. -/
theorem finite_limit (stop : IsStoppingTime ℱ T) (hi : Integrable (finalValue M T) P) :
    Tendsto (fun n : ℕ => ∫ ω in {ω | T ω ≤ n}, stoppedValue M T ω ∂P)
      atTop (𝓝 (∫ ω, finalValue M T ω ∂P)) := by
  have hm (n : ℕ) := ℱ.le n _ (stop.measurableSet_le n)
  let F (n : ℕ) := {ω | T ω ≤ n}.indicator (finalValue M T)
  have eq (n : ℕ) : (∫ ω in {ω | T ω ≤ n}, stoppedValue M T ω ∂P) = ∫ ω, F n ω ∂P := by
    unfold F
    erw [integral_indicator (hm n)]
    apply setIntegral_congr_fun (hm n)
    intro ω hω
    have fin : T ω ≠ ⊤ := ne_top_of_le_ne_top (show (n : WithTop ℕ) ≠ ⊤ from WithTop.coe_ne_top) hω
    exact (Set.indicator_of_mem (show ω ∈ {ω | T ω ≠ ⊤} from fin) _).symm
  simp_rw [eq]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hi.indicator (hm n)).1) hi.norm
    (fun n => ae_of_all P fun ω => ?_) (ae_of_all P fun ω => ?_)
  · by_cases hω : T ω ≤ n <;> simp [F,hω]
  · refine tendsto_const_nhds.congr' ?_
    cases hT : T ω with
    | top => exact Eventually.of_forall fun n => by simp [F,finalValue,hT]
    | coe k =>
      filter_upwards [eventually_ge_atTop k] with n hn
      have hw : ω ∈ {ω | T ω ≤ n} := by
        change T ω ≤ n
        rw [hT]
        exact WithTop.coe_le_coe.mpr hn
      exact (Set.indicator_of_mem hw (finalValue M T)).symm

theorem running_limit (h : Martingale M ℱ P) (stop : IsStoppingTime ℱ T)
    (zero : (∫ ω, M 0 ω ∂P) = 0) (hi : Integrable (finalValue M T) P) :
    Tendsto (fun n : ℕ => -(∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂P))
      atTop (𝓝 (∫ ω, finalValue M T ω ∂P)) :=
  (finite_limit stop hi).congr' (Eventually.of_forall (running h stop zero))

end SomeBounds.Decoupling.Stopping
end

/-! Stop the martingale part at the first crossing or the horizon.
The overshoot, predictable decrease and terminal value on the complement
are the three terms dropped by Ville's inequality. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ProbabilityTheory

namespace SomeBounds.Decoupling.Stopping
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m} {E : ℕ → Ω → ℝ}

/-- Cumulative predictable decrease through time n. -/
def decrease (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m) (P : Measure Ω) (n : ℕ) :=
  -predictablePart E ℱ P n

lemma decrease_nonneg (h : Supermartingale E ℱ P) :
    ∀ᵐ ω ∂P, ∀ n, 0 ≤ decrease E ℱ P n ω := by
  have hstep (i : ℕ) : P[E (i+1) - E i | ℱ i] ≤ᵐ[P] 0 := by
    have he := condExp_sub (h.integrable (i+1)) (h.integrable i) (ℱ i)
    rw [condExp_of_stronglyMeasurable (ℱ.le i) (h.stronglyMeasurable i) (h.integrable i)] at he
    filter_upwards [he, h.condExp_ae_le (Nat.le_succ i)] with ω hω hle
    rw [hω,Pi.sub_apply,Pi.zero_apply]
    exact sub_nonpos.mpr hle
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  intro n
  simp only [decrease,Pi.neg_apply,neg_nonneg,predictablePart,Finset.sum_apply]
  exact sum_nonpos fun i _ => hω i

/-- Stopping the martingale part accounts for the entire predictable decrease. -/
lemma balance (h : Supermartingale E ℱ P) {T : Ω → WithTop ℕ}
    (stop : IsStoppingTime ℱ T) {n : ℕ} (hb : ∀ ω, T ω ≤ n) :
    (∫ ω, stoppedValue E T ω ∂P) + (∫ ω, stoppedValue (decrease E ℱ P) T ω ∂P)
      = ∫ ω, E 0 ω ∂P := by
  have hm := martingale_martingalePart h.stronglyAdapted h.integrable
  have hD (i : ℕ) : Integrable (decrease E ℱ P i) P := by
    unfold decrease predictablePart
    apply Integrable.neg
    exact integrable_finsetSum' (range i) (f := fun j => P[E (j+1) - E j | ℱ j])
      (fun _ _ => integrable_condExp)
  have eq := bounded hm stop hb
  rw [martingalePart_zero] at eq
  rw [← integral_add (integrable_stoppedValue ℕ stop h.integrable hb)
    (integrable_stoppedValue ℕ stop hD hb)]
  simpa only [stoppedValue, martingalePart, Pi.sub_apply, sub_eq_add_neg,
    decrease, Pi.neg_apply] using eq

def crossed (E : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) := {ω | ∃ k ≤ n, b ≤ E k ω}

def firstHit (E : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) (ω : Ω) : WithTop ℕ :=
  (hittingBtwn E (Set.Ici b) 0 n ω : ℕ)

lemma hit_le (E : ℕ → Ω → ℝ) (b : ℝ) (n : ℕ) (ω : Ω) : firstHit E b n ω ≤ n :=
  WithTop.coe_le_coe.mpr (hittingBtwn_le ω)

lemma at_hit {b : ℝ} {n : ℕ} {ω : Ω} (hw : ω ∈ crossed E b n) :
    b ≤ stoppedValue E (firstHit E b n) ω := by
  obtain ⟨k,hk,he⟩ := hw
  exact stoppedValue_hittingBtwn_mem (u := E) (s := Set.Ici b) (n := 0) (m := n)
    ⟨k, ⟨Nat.zero_le _, hk⟩, he⟩

lemma on_miss {b : ℝ} {n : ℕ} {ω : Ω} (hw : ω ∉ crossed E b n) :
    stoppedValue E (firstHit E b n) ω = E n ω := by
  have eq : hittingBtwn E (Set.Ici b) 0 n ω = n := by
    apply hittingBtwn_eq_end_iff.mpr
    rintro ⟨k,hk,he⟩
    exact (hw ⟨k,hk.2,he⟩).elim
  simp only [stoppedValue,firstHit,eq]
  rfl

omit [IsProbabilityMeasure P] in
lemma measurable_crossed (h : Supermartingale E ℱ P) (b : ℝ) (n : ℕ) :
    MeasurableSet (crossed E b n) := by
  have eq : crossed E b n = ⋃ k ∈ Set.Iic n, {ω | b ≤ E k ω} := by
    ext ω
    simp [crossed]
  rw [eq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun i _ =>
    measurableSet_le measurable_const ((h.stronglyMeasurable i).mono (ℱ.le i)).measurable

theorem crossing (h : Supermartingale E ℱ P) (start : E 0 = 1) (b : ℝ) (n : ℕ) :
    let A := crossed E b n
    let T := firstHit E b n
    b * P.real A = 1 - (∫ ω in A, stoppedValue E T ω - b ∂P)
      - (∫ ω, stoppedValue (decrease E ℱ P) T ω ∂P) - ∫ ω in Aᶜ, E n ω ∂P := by
  have hs : IsStoppingTime ℱ (firstHit E b n) :=
    h.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hb := hit_le E b n
  have hi := integrable_stoppedValue ℕ hs h.integrable hb
  have hm := measurable_crossed h b n
  have ach := balance h hs hb
  rw [start, ← integral_add_compl hm hi,
    setIntegral_congr_fun hm.compl (fun _ hw => on_miss hw)] at ach
  simp only [Pi.one_apply,integral_const,probReal_univ,one_smul] at ach
  dsimp only
  rw [integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul]
  linarith

/-- Under Ville's hypotheses all three deductions are nonnegative. -/
theorem losses_nonneg (h : Supermartingale E ℱ P) (hn : 0 ≤ E) (b : ℝ) (n : ℕ) :
    let A := crossed E b n
    let T := firstHit E b n
    0 ≤ (∫ ω in A, stoppedValue E T ω - b ∂P) ∧
    0 ≤ (∫ ω, stoppedValue (decrease E ℱ P) T ω ∂P) ∧ 0 ≤ ∫ ω in Aᶜ, E n ω ∂P := by
  refine ⟨?_,?_,integral_nonneg (fun ω => hn n ω)⟩
  · exact setIntegral_nonneg (measurable_crossed h b n) (fun _ hw => sub_nonneg.mpr (at_hit hw))
  · refine integral_nonneg_of_ae ?_
    filter_upwards [decrease_nonneg h] with ω hω using hω _

end SomeBounds.Decoupling.Stopping
end
