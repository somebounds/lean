import SomeBounds.Decoupling.EndlessPaths

/-! Unbounded stopping times. Take the increasing limit after applying the
loss, so even discontinuous losses are evaluated at each attained record. -/
noncomputable section
open MeasureTheory Set Finset
open scoped Classical ENNReal

namespace SomeBounds.Decoupling.StoppedMax

variable {Ω E : Type*} [NormedAddCommGroup E] {S R : ℕ → Ω → E}
  {T : Ω → WithTop ℕ} {Φ : ℝ → ℝ} {α : ℝ}

def record (S : ℕ → Ω → E) (T : Ω → WithTop ℕ) (n : ℕ) := maximum S (limitAt T n) n

lemma covered (T : Ω → WithTop ℕ) (ω : Ω) (j n : ℕ) :
    j ∈ range (min n (limitAt T n ω) + 1) ↔ j ≤ n ∧ (j : WithTop ℕ) ≤ T ω := by
  simp only [Finset.mem_range,Nat.lt_succ_iff,le_min_iff,reached,and_self_left]

lemma record_mono (S : ℕ → Ω → E) (T : Ω → WithTop ℕ) (ω : Ω) :
    Monotone (fun n ↦ record S T n ω) := by
  intro i j hij
  dsimp only [record,maximum]
  refine sup'_le _ _ fun k hk ↦ le_sup' (f := fun t ↦ ‖S t ω‖) ?_
  obtain ⟨h₁,h₂⟩ := (covered T ω k i).mp hk
  exact (covered T ω k j).mpr ⟨h₁.trans hij,h₂⟩

def stoppedLoss (Φ : ℝ → ℝ) (S : ℕ → Ω → E) (T : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (Φ (record S T n ω))

lemma finite_loss (mono : MonotoneOn Φ (Ici 0)) {ω : Ω} {j : ℕ}
    (he : T ω = j) (S : ℕ → Ω → E) :
    stoppedLoss Φ S T ω =
      ENNReal.ofReal (Φ ((range (j+1)).sup' nonempty_range_add_one fun i ↦ ‖S i ω‖)) := by
  have eq : record S T j ω = (range (j+1)).sup' nonempty_range_add_one fun i ↦ ‖S i ω‖ := by
    have e : (T ω).untopD j = j := by rw [he]; rfl
    simp [record,maximum,limitAt,e]
  rw [← eq]
  refine le_antisymm (iSup_le fun i ↦ ?_) (le_iSup (fun n ↦ ENNReal.ofReal (Φ (record S T n ω))) j)
  have hi : record S T i ω ≤ record S T j ω := by
    rw [eq]
    unfold record maximum
    refine sup'_le _ _ fun k hk ↦ le_sup' (f := fun t ↦ ‖S t ω‖) ?_
    have h := ((covered T ω k i).mp hk).2
    simpa [he,Nat.lt_succ_iff] using h
  exact ENNReal.ofReal_le_ofReal (mono (maximum_nonneg S _ i ω) (maximum_nonneg S _ j ω) hi)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem unbounded (h : ∀ n, Pair P S R (limitAt T n)) (ha : 0 < α)
    (mono : MonotoneOn Φ (Ici 0)) (zero : Φ 0 = 0)
    (growth : ∀ c : ℝ, 2 < c → ∀ u : ℝ, 0 < u → Φ (c*u) ≤ c^α * Φ u) :
    (∫⁻ ω, stoppedLoss Φ S T ω ∂P) ≤
      ENNReal.ofReal (factor α) * ∫⁻ ω, stoppedLoss Φ R T ω ∂P := by
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal (Φ (record S T n ω))
  have hm : Measurable (fun x : ℝ ↦ Φ (max x 0)) :=
    Monotone.measurable fun x y hxy ↦ mono (mem_Ici.mpr (le_max_right _ _))
      (mem_Ici.mpr (le_max_right _ _)) (max_le_max hxy le_rfl)
  have hf (n) : Measurable (F n) := by
    have m := hm.comp (maximum_meas (h n) n)
    simpa only [F,record,Function.comp_def,max_eq_left (maximum_nonneg S (limitAt T n) n _)]
      using m.ennreal_ofReal
  have hu (ω) : Monotone (fun n ↦ F n ω) :=
    fun i j hij ↦ ENNReal.ofReal_le_ofReal (mono (maximum_nonneg S (limitAt T i) i ω)
      (maximum_nonneg S (limitAt T j) j ω) (record_mono S T ω hij))
  change (∫⁻ ω, ⨆ n, F n ω ∂P) ≤ _
  rw [lintegral_iSup' (fun n ↦ (hf n).aemeasurable) (ae_of_all P hu)]
  refine iSup_le fun n ↦ (moderate (h n) n ha mono zero growth).trans ?_
  exact mul_le_mul_of_nonneg_left (lintegral_mono fun ω ↦
    le_iSup (fun j ↦ ENNReal.ofReal (Φ (record R T j ω))) n) (by positivity)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (Q : ℕ → Measure E) [∀ j, IsProbabilityMeasure (Q j)]

theorem both_unbounded (U : Sequence E → WithTop ℕ)
    (hm : ∀ j : ℕ, MeasurableSet {x | (j : WithTop ℕ) ≤ U x}) (hp : FromPast U)
    (ha : 0 < α) (mono : MonotoneOn Φ (Ici 0)) (zero : Φ 0 = 0)
    (growth : ∀ c : ℝ, 2 < c → ∀ u : ℝ, 0 < u → Φ (c*u) ≤ c^α * Φ u) :
    let A := ∫⁻ ω, stoppedLoss Φ (pathSum Prod.fst) U ω ∂productLaw Q
    let B := ∫⁻ ω, stoppedLoss Φ (pathSum Prod.snd) U ω ∂productLaw Q
    A ≤ ENNReal.ofReal (factor α) * B ∧ B ≤ ENNReal.ofReal (factor α) * A :=
  ⟨unbounded (cut_pair Q U hm hp) ha mono zero growth,
    unbounded (fun n ↦ (cut_pair Q U hm hp n).symm) ha mono zero growth⟩

theorem powers_unbounded (U : Sequence E → WithTop ℕ)
    (hm : ∀ j : ℕ, MeasurableSet {x | (j : WithTop ℕ) ≤ U x}) (hp : FromPast U)
    {p : ℝ} (hpos : 0 < p) :
    let A := ∫⁻ ω, stoppedLoss (fun x ↦ x^p) (pathSum Prod.fst) U ω ∂productLaw Q
    let B := ∫⁻ ω, stoppedLoss (fun x ↦ x^p) (pathSum Prod.snd) U ω ∂productLaw Q
    A ≤ ENNReal.ofReal (factor p) * B ∧ B ≤ ENNReal.ofReal (factor p) * A :=
  both_unbounded Q U hm hp hpos (Φ := fun x ↦ x^p)
    (fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy hpos.le) (Real.zero_rpow hpos.ne')
    (fun c hc u hu ↦ (Real.mul_rpow (by linarith : 0 ≤ c) hu.le).le)

end SomeBounds.Decoupling.StoppedMax
end
