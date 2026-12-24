import SomeBounds.Discrepancy.MendelsonCountable
import SomeBounds.Discrepancy.MendelsonCutoff

/-!
# Optimization of the population tails

Mendelson, arXiv:1104.1508v1, Definition 2.5 and pp. 30–34. Optimize the
chains for all starting levels at the same time. The finite set of signings
makes the endpoint closed. The increasing sequence of failure events passes
to its union by continuity from below for outer probability. A separate
nonemptiness hypothesis rules out the spurious real infimum of an empty
cost set. We use the cutoff of the proof on p. 34.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology Real
open MendelsonPartialColoring.Links
open scoped Classical ENNReal

namespace SomeBounds.Discrepancy.Mendelson
variable {A G E Ω : Type*} [PseudoMetricSpace G] {k : ℕ}
  {f : A → E → ℝ} {g : A → G} {L D R : ℝ} {r : A → ℝ}

def costs (g : A → G) (s : ℕ) : Set ℝ := {b | ∃ c, Cost g c s b}

def gamma (g : A → G) (s : ℕ) : ℝ := sInf (costs g s)

lemma gamma_nn (g : A → G) (s : ℕ) : 0 ≤ gamma g s :=
  Real.sInf_nonneg fun _ h => by obtain ⟨_, hc⟩ := h; exact hc.1

/-- A single finite full cost rules out empty tail infima at every start. -/
lemma tail_nonempty (h : (costs g 0).Nonempty) (s : ℕ) : (costs g s).Nonempty := by
  obtain ⟨b, c, hc⟩ := h
  refine ⟨b, c, hc.1, fun a N => ?_⟩
  have ht := hc.2 a (s+N)
  simp only [Nat.zero_add, sum_range_add] at ht
  exact (le_add_of_nonneg_left (sum_nonneg fun i _ =>
    mul_nonneg (w_pos i).le dist_nonneg)).trans ht

/-- Arbitrary representatives give exactly the same infimum as nearest ones. -/
theorem nearest_iff {s : ℕ} {b : ℝ} :
    b ∈ costs g s ↔ ∃ c : Nets A, Cost g c s b ∧
      ∀ j a, ∀ z ∈ c.nodes j, dist (g a) (g (c.p j a)) ≤ dist (g a) (g z) := by
  constructor
  · rintro ⟨c, hc⟩
    have h (j : ℕ) (a : A) := (c.nodes j).exists_min_image (fun z => dist (g a) (g z))
      ⟨_, c.mem j a⟩
    choose q hm hq using h
    refine ⟨{ c with p := q, mem := hm }, ⟨hc.1, fun a N => ?_⟩, hq⟩
    exact (sum_le_sum fun i (_ : i ∈ range N) =>
      mul_le_mul_of_nonneg_left (hq (s+i) a _ (c.mem _ a)) (w_pos _).le).trans (hc.2 a N)
  · rintro ⟨c, hc, -⟩
    exact ⟨c, hc⟩

private lemma closed_signs (v : A → Vec k) (I : Finset (Fin k)) :
    IsClosed {u : ℝ | Signs v I u} := by
  have eq : {u : ℝ | Signs v I u} =
      ⋃ e : Fin k → Bool, ⋂ a : A, {u : ℝ | |signed I e (v a)| ≤ u} := by
    ext u
    simp only [Set.mem_ofPred_eq, Signs, Set.mem_iUnion, Set.mem_iInter]
  rw [eq]
  exact isClosed_iUnion_of_finite fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const continuous_id

variable [MeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} {Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Fin k → Ω → E} {t ρ : ℝ}

/-- Uniform countable-class estimate with the actual infimal population
tail at each start. The signs may depend on the support and start. -/
theorem countable_gamma [Countable A] (h : ClassBound Q f g L r)
    (hR : 0 ≤ R) (hr : ∀ a, r a ≤ R)
    (hind : iIndepFun X P) (hx : ∀ i, MeasurePreserving (X i) P Q)
    (hfin : ∀ s, (costs g s).Nonempty) (ht : 0 ≤ t) :
    P.real {ω | ¬ ∀ s (I : Finset (Fin k)), 1 ≤ I.card →
      Signs (rows f (fun i => X i ω)) I (bound k I.card s (72 * (1 + √t)) R L (gamma g s))} ≤
      exp (-t) := by
  let D := 72 * (1 + √t)
  have hD : 0 ≤ D := by unfold D; positivity
  let v ω := rows f (fun i => X i ω)
  let u (m s : ℕ) := gamma g s + 1 / ((m : ℝ) + 1)
  let bad (m : ℕ) := {ω | ¬ ∀ s (I : Finset (Fin k)), 1 ≤ I.card →
    Signs (v ω) I (bound k I.card s D R L (u m s))}
  have hm : Monotone bad := by
    intro m n hmn ω hw hn
    exact hw fun s I hi => (hn s I hi).mono (bound_mono hD h.nonneg
      (add_le_add_right (one_div_le_one_div_of_le (by positivity)
        (by gcongr : (m : ℝ) + 1 ≤ (n : ℝ) + 1)) _) _ _ _)
  have hb (m : ℕ) : P.real (bad m) ≤ exp (-t) := by
    have hc (s : ℕ) : ∃ c, Cost g c s (u m s) := by
      have hu : sInf (costs g s) < u m s := lt_add_of_pos_right _ (by positivity)
      obtain ⟨b, ⟨c, hc⟩, hlt⟩ := exists_lt_of_csInf_lt (hfin s) hu
      exact ⟨c, hc.1.trans hlt.le, fun a N => (hc.2 a N).trans hlt.le⟩
    choose c hc' using hc
    exact countable_of_nets h hR hr hind hx hc' ht
  have hu : P.real (⋃ m, bad m) ≤ exp (-t) :=
    le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top P (⋃ m, bad m))).comp
      (tendsto_measure_iUnion_atTop hm)) (Eventually.of_forall hb)
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans hu
  intro ω hw
  by_contra hfail
  apply hw
  intro s I hi
  have hlim : Tendsto (fun m => u m s) atTop (𝓝 (gamma g s)) := by
    simpa [u] using (tendsto_const_nhds (x := gamma g s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hc : Continuous (bound k I.card s D R L) := by unfold bound; fun_prop
  apply (closed_signs (v ω) I).mem_of_tendsto ((hc.tendsto _).comp hlim)
  refine Eventually.of_forall fun m => ?_
  have hm' : ω ∉ bad m := fun hmem => hfail (Set.mem_iUnion.mpr ⟨m, hmem⟩)
  exact (not_not.mp hm') s I hi

/-- The finite estimate with the proof cutoff, simultaneously for every
nonempty support. The radius R already contains the Orlicz scale multiplier. -/
theorem countable_cutoff [Countable A] (h : ClassBound Q f g L r)
    (hR : 0 ≤ R) (hr : ∀ a, r a ≤ R)
    (hind : iIndepFun X P) (hx : ∀ i, MeasurePreserving (X i) P Q)
    (hfin : ∀ s, (costs g s).Nonempty) (ht : 0 ≤ t) (hρ : 0 < ρ) :
    P.real {ω | ¬ ∀ I : Finset (Fin k), 1 ≤ I.card →
      Signs (rows f (fun i => X i ω)) I
        (72 * (1 + √t) * (65920 * R * (I.card : ℝ) ^ ρ * √(1 + log (k : ℝ)) +
          48 * L * gamma g (cutoff ρ I.card) * rate k I.card))} ≤ exp (-t) := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (countable_gamma h hR hr hind hx hfin ht)
  intro ω hbad hgood
  refine hbad fun I hi => (hgood (cutoff ρ I.card) I hi).mono ?_
  unfold bound coarse
  linarith only [mul_le_mul_of_nonneg_left (cutoff_coarse hi hρ)
    (by positivity : 0 ≤ 72 * (1 + √t) * R * √(1 + log (k : ℝ)))]

/-- For the full sample the coarse term needs no logarithm. -/
theorem countable_full [Countable A] (h : ClassBound Q f g L r)
    (hR : 0 ≤ R) (hr : ∀ a, r a ≤ R)
    (hind : iIndepFun X P) (hx : ∀ i, MeasurePreserving (X i) P Q)
    (hfin : ∀ s, (costs g s).Nonempty) (ht : 0 ≤ t) (hρ : 0 < ρ) (hk : 1 ≤ k) :
    P.real {ω | ¬ Signs (rows f (fun i => X i ω)) univ
      (72 * (1 + √t) * (32960 * √(2 * (1 + 2/ρ)) * R * (k : ℝ) ^ ρ +
        48 * L * gamma g (cutoff ρ k) * √(k : ℝ)))} ≤ exp (-t) := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (countable_gamma h hR hr hind hx hfin ht)
  intro ω hbad hgood
  have he : (univ : Finset (Fin k)).card = k := by simp
  refine hbad ((hgood (cutoff ρ k) univ (by rwa [he])).mono ?_)
  rw [he]
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hrate : rate k k = √(k : ℝ) := by simp [rate, div_self hk']
  unfold bound coarse
  rw [hrate]
  linarith only [mul_le_mul_of_nonneg_left (cutoff_full hk hρ)
    (by positivity : 0 ≤ 72 * (1 + √t) * R)]

end SomeBounds.Discrepancy.Mendelson
