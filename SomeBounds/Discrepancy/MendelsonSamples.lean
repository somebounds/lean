import SomeBounds.Discrepancy.MendelsonHereditary

/-!
# From a countable core to the evaluated class

Mendelson, Discrepancy, chaining and subgaussian processes, Theorem A.
Population distances identify functions equal almost everywhere. Discrepancy
uses their values at the realized sample. We state the hypothesis connecting
the two explicitly. One null set works for the entire class.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped Classical ENNReal

namespace SomeBounds.Discrepancy.Mendelson

variable {A B E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  {P : Measure Ω} {Q : Measure E} {X : ℕ → Ω → E}
  {f : A → E → ℝ} {b : B → A} {L : ℝ}

/-- A core approximates all functions pointwise on a common set of full measure. -/
def PointwiseCore (Q : Measure E) (f : A → E → ℝ) (b : B → A) : Prop :=
  ∃ S : Set E, (∀ᵐ x ∂Q, x ∈ S) ∧
    ∀ a, ∃ u : ℕ → B, ∀ x ∈ S, Tendsto (fun n => f (b (u n)) x) atTop (𝓝 (f a x))

/-- For almost every sample the same signing works on the core and on the
full class, simultaneously for every subset and every bound. -/
theorem PointwiseCore.transfer (core : PointwiseCore Q f b)
    (hx : ∀ i, MeasurePreserving (X i) P Q) :
    ∀ᵐ ω ∂P, ∀ (k : ℕ) (I : Finset (Fin k)) (e : Fin k → Bool) (C : ℝ),
      (∀ j, |∑ i ∈ I, (if e i then (1 : ℝ) else -1) * f (b j) (X i.val ω)| ≤ C) →
      ∀ a, |∑ i ∈ I, (if e i then (1 : ℝ) else -1) * f a (X i.val ω)| ≤ C := by
  obtain ⟨S, hs, approx⟩ := core
  have good : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ S :=
    ae_all_iff.mpr fun i => (hx i).quasiMeasurePreserving.ae hs
  filter_upwards [good] with ω hω
  intro k I e C h a
  obtain ⟨u, hu⟩ := approx a
  exact le_of_tendsto' (tendsto_finsetSum I fun i _ =>
    (hu (X i.val ω) (hω i.val)).const_mul (if e i then (1 : ℝ) else -1)).abs
    (fun n => h (u n))

/-- The countable theorem applies to any pointwise approximating core.
Only the core needs a finite initial cost and vanishing population tails.
The conclusion ranges over the original class with the original constant. -/
theorem pointwise_hereditary [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [Countable B] {hf : ∀ a, MemLp (f a) 2 Q} (h : SubgaussianClass Q f hf L)
    (core : PointwiseCore Q f b) (hind : iIndepFun X P)
    (hx : ∀ i, MeasurePreserving (X i) P Q)
    (hfin : (costs (population Q (fun j => f (b j)) (fun j => hf (b j))) 0).Nonempty)
    (hγ : Tendsto (gamma (population Q (fun j => f (b j)) (fun j => hf (b j))))
      atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), Tendsto (fun k : ℕ => P.real
      {ω | ¬ ∀ I : Finset (Fin k), ∃ e : Fin k → Bool, ∀ a,
        |∑ i ∈ I, (if e i then (1 : ℝ) else -1) * f a (X i.val ω)| ≤ ε * √(k : ℝ)})
        atTop (𝓝 0) := by
  intro ε hε
  unfold SubgaussianClass at h
  have hc : SubgaussianClass Q (fun j => f (b j)) (fun j => hf (b j)) L :=
    ⟨h.nonneg, fun j => h.meas (b j), fun j => h.node (b j),
      fun i j => h.diff (b i) (b j)⟩
  have ht := population_hereditary hc hind hx hfin hγ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) ?_
  intro k
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [core.transfer hx] with ω hω
  intro bad good
  apply bad
  intro I
  obtain ⟨e, he⟩ := good I
  exact ⟨e, hω k I e _ he⟩

end SomeBounds.Discrepancy.Mendelson
