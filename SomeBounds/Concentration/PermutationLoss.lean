import SomeBounds.Concentration.PermutationIntegral

/-!
# Convex losses of a finite maximum

The reference rank vector has independent uniform coordinates. The two signs
in the comparison are global signs, before independent symmetrization.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace SomeBounds.PermutationSymmetrization
open IndependentProcesses
variable {T R Ω : Type*} [Fintype T] [Nonempty T] [MeasurableSpace R]
  [MeasurableSpace Ω] {Pr : Measure Ω} {n : ℕ}

lemma test_max (φ : ℝ → ℝ) (hm : Monotone φ) (v : T → ℝ) :
    supTest φ v = φ (⨆ t, v t) := by
  obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := v)
  refine le_antisymm (ciSup_le fun i => hm (le_ciSup (Set.finite_range v).bddAbove i)) ?_
  rw [← ht]
  exact le_ciSup (f := fun i => φ (v i)) (Set.finite_range _).bddAbove t

theorem compare_rank_loss [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hn : 2 ≤ n)
    (μ : Measure (Fin n → R)) (ν : Measure (Equiv.Perm (Fin n))) [IsProbabilityMeasure ν]
    (ρ : Measure (Fin n → Fin n)) [IsProbabilityMeasure ρ] (hν : FlatLaw ν) (hρ : FlatLaw ρ)
    (W : Ω → Fin n → R) (π : Ω → Equiv.Perm (Fin n)) (r : Ω → Fin n → Fin n)
    (hl : MeasurePreserving (fun ω => (W ω, π ω)) Pr (μ.prod ν))
    (hr : MeasurePreserving (fun ω => (W ω, r ω)) Pr (μ.prod ρ))
    (A : T → Fin n → Fin n → R → ℝ) (hm : ∀ t i j, Measurable (A t i j))
    (φ : ℝ → ℝ) (hc : ConvexOn ℝ Set.univ φ) (hmono : Monotone φ)
    (hmin : ∀ y, φ 0 ≤ φ y) (hp : ∀ y, 0 ≤ φ y)
    {L : ℝ≥0∞}
    (h : ∀ b : Bool, (∫⁻ ω, ENNReal.ofReal (φ (⨆ t,
      Pn fun i => (sgn b * (2 * cD)) * A t i (r ω i) (W ω i))) ∂Pr) ≤ L) :
    (∫⁻ ω, ENNReal.ofReal (φ (⨆ t, Pn fun i => A t i (π ω i) (W ω i))) ∂Pr) ≤ L := by
  let f (x : Fin n → R) (σ : Equiv.Perm (Fin n)) := φ (⨆ t, Pn fun i => A t i (σ i) (x i))
  let g (b : Bool) (x : Fin n → R) (s : Fin n → Fin n) :=
    φ (⨆ t, Pn fun i => (sgn b * (2 * cD)) * A t i (s i) (x i))
  have mφ := (continuousOn_univ.mp (hc.continuousOn isOpen_univ)).measurable
  have mf (σ : Equiv.Perm (Fin n)) : Measurable (fun x => f x σ) :=
    mφ.comp (measurable_supPn fun t i => (hm t i (σ i)).comp (measurable_pi_apply i))
  have mg (b : Bool) (s : Fin n → Fin n) : Measurable (fun x => g b x s) :=
    mφ.comp (measurable_supPn fun t i =>
      measurable_const.mul ((hm t i (s i)).comp (measurable_pi_apply i)))
  refine average_comparison hν hρ hl hr f (g false) (g true) mf (mg _) (mg _)
    (fun _ _ => hp _) (fun _ _ => hp _) (fun _ _ => hp _) ?_ (h false) (h true)
  intro x
  let C (i j : Fin n) (t : T) := A t i j (x i) / n
  have z (v : T → ℝ) : supTest φ (0 : T → ℝ) ≤ supTest φ v := by
    rw [test_max _ hmono, test_max _ hmono]
    simpa using hmin (⨆ t, v t)
  have cmp := compare_uncentered hn C (Coupling.supTest_convex hc) z
  have e (s : Fin n → Fin n) (t : T) : rankSum C s t = Pn (fun i => A t i (s i) (x i)) := by
    unfold rankSum C Pn
    rw [← sum_div]
  simpa only [test_max φ hmono, Pi.smul_apply, Pi.neg_apply, e, smul_eq_mul, f, g,
    Pn_smul, sgn_false, sgn_true, one_mul, neg_mul] using cmp

end SomeBounds.PermutationSymmetrization
