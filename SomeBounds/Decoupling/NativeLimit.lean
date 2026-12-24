import SomeBounds.Decoupling.NativeSequence

/-!
# Convergence in the ordinary section norm
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.NativeSections
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails

variable {D S : Type*} [MeasurableSpace S] {I : Finset D} {n : ℕ}

variable {ν : D → Fin n → Measure S} [∀ j k, IsProbabilityMeasure (ν j k)]
    {g : (D → Fin n) → (D → S) → ℝ}
open SectionMaximum ScalarSections
open Filter
open scoped Topology

lemma bounded_L2 {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    {f : ℕ → T → ℝ} {h : T → ℝ} {M : ℝ}
    (hf : ∀ m, MemLp (f m) 2 μ) (hh : MemLp h 2 μ)
    (hfM : ∀ m x, ‖f m x‖ ≤ M) (hhM : ∀ᵐ x ∂μ, ‖h x‖ ≤ M)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun m => f m x) atTop (𝓝 (h x))) :
    Tendsto (fun m => ∫ x, (f m x - h x)^2 ∂μ) atTop (𝓝 0) := by
  have ha : ∀ m, AEStronglyMeasurable (fun x => (f m x - h x)^2) μ :=
    fun m => ((hf m).sub hh).integrable_sq.aestronglyMeasurable
  have hb (m) : ∀ᵐ x ∂μ, ‖(f m x - h x)^2‖ ≤ (M+M)^2 := by
    filter_upwards [hhM] with x hx
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hfM m x) hx)) _
  have he : ∀ᵐ x ∂μ, Tendsto (fun m => (f m x - h x)^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ht] with x hx
    simpa using (hx.sub_const (h x)).pow 2
  simpa using tendsto_integral_of_dominated_convergence (f := fun _ => 0)
    (fun _ => (M+M)^2) ha (integrable_const _) hb he

lemma normJ_limit (J : Finpartition I) {f : ℕ → Test I n S} {h : Test I n S} {M : ℝ}
    (hf : ∀ m l, MemLp (f m l) 2 (law ν I l)) (hh : ∀ l, MemLp (h l) 2 (law ν I l))
    (hfM : ∀ m l x, ‖f m l x‖ ≤ M) (hhM : ∀ l, ∀ᵐ x ∂law ν I l, ‖h l x‖ ≤ M)
    (ht : ∀ l, ∀ᵐ x ∂law ν I l, Tendsto (fun m => f m l x) atTop (𝓝 (h l x))) :
    Tendsto (fun m => normJ ν J (f m)) atTop (𝓝 (normJ ν J h)) := by
  have hs : Tendsto (fun m => squareSum ν (f m - h)) atTop (𝓝 0) := by
    have he := tendsto_finsetSum univ fun l _ => bounded_L2 (fun m => hf m l)
      (hh l) (fun m => hfM m l) (hhM l) (ht l)
    simpa only [squareSum,Pi.sub_apply,sum_const_zero] using he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun m => √(squareSum ν (f m - h))) atTop (𝓝 0) by simpa using hs.sqrt)
    (fun m => norm_nonneg _) fun m => ?_
  rw [Real.norm_eq_abs]
  exact normJ_dist J (hf m) hh

end SomeBounds.Decoupling.NativeSections
