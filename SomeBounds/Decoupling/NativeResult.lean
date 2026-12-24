import SomeBounds.Decoupling.NativeAnyGrid
import SomeBounds.Decoupling.NativeMoments

/-!
# Expected maxima of ordinary partition norms

This proves the bounded real case of Theorem 6 in Adamczak,
Moment inequalities for U-statistics (v2, p. 21), using the tests of
Definition 3. The finite approximation is internal to the proof.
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

variable [Fintype D] [NeZero n] {M p : ℝ}

/-- The ordinary section maxima have finite moments, including for
arbitrary measurable observation spaces. -/
theorem maximal_lp (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M)
    (i : Index D) (r : ℝ≥0∞) : MemLp (maximal ν g i) r (rows ν) := by
  obtain ⟨Q,hq⟩ := sequence H
  refine MemLp.of_bound (maximal_measurable H hm hv i) (√((n : ℝ)^i.1.card * M^2)) ?_
  filter_upwards [max_limit H hm hv hq i] with X ht
  refine le_of_tendsto ht.norm (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (maximum_nn _ _ _)]
  exact max_bound H (Q a) hm hv i X

variable [Nonempty D]

/-- With the maximum over outside labels taken before expectation. -/
theorem moment (H : Kernels ν g 2) (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) :
    (∫ X, ‖original g X‖ ^ p ∂rows ν) ≤ SectionMaximum.constant D ^ p *
      ∑ i ∈ terms (univ : Finset D), (p ^ exponent univ i) ^ p *
        ∫ X, maximal ν g i X ^ p ∂rows ν := by
  obtain ⟨Q,hq⟩ := sequence H
  have hp0 : 0 ≤ p := by linarith
  have ht := tendsto_finsetSum (terms (univ : Finset D)) fun i _ =>
    (cost_limit H hm hv hq hp0 i).const_mul ((p ^ exponent univ i) ^ p)
  exact le_of_tendsto_of_tendsto (original_limit H hm hv hq hp0)
    (ht.const_mul (SectionMaximum.constant D ^ p)) (Eventually.of_forall fun a => any_grid H (Q a) hp)

/-- The bound in terms of the primitive hypotheses and the original kernels. -/
theorem bounded_moment (hm : ∀ l, StronglyMeasurable (g l))
    (hz : ∀ l j, ∀ᵐ x ∂Measure.pi (laws ν l),
      (∫ s, g l (Function.update x j s) ∂ν j (l j)) = 0)
    (hb : ∀ l, ∀ᵐ x ∂Measure.pi (laws ν l), ‖g l x‖ ≤ M) (hp : 2 ≤ p) :
    (∫ X, ‖∑ l : D → Fin n, g l (fun j => X j (l j))‖ ^ p ∂rows ν) ≤
      SectionMaximum.constant D ^ p *
        ∑ i ∈ terms (univ : Finset D),
          p ^ ((((univ \ i.1).card : ℝ) + (i.2.parts.card : ℝ) / 2) * p) *
          ∫ X, (univ.sup' univ_nonempty fun l : D → Fin n =>
            normJ ν i.2 (kernelSection g i.1 l X)) ^ p ∂rows ν := by
  have H : Kernels ν g 2 := by
    refine ⟨hm,fun l => ?_,hz⟩
    have hprob : ∀ j, IsProbabilityMeasure (laws ν l j) :=
      fun j => inferInstanceAs (IsProbabilityMeasure (ν j (l j)))
    exact MemLp.of_bound (hm l).aestronglyMeasurable M (hb l)
  have hv : Uniform ν g |M| := fun l => (hb l).mono fun _ h => h.trans (le_abs_self M)
  have hp0 : 0 ≤ p := by linarith
  have hs (l : D → Fin n) (X : D → Fin n → S) :
      selectLabels l X = fun j => X j (l j) := rfl
  simpa only [original,Finset.sum_apply,Function.comp_apply,hs,maximal,exponent,
    ← Real.rpow_mul hp0] using moment H (abs_nonneg M) hv hp

end SomeBounds.Decoupling.NativeSections
