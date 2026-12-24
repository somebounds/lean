import SomeBounds.Decoupling.TableTransfer.SliceMoment

/-!
# A sufficient condition on sections of order three and above

Losing at most one test block costs no power of p in any mixed term.
The section and its outside coordinates can determine the partition.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails


variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (R : ℝ)

def Thin : Prop :=
  ∀ I : Finset D, 3 ≤ I.card → ∀ x : Outside I L C, 0 < outerWeight P I x →
    ∃ J : Finpartition I, I.card ≤ J.parts.card + 1 ∧
      radius P h I x ≤ R * sliceNorm P J h x

variable {R} {p : ℝ}

theorem thin_fits (hp : 2 ≤ p) (ht : Thin P h R) : Fits P h p R := by
  intro I hi x hx
  obtain ⟨J,hn,hu⟩ := ht I hi x hx
  have he : (I.card : ℝ) ≤ (J.parts.card : ℝ) + 1 := by exact_mod_cast hn
  have hp₀ : 1 ≤ p := by linarith
  refine ⟨J,?_⟩
  rw [mul_left_comm R]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hp₀ (by linarith))
    hu (Real.sqrt_nonneg _) (by positivity)

lemma thin_small (hd : Fintype.card D ≤ 2) : Thin P h 1 := by
  intro I hi
  have := Finset.card_le_univ I
  omega


end SomeBounds.Decoupling.ScalarSections
end

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails


variable {D C : Type*} [Fintype D] [Fintype C] {n : ℕ}
  (P : Marginals D (Fin n) C) (h : ArraySpace D (Fin n) C ℝ) [NeZero n] [Nonempty C]
  {p R : ℝ} [MeasurableSpace C] [MeasurableSingletonClass C]
  (ν : D → Fin n → Measure C) [∀ j i, IsProbabilityMeasure (ν j i)]

theorem summed_thin (hr : 1 ≤ R) (hc : Canonical P h) (ht : Thin P h R)
    (hw : ∀ j i a, P.mass j i a = (ν j i).real {a}) :
    Summed P h (rows ν) (statistic h) (constant D R) := by
  let z := fun _ : D => ((0 : Fin n), Classical.choice (inferInstance : Nonempty C))
  exact summed P h z ν hr hc
    (fun _ hp => fits_mixed P h z hp hr hc (thin_fits P h hp ht)) hw (univ : Finset D).nodup_toList (by simp)

theorem summed_two (hd : Fintype.card D ≤ 2) (hc : Canonical P h)
    (hw : ∀ j i a, P.mass j i a = (ν j i).real {a}) :
    Summed P h (rows ν) (statistic h) (constant D 1) :=
  summed_thin P h ν le_rfl hc (thin_small P h hd) hw

variable [Nonempty D] {t r : ℝ}

theorem thin_at_order (hr : 1 ≤ R) (hc : Canonical P h) (ht : Thin P h R)
    (hw : ∀ j i a, P.mass j i a = (ν j i).real {a})
    (hp : 2 ≤ p) :
    (rows ν).real {X | Real.exp 1 * (multiplier D (constant D R) * scale P h p) <
      ‖statistic h X‖} ≤ Real.exp (-p) :=
  bounded_at_order P h (zero_le_one.trans (constant_ge hr))
    (summed_thin P h ν hr hc ht hw) hp

theorem thin_tail (hr : 1 ≤ R) (hc : Canonical P h) (ht : Thin P h R)
    (hw : ∀ j i a, P.mass j i a = (ν j i).real {a})
    (ht₀ : 0 < t) (hr₀ : 0 ≤ r)
    (hmin : ∀ i ∈ terms (univ : Finset D), A P h i = 0 ∨
      r ≤ (t / A P h i) ^ (2 / ((i.2.parts.card : ℝ) + 2 * (univ \ i.1).card))) :
    (rows ν).real {X | t ≤ ‖statistic h X‖} ≤
      Real.exp (2 - r / (cost (multiplier D (constant D R)) (terms (univ : Finset D)))^2) :=
  bounded_tail P h (constant_ge hr)
    (summed_thin P h ν hr hc ht hw) ht₀ hr₀ hmin


end SomeBounds.Decoupling.ScalarSections
end
