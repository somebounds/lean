import SomeBounds.Decoupling.TableTransfer.WidthGrid
import SomeBounds.Decoupling.TableTransfer.WidthBounded

/-!
# Two one-row inputs for the scalar partition bounds
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D C S : Type*} [Fintype D] [Fintype C] {n : ℕ} {B p : ℝ}
  (P : Marginals D (Fin n) C) (h : ArraySpace D (Fin n) C ℝ)

section Tables
variable [NeZero n] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
  (ν : D → Fin n → Measure C) [∀ j i, IsProbabilityMeasure (ν j i)]

theorem summed_of_expected (hb : 1 ≤ B) (hc : Canonical P h)
    (he : ∀ p, 2 ≤ p → Expected P p B) (hm : ∀ j i a, P.mass j i a = (ν j i).real {a}) :
    Summed P h (rows ν) (statistic h) (factor D (enlarge D B)) :=
  summed P h ν (enlarge_ge D hb) hc (fun p hp => width_of_expected P hp hb (he p hp)) hm

theorem summed_of_signs (hb : 1 ≤ B) (hc : Canonical P h)
    (hs : ∀ p, 2 ≤ p → BoundedSigns P p B) (hm : ∀ j i a, P.mass j i a = (ν j i).real {a}) :
    Summed P h (rows ν) (statistic h) (factor D (2 * (B + 1))) :=
  summed P h ν (by linarith) hc (fun p hp => width_of_signs P hp hb (hs p hp)) hm

end Tables

open FiniteCells
variable [Nonempty D] [MeasurableSpace S] {ν : D → Fin n → Measure S}
  [∀ j i, IsProbabilityMeasure (ν j i)] {g : (D → Fin n) → (D → S) → ℝ}
  (H : Kernels ν g 2) {M : ℝ}

theorem scalar_of_expected (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) (hb : 1 ≤ B)
    (he : ∀ Q : Questions S, Expected (weights (H.input le_rfl Q)) p B) :
    (∫ X, ‖original g X‖ ^ p ∂rows ν) ≤ factor D (enlarge D B) ^ p * summedPowers H p :=
  scalar H hm hv hp (enlarge_ge D hb) (fun Q => width_of_expected _ hp hb (he Q))

theorem scalar_of_signs (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) (hb : 1 ≤ B)
    (hs : ∀ Q : Questions S, BoundedSigns (weights (H.input le_rfl Q)) p B) :
    (∫ X, ‖original g X‖ ^ p ∂rows ν) ≤ factor D (2 * (B + 1)) ^ p * summedPowers H p :=
  scalar H hm hv hp (by linarith) (fun Q => width_of_signs _ hp hb (hs Q))

theorem order_of_signs (hm : 0 ≤ M) (hv : Uniform ν g M) (hb : 1 ≤ B)
    (hs : ∀ p, 2 ≤ p → ∀ Q : Questions S, BoundedSigns (weights (H.input le_rfl Q)) p B)
    (hp : 2 ≤ p) :
    (rows ν).real {X | Real.exp 1 * (multiplier D (factor D (2 * (B + 1))) *
      level (envelope H) p) < ‖original g X‖} ≤ Real.exp (-p) :=
  grid_order H hm hv (by linarith) (fun p hp Q => width_of_signs _ hp hb (hs p hp Q)) hp

theorem tail_of_signs {t r : ℝ} (hm : 0 ≤ M) (hv : Uniform ν g M) (hb : 1 ≤ B)
    (hs : ∀ p, 2 ≤ p → ∀ Q : Questions S, BoundedSigns (weights (H.input le_rfl Q)) p B)
    (ht : 0 < t) (hr : 0 ≤ r)
    (hmin : ∀ i ∈ terms (univ : Finset D), envelope H i = 0 ∨
      r ≤ (t / envelope H i) ^ (2 / ((i.2.parts.card : ℝ) + 2 * (univ \ i.1).card))) :
    (rows ν).real {X | t ≤ ‖original g X‖} ≤
      Real.exp (2 - r / (cost (multiplier D (factor D (2 * (B + 1))))
        (terms (univ : Finset D)))^2) :=
  grid_tail H hm hv (by linarith) (fun p hp Q => width_of_signs _ hp hb (hs p hp Q)) ht hr hmin

end SomeBounds.Decoupling.RowWidth
end
