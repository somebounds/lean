import SomeBounds.Decoupling.TableTransfer.ProjResult
import SomeBounds.Decoupling.TableTransfer.CutTogether

/-!
# The scalar partition moment and both tails from one frozen contraction
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D C S : Type*} [Fintype D] [Fintype C] {n : ℕ} {B p : ℝ}
  (P : Marginals D (Fin n) C) (h : ArraySpace D (Fin n) C ℝ)

section Tables
variable [NeZero n] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
  (ν : D → Fin n → Measure C) [∀ j i, IsProbabilityMeasure (ν j i)]

theorem summed_of_cut (hb : 1 ≤ B) (hc : Canonical P h)
    (hs : ∀ p, 2 ≤ p → OneCut P p B) (hm : ∀ j i a, P.mass j i a = (ν j i).real {a}) :
    Summed P h (rows ν) (statistic h) (factor D (2 * (gain (RowWidth.count D * B) + 1))) :=
  summed_of_fixed P h ν (one_le_mul_of_one_le_of_one_le (count_ge D) hb)
    hc (fun p hp => fixed_of_cut P hp hb (hs p hp)) hm

end Tables

open FiniteCells
variable [Nonempty D] [MeasurableSpace S] {ν : D → Fin n → Measure S}
  [∀ j i, IsProbabilityMeasure (ν j i)] {g : (D → Fin n) → (D → S) → ℝ}
  (H : Kernels ν g 2) {M : ℝ}

theorem scalar_of_cut (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) (hb : 1 ≤ B)
    (hs : ∀ Q : Questions S, OneCut (weights (H.input le_rfl Q)) p B) :
    (∫ X, ‖original g X‖ ^ p ∂rows ν) ≤ factor D (2 * (gain (RowWidth.count D * B) + 1)) ^ p * summedPowers H p :=
  scalar_of_fixed H hm hv hp (one_le_mul_of_one_le_of_one_le (count_ge D) hb)
    (fun Q => fixed_of_cut _ hp hb (hs Q))

theorem order_of_cut (hm : 0 ≤ M) (hv : Uniform ν g M) (hb : 1 ≤ B)
    (hs : ∀ p, 2 ≤ p → ∀ Q : Questions S, OneCut (weights (H.input le_rfl Q)) p B)
    (hp : 2 ≤ p) :
    (rows ν).real {X | Real.exp 1 * (multiplier D (factor D (2 * (gain (RowWidth.count D * B) + 1))) *
      level (envelope H) p) < ‖original g X‖} ≤ Real.exp (-p) :=
  order_of_fixed H hm hv (one_le_mul_of_one_le_of_one_le (count_ge D) hb)
    (fun p hp Q => fixed_of_cut _ hp hb (hs p hp Q)) hp

theorem tail_of_cut {t r : ℝ} (hm : 0 ≤ M) (hv : Uniform ν g M) (hb : 1 ≤ B)
    (hs : ∀ p, 2 ≤ p → ∀ Q : Questions S, OneCut (weights (H.input le_rfl Q)) p B)
    (ht : 0 < t) (hr : 0 ≤ r)
    (hmin : ∀ i ∈ terms (univ : Finset D), envelope H i = 0 ∨
      r ≤ (t / envelope H i) ^ (2 / ((i.2.parts.card : ℝ) + 2 * (univ \ i.1).card))) :
    (rows ν).real {X | t ≤ ‖original g X‖} ≤
      Real.exp (2 - r / (HigherTails.cost (multiplier D (factor D (2 * (gain (RowWidth.count D * B) + 1))))
        (terms (univ : Finset D)))^2) :=
  tail_of_fixed H hm hv (one_le_mul_of_one_le_of_one_le (count_ge D) hb)
    (fun p hp Q => fixed_of_cut _ hp hb (hs p hp Q)) ht hr hmin

end SomeBounds.Decoupling.FixedRow
end
