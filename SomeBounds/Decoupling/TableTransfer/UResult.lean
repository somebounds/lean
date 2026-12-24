import SomeBounds.Decoupling.TableTransfer.UGaussian

/-!
# Scalar partition bounds for every order
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTransfer
open GaussianMeasure GaussianLipConcen
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth FixedRow

variable {D C S : Type*} [Fintype D] [Fintype C] {n : ℕ} {p : ℝ}
  (P : Marginals D (Fin n) C) (h : ArraySpace D (Fin n) C ℝ)

def multiplierOf (D : Type*) [Fintype D] :=
  factor D (2 * (gain (RowWidth.count D * transfer (TableTensor.constant (Fintype.card D))) + 1))

section Tables
variable [NeZero n] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
  (ν : D → Fin n → Measure C) [∀ j i, IsProbabilityMeasure (ν j i)]

theorem summed (hc : Canonical P h) (hm : ∀ j i a, P.mass j i a = (ν j i).real {a}) :
    Summed P h (rows ν) (statistic h) (multiplierOf D) :=
  summed_of_gaussian P h ν (TableTensor.constant_ge _) hc (gaussian P) hm

end Tables

open FiniteCells
variable [Nonempty D] [MeasurableSpace S] {ν : D → Fin n → Measure S}
  [∀ j i, IsProbabilityMeasure (ν j i)] {g : (D → Fin n) → (D → S) → ℝ}
  (H : Kernels ν g 2) {M : ℝ}

theorem moment (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) :
    (∫ X, ‖original g X‖ ^ p ∂rows ν) ≤ multiplierOf D ^ p * summedPowers H p :=
  scalar_of_gaussian H hm hv hp (TableTensor.constant_ge _) (fun _ => gaussian _ p hp)

theorem order_tail (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) :
    (rows ν).real {X | Real.exp 1 * (multiplier D (multiplierOf D) * level (envelope H) p) <
      ‖original g X‖} ≤ Real.exp (-p) :=
  order_of_gaussian H hm hv (TableTensor.constant_ge _) (fun b hb _ => gaussian _ b hb) hp

theorem threshold_tail {t r : ℝ} (hm : 0 ≤ M) (hv : Uniform ν g M)
    (ht : 0 < t) (hr : 0 ≤ r)
    (hmin : ∀ i ∈ terms (univ : Finset D), envelope H i = 0 ∨
      r ≤ (t / envelope H i) ^ (2 / ((i.2.parts.card : ℝ) + 2 * (univ \ i.1).card))) :
    (rows ν).real {X | t ≤ ‖original g X‖} ≤
      Real.exp (2 - r / (HigherTails.cost (multiplier D (multiplierOf D))
        (terms (univ : Finset D)))^2) :=
  tail_of_gaussian H hm hv (TableTensor.constant_ge _) (fun b hb _ => gaussian _ b hb)
    ht hr hmin

end SomeBounds.Decoupling.TableTransfer
end
