import SomeBounds.Decoupling.TableTransfer.SliceGrid

/-!
# Scalar moments and partition tails for arbitrary laws

An upper bound on each coefficient is tested on all common finite
measurable grids. The moment estimate at one order also admits a
bound on the sum of powers alone.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails

open FiniteCells
variable {D S : Type*} [Fintype D] [MeasurableSpace S]
  {ds : List D} {n : ℕ} {p R : ℝ} {ν : D → Fin n → Measure S}
  [∀ j i, IsProbabilityMeasure (ν j i)] {g : (D → Fin n) → (D → S) → ℝ}
  {a : Index D → ℝ}

theorem two_sum (hd : Fintype.card D ≤ 2) (H : Kernels ν g p) (hp : 2 ≤ p)
    {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ Q : Questions S, budget (weights (H.input hp Q)) (table ν (questions D Q) g) p ≤ b) :
    (∫ X, ‖original g X‖ ^ p ∂rows ν) ≤ constant D 1 ^ p * b :=
  (grid_sum H hp le_rfl (fun _ => thin_small _ _ hd) hb hu).1

/-- Each entry is the maximum over positive-mass outside cells of the operator norm. -/
def gridA (H : Kernels ν g 2) (Q : Questions S) :=
  A (weights (H.input le_rfl Q)) (table ν (questions D Q) g)

variable [Nonempty D] (H : ∀ p, 2 ≤ p → Kernels ν g p)

theorem grid_bound (hr : 1 ≤ R)
    (ht : ∀ Q : Questions S, Thin (weights ((H 2 le_rfl).input le_rfl Q))
      (table ν (questions D Q) g) R)
    (ha : ∀ Q i, gridA (H 2 le_rfl) Q i ≤ a i) :
    Bound (rows ν) (original g) (multiplier D (constant D R)) (terms (univ : Finset D))
      a (exponent univ) :=
  fun p hp => grid_at_p (H p hp) hp hr ht ha

theorem two_bound (hd : Fintype.card D ≤ 2)
    (ha : ∀ Q i, gridA (H 2 le_rfl) Q i ≤ a i) :
    Bound (rows ν) (original g) (multiplier D (constant D 1)) (terms (univ : Finset D))
      a (exponent univ) :=
  grid_bound H le_rfl (fun _ => thin_small _ _ hd) ha

variable {t r : ℝ}

theorem two_at_order (hd : Fintype.card D ≤ 2)
    (ha : ∀ Q i, gridA (H 2 le_rfl) Q i ≤ a i) (hp : 2 ≤ p) :
    (rows ν).real {X | Real.exp 1 * (multiplier D (constant D 1) * level a p) <
      ‖original g X‖} ≤ Real.exp (-p) :=
  at_order (two_bound H hd ha) hp

theorem two_tail (hd : Fintype.card D ≤ 2)
    (ha : ∀ Q i, gridA (H 2 le_rfl) Q i ≤ a i) (ht : 0 < t) (hr : 0 ≤ r)
    (hmin : ∀ i ∈ terms (univ : Finset D), a i = 0 ∨
      r ≤ (t / a i) ^ (2 / ((i.2.parts.card : ℝ) + 2 * (univ \ i.1).card))) :
    (rows ν).real {X | t ≤ ‖original g X‖} ≤
      Real.exp (2 - r / (cost (multiplier D (constant D 1)) (terms (univ : Finset D)))^2) :=
  partition_tail univ_nonempty (multiplier_ge D (constant_ge le_rfl)) (two_bound H hd ha)
    (fun i _ => (A_nn _ _ i).trans (ha ∅ i)) ht hr hmin


end SomeBounds.Decoupling.ScalarSections
end
