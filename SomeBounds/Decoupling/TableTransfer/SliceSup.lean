import SomeBounds.Decoupling.TableTransfer.SliceMax

/-!
# Summed powers on the original probability space

Use one common grid for the entire sum. Taking its supremum preserves
all the sums over labels and the powers inside the outer integrals.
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

variable (H : Kernels ν g 2) {M : ℝ}

def amounts (p : ℝ) (Q : Questions S) :=
  budget (weights (H.input le_rfl Q)) (table ν (questions D Q) g) p

def summedPowers (p : ℝ) := ⨆ Q, amounts H p Q

variable [Nonempty D]

theorem amounts_bdd (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) :
    BddAbove (Set.range (amounts H p)) := by
  let B := Real.exp (2 * Fintype.card D) * level (envelope H) p
  refine ⟨∑ _i ∈ terms (univ : Finset D), B^p,?_⟩
  rintro _ ⟨Q,rfl⟩
  have he := level_le (H.input le_rfl Q) hp (grid_le H hm hv Q)
  refine sum_le_sum fun i _ => (summedTerm_le _ _ hp i).trans ?_
  exact Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (scale_nn _ _ hp))
    (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le) (by linarith)

theorem scalar_sum (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) (hr : 1 ≤ R)
    (ht : ∀ Q : Questions S, Thin (weights (H.input le_rfl Q)) (table ν (questions D Q) g) R) :
    (∫ X, ‖original g X‖ ^ p ∂rows ν) ≤ constant D R ^ p * summedPowers H p := by
  have hb : 0 ≤ summedPowers H p := Real.iSup_nonneg fun Q => budget_nn _ _ hp
  exact (grid_sum (bounded_kernels H hv p hp) hp hr ht hb
    (fun Q => le_ciSup (amounts_bdd H hm hv hp) Q)).1

theorem scalar_sum_two (hd : Fintype.card D ≤ 2) (hm : 0 ≤ M) (hv : Uniform ν g M) (hp : 2 ≤ p) :
    (∫ X, ‖original g X‖ ^ p ∂rows ν) ≤ constant D 1 ^ p * summedPowers H p :=
  scalar_sum H hm hv hp le_rfl (fun _ => thin_small _ _ hd)


end SomeBounds.Decoupling.ScalarSections
end
