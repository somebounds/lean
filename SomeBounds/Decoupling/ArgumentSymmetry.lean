module

public import SomeBounds.Decoupling.ConvexDecoupling
public import SomeBounds.Decoupling.TangentVariance
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Tactic.FinCases

open MeasureTheory Finset
open scoped Classical ENNReal
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.ArgumentSymmetry

open TangentVariance.Sharp (coin sign)

/-- Opposite signs for the two orders, with symmetric arguments in both. -/
def kernel (i : Fin 2 ↪ Fin 2) (x : Fin 2 → Bool) : ℝ :=
  (if i 0 = 0 then 1 else -1) * (sign (x 0) + sign (x 1))

theorem measurable_kernel (i) : Measurable (kernel i) := measurable_of_countable _

theorem symmetric (i) (x) (p : Equiv.Perm (Fin 2)) : kernel i (x ∘ p) = kernel i x := by
  have he := Equiv.sum_comp p (fun j => sign (x j))
  unfold kernel
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at he
  exact congrArg (_ * ·) he

private def straight := Function.Embedding.refl (Fin 2)
private def flipped := (Equiv.swap (0 : Fin 2) 1).toEmbedding

private theorem pairs (g : (Fin 2 ↪ Fin 2) → ℝ) :
    orderedSum g = g straight + g flipped := by
  have h : straight ≠ flipped := by
    intro e
    have h := congrArg (fun i : Fin 2 ↪ Fin 2 => i 0) e
    simp [straight, flipped] at h
  have e : ({straight, flipped} : Finset (Fin 2 ↪ Fin 2)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
    simp [h, Nat.descFactorial]
  unfold orderedSum
  rw [← e, sum_pair h]

theorem coupled_zero (x) : coupled kernel x = 0 := by
  unfold coupled
  rw [pairs]
  simp [kernel, straight, flipped]
  ring

def witness (i j : Fin 2) : Bool := decide (i = j)

theorem witness_value : decoupled kernel witness = 4 := by
  unfold decoupled
  rw [pairs]
  norm_num [kernel, sign, witness, straight, flipped]

private theorem coin_mass (b : Bool) : 0 < coin {b} := by
  cases b <;> simp [coin]

/-- The reverse inequality fails for every constant, already with the identity loss. -/
theorem fails (C : ℝ) :
    (∫⁻ x, ENNReal.ofReal (C * ‖coupled kernel x‖) ∂Measure.pi (fun _ : Fin 2 => coin)) <
      ∫⁻ y, ENNReal.ofReal ‖decoupled kernel y‖
        ∂Measure.pi (fun _ : Fin 2 => Measure.pi fun _ : Fin 2 => coin) := by
  simp only [coupled_zero, norm_zero, mul_zero, ENNReal.ofReal_zero, lintegral_zero]
  rw [lintegral_fintype]
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ witness))
  apply ENNReal.mul_pos
  · rw [witness_value]
    exact (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (by norm_num : (4 : ℝ) ≠ 0))).ne'
  · simp only [Measure.pi_singleton]
    exact prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => (coin_mass _).ne'

end SomeBounds.Decoupling.ArgumentSymmetry
