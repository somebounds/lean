import SomeBounds.Decoupling.StoppedGrowth.BlockOld

/-!
# Combining the contributions in a block

Each number of old labels contributes one kernel. Summing their
moments costs only a factor depending on the order and p.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {H E K : Type*} [Fintype H] [Fintype K] [Nonempty K]
  [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ}

lemma add_power (hp : 1 ≤ p) (v : K → ℝ) :
    |∑ k, v k|^p ≤ (Fintype.card K : ℝ)^p * ∑ k, |v k|^p := by
  refine (total_power hp v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h (k : K) : |v k|^p ≤ ∑ i, |v i|^p :=
    single_le_sum (f := fun i => |v i|^p) (fun i _ => by positivity) (mem_univ k)
  have he := expect_le_expect (s := univ) fun k _ => h k
  rwa [Fintype.expect_const] at he

theorem add_D (b : ℕ) (hp : 1 ≤ p) {F : K → (H → E) → ℝ} (h : ∀ k, Kernel μ p (F k)) :
    D (Fin b) μ p (row univ F) ^ p ≤
      (Fintype.card K : ℝ)^p * ∑ k, D (Fin b) μ p (F k) ^ p := by
  simp only [power_D _ _ _ hp]
  have h0 := ((Kernel.sum h hp).blocks (Fin b) hp).power_int hp
  have hi (k) := ((h k).blocks (Fin b) hp).power_int hp
  have he (y : H → Fin b → E) : box (Fin b) (row univ F) y =
      ∑ k, box (Fin b) (F k) y := by
    unfold box row
    rw [sum_comm]
  unfold moment
  rw [← integral_finsetSum univ (fun k _ => hi k),← integral_const_mul]
  refine integral_mono h0 ((integrable_finsetSum univ (fun k _ => hi k)).const_mul _) fun y => ?_
  simp only [he]
  exact add_power hp (fun k => box (Fin b) (F k) y)

lemma add_D_extended (b : ℕ) (hp : 1 ≤ p) {F : K → (H → E) → ℝ}
    (h : ∀ k, Kernel μ p (F k)) :
    ENNReal.ofReal (D (Fin b) μ p (row univ F) ^ p) ≤
      ENNReal.ofReal ((Fintype.card K : ℝ)^p) * ∑ k, ENNReal.ofReal (D (Fin b) μ p (F k) ^ p) := by
  refine (ENNReal.ofReal_le_ofReal (add_D b hp h)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Real.rpow_nonneg (D_nonneg _ _ _ _) p)]

end SomeBounds.Decoupling.StoppedBlocks
end
