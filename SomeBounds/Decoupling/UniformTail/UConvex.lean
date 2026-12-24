import SomeBounds.Decoupling.UniformTail.UDeletion

/-!
# Convexity under deletion in powers two and four
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

def moment (j p : ℕ) (f : Finset I → ℝ) := avg j fun A => f A ^ p

omit [DecidableEq I] in
lemma moment_nn {p : ℕ} (he : Even p) (j : ℕ) (f : Finset I → ℝ) :
    0 ≤ moment j p f := avg_nn fun _ _ => he.pow_nonneg _

omit [Fintype I] in
lemma up_square (g : Finset I → ℝ) (A : Finset I) :
    (up g A)^2 ≤ (A.card:ℝ) * up (fun B => g B ^ 2) A := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun i => g (A.erase i))
  simpa only [up,one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using h

omit [Fintype I] in
lemma convex_step {f : Finset I → ℝ} (hf : Consistent m f) (A : Finset I)
    (ha : m < A.card) {p : ℕ} (hp : p = 2 ∨ p = 4) :
    (A.card:ℝ)*(scaled m f A)^p ≤ up (fun B => (scaled m f B)^p) A := by
  have hpos : 0 < (A.card:ℝ) := by exact_mod_cast (Nat.zero_le m).trans_lt ha
  have he : (A.card:ℝ)*(scaled m f A)^2 ≤ up (fun B => (scaled m f B)^2) A := by
    apply le_of_mul_le_mul_left _ hpos
    rw [← mul_assoc,← sq,← mul_pow,← scale_up hf A ha]
    exact up_square _ _
  rcases hp with rfl|rfl
  · exact he
  have hh := (pow_le_pow_left₀ (by positivity) he 2).trans
    (up_square (fun B => scaled m f B ^ 2) A)
  simp only [← pow_mul,show 2*2 = 4 from rfl,mul_pow] at hh
  apply le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc,← sq]
  exact hh

theorem scaled_mono {f : Finset I → ℝ} (hf : Consistent m f) {p : ℕ}
    (hp : p = 2 ∨ p = 4) (hm : m ≤ j) (hj : j ≤ k) (hk : k ≤ Fintype.card I) :
    moment k p (scaled m f) ≤ moment j p (scaled m f) := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k hj ih =>
    refine le_trans (avg_down _ hk ?_) (ih (by omega))
    intro A ha
    have he := on_level.mp ha
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,← he]
    exact convex_step hf A (by omega) hp

end SomeBounds.Decoupling.UniformTail
end
