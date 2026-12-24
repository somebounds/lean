import SomeBounds.Decoupling.UniformTail.UPair
import SomeBounds.Decoupling.UniformTail.UConstants

/-!
# Conditions on the number of independent copies for each choice
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {m b k d r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {q u β : ℝ}

def room (m : ℕ) (β : ℝ) (n : (Fin m → Bool) → ℕ) : Prop :=
  (β+gap m)*2^m + (∑ a ∈ rest m, 1/(n a:ℝ)) ≤ 2^m

def fits (D : Fin m → Type*) [∀ j, Fintype (D j)] (b : ℕ) (q : ℝ) : Prop :=
  ∃ (β : ℝ) (n : (Fin m → Bool) → ℕ),
    Controls (16*(b+∑ i, Fintype.card (D i))) m b (b+∑ i, Fintype.card (D i)) q β ∧
    Copies D b n ∧ (∀ a ∈ rest m, n a ≤ cap m) ∧ room m β n

lemma room_gap {n : (Fin m → Bool) → ℕ} (h : room m β n) : β+gap m ≤ 1 := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^m)
  rw [one_mul]
  exact (le_add_of_nonneg_right (sum_nonneg (s := rest m)
    (f := fun a => 1/(n a:ℝ)) fun _ _ => by positivity)).trans h

lemma equal_room (h : β+gap m ≤ 1-1/r) :
    room m β (fun _ => r) := by
  rw [room,sum_const,nsmul_eq_mul,rest_card]
  have hu := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^m)
  linarith only [hu,show 0 ≤ 1/(r:ℝ) by positivity]

lemma one_room (h : (β+gap m)*2^m ≤ 1) : room m β (fun _ => 1) := by
  rw [room,sum_const,nsmul_eq_mul,rest_card,Nat.cast_one,one_div,inv_one]
  linarith

lemma paid (hd : ∑ j, Fintype.card (D j) ≤ 2*b)
    (h : (β+gap m)*2^m ≤ 2^m/4 + 1/2) : room m β (pairCount D b) := by
  unfold room
  linarith only [h,pair_total hd]

end SomeBounds.Decoupling.UniformTail
end
