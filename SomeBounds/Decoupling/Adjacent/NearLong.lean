import SomeBounds.Decoupling.Adjacent.NearResult
import SomeBounds.Decoupling.UniformTail.NearBinomial

/-!
# A strict comparison when the initial sample holds many rectangles
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.Adjacent
open Rectangular StrictWindow Packing OutsideWindow UniformTail

universe u v w
variable {m b r d N : ℕ} {D : Fin m → Type u} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    {S : Type v} {H : Type w} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → ℝ)
    {t q : ℝ}

/-- Only the probability at the next size is needed for the initial-sample bound. -/
theorem long_criterion (hm : 2 ≤ m) (ht : 0 < t) (hg : ∀ l, Measurable (h l))
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hr : 1 ≤ r) (hfit : (r - 1) * (∑ i, Fintype.card (D i)) ≤ b)
    (htail : ∀ k, b < k → k ≤ b+∑ i, Fintype.card (D i) → prob ν h t k ≤ q)
    {u : ℝ} (hu : prob ν h t (b+1) ≤ u)
    (hd : 0 < fraction m - u - (2^m-1)*q)
    (he : (2^m-1)^2 * ((1-2^m*q)*(1-q)) ≤ r*2^m*(fraction m - u - (2^m-1)*q)^2) :
    rect ν h t D ≤ 2^m*q := by
  have hD : 0 < ∑ i, Fintype.card (D i) := by
    let i : Fin m := ⟨0,by omega⟩
    exact lt_of_lt_of_le (Fintype.card_pos (α := D i))
      (single_le_sum (f := fun i => Fintype.card (D i)) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hq := (prob_nn ν h t _).trans (htail _ (Nat.lt_add_of_pos_right hD) le_rfl)
  have hβ : 1-fraction m+u < 1 := by
    have hh : 0 ≤ (2^m-1)*q := mul_nonneg (rest_pos (show 0 < m by omega)).le hq
    linarith only [hd,hh]
  refine BinomialTest.size_bound ν h (by omega) ht (near le_rfl fun i =>
    Nat.lt_add_of_pos_right (Fintype.card_pos (α := D i))) hs hβ
    (sides_next ν h hm ht hg hu) hr hfit hq ?_ ?_ htail
  · linarith only [hd]
  rw [show 1-(1-fraction m+u) = fraction m-u by ring]
  exact he

theorem long_window (hm : 2 ≤ m) (ht : 0 < t) (hg : ∀ l, Measurable (h l))
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hr : 1 ≤ r) (hfit : (r - 1) * (∑ i, Fintype.card (D i)) ≤ b)
    (htail : ∀ k, b < k → k ≤ b+∑ i, Fintype.card (D i) → prob ν h t k ≤ q)
    (hq : 2^m*q ≤ fraction m/2) (hlen : 4*(2:ℝ)^m ≤ r*(fraction m)^2) :
    rect ν h t D ≤ 2^m*q := by
  have hD : 0 < ∑ i, Fintype.card (D i) := by
    let i : Fin m := ⟨0,by omega⟩
    exact lt_of_lt_of_le (Fintype.card_pos (α := D i))
      (single_le_sum (f := fun i => Fintype.card (D i)) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hu : prob ν h t (b+1) ≤ q := htail _ (Nat.lt_succ_self b) (Nat.add_le_add_left hD b)
  have hn := (prob_nn ν h t (b+1)).trans hu
  have hc := fraction_pos m
  have hk := rest_pos (show 0 < m by omega)
  have hmargin : fraction m / 2 ≤ fraction m - q - (2^m-1)*q := by linarith only [hq]
  refine long_criterion ν h hm ht hg hs hr hfit htail hu
    ((half_pos hc).trans_le hmargin) ?_
  have ha : (1-2^m*q)*(1-q) ≤ 1 := by
    have hpos : 0 ≤ 1-2^m*q := by linarith only [hq,fraction_le m]
    exact (mul_le_of_le_one_right hpos (by linarith)).trans
      (sub_le_self _ (by positivity))
  have hk' : ((2:ℝ)^m-1)^2 ≤ (2^m)^2 :=
    pow_le_pow_left₀ hk.le (by linarith) _
  refine le_trans (mul_le_of_le_one_right (sq_nonneg _) ha) (hk'.trans ?_)
  have he := mul_le_mul_of_nonneg_right hlen (show (0:ℝ) ≤ 2^m by positivity)
  have hf := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hc).le hmargin 2)
    (show (0:ℝ) ≤ r*2^m by positivity)
  exact le_trans (by linarith only [he]) hf

end SomeBounds.Decoupling.Adjacent
end
