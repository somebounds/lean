import SomeBounds.Decoupling.UniformTail.LPass
import SomeBounds.Decoupling.UniformTail.LSides

/-!
# The original constants using only probabilities in the strict window
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

universe u v w
variable {m b r d N : ℕ} {D : Fin m → Type u} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    {S : Type v} {H : Type w} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → ℝ)
    {t q : ℝ}

theorem finite_test (hm : 1 ≤ m) (hb : m ≤ b) (ht : 0 < t)
    (hd : ∑ j, Fintype.card (D j) = d) (hd' : 0 < d)
    (hg : ∀ l, Measurable (h l)) (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hn : b+d+m ≤ N) (hr : 1 ≤ r) (hfit : (r-1)*d ≤ b)
    (hp : passes (2^m) r (budget N m b (b+d) q) q)
    (htail : ∀ k, b < k → k ≤ b+d → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m * q := by
  have hu := htail _ (Nat.lt_add_of_pos_right hd') le_rfl
  have hc := initial ν hg hm ht hb (Nat.le_add_right b d) hn hu
  obtain ⟨hβ,u,hu₁,hu₂,he⟩ := hp
  refine uniform_cutoff ν h hm ht (near le_rfl fun j =>
    Nat.lt_add_of_pos_right (Fintype.card_pos (α := D j))) hs hβ
    (sides_balls ν h hc) hr ?_ hu₁ hu₂ he ((prob_nn ν h t _).trans hu) ?_
  · rw [hd]
    exact hfit
  rw [hd]
  exact htail

/-- The cutoff depends on the order, the initial size and the total block size only. -/
theorem small_tails (hm : 2 ≤ m) (hb : m ≤ b) (hd : 1 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (D : Fin m → Type u) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)],
      (∑ j, Fintype.card (D j)) = d →
    ∀ {S : Type v} {H : Type w} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (h : H → (Fin m → S) → ℝ), (∀ l, Measurable (h l)) →
      (∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x) →
    ∀ {t q : ℝ}, 0 < t → q ≤ ε →
      (∀ k, b < k → k ≤ b+d → prob ν h t k ≤ q) → rect ν h t D ≤ 2^m * q := by
  obtain ⟨ε,hε,N,hn,hp⟩ := threshold hm hb hd
  refine ⟨ε,hε,?_⟩
  intro D _ _ he S H _ ν _ h hg hs t q ht hq htail
  exact finite_test ν h (by omega) hb ht he hd hg hs hn (Nat.succ_pos _)
    (Nat.div_mul_le_self b d) (hp q hq) htail

end SomeBounds.Decoupling.OutsideWindow
end
