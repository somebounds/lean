import SomeBounds.Decoupling.UniformTail.PCommon
import SomeBounds.Decoupling.UniformTail.PCharge
import SomeBounds.Decoupling.UniformTail.PLift
import SomeBounds.Decoupling.UniformTail.PProduct

/-!
# A joint tail bound from disjoint blocks in the ordinary sample
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Packing
open Rectangular StrictWindow

variable {m b r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {S H E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → E) (t : ℝ)

def joint (D : Fin m → Type*) [∀ j, Fintype (D j)] (b : ℕ) (a : Fin m → Bool) :=
  (law (Labels b D) ν).real (bothEvents h t D b a)

lemma in_pool (a : Fin m → Bool) (c : ℕ) (i : Fin r)
    (hc : c + r * (used D a).card = b + (used D a).card)
    {G : Set ((Σ j, D j) → S)} {A : Set (Pool (Σ j, D j) c r → S)}
    (hg : box h t D ⊆ G) (ha : onSet h t (positions (used D a) c r) ⊆ A) :
    joint ν h t D b a ≤
      (law (Pool (Σ j, D j) c r) ν).real ({x | x ∘ row c i ∈ G} ∩ A) := by
  refine (cylinder ν (place (used D a) c i hc) (bothEvents h t D b a)).trans (measureReal_mono ?_)
  intro x hx
  have hu := included h t (D := D) (b := b) a c i hc x hx
  exact ⟨hg hu.1,ha hu.2⟩

lemma packed (a : Fin m → Bool) (hr : 0 < r)
    (hfit : r * (used D a).card ≤ b + (used D a).card) :
    joint ν h t D b a ≤ share r (rect ν h t D) (prob ν h t (size D b a)) := by
  let c := b + (used D a).card - r * (used D a).card
  have hc : c + r * (used D a).card = b + (used D a).card := Nat.sub_add_cancel hfit
  let μ := law (Pool (Σ j, D j) c r) ν
  let Y := positions (used D a) c r
  let A := toMeasurable μ (onSet h t Y)
  let G := toMeasurable (law (Σ j, D j) ν) (box h t D)
  let B (i : Fin r) := {x : Pool (Σ j, D j) c r → S | x ∘ row c i ∈ G}
  have hg : MeasurableSet G := measurableSet_toMeasurable _ _
  have hp : (law (Σ j, D j) ν).real G = rect ν h t D := by
    rw [rect,Measure.real,Measure.real,measure_toMeasurable]
  have hu : μ.real A ≤ prob ν h t (size D b a) := by
    have he : Y.card = size D b a := by rw [size_eq]; exact (positions_card _ _ _).trans hc
    rw [← he]
    refine le_trans ?_ (onSet_le ν h t Y)
    unfold Measure.real A
    rw [measure_toMeasurable]
  have hl (i : Fin r) : μ.real (B i) = rect ν h t D :=
    ((select_law ν (row c i)).measureReal_preimage hg.nullMeasurableSet).trans hp
  have hj (i : Fin r) : joint ν h t D b a ≤ μ.real (B i ∩ A) :=
    in_pool ν h t a c i hc (subset_toMeasurable _ _) (subset_toMeasurable _ _)
  have hu' : μ.real (⋃ i, B i) = 1 - (1 - rect ν h t D)^r :=
    (any_prob ν r c G hg).trans (by rw [hp])
  apply to_share hr
  rw [← hu']
  exact (count_once μ B A (measurableSet_toMeasurable _ _) hl hj).trans (add_le_add hu le_rfl)

end SomeBounds.Decoupling.Packing
end
