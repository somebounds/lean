import SomeBounds.Decoupling.Complementary.CouplePool
import SomeBounds.Decoupling.Complementary.CoupleCount

/-!
# Use the two counts to bound two contributions to the tail
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Complementary
open Rectangular StrictWindow Packing BinomialTest

variable {m b r n₀ : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {S H : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → ℝ) {t u x y q j k β : ℝ}

def together (r : ℕ) (u x y j k : ℝ) :=
  cost r u (x+y-x*y) j + cost r u (x*y) k

theorem disjoint_cost (a z : Fin m → Bool) (hr : 0 < r)
    (hd : Disjoint (used D a) (used D z))
    (ha : r*(used D a).card ≤ b+(used D a).card)
    (hz : r*(used D z).card ≤ b+(used D z).card)
    (hj : 0 < j) (hk : 0 < k) (hu : 0 < u) (hp : u < rect ν h t D)
    (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ 1) (hy' : y ≤ 1)
    (h₁ : prob ν h t (size D b a) ≤ x) (h₂ : prob ν h t (size D b z) ≤ y) :
    u / rect ν h t D * (joint ν h t D b a + joint ν h t D b z) <
      together r u x y j k := by
  let c := b+(used D a).card-r*(used D a).card
  let d := b+(used D z).card-r*(used D z).card
  have he : c+r*(used D a).card = b+(used D a).card := Nat.sub_add_cancel ha
  have hf : d+r*(used D z).card = b+(used D z).card := Nat.sub_add_cancel hz
  obtain ⟨e,f,hd'⟩ := split_extra c d
  let μ := law (Pool (Σ i, D i) (c+d) r) ν
  let G := toMeasurable (law (Σ i, D i) ν) (box h t D)
  have hg : MeasurableSet G := measurableSet_toMeasurable _ _
  have hp' : (law (Σ i, D i) ν).real G = rect ν h t D := by
    rw [rect,Measure.real,Measure.real,measure_toMeasurable]
  have hlaw (y) : μ.real (piece (matchesRow (c+d) r G) y) = mass (rect ν h t D) y := by
    rw [← hp']
    exact pattern_prob ν (c+d) r G hg y
  refine two_rows hr hj hk hu hp (matches_meas (c+d) r G hg) hlaw
    (cover_meas ν h t (labels r e (used D a))) (cover_meas ν h t (labels r f (used D z)))
    hx hy hx' hy' ?_ ?_ (cover_indep ν h t (separate r hd hd'))
    (fun i => pooled ν h t a i e he (subset_toMeasurable _ _))
    (fun i => pooled ν h t z i f hf (subset_toMeasurable _ _))
  · unfold μ
    rw [cover_prob,labels_size,he,← size_eq]
    exact h₁
  · unfold μ
    rw [cover_prob,labels_size,hf,← size_eq]
    exact h₂

end SomeBounds.Decoupling.Complementary
end
