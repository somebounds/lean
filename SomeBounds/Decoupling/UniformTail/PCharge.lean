import SomeBounds.Decoupling.UniformTail.WindowReal

/-!
# One event shared by several tests
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Packing
open Rectangular StrictWindow


variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ} (B : Fin r → Set Ω) (A : Set Ω) {p w : ℝ}

theorem count_once (hm : MeasurableSet A) (hb : ∀ i, μ.real (B i) = p)
    (ha : ∀ i, w ≤ μ.real (B i ∩ A)) :
    μ.real (⋃ i, B i) ≤ μ.real A + r * (p - w) := by
  have hu : (⋃ i, B i) ⊆ A ∪ ⋃ i, B i \ A := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    by_cases h : x ∈ A
    · exact Or.inl h
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,hi,h⟩)
  refine (measureReal_mono hu).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_iUnion_fintype_le _).trans ?_)))
  have hh (i : Fin r) : μ.real (B i \ A) ≤ p - w := by
    have he := measureReal_inter_add_sdiff (μ := μ) (s := B i) hm
    linarith [hb i,ha i]
  exact (sum_le_sum (s := univ) (fun i _ => hh i)).trans_eq (by simp [mul_sub])

def lost (r : ℕ) (p : ℝ) := (r : ℝ) * p - (1 - (1-p)^r)

def share (r : ℕ) (p q : ℝ) := (q + lost r p) / r

lemma to_share (hr : 0 < r) {q : ℝ} (hu : 1 - (1-p)^r ≤ q + r * (p - w)) :
    w ≤ share r p q := by
  rw [share,le_div_iff₀ (by positivity : (0:ℝ) < r),lost]
  linarith

end SomeBounds.Decoupling.Packing
end
