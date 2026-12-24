import SomeBounds.Decoupling.UniformTail.PPack

/-!
# Count ordinary tail events only on a large rectangle
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Packing
open Rectangular StrictWindow

variable {m b r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {S H E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → E) (t : ℝ)

variable [NormedSpace ℝ E] {t β : ℝ}

def Copies (D : Fin m → Type*) [∀ j, Fintype (D j)] (b : ℕ)
    (n : (Fin m → Bool) → ℕ) : Prop :=
  ∀ a ∈ rest m, 0 < n a ∧ n a * (used D a).card ≤ b + (used D a).card

theorem joint_sum (hm : 0 < m) (ht : 0 < t)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β ≤ 1) (hc : Balls ν h b t β) :
    (1 - β) * rect ν h t D ≤ ∑ a ∈ rest m, joint ν h t D b a := by
  let μ := (law (Fin b) ν).prod (law (Σ j, D j) ν)
  let F := ⋃ a ∈ rest m, combine b D ⁻¹' bothEvents h t D b a
  have hu : μ.real F ≤ ∑ a ∈ rest m, joint ν h t D b a := by
    refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun a _ => ?_)
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      ((combine_law (D := D) ν b).measure_preimage_le (bothEvents h t D b a))
  refine le_trans ?_ hu
  refine from_bad_section _ _ _ _ hβ fun y hy => ?_
  refine uniform_limit (law (Fin b) ν) (quiet h b y) (quiet_mono h b y) t _
    ?_ (quiet_le ν h hm ht hs hc y hy)
  intro x hx
  apply to_quiet h t hm
  intro hg
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hg
  obtain ⟨ha,he⟩ := Set.mem_iUnion.mp ha
  exact hx (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,hy,he⟩⟩)

theorem shared_tails (hm : 0 < m) (ht : 0 < t)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β ≤ 1) (hc : Balls ν h b t β)
    (n : (Fin m → Bool) → ℕ) (hn : Copies D b n) :
    (1 - β) * rect ν h t D ≤ ∑ a ∈ rest m,
      share (n a) (rect ν h t D) (prob ν h t (size D b a)) :=
  (joint_sum ν h hm ht hs hβ hc).trans
    (sum_le_sum fun a ha => packed ν h t a (hn a ha).1 (hn a ha).2)

end SomeBounds.Decoupling.Packing
end
