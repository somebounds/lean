import SomeBounds.Decoupling.UniformTail.WindowPoint

/-!
# An initial tail condition for individual kernels

For real functions either direction of a deviation can suffice for
the empty choice. Its direction and the kernel can be fixed before
drawing the initial sample.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.StrictWindow
open Rectangular

variable {m : ℕ} {S E H : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    {D : Fin m → Type*} [∀ j, Fintype (D j)] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → E) (t : ℝ)

lemma union_le (b : ℕ) :
    ((law (Fin b) ν).prod (law (Σ j, D j) ν)).real (other h t b D) ≤
      ∑ a ∈ rest m, prob ν h t (size D b a) :=
  (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun a _ => other_le ν h t b a)

variable {t} {β B : ℝ} {n₀ b : ℕ} [NormedSpace ℝ E]

def Balls (b : ℕ) (t β : ℝ) : Prop :=
  ∀ l v, (law (Fin b) ν).real
    {x | ‖v - originSign m • sumOn b (h l) x‖ < ‖v‖ - t} ≤ β

theorem quiet_le (hm : 0 < m) (ht : 0 < t)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hc : Balls ν h b t β) (y : (Σ j, D j) → S) (hy : y ∈ box h t D)
    (u : ℝ) (hu : u < t) :
    (law (Fin b) ν).real (quiet h b y u) ≤ β := by
  obtain ⟨l,hl⟩ := large_coordinate h hm ht y hy hu
  refine le_trans (measureReal_mono ?_) (hc l (center (h l) y))
  intro x hx
  exact lt_of_le_of_lt (near_center h b hs y hx l) (lt_sub_iff_add_lt'.mpr hl)

theorem directional (hm : 0 < m) (ht : 0 < t)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β ≤ 1) (hc : Balls ν h b t β) :
    (1 - β) * rect ν h t D ≤ ∑ a ∈ rest m, prob ν h t (size D b a) := by
  refine le_trans ?_ (union_le ν h t b)
  refine from_bad_section _ _ _ _ hβ fun y hy => ?_
  exact uniform_limit (law (Fin b) ν) (quiet h b y) (quiet_mono h b y) t _
    (fun x hx => to_quiet h t hm b y x hx) (quiet_le ν h hm ht hs hc y hy)

theorem balls_strict (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hc : Balls ν h b t β) (hp : β * 2^m ≤ 1) (hB : 0 ≤ B)
    (hq : ∀ k, n₀ < k → k ≤ n₀ + ∑ j, Fintype.card (D j) → prob ν h t k ≤ B) :
    rect ν h t D ≤ 2^m * B := by
  have he : β ≤ 1 := by
    by_contra! hu
    exact hp.not_gt (hu.trans_le (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))))
  exact from_weighted ν h hm ht hb hp (directional ν h hm ht hs he hc) hB hq

end SomeBounds.Decoupling.StrictWindow
end
