import SomeBounds.Decoupling.UniformTail.UPlan
import SomeBounds.Decoupling.UniformTail.UTests
import SomeBounds.Decoupling.UniformTail.UHalf
import SomeBounds.Decoupling.UniformTail.UMany

/-!
# Allocating copies uniformly over the sample sizes
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {m b k d r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {q u β : ℝ}

lemma short_fit (hm : 2 ≤ m) (hb : m ≤ b) (hd : ∑ j, Fintype.card (D j) = d)
    (hl : b < d) (hq : q ≤ eta m) : fits D b q := by
  have he := regular hm hb (Nat.le_add_right b d) hq
  unfold fits
  rw [hd]
  by_cases hs : 2*b < d
  · have hc : 1 ≤ cap m := (by decide : 1 ≤ 2).trans (cap_large m)
    refine ⟨_,fun _ => 1,he,fits_all D (by decide : 1 ≤ 1) (by simp),fun _ _ => hc,one_room ?_⟩
    rw [add_assoc,← two_mul]
    exact third hm hb hs
  have hx : ∑ j, Fintype.card (D j) ≤ 2*b := by omega
  refine ⟨_,pairCount D b,he,pair_fit D b,?_,paid hx ?_⟩
  · intro a _
    exact le_trans (by unfold pairCount; split <;> omega : pairCount D b a ≤ 2) (cap_large m)
  rw [add_assoc,← two_mul]
  exact half hm hb hl

lemma long_fit (hm : 2 ≤ m) (hb : m ≤ b) (hd : ∑ j, Fintype.card (D j) = d)
    (hp : 1 ≤ d) (hl : d ≤ b) (hq : q ≤ eta m) : fits D b q := by
  let r := b/d+1
  have hr : 2 ≤ r := Nat.succ_le_succ ((Nat.le_div_iff_mul_le hp).mpr (by simpa using hl))
  have hf : (r-1) * (∑ j, Fintype.card (D j)) ≤ b := by
    rw [hd]
    exact Nat.div_mul_le_self b d
  unfold fits
  rw [hd]
  rcases le_total r (cap m) with hs|hs
  · refine ⟨_,fun _ => r,regular hm hb (Nat.le_add_right b d) hq,
      fits_all D (by omega : 1 ≤ r) hf,fun _ _ => hs,equal_room ?_⟩
    rw [add_assoc,← two_mul]
    exact many hm hb hr (Nat.lt_mul_div_succ b hp) hs
  have he := (Nat.mul_le_mul_right (∑ j, Fintype.card (D j))
    (Nat.sub_le_sub_right hs 1)).trans hf
  exact ⟨_,fun _ => cap m,longer hm hb hl hq,fits_all D (le_trans (by decide : 1 ≤ 2)
    (cap_large m)) he,fun _ _ => le_rfl,equal_room (long_margin m)⟩

end SomeBounds.Decoupling.UniformTail
end
