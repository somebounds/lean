import SomeBounds.Decoupling.UniformTail.WindowReal

/-!
# Several disjoint rectangles with the same ordinary sample
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Packing
open Rectangular StrictWindow


variable {W : Type*} {b r : ℕ} (V : Finset W)

abbrev Pool (W : Type*) (c r : ℕ) := Fin c ⊕ Fin r × W

def positions (c r : ℕ) : Finset (Pool W c r) := univ.disjSum (univ ×ˢ V)

lemma positions_card (c r : ℕ) : (positions V c r).card = c + r*V.card := by
  simp [positions]

def row (c : ℕ) (i : Fin r) : W ↪ Pool W c r :=
  ⟨fun w => .inr (i,w),fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩

variable (c : ℕ) (i : Fin r)

lemma row_in (w : W) : row c i w ∈ positions V c r ↔ w ∈ V := by
  change Sum.inr (i,w) ∈ positions V c r ↔ _
  simp [positions]

def spare := positions V c r \ V.map (row c i)

lemma spare_card (hc : c + r*V.card = b + V.card) : (spare V c i).card = b := by
  have hs : V.map (row c i) ⊆ positions V c r := by
    intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hj
    exact (row_in V c i w).mpr hw
  rw [spare,card_sdiff_of_subset hs,positions_card,card_map,hc,Nat.add_sub_cancel]

lemma spare_avoids {u : Pool W c r} (hu : u ∈ spare V c i) (w : W) :
    u ≠ row c i w := by
  rintro rfl
  have h := mem_sdiff.mp hu
  exact h.2 (mem_map.mpr ⟨_,(row_in V c i w).mp h.1,rfl⟩)

def extra (hc : c + r*V.card = b + V.card) : Fin b ≃ ↥(spare V c i) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,spare_card V c i hc])

def place (hc : c + r*V.card = b + V.card) : (Fin b ⊕ W) ↪ Pool W c r where
  toFun := Sum.elim (fun j => (extra V c i hc j).val) (row c i)
  inj' := by
    rintro (j|w) (k|v) h
    · exact congrArg Sum.inl ((extra V c i hc).injective (Subtype.ext h))
    · exact False.elim (spare_avoids V c i (extra V c i hc j).property v h)
    · exact False.elim (spare_avoids V c i (extra V c i hc k).property w h.symm)
    exact congrArg Sum.inr ((row c i).injective h)

lemma covers (hc : c + r*V.card = b + V.card) :
    (univ.disjSum V : Finset (Fin b ⊕ W)).map (place V c i hc) = positions V c r := by
  refine eq_of_subset_of_card_le ?_ (by simp [positions_card,hc])
  intro u hu
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hu
  cases j with
  | inl j => exact (mem_sdiff.mp (extra V c i hc j).property).1
  | inr w => exact (row_in V c i w).mpr (by simpa using hj)

end SomeBounds.Decoupling.Packing
end
