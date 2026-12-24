import SomeBounds.Decoupling.TableTransfer.TStep

/-!
# Two primitive slots require only the matrix estimate
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}

lemma block_count (hs : Blocks F S) : S.card ≤ F.card := by
  choose r hr using fun i : ↥S => hs.live i.val i.property
  let f : ↥S → ↥F := fun i => ⟨r i,member_subset hs i.property (hr i)⟩
  have h : Function.Injective f := by
    intro i j he
    have he' : r i = r j := congrArg Subtype.val he
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (hs.disjoint i i.property j j.property hn) (hr i) (he'.symm ▸ hr j)
  simpa using Fintype.card_le_of_injective f h

lemma two [Fintype D] (hcod : Coding c) (hq : 0 < q) (hb : Bounded c w F q M)
    (a : Axis F) (h : a.S.card ≤ 1) : width c w a.S a.g q ≤ M := by
  obtain ⟨i,hi⟩ := card_eq_one.mp (le_antisymm h (card_pos.mpr a.live))
  have hgi : a.g ≠ i := by simpa [hi] using a.apart
  have hu := a.valid.covers
  rw [hi,Finset.pair_comm] at hu
  have hk := combine c hcod i {a.g}
  rw [hu] at hk
  have hne : F.Nonempty := by
    obtain ⟨d,hd⟩ := a.valid.live _ (mem_insert_self ..)
    exact ⟨d,member_subset a.valid (mem_insert_self ..) hd⟩
  have hsing : Blocks F {F} := by
    refine ⟨by simp [unionOf],by simpa using hne,?_⟩
    simp
  have hm := hb _ hsing
  rw [card_singleton,pow_one] at hm
  rw [hi]
  exact (matrix c w hq hgi hk).trans hm

def levels (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => max (levels d j) (bound (stepCost d (levels d j)))

lemma levels_mono (d : ℕ) : Monotone (levels d) :=
  monotone_nat_of_le_succ (fun j => by rw [levels]; exact le_max_left ..)

lemma levels_one (d j : ℕ) : 1 ≤ levels d j := levels_mono d (Nat.zero_le j)

end SomeBounds.Decoupling.TableTensor
end
