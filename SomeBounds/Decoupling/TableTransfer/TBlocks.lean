import SomeBounds.Decoupling.TableTransfer.TMatrix

/-!
# Group or fix blocks without renumbering the original slots
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D : Type*} {F g i : Finset D} {S J : Finset (Finset D)}

def unionOf (S : Finset (Finset D)) := S.biUnion id

structure Blocks (F : Finset D) (S : Finset (Finset D)) : Prop where
  covers : unionOf S = F
  live : ∀ i ∈ S, i.Nonempty
  disjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint i j

lemma member_subset (hs : Blocks F S) (hi : i ∈ S) : i ⊆ F := by
  rw [← hs.covers]
  exact fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩

lemma block_out (h : i.Nonempty) (hd : Disjoint i F) (hs : Blocks F S) :
    i ∉ S := by
  intro hi
  obtain ⟨d,hh⟩ := h
  exact disjoint_left.mp hd hh (member_subset hs hi hh)

lemma union_insert_block (g : Finset D) (S : Finset (Finset D)) :
    unionOf (insert g S) = g ∪ unionOf S := by rw [unionOf,biUnion_insert]; rfl

lemma add_block (hs : Blocks F S) (hg : g.Nonempty) (hd : Disjoint g F) :
    Blocks (g ∪ F) (insert g S) := by
  refine ⟨by rw [union_insert_block,hs.covers],?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact hg
    exact hs.live j h
  intro i hi0 j hj0 hne
  rcases mem_insert.mp hi0 with rfl|hi
  · rcases mem_insert.mp hj0 with rfl|hj
    · exact False.elim (hne rfl)
    exact hd.mono_right (member_subset hs hj)
  rcases mem_insert.mp hj0 with rfl|hj
  · exact (hd.mono_right (member_subset hs hi)).symm
  exact hs.disjoint _ hi _ hj hne

lemma cut_block (hs : Blocks F (insert g S)) (hg : g ∉ S) :
    Blocks (F \ g) S := by
  have hu := hs.covers
  rw [union_insert_block] at hu
  refine ⟨?_,fun i hi => hs.live i (mem_insert_of_mem hi),
    fun i hi j hj => hs.disjoint i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)⟩
  ext d
  rw [← hu,mem_sdiff,mem_union]
  constructor
  · intro hh
    refine ⟨Or.inr hh,?_⟩
    obtain ⟨i,hi,hdi⟩ := mem_biUnion.mp hh
    exact disjoint_left.mp (hs.disjoint i (mem_insert_of_mem hi) g (mem_insert_self ..)
      (ne_of_mem_of_not_mem hi hg)) hdi
  exact fun h => h.1.resolve_left h.2

lemma take_out (hs : Blocks F S) (hi : i ∈ S) :
    Blocks (F \ i) (S.erase i) := by
  apply cut_block _ (notMem_erase _ _)
  rw [insert_erase hi]
  exact hs

lemma fewer (hs : Blocks F S) (hi : i ∈ S) : (F \ i).card < F.card := by
  obtain ⟨d,hd⟩ := hs.live i hi
  exact card_lt_card ((ssubset_iff_of_subset sdiff_subset).mpr
    ⟨d,member_subset hs hi hd,fun h => (mem_sdiff.mp h).2 hd⟩)

lemma restore (hs : Blocks F S) (hi : i ∈ S) (hj : Blocks (F \ i) J) :
    i ∉ J ∧ Blocks F (insert i J) := by
  have hd : Disjoint i (F \ i) := disjoint_left.mpr fun _ hx hu => (mem_sdiff.mp hu).2 hx
  have hh := add_block hj (hs.live i hi) hd
  rw [union_comm,sdiff_union_of_subset (member_subset hs hi)] at hh
  exact ⟨block_out (hs.live i hi) hd hj,hh⟩

end SomeBounds.Decoupling.TableTensor
end
