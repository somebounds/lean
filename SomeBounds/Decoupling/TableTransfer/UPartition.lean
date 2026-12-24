import SomeBounds.Decoupling.TableTransfer.UPair

/-!
# Read the block containing the label as the free block of a test
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTransfer
open GaussianMeasure GaussianLipConcen
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth FixedRow

variable {D : Type*} {F I : Finset D} (J : Finpartition F) (d : D)

open TableTensor

variable {E : Finset (Finset D)}

def asPartition (hb : Blocks F E) : Finpartition F where
  parts := E
  supIndep := supIndep_iff_pairwiseDisjoint.mpr
    (fun _ hi _ hj => hb.disjoint _ hi _ hj)
  sup_parts := (sup_eq_biUnion _ _).trans hb.covers
  bot_notMem := fun hi => (hb.live _ hi).ne_empty rfl

lemma asBlocks : Blocks F J.parts :=
  ⟨J.biUnion_parts,fun _ hi => J.nonempty_of_mem_parts hi,
    fun _ hi _ hj => J.disjoint hi hj⟩

lemma separate (hb : Blocks (insert d I) E) :
    ∃ (F : Finset D) (_ : F ⊆ I) (J : Finpartition F),
      E = insert (free d I F) J.parts ∧ free d I F ∉ J.parts := by
  have hd : d ∈ unionOf E := by rw [hb.covers]; exact mem_insert_self ..
  obtain ⟨B,hB,hdB⟩ := mem_biUnion.mp hd
  change d ∈ B at hdB
  let F := (insert d I) \ B
  have hf : F ⊆ I := by
    intro j hj
    obtain ⟨he,hn⟩ := mem_sdiff.mp hj
    exact (mem_insert.mp he).resolve_left (fun h => hn (h.symm ▸ hdB))
  have he : free d I F = B := by
    ext j
    have hs := member_subset hb hB
    simp only [free,F,mem_insert,mem_sdiff]
    by_cases hj : j = d
    · simp [hj,hdB]
    have h : j ∈ B → j ∈ I := fun hh => (mem_insert.mp (hs hh)).resolve_left hj
    simp only [hj,false_or]
    tauto
  refine ⟨F,hf,asPartition (take_out hb hB),?_⟩
  rw [he]
  exact ⟨(insert_erase hB).symm,notMem_erase B E⟩

def chosen (hi : d ∉ I) (hf : F ⊆ I) (hj : 2 ≤ J.parts.card) :
    TableTensor.Axis (insert d I) := by
  have hn : (free d I F).Nonempty := insert_nonempty ..
  have hd : Disjoint (free d I F) F := by
    refine disjoint_left.mpr fun j h hF => ?_
    rcases mem_insert.mp h with rfl|h
    · exact hi (hf hF)
    exact (mem_sdiff.mp h).2 hF
  have he : free d I F ∪ F = insert d I := by
    rw [free,insert_union,sdiff_union_of_subset hf]
  exact ⟨free d I F,J.parts,block_out hn hd (asBlocks J),card_pos.mp (by omega),
    he ▸ add_block (asBlocks J) hn hd⟩

end SomeBounds.Decoupling.TableTransfer
end
