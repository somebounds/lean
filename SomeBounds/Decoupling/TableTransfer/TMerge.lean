import SomeBounds.Decoupling.TableTransfer.TBlocks

/-!
# A Gaussian output block together with any selected input blocks forms one block
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D : Type*} {F g i : Finset D} {S J : Finset (Finset D)}

lemma disjoint_groups {A B : Finset (Finset D)} (hs : Blocks F S)
    (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B) :
    Disjoint (unionOf A) (unionOf B) := by
  refine disjoint_left.mpr fun _ hx hy => ?_
  obtain ⟨i,hi,hdi⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hdj⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (hs.disjoint i (ha hi) j (hb hj)
    (fun h => disjoint_left.mp hd hi (h.symm ▸ hj))) hdi hdj

lemma merge_blocks (hs : Blocks F (insert g S)) (hg : g ∉ S) (hj : J ⊆ S) :
    unionOf (insert g J) ∉ S \ J ∧
    Blocks F (insert (unionOf (insert g J)) (S \ J)) := by
  let A := insert g J
  let B := S \ J
  have ha : A ⊆ insert g S := insert_subset_insert g hj
  have hb : B ⊆ insert g S := fun i hi => mem_insert_of_mem (mem_sdiff.mp hi).1
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun i hi hh => ?_
    rcases mem_insert.mp hi with rfl|hi
    · exact hg (mem_sdiff.mp hh).1
    exact (mem_sdiff.mp hh).2 hi
  have hX : Blocks (unionOf B) B := ⟨rfl,fun _ hi => hs.live _ (hb hi),
    fun _ hi _ hj => hs.disjoint _ (hb hi) _ (hb hj)⟩
  have hY : (unionOf A).Nonempty := by
    obtain ⟨d,hd⟩ := hs.live g (mem_insert_self ..)
    exact ⟨d,mem_biUnion.mpr ⟨g,mem_insert_self ..,hd⟩⟩
  have hu : unionOf A ∪ unionOf B = F := by
    have hAB : A ∪ B = insert g S := by
      unfold A B
      rw [insert_union,union_comm J,sdiff_union_of_subset hj]
    rw [← hs.covers,← hAB]
    simp [unionOf,union_biUnion]
  have h := disjoint_groups hs ha hb hd
  exact ⟨block_out hY h hX,hu ▸ add_block hX hY h⟩

variable {T : Type*} {n : ℕ} (c : Finset D → T → Fin n)

def Coding : Prop :=
  ∀ S : Finset (Finset D), ∀ t u, c (unionOf S) t = c (unionOf S) u ↔ ∀ i ∈ S, c i t = c i u

lemma combine (h : Coding c) (g : Finset D) (J : Finset (Finset D)) :
    sameKey c g J (unionOf (insert g J)) := by
  intro t u
  simp [key,h (insert g J),column,funext_iff]

end SomeBounds.Decoupling.TableTensor
end
