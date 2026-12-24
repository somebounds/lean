import SomeBounds.Decoupling.TableTransfer.ProjPair

/-!
# Adding the whole residual set as one test block
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) {d : D}

def plus (hb : B ≠ ∅) (hf : Disjoint F B) : Finpartition (F ∪ B) :=
  J.extend (b := B) hb hf rfl

omit [Fintype D] in
lemma absent (hb : B ≠ ∅) (hf : Disjoint F B) : B ∉ J.parts := by
  intro h
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hb
  exact disjoint_left.mp hf (J.le h hi) hi

omit [Fintype D] in
lemma plus_size (hb : B ≠ ∅) (hf : Disjoint F B) :
    (plus J hb hf).parts.card = J.parts.card + 1 :=
  card_insert_of_notMem (absent J hb hf)

def patch (f : Family J L C) (g : Choices B L C → ℝ) (U : Finset D) : Choices U L C → ℝ :=
  if e : B = U then e ▸ g else atBlock J f U

def appendBlock (hb : B ≠ ∅) (hf : Disjoint F B)
    (f : Family J L C) (g : Choices B L C → ℝ) : Family (plus J hb hf) L C :=
  fun U => patch J f g U.val

omit [Fintype D] in
lemma patch_unit (hb : B ≠ ∅) (hf : Disjoint F B) (f : BlockTests.unit P J)
    (g : Choices B L C → ℝ) (hg : BlockTests.energy P B g ≤ 1) :
    appendBlock J hb hf f.val g ∈ BlockTests.unit P (plus J hb hf) := by
  rintro ⟨U,hU⟩
  change BlockTests.energy P U (patch J f.val g U) ≤ 1
  rcases mem_insert.mp (show U ∈ insert B J.parts from hU) with rfl | hu
  · simpa only [patch,↓reduceDIte] using hg
  have hn : B ≠ U := fun he => absent J hb hf (he ▸ hu)
  have hv : atBlock J f.val U = f.val ⟨U,hu⟩ := by
    funext x
    rw [atBlock,dite_eq_left hu]
  simp only [patch,dite_eq_right hn,hv]
  exact f.property ⟨U,hu⟩

omit [Fintype D] [Fintype L] [Fintype C] in
lemma patch_value (hb : B ≠ ∅) (hf : Disjoint F B)
    (f : Family J L C) (g : Choices B L C → ℝ) :
    evaluate (plus J hb hf) (appendBlock J hb hf f g) z =
      evaluate J f z * g (extract B z) := by
  let K := plus J hb hf
  have he : K.parts = insert B J.parts := rfl
  have hv (U) (hu : U ∈ K.parts) :
      atBlock K (appendBlock J hb hf f g) U (fun j => z j.val) =
        patch J f g U (fun j => z j.val) := by
    rw [atBlock,dite_eq_left hu]
    rfl
  unfold evaluate
  rw [show (plus J hb hf).parts = insert B J.parts from he,
    prod_insert (absent J hb hf),hv _ (by rw [he];simp),mul_comm]
  have hself : patch J f g B = g := by simp [patch]
  rw [hself]
  refine congrArg (· * g (extract B z)) (prod_congr rfl fun U hu => ?_)
  have hn : B ≠ U := fun he' => absent J hb hf (he' ▸ hu)
  rw [hv _ (by rw [he]; exact mem_insert_of_mem hu),patch,dite_eq_right hn]

end SomeBounds.Decoupling.FixedRow
end
