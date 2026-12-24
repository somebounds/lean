import SomeBounds.Decoupling.TableTransfer.TInduct
import SomeBounds.Decoupling.TableTransfer.GaussResult

/-!
# Label every block by its coordinates padded outside the block
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTransfer
open GaussianMeasure GaussianLipConcen
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth FixedRow

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) (d : D) (x : L → C) {p M : ℝ}

abbrev dim (D L C : Type*) [Fintype D] [Fintype L] [Fintype C] :=
  Fintype.card (Axis D L C)

def encode {D L C : Type*} [Fintype D] [Fintype L] [Fintype C] := Fintype.equivFin (Axis D L C)

def padded (B : Finset D) (u : D → L × C) (j : D) := if j ∈ B then u j else z j

def code (B : Finset D) (t : Axis D L C) : Fin (dim D L C) :=
  let v := padded z B (Function.update t.2 d (t.1,x t.1))
  encode ((v d).1,v)

lemma code_eq (B : Finset D) (t r : Axis D L C) :
    code z d x B t = code z d x B r ↔
    ∀ j ∈ B, Function.update t.2 d (t.1,x t.1) j =
      Function.update r.2 d (r.1,x r.1) j := by
  unfold code
  simp only [Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  constructor
  · intro h j hj
    simpa [padded,hj] using congrFun h.2 j
  intro h
  have he : padded z B (Function.update t.2 d (t.1,x t.1)) =
      padded z B (Function.update r.2 d (r.1,x r.1)) := by
    funext j
    by_cases hj : j ∈ B
    · simp [padded,hj,h j hj]
    simp [padded,hj]
  rw [he]
  exact ⟨rfl,rfl⟩

theorem coding : TableTensor.Coding (code z d x) := by
  intro S t r
  simp only [code_eq]
  constructor
  · exact fun h B hB j hj => h j (mem_biUnion.mpr ⟨B,hB,hj⟩)
  intro h j hj
  obtain ⟨B,hB,hj⟩ := mem_biUnion.mp hj
  exact h B hB j hj

def index (B : Finset D) (y : Choices B L C) : Fin (dim D L C) :=
  encode ((z d).1,join B (fixedPart z B,y))

lemma index_inj (B : Finset D) : Function.Injective (index z d B) := by
  intro y v he
  exact congrArg Prod.snd ((join B).injective (congrArg Prod.snd
    ((Fintype.equivFin (Axis D L C)).injective he)))

lemma code_input (hd : d ∉ B) (t : Axis D L C) :
    code z d x B t = index z d B (extract B t.2) := by
  have he : padded z B (Function.update t.2 d (t.1,x t.1)) =
      join B (fixedPart z B,extract B t.2) := by
    funext j
    by_cases hj : j ∈ B
    · simp [padded,hj,ne_of_mem_of_not_mem hj hd,join,extract]
    simp [padded,hj,join,fixedPart]
  unfold code index
  have hu : padded z B (Function.update t.2 d (t.1,x t.1)) d = z d := by simp [padded,hd]
  dsimp only
  rw [hu,he]

end SomeBounds.Decoupling.TableTransfer
end
