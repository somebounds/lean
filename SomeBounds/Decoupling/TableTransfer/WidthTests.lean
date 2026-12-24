import SomeBounds.Decoupling.TableTransfer.SliceMoment

/-!
# Adjoining a singleton to a partition of test coordinates
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D L C : Type*} {I : Finset D} (J : Finpartition I) {d : D}

def fresh (hd : d ∉ I) : Finpartition (insert d I) :=
  J.extend (b := {d}) (by simp) (by simpa using hd) (by ext; simp)

lemma new_part (hd : d ∉ I) : ({d} : Finset D) ∉ J.parts :=
  fun hy => hd (J.le hy (mem_singleton_self _))

lemma new_size (hd : d ∉ I) : (fresh J hd).parts.card = J.parts.card + 1 :=
  card_insert_of_notMem (new_part J hd)

abbrev Family (J : Finpartition I) (L C : Type*) := ∀ B : J.parts, Choices B.val L C → ℝ

def atBlock (f : Family J L C) (B : Finset D) (x : Choices B L C) :=
  if hB : B ∈ J.parts then f ⟨B,hB⟩ x else 0

def evaluate (f : Family J L C) (z : D → L × C) :=
  ∏ B ∈ J.parts, atBlock J f B (fun j => z j)

lemma evaluate_join (f : Family J L C) (z : D → L × C) (y : Choices I L C) :
    evaluate J f (join I (fixedPart z I,y)) = tensor J f y := by
  unfold evaluate tensor
  rw [← Finset.prod_attach]
  refine prod_congr (by ext; simp) fun B _ => ?_
  rw [atBlock,dite_eq_left B.property]
  apply congrArg (f B)
  funext j
  exact BlockTests.inner _ _ ⟨j.val,J.le B.property j.property⟩

lemma same (hd : d ∉ I) {B : Finset D} (hb : B ∈ J.parts) : d ∉ B :=
  fun h => hd (J.le hb h)

lemma stable (hd : d ∉ I) (f : Family J L C) (z : D → L × C) (a : L × C) :
    evaluate J f (Function.update z d a) = evaluate J f z := by
  refine prod_congr rfl fun B hb => ?_
  apply congrArg (atBlock J f B)
  funext j
  exact Function.update_of_ne (show j.val ≠ d from fun h =>
    same J hd hb (h ▸ j.property)) _ _

def extendTest (hd : d ∉ I) (f : Family J L C) (v : L → C → ℝ) :
    Family (fresh J hd) L C := fun B x =>
  if hb : d ∈ B.val then v (x ⟨d,hb⟩).1 (x ⟨d,hb⟩).2 else atBlock J f B.val x

lemma new_eval (hd : d ∉ I) (f : Family J L C) (v : L → C → ℝ) (z : D → L × C) :
    evaluate (fresh J hd) (extendTest J hd f v) z = v (z d).1 (z d).2 * evaluate J f z := by
  let K := fresh J hd
  have he : K.parts = insert {d} J.parts := rfl
  have eq (B : Finset D) (hb : B ∈ K.parts) :
      atBlock K (extendTest J hd f v) B (fun j => z j) =
        if d ∈ B then v (z d).1 (z d).2 else atBlock J f B (fun j => z j) := by
    simp only [atBlock,dite_eq_left hb,extendTest]
    by_cases hx : d ∈ B <;> simp [hx]
  unfold evaluate
  rw [show (fresh J hd).parts = insert {d} J.parts from he,prod_insert (new_part J hd)]
  rw [eq _ (by rw [he]; simp),ite_eq_left (mem_singleton_self _)]
  refine congrArg (_ * ·) (prod_congr rfl fun B hb => ?_)
  rw [eq B (by rw [he]; exact mem_insert_of_mem hb),ite_eq_right (same J hd hb)]

def singletonEquiv (d : D) : Choices ({d} : Finset D) L C ≃ L × C where
  toFun x := x ⟨d,mem_singleton_self d⟩
  invFun a _ := a
  left_inv x := by
    funext j
    exact congrArg x (Subsingleton.elim _ _)
  right_inv _ := rfl

variable [Fintype L] [Fintype C] (P : Marginals D L C)

lemma singleton_test (v : L → C → ℝ) (hv : v ∈ (P.row (E := ℝ) d).unit) :
    (∑ x : Choices ({d} : Finset D) L C, BlockTests.weight P {d} x *
      v (x ⟨d,mem_singleton_self d⟩).1 (x ⟨d,mem_singleton_self d⟩).2 ^ 2) ≤ 1 := by
  rw [← (singletonEquiv d).symm.sum_comp]
  simp only [BlockTests.weight,Fintype.prod_subsingleton _ (⟨d,mem_singleton_self d⟩ :
    ({d} : Finset D)),Fintype.sum_prod_type]
  exact hv

lemma new_unit (hd : d ∉ I) (f : Family J L C) (v : L → C → ℝ) (hf : f ∈ BlockTests.unit P J)
    (hv : v ∈ (P.row (E := ℝ) d).unit) :
    extendTest J hd f v ∈ BlockTests.unit P (fresh J hd) := by
  rintro ⟨B,hb⟩
  rcases mem_insert.mp (show B ∈ insert {d} J.parts from hb) with rfl | ho
  · simpa [extendTest] using singleton_test P v hv
  · simpa [extendTest,same J hd ho,atBlock,ho] using hf ⟨B,ho⟩

end SomeBounds.Decoupling.RowWidth
end
