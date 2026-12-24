import SomeBounds.Decoupling.TableTransfer.TLimit

/-!
# The translated tensor has fewer primitive slots
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}

def smaller (a : Axis F) (hi : i ∈ a.S) (hk : 2 ≤ a.S.card) : Axis (F \ i) where
  g := a.g
  S := a.S.erase i
  apart := fun h => a.apart (mem_erase.mp h).2
  live := by
    have := card_erase_add_one hi
    exact card_pos.mp (by omega)
  valid := cut_block (swapAxis a hi).valid (swapAxis a hi).apart

def realized (q : ℝ) (k : ℕ) (b v : ℝ) :=
  ∃ (F : Finset D) (w : T → ℝ) (a : Axis F),
    F.card = k ∧ Bounded c w F q b ∧ v = width c w a.S a.g q

lemma vanishes (hq : 0 < q) (a : Axis F)
    (hb : Bounded c w F q M) (hm : M ≤ 0) : width c w a.S a.g q ≤ 0 := by
  have he : op c w (insert a.g a.S) ≤ 0 :=
    nonpos_of_mul_nonpos_right ((hb _ a.valid).trans hm) (pow_pos hq _)
  refine mul_nonpos_of_nonneg_of_nonpos (pow_pos hq _).le (integral_nonpos fun z => ?_)
  exact (slice_le c w _ a.apart z).trans (mul_nonpos_of_nonpos_of_nonneg he (norm_nonneg _))

def expense (a : Axis F) (q : ℝ) (y : Inputs (Finset D) n)
    (i : Finset D) (z : Point n) :=
  q^(a.S.erase i).card * op c (cut c (q • cut c w i (y i)) a.g z) (a.S.erase i)

lemma expense_int (a : Axis F) (q : ℝ) (y : Inputs (Finset D) n) (i : Finset D) :
    Integrable (expense c w a q y i) (stdGaussianE n) :=
  (slice_int c _ _ (fun h => a.apart (mem_erase.mp h).2)).const_mul _

lemma expense_lower [Fintype D] (a : Axis F) (hq : 0 < q) (hk : 2 ≤ a.S.card)
    (y : Inputs (Finset D) n) (hi : i ∈ a.S) :
    Lower (realized c q) F.card (gauge c w F q y) (avg (expense c w a q y i)) := by
  have hb := slice_bounded c w hq (swapAxis a hi) y
  have hv : avg (expense c w a q y i) =
      width c (q • cut c w i (y i)) (smaller a hi hk).S (smaller a hi hk).g q := by
    unfold avg expense
    rw [integral_const_mul]
    rfl
  rw [hv]
  by_cases h : 0 < gauge c w F q y
  · exact Or.inr ⟨h,_,fewer a.valid (mem_insert_of_mem hi),
      _,_,smaller a hi hk,rfl,hb,rfl⟩
  exact Or.inl ((vanishes c _ hq _ hb (le_of_not_gt h)).trans (gauge_pos c w F hq y))

end SomeBounds.Decoupling.TableTensor
end
