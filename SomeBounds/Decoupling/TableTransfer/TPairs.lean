import SomeBounds.Decoupling.TableTransfer.TMerge

/-!
# Weighted norms on one ground set and all choices of the Gaussian block
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}

def Bounded (F : Finset D) (q M : ℝ) :=
  ∀ E, Blocks F E → q^E.card * op c w E ≤ M

structure Axis (F : Finset D) where
  g : Finset D
  S : Finset (Finset D)
  apart : g ∉ S
  live : S.Nonempty
  valid : Blocks F (insert g S)

instance axis_finite [Fintype D] (F : Finset D) : Fintype (Axis F) := by
  let p (a : Axis F) := (a.g,a.S)
  have hi : Function.Injective p := by
    rintro ⟨g,S,_,_,_⟩ ⟨g',S',_,_,_⟩ he
    simp only [p,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl
  exact Fintype.ofInjective p hi

lemma card_axes [Fintype D] (F : Finset D) :
    Fintype.card (Axis F) ≤ Fintype.card (Finset D × Finset (Finset D)) := by
  apply Fintype.card_le_of_injective (fun a : Axis F => (a.g,a.S))
  rintro ⟨g,S,_,_,_⟩ ⟨g',S',_,_,_⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rfl

def sizeAt (q : ℝ) (a : Axis F) (x : Inputs (Finset D) n) :=
  q^(a.S.card+1) * op c (cut c w a.g (x a.g)) a.S

def gauge (F : Finset D) (q : ℝ) (x : Inputs (Finset D) n) :=
  ⨆ a : Axis F, sizeAt c w q a x

variable [Fintype D]

lemma size_le (a : Axis F) (x : Inputs (Finset D) n) (q : ℝ) :
    sizeAt c w q a x ≤ gauge c w F q x :=
  le_ciSup (Set.finite_range (fun b : Axis F => sizeAt c w q b x)).bddAbove a

omit [Fintype D] in
lemma size_bound (hq : 0 < q) (hm : Bounded c w F q M)
    (a : Axis F) {x : Inputs (Finset D) n} (hx : unit x) :
    sizeAt c w q a x ≤ M := by
  have h := hm _ a.valid
  rw [card_insert_of_notMem a.apart] at h
  exact (mul_le_mul_of_nonneg_left (cut_le c w a.S a.apart (hx a.g))
    (pow_pos hq _).le).trans h

end SomeBounds.Decoupling.TableTensor
end
