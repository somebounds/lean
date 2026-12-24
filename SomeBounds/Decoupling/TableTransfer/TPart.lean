import SomeBounds.Decoupling.TableTransfer.TFiber
import SomeBounds.Decoupling.TableTransfer.TLabels

/-!
# The actual coefficient array of one partial contraction
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {T I : Type*} [Fintype T] {n : ℕ}
    (c : I → T → Fin n) (w : T → ℝ) (S : Finset I)

variable {b : ℕ} (e : I × Fin n ≃ Fin b) (g : I)

def enumCol (J : Finset I) (n : ℕ) :=
  (Fintype.equivFin (Column J n)).symm

def key (t : T) : Fin n × Column S n := (c g t,column S c t)

def part : Contraction.Part (Fin b) where
  j := S.card
  rows := n
  cols := Fintype.card (Column S n)
  picks i := picks e S (enumCol S n i)
  inj := (read_picks e S).comp (enumCol S n).injective
  degree i := degree e S (enumCol S n i)
  coeff i j := fiber w (key c S g) (i,enumCol S n j)

lemma frob_part {h : I} (he : ∀ t u, key c S g t = key c S g u ↔ c h t = c h u) :
    Contraction.frobenius (part c w S e g).coeff = Real.sqrt (∑ i, fiber w (c h) i ^ 2) := by
  rw [Contraction.frobenius,← same_square w _ _ he,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp (enumCol S n) (fun j => fiber w (key c S g) (i,j) ^ 2)

lemma poly_part (z : Fin b → ℝ) (i : Fin n) :
    polynomial (part c w S e g).picks ((part c w S e g).coeff i) z =
      co c w S g (block e z) i := by
  let term (j : Column S n) := fiber w (key c S g) (i,j) * monoG (picks e S j) z
  change (∑ l, term (enumCol S n l)) = _
  rw [Equiv.sum_comp]
  simp only [term,fiber,sum_mul,co]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [key,Prod.mk.injEq]
  by_cases ht : c g t = i
  · simp [ht,ite_mul,picks_value]
  · simp [ht]

lemma length_part (z : Fin b → ℝ) :
    lengthG (part c w S e g).picks (part c w S e g).coeff z =
      ‖co c w S g (block e z)‖ := by
  simp only [lengthG,part,EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs]
  exact congrArg Real.sqrt (sum_congr rfl fun i _ =>
    congrArg (fun x : ℝ => x^2) (poly_part c w S e g z i))

end SomeBounds.Decoupling.TableTensor
end
