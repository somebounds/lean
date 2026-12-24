import SomeBounds.Decoupling.TableTransfer.TTests

/-!
# The Euclidean norm over distinct coordinates ignores how fibers are named
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {T I : Type*} [Fintype T] {n : ℕ}
    (c : I → T → Fin n) (w : T → ℝ) (S : Finset I)

variable {B A : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def fiber (f : T → B) (v : B) := ∑ t, if f t = v then w t else 0

lemma fiber_square (f : T → B) :
    (∑ v, fiber w f v ^ 2) =
      ∑ t, ∑ u, if f t = f u then w t * w u else 0 := by
  simp only [fiber,pow_two,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp [ite_mul,eq_comm]

lemma same_square (f : T → B) (g : T → A) (h : ∀ t u, f t = f u ↔ g t = g u) :
    (∑ i, fiber w f i ^ 2) = ∑ j, fiber w g j ^ 2 := by
  rw [fiber_square,fiber_square]
  simp only [h]

def weight (x : Inputs I n) (t : T) := w t * kernel c S x t

lemma norm_co (g : I) (x : Inputs I n) :
    ‖co c w S g x‖ = Real.sqrt (∑ i, fiber (weight c w S x) (c g) i ^ 2) := by
  simp [EuclideanSpace.norm_eq,co,weight,fiber,Real.norm_eq_abs]

lemma co_empty (g : I) (x : Inputs I n) :
    co c w ∅ g x = WithLp.toLp 2 (fiber w (c g)) := by
  ext
  simp [co,kernel,fiber]

end SomeBounds.Decoupling.TableTensor
end
