import SomeBounds.Decoupling.TableTransfer.GGeometry

/-!
# Local data for a Gaussian process on a product of unit balls
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {X : Type*} [AddCommGroup X] {n m : ℕ} {L q U : ℝ}

/-- In the tensor application, f x is the linear form indexed by x, rho
is the Euclidean distance between the coefficient vectors, and a controls
the partition norms of all slices obtained by fixing one coordinate. -/
structure Model (X : Type*) [AddCommGroup X] (n : ℕ) (L : ℝ) where
  unit : X → Prop
  f : X → Point n → ℝ
  rho : X → X → ℝ
  a : X → ℝ
  dim : 0 < n
  pos : ∀ x, 0 ≤ a x
  triangle : ∀ x y z, a (x-y) ≤ a (z-x) + a (z-y)
  refl : ∀ x, rho x x = 0
  tri : ∀ x y z, rho x y ≤ rho x z + rho y z
  int : ∀ x, Integrable (f x) (stdGaussianE n)
  centered : ∀ x, avg (f x) = 0
  vanishes : ∀ x, f x 0 = 0
  lip : ∀ x y (d : ℝ), 0 < d → rho x y ≤ d →
    LipschitzWith d.toNNReal (fun g => f x g - f y g)
  translate : ∀ y, unit y → ∃ e : Point n → ℝ, Integrable e (stdGaussianE n) ∧
    avg e ≤ L*a y ∧ ∀ u, unit u → ∀ g, f (u+y) g ≤ f u g + e g

variable (A : Model X n L)

/-- One centered perturbation and two even majorants are used at each
scale. The first controls the slice norms. The second is required only at
points where those norms are already small. -/
def Noise (q U s : ℝ) : Prop :=
  ∃ (b : ℕ) (Q : ℝ) (P : (Fin b → ℝ) → X) (shift : X → Fin b → ℝ),
    Q+2 ≤ (L*q/s)^2 ∧ (∀ x, A.unit x → energy (shift x) ≤ Q) ∧
    (∀ x, A.unit x → ∀ z, P (z+shift x) = P z + x) ∧
    (∀ x, Measurable fun z => A.a (P z - x)) ∧
    (∀ x, Measurable fun z => A.rho x (P z)) ∧
    Integrable (fun z => A.a (P z)) (cloud (Fin b)) ∧
    (∀ z, A.a (P (-z)) = A.a (P z)) ∧
    (∫ z, A.a (P z) ∂cloud (Fin b)) ≤ s*U/4 ∧
    ∀ x, A.unit x → A.a x ≤ s*U →
      ∃ g : (Fin b → ℝ) → ℝ, Measurable g ∧ Integrable g (cloud (Fin b)) ∧
        (∀ z, 0 ≤ g z) ∧ (∀ z, g (-z) = g z) ∧
        (∫ z, g z ∂cloud (Fin b)) ≤ s^2*U/(8*q) ∧
        ∀ z, A.rho x (P z+x) ≤ g z

def Region (x : Fin m → X) (a d : ℝ) : Prop :=
  (∀ i, A.unit (x i)) ∧ (∀ i j, A.unit (x i-x j)) ∧
  (∀ i, A.a (x i) ≤ a) ∧ (∀ i j, A.rho (x i) (x j) ≤ d)

def Maximum (x : Fin m → X) (g : Point n → ℝ) : Prop :=
  Integrable g (stdGaussianE n) ∧
  (∀ z, ∃ i, g z ≤ A.f (x i) z) ∧ (∀ i z, A.f (x i) z ≤ g z)

def Family (q U s w : ℝ) : Prop :=
  ∃ (m : ℕ) (x : Fin m → X) (g : Point n → ℝ),
    0 < m ∧ Region A x (s*U) (s^2*U/q) ∧ Maximum A x g ∧ avg g = w

end SomeBounds.Decoupling.Contraction
end
