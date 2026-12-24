import SomeBounds.Decoupling.TableTransfer.GProcess

/-!
# What overlap of the two Gaussian neighborhoods says about a translated cell
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {X : Type*} [AddCommGroup X] {n m : ℕ} {L q U : ℝ}
variable (A : Model X n L) {x : Fin m → X} {g : Point n → ℝ} {a d s : ℝ}

variable {b : ℕ} (P : (Fin b → ℝ) → X)

def inputBall (a : ℝ) (x : X) := {z | A.a (P z - x) < a/2}
def imageBall (d : ℝ) (x : X) := {z | A.rho x (P z) < d/4}

lemma small_slice {y z : X} (h : (inputBall A P a y ∩ inputBall A P a z).Nonempty) :
    A.a (y-z) ≤ a := by
  obtain ⟨u,hu,hv⟩ := h
  change A.a (P u-y) < a/2 at hu
  change A.a (P u-z) < a/2 at hv
  linarith only [A.triangle y z (P u),hu,hv]

lemma small_image {y z : X} (h : (imageBall A P d y ∩ imageBall A P d z).Nonempty) :
    A.rho y z ≤ d/2 := by
  obtain ⟨u,hu,hv⟩ := h
  change A.rho y (P u) < d/4 at hu
  change A.rho z (P u) < d/4 at hv
  linarith only [A.tri y z (P u),hu,hv]

def firstFamily (a : ℝ) (x : Fin m → X) := fun t => inputBall A P a (x t)

def secondFamily (a d : ℝ) (x : Fin m → X) (y : Fin m)
    (i : near (firstFamily A P a x) y) := imageBall A P d (x i.val - x y)

def group (a d : ℝ) (x : Fin m → X) (y : Fin m) (j : near (firstFamily A P a x) y) :=
  cell (firstFamily A P a x) (secondFamily A P a d x) y j

lemma residual_region {a₀ d₀ : ℝ} (hr : Region A x a₀ d₀)
    (y : Fin m) (j : near (firstFamily A P a x) y)
    (f : Fin m → Fin m) (hf : ∀ i, group A P a d x y j (f i)) :
    Region A (fun i => x (f i) - x y) a d := by
  refine ⟨fun i => hr.2.1 _ _,fun i l => ?_,fun i => ?_,fun i l => ?_⟩
  · rw [sub_sub_sub_cancel_right]
    exact hr.2.1 _ _
  · obtain ⟨h,_⟩ := hf i
    exact small_slice A P h
  have hh (i) : A.rho (x (f i)-x y) (x j.val-x y) ≤ d/2 := by
    obtain ⟨_,h⟩ := hf i
    exact small_image A P h
  exact (A.tri _ _ (x j.val-x y)).trans (by linarith only [hh i,hh l])

end SomeBounds.Decoupling.Contraction
end
