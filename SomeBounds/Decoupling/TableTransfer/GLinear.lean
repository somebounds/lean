import SomeBounds.Decoupling.TableTransfer.GModel

/-!
# Linear processes with the distance between their coefficient vectors
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {X : Type*} [AddCommGroup X] {n m : ℕ} {L q U : ℝ}

def form (u : Point n) (z : Point n) := inner ℝ u z

lemma form_lip (u : Point n) {d : ℝ} (h : ‖u‖ ≤ d) :
    LipschitzWith d.toNNReal (form u) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq,Real.coe_toNNReal _ ((norm_nonneg _).trans h),
    dist_eq_norm,form,form,← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma form_zero (u : Point n) : avg (form u) = 0 := by
  rw [avg,integral_stdGaussianE_eq]
  simp only [form,PiLp.inner_apply,Real.inner_apply]
  exact integral_linear_stdGaussianPi_eq_zero u.ofLp

def Moves (unit : X → Prop) (V : X → Point n) (a : X → ℝ) (L : ℝ) :=
  ∀ y, unit y → ∃ e : Point n → ℝ, Integrable e (stdGaussianE n) ∧
    avg e ≤ L*a y ∧ ∀ u, unit u → ∀ g, form (V (u+y)) g ≤ form (V u) g + e g

def linearModel (unit : X → Prop) (V : X → Point n) (a : X → ℝ) (hn : 0 < n)
    (ha : ∀ x, 0 ≤ a x) (ht : ∀ x y z, a (x-y) ≤ a (z-x) + a (z-y))
    (he : Moves unit V a L) : Model X n L where
  unit := unit
  f x := form (V x)
  rho x y := dist (V x) (V y)
  a := a
  dim := hn
  pos := ha
  triangle := ht
  refl _ := dist_self _
  tri _ _ _ := dist_triangle_right _ _ _
  int _ := lipschitzE_integrable (norm_nonneg _) (form_lip _ le_rfl)
  centered _ := form_zero _
  vanishes x := by simp [form]
  lip x y d _hd h := by
    rw [dist_eq_norm] at h
    simp only [form,← inner_sub_left]
    exact form_lip _ h
  translate := he

end SomeBounds.Decoupling.Contraction
end
