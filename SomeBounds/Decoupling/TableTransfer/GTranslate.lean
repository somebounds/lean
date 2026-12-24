import SomeBounds.Decoupling.TableTransfer.GOverlap
import SomeBounds.Decoupling.TableTransfer.GTerminal

/-!
# Translate each piece and subtract the same linear form on the whole family
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {X : Type*} [AddCommGroup X] {n m : ℕ} {L q U : ℝ}
variable (A : Model X n L) {x : Fin m → X} {g : Point n → ℝ} {a d s : ℝ}

lemma translated {b : ℕ} (P : (Fin b → ℝ) → X) (i₀ : Fin m)
    (hl : 1 ≤ L) (hq : 0 < q) (hu : 0 < U) (hs : 0 < s)
    (hr : Region A x a d) (y : Fin m) (j : near (firstFamily A P (s*U) x) y)
    (hj : group A P (s*U) (s^2*U/q) x y j j.val) :
    Translates (fun t z => A.f (x t) z - A.f (x i₀) z)
      (group A P (s*U) (s^2*U/q) x y j) (L*a) (Family A q U s) := by
  let B := group A P (s*U) (s^2*U/q) x y j
  let f (t : Fin m) := if B t then t else j.val
  have hf (i : Fin m) : B (f i) := by
    unfold f
    split
    · assumption
    · exact hj
  let r (t) := x (f t) - x y
  have hr' : Region A r (s*U) (s^2*U/q) := residual_region A P hr y j f hf
  have hm : 0 < m := Nat.zero_lt_of_lt i₀.isLt
  obtain ⟨g,hg⟩ := maximum_exists A hm (by positivity) hr'
  obtain ⟨e,he,hc,he'⟩ := A.translate (x y) (hr.1 y)
  refine ⟨g, fun z => e z - A.f (x i₀) z,hg.1,he.sub (A.int _),
    ⟨m,r,g,hm,hr',hg,rfl⟩,?_,?_⟩
  · rw [anchor_integral A (x := x) i₀ he]
    exact hc.trans (mul_le_mul_of_nonneg_left (hr.2.2.1 _) (zero_le_one.trans hl))
  intro t ht z
  have heq : r t + x y = x t := by simp [r,f,show B t from ht]
  have hh := he' (r t) (hr'.1 t) z
  rw [heq] at hh
  linarith only [hh,hg.2.2 t z]

end SomeBounds.Decoupling.Contraction
end
