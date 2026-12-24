import SomeBounds.Decoupling.TableTransfer.GRefinement

/-!
# The local estimate from a finite initial family and two perturbation bounds
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {X : Type*} [AddCommGroup X] {n m : ℕ} {L q U : ℝ}
variable (A : Model X n L) {x : Fin m → X} {g : Point n → ℝ} {a d s : ℝ}

variable {M W target : ℝ}

theorem model_local (hl : 1 ≤ L) (hq : 0 < q) (hm : 0 < M)
    (hw : 0 ≤ W) (ht : target ≤ W)
    (hp : ∀ s, 0 < s → s ≤ 1 → Noise A q (M+W) s)
    (hcard : 0 < m) (hr : Region A x M (M/q)) (hg : Maximum A x g)
    (hstart : W ≤ L * avg g) : Local L q M target := by
  have hu : 0 < M+W := add_pos_of_pos_of_nonneg hm hw
  refine ⟨W,Family A q (M+W),hw,ht,terminal A hq hu,?_,avg g,hstart,?_⟩
  · rintro s hs hs' _ ⟨m',x',g',hc,hreg,hmax,rfl⟩
    have hh : 0 < s/2 := by positivity
    have hf := refinement A hl hq hu hh (hp _ hh (by linarith)) hc
      (by positivity) hreg hmax
    rw [show L*q/(s/2) = 2*L*q/s by ring, ← mul_assoc L s (M+W)] at hf
    exact hf
  exact refinement A hl hq hu (first_pos hl) (hp _ (first_pos hl) (first_le hl))
    hcard (div_pos hm hq) hr hg

def Profiles (L q M target : ℝ) : Prop :=
  ∃ (X : Type) (_ : AddCommGroup X) (n m : ℕ) (A : Model X n L)
      (x : Fin m → X) (g : Point n → ℝ) (W : ℝ),
    0 ≤ W ∧ target ≤ W ∧ (∀ s, 0 < s → s ≤ 1 → Noise A q (M+W) s) ∧
    0 < m ∧ Region A x M (M/q) ∧ Maximum A x g ∧ W ≤ L * avg g

theorem profiles_local (hl : 1 ≤ L) (hq : 0 < q) (hm : 0 < M)
    (hp : Profiles L q M target) : Local L q M target := by
  obtain ⟨Y,inst,n',m',B,y,f,w,hw,ht,hnoise,hc,hr,hg,h⟩ := hp
  exact model_local B hl hq hm hw ht hnoise hc hr hg h

end SomeBounds.Decoupling.Contraction
end
