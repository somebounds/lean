import SomeBounds.Decoupling.TableTransfer.GApprox

/-!
# Approximation of the mean by a finite maximum with an explicit error
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {X : Type*} [AddCommGroup X] {n m : ℕ} {L q U : ℝ}
variable (A : Model X n L) {T : Type*} [Nonempty T] {x : T → X}
  {a d ε W M target : ℝ} {F : Point n → ℝ}

def Support {T : Type*} (x : T → X) (a d : ℝ) (F : Point n → ℝ) :=
  (∀ i, A.unit (x i)) ∧ (∀ i j, A.unit (x i-x j)) ∧
  (∀ i, A.a (x i) ≤ a) ∧ (∀ i j, A.rho (x i) (x j) ≤ d) ∧
  (∃ V : T → Point n, ∀ t u, A.rho (x t) (x u) = dist (V t) (V u)) ∧
  Integrable F (stdGaussianE n) ∧
  ∀ z b, (∀ i, A.f (x i) z ≤ b) → F z ≤ b

lemma approximation (hd : 0 < d) (he : 0 < ε) (h : Support A x a d F) :
    ∃ (m : ℕ) (r : Fin m → X) (g : Point n → ℝ),
      0 < m ∧ Region A r a d ∧ Maximum A r g ∧
      avg F ≤ avg g + ε * avg (fun z : Point n => ‖z‖) := by
  obtain ⟨hu,hv,ha,hr,⟨V,hV⟩,hi,hF⟩ := h
  obtain ⟨k,t,hk,ht⟩ := representatives V
    (fun i j => (hV i j).ge.trans (hr i j)) he
  have hreg : Region A (fun i => x (t i)) a d :=
    ⟨fun i => hu _,fun i j => hv _ _,fun i => ha _,fun i j => hr _ _⟩
  obtain ⟨g,hg⟩ := maximum_exists A hk hd hreg
  refine ⟨k,_,g,hk,hreg,hg,?_⟩
  have hz : Integrable (fun z : Point n => ‖z‖) (stdGaussianE n) :=
    lipschitzE_integrable zero_le_one (by simpa using
      (lipschitzWith_one_norm : LipschitzWith 1 (fun z : Point n => ‖z‖)))
  unfold avg
  rw [← integral_const_mul,← integral_add hg.1 (hz.const_mul ε)]
  refine integral_mono hi (hg.1.add (hz.const_mul ε)) (fun z => hF z _ ?_)
  intro i
  obtain ⟨j,hj⟩ := ht i
  have hh := lipschitzWith_iff_dist_le_mul.mp
    (A.lip _ _ ε he ((hV i (t j)).le.trans hj.le)) z 0
  simp only [A.vanishes,sub_zero,dist_zero_right,Real.norm_eq_abs,Real.coe_toNNReal _ he.le] at hh
  change A.f (x i) z ≤ g z + ε * ‖z‖
  linarith only [(abs_le.mp hh).2,hg.2.2 j z]

end SomeBounds.Decoupling.Contraction
end
