import SomeBounds.Decoupling.TableTransfer.GShift
import SomeBounds.Decoupling.TableTransfer.GNet

/-!
# The Gaussian packing estimate for an arbitrary family of perturbations
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {I : Type*} [Fintype I]

def cloud (I : Type*) [Fintype I] := shifted (0 : I → ℝ)
instance cloud_probability (I : Type*) [Fintype I] : IsProbabilityMeasure (cloud I) := by
  unfold cloud shifted
  infer_instance

/-- The radius may depend on the center through the chosen perturbation
function. Its evenness permits the symmetric translation bound. -/
def Fits (I : Type*) [Fintype I] (Q : ℝ) (V : Set (I → ℝ)) : Prop :=
  ∃ (u : I → ℝ) (g : (I → ℝ) → ℝ) (b : ℝ), energy u ≤ Q ∧ 0 < b ∧
    Measurable g ∧ Integrable g (cloud I) ∧ (∀ z, 0 ≤ g z) ∧ (∀ z, g (-z) = g z) ∧
    (∫ z, g z ∂cloud I) ≤ b/2 ∧ (∀ z, g z < b → z+u ∈ V)

lemma half_mass (g : (I → ℝ) → ℝ) {b : ℝ} (hb : 0 < b)
    (hg : Measurable g) (hi : Integrable g (cloud I)) (hu : ∀ z, 0 ≤ g z)
    (he : (∫ z, g z ∂cloud I) ≤ b/2) :
    1/2 ≤ (cloud I).real {z | g z < b} := by
  have hh := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hu) hi b).trans he
  have hp : (cloud I).real {z | b ≤ g z} ≤ 1/2 :=
    le_of_mul_le_mul_left (by linarith only [hh]) hb
  have eq : {z | g z < b} = {z | b ≤ g z}ᶜ := by ext; simp
  rw [eq,measureReal_compl (measurableSet_le measurable_const hg),probReal_univ]
  linarith only [hp]

lemma cloud_mass {V : Set (I → ℝ)} {Q : ℝ} (hv : Fits I Q V) :
    Real.exp (-Q/2) * (1/2) ≤ (cloud I).real V := by
  obtain ⟨u,g,b,hq,hb,hg,hi,hu,hs,he,hv⟩ := hv
  refine le_trans ?_ (shift_lower u (measurableSet_lt hg measurable_const)
    (fun z hz => by change g (-z) < b; rw [hs z]; exact hz) hv)
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (half_mass g hb hg hi hu he)
    (by norm_num) (Real.exp_pos _).le

theorem cloud_cover {T : Type*} (V : T → Set (I → ℝ)) {Q : ℝ}
    (hm : ∀ t, MeasurableSet (V t)) (hp : ∀ t, Fits I Q (V t)) :
    ∃ s : Finset T, (s.card : ℝ) ≤ 2*Real.exp (Q/2) ∧
      ∀ t, ∃ i ∈ s, (V t ∩ V i).Nonempty := by
  obtain ⟨s,hs,he⟩ := maximal_packing (cloud I) V
    (by positivity : 0 < Real.exp (-Q/2)*(1/2)) hm (fun t => cloud_mass (hp t))
  refine ⟨s,hs.trans_eq ?_,he⟩
  rw [neg_div,Real.exp_neg]
  field_simp

end SomeBounds.Decoupling.Contraction
end
