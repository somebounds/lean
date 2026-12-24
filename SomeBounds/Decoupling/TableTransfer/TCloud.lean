import SomeBounds.Decoupling.TableTransfer.TLabels

/-!
# Each block of the flattened noise is a standard Gaussian vector
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction


variable {I : Type*} {n b : ℕ} (e : I × Fin n ≃ Fin b) (i : I)

lemma block_law :
    MeasurePreserving (fun z => block e z i) (cloud (Fin b)) (stdGaussianE n) := by
  let f : Fin n ↪ Fin b := ⟨fun j => e (i,j),fun j k h => congrArg Prod.snd (e.injective h)⟩
  have hp : MeasurePreserving (fun x : Fin b → ℝ => x ∘ f) (cloud (Fin b)) (stdGaussianPi n) := by
    have hi : iIndepFun (fun j (x : Fin b → ℝ) => x j) (cloud (Fin b)) :=
      iIndepFun_eval_stdGaussianPi
    refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (f j)),?_⟩
    have h := (hi.precomp f.injective).map_fun_eq_pi_map
      (fun j => (measurable_pi_apply (f j)).aemeasurable)
    refine h.trans (congrArg (fun Q : Fin n → Measure ℝ => Measure.pi Q) ?_)
    exact funext (fun j => (measurePreserving_eval (fun _ : Fin b => gaussianReal 0 1) (f j)).map_eq)
  have he : MeasurePreserving (EuclideanSpace.equiv (Fin n) ℝ).symm (stdGaussianPi n)
      (stdGaussianE n) := ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable,rfl⟩
  exact he.comp hp

lemma block_int {f : Point n → ℝ} (hf : Integrable f (stdGaussianE n)) :
    Integrable (fun z => f (block e z i)) (cloud (Fin b)) := by
  have hi := block_law e i
  exact hi.integrable_comp_of_integrable hf

lemma block_avg {f : Point n → ℝ} (hf : Integrable f (stdGaussianE n)) :
    (∫ z, f (block e z i) ∂cloud (Fin b)) = avg f := by
  have hi := block_law e i
  unfold avg
  rw [← hi.map_eq]
  exact (integral_map hi.measurable.aemeasurable
    (by rw [hi.map_eq]; exact hf.aestronglyMeasurable)).symm

end SomeBounds.Decoupling.TableTensor
end
