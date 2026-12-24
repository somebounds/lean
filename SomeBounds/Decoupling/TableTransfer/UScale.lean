import SomeBounds.Decoupling.TableTransfer.UPair

/-!
# The length of the untested coefficient vector is exactly the original scale
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTransfer
open GaussianMeasure GaussianLipConcen
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth FixedRow

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) (d : D) (x : L → C) {p M : ℝ}

def flatten {A : Type*} [Fintype A] (g : A → ℝ) :
    Contraction.Point (Fintype.card A) :=
  WithLp.toLp 2 (fun j => g ((Fintype.equivFin A).symm j))

lemma unflatten {A : Type*} [Fintype A] (g : A → ℝ) (t : A) :
    flatten g (Fintype.equivFin A t) = g t := by simp [flatten]

lemma flat_norm {A : Type*} [Fintype A] (g : A → ℝ) :
    ‖flatten g‖ = √(∑ t, g t ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (flatten g)),norm_sum,← Equiv.sum_comp (Fintype.equivFin A)]
  simp only [unflatten]

lemma flat_pair {A : Type*} [Fintype A] (g : A → ℝ)
    (s : Contraction.Point (Fintype.card A)) :
    Contraction.form (flatten g) s = applyCoeffs g (fun t => s (Fintype.equivFin A t)) := by
  rw [Contraction.form,PiLp.inner_apply,← Equiv.sum_comp (Fintype.equivFin A)]
  simp only [unflatten,applyCoeffs,Real.inner_apply,mul_comm]

lemma coordinates (hf : F ⊆ I) (p : ℝ) (f : BlockTests.unit P J)
    (i : L) (u : D → L × C) :
    coords P h z I p d i (x i) ⟨⟨F,hf⟩,J,f⟩ u =
      FixedRow.cost J p * tested P h z J I d x f (i,u) := by
  change residual P h z J (I \ F) p f d i (x i) u = _
  simp only [FixedRow.residual,FixedRow.project,RowWidth.form_eq,FixedRow.tested,pairing,FixedRow.coeff,mul_sum]
  exact sum_congr rfl fun y _ => by ring

omit [Fintype D] in
lemma price (hp : 2 ≤ p) : costOf J p = (√p)^J.parts.card := by
  rw [costOf,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by linarith : 0 ≤ p)]
  congr 1
  ring

theorem vector_norm (hf : F ⊆ I) (hp : 2 ≤ p) (f : BlockTests.unit P J) :
    (√p)^(J.parts.card+1) * ‖flatten (tested P h z J I d x f)‖ =
      scale P h z I p d x ⟨⟨F,hf⟩,J,f⟩ := by
  have he : (√p)^(J.parts.card+1) = FixedRow.cost J p := by
    rw [pow_succ',FixedRow.cost,price J hp]
  have hn : 0 ≤ FixedRow.cost J p := mul_nonneg (Real.sqrt_nonneg _) (cost_nn _ hp)
  rw [he,flat_norm,Fintype.sum_prod_type,FixedRow.scale]
  simp only [FixedRow.energy,coordinates P h z J d x hf,mul_pow,← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn]

end SomeBounds.Decoupling.TableTransfer
end
