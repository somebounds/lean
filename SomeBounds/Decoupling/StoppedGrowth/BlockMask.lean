import SomeBounds.Decoupling.StoppedGrowth.BlockKernel

/-!
# Keeping a subrectangle

Average a full sum over the discarded entries. Canonical centering
removes every term with at least one discarded index. Jensen's
inequality then controls the moment of the retained sum.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {J I E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (J → E) → ℝ}

def partialBox (e : J × I → Bool) (g : (J → E) → ℝ) (x : J → I → E) :=
  ∑ k : J → I, if colors choices e k = (fun _ => true) then term I g k x else 0

lemma Kernel.mask (hg : Kernel μ p g) (hp : 1 ≤ p) (e : J × I → Bool) :
    (fun x => ∫ y, box I g (paint e (fun _ => true) x y) ∂iid J (iid I μ))
      =ᵐ[iid J (iid I μ)] partialBox e g := by
  have h := hg.terms I
  let ν := fun (_ : J) (_ : I) => μ
  let b := fun _ : J => true
  have hi (k) := (paint_law (ν := ν) e b).integrable_comp_of_integrable
    ((h.lp k).integrable (ENNReal.one_le_ofReal.mpr hp))
  filter_upwards [ae_all_iff.mpr (fun k => (hi k).prod_right_ae),
    ae_all_iff.mpr (fun k => h.mask hp k e b)] with x hx he
  refine (integral_finsetSum univ (f := fun k y => term I g k (paint e b x y))
    (fun k _ => hx k)).trans ?_
  exact sum_congr rfl fun k _ => he k

lemma Kernel.retained (hg : Kernel μ p g) (hp : 1 ≤ p) (e : J × I → Bool)
    (hi : Integrable (fun x => |partialBox e g x|^p) (iid J (iid I μ))) :
    moment (iid I μ) p (partialBox e g) ≤ moment (iid I μ) p (box I g) := by
  let ν := fun (_ : J) (_ : I) => μ
  let b := fun _ : J => true
  have h := hg.blocks I hp
  have hm := paint_law (ν := ν) e b
  have h1 := hm.integrable_comp_of_integrable (h.lp.integrable (ENNReal.one_le_ofReal.mpr hp))
  have h2 := hm.integrable_comp_of_integrable (h.power_int hp)
  have he : (∫ x, (∫ y, |box I g (paint e b x y)|^p ∂law ν) ∂law ν) =
      moment (iid I μ) p (box I g) := by
    refine (integral_prod _ h2).symm.trans ?_
    have heq := integral_map (μ := (law ν).prod (law ν)) (f := fun x => |box I g x|^p)
      hm.measurable.aemeasurable ((continuous_abs.measurable.comp h.meas).pow_const p).aestronglyMeasurable
    rw [hm.map_eq] at heq
    exact heq.symm
  rw [← he]
  refine integral_mono_ae hi h2.integral_prod_left ?_
  filter_upwards [hg.mask hp e,h1.prod_right_ae,h2.prod_right_ae] with x hx hmx hpx
  rw [← hx]
  exact abs_power hp hmx hpx

end SomeBounds.Decoupling.StoppedBlocks
end
