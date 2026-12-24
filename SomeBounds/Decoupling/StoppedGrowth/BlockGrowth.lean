import SomeBounds.Decoupling.StoppedGrowth.BlockKernel
import SomeBounds.Decoupling.StoppedGrowth.BlockFactors

/-!
# Growth in all the free rows

A copy of a canonical kernel for each tuple of blocks gives a centered
array. Every term has the same moment. Applying the square function to
this array makes the number of tuples available in the lower bound.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {J I E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (J → E) → ℝ}

lemma Kernel.average [Nonempty I] (hg : Kernel μ p g) (hp : 1 ≤ p) (hu : p ≤ 2) :
    (Fintype.card (J → I) : ℝ)^(p/2) * moment μ p g ≤
      squareCost (fun (_ : J) (_ : I) => μ) p univ (term I g) := by
  have h := hg.terms I
  let ν := fun (_ : J) (_ : I) => μ
  have hs := squared (zero_lt_one.trans_le hp) h.meas h.lp h.uses
  have hS := int_power (row_nn hs.nn univ) (show 0 ≤ p/2 by linarith) (hs.row_lp univ)
  have hi (k : J → I) : Integrable (fun x => |term I g k x|^p) (law ν) := by
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal (zero_le_one.trans hp)] using
      (h.lp k).integrable_norm_rpow'
  have he : (∫ x, 𝔼 k : J → I, |term I g k x|^p ∂law ν) = moment μ p g := by
    rw [expectation hi]
    change (𝔼 k : J → I, energy ν p (term I g k)) = _
    simp only [ν,hg.each,Fintype.expect_const]
  rw [← he,← integral_const_mul]
  exact integral_mono ((expectation_int hi).const_mul _) hS fun x =>
    block_average hp hu (fun k => term I g k x)

lemma Kernel.square [Nonempty I] (hg : Kernel μ p g) (hp : 1 ≤ p) (hu : p ≤ 2) :
    (Fintype.card (J → I) : ℝ)^(p/2) * moment μ p g ≤
      loss (Fintype.card J) p * (((2:ℝ)^Fintype.card J)^p *
        moment (iid I μ) p (box I g)) :=
  (hg.average (I := I) hp hu).trans (square_lower (hg.terms I) hp (different J I))

/-- Increasing each row from one observation to at least 65,536
observations multiplies the norm by at least four. -/
theorem Kernel.grow (I : Type*) [Fintype I] [Nonempty J]
    (hg : Kernel μ p g) (hp : 1 ≤ p) (hu : p ≤ 2) (hi : 65536 ≤ Fintype.card I) :
    (4:ℝ)^p * moment μ p g ≤ moment (iid I μ) p (box I g) := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hn : 0 ≤ moment μ p g := integral_nonneg fun _ => by positivity
  have hf := mul_le_mul_of_nonneg_right (block_count I J hi hp) hn
  have he := hf.trans (hg.square (I := I) hp hu)
  have hpos : 0 < loss (Fintype.card J) p * ((2:ℝ)^Fintype.card J)^p :=
    mul_pos (loss_pos _ _) (by positivity)
  apply le_of_mul_le_mul_left _ hpos
  simpa only [mul_assoc,mul_comm,mul_left_comm] using he

end SomeBounds.Decoupling.StoppedBlocks
end
