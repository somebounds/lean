import SomeBounds.Decoupling.TableTransfer.ProjFull
import SomeBounds.Decoupling.TableTransfer.RadComparison

/-!
# One bound for all contractions of a fixed table
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B I : Finset D} (J : Finpartition F) {d : D}

abbrev Bits (D L C : Type*) := L → (D → L × C) → Bool

def bitMean {L A : Type*} [Fintype L] [Fintype A] (g : (L → A → Bool) → ℝ) :=
  𝔼 ζ, g ζ

def scale (I : Finset D) (p : ℝ) (d : D) (x : L → C) (t : Test P I) :=
  √(∑ i, energy (coords P h z I p d i (x i) t))

def contraction (I : Finset D) (p : ℝ) (d : D) (x : L → C) (ζ : Bits D L C)
    (t : Test P I) :=
  ∑ i, dot (coords P h z I p d i (x i) t) (ζ i)

/-- All entries x are now fixed. Only the signs in the contraction are random. -/
def Fixed (P : Marginals D L C) (p K : ℝ) : Prop :=
  p < (Fintype.card L : ℝ) →
  ∀ I : Finset D, (∃ J : Finpartition I, 2 ≤ J.parts.card) →
  ∀ d, d ∉ I → ∀ (h : ArraySpace D L C ℝ) (z : D → L × C) (x : L → C),
  ∃ (a : Test P I) (W : Bits D L C → ℝ),
    (∀ ζ t, |contraction P h z I p d x ζ t| ≤ W ζ) ∧
    (bitMean W) ≤ K * √p * scale P h z I p d x a

def originalAt (p : ℝ) (d : D) (x : L → C) :=
  costOf J p * 𝔼 e, sectionNorm P z J (withSigns (P.row d) h e x)

variable {p K : ℝ} {x : L → C} {W : Bits D L C → ℝ}

lemma full_contract (hd : d ∉ F) (p : ℝ) (x : L → C) (ζ : Bits D L C)
    (f : BlockTests.unit P J) :
    contraction P h z F p d x ζ (fullTest P J f) =
      cost J p * form P (withSigns (P.row d) h
        (fun i => ζ i (Function.update z d (i,x i))) x) z J f.val := by
  rw [contraction,form_signed P h z J hd,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [full_dot,mul_left_comm]

lemma original_le (hp : 2 ≤ p) (hd : d ∉ F)
    (hw : ∀ ζ t, |contraction P h z F p d x ζ t| ≤ W ζ) :
    √p * originalAt P h z J p d x ≤ bitMean W := by
  have hn := mul_nonneg (Real.sqrt_nonneg p) (cost_nn J hp)
  let u := fun i => Function.update z d (i,x i)
  rw [bitMean,originalAt,← mul_assoc,← select_signs u
    (fun e => sectionNorm P z J (withSigns (P.row d) h e x)),mul_expect]
  refine expect_le_expect fun ζ _ => ?_
  rw [norm_eq,norm_form,Real.mul_iSup_of_nonneg hn]
  let := (unit_nonempty P J).to_subtype
  refine ciSup_le fun f => ?_
  have he := hw ζ (fullTest P J f)
  rw [full_contract P h z J hd,abs_mul,abs_of_nonneg (show 0 ≤ cost J p from hn)] at he
  exact he

def trial (p : ℝ) (d : D) (a : (L → C) → Test P I) :=
  fun (i : L) (c : C) (t : L → C) => coords P h z I p d i c (a t)

lemma family_le (a : (L → C) → Test P I)
    (hw : ∀ ζ t, |contraction P h z I p d x ζ t| ≤ W ζ) :
    vectorWidth (seen (trial P h z p d a) x) ≤ bitMean W := by
  let : Nonempty (L → C) := ⟨x⟩
  unfold vectorWidth bitMean
  refine expect_le_expect fun ζ _ => ?_
  refine ciSup_le fun t => ?_
  exact (le_abs_self (contraction P h z I p d x ζ (a t))).trans (hw ζ (a t))

end SomeBounds.Decoupling.FixedRow
end
