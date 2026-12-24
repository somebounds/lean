import SomeBounds.Decoupling.TableTransfer.CutSmall

/-!
# A single partition at a time suffices for the deterministic estimate
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {F B : Finset D} (J : Finpartition F) {d : D}

variable (I : Finset D) (d : D) (x : L → C)

/-- Fix all entries of the table and contract the last axis with independent signs.
The hypothesis is needed only when at least two test blocks remain. -/
def OneCut (P : Marginals D L C) (p K : ℝ) : Prop :=
  p < (Fintype.card L : ℝ) →
    ∀ (I : Finset D) (d : D), d ∉ I → ∀ (F : Finset D), F ⊆ I →
    ∀ J : Finpartition F, 2 ≤ J.parts.card →
    ∀ (h : ArraySpace D L C ℝ) (z : D → L × C) (x : L → C),
    ∃ a : Test P I, costOf J p * bitMean (cutNorm P h z J I d x) ≤
      K * scale P h z I p d x a

variable {p K : ℝ}

def charge (p : ℝ) (i : Index D) := cutPrice P h z i.2 I p d x

lemma charge_le (hp : 2 ≤ p) (hk : 1 ≤ K) (ho : OneCut P p K)
    (hn : p < (Fintype.card L : ℝ)) (hd : d ∉ I)
    (i : Index D) (hi : i ∈ terms I) :
    ∃ a : Test P I, bitMean (charge P h z I d x p i) ≤
      K * √p * scale P h z I p d x a := by
  have hf := mem_powerset.mp (mem_sigma.mp hi).1
  obtain ⟨a,ha⟩ : ∃ a : Test P I, costOf i.2 p * bitMean (cutNorm P h z i.2 I d x) ≤
      K * scale P h z I p d x a := by
    by_cases hj : 2 ≤ i.2.parts.card
    · exact ho hn I d hd i.1 hf i.2 hj h z x
    exact ⟨_,cut_small P h z i.2 I d x hp hk hf (by omega)⟩
  refine ⟨a,?_⟩
  unfold charge cutPrice cost
  rw [bit_mul,mul_assoc,mul_comm K (√p),mul_assoc]
  exact mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg p)

lemma charge_nn (hp : 2 ≤ p) (ζ : Bits D L C) (i : Index D) :
    0 ≤ charge P h z I d x p i ζ := cut_nn P h z i.2 I d x hp ζ

lemma member_le (hp : 2 ≤ p) (ζ : Bits D L C) (i : Index D) (hi : i ∈ terms I) :
    charge P h z I d x p i ζ ≤ ∑ j ∈ terms I, charge P h z I d x p j ζ :=
  single_le_sum (f := fun j => charge P h z I d x p j ζ)
    (fun j _ => charge_nn P h z I d x hp ζ j) hi

set_option maxHeartbeats 520000 in
lemma charges_cover (hp : 2 ≤ p) (ζ : Bits D L C) (t : Test P I) :
    |contraction P h z I p d x ζ t| ≤
      ∑ i ∈ terms I, charge P h z I d x p i ζ := by
  rcases t with ⟨⟨F,hf⟩,J,f⟩
  have hi : (⟨F,J⟩ : Index D) ∈ terms I :=
    mem_sigma.mpr ⟨mem_powerset.mpr hf,mem_univ _⟩
  refine le_trans ?_ (member_le P h z I d x hp ζ _ hi)
  exact cut_bound P h z J I d x hp hf f ζ

lemma terms_le (I : Finset D) :
    ((terms I).card : ℝ) ≤ RowWidth.count D := by
  unfold RowWidth.count
  norm_cast
  apply card_le_card
  intro i _
  exact mem_sigma.mpr ⟨mem_powerset.mpr (subset_univ _),mem_univ _⟩

theorem fixed_of_cut (hp : 2 ≤ p) (hk : 1 ≤ K) (ho : OneCut P p K) :
    Fixed P p (RowWidth.count D * K) := by
  intro hn I _ d hd g y X
  let s := terms I
  let V := charge P g y I d X p
  let q := scale P g y I p d X
  have he (i : Index D) (hi : i ∈ s) :
      ∃ a : Test P I, bitMean (V i) ≤ K * √p * q a :=
    charge_le P g y I d X hp hk ho hn hd i hi
  obtain ⟨j,hj,hmax⟩ := exists_max_image s (fun i => bitMean (V i)) (terms_nonempty I)
  obtain ⟨a,ha⟩ := he j hj
  refine ⟨a,fun ζ => ∑ i ∈ s, V i ζ,charges_cover P g y I d X hp,?_⟩
  have hq : 0 ≤ q a := Real.sqrt_nonneg _
  rw [bit_sum s V]
  refine (sum_le_sum (fun i hi => (hmax i hi).trans ha)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hk₀ := zero_le_one.trans hk
  exact (mul_le_mul_of_nonneg_right (terms_le I)
    (show 0 ≤ K * √p * q a by positivity)).trans_eq (by unfold q; ring)

end SomeBounds.Decoupling.FixedRow
end
