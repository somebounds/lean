import SomeBounds.Decoupling.TableTransfer.WidthMax
import SomeBounds.Decoupling.TableTransfer.WidthStep

/-!
# The coarser partitions in the expected operator norm inequality
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {I : Finset D} (J : Finpartition I) {d : D}

def coarser (J : Finpartition I) (U : Finset D) :=
  ({K : Finpartition U | ∀ B ∈ J.parts, ∃ A ∈ K.parts, B ⊆ A} : Finset (Finpartition U))

def costOf (J : Finpartition I) (p : ℝ) := p ^ ((J.parts.card : ℝ) / 2)

def rowMax (d : D) := rms (P.mass d) (fun i c =>
  sectionNorm P (Function.update z d (i,c)) J h)

def coarseSum (I : Finset D) (J : Finpartition I) (d : D) (p : ℝ) :=
  (∑ K ∈ coarser J (insert d I), costOf K p * sectionNorm P z K h) +
    ∑ K ∈ coarser J I, p * costOf K p * rowMax P h z K d

/-- A first-moment estimate for a sum of independent centered random tensors.
The supremum on the left is taken after observing the row. The two sums on
the right allow blocks of J to merge. In the first sum d is included too. -/
def Expected (P : Marginals D L C) (p B : ℝ) : Prop :=
  ∀ (I : Finset D) (J : Finpartition I), 2 ≤ J.parts.card →
    ∀ d, d ∉ I → ∀ g : ArraySpace D L C ℝ, (P.row d).centered g → ∀ z,
    costOf J p * (P.row d).mean (sectionNorm P z J) g ≤ B * coarseSum P g z I J d p

variable {p B : ℝ}

omit [Fintype D] in
lemma cost_nn (hp : 2 ≤ p) : 0 ≤ costOf J p := Real.rpow_nonneg (by linarith) _

omit [Fintype D] in
lemma cost_eq (hp : 2 ≤ p) {a : ℝ} (ha : 0 ≤ a) :
    (costOf J p * a)^p = priceFactor p 0 J.parts.card * a^p := by
  rw [Real.mul_rpow (cost_nn J hp) ha]
  simp only [priceFactor,Nat.cast_zero,zero_add,costOf]

lemma max_power (hp : 2 ≤ p) (d : D) :
    (p * costOf J p * rowMax P h z J d)^p ≤ p^p * fixedRow P h z I d p := by
  have hp₀ : 0 ≤ p := by linarith
  have hn : 0 ≤ rowMax P h z J d := Real.sqrt_nonneg _
  rw [mul_assoc,Real.mul_rpow hp₀ (mul_nonneg (cost_nn J hp) hn),cost_eq J hp hn]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hp₀ _)
  have he := rms_power (P.mass d)
    (fun i c => sectionNorm P (Function.update z d (i,c)) J h)
    (P.pos d) (P.total d) (fun _ _ => apply_nonneg _ _) hp
  refine (mul_le_mul_of_nonneg_left he (price_nn hp J.parts.card)).trans ?_
  rw [fixedRow,Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun c _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (amount_le P h _ J hp) (P.pos d i c)

lemma sum_le_root {U : Finset D} (s : Finset (Finpartition U)) (a : Finpartition U → ℝ)
    (ha : ∀ K, 0 ≤ a K) (hb : 0 ≤ B) (hp : 2 ≤ p) (hu : ∀ K, a K ^ p ≤ B) :
    ∑ K ∈ s, a K ≤ count D * B^p⁻¹ := by
  have hc : (s.card : ℝ) ≤ count D := by
    refine le_trans ?_ (card_le U)
    exact_mod_cast card_le_univ s
  refine (sum_le_sum fun K (_ : K ∈ s) =>
    (Real.le_rpow_inv_iff_of_pos (ha K) hb (by linarith : 0 < p)).mpr (hu K)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hb _)

theorem coarse_le (hp : 2 ≤ p) (d : D) :
    coarseSum P h z I J d p ≤ 2 * count D * (both P h z I d p)^p⁻¹ := by
  rw [coarseSum,mul_assoc,two_mul]
  refine add_le_add (sum_le_root _ _ (fun K => mul_nonneg (cost_nn K hp) (apply_nonneg _ _))
    (both_nn P h z hp I d) hp ?_) (sum_le_root _ _ (fun K => mul_nonneg
    (mul_nonneg (by linarith) (cost_nn K hp)) (Real.sqrt_nonneg _))
    (both_nn P h z hp I d) hp ?_)
  · intro K
    rw [cost_eq K hp (apply_nonneg _ _)]
    exact (amount_le P h z K hp).trans (le_add_of_nonneg_right (fixed_nn P h z hp I d))
  intro K
  exact (max_power P h z K hp d).trans (le_add_of_nonneg_left (all_nn P h z hp _))

def enlarge (D : Type*) [Fintype D] (B : ℝ) := B * (2 * count D)

lemma enlarge_ge (D : Type*) [Fintype D] (hb : 1 ≤ B) : 1 ≤ enlarge D B :=
  one_le_mul_of_one_le_of_one_le hb
    (one_le_mul_of_one_le_of_one_le (by norm_num) (count_ge D))

theorem width_of_expected (hp : 2 ≤ p) (hb : 1 ≤ B) (he : Expected P p B) :
    Width P p (enlarge D B) := by
  intro I J hj d hd g hc z
  have hm := (he I J hj d hd g hc z).trans (mul_le_mul_of_nonneg_left (coarse_le P g z J hp d)
    (zero_le_one.trans hb))
  rw [← mul_assoc B] at hm
  have hk := zero_le_one.trans (enlarge_ge D hb)
  have hv := both_nn P g z hp I d
  refine le_trans ((cost_eq J hp (apply_nonneg _ _)).symm.le) ?_
  refine (Real.rpow_le_rpow (mul_nonneg (cost_nn J hp) (apply_nonneg _ _)) hm (by linarith)).trans_eq ?_
  unfold enlarge at hk ⊢
  rw [Real.mul_rpow hk (Real.rpow_nonneg hv _),Real.rpow_inv_rpow hv (by linarith : p ≠ 0)]

end SomeBounds.Decoupling.RowWidth
end
