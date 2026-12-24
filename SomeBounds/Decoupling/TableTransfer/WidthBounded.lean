import SomeBounds.Decoupling.TableTransfer.WidthSplit
import SomeBounds.Decoupling.TableTransfer.WidthLight

/-!
# Only a bounded signed sum on a long row remains
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {I : Finset D} (J : Finpartition I) {d : D}

/-- The input concerns arbitrary entries, with no centering. The bound b
controls every deterministic section in the two collections. -/
def BoundedSigns (P : Marginals D L C) (p B : ℝ) : Prop :=
  p < (Fintype.card L : ℝ) →
    ∀ (I : Finset D) (J : Finpartition I), 2 ≤ J.parts.card →
    ∀ d, d ∉ I → ∀ (g : ArraySpace D L C ℝ) (z : D → L × C) (b : ℝ), 0 < b →
    (∀ K : Finpartition (insert d I), costOf K p * sectionNorm P z K g ≤ b) →
    (∀ (K : Finpartition I) (a : L × C),
      p * (costOf K p * sectionNorm P (Function.update z d a) K g) ≤ b) →
    costOf J p * symMean (P.row d) (sectionNorm P z J) g ≤ B * b

variable {p b B : ℝ}

lemma use_cut (hp : 2 ≤ p) (hn : p < (Fintype.card L : ℝ)) (hs : BoundedSigns P p B)
    (hj : 2 ≤ J.parts.card) (hd : d ∉ I) (hb : 0 < b) (hu : both P h z I d p ≤ b^p) :
    costOf J p * symMean (P.row d) (sectionNorm P z J) h ≤ (B + 1) * b := by
  let u := small P h z I d p b
  let v := cut h d u
  let w := cut h d (fun a => ¬ u a)
  have he : v + w = h := by
    funext x
    by_cases hx : u (x d) <;> simp [v,w,cut,hx]
  have ht := split_cost (P.row d) (sectionNorm P z J) v w
  rw [he] at ht
  have ht' := mul_le_mul_of_nonneg_left ht (cost_nn J hp)
  rw [mul_add] at ht'
  rw [add_mul,one_mul]
  exact ht'.trans (add_le_add
    (hs hn I J hj d hd v z b hb (root_first P h z hp hb hu)
      (fun K => root_second P h z K hp hd hb))
    (big_total P h z J hp hd hb hu))

lemma short_width (hp : 2 ≤ p) (hn : (Fintype.card L : ℝ) ≤ p) (hd : d ∉ I) :
    (costOf J p * (P.row d).mean (sectionNorm P z J) h)^p ≤ both P h z I d p := by
  have hm : costOf J p * (P.row d).mean (sectionNorm P z J) h ≤
      p * costOf J p * rowMax P h z J d := by
    rw [mul_right_comm p,mul_comm _ (costOf J p)]
    exact mul_le_mul_of_nonneg_left ((mean_max P h z J hd).trans
      (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))) (cost_nn J hp)
  exact (Real.rpow_le_rpow (mul_nonneg (cost_nn J hp) (apply_nonneg _ _)) hm
    (by linarith)).trans ((max_power P h z J hp d).trans (le_add_of_nonneg_left (all_nn P h z hp _)))

theorem width_of_signs (hp : 2 ≤ p) (hk : 1 ≤ B) (hs : BoundedSigns P p B) :
    Width P p (2 * (B + 1)) := by
  intro I J hj d hd g hc y
  have hp₀ : 0 < p := by linarith
  have hu := both_nn P g y hp I d
  have hr : 1 ≤ 2 * (B + 1) := by linarith
  rw [← cost_eq J hp (apply_nonneg _ _)]
  rcases le_or_gt (Fintype.card L : ℝ) p with hn | hn
  · exact (short_width P g y J hp hn hd).trans
      (le_mul_of_one_le_left hu (Real.one_le_rpow hr hp₀.le))
  have ht : costOf J p * symMean (P.row d) (sectionNorm P y J) g ≤
      (B + 1) * (both P g y I d p)^p⁻¹ := by
    rw [mul_comm (B+1),← div_le_iff₀ (by linarith : 0 < B + 1)]
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    have ha₀ := (Real.rpow_nonneg hu _).trans_lt ha
    rw [div_le_iff₀ (by linarith : 0 < B + 1),mul_comm a]
    exact use_cut P g y J hp hn hs hj hd ha₀ ((Real.rpow_inv_le_iff_of_pos hu ha₀.le hp₀).mp ha.le)
  have hv := mul_le_mul_of_nonneg_left
    (symmetrize (P.row d) (sectionNorm P y J) g hc) (cost_nn J hp)
  rw [mul_left_comm] at hv
  have hm := hv.trans (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2))
  rw [← mul_assoc] at hm
  refine (Real.rpow_le_rpow (mul_nonneg (cost_nn J hp) (apply_nonneg _ _)) hm hp₀.le).trans_eq ?_
  rw [Real.mul_rpow (zero_le_one.trans hr) (Real.rpow_nonneg hu _),
    Real.rpow_inv_rpow hu hp₀.ne']

end SomeBounds.Decoupling.RowWidth
end
