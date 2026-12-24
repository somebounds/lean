import SomeBounds.Decoupling.TableTransfer.GExponential

/-!
# Pay once for the maximum over the pieces of a finite cover
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


variable {n : ℕ} {d r b : ℝ} {f : Point n → ℝ} {k : ℕ} (g : Fin k → Point n → ℝ)

lemma tilt_point (hd : 0 < d) (hr : 0 < r)
    (hm : ∀ i, avg (g i) ≤ b) (x : Point n) (he : ∃ i, f x ≤ g i x) :
    r/d * (f x-b) - 2*r^2 + 1 ≤ ∑ i, tilted d r (g i) x := by
  obtain ⟨i,hi⟩ := he
  refine (le_trans ?_ (Real.add_one_le_exp _)).trans
    (single_le_sum (f := fun i => tilted d r (g i) x)
      (fun j _ => (Real.exp_pos _).le) (mem_univ i))
  exact add_le_add (sub_le_sub
    (mul_le_mul_of_nonneg_left (sub_le_sub hi (hm i)) (div_pos hr hd).le) le_rfl) le_rfl

lemma tilt_sum (hn : 0 < n) (hd : 0 < d)
    (hk : (k:ℝ) ≤ Real.exp (r^2)) (hg : ∀ i, LipschitzWith d.toNNReal (g i)) :
    (∫ x, ∑ i, tilted d r (g i) x ∂stdGaussianE n) ≤ 1 := by
  rw [integral_finsetSum _ (fun i _ => tilted_int (hg i) r)]
  refine (sum_le_sum (fun i _ => tilted_mean hn hd (hg i) r)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Real.exp_neg,
    ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  exact hk

theorem cover_mean (hn : 0 < n) (hd : 0 < d) (hr : 0 < r)
    (hk : (k:ℝ) ≤ Real.exp (r^2)) (hg : ∀ i, LipschitzWith d.toNNReal (g i))
    (hm : ∀ i, avg (g i) ≤ b) (hi : Integrable f (stdGaussianE n))
    (he : ∀ x, ∃ i, f x ≤ g i x) : avg f ≤ b + 2*r*d := by
  have ha : Integrable (fun x => r/d * (f x - b)) (stdGaussianE n) :=
    (hi.sub (integrable_const b)).const_mul _
  have hb : Integrable (fun x => r/d * (f x - b) - 2*r^2) (stdGaussianE n) :=
    ha.sub (integrable_const _)
  have h1 := hb.add (integrable_const (1:ℝ))
  have h2 := integrable_finsetSum univ fun i _ => tilted_int (hg i) r
  have ht := (integral_mono h1 h2 (fun x => tilt_point g hd hr hm x (he x))).trans
    (tilt_sum g hn hd hk hg)
  simp only [Pi.add_apply] at ht
  rw [integral_add hb (integrable_const 1),
    integral_sub ha (integrable_const _),integral_const_mul,integral_sub hi (integrable_const b)] at ht
  simp only [integral_const,probReal_univ,one_smul] at ht
  have hh : r/d * (avg f - b) ≤ 2*r^2 := by unfold avg; linarith only [ht]
  apply sub_le_iff_le_add'.mp
  apply le_of_mul_le_mul_left _ (div_pos hr hd)
  exact hh.trans_eq (by field_simp)

end SomeBounds.Decoupling.Contraction
end
