import SomeBounds.Decoupling.UniformTail.UNormal
import SomeBounds.Decoupling.UniformTail.UAlgebra

/-!
# The average per tuple is the same at all levels
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

lemma fixed_mean {f : Finset I → ℝ} (hf : Consistent m f) (hm : m ≤ j)
    (hj : j ≤ k) (hk : k ≤ Fintype.card I) :
    avg k (scaled m f) = avg j (scaled m f) := by
  induction k, hj using Nat.le_induction with
  | base => rfl
  | succ k hj ih =>
    have hh (A : Finset I) (ha : A ∈ level I (k+1)) :
        up (scaled m f) A = ((k:ℝ)+1) * scaled m f A := by
      have := on_level.mp ha
      rw [scale_up hf A (by omega),this,Nat.cast_add,Nat.cast_one]
    refine Eq.trans (le_antisymm (avg_down _ hk (fun A ha => (hh A ha).ge)) ?_) (ih (by omega))
    have h (A : Finset I) (ha : A ∈ level I (k+1)) :
        ((k:ℝ)+1)*(-scaled m f A) ≤ up (fun B => -scaled m f B) A := by
      rw [up,sum_neg_distrib,← up,hh A ha,mul_neg]
    have hu := avg_down (fun B => -scaled m f B) hk h
    rwa [avg_neg,avg_neg,neg_le_neg_iff] at hu

omit [DecidableEq I] in
lemma mean_per (f : Finset I → ℝ) (m j : ℕ) :
    avg j (scaled m f) = avg j f / C j m := by
  unfold avg
  rw [div_right_comm]
  congr 1
  rw [Finset.sum_div]
  exact sum_congr rfl fun A ha => by simp only [scaled,on_level.mp ha]

lemma mean_small {f : Finset I → ℝ} (hf : Consistent m f) (hm : m ≤ j)
    (hj : j ≤ k) (hk : k ≤ Fintype.card I) {t : ℝ} (ht : 0 < t) (h : avg k f < t) :
    avg j f < t := by
  have he := fixed_mean hf hm hj hk
  rw [mean_per,mean_per,div_eq_div_iff (Cpos (hm.trans hj)).ne' (Cpos hm).ne'] at he
  have hC : C j m ≤ C k m := by
    unfold C
    exact_mod_cast Nat.choose_le_choose m hj
  apply lt_of_mul_lt_mul_right _ (Cpos (hm.trans hj)).le
  rw [← he]
  exact (mul_lt_mul_of_pos_right h (Cpos hm)).trans_le (mul_le_mul_of_nonneg_left hC ht.le)

end SomeBounds.Decoupling.UniformTail
end
