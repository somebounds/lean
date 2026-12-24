import SomeBounds.Decoupling.UniformTail.LRatio

/-!
# Counting large subsums in a fixed sample
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

def countLarge (j : ℕ) (t : ℝ) (f : Finset I → ℝ) :=
  ∑ A ∈ level I j, if t ≤ |f A| then (1:ℝ) else 0

omit [DecidableEq I] in
lemma count_nn (j : ℕ) (t : ℝ) (f : Finset I → ℝ) : 0 ≤ countLarge j t f :=
  sum_nonneg fun _ _ => by split <;> norm_num

omit [DecidableEq I] in
lemma count_sq (j : ℕ) {t : ℝ} (ht : 0 < t) (f : Finset I → ℝ) :
    countLarge j t f * t^2 ≤ energy j f := by
  rw [countLarge,sum_mul]
  refine sum_le_sum fun A _ => ?_
  split
  · rename_i h
    rw [one_mul,← sq_abs (f A)]
    exact pow_le_pow_left₀ ht.le h _
  rw [zero_mul]
  exact sq_nonneg _

theorem count_bound {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m)
    (hb : m ≤ b) (hk : b ≤ k) (hn : k+m ≤ Fintype.card I) {t : ℝ} (ht : 0 < t) :
    countLarge b t f ≤ ratio (Fintype.card I) m b k * (Fintype.card I).choose k +
      (Fintype.card I).choose b * countLarge k t f := by
  have hr := ratio_nonneg hb hn
  by_cases he : ∃ A ∈ level I k, t ≤ |f A|
  · obtain ⟨A,ha,he⟩ := he
    have h1 : 1 ≤ countLarge k t f := by
      unfold countLarge
      exact (ite_eq_left he : (if t ≤ |f A| then (1:ℝ) else 0) = 1).symm.le.trans
        (single_le_sum (f := fun B => if t ≤ |f B| then (1:ℝ) else 0)
          (fun _ _ => by split <;> norm_num) ha)
    have hc : countLarge b t f ≤ (level I b).card • (1:ℝ) :=
      sum_le_card_nsmul _ _ _ fun _ _ => by split <;> norm_num
    rw [level_size,nsmul_eq_mul] at hc
    exact le_add_of_nonneg_of_le (by positivity) (hc.trans
      (mul_le_mul_of_nonneg_left h1 (by positivity)))
  push Not at he
  have hu : energy k f ≤ (level I k).card • t^2 := by
    refine sum_le_card_nsmul _ _ _ fun A ha => ?_
    rw [← sq_abs (f A)]
    exact pow_le_pow_left₀ (abs_nonneg _) (he A ha).le _
  rw [level_size,nsmul_eq_mul] at hu
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (count_nn _ _ _))
  apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
  rw [mul_assoc]
  exact (count_sq b ht f).trans ((compare_energy hf hm hb hk hn).trans
    (mul_le_mul_of_nonneg_left hu hr))

end SomeBounds.Decoupling.OutsideWindow
end
