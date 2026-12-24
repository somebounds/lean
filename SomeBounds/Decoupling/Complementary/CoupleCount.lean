import SomeBounds.Decoupling.UniformTail.NearBinomial

/-!
# Count the rows meeting either event and those meeting both
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Complementary
open Rectangular StrictWindow Packing BinomialTest

variable {r : ℕ} {p u q j k x y : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {B : Fin r → Set Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A C : Set Ω}

lemma row_sum (hr : 0 < r) (hj : 0 < j) (hu : 0 < u) (hp : u < p)
    (hB : ∀ i, MeasurableSet (B i)) (hlaw : ∀ z, μ.real (piece B z) = mass p z)
    (hm : MeasurableSet A) (hq : 0 < q) (hA : μ.real A ≤ q) :
    u/p * (∑ i, μ.real (B i ∩ A)) < r * cost r u q j := by
  let a (z) := μ.real (piece B z ∩ A)
  have ha (z) : 0 ≤ a z := measureReal_nonneg
  have hb (z) : a z ≤ mass p z :=
    (measureReal_mono Set.inter_subset_left).trans_eq (hlaw z)
  have ht : (∑ z, a z) ≤ q := (split_prob B μ hB _ hm).ge.trans hA
  have hn := hu.trans hp
  have hc := thin_cut ha hb ht hq (div_nonneg hu.le hn.le) ((div_lt_one hn).mpr hp) hj
  rw [mul_div_cancel₀ _ hn.ne'] at hc
  have hs : (∑ i, μ.real (B i ∩ A)) = ∑ z, a z * total z := by
    simp only [total,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => one_row hB hm i
  rw [hs,cost,mul_div_cancel₀ _ (by positivity : (r:ℝ) ≠ 0)]
  exact hc

lemma two_rows (hr : 0 < r) (hj : 0 < j) (hk : 0 < k) (hu : 0 < u) (hp : u < p)
    (hB : ∀ i, MeasurableSet (B i)) (hlaw : ∀ z, μ.real (piece B z) = mass p z)
    (ha : MeasurableSet A) (hc : MeasurableSet C)
    (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ 1) (hy' : y ≤ 1)
    (hA : μ.real A ≤ x) (hC : μ.real C ≤ y)
    (hi : μ.real (A ∩ C) = μ.real A * μ.real C)
    {a c : ℝ} (h₁ : ∀ i, a ≤ μ.real (B i ∩ A)) (h₂ : ∀ i, c ≤ μ.real (B i ∩ C)) :
    u/p * (a+c) < cost r u (x+y-x*y) j + cost r u (x*y) k := by
  have hs := measureReal_union_add_inter₀ (μ := μ) (s := A) hc.nullMeasurableSet
  have hl : μ.real (A ∪ C) ≤ x+y-x*y := by
    have hne : 0 ≤ 1 - μ.real C := sub_nonneg.mpr (hC.trans hy')
    linarith only [hi,hs,mul_le_mul_of_nonneg_right hA hne,
      mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr hx')]
  have hm : μ.real (A ∩ C) ≤ x*y := hi.trans_le (mul_le_mul hA hC measureReal_nonneg hx.le)
  have hv : 0 < x+y-x*y := by nlinarith only [hx,hy,hx']
  have h₃ := row_sum hr hj hu hp hB hlaw (ha.union hc) hv hl
  have h₄ := row_sum hr hk hu hp hB hlaw (ha.inter hc) (mul_pos hx hy) hm
  have h₅ (i : Fin r) : a+c ≤ μ.real (B i ∩ (A ∪ C)) + μ.real (B i ∩ (A ∩ C)) := by
    rw [Set.inter_union_distrib_left,show B i ∩ (A ∩ C) = (B i ∩ A) ∩ (B i ∩ C) by
      ext z; simp only [Set.mem_inter_iff]; tauto,
      measureReal_union_add_inter₀ ((hB i).inter hc).nullMeasurableSet]
    exact add_le_add (h₁ i) (h₂ i)
  have h₆ := sum_le_sum (s := univ) fun i _ => h₅ i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib] at h₆
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (r:ℝ))
  rw [mul_left_comm,mul_add (r:ℝ) (cost ..) (cost ..)]
  refine (mul_le_mul_of_nonneg_left h₆ (div_nonneg hu.le (hu.trans hp).le)).trans_lt ?_
  rw [mul_add]
  exact add_lt_add h₃ h₄

end SomeBounds.Decoupling.Complementary
end
