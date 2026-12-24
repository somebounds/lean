import SomeBounds.Decoupling.StoppedGrowth.BlockRecords

/-!
# Maximal sign sums up to order two

Label each entry of each row by its time of arrival. A tuple enters the
sum once all its signs have been revealed. Every omitted term has a
sign that can be flipped while leaving the past fixed.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

-- Use the equality on sign indices in Canonical.square_poly.
attribute [local instance 1100] SomeBounds.Decoupling.LargeTerms.Rows.Canonical.pairEquality

open FiniteOrder

variable {J I K : Type*} [Fintype J] [Fintype I] (d : J → K → I)
  (a : Finset K) (V : K → ℝ) (time : J × I → ℕ)

def arrived (n : ℕ) := a.filter fun k => ∀ j, time (j,d j k) ≤ n

def path (n : ℕ) := poly d (arrived d a time n) V

omit [Fintype I] in
lemma path_same {n : ℕ} {j : J} {k : K} (ht : n < time (j,d j k))
    (e : J × I → Bool) : path d a V time n (toggle (j,d j k) e) = path d a V time n e := by
  refine sum_congr rfl fun l hl => ?_
  have hs := (mem_filter.mp hl).2 j
  have hne : d j k ≠ d j l := by
    intro he
    rw [he] at ht
    exact ht.not_ge hs
  rw [unchanged d k l j hne]

omit [Fintype I] in
lemma record_same {n : ℕ} {j : J} {k : K} (ht : n ≤ time (j,d j k))
    (e : J × I → Bool) :
    record (path d a V time) n (toggle (j,d j k) e) = record (path d a V time) n e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [record,record,ih (by omega),path_same d a V time ht]

lemma omitted (n : ℕ) (k : K) (j : J) (ht : n < time (j,d j k)) :
    (𝔼 e, slope (record (path d a V time) n e) (path d a V time n e) *
      (sign (colors d e k) * V k)) = 0 := by
  let f := fun e => slope (record (path d a V time) n e) (path d a V time n e) *
    (sign (colors d e k) * V k)
  have he : (𝔼 e, f e) = 𝔼 e, - f e := by
    symm
    refine Fintype.expect_equiv (toggle (j,d j k)) (fun e => -f e) f (fun e => ?_)
    simp only [f,change,record_same d a V time ht.le,path_same d a V time ht,neg_mul,mul_neg]
  rw [expect_neg_distrib] at he
  change (𝔼 e, f e) = 0
  linarith

lemma prefix_second (hd : distinct a d) (n : ℕ) :
    (𝔼 e, record (path d a V time) n e ^ 2) ≤ 4 * ∑ k ∈ a, V k ^ 2 := by
  rw [← square_poly d a V hd]
  unfold second
  refine record_bound (path d a V time) (poly d a V) ?_ n
  intro m
  let w := fun e => slope (record (path d a V time) m e) (path d a V time m e)
  change (𝔼 e, w e * poly d a V e) = 𝔼 e, w e * poly d (arrived d a time m) V e
  simp only [poly,mul_sum,expect_sum_comm]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro k hk he
  have ht : ¬ ∀ j, time (j,d j k) ≤ m := fun h => he (mem_filter.mpr ⟨hk,h⟩)
  obtain ⟨j,hj⟩ := not_forall.mp ht
  exact omitted d a V time m k j (lt_of_not_ge hj)

lemma prefix_power {p : ℝ} (hp : 1 ≤ p) (hu : p ≤ 2) (hd : distinct a d) (n : ℕ) :
    (𝔼 e, record (path d a V time) n e ^ p) ≤ (4 * ∑ k ∈ a, V k ^ 2)^(p/2) := by
  let f := record (path d a V time) n
  have hp0 := zero_lt_one.trans_le hp
  have hf (e) : 0 ≤ f e := record_nonneg _ _ _
  have he : (𝔼 e, f e ^ p) ≤ (𝔼 e, f e ^ 2)^(p/2) := by
    have hm : 0 ≤ 𝔼 e, f e ^ p := expect_nonneg fun e _ => Real.rpow_nonneg (hf e) _
    have hq : 0 ≤ 𝔼 e, f e ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
    rw [← inv_div]
    refine (Real.le_rpow_inv_iff_of_pos hm hq (by positivity : 0 < 2/p)).mpr ?_
    have hh := convex_power ((one_le_div hp0).mpr hu) (fun e => f e ^ p)
      (fun e => Real.rpow_nonneg (hf e) _)
    have eq (e) : (f e ^ p)^(2/p) = f e ^ 2 := by
      rw [← Real.rpow_mul (hf e),mul_div_cancel₀ _ hp0.ne',Real.rpow_two]
    simpa only [eq] using hh
  exact he.trans (Real.rpow_le_rpow (expect_nonneg fun _ _ => sq_nonneg _)
    (prefix_second d a V time hd n) (by positivity))

end SomeBounds.Decoupling.StoppedBlocks
end
