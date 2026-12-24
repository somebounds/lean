import SomeBounds.Decoupling.Complementary.CoupleJoint

/-!
# Group all the proper choices into complementary pairs
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Complementary
open Rectangular StrictWindow Packing BinomialTest

variable {m b r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]

def every (m : ℕ) : Fin m → Bool := fun _ => true

def opposite (a : Fin m → Bool) : Fin m → Bool := fun i => !(a i)

def proper (m : ℕ) := (rest m).erase (every m)

lemma inside (hm : 0 < m) : every m ∈ rest m := by
  refine mem_erase.mpr ⟨?_,mem_univ _⟩
  intro he
  have hh : true = false := congrFun he ⟨0,hm⟩
  cases hh

lemma opposed (a : Fin m → Bool) : opposite (opposite a) = a := by
  funext i
  simp [opposite]

lemma still_proper {a : Fin m → Bool} (ha : a ∈ proper m) : opposite a ∈ proper m := by
  simp only [proper,rest,mem_erase,mem_univ,and_true] at ha ⊢
  constructor
  · intro h
    have he := congrArg opposite h
    rw [opposed] at he
    exact ha.2 he
  intro h
  have he := congrArg opposite h
  rw [opposed] at he
  exact ha.1 he

lemma opposed_disjoint (D : Fin m → Type*) [∀ i, Fintype (D i)] (a : Fin m → Bool) :
    Disjoint (used D a) (used D (opposite a)) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  have hx := (mem_filter.mp hv).2
  have hy := (mem_filter.mp hw).2
  simp [opposite,hx] at hy

lemma proper_count (hm : 0 < m) : ((proper m).card:ℝ) = 2^m-2 := by
  have he := card_erase_add_one (inside hm)
  have ht : ((proper m).card:ℝ)+1 = ((rest m).card:ℝ) := by exact_mod_cast he
  rw [rest_card] at ht
  linarith

lemma paired_sum (hm : 0 < m) (f : (Fin m → Bool) → ℝ) {x y : ℝ}
    (hx : f (every m) < x)
    (hy : ∀ a ∈ proper m, f a + f (opposite a) ≤ y) :
    (∑ a ∈ rest m, f a) < x + (2^m-2)/2*y := by
  have he : (∑ a ∈ proper m, f (opposite a)) = ∑ a ∈ proper m, f a := by
    refine sum_bij (fun a _ => opposite a) (fun _ h => still_proper h) ?_ ?_ (fun _ _ => rfl)
    · intro a _ z _ ha
      simpa only [opposed] using congrArg opposite ha
    exact fun a ha => ⟨opposite a,still_proper ha,opposed a⟩
  have hz := sum_le_sum hy
  rw [sum_add_distrib,he,sum_const,nsmul_eq_mul,proper_count hm] at hz
  have ha := add_sum_erase (rest m) f (inside hm)
  rw [← ha]
  exact add_lt_add_of_lt_of_le hx (by change (∑ a ∈ proper m, f a) ≤ _; linarith)

lemma rows_fit (D : Fin m → Type*) [∀ i, Fintype (D i)] (ha : ∀ i, (r-1)*((∑ j, Fintype.card (D j)) - Fintype.card (D i)) ≤ b)
    (a : Fin m → Bool) (h : a ∈ proper m) :
    r*(used D a).card ≤ b+(used D a).card := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (mem_erase.mp h).1
  have hh : (used D a).card ≤ (∑ j, Fintype.card (D j)) - Fintype.card (D i) := by
    have hs := size_eq (b := 0) (D := D) a
    simp only [size,Nat.zero_add] at hs
    rw [← hs]
    have hm := add_sum_erase univ (fun j => Fintype.card (D j)) (mem_univ i)
    rw [← hm,Nat.add_sub_cancel_left]
    apply sum_le_sum_of_subset
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact hi (mem_filter.mp hj).2
  have hl := (Nat.mul_le_mul_left (r - 1) hh).trans (ha i)
  rw [Nat.sub_mul,one_mul] at hl
  exact Nat.sub_le_iff_le_add.mp hl

end SomeBounds.Decoupling.Complementary
end
