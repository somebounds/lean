import SomeBounds.Decoupling.UniformTail.UResult

/-!
# A uniform subset from one fair coin per label
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.Adjacent
open Rectangular StrictWindow Packing OutsideWindow UniformTail

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

open FiniteOrder

def chosen (x : I → Bool) := univ.filter fun i : I => x i = true

omit [DecidableEq I] in
lemma polynomial (w : (Fin m ↪ I) → ℝ) :
    OrderLE m (fun x : I → Bool => ordinary (chosen x) w) := by
  unfold ordinary
  refine OrderLE.sum _ _ fun e _ => OrderLE.term _ (univ.map e) (by simp) ?_
  intro x y h
  have he (j : Fin m) : x (e j) = y (e j) :=
    h _ (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
  simp only [chosen,mem_filter,he]

lemma one_choice (A : Finset I) :
    (∑ x : I → Bool, if chosen x = A then (1:ℝ) else 0) = 1 := by
  let z := fun i => decide (i ∈ A)
  have he (x : I → Bool) : chosen x = A ↔ x = z := by
    rw [Finset.ext_iff,funext_iff]
    apply forall_congr'
    intro i
    cases hx : x i <;> simp [chosen,z,hx]
  simp [he]

lemma subsets (g : Finset I → ℝ) :
    (∑ x : I → Bool, g (chosen x)) = ∑ A ∈ (univ : Finset I).powerset, g A := by
  rw [← sum_fiberwise_of_maps_to (g := chosen) (s := univ)
    (t := (univ : Finset I).powerset) (fun x _ => mem_powerset.mpr (subset_univ _))]
  refine sum_congr rfl fun A _ => ?_
  conv_rhs => rw [← one_mul (g A),← one_choice A, sum_mul]
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : chosen x = A <;> simp [h]

def coin (N i : ℕ) := C N i / 2^N
def draw (N : ℕ) (g : ℕ → ℝ) := ∑ i ∈ range (N+1), coin N i * g i

lemma coin_nn (N i : ℕ) : 0 ≤ coin N i := div_nonneg (Cnonneg _ _) (by positivity)

lemma coin_sum (N : ℕ) : (∑ i ∈ range (N+1), coin N i) = 1 := by
  have h := add_pow (1:ℝ) 1 N
  simp only [one_pow,one_mul,show (1:ℝ)+1=2 by norm_num] at h
  unfold coin C
  rw [← Finset.sum_div,← h,div_self (by positivity : (2:ℝ)^N ≠ 0)]

theorem fair_law (g : Finset I → ℝ) :
    (𝔼 x : I → Bool, g (chosen x)) = draw (Fintype.card I) (fun i => avg i g) := by
  rw [expect_eq_sum_div_card,subsets,card_univ,Fintype.card_fun,
    Fintype.card_bool,sum_powerset,card_univ,Finset.sum_div,draw,Nat.cast_pow,Nat.cast_ofNat]
  refine sum_congr rfl fun i hi => ?_
  have hp := Cpos (Nat.le_of_lt_succ (mem_range.mp hi))
  change (∑ A ∈ level I i, g A) / _ = _
  rw [coin,avg]
  field_simp

theorem cube_bound (w : (Fin m ↪ I) → ℝ) :
    draw (Fintype.card I) (fun i => moment i 4 (fun A => ordinary A w)) ≤
      (3^m * draw (Fintype.card I) (fun i => moment i 2 (fun A => ordinary A w)))^2 := by
  have he := fourth_general _ (polynomial w)
  rw [fair_law (fun A : Finset I => (ordinary A w)^4),
    fair_law (fun A : Finset I => (ordinary A w)^2)] at he
  exact he

end SomeBounds.Decoupling.Adjacent
end
