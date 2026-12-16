import Mathlib

open Finset

namespace LevyMaximal

private abbrev Signs (n : ℕ) := Fin n → Bool

private def increments {n : ℕ} (a : Fin n → ℝ) (b : Signs n) (i : Fin n) : ℝ :=
  if b i then -a i else a i

private def partialSum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, if i.val < k then x i else 0

/-- Largest prefix sum, including the empty prefix. -/
private noncomputable def upper : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, x => max 0 (x 0 + upper (fun i => x i.succ))

private theorem partialSum_le_upper {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    partialSum x k ≤ upper x := by
  induction n generalizing k with
  | zero => simp [partialSum, upper]
  | succ n ih =>
    cases k with
    | zero => simp [partialSum, upper]
    | succ k =>
      rw [partialSum, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.val_succ, Nat.succ_lt_succ_iff]
      exact (add_le_add_right (ih (fun i => x i.succ) k) _).trans (le_max_right _ _)

private theorem splitSigns {n : ℕ} (f : Signs (n + 1) → ℝ) :
    ∑ b, f b = ∑ b : Signs n, (f (Fin.cons true b) + f (Fin.cons false b)) := by
  let e : Bool × Signs n ≃ Signs (n+1) :=
    ⟨fun p => Fin.cons p.1 p.2, fun b => (b 0, fun i => b i.succ),
     by intro p; rcases p with ⟨v, b⟩; simp,
     by intro b; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp⟩
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  rfl

/-- Fix the tail signs and sum over both first signs. Taking the positive part
can only decrease a square, and the two cross terms cancel. -/
private theorem upperSquare {n : ℕ} (a : Fin n → ℝ) :
    ∑ b : Signs n, (upper (increments a b)) ^ 2 ≤
      ∑ b : Signs n, (∑ i, increments a b i) ^ 2 := by
  induction n with
  | zero => simp [upper]
  | succ n ih =>
    rw [splitSigns, splitSigns (fun b => (∑ i, increments a b i) ^ 2)]
    let t := fun i : Fin n => a i.succ
    let m := fun b : Signs n => upper (increments t b)
    let s := fun b : Signs n => ∑ i, increments t b i
    have clip (z : ℝ) : (max 0 z)^2 ≤ z^2 := by
      rcases le_total 0 z with h | h <;> simp [h, sq_nonneg]
    calc
      _ ≤ ∑ b : Signs n, (2 * (a 0)^2 + 2 * (m b)^2) := by
        apply sum_le_sum
        intro b _
        simp only [upper, increments, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true,
          ite_false, ite_true]
        change (max 0 (-a 0 + m b))^2 + (max 0 (a 0 + m b))^2 ≤ _
        nlinarith [clip (-a 0 + m b), clip (a 0 + m b)]
      _ ≤ ∑ b : Signs n, (2 * (a 0)^2 + 2 * (s b)^2) := by
        simp only [sum_add_distrib, ← mul_sum]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (ih t) (by norm_num)) _
      _ = _ := by
        apply sum_congr rfl
        intro b _
        simp only [Fin.sum_univ_succ, increments, Fin.cons_zero, Fin.cons_succ,
          Bool.false_eq_true, ite_false, ite_true]
        change _ = (-a 0 + s b)^2 + (a 0 + s b)^2
        ring

/-- For a real walk, bound each squared prefix by the sum of the squared
one-sided maxima of the walk and its negative. -/
theorem levyMaximalAll {n : ℕ} (a : Fin n → ℝ) :
    (∑ b : Fin n → Bool, ⨆ k : Fin (n+1),
      ‖∑ i, if i.val < k.val then (if b i then -a i else a i) else 0‖^2) ≤
      2 * ∑ b : Fin n → Bool, ‖∑ i, if b i then -a i else a i‖^2 := by
  let x := increments a
  have negInc (b : Signs n) (i : Fin n) : increments (-a) b i = -x b i := by
    cases h : b i <;> simp [x, increments, h]
  have negPartial (b : Signs n) (k : ℕ) :
      partialSum (increments (-a) b) k = -partialSum (x b) k := by
    simp only [partialSum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp [negInc]
  change (∑ b : Signs n, ⨆ k : Fin (n+1), ‖partialSum (x b) k.val‖^2) ≤
    2 * ∑ b : Signs n, ‖∑ i, x b i‖^2
  calc
    _ ≤ ∑ b : Signs n, ((upper (x b))^2 + (upper (increments (-a) b))^2) := by
      apply sum_le_sum
      intro b _
      apply ciSup_le
      intro k
      have hp := partialSum_le_upper (x b) k.val
      have hn := partialSum_le_upper (increments (-a) b) k.val
      rw [negPartial] at hn
      rw [Real.norm_eq_abs, sq_abs]
      rcases le_total 0 (partialSum (x b) k.val) with h | h
      · exact (pow_le_pow_left₀ h hp 2).trans (le_add_of_nonneg_right (sq_nonneg _))
      · have hsq := pow_le_pow_left₀ (neg_nonneg.mpr h) hn 2
        rw [neg_sq] at hsq
        exact hsq.trans (le_add_of_nonneg_left (sq_nonneg _))
    _ ≤ _ := by
      rw [sum_add_distrib]
      have h := add_le_add (upperSquare a) (upperSquare (-a))
      simp only [negInc, sum_neg_distrib, neg_sq] at h
      simpa only [x, Real.norm_eq_abs, sq_abs, two_mul] using h

/-- For Euclidean vectors, the maximum of a sum of coordinate squares is
bounded by the sum of their maxima. Apply the real inequality in each coordinate. -/
theorem levyMaximalVec {n : ℕ} {ι : Type*} [Fintype ι] (a : Fin n → EuclideanSpace ℝ ι) :
    (∑ b : Fin n → Bool, ⨆ k : Fin (n+1),
      ‖∑ i, if i.val < k.val then (if b i then -a i else a i) else 0‖^2) ≤
      2 * ∑ b : Fin n → Bool, ‖∑ i, if b i then -a i else a i‖^2 := by
  let x (b : Signs n) (i : Fin n) := if b i then -a i else a i
  let S (b : Signs n) (k : Fin (n+1)) := ∑ i, if i.val < k.val then x b i else 0
  let T (b : Signs n) := ∑ i, x b i
  have coord (j : ι) :
      (∑ b, ⨆ k, ‖S b k j‖^2) ≤ 2 * ∑ b, ‖T b j‖^2 := by
    let L : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ j
    change (∑ b, ⨆ k, ‖L (S b k)‖^2) ≤ 2 * ∑ b, ‖L (T b)‖^2
    simp only [S, T, x, map_sum, apply_ite L, map_zero, map_neg]
    exact levyMaximalAll (fun i => L (a i))
  calc
    _ ≤ ∑ b, ∑ j, ⨆ k, ‖S b k j‖^2 := by
      apply sum_le_sum
      intro b _
      apply ciSup_le
      intro k
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_le_sum fun j _ => le_ciSup (Set.finite_range (fun l => ‖S b l j‖^2)).bddAbove k
    _ = ∑ j, ∑ b, ⨆ k, ‖S b k j‖^2 := sum_comm
    _ ≤ ∑ j, 2 * ∑ b, ‖T b j‖^2 := sum_le_sum fun j _ => coord j
    _ = _ := by
      rw [← mul_sum, sum_comm]
      exact congrArg (2 * ·) (sum_congr rfl fun b _ => (EuclideanSpace.norm_sq_eq (T b)).symm)

end LevyMaximal
