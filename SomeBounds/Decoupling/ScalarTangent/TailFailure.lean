import SomeBounds.Decoupling.ScalarTangent.RareTail

/-!
# No uniform comparison of scalar tails
-/
noncomputable section
namespace SomeBounds.Decoupling.Rare

theorem failure (C K : ℝ) (hK : 0 < K) :
    ∃ (n : ℕ) (ε : ℝ), Valid ε ∧ K * tail ε n true 1 < tail ε n false C := by
  obtain ⟨n,hn⟩ := exists_nat_gt C
  let a : ℝ := 2 * n * K + 2
  have ha : 2 ≤ a := le_add_of_nonneg_left (by positivity)
  have hp : 0 < a := lt_of_lt_of_le (by norm_num) ha
  let ε : ℝ := 1 / a
  have h : Valid ε := by
    refine ⟨one_div_pos.mpr hp,?_⟩
    rw [show ε = 1/a by rfl,← mul_div_assoc,div_le_iff₀ hp]
    linarith
  have ht : K * (2 * n * ε) < 1 := by
    rw [show ε = 1/a by rfl,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ hp]
    unfold a
    linarith
  refine ⟨n,ε,h,?_⟩
  calc
    _ ≤ K * ((2 * n * ε) * mass ε n) :=
      mul_le_mul_of_nonneg_left (copied_tail h n) hK.le
    _ = K * (2 * n * ε) * mass ε n := (mul_assoc _ _ _).symm
    _ < mass ε n := (mul_lt_mul_of_pos_right ht (mass_bounds h n).1).trans_eq (one_mul _)
    _ ≤ tail ε n false C := original_tail h n hn

end SomeBounds.Decoupling.Rare
end
