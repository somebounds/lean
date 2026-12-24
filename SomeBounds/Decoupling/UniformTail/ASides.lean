import SomeBounds.Decoupling.UniformTail.ARight

/-!
# An upper bound for both initial tails using only the largest sample size
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.WholeRange
open Rectangular StrictWindow Packing OutsideWindow UniformTail

variable {m b k d r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {q u β : ℝ}

lemma c_small (hm : 2 ≤ m) : c m ≤ 1/8 := by
  have hp : (2:ℝ) ≤ B m := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ 64*m by omega)
    simpa [B] using h
  rw [c,div_le_iff₀ (by have := Bpos m; positivity)]
  linarith

theorem at_top (hm : 2 ≤ m) (hb : m ≤ b) (hk : b ≤ k) (hn : 0 ≤ q) (hq : q ≤ c m) :
    Controls (16*k) m b k q (1-c m+q) := by
  by_cases hs : k ≤ 2*b
  · refine ⟨1,1-c m,1,by norm_num,by norm_num,by linarith,?_⟩
    intro w s h
    rw [one_mul,one_mul]
    exact initial_fraction w (by omega) hb hk (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) h
  have hp : 0 < (k:ℝ) := by exact_mod_cast show 0 < k by omega
  have h₀ : rel b k ≤ 1/2 := by
    rw [rel,div_le_div_iff₀ hp (by norm_num)]
    have ht : 2*(b:ℝ) < k := by exact_mod_cast show 2*b < k by omega
    linarith
  have he := (simple_cost (by omega) hb hk h₀).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
  have h₁ : cost (16*k) m b k + 1/2 ≤ 1-c m+q := by
    linarith only [he,c_small hm,hn]
  have hh : B m*q ≤ (1/2:ℝ)^2 := by
    rw [c,le_div_iff₀ (by have := Bpos m; positivity)] at hq
    linarith
  obtain ⟨L,u,v,hL,hv,h₂,h₃⟩ := strong_test (by omega : 1 ≤ m) hb hk
    (by omega : 2*k ≤ 16*k) (by omega) (by norm_num : 0 < (1/2:ℝ)) hh
  exact ⟨L,u,v,hL,hv,h₂.trans (mul_le_mul_of_nonneg_left h₁ hL.le),h₃⟩

end SomeBounds.Decoupling.WholeRange
end
