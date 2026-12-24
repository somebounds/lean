import SomeBounds.Decoupling.UniformTail.LPrice

/-!
# When the finite test succeeds
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {K c M q u : ℝ} {r : ℕ}

theorem small_passes (hK : 0 < K-1) (hr : 1 ≤ r) (hM : 0 < M) (hc : c < ceiling K r)
    (hq : q ≤ cutoff K r M c) : passes K r (c+M*q) q := by
  have hm := (le_div_iff₀ hM).mp (le_trans hq (min_le_left _ _))
  have hb : c+M*q ≤ (ceiling K r+c)/2 := by linarith
  have hu := allowance_pos hK hr hc
  have hu' : allowance K r c ≤ 1 := min_le_left _ _
  refine ⟨by linarith [below_one hK hr],allowance K r c,?_,hu',test_price hK hr hu.le hu' ?_⟩
  · rw [mul_comm (K-1)]
    exact ((le_div_iff₀ hK).mp (le_trans hq (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hb 1) hu.le)
  have ha := (le_div_iff₀ (show 0 < (K-1)*r by positivity)).mp
    (show allowance K r c ≤ (ceiling K r - c)/2 / ((K-1)*r) from min_le_right _ _)
  linarith only [hb,ha]

theorem threshold {m b d : ℕ} (hm : 2 ≤ m) (hb : m ≤ b) (hd : 1 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N, b+d+m ≤ N ∧
      ∀ q : ℝ, q ≤ ε → passes (2^m) (b/d+1)
        (cost N m b (b+d) + N.choose (b+d)*q) q := by
  obtain ⟨N,hn,hc⟩ := auxiliary (slack hm hb hd)
  have hr : 1 ≤ b/d+1 := Nat.succ_pos _
  have hp := rest_pos (show 0 < m by omega)
  have hM : 0 < (N.choose (b+d):ℝ) := by exact_mod_cast Nat.choose_pos (show b+d ≤ N by omega)
  exact ⟨_,cutoff_pos hp hr hM hc,N,hn,fun _ hq => small_passes hp hr hM hc hq⟩

end SomeBounds.Decoupling.OutsideWindow
end
