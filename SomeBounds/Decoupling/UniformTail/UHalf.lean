import SomeBounds.Decoupling.UniformTail.UConstants
import SomeBounds.Decoupling.UniformTail.USize

/-!
# The initial sample is shorter than all the blocks together
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {m b k d r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {q u β : ℝ}

lemma simple_cost (hm : 1 ≤ m) (hb : m ≤ b) (hk : b ≤ k) {x : ℝ}
    (hx : rel b k ≤ x) : cost (16*k) m b k ≤ (x*(15/14))^m := by
  obtain ⟨hl,hu⟩ := rel_bounds hk
  refine (finite_correction hm hb hk ((hm.trans hb).trans hk)).trans ?_
  exact pow_le_pow_left₀ (mul_nonneg hl (by linarith))
    (mul_le_mul hx (by linarith) (by linarith) (hl.trans hx)) m

lemma third (hm : 2 ≤ m) (hb : m ≤ b) (hd : 2*b < d) :
    (cost (16*(b+d)) m b (b+d)+2*gap m)*2^m ≤ 1 := by
  have h : (2:ℝ)*b < d := by exact_mod_cast hd
  have hp : 0 < ((b+d:ℕ):ℝ) := by exact_mod_cast show 0 < b+d by omega
  have hr : rel b (b+d) ≤ 1/3 := by
    rw [rel,div_le_div_iff₀ hp (by norm_num),Nat.cast_add]
    linarith
  have hc := simple_cost (by omega) hb (Nat.le_add_right b d) hr
  have he := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2:ℝ)^m)
  rw [← mul_pow] at he
  have hq := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/3:ℝ)*(15/14)*2)
    (by norm_num) (by omega : 1 ≤ m)
  rw [pow_one] at hq
  linarith only [he,hq,(gap_small m).1]

lemma half (hm : 2 ≤ m) (hb : m ≤ b) (hd : b < d) :
    (cost (16*(b+d)) m b (b+d)+2*gap m)*2^m ≤ 2^m/4 + 1/2 := by
  have h : (b:ℝ) < d := by exact_mod_cast hd
  have hp : 0 < ((b+d:ℕ):ℝ) := by exact_mod_cast show 0 < b+d by omega
  have hr : rel b (b+d) ≤ 1/2 := by
    rw [rel,div_le_div_iff₀ hp (by norm_num),Nat.cast_add]
    linarith
  have hc := simple_cost (by omega) hb (Nat.le_add_right b d) hr
  rcases hm.eq_or_lt with rfl|hm
  · linarith only [hc,(gap_small 2).2.2]
  have hq := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)*(15/14))
    (by norm_num) (show 3 ≤ m by omega)
  have hu : cost (16*(b+d)) m b (b+d)+2*gap m ≤ 1/4 := by
    linarith only [hc,hq,(gap_small m).2.2]
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2:ℝ)^m)]

end SomeBounds.Decoupling.UniformTail
end
