import SomeBounds.Decoupling.UniformTail.UConstants

/-!
# Choosing between the two initial probability bounds
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {m b k d r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {q u β : ℝ}

lemma regular (hm : 2 ≤ m) (hb : m ≤ b) (hk : b ≤ k) (hq : q ≤ eta m) :
    Controls (16*k) m b k q (cost (16*k) m b k + gap m) := by
  have hs : q ≤ (gap m)^2 / B m := hq.trans (min_le_left ..)
  exact strong_test (by omega) hb hk (by omega) (by omega) (gap_pos m)
    (by rw [mul_comm]; exact (le_div_iff₀ (Bpos m)).mp hs)

lemma longer (hm : 2 ≤ m) (hb : m ≤ b) (hd : d ≤ b) (hq : q ≤ eta m) :
    Controls (16*(b+d)) m b (b+d) q (1-c m/2) := by
  exact wide_test (by omega) hb (Nat.le_add_right ..) (by omega) (by omega)
    (hq.trans ((min_le_right ..).trans (min_le_left ..)))

lemma long_margin (m : ℕ) : (1-c m/2) + gap m ≤ 1-1/(cap m:ℝ) := by
  have hcap := cap_pos m
  have he : gap m ≤ 1/(cap m:ℝ) :=
    (le_div_iff₀ hcap).mpr ((gap_small m).2.1.trans (by norm_num))
  rw [cap_inverse] at he ⊢
  linarith

end SomeBounds.Decoupling.UniformTail
end
