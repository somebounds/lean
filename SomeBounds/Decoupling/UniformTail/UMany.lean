import SomeBounds.Decoupling.UniformTail.UConstants
import SomeBounds.Decoupling.UniformTail.USize

/-!
# How the margin changes with the number of copies
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {m b k d r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {q u β : ℝ}

lemma margin_sq {a : ℝ} (ha : 2 ≤ a) :
    (1-9/10/(a+1))^2 ≤ 1 - 51/50/a := by
  have hp : 0 < a := by linarith
  field_simp
  nlinarith only [mul_nonneg (show 0 ≤ a-2 by linarith) (show 0 ≤ 78*a+51 by linarith)]

lemma copy_cost (hm : 2 ≤ m) (hb : m ≤ b) (hr : 2 ≤ r) (hf : b < d*r) :
    cost (16*(b+d)) m b (b+d) ≤ 1 - 51/50/r := by
  let x := rel b (b+d)
  obtain ⟨hl,hu⟩ := rel_bounds (Nat.le_add_right b d)
  have h : (b:ℝ) < (d:ℝ)*r := by exact_mod_cast hf
  have hp : 0 < (↑(b+d:ℕ):ℝ) := by exact_mod_cast show 0 < b+d by omega
  have hx : x < (r:ℝ)/(r+1) := by
    rw [show x = (b:ℝ)/↑(b+d:ℕ) from rfl,div_lt_div_iff₀ hp (by positivity),Nat.cast_add]
    linarith
  have hv : 0 ≤ x * (1+(1-x)/14) := mul_nonneg hl (by change x ≤ 1 at hu; linarith)
  have hz : x * (1+(1-x)/14) ≤ 1-9/10/((r:ℝ)+1) := by
    have he : 1-1/((r:ℝ)+1) = r/((r:ℝ)+1) := by field_simp; ring
    rw [div_eq_mul_one_div (9/10:ℝ)]
    change x ≤ 1 at hu
    linarith only [hx,he,hu,sq_nonneg (1-x)]
  have hu' : x * (1+(1-x)/14) ≤ 1 :=
    hz.trans (sub_le_self _ (by positivity))
  have hn := finite_correction (by omega) hb (Nat.le_add_right b d) (by omega)
  exact hn.trans ((pow_le_pow_of_le_one hv hu' hm).trans
    ((pow_le_pow_left₀ hv hz 2).trans (margin_sq (by exact_mod_cast hr))))

lemma many (hm : 2 ≤ m) (hb : m ≤ b) (hr : 2 ≤ r) (hf : b < d*r) (hs : r ≤ cap m) :
    cost (16*(b+d)) m b (b+d)+2*gap m ≤ 1-1/r := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast show 0 < r by omega
  have he := (mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ cap m by exact_mod_cast hs)
    (gap_pos m).le).trans (gap_small m).2.1
  have hu : gap m ≤ (1/100:ℝ)/r := (le_div_iff₀ hp).mpr he
  have hh := copy_cost hm hb hr hf
  rw [div_eq_mul_one_div _ (r:ℝ)] at hh hu
  linarith only [hh,hu]

end SomeBounds.Decoupling.UniformTail
end
