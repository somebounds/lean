import SomeBounds.Decoupling.UniformTail.URatio

/-!
# Bounding the finite correction uniformly in the sample sizes
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {j k b m N : ℕ}

lemma choose_ratio {u v : ℕ} {a : ℝ} (ha : 0 ≤ a) (hm : m ≤ u) (hv : u ≤ v)
    (h : ∀ i < m, (v:ℝ)-i ≤ a*((u:ℝ)-i)) :
    C v m ≤ a^m*C u m := by
  induction m with
  | zero => simp [C]
  | succ m ih =>
    have hh := ih (by omega) (fun i hi => h i (by omega))
    have hp : (m:ℝ) ≤ v := by exact_mod_cast show m ≤ v by omega
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)+1)
    rw [Cstep (show m ≤ v by omega),mul_assoc,Cstep (show m ≤ u by omega),pow_succ]
    have hu := mul_le_mul hh (h m (by omega)) (sub_nonneg.mpr hp)
      (mul_nonneg (pow_nonneg ha _) (Cnonneg ..))
    exact hu.trans_eq (by ring)

def rel (b k : ℕ) : ℝ := (b:ℝ)/k

lemma rel_bounds (hk : b ≤ k) : 0 ≤ rel b k ∧ rel b k ≤ 1 := by
  constructor
  · unfold rel; positivity
  exact div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)

theorem finite_correction (hm' : 1 ≤ m) (hm : m ≤ b) (hb : b ≤ k) (hk : 1 ≤ k) :
    cost (16*k) m b k ≤ (rel b k * (1+(1-rel b k)/14))^m := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨hl,hu⟩ := rel_bounds hb
  have ha : 0 ≤ 1+(1-rel b k)/14 := by linarith
  have he (i : ℕ) (hi : i < m) :
      (↑(16*k-b:ℕ):ℝ)-i ≤ (1+(1-rel b k)/14)*((↑(16*k-k:ℕ):ℝ)-i) := by
    have hj : (i:ℝ) ≤ k := by exact_mod_cast show i ≤ k by omega
    rw [Nat.cast_sub (show b ≤ 16*k by omega),Nat.cast_sub (show k ≤ 16*k by omega)]
    push_cast
    have hx : rel b k * k = b := div_mul_cancel₀ _ hp.ne'
    linarith only [hx,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hj)]
  have h' := choose_ratio ha (show m ≤ 16*k-k by omega) (by omega) he
  rw [correction hb (by omega),mul_pow]
  exact mul_le_mul (limit_bound hm' hm hb)
    ((div_le_iff₀ (Cpos (show m ≤ 16*k-k by omega))).mpr h')
    (div_nonneg (Cnonneg ..) (Cnonneg ..)) (pow_nonneg hl _)

end SomeBounds.Decoupling.UniformTail
end
