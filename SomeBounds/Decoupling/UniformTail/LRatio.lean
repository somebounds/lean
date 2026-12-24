import SomeBounds.Decoupling.UniformTail.LEnergy

/-!
# Iterating the comparison from the lower endpoint to the top
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

def ratio (N m b k : ℕ) : ℝ :=
  ∏ j ∈ Ico b k, ((j:ℝ)+1-m)/((N:ℝ)-j-m)

lemma ratio_nonneg (hb : m ≤ b) (hn : k+m ≤ N) : 0 ≤ ratio N m b k := by
  refine prod_nonneg fun j hj => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have h₁ : (m:ℝ) ≤ j := by exact_mod_cast hb.trans hl
  have h₂ : (j:ℝ)+m ≤ N := by exact_mod_cast show j+m ≤ N by omega
  exact div_nonneg (by linarith) (by linarith)

theorem compare_energy {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m)
    (hb : m ≤ b) (hk : b ≤ k) (hn : k+m ≤ Fintype.card I) :
    energy b f ≤ ratio (Fintype.card I) m b k * energy k f := by
  induction k, hk using Nat.le_induction with
  | base => simp [ratio]
  | succ k hk ih =>
    have hn' : k+m ≤ Fintype.card I := by omega
    have hp : 0 < (Fintype.card I:ℝ)-k-m := by
      have h : (k:ℝ)+m < Fintype.card I := by exact_mod_cast show k+m < Fintype.card I by omega
      linarith
    apply (ih hn').trans
    rw [ratio,ratio,prod_Ico_succ_top hk,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (ratio_nonneg hb hn')
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm (energy k f)]
    exact energy_step hf hm (hb.trans hk) hn'

end SomeBounds.Decoupling.OutsideWindow
end
