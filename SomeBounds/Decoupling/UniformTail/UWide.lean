import SomeBounds.Decoupling.UniformTail.UMean
import SomeBounds.Decoupling.UniformTail.UTwoSides

/-!
# When the initial size is at least half the upper size
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

def upper (j : ℕ) (t : ℝ) (f : Finset I → ℝ) := freq j fun A => t ≤ f A
def largeAbs (j : ℕ) (t : ℝ) (f : Finset I → ℝ) := freq j fun A => t ≤ |f A|

theorem wide (w : (Fin m ↪ I) → ℝ) (hm : 1 ≤ m) (hb : m ≤ b) (hk : b ≤ k)
    (hn : 2*k ≤ Fintype.card I) (hx : Fintype.card I ≤ 32*b) {t : ℝ} (ht : 0 < t) :
    let f := fun A => ordinary A w
    upper b t f ≤ 1-c m + (1/c m) * largeAbs k t f := by
  intro f
  have hj : b ≤ Fintype.card I := by omega
  have hu := c_pos m
  by_cases he : c m ≤ largeAbs k t f
  · have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 1/c m by positivity)
    rw [one_div,inv_mul_cancel₀ hu.ne'] at h
    refine (freq_le hj (fun A => t ≤ f A)).trans ?_
    rw [one_div]
    linarith [c_le m]
  have h₁ : avg k f < t := by
    by_contra! h'
    apply he
    exact (mean_sides w hm (hb.trans hk) hn (by omega)).1.trans
      (freq_mono fun A _ ha => (h'.trans ha).trans (le_abs_self _))
  have h₂ := mean_small (ordinary_consistent w) hb hk (by omega) ht h₁
  have hz : c m ≤ freq b (fun A => ¬ t ≤ f A) :=
    (mean_sides w hm hb (by omega) hx).2.trans
      (freq_mono fun A _ ha => (ha.trans_lt h₂).not_ge)
  rw [freq_neg _ hj] at hz
  exact le_add_of_le_of_nonneg (by unfold upper; linarith)
    (mul_nonneg (by positivity) (freq_nn _ _))

end SomeBounds.Decoupling.UniformTail
end
