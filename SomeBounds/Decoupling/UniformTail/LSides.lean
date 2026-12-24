import SomeBounds.Decoupling.UniformTail.LAverage
import SomeBounds.Decoupling.UniformTail.LNormal

/-!
# Bounding both initial one-sided probabilities by the upper tail
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {m b k N j : ℕ} {S H : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] {g : (Fin m → S) → ℝ}
    {h : H → (Fin m → S) → ℝ} {t q : ℝ}

def budget (N m b k : ℕ) (q : ℝ) : ℝ := cost N m b k + N.choose k * q

theorem individual (hg : Measurable g) (hm : 1 ≤ m) (ht : 0 < t) (hb : m ≤ b)
    (hk : b ≤ k) (hn : k+m ≤ N) (hu : (law (Fin k) ν).real (event g t k) ≤ q) :
    (law (Fin b) ν).real (event g t b) ≤ budget N m b k q := by
  have h := averaged ν hg hm ht hb hk hn
  rw [normalize hk hn,mul_comm (cost N m b k),← mul_add] at h
  have hp : 0 < (N.choose b:ℝ) := by exact_mod_cast Nat.choose_pos (show b ≤ N by omega)
  exact (le_of_mul_le_mul_left h hp).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by positivity)))

theorem initial (hg : ∀ l, Measurable (h l)) (hm : 1 ≤ m) (ht : 0 < t) (hb : m ≤ b)
    (hk : b ≤ k) (hn : k+m ≤ N) (hu : prob ν h t k ≤ q) :
    Sides ν h b t (budget N m b k q) := by
  intro l
  have hh : event (h l) t k ⊆ hit h t k := by
    intro x hx
    simp only [event,hit,Set.mem_ofPred_eq] at hx ⊢
    apply le_iSup_of_le l
    rw [Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal hx
  have hh' := individual ν (hg l) hm ht hb hk hn ((measureReal_mono hh).trans hu)
  constructor
  · apply le_trans _ hh'
    refine measureReal_mono ?_
    intro x hx
    change t < sumOn b (h l) x at hx
    change t ≤ |sumOn b (h l) x|
    exact hx.le.trans (le_abs_self _)
  apply le_trans _ hh'
  refine measureReal_mono ?_
  intro x hx
  change sumOn b (h l) x < -t at hx
  change t ≤ |sumOn b (h l) x|
  exact (show t ≤ -sumOn b (h l) x by linarith).trans (neg_le_abs _)

end SomeBounds.Decoupling.OutsideWindow
end
