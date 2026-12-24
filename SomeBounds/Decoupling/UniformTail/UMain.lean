import SomeBounds.Decoupling.UniformTail.UTrim
import SomeBounds.Decoupling.UniformTail.UWide

/-!
# A deterministic bound for the fraction of bad initial subsets
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

omit [DecidableEq I] in
lemma upper_sq (j : ℕ) {t : ℝ} (ht : 0 < t) (f : Finset I → ℝ) :
    upper j t f * t^2 ≤ moment j 2 f := by
  rw [upper,freq,mul_comm,← avg_mul]
  refine avg_le fun A _ => ?_
  split
  · rename_i h
    rw [mul_one]
    exact pow_le_pow_left₀ ht.le h _
  rw [mul_zero]
  exact sq_nonneg _

theorem ratio_bound (w : (Fin m ↪ I) → ℝ) (hm : 1 ≤ m) (hb : m ≤ b) (hk : b ≤ k)
    (hn : 2*k ≤ Fintype.card I) (hx : Fintype.card I ≤ 32*k) {t γ : ℝ} (ht : 0 < t) (hγ : 0 < γ) :
    let f := fun A => ordinary A w
    2*γ * upper b t f ≤ (2*γ*cost (Fintype.card I) m b k + γ^2) + B m * largeAbs k t f := by
  intro f
  have hj : k+m ≤ Fintype.card I := by omega
  refine fraction (freq_le (by omega : b ≤ Fintype.card I) _)
    (cost_nn hb hk hj) (moment_nn (by decide : Even 2) _ _) (Bpos m).le
    (freq_nn ..) ht hγ ((upper_sq b ht f).trans (avg_bound (ordinary_consistent w) hm hb hk hj))
    (trim f t (by omega)) ?_
  have h := freq_CS k (fun A => t ≤ |f A|) (fun A => f A ^ 2)
  have he : moment k 2 (fun A => f A^2) = moment k 4 f := by
    simp only [moment,← pow_mul,show 2*2 = 4 from rfl]
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (slice_fourth w hm (hb.trans hk) hn hx)
    (freq_nn _ _))

end SomeBounds.Decoupling.UniformTail
end
