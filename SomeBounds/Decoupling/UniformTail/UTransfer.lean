import SomeBounds.Decoupling.UniformTail.UNormal
import SomeBounds.Decoupling.UniformTail.USaved
import SomeBounds.Decoupling.UniformTail.UJensen

/-!
# Mean squares and fourth moments under thinning
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

lemma every_fourth {f : Finset I → ℝ} (hf : Consistent m f) (hn : k ≤ Fintype.card I)
    (j : ℕ) : (saved m k j)^4 * moment k 4 (scaled m f) ≤ moment j 4 f := by
  by_cases hl : j < m
  · have hz : saved m k j = 0 := by simp [saved,lowC hl]
    simpa [hz] using moment_nn (show Even 4 by decide) j f
  by_cases h : j ≤ k
  · rw [saved,ite_eq_left h,to_scale hf]
    exact mul_le_mul_of_nonneg_left (scaled_mono hf (Or.inr rfl) (by omega) h hn) (by positivity)
  simpa [saved,h] using moment_nn (show Even 4 by decide) j f

lemma mix_lower {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m) (hk : 2*m ≤ k)
    (hn : k ≤ Fintype.card I) (hx : Fintype.card I ≤ 32*k) :
    (C (Fintype.card I) m / 128^m / 2)^4 * moment k 4 (scaled m f) ≤
      mix (Fintype.card I) (fun j => moment j 4 f) := by
  have hh := mix_le (N := Fintype.card I) (fun i _ => every_fourth hf hn i)
  rw [mix_mul] at hh
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (moment_nn (by decide) _ _)) hh
  have hz := Cnonneg (Fintype.card I) m
  exact (pow_le_pow_left₀ (by positivity) (saved_mean hm hk hn hx) 4).trans (mix_fourth ..)

lemma mix_upper {f : Finset I → ℝ} (hf : Consistent m f) (hm : 1 ≤ m)
    (hk : m ≤ k) (hn : 2*k ≤ Fintype.card I) :
    mix (Fintype.card I) (fun j => moment j 2 f) ≤
      C (Fintype.card I) m^2 * moment k 2 (scaled m f) :=
  (mix_le (g := fun _ => _) (every_second hf hm hk hn)).trans_eq (mix_const ..)

end SomeBounds.Decoupling.UniformTail
end
