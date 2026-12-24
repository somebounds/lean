import SomeBounds.Decoupling.UniformTail.UResult

/-!
# Subtract only the actual frequency of exceptions at the upper size
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.WholeRange
open Rectangular StrictWindow Packing OutsideWindow UniformTail

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

theorem initial_fraction (w : (Fin m ↪ I) → ℝ) (hm : 1 ≤ m) (hb : m ≤ b) (hk : b ≤ k)
    (hn : 2*k ≤ Fintype.card I) (hx : Fintype.card I ≤ 32*b) {t : ℝ} (ht : 0 < t) :
    let f := fun A => ordinary A w
    upper b t f ≤ 1-c m + largeAbs k t f := by
  intro f
  have hj : b ≤ Fintype.card I := by omega
  by_cases he : c m ≤ largeAbs k t f
  · exact (freq_le hj (fun A => t ≤ f A)).trans (by linarith)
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
    (freq_nn _ _)


end SomeBounds.Decoupling.WholeRange
end
