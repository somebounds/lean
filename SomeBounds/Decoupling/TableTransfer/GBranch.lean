import SomeBounds.Decoupling.TableTransfer.GMaximum

/-!
# One refinement of a Gaussian supremum after subtracting a common linear form
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


/-- A Gaussian supremum of mean w is covered by at most exp(r²) Lipschitz
pieces. Each piece has mean at most the mean of a permitted child plus z. -/
def Split (w d r z : ℝ) (child : ℝ → Prop) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ k : ℕ, (k:ℝ) ≤ Real.exp (r^2) ∧
    ∃ (f : Point n → ℝ) (g : Fin k → Point n → ℝ),
      Integrable f (stdGaussianE n) ∧ avg f = w ∧
      (∀ x, ∃ i, f x ≤ g i x) ∧ (∀ i, LipschitzWith d.toNNReal (g i)) ∧
      ∀ i, ∃ u : ℝ, child u ∧ avg (g i) ≤ u + z

variable {w d r z b : ℝ} {child : ℝ → Prop}

theorem split_bound (hs : Split w d r z child) (hd : 0 < d) (hr : 0 < r)
    (hc : ∀ u, child u → u ≤ b) : w ≤ b + z + 2*r*d := by
  obtain ⟨n,hn,k,hk,f,g,hi,rfl,he,hg,hm⟩ := hs
  refine cover_mean g hn hd hr hk hg (fun i => ?_) hi he
  obtain ⟨u,hu,hc'⟩ := hm i
  exact hc'.trans (add_le_add (hc u hu) le_rfl)

end SomeBounds.Decoupling.Contraction
end
