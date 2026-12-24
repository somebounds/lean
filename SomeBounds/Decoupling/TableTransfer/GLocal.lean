import SomeBounds.Decoupling.TableTransfer.GBranch
import SomeBounds.Decoupling.TableTransfer.GLoop

/-!
# Pay the translated parts at scale s and pass to scale s/2
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


variable {L q U s w : ℝ} {S : ℝ → ℝ → Prop}

/-- At scale s the process has diameter s² U/q. The logarithm of the
number of children is at most (2 L q/s)². -/
def Refine (S : ℝ → ℝ → Prop) (L q U : ℝ) : Prop :=
  ∀ s, 0 < s → s ≤ 1 → ∀ w, S s w →
    Split w (s^2*U/q) (2*L*q/s) (L*s*U) (S (s/2))

theorem local_estimate (hl : 0 < L) (hq : 0 < q) (hu : 0 < U)
    (ht : Terminal S) (hr : Refine S L q U)
    (hs : 0 < s) (hs' : s ≤ 1) (hw : S s w) :
    w ≤ 10*L*s*U := by
  have step (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (v : ℝ) (hv : S a v)
      (b : ℝ) (hb : ∀ u, S (a/2) u → u ≤ b) : v ≤ b + a*(5*L*U) := by
    refine (split_bound (hr a ha ha' v hv) (by positivity) (by positivity) hb).trans_eq ?_
    field_simp
    ring
  exact (close_loop ht (by positivity : 0 ≤ 5*L*U) step hs hs' hw).trans_eq (by ring)

end SomeBounds.Decoupling.Contraction
end
