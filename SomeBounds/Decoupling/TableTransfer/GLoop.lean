import SomeBounds.Vendor.SLT.GaussianLipConcen

/-!
# A local bound independent of the final resolution
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


/-- A crude dimension-dependent estimate is sufficient at the last scale. -/
def Terminal (S : ℝ → ℝ → Prop) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ s, 0 < s → s ≤ 1 → ∀ w, S s w → w ≤ s*b

def ratios (S : ℝ → ℝ → Prop) : Set ℝ :=
  insert 0 {v | ∃ s, 0 < s ∧ s ≤ 1 ∧ ∃ w, S s w ∧ v = w/s}

variable {S : ℝ → ℝ → Prop} {s w A : ℝ}

lemma ratio_bdd (ht : Terminal S) : BddAbove (ratios S) := by
  obtain ⟨b,hb,hh⟩ := ht
  refine ⟨b,?_⟩
  rintro x (rfl|⟨s,hs,hs',w,hw,rfl⟩)
  · exact hb
  rw [div_le_iff₀ hs,mul_comm]
  exact hh s hs hs' w hw

lemma ratio_le (ht : Terminal S) (hs : 0 < s) (hs' : s ≤ 1) (hw : S s w) :
    w ≤ s * sSup (ratios S) := by
  rw [mul_comm,← div_le_iff₀ hs]
  exact le_csSup (ratio_bdd ht) (Or.inr ⟨s,hs,hs',w,hw,rfl⟩)

theorem close_loop (ht : Terminal S) (ha : 0 ≤ A)
    (he : ∀ s, 0 < s → s ≤ 1 → ∀ w, S s w → ∀ b, (∀ u, S (s/2) u → u ≤ b) →
      w ≤ b + s*A)
    (hs : 0 < s) (hs' : s ≤ 1) (hw : S s w) : w ≤ s * (2*A) := by
  let R := sSup (ratios S)
  have hz : 0 ≤ R := le_csSup (ratio_bdd ht) (Set.mem_insert _ _)
  have hu : R ≤ R/2 + A := by
    refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
    rintro v (rfl|⟨a,hh,hh',y,hy,rfl⟩)
    · positivity
    rw [div_le_iff₀ hh]
    refine (he a hh hh' y hy (a/2 * R) (fun u hu =>
      ratio_le ht (by positivity) (by linarith) hu)).trans_eq ?_
    ring
  exact (ratio_le ht hs hs' hw).trans (mul_le_mul_of_nonneg_left
    (show R ≤ 2*A by linarith only [hu]) hs.le)

end SomeBounds.Decoupling.Contraction
end
