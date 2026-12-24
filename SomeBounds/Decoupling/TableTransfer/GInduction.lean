import SomeBounds.Decoupling.TableTransfer.GStep

/-!
# Strong induction on the number of uncontracted axes
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {R : ℕ → ℝ → ℝ → Prop} {k : ℕ} {C M L q s W U H : ℝ}

def Hierarchy (R : ℕ → ℝ → ℝ → Prop) (k : ℕ) (K : ℕ → ℝ) (q : ℝ) :=
  ∀ j, j < k → 1 ≤ K j ∧
    (∀ M w, 0 < M → R j M w → j ≤ 1 → w ≤ M) ∧
    (2 ≤ j → ∃ C L, 1 ≤ C ∧ 1 ≤ L ∧ (∀ i, i < j → K i ≤ C) ∧
      bound L ≤ K j ∧ ∀ M w, 0 < M → R j M w → Data R j C L q M w)

theorem induction_bound {K : ℕ → ℝ} (hq : 0 < q) (h : Hierarchy R k K q)
    (j : ℕ) (hj : j < k) : ∀ M w, 0 < M → R j M w → w ≤ K j * M := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro b w hb hw
    obtain ⟨hK,hbase,hstep⟩ := h j hj
    by_cases h1 : j ≤ 1
    · exact (hbase b w hb hw h1).trans (le_mul_of_one_le_left hb.le hK)
    obtain ⟨c,l,hc,hl,hi,hbnd,hd⟩ := hstep (by omega)
    have he : Earlier R j c := by
      intro i hij a v ha hv
      exact (ih i hij (lt_trans hij hj) a v ha hv).trans
        (mul_le_mul_of_nonneg_right (hi i hij) ha.le)
    exact (step_bound hl hc hq hb he (hd b w hb hw)).trans
      (mul_le_mul_of_nonneg_right hbnd hb.le)

/-- The lower orders can take their own constants. Only the top one is
uniform over all the tests of one fixed order of the statistic. -/
def Reduction (L q M target : ℝ) :=
  ∃ (k : ℕ) (R : ℕ → ℝ → ℝ → Prop) (K : ℕ → ℝ) (C : ℝ),
    1 ≤ C ∧ (∀ i, i < k → K i ≤ C) ∧ Hierarchy R k K q ∧ Data R k C L q M target

theorem profiles_of_reduction {target : ℝ} (hl : 1 ≤ L) (hq : 0 < q) (hm : 0 < M)
    (h : Reduction L q M target) : Profiles L q M target := by
  obtain ⟨j,P,K,c,hc,hi,hb,hd⟩ := h
  refine step_profiles hl hc hq hm ?_ hd
  intro i hij b w hp hw
  exact (induction_bound hq hb i hij b w hp hw).trans
    (mul_le_mul_of_nonneg_right (hi i hij) hp.le)

theorem of_reduction {target : ℝ} (hl : 1 ≤ L) (hq : 0 < q) (hm : 0 < M)
    (h : Reduction L q M target) : target ≤ bound L * M :=
  of_local hl hq hm (profiles_local hl hq hm (profiles_of_reduction hl hq hm h))

end SomeBounds.Decoupling.Contraction
end
