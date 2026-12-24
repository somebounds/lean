import SomeBounds.Decoupling.TableTransfer.GTwo
import SomeBounds.Decoupling.TableTransfer.GScale

/-!
# A sufficient local approximation condition for Gaussian contractions
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


/-- W ranges over possible choices of Gaussian axis. The initial process
can lose a factor L through restricting to a half ball. At a finer scale
the remaining mean may be bounded by any terminal constant. -/
def Local (L q M target : ℝ) : Prop :=
  ∃ (W : ℝ) (S : ℝ → ℝ → Prop), 0 ≤ W ∧ target ≤ W ∧ Terminal S ∧
    (∀ s, 0 < s → s ≤ 1 → ∀ w, S s w →
      TwoCovers w (s^2*(M+W)/q) (2*L*q/s) (L*s*(M+W)) (S (s/2))) ∧
    ∃ w, W ≤ L*w ∧ TwoCovers w (M/q) (L*q/first L) (L*M) (S (first L))

variable {L q M target : ℝ}

theorem of_local (hl : 1 ≤ L) (hq : 0 < q) (hm : 0 < M) (h : Local L q M target) :
    target ≤ bound L * M := by
  obtain ⟨W,S,hw,ht,hc,hr,w,hs,hf⟩ := h
  refine ht.trans (absorb (S := S) hl hq hm hw hc ?_ ⟨w,hs,make_split (div_pos hm hq) hf⟩)
  intro s hh hh' v hv
  exact make_split (by positivity) (hr s hh hh' v hv)

theorem of_larger (hl : 1 ≤ L) (hq : 0 < q) (hm : 0 ≤ M)
    (h : ∀ b, M < b → Local L q b target) : target ≤ bound L * M := by
  have hb := zero_lt_one.trans_le (bound_ge hl)
  by_contra! hf
  obtain ⟨b,hb',hb''⟩ := exists_between ((lt_div_iff₀' hb).mpr hf)
  exact ((lt_div_iff₀' hb).mp hb'').not_ge (of_local hl hq (hm.trans_lt hb') (h b hb'))

end SomeBounds.Decoupling.Contraction
end
