import SomeBounds.Decoupling.UniformTail.UEmpirical
import SomeBounds.Decoupling.UniformTail.UMain

/-!
# Turning a bound on fractions into a bound on probabilities
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {m b k N j : ℕ} {S H : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] {g : (Fin m → S) → ℝ}
    {h : H → (Fin m → S) → ℝ} {t q : ℝ}

def Controls (N m b k : ℕ) (q β : ℝ) : Prop :=
  ∃ L u v : ℝ, 0 < L ∧ 0 ≤ v ∧ u + v*q ≤ L*β ∧
    ∀ (w : (Fin m ↪ Fin N) → ℝ) (s : ℝ), 0 < s →
      L * upper b s (fun A => ordinary A w) ≤ u + v * largeAbs k s (fun A => ordinary A w)

theorem control (hg : Measurable g) (ht : 0 < t) (hb : b ≤ N) (hk : k ≤ N)
    {β : ℝ} (hp : Controls N m b k q β)
    (hq : (law (Fin k) ν).real (event g t k) ≤ q) :
    (law (Fin b) ν).real {x | t < sumOn b g x} ≤ β := by
  obtain ⟨L,u,v,hL,hv,he,hw⟩ := hp
  have hc : MeasurableSet {x : ℝ | t ≤ |x|} := measurableSet_le measurable_const continuous_abs.measurable
  obtain ⟨ib,eb⟩ := mean_law ν hg (show MeasurableSet (Set.Ici t) from measurableSet_Ici) hb
  obtain ⟨ik,ek⟩ := mean_law ν hg hc hk
  have hi := ik.const_mul v
  have hh := integral_mono (ib.const_mul L) ((integrable_const u).add hi)
    (fun x => hw (entries g x) t ht)
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,eb,integral_add (integrable_const _) hi,integral_const,probReal_univ,
    one_smul,integral_const_mul,ek] at hh
  refine le_trans (measureReal_mono (s₂ := sumOn b g ⁻¹' Set.Ici t)
    (fun x hx => (show t < sumOn b g x from hx).le)) ?_
  exact le_of_mul_le_mul_left (hh.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hq hv)).trans he)) hL

end SomeBounds.Decoupling.UniformTail
end
