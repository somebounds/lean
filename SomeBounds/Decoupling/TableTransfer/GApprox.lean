import SomeBounds.Decoupling.TableTransfer.GModel

/-!
# A finite list of representatives for a bounded set of coefficient vectors
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


lemma representatives {T : Type*} [Nonempty T] {n : ℕ} {d ε : ℝ} (V : T → Point n)
    (hd : ∀ t u, dist (V t) (V u) ≤ d) (he : 0 < ε) :
    ∃ (m : ℕ) (r : Fin m → T), 0 < m ∧ ∀ t, ∃ i, dist (V t) (V (r i)) < ε := by
  have hb : Bornology.IsBounded (Set.range V) := by
    refine Metric.isBounded_iff.mpr ⟨d,?_⟩
    rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩
    exact hd t u
  have ht : TotallyBounded (Set.range V) :=
    hb.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨s,hs,hf,hc⟩ := Metric.finite_approx_of_totallyBounded ht ε he
  let e := hf.toFinset.equivFin.symm
  choose r hr using fun v : ↥hf.toFinset => hs (hf.mem_toFinset.mp v.property)
  have h (t : T) : ∃ i, dist (V t) (V (r (e i))) < ε := by
    obtain ⟨y,hy,hty⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_range_self t))
    let j : ↥hf.toFinset := ⟨y,hf.mem_toFinset.mpr hy⟩
    refine ⟨e.symm j,?_⟩
    rw [Equiv.apply_symm_apply,hr]
    exact Metric.mem_ball.mp hty
  obtain ⟨i,_⟩ := h (Classical.arbitrary T)
  exact ⟨_,fun j => r (e j),Nat.zero_lt_of_lt i.isLt,h⟩

end SomeBounds.Decoupling.Contraction
end
