import SomeBounds.Decoupling.UniformTail.LLaw

/-!
# Averaging the count over a fresh sample
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {m b k N j : ℕ} {S H : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] {g : (Fin m → S) → ℝ}
    {h : H → (Fin m → S) → ℝ} {t q : ℝ}

def large (N j : ℕ) (g : (Fin m → S) → ℝ) (t : ℝ) (x : Fin N → S) :=
  ∑ A ∈ level (Fin N) j, flag A g t x

lemma large_law (hg : Measurable g) (N j : ℕ) (t : ℝ) :
    Integrable (large N j g t) (law (Fin N) ν) ∧
    (∫ x, large N j g t x ∂law (Fin N) ν) = N.choose j * (law (Fin j) ν).real (event g t j) := by
  have hi : ∀ A ∈ level (Fin N) j, Integrable (flag A g t) (law (Fin N) ν) :=
    fun _ ha => (flag_law ν hg ha).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold large
  rw [integral_finsetSum _ hi,sum_congr rfl (fun _ ha => (flag_law ν hg ha).2),
    sum_const,nsmul_eq_mul,level_size,Fintype.card_fin]

theorem averaged (hg : Measurable g) (hm : 1 ≤ m) (ht : 0 < t) (hb : m ≤ b)
    (hk : b ≤ k) (hn : k+m ≤ N) :
    N.choose b * (law (Fin b) ν).real (event g t b) ≤ ratio N m b k * N.choose k +
      N.choose b * (N.choose k * (law (Fin k) ν).real (event g t k)) := by
  obtain ⟨ib,eb⟩ := large_law ν hg N b t
  obtain ⟨ik,ek⟩ := large_law ν hg N k t
  have hu := ik.const_mul (N.choose b : ℝ)
  have h := integral_mono ib ((integrable_const (ratio N m b k * N.choose k)).add hu)
    (fun x => by
      have hc := count_bound (ordinary_consistent (entries g x)) hm hb hk
        (by simpa using hn) ht
      rw [Fintype.card_fin] at hc
      exact hc)
  simp only [Pi.add_apply] at h
  rw [eb,integral_add (integrable_const _) hu,integral_const,probReal_univ,one_smul] at h
  change _ ≤ _ + ∫ x, (N.choose b:ℝ) * large N k g t x ∂law (Fin N) ν at h
  rw [integral_const_mul,ek] at h
  exact h

end SomeBounds.Decoupling.OutsideWindow
end
