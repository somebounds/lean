import SomeBounds.Decoupling.TableTransfer.GStart

/-!
# Sum the contributions from tensors with fewer input axes
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {R : ℕ → ℝ → ℝ → Prop} {k : ℕ} {C M L q s W U H : ℝ}

def Lower (R : ℕ → ℝ → ℝ → Prop) (k : ℕ) (M w : ℝ) :=
  w ≤ M ∨ (0 < M ∧ ∃ r, r < k ∧ R r M w)

def Earlier (R : ℕ → ℝ → ℝ → Prop) (k : ℕ) (C : ℝ) :=
  ∀ r, r < k → ∀ M w, 0 < M → R r M w → w ≤ C*M

lemma lower_mean (hc : 1 ≤ C) (hi : Earlier R k C) (hm : 0 ≤ M)
    {w : ℝ} (h : Lower R k M w) : w ≤ C*M := by
  rcases h with h | ⟨hp,r,hr,hh⟩
  · exact h.trans (le_mul_of_one_le_left hm hc)
  exact hi r hr M w hp hh

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}

lemma earlier_sum (hc : 1 ≤ C) (hi : Earlier R k C) (hm : 0 ≤ M)
    (e : Fin m → Ω → ℝ) (hn : (m:ℝ)*C ≤ L) (he : ∀ i, Integrable (e i) μ)
    (hp : ∀ i, Lower R k M (∫ z, e i z ∂μ)) :
    Integrable (fun z => ∑ i, e i z) μ ∧ (∫ z, ∑ i, e i z ∂μ) ≤ L*M := by
  refine ⟨integrable_finsetSum _ fun i _ => he i,?_⟩
  rw [integral_finsetSum _ (fun i _ => he i)]
  refine (sum_le_sum (fun i _ => lower_mean hc hi hm (hp i))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn hm

variable {X : Type*} [AddCommGroup X] {n : ℕ} {unit : X → Prop} {V : X → Point n} {a : X → ℝ}

def Mixed (R : ℕ → ℝ → ℝ → Prop) (k : ℕ) (C L : ℝ) (unit : X → Prop)
    (V : X → Point n) (a : X → ℝ) :=
  ∀ y, unit y → ∃ (m : ℕ) (e : Fin m → Point n → ℝ),
    (m:ℝ)*C ≤ L ∧ (∀ i, Integrable (e i) (stdGaussianE n)) ∧
    (∀ i, Lower R k (a y) (avg (e i))) ∧
    ∀ u, unit u → ∀ z, form (V (u+y)) z ≤ form (V u) z + ∑ i, e i z

theorem mixed_moves (hc : 1 ≤ C) (hi : Earlier R k C)
    (ha : ∀ y, 0 ≤ a y) (hm : Mixed R k C L unit V a) : Moves unit V a L := by
  intro y hy
  obtain ⟨m,e,hn,he,hp,hh⟩ := hm y hy
  obtain ⟨hint,hmean⟩ := earlier_sum hc hi (ha y) e hn he hp
  exact ⟨_,hint,hmean,hh⟩

end SomeBounds.Decoupling.Contraction
end
