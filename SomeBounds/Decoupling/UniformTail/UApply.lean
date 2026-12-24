import SomeBounds.Decoupling.UniformTail.UCertificate

/-!
# Both initial one-sided probabilities for the kernel class
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {m b k N j : ℕ} {S H : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] {g : (Fin m → S) → ℝ}
    {h : H → (Fin m → S) → ℝ} {t q : ℝ}

theorem both (hg : ∀ l, Measurable (h l)) (ht : 0 < t) (hb : b ≤ N) (hk : k ≤ N)
    {β : ℝ} (hp : Controls N m b k q β) (hq : prob ν h t k ≤ q) :
    Sides ν h b t β := by
  intro l
  have hh : event (h l) t k ⊆ hit h t k := by
    intro x hx
    simp only [event,hit,Set.mem_ofPred_eq] at hx ⊢
    apply le_iSup_of_le l
    rw [Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal hx
  have hi := (measureReal_mono (μ := law (Fin k) ν) hh).trans hq
  refine ⟨control ν (hg l) ht hb hk hp hi,?_⟩
  have he (j : ℕ) (x : Fin j → S) : sumOn j (fun y => -h l y) x = -sumOn j (h l) x := by
    simp [sumOn,entries]
  have h₁ : event (fun y => -h l y) t k = event (h l) t k := by
    ext x
    simp only [event,Set.mem_ofPred_eq,he,abs_neg]
  have h₂ : {x | sumOn b (h l) x < -t} = {x | t < sumOn b (fun y => -h l y) x} := by
    ext x
    simp only [Set.mem_ofPred_eq,he]
    constructor <;> intro <;> linarith
  rw [h₂]
  exact control (g := fun y => -h l y) ν (hg l).neg ht hb hk hp (by rw [h₁]; exact hi)

lemma strong_test {γ : ℝ} (hm : 1 ≤ m) (hb : m ≤ b) (hk : b ≤ k)
    (hn : 2*k ≤ N) (hx : N ≤ 32*k) (hγ : 0 < γ) (h : B m * q ≤ γ^2) :
    Controls N m b k q (cost N m b k + γ) := by
  refine ⟨2*γ,2*γ*cost N m b k + γ^2,B m,by positivity,(Bpos m).le,by linarith,?_⟩
  intro w s hs
  simpa only [Fintype.card_fin] using ratio_bound w hm hb hk
    (by simpa using hn) (by simpa using hx) hs hγ

lemma wide_test (hm : 1 ≤ m) (hb : m ≤ b) (hk : b ≤ k)
    (hn : 2*k ≤ N) (hx : N ≤ 32*b) (h : q ≤ (c m)^2/2) :
    Controls N m b k q (1-c m/2) := by
  have hp := c_pos m
  refine ⟨1,1-c m,1/c m,one_pos,by positivity,?_,?_⟩
  · rw [one_mul,one_div,inv_mul_eq_div]
    have hh : q / c m ≤ c m / 2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  intro w s hs
  rw [one_mul]
  exact wide w hm hb hk (by simpa using hn) (by simpa using hx) hs

end SomeBounds.Decoupling.UniformTail
end
