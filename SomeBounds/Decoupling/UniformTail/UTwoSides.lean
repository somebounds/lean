import SomeBounds.Decoupling.UniformTail.USign
import SomeBounds.Decoupling.UniformTail.UShift

/-!
# The two closed sides under a uniform choice of subset
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

omit [DecidableEq I] in
lemma freq_mono {P Q : Finset I → Prop} (h : ∀ A ∈ level I j, P A → Q A) :
    freq j P ≤ freq j Q := by
  refine avg_le fun A ha => ?_
  by_cases he : P A
  · simp [he,h A ha he]
  simp only [ite_eq_right he]
  split <;> norm_num

omit [DecidableEq I] in
lemma freq_neg (P : Finset I → Prop) (hj : j ≤ Fintype.card I) :
    freq j (fun A => ¬ P A) = 1 - freq j P := by
  unfold freq
  conv_rhs => lhs; rw [← avg_const hj 1]
  rw [← avg_sub]
  exact avg_congr fun A _ => by by_cases h : P A <;> simp [h]

theorem mean_sides (w : (Fin m ↪ I) → ℝ) (hm : 1 ≤ m) (hk : m ≤ k)
    (hn : 2*k ≤ Fintype.card I) (hx : Fintype.card I ≤ 32*k) :
    let f := fun A => ordinary A w
    c m ≤ freq k (fun A => avg k f ≤ f A) ∧ c m ≤ freq k (fun A => f A ≤ avg k f) := by
  intro f
  let g := fun A => f A - avg k f
  have hj : k ≤ Fintype.card I := by omega
  have he : avg k g = 0 := by unfold g; rw [avg_sub,avg_const hj,sub_self]
  have h : moment k 4 g ≤ B m * (moment k 2 g)^2 := centered w hm hk hn hx _
  have h' : moment k 4 (fun A => -g A) ≤ B m * (moment k 2 (fun A => -g A))^2 := by
    simpa only [moment,show ∀ a : ℝ, (-a)^4 = a^4 from fun a => by ring,neg_sq] using h
  constructor
  · exact (sign_cost h he.ge hj).trans (freq_mono fun _ _ h₀ => sub_nonneg.mp h₀)
  have hu := sign_cost h' (by rw [avg_neg,he,neg_zero]) hj
  exact hu.trans (freq_mono fun _ _ h₀ => sub_nonpos.mp (neg_nonneg.mp h₀))

end SomeBounds.Decoupling.UniformTail
end
