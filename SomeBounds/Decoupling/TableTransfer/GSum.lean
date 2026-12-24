import SomeBounds.Decoupling.TableTransfer.GTerms

/-!
# The second perturbation bound from deterministic coefficient bounds
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


variable {I : Type*} [Fintype I] {s H q U : ℝ} {m : ℕ}

def expansion (q U s H : ℝ) (f : (I → ℝ) → ℝ) :=
  ∃ (m : ℕ) (B : Fin m → Part I), 8*(m:ℝ) ≤ H ∧ (∀ i, Price (B i) q U s) ∧
    ∀ z, f z ≤ ∑ i, value (B i) s H q z

theorem second_mean (hs : 0 < s) (hs' : s ≤ 1) (hH : 1 ≤ H)
    (hq : 0 < q) (hu : 0 < U) {f : (I → ℝ) → ℝ} (he : expansion q U s H f) :
    ∃ g : (I → ℝ) → ℝ, Measurable g ∧ Integrable g (cloud I) ∧
      (∀ z, 0 ≤ g z) ∧ (∀ z, g (-z) = g z) ∧
      (∫ z, g z ∂cloud I) ≤ s^2*U/(8*q) ∧ ∀ z, f z ≤ g z := by
  obtain ⟨k,B,hk,hb,hh⟩ := he
  refine ⟨fun z => ∑ i, value (B i) s H q z,?_,integrable_finsetSum _ (fun i _ => value_int _),
    fun z => sum_nonneg (fun i _ => value_nn _ hs hH hq z),?_,?_,hh⟩
  · exact Finset.measurable_fun_sum _ fun i _ => value_meas _
  · intro z
    exact sum_congr rfl fun i _ => value_even _ _
  rw [integral_finsetSum _ (fun i _ => value_int _)]
  refine (sum_le_sum (fun i _ => value_mean (B i) hs hs' hH hq hu (hb i))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ H/8 by linarith only [hk])
    (by positivity : 0 ≤ s^2*U/(H*q))).trans_eq ?_
  have h : 0 < H := zero_lt_one.trans_le hH
  field_simp

end SomeBounds.Decoupling.Contraction
end
