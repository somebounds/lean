import SomeBounds.Decoupling.UniformTail.USlice

/-!
# Subtracting a constant on the chosen level
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.UniformTail
open Rectangular StrictWindow Packing OutsideWindow

variable {I : Type*} [Fintype I] [DecidableEq I] {j k b m N : ℕ}

omit [DecidableEq I] in
lemma constant_sum (a : ℝ) (A : Finset I) :
    ordinary A (fun _ : Fin m ↪ I => a) = (Fintype.card (Fin m ↪ Fin A.card):ℝ) * a := by
  have h := ordinary_extract A (fun _ : Fin m → Unit => a) (fun _ => ())
  simp only [sumOn,entries,sum_const,card_univ,nsmul_eq_mul] at h
  exact h

omit [DecidableEq I] in
lemma shift (w : (Fin m ↪ I) → ℝ) (hk : m ≤ k) (c : ℝ) :
    ∃ v : (Fin m ↪ I) → ℝ, ∀ A ∈ level I k, ordinary A v = ordinary A w - c := by
  let a := c / (Fintype.card (Fin m ↪ Fin k):ℝ)
  let u : Fin m ↪ Fin k := Fin.castLEEmb hk
  have hp : 0 < (Fintype.card (Fin m ↪ Fin k) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩
  refine ⟨fun i => w i - a,fun A ha => ?_⟩
  have h : ordinary A (fun i => w i - a) =
      ordinary A w - ordinary A (fun _ : Fin m ↪ I => a) := by
    simp only [ordinary,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  rw [h,constant_sum,on_level.mp ha]
  unfold a
  rw [mul_div_cancel₀ _ hp.ne']

theorem centered (w : (Fin m ↪ I) → ℝ) (hm : 1 ≤ m) (hk : m ≤ k)
    (hn : 2*k ≤ Fintype.card I) (hx : Fintype.card I ≤ 32*k) (c : ℝ) :
    moment k 4 (fun A => ordinary A w - c) ≤ B m * (moment k 2 (fun A => ordinary A w - c))^2 := by
  obtain ⟨v,hv⟩ := shift w hk c
  have he (p : ℕ) : moment k p (fun A => ordinary A w - c) = moment k p (fun A => ordinary A v) :=
    avg_congr fun A ha => by simp only [hv A ha]
  rw [he,he]
  exact slice_fourth v hm hk hn hx

end SomeBounds.Decoupling.UniformTail
end
