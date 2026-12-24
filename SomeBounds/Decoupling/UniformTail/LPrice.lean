import SomeBounds.Decoupling.UniformTail.LSlack
import SomeBounds.Decoupling.UniformTail.PExtra

/-!
# A finite positive cutoff for the ordinary tails
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.OutsideWindow
open Rectangular StrictWindow Packing

variable {K c M q u : ℝ} {r : ℕ}

def passes (K : ℝ) (r : ℕ) (β q : ℝ) : Prop :=
  β < 1 ∧ ∃ u, (K-1)*q ≤ (1-β)*u ∧ u ≤ 1 ∧ β*K + (K-1)*price K r u ≤ K

def allowance (K : ℝ) (r : ℕ) (c : ℝ) :=
  min 1 ((ceiling K r - c)/2 / ((K-1)*r))

def cutoff (K : ℝ) (r : ℕ) (M c : ℝ) :=
  min ((ceiling K r - c)/2 / M) ((1 - (ceiling K r + c)/2) * allowance K r c / (K-1))

lemma below_one (hK : 0 < K-1) (hr : 1 ≤ r) : ceiling K r < 1 := by
  have hk : 0 < K := by linarith
  exact sub_lt_self _ (by positivity)

lemma allowance_pos (hK : 0 < K-1) (hr : 1 ≤ r) (hc : c < ceiling K r) :
    0 < allowance K r c := by
  have h := sub_pos.mpr hc
  unfold allowance
  positivity

lemma cutoff_pos (hK : 0 < K-1) (hr : 1 ≤ r) (hM : 0 < M) (hc : c < ceiling K r) :
    0 < cutoff K r M c := by
  have h := sub_pos.mpr hc
  have h' : 0 < 1-(ceiling K r+c)/2 := by linarith [below_one hK hr]
  have h'' := allowance_pos hK hr hc
  unfold cutoff
  positivity

lemma test_price {β : ℝ} (hK : 0 < K-1) (hr : 1 ≤ r) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (he : β+(K-1)*r*u ≤ ceiling K r) :
    β*K+(K-1)*price K r u ≤ K := by
  have hp : 0 < K := by linarith
  rw [ceiling,le_sub_iff_add_le] at he
  have h := mul_le_mul_of_nonneg_right he hp.le
  rw [add_mul _ (_ / _) K,div_mul_cancel₀ _ hp.ne',one_mul] at h
  rw [price]
  linarith only [h,mul_le_mul_of_nonneg_left (repeat_le r hr hu hu') (mul_pos hK hp).le]

end SomeBounds.Decoupling.OutsideWindow
end
