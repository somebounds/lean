import SomeBounds.Decoupling.TableTransfer.TCloud
import SomeBounds.Decoupling.TableTransfer.TExpansion
import SomeBounds.Decoupling.TableTransfer.TWidth

/-!
# The matrix case including repeated indices on either axis
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {T I : Type*} [Fintype T] {n : ℕ}
    (c : I → T → Fin n) (w : T → ℝ) (S : Finset I)

def width (g : I) (q : ℝ) := q^S.card * avg (fun z => op c (cut c w g z) S)

lemma width_nn (g : I) {q : ℝ} (hq : 0 < q) :
    0 ≤ width c w S g q :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => op_pos _ _ _)

lemma swap_pair (i g : I) (x y : Inputs I n) :
    evalAt c (cut c w g (y g)) {i} x = form (co c w {g} i y) (x i) := by
  rw [pairing]
  simp only [evalAt,cut,kernel,prod_singleton]
  exact sum_congr rfl fun _ _ => by ring

lemma matrix_mean {b : ℕ} (e : I × Fin n ≃ Fin b) {i g h : I}
    (hgi : g ≠ i) (hk : sameKey c i {g} h) :
    avg (fun z => op c (cut c w g z) {i}) ≤ op c w {h} := by
  let B := part c w {g} e i
  have hi := slice_int c w {i} (show g ∉ ({i} : Finset I) by simpa using hgi)
  rw [← block_avg e g hi]
  refine le_trans ?_ ((length_mean B.picks B.coeff B.inj).trans ?_)
  · refine integral_mono (block_int e g hi) (length_int _ _) fun z => ?_
    rw [show B = part c w {g} e i from rfl,length_part]
    refine op_le c _ _ fun x hx => ?_
    rw [swap_pair c w i g x (block e z)]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hx i))
  have hle := co_le c w ∅ (show h ∉ (∅ : Finset I) by simp) unit_zero
  rw [norm_co] at hle
  rw [show B = part c w {g} e i from rfl,frob_part c w {g} e i hk]
  have hh : weight c w ∅ 0 = w := by ext; simp [weight,kernel]
  rw [hh] at hle
  exact hle

theorem matrix [Fintype I] {i g h : I} {q : ℝ} (hq : 0 < q)
    (hgi : g ≠ i) (hk : sameKey c i {g} h) :
    width c w {i} g q ≤ q * op c w {h} := by
  rw [width,card_singleton,pow_one]
  exact mul_le_mul_of_nonneg_left (matrix_mean c w (Fintype.equivFin _) hgi hk) hq.le

end SomeBounds.Decoupling.TableTensor
end
