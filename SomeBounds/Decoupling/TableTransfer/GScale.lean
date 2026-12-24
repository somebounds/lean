import SomeBounds.Decoupling.TableTransfer.GLocal

/-!
# Absorbing the largest contraction over all choices of Gaussian axis
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


def first (L : ℝ) := 1/(32*L^2)
def bound (L : ℝ) := 128*L^4

lemma first_pos {L : ℝ} (hl : 1 ≤ L) : 0 < first L := by
  unfold first
  positivity

lemma first_le {L : ℝ} (hl : 1 ≤ L) : first L ≤ 1 := by
  rw [first,div_le_iff₀ (by positivity)]
  nlinarith [one_le_pow₀ hl (n := 2)]

lemma bound_ge {L : ℝ} (hl : 1 ≤ L) : 1 ≤ bound L := by
  unfold bound
  linarith [one_le_pow₀ hl (n := 4)]

variable {L q M W w : ℝ}

lemma collect (hl : 1 ≤ L) (hm : 0 < M)
    (hh : W ≤ L * (10*L*first L*(M+W) + L*M + 2*(L*q/first L)*(M/q)))
    (hq : 0 < q) : W ≤ bound L * M := by
  have e : L * (10*L*first L*(M+W) + L*M + 2*(L*q/first L)*(M/q)) =
      5/16*(M+W) + L^2*M + 64*L^4*M := by
    have hl' : 0 < L := zero_lt_one.trans_le hl
    unfold first
    field_simp
    ring
  have ht : 1 ≤ L^2 := one_le_pow₀ hl
  have ht' : L^2 ≤ L^4 := pow_le_pow_right₀ hl (by decide)
  unfold bound
  linarith only [hh,e,hm,mul_le_mul_of_nonneg_right ht hm.le,
    mul_le_mul_of_nonneg_right ht' hm.le]

def Start (S : ℝ → ℝ → Prop) (L q M W : ℝ) : Prop :=
  ∃ w, W ≤ L*w ∧ Split w (M/q) (L*q/first L) (L*M) (S (first L))

theorem absorb {S : ℝ → ℝ → Prop} (hl : 1 ≤ L) (hq : 0 < q) (hm : 0 < M) (hw : 0 ≤ W)
    (ht : Terminal S) (hr : Refine S L q (M+W)) (hs : Start S L q M W) :
    W ≤ bound L * M := by
  obtain ⟨w,h,hs⟩ := hs
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have hc (v : ℝ) (hv : S (first L) v) := local_estimate hl' hq (add_pos_of_pos_of_nonneg hm hw) ht hr
    (first_pos hl) (first_le hl) hv
  apply collect (q := q) hl hm _ hq
  have hp := first_pos hl
  exact h.trans (mul_le_mul_of_nonneg_left
    (split_bound hs (div_pos hm hq) (by positivity) hc) hl'.le)

end SomeBounds.Decoupling.Contraction
end
