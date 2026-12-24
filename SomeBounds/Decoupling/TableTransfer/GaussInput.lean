import SomeBounds.Decoupling.TableTransfer.GaussCut

/-!
# The deterministic Gaussian estimate sufficient for the partition bounds
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth


variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
    (P : Marginals D L C) {p K : ℝ}

/-- The Gaussian expectation for a fixed tensor. Any common upper bound M on
the weighted partition norms may be used. -/
def Gaussian (P : Marginals D L C) (p K : ℝ) : Prop :=
  p < (Fintype.card L : ℝ) →
    ∀ (I : Finset D) (d : D), d ∉ I → ∀ (F : Finset D), F ⊆ I →
    ∀ J : Finpartition F, 2 ≤ J.parts.card →
    ∀ (h : ArraySpace D L C ℝ) (z : D → L × C) (x : L → C) (M : ℝ),
    (∀ a : Test P I, scale P h z I p d x a ≤ M) →
    costOf J p * gaussianMean P h z J I d x ≤ K * M

def transfer (K : ℝ) := 1 + K / meanAbs

lemma transfer_ge (hk : 1 ≤ K) : 1 ≤ transfer K :=
  le_add_of_nonneg_right (div_nonneg (zero_le_one.trans hk) abs_pos.le)

lemma find_scale {T : Type*} [Nonempty T] {s : T → ℝ} {u : ℝ} (hk : 1 ≤ K)
    (hs : ∀ t, 0 ≤ s t) (hu : ∀ M, (∀ t, s t ≤ M) → meanAbs * u ≤ K * M) :
    ∃ t, u ≤ transfer K * s t := by
  have hc : 0 < transfer K := zero_lt_one.trans_le (transfer_ge hk)
  by_contra! h
  have ht := Classical.arbitrary T
  have hp := (mul_nonneg hc.le (hs ht)).trans_lt (h ht)
  have he : meanAbs * transfer K = meanAbs + K := by
    rw [transfer,mul_add,mul_one,mul_div_cancel₀ _ abs_pos.ne']
  have hb := hu (u / transfer K) fun t => (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact (h t).le)
  rw [← mul_div_assoc,le_div_iff₀ hc,mul_right_comm,he,add_mul] at hb
  linarith [mul_pos abs_pos hp]

theorem cut_of_gaussian (hp : 2 ≤ p) (hk : 1 ≤ K) (hg : Gaussian P p K) :
    OneCut P p (transfer K) := by
  intro hn I d hd F hf J hj h z x
  let : Nonempty (Test P I) := ⟨alone P I⟩
  refine find_scale hk (fun _ => Real.sqrt_nonneg _) ?_
  intro M hm
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (mean_le_gaussian P h z J I d x) (cost_nn J hp)).trans
    (hg hn I d hd F hf J hj h z x M hm)

end SomeBounds.Decoupling.FixedRow
end
