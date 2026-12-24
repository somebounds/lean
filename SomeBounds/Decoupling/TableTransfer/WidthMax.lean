import SomeBounds.Decoupling.TableTransfer.WidthMean

/-!
# The largest section observed in a row
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {L C : Type*} [Fintype L] [Fintype C] (w : L → C → ℝ)
  (b : L → C → ℝ) {p : ℝ}

def peakRow (x : L → C) := ⨆ i, b i (x i)

def rms := √(pair w (fun x => peakRow b x ^ 2))

omit [Fintype C] in
lemma peak_power (hb : ∀ i c, 0 ≤ b i c) (hp : 2 ≤ p) (x : L → C) :
    peakRow b x ^ p ≤ ∑ i, b i (x i) ^ p := by
  have hp₀ : 0 < p := by linarith
  have ht : 0 ≤ ∑ i, b i (x i) ^ p :=
    sum_nonneg fun i _ => Real.rpow_nonneg (hb _ _) _
  rw [peakRow,← Real.le_rpow_inv_iff_of_pos (Real.iSup_nonneg fun i => hb i (x i)) ht hp₀]
  refine Real.iSup_le (fun i => ?_) (Real.rpow_nonneg ht _)
  exact (Real.le_rpow_inv_iff_of_pos (hb _ _) ht hp₀).mpr
    (single_le_sum (fun j _ => Real.rpow_nonneg (hb j (x j)) p) (mem_univ i))

lemma peak_integral (hw : ∀ i, ∑ c, w i c = 1) (p : ℝ) :
    pair w (fun x => ∑ i, b i (x i) ^ p) = ∑ i, ∑ c, w i c * b i c ^ p := by
  have he (i : L) :
      pair w (fun x => b i (x i) ^ p) = ∑ c, w i c * b i c ^ p := by
    rw [← redraw _ _ i (hw i)]
    simp only [Function.update_self,pair_const w hw]
  simp_rw [← he]
  simp only [pair,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]

theorem rms_power (hn : ∀ i c, 0 ≤ w i c) (hw : ∀ i, ∑ c, w i c = 1)
    (hb : ∀ i c, 0 ≤ b i c) (hp : 2 ≤ p) :
    rms w b ^ p ≤ ∑ i, ∑ c, w i c * b i c ^ p := by
  let a := fun x : L → C => ∏ i, w i (x i)
  have ha (x) : 0 ≤ a x := prod_nonneg fun i _ => hn _ _
  have ht : ∑ x, a x = 1 := by
    simp only [a,← Fintype.prod_sum,hw,prod_const_one]
  have hj := (convexOn_rpow (by linarith : 1 ≤ p/2)).map_sum_le
    (p := fun x => peakRow b x ^ 2) (fun x _ => ha x) ht
    (fun x _ => Set.mem_Ici.mpr (sq_nonneg _))
  have hs : 0 ≤ pair w (fun x => peakRow b x ^ 2) :=
    sum_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)
  have he (x) : (peakRow b x ^ 2) ^ (p/2) = peakRow b x ^ p := by
    have hx : 0 ≤ peakRow b x := Real.iSup_nonneg fun _ => hb _ _
    rw [← Real.rpow_natCast_mul hx]
    push_cast
    congr 1
    ring
  simp only [he] at hj
  rw [rms,Real.sqrt_eq_rpow,← Real.rpow_mul hs,show (1:ℝ) / 2 * p = p / 2 by ring,
    ← peak_integral w b hw p]
  exact hj.trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (peak_power b hb hp x) (ha x))

end SomeBounds.Decoupling.RowWidth
end
