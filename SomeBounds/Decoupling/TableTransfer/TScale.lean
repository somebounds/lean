import SomeBounds.Decoupling.TableTransfer.TGrouped

/-!
# Choose constants depending only on the number of slots
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction


def noiseCost (d : ℕ) (C : ℝ) := 8*(2:ℝ)^d*(1+d)*C

def stepCost (d : ℕ) (C : ℝ) := ((d:ℝ)+2)*noiseCost d C

variable (d : ℕ) {C q s H : ℝ}

lemma noise_ge (hc : 1 ≤ C) : 8*(2:ℝ)^d ≤ noiseCost d C := by
  unfold noiseCost
  exact (le_mul_of_one_le_right (by positivity) (by simp : (1:ℝ) ≤ 1+d)).trans
    (le_mul_of_one_le_right (by positivity) hc)

lemma noise_one (hc : 1 ≤ C) : 1 ≤ noiseCost d C := by
  apply le_trans _ (noise_ge d hc)
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := d)]

lemma step_ge (hc : 1 ≤ C) : noiseCost d C ≤ stepCost d C :=
  le_mul_of_one_le_left (zero_le_one.trans (noise_one d hc))
    (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1:ℝ) ≤ d+2)

lemma step_one (hc : 1 ≤ C) : 1 ≤ stepCost d C :=
  (noise_one d hc).trans (step_ge d hc)

lemma pieces_cost (hc : 1 ≤ C) : (2:ℝ)^d * C ≤ stepCost d C := by
  apply le_trans _ (step_ge d hc)
  unfold noiseCost
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [show 0 ≤ (2:ℝ)^d by positivity,show 0 ≤ (2:ℝ)^d*d by positivity]

lemma translate_cost (hq : 1 ≤ q) (hh : 1 ≤ H) (hs : 0 < s) (hs' : s ≤ 1) :
    d * (H*q/s)^2 + 2 ≤ (((d:ℝ)+2)*H*q/s)^2 := by
  have hp : 1 ≤ H*q/s := (one_le_div hs).mpr (hs'.trans (one_le_mul_of_one_le_of_one_le hh hq))
  have h2 : 1 ≤ (H*q/s)^2 := one_le_pow₀ hp
  have h3 : (d:ℝ)+2 ≤ (d+2:ℝ)^2 := le_self_pow₀
    (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by decide)
  conv_rhs => rw [mul_assoc ((d:ℝ)+2) H q,mul_div_assoc,mul_pow]
  linarith only [h2,mul_le_mul_of_nonneg_right h3 (sq_nonneg (H*q/s))]

lemma axis_cost {D : Type*} [Fintype D] (F : Finset D) (hc : 1 ≤ C) :
    (Fintype.card (Axis F):ℝ)*C ≤ noiseCost (Fintype.card (Finset D)) C / 4 := by
  have hh := card_axes F
  rw [Fintype.card_prod,Fintype.card_finset (α := Finset D)] at hh
  let u := Fintype.card (Finset D)
  have h : (Fintype.card (Axis F):ℝ) ≤ (u:ℝ)*2^u := by exact_mod_cast hh
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ C)).trans
  change _ ≤ 8*(2:ℝ)^u*(1+u)*C/4
  linarith only [show 0 ≤ (2:ℝ)^u*C by positivity,show 0 ≤ (2:ℝ)^u*u*C by positivity]

end SomeBounds.Decoupling.TableTensor
end
