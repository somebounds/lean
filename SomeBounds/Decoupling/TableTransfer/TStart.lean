import SomeBounds.Decoupling.TableTransfer.THalf
import SomeBounds.Decoupling.TableTransfer.TScale

/-!
# The initial support, its diameter and its mean
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}

def initial (a : Axis F) (q : ℝ) (z : Point n) :=
  ((1/2:ℝ)^a.S.card * q^a.S.card) * op c (cut c w a.g z) a.S

lemma initial_int (a : Axis F) (q : ℝ) :
    Integrable (initial c w a q) (stdGaussianE n) :=
  (slice_int c w a.S a.apart).const_mul _

lemma initial_support (a : Axis F) (hq : 0 < q) (z : Point n) (b : ℝ)
    (h : ∀ x : Ball (Finset D) n, form (vector c w a.S a.g q (half x)) z ≤ b) :
    initial c w a q z ≤ b := by
  simp only [half_value] at h
  unfold initial op
  rw [Real.mul_iSup_of_nonneg (by positivity)]
  refine ciSup_le fun x => ?_
  rcases le_total 0 (evalAt c (cut c w a.g z) a.S x.val) with hp|hn
  · rw [abs_of_nonneg hp]
    exact h x
  obtain ⟨y,he⟩ := other_sign c (cut c w a.g z) a.S a.live x
  rw [abs_of_nonpos hn,← he]
  exact h y

lemma half_bound (a : Axis F) (hq : 0 < q) (hb : Bounded c w F q M)
    (x : Ball (Finset D) n) : ‖vector c w a.S a.g q (half x)‖ ≤ 1/2 * (M/q) := by
  rw [vector,half,co_scale,co_scale_weight,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity)]
  have hh : (1/2:ℝ)^a.S.card ≤ 1/2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (show 1 ≤ a.S.card from card_pos.mpr a.live)
  refine mul_le_mul hh ?_ (by positivity) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (co_le c w a.S a.apart x.property) (pow_pos hq _).le).trans ?_
  have hu := hb _ a.valid
  rw [card_insert_of_notMem a.apart,pow_succ] at hu
  rw [le_div_iff₀ hq,mul_right_comm]
  exact hu

lemma half_distance (a : Axis F) (hq : 0 < q) (hb : Bounded c w F q M)
    (x y : Ball (Finset D) n) :
    dist (vector c w a.S a.g q (half x)) (vector c w a.S a.g q (half y)) ≤ M/q := by
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans
    ((add_le_add (half_bound c w a hq hb x) (half_bound c w a hq hb y)).trans_eq (by ring))

lemma initial_mean [Fintype D] {C : ℝ} (a : Axis F) (hq : 0 < q) (hc : 1 ≤ C) :
    2 * width c w a.S a.g q ≤ stepCost (Fintype.card (Finset D)) C * avg (initial c w a q) := by
  let d := Fintype.card (Finset D)
  have he : 2 * (2:ℝ)^a.S.card ≤ stepCost d C := by
    refine le_trans ?_ ((noise_ge d hc).trans (step_ge d hc))
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by norm_num) (card_le_univ _))
      (by positivity) (by norm_num)
  have hid : (2:ℝ)^a.S.card * (1/2)^a.S.card = 1 := by rw [← mul_pow]; norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (show 0 ≤ avg (initial c w a q) from
    integral_nonneg fun z => mul_nonneg (by positivity) (op_pos _ _ _)))
  unfold width avg initial
  rw [integral_const_mul]
  apply le_of_eq
  simp only [← mul_assoc]
  rw [mul_assoc (2:ℝ) _ ((1/2)^a.S.card),hid,mul_one]

end SomeBounds.Decoupling.TableTensor
end
