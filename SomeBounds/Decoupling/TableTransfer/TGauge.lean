import SomeBounds.Decoupling.TableTransfer.TPairs

/-!
# The largest weighted slice norm is an even measurable seminorm
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}

lemma size_pos (hq : 0 < q) (a : Axis F) (x : Inputs (Finset D) n) :
    0 ≤ sizeAt c w q a x := mul_nonneg (pow_pos hq _).le (op_pos _ _ _)

lemma gauge_pos (F : Finset D) (hq : 0 < q) (x : Inputs (Finset D) n) :
    0 ≤ gauge c w F q x := Real.iSup_nonneg fun _ => size_pos c w hq _ x

lemma gauge_bound [Nonempty (Axis F)] (hq : 0 < q) (hm : Bounded c w F q M)
    {x : Inputs (Finset D) n} (hx : unit x) :
    gauge c w F q x ≤ M :=
  ciSup_le fun a => size_bound c w hq hm a hx

lemma size_neg (q : ℝ) (a : Axis F) (x : Inputs (Finset D) n) :
    sizeAt c w q a (-x) = sizeAt c w q a x := by
  unfold sizeAt op
  congr 1
  refine iSup_congr fun y => ?_
  rw [← pairing,← pairing,Pi.neg_apply,form,form,inner_neg_right,abs_neg]

lemma gauge_neg (F : Finset D) (q : ℝ) (x : Inputs (Finset D) n) :
    gauge c w F q (-x) = gauge c w F q x :=
  iSup_congr fun _ => size_neg c w q _ x

variable [Fintype D]

lemma gauge_meas (F : Finset D) (q : ℝ) :
    Measurable (gauge c w F q) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup (f := fun a x => sizeAt c w q (F := F) a x)
    (fun _ => (Set.finite_range _).bddAbove)
  intro a
  exact (continuous_const.mul ((slice_lip c w a.S a.apart).continuous.comp
    (continuous_apply a.g))).lowerSemicontinuous

lemma gauge_triangle [Nonempty (Axis F)] (hq : 0 < q) (x y z : Inputs (Finset D) n) :
    gauge c w F q (x-y) ≤ gauge c w F q (z-x) + gauge c w F q (z-y) := by
  apply ciSup_le
  intro a
  refine le_trans ?_ (add_le_add (size_le c w a (z-x) q) (size_le c w a (z-y) q))
  rw [show x-y = (z-y)-(z-x) by abel]
  unfold sizeAt
  rw [← mul_add, add_comm (op _ _ _),Pi.sub_apply]
  exact mul_le_mul_of_nonneg_left (reverse_diff c w a.S a.g ((z-y) a.g) ((z-x) a.g)) (pow_pos hq _).le

end SomeBounds.Decoupling.TableTensor
end
