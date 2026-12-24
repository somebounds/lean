import SomeBounds.Decoupling.TableTransfer.TSmaller

/-!
# Each translated term is controlled by a tensor with one input fixed
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}

def patch (J : Finset (Finset D)) (u y : Inputs (Finset D) n) (j : Finset D) :=
  if j ∈ J then y j else u j

lemma patch_unit {u y : Inputs (Finset D) n} (hu : unit u) (hy : unit y) :
    unit (patch J u y) := by
  intro j
  unfold patch
  split
  · exact hy j
  exact hu j

omit [Fintype T] in
lemma patch_identity (hj : J ⊆ S) (hi : i ∈ J) (u y : Inputs (Finset D) n) (t : T) :
    kernel c (S \ J) u t * kernel c J y t =
      y i (c i t) * kernel c (S.erase i) (patch J u y) t := by
  let x := patch J u y
  have ha : kernel c (S \ J) u t = kernel c (S \ J) x t :=
    prod_congr rfl fun j h => by simp [x,patch,(mem_sdiff.mp h).2]
  have hb : kernel c J y t = kernel c J x t :=
    prod_congr rfl fun j h => by simp [x,patch,h]
  rw [ha,hb,kernel,kernel,kernel,prod_sdiff hj,← mul_prod_erase S _ (hj hi)]
  simp [x,patch,hi]

lemma patch_form (a : Axis F) (q : ℝ) (hj : J ⊆ a.S) (hi : i ∈ J)
    (u y : Inputs (Finset D) n) (z : Point n) :
    form (co c (weight c (q^a.S.card • w) (a.S \ J) u) J a.g y) z =
      q^(a.S.erase i).card *
        evalAt c (cut c (q • cut c w i (y i)) a.g z) (a.S.erase i) (patch J u y) := by
  rw [pairing,evalAt,evalAt,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have he : q^a.S.card = q^(a.S.erase i).card * q := by
    rw [← pow_succ,card_erase_add_one (hj hi)]
  simp only [cut,weight,Pi.smul_apply,smul_eq_mul,he]
  linear_combination q^(a.S.erase i).card*q*w t*z (c a.g t) * patch_identity c hj hi u y t

lemma patch_le (a : Axis F) (hq : 0 < q) (hj : J ⊆ a.S) (hi : i ∈ J)
    {u y : Inputs (Finset D) n} (hu : unit u) (hy : unit y) (z : Point n) :
    form (co c (weight c (q^a.S.card • w) (a.S \ J) u) J a.g y) z ≤
      expense c w a q y i z := by
  rw [patch_form c w a q hj hi]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (eval_le c _ _ (patch_unit hu hy))) (pow_pos hq _).le

end SomeBounds.Decoupling.TableTensor
end
