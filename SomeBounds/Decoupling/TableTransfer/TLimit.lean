import SomeBounds.Decoupling.TableTransfer.TGauge

/-!
# Fixing any one block leaves all partition norms under control
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}

def swapAxis (a : Axis F) (hi : i ∈ a.S) : Axis F where
  g := i
  S := insert a.g (a.S.erase i)
  apart := by simp [show i ≠ a.g from ne_of_mem_of_not_mem hi a.apart]
  live := insert_nonempty ..
  valid := by rw [insert_comm,insert_erase hi]; exact a.valid

lemma swap_count (a : Axis F) (hi : i ∈ a.S) :
    (swapAxis a hi).S.card = a.S.card := by
  change (insert a.g (a.S.erase i)).card = _
  rw [card_insert_of_notMem (fun h => a.apart (mem_erase.mp h).2),card_erase_add_one hi]

lemma remainder_live (a : Axis F) (hj : Blocks (F \ a.g) J) : J.Nonempty := by
  obtain ⟨i,hi⟩ := a.live
  have h := cut_block a.valid a.apart
  obtain ⟨d,hd⟩ := h.live _ hi
  have he := member_subset h hi hd
  rw [← hj.covers] at he
  obtain ⟨k,hk,_⟩ := mem_biUnion.mp he
  exact ⟨k,hk⟩

lemma op_scale (hq : 0 ≤ q) :
    op c (q • w) S = q * op c w S := by
  unfold op
  rw [Real.mul_iSup_of_nonneg hq]
  refine iSup_congr fun x => ?_
  have he : evalAt c (q • w) S x.val = q * evalAt c w S x.val := by
    simp [evalAt,mul_sum,mul_assoc]
  rw [he,abs_mul,abs_of_nonneg hq]

lemma slice_bounded [Fintype D] (hq : 0 < q) (a : Axis F)
    (x : Inputs (Finset D) n) :
    Bounded c (q • cut c w a.g (x a.g)) (F \ a.g) q (gauge c w F q x) := by
  intro J hj
  obtain ⟨hout,hb⟩ := restore a.valid (mem_insert_self ..) hj
  let b : Axis F := ⟨a.g,J,hout,remainder_live a hj,hb⟩
  refine le_trans ?_ (size_le c w b x q)
  change _ ≤ q^(J.card+1) * op c (cut c w a.g (x a.g)) J
  rw [op_scale c _ hq.le,pow_succ,mul_assoc]

end SomeBounds.Decoupling.TableTensor
end
