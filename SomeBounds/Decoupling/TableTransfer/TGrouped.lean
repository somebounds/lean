import SomeBounds.Decoupling.TableTransfer.TLimit

/-!
# Every proper perturbation is bounded by fixing one of its untouched inputs
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}

lemma co_erase (hi : i ∈ S) (x : Inputs (Finset D) n) (g : Finset D) :
    co c w S g x = co c (cut c w i (x i)) (S.erase i) g x := by
  ext j
  simp only [co,cut,kernel]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_prod_erase S (fun b => x b (c b t)) hi,mul_assoc]

variable [Fintype D]

lemma proper_group (hq : 0 < q) (a : Axis F)
    {x : Inputs (Finset D) n} (hx : unit x) :
    q^(a.S.card+1)*‖co c w a.S a.g x‖ ≤ gauge c w F q x := by
  obtain ⟨i,hi⟩ := a.live
  refine le_trans ?_ (size_le c w (swapAxis a hi) x q)
  rw [sizeAt,swap_count,co_erase c w hi]
  exact mul_le_mul_of_nonneg_left
    (co_le c _ _ (fun h => a.apart (mem_erase.mp h).2) hx) (pow_pos hq _).le

lemma grouped (hc : Coding c) (hq : 0 < q) (a : Axis F)
    (hm : Bounded c w F q U) {x : Inputs (Finset D) n}
    (hx : unit x) (ha : gauge c w F q x ≤ s*U) :
    Grouped c w a.S a.g x q U s := by
  intro J hj
  have hsub := mem_powerset.mp (mem_erase.mp hj).2
  obtain ⟨hout,hb⟩ := merge_blocks a.valid a.apart hsub
  refine ⟨_,combine c hc a.g J,?_⟩
  split_ifs with he
  · have h := hm _ hb
    rw [card_insert_of_notMem hout] at h
    exact (mul_le_mul_of_nonneg_left (co_le c w _ hout hx) (pow_pos hq _).le).trans h
  have hn := sdiff_nonempty.mpr (fun h => he (Subset.antisymm hsub h))
  exact (proper_group c w hq ⟨_,_,hout,hn,hb⟩ hx).trans ha

end SomeBounds.Decoupling.TableTensor
end
