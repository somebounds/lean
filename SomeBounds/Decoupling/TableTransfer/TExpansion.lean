import SomeBounds.Decoupling.TableTransfer.TPrice

/-!
# The second perturbation hypothesis from the grouped block norms
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {T I : Type*} [Fintype T] {n : ℕ}
    (c : I → T → Fin n) (w : T → ℝ) (S : Finset I)
variable (g : I) {q U M H s : ℝ}

variable {b : ℕ} (e : I × Fin n ≃ Fin b) (x : Inputs I n)

def vector (q : ℝ) : Inputs I n → Point n := co c (q^S.card • w) S g

variable [DecidableEq I]

lemma value_part (hq : 0 < q) (hs : 0 < s) (hh : 1 ≤ H) (J : Finset I) (z : Fin b → ℝ) :
    value (coeffPart c w S g e x q J) s H q z =
      ‖co c (weight c (q^S.card • w) (S \ J) x) J g ((s/(H*q)) • block e z)‖ := by
  rw [co_scale,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),value,coeffPart,length_part]
  rfl

lemma pieces_bound [Fintype I] :
    (pieces S).card ≤ 2^Fintype.card I := by
  refine (card_le_card (erase_subset _ _)).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (card_le_univ _)

theorem expand_table [Fintype I] (hq : 0 < q) (hs : 0 < s) (hh : 1 ≤ H)
    (hb : 8*(2:ℝ)^Fintype.card I ≤ H) (hk : 2 ≤ S.card)
    (hc : Grouped c w S g x q U s) :
    expansion q U s H (fun z => dist (vector c w S g q x)
      (vector c w S g q ((s/(H*q)) • block e z + x))) := by
  let f := (pieces S).equivFin.symm
  refine ⟨(pieces S).card,fun i => coeffPart c w S g e x q (f i).val,?_,
    fun i => price_part c w S g e x hq hk hc (f i).property,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast pieces_bound S)
      (by norm_num : (0:ℝ) ≤ 8)) hb
  intro z
  simp only [vector]
  rw [dist_comm,dist_eq_norm,co_difference]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [value_part c w S g e x hq hs hh]
  conv_lhs => rw [← sum_attach]
  exact (Equiv.sum_comp f _).symm

end SomeBounds.Decoupling.TableTensor
end
