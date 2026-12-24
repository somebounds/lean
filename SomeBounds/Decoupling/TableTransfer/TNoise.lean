import SomeBounds.Decoupling.TableTransfer.TShift
import SomeBounds.Decoupling.TableTransfer.TScale

/-!
# The largest expected contraction pays for all Gaussian slices
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators Topology
noncomputable section
namespace SomeBounds.Decoupling.TableTensor
open GaussianMeasure GaussianLipConcen Contraction

variable {D T : Type*} [Fintype T] {n : ℕ} {F g i : Finset D} {S J : Finset (Finset D)}
  (c : Finset D → T → Fin n) (w : T → ℝ) {q M U H s W : ℝ}
variable [Fintype D] {C : ℝ} {R : ℕ → ℝ → ℝ → Prop}

variable {b : ℕ} (e : Finset D × Fin n ≃ Fin b)

lemma noise_terms (hq : 0 < q) (hc : 1 ≤ C) (hs : 0 < s)
    (hu : ∀ a : Axis F, width c w a.S a.g q ≤ U) [Nonempty (Axis F)] :
    SliceTerms R F.card C (noiseCost (Fintype.card (Finset D)) C) U s
      (fun z => gauge c w F q ((s/(noiseCost (Fintype.card (Finset D)) C*q)) • block e z)) := by
  let H := noiseCost (Fintype.card (Finset D)) C
  have hh : 0 < H := zero_lt_one.trans_le (noise_one _ hc)
  let f (a : Axis F) (z : Fin b → ℝ) :=
    q^a.S.card * op c (cut c w a.g (block e z a.g)) a.S
  let r := (Fintype.equivFin (Axis F)).symm
  refine ⟨_,fun i => f (r i),axis_cost F hc,?_,?_,?_⟩
  · intro i
    exact (block_int e _ (slice_int c w _ (r i).apart)).const_mul _
  · intro i
    left
    unfold f
    rw [integral_const_mul,block_avg e _ (slice_int c w _ (r i).apart)]
    exact hu _
  intro z
  rw [Equiv.sum_comp r (fun a => f a z)]
  refine ciSup_le fun a => ?_
  have h := single_le_sum (f := fun a => f a z)
    (fun i _ => mul_nonneg (pow_pos hq _).le (op_pos _ _ _)) (mem_univ a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s/H))
  rw [sizeAt,Pi.smul_apply,pow_succ]
  refine (mul_le_mul_of_nonneg_left (op_hom c w _ _ _ _) (by positivity)).trans_eq ?_
  change q^a.S.card*q*(|s/(H*q)| * _) = s/H * (q^a.S.card * _)
  rw [abs_of_pos (by positivity)]
  field_simp

end SomeBounds.Decoupling.TableTensor
end
