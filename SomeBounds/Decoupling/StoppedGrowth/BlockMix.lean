import SomeBounds.Decoupling.StoppedGrowth.BlockSections
import SomeBounds.Decoupling.StoppedGrowth.BlockFresh

/-!
# Keep independent rows fixed while summing fresh arguments

For each fixed array y of the remaining independent rows, sum the
kernel over the product of those rows. The result is a canonical
kernel of the fresh arguments for almost every y.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {J H B E : Type*} [Fintype J] [Fintype H] [Fintype B] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (J ⊕ H → E) → ℝ}

def frozen (g : (J ⊕ H → E) → ℝ) (y : H → B → E) (x : J → E) :=
  ∑ k : H → B, fixRows g (fun j => y j (k j)) x

lemma Kernel.freeze (B : Type*) [Fintype B] (hg : Kernel μ p g) (hp : 1 ≤ p) :
    ∀ᵐ y ∂iid H (iid B μ), Kernel μ p (frozen g y) := by
  have ht (k : H → B) := (selected_law (ν := fun (_ : H) (_ : B) => μ)
    choices k).quasiMeasurePreserving.ae (hg.fix hp)
  filter_upwards [ae_all_iff.mpr ht] with y hy
  exact Kernel.sum (F := fun k : H → B => fixRows g (fun j => y j (k j))) hy hp

omit [Fintype J] in
lemma measurable_frozen (B : Type*) [Fintype B] (hg : Measurable g) :
    Measurable (fun u : (H → B → E) × (J → E) => frozen g u.1 u.2) := by
  refine Finset.measurable_fun_sum univ fun k _ => hg.comp ?_
  apply Measurable.of_eval
  intro i
  cases i with
  | inl j => exact (measurable_pi_apply j).comp measurable_snd
  | inr j => exact (measurable_pi_apply (k j)).comp ((measurable_pi_apply j).comp measurable_fst)

def together (J H B : Type*) : ((J → B) × (H → B)) ≃ (J ⊕ H → B) where
  toFun k := Sum.elim k.1 k.2
  invFun k := (fun j => k (Sum.inl j),fun h => k (Sum.inr h))
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl

omit [MeasurableSpace E] in
lemma box_frozen (g : (J ⊕ H → E) → ℝ) (y : H → B → E) (x : J → B → E) :
    box B (frozen g y) x = box B g (attachRows (y,x)) := by
  let : DecidableEq (J ⊕ H) := Classical.decEq _
  unfold box frozen
  rw [← Fintype.sum_prod_type']
  refine Eq.trans ?_ (Equiv.sum_comp (together J H B)
    (fun k => g fun j => attachRows (y,x) j (k j)))
  refine sum_congr rfl fun k _ => ?_
  unfold fixRows
  apply congrArg g
  funext j
  cases j <;> rfl

lemma Kernel.merge (B : Type*) [Fintype B] (hg : Kernel μ p g) (hp : 1 ≤ p) :
    (∫⁻ y, ENNReal.ofReal (moment (iid B μ) p (box B (frozen g y))) ∂iid H (iid B μ)) =
    ENNReal.ofReal (moment (iid B μ) p (box B g)) := by
  have hm := attach_law (J := J) (H := H) (iid B μ)
  have hi := (hg.blocks B hp).power_int hp
  have hj := hm.integrable_comp_of_integrable hi
  have he : (∫ y, moment (iid B μ) p (box B (frozen g y)) ∂iid H (iid B μ)) =
      moment (iid B μ) p (box B g) := by
    unfold moment
    simp only [box_frozen]
    refine (integral_prod _ hj).symm.trans ?_
    have hk := integral_map (μ := (iid H (iid B μ)).prod (iid J (iid B μ)))
      (f := fun x => |box B g x|^p) hm.measurable.aemeasurable (hm.map_eq.symm ▸ hi.1)
    rw [hm.map_eq] at hk
    exact hk.symm
  have hi' : Integrable (fun y => moment (iid B μ) p (box B (frozen g y))) (iid H (iid B μ)) := by
    simp only [moment,box_frozen]
    exact hj.integral_prod_left
  have hn (y : H → B → E) : 0 ≤ moment (iid B μ) p (box B (frozen g y)) :=
    integral_nonneg fun _ => by positivity
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn)]

end SomeBounds.Decoupling.StoppedBlocks
end
