import SomeBounds.Decoupling.StoppedGrowth.BlockReached
import SomeBounds.Decoupling.StoppedGrowth.BlockRelabel

/-!
# The kernels obtained from the old observations

After summing over increasing tuples of old labels, the result remains
a canonical kernel of all its remaining slots almost surely. This allows
the older sample itself to serve as the independent parameter.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {l r b n : ℕ} {H E : Type*} [Fintype H] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (Fin l ⊕ H → E) → ℝ}

lemma zero_kernel (μ : Measure E) [IsProbabilityMeasure μ] (p : ℝ) :
    Kernel μ p (fun _ : H → E => 0) := by
  refine ⟨measurable_const,MemLp.zero,fun j => ?_⟩
  exact Filter.Eventually.of_forall fun _ => integral_zero _ _

lemma Kernel.old_slot (hg : Kernel μ p g) (hp : 1 ≤ p) :
    ∀ᵐ y ∂iid (Fin l) μ, Kernel μ p (fun z : H → E => g (Sum.elim y z)) := by
  have he := (hg.relabeling (Equiv.sumComm (Fin l) H)).fix hp
  filter_upwards [he] with y hy
  have hx : fixRows (relabel (Equiv.sumComm (Fin l) H) g) y =
      (fun z : H → E => g (Sum.elim y z)) := by
    funext z
    unfold fixRows relabel
    apply congrArg g
    funext j
    cases j <;> rfl
  rw [← hx]
  exact hy

lemma Kernel.partial_sum (hg : Kernel μ p g) (hp : 1 ≤ p) (q : Fin (b+1)) :
    ∀ᵐ x ∂iid (Fin b) μ, Kernel μ p (advance g q x) := by
  have hi (i : Fin l ↪ Fin b) := (keep_law μ i).quasiMeasurePreserving.ae (hg.old_slot hp)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  let F := fun (i : Fin l ↪ Fin b) (z : H → E) =>
    if initial i q then g (Sum.elim (x ∘ i) z) else 0
  change Kernel μ p (row univ F)
  refine Kernel.sum (F := F) (fun i => ?_) hp
  by_cases h : initial i q
  · have he : F i = fun z => g (Sum.elim (x ∘ i) z) := by funext z; simp [F,h]
    rw [he]
    exact hx i
  have he : F i = fun _ => 0 := by funext z; simp [F,h]
  rw [he]
  exact zero_kernel _ _

omit [Fintype H] in
lemma old_family (hg : Measurable g) (q : Fin (b+1)) :
    Measurable (Function.uncurry (advance g q)) := by
  have ht := advance_family (G := fun _ : Unit => g) (hg.comp measurable_snd) q
  have hc : Measurable (fun _ : (Fin b → E) × (H → E) => ()) := measurable_const
  exact ht.comp ((hc.prodMk measurable_fst).prodMk measurable_snd)

theorem old_fresh {f : (Fin l ⊕ (Fin r ⊕ H) → E) → ℝ}
    (A : Set (Fin b → E)) (hr : 0 < r) (hp : 1 ≤ p) (hu : p ≤ 2) (hf : Kernel μ p f)
    {L : ℕ} (hL : 0 < L) (hn : n ≤ L*b) :
    (∫⁻ z, freshPeak μ p b (advance f (Fin.last b) z.1) z.2
      ∂(((iid (Fin b) μ).restrict A).prod (iid (Fin n) μ))) ≤
    ENNReal.ofReal (stretchCost r L p) *
      ∫⁻ y in A, ENNReal.ofReal (D (Fin b) μ p (advance f (Fin.last b) y) ^ p) ∂iid (Fin b) μ :=
  reached A hr hp hu (old_family hf.meas _) (hf.partial_sum hp _) hL hn

end SomeBounds.Decoupling.StoppedBlocks
end
