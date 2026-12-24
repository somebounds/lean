import SomeBounds.Decoupling.StoppedGrowth.BlockRestriction
import SomeBounds.Decoupling.AbsorbBlocks
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# From row growth to the backward bound on one stopped path

On a fixed path, F s is the kernel that remains after the original
indices through time s have been summed. The oscillation is measured
with the shorter independent rows even at the far end of a block.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {J I E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {f g : (J → E) → ℝ}

omit [IsProbabilityMeasure μ] in
lemma D_nonneg (I : Type*) [Fintype I] (μ : Measure E) (p : ℝ) (g : (J → E) → ℝ) :
    0 ≤ D I μ p g :=
  Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

omit [IsProbabilityMeasure μ] in
lemma D_norm (hp : 1 ≤ p) (hf : MemLp (box I f) (ENNReal.ofReal p) (iid J (iid I μ))) :
    D I μ p f = lpNorm (box I f) (ENNReal.ofReal p) (iid J (iid I μ)) := by
  have hp0 := zero_lt_one.trans_le hp
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable,ENNReal.toReal_ofReal hp0.le]
  simp only [D,moment,Real.norm_eq_abs]

lemma Kernel.insert_time (I : Type*) [Fintype I] (hf : Kernel μ p f) (hg : Kernel μ p g)
    (hp : 1 ≤ p) : D I μ p f ≤ D I μ p (f-g) + D I μ p g := by
  have ha := (hf.blocks I hp).lp
  have hb := (hg.blocks I hp).lp
  have he : box I (f-g) = box I f - box I g := by
    funext x
    simp only [box,Pi.sub_apply,sum_sub_distrib]
  have hd : MemLp (box I (f-g)) (ENNReal.ofReal p) (iid J (iid I μ)) := he.symm ▸ ha.sub hb
  rw [D_norm hp ha,D_norm hp hd,D_norm hp hb,he]
  have ht := lpNorm_add_le (g := box I g) (ha.sub hb) (ENNReal.one_le_ofReal.mpr hp)
  rwa [sub_add_cancel] at ht

def oscillation (μ : Measure E) (p : ℝ) (F : ℕ → (J → E) → ℝ) (a b : ℕ) :=
  (insert a (Icc a b)).sup' (insert_nonempty _ _) fun s => D (Fin a) μ p (F a - F s)

lemma one_step {F : ℕ → (J → E) → ℝ} (hf : ∀ s, Kernel μ p (F s)) (hp : 1 ≤ p)
    {a b s : ℕ} (ha : a ≤ s) (hb : s ≤ b) :
    D (Fin a) μ p (F a) ≤ oscillation μ p F a b + D (Fin a) μ p (F s) := by
  refine ((hf a).insert_time (Fin a) (hf s) hp).trans (add_le_add ?_ le_rfl)
  exact le_sup' (fun r => D (Fin a) μ p (F a - F r)) (mem_insert_of_mem (mem_Icc.mpr ⟨ha,hb⟩))

/-- The last block need only contain T. For earlier blocks, use
the next endpoint and the growth of the independent rows. -/
theorem sum_path [Nonempty J] {F : ℕ → (J → E) → ℝ} (hf : ∀ s, Kernel μ p (F s))
    (hp : 1 ≤ p) (hu : p ≤ 2) {b : ℕ → ℕ} {n T : ℕ}
    (hstep : ∀ j < n, 65536 * b j ≤ b (j+1)) (hT : b n ≤ T) (hl : T ≤ b (n+1)) :
    (∑ j ∈ range (n+1), D (Fin (b j)) μ p (F (b j)) ^ p) ≤
    8 * ((∑ j ∈ range (n+1), oscillation μ p F (b j) (b (j+1)) ^ p) +
      D (Fin T) μ p (F T) ^ p) := by
  refine backward (A := fun j => D (Fin (b j)) μ p (F (b j)))
    (B := fun j => oscillation μ p F (b j) (b (j+1))) (n := n) (L := D (Fin T) μ p (F T))
    hp hu (fun j => D_nonneg _ _ _ _) ?_ (D_nonneg _ _ _ _) ?_ ?_
  · intro j
    exact (D_nonneg (Fin (b j)) μ p (F (b j) - F (b j))).trans
      (le_sup' (fun s => D (Fin (b j)) μ p (F (b j) - F s)) (mem_insert_self _ _))
  · intro j hj
    have hb := hstep j hj
    have he := one_step hf hp (show b j ≤ b (j+1) by omega) (le_refl _)
    exact he.trans (add_le_add le_rfl ((hf _).backward hp hu hb))
  · exact (one_step hf hp hT hl).trans (add_le_add le_rfl ((hf T).shorter hp hT))

end SomeBounds.Decoupling.StoppedBlocks
end
