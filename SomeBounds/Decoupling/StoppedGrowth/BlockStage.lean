import SomeBounds.Decoupling.StoppedGrowth.BlockPieces

/-!
# Identify the kernel on the right at each earlier stage

A symmetric kernel can be written in any order of its slots. After
summing l original indices, any two ways of grouping the free slots
therefore give the same independent-row norm.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {E H : Type*} [MeasurableSpace E] [Fintype H] {h b n : ℕ}
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (Fin h ⊕ H → E) → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → E} {T : Ω → ℕ} {k : ℕ} {f : (Fin k → E) → ℝ}

def symmetricSlots (f : (Fin k → E) → ℝ) :=
  ∀ (x : Fin k → E) (e : Equiv.Perm (Fin k)), f (x ∘ e) = f x

def layout {k h : ℕ} (hh : h ≤ k) : Fin k ≃ Fin h ⊕ Fin (k-h) :=
  Fintype.equivOfCardEq (by simp; omega)

def stage (f : (Fin k → E) → ℝ) (h : ℕ) :=
  if hh : h ≤ k then relabel (layout hh) f else fun _ => 0

lemma Kernel.stage (hf : Kernel μ p f) (hh : h ≤ k) :
    Kernel μ p (StoppedBlocks.stage f h) := by
  rw [StoppedBlocks.stage,dite_eq_left hh]
  exact hf.relabeling _

omit [MeasurableSpace E] in
lemma symmetricSlots.same {U : Type*} (hs : symmetricSlots f) (e e' : Fin k ≃ U) :
    relabel e f = relabel e' f := by
  funext x
  have he : (x ∘ e') ∘ (e.trans e'.symm) = x ∘ e := by
    funext j; simp
  exact (congrArg f he.symm).trans (hs (x ∘ e') (e.trans e'.symm))

omit [MeasurableSpace E] [Fintype H] in
lemma rename_free {U : Type*} (e : H ≃ U) (g : (Fin h ⊕ H → E) → ℝ)
    (q : Fin (b+1)) (x : Fin b → E) :
    relabel e (advance g q x) =
      advance (relabel (Equiv.sumCongr (Equiv.refl _) e) g) q x := by
  funext z
  unfold relabel
  rw [advance_sum,advance_sum]
  refine sum_congr rfl fun i _ => ?_
  apply congrArg g
  funext j
  cases j <;> rfl

def freeSlots (l : Fin h) (hh : h ≤ k) :
    Fin (h-l.val) ⊕ Fin (k-h) ≃ Fin (k-l.val) :=
  Fintype.equivOfCardEq (by simp;omega)

omit [MeasurableSpace E] in
lemma stage_eq (hs : symmetricSlots f) (hh : h ≤ k) (l : Fin h) (x : Fin b → E) :
    relabel (freeSlots l hh) (older (stage f h) l x) =
      advance (stage f l.val) (Fin.last b) x := by
  have hl := l.isLt.le.trans hh
  rw [older,rename_free,stage,dite_eq_left hh,stage,dite_eq_left hl]
  let u := (layout hh).trans ((groupSlots l (Fin (k-h))).trans
    (Equiv.sumCongr (Equiv.refl _) (freeSlots l hh)))
  change advance (relabel u f) _ x = _
  rw [hs.same u (layout hl)]

lemma stage_cost (hs : symmetricSlots f) (hf : Kernel μ p f) (hp : 1 ≤ p)
    (hh : h ≤ k) (l : Fin h) (b : ℕ) :
    ∀ᵐ x ∂iid (Fin b) μ, D (Fin b) μ p (older (stage f h) l x) =
      D (Fin b) μ p (advance (stage f l.val) (Fin.last b) x) := by
  have hg := (hf.stage hh).relabeling (groupSlots l (Fin (k-h)))
  filter_upwards [hg.partial_sum hp (Fin.last b)] with x hx
  rw [← stage_eq hs hh l x]
  exact (hx.D_relabel (Fin b) hp (freeSlots l hh)).symm

end SomeBounds.Decoupling.StoppedBlocks
end
