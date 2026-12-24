import SomeBounds.Decoupling.StoppedGrowth.BlockSelection

/-!
# The last observation in an increasing tuple

Write both successive statistics on the longer sample. The terms
which survive subtraction contain the last coordinate.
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

open ProbabilityTheory

def newLabels (k b : ℕ) := univ.filter fun i : Fin k ↪ Fin (b+1) =>
  initial i (b+1) ∧ ¬ initial i b

lemma newest {i : Fin k ↪ Fin (b+1)} (hi : i ∈ newLabels k b) :
    ∃ j, i j = Fin.last b := by
  obtain ⟨⟨hm,_⟩,hn⟩ := (mem_filter.mp hi).2
  by_contra! h
  apply hn
  refine ⟨hm,fun j => ?_⟩
  have he : (i j).val ≠ b := fun he => h j (Fin.ext he)
  omega

omit [MeasurableSpace E] in
lemma fix_final (hs : symmetricSlots f) (z : Fin (k-k) → E) :
    fixRows (stage f k) z = f := by
  let e : Fin k ≃ Fin k ⊕ Fin (k-k) := Equiv.ofBijective Sum.inl
    ⟨Sum.inl_injective,by
      rintro (i | i)
      · exact ⟨i,rfl⟩
      · have hi := i.isLt; omega⟩
  rw [stage,dite_eq_left (le_refl k),hs.same _ e]
  rfl

omit [MeasurableSpace E] [MeasurableSpace Ω] in
lemma increment_eq (hs : symmetricSlots f) (b : ℕ) (ω : Ω) :
    stat X f (b+1) ω - stat X f b ω =
      ∑ i ∈ newLabels k b, selected i f (sample X (b+1) ω) := by
  let z : Fin (k-k) → E := fun i => False.elim (by have hi := i.isLt; omega)
  let q : Fin (b+2) := ⟨b,by omega⟩
  have he := congrFun (prefix_eq X (stage f k) q ω) z
  rw [final_stage hs,advance,fix_final hs z] at he
  change fresh _ _ _ = stat X f b ω at he
  rw [← he,stat,fresh,fresh,← sum_sub_distrib,newLabels,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have hu : initial i b → initial i (b+1) :=
    fun h => ⟨h.1,fun j => (h.2 j).trans (Nat.le_succ b)⟩
  change (if initial i (b+1) then selected i f (sample X (b+1) ω) else 0) -
    (if initial i b then selected i f (sample X (b+1) ω) else 0) = _
  by_cases h : initial i b
  · simp [h,hu h]
  simp [h]

omit [IsProbabilityMeasure μ] in
lemma Source.selected_lp (hx : Source P μ X) (hf : Kernel μ p f) (i : Fin k ↪ Fin n) :
    MemLp (fun ω => selected i f (sample X n ω)) (ENNReal.ofReal p) P :=
  hf.lp.comp_measurePreserving (hx.pick (fun j => (i j).val) (Fin.val_injective.comp i.injective))

omit [IsProbabilityMeasure μ] in
lemma Source.stat_lp (hx : Source P μ X) (hf : Kernel μ p f) (n : ℕ) :
    MemLp (stat X f n) (ENNReal.ofReal p) P := by
  unfold stat fresh
  refine memLp_finsetSum _ fun i _ => ?_
  by_cases hi : initial i (Fin.last n)
  · simp only [ite_eq_left hi]
    exact hx.selected_lp hf i
  simp only [ite_eq_right hi]
  exact MemLp.zero

omit [IsProbabilityMeasure μ] in
lemma Source.stat_adapted (hx : Source P μ X) (hf : Kernel μ p f) :
    StronglyAdapted (StoppedU.past hx.obs) (stat X f) := by
  intro n
  apply Measurable.stronglyMeasurable
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hi : initial i (Fin.last n)
  · simp only [ite_eq_left hi]
    apply hf.meas.comp
    have he (j) := StoppedU.before hx.obs (i j).isLt
    let : MeasurableSpace Ω := StoppedU.past hx.obs n
    exact Measurable.of_eval he
  simp only [ite_eq_right hi]
  exact measurable_const

end SomeBounds.Decoupling.StoppedBlocks
end
