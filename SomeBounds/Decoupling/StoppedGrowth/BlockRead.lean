import SomeBounds.Decoupling.StoppedGrowth.BlockSamples

/-!
# A cutoff in the pooled sample is a prefix of the original sequence

This is a pointwise identity. The partial sum at a fixed time has
the same labels whether the observations after that time are present
or absent.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {E H : Type*} [MeasurableSpace E] [Fintype H] {h b n : ℕ}
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (Fin h ⊕ H → E) → ℝ}

variable {Ω : Type*} (X : ℕ → Ω → E)

def partialAt (X : ℕ → Ω → E) (g : (Fin h ⊕ H → E) → ℝ) (s : ℕ) (ω : Ω) :=
  advance g (Fin.last s) (sample X s ω)

omit [MeasurableSpace E] [Fintype H] in
lemma prefix_eq (g : (Fin h ⊕ H → E) → ℝ) (q : Fin (n+1)) (ω : Ω) :
    advance g q (sample X n ω) = partialAt X g q.val ω := by
  funext z
  rw [partialAt,advance_sum,advance_sum]
  let u := Fin.castLEEmb (Nat.lt_succ_iff.mp q.isLt)
  symm
  refine sum_bij (fun i _ => i.trans u) ?_ ?_ ?_ ?_
  · intro i hi
    have he := (mem_filter.mp hi).2.1
    exact mem_filter.mpr ⟨mem_univ _,fun a c hac => he hac,fun a => (i a).isLt⟩
  · intro i _ j _ he
    exact Function.Embedding.ext fun a => u.injective (congrArg (fun v : Fin h ↪ Fin n => v a) he)
  · intro i hi
    obtain ⟨hm,hs⟩ := (mem_filter.mp hi).2
    let f := fun a => (⟨(i a).val,hs a⟩ : Fin q.val)
    have hf : StrictMono f := fun _ _ hac => hm hac
    let e : Fin h ↪ Fin q.val := ⟨f,hf.injective⟩
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,hf,fun a => (e a).isLt⟩,
      Function.Embedding.ext fun a => Fin.ext rfl⟩
  intro i _
  rfl

omit [MeasurableSpace E] in
lemma pooled (b n : ℕ) (ω : Ω) :
    pool (sample X b ω) (nextSample X b n ω) = sample X (b+n) ω := by
  funext i
  unfold pool
  split
  · rfl
  next hi =>
    unfold nextSample sample
    change X (b+(i.val-b)) ω = X i.val ω
    rw [Nat.add_sub_of_le (by omega : b ≤ i.val)]

def blockValue (μ : Measure E) (p : ℝ) (g : (Fin h ⊕ H → E) → ℝ)
    (b n : ℕ) (ω : Ω) :=
  ENNReal.ofReal (oscillation μ p (fun t => partialAt X g t ω) b (b+n) ^ p)

omit [IsProbabilityMeasure μ] in
lemma prefix_bound (b n : ℕ) (ω : Ω) :
    blockValue X μ p g b n ω ≤
    oscillationPower μ p g (sample X b ω) (nextSample X b n ω) := by
  let F := fun s => partialAt X g s ω
  obtain ⟨s,hs,he⟩ := exists_mem_eq_sup' (insert_nonempty b (Icc b (b+n)))
    (fun s => D (Fin b) μ p (F b - F s))
  have ht : b ≤ s ∧ s ≤ b+n := by
    rcases mem_insert.mp hs with h|h
    · omega
    exact mem_Icc.mp h
  let q : Fin (n+1) := ⟨s-b,by omega⟩
  unfold blockValue oscillationPower
  refine le_trans ?_ (le_iSup _ q)
  rw [pooled,prefix_eq,prefix_eq]
  have hq : (cutoff b q).val = s := Nat.add_sub_of_le ht.1
  have hz : (cutoff b (0 : Fin (n+1))).val = b := by simp [cutoff]
  rw [hq,hz]
  have hh : oscillation μ p F b (b+n) = D (Fin b) μ p (F b - F s) := he
  change ENNReal.ofReal (oscillation μ p F b (b+n) ^ p) ≤ _
  rw [hh]
  -- The two differences have opposite signs but equal absolute sums.
  unfold D moment
  simp only [box,Pi.sub_apply,sum_sub_distrib,F,abs_sub_comm,le_refl]

end SomeBounds.Decoupling.StoppedBlocks
end
