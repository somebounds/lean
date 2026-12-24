import SomeBounds.Decoupling.StoppedGrowth.BlockSeries

/-!
# The stage with no free arguments

At the final stage the row norm is absolute value. The process itself
is the ordinary sum over strictly increasing tuples.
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

lemma empty_D {J : Type*} [Fintype J] [IsEmpty J] (μ : Measure E)
    [IsProbabilityMeasure μ] (hp : 1 ≤ p) (w : (J → E) → ℝ) (z : J → E) (b : ℕ) :
    D (Fin b) μ p w = |w z| := by
  have he (x : J → Fin b → E) : box (Fin b) w x = w z := by
    unfold box
    rw [Fintype.sum_unique]
    exact congrArg w (Subsingleton.elim _ _)
  unfold D moment
  simp only [he,integral_const,probReal_univ,one_smul]
  exact Real.rpow_rpow_inv (abs_nonneg _) (zero_lt_one.trans_le hp).ne'

def stat (X : ℕ → Ω → E) (f : (Fin k → E) → ℝ) (s : ℕ) (ω : Ω) :=
  fresh f (Fin.last s) (sample X s ω)

omit [MeasurableSpace Ω] [MeasurableSpace E] in
lemma stat_small (X : ℕ → Ω → E) (f : (Fin k → E) → ℝ) {s : ℕ}
    (hs : s < k) (ω : Ω) : stat X f s ω = 0 := by
  apply sum_eq_zero
  intro i _
  have hi := Fintype.card_le_of_injective i i.injective
  simp only [Fintype.card_fin] at hi
  omega

omit [MeasurableSpace Ω] [MeasurableSpace E] in
lemma final_stage (hs : symmetricSlots f) (z : Fin (k-k) → E) (s : ℕ) (ω : Ω) :
    partialAt X (stage f k) s ω z = stat X f s ω := by
  let e : Fin k ≃ Fin k ⊕ Fin (k-k) := Equiv.ofBijective Sum.inl
    ⟨Sum.inl_injective,by
      rintro (i | i)
      · exact ⟨i,rfl⟩
      · have hi := i.isLt; omega⟩
  unfold partialAt advance
  rw [stage,dite_eq_left (le_refl k),hs.same _ e]
  rfl

def jump (B : ℕ → ℕ) (μ : Measure E) (p : ℝ) (T : Ω → ℕ) (X : ℕ → Ω → E)
    (f : (Fin k → E) → ℝ) (j : ℕ) (ω : Ω) :=
  changeValue B μ p T (partialAt X (stage f k)) j ω

omit [MeasurableSpace Ω] in
lemma in_block (hs : symmetricSlots f) (hp : 1 ≤ p) {B : ℕ → ℕ}
    {s j : ℕ} {ω : Ω} (ht : B j ≤ T ω) (ha : B j ≤ s) (hb : s ≤ B (j+1)) :
    ENNReal.ofReal (|stat X f s ω - stat X f (B j) ω| ^ p) ≤ jump B μ p T X f j ω := by
  let F := fun r => partialAt X (stage f k) r ω
  let z : Fin (k-k) → E := fun i => False.elim (by have hi := i.isLt; omega)
  let : IsEmpty (Fin (k-k)) := ⟨fun i => by have hi := i.isLt; omega⟩
  have he : D (Fin (B j)) μ p (F (B j) - F s) = |stat X f s ω - stat X f (B j) ω| := by
    rw [empty_D μ hp _ z,Pi.sub_apply,abs_sub_comm]
    simp only [F,final_stage hs]
  rw [jump,changeValue,active,ite_eq_left ht,← he]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (D_nonneg _ _ _ _) ?_ (zero_le_one.trans hp))
  exact le_sup' (fun r => D (Fin (B j)) μ p (F (B j) - F r))
    (mem_insert_of_mem (mem_Icc.mpr ⟨ha,hb⟩))

end SomeBounds.Decoupling.StoppedBlocks
end
