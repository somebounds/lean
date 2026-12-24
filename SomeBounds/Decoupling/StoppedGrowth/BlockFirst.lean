import SomeBounds.Decoupling.StoppedGrowth.BlockScalar

/-!
# First moment of the stopped maximum

At p = 1 the sum of changes itself bounds every partial sum. This
argument only needs the event of reaching each block to be measurable
by the start of that block.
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

def grid (j : ℕ) : ℕ := 65536 ^ j

lemma grid_step (j : ℕ) : 65536 * grid j = grid (j+1) := (pow_succ' _ _).symm

lemma grid_mono : StrictMono grid := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [← grid_step]
  have hp : 0 < grid j := by unfold grid; positivity
  omega

def total (μ : Measure E) (p : ℝ) (T : Ω → ℕ) (X : ℕ → Ω → E)
    (f : (Fin k → E) → ℝ) (ω : Ω) := ∑' j, jump grid μ p T X f j ω

def maximal (p : ℝ) (T : Ω → ℕ) (X : ℕ → Ω → E)
    (f : (Fin k → E) → ℝ) (ω : Ω) :=
  ⨆ s : ℕ, ENNReal.ofReal (|stat X f (min (T ω) s) ω| ^ p)

lemma all_jumps (hx : Source P μ X) (ht : ReachedBy X T) (hm : Measurable T)
    (hs : symmetricSlots f) (hf : Kernel μ p f) (hp : 1 ≤ p) (hu : p ≤ 2) :
    (∫⁻ ω, total μ p T X f ω ∂P) ≤ iteration 65536 p k * terminal P μ p T X f := by
  have he (j) := change_meas grid μ p
    (hx.partial_meas (hf.stage (le_refl k))) hm j
  unfold total jump
  rw [lintegral_tsum (fun j => (he j).aemeasurable)]
  exact series_bound hx ht hm hs hf hp hu (by decide) grid_mono
    (fun j => (grid_step j).le) (fun j => by rw [grid_step]; exact Nat.sub_le _ _)

omit [MeasurableSpace Ω] in
lemma add_step (μ : Measure E) [IsProbabilityMeasure μ] (hs : symmetricSlots f)
    {s j : ℕ} {ω : Ω} (ht : grid j ≤ T ω) (ha : grid j ≤ s) (hb : s ≤ grid (j+1)) :
    ENNReal.ofReal |stat X f s ω| ≤
      ENNReal.ofReal |stat X f (grid j) ω| + jump grid μ 1 T X f j ω := by
  have he := in_block (μ := μ) (X := X) hs (le_refl (1:ℝ)) ht ha hb
  rw [Real.rpow_one] at he
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  have ht' := abs_add_le (stat X f s ω - stat X f (grid j) ω) (stat X f (grid j) ω)
  rw [sub_add_cancel,add_comm] at ht'
  exact ENNReal.ofReal_le_ofReal ht'

omit [MeasurableSpace Ω] in
lemma maximal_one_path (μ : Measure E) [IsProbabilityMeasure μ] (T : Ω → ℕ) (X : ℕ → Ω → E)
    (hk : 2 ≤ k) (hs : symmetricSlots f) (ω : Ω) :
    maximal 1 T X f ω ≤ total μ 1 T X f ω := by
  let v := fun j => jump grid μ 1 T X f j ω
  have hg : grid 0 = 1 := pow_zero _
  have he (j : ℕ) (hj : grid j ≤ T ω) :
      ENNReal.ofReal |stat X f (grid j) ω| ≤ ∑ i ∈ range j, v i := by
    induction j with
    | zero => simp [hg,stat_small X f (show 1 < k by omega)]
    | succ j ih =>
      have h := (grid_mono (Nat.lt_succ_self j)).le
      rw [sum_range_succ]
      exact (add_step μ hs (h.trans hj) h le_rfl).trans (add_le_add (ih (h.trans hj)) le_rfl)
  refine iSup_le fun s => ?_
  rw [Real.rpow_one]
  by_cases hz : grid 0 ≤ min (T ω) s
  · obtain ⟨j,hj,hl⟩ := last_block grid_mono hz
    have ha := (hj j).mpr le_rfl
    have ht := ha.trans (min_le_left _ _)
    refine (add_step μ hs ht ha hl.le).trans ?_
    apply le_trans (add_le_add (he j ht) le_rfl)
    have h := sum_le_tsum (f := v) (range (j+1))
    rw [sum_range_succ] at h
    exact h
  simp [stat_small X f (show min (T ω) s < k by omega)]

theorem maximal_one (hx : Source P μ X) (ht : ReachedBy X T) (hm : Measurable T)
    (hk : 2 ≤ k) (hs : symmetricSlots f) (hf : Kernel μ 1 f) :
    (∫⁻ ω, maximal 1 T X f ω ∂P) ≤ iteration 65536 1 k * terminal P μ 1 T X f :=
  (lintegral_mono (maximal_one_path μ T X hk hs)).trans
    (all_jumps hx ht hm hs hf le_rfl (by norm_num))

end SomeBounds.Decoupling.StoppedBlocks
end
