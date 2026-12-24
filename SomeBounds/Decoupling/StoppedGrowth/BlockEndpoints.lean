import SomeBounds.Decoupling.StoppedGrowth.BlockVariation

/-!
# Deviations between stopped endpoints

Each increment from one endpoint to the next is a change within
that block, including when the final block is cut short.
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

open Burkholder MartingaleConcentration ProbabilityTheory

def ends (T : Ω → ℕ) (X : ℕ → Ω → E) (f : (Fin k → E) → ℝ) (j : ℕ) (ω : Ω) :=
  stat X f (min (T ω) (grid j)) ω

omit [MeasurableSpace Ω] [MeasurableSpace E] in
lemma ends_zero (T : Ω → ℕ) (X : ℕ → Ω → E) (f : (Fin k → E) → ℝ) (hk : 2 ≤ k) :
    ends T X f 0 = 0 := by
  funext ω
  have hg : grid 0 = 1 := pow_zero _
  exact stat_small X f (show min (T ω) (grid 0) < k by omega) ω

omit [MeasurableSpace Ω] in
lemma ends_cost (μ : Measure E) [IsProbabilityMeasure μ] (T : Ω → ℕ) (X : ℕ → Ω → E)
    (hs : symmetricSlots f) (hp : 1 ≤ p) (n : ℕ) (ω : Ω) :
    (∑ j ∈ range n, ENNReal.ofReal (|ends T X f (j+1) ω - ends T X f j ω| ^ p)) ≤
      total μ p T X f ω := by
  apply le_trans _ (sum_le_tsum (f := fun j => jump grid μ p T X f j ω) (range n))
  refine sum_le_sum fun j _ => ?_
  have hg := (grid_mono (Nat.lt_succ_self j)).le
  unfold ends
  rcases le_total (grid j) (T ω) with h|h
  · rw [min_eq_right h]
    exact in_block hs hp h (le_min h hg) (min_le_right _ _)
  rw [min_eq_left h,min_eq_left (h.trans hg),sub_self,abs_zero,
    Real.zero_rpow (zero_lt_one.trans_le hp).ne',ENNReal.ofReal_zero]
  exact bot_le

lemma pair_power (hp : 1 ≤ p) (hu : p ≤ 2) (x y : ℝ) :
    ENNReal.ofReal (|x| ^ p) ≤ 4 *
      (ENNReal.ofReal (|y| ^ p) + ENNReal.ofReal (|x-y| ^ p)) := by
  have he := abs_add_le y (x-y)
  rw [add_comm,sub_add_cancel] at he
  have hx : |x|^p ≤ 4*(|y|^p+|x-y|^p) := by
    rcases le_total |y| |x-y| with h|h
    · refine (twice hp hu (abs_nonneg _) (abs_nonneg (x-y)) (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)
    refine (twice hp hu (abs_nonneg _) (abs_nonneg y) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
  refine (ENNReal.ofReal_le_ofReal hx).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

omit [MeasurableSpace Ω] in
lemma maximal_path (μ : Measure E) [IsProbabilityMeasure μ] (T : Ω → ℕ) (X : ℕ → Ω → E)
    (hk : 2 ≤ k) (hs : symmetricSlots f) (hp : 1 ≤ p) (hu : p ≤ 2) (ω : Ω) :
    maximal p T X f ω ≤ 4 * (allEndpoints p (ends T X f) ω + total μ p T X f ω) := by
  refine iSup_le fun s => ?_
  by_cases hz : grid 0 ≤ min (T ω) s
  · obtain ⟨j,hj,hl⟩ := last_block grid_mono hz
    have ha := (hj j).mpr le_rfl
    have ht := ha.trans (min_le_left _ _)
    refine (pair_power hp hu _ (stat X f (grid j) ω)).trans (mul_le_mul_right (add_le_add ?_ ?_) _)
    · refine le_trans ?_ (le_iSup (fun n => endpointMax p (ends T X f) n ω) j)
      have he := last_le (ends T X f) j ω
      rw [Real.norm_eq_abs,ends,min_eq_right ht] at he
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) he (zero_le_one.trans hp))
    exact (in_block hs hp ht ha hl.le).trans
      (le_tsum (f := fun i => jump grid μ p T X f i ω) j)
  have hg : grid 0 = 1 := pow_zero _
  simp [stat_small X f (show min (T ω) s < k by omega),
    Real.zero_rpow (zero_lt_one.trans_le hp).ne']

end SomeBounds.Decoupling.StoppedBlocks
end
