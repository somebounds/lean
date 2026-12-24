import SomeBounds.Decoupling.StoppedGrowth.BlockPath

/-!
# Sum over the blocks actually reached

Use a finite last block on each path. The last comparison is with the
kernel at the actual stopping time, which can be strictly between two
endpoints. The series below retain this time without truncating it.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {J E : Type*} [Fintype J] [MeasurableSpace E] {μ : Measure E}
  [IsProbabilityMeasure μ] {p : ℝ} {b : ℕ → ℕ}

def active (b : ℕ → ℕ) (t : ℕ) (v : ℕ → ℝ) (j : ℕ) :=
  if b j ≤ t then ENNReal.ofReal (v j) else 0

lemma last_block (hb : StrictMono b) {t : ℕ} (ht : b 0 ≤ t) :
    ∃ N, (∀ j, b j ≤ t ↔ j ≤ N) ∧ t < b (N+1) := by
  let s := (range (t+1)).filter fun j => b j ≤ t
  have hs : s.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),ht⟩⟩
  let N := s.max' hs
  have hN : b N ≤ t := (mem_filter.mp (max'_mem s hs)).2
  have h (j) : b j ≤ t ↔ j ≤ N := by
    refine ⟨fun hj => ?_,fun hj => (hb.monotone hj).trans hN⟩
    exact le_max' s j (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((hb.id_le j).trans hj)),hj⟩)
  exact ⟨N,h,lt_of_not_ge fun he => (Nat.not_succ_le_self N) ((h _).mp he)⟩

lemma active_sum {t N : ℕ} (h : ∀ j, b j ≤ t ↔ j ≤ N) (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) :
    (∑' j, active b t v j) = ENNReal.ofReal (∑ j ∈ range (N+1), v j) := by
  rw [tsum_eq_sum (s := range (N+1)) ?_,ENNReal.ofReal_sum_of_nonneg (fun j _ => hv j)]
  · refine sum_congr rfl fun j hj => ?_
    rw [active,ite_eq_left ((h j).mpr (Nat.lt_succ_iff.mp (mem_range.mp hj)))]
  intro j hj
  rw [active,ite_eq_right (fun ht => hj (mem_range.mpr (Nat.lt_succ_iff.mpr ((h j).mp ht))))]

lemma osc_nonneg (μ : Measure E) (p : ℝ) (F : ℕ → (J → E) → ℝ) (a c : ℕ) :
    0 ≤ oscillation μ p F a c :=
  (D_nonneg (Fin a) μ p (F a - F a)).trans
    (le_sup' (fun s => D (Fin a) μ p (F a - F s)) (mem_insert_self _ _))

theorem active_backward [Nonempty J] {F : ℕ → (J → E) → ℝ}
    (hf : ∀ s, Kernel μ p (F s)) (hp : 1 ≤ p) (hu : p ≤ 2)
    (hb : StrictMono b) (hstep : ∀ j, 65536 * b j ≤ b (j+1)) (t : ℕ) :
    (∑' j, active b t (fun i => D (Fin (b i)) μ p (F (b i)) ^ p) j) ≤
    8 * ((∑' j, active b t (fun i => oscillation μ p F (b i) (b (i+1)) ^ p) j) +
          ENNReal.ofReal (D (Fin t) μ p (F t) ^ p)) := by
  by_cases ht : b 0 ≤ t
  · obtain ⟨N,hN,hl⟩ := last_block hb ht
    have hh := sum_path hf hp hu (b := b) (n := N) (T := t)
      (fun j _ => hstep j) ((hN N).mpr le_rfl) hl.le
    have h1 (j) := Real.rpow_nonneg (D_nonneg (Fin (b j)) μ p (F (b j))) p
    have h2 (j) := Real.rpow_nonneg (osc_nonneg μ p F (b j) (b (j+1))) p
    rw [active_sum hN _ h1,active_sum hN _ h2]
    refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
      ENNReal.ofReal_add (sum_nonneg fun j _ => h2 j) (Real.rpow_nonneg (D_nonneg _ _ _ _) _)]
    norm_num
  have he (j) : ¬ b j ≤ t := fun hj => ht ((hb.monotone (Nat.zero_le j)).trans hj)
  simp [active,he]

end SomeBounds.Decoupling.StoppedBlocks
end
