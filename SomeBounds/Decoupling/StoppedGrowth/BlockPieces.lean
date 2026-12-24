import SomeBounds.Decoupling.StoppedGrowth.BlockChange
import SomeBounds.Decoupling.StoppedGrowth.BlockAdd

/-!
# The change on one path

Sum the moment bounds over the possible split positions. All pieces
are canonical simultaneously off a null set, including the cutoffs
at which one of the sums is empty.
-/

open Finset MeasureTheory
open scoped ENNReal Classical BigOperators
noncomputable section
namespace SomeBounds.Decoupling.StoppedBlocks
open LargeTerms LargeTerms.Rows LargeTerms.Rows.Canonical LargeTerms.LowSigns

variable {E H : Type*} [MeasurableSpace E] [Fintype H] {h b n : ℕ}
  {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} {g : (Fin h ⊕ H → E) → ℝ}

def older (g : (Fin h ⊕ H → E) → ℝ) (l : Fin h) (x : Fin b → E) :=
  advance (relabel (groupSlots l H) g) (Fin.last b) x

lemma Kernel.pieces (b n : ℕ) (hg : Kernel μ p g) (hp : 1 ≤ p) :
    ∀ᵐ x ∂iid (Fin b) μ, ∀ᵐ y ∂iid (Fin n) μ,
      ∀ q : Fin (n+1), ∀ l : Fin h, Kernel μ p (piece g l q x y) := by
  have hh (l : Fin h) := (hg.relabeling (groupSlots l H)).partial_sum hp (Fin.last b)
  filter_upwards [ae_all_iff.mpr hh] with x hx
  exact ae_all_iff.mpr fun q => ae_all_iff.mpr fun l => (hx l).partial_sum hp q

def oscillationPower (μ : Measure E) (p : ℝ) (g : (Fin h ⊕ H → E) → ℝ)
    (x : Fin b → E) (y : Fin n → E) :=
  ⨆ q : Fin (n+1), ENNReal.ofReal (D (Fin b) μ p
    (advance g (cutoff b q) (pool x y) - advance g (cutoff b (0 : Fin (n+1))) (pool x y)) ^ p)

lemma split_bound (hh : 0 < h) (hp : 1 ≤ p) {x : Fin b → E} {y : Fin n → E}
    (ha : ∀ q : Fin (n+1), ∀ l : Fin h, Kernel μ p (piece g l q x y)) :
    oscillationPower μ p g x y ≤
    ENNReal.ofReal ((h:ℝ)^p) * ∑ l : Fin h, freshPeak μ p b (older g l x) y := by
  let : NeZero h := ⟨hh.ne'⟩
  refine iSup_le fun q => ?_
  rw [change_slots]
  have hq := add_D_extended b hp (ha q)
  rw [Fintype.card_fin] at hq
  refine hq.trans (mul_le_mul_right (sum_le_sum fun l _ => ?_) _)
  exact le_iSup (fun i : Fin (n+1) =>
    ENNReal.ofReal (D (Fin b) μ p (advance (older g l x) i y) ^ p)) q

lemma older_measurable (b : ℕ) (l : Fin h) (hg : Kernel μ p g) :
    Measurable (Function.uncurry (older (b := b) g l)) :=
  old_family (hg.relabeling (groupSlots l H)).meas (Fin.last b)

lemma piece_measurable (b : ℕ) (l : Fin h) (q : Fin (n+1)) (hg : Kernel μ p g) :
    Measurable (fun z : ((Fin b → E) × (Fin n → E)) × (H → E) =>
      piece g l q z.1.1 z.1.2 z.2) :=
  advance_family (G := older g l) (older_measurable b l hg) q

lemma peak_measurable (b n : ℕ) (l : Fin h) (hg : Kernel μ p g) :
    Measurable (fun z : (Fin b → E) × (Fin n → E) => freshPeak μ p b (older g l z.1) z.2) := by
  refine Measurable.iSup fun q => ?_
  have hd := D_family μ b p (F := fun z : (Fin b → E) × (Fin n → E) => piece g l q z.1 z.2)
    (piece_measurable b l q hg)
  exact (hd.pow_const p).ennreal_ofReal

lemma osc_measurable (b n : ℕ) (hg : Kernel μ p g) :
    Measurable (fun z : (Fin b → E) × (Fin n → E) => oscillationPower μ p g z.1 z.2) := by
  unfold oscillationPower
  simp only [change_slots]
  refine Measurable.iSup fun q => ?_
  have hd := D_family μ b p (F := fun z : (Fin b → E) × (Fin n → E) =>
    row univ (fun l => piece g l q z.1 z.2))
    (Finset.measurable_fun_sum univ (fun l _ => piece_measurable b l q hg))
  exact (hd.pow_const p).ennreal_ofReal

end SomeBounds.Decoupling.StoppedBlocks
end
